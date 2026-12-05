module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Largest bipartite sub-matchings of a random ordered matching or a problem with
   socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02223.EdgeLength
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import PaperLib.Combinatorics.Words.RunLength

/-!
# Dyck Traces, Height Equals Sock Number, and Run-Product Multiplicity

Dyck trace `dyckTrace` of an ordered `2`-matching, coincidence between `sockuence` and prefix
height `dyckPrefixHeight`, equality of `sockNumber` and `dyckHeight`, the run-product multiplicity
formula `dyckRunMultiplicity` via `alternatingRunPairs` and `runBlocksProduct`, and the paper
benchmark `ABCCDBDA` (multiplicity `18`) for Section 3 of Andrzej Dudek, Jarosław Grytczuk, and
Andrzej Ruciński, *Largest bipartite sub-matchings of a random ordered matching or a problem with
socks* (`arXiv:2402.02223v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.dyckStep`,
  `Papers.arxiv_2402_02223.OrderedMatching.dyckTrace`: the Dyck step (`U` at left endpoints,
  `D` at right endpoints) and balanced Dyck word trace `tr(M) : DyckWord` of
  `M : OrderedMatching 2 n`.
- `Papers.arxiv_2402_02223.OrderedMatching.dyckPrefixHeight`,
  `Papers.arxiv_2402_02223.OrderedMatching.dyckHeight`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockuence_eq_dyckPrefixHeight`,
  `Papers.arxiv_2402_02223.OrderedMatching.sockNumber_eq_dyckHeight`: prefix height, total
  height of a Dyck word, and equality `x_k(M) = dyckPrefixHeight` and `y(M) = dyckHeight`.
- `Papers.arxiv_2402_02223.OrderedMatching.alternatingRunPairs`,
  `Papers.arxiv_2402_02223.OrderedMatching.runBlocksProduct`,
  `Papers.arxiv_2402_02223.OrderedMatching.dyckRunMultiplicity`,
  `Papers.arxiv_2402_02223.OrderedMatching.card_matching_with_dyckTrace_eq`: consecutive run
  lengths `(l_i, r_i)`, falling-factorial block product `(l_1)_{r_1} (l_1 + l_2 - r_1)_{r_2} ⋯`,
  and exact fiber enumeration of matchings realizing a given Dyck trace.
- `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingD`,
  `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingD_dyckTrace`,
  `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingD_alternatingRunPairs`,
  `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingD_dyckRunMultiplicity`,
  `Papers.arxiv_2402_02223.OrderedMatching.exampleMatchingD_dyckTrace_count`: verified benchmark
  `ABCCDBDA` with Dyck trace `UUUDUDDD`, run pairs `[(3, 1), (1, 3)]`, and fiber size `18`.

## Source correspondence

- `main.tex`:
  - Section 3: Dyck trace `tr(M)`, `ABCCDBDA` example, run-product multiplicity
    formula, and equality `y(M) = h(tr(M))`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset
open scoped Nat

namespace OrderedMatching

/-! ### 1. Dyck Step and Dyck Trace of an Ordered `2`-Matching -/

section DyckTrace

variable {n : ℕ}

/-- The step of `M : OrderedMatching 2 n` at vertex `i`: `DyckStep.U` if `i` is the left endpoint
of its edge (`i < M.partner i`), and `DyckStep.D` if `i` is the right endpoint. -/
@[expose] def dyckStep (M : OrderedMatching 2 n) (i : Fin (2 * n)) : DyckStep :=
  if i < M.partner i then DyckStep.U else DyckStep.D

lemma dyckStep_def (M : OrderedMatching 2 n) (i : Fin (2 * n)) :
    M.dyckStep i = if i < M.partner i then DyckStep.U else DyckStep.D := rfl

@[simp]
lemma dyckStep_eq_U_iff (M : OrderedMatching 2 n) (i : Fin (2 * n)) :
    M.dyckStep i = DyckStep.U ↔ i < M.partner i := by
  rw [dyckStep_def]; split_ifs <;> simp_all

@[simp]
lemma dyckStep_eq_D_iff (M : OrderedMatching 2 n) (i : Fin (2 * n)) :
    M.dyckStep i = DyckStep.D ↔ M.partner i < i := by
  rw [dyckStep_def]
  have hne := M.partner_ne i
  split_ifs with h
  · simp [not_lt.mpr h.le]
  · simp only [true_iff]; exact lt_of_le_of_ne (not_lt.mp h) hne

lemma dyckStep_partner_of_eq_U {M : OrderedMatching 2 n} {i : Fin (2 * n)}
    (hi : M.dyckStep i = DyckStep.U) : M.dyckStep (M.partner i) = DyckStep.D := by
  rw [dyckStep_eq_U_iff] at hi; rwa [dyckStep_eq_D_iff, M.partner_partner]

lemma dyckStep_partner_of_eq_D {M : OrderedMatching 2 n} {i : Fin (2 * n)}
    (hi : M.dyckStep i = DyckStep.D) : M.dyckStep (M.partner i) = DyckStep.U := by
  rw [dyckStep_eq_D_iff] at hi; rwa [dyckStep_eq_U_iff, M.partner_partner]

private lemma partner_injective (M : OrderedMatching 2 n) : Function.Injective M.partner :=
  fun _ _ h ↦ by simpa [M.partner_partner] using congrArg M.partner h

private lemma count_eq_card_filter_fin {α : Type*} [DecidableEq α] (l : List α) (s : α) :
    l.count s = #(Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = s) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fintype.sum_equiv (finCongr List.length_cons)
        (fun i : Fin (a :: l).length ↦ if (a :: l)[i.1] = s then 1 else 0)
        (fun i : Fin (l.length + 1) ↦ if (a :: l)[i.1] = s then 1 else 0) (fun _ ↦ rfl),
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases h : a = s
    · subst h; simp [Nat.add_comm]
    · simp [h]

private lemma count_take_ofFn {α : Type*} [DecidableEq α] {N : ℕ} (f : Fin N → α) (k : ℕ)
    (s : α) :
    ((List.ofFn f).take k).count s = #((prefixFinset N k).filter fun i ↦ f i = s) := by
  rw [count_eq_card_filter_fin]
  have hlen : ((List.ofFn f).take k).length = min k N := by
    rw [List.length_take, List.length_ofFn]
  refine Finset.card_bij
    (fun i _ ↦ (⟨i.1, lt_of_lt_of_le (by rw [← hlen]; exact i.isLt) (min_le_right _ _)⟩ : Fin N))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixFinset] at hi ⊢
    rw [List.getElem_take, List.getElem_ofFn] at hi
    exact ⟨lt_of_lt_of_le (by rw [← hlen]; exact i.isLt) (min_le_left _ _), hi⟩
  · simp only [Finset.mem_filter, mem_prefixFinset] at hj
    refine ⟨⟨j.1, by rw [hlen]; exact lt_min hj.1 j.isLt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_take, List.getElem_ofFn]
    exact hj.2

private lemma count_ofFn {α : Type*} [DecidableEq α] {N : ℕ} (f : Fin N → α) (s : α) :
    (List.ofFn f).count s = #(Finset.univ.filter fun i : Fin N ↦ f i = s) := by
  have htake : (List.ofFn f).take N = List.ofFn f :=
    List.take_of_length_le (by rw [List.length_ofFn])
  rw [← htake, count_take_ofFn, prefixFinset_eq_univ_of_le le_rfl]

/-- Every prefix of `List.ofFn M.dyckStep` has at least as many `U`s as `D`s. -/
theorem count_D_le_count_U_ofFn_dyckStep (M : OrderedMatching 2 n) (k : ℕ) :
    ((List.ofFn M.dyckStep).take k).count DyckStep.D ≤
      ((List.ofFn M.dyckStep).take k).count DyckStep.U := by
  rw [count_take_ofFn, count_take_ofFn]
  refine Finset.card_le_card_of_injOn M.partner (fun j hj ↦ ?_) (fun _ _ _ _ h ↦
    M.partner_injective h)
  simp only [Finset.mem_coe, Finset.mem_filter, mem_prefixFinset, dyckStep_eq_D_iff,
    dyckStep_eq_U_iff, M.partner_partner] at hj ⊢
  exact ⟨lt_trans (Fin.lt_def.mp hj.2) hj.1, hj.2⟩

/-- The full list `List.ofFn M.dyckStep` has equally many `U`s and `D`s. -/
theorem count_U_eq_count_D_ofFn_dyckStep (M : OrderedMatching 2 n) :
    (List.ofFn M.dyckStep).count DyckStep.U = (List.ofFn M.dyckStep).count DyckStep.D := by
  rw [count_ofFn, count_ofFn]
  refine Finset.card_bij (fun i _ ↦ M.partner i)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ M.partner_injective h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, dyckStep_eq_U_iff,
      dyckStep_eq_D_iff, M.partner_partner] at hi ⊢
    exact hi
  · refine ⟨M.partner j, ?_, M.partner_partner j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dyckStep_eq_D_iff,
      dyckStep_eq_U_iff, M.partner_partner] at hj ⊢
    exact hj

/-- The **Dyck trace** `tr(M)` of an ordered `2`-matching `M : OrderedMatching 2 n`. -/
@[expose] def dyckTrace (M : OrderedMatching 2 n) : DyckWord where
  toList := List.ofFn M.dyckStep
  count_U_eq_count_D := count_U_eq_count_D_ofFn_dyckStep M
  count_D_le_count_U := count_D_le_count_U_ofFn_dyckStep M

lemma dyckTrace_def (M : OrderedMatching 2 n) :
    M.dyckTrace =
      ⟨List.ofFn M.dyckStep, count_U_eq_count_D_ofFn_dyckStep M,
        count_D_le_count_U_ofFn_dyckStep M⟩ :=
  rfl

@[simp]
lemma toList_dyckTrace (M : OrderedMatching 2 n) :
    M.dyckTrace.toList = List.ofFn M.dyckStep := rfl

lemma length_dyckTrace (M : OrderedMatching 2 n) : M.dyckTrace.toList.length = 2 * n := by simp

@[simp]
lemma semilength_dyckTrace (M : OrderedMatching 2 n) : M.dyckTrace.semilength = n := by
  have h := M.dyckTrace.two_mul_semilength_eq_length
  rw [length_dyckTrace] at h; omega

lemma dyckTrace_eq_iff {M : OrderedMatching 2 n} {p : DyckWord} :
    M.dyckTrace = p ↔ List.ofFn M.dyckStep = p.toList := by
  rw [DyckWord.ext_iff, toList_dyckTrace]

end DyckTrace

/-! ### 2. Prefix Height, Dyck Word Height, and Sock Number -/

section HeightAndSockNumber

/-- The prefix height `(w.take k).count U - (w.take k).count D` of a step list after `k` steps. -/
@[expose] def dyckPrefixHeight (w : List DyckStep) (k : ℕ) : ℕ :=
  (w.take k).count DyckStep.U - (w.take k).count DyckStep.D

lemma dyckPrefixHeight_def (w : List DyckStep) (k : ℕ) :
    dyckPrefixHeight w k = (w.take k).count DyckStep.U - (w.take k).count DyckStep.D := rfl

@[simp]
lemma dyckPrefixHeight_nil (k : ℕ) : dyckPrefixHeight [] k = 0 := by simp [dyckPrefixHeight_def]

@[simp]
lemma dyckPrefixHeight_zero (w : List DyckStep) : dyckPrefixHeight w 0 = 0 := by
  simp [dyckPrefixHeight_def]

lemma dyckPrefixHeight_of_le {w : List DyckStep} {k : ℕ} (hk : w.length ≤ k) :
    dyckPrefixHeight w k = w.count DyckStep.U - w.count DyckStep.D := by
  rw [dyckPrefixHeight_def, List.take_of_length_le hk]

lemma dyckPrefixHeight_dyckWord_of_le (p : DyckWord) {k : ℕ} (hk : p.toList.length ≤ k) :
    dyckPrefixHeight p.toList k = 0 := by
  rw [dyckPrefixHeight_of_le hk, p.count_U_eq_count_D, Nat.sub_self]

/-- Every prefix height of a Dyck word is bounded by its semilength. -/
theorem dyckPrefixHeight_le (p : DyckWord) (k : ℕ) :
    dyckPrefixHeight p.toList k ≤ p.semilength := by
  rw [dyckPrefixHeight_def]
  exact (Nat.sub_le _ _).trans ((List.take_sublist k p.toList).count_le DyckStep.U)

/-- The **height** `max_k dyckPrefixHeight p.toList k` of a Dyck word `p`. -/
@[expose] def dyckHeight (p : DyckWord) : ℕ :=
  (Finset.Icc 1 p.toList.length).sup (dyckPrefixHeight p.toList)

lemma dyckHeight_def (p : DyckWord) :
    dyckHeight p = (Finset.Icc 1 p.toList.length).sup (dyckPrefixHeight p.toList) := rfl

@[simp]
lemma dyckHeight_zero : dyckHeight 0 = 0 := by
  simp [dyckHeight_def, DyckWord.toList_eq_nil.mpr rfl]

/-- The supremum defining `dyckHeight p` coincides with the supremum over
`Finset.range (p.toList.length + 1)`. -/
theorem dyckHeight_eq_range_sup (p : DyckWord) :
    dyckHeight p = (Finset.range (p.toList.length + 1)).sup (dyckPrefixHeight p.toList) := by
  rw [dyckHeight_def]
  apply le_antisymm
  · refine Finset.sup_mono fun k hk ↦ ?_
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · refine Finset.sup_le fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · exact Finset.le_sup (Finset.mem_Icc.mpr ⟨hpos, by omega⟩)

lemma dyckPrefixHeight_le_dyckHeight (p : DyckWord) (k : ℕ) :
    dyckPrefixHeight p.toList k ≤ dyckHeight p := by
  by_cases hk : k ≤ p.toList.length
  · rw [dyckHeight_eq_range_sup]
    exact Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · rw [dyckPrefixHeight_dyckWord_of_le p (le_of_not_ge hk)]; exact Nat.zero_le _

/-- The height of a Dyck word never exceeds its semilength. -/
theorem dyckHeight_le_semilength (p : DyckWord) : dyckHeight p ≤ p.semilength :=
  Finset.sup_le fun k _ ↦ dyckPrefixHeight_le p k

/-- For every ordered `2`-matching `M` and prefix index `k`, the `k`-th sockuence entry `x_k(M)`
equals the prefix height of its Dyck trace at `k`. -/
theorem sockuence_eq_dyckPrefixHeight {n : ℕ} (M : OrderedMatching 2 n) (k : ℕ) :
    M.sockuence k = dyckPrefixHeight M.dyckTrace.toList k := by
  rw [M.sockuence_two_eq_card_crossingEdges k, dyckPrefixHeight_def, toList_dyckTrace,
    count_take_ofFn, count_take_ofFn]
  let U_pref := (prefixFinset (2 * n) k).filter fun i ↦ M.dyckStep i = DyckStep.U
  let U_closed := U_pref.filter fun i ↦ (M.partner i).1 < k
  let U_cross := U_pref.filter fun i ↦ k ≤ (M.partner i).1
  have hpart : #U_closed + #U_cross = #U_pref := by
    rw [← Finset.card_filter_add_card_filter_not (s := U_pref) (p := fun i ↦ (M.partner i).1 < k)]
    congr 2; ext i; simp [U_cross, not_lt]
  have hclosed :
      #((prefixFinset (2 * n) k).filter fun i ↦ M.dyckStep i = DyckStep.D) = #U_closed := by
    refine Finset.card_bij (fun j _ ↦ M.partner j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ M.partner_injective h)
      (fun i hi ↦ ⟨M.partner i, ?_, M.partner_partner i⟩)
    · simp only [U_closed, U_pref, Finset.mem_filter, mem_prefixFinset, dyckStep_eq_D_iff,
        dyckStep_eq_U_iff, M.partner_partner] at hj ⊢
      exact ⟨⟨lt_trans (Fin.lt_def.mp hj.2) hj.1, hj.2⟩, hj.1⟩
    · simp only [U_closed, U_pref, Finset.mem_filter, mem_prefixFinset, dyckStep_eq_U_iff,
        dyckStep_eq_D_iff, M.partner_partner] at hi ⊢
      exact ⟨hi.2, hi.1.2⟩
  have hcross : #(M.crossingEdges k) = #U_cross := by
    symm
    refine Finset.card_bij (fun i _ ↦ ({i, M.partner i} : Finset (Fin (2 * n))))
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun e he ↦ ?_)
    · simp only [U_cross, U_pref, Finset.mem_filter, mem_prefixFinset, dyckStep_eq_U_iff] at hi
      rw [mem_crossingEdges_iff]
      refine ⟨M.mem_parts_two_iff.mpr ⟨i, rfl⟩,
        ⟨i, Finset.mem_inter.mpr ⟨by simp, mem_prefixFinset.mpr hi.1.1⟩⟩,
        ⟨M.partner i, Finset.mem_sdiff.mpr
          ⟨by simp, fun hmem ↦ absurd (mem_prefixFinset.mp hmem) (not_lt.mpr hi.2)⟩⟩⟩
    · simp only [U_cross, U_pref, Finset.mem_filter, mem_prefixFinset] at hi₁ hi₂
      have hmem : i₁ ∈ ({i₂, M.partner i₂} : Finset (Fin (2 * n))) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | hEq
      · rfl
      · exfalso; have h1 := hi₁.1.1; have h2 := hi₂.2; rw [hEq] at h1; omega
    · obtain ⟨a, b, hab, rfl, hpa, _, _⟩ :=
        min_max_pair_of_partner (mem_crossingEdges_iff.mp he).1
      rcases mem_crossingEdges_iff.mp he with ⟨_, ⟨x, hx⟩, ⟨y, hy⟩⟩
      rcases Finset.mem_inter.mp hx with ⟨hxa, hxk⟩
      rcases Finset.mem_sdiff.mp hy with ⟨hyb, hyk⟩
      rw [mem_prefixFinset] at hxk hyk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hyb
      have hlt : a.1 < b.1 := Fin.lt_def.mp hab
      refine ⟨a, ?_, by rw [hpa]⟩
      simp only [U_cross, U_pref, Finset.mem_filter, mem_prefixFinset, dyckStep_eq_U_iff, hpa]
      exact ⟨⟨by omega, hab⟩, by omega⟩
  rw [hcross, hclosed]; change #U_cross = #U_pref - #U_closed; omega

/-- The **sock number** `y(M)` equals the **height** of its Dyck trace `tr(M)`. -/
theorem sockNumber_eq_dyckHeight {n : ℕ} (M : OrderedMatching 2 n) :
    M.sockNumber = dyckHeight M.dyckTrace := by
  rw [sockNumber_def, dyckHeight_def, length_dyckTrace]
  exact Finset.sup_congr rfl fun k _ ↦ M.sockuence_eq_dyckPrefixHeight k

end HeightAndSockNumber

/-! ### 3. Run-Length Decomposition and Matching Multiplicity -/

section RunMultiplicity

/-- Decomposes a list of `DyckStep`s into consecutive `(U-run, D-run)` length pairs `(l_i, r_i)`
by peeling maximal leading `U`-runs and maximal leading `D`-runs via `List.leadingRun`. -/
@[expose] def alternatingRunPairs : List DyckStep → List (ℕ × ℕ)
  | [] => []
  | s :: w =>
    let l := (s :: w).leadingRun DyckStep.U
    let w₁ := (s :: w).drop l
    let r := w₁.leadingRun DyckStep.D
    (l, r) :: alternatingRunPairs (w₁.drop r)
termination_by xs => xs.length
decreasing_by
  have hpos : 0 < (s :: w).leadingRun DyckStep.U +
      ((s :: w).drop ((s :: w).leadingRun DyckStep.U)).leadingRun DyckStep.D := by
    cases s with
    | U => simp [List.leadingRun_cons]
    | D =>
      have h0 : (DyckStep.D :: w).leadingRun DyckStep.U = 0 := by simp [List.leadingRun_cons]
      simp [h0, List.leadingRun_cons]
  simp only [List.length_drop, List.length_cons]
  omega

lemma alternatingRunPairs_def (w : List DyckStep) :
    alternatingRunPairs w = match w with
      | [] => []
      | s :: w' =>
        let l := (s :: w').leadingRun DyckStep.U
        let w₁ := (s :: w').drop l
        let r := w₁.leadingRun DyckStep.D
        (l, r) :: alternatingRunPairs (w₁.drop r) := by
  cases w <;> rw [alternatingRunPairs]

@[simp]
lemma alternatingRunPairs_nil : alternatingRunPairs [] = [] := by rw [alternatingRunPairs]

lemma alternatingRunPairs_cons (s : DyckStep) (w : List DyckStep) :
    alternatingRunPairs (s :: w) =
      let l := (s :: w).leadingRun DyckStep.U
      let w₁ := (s :: w).drop l
      let r := w₁.leadingRun DyckStep.D
      (l, r) :: alternatingRunPairs (w₁.drop r) := by
  rw [alternatingRunPairs]

/-- The falling-factorial block product starting from height `h`, sending `(l, r) :: rest` to
`(h + l).descFactorial r * runBlocksProduct (h + l - r) rest`. -/
@[expose] def runBlocksProduct (h : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (l, r) :: rest => (h + l).descFactorial r * runBlocksProduct (h + l - r) rest

lemma runBlocksProduct_def (h : ℕ) (ps : List (ℕ × ℕ)) :
    runBlocksProduct h ps = match ps with
      | [] => 1
      | (l, r) :: rest => (h + l).descFactorial r * runBlocksProduct (h + l - r) rest := by
  cases ps <;> rfl

@[simp]
lemma runBlocksProduct_nil (h : ℕ) : runBlocksProduct h [] = 1 := rfl

@[simp]
lemma runBlocksProduct_cons (h l r : ℕ) (rest : List (ℕ × ℕ)) :
    runBlocksProduct h ((l, r) :: rest) =
      (h + l).descFactorial r * runBlocksProduct (h + l - r) rest := rfl

/-- The run-product multiplicity `(l_1)_{r_1} · (l_1 + l_2 - r_1)_{r_2} · ⋯` of a Dyck word. -/
@[expose] def dyckRunMultiplicity (p : DyckWord) : ℕ :=
  runBlocksProduct 0 (alternatingRunPairs p.toList)

lemma dyckRunMultiplicity_def (p : DyckWord) :
    dyckRunMultiplicity p = runBlocksProduct 0 (alternatingRunPairs p.toList) := rfl

@[simp]
lemma dyckRunMultiplicity_zero : dyckRunMultiplicity 0 = 1 := by
  rw [dyckRunMultiplicity_def, DyckWord.toList_eq_nil.mpr rfl, alternatingRunPairs_nil,
    runBlocksProduct_nil]

/-- Step-by-step height product along a list of `DyckStep`s starting from height `h`:
each `U` increments `h`, and each `D` multiplies by `h` and decrements `h`. -/
@[expose] def stepHeightProduct (h : ℕ) : List DyckStep → ℕ
  | [] => 1
  | DyckStep.U :: w => stepHeightProduct (h + 1) w
  | DyckStep.D :: w => h * stepHeightProduct (h - 1) w

lemma stepHeightProduct_def (h : ℕ) (w : List DyckStep) :
    stepHeightProduct h w = match w with
      | [] => 1
      | DyckStep.U :: w' => stepHeightProduct (h + 1) w'
      | DyckStep.D :: w' => h * stepHeightProduct (h - 1) w' := by
  cases w with
  | nil => rfl
  | cons s w' => cases s <;> rfl

@[simp]
lemma stepHeightProduct_nil (h : ℕ) : stepHeightProduct h [] = 1 := rfl

@[simp]
lemma stepHeightProduct_cons_U (h : ℕ) (w : List DyckStep) :
    stepHeightProduct h (DyckStep.U :: w) = stepHeightProduct (h + 1) w := rfl

@[simp]
lemma stepHeightProduct_cons_D (h : ℕ) (w : List DyckStep) :
    stepHeightProduct h (DyckStep.D :: w) = h * stepHeightProduct (h - 1) w := rfl

private lemma replicate_leadingRun_append_drop {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    List.replicate (w.leadingRun a) a ++ w.drop (w.leadingRun a) = w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    by_cases h : b = a
    · subst h; simp [List.replicate_succ, ih]
    · simp [List.leadingRun_cons_of_ne h]

private lemma stepHeightProduct_replicate_U_append (h l : ℕ) (w : List DyckStep) :
    stepHeightProduct h (List.replicate l DyckStep.U ++ w) = stepHeightProduct (h + l) w := by
  induction l generalizing h with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, List.cons_append, stepHeightProduct_cons_U, ih]
    rw [show h + 1 + l = h + (l + 1) by omega]

private lemma stepHeightProduct_replicate_D_append (h r : ℕ) (w : List DyckStep) :
    stepHeightProduct h (List.replicate r DyckStep.D ++ w) =
      h.descFactorial r * stepHeightProduct (h - r) w := by
  induction r generalizing h with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append, stepHeightProduct_cons_D, ih]
    cases h with
    | zero => simp
    | succ m =>
      rw [Nat.succ_sub_one, Nat.succ_descFactorial_succ, Nat.mul_assoc,
        show m - r = m + 1 - (r + 1) by omega]

/-- For every starting height `h` and step list `w`, the step-by-step height product coincides
with the run-block falling-factorial product `runBlocksProduct h (alternatingRunPairs w)`. -/
theorem stepHeightProduct_eq_runBlocksProduct (h : ℕ) (w : List DyckStep) :
    stepHeightProduct h w = runBlocksProduct h (alternatingRunPairs w) := by
  match w with
  | [] => simp
  | s :: w' =>
    let l := (s :: w').leadingRun DyckStep.U
    let w₁ := (s :: w').drop l
    let r := w₁.leadingRun DyckStep.D
    let w₂ := w₁.drop r
    have hpos : 0 < l + r := by
      cases s with
      | U => simp [l, List.leadingRun_cons]
      | D =>
        have hl : l = 0 := by simp [l, List.leadingRun_cons]
        simp [r, w₁, hl, List.leadingRun_cons]
    have hlt : w₂.length < (s :: w').length := by
      simp only [w₂, w₁, List.length_drop, List.length_cons]; omega
    have hdecomp :
        s :: w' = List.replicate l DyckStep.U ++ (List.replicate r DyckStep.D ++ w₂) := by
      conv_rhs =>
        rw [replicate_leadingRun_append_drop DyckStep.D w₁,
          replicate_leadingRun_append_drop DyckStep.U (s :: w')]
    rw [alternatingRunPairs_cons, runBlocksProduct_cons]
    conv_lhs => rw [hdecomp]
    rw [stepHeightProduct_replicate_U_append, stepHeightProduct_replicate_D_append,
      stepHeightProduct_eq_runBlocksProduct (h + l - r) w₂]
termination_by w.length

/-- The run multiplicity `dyckRunMultiplicity p` equals `stepHeightProduct 0 p.toList`. -/
theorem dyckRunMultiplicity_eq_stepHeightProduct (p : DyckWord) :
    dyckRunMultiplicity p = stepHeightProduct 0 p.toList := by
  rw [dyckRunMultiplicity_def, stepHeightProduct_eq_runBlocksProduct]

private lemma stepHeightProduct_append_eq (p : DyckWord) (w₁ w₂ : List DyckStep)
    (hw : w₁ ++ w₂ = p.toList) :
    stepHeightProduct (w₁.count DyckStep.U - w₁.count DyckStep.D) w₂ =
      ∏ j : Fin w₂.length,
        if w₂[j.1] = DyckStep.D then dyckPrefixHeight p.toList (w₁.length + j.1) else 1 := by
  induction w₂ generalizing w₁ with
  | nil => simp
  | cons s w₂ ih =>
    have htake : p.toList.take w₁.length = w₁ := by rw [← hw, List.take_left]
    have hle : w₁.count DyckStep.D ≤ w₁.count DyckStep.U := by
      have h := p.count_D_le_count_U w₁.length; rwa [htake] at h
    have hprod_eq : (∏ j : Fin (s :: w₂).length,
        if (s :: w₂)[j.1] = DyckStep.D then dyckPrefixHeight p.toList (w₁.length + j.1) else 1) =
        ∏ j : Fin (w₂.length + 1),
          if (s :: w₂)[j.1] = DyckStep.D then
            dyckPrefixHeight p.toList (w₁.length + j.1) else 1 :=
      Fintype.prod_equiv (finCongr List.length_cons) _ _ fun _ ↦ rfl
    rw [hprod_eq, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    have ih' := ih (w₁ ++ [s]) (by simpa [List.append_assoc] using hw)
    have hidx : ∀ j : Fin w₂.length, (w₁ ++ [s]).length + j.1 = w₁.length + (j.1 + 1) :=
      fun j ↦ by simp [Nat.add_assoc, Nat.add_comm 1 j.1]
    have hUD : (DyckStep.U == DyckStep.D) = false := rfl
    have hDU : (DyckStep.D == DyckStep.U) = false := rfl
    cases s with
    | U =>
      have hcount : (w₁ ++ [DyckStep.U]).count DyckStep.U -
          (w₁ ++ [DyckStep.U]).count DyckStep.D =
          (w₁.count DyckStep.U - w₁.count DyckStep.D) + 1 := by
        simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
          ↓reduceIte, hUD, Bool.false_eq_true, Nat.add_zero]
        omega
      rw [hcount] at ih'
      simp only [stepHeightProduct_cons_U, reduceCtorEq, ↓reduceIte, one_mul, ih']
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hidx j]
    | D =>
      have hcount : (w₁ ++ [DyckStep.D]).count DyckStep.U -
          (w₁ ++ [DyckStep.D]).count DyckStep.D =
          (w₁.count DyckStep.U - w₁.count DyckStep.D) - 1 := by
        simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
          ↓reduceIte, hDU, Bool.false_eq_true, Nat.add_zero]
        omega
      rw [hcount] at ih'
      have hh : dyckPrefixHeight p.toList w₁.length =
          w₁.count DyckStep.U - w₁.count DyckStep.D := by
        rw [dyckPrefixHeight_def, htake]
      simp only [stepHeightProduct_cons_D, ↓reduceIte, hh, ih']
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hidx j]

private lemma dyckPrefixHeight_pos_of_getElem_eq_D (p : DyckWord) {j : ℕ}
    (hj : j < p.toList.length) (hD : p.toList[j] = DyckStep.D) :
    0 < dyckPrefixHeight p.toList j := by
  have htake : p.toList.take (j + 1) = p.toList.take j ++ [DyckStep.D] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, hD]
  have hbal := p.count_D_le_count_U (j + 1)
  have hne : (DyckStep.D == DyckStep.U) = false := rfl
  rw [htake, List.count_append, List.count_append] at hbal
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte, hne,
    Bool.false_eq_true] at hbal
  rw [dyckPrefixHeight_def]
  omega

/-- Every Dyck word is realized by at least one ordered `2`-matching
(`1 ≤ dyckRunMultiplicity p`). -/
theorem one_le_dyckRunMultiplicity (p : DyckWord) : 1 ≤ dyckRunMultiplicity p := by
  rw [Nat.succ_le_iff, dyckRunMultiplicity_eq_stepHeightProduct]
  have hprod := stepHeightProduct_append_eq p [] p.toList rfl
  simp only [List.count_nil, Nat.sub_zero, List.length_nil, Nat.zero_add] at hprod
  rw [hprod]
  refine Finset.prod_pos fun j _ ↦ ?_
  split_ifs with hD
  · exact dyckPrefixHeight_pos_of_getElem_eq_D p j.isLt hD
  · exact Nat.one_pos

private lemma card_validPrefix {n : ℕ} (p : {p : DyckWord // p.semilength = n})
    (U_pos : Finset (Fin (2 * n))) (d : Fin n ↪o Fin (2 * n))
    (hU : ∀ k : ℕ, #(U_pos.filter (fun u ↦ u.1 < k)) = (p.1.toList.take k).count DyckStep.U)
    (hd : ∀ (m : ℕ) (hm : m < n), (p.1.toList.take (d ⟨m, hm⟩).1).count DyckStep.D = m) :
    ∀ (m : ℕ) (hm : m ≤ n),
      #(Finset.univ.filter fun f : Fin m → Fin (2 * n) ↦
          Function.Injective f ∧
            ∀ i : Fin m, f i ∈ U_pos ∧ f i < d ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) =
        ∏ i : Fin m, dyckPrefixHeight p.1.toList (d ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).1 := by
  intro m
  induction m with
  | zero =>
    intro hm
    have huniv :
        (Finset.univ.filter fun f : Fin 0 → Fin (2 * n) ↦
            Function.Injective f ∧
              ∀ i : Fin 0, f i ∈ U_pos ∧ f i < d ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩) =
          Finset.univ := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun a _ _ ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i⟩
    rw [huniv, Finset.card_univ, Fintype.card_unique, Fin.prod_univ_zero]
  | succ m ih =>
    intro hm'
    have hm : m ≤ n := Nat.le_of_succ_le hm'
    let S_next := Finset.univ.filter fun g : Fin (m + 1) → Fin (2 * n) ↦
      Function.Injective g ∧
        ∀ i : Fin (m + 1), g i ∈ U_pos ∧ g i < d ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩
    let S_prev := Finset.univ.filter fun f : Fin m → Fin (2 * n) ↦
      Function.Injective f ∧
        ∀ i : Fin m, f i ∈ U_pos ∧ f i < d ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
    have hmap : ∀ g ∈ S_next, Fin.init g ∈ S_prev := fun g hg ↦ by
      simp only [S_next, S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ⟨hg.1.comp (Fin.castSucc_injective m),
        fun i ↦ by simpa [Fin.init] using hg.2 i.castSucc⟩
    have hfib : ∀ f ∈ S_prev,
        #(S_next.filter fun g ↦ Fin.init g = f) = dyckPrefixHeight p.1.toList (d ⟨m, hm'⟩).1 := by
      intro f hf
      simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      let avail := U_pos.filter (fun u ↦ u.1 < (d ⟨m, hm'⟩).1) \ Finset.univ.image f
      have hbij : #(S_next.filter fun g ↦ Fin.init g = f) = #avail := by
        refine Finset.card_bij (fun g _ ↦ g (Fin.last m))
          (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ h ↦ ?_) (fun u hu ↦ ?_)
        · simp only [Finset.mem_filter, S_next, Finset.mem_univ, true_and] at hg
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨(hg.1.2 (Fin.last m)).1, Fin.lt_def.mp (hg.1.2 (Fin.last m)).2⟩, ?_⟩
          intro himg
          rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
          have heq : g i.castSucc = g (Fin.last m) := (congrFun hg.2 i).trans hi
          exact Fin.ne_of_lt i.castSucc_lt_last (hg.1.1 heq)
        · simp only [Finset.mem_filter] at hg₁ hg₂
          rw [← Fin.snoc_init_self g₁, ← Fin.snoc_init_self g₂, hg₁.2, hg₂.2, h]
        · refine ⟨Fin.snoc f u, ?_, by simp only [Fin.snoc_last]⟩
          simp only [avail, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image,
            Finset.mem_univ, true_and, not_exists] at hu
          simp only [Finset.mem_filter, S_next, Finset.mem_univ, true_and,
            Fin.init_snoc, and_true]
          refine ⟨Fin.snoc_injective_iff.mpr ⟨hf.1, fun ⟨i, hi⟩ ↦ hu.2 i hi⟩, fun i ↦ ?_⟩
          cases i using Fin.lastCases with
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact hf.2 i
          | last =>
            rw [Fin.snoc_last]
            exact ⟨hu.1.1, Fin.lt_def.mpr hu.1.2⟩
      have hsub : Finset.univ.image f ⊆ U_pos.filter (fun u ↦ u.1 < (d ⟨m, hm'⟩).1) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨(hf.2 i).1,
          Fin.lt_def.mp ((hf.2 i).2.trans (d.strictMono (Fin.lt_def.mpr i.isLt)))⟩
      have hcard_img : #(Finset.univ.image f) = m := by
        rw [Finset.card_image_of_injective _ hf.1, Finset.card_univ, Fintype.card_fin]
      rw [hbij, Finset.card_sdiff_of_subset hsub, hcard_img, hU, dyckPrefixHeight_def, hd m hm']
    calc #S_next
        = ∑ f ∈ S_prev, #(S_next.filter fun g ↦ Fin.init g = f) :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ = ∑ _f ∈ S_prev, dyckPrefixHeight p.1.toList (d ⟨m, hm'⟩).1 := Finset.sum_congr rfl hfib
      _ = #S_prev * dyckPrefixHeight p.1.toList (d ⟨m, hm'⟩).1 := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (∏ i : Fin m, dyckPrefixHeight p.1.toList (d ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩).1) *
            dyckPrefixHeight p.1.toList (d ⟨m, hm'⟩).1 := by rw [ih hm]
      _ = ∏ i : Fin (m + 1), dyckPrefixHeight p.1.toList
            (d ⟨i.1, Nat.lt_of_lt_of_le i.2 hm'⟩).1 := by rw [Fin.prod_univ_castSucc]; rfl

private lemma ofFn_stepAt {n : ℕ} (w : List DyckStep) (hlen : w.length = 2 * n) :
    List.ofFn (fun i : Fin (2 * n) ↦ w[i.1]'(by rw [hlen]; exact i.isLt)) = w := by
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp

private lemma matching_of_validPrefix {n : ℕ} (stepAt : Fin (2 * n) → DyckStep)
    (U_pos D_pos : Finset (Fin (2 * n)))
    (hU_def : U_pos = Finset.univ.filter fun i ↦ stepAt i = DyckStep.U)
    (hD_def : D_pos = Finset.univ.filter fun i ↦ stepAt i = DyckStep.D)
    (hcountU : #U_pos = n) (hcountD : #D_pos = n)
    (f : Fin n → Fin (2 * n)) (hf_inj : Function.Injective f)
    (hf_prop : ∀ i : Fin n, f i ∈ U_pos ∧ f i < D_pos.orderEmbOfFin hcountD i) :
    ∃ M : OrderedMatching 2 n,
      (∀ x : Fin (2 * n), M.dyckStep x = stepAt x) ∧
        ∀ i : Fin n, M.partner (D_pos.orderEmbOfFin hcountD i) = f i := by
  let d : Fin n ↪o Fin (2 * n) := D_pos.orderEmbOfFin hcountD
  let d_iso : Fin n ≃o D_pos := D_pos.orderIsoOfFin hcountD
  have hd_val : ∀ m : Fin n, d m = (d_iso m : Fin (2 * n)) := fun _ ↦ rfl
  let gU : Fin n → U_pos := fun i ↦ ⟨f i, (hf_prop i).1⟩
  let eU : Fin n ≃ U_pos :=
    Equiv.ofBijective gU ((Fintype.bijective_iff_injective_and_card gU).mpr
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h),
        by rw [Fintype.card_fin, Fintype.card_coe, hcountU]⟩)
  have hU_of_notD : ∀ {x}, x ∉ D_pos → x ∈ U_pos := fun {x} hx ↦ by
    rw [hD_def, Finset.mem_filter] at hx
    rw [hU_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      (stepAt x).dichotomy.resolve_right fun h ↦ hx ⟨Finset.mem_univ _, h⟩⟩
  have hdisj : ∀ {x}, x ∈ D_pos → x ∉ U_pos := fun {x} hxD hxU ↦ by
    rw [hD_def, Finset.mem_filter] at hxD
    rw [hU_def, Finset.mem_filter] at hxU
    have : DyckStep.D = DyckStep.U := hxD.2.symm.trans hxU.2; cases this
  let σ : Fin (2 * n) → Fin (2 * n) := fun x ↦
    if hx : x ∈ D_pos then f (d_iso.symm ⟨x, hx⟩) else d (eU.symm ⟨x, hU_of_notD hx⟩)
  have hσ_U : ∀ {x} (hx : x ∈ D_pos), σ x ∈ U_pos := fun hx ↦ by
    simp only [σ, dite_eq_left hx]; exact (hf_prop _).1
  have hσ_D : ∀ {x} (hx : x ∉ D_pos), σ x ∈ D_pos := fun hx ↦ by
    simp only [σ, dite_eq_right hx]; exact Finset.orderEmbOfFin_mem D_pos hcountD _
  have hinv : Function.Involutive σ := fun x ↦ by
    by_cases hx : x ∈ D_pos
    · have hnotD : σ x ∉ D_pos := fun h ↦ hdisj h (hσ_U hx)
      calc σ (σ x) = d (eU.symm ⟨σ x, hU_of_notD hnotD⟩) := dite_eq_right hnotD
        _ = d (eU.symm (eU (d_iso.symm ⟨x, hx⟩))) := by simp only [σ, dite_eq_left hx]; rfl
        _ = x := by
            rw [eU.symm_apply_apply, hd_val]
            exact congrArg Subtype.val (d_iso.apply_symm_apply _)
    · have hmemD : σ x ∈ D_pos := hσ_D hx
      calc σ (σ x) = f (d_iso.symm ⟨σ x, hmemD⟩) := dite_eq_left hmemD
        _ = f (d_iso.symm (d_iso (eU.symm ⟨x, hU_of_notD hx⟩))) := by
            simp only [σ, dite_eq_right hx]; rfl
        _ = x := by
            rw [d_iso.symm_apply_apply]
            exact congrArg Subtype.val (eU.apply_symm_apply _)
  have hne : ∀ x, σ x ≠ x := fun x h ↦ by
    by_cases hx : x ∈ D_pos
    · exact hdisj hx (h ▸ hσ_U hx)
    · exact hx (h ▸ hσ_D hx)
  let M := (equivPerfectMatching n).symm (TauCeti.PerfectMatching.ofInvolutive hinv hne)
  have hM_partner : ∀ x, M.partner x = σ x := fun x ↦ by
    rw [partner_equivPerfectMatching_symm, TauCeti.PerfectMatching.ofInvolutive_apply]
  refine ⟨M, fun x ↦ ?_, fun i ↦ ?_⟩
  · by_cases hx : x ∈ D_pos
    · have hstep : stepAt x = DyckStep.D := by rw [hD_def, Finset.mem_filter] at hx; exact hx.2
      rw [hstep, dyckStep_eq_D_iff, hM_partner]; simp only [σ, dite_eq_left hx]
      have hlt := (hf_prop (d_iso.symm ⟨x, hx⟩)).2
      have hdeq : d (d_iso.symm ⟨x, hx⟩) = x := by
        rw [hd_val]; exact congrArg Subtype.val (d_iso.apply_symm_apply ⟨x, hx⟩)
      rwa [hdeq] at hlt
    · have hxU : x ∈ U_pos := hU_of_notD hx
      have hstep : stepAt x = DyckStep.U := by rw [hU_def, Finset.mem_filter] at hxU; exact hxU.2
      rw [hstep, dyckStep_eq_U_iff, hM_partner]; simp only [σ, dite_eq_right hx]
      have hlt := (hf_prop (eU.symm ⟨x, hxU⟩)).2
      have hfeq : f (eU.symm ⟨x, hxU⟩) = x := congrArg Subtype.val (eU.apply_symm_apply ⟨x, hxU⟩)
      rwa [hfeq] at hlt
  · have hmemD : d i ∈ D_pos := Finset.orderEmbOfFin_mem D_pos hcountD i
    rw [hM_partner]
    change (if hx : d i ∈ D_pos then f (d_iso.symm ⟨d i, hx⟩) else _) = f i
    rw [dite_eq_left hmemD]
    have hdeq : (⟨d i, hmemD⟩ : D_pos) = d_iso i := rfl
    rw [hdeq, d_iso.symm_apply_apply]

/-- The number of ordered `2`-matchings with Dyck trace `p` equals `dyckRunMultiplicity p`. -/
theorem card_matching_with_dyckTrace_eq {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    #(Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.dyckTrace = p.1) =
      dyckRunMultiplicity p.1 := by
  have hlen : p.1.toList.length = 2 * n := by rw [← p.1.two_mul_semilength_eq_length, p.2]
  let stepAt : Fin (2 * n) → DyckStep := fun i ↦ p.1.toList[i.1]'(by rw [hlen]; exact i.isLt)
  have hl : List.ofFn stepAt = p.1.toList := ofFn_stepAt p.1.toList hlen
  let U_pos : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ stepAt i = DyckStep.U
  let D_pos : Finset (Fin (2 * n)) := Finset.univ.filter fun i ↦ stepAt i = DyckStep.D
  have hcountU : #U_pos = n := by
    have h := count_ofFn stepAt DyckStep.U; rw [hl] at h
    change p.1.semilength = #U_pos at h; omega
  have hcountD : #D_pos = n := by
    have h := count_ofFn stepAt DyckStep.D
    rw [hl, ← p.1.semilength_eq_count_D, p.2] at h; exact h.symm
  let d : Fin n ↪o Fin (2 * n) := D_pos.orderEmbOfFin hcountD
  let d_iso : Fin n ≃o D_pos := D_pos.orderIsoOfFin hcountD
  have hd_val : ∀ m : Fin n, d m = (d_iso m : Fin (2 * n)) := fun _ ↦ rfl
  let S := Finset.univ.filter fun f : Fin n → Fin (2 * n) ↦
    Function.Injective f ∧ ∀ i : Fin n, f i ∈ U_pos ∧ f i < d i
  have htr_of : ∀ {M : OrderedMatching 2 n}, M.dyckTrace = p.1 →
      ∀ x : Fin (2 * n), M.dyckStep x = stepAt x := fun {M} hM x ↦ by
    have hx := congrArg (fun w : List DyckStep ↦ w[x.1]?) (dyckTrace_eq_iff.mp hM)
    have h1 : (List.ofFn M.dyckStep)[x.1]? = some (M.dyckStep x) := by simp
    have h2 : p.1.toList[x.1]? = some (stepAt x) :=
      List.getElem?_eq_getElem (by rw [hlen]; exact x.isLt)
    rw [h1, h2, Option.some.injEq] at hx; exact hx
  have hS_bij : #(Finset.univ.filter fun M : OrderedMatching 2 n ↦ M.dyckTrace = p.1) = #S := by
    refine Finset.card_bij (fun M _ i ↦ M.partner (d i))
      (fun M hM ↦ ?_) (fun M₁ hM₁ M₂ hM₂ h ↦ ?_) (fun f hf ↦ ?_)
    · have htr := htr_of (Finset.mem_filter.mp hM).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i₁ i₂ hi ↦ d.injective (M.partner_injective hi), fun i ↦ ?_⟩
      have hMD : M.dyckStep (d i) = DyckStep.D :=
        (htr (d i)).trans (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem D_pos hcountD i)).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (htr _).symm.trans (M.dyckStep_partner_of_eq_D hMD)⟩, (dyckStep_eq_D_iff M (d i)).mp hMD⟩
    · have htr₁ := htr_of (Finset.mem_filter.mp hM₁).2
      have hs : ∀ x ∉ (D_pos : Set (Fin (2 * n))),
          M₁.partner x ∈ (D_pos : Set (Fin (2 * n))) := fun x hx ↦ by
        simp only [Finset.mem_coe, D_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (htr₁ _).symm.trans (M₁.dyckStep_partner_of_eq_U
          ((htr₁ x).trans ((stepAt x).dichotomy.resolve_right hx)))
      have heqOn : Set.EqOn (equivPerfectMatching n M₁).val (equivPerfectMatching n M₂).val
          (D_pos : Set (Fin (2 * n))) := fun x hx ↦ by
        have hx' : x ∈ D_pos := hx
        have hdi : d (d_iso.symm ⟨x, hx'⟩) = x := by
          rw [hd_val]; exact congrArg Subtype.val (d_iso.apply_symm_apply ⟨x, hx'⟩)
        rw [← M₁.partner_def, ← M₂.partner_def, ← hdi]
        exact congrFun h (d_iso.symm ⟨x, hx'⟩)
      exact (equivPerfectMatching n).injective (TauCeti.PerfectMatching.ext_of_eqOn hs heqOn)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      obtain ⟨M, hM_step, hM_eq⟩ :=
        matching_of_validPrefix stepAt U_pos D_pos rfl rfl hcountU hcountD f hf.1 hf.2
      have hM_trace : M.dyckTrace = p.1 := by
        rw [dyckTrace_eq_iff, ← hl]; exact congrArg List.ofFn (funext hM_step)
      exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_trace⟩, funext hM_eq⟩
  have hU_pref : ∀ k : ℕ, #(U_pos.filter (fun u ↦ u.1 < k)) =
      (p.1.toList.take k).count DyckStep.U := fun k ↦ by
    have h1 : U_pos.filter (fun u ↦ u.1 < k) =
        (prefixFinset (2 * n) k).filter (fun u ↦ stepAt u = DyckStep.U) := by
      ext u; simp [U_pos, mem_prefixFinset, and_comm]
    rw [h1, ← count_take_ofFn, hl]
  have hd_pref : ∀ (m : ℕ) (hm : m < n),
      (p.1.toList.take (d ⟨m, hm⟩).1).count DyckStep.D = m := fun m hm ↦ by
    rw [← hl, count_take_ofFn]
    conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (j : Fin m) _ ↦ d ⟨j.1, lt_trans j.isLt hm⟩)
      (fun j _ ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj (d.injective h))) (fun i hi ↦ ?_)
    · rw [Finset.mem_filter, mem_prefixFinset]
      exact ⟨Fin.lt_def.mp (d.strictMono (Fin.lt_def.mpr j.isLt)),
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem D_pos hcountD _)).2⟩
    · rw [Finset.mem_filter, mem_prefixFinset] at hi
      have hiD : i ∈ D_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩
      have hlt : d_iso.symm ⟨i, hiD⟩ < ⟨m, hm⟩ := by
        rw [← d_iso.lt_iff_lt]
        change (d_iso (d_iso.symm ⟨i, hiD⟩) : Fin (2 * n)) < d ⟨m, hm⟩
        rw [congrArg Subtype.val (d_iso.apply_symm_apply ⟨i, hiD⟩)]
        exact Fin.lt_def.mpr hi.1
      refine ⟨⟨(d_iso.symm ⟨i, hiD⟩).1, hlt⟩, Finset.mem_univ _, ?_⟩
      change d (d_iso.symm ⟨i, hiD⟩) = i
      rw [hd_val]; exact congrArg Subtype.val (d_iso.apply_symm_apply ⟨i, hiD⟩)
  have hS_card := card_validPrefix p U_pos d hU_pref hd_pref n le_rfl
  rw [hS_bij, hS_card, dyckRunMultiplicity_eq_stepHeightProduct]
  have hprod := stepHeightProduct_append_eq p.1 [] p.1.toList rfl
  simp only [List.count_nil, Nat.sub_zero, List.length_nil, Nat.zero_add] at hprod
  rw [hprod]
  symm
  calc ∏ j : Fin p.1.toList.length,
        (if p.1.toList[j.1] = DyckStep.D then dyckPrefixHeight p.1.toList j.1 else 1)
      = ∏ i : Fin (2 * n),
          (if stepAt i = DyckStep.D then dyckPrefixHeight p.1.toList i.1 else 1) :=
        Fintype.prod_equiv (finCongr hlen) _ _ fun j ↦ by simp [stepAt]
    _ = ∏ i ∈ D_pos, dyckPrefixHeight p.1.toList i.1 := by rw [← Finset.prod_filter]
    _ = ∏ i : Fin n, dyckPrefixHeight p.1.toList (d i).1 := by
        symm
        refine Finset.prod_bij (fun i _ ↦ d i)
          (fun i _ ↦ Finset.orderEmbOfFin_mem D_pos hcountD i)
          (fun _ _ _ _ h ↦ d.injective h)
          (fun x hx ↦ ⟨d_iso.symm ⟨x, hx⟩, Finset.mem_univ _, by
            rw [hd_val]; exact congrArg Subtype.val (d_iso.apply_symm_apply ⟨x, hx⟩)⟩)
          (fun _ _ ↦ rfl)

end RunMultiplicity

/-! ### 4. Benchmark `ABCCDBDA` (Multiplicity `18`) -/

section BenchmarkABCCDBDA

/-- Benchmark ordered `2`-matching of size `4` corresponding to `ABCCDBDA`
(`{{0, 7}, {1, 5}, {2, 3}, {4, 6}}`). -/
@[expose] def exampleMatchingD : OrderedMatching 2 4 :=
  mkExampleMatching 2 4 (by omega) {{0, 7}, {1, 5}, {2, 3}, {4, 6}}
    (by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he; · decide
      rcases Finset.mem_insert.mp he with rfl | he; · decide
      rcases Finset.mem_insert.mp he with rfl | he; · decide
      rw [Finset.mem_singleton.mp he]; decide)
    (by
      intro e₁ he₁ e₂ he₂ hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide)
    (by
      ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
      fin_cases x <;>
        first
        | exact ⟨{0, 7}, by simp, by decide⟩
        | exact ⟨{1, 5}, by simp, by decide⟩
        | exact ⟨{2, 3}, by simp, by decide⟩
        | exact ⟨{4, 6}, by simp, by decide⟩)

lemma exampleMatchingD_parts :
    exampleMatchingD.parts = {{0, 7}, {1, 5}, {2, 3}, {4, 6}} := rfl

private lemma partner_eq_of_mem_parts {n : ℕ} {M : OrderedMatching 2 n} {a b : Fin (2 * n)}
    (hab : a ≠ b) (he : ({a, b} : Finset (Fin (2 * n))) ∈ M.parts) : M.partner a = b := by
  have hpart : M.toFinpartition.part a = {a, b} := M.toFinpartition.part_eq_of_mem he (by simp)
  rw [M.part_eq_pair a] at hpart
  have hb : b ∈ ({a, M.partner a} : Finset (Fin (2 * n))) := hpart ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  exact (hb.resolve_left hab.symm).symm

/-- The Dyck trace of `exampleMatchingD` (`ABCCDBDA`) is `[U, U, U, D, U, D, D, D]`. -/
theorem exampleMatchingD_dyckTrace :
    exampleMatchingD.dyckTrace.toList =
      [DyckStep.U, DyckStep.U, DyckStep.U, DyckStep.D,
        DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D] := by
  have hstep : ∀ a b : Fin 8, a < b →
      ({a, b} : Finset (Fin 8)) ∈ exampleMatchingD.parts →
      exampleMatchingD.dyckStep a = DyckStep.U ∧
        exampleMatchingD.dyckStep b = DyckStep.D := fun a b hab he ↦ by
    have hp := partner_eq_of_mem_parts hab.ne he
    have hp' : exampleMatchingD.partner b = a := by rw [← hp, exampleMatchingD.partner_partner]
    exact ⟨(dyckStep_eq_U_iff _ _).mpr (hp ▸ hab), (dyckStep_eq_D_iff _ _).mpr (hp' ▸ hab)⟩
  have s07 := hstep 0 7 (by decide) (by rw [exampleMatchingD_parts]; simp)
  have s15 := hstep 1 5 (by decide) (by rw [exampleMatchingD_parts]; simp)
  have s23 := hstep 2 3 (by decide) (by rw [exampleMatchingD_parts]; simp)
  have s46 := hstep 4 6 (by decide) (by rw [exampleMatchingD_parts]; simp)
  rw [toList_dyckTrace, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ,
    List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp [s07.1, s07.2, s15.1, s15.2, s23.1, s23.2, s46.1, s46.2]

/-- The alternating run-length decomposition of `exampleMatchingD`'s Dyck trace is
`[(3, 1), (1, 3)]`. -/
theorem exampleMatchingD_alternatingRunPairs :
    alternatingRunPairs exampleMatchingD.dyckTrace.toList = [(3, 1), (1, 3)] := by
  rw [exampleMatchingD_dyckTrace]
  rw [alternatingRunPairs_cons]; dsimp only
  simp only [List.leadingRun_cons, ↓reduceIte, reduceCtorEq, zero_add,
    List.drop_succ_cons, List.drop_zero]
  rw [alternatingRunPairs_cons]; dsimp only
  simp only [List.leadingRun_cons, List.leadingRun_nil, ↓reduceIte, reduceCtorEq, zero_add,
    List.drop_succ_cons, List.drop_zero, List.drop_nil, alternatingRunPairs_nil]

/-- The run-product multiplicity of `exampleMatchingD.dyckTrace` is `(3)_1 * (3)_3 = 18`. -/
theorem exampleMatchingD_dyckRunMultiplicity :
    dyckRunMultiplicity exampleMatchingD.dyckTrace = 18 := by
  rw [dyckRunMultiplicity_def, exampleMatchingD_alternatingRunPairs, runBlocksProduct_cons,
    runBlocksProduct_cons, runBlocksProduct_nil]
  decide

/-- Exactly `18` ordered `2`-matchings of size `4` share the Dyck trace of `ABCCDBDA`. -/
theorem exampleMatchingD_dyckTrace_count :
    #(Finset.univ.filter fun M : OrderedMatching 2 4 ↦
        M.dyckTrace = exampleMatchingD.dyckTrace) = 18 := by
  rw [card_matching_with_dyckTrace_eq ⟨exampleMatchingD.dyckTrace, semilength_dyckTrace _⟩,
    exampleMatchingD_dyckRunMultiplicity]

/-- The sock number of `exampleMatchingD` (`ABCCDBDA`) equals `3`, matching the height of its Dyck
trace `UUUDUDDD`. -/
theorem exampleMatchingD_sockNumber : exampleMatchingD.sockNumber = 3 := by
  rw [sockNumber_eq_dyckHeight, dyckHeight_def, exampleMatchingD_dyckTrace]
  decide

end BenchmarkABCCDBDA

end OrderedMatching

end Papers.arxiv_2402_02223
