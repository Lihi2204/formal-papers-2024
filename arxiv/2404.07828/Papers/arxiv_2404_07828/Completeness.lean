module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07828.DiagClifford
public import Papers.arxiv_2404_07828.ReedMullerIndicator
public import Papers.arxiv_2404_07828.SpiderNestSep

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Diagonal Completeness of `Clifford + (S4)` (Theorem 3.4)

This module proves the main completeness theorem of Section 3 of Kissinger and van de Wetering
(`arXiv:2404.07828`) unconditionally under standard Lean axioms:

* **Monomial spider-nest elimination (`CliffordS4Eq.phaseGadgetDiag_monomial_eq_id`)**: every
  Reed–Muller monomial `x^S` of degree `S.card ≤ n - 4` is realized by `monomialMatrix S`
  (`indicatorPoly_monomialMatrix`) and its `π / 4` phase-gadget diagram equals `id n` in
  `CliffordS4Eq`.
* **Theorem 3.4 (`thm:diag-complete`)**: `CliffordS4Eq` is complete for all `π / 4` phase-gadget
  diagrams (`CliffordS4Eq.phaseGadgetDiag_eq_id_iff`, `CliffordS4Eq.phaseGadgetDiag_eq_iff`,
  `CliffordS4Eq.phaseGadgetDiag_complete`).
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

namespace ZXDiagram

/-! ### 1. Monomial matrices and arbitrary-subset spider-nest elimination -/

/-- Underlying map placing elements of `S : Finset (Fin n)` into the first `S.card` coordinates
and elements of `Sᶜ` into the remaining `n - S.card` coordinates. -/
private noncomputable def subsetEquivFun {n : ℕ} (S : Finset (Fin n)) :
    Fin (S.card + (n - S.card)) → Fin n :=
  let hcardC : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  Fin.addCases (fun i ↦ ((S.orderIsoOfFin rfl).toEquiv i).1)
    (fun j ↦ ((Sᶜ.orderIsoOfFin hcardC).toEquiv j).1)

private theorem subsetEquivFun_bijective {n : ℕ} (S : Finset (Fin n)) :
    Function.Bijective (subsetEquivFun S) := by
  have hcardC : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  let eS : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  let eC : Fin (n - S.card) ≃ (Sᶜ : Finset (Fin n)) := (Sᶜ.orderIsoOfFin hcardC).toEquiv
  refine ⟨?_, ?_⟩
  · intro a b hab
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b)
      (fun j₁ ↦ Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) b) a hab
    · intro h; simp only [subsetEquivFun, Fin.addCases_left] at h
      congr 1; exact eS.injective (Subtype.ext h)
    · intro h; simp only [subsetEquivFun, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd ((eS i₁).2) (Finset.mem_compl.mp (h ▸ (eC j₂).2))
    · intro h; simp only [subsetEquivFun, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd ((eS i₂).2) (Finset.mem_compl.mp (h.symm ▸ (eC j₁).2))
    · intro h; simp only [subsetEquivFun, Fin.addCases_right] at h
      congr 1; exact eC.injective (Subtype.ext h)
  · intro x
    by_cases hx : x ∈ S
    · refine ⟨Fin.castAdd (n - S.card) (eS.symm ⟨x, hx⟩), ?_⟩
      simp only [subsetEquivFun, Fin.addCases_left]
      exact congrArg Subtype.val (eS.apply_symm_apply ⟨x, hx⟩)
    · refine ⟨Fin.natAdd S.card (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩), ?_⟩
      simp only [subsetEquivFun, Fin.addCases_right]
      exact congrArg Subtype.val (eC.apply_symm_apply ⟨x, Finset.mem_compl.mpr hx⟩)

private noncomputable def subsetEquiv {n : ℕ} (S : Finset (Fin n)) :
    Fin (S.card + (n - S.card)) ≃ Fin n :=
  Equiv.ofBijective (subsetEquivFun S) (subsetEquivFun_bijective S)

private theorem subsetEquiv_castAdd_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    subsetEquiv S (Fin.castAdd (n - S.card) i) ∈ S := by
  simp only [subsetEquiv, Equiv.ofBijective_apply, subsetEquivFun, Fin.addCases_left]
  exact ((S.orderIsoOfFin rfl).toEquiv i).2

private theorem subsetEquiv_natAdd_notMem {n : ℕ} (S : Finset (Fin n)) (j : Fin (n - S.card)) :
    subsetEquiv S (Fin.natAdd S.card j) ∉ S := by
  simp only [subsetEquiv, Equiv.ofBijective_apply, subsetEquivFun, Fin.addCases_right]
  have hcardC : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  exact Finset.mem_compl.mp ((Sᶜ.orderIsoOfFin hcardC).toEquiv j).2

/-- The `2^(n - |S|) × n` phase-gadget matrix whose rows are all bitstrings equal to `1` on `S`,
corresponding to the Reed–Muller monomial `x^S` (Section 3). -/
noncomputable def monomialMatrix {n : ℕ} (S : Finset (Fin n)) :
    Matrix (Fin (2 ^ (n - S.card))) (Fin n) (ZMod 2) :=
  hstack (onesMatrix (2 ^ (n - S.card)) S.card) (bitstringMatrix (n - S.card)) *
    permMatrix (subsetEquiv S).symm

private theorem mul_permMatrix_apply {k m n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (e : Fin m ≃ Fin n) (r : Fin k) (j : Fin m) :
    (M * permMatrix e) r j = M r (e j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j)]
  · simp [permMatrix_apply]
  · intro a _ ha; simp [permMatrix_apply, Ne.symm ha]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem bitstringMatrix_bijective (m : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ m) ↦ bitstringMatrix m r) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro r₁ r₂ h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · have hk' := congrFun h ⟨k, hk⟩
    simp only [bitstringMatrix_apply] at hk'
    cases h1 : Nat.testBit r₁.val k <;> cases h2 : Nat.testBit r₂.val k <;>
      simp_all
  · have hlt1 : r₁.val < 2 ^ k :=
      lt_of_lt_of_le r₁.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hlt2 : r₂.val < 2 ^ k :=
      lt_of_lt_of_le r₂.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

/-- The indicator polynomial of `monomialMatrix S` is exactly `subsetMonomial S` (`x^S`). -/
theorem indicatorPoly_monomialMatrix {n : ℕ} (S : Finset (Fin n)) :
    indicatorPoly (monomialMatrix S) = subsetMonomial S := by
  classical
  ext b
  rw [indicatorPoly_apply, subsetMonomial_apply]
  by_cases hb : ∀ j ∈ S, b j = 1
  · have hprod1 : (∏ j ∈ S, b j) = 1 := Finset.prod_eq_one hb
    rw [hprod1]
    let vC : Fin (n - S.card) → ZMod 2 := fun t ↦ b (subsetEquiv S (Fin.natAdd S.card t))
    obtain ⟨r₀, hr₀⟩ := (bitstringMatrix_bijective (n - S.card)).2 vC
    have hmatch : ∀ r : Fin (2 ^ (n - S.card)), monomialMatrix S r = b ↔ r = r₀ := by
      intro r
      constructor
      · intro hreq
        apply (bitstringMatrix_bijective (n - S.card)).1
        rw [hr₀]
        ext t
        have hj := congrFun hreq (subsetEquiv S (Fin.natAdd S.card t))
        rw [monomialMatrix, mul_permMatrix_apply, Equiv.symm_apply_apply] at hj
        simpa [vC] using hj
      · rintro rfl
        ext j
        rw [monomialMatrix, mul_permMatrix_apply]
        have heq := Equiv.apply_symm_apply (subsetEquiv S) j
        refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) ((subsetEquiv S).symm j) heq
        · intro hj
          have hmem : j ∈ S := hj ▸ subsetEquiv_castAdd_mem S i
          simp [hb j hmem]
        · intro hj
          have ht : bitstringMatrix (n - S.card) r t = vC t := congrFun hr₀ t
          simp only [hstack_natAdd]
          rw [ht]
          simp [vC, hj]
    have hfilt : (Finset.univ.filter fun r : Fin (2 ^ (n - S.card)) ↦ monomialMatrix S r = b) =
        {r₀} := by
      ext r; simp [hmatch r]
    rw [hfilt, Finset.card_singleton]; rfl
  · push Not at hb
    rcases hb with ⟨j₀, hj₀, hne⟩
    have hj0_zero : b j₀ = 0 := by
      generalize b j₀ = v at hne
      fin_cases v
      · rfl
      · exact absurd rfl hne
    have hprod0 : (∏ j ∈ S, b j) = 0 := Finset.prod_eq_zero hj₀ hj0_zero
    rw [hprod0]
    have hfilt : (Finset.univ.filter fun r : Fin (2 ^ (n - S.card)) ↦ monomialMatrix S r = b) =
        ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hreq
      have hj := congrFun hreq j₀
      rw [monomialMatrix, mul_permMatrix_apply] at hj
      have heq := Equiv.apply_symm_apply (subsetEquiv S) j₀
      refine Fin.addCases (fun i ↦ ?_) (fun t ↦ ?_) ((subsetEquiv S).symm j₀) heq hj
      · intro _ h1
        simp only [hstack_castAdd, onesMatrix_apply, hj0_zero] at h1
        exact absurd h1 (by decide)
      · intro hnot _
        exact absurd (hnot ▸ hj₀) (subsetEquiv_natAdd_notMem S t)
    rw [hfilt, Finset.card_empty]; rfl

/-- **Monomial spider-nest elimination (arbitrary subset `S`, Section 3)**:
for every subset `S : Finset (Fin n)` with `S.card + 4 ≤ n` (i.e. degree `≤ n - 4`),
`phaseGadgetDiag (monomialMatrix S) (π / 4) ≈ id n` in `CliffordS4Eq`. -/
theorem CliffordS4Eq.phaseGadgetDiag_monomial_eq_id {n : ℕ} (S : Finset (Fin n))
    (hS : S.card + 4 ≤ n) :
    CliffordS4Eq (phaseGadgetDiag (monomialMatrix S) (π / 4)) (id n) := by
  let e : Fin n ≃ Fin (S.card + (n - S.card)) := (subsetEquiv S).symm
  let B := hstack (onesMatrix (2 ^ (n - S.card)) S.card) (bitstringMatrix (n - S.card))
  have hB : CliffordS4Eq (phaseGadgetDiag B (π / 4)) (id (S.card + (n - S.card))) :=
    CliffordS4Eq.phaseGadgetDiag_monomialBlock_eq_id S.card (by omega)
  change CliffordS4Eq (phaseGadgetDiag (B * permMatrix e) (π / 4)) (id n)
  refine CliffordS4Eq.trans
    (CliffordS4Eq.ofClifford (CliffordZXEq.symm (CliffordZXEq.id_comp _))) ?_
  refine CliffordS4Eq.trans (CliffordS4Eq.ofClifford (CliffordZXEq.comp_cong
    (CliffordZXEq.symm (CliffordZXEq.wire_inv_left e)) (CliffordZXEq.refl _))) ?_
  refine CliffordS4Eq.trans (CliffordS4Eq.ofClifford
    (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _))) ?_
  refine CliffordS4Eq.trans (CliffordS4Eq.ofClifford (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_comp_wire B e (π / 4))))) ?_
  refine CliffordS4Eq.trans (CliffordS4Eq.comp_cong (CliffordS4Eq.refl _)
    (CliffordS4Eq.comp_cong hB (CliffordS4Eq.refl _))) ?_
  refine CliffordS4Eq.trans (CliffordS4Eq.ofClifford (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
    (CliffordZXEq.id_comp _))) ?_
  exact CliffordS4Eq.ofClifford (CliffordZXEq.wire_inv_left e)

/-! ### 2. List-row indicator helpers and Theorem 3.4 (`thm:diag-complete`) -/

private theorem indicatorPoly_listMatrix_apply {n : ℕ} (L : List (Fin n → ZMod 2))
    (b : Fin n → ZMod 2) :
    indicatorPoly (listMatrix L) b = (L.count b : ZMod 2) := by
  have hcount : ∀ xs : List (Fin n → ZMod 2),
      (∑ i : Fin xs.length, if xs[i.val] = b then (1 : ℕ) else 0) = xs.count b := by
    intro xs
    induction xs with
    | nil => simp
    | cons v xs ih =>
      rw [List.count_cons]
      change (∑ i : Fin (xs.length + 1), if (v :: xs)[i.val] = b then (1 : ℕ) else 0) = _
      rw [Fin.sum_univ_succ]
      change (if v = b then 1 else 0) + (∑ i : Fin xs.length, if xs[i.val] = b then 1 else 0) = _
      rw [ih]
      by_cases hvb : v = b
      · subst hvb; simp [add_comm]
      · simp [hvb]
  classical
  rw [indicatorPoly_apply]
  congr 1
  rw [Finset.card_filter, ← hcount L]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : listMatrix L i = L[i.val] := by ext j; rfl
  by_cases h : L[i.val] = b <;> simp [hi, h]

private theorem indicatorPoly_listMatrix_append {n : ℕ} (L₁ L₂ : List (Fin n → ZMod 2)) :
    indicatorPoly (listMatrix (L₁ ++ L₂)) =
      indicatorPoly (listMatrix L₁) + indicatorPoly (listMatrix L₂) := by
  ext b
  simp only [Pi.add_apply, indicatorPoly_listMatrix_apply, List.count_append, Nat.cast_add]

private theorem indicatorPoly_listMatrix_ofFn {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    indicatorPoly (listMatrix (List.ofFn (fun r : Fin k ↦ M r))) = indicatorPoly M := by
  classical
  ext b
  rw [indicatorPoly_apply, indicatorPoly_apply]
  congr 1
  have hlen : (List.ofFn (fun r : Fin k ↦ M r)).length = k := List.length_ofFn
  refine Finset.card_bij (fun i _ ↦ (finCongr hlen) i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hi.2]
    ext j
    change M ((finCongr hlen) i) j = (List.ofFn (fun r : Fin k ↦ M r))[i.val] j
    rw [List.getElem_ofFn]; rfl
  · intro i₁ _ i₂ _ h
    exact (finCongr hlen).injective h
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨(finCongr hlen).symm r, ?_, Equiv.apply_symm_apply _ _⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hr.2]
    ext j
    change (List.ofFn (fun a : Fin k ↦ M a))[r.val] j = M r j
    rw [List.getElem_ofFn]

private theorem exists_halfList_of_indicatorPoly_eq_zero {n : ℕ} (L : List (Fin n → ZMod 2))
    (h0 : indicatorPoly (listMatrix L) = 0) :
    ∃ H : List (Fin n → ZMod 2), L.Perm (H ++ H) := by
  have heven : ∀ b : Fin n → ZMod 2, 2 ∣ L.count b := by
    intro b
    have hb : (L.count b : ZMod 2) = 0 := by
      rw [← indicatorPoly_listMatrix_apply, h0]; rfl
    exact (ZMod.natCast_eq_zero_iff (L.count b) 2).mp hb
  let H : List (Fin n → ZMod 2) :=
    (Finset.univ : Finset (Fin n → ZMod 2)).toList.flatMap fun v ↦ List.replicate (L.count v / 2) v
  refine ⟨H, List.perm_iff_count.mpr fun b ↦ ?_⟩
  rw [List.count_append]
  have hcountH : H.count b = L.count b / 2 := by
    have hmem : b ∈ (Finset.univ : Finset (Fin n → ZMod 2)).toList :=
      Finset.mem_toList.mpr (Finset.mem_univ b)
    have hnodup : (Finset.univ : Finset (Fin n → ZMod 2)).toList.Nodup := Finset.nodup_toList _
    have hflat : ∀ (xs : List (Fin n → ZMod 2)), xs.Nodup →
        (xs.flatMap fun v ↦ List.replicate (L.count v / 2) v).count b =
          if b ∈ xs then L.count b / 2 else 0 := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons a xs ih =>
        intro hnd
        rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
        rw [List.flatMap_cons, List.count_append, ih hnd', List.count_replicate]
        by_cases hab : a = b
        · subst hab; simp [ha]
        · have hne : b ≠ a := Ne.symm hab
          simp [hne, beq_false_of_ne hab]
    rw [hflat _ hnodup]
    simp [hmem]
  rw [hcountH]
  rcases heven b with ⟨q, hq⟩
  omega

private theorem monomialList_properties {n : ℕ} (Ls : List (Finset (Fin n)))
    (hLs : ∀ S ∈ Ls, S.card + 4 ≤ n) :
    CliffordS4Eq
      (phaseGadgetDiag (listMatrix (Ls.flatMap fun S ↦ List.ofFn (monomialMatrix S))) (π / 4))
      (id n) ∧
    indicatorPoly (listMatrix (Ls.flatMap fun S ↦ List.ofFn (monomialMatrix S))) =
      (Ls.map subsetMonomial).sum := by
  induction Ls with
  | nil =>
    refine ⟨CliffordS4Eq.ofClifford (CliffordZXEq.phaseGadgetDiag_listMatrix_nil n (π / 4)), ?_⟩
    ext b; rw [List.flatMap_nil, indicatorPoly_listMatrix_apply]; simp
  | cons S Ls ih =>
    have hS : S.card + 4 ≤ n := hLs S List.mem_cons_self
    rcases ih (fun T hT ↦ hLs T (List.mem_cons_of_mem S hT)) with ⟨hdiag, hind⟩
    rw [List.flatMap_cons, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_⟩
    · refine CliffordS4Eq.trans
        (CliffordS4Eq.ofClifford (CliffordZXEq.phaseGadgetDiag_listMatrix_append _ _ (π / 4))) ?_
      refine CliffordS4Eq.trans (CliffordS4Eq.comp_cong
        (CliffordS4Eq.trans (CliffordS4Eq.ofClifford
          (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_eq_listMatrix (monomialMatrix S)
            (π / 4))))
          (CliffordS4Eq.phaseGadgetDiag_monomial_eq_id S hS)) hdiag) ?_
      exact CliffordS4Eq.ofClifford (CliffordZXEq.id_comp _)
    · rw [indicatorPoly_listMatrix_append, hind, indicatorPoly_listMatrix_ofFn,
        indicatorPoly_monomialMatrix]

private theorem CliffordZXEq.phaseGadgetDiag_repeatRows {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) (α : ℝ) :
    CliffordZXEq (phaseGadgetDiag (listMatrix ((List.replicate m (List.ofFn M)).flatten)) α)
      (phaseGadgetDiag M ((m : ℝ) * α)) := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, Nat.cast_zero, zero_mul]
    exact CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_nil n α)
      (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_zeroAngle M))
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, Nat.cast_add, Nat.cast_one]
    refine CliffordZXEq.trans
      (CliffordZXEq.phaseGadgetDiag_listMatrix_append (List.ofFn M) _ α) ?_
    refine CliffordZXEq.trans (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_eq_listMatrix M α)) ih) ?_
    refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_fusion M α ((m : ℝ) * α)) ?_
    have hring : α + (m : ℝ) * α = ((m : ℝ) + 1) * α := by ring
    rw [hring]
    exact CliffordZXEq.refl _

/-- **Theorem 3.4 (`thm:diag-complete`, identity form)**:
a `π / 4` phase-gadget diagram `phaseGadgetDiag M (π / 4)` is provably equal to `id n` in
`CliffordS4Eq` if and only if its diagonal unitary `phaseGadgetUnitary M` equals `1`. -/
theorem CliffordS4Eq.phaseGadgetDiag_eq_id_iff {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    CliffordS4Eq (phaseGadgetDiag M (π / 4)) (id n) ↔ phaseGadgetUnitary M = 1 := by
  have hzero_unitary : phaseGadgetUnitary (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) = 1 := by
    apply Subtype.ext; ext y x
    rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate, diagGate_apply,
      Submonoid.coe_one, Matrix.one_apply]
    simp [phasePolyWeight_eq_sum]
  constructor
  · intro h
    have hs1 : ScalarEq (phaseGadgetDiag M (π / 4)).sem (id n).sem := CliffordS4Eq.sound h
    have hs2 : ScalarEq (phaseGadgetDiag (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) (π / 4)).sem
        (id n).sem :=
      CliffordZXEq.sound (CliffordZXEq.phaseGadgetDiag_nil _ (π / 4))
    have hs : ScalarEq (phaseGadgetDiag M (π / 4)).sem
        (phaseGadgetDiag (0 : Matrix (Fin 0) (Fin n) (ZMod 2)) (π / 4)).sem :=
      ScalarEq.trans hs1 (ScalarEq.symm hs2)
    rw [(scalarEq_phaseGadgetUnitary_iff M (0 : Matrix (Fin 0) (Fin n) (ZMod 2))).mp hs,
      hzero_unitary]
  · intro h1
    let rowsM : List (Fin n → ZMod 2) := List.ofFn (fun r : Fin k ↦ M r)
    have hrowsM_len : rowsM.length = k := List.length_ofFn
    let L₀ : List (Fin n → ZMod 2) :=
      if Even k then rowsM else (0 : Fin n → ZMod 2) :: rowsM
    have hL₀_even : Even L₀.length := by
      dsimp only [L₀]
      by_cases hk : Even k
      · simp only [hk, ↓reduceIte, hrowsM_len]
      · simp only [hk, ↓reduceIte, List.length_cons, hrowsM_len]
        rw [Nat.even_add_one]; exact hk
    have hM_L₀ : CliffordZXEq (phaseGadgetDiag M (π / 4))
        (phaseGadgetDiag (listMatrix L₀) (π / 4)) := by
      by_cases hk : Even k
      · have hL₀_eq : L₀ = rowsM := by dsimp only [L₀]; simp [hk]
        rw [hL₀_eq]
        exact CliffordZXEq.phaseGadgetDiag_eq_listMatrix M (π / 4)
      · have hL₀_eq : L₀ = (0 : Fin n → ZMod 2) :: rowsM := by dsimp only [L₀]; simp [hk]
        rw [hL₀_eq]
        have hzero : listMatrix [(0 : Fin n → ZMod 2)] = (0 : Matrix (Fin 1) (Fin n) (ZMod 2)) := by
          ext r j; fin_cases r; rfl
        have hzero_diag : CliffordZXEq (phaseGadgetDiag (listMatrix [(0 : Fin n → ZMod 2)]) (π / 4))
            (id n) := by
          rw [hzero]; exact CliffordZXEq.phaseGadgetDiag_zeroRow n (π / 4)
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.id_comp _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.symm hzero_diag)
          (CliffordZXEq.phaseGadgetDiag_eq_listMatrix M (π / 4))) ?_
        exact CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_cons 0 rowsM (π / 4))
    have hL₀_u1 : phaseGadgetUnitary (listMatrix L₀) = 1 := by
      rw [← (scalarEq_phaseGadgetUnitary_iff M (listMatrix L₀)).mp (CliffordZXEq.sound hM_L₀), h1]
    have hL₀_rm : indicatorPoly (listMatrix L₀) ∈ reedMullerBinaryInt ((n : ℤ) - 4) n :=
      (isSemiTriorthogonal_iff_indicatorPoly_mem_of_even (listMatrix L₀) hL₀_even).mp
        ((phaseGadgetUnitary_eq_one_iff (listMatrix L₀)).mp hL₀_u1).isSemiTriorthogonal
    rcases exists_finset_subsetMonomial_eq_of_mem_reedMuller hL₀_rm with ⟨𝒮, h𝒮_deg, h𝒮_eq⟩
    have hLs_deg : ∀ S ∈ 𝒮.toList, S.card + 4 ≤ n := by
      intro S hS
      have hdeg := h𝒮_deg S (Finset.mem_toList.mp hS)
      omega
    rcases monomialList_properties 𝒮.toList hLs_deg with ⟨hmon_diag, hmon_ind⟩
    let Lmon := 𝒮.toList.flatMap fun S ↦ List.ofFn (monomialMatrix S)
    let L' := L₀ ++ Lmon
    have hL'_ind0 : indicatorPoly (listMatrix L') = 0 := by
      rw [indicatorPoly_listMatrix_append, h𝒮_eq, hmon_ind]
      have hsum_eq : (𝒮.toList.map subsetMonomial).sum = ∑ S ∈ 𝒮, subsetMonomial S := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      rw [hsum_eq]
      ext b
      simp only [Pi.add_apply, Pi.zero_apply]
      generalize (∑ S ∈ 𝒮, subsetMonomial S) b = v
      fin_cases v <;> decide
    rcases exists_halfList_of_indicatorPoly_eq_zero L' hL'_ind0 with ⟨H, hperm⟩
    have hL₀_L' : CliffordS4Eq (phaseGadgetDiag (listMatrix L₀) (π / 4))
        (phaseGadgetDiag (listMatrix L') (π / 4)) := by
      refine CliffordS4Eq.trans
        (CliffordS4Eq.ofClifford (CliffordZXEq.symm (CliffordZXEq.comp_id _))) ?_
      refine CliffordS4Eq.trans (CliffordS4Eq.comp_cong (CliffordS4Eq.refl _)
        (CliffordS4Eq.symm hmon_diag)) ?_
      exact CliffordS4Eq.ofClifford
        (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_listMatrix_append L₀ Lmon (π / 4)))
    have hL'_H : CliffordZXEq (phaseGadgetDiag (listMatrix L') (π / 4))
        (phaseGadgetDiag (listMatrix H) (π / 2)) := by
      refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_perm hperm (π / 4)) ?_
      refine CliffordZXEq.trans (CliffordZXEq.phaseGadgetDiag_listMatrix_append H H (π / 4)) ?_
      refine CliffordZXEq.trans
        (CliffordZXEq.phaseGadgetDiag_fusion (listMatrix H) (π / 4) (π / 4)) ?_
      have hhalf : (π : ℝ) / 4 + π / 4 = π / 2 := by ring
      rw [hhalf]
      exact CliffordZXEq.refl _
    have hM_H : CliffordS4Eq (phaseGadgetDiag M (π / 4))
        (phaseGadgetDiag (listMatrix H) (π / 2)) :=
      CliffordS4Eq.trans (CliffordS4Eq.ofClifford hM_L₀)
        (CliffordS4Eq.trans hL₀_L' (CliffordS4Eq.ofClifford hL'_H))
    have hH_u1 : phaseGadgetUnitaryWithAngle (listMatrix H) (π / 2) = 1 := by
      have hs : ScalarEq
          (phaseGadgetUnitaryWithAngle M (π / 4) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          (phaseGadgetUnitaryWithAngle (listMatrix H) (π / 2) :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
        ScalarEq.trans (ScalarEq.symm (sem_phaseGadgetDiag M (π / 4)))
          (ScalarEq.trans (CliffordS4Eq.sound hM_H) (sem_phaseGadgetDiag (listMatrix H) (π / 2)))
      have hu := (scalarEq_phaseGadgetUnitaryWithAngle_iff M (listMatrix H) (π / 4) (π / 2)).mp hs
      rw [← phaseGadgetUnitary_eq_withAngle, h1] at hu
      exact hu.symm
    exact CliffordS4Eq.trans hM_H
      (CliffordS4Eq.ofClifford
        ((CliffordZXEq.phaseGadgetDiag_pi_div_two_eq_id_iff (listMatrix H)).mpr hH_u1))

/-- **Theorem 3.4 (`thm:diag-complete`, unitary equality form)**:
two `π / 4` phase-gadget diagrams are provably equal in `CliffordS4Eq` if and only if they
define the same diagonal unitary. -/
theorem CliffordS4Eq.phaseGadgetDiag_eq_iff {k₁ k₂ n : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin k₂) (Fin n) (ZMod 2)) :
    CliffordS4Eq (phaseGadgetDiag M₁ (π / 4)) (phaseGadgetDiag M₂ (π / 4)) ↔
      phaseGadgetUnitary M₁ = phaseGadgetUnitary M₂ := by
  constructor
  · intro h
    exact (scalarEq_phaseGadgetUnitary_iff M₁ M₂).mp (CliffordS4Eq.sound h)
  · intro hu
    let M₂_7 := listMatrix ((List.replicate 7 (List.ofFn M₂)).flatten)
    have hinv : CliffordZXEq (comp (phaseGadgetDiag M₂_7 (π / 4)) (phaseGadgetDiag M₂ (π / 4)))
        (id n) := by
      refine CliffordZXEq.trans (CliffordZXEq.comp_cong
        (CliffordZXEq.phaseGadgetDiag_repeatRows M₂ 7 (π / 4)) (CliffordZXEq.refl _)) ?_
      refine CliffordZXEq.trans
        (CliffordZXEq.phaseGadgetDiag_fusion M₂ ((7 : ℕ) * (π / 4)) (π / 4)) ?_
      have h8 : ((7 : ℕ) : ℝ) * (π / 4) + π / 4 = 8 * (π / 4) := by norm_num; ring
      rw [h8]
      exact CliffordZXEq.phaseGadgetDiag_eight_copies M₂
    let D := vstack M₁ M₂_7
    have hD_u1 : phaseGadgetUnitary D = 1 := by
      have hD_eq : CliffordZXEq (comp (phaseGadgetDiag D (π / 4)) (phaseGadgetDiag M₂ (π / 4)))
          (phaseGadgetDiag M₁ (π / 4)) := by
        refine CliffordZXEq.trans (CliffordZXEq.comp_cong
          (CliffordZXEq.phaseGadgetDiag_vstack M₁ M₂_7 (π / 4)) (CliffordZXEq.refl _)) ?_
        refine CliffordZXEq.trans (CliffordZXEq.symm (CliffordZXEq.comp_assoc _ _ _)) ?_
        exact CliffordZXEq.trans (CliffordZXEq.comp_cong (CliffordZXEq.refl _) hinv)
          (CliffordZXEq.comp_id _)
      have hmul : phaseGadgetUnitary D * phaseGadgetUnitary M₂ = phaseGadgetUnitary M₁ := by
        have hs : ScalarEq
            ((phaseGadgetUnitary D * phaseGadgetUnitary M₂ : unitaryGroup (Fin n → Bool) ℂ) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
            ((phaseGadgetUnitary M₁ : unitaryGroup (Fin n → Bool) ℂ) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
          rw [Submonoid.coe_mul, phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitary_eq_withAngle,
            phaseGadgetUnitary_eq_withAngle]
          exact ScalarEq.trans
            (ScalarEq.mul (ScalarEq.symm (sem_phaseGadgetDiag D (π / 4)))
              (ScalarEq.symm (sem_phaseGadgetDiag M₂ (π / 4))))
            (ScalarEq.trans (by rw [← sem_comp]; exact CliffordZXEq.sound hD_eq)
              (sem_phaseGadgetDiag M₁ (π / 4)))
        rcases hs with ⟨c, _, hmat⟩
        have h00 := congrFun (congrFun hmat (fun _ ↦ false)) (fun _ ↦ false)
        have hdiag0 : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)),
            ((phaseGadgetUnitary M : unitaryGroup (Fin n → Bool) ℂ) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
              (fun _ ↦ false) (fun _ ↦ false) = 1 := by
          intro k M
          rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate,
            diagGate_apply]
          have hz0 : vecToZMod2 (fun _ : Fin n ↦ false) = 0 := by
            ext i; simp
          have hw0 : phasePolyWeight M (vecToZMod2 (fun _ : Fin n ↦ false)) = 0 := by
            rw [phasePolyWeight_eq_sum, hz0]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            rw [dotProduct_zero]; rfl
          simp [hw0]
        have hmul00 :
            ((phaseGadgetUnitary D * phaseGadgetUnitary M₂ : unitaryGroup (Fin n → Bool) ℂ) :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
              (fun _ ↦ false) (fun _ ↦ false) = 1 := by
          rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single (fun _ ↦ false)]
          · rw [hdiag0 D, hdiag0 M₂, mul_one]
          · intro x _ hx
            rw [phaseGadgetUnitary_eq_withAngle, phaseGadgetUnitaryWithAngle_eq_diagGate,
              diagGate_apply]
            simp [Ne.symm hx]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hmul00, Matrix.smul_apply, smul_eq_mul, hdiag0 M₁, mul_one] at h00
        subst h00
        apply Subtype.ext; simpa using hmat
      rw [hu] at hmul
      exact mul_eq_right.mp hmul
    have hD_id : CliffordS4Eq (phaseGadgetDiag D (π / 4)) (id n) :=
      (CliffordS4Eq.phaseGadgetDiag_eq_id_iff D).mpr hD_u1
    refine CliffordS4Eq.trans
      (CliffordS4Eq.ofClifford (CliffordZXEq.symm (CliffordZXEq.comp_id _))) ?_
    refine CliffordS4Eq.trans (CliffordS4Eq.ofClifford (CliffordZXEq.comp_cong (CliffordZXEq.refl _)
      (CliffordZXEq.symm hinv))) ?_
    refine CliffordS4Eq.trans (CliffordS4Eq.ofClifford (CliffordZXEq.comp_assoc _ _ _)) ?_
    refine CliffordS4Eq.trans (CliffordS4Eq.ofClifford (CliffordZXEq.comp_cong
      (CliffordZXEq.symm (CliffordZXEq.phaseGadgetDiag_vstack M₁ M₂_7 (π / 4)))
      (CliffordZXEq.refl _))) ?_
    refine CliffordS4Eq.trans (CliffordS4Eq.comp_cong hD_id (CliffordS4Eq.refl _)) ?_
    exact CliffordS4Eq.ofClifford (CliffordZXEq.id_comp _)

/-- **Theorem 3.4 (`thm:diag-complete`, ZX semantic form)**:
two `π / 4` phase-gadget diagrams are provably equal in `CliffordS4Eq` if and only if they have
the same ZX semantics up to a nonzero global scalar. -/
theorem CliffordS4Eq.phaseGadgetDiag_complete {k₁ k₂ n : ℕ}
    (M₁ : Matrix (Fin k₁) (Fin n) (ZMod 2)) (M₂ : Matrix (Fin k₂) (Fin n) (ZMod 2)) :
    CliffordS4Eq (phaseGadgetDiag M₁ (π / 4)) (phaseGadgetDiag M₂ (π / 4)) ↔
      ScalarEq (phaseGadgetDiag M₁ (π / 4)).sem (phaseGadgetDiag M₂ (π / 4)).sem := by
  rw [CliffordS4Eq.phaseGadgetDiag_eq_iff, scalarEq_phaseGadgetUnitary_iff]

end ZXDiagram

end Papers.arxiv_2404_07828
