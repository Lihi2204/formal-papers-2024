module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.ComputableAlg1
public import Papers.arxiv_2405_20159.Complexity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Fast Multicurve Multiplication and Intrinsic Theorem 1.1 (`ExecM`)

This module defines the `ExecM`-instrumented computable shared-table reduced torus-link
multiplication (`execReducedTorusLinkMulSlope`, `execReducedTorusLinkMulMT`) and computable fast
multicurve multiplication (`execMulticurveMulM`), proving exact equivalence to `multicurveMulM` and
`(mBasis A).repr (m.toSkein A * m'.toSkein A)` alongside intrinsic $O(i(m, m')^6)$ operation and
space bounds (`execTheorem_algthm`, `execTheorem_algthm_pos`) for Theorem 1.1 of Siki Wang and
Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus*
(`arXiv:2405.20159v2`).
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Matrix
open scoped MatrixGroups

section ExecComplexity

variable {R : Type*} [CommRing R]

private lemma discrepancy_zero_right (A : Rˣ) (p q : ℤ) :
    discrepancy (R := R) A p q 0 0 = 0 :=
  discrepancy_eq_zero_of_det_le_one A (by simp)

/-! ### 1. Shared-Array Algorithm 3 Runner and Reduced Torus-Link Multiplication -/

/-- Single step `k` building the array of Algorithm 3 outputs `D(p, q; 0, 0 .. s)`. -/
def execAlg3RunArrayStep [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (p q s : ℕ)
    (st : Array (CompSlope R) × CompSlope R × CompSlope R) (k : ℕ) :
    ExecM (Array (CompSlope R) × CompSlope R × CompSlope R) :=
  if k = 0 then
    pure (st.1.push [], [], [])
  else if k = 1 then do
    let raw ← compLookupD01Half σ rows p (q : ℤ)
    let c ← dedupSlopeBox p (p + q + s) raw
    pure (st.1.push c, c, [])
  else do
    let next ← execAlg3RunStep A σ rows p q s (k - 1) (st.2.1, st.2.2)
    pure (st.1.push next.1, next.1, next.2)

/-- Build the `Array (CompSlope R)` of size `s + 1` containing $D(p, q; 0, k)$ for all
`0 ≤ k ≤ s` in one shared Algorithm 3 pass. -/
def execAlg3RunArray [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (rows : Array (Array (CompSlope R))) (p q s : ℕ) :
    ExecM (Array (CompSlope R)) := do
  let res ← (List.range (s + 1)).foldlM
    (execAlg3RunArrayStep A σ rows p q s) (#[], [], [])
  pure res.1

private lemma execAlg3RunArray_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {P Q n p q s : ℕ}
    {rows : Array (Array (CompSlope R))}
    (hinv : Alg2TableInv A σ P Q n rows) (hpP : p ≤ P) (hpQ : p / 2 < n)
    (hs1 : 1 ≤ s) (hB : 1 ≤ (P + 1) * (2 * Q + 1)) :
    let B := (P + 1) * (2 * Q + 1)
    let SBox := (p + 1) * (2 * (p + q + s) + 1)
    let res := execAlg3RunArray A σ rows p q s
    res.1.size = s + 1 ∧
      (∀ k (hk : k < res.1.size),
        evalSlope A (compSlopeToCoords (res.1[k]'hk)) = discrepancy A p q 0 k ∧
          CompSlopeClean p (q + k - 1) (res.1[k]'hk)) ∧
      res.2.ops ≤ 3 * B + SBox + 3 + s * (38 * SBox * B) ∧
      res.2.space ≤ SBox + 1 + s * (2 * SBox) := by
  intro B SBox res
  have hfold : ∀ m (hm : m ≤ s + 1),
      let r := (List.range m).foldlM (execAlg3RunArrayStep A σ rows p q s) (#[], [], [])
      r.1.1.size = m ∧
        (∀ k (hk : k < r.1.1.size),
          evalSlope A (compSlopeToCoords (r.1.1[k]'hk)) = discrepancy A p q 0 k ∧
            CompSlopeClean p (q + k - 1) (r.1.1[k]'hk)) ∧
        (m ≥ 1 →
          evalSlope A (compSlopeToCoords r.1.2.1) = discrepancy A p q 0 (m - 1) ∧
            CompSlopeClean p (q + (m - 1) - 1) r.1.2.1) ∧
        (m ≥ 2 →
          evalSlope A (compSlopeToCoords r.1.2.2) = discrepancy A p q 0 (m - 2) ∧
            CompSlopeClean p (q + (m - 2) - 1) r.1.2.2) ∧
        r.2.ops ≤ (if m ≤ 1 then 0 else 3 * B + SBox + 3) + (m - 2) * (38 * SBox * B) ∧
        r.2.space ≤ (if m ≤ 1 then 0 else SBox + 1) + (m - 2) * (2 * SBox) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldlM_nil, execPure_fst, execPure_ops, execPure_space,
        Array.size_empty]
      refine ⟨trivial, fun k hk ↦ by omega, fun h ↦ by omega, fun h ↦ by omega, ?_, ?_⟩ <;>
        · split_ifs <;> omega
    | succ m ih =>
      intro hm
      obtain ⟨ih_sz, ih_arr, ih_1, ih_2, ih_ops, ih_sp⟩ := ih (by omega)
      rw [execFoldlM_range_succ]
      dsimp only
      rcases m with _ | _ | m'
      · have hstep0 : ∀ st, execAlg3RunArrayStep A σ rows p q s st 0 =
            pure (st.1.push [], [], []) := fun st ↦ by rw [execAlg3RunArrayStep]; rfl
        simp_rw [hstep0]
        simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
          execPure_space, add_zero, Array.size_push, ih_sz, Nat.zero_add]
        refine ⟨trivial, fun k hk ↦ ?_, fun _ ↦ ?_, fun h ↦ by omega, ?_, ?_⟩
        · have hk0 : k = 0 := by omega
          rw [Array.getElem_push]; split_ifs with hlt
          · exfalso; rw [ih_sz] at hlt; omega
          · simp only [hk0, compSlopeToCoords_nil, evalSlope_zero, Nat.cast_zero,
              discrepancy_zero_right, Nat.add_zero, compSlopeClean_nil, and_self]
        · simp [discrepancy_zero_right, compSlopeClean_nil]
        · rw [ite_eq_left (by omega : 0 ≤ 1)] at ih_ops
          rw [ite_eq_left (by omega : 1 ≤ 1)]
          exact ih_ops
        · rw [ite_eq_left (by omega : 0 ≤ 1)] at ih_sp
          rw [ite_eq_left (by omega : 1 ≤ 1)]
          exact ih_sp
      · have hstep1 : ∀ st, execAlg3RunArrayStep A σ rows p q s st 1 = (do
            let raw ← compLookupD01Half σ rows p (q : ℤ)
            let c ← dedupSlopeBox p (p + q + s) raw
            pure (st.1.push c, c, [])) := fun st ↦ by rw [execAlg3RunArrayStep]; rfl
        simp_rw [hstep1]
        have hcell : ∀ u ≤ p, ∀ c, 1 ≤ c → c ≤ u / 2 → (getAlg2Cell rows c u).length ≤ B :=
          fun u hu c _ _ ↦
            compSlopeClean_length_le ((alg2TableInv_cell hinv (by omega) (hu.trans hpP)).2)
        have hrow_ev : ∀ u ≤ p, ∀ c, 1 ≤ c → c ≤ u / 2 →
            evalSlope A (compSlopeToCoords (getAlg2Cell rows c u)) = discrepancy A u c 0 1 :=
          fun u hu c _ _ ↦ by
            rw [(alg2TableInv_cell hinv (by omega) (hu.trans hpP)).1,
              evalSlope_slopeAlg2Table hσA]
        have hl := compLookupD01Half_props σ rows p (q : ℤ) B hB (hcell p le_rfl)
        have hl_in := compLookupD01Half_inBox_wide hσA hinv hpP hpQ (q : ℤ)
        have hbox : ∀ x ∈ (compLookupD01Half σ rows p (q : ℤ)).1,
            inSlopeBox p (p + q + s) x.1 = true := by
          intro x hx; have h := hl_in x hx; rw [inSlopeBox_iff] at h ⊢; simp at h; omega
        have hclean_wide := compSlopeClean_dedup hbox
        have hev : evalSlope A (compSlopeToCoords (dedupSlopeBox p (p + q + s)
            (compLookupD01Half σ rows p (q : ℤ)).1).1) = discrepancy A p q 0 1 := by
          rw [compSlopeToCoords_dedupSlopeBox]
          exact evalSlope_compLookupD01Half hσA (hrow_ev p le_rfl)
        have hbd : BoundedSlopeCoords p (q + 1 - 1) (compSlopeToCoords
            (dedupSlopeBox p (p + q + s) (compLookupD01Half σ rows p (q : ℤ)).1).1) := by
          rw [boundedSlopeCoords_iff_mem_coordSpan A, hev]
          exact coordSpan_mono A (by omega) (by omega) (discrepancy_mem_coordSpan_0_1 A p q)
        have hclean := compSlopeClean_of_bounded hclean_wide hbd
        simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
          execPure_space, dedupSlopeBox_ops, dedupSlopeBox_space, add_zero, Array.size_push, ih_sz]
        refine ⟨trivial, fun k hk ↦ ?_, fun _ ↦ ⟨hev, hclean⟩,
          fun _ ↦ ⟨by simp [discrepancy_zero_right], compSlopeClean_nil _ _⟩, ?_, ?_⟩
        · by_cases hkm : k < 1
          · rw [Array.getElem_push_lt (by omega)]; exact ih_arr k (by omega)
          · have hk1 : k = 1 := by omega
            rw [Array.getElem_push]; split_ifs with hlt
            · exfalso; rw [ih_sz] at hlt; omega
            · simp only [hk1]
              exact ⟨hev, hclean⟩
        · rw [ite_eq_left (by omega : 1 ≤ 1)] at ih_ops
          rw [ite_eq_right (by omega : ¬(2 ≤ 1))]
          have ho1 := hl.2.1; have ho2 := hl.1; omega
        · rw [ite_eq_left (by omega : 1 ≤ 1)] at ih_sp
          rw [ite_eq_right (by omega : ¬(2 ≤ 1))]
          rw [hl.2.2]; omega
      · have hm_ge1 : m' + 2 ≥ 1 := by omega
        have hm_ge2 : m' + 2 ≥ 2 := by omega
        obtain ⟨hev1, hcl1⟩ := ih_1 hm_ge1
        obtain ⟨hev2, hcl2⟩ := ih_2 hm_ge2
        have hev1' : evalSlope A (compSlopeToCoords
            (List.foldlM (execAlg3RunArrayStep A σ rows p q s) (#[], [], [])
              (List.range (m' + 1 + 1))).1.2.1) =
            discrepancy A (p : ℤ) (q : ℤ) 0 ((m' + 1 : ℕ) : ℤ) := by
          simpa [show ((m' + 1 + 1 : ℕ) : ℤ) - 1 = ((m' + 1 : ℕ) : ℤ) by omega] using hev1
        have hev2' : evalSlope A (compSlopeToCoords
            (List.foldlM (execAlg3RunArrayStep A σ rows p q s) (#[], [], [])
              (List.range (m' + 1 + 1))).1.2.2) =
            discrepancy A (p : ℤ) (q : ℤ) 0 (((m' + 1 : ℕ) : ℤ) - 1) := by
          simpa [show (m' : ℤ) + 1 + 1 - 2 = ((m' + 1 : ℕ) : ℤ) - 1 by omega] using hev2
        have hstep := execAlg3RunStep_spec hσA hinv hpP hpQ (by omega : m' + 1 ≤ s) hs1 hB
          hev1' hev2' hcl1 hcl2 (by omega)
        have hstep2 : ∀ st, execAlg3RunArrayStep A σ rows p q s st (m' + 2) = (do
            let next ← execAlg3RunStep A σ rows p q s (m' + 1) (st.2.1, st.2.2)
            pure (st.1.push next.1, next.1, next.2)) := fun st ↦ by
          rw [execAlg3RunArrayStep, ite_eq_right (by omega : m' + 2 ≠ 0),
            ite_eq_right (by omega : m' + 2 ≠ 1)]
          rfl
        simp_rw [hstep2]
        simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
          execPure_space, add_zero, Array.size_push, ih_sz]
        refine ⟨trivial, fun k hk ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
        · by_cases hkm : k < m' + 2
          · rw [Array.getElem_push_lt (by omega)]; exact ih_arr k (by omega)
          · have hkeq : k = m' + 2 := by omega
            rw [Array.getElem_push]; split_ifs with hlt
            · exfalso; rw [ih_sz] at hlt; omega
            · simp only [hkeq]
              exact ⟨by simpa [show (m' : ℤ) + 1 + 1 = (m' : ℤ) + 2 by ring] using hstep.1,
                by simpa using hstep.2.2.1⟩
        · exact ⟨by simpa using hstep.1, by simpa using hstep.2.2.1⟩
        · exact ⟨by simpa [show (m' : ℤ) + 1 + 1 + 1 - 2 = (m' : ℤ) + 1 by ring] using hstep.2.1,
            by simpa using hstep.2.2.2.1⟩
        · split_ifs at ih_ops with hlt1
          · exfalso; omega
          split_ifs with hlt2
          · exfalso; omega
          rw [show m' + 1 + 1 - 2 = m' by omega] at ih_ops
          rw [show m' + 1 + 1 + 1 - 2 = m' + 1 by omega, add_mul, one_mul]
          have ho1 := ih_ops
          have ho2 : (execAlg3RunStep A σ rows p q s (m' + 1)
              ((List.foldlM (execAlg3RunArrayStep A σ rows p q s) (#[], [], [])
                (List.range (m' + 1 + 1))).1.2.1,
               (List.foldlM (execAlg3RunArrayStep A σ rows p q s) (#[], [], [])
                (List.range (m' + 1 + 1))).1.2.2)).2.ops ≤ 38 * SBox * B :=
            hstep.2.2.2.2.1
          omega
        · split_ifs at ih_sp with hlt1
          · exfalso; omega
          split_ifs with hlt2
          · exfalso; omega
          rw [show m' + 1 + 1 - 2 = m' by omega] at ih_sp
          rw [show m' + 1 + 1 + 1 - 2 = m' + 1 by omega, add_mul, one_mul]
          have hs1' := ih_sp
          have hs2' : (execAlg3RunStep A σ rows p q s (m' + 1)
              ((List.foldlM (execAlg3RunArrayStep A σ rows p q s) (#[], [], [])
                (List.range (m' + 1 + 1))).1.2.1,
               (List.foldlM (execAlg3RunArrayStep A σ rows p q s) (#[], [], [])
                (List.range (m' + 1 + 1))).1.2.2)).2.space ≤ 2 * SBox :=
            hstep.2.2.2.2.2
          omega
  have hf := hfold (s + 1) le_rfl
  dsimp only [res]
  rw [execAlg3RunArray]
  simp only [execBind_fst, execPure_fst, execBind_ops, execPure_ops, execBind_space,
    execPure_space, add_zero]
  refine ⟨hf.1, fun k hk ↦ hf.2.1 k hk, ?_, ?_⟩
  · have ho := hf.2.2.2.2.1
    split_ifs at ho <;> have hm : s + 1 - 2 ≤ s := by omega
    · have : (s + 1 - 2) * (38 * SBox * B) ≤ s * (38 * SBox * B) := Nat.mul_le_mul_right _ hm
      omega
    · have : (s + 1 - 2) * (38 * SBox * B) ≤ s * (38 * SBox * B) := Nat.mul_le_mul_right _ hm
      omega
  · have hs' := hf.2.2.2.2.2
    split_ifs at hs' <;> have hm : s + 1 - 2 ≤ s := by omega
    · have : (s + 1 - 2) * (2 * SBox) ≤ s * (2 * SBox) := Nat.mul_le_mul_right _ hm
      omega
    · have : (s + 1 - 2) * (2 * SBox) ≤ s * (2 * SBox) := Nat.mul_le_mul_right _ hm
      omega

private def lookupBinomC (binomArr : Array (Array ℕ)) (k i : ℕ) : ℕ :=
  if hk : k < binomArr.size then
    let row := binomArr[k]'hk
    if hi : i < row.size then row[i]'hi else k.choose i
  else k.choose i

private lemma lookupBinomC_eq {K : ℕ} {binomArr : Array (Array ℕ)}
    (hbinom_sz : binomArr.size = K + 1)
    (hbinom : ∀ m, m ≤ K → ∃ h : m < binomArr.size, (binomArr[m]'h).size = m + 1 ∧
      ∀ j (hj : j < (binomArr[m]'h).size), (binomArr[m]'h)[j]'hj = m.choose j)
    (k i : ℕ) :
    lookupBinomC binomArr k i = k.choose i := by
  rw [lookupBinomC]
  dsimp only
  split_ifs with hk hi
  · obtain ⟨h, _, hj⟩ := hbinom k (by omega)
    exact hj i hi
  · rfl
  · rfl

private def execReducedTorusLinkMulPair [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (alg3Arr : Array (CompSlope R)) (binomArr : Array (Array ℕ))
    (g₁ g₂ D₀ q₁ j₁ j₂ : ℕ) : ExecM (CompSlope R) :=
  let a : ℕ := g₁ - 2 * j₁
  let b : ℕ := g₂ - 2 * j₂
  let pa : ℕ := a * D₀
  let qa : ℕ := a * q₁
  let qa2 : ℕ := min qa (pa - qa)
  let coeff : R := (lookupBinomC binomArr g₁ j₁ : R) * (lookupBinomC binomArr g₂ j₂ : R)
  if a = 0 then
    if b = 0 then compSlopeCSmul coeff (compUnitSlope (R := R))
    else compSlopeCSmul coeff (compSlopeOfCurve 0 (b : ℤ))
  else if b = 0 then
    compSlopeCSmul coeff (compSlopeOfCurve (pa : ℤ) (qa : ℤ))
  else do
    let discHalf : CompSlope R := alg3Arr.getD b []
    let disc ← if qa2 = qa then pure discHalf else compSlopeOpp σ discHalf
    let det : ℤ := ((pa * b : ℕ) : ℤ)
    let t1 ← compSlopeCSmul (A ^ det : Rˣ).val (compSlopeOfCurve (pa : ℤ) ((qa : ℤ) + (b : ℤ)))
    let t2 ← compSlopeCSmul (A ^ (-det) : Rˣ).val
      (compSlopeOfCurve (pa : ℤ) ((qa : ℤ) - (b : ℤ)))
    let t3 ← compSlopeMulEta disc
    compSlopeCSmul coeff (t1 ++ t2 ++ t3)

private def execReducedTorusLinkMulRow [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (tab : Array (Array (CompSlope R))) (binomArr : Array (Array ℕ))
    (g₁ g₂ D₀ q₁ j₁ : ℕ) : ExecM (CompSlope R) := do
  let a : ℕ := g₁ - 2 * j₁
  let pa : ℕ := a * D₀
  let qa : ℕ := a * q₁
  let qa2 : ℕ := min qa (pa - qa)
  let alg3Arr ← if a = 0 then pure #[] else execAlg3RunArray A σ tab pa qa2 g₂
  (List.range (g₂ / 2 + 1)).foldlM (fun acc j₂ ↦ do
    let term ← execReducedTorusLinkMulPair A σ alg3Arr binomArr g₁ g₂ D₀ q₁ j₁ j₂
    pure (acc ++ term)) []

/-- Computable shared-table slope-grouped multiplication of
$\binom{g_1 D_0}{g_1 q_1} \cdot \binom{0}{g_2}$ in `CompSlope R`, reusing one `execAlg2Table`
and one `execAlg3RunArray` pass per Chebyshev index $j_1$. -/
def execReducedTorusLinkMulSlope [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (D₀ q₁ g₁ g₂ : ℕ) : ExecM (CompSlope R) := do
  let Pmax : ℕ := g₁ * D₀
  let P : ℕ := max Pmax (Pmax / 2 + 2)
  let Q : ℕ := Pmax / 2
  let tab ← execAlg2Table A σ P Q
  let binRes := compPascalTable (max g₁ g₂)
  tickCost binRes.2.ops binRes.2.space
  let binomArr := binRes.1
  let raw ← (List.range (g₁ / 2 + 1)).foldlM (fun acc j₁ ↦ do
    let row ← execReducedTorusLinkMulRow A σ tab binomArr g₁ g₂ D₀ q₁ j₁
    pure (acc ++ row)) []
  dedupSlopeBox Pmax (Pmax + g₁ * q₁ + g₂) raw

/-- Computable shared-table $\mathcal{M}_T$-multiplication of
$\binom{g_1 D_0}{g_1 q_1} \cdot \binom{0}{g_2}$, returning `CompMT R` paired with intrinsic
`ExecCost`. -/
def execReducedTorusLinkMulMT [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (D₀ q₁ g₁ g₂ : ℕ) : ExecM (CompMT R) := do
  let cs ← execReducedTorusLinkMulSlope A σ D₀ q₁ g₁ g₂
  compSlopeToMT cs

private lemma execReducedTorusLinkMulPair_else_eq [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (alg3Arr : Array (CompSlope R)) (binomArr : Array (Array ℕ))
    (g₁ g₂ D₀ q₁ j₁ j₂ : ℕ)
    (ha0 : g₁ - 2 * j₁ ≠ 0) (hb0 : g₂ - 2 * j₂ ≠ 0) :
    execReducedTorusLinkMulPair A σ alg3Arr binomArr g₁ g₂ D₀ q₁ j₁ j₂ =
      (let a : ℕ := g₁ - 2 * j₁
       let b : ℕ := g₂ - 2 * j₂
       let pa : ℕ := a * D₀
       let qa : ℕ := a * q₁
       let qa2 : ℕ := min qa (pa - qa)
       let coeff : R := (lookupBinomC binomArr g₁ j₁ : R) * (lookupBinomC binomArr g₂ j₂ : R)
       let discHalf : CompSlope R := alg3Arr.getD b []
       let discExec : ExecM (CompSlope R) :=
         if qa2 = qa then pure discHalf else compSlopeOpp σ discHalf
       let det : ℤ := ((pa * b : ℕ) : ℤ)
       let t1 := compSlopeCSmul (A ^ det : Rˣ).val
         (compSlopeOfCurve (R := R) (pa : ℤ) ((qa : ℤ) + (b : ℤ)))
       let t2 := compSlopeCSmul (A ^ (-det) : Rˣ).val
         (compSlopeOfCurve (R := R) (pa : ℤ) ((qa : ℤ) - (b : ℤ)))
       let t3 := compSlopeMulEta discExec.1
       let fin := compSlopeCSmul coeff (t1.1 ++ t2.1 ++ t3.1)
       (fin.1, { ops := discExec.2.ops + (t1.2.ops + (t2.2.ops + (t3.2.ops + fin.2.ops))),
                 space := discExec.2.space + (t1.2.space +
                   (t2.2.space + (t3.2.space + fin.2.space))) }) :
       ExecM (CompSlope R)) := by
  rw [execReducedTorusLinkMulPair]
  dsimp only
  rw [ite_eq_right ha0, ite_eq_right hb0]
  by_cases hqq : min ((g₁ - 2 * j₁) * q₁) ((g₁ - 2 * j₁) * D₀ - (g₁ - 2 * j₁) * q₁) =
      (g₁ - 2 * j₁) * q₁ <;>
    simp only [hqq, ↓reduceIte] <;> rfl

private lemma execReducedTorusLinkMulPair_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {D₀ q₁ g₁ g₂ I j₁ j₂ : ℕ}
    (hq₁ : q₁ < D₀) (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hI_eq : g₁ * g₂ * D₀ = I)
    {binomArr : Array (Array ℕ)} (hbinom_sz : binomArr.size = max g₁ g₂ + 1)
    (hbinom : ∀ m, m ≤ max g₁ g₂ → ∃ h : m < binomArr.size, (binomArr[m]'h).size = m + 1 ∧
      ∀ j (hj : j < (binomArr[m]'h).size), (binomArr[m]'h)[j]'hj = m.choose j)
    {alg3Arr : Array (CompSlope R)}
    (halg3 : g₁ - 2 * j₁ ≠ 0 →
      alg3Arr.size = g₂ + 1 ∧
        ∀ k (hk : k < alg3Arr.size),
          evalSlope A (compSlopeToCoords (alg3Arr[k]'hk)) =
            discrepancy A ((g₁ - 2 * j₁) * D₀)
              (min ((g₁ - 2 * j₁) * q₁) ((g₁ - 2 * j₁) * D₀ - (g₁ - 2 * j₁) * q₁)) 0 k ∧
            CompSlopeClean ((g₁ - 2 * j₁) * D₀)
              (min ((g₁ - 2 * j₁) * q₁) ((g₁ - 2 * j₁) * D₀ - (g₁ - 2 * j₁) * q₁) + k - 1)
              (alg3Arr[k]'hk)) :
    let a : ℕ := g₁ - 2 * j₁
    let b : ℕ := g₂ - 2 * j₂
    let pa : ℕ := a * D₀
    let qa : ℕ := a * q₁
    let coeff : R := (g₁.choose j₁ : R) * (g₂.choose j₂ : R)
    let res := execReducedTorusLinkMulPair A σ alg3Arr binomArr g₁ g₂ D₀ q₁ j₁ j₂
    evalSlope A (compSlopeToCoords res.1) =
      coeff • (torusCurvePrime A (pa : ℤ) (qa : ℤ) * torusCurvePrime A 0 (b : ℤ)) ∧
      (∀ x ∈ res.1, inSlopeBox (g₁ * D₀) (g₁ * D₀ + g₁ * q₁ + g₂) x.1 = true) ∧
      res.1.length ≤ 6 * I ^ 2 + 2 ∧
      res.2.ops ≤ 18 * I ^ 2 + 12 ∧
      res.2.space = 0 := by
  intro a b pa qa coeff res
  have hI : 1 ≤ I := by rw [← hI_eq]; exact Nat.mul_pos (Nat.mul_pos hg₁ hg₂) (by omega)
  have hg₁D₀_le : g₁ * D₀ ≤ I := by
    rw [← hI_eq, mul_right_comm]; exact Nat.le_mul_of_pos_right _ hg₂
  have hg₂_le : g₂ ≤ I := by
    have : 1 ≤ g₁ * D₀ := Nat.mul_pos hg₁ (by omega)
    rw [← hI_eq, mul_right_comm, mul_comm]; exact Nat.le_mul_of_pos_right _ this
  have hpa_le : pa ≤ g₁ * D₀ := Nat.mul_le_mul_right D₀ (by dsimp [a]; omega)
  have hqa_le : qa ≤ g₁ * q₁ := Nat.mul_le_mul_right q₁ (by dsimp [a]; omega)
  have hb_le : b ≤ g₂ := by dsimp [b]; omega
  have hcoeff_eq : (lookupBinomC binomArr g₁ j₁ : R) * (lookupBinomC binomArr g₂ j₂ : R) =
      coeff := by
    rw [lookupBinomC_eq hbinom_sz hbinom, lookupBinomC_eq hbinom_sz hbinom]
  have hI2 : 1 ≤ I ^ 2 := Nat.one_le_pow 2 I hI
  by_cases ha0 : a = 0
  · dsimp only [res]
    rw [execReducedTorusLinkMulPair]; dsimp only
    rw [hcoeff_eq, ite_eq_left ha0]
    by_cases hb0 : b = 0
    · rw [ite_eq_left hb0]
      have hpa0 : pa = 0 := by dsimp [pa]; rw [ha0, zero_mul]
      have hqa0 : qa = 0 := by dsimp [qa]; rw [ha0, zero_mul]
      have hev : evalSlope (R := R) A (compSlopeToCoords (compSlopeCSmul coeff compUnitSlope).1) =
          coeff • (torusCurvePrime A (pa : ℤ) (qa : ℤ) * torusCurvePrime A 0 (b : ℤ)) := by
        rw [compSlopeToCoords_CSmul, evalSlope_C_smul, compSlopeToCoords_unitSlope,
          evalSlope_single_C, mtBasisElem_zero_slope, pow_zero, one_smul, hpa0, hqa0, hb0,
          Nat.cast_zero, torusCurvePrime_zero_zero, mul_one]
      refine ⟨hev, fun x hx ↦ ?_, ?_, ?_, ?_⟩
      · obtain ⟨y, hy, hyx⟩ := compSlopeCSmul_mem_fst coeff hx
        have hin := compUnitSlope_inBox (g₁ * D₀) (g₁ * D₀ + g₁ * q₁ + g₂) y hy
        rw [inSlopeBox_iff] at hin ⊢; rw [hyx]; exact hin
      · exact (compSlopeCSmul_length_le coeff _).trans (compUnitSlope_length_le.trans (by omega))
      · rw [compSlopeCSmul_ops]; have := compUnitSlope_length_le (R := R); omega
      · rw [compSlopeCSmul_space]
    · rw [ite_eq_right hb0]
      have hpa0 : pa = 0 := by dsimp [pa]; rw [ha0, zero_mul]
      have hqa0 : qa = 0 := by dsimp [qa]; rw [ha0, zero_mul]
      have hev : evalSlope (R := R) A
          (compSlopeToCoords (compSlopeCSmul coeff (compSlopeOfCurve 0 (b : ℤ))).1) =
          coeff • (torusCurvePrime A (pa : ℤ) (qa : ℤ) * torusCurvePrime A 0 (b : ℤ)) := by
        rw [compSlopeToCoords_CSmul, evalSlope_C_smul, compSlopeToCoords_ofCurve,
          evalSlope_slopeOfCurve, hpa0, hqa0, Nat.cast_zero, torusCurvePrime_zero_zero, one_mul,
          torusCurvePrime_of_ne (Or.inr (by exact_mod_cast hb0))]
      refine ⟨hev, fun x hx ↦ ?_, ?_, ?_, ?_⟩
      · obtain ⟨y, hy, hyx⟩ := compSlopeCSmul_mem_fst coeff hx
        rw [hyx, compSlopeOfCurve_mem _ _ hy, inSlopeBox_iff]
        dsimp only [b] at *
        obtain ⟨h1, h2⟩ := natAbs_toHalfPlane 0 ((g₂ - 2 * j₂ : ℕ) : ℤ)
        have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane 0 ((g₂ - 2 * j₂ : ℕ) : ℤ))
        omega
      · exact (compSlopeCSmul_length_le coeff _).trans (by rw [compSlopeOfCurve_length]; omega)
      · rw [compSlopeCSmul_ops, compSlopeOfCurve_length]; omega
      · rw [compSlopeCSmul_space]
  · by_cases hb0' : b = 0
    · dsimp only [res]
      rw [execReducedTorusLinkMulPair]; dsimp only
      rw [hcoeff_eq, ite_eq_right ha0, ite_eq_left hb0']
      have hpa_pos : 0 < pa := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by omega)
      have hev : evalSlope (R := R) A
          (compSlopeToCoords (compSlopeCSmul coeff (compSlopeOfCurve (pa : ℤ) (qa : ℤ))).1) =
          coeff • (torusCurvePrime A (pa : ℤ) (qa : ℤ) * torusCurvePrime A 0 (b : ℤ)) := by
        rw [compSlopeToCoords_CSmul, evalSlope_C_smul, compSlopeToCoords_ofCurve,
          evalSlope_slopeOfCurve, hb0', Nat.cast_zero, torusCurvePrime_zero_zero, mul_one,
          torusCurvePrime_of_ne (Or.inl (by exact_mod_cast ne_of_gt hpa_pos))]
      refine ⟨hev, fun x hx ↦ ?_, ?_, ?_, ?_⟩
      · obtain ⟨y, hy, hyx⟩ := compSlopeCSmul_mem_fst coeff hx
        rw [hyx, compSlopeOfCurve_mem _ _ hy, inSlopeBox_iff]
        dsimp only [pa, qa, a] at *
        obtain ⟨h1, h2⟩ := natAbs_toHalfPlane (((g₁ - 2 * j₁) * D₀ : ℕ) : ℤ)
          (((g₁ - 2 * j₁) * q₁ : ℕ) : ℤ)
        have hp0 := halfPlane_p_nonneg
          (HalfPlane.toHalfPlane (((g₁ - 2 * j₁) * D₀ : ℕ) : ℤ) (((g₁ - 2 * j₁) * q₁ : ℕ) : ℤ))
        omega
      · exact (compSlopeCSmul_length_le coeff _).trans (by rw [compSlopeOfCurve_length]; omega)
      · rw [compSlopeCSmul_ops, compSlopeOfCurve_length]; omega
      · rw [compSlopeCSmul_space]
    · have hpa_pos : 0 < pa := Nat.mul_pos (Nat.pos_of_ne_zero ha0) (by omega)
      have hqa_lt : qa < pa := Nat.mul_lt_mul_of_pos_left hq₁ (Nat.pos_of_ne_zero ha0)
      obtain ⟨hsz, hcell⟩ := halg3 ha0
      have hb_lt : b < alg3Arr.size := by omega
      have hget : alg3Arr.getD b [] = alg3Arr[b]'hb_lt := by
        rw [Array.getD]; split_ifs; rfl
      obtain ⟨hdh_ev, hdh_cl⟩ := hcell b hb_lt
      set qa2 := min qa (pa - qa)
      set discHalf := alg3Arr.getD b []
      set discExec : ExecM (CompSlope R) :=
        if qa2 = qa then pure discHalf else compSlopeOpp σ discHalf
      have hdh_len : discHalf.length ≤ 6 * I ^ 2 := by
        rw [hget]
        have hl := compSlopeClean_length_le hdh_cl
        have h1 : pa + 1 ≤ I + 1 := by omega
        have hpa_g2 : pa * g₂ ≤ I := by
          calc pa * g₂ = (a * g₂) * D₀ := by dsimp [pa]; ring
            _ ≤ (g₁ * g₂) * D₀ :=
              Nat.mul_le_mul_right D₀ (Nat.mul_le_mul_right g₂ (by dsimp [a]; omega))
            _ = I := hI_eq
        have hqa2_le : qa2 ≤ pa / 2 := by
          dsimp [qa2]; rw [Nat.min_def]; split_ifs <;> omega
        have hqb_le : qa2 + b - 1 ≤ I := by
          by_cases hg₂1 : g₂ = 1
          · have : b ≤ 1 := by omega
            omega
          · by_cases hpa1 : pa = 1
            · have : qa2 = 0 := by omega
              omega
            · have hprod : pa + g₂ ≤ pa * g₂ := by
                nlinarith [show 2 ≤ pa by omega, show 2 ≤ g₂ by omega]
              omega
        have h2 : 2 * (qa2 + b - 1) + 1 ≤ 2 * I + 1 := by omega
        have hbox : (pa + 1) * (2 * (qa2 + b - 1) + 1) ≤ 6 * I ^ 2 := by
          calc (pa + 1) * (2 * (qa2 + b - 1) + 1)
              ≤ (I + 1) * (2 * I + 1) := Nat.mul_le_mul h1 h2
            _ ≤ (2 * I) * (3 * I) := by gcongr <;> omega
            _ = 6 * I ^ 2 := by ring
        exact hl.trans hbox
      have hdisc_ev : evalSlope A (compSlopeToCoords discExec.1) =
          discrepancy A pa qa 0 b := by
        have h2j : 2 * j₁ ≤ g₁ := by omega
        have hpa_z : (pa : ℤ) = ((g₁ : ℤ) - 2 * j₁) * D₀ := by
          dsimp [pa, a]; push_cast [Nat.cast_sub h2j]; ring
        have hqa_z : (qa : ℤ) = ((g₁ : ℤ) - 2 * j₁) * q₁ := by
          dsimp [qa, a]; push_cast [Nat.cast_sub h2j]; ring
        dsimp only [discExec]
        split_ifs with hqq
        · have hq_le : qa ≤ pa - qa := by dsimp [qa2] at hqq; exact min_eq_left_iff.mp hqq
          have hq_le_z : (qa : ℤ) ≤ (pa : ℤ) - (qa : ℤ) := by omega
          have hmin : min (((g₁ : ℤ) - 2 * j₁) * q₁)
              (((g₁ : ℤ) - 2 * j₁) * D₀ - ((g₁ : ℤ) - 2 * j₁) * q₁) = (qa : ℤ) := by
            rw [← hpa_z, ← hqa_z, min_eq_left hq_le_z]
          rw [execPure_fst, hget, hdh_ev, hmin, ← hpa_z]
        · have hq_gt : pa - qa ≤ qa := by
            dsimp [qa2] at hqq; by_contra hlt; exact hqq (min_eq_left (by omega))
          have hq_gt_z : (pa : ℤ) - (qa : ℤ) ≤ (qa : ℤ) := by omega
          have hmin : min (((g₁ : ℤ) - 2 * j₁) * q₁)
              (((g₁ : ℤ) - 2 * j₁) * D₀ - ((g₁ : ℤ) - 2 * j₁) * q₁) = (pa : ℤ) - (qa : ℤ) := by
            rw [← hpa_z, ← hqa_z, min_eq_right hq_gt_z]
          rw [compSlopeToCoords_opp_uncond, evalSlope_slopeOpp σ hσA, hget, hdh_ev,
            opp_discrepancy_s σ hσA, hmin, ← hpa_z, sub_sub_cancel]
      have hdisc_in : ∀ x ∈ discExec.1,
          inSlopeBox (g₁ * D₀) (g₁ * D₀ + g₁ * q₁ + g₂) x.1 = true := by
        have hpa_le' : (g₁ - 2 * j₁) * D₀ ≤ g₁ * D₀ := hpa_le
        have hqa_le' : (g₁ - 2 * j₁) * q₁ ≤ g₁ * q₁ := hqa_le
        have hb_le' : g₂ - 2 * j₂ ≤ g₂ := hb_le
        have hqa2_le_qa : min ((g₁ - 2 * j₁) * q₁) ((g₁ - 2 * j₁) * D₀ - (g₁ - 2 * j₁) * q₁) ≤
            g₁ * q₁ := (Nat.min_le_left _ _).trans hqa_le'
        intro x hx
        dsimp only [discExec] at hx
        split_ifs at hx
        · rw [execPure_fst, hget] at hx
          have h := (inSlopeBox_iff _ _ _).mp (compSlopeClean_inBox hdh_cl x hx)
          dsimp only [qa2, pa, qa, a, b] at h
          rw [inSlopeBox_iff]; omega
        · obtain ⟨y, hy, rfl⟩ := compSlopeOpp_mem σ hx
          rw [hget] at hy
          have h := (inSlopeBox_iff _ _ _).mp (compSlopeClean_inBox hdh_cl y hy)
          dsimp only [qa2, pa, qa, a, b] at h
          rw [inSlopeBox_iff]
          dsimp only
          obtain ⟨h1, h2⟩ := natAbs_toHalfPlane y.1.p (y.1.p - y.1.q)
          have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane y.1.p (y.1.p - y.1.q))
          omega
      have hdisc_len : discExec.1.length ≤ 6 * I ^ 2 := by
        dsimp only [discExec]; split_ifs
        · rw [execPure_fst]; exact hdh_len
        · rw [compSlopeOpp_length]; exact hdh_len
      have hdisc_ops : discExec.2.ops ≤ 6 * I ^ 2 + 1 := by
        dsimp only [discExec]; split_ifs
        · rw [execPure_ops]; exact Nat.zero_le _
        · rw [compSlopeOpp_ops]; omega
      have hdisc_sp : discExec.2.space = 0 := by
        dsimp only [discExec]; split_ifs
        · rw [execPure_space]
        · rw [compSlopeOpp_space]
      set det : ℤ := ((pa * b : ℕ) : ℤ)
      set t1 := compSlopeCSmul (A ^ det : Rˣ).val
        (compSlopeOfCurve (R := R) (pa : ℤ) ((qa : ℤ) + (b : ℤ)))
      set t2 := compSlopeCSmul (A ^ (-det) : Rˣ).val
        (compSlopeOfCurve (R := R) (pa : ℤ) ((qa : ℤ) - (b : ℤ)))
      set t3 := compSlopeMulEta discExec.1
      set fin := compSlopeCSmul coeff (t1.1 ++ t2.1 ++ t3.1)
      have ht1_len : t1.1.length ≤ 1 :=
        (compSlopeCSmul_length_le _ _).trans (by rw [compSlopeOfCurve_length])
      have ht2_len : t2.1.length ≤ 1 :=
        (compSlopeCSmul_length_le _ _).trans (by rw [compSlopeOfCurve_length])
      have ht1_ops : t1.2.ops = 2 := by rw [compSlopeCSmul_ops, compSlopeOfCurve_length]
      have ht2_ops : t2.2.ops = 2 := by rw [compSlopeCSmul_ops, compSlopeOfCurve_length]
      have ht1_sp : t1.2.space = 0 := compSlopeCSmul_space _ _
      have ht2_sp : t2.2.space = 0 := compSlopeCSmul_space _ _
      have ht3_len : t3.1.length ≤ 6 * I ^ 2 := by rw [compSlopeMulEta_length]; exact hdisc_len
      have ht3_ops : t3.2.ops ≤ 6 * I ^ 2 + 1 := by rw [compSlopeMulEta_ops]; omega
      have ht3_sp : t3.2.space = 0 := compSlopeMulEta_space _
      have hfin_len : fin.1.length ≤ 6 * I ^ 2 + 2 := by
        have h := compSlopeCSmul_length_le coeff (t1.1 ++ t2.1 ++ t3.1)
        simp only [List.length_append] at h
        exact h.trans (by omega)
      have hfin_ops : fin.2.ops ≤ 6 * I ^ 2 + 3 := by
        dsimp only [fin]
        rw [compSlopeCSmul_ops]
        simp only [List.length_append]
        omega
      have hfin_sp : fin.2.space = 0 := compSlopeCSmul_space _ _
      have hres_eq := execReducedTorusLinkMulPair_else_eq A σ alg3Arr binomArr g₁ g₂ D₀ q₁
        j₁ j₂ ha0 hb0'
      rw [hcoeff_eq] at hres_eq
      have hev : evalSlope (R := R) A (compSlopeToCoords fin.1) =
          coeff • (torusCurvePrime A (pa : ℤ) (qa : ℤ) * torusCurvePrime A 0 (b : ℤ)) := by
        dsimp only [fin]
        rw [compSlopeToCoords_CSmul, evalSlope_C_smul, compSlopeToCoords_append,
          compSlopeToCoords_append, evalSlope_add, evalSlope_add,
          compSlopeToCoords_CSmul, compSlopeToCoords_CSmul, compSlopeToCoords_ofCurve,
          compSlopeToCoords_ofCurve, compSlopeToCoords_mulEta, evalSlope_C_smul, evalSlope_C_smul,
          evalSlope_slopeOfCurve, evalSlope_slopeOfCurve, evalSlope_slopeMulEta, hdisc_ev]
        rw [torusCurvePrime_of_ne (Or.inl (by exact_mod_cast ne_of_gt hpa_pos)),
          torusCurvePrime_of_ne (Or.inr (by exact_mod_cast hb0')),
          torusCurve_mul_eq_add_eta_mul_discrepancy A (pa : ℤ) (qa : ℤ) 0 (b : ℤ)]
        simp only [det, zero_mul, sub_zero, add_zero, Units.smul_def, Nat.cast_mul]
      have hres_fst : res.1 = fin.1 := by dsimp only [res]; rw [hres_eq]
      refine ⟨by rw [hres_fst]; exact hev,
        fun x hx ↦ ?_,
        by rw [hres_fst]; exact hfin_len,
        ?_, ?_⟩
      · rw [hres_fst] at hx
        obtain ⟨y, hy, hyx⟩ := compSlopeCSmul_mem_fst coeff hx
        rw [hyx]
        simp only [List.mem_append] at hy
        rcases hy with (hy | hy) | hy
        · obtain ⟨z, hz, hyz⟩ := compSlopeCSmul_mem_fst _ hy
          rw [hyz, compSlopeOfCurve_mem _ _ hz, inSlopeBox_iff]
          obtain ⟨h1, h2⟩ := natAbs_toHalfPlane (pa : ℤ) ((qa : ℤ) + (b : ℤ))
          have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane (pa : ℤ) ((qa : ℤ) + (b : ℤ)))
          omega
        · obtain ⟨z, hz, hyz⟩ := compSlopeCSmul_mem_fst _ hy
          rw [hyz, compSlopeOfCurve_mem _ _ hz, inSlopeBox_iff]
          obtain ⟨h1, h2⟩ := natAbs_toHalfPlane (pa : ℤ) ((qa : ℤ) - (b : ℤ))
          have hp0 := halfPlane_p_nonneg (HalfPlane.toHalfPlane (pa : ℤ) ((qa : ℤ) - (b : ℤ)))
          omega
        · obtain ⟨z, hz, hyz⟩ := compSlopeMulEta_mem_fst hy
          have h := hdisc_in z hz
          rw [inSlopeBox_iff] at h ⊢
          rw [hyz]; exact h
      · rw [congrArg (fun x ↦ x.2.ops) hres_eq]
        change discExec.2.ops + (t1.2.ops + (t2.2.ops + (t3.2.ops + fin.2.ops))) ≤ 18 * I ^ 2 + 12
        omega
      · rw [congrArg (fun x ↦ x.2.space) hres_eq]
        change discExec.2.space + (t1.2.space + (t2.2.space + (t3.2.space + fin.2.space))) = 0
        omega

private lemma execReducedTorusLinkMulRow_eq [DecidableEq R] (A : Rˣ) (σ : R →+* R)
    (tab : Array (Array (CompSlope R))) (binomArr : Array (Array ℕ))
    (g₁ g₂ D₀ q₁ j₁ : ℕ) :
    execReducedTorusLinkMulRow A σ tab binomArr g₁ g₂ D₀ q₁ j₁ =
      (let a : ℕ := g₁ - 2 * j₁
       let pa : ℕ := a * D₀
       let qa : ℕ := a * q₁
       let qa2 : ℕ := min qa (pa - qa)
       let alg3Exec : ExecM (Array (CompSlope R)) :=
         if a = 0 then pure #[] else execAlg3RunArray A σ tab pa qa2 g₂
       let foldRes := (List.range (g₂ / 2 + 1)).foldlM (fun acc j₂ ↦ do
         let term ← execReducedTorusLinkMulPair A σ alg3Exec.1 binomArr g₁ g₂ D₀ q₁ j₁ j₂
         pure (acc ++ term)) []
       (foldRes.1, { ops := alg3Exec.2.ops + foldRes.2.ops,
                     space := alg3Exec.2.space + foldRes.2.space }) :
       ExecM (CompSlope R)) := by
  by_cases ha0 : g₁ - 2 * j₁ = 0 <;>
    simp only [execReducedTorusLinkMulRow, ha0, ↓reduceIte] <;> rfl

private lemma execReducedTorusLinkMulRow_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {D₀ q₁ g₁ g₂ I j₁ : ℕ}
    (hD₀ : 1 ≤ D₀) (hq₁ : q₁ < D₀) (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hI_eq : g₁ * g₂ * D₀ = I)
    {binomArr : Array (Array ℕ)} (hbinom_sz : binomArr.size = max g₁ g₂ + 1)
    (hbinom : ∀ m, m ≤ max g₁ g₂ → ∃ h : m < binomArr.size, (binomArr[m]'h).size = m + 1 ∧
      ∀ j (hj : j < (binomArr[m]'h).size), (binomArr[m]'h)[j]'hj = m.choose j)
    {tab : Array (Array (CompSlope R))}
    (htab : Alg2TableInv A σ (max (g₁ * D₀) (g₁ * D₀ / 2 + 2)) (g₁ * D₀ / 2) (g₁ * D₀ / 2 + 1)
      tab) :
    let Pmax := g₁ * D₀
    let P := max Pmax (Pmax / 2 + 2)
    let Q := Pmax / 2
    let B := (P + 1) * (2 * Q + 1)
    let a : ℕ := g₁ - 2 * j₁
    let res := execReducedTorusLinkMulRow A σ tab binomArr g₁ g₂ D₀ q₁ j₁
    evalSlope A (compSlopeToCoords res.1) =
      ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
        ((g₁.choose j₁ : R) * (g₂.choose j₂ : R)) •
          (torusCurvePrime A ((a * D₀ : ℕ) : ℤ) ((a * q₁ : ℕ) : ℤ) *
            torusCurvePrime A 0 ((g₂ - 2 * j₂ : ℕ) : ℤ)) ∧
      (∀ x ∈ res.1, inSlopeBox Pmax (Pmax + g₁ * q₁ + g₂) x.1 = true) ∧
      res.1.length ≤ (g₂ / 2 + 1) * (6 * I ^ 2 + 2) ∧
      res.2.ops ≤ 3 * B + (Pmax + 1) * (6 * I + 1) + 3 +
        g₂ * (38 * ((Pmax + 1) * (6 * I + 1)) * B) + (g₂ / 2 + 1) * (18 * I ^ 2 + 12) ∧
      res.2.space ≤ (Pmax + 1) * (6 * I + 1) + 1 + g₂ * (2 * ((Pmax + 1) * (6 * I + 1))) := by
  intro Pmax P Q B a res
  have hI : 1 ≤ I := by rw [← hI_eq]; exact Nat.mul_pos (Nat.mul_pos hg₁ hg₂) hD₀
  have hg₁D₀_le : g₁ * D₀ ≤ I := by
    rw [← hI_eq, mul_right_comm]; exact Nat.le_mul_of_pos_right _ hg₂
  have hg₂_le : g₂ ≤ I := by
    have : 1 ≤ g₁ * D₀ := Nat.mul_pos hg₁ hD₀
    rw [← hI_eq, mul_right_comm, mul_comm]; exact Nat.le_mul_of_pos_right _ this
  have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  set pa : ℕ := a * D₀
  set qa : ℕ := a * q₁
  set qa2 : ℕ := min qa (pa - qa)
  have hpa_le : pa ≤ Pmax := Nat.mul_le_mul_right D₀ (by dsimp [a]; omega)
  have hpa_P : pa ≤ P := hpa_le.trans (le_max_left _ _)
  have hpa_Q : pa / 2 < Pmax / 2 + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hpa_le)
  have hSBox : (pa + 1) * (2 * (pa + qa2 + g₂) + 1) ≤ (Pmax + 1) * (6 * I + 1) := by
    have h1 : pa + 1 ≤ Pmax + 1 := Nat.add_le_add_right hpa_le 1
    have h2 : 2 * (pa + qa2 + g₂) + 1 ≤ 6 * I + 1 := by
      have : pa ≤ I := hpa_le.trans hg₁D₀_le
      have : qa2 ≤ pa := by dsimp [qa2]; omega
      omega
    exact Nat.mul_le_mul h1 h2
  set alg3Exec := if a = 0 then pure (#[] : Array (CompSlope R)) else
    execAlg3RunArray A σ tab pa qa2 g₂
  have halg3_inv : a ≠ 0 → alg3Exec.1.size = g₂ + 1 ∧
      ∀ k (hk : k < alg3Exec.1.size),
        evalSlope A (compSlopeToCoords (alg3Exec.1[k]'hk)) =
          discrepancy A pa qa2 0 k ∧
          CompSlopeClean pa (qa2 + k - 1) (alg3Exec.1[k]'hk) := by
    intro ha0
    dsimp only [alg3Exec]; rw [ite_eq_right ha0]
    have hrun := execAlg3RunArray_spec (q := qa2) hσA htab hpa_P hpa_Q hg₂ hB
    exact ⟨hrun.1, hrun.2.1⟩
  have halg3_ops : alg3Exec.2.ops ≤ 3 * B + (Pmax + 1) * (6 * I + 1) + 3 +
      g₂ * (38 * ((Pmax + 1) * (6 * I + 1)) * B) := by
    dsimp only [alg3Exec]; split_ifs
    · rw [execPure_ops]; exact Nat.zero_le _
    · have hrun := execAlg3RunArray_spec (q := qa2) hσA htab hpa_P hpa_Q hg₂ hB
      have ho := hrun.2.2.1
      have hmul : g₂ * (38 * ((pa + 1) * (2 * (pa + qa2 + g₂) + 1)) * B) ≤
          g₂ * (38 * ((Pmax + 1) * (6 * I + 1)) * B) := by gcongr
      dsimp only [B] at ho hmul ⊢
      dsimp only [P, Q] at ho hmul ⊢
      dsimp only [Pmax] at hSBox ho hmul ⊢
      omega
  have halg3_sp : alg3Exec.2.space ≤ (Pmax + 1) * (6 * I + 1) + 1 +
      g₂ * (2 * ((Pmax + 1) * (6 * I + 1))) := by
    dsimp only [alg3Exec]; split_ifs
    · rw [execPure_space]; exact Nat.zero_le _
    · have hrun := execAlg3RunArray_spec (q := qa2) hσA htab hpa_P hpa_Q hg₂ hB
      have hs := hrun.2.2.2
      have hmul : g₂ * (2 * ((pa + 1) * (2 * (pa + qa2 + g₂) + 1))) ≤
          g₂ * (2 * ((Pmax + 1) * (6 * I + 1))) := by gcongr
      omega
  have hfold : ∀ m (hm : m ≤ g₂ / 2 + 1),
      let r := (List.range m).foldlM (fun acc j₂ ↦ do
        let term ← execReducedTorusLinkMulPair A σ alg3Exec.1 binomArr g₁ g₂ D₀ q₁ j₁ j₂
        pure (acc ++ term)) []
      evalSlope A (compSlopeToCoords r.1) =
        ∑ j₂ ∈ Finset.range m,
          ((g₁.choose j₁ : R) * (g₂.choose j₂ : R)) •
            (torusCurvePrime A (pa : ℤ) (qa : ℤ) *
              torusCurvePrime A 0 ((g₂ - 2 * j₂ : ℕ) : ℤ)) ∧
        (∀ x ∈ r.1, inSlopeBox Pmax (Pmax + g₁ * q₁ + g₂) x.1 = true) ∧
        r.1.length ≤ m * (6 * I ^ 2 + 2) ∧
        r.2.ops ≤ m * (18 * I ^ 2 + 12) ∧
        r.2.space = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldlM_nil, execPure_fst, execPure_ops, execPure_space,
        compSlopeToCoords_nil, evalSlope_zero, Finset.range_zero, Finset.sum_empty,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.length_nil, zero_mul, le_refl,
        and_self]
    | succ m ih =>
      intro hm
      obtain ⟨ih_ev, ih_box, ih_len, ih_ops, ih_sp⟩ := ih (by omega)
      rw [execFoldlM_range_succ]
      dsimp only
      have hp := execReducedTorusLinkMulPair_spec hσA hq₁ hg₁ hg₂ hI_eq hbinom_sz hbinom
        (j₁ := j₁) (j₂ := m) (fun hne ↦ by
          have h2j : 2 * j₁ ≤ g₁ := by omega
          have hqd : (g₁ - 2 * j₁) * q₁ ≤ (g₁ - 2 * j₁) * D₀ :=
            Nat.mul_le_mul_left _ (le_of_lt hq₁)
          simpa [a, pa, qa, qa2, Nat.cast_sub h2j, Nat.cast_sub hqd] using halg3_inv hne)
      simp only [execBind_fst, execBind_ops, execBind_space, execPure_fst, execPure_ops,
        execPure_space, compSlopeToCoords_append, evalSlope_add, List.length_append, add_zero]
      refine ⟨?_, fun x hx ↦ ?_, ?_, ?_, ?_⟩
      · rw [ih_ev, hp.1, Finset.sum_range_succ]
      · rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact ih_box x hx
        · exact hp.2.1 x hx
      · have := hp.2.2.1; rw [Nat.succ_mul]; omega
      · have := hp.2.2.2.1; rw [Nat.succ_mul]; omega
      · rw [ih_sp, hp.2.2.2.2]
  have hf := hfold (g₂ / 2 + 1) le_rfl
  have hrow_eq := execReducedTorusLinkMulRow_eq A σ tab binomArr g₁ g₂ D₀ q₁ j₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show res.1 = _ from congrArg Prod.fst hrow_eq]; exact hf.1
  · rw [show res.1 = _ from congrArg Prod.fst hrow_eq]; exact hf.2.1
  · rw [show res.1 = _ from congrArg Prod.fst hrow_eq]; exact hf.2.2.1
  · rw [congrArg (fun x ↦ x.2.ops) hrow_eq]
    have h1 := hf.2.2.2.1
    dsimp only [alg3Exec, a, pa, qa, qa2] at halg3_ops h1
    change _ + _ ≤ _
    omega
  · rw [congrArg (fun x ↦ x.2.space) hrow_eq]
    have h1 := hf.2.2.2.2
    dsimp only [alg3Exec, a, pa, qa, qa2] at halg3_sp h1
    change _ + _ ≤ _
    omega

/-- Exact correctness, box-cleanliness, and intrinsic $O(I^6)$ cost bounds for
`execReducedTorusLinkMulMT`. -/
theorem execReducedTorusLinkMulMT_spec [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) {D₀ q₁ g₁ g₂ I : ℕ}
    (hD₀ : 1 ≤ D₀) (hq₁ : q₁ < D₀) (htcop : Int.gcd (D₀ : ℤ) (q₁ : ℤ) = 1)
    (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂) (hI_eq : g₁ * g₂ * D₀ = I) :
    let res := execReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂
    evalMT A (compMTToCoords res.1) =
      torusLink A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) * torusLink A 0 (g₂ : ℤ) ∧
      compMTToCoords res.1 = reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂ ∧
      res.1.length ≤ 20 * I ^ 3 ∧
      (∀ x ∈ res.1, 2 * x.1.1 + x.1.2.p.natAbs ≤ I ∧ 2 * x.1.1 + x.1.2.q.natAbs ≤ 2 * I) ∧
      res.2.ops ≤ 25000 * I ^ 6 ∧
      res.2.space ≤ 2000 * I ^ 6 := by
  intro res
  have hI : 1 ≤ I := by rw [← hI_eq]; exact Nat.mul_pos (Nat.mul_pos hg₁ hg₂) hD₀
  have hg₁D₀_le : g₁ * D₀ ≤ I := by
    rw [← hI_eq, mul_right_comm]; exact Nat.le_mul_of_pos_right _ hg₂
  have hg₁g₂_le : g₁ * g₂ ≤ I := by rw [← hI_eq]; exact Nat.le_mul_of_pos_right _ hD₀
  have hg₂_le : g₂ ≤ I := by
    have : 1 ≤ g₁ * D₀ := Nat.mul_pos hg₁ hD₀
    rw [← hI_eq, mul_right_comm, mul_comm]; exact Nat.le_mul_of_pos_right _ this
  have hg₁_le : g₁ ≤ I := by
    have : 1 ≤ g₂ * D₀ := Nat.mul_pos hg₂ hD₀
    rw [← hI_eq, mul_assoc]; exact Nat.le_mul_of_pos_right _ this
  set Pmax := g₁ * D₀
  set P := max Pmax (Pmax / 2 + 2)
  set Q := Pmax / 2
  set B := (P + 1) * (2 * Q + 1)
  have htab := execAlg2Table_spec A σ hσA P Q (by dsimp [P, Q]; omega)
  have hbin := compPascalTable_spec (max g₁ g₂)
  have hbin_ex : ∀ m, m ≤ max g₁ g₂ → ∃ h : m < (compPascalTable (max g₁ g₂)).1.size,
      ((compPascalTable (max g₁ g₂)).1[m]'h).size = m + 1 ∧
      ∀ j (hj : j < ((compPascalTable (max g₁ g₂)).1[m]'h).size),
        ((compPascalTable (max g₁ g₂)).1[m]'h)[j]'hj = m.choose j := by
    intro m hm
    have hlt : m < (compPascalTable (max g₁ g₂)).1.size := by rw [hbin.1]; omega
    exact ⟨hlt, (hbin.2.1 m hm).1, (hbin.2.1 m hm).2⟩
  set tab := (execAlg2Table A σ P Q).1
  set binomArr := (compPascalTable (max g₁ g₂)).1
  have hP1 : P + 1 ≤ 3 * I := by dsimp [P, Pmax]; omega
  have hQ1 : Q + 1 ≤ I := by dsimp [Q, Pmax]; omega
  have h2Q1 : 2 * Q + 1 ≤ 2 * I := by dsimp [Q, Pmax]; omega
  have hB_le : B ≤ 6 * I ^ 2 := by
    calc B = (P + 1) * (2 * Q + 1) := rfl
      _ ≤ (3 * I) * (2 * I) := Nat.mul_le_mul hP1 h2Q1
      _ = 6 * I ^ 2 := by ring
  have hS_le : (Pmax + 1) * (6 * I + 1) ≤ 14 * I ^ 2 := by
    calc (Pmax + 1) * (6 * I + 1) ≤ (2 * I) * (7 * I) := by gcongr <;> omega
      _ = 14 * I ^ 2 := by ring
  set rowOpsBound : ℕ := 3 * B + (Pmax + 1) * (6 * I + 1) + 3 +
    g₂ * (38 * ((Pmax + 1) * (6 * I + 1)) * B) + (g₂ / 2 + 1) * (18 * I ^ 2 + 12)
  set rowSpBound : ℕ := (Pmax + 1) * (6 * I + 1) + 1 + g₂ * (2 * ((Pmax + 1) * (6 * I + 1)))
  have hfold : ∀ m (hm : m ≤ g₁ / 2 + 1),
      let r := (List.range m).foldlM (fun acc j₁ ↦ do
        let row ← execReducedTorusLinkMulRow A σ tab binomArr g₁ g₂ D₀ q₁ j₁
        pure (acc ++ row)) []
      evalSlope A (compSlopeToCoords r.1) =
        ∑ j₁ ∈ Finset.range m, ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
          ((g₁.choose j₁ : R) * (g₂.choose j₂ : R)) •
            (torusCurvePrime A ((((g₁ - 2 * j₁) * D₀ : ℕ) : ℤ))
              ((((g₁ - 2 * j₁) * q₁ : ℕ) : ℤ)) *
              torusCurvePrime A 0 ((g₂ - 2 * j₂ : ℕ) : ℤ)) ∧
        (∀ x ∈ r.1, inSlopeBox Pmax (Pmax + g₁ * q₁ + g₂) x.1 = true) ∧
        r.1.length ≤ m * ((g₂ / 2 + 1) * (6 * I ^ 2 + 2)) ∧
        r.2.ops ≤ m * rowOpsBound ∧
        r.2.space ≤ m * rowSpBound := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldlM_nil, execPure_fst, execPure_ops, execPure_space,
        compSlopeToCoords_nil, evalSlope_zero, Finset.range_zero, Finset.sum_empty,
        List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.length_nil, zero_mul, le_refl,
        and_self]
    | succ m ih =>
      intro hm
      obtain ⟨ih_ev, ih_box, ih_len, ih_ops, ih_sp⟩ := ih (by omega)
      rw [execFoldlM_range_succ]
      dsimp only
      have hr := execReducedTorusLinkMulRow_spec hσA hD₀ hq₁ hg₁ hg₂ hI_eq hbin.1 hbin_ex
        (j₁ := m) htab.1
      simp only [execBind_fst, execBind_ops, execBind_space, execPure_fst, execPure_ops,
        execPure_space, compSlopeToCoords_append, evalSlope_add, List.length_append, add_zero]
      refine ⟨?_, fun x hx ↦ ?_, ?_, ?_, ?_⟩
      · rw [ih_ev, hr.1]
        rw [Finset.sum_range_succ (fun j₁ ↦ ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
          ((g₁.choose j₁ : R) * (g₂.choose j₂ : R)) •
            (torusCurvePrime A (((g₁ - 2 * j₁) * D₀ : ℕ) : ℤ)
              (((g₁ - 2 * j₁) * q₁ : ℕ) : ℤ) *
              torusCurvePrime A 0 ((g₂ - 2 * j₂ : ℕ) : ℤ))) m]
      · rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact ih_box x hx
        · exact hr.2.1 x hx
      · have hlen := hr.2.2.1
        dsimp only [tab, binomArr, P, Q, Pmax] at ih_len hlen ⊢
        rw [Nat.succ_mul]; omega
      · have hops := hr.2.2.2.1
        dsimp only [tab, binomArr, rowOpsBound, B] at ih_ops hops ⊢
        dsimp only [P, Q] at ih_ops hops ⊢
        dsimp only [Pmax] at ih_ops hops ⊢
        rw [Nat.succ_mul]; omega
      · have hsp := hr.2.2.2.2
        dsimp only [tab, binomArr, P, Q, Pmax, rowSpBound] at ih_sp hsp ⊢
        rw [Nat.succ_mul]; omega
  have hf := hfold (g₁ / 2 + 1) le_rfl
  set slopeExec := execReducedTorusLinkMulSlope A σ D₀ q₁ g₁ g₂
  have hl1 : torusLink (R := R) A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) =
      ∑ j₁ ∈ Finset.range (g₁ / 2 + 1),
        (g₁.choose j₁ : R) •
          torusCurvePrime A ((((g₁ - 2 * j₁) * D₀ : ℕ) : ℤ)) ((((g₁ - 2 * j₁) * q₁ : ℕ) : ℤ)) := by
    have hgcd : Int.gcd ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) = g₁ := by
      rw [Nat.cast_mul, Nat.cast_mul, Int.gcd_mul_left, htcop, mul_one, Int.natAbs_natCast]
    have hg₁Z : (g₁ : ℤ) ≠ 0 := by exact_mod_cast (by omega : g₁ ≠ 0)
    have h :=
      torusLink_eq_sum_torusCurvePrime (R := R) A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ)
    dsimp only at h
    rw [hgcd, show ((g₁ * D₀ : ℕ) : ℤ) / (g₁ : ℤ) = (D₀ : ℤ) by
          rw [Nat.cast_mul]; exact Int.mul_ediv_cancel_left _ hg₁Z,
        show ((g₁ * q₁ : ℕ) : ℤ) / (g₁ : ℤ) = (q₁ : ℤ) by
          rw [Nat.cast_mul]; exact Int.mul_ediv_cancel_left _ hg₁Z] at h
    refine h.trans (Finset.sum_congr rfl fun j₁ _ ↦ ?_)
    simp [Nat.cast_mul]
  have hl2 : torusLink (R := R) A 0 (g₂ : ℤ) =
      ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
        (g₂.choose j₂ : R) • torusCurvePrime A 0 ((g₂ - 2 * j₂ : ℕ) : ℤ) := by
    have hgcd : Int.gcd (0 : ℤ) (g₂ : ℤ) = g₂ := by simp
    have hg₂Z : (g₂ : ℤ) ≠ 0 := by exact_mod_cast (by omega : g₂ ≠ 0)
    have h := torusLink_eq_sum_torusCurvePrime (R := R) A 0 (g₂ : ℤ)
    dsimp only at h
    rw [hgcd, Int.zero_ediv, Int.ediv_self hg₂Z] at h
    refine h.trans (Finset.sum_congr rfl fun j₂ _ ↦ ?_)
    simp
  have hslope_ev : evalSlope A (compSlopeToCoords slopeExec.1) =
      torusLink A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) * torusLink A 0 (g₂ : ℤ) := by
    dsimp only [slopeExec]
    rw [execReducedTorusLinkMulSlope]
    simp only [execBind_fst, compSlopeToCoords_dedupSlopeBox]
    rw [hf.1, hl1, hl2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hslope_clean_wide : CompSlopeClean Pmax (Pmax + g₁ * q₁ + g₂) slopeExec.1 := by
    dsimp only [slopeExec]
    rw [execReducedTorusLinkMulSlope]
    simp only [execBind_fst]
    exact compSlopeClean_dedup hf.2.1
  have hslope_bd : BoundedSlopeCoords I (2 * I) (compSlopeToCoords slopeExec.1) := by
    have hbd0 : BoundedSlopeCoords (g₁ * D₀) (g₁ * q₁ + g₂) (compSlopeToCoords slopeExec.1) := by
      rw [boundedSlopeCoords_iff_mem_coordSpan A, hslope_ev]
      have hm := coordSpan_mul A
        (torusLink_mem_coordSpan A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ))
        (torusLink_mem_coordSpan A 0 (g₂ : ℤ))
      exact coordSpan_mono A (by simp [Int.natAbs_mul]) (by simp [Int.natAbs_mul]) hm
    have hq₁_le : g₁ * q₁ ≤ I := (Nat.mul_le_mul_left g₁ (le_of_lt hq₁)).trans hg₁D₀_le
    exact boundedSlopeCoords_mono (by omega) (by omega) hbd0
  have hslope_clean : CompSlopeClean I (2 * I) slopeExec.1 :=
    compSlopeClean_of_bounded hslope_clean_wide hslope_bd
  have hslope_len : slopeExec.1.length ≤ 10 * I ^ 2 := by
    have h := compSlopeClean_length_le hslope_clean
    have hprod : (I + 1) * (2 * (2 * I) + 1) ≤ 10 * I ^ 2 := by
      calc (I + 1) * (2 * (2 * I) + 1) ≤ (2 * I) * (5 * I) := by gcongr <;> omega
        _ = 10 * I ^ 2 := by ring
    exact h.trans hprod
  have hslope_poly_len : ∀ x ∈ slopeExec.1, x.2.length ≤ I := by
    intro x hx
    have h := (compSlopeClean_boundedSlopeCoords hslope_clean hslope_bd x hx).2
    have hm : min I (2 * I) / 2 + 1 ≤ I := by omega
    exact h.trans hm
  have hmt := compSlopeToMT_bounded_props (compSlopeClean_nodup hslope_clean) hslope_bd
  have hmt_len : res.1.length ≤ 20 * I ^ 3 := by
    dsimp only [res]
    rw [execReducedTorusLinkMulMT, execBind_fst]
    calc (compSlopeToMT slopeExec.1).1.length
        ≤ slopeExec.1.length * (min I (2 * I) / 2 + 1) := hmt.1
      _ ≤ (10 * I ^ 2) * I := Nat.mul_le_mul hslope_len (by omega)
      _ = 10 * I ^ 3 := by ring
      _ ≤ 20 * I ^ 3 := by omega
  have hmt_bd : ∀ x ∈ res.1,
      2 * x.1.1 + x.1.2.p.natAbs ≤ I ∧ 2 * x.1.1 + x.1.2.q.natAbs ≤ 2 * I := by
    dsimp only [res]
    rw [execReducedTorusLinkMulMT, execBind_fst]
    exact hmt.2.2.2
  have hev : evalMT A (compMTToCoords res.1) =
      torusLink A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) * torusLink A 0 (g₂ : ℤ) := by
    dsimp only [res]
    rw [execReducedTorusLinkMulMT, execBind_fst, compMTToCoords_compSlopeToMT,
      evalMT_slopeToMTCoords, hslope_ev]
  have heq_red : compMTToCoords res.1 = reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂ := by
    apply evalMT_injective A
    rw [hev, evalMT_reducedTorusLinkMulMT hσA hD₀ hq₁ htcop g₁ g₂]
  have hI2 : 1 ≤ I ^ 2 := Nat.one_le_pow 2 I hI
  have hI3 : 1 ≤ I ^ 3 := Nat.one_le_pow 3 I hI
  have hI4 : 1 ≤ I ^ 4 := Nat.one_le_pow 4 I hI
  have hI5 : 1 ≤ I ^ 5 := Nat.one_le_pow 5 I hI
  have hI6 : 1 ≤ I ^ 6 := Nat.one_le_pow 6 I hI
  have hI2_le_I6 : I ^ 2 ≤ I ^ 6 := Nat.pow_le_pow_right hI (by omega)
  have hI3_le_I6 : I ^ 3 ≤ I ^ 6 := Nat.pow_le_pow_right hI (by omega)
  have hI4_le_I6 : I ^ 4 ≤ I ^ 6 := Nat.pow_le_pow_right hI (by omega)
  have hI5_le_I6 : I ^ 5 ≤ I ^ 6 := Nat.pow_le_pow_right hI (by omega)
  have hg12_prod : (g₁ / 2 + 1) * (g₂ + 1) ≤ 4 * I := by
    have h1 : g₁ / 2 + 1 ≤ 2 * g₁ := by omega
    have h2 : g₂ + 1 ≤ 2 * g₂ := by omega
    calc (g₁ / 2 + 1) * (g₂ + 1) ≤ (2 * g₁) * (2 * g₂) := Nat.mul_le_mul h1 h2
      _ = 4 * (g₁ * g₂) := by ring
      _ ≤ 4 * I := Nat.mul_le_mul_left 4 hg₁g₂_le
  have htab_ops : (execAlg2Table A σ P Q).2.ops ≤ 7668 * I ^ 6 := by
    have h1 : 71 * (P + 1) * (Q + 1) * B ^ 2 ≤ 7668 * I ^ 6 := by
      calc 71 * (P + 1) * (Q + 1) * B ^ 2
          ≤ 71 * (3 * I) * I * (6 * I ^ 2) ^ 2 := by gcongr
        _ = 7668 * I ^ 6 := by ring
    exact htab.2.1.trans h1
  have htab_sp : (execAlg2Table A σ P Q).2.space ≤ 36 * I ^ 4 := by
    have h1 : 2 * (P + 1) * (Q + 1) * B ≤ 36 * I ^ 4 := by
      calc 2 * (P + 1) * (Q + 1) * B
          ≤ 2 * (3 * I) * I * (6 * I ^ 2) := by gcongr
        _ = 36 * I ^ 4 := by ring
    exact htab.2.2.trans h1
  have hbin_ops : (compPascalTable (max g₁ g₂)).2.ops ≤ 6 * I ^ 2 := by
    have h1 : (max g₁ g₂ + 1) * (max g₁ g₂ + 2) ≤ 6 * I ^ 2 := by
      calc (max g₁ g₂ + 1) * (max g₁ g₂ + 2) ≤ (2 * I) * (3 * I) := by gcongr <;> omega
        _ = 6 * I ^ 2 := by ring
    exact hbin.2.2.1.trans h1
  have hbin_sp : (compPascalTable (max g₁ g₂)).2.space ≤ 6 * I ^ 2 := by
    have h1 : (max g₁ g₂ + 1) * (max g₁ g₂ + 2) ≤ 6 * I ^ 2 := by
      calc (max g₁ g₂ + 1) * (max g₁ g₂ + 2) ≤ (2 * I) * (3 * I) := by gcongr <;> omega
        _ = 6 * I ^ 2 := by ring
    exact hbin.2.2.2.trans h1
  have hfold_ops : (g₁ / 2 + 1) * rowOpsBound ≤ 14000 * I ^ 5 := by
    have h1 : (g₁ / 2 + 1) * (3 * B + (Pmax + 1) * (6 * I + 1) + 3) ≤ 70 * I ^ 3 := by
      have hg1d : g₁ / 2 + 1 ≤ 2 * I := by omega
      have hrb : 3 * B + (Pmax + 1) * (6 * I + 1) + 3 ≤ 35 * I ^ 2 := by omega
      calc (g₁ / 2 + 1) * (3 * B + (Pmax + 1) * (6 * I + 1) + 3)
          ≤ (2 * I) * (35 * I ^ 2) := Nat.mul_le_mul hg1d hrb
        _ = 70 * I ^ 3 := by ring
    have h2 : (g₁ / 2 + 1) * (g₂ * (38 * ((Pmax + 1) * (6 * I + 1)) * B)) ≤
        12768 * I ^ 5 := by
      have hg12 : (g₁ / 2 + 1) * g₂ ≤ 4 * I := by
        calc (g₁ / 2 + 1) * g₂ ≤ (g₁ / 2 + 1) * (g₂ + 1) := Nat.mul_le_mul_left _ (by omega)
          _ ≤ 4 * I := hg12_prod
      have hsb : 38 * ((Pmax + 1) * (6 * I + 1)) * B ≤ 3192 * I ^ 4 := by
        calc 38 * ((Pmax + 1) * (6 * I + 1)) * B
            ≤ 38 * (14 * I ^ 2) * (6 * I ^ 2) := by gcongr
          _ = 3192 * I ^ 4 := by ring
      calc (g₁ / 2 + 1) * (g₂ * (38 * ((Pmax + 1) * (6 * I + 1)) * B))
          = ((g₁ / 2 + 1) * g₂) * (38 * ((Pmax + 1) * (6 * I + 1)) * B) := by ring
        _ ≤ (4 * I) * (3192 * I ^ 4) := Nat.mul_le_mul hg12 hsb
        _ = 12768 * I ^ 5 := by ring
    have h3 : (g₁ / 2 + 1) * ((g₂ / 2 + 1) * (18 * I ^ 2 + 12)) ≤ 120 * I ^ 3 := by
      have hg12' : (g₁ / 2 + 1) * (g₂ / 2 + 1) ≤ 4 * I :=
        (Nat.mul_le_mul_left _ (by omega : g₂ / 2 + 1 ≤ g₂ + 1)).trans hg12_prod
      have hrb : 18 * I ^ 2 + 12 ≤ 30 * I ^ 2 := by omega
      calc (g₁ / 2 + 1) * ((g₂ / 2 + 1) * (18 * I ^ 2 + 12))
          = ((g₁ / 2 + 1) * (g₂ / 2 + 1)) * (18 * I ^ 2 + 12) := by ring
        _ ≤ (4 * I) * (30 * I ^ 2) := Nat.mul_le_mul hg12' hrb
        _ = 120 * I ^ 3 := by ring
    have hsum : (g₁ / 2 + 1) * rowOpsBound =
        (g₁ / 2 + 1) * (3 * B + (Pmax + 1) * (6 * I + 1) + 3) +
        (g₁ / 2 + 1) * (g₂ * (38 * ((Pmax + 1) * (6 * I + 1)) * B)) +
        (g₁ / 2 + 1) * ((g₂ / 2 + 1) * (18 * I ^ 2 + 12)) := by
      dsimp [rowOpsBound]; ring
    have hI3_le_I5 : I ^ 3 ≤ I ^ 5 := Nat.pow_le_pow_right hI (by omega)
    omega
  have hfold_sp : (g₁ / 2 + 1) * rowSpBound ≤ 200 * I ^ 3 := by
    have hg1d : g₁ / 2 + 1 ≤ 2 * I := by omega
    have hg12 : (g₁ / 2 + 1) * g₂ ≤ 4 * I := by
      calc (g₁ / 2 + 1) * g₂ ≤ (g₁ / 2 + 1) * (g₂ + 1) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 4 * I := hg12_prod
    have h1 : (g₁ / 2 + 1) * ((Pmax + 1) * (6 * I + 1) + 1) ≤ 30 * I ^ 3 := by
      have : (Pmax + 1) * (6 * I + 1) + 1 ≤ 15 * I ^ 2 := by omega
      calc (g₁ / 2 + 1) * ((Pmax + 1) * (6 * I + 1) + 1)
          ≤ (2 * I) * (15 * I ^ 2) := Nat.mul_le_mul hg1d this
        _ = 30 * I ^ 3 := by ring
    have h2 : (g₁ / 2 + 1) * (g₂ * (2 * ((Pmax + 1) * (6 * I + 1)))) ≤ 112 * I ^ 3 := by
      calc (g₁ / 2 + 1) * (g₂ * (2 * ((Pmax + 1) * (6 * I + 1))))
          = ((g₁ / 2 + 1) * g₂) * (2 * ((Pmax + 1) * (6 * I + 1))) := by ring
        _ ≤ (4 * I) * (2 * (14 * I ^ 2)) := by gcongr
        _ = 112 * I ^ 3 := by ring
    have hsum : (g₁ / 2 + 1) * rowSpBound =
        (g₁ / 2 + 1) * ((Pmax + 1) * (6 * I + 1) + 1) +
        (g₁ / 2 + 1) * (g₂ * (2 * ((Pmax + 1) * (6 * I + 1)))) := by
      dsimp [rowSpBound]; ring
    omega
  have hraw_len : ((List.range (g₁ / 2 + 1)).foldlM (fun acc j₁ ↦ do
      let row ← execReducedTorusLinkMulRow A σ tab binomArr g₁ g₂ D₀ q₁ j₁
      pure (acc ++ row)) []).1.length ≤ 32 * I ^ 3 := by
    have h12 : (g₁ / 2 + 1) * (g₂ / 2 + 1) ≤ 4 * I :=
      (Nat.mul_le_mul_left _ (by omega : g₂ / 2 + 1 ≤ g₂ + 1)).trans hg12_prod
    have h6 : 6 * I ^ 2 + 2 ≤ 8 * I ^ 2 := by omega
    calc _ ≤ (g₁ / 2 + 1) * ((g₂ / 2 + 1) * (6 * I ^ 2 + 2)) := hf.2.2.1
      _ = ((g₁ / 2 + 1) * (g₂ / 2 + 1)) * (6 * I ^ 2 + 2) := by ring
      _ ≤ (4 * I) * (8 * I ^ 2) := Nat.mul_le_mul h12 h6
      _ = 32 * I ^ 3 := by ring
  have hbox_dedup : (Pmax + 1) * (2 * (Pmax + g₁ * q₁ + g₂) + 1) ≤ 14 * I ^ 2 := by
    have hq₁_le : g₁ * q₁ ≤ I := (Nat.mul_le_mul_left g₁ (le_of_lt hq₁)).trans hg₁D₀_le
    calc (Pmax + 1) * (2 * (Pmax + g₁ * q₁ + g₂) + 1)
        ≤ (2 * I) * (7 * I) := by gcongr <;> omega
      _ = 14 * I ^ 2 := by ring
  have hmt_ops : (compSlopeToMT slopeExec.1).2.ops ≤ 20 * I ^ 3 + 10 * I ^ 2 + 1 := by
    have hsum : (slopeExec.1.map fun x ↦ x.2.length).sum ≤ 10 * I ^ 3 := by
      clear hmt hfold
      have hlen_sum : ∀ l : CompSlope R, (∀ x ∈ l, x.2.length ≤ I) →
          (l.map fun x ↦ x.2.length).sum ≤ l.length * I := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have hx := hl x (by simp); have ih' := ih (fun y hy ↦ hl y (by simp [hy])); omega
      calc (slopeExec.1.map fun x ↦ x.2.length).sum
          ≤ slopeExec.1.length * I := hlen_sum slopeExec.1 hslope_poly_len
        _ ≤ (10 * I ^ 2) * I := Nat.mul_le_mul_right I hslope_len
        _ = 10 * I ^ 3 := by ring
    have h1 : slopeExec.1.length * (min I (2 * I) / 2 + 1) ≤ 10 * I ^ 3 := by
      calc slopeExec.1.length * (min I (2 * I) / 2 + 1)
          ≤ (10 * I ^ 2) * I := Nat.mul_le_mul hslope_len (by omega)
        _ = 10 * I ^ 3 := by ring
    have ho := hmt.2.1
    omega
  have hmt_sp : (compSlopeToMT slopeExec.1).2.space ≤ 10 * I ^ 3 + 1 := by
    have h1 : slopeExec.1.length * (min I (2 * I) / 2 + 1) ≤ 10 * I ^ 3 := by
      calc slopeExec.1.length * (min I (2 * I) / 2 + 1)
          ≤ (10 * I ^ 2) * I := Nat.mul_le_mul hslope_len (by omega)
        _ = 10 * I ^ 3 := by ring
    have hs := hmt.2.2.1
    omega
  refine ⟨hev, heq_red, hmt_len, hmt_bd, ?_, ?_⟩
  · dsimp only [res]
    rw [execReducedTorusLinkMulMT, execBind_ops]
    change slopeExec.2.ops + (compSlopeToMT slopeExec.1).2.ops ≤ 25000 * I ^ 6
    have hslope_ops : slopeExec.2.ops ≤ 22000 * I ^ 6 := by
      dsimp only [slopeExec]
      rw [execReducedTorusLinkMulSlope]
      dsimp only
      simp only [execBind_ops, tickCost_ops, dedupSlopeBox_ops]
      refine le_trans (Nat.add_le_add htab_ops (Nat.add_le_add hbin_ops
        (Nat.add_le_add (hf.2.2.2.1.trans hfold_ops)
          (Nat.add_le_add_right (Nat.add_le_add hraw_len hbox_dedup) 1)))) ?_
      omega
    omega
  · dsimp only [res]
    rw [execReducedTorusLinkMulMT, execBind_space]
    change slopeExec.2.space + (compSlopeToMT slopeExec.1).2.space ≤ 2000 * I ^ 6
    have hslope_sp : slopeExec.2.space ≤ 300 * I ^ 4 := by
      dsimp only [slopeExec]
      rw [execReducedTorusLinkMulSlope]
      dsimp only
      simp only [execBind_space, tickCost_space, dedupSlopeBox_space]
      have hI2_le_I4 : I ^ 2 ≤ I ^ 4 := Nat.pow_le_pow_right hI (by omega)
      have hI3_le_I4 : I ^ 3 ≤ I ^ 4 := Nat.pow_le_pow_right hI (by omega)
      refine le_trans (Nat.add_le_add htab_sp (Nat.add_le_add hbin_sp
        (Nat.add_le_add (hf.2.2.2.2.trans hfold_sp) (Nat.add_le_add_right hbox_dedup 1)))) ?_
      omega
    omega

/-! ### 2. Computable Fast Multicurve Multiplication and Intrinsic Theorem 1.1 -/

/-- Computable `ExecM`-instrumented fast algorithm for multiplying two multicurves
$m, m' \in \mathcal{M}$ on $\Sigma_{1,1}$, returning `CompM R` coordinates paired with intrinsic
`ExecCost`. -/
def execMulticurveMulM [DecidableEq R] (A : Rˣ) (σ : R →+* R) (m m' : Multicurve) :
    ExecM (CompM R) :=
  let I : ℕ := m.intersectionNumber m'
  if I = 0 then do
    tickCost 1 1
    pure [((m.peripheralCount + m'.peripheralCount,
      HalfPlane.toHalfPlane (m.slope.p + m'.slope.p) (m.slope.q + m'.slope.q)), 1)]
  else do
    let p := m.slope.p
    let q := m.slope.q
    let r := m'.slope.p
    let s := m'.slope.q
    let γ := fastPreprocessSL2 p q r s
    let p₁ : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁Full : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let g₂ : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    let gcdRes := posEuclidGCDWithSteps p₁ q₁Full
    tickOps gcdRes.2
    let g₁ : ℕ := gcdRes.1
    let D₀ : ℕ := p₁ / g₁
    let q₁ : ℕ := q₁Full / g₁
    let cRed ← execReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂
    let mRed ← compMTToM A (3 * I) I I (2 * I) cRed
    let mRot ← compSL2M γ⁻¹ mRed
    compShiftPeripheral (m.peripheralCount + m'.peripheralCount) mRot

/-- Exact correctness and $O(i(m, m')^6)$ intrinsic `ExecM` cost bounds for
`execMulticurveMulM` when $i(m, m') \ge 1$. -/
theorem execMulticurveMulM_spec_of_pos [DecidableEq R] {A : Rˣ} {σ : R →+* R}
    (hσA : σ A.val = (↑A⁻¹ : R)) (m m' : Multicurve) (hI : 1 ≤ m.intersectionNumber m') :
    let I : ℕ := m.intersectionNumber m'
    let res := execMulticurveMulM A σ m m'
    evalM A (compMToCoords res.1) = m.toSkein A * m'.toSkein A ∧
      compMToCoords res.1 = (mBasis A).repr (m.toSkein A * m'.toSkein A) ∧
      compMToCoords res.1 = multicurveMulM A σ m m' ∧
      res.2.ops ≤ 30000 * I ^ 6 ∧
      res.2.space ≤ 3000 * I ^ 6 := by
  intro I res
  have hI_ne : I ≠ 0 := by omega
  have hI6 : 1 ≤ I ^ 6 := Nat.one_le_pow 6 I hI
  have hI3_le : I ^ 3 ≤ I ^ 6 := Nat.pow_le_pow_right hI (by omega)
  have hI5_le : I ^ 5 ≤ I ^ 6 := Nat.pow_le_pow_right hI (by omega)
  obtain ⟨hg₁_pos, hg₂_pos, hD₀_pos, hq₁_lt, hI_eq, hp₁_le, htcop, hsl2_pq, hsl2_rs⟩ :=
    multicurveMul_pos_invariants A hI_ne
  set p := m.slope.p
  set q := m.slope.q
  set r := m'.slope.p
  set s := m'.slope.q
  set γ := fastPreprocessSL2 p q r s
  set p₁ : ℕ :=
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
  set q₁Full : ℕ :=
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
  set g₂ : ℕ :=
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
  set gcdRes := posEuclidGCDWithSteps p₁ q₁Full
  set g₁ : ℕ := gcdRes.1
  set D₀ : ℕ := p₁ / g₁
  set q₁ : ℕ := q₁Full / g₁
  have hred := execReducedTorusLinkMulMT_spec (A := A) hσA hD₀_pos hq₁_lt htcop hg₁_pos hg₂_pos
    hI_eq
  set cRedExec := execReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂
  set mRedExec := compMTToM A (3 * I) I I (2 * I) cRedExec.1
  set mRotExec := compSL2M γ⁻¹ mRedExec.1
  set mShExec := compShiftPeripheral (m.peripheralCount + m'.peripheralCount) mRotExec.1
  have hmRed := compMTToM_bounded_spec A hI hred.2.2.1 hred.2.2.2.1
  have hperiph_pull :
      m.toSkein (R := R) A * m'.toSkein A =
        boundaryLoop A ^ (m.peripheralCount + m'.peripheralCount) *
          (torusLink A p q * torusLink A r s) := by
    rw [Multicurve.toSkein_def, Multicurve.toSkein_def, pow_add, mul_assoc,
      ← mul_assoc (torusLink A p q),
      ← ((commute_boundaryLoop A (torusLink A p q)).pow_left m'.peripheralCount).eq,
      mul_assoc, mul_assoc]
  have hev : evalM A (compMToCoords res.1) = m.toSkein A * m'.toSkein A := by
    dsimp only [res]
    rw [execMulticurveMulM, ite_eq_right hI_ne]
    simp only [execBind_fst]
    change evalM A (compMToCoords mShExec.1) = _
    rw [compMToCoords_shiftPeripheral, evalM_coordShiftPeripheral, compMToCoords_SL2M,
      evalM_coordSL2M, compMTToM_correct, evalM_mtToMCoords, hred.1, ← hsl2_pq, ← hsl2_rs,
      ← map_mul, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply,
      hperiph_pull]
  have hrepr : compMToCoords res.1 = (mBasis A).repr (m.toSkein A * m'.toSkein A) := by
    rw [← hev, repr_evalM]
  have hcmul : compMToCoords res.1 = multicurveMulM A σ m m' := by
    rw [hrepr, (multicurveMulM_correct hσA m m').2]
  have hgcd_ops : gcdRes.2 ≤ 8 * I ^ 6 := by
    have hlog_le : Nat.log 2 (min p₁ q₁Full + 1) ≤ min p₁ q₁Full + 1 := by
      rcases eq_or_ne (min p₁ q₁Full + 1) 0 with h0 | hne
      · omega
      · exact (Nat.log_lt_self 2 hne).le
    have hmin_le : min p₁ q₁Full ≤ I := le_trans (Nat.min_le_left _ _) hp₁_le
    have hlog_bd : Nat.log 2 (min p₁ q₁Full + 1) ≤ I + 1 :=
      hlog_le.trans (Nat.add_le_add_right hmin_le 1)
    have hstep := posEuclidGCDWithSteps_snd_le p₁ q₁Full
    have hI_le_I6 : I ≤ I ^ 6 := Nat.le_self_pow (by omega) I
    dsimp only [gcdRes] at hI_le_I6 ⊢
    omega
  refine ⟨hev, hrepr, hcmul, ?_, ?_⟩
  · dsimp only [res]
    rw [execMulticurveMulM, ite_eq_right hI_ne]
    simp only [execBind_ops, tickOps_ops]
    change gcdRes.2 + (cRedExec.2.ops + (mRedExec.2.ops +
        (mRotExec.2.ops + mShExec.2.ops))) ≤ 30000 * I ^ 6
    have hmRot_ops : mRotExec.2.ops ≤ 20 * I ^ 3 + 1 := by
      dsimp only [mRotExec]; rw [compSL2M_ops]
      have h1 := hmRed.1; dsimp only [mRedExec, cRedExec, I] at h1 ⊢; omega
    have hmSh_ops : mShExec.2.ops ≤ 20 * I ^ 3 + 1 := by
      dsimp only [mShExec]; rw [compShiftPeripheral_ops]
      have hmRot_len : mRotExec.1.length = mRedExec.1.length := compSL2M_length _ _
      have h1 := hmRed.1; dsimp only [mRotExec, mRedExec, cRedExec, I] at hmRot_len h1 ⊢; omega
    have ho1 := hred.2.2.2.2.1
    have ho2 := hmRed.2.1
    dsimp only [mShExec, mRotExec, mRedExec, cRedExec] at hmRot_ops hmSh_ops ho1 ho2 ⊢
    dsimp only [I] at hmRot_ops hmSh_ops ho1 ho2 hgcd_ops hI3_le hI5_le hI6 ⊢
    omega
  · dsimp only [res]
    rw [execMulticurveMulM, ite_eq_right hI_ne]
    simp only [execBind_space, tickOps_space, zero_add]
    change cRedExec.2.space + (mRedExec.2.space +
        (mRotExec.2.space + mShExec.2.space)) ≤ 3000 * I ^ 6
    have hmRot_sp : mRotExec.2.space = 0 := compSL2M_space _ _
    have hmSh_sp : mShExec.2.space = 0 := compShiftPeripheral_space _ _
    rw [hmRot_sp, hmSh_sp, add_zero, add_zero]
    have hs1 := hred.2.2.2.2.2
    have hs2 := hmRed.2.2
    dsimp only [mRedExec, cRedExec, I] at hs1 hs2 hI5_le hI6 ⊢
    omega

/-- Computable `ExecM`-instrumented Theorem 1.1 (L133--135): there exists an
explicit universal constant $C > 0$ (independent of $R$, $A$, $\sigma$, and $m, m'$) such that the
computable algorithm `execMulticurveMulM` computes the product $m \cdot m'$ in $K_A(\Sigma_{1,1})$
in `CompM R` using at most $C (i(m, m')^6 + 1)$ intrinsic `ExecM` operations and space units
(after at most $2 \lfloor \log_2(\min(|r|, |s|) + 1) \rfloor + 4$ Euclidean preprocessing steps). -/
theorem execTheorem_algthm :
    ∃ C : ℕ, 0 < C ∧
      ∀ {R : Type*} [CommRing R] [DecidableEq R] (A : Rˣ) (σ : R →+* R),
        σ A.val = (↑A⁻¹ : R) →
          ∀ m m' : Multicurve,
            let res := execMulticurveMulM A σ m m'
            evalM A (compMToCoords res.1) = m.toSkein A * m'.toSkein A ∧
            compMToCoords res.1 = (mBasis A).repr (m.toSkein A * m'.toSkein A) ∧
            compMToCoords res.1 = multicurveMulM A σ m m' ∧
            res.2.ops ≤ C * (m.intersectionNumber m' ^ 6 + 1) ∧
            res.2.space ≤ C * (m.intersectionNumber m' ^ 6 + 1) ∧
            multicurveMulEuclidSteps m m' ≤
              2 * Nat.log 2 (min m'.slope.p.natAbs m'.slope.q.natAbs + 1) + 4 := by
  refine ⟨30000, by omega, fun {R} _ _ A σ hσA m m' ↦ ?_⟩
  by_cases hI : 1 ≤ m.intersectionNumber m'
  · have h := execMulticurveMulM_spec_of_pos hσA m m' hI
    exact ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2.1; omega, by have := h.2.2.2.2; omega,
      multicurveMulEuclidSteps_le m m'⟩
  · have h0 : m.intersectionNumber m' = 0 := by omega
    have hmul := multicurveMulM_correct (R := R) hσA m m'
    have heq : compMToCoords (execMulticurveMulM A σ m m').1 = multicurveMulM A σ m m' := by
      rw [execMulticurveMulM, ite_eq_left h0,
        multicurveMulM_eq_of_intersectionNumber_zero A σ h0]
      simp only [execBind_fst, execPure_fst, compMToCoords_cons, compMToCoords_nil, add_zero]
    have hops : (execMulticurveMulM A σ m m').2.ops = 1 := by
      rw [execMulticurveMulM, ite_eq_left h0]
      simp only [execBind_ops, tickCost_ops, execPure_ops, add_zero]
    have hsp : (execMulticurveMulM A σ m m').2.space = 1 := by
      rw [execMulticurveMulM, ite_eq_left h0]
      simp only [execBind_space, tickCost_space, execPure_space, add_zero]
    have hev : evalM A (compMToCoords (execMulticurveMulM A σ m m').1) =
        m.toSkein A * m'.toSkein A := by
      rw [heq, hmul.1]
    have hrepr : compMToCoords (execMulticurveMulM A σ m m').1 =
        (mBasis A).repr (m.toSkein A * m'.toSkein A) := by
      rw [heq, hmul.2]
    refine ⟨hev, hrepr, heq, ?_, ?_, multicurveMulEuclidSteps_le m m'⟩
    · rw [hops]; omega
    · rw [hsp]; omega

/-- Homogeneous $O(i(m, m')^6)$ intrinsic `ExecM` time and space bound for
`execMulticurveMulM` on intersecting multicurves $i(m, m') \ge 1$. -/
theorem execTheorem_algthm_pos :
    ∃ C : ℕ, 0 < C ∧
      ∀ {R : Type*} [CommRing R] [DecidableEq R] (A : Rˣ) (σ : R →+* R),
        σ A.val = (↑A⁻¹ : R) →
          ∀ m m' : Multicurve, 1 ≤ m.intersectionNumber m' →
            let res := execMulticurveMulM A σ m m'
            evalM A (compMToCoords res.1) = m.toSkein A * m'.toSkein A ∧
            res.2.ops ≤ C * m.intersectionNumber m' ^ 6 ∧
            res.2.space ≤ C * m.intersectionNumber m' ^ 6 := by
  refine ⟨30000, by omega, fun A σ hσA m m' hI ↦ ?_⟩
  have h := execMulticurveMulM_spec_of_pos hσA m m' hI
  exact ⟨h.1, h.2.2.2.1, by have := h.2.2.2.2; omega⟩

end ExecComplexity

end Papers.arxiv_2405_20159

