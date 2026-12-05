module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Roger Lin, Shu-Yen Pan, "A
   Recursive Relation for Bipartition Numbers", arXiv:2406.14851,
   https://arxiv.org/abs/2406.14851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14851.Basic
public import PaperLib.Combinatorics.Young.LusztigSymbol

/-!
# The Bipartition Bridge, Special Symbols, and Special Partners

Formalization of Section 3.1 and the first half of Section 3.2 of Yen-Chi Roger Lin and Shu-Yen Pan,
*A Recursive Relation for Bipartition Numbers* (`arXiv:2406.14851v1`):
`upsilonBipartitionEquiv`, descending-order row/part formulas, degeneracy equivalence,
even-defect cardinality (`\label{0305}`), `IsSpecialSymbol`, `IsSpecialClass`, `specialPartner`,
and uniqueness of special symbols with a fixed entry multiset.

## Main declarations

- `upsilonBipartitionEquiv`, `upsilonBipartitionEquiv_fst_rowLen`,
  `upsilonBipartitionEquiv_snd_rowLen`, `upsilonBipartitionEquiv_fst_parts`,
  `upsilonBipartitionEquiv_snd_parts`, `isDegenerate_upsilonBipartitionEquiv_iff`,
  `isDegenerateBipartition_upsilon_of_isDegenerate`, `card_phi_eq_bipartitionCount`,
  `card_phi_eq_bipartitionCountInt`, `card_phi_two_mul_eq_bipartitionCountInt`,
  `card_phi_eq_bipartitionCountInt_of_even`.
- `IsSpecialSymbol`, `IsSpecialClass`, `specialPartner`,
  `specialPartner_eq_self_of_isSpecialSymbol`, `eq_of_isSpecialSymbol_of_multiset_eq`,
  `multiset_specialPartner`, `isSpecialSymbol_specialPartner`,
  `rank_eq_of_multiset_eq`, `isReduced_iff_of_multiset_eq`,
  `rank_specialPartner`, `defect_specialPartner`, `isReduced_specialPartner_iff`,
  `exists_unique_isSpecialSymbol_of_even_defect`, `upsilon_snd_row_misprint_counterexample`.

## Source correspondence

Source file: `bipartition.tex` (`arXiv:2406.14851v1`), Sections 3.1
and 3.2:

- Section 3.1 (`\label{0305}`, lines 207–223): `upsilonBipartitionEquiv`,
  `upsilonBipartitionEquiv_fst_rowLen`, `upsilonBipartitionEquiv_snd_rowLen`,
  `isDegenerate_upsilonBipartitionEquiv_iff`, `card_phi_eq_bipartitionCount`,
  `card_phi_two_mul_eq_bipartitionCountInt`, `card_phi_eq_bipartitionCountInt_of_even`,
  `upsilon_snd_row_misprint_counterexample`.
- Section 3.2 (lines 245–247): `IsSpecialSymbol`, `IsSpecialClass`, `specialPartner`,
  `eq_of_isSpecialSymbol_of_multiset_eq`, `exists_unique_isSpecialSymbol_of_even_defect`.
-/

public section

namespace Papers.arxiv_2406_14851

open TauCeti.SymmetricFunction
open scoped Finset

/-! ### Section 3.1: Bipartition Bridge, Row Formula, and Cardinality -/

/-- The $\Upsilon$ bijection $\Phi_{n, d} \simeq \mathcal{P}_2(n - \lfloor (d/2)^2 \rfloor)$. -/
def upsilonBipartitionEquiv (n : ℕ) (d : ℤ) (hd : LusztigSymbol.defectShift d ≤ n) :
    ↥(LusztigSymbolClass.phi n d) ≃ Bipartition (n - LusztigSymbol.defectShift d) :=
  LusztigSymbolClass.upsilonEquiv n d hd

/-- Definitional expansion of `upsilonBipartitionEquiv`. -/
theorem upsilonBipartitionEquiv_def (n : ℕ) (d : ℤ) (hd : LusztigSymbol.defectShift d ≤ n) :
    upsilonBipartitionEquiv n d hd = LusztigSymbolClass.upsilonEquiv n d hd := by rfl

/-- Forward evaluation of `upsilonBipartitionEquiv`. -/
@[simp, grind =]
theorem upsilonBipartitionEquiv_apply (n : ℕ) (d : ℤ) (hd : LusztigSymbol.defectShift d ≤ n)
    (x : ↥(LusztigSymbolClass.phi n d)) :
    upsilonBipartitionEquiv n d hd x = LusztigSymbolClass.upsilonEquiv n d hd x := by rfl

/-- Underlying similarity class of `(upsilonBipartitionEquiv n d hd).symm`. -/
@[simp, grind =]
theorem upsilonBipartitionEquiv_symm_apply (n : ℕ) (d : ℤ) (hd : LusztigSymbol.defectShift d ≤ n)
    (b : Bipartition (n - LusztigSymbol.defectShift d)) :
    ((upsilonBipartitionEquiv n d hd).symm b : LusztigSymbolClass) =
      ⟦LusztigSymbol.ofDiagramPair d
        (YoungDiagram.ofPartition b.2.1) (YoungDiagram.ofPartition b.2.2)⟧ := by rfl

/-- Equivalence identity for `(upsilonBipartitionEquiv n d hd).symm`. -/
theorem upsilonBipartitionEquiv_symm_eq (n : ℕ) (d : ℤ) (hd : LusztigSymbol.defectShift d ≤ n)
    (b : Bipartition (n - LusztigSymbol.defectShift d)) :
    (upsilonBipartitionEquiv n d hd).symm b =
      (LusztigSymbolClass.upsilonEquiv n d hd).symm b := by rfl

private lemma upsilon_eq_of_mk {c : LusztigSymbolClass} {Λ : LusztigSymbol}
    (hΛ : (⟦Λ⟧ : LusztigSymbolClass) = c) :
    LusztigSymbolClass.upsilon c =
      (YoungDiagram.ofBetaSet Λ.fst, YoungDiagram.ofBetaSet Λ.snd) := by
  rw [← hΛ, LusztigSymbolClass.upsilon_mk]

/-- Descending-order row formula for the first partition under `upsilonBipartitionEquiv`. -/
theorem upsilonBipartitionEquiv_fst_rowLen {n : ℕ} {d : ℤ} (hd : LusztigSymbol.defectShift d ≤ n)
    (x : ↥(LusztigSymbolClass.phi n d)) {Λ : LusztigSymbol}
    (hΛ : (⟦Λ⟧ : LusztigSymbolClass) = x.1) (r : ℕ) :
    ((upsilonBipartitionEquiv n d hd x).2.1.parts.sort (· ≥ ·)).getD r 0 =
      if hr : r < Λ.fst.card then
        YoungDiagram.betaDescElem Λ.fst ⟨r, hr⟩ - (Λ.fst.card - 1 - r) else 0 := by
  rw [← YoungDiagram.rowLen_ofPartition, upsilonBipartitionEquiv_apply,
    LusztigSymbolClass.upsilonEquiv_apply, YoungDiagram.ofPartition_toPartition rfl,
    upsilon_eq_of_mk hΛ]
  split_ifs with hr <;> [exact YoungDiagram.rowLen_ofBetaSet_lt Λ.fst hr;
    exact YoungDiagram.rowLen_ofBetaSet_ge Λ.fst (Nat.not_lt.mp hr)]

/-- Descending-order row formula for the second partition under `upsilonBipartitionEquiv`. -/
theorem upsilonBipartitionEquiv_snd_rowLen {n : ℕ} {d : ℤ} (hd : LusztigSymbol.defectShift d ≤ n)
    (x : ↥(LusztigSymbolClass.phi n d)) {Λ : LusztigSymbol}
    (hΛ : (⟦Λ⟧ : LusztigSymbolClass) = x.1) (r : ℕ) :
    ((upsilonBipartitionEquiv n d hd x).2.2.parts.sort (· ≥ ·)).getD r 0 =
      if hr : r < Λ.snd.card then
        YoungDiagram.betaDescElem Λ.snd ⟨r, hr⟩ - (Λ.snd.card - 1 - r) else 0 := by
  rw [← YoungDiagram.rowLen_ofPartition, upsilonBipartitionEquiv_apply,
    LusztigSymbolClass.upsilonEquiv_apply,
    YoungDiagram.ofPartition_toPartition (LusztigSymbolClass.card_upsilon_snd_eq x.2),
    upsilon_eq_of_mk hΛ]
  split_ifs with hr <;> [exact YoungDiagram.rowLen_ofBetaSet_lt Λ.snd hr;
    exact YoungDiagram.rowLen_ofBetaSet_ge Λ.snd (Nat.not_lt.mp hr)]

private lemma toPartition_parts_ofBetaSet {m : ℕ} {μ : YoungDiagram} (B : Finset ℕ)
    (hμ : μ = YoungDiagram.ofBetaSet B) (hm : μ.card = m) :
    (μ.toPartition hm).parts = (Multiset.ofList (List.ofFn fun r : Fin B.card ↦
      YoungDiagram.betaDescElem B r - (B.card - 1 - (r : ℕ)))).filter (0 < ·) := by
  subst hμ; rw [YoungDiagram.toPartition_parts]
  set ν := YoungDiagram.ofBetaSet B
  set L := List.ofFn fun r : Fin B.card ↦ YoungDiagram.betaDescElem B r - (B.card - 1 - (r : ℕ))
  have hcol : ν.colLen 0 ≤ B.card := by
    by_contra! hlt
    have hrow := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    rw [YoungDiagram.rowLen_ofBetaSet_ge B le_rfl] at hrow; omega
  have hL : L = ν.rowLens ++ List.replicate (B.card - ν.colLen 0) 0 := by
    refine List.ext_getElem (by simp [L, ν.length_rowLens]; omega) fun i hi _ ↦ ?_
    have hiB : i < B.card := by simpa [L] using hi
    simp only [L, List.getElem_ofFn, List.getElem_append, ν.length_rowLens]
    split_ifs with hlt
    · rw [← YoungDiagram.rowLen_ofBetaSet_lt B hiB, ← YoungDiagram.getD_rowLens,
        List.getD_eq_getElem _ _ (by rw [ν.length_rowLens]; exact hlt)]
    · rw [List.getElem_replicate, ← YoungDiagram.rowLen_ofBetaSet_lt B hiB]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hlt)
  rw [Multiset.filter_coe, show L.filter (fun x ↦ decide (0 < x)) = ν.rowLens by
    rw [hL, List.filter_append, List.filter_eq_self.mpr (fun x hx ↦ by
      simpa using YoungDiagram.pos_of_mem_rowLens ν x hx), List.filter_replicate]; simp]

/-- Parts multiset of the first partition under `upsilonBipartitionEquiv`. -/
theorem upsilonBipartitionEquiv_fst_parts {n : ℕ} {d : ℤ} (hd : LusztigSymbol.defectShift d ≤ n)
    (x : ↥(LusztigSymbolClass.phi n d)) {Λ : LusztigSymbol}
    (hΛ : (⟦Λ⟧ : LusztigSymbolClass) = x.1) :
    (upsilonBipartitionEquiv n d hd x).2.1.parts =
      (Multiset.ofList (List.ofFn fun r : Fin Λ.fst.card ↦
        YoungDiagram.betaDescElem Λ.fst r - (Λ.fst.card - 1 - (r : ℕ)))).filter (0 < ·) := by
  rw [upsilonBipartitionEquiv_apply, LusztigSymbolClass.upsilonEquiv_apply]
  exact toPartition_parts_ofBetaSet Λ.fst (congrArg Prod.fst (upsilon_eq_of_mk hΛ)) rfl

/-- Parts multiset of the second partition under `upsilonBipartitionEquiv`. -/
theorem upsilonBipartitionEquiv_snd_parts {n : ℕ} {d : ℤ} (hd : LusztigSymbol.defectShift d ≤ n)
    (x : ↥(LusztigSymbolClass.phi n d)) {Λ : LusztigSymbol}
    (hΛ : (⟦Λ⟧ : LusztigSymbolClass) = x.1) :
    (upsilonBipartitionEquiv n d hd x).2.2.parts =
      (Multiset.ofList (List.ofFn fun r : Fin Λ.snd.card ↦
        YoungDiagram.betaDescElem Λ.snd r - (Λ.snd.card - 1 - (r : ℕ)))).filter (0 < ·) := by
  rw [upsilonBipartitionEquiv_apply, LusztigSymbolClass.upsilonEquiv_apply]
  exact toPartition_parts_ofBetaSet Λ.snd (congrArg Prod.snd (upsilon_eq_of_mk hΛ))
    (LusztigSymbolClass.card_upsilon_snd_eq x.2)

/-- A defect-$0$ class is degenerate iff its image under `upsilonBipartitionEquiv` is. -/
theorem isDegenerate_upsilonBipartitionEquiv_iff {n : ℕ} (x : ↥(LusztigSymbolClass.phi n 0)) :
    x.1.IsDegenerate ↔ IsDegenerateBipartition (upsilonBipartitionEquiv n 0 (by simp) x) := by
  rw [upsilonBipartitionEquiv_apply, LusztigSymbolClass.isDegenerate_phi_zero_iff_upsilonEquiv,
    isDegenerateBipartition_iff_parts]
  refine ⟨fun hparts ↦ ⟨?_, hparts⟩, And.right⟩
  have h1 := (LusztigSymbolClass.upsilonEquiv n 0 (by simp) x).2.1.parts_sum
  have h2 := (LusztigSymbolClass.upsilonEquiv n 0 (by simp) x).2.2.parts_sum
  have hle := Nat.lt_succ_iff.mp (LusztigSymbolClass.upsilonEquiv n 0 (by simp) x).1.2
  rw [hparts] at h1; omega

/-- A degenerate symbol $\Lambda$ has defect $0$ and degenerate $\Upsilon([\Lambda])$. -/
theorem isDegenerateBipartition_upsilon_of_isDegenerate {Λ : LusztigSymbol} (h : Λ.IsDegenerate) :
    Λ.defect = 0 ∧ IsDegenerateBipartition (upsilonBipartitionEquiv Λ.rank 0 (by simp)
      ⟨(⟦Λ⟧ : LusztigSymbolClass), rfl,
        by simpa using LusztigSymbol.defect_eq_zero_of_isDegenerate h⟩) :=
  ⟨LusztigSymbol.defect_eq_zero_of_isDegenerate h,
    (isDegenerate_upsilonBipartitionEquiv_iff _).mp (LusztigSymbolClass.isDegenerate_mk.mpr h)⟩

/-- Cardinality of $\Phi_{n, d}$ for `LusztigSymbol.defectShift d ≤ n`. -/
theorem card_phi_eq_bipartitionCount {n : ℕ} {d : ℤ} (hd : LusztigSymbol.defectShift d ≤ n) :
    Fintype.card ↥(LusztigSymbolClass.phi n d) =
      bipartitionCount (n - LusztigSymbol.defectShift d) := by
  rw [Fintype.card_congr (upsilonBipartitionEquiv n d hd), bipartitionCount_def]

/-- Integer-extended cardinality of $\Phi_{n, d}$ for all `n : ℕ`, `d : ℤ`. -/
theorem card_phi_eq_bipartitionCountInt (n : ℕ) (d : ℤ) :
    Fintype.card ↥(LusztigSymbolClass.phi n d) =
      bipartitionCountInt ((n : ℤ) - LusztigSymbol.defectShift d) := by
  by_cases hd : LusztigSymbol.defectShift d ≤ n
  · rw [card_phi_eq_bipartitionCount hd,
      show (n : ℤ) - LusztigSymbol.defectShift d =
        ((n - LusztigSymbol.defectShift d : ℕ) : ℤ) by omega, bipartitionCountInt_natCast]
  · have : IsEmpty ↥(LusztigSymbolClass.phi n d) :=
      LusztigSymbolClass.isEmpty_phi_of_lt (Nat.lt_of_not_le hd)
    rw [Fintype.card_eq_zero, bipartitionCountInt_of_neg (by omega)]

/-- For $d = 2k$, $\mathrm{defectShift}(2k) = |k|^2$. -/
@[scoped simp, scoped grind =]
theorem defectShift_two_mul (k : ℤ) : LusztigSymbol.defectShift (2 * k) = k.natAbs ^ 2 := by
  rw [LusztigSymbol.defectShift_def, show (2 * k) ^ 2 / 4 = k ^ 2 by
    rw [show (2 * k) ^ 2 = k ^ 2 * 4 by ring, Int.mul_ediv_cancel _ (by norm_num)],
    ← Int.natAbs_sq k]; exact Int.toNat_natCast (k.natAbs ^ 2)

/-- Integer cast of $\mathrm{defectShift}(2k)$ equals $k^2$. -/
private lemma natCast_defectShift_two_mul (k : ℤ) :
    (LusztigSymbol.defectShift (2 * k) : ℤ) = k ^ 2 := by
  rw [defectShift_two_mul, Nat.cast_pow, Int.natAbs_sq]

/-- For even $d \in \mathbb{Z}$, $(\mathrm{defectShift}(d) : \mathbb{Z}) = (d / 2)^2$. -/
theorem natCast_defectShift_of_even {d : ℤ} (hd : Even d) :
    (LusztigSymbol.defectShift d : ℤ) = (d / 2) ^ 2 := by
  rcases hd with ⟨k, rfl⟩
  rw [show k + k = 2 * k by ring, natCast_defectShift_two_mul,
    Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Even-defect specialization: $|\Phi_{n, 2k}| = p_2(n - k^2)$ for all $n \in \mathbb{N}$ and
$k \in \mathbb{Z}$. -/
theorem card_phi_two_mul_eq_bipartitionCountInt (n : ℕ) (k : ℤ) :
    Fintype.card ↥(LusztigSymbolClass.phi n (2 * k)) =
      bipartitionCountInt ((n : ℤ) - k ^ 2) := by
  rw [card_phi_eq_bipartitionCountInt, natCast_defectShift_two_mul]

/-- Even-defect cardinality formula: $|\Phi_{n, d}| = p_2(n - (d/2)^2)$ for even $d$. -/
theorem card_phi_eq_bipartitionCountInt_of_even {n : ℕ} {d : ℤ} (hd : Even d) :
    Fintype.card ↥(LusztigSymbolClass.phi n d) =
      bipartitionCountInt ((n : ℤ) - (d / 2) ^ 2) := by
  rw [card_phi_eq_bipartitionCountInt, natCast_defectShift_of_even hd]

/-! ### Section 3.2: Special Symbols and Special Classes -/

/-- A Lusztig symbol is **special** if $|A| = |B|$ and
$a_0 \ge b_0 \ge a_1 \ge b_1 \ge \dots \ge a_{m-1} \ge b_{m-1}$. -/
def IsSpecialSymbol (Λ : LusztigSymbol) : Prop :=
  ∃ h : Λ.fst.card = Λ.snd.card,
    (∀ i : Fin Λ.fst.card,
      YoungDiagram.betaDescElem Λ.snd (i.cast h) ≤ YoungDiagram.betaDescElem Λ.fst i) ∧
    (∀ i : Fin Λ.fst.card, ∀ hi : i.1 + 1 < Λ.fst.card,
      YoungDiagram.betaDescElem Λ.fst ⟨i.1 + 1, hi⟩ ≤ YoungDiagram.betaDescElem Λ.snd (i.cast h))

/-- Definitional expansion of `IsSpecialSymbol`. -/
theorem isSpecialSymbol_def (Λ : LusztigSymbol) :
    IsSpecialSymbol Λ ↔ ∃ h : Λ.fst.card = Λ.snd.card,
      (∀ i : Fin Λ.fst.card,
        YoungDiagram.betaDescElem Λ.snd (i.cast h) ≤ YoungDiagram.betaDescElem Λ.fst i) ∧
      (∀ i : Fin Λ.fst.card, ∀ hi : i.1 + 1 < Λ.fst.card,
        YoungDiagram.betaDescElem Λ.fst ⟨i.1 + 1, hi⟩ ≤
          YoungDiagram.betaDescElem Λ.snd (i.cast h)) := by rfl

/-- Natural-number index characterization of `IsSpecialSymbol`. -/
theorem isSpecialSymbol_iff (Λ : LusztigSymbol) :
    IsSpecialSymbol Λ ↔ ∃ h : Λ.fst.card = Λ.snd.card,
      (∀ i : Fin Λ.fst.card,
        YoungDiagram.betaDescElem Λ.snd ⟨i.1, h ▸ i.2⟩ ≤ YoungDiagram.betaDescElem Λ.fst i) ∧
      (∀ i : ℕ, ∀ hi : i + 1 < Λ.fst.card, YoungDiagram.betaDescElem Λ.fst ⟨i + 1, hi⟩ ≤
        YoungDiagram.betaDescElem Λ.snd ⟨i, h ▸ Nat.lt_of_succ_lt hi⟩) := by
  rw [isSpecialSymbol_def]
  exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h, h1, fun i hi ↦ h2 ⟨i, Nat.lt_of_succ_lt hi⟩ hi⟩,
    fun ⟨h, h1, h2⟩ ↦ ⟨h, h1, fun i hi ↦ h2 i.1 hi⟩⟩

/-- Decidability of `IsSpecialSymbol`. -/
instance instDecidablePredIsSpecialSymbol : DecidablePred IsSpecialSymbol := fun Λ ↦
  if h : Λ.fst.card = Λ.snd.card then decidable_of_iff
    ((∀ i : Fin Λ.fst.card,
        YoungDiagram.betaDescElem Λ.snd (i.cast h) ≤ YoungDiagram.betaDescElem Λ.fst i) ∧
     (∀ i : Fin Λ.fst.card, ∀ hi : i.1 + 1 < Λ.fst.card,
        YoungDiagram.betaDescElem Λ.fst ⟨i.1 + 1, hi⟩ ≤ YoungDiagram.betaDescElem Λ.snd (i.cast h)))
    ⟨fun hp ↦ (isSpecialSymbol_def Λ).mpr ⟨h, hp⟩, fun hp ↦ ((isSpecialSymbol_def Λ).mp hp).2⟩
  else isFalse fun hp ↦ h ((isSpecialSymbol_def Λ).mp hp).1

/-- Row cardinalities coincide on a special symbol. -/
theorem IsSpecialSymbol.card_eq {Λ : LusztigSymbol} (h : IsSpecialSymbol Λ) :
    Λ.fst.card = Λ.snd.card := ((isSpecialSymbol_def Λ).mp h).1

/-- Every special symbol has defect `0`. -/
theorem IsSpecialSymbol.defect_eq_zero {Λ : LusztigSymbol} (h : IsSpecialSymbol Λ) :
    Λ.defect = 0 := by rw [LusztigSymbol.defect_def, h.card_eq, sub_self]

/-- Descending inequality $b_i \le a_i$ for a special symbol. -/
theorem IsSpecialSymbol.snd_le_fst {Λ : LusztigSymbol} (h : IsSpecialSymbol Λ)
    (i : Fin Λ.fst.card) : YoungDiagram.betaDescElem Λ.snd ⟨i.1, h.card_eq ▸ i.2⟩ ≤
      YoungDiagram.betaDescElem Λ.fst i := ((isSpecialSymbol_def Λ).mp h).2.1 i

/-- Descending inequality $a_{i+1} \le b_i$ for a special symbol. -/
theorem IsSpecialSymbol.fst_succ_le_snd {Λ : LusztigSymbol} (h : IsSpecialSymbol Λ)
    {i : ℕ} (hi : i + 1 < Λ.fst.card) : YoungDiagram.betaDescElem Λ.fst ⟨i + 1, hi⟩ ≤
      YoungDiagram.betaDescElem Λ.snd ⟨i, h.card_eq ▸ Nat.lt_of_succ_lt hi⟩ :=
  ((isSpecialSymbol_def Λ).mp h).2.2 ⟨i, Nat.lt_of_succ_lt hi⟩ hi

/-- Constructor for `IsSpecialSymbol`. -/
theorem IsSpecialSymbol.mk {Λ : LusztigSymbol} (hcard : Λ.fst.card = Λ.snd.card)
    (hsnd : ∀ i : Fin Λ.fst.card,
      YoungDiagram.betaDescElem Λ.snd ⟨i.1, hcard ▸ i.2⟩ ≤ YoungDiagram.betaDescElem Λ.fst i)
    (hfst : ∀ i : ℕ, ∀ hi : i + 1 < Λ.fst.card, YoungDiagram.betaDescElem Λ.fst ⟨i + 1, hi⟩ ≤
      YoungDiagram.betaDescElem Λ.snd ⟨i, hcard ▸ Nat.lt_of_succ_lt hi⟩) :
    IsSpecialSymbol Λ := (isSpecialSymbol_iff Λ).mpr ⟨hcard, hsnd, hfst⟩

/-- The empty symbol is special. -/
theorem IsSpecialSymbol.empty : IsSpecialSymbol ∅ :=
  IsSpecialSymbol.mk rfl (fun i ↦ Fin.elim0 i) (fun _ hi ↦ by simp at hi)

/-- Every degenerate Lusztig symbol is special. -/
theorem IsSpecialSymbol.of_isDegenerate {Λ : LusztigSymbol} (h : Λ.IsDegenerate) :
    IsSpecialSymbol Λ := by
  rcases Λ with ⟨A, B⟩; rw [LusztigSymbol.isDegenerate_iff] at h; dsimp only at h; subst h
  exact IsSpecialSymbol.mk rfl (fun _ ↦ le_rfl) fun i hi ↦ (YoungDiagram.strictAnti_betaDescElem A
    (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin A.card) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)).le

private lemma card_insert_zero_image_succ (B : Finset ℕ) :
    (insert 0 (B.image (· + 1))).card = B.card + 1 := by
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ Nat.succ_injective]

private lemma betaDescElem_insert_zero_image_succ {B C : Finset ℕ}
    (hC : C = insert 0 (B.image (· + 1))) {i : ℕ} (hi : i < C.card) :
    YoungDiagram.betaDescElem C ⟨i, hi⟩ =
      if hr : i < B.card then YoungDiagram.betaDescElem B ⟨i, hr⟩ + 1 else 0 := by
  subst hC
  have hcard : (insert 0 (B.image (· + 1))).card = B.card + 1 := card_insert_zero_image_succ B
  let g : Fin (insert 0 (B.image (· + 1))).card → ℕ := fun k ↦
    if hk : k.1 = 0 then 0 else B.orderEmbOfFin rfl ⟨k.1 - 1, by omega⟩ + 1
  have hg_mem : ∀ k, g k ∈ insert 0 (B.image (· + 1)) := fun k ↦ by
    dsimp [g]; split_ifs
    · exact Finset.mem_insert_self 0 _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem B rfl _))
  have hg_mono : StrictMono g := fun k₁ k₂ hlt ↦ by
    dsimp [g]; split_ifs with hk1 hk2 <;> [omega; exact Nat.succ_pos _; omega;
      exact Nat.succ_lt_succ ((B.orderEmbOfFin rfl).strictMono (by
        change k₁.1 - 1 < k₂.1 - 1; omega))]
  have hval := congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono) (Fin.rev ⟨i, hi⟩)
  change g (Fin.rev ⟨i, hi⟩) =
    YoungDiagram.betaDescElem (insert 0 (B.image (· + 1))) ⟨i, hi⟩ at hval
  rw [← hval]; dsimp [g]
  have hrev : (Fin.rev (⟨i, hi⟩ : Fin (insert 0 (B.image (· + 1))).card)).1 = B.card - i := by
    simp only [Fin.val_rev]; omega
  split_ifs with hk hr <;> [omega; rfl; (congr 2; ext; simp only [Fin.val_rev]; omega); omega]

/-- Shifting a Lusztig symbol preserves `IsSpecialSymbol`. -/
@[simp, grind =]
theorem isSpecialSymbol_shift_iff (Λ : LusztigSymbol) :
    IsSpecialSymbol Λ.shift ↔ IsSpecialSymbol Λ := by
  have hcf : Λ.shift.fst.card = Λ.fst.card + 1 := by
    rw [LusztigSymbol.shift_fst]; exact card_insert_zero_image_succ Λ.fst
  have hcs : Λ.shift.snd.card = Λ.snd.card + 1 := by
    rw [LusztigSymbol.shift_snd]; exact card_insert_zero_image_succ Λ.snd
  have hf := fun i hi ↦ betaDescElem_insert_zero_image_succ (LusztigSymbol.shift_fst Λ) (i := i) hi
  have hs := fun i hi ↦ betaDescElem_insert_zero_image_succ (LusztigSymbol.shift_snd Λ) (i := i) hi
  refine ⟨fun hsh ↦ ?_, fun hsp ↦ ?_⟩
  · have hcard : Λ.fst.card = Λ.snd.card := by have := hsh.card_eq; omega
    refine IsSpecialSymbol.mk hcard (fun ⟨i, hi⟩ ↦ ?_) (fun i hi ↦ ?_)
    · have hle := hsh.snd_le_fst ⟨i, by omega⟩
      rw [hf i (by omega), hs i (hsh.card_eq ▸ (by omega)),
        dite_eq_left hi, dite_eq_left (hcard ▸ hi)] at hle; dsimp only at hle ⊢; omega
    · have hle := hsh.fst_succ_le_snd (show i + 1 < Λ.shift.fst.card by omega)
      rw [hf (i + 1) (by omega), hs i (hsh.card_eq ▸ Nat.lt_of_succ_lt (by omega)),
        dite_eq_left hi, dite_eq_left (hcard ▸ Nat.lt_of_succ_lt hi)] at hle; omega
  · have hcard : Λ.shift.fst.card = Λ.shift.snd.card := by rw [hcf, hcs, hsp.card_eq]
    refine IsSpecialSymbol.mk hcard (fun ⟨i, hi⟩ ↦ ?_) (fun i hi ↦ ?_)
    · rw [hf i hi, hs i (hcard ▸ hi)]; by_cases ha : i < Λ.fst.card
      · rw [dite_eq_left ha, dite_eq_left (hsp.card_eq ▸ ha)]
        exact Nat.succ_le_succ (hsp.snd_le_fst ⟨i, ha⟩)
      · rw [dite_eq_right ha, dite_eq_right (hsp.card_eq ▸ ha)]
    · rw [hf (i + 1) hi, hs i (hcard ▸ Nat.lt_of_succ_lt hi)]
      by_cases ha : i + 1 < Λ.fst.card
      · rw [dite_eq_left ha, dite_eq_left (hsp.card_eq ▸ Nat.lt_of_succ_lt ha)]
        exact Nat.succ_le_succ (hsp.fst_succ_le_snd ha)
      · rw [dite_eq_right ha]; exact Nat.zero_le _

/-- Similar Lusztig symbols agree on `IsSpecialSymbol`. -/
theorem Similar.isSpecialSymbol_iff {Λ₁ Λ₂ : LusztigSymbol} (h : LusztigSymbol.Similar Λ₁ Λ₂) :
    IsSpecialSymbol Λ₁ ↔ IsSpecialSymbol Λ₂ := by
  induction h with
  | rel _ _ hab => rw [hab, isSpecialSymbol_shift_iff]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical reduction preserves `IsSpecialSymbol`. -/
@[simp, grind =]
theorem isSpecialSymbol_reduce_iff (Λ : LusztigSymbol) :
    IsSpecialSymbol Λ.reduce ↔ IsSpecialSymbol Λ :=
  Similar.isSpecialSymbol_iff (LusztigSymbol.similar_reduce Λ)

/-- A similarity class `c` is **special** if `c.rep` is special. -/
def IsSpecialClass (c : LusztigSymbolClass) : Prop := IsSpecialSymbol c.rep

/-- Definitional expansion of `IsSpecialClass`. -/
theorem isSpecialClass_def (c : LusztigSymbolClass) :
    IsSpecialClass c ↔ IsSpecialSymbol c.rep := by rfl

/-- Characterization of `IsSpecialClass` on quotient classes `⟦Λ⟧`. -/
@[simp, grind =]
theorem isSpecialClass_mk (Λ : LusztigSymbol) :
    IsSpecialClass (⟦Λ⟧ : LusztigSymbolClass) ↔ IsSpecialSymbol Λ := by
  rw [isSpecialClass_def, LusztigSymbolClass.rep_mk, isSpecialSymbol_reduce_iff]

/-- Existence characterization of `IsSpecialClass`. -/
theorem isSpecialClass_iff_exists_isSpecialSymbol (c : LusztigSymbolClass) :
    IsSpecialClass c ↔ ∃ Λ : LusztigSymbol, (⟦Λ⟧ : LusztigSymbolClass) = c ∧ IsSpecialSymbol Λ :=
  ⟨fun hc ↦ ⟨c.rep, LusztigSymbolClass.mk_rep c, hc⟩,
   fun ⟨Λ, hΛc, hΛ⟩ ↦ hΛc ▸ (isSpecialClass_mk Λ).mpr hΛ⟩

/-- Every special similarity class has defect `0`. -/
theorem IsSpecialClass.defect_eq_zero {c : LusztigSymbolClass} (h : IsSpecialClass c) :
    c.defect = 0 := by rw [← LusztigSymbolClass.defect_rep]; exact IsSpecialSymbol.defect_eq_zero h

/-- Every degenerate similarity class is special. -/
theorem IsSpecialClass.of_isDegenerate {c : LusztigSymbolClass} (h : c.IsDegenerate) :
    IsSpecialClass c :=
  IsSpecialSymbol.of_isDegenerate (LusztigSymbolClass.isDegenerate_rep_iff.mpr h)

/-- Decidability of `IsSpecialClass`. -/
instance instDecidablePredIsSpecialClass : DecidablePred IsSpecialClass :=
  fun c ↦ inferInstanceAs (Decidable (IsSpecialSymbol c.rep))

/-! ### Uniqueness and Construction of the Special Partner -/

private lemma image_betaDescElem (B : Finset ℕ) :
    (Finset.univ : Finset (Fin B.card)).image (YoungDiagram.betaDescElem B) = B :=
  Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun i _ ↦ YoungDiagram.betaDescElem_mem B i)
    (by rw [Finset.card_image_of_injective _ (YoungDiagram.strictAnti_betaDescElem B).injective,
      Finset.card_fin])

private lemma map_betaDescElem (B : Finset ℕ) :
    (Finset.univ : Finset (Fin B.card)).val.map (YoungDiagram.betaDescElem B) = B.val := by
  rw [← Finset.image_val_of_injOn (YoungDiagram.strictAnti_betaDescElem B).injective.injOn,
    image_betaDescElem]

private lemma map_fin_congr {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin m₂ → ℕ) :
    (Finset.univ : Finset (Fin m₁)).val.map (fun i ↦ f ⟨i.1, h ▸ i.2⟩) =
      (Finset.univ : Finset (Fin m₂)).val.map f := by subst h; rfl

private lemma multiset_map_even_odd (L : List ℕ) (m : ℕ) (h2m : 2 * m = L.length) :
    (Finset.univ : Finset (Fin m)).val.map (fun i ↦ L[2 * i.1]'(by omega)) +
      (Finset.univ : Finset (Fin m)).val.map (fun i ↦ L[2 * i.1 + 1]'(by omega)) = ↑L := by
  induction m generalizing L with
  | zero => rcases L with _ | ⟨_, _⟩ <;> [simp; (simp only [List.length_cons] at h2m; omega)]
  | succ m ih =>
    rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
    · simp only [List.length_nil] at h2m; omega
    · simp only [List.length_cons, List.length_nil] at h2m; omega
    · simp only [List.length_cons] at h2m
      have h1 : (Finset.univ : Finset (Fin (m + 1))).val.map
          (fun i ↦ (a :: b :: L)[2 * i.1]'(by simp; omega)) =
          a ::ₘ (Finset.univ : Finset (Fin m)).val.map (fun i ↦ L[2 * i.1]'(by omega)) := by
        rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
        rfl
      have h2 : (Finset.univ : Finset (Fin (m + 1))).val.map
          (fun i ↦ (a :: b :: L)[2 * i.1 + 1]'(by simp; omega)) =
          b ::ₘ (Finset.univ : Finset (Fin m)).val.map (fun i ↦ L[2 * i.1 + 1]'(by omega)) := by
        rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
        rfl
      rw [h1, h2, Multiset.cons_add, Multiset.add_cons, ih L (by omega)]; rfl

private def interleaveSpecial (Z : LusztigSymbol) (hZ : IsSpecialSymbol Z) : List ℕ :=
  List.ofFn fun k : Fin (2 * Z.fst.card) ↦
    if _ : k.1 % 2 = 0 then YoungDiagram.betaDescElem Z.fst ⟨k.1 / 2, by omega⟩
    else YoungDiagram.betaDescElem Z.snd ⟨k.1 / 2, by have := hZ.card_eq; omega⟩

private lemma interleaveSpecial_pairwise {Z : LusztigSymbol} (hZ : IsSpecialSymbol Z) :
    List.Pairwise (· ≥ ·) (interleaveSpecial Z hZ) := by
  rw [interleaveSpecial, List.pairwise_ofFn]
  set f : Fin (2 * Z.fst.card) → ℕ := fun k ↦
    if _ : k.1 % 2 = 0 then YoungDiagram.betaDescElem Z.fst ⟨k.1 / 2, by omega⟩
    else YoungDiagram.betaDescElem Z.snd ⟨k.1 / 2, by have := hZ.card_eq; omega⟩
  have hstep : ∀ k : ℕ, ∀ hk : k + 1 < 2 * Z.fst.card, f ⟨k + 1, hk⟩ ≤ f ⟨k, by omega⟩ :=
    fun k hk ↦ by
      by_cases hmod : k % 2 = 0
      · simp only [f, hmod, ↓reduceDIte, show (k + 1) % 2 ≠ 0 by omega,
          show (k + 1) / 2 = k / 2 by omega]; exact hZ.snd_le_fst ⟨k / 2, by omega⟩
      · simp only [f, hmod, ↓reduceDIte, show (k + 1) % 2 = 0 by omega,
          show (k + 1) / 2 = k / 2 + 1 by omega]; exact hZ.fst_succ_le_snd (by omega)
  have hmono : ∀ d i : ℕ, ∀ hd : i + d < 2 * Z.fst.card, f ⟨i + d, hd⟩ ≤ f ⟨i, by omega⟩ := by
    intro d; induction d with
    | zero => exact fun _ _ ↦ le_rfl
    | succ d ih => exact fun i hd ↦ (hstep (i + d) hd).trans (ih i (by omega))
  intro i j hij; change f i ≥ f j
  simpa [Nat.add_sub_cancel' hij.le] using hmono (j.1 - i.1) i.1 (by omega)

private lemma interleaveSpecial_multiset {Z : LusztigSymbol} (hZ : IsSpecialSymbol Z) :
    Multiset.ofList (interleaveSpecial Z hZ) = Z.fst.val + Z.snd.val := by
  set L := interleaveSpecial Z hZ
  rw [← multiset_map_even_odd L Z.fst.card (by simp [L, interleaveSpecial])]
  have h1 : (fun i : Fin Z.fst.card ↦ L[2 * i.1]'(by simp [L, interleaveSpecial])) =
      YoungDiagram.betaDescElem Z.fst := by ext i; simp [L, interleaveSpecial]
  have h2 : (fun i : Fin Z.fst.card ↦ L[2 * i.1 + 1]'(by simp [L, interleaveSpecial]; omega)) =
      fun i : Fin Z.fst.card ↦ YoungDiagram.betaDescElem Z.snd ⟨i.1, hZ.card_eq ▸ i.2⟩ := by
    ext i; simp [L, interleaveSpecial, show (2 * i.1 + 1) / 2 = i.1 by omega]
  rw [h1, h2, map_betaDescElem, map_fin_congr hZ.card_eq (YoungDiagram.betaDescElem Z.snd),
    map_betaDescElem]

private lemma interleaveSpecial_eq_sort {Z : LusztigSymbol} (hZ : IsSpecialSymbol Z) :
    interleaveSpecial Z hZ = (Z.fst.val + Z.snd.val).sort (· ≥ ·) :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hba hab)
    (interleaveSpecial_pairwise hZ) (Multiset.pairwise_sort _ _)
    (by rw [← Multiset.coe_eq_coe, interleaveSpecial_multiset hZ, Multiset.sort_eq])

/-- For $\Lambda$, `specialPartner Λ` sorts $\Lambda^* + \Lambda_*$ descending into even (`fst`)
and odd (`snd`) positions. -/
def specialPartner (Λ : LusztigSymbol) : LusztigSymbol :=
  let L := (Λ.fst.val + Λ.snd.val).sort (· ≥ ·)
  ⟨(Finset.univ : Finset (Fin (L.length / 2))).image (fun i ↦ L[2 * i.1]'(by omega)),
   (Finset.univ : Finset (Fin (L.length / 2))).image (fun i ↦ L[2 * i.1 + 1]'(by omega))⟩

/-- Definitional expansion of `specialPartner`. -/
theorem specialPartner_def (Λ : LusztigSymbol) :
    specialPartner Λ =
      let L := (Λ.fst.val + Λ.snd.val).sort (· ≥ ·)
      ⟨(Finset.univ : Finset (Fin (L.length / 2))).image (fun i ↦ L[2 * i.1]'(by omega)),
       (Finset.univ : Finset (Fin (L.length / 2))).image (fun i ↦ L[2 * i.1 + 1]'(by omega))⟩ :=
  by rfl

/-- Any special symbol is fixed by `specialPartner`. -/
theorem specialPartner_eq_self_of_isSpecialSymbol {Z : LusztigSymbol} (hZ : IsSpecialSymbol Z) :
    specialPartner Z = Z := by
  have hsort := interleaveSpecial_eq_sort hZ
  have hm : ((Z.fst.val + Z.snd.val).sort (· ≥ ·)).length / 2 = Z.fst.card := by
    rw [← hsort]; simp [interleaveSpecial]
  rw [specialPartner_def]; ext x <;> simp only [Finset.mem_image, Finset.mem_univ, true_and]
  · constructor
    · rintro ⟨i, rfl⟩
      have hi : i.1 < Z.fst.card := hm ▸ i.2
      have hget : ((Z.fst.val + Z.snd.val).sort (· ≥ ·))[2 * i.1]'(by omega) =
          YoungDiagram.betaDescElem Z.fst ⟨i.1, hi⟩ := by
        simp only [← hsort, interleaveSpecial, List.getElem_ofFn, show (2 * i.1) % 2 = 0 by omega,
          ↓reduceDIte, show (2 * i.1) / 2 = i.1 by omega]
      rw [hget]; exact YoungDiagram.betaDescElem_mem Z.fst ⟨i.1, hi⟩
    · intro hx
      rcases Finset.mem_image.mp (image_betaDescElem Z.fst ▸ hx) with ⟨i, _, rfl⟩
      refine ⟨⟨i.1, hm.symm ▸ i.2⟩, ?_⟩
      simp only [← hsort, interleaveSpecial, List.getElem_ofFn, show (2 * i.1) % 2 = 0 by omega,
        ↓reduceDIte, show (2 * i.1) / 2 = i.1 by omega]
  · constructor
    · rintro ⟨i, rfl⟩
      have hi : i.1 < Z.snd.card := hZ.card_eq ▸ (hm ▸ i.2)
      have hget : ((Z.fst.val + Z.snd.val).sort (· ≥ ·))[2 * i.1 + 1]'(by omega) =
          YoungDiagram.betaDescElem Z.snd ⟨i.1, hi⟩ := by
        simp only [← hsort, interleaveSpecial, List.getElem_ofFn,
          show (2 * i.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte,
          show (2 * i.1 + 1) / 2 = i.1 by omega]
      rw [hget]; exact YoungDiagram.betaDescElem_mem Z.snd ⟨i.1, hi⟩
    · intro hx
      rcases Finset.mem_image.mp (image_betaDescElem Z.snd ▸ hx) with ⟨i, _, rfl⟩
      refine ⟨⟨i.1, by have := i.2; have := hZ.card_eq; omega⟩, ?_⟩
      simp only [← hsort, interleaveSpecial, List.getElem_ofFn,
        show (2 * i.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte, show (2 * i.1 + 1) / 2 = i.1 by omega]

/-- Uniqueness of special symbols with a fixed entry multiset. -/
theorem eq_of_isSpecialSymbol_of_multiset_eq {Z₁ Z₂ : LusztigSymbol}
    (h₁ : IsSpecialSymbol Z₁) (h₂ : IsSpecialSymbol Z₂)
    (hm : Z₁.fst.val + Z₁.snd.val = Z₂.fst.val + Z₂.snd.val) : Z₁ = Z₂ := by
  rw [← specialPartner_eq_self_of_isSpecialSymbol h₁,
    ← specialPartner_eq_self_of_isSpecialSymbol h₂]
  let f : Multiset ℕ → LusztigSymbol := fun M ↦
    let L := M.sort (· ≥ ·)
    ⟨(Finset.univ : Finset (Fin (L.length / 2))).image (fun i ↦ L[2 * i.1]'(by omega)),
     (Finset.univ : Finset (Fin (L.length / 2))).image (fun i ↦ L[2 * i.1 + 1]'(by omega))⟩
  exact congrArg f hm

private lemma count_finset_eq_ite (A : Finset ℕ) (x : ℕ) :
    A.val.count x = if x ∈ A then 1 else 0 := by
  by_cases hx : x ∈ A
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Multiset.count_eq_one_of_mem A.nodup hx]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), Multiset.count_eq_zero_of_notMem hx]

private lemma sort_count_le_two (Λ : LusztigSymbol) (x : ℕ) :
    ((Λ.fst.val + Λ.snd.val).sort (· ≥ ·)).count x ≤ 2 := by
  rw [show ((Λ.fst.val + Λ.snd.val).sort (· ≥ ·)).count x = (Λ.fst.val + Λ.snd.val).count x by
    rw [← Multiset.coe_count, Multiset.sort_eq], Multiset.count_add, count_finset_eq_ite,
    count_finset_eq_ite]; split_ifs <;> omega

private lemma getElem_lt_of_add_two_le (L : List ℕ) (hpw : L.Pairwise (· ≥ ·))
    (hcnt : ∀ x, L.count x ≤ 2) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < L.length) :
    L[j] < L[i] := by
  have hle := List.pairwise_iff_getElem.mp hpw
  have h1 : L[i + 1] ≤ L[i] := hle i (i + 1) (by omega) (by omega) (by omega)
  have h2 : L[j] ≤ L[i + 1] := hle (i + 1) j (by omega) hj (by omega)
  refine lt_of_le_of_ne (h2.trans h1) fun heq ↦ ?_
  let s : Finset (Fin L.length) := {⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨j, hj⟩}
  have hs : s.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  have hmap : s.val.map (fun k : Fin L.length ↦ L[k.1]) = Multiset.replicate 3 L[i] :=
    Multiset.eq_replicate.mpr ⟨by simp [hs], fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨k, hk, rfl⟩
      simp only [s, Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> [rfl; (dsimp only; omega); (dsimp only; omega)]⟩
  have huniv : (Finset.univ : Finset (Fin L.length)).val.map (fun k ↦ L[k.1]) = ↑L := by
    rw [congrArg Finset.val (Fin.univ_def L.length), Multiset.map_coe, ← List.ofFn_eq_map,
      List.ofFn_getElem]
  have hle3 := Multiset.count_le_of_le L[i] (hmap ▸ huniv ▸ Multiset.map_le_map
    (f := fun k : Fin L.length ↦ L[k.1]) (Finset.val_le_iff.mpr (Finset.subset_univ s)))
  simp only [Multiset.count_replicate, ↓reduceIte, Multiset.coe_count] at hle3
  have := hcnt L[i]; omega

private lemma evenOdd_strictAnti (L : List ℕ) (hpw : L.Pairwise (· ≥ ·))
    (hcnt : ∀ x, L.count x ≤ 2) :
    StrictAnti (fun i : Fin (L.length / 2) ↦ L[2 * i.1]'(by omega)) ∧
      StrictAnti (fun i : Fin (L.length / 2) ↦ L[2 * i.1 + 1]'(by omega)) :=
  ⟨fun _ _ hij ↦ getElem_lt_of_add_two_le L hpw hcnt (by omega) _,
   fun _ _ hij ↦ getElem_lt_of_add_two_le L hpw hcnt (by omega) _⟩

private lemma betaDescElem_image_strictAnti {m : ℕ} (f : Fin m → ℕ) (hf : StrictAnti f)
    (r : Fin ((Finset.univ : Finset (Fin m)).image f).card) (hr : (r : ℕ) < m) :
    YoungDiagram.betaDescElem ((Finset.univ : Finset (Fin m)).image f) r = f ⟨r, hr⟩ := by
  have hcard : ((Finset.univ : Finset (Fin m)).image f).card = m :=
    (Finset.card_image_of_injective _ hf.injective).trans (Finset.card_fin m)
  let g : Fin ((Finset.univ : Finset (Fin m)).image f).card → ℕ :=
    fun k ↦ f (Fin.rev (k.cast hcard))
  have hval := congrFun (Finset.orderEmbOfFin_unique rfl
    (fun k ↦ Finset.mem_image_of_mem f (Finset.mem_univ _))
    (fun k₁ k₂ hlt ↦ hf (Fin.rev_lt_rev.mpr (show k₁.cast hcard < k₂.cast hcard from hlt))))
    (Fin.rev r)
  change g (Fin.rev r) =
    YoungDiagram.betaDescElem ((Finset.univ : Finset (Fin m)).image f) r at hval
  rw [← hval]; dsimp [g]; congr 1; ext; simp [hcard]; omega

private lemma isSpecialSymbol_evenOdd (L : List ℕ) (hpw : L.Pairwise (· ≥ ·))
    (hcnt : ∀ x, L.count x ≤ 2) :
    IsSpecialSymbol
      ⟨(Finset.univ : Finset (Fin (L.length / 2))).image (fun i ↦ L[2 * i.1]'(by omega)),
       (Finset.univ : Finset (Fin (L.length / 2))).image (fun i ↦ L[2 * i.1 + 1]'(by omega))⟩ := by
  set m := L.length / 2
  have hsa := evenOdd_strictAnti L hpw hcnt
  have hle := List.pairwise_iff_getElem.mp hpw
  have hc1 : ((Finset.univ : Finset (Fin m)).image
      (fun i ↦ L[2 * i.1]'(by omega))).card = m :=
    (Finset.card_image_of_injective _ hsa.1.injective).trans (Finset.card_fin m)
  have hc2 : ((Finset.univ : Finset (Fin m)).image
      (fun i ↦ L[2 * i.1 + 1]'(by omega))).card = m :=
    (Finset.card_image_of_injective _ hsa.2.injective).trans (Finset.card_fin m)
  refine IsSpecialSymbol.mk (hc1.trans hc2.symm) (fun i ↦ ?_) (fun i hi ↦ ?_)
  · have hi1 : i.1 < m := hc1 ▸ i.2
    rw [betaDescElem_image_strictAnti _ hsa.1 i hi1,
      betaDescElem_image_strictAnti _ hsa.2 ⟨i.1, hc2.symm ▸ hi1⟩ hi1]
    exact hle (2 * i.1) (2 * i.1 + 1) (by omega) (by omega) (by omega)
  · have hi1 : i + 1 < m := hc1 ▸ hi
    rw [betaDescElem_image_strictAnti _ hsa.1 ⟨i + 1, hi⟩ hi1,
      betaDescElem_image_strictAnti _ hsa.2 ⟨i, hc2.symm ▸ Nat.lt_of_succ_lt hi1⟩
        (Nat.lt_of_succ_lt hi1)]
    exact hle (2 * i + 1) (2 * (i + 1)) (by omega) (by omega) (by omega)

/-- When $\mathrm{def}(\Lambda)$ is even, `specialPartner Λ` shares the entry multiset of
$\Lambda$. -/
theorem multiset_specialPartner {Λ : LusztigSymbol} (hΛ : Even Λ.defect) :
    (specialPartner Λ).fst.val + (specialPartner Λ).snd.val = Λ.fst.val + Λ.snd.val := by
  set L := (Λ.fst.val + Λ.snd.val).sort (· ≥ ·)
  have h2m : 2 * (L.length / 2) = L.length := by
    rw [Multiset.length_sort, Multiset.card_add, Finset.card_val, Finset.card_val]
    rw [LusztigSymbol.defect_def] at hΛ; rcases hΛ with ⟨k, hk⟩; omega
  have hsa := evenOdd_strictAnti L (Multiset.pairwise_sort _ _) (sort_count_le_two Λ)
  rw [specialPartner_def, Finset.image_val_of_injOn hsa.1.injective.injOn,
    Finset.image_val_of_injOn hsa.2.injective.injOn, multiset_map_even_odd L (L.length / 2) h2m]
  exact Multiset.sort_eq _ _

/-- `specialPartner Λ` is always a special symbol. -/
theorem isSpecialSymbol_specialPartner (Λ : LusztigSymbol) :
    IsSpecialSymbol (specialPartner Λ) := by
  rw [specialPartner_def]
  exact isSpecialSymbol_evenOdd _ (Multiset.pairwise_sort _ _) (sort_count_le_two Λ)

/-- Symbols with the same entry multiset have equal rank. -/
theorem rank_eq_of_multiset_eq {S₁ S₂ : LusztigSymbol}
    (h : S₁.fst.val + S₁.snd.val = S₂.fst.val + S₂.snd.val) : S₁.rank = S₂.rank := by
  have hs := congrArg Multiset.sum h; simp only [Multiset.sum_add, Finset.sum_val, id_eq] at hs
  have hc := congrArg Multiset.card h; simp only [Multiset.card_add, Finset.card_val] at hc
  rw [LusztigSymbol.rank_def, LusztigSymbol.rank_def, hs, LusztigSymbol.rankShift_def,
    LusztigSymbol.rankShift_def, show (S₁.fst.card : ℤ) + S₁.snd.card =
      (S₂.fst.card : ℤ) + S₂.snd.card by exact_mod_cast hc]

/-- Symbols with the same entry multiset agree on reducedness. -/
theorem isReduced_iff_of_multiset_eq {S₁ S₂ : LusztigSymbol}
    (h : S₁.fst.val + S₁.snd.val = S₂.fst.val + S₂.snd.val) : S₁.IsReduced ↔ S₂.IsReduced := by
  have hcnt := congrArg (Multiset.count 0) h; simp only [Multiset.count_add] at hcnt
  have haux : ∀ S : LusztigSymbol, 0 ∈ S.fst ∧ 0 ∈ S.snd ↔
      S.fst.val.count 0 + S.snd.val.count 0 = 2 := fun S ↦ by
    simp only [count_finset_eq_ite]; split_ifs <;> simp_all
  rw [LusztigSymbol.isReduced_iff, LusztigSymbol.isReduced_iff, haux, haux, hcnt]

/-- When $\mathrm{def}(\Lambda)$ is even, `specialPartner Λ` has the same rank as $\Lambda$. -/
theorem rank_specialPartner {Λ : LusztigSymbol} (hΛ : Even Λ.defect) :
    (specialPartner Λ).rank = Λ.rank := rank_eq_of_multiset_eq (multiset_specialPartner hΛ)

/-- `specialPartner Λ` always has defect `0`. -/
theorem defect_specialPartner (Λ : LusztigSymbol) :
    (specialPartner Λ).defect = 0 := (isSpecialSymbol_specialPartner Λ).defect_eq_zero

/-- When $\mathrm{def}(\Lambda)$ is even, `specialPartner Λ` is reduced iff $\Lambda$ is. -/
theorem isReduced_specialPartner_iff {Λ : LusztigSymbol} (hΛ : Even Λ.defect) :
    (specialPartner Λ).IsReduced ↔ Λ.IsReduced :=
  isReduced_iff_of_multiset_eq (multiset_specialPartner hΛ)

/-- Existence and uniqueness of the special symbol with the entry multiset of $\Lambda$. -/
theorem exists_unique_isSpecialSymbol_of_even_defect {Λ : LusztigSymbol} (hΛ : Even Λ.defect) :
    ∃! Z : LusztigSymbol, IsSpecialSymbol Z ∧ Z.fst.val + Z.snd.val = Λ.fst.val + Λ.snd.val :=
  ⟨specialPartner Λ, ⟨isSpecialSymbol_specialPartner Λ, multiset_specialPartner hΛ⟩,
    fun _ ⟨hZ, hm⟩ ↦ eq_of_isSpecialSymbol_of_multiset_eq hZ (isSpecialSymbol_specialPartner Λ)
      (hm.trans (multiset_specialPartner hΛ).symm)⟩

/-! ### Formalization Note Witness (`bipartition.tex`, line 210) -/

private lemma betaDescElem_toFinset_sp {as : List ℕ} (ha : as.Pairwise (· > ·))
    (hcard : as.toFinset.card = as.length) (r : Fin as.toFinset.card) :
    YoungDiagram.betaDescElem as.toFinset r = as[r.1]'(hcard ▸ r.2) := by
  let g : Fin as.toFinset.card → ℕ := fun k ↦ as[(Fin.rev (k.cast hcard)).1]
  have hg_mem : ∀ k, g k ∈ as.toFinset := fun k ↦ List.mem_toFinset.mpr (List.getElem_mem _)
  have hg_mono : StrictMono g := fun k₁ k₂ hlt ↦ by
    dsimp [g]
    have hrev : (Fin.rev (k₂.cast hcard)).1 < (Fin.rev (k₁.cast hcard)).1 := by
      simp only [Fin.val_rev, Fin.val_cast]; omega
    exact List.pairwise_iff_getElem.mp ha _ _ (Fin.isLt _) (Fin.isLt _) hrev
  have hval := congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono) (Fin.rev r)
  change g (Fin.rev r) = YoungDiagram.betaDescElem as.toFinset r at hval
  rw [← hval]; dsimp [g]; congr 1; omega

private lemma betaDescElem_eq_of_list {B : Finset ℕ} {as : List ℕ}
    (ha : as.Pairwise (· > ·)) (hcard : as.toFinset.card = as.length)
    (hB : B = as.toFinset) (r : Fin B.card) :
    YoungDiagram.betaDescElem B r = as[r.1]'(hcard ▸ hB ▸ r.2) := by
  subst hB
  exact betaDescElem_toFinset_sp ha hcard r

/-- Counterexample witnessing the typographical misprint `b_2 - (m_2 - 1)` for `b_2 - (m_2 - 2)`
in the second row of $\Upsilon$.
1. On $\Lambda_1 = \binom{3,2,1}{3,1,0} \in \Phi_{4,0}$ ($m_2 = 3$), the literal expression
   `b_2 - (m_2 - 1)` evaluates in $\mathbb{Z}$ to `-1 < 0`, whereas the true partition part is `0`.
2. On $\Lambda_2 = \binom{2,1}{2,1} \in \Phi_{4,0}$ and its similar shift
   $\Lambda_2.\mathrm{shift} = \binom{3,2,0}{3,2,0}$ ($m_2 = 3$), the $m_2 = 2$ expression
   `(b_1 - 1, b_2)` gives second entry `1` on $\Lambda_2$ whereas literal `b_2 - (m_2 - 1)` gives
   `0` on $\Lambda_2.\mathrm{shift}$, breaking similarity invariance; the corrected formula
   `b_r - (m_2 - 1 - r)` gives `1` on both, matching `upsilonBipartitionEquiv`. -/
theorem upsilon_snd_row_misprint_counterexample :
    let Λ₁ : LusztigSymbol := ⟨{3, 2, 1}, {3, 1, 0}⟩
    let Λ₂ : LusztigSymbol := ⟨{2, 1}, {2, 1}⟩
    (⟦Λ₁⟧ : LusztigSymbolClass) ∈ LusztigSymbolClass.phi 4 0 ∧
      Λ₁.snd.card = 3 ∧
      (∀ hi : 1 < Λ₁.snd.card,
        (YoungDiagram.betaDescElem Λ₁.snd ⟨1, hi⟩ : ℤ) - ((Λ₁.snd.card : ℤ) - 1) = -1 ∧
          YoungDiagram.betaDescElem Λ₁.snd ⟨1, hi⟩ - (Λ₁.snd.card - 1 - 1) = 0) ∧
      (⟦Λ₂⟧ : LusztigSymbolClass) ∈ LusztigSymbolClass.phi 4 0 ∧
      LusztigSymbol.Similar Λ₂ Λ₂.shift ∧
      Λ₂.snd.card = 2 ∧
      Λ₂.shift.snd.card = 3 ∧
      (∀ hi : 1 < Λ₂.snd.card, YoungDiagram.betaDescElem Λ₂.snd ⟨1, hi⟩ = 1) ∧
      (∀ hi : 1 < Λ₂.shift.snd.card,
        (YoungDiagram.betaDescElem Λ₂.shift.snd ⟨1, hi⟩ : ℤ) -
            ((Λ₂.shift.snd.card : ℤ) - 1) = 0 ∧
          YoungDiagram.betaDescElem Λ₂.shift.snd ⟨1, hi⟩ - (Λ₂.shift.snd.card - 1 - 1) = 1) ∧
      (∀ x : ↥(LusztigSymbolClass.phi 4 0), x.1 = ⟦Λ₂⟧ →
        ((upsilonBipartitionEquiv 4 0 (by simp) x).2.2.parts.sort (· ≥ ·)).getD 1 0 = 1) := by
  dsimp only
  set Λ₁ : LusztigSymbol := ⟨{3, 2, 1}, {3, 1, 0}⟩
  set Λ₂ : LusztigSymbol := ⟨{2, 1}, {2, 1}⟩
  have h1c : Λ₁.snd.card = 3 := by decide
  have h2c : Λ₂.snd.card = 2 := by decide
  have h2sc : Λ₂.shift.snd.card = 3 := by
    rw [LusztigSymbol.shift_snd, card_insert_zero_image_succ, h2c]
  have hβ₁ : ∀ hi : 1 < Λ₁.snd.card, YoungDiagram.betaDescElem Λ₁.snd ⟨1, hi⟩ = 1 := fun hi ↦ by
    have hset : Λ₁.snd = ([3, 1, 0] : List ℕ).toFinset := Finset.ext fun x ↦ by
      simp only [Λ₁, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false]
    exact betaDescElem_eq_of_list (by decide) (by decide) hset ⟨1, hi⟩
  have hβ₂ : ∀ hi : 1 < Λ₂.snd.card, YoungDiagram.betaDescElem Λ₂.snd ⟨1, hi⟩ = 1 := fun hi ↦ by
    have hset : Λ₂.snd = ([2, 1] : List ℕ).toFinset := Finset.ext fun x ↦ by
      simp only [Λ₂, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
        List.not_mem_nil, or_false]
    exact betaDescElem_eq_of_list (by decide) (by decide) hset ⟨1, hi⟩
  refine ⟨?_, h1c, fun hi ↦ ?_, ?_, LusztigSymbol.similar_shift Λ₂, h2c, h2sc, hβ₂,
    fun hi ↦ ?_, fun x hx ↦ ?_⟩
  · rw [LusztigSymbolClass.mem_phi_iff, LusztigSymbolClass.rank_mk, LusztigSymbolClass.defect_mk]
    decide
  · rw [hβ₁ hi, h1c]
    exact ⟨by norm_num, by norm_num⟩
  · rw [LusztigSymbolClass.mem_phi_iff, LusztigSymbolClass.rank_mk, LusztigSymbolClass.defect_mk]
    decide
  · have hsh := betaDescElem_insert_zero_image_succ (LusztigSymbol.shift_snd Λ₂) (i := 1) hi
    rw [dite_eq_left (show 1 < Λ₂.snd.card by omega), hβ₂ (by omega)] at hsh
    rw [hsh, h2sc]
    exact ⟨by norm_num, by norm_num⟩
  · rw [upsilonBipartitionEquiv_snd_rowLen (by simp) x hx.symm 1,
      dite_eq_left (show 1 < Λ₂.snd.card by omega), hβ₂ (by omega), h2c]

end Papers.arxiv_2406_14851
