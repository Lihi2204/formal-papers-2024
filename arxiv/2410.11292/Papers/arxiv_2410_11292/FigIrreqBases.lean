module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.FigIrreqDefs

/-!
# Conserved-Quantity Bases for Figure 1 and Figure 2 Five-State Interactions

Formalizes `deltaXi` (`main.tex:685`) and verifies every subcaption vector family for the 19
Figure 2 interactions (`irrq.tex:1-1006`) and 3 Figure 1 interactions (`not_irreq.tex:1-166`) of
Hidetada Wachi, *Decision problem on interactions* (`arXiv:2410.11292v1`).

## Main declarations

- `Papers.arxiv_2410_11292.deltaXi`, `deltaXi_def`, `deltaXi_apply`: indicator coordinates.
- `Papers.arxiv_2410_11292.captionBasisA` .. `captionBasisS`,
  `captionBasisNotIrreqA` .. `captionBasisNotIrreqC`, and their `_mem_mapPhi`, `_mapPhi_eq_span`,
  `_consvPhiBasis`, `_consvPhiBasis_apply` theorems.

## Source correspondence

- `main.tex:684-685`: `deltaXi`, spanning and basis properties of figure captions.
- `irrq.tex:1-1006` (`fig:irreq`): `captionBasisA` .. `captionBasisS` and basis theorems.
- `not_irreq.tex:1-166` (`fig:not-irreq`): `captionBasisNotIrreqA` .. `captionBasisNotIrreqC`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

/-! ### 1. Indicator Coordinate Functions (`main.tex:685`) -/

/-- Indicator coordinate function `ξ_i : Fin 5 → ℝ` with `ξ_i j = δ_{ij}` (`main.tex:685`). -/
def deltaXi (i : Fin 5) : Fin 5 → ℝ := fun j ↦ if j = i then 1 else 0
/-- Definitional unfolding of `deltaXi`. -/
lemma deltaXi_def (i : Fin 5) : deltaXi i = fun j ↦ if j = i then 1 else 0 := rfl
/-- Pointwise evaluation of `deltaXi`. -/
@[simp] lemma deltaXi_apply (i j : Fin 5) : deltaXi i j = if j = i then 1 else 0 := rfl

/-! ### 2. Figure 2 and Figure 1 Subcaption Vector Families -/

/-- Conserved-quantity caption basis for Figure 2 (A) (`irrq.tex:50`). -/
def captionBasisA : Fin 4 → (Fin 5 → ℝ) := ![deltaXi 1, deltaXi 2, deltaXi 3, deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (B) (`irrq.tex:101`). -/
def captionBasisB : Fin 3 → (Fin 5 → ℝ) := ![deltaXi 1 - deltaXi 2, deltaXi 3, deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (C) (`irrq.tex:153`). -/
def captionBasisC : Fin 2 → (Fin 5 → ℝ) := ![deltaXi 1 - deltaXi 2, deltaXi 3 - deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (D) (`irrq.tex:209`). -/
def captionBasisD : Fin 1 → (Fin 5 → ℝ) :=
  ![deltaXi 1 - deltaXi 2 + 2 • deltaXi 3 - 2 • deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (E) (`irrq.tex:264`). -/
def captionBasisE : Fin 1 → (Fin 5 → ℝ) :=
  ![deltaXi 1 - deltaXi 2 + 3 • deltaXi 3 - 3 • deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (F) (`irrq.tex:317`). -/
def captionBasisF : Fin 2 → (Fin 5 → ℝ) := ![deltaXi 1 - deltaXi 2 + 2 • deltaXi 3, deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (G) (`irrq.tex:372`). -/
def captionBasisG : Fin 1 → (Fin 5 → ℝ) :=
  ![deltaXi 1 - deltaXi 2 + 2 • deltaXi 3 - 3 • deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (H) (`irrq.tex:426`). -/
def captionBasisH : Fin 1 → (Fin 5 → ℝ) :=
  ![2 • deltaXi 1 - 2 • deltaXi 2 + 4 • deltaXi 3 - deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (I) (`irrq.tex:480`). -/
def captionBasisI : Fin 1 → (Fin 5 → ℝ) :=
  ![deltaXi 1 - deltaXi 2 + 2 • deltaXi 3 - 4 • deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (J) (`irrq.tex:532`). -/
def captionBasisJ : Fin 2 → (Fin 5 → ℝ) :=
  ![2 • deltaXi 1 - 2 • deltaXi 2 + deltaXi 3, 2 • deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (K) (`irrq.tex:585`). -/
def captionBasisK : Fin 1 → (Fin 5 → ℝ) :=
  ![4 • deltaXi 1 - 4 • deltaXi 2 + 2 • deltaXi 3 + deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (L) (`irrq.tex:638`). -/
def captionBasisL : Fin 1 → (Fin 5 → ℝ) :=
  ![4 • deltaXi 1 - 4 • deltaXi 2 + 2 • deltaXi 3 + 3 • deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (M) (`irrq.tex:691`). -/
def captionBasisM : Fin 1 → (Fin 5 → ℝ) :=
  ![4 • deltaXi 1 - 4 • deltaXi 2 + 2 • deltaXi 3 - deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (N) (`irrq.tex:743`). -/
def captionBasisN : Fin 2 → (Fin 5 → ℝ) :=
  ![deltaXi 1 - deltaXi 2 + deltaXi 4, deltaXi 3 - deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (O) (`irrq.tex:796`). -/
def captionBasisO : Fin 2 → (Fin 5 → ℝ) :=
  ![deltaXi 1 - deltaXi 2 - deltaXi 4, deltaXi 3 + deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (P) (`irrq.tex:848`). -/
def captionBasisP : Fin 2 → (Fin 5 → ℝ) := ![deltaXi 1 - deltaXi 2, 2 • deltaXi 3 + deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (Q) (`irrq.tex:900`). -/
def captionBasisQ : Fin 2 → (Fin 5 → ℝ) :=
  ![deltaXi 1 - deltaXi 2 + 2 • deltaXi 4, deltaXi 3 + deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (R) (`irrq.tex:952`). -/
def captionBasisR : Fin 2 → (Fin 5 → ℝ) :=
  ![2 • deltaXi 1 - 2 • deltaXi 2 + deltaXi 4, 2 • deltaXi 3 + deltaXi 4]
/-- Conserved-quantity caption basis for Figure 2 (S) (`irrq.tex:1003`). -/
def captionBasisS : Fin 3 → (Fin 5 → ℝ) :=
  ![deltaXi 1 + deltaXi 3, deltaXi 2 - deltaXi 3, deltaXi 4]
/-- Conserved-quantity caption basis for Figure 1 (A) (`not_irreq.tex:54`). -/
def captionBasisNotIrreqA : Fin 1 → (Fin 5 → ℝ) :=
  ![2 • deltaXi 1 - 2 • deltaXi 2 + deltaXi 3 - 3 • deltaXi 4]
/-- Conserved-quantity caption basis for Figure 1 (B) (`not_irreq.tex:108`). -/
def captionBasisNotIrreqB : Fin 1 → (Fin 5 → ℝ) :=
  ![2 • deltaXi 1 - 2 • deltaXi 2 + deltaXi 3 + 5 • deltaXi 4]
/-- Conserved-quantity caption basis for Figure 1 (C) (`not_irreq.tex:162`). -/
def captionBasisNotIrreqC : Fin 1 → (Fin 5 → ℝ) :=
  ![2 • deltaXi 1 - 2 • deltaXi 2 + deltaXi 3 - 5 • deltaXi 4]

end Papers.arxiv_2410_11292

end

public section

namespace Papers.arxiv_2410_11292

/-! ### 3. Private Diagonal-Pivot Basis Engine on `Fin 5` -/

private def v5 (row : List ℤ) (s : Fin 5) : ℝ := ((row.getD s.1 0 : ℤ) : ℝ)
private def checkRowConserved5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (row : List ℤ) : Bool :=
  L.all fun e ↦ if e.1.1 < 5 && e.1.2 < 5 && e.2.1 < 5 && e.2.2 < 5 then
    decide (row.getD e.1.1 0 + row.getD e.1.2 0 = row.getD e.2.1 0 + row.getD e.2.2 0) else true
private def arcCoeff5 (e : (ℕ × ℕ) × (ℕ × ℕ)) (t : ℕ) : ℤ :=
  (if t == e.1.1 then 1 else 0) + (if t == e.1.2 then 1 else 0) -
    (if t == e.2.1 then 1 else 0) - (if t == e.2.2 then 1 else 0)
private def arcKills5 (known : List Bool) (e : (ℕ × ℕ) × (ℕ × ℕ)) (s : ℕ) : Bool :=
  (e.1.1 < 5 && e.1.2 < 5 && e.2.1 < 5 && e.2.2 < 5) && (arcCoeff5 e s != 0) &&
  (List.range 5).all fun t ↦ (t == s) || (arcCoeff5 e t == 0) || known.getD t false
private def propagateStep5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (known : List Bool) : List Bool :=
  (List.range 5).map fun s ↦ known.getD s false || L.any fun e ↦ arcKills5 known e s
private def checkPB5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (k : ℕ)
    (w : List (List ℤ)) (piv : List ℕ) : Bool :=
  (w.length == k) && (piv.length == k) &&
  (w.all fun row ↦ (row.getD 0 0 == 0) && checkRowConserved5 L row) &&
  (piv.all fun p ↦ decide (0 < p ∧ p < 5)) &&
  ((List.range k).all fun i ↦ (List.range k).all fun j ↦
    let val := (w.getD i []).getD (piv.getD j 0) 0
    if i == j then val != 0 else val == 0) &&
  (Nat.iterate (propagateStep5 L) 2
    ((List.range 5).map fun s ↦ (s == 0) || piv.elem s)).all id
private def IsPB5 (L : List ((ℕ × ℕ) × (ℕ × ℕ))) {k : ℕ} (b : Fin k → (Fin 5 → ℝ)) : Prop :=
  ∃ (w : List (List ℤ)) (piv : List ℕ), checkPB5 L k w piv = true ∧
    ∀ r : Fin k, ∀ s : Fin 5, b r s = v5 (w.getD r.1 []) s
private def pivAt (piv : List ℕ) {k : ℕ} (r : Fin k) : Fin 5 :=
  ⟨(piv.getD r.1 0) % 5, Nat.mod_lt _ (by decide)⟩

private lemma v5_mem_mapPhi {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {row : List ℤ}
    (h : checkRowConserved5 L row = true) : v5 row ∈ (ofArcList 5 L).mapPhi := by
  rw [Interaction.mem_mapPhi_iff, Interaction.isConserved_iff]
  intro a b c d hadj; rw [ofArcList_adj] at hadj
  have hcheck : ∀ e ∈ L, e.1.1 < 5 → e.1.2 < 5 → e.2.1 < 5 → e.2.2 < 5 →
      row.getD e.1.1 0 + row.getD e.1.2 0 = row.getD e.2.1 0 + row.getD e.2.2 0 := by
    intro e he h1 h2 h3 h4; have h' := List.all_eq_true.mp h e he
    simp only [h1, h2, h3, h4, decide_true, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h'
    exact h'
  simp only [v5]; rcases hadj.2 with hm | hm
  · exact_mod_cast hcheck _ hm a.2 b.2 c.2 d.2
  · exact_mod_cast (hcheck _ hm c.2 d.2 a.2 b.2).symm

private lemma sum_arcCoeff5_eq_zero {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {δ : Fin 5 → ℝ}
    (hδ : δ ∈ (ofArcList 5 L).mapPhi) {e : (ℕ × ℕ) × (ℕ × ℕ)} (he : e ∈ L)
    (h1 : e.1.1 < 5) (h2 : e.1.2 < 5) (h3 : e.2.1 < 5) (h4 : e.2.2 < 5) :
    ∑ t : Fin 5, (arcCoeff5 e t.1 : ℝ) * δ t = 0 := by
  have hterm (t : Fin 5) : (arcCoeff5 e t.1 : ℝ) * δ t =
      (if t = ⟨e.1.1, h1⟩ then δ t else 0) + (if t = ⟨e.1.2, h2⟩ then δ t else 0) -
        (if t = ⟨e.2.1, h3⟩ then δ t else 0) - (if t = ⟨e.2.2, h4⟩ then δ t else 0) := by
    simp only [arcCoeff5, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
      beq_iff_eq, Fin.ext_iff, sub_mul, add_mul, ite_mul, one_mul, zero_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ]; simp only [↓reduceIte]
  let a : Fin 5 := ⟨e.1.1, h1⟩; let b : Fin 5 := ⟨e.1.2, h2⟩
  let c : Fin 5 := ⟨e.2.1, h3⟩; let d : Fin 5 := ⟨e.2.2, h4⟩
  by_cases heq : (a, b) = (c, d)
  · rcases Prod.mk.inj heq with ⟨ha, hb⟩; change δ a + δ b - δ c - δ d = 0; rw [ha, hb]; ring
  · have hcon := (Interaction.mem_mapPhi_iff _).mp hδ a b c d
      ((ofArcList_adj 5 L _ _).mpr ⟨heq, Or.inl he⟩)
    change δ a + δ b - δ c - δ d = 0; linarith

private lemma zero_of_propagateStep5 {L : List ((ℕ × ℕ) × (ℕ × ℕ))} {δ : Fin 5 → ℝ}
    (hδ : δ ∈ (ofArcList 5 L).mapPhi) {known : List Bool}
    (hknown : ∀ t : Fin 5, known.getD t.1 false = true → δ t = 0) :
    ∀ t : Fin 5, (propagateStep5 L known).getD t.1 false = true → δ t = 0 := by
  intro t ht
  have hget : (propagateStep5 L known).getD t.1 false =
      (known.getD t.1 false || L.any fun e ↦ arcKills5 known e t.1) := by
    simp only [propagateStep5, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range t.2, Option.map_some, Option.getD_some]
  rw [hget, Bool.or_eq_true, List.any_eq_true] at ht
  rcases ht with ht | ⟨e, he, hkills⟩
  · exact hknown t ht
  · simp only [arcKills5, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, beq_iff_eq] at hkills
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hne⟩, hall⟩ := hkills
    have hsum := sum_arcCoeff5_eq_zero hδ he h1 h2 h3 h4
    have hzero (u : Fin 5) (hut : u ≠ t) : (arcCoeff5 e u.1 : ℝ) * δ u = 0 := by
      rcases hall u.1 u.2 with (hu | hcu) | hku
      · exact absurd (Fin.ext hu) hut
      · simp [hcu]
      · simp [hknown u hku]
    rw [Finset.sum_eq_single t (fun u _ hut ↦ hzero u hut)
      (fun h ↦ absurd (Finset.mem_univ t) h)] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Int.cast_ne_zero.mpr hne)

private lemma pb5Props {k : ℕ} {I : Interaction (Fin 5)} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hI : I = ofArcList 5 L) {b : Fin k → (Fin 5 → ℝ)} {w : List (List ℤ)} {piv : List ℕ}
    (hcheck : checkPB5 L k w piv = true)
    (hbw : ∀ r : Fin k, ∀ s : Fin 5, b r s = v5 (w.getD r.1 []) s) :
    (∀ r : Fin k, b r ∈ I.mapPhi) ∧ (∀ r : Fin k, b r 0 = 0) ∧
    (∀ i j : Fin k, if i = j then b i (pivAt piv j) ≠ 0 else b i (pivAt piv j) = 0) ∧
    (∀ δ : Fin 5 → ℝ, δ ∈ I.mapPhi → δ 0 = 0 → (∀ r : Fin k, δ (pivAt piv r) = 0) → δ = 0) := by
  simp only [checkPB5, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨hw_len, hpiv_len⟩, hw_all⟩, hpiv_all⟩, hdiag_raw⟩, hfinal_raw⟩ := hcheck
  have hmem_w (r : Fin k) : w.getD r.1 [] ∈ w := by
    have hr : r.1 < w.length := hw_len ▸ r.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact List.getElem_mem hr
  have hpiv_val (r : Fin k) : (pivAt piv r).1 = piv.getD r.1 0 := by
    have hr : r.1 < piv.length := hpiv_len ▸ r.2; refine Nat.mod_eq_of_lt ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact (hpiv_all _ (List.getElem_mem hr)).2
  refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun i j ↦ ?_, fun δ hδ h0 hpiv ↦ ?_⟩
  · rw [hI, show b r = v5 (w.getD r.1 []) from funext (hbw r)]
    exact v5_mem_mapPhi (hw_all _ (hmem_w r)).2
  · rw [hbw r 0, v5, Fin.val_zero, (hw_all _ (hmem_w r)).1, Int.cast_zero]
  · have hij := hdiag_raw i.1 i.2 j.1 j.2; rw [hbw i (pivAt piv j), v5, hpiv_val j]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, bne_iff_ne] at hij ⊢; exact Int.cast_ne_zero.mpr hij
    · have hv : i.1 ≠ j.1 := Fin.val_ne_of_ne h
      simp only [h, hv, ↓reduceIte, beq_iff_eq] at hij ⊢; rw [hij, Int.cast_zero]
  · rw [hI] at hδ; let init := (List.range 5).map fun s ↦ (s == 0) || piv.elem s
    have hinit : ∀ t : Fin 5, init.getD t.1 false = true → δ t = 0 := by
      intro t ht
      have hget : init.getD t.1 false = ((t.1 == 0) || piv.elem t.1) := by
        simp only [init, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range t.2, Option.map_some, Option.getD_some]
      rw [hget, Bool.or_eq_true, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at ht
      rcases ht with ht0 | hmem
      · exact (Fin.ext (show t.1 = (0 : Fin 5).1 from ht0)) ▸ h0
      · obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
        let r : Fin k := ⟨idx, hpiv_len ▸ hidx⟩
        have hr_val : (pivAt piv r).1 = t.1 := by
          rw [hpiv_val r, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
            Option.getD_some, heq]
        exact (Fin.ext hr_val) ▸ hpiv r
    have hiter : ∀ n : ℕ, ∀ t : Fin 5,
        (Nat.iterate (propagateStep5 L) n init).getD t.1 false = true → δ t = 0 := by
      intro n; induction n with
      | zero => exact hinit
      | succ n ih => rw [Function.iterate_succ_apply']; exact zero_of_propagateStep5 hδ ih
    have hlen_step (l : List Bool) : (propagateStep5 L l).length = 5 := by simp [propagateStep5]
    have hlen_it : (Nat.iterate (propagateStep5 L) 2 init).length = 5 := by
      simp [Function.iterate_succ_apply', hlen_step]
    ext t; refine hiter 2 t ?_
    have ht : t.1 < (Nat.iterate (propagateStep5 L) 2 init).length :=
      Nat.lt_of_lt_of_eq t.2 hlen_it.symm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
    exact hfinal_raw _ (List.getElem_mem ht)

private lemma mem5 {k : ℕ} {I : Interaction (Fin 5)} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hI : I = ofArcList 5 L) {b : Fin k → (Fin 5 → ℝ)} (hb : IsPB5 L b) (r : Fin k) :
    b r ∈ I.mapPhi :=
  let ⟨_, _, hcheck, hbw⟩ := hb; (pb5Props hI hcheck hbw).1 r

private lemma repr5 {k : ℕ} (I : Interaction (Fin 5)) {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hI : I = ofArcList 5 L) {b : Fin k → (Fin 5 → ℝ)} (w : List (List ℤ)) (piv : List ℕ)
    (hcheck : checkPB5 L k w piv = true)
    (hbw : ∀ r : Fin k, ∀ s : Fin 5, b r s = v5 (w.getD r.1 []) s)
    {ξ : Fin 5 → ℝ} (hξ : ξ ∈ I.mapPhi) : ξ = ξ 0 • Function.const (Fin 5) 1 +
      ∑ r : Fin k, ((ξ (pivAt piv r) - ξ 0) / b r (pivAt piv r)) • b r := by
  obtain ⟨hb_mem, hb0, hbi, hkill⟩ := pb5Props hI hcheck hbw
  let c : Fin k → ℝ := fun r ↦ (ξ (pivAt piv r) - ξ 0) / b r (pivAt piv r)
  let δ : Fin 5 → ℝ := ξ - Function.const (Fin 5) (ξ 0) - ∑ r : Fin k, c r • b r
  have hδ_mem : δ ∈ I.mapPhi := I.mapPhi.sub_mem (I.mapPhi.sub_mem hξ (I.isConserved_const _))
    (I.mapPhi.sum_mem fun r _ ↦ I.mapPhi.smul_mem (c r) (hb_mem r))
  have hδ0 : δ 0 = 0 := by
    simp only [δ, Pi.sub_apply, Function.const_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hb0, mul_zero, Finset.sum_const_zero, sub_self]
  have hδp (j : Fin k) : δ (pivAt piv j) = 0 := by
    simp only [δ, Pi.sub_apply, Function.const_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ r : Fin k, c r * b r (pivAt piv j)) = c j * b j (pivAt piv j) := by
      refine Finset.sum_eq_single j (fun r _ hrj ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
      have h0rj := hbi r j; simp only [hrj, ↓reduceIte] at h0rj; simp [h0rj]
    have hne : b j (pivAt piv j) ≠ 0 := by simpa using hbi j j
    rw [hsum]; dsimp only [c]; rw [div_mul_cancel₀ _ hne]; ring
  have hconst : Function.const (Fin 5) (ξ 0) = ξ 0 • Function.const (Fin 5) 1 := by ext; simp
  ext s; have hs := congrFun (hkill δ hδ_mem hδ0 hδp) s
  dsimp only [δ, Pi.sub_apply, Pi.zero_apply] at hs
  rw [← hconst]; simp only [Pi.add_apply]; linarith

private lemma span5 {k : ℕ} {I : Interaction (Fin 5)} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hI : I = ofArcList 5 L) {b : Fin k → (Fin 5 → ℝ)} (hb : IsPB5 L b) :
    I.mapPhi = Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range b)) := by
  apply le_antisymm
  · intro ξ hξ; obtain ⟨w, piv, hcheck, hbw⟩ := hb; rw [repr5 I hI w piv hcheck hbw hξ]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self r))))
  · rw [Submodule.span_le]; rintro x (rfl | ⟨r, rfl⟩)
    · exact I.isConserved_const 1
    · exact mem5 hI hb r

private lemma li5 {k : ℕ} (I : Interaction (Fin 5)) {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hI : I = ofArcList 5 L) {b : Fin k → (Fin 5 → ℝ)} (hb : IsPB5 L b) :
    LinearIndependent ℝ
      (fun r : Fin k ↦ (Submodule.Quotient.mk ⟨b r, mem5 hI hb r⟩ : I.consvPhi)) := by
  obtain ⟨w, piv, hcheck, hbw⟩ := hb; obtain ⟨hb_mem, hb0, hbi, _⟩ := pb5Props hI hcheck hbw
  rw [Fintype.linearIndependent_iff]; intro c hc
  let xsum : I.mapPhi :=
    ⟨∑ r : Fin k, c r • b r, I.mapPhi.sum_mem fun r _ ↦ I.mapPhi.smul_mem (c r) (hb_mem r)⟩
  have hmk : (Submodule.Quotient.mk xsum : I.consvPhi) = 0 := by
    let mkQ := ((Interaction.constSubmodule (Fin 5)).comap I.mapPhi.subtype).mkQ
    have hx : xsum = ∑ r : Fin k, c r • (⟨b r, hb_mem r⟩ : I.mapPhi) := by ext s; simp [xsum]
    have hq : mkQ (∑ r : Fin k, c r • ⟨b r, hb_mem r⟩) =
        ∑ r : Fin k, c r • mkQ ⟨b r, hb_mem r⟩ := by simp only [map_sum, map_smul]
    rw [← hx] at hq; exact (hq.trans hc : (Submodule.Quotient.mk xsum : I.consvPhi) = 0)
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    Interaction.mem_constSubmodule_iff] at hmk
  obtain ⟨α, hα⟩ := hmk
  have hα0 : α = 0 := by
    have h0 := congrFun hα 0
    simp only [xsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply] at h0
    simpa [hb0] using h0.symm
  subst hα0; intro j; have hj := congrFun hα (pivAt piv j)
  simp only [xsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.const_apply] at hj
  have hsum : (∑ r : Fin k, c r * b r (pivAt piv j)) = c j * b j (pivAt piv j) := by
    refine Finset.sum_eq_single j (fun r _ hrj ↦ ?_) (fun hmj ↦ absurd (Finset.mem_univ j) hmj)
    have h0rj := hbi r j; simp only [hrj, ↓reduceIte] at h0rj; simp [h0rj]
  have hne : b j (pivAt piv j) ≠ 0 := by simpa using hbi j j
  rw [hsum] at hj; exact (mul_eq_zero.mp hj).resolve_right hne

private lemma spanTop5 {k : ℕ} (I : Interaction (Fin 5)) {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hI : I = ofArcList 5 L) {b : Fin k → (Fin 5 → ℝ)} (hb : IsPB5 L b) :
    ⊤ ≤ Submodule.span ℝ (Set.range fun r : Fin k ↦
      (Submodule.Quotient.mk ⟨b r, mem5 hI hb r⟩ : I.consvPhi)) := by
  have hb_mem := mem5 hI hb; obtain ⟨w, piv, hcheck, hbw⟩ := hb; intro q _
  induction q using Submodule.Quotient.induction_on with | H x =>
  let c : Fin k → ℝ :=
    fun r ↦ ((x : Fin 5 → ℝ) (pivAt piv r) - (x : Fin 5 → ℝ) 0) / b r (pivAt piv r)
  have hconst : Submodule.Quotient.mk
      (⟨Function.const (Fin 5) ((x : Fin 5 → ℝ) 0), I.isConserved_const _⟩ : I.mapPhi) =
      (0 : I.consvPhi) := by
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    exact Interaction.const_mem_constSubmodule _
  have hxeq : x = ⟨Function.const (Fin 5) ((x : Fin 5 → ℝ) 0), I.isConserved_const _⟩ +
      ∑ r : Fin k, c r • ⟨b r, hb_mem r⟩ := by
    ext s; have hs := congrFun (repr5 I hI w piv hcheck hbw x.2) s
    simp only [Pi.add_apply, Pi.smul_apply, Function.const_apply, smul_eq_mul, mul_one,
      Finset.sum_apply] at hs
    simp only [c, Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, Pi.add_apply,
      Pi.smul_apply, Function.const_apply, smul_eq_mul, Finset.sum_apply]; exact hs
  have hmk : (Submodule.Quotient.mk (∑ r : Fin k, c r • ⟨b r, hb_mem r⟩) : I.consvPhi) =
      ∑ r : Fin k, c r • (Submodule.Quotient.mk ⟨b r, hb_mem r⟩ : I.consvPhi) := by
    let mkQ := ((Interaction.constSubmodule (Fin 5)).comap I.mapPhi.subtype).mkQ
    change mkQ _ = ∑ r : Fin k, c r • mkQ _; simp only [map_sum, map_smul]
  rw [hxeq, Submodule.Quotient.mk_add, hconst, zero_add, hmk]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self r))

private noncomputable def basis5 {k : ℕ} {I : Interaction (Fin 5)} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hI : I = ofArcList 5 L) {b : Fin k → (Fin 5 → ℝ)} (hb : IsPB5 L b) :
    Module.Basis (Fin k) ℝ I.consvPhi :=
  Module.Basis.mk (li5 I hI hb) (spanTop5 I hI hb)

private lemma basis5_apply {k : ℕ} {I : Interaction (Fin 5)} {L : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hI : I = ofArcList 5 L) {b : Fin k → (Fin 5 → ℝ)} (hb : IsPB5 L b)
    (hmem : ∀ r : Fin k, b r ∈ I.mapPhi) (r : Fin k) :
    basis5 hI hb r = Submodule.Quotient.mk ⟨b r, hmem r⟩ := by
  rw [basis5, Module.Basis.mk_apply]

/-! ### 4. Conservation, `mapPhi` Spanning, and `consvPhi` Bases (Figures 2 & 1) -/

private lemma certA : IsPB5 interactionAArcs captionBasisA :=
  ⟨[[0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [1, 2, 3, 4],
   by rw [interactionAArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisA, v5] <;> norm_num⟩
/-- Every `captionBasisA` vector lies in `interactionA.mapPhi` (`irrq.tex:50`). -/
theorem captionBasisA_mem_mapPhi (r : Fin 4) : captionBasisA r ∈ interactionA.mapPhi :=
  mem5 interactionA_def certA r
/-- `interactionA.mapPhi` is spanned by constants and `captionBasisA` (`irrq.tex:50`). -/
theorem interactionA_mapPhi_eq_span : interactionA.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisA)) :=
  span5 interactionA_def certA
/-- Basis of `interactionA.consvPhi` given by `captionBasisA` (`irrq.tex:50`). -/
noncomputable def interactionA_consvPhiBasis : Module.Basis (Fin 4) ℝ interactionA.consvPhi :=
  basis5 interactionA_def certA
@[simp] theorem interactionA_consvPhiBasis_apply (r : Fin 4) : interactionA_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisA r, captionBasisA_mem_mapPhi r⟩ :=
  basis5_apply interactionA_def certA captionBasisA_mem_mapPhi r
private lemma certB : IsPB5 interactionBArcs captionBasisB :=
  ⟨[[0, 1, -1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]], [1, 3, 4],
   by rw [interactionBArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisB, v5] <;> norm_num⟩
/-- Every `captionBasisB` vector lies in `interactionB.mapPhi` (`irrq.tex:101`). -/
theorem captionBasisB_mem_mapPhi (r : Fin 3) : captionBasisB r ∈ interactionB.mapPhi :=
  mem5 interactionB_def certB r
/-- `interactionB.mapPhi` is spanned by constants and `captionBasisB` (`irrq.tex:101`). -/
theorem interactionB_mapPhi_eq_span : interactionB.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisB)) :=
  span5 interactionB_def certB
/-- Basis of `interactionB.consvPhi` given by `captionBasisB` (`irrq.tex:101`). -/
noncomputable def interactionB_consvPhiBasis : Module.Basis (Fin 3) ℝ interactionB.consvPhi :=
  basis5 interactionB_def certB
@[simp] theorem interactionB_consvPhiBasis_apply (r : Fin 3) : interactionB_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisB r, captionBasisB_mem_mapPhi r⟩ :=
  basis5_apply interactionB_def certB captionBasisB_mem_mapPhi r
private lemma certC : IsPB5 interactionCArcs captionBasisC :=
  ⟨[[0, 1, -1, 0, 0], [0, 0, 0, 1, -1]], [1, 3], by rw [interactionCArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisC, v5] <;> norm_num⟩
/-- Every `captionBasisC` vector lies in `interactionC.mapPhi` (`irrq.tex:153`). -/
theorem captionBasisC_mem_mapPhi (r : Fin 2) : captionBasisC r ∈ interactionC.mapPhi :=
  mem5 interactionC_def certC r
/-- `interactionC.mapPhi` is spanned by constants and `captionBasisC` (`irrq.tex:153`). -/
theorem interactionC_mapPhi_eq_span : interactionC.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisC)) :=
  span5 interactionC_def certC
/-- Basis of `interactionC.consvPhi` given by `captionBasisC` (`irrq.tex:153`). -/
noncomputable def interactionC_consvPhiBasis : Module.Basis (Fin 2) ℝ interactionC.consvPhi :=
  basis5 interactionC_def certC
@[simp] theorem interactionC_consvPhiBasis_apply (r : Fin 2) : interactionC_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisC r, captionBasisC_mem_mapPhi r⟩ :=
  basis5_apply interactionC_def certC captionBasisC_mem_mapPhi r
private lemma certD : IsPB5 interactionDArcs captionBasisD :=
  ⟨[[0, 1, -1, 2, -2]], [1], by rw [interactionDArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisD, v5] <;> norm_num⟩
/-- Every `captionBasisD` vector lies in `interactionD.mapPhi` (`irrq.tex:209`). -/
theorem captionBasisD_mem_mapPhi (r : Fin 1) : captionBasisD r ∈ interactionD.mapPhi :=
  mem5 interactionD_def certD r
/-- `interactionD.mapPhi` is spanned by constants and `captionBasisD` (`irrq.tex:209`). -/
theorem interactionD_mapPhi_eq_span : interactionD.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisD)) :=
  span5 interactionD_def certD
/-- Basis of `interactionD.consvPhi` given by `captionBasisD` (`irrq.tex:209`). -/
noncomputable def interactionD_consvPhiBasis : Module.Basis (Fin 1) ℝ interactionD.consvPhi :=
  basis5 interactionD_def certD
@[simp] theorem interactionD_consvPhiBasis_apply (r : Fin 1) : interactionD_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisD r, captionBasisD_mem_mapPhi r⟩ :=
  basis5_apply interactionD_def certD captionBasisD_mem_mapPhi r
private lemma certE : IsPB5 interactionEArcs captionBasisE :=
  ⟨[[0, 1, -1, 3, -3]], [1], by rw [interactionEArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisE, v5] <;> norm_num⟩
/-- Every `captionBasisE` vector lies in `interactionE.mapPhi` (`irrq.tex:264`). -/
theorem captionBasisE_mem_mapPhi (r : Fin 1) : captionBasisE r ∈ interactionE.mapPhi :=
  mem5 interactionE_def certE r
/-- `interactionE.mapPhi` is spanned by constants and `captionBasisE` (`irrq.tex:264`). -/
theorem interactionE_mapPhi_eq_span : interactionE.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisE)) :=
  span5 interactionE_def certE
/-- Basis of `interactionE.consvPhi` given by `captionBasisE` (`irrq.tex:264`). -/
noncomputable def interactionE_consvPhiBasis : Module.Basis (Fin 1) ℝ interactionE.consvPhi :=
  basis5 interactionE_def certE
@[simp] theorem interactionE_consvPhiBasis_apply (r : Fin 1) : interactionE_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisE r, captionBasisE_mem_mapPhi r⟩ :=
  basis5_apply interactionE_def certE captionBasisE_mem_mapPhi r
private lemma certF : IsPB5 interactionFArcs captionBasisF :=
  ⟨[[0, 1, -1, 2, 0], [0, 0, 0, 0, 1]], [1, 4], by rw [interactionFArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisF, v5] <;> norm_num⟩
/-- Every `captionBasisF` vector lies in `interactionF.mapPhi` (`irrq.tex:317`). -/
theorem captionBasisF_mem_mapPhi (r : Fin 2) : captionBasisF r ∈ interactionF.mapPhi :=
  mem5 interactionF_def certF r
/-- `interactionF.mapPhi` is spanned by constants and `captionBasisF` (`irrq.tex:317`). -/
theorem interactionF_mapPhi_eq_span : interactionF.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisF)) :=
  span5 interactionF_def certF
/-- Basis of `interactionF.consvPhi` given by `captionBasisF` (`irrq.tex:317`). -/
noncomputable def interactionF_consvPhiBasis : Module.Basis (Fin 2) ℝ interactionF.consvPhi :=
  basis5 interactionF_def certF
@[simp] theorem interactionF_consvPhiBasis_apply (r : Fin 2) : interactionF_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisF r, captionBasisF_mem_mapPhi r⟩ :=
  basis5_apply interactionF_def certF captionBasisF_mem_mapPhi r
private lemma certG : IsPB5 interactionGArcs captionBasisG :=
  ⟨[[0, 1, -1, 2, -3]], [1], by rw [interactionGArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisG, v5] <;> norm_num⟩
/-- Every `captionBasisG` vector lies in `interactionG.mapPhi` (`irrq.tex:372`). -/
theorem captionBasisG_mem_mapPhi (r : Fin 1) : captionBasisG r ∈ interactionG.mapPhi :=
  mem5 interactionG_def certG r
/-- `interactionG.mapPhi` is spanned by constants and `captionBasisG` (`irrq.tex:372`). -/
theorem interactionG_mapPhi_eq_span : interactionG.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisG)) :=
  span5 interactionG_def certG
/-- Basis of `interactionG.consvPhi` given by `captionBasisG` (`irrq.tex:372`). -/
noncomputable def interactionG_consvPhiBasis : Module.Basis (Fin 1) ℝ interactionG.consvPhi :=
  basis5 interactionG_def certG
@[simp] theorem interactionG_consvPhiBasis_apply (r : Fin 1) : interactionG_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisG r, captionBasisG_mem_mapPhi r⟩ :=
  basis5_apply interactionG_def certG captionBasisG_mem_mapPhi r
private lemma certH : IsPB5 interactionHArcs captionBasisH :=
  ⟨[[0, 2, -2, 4, -1]], [1], by rw [interactionHArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisH, v5] <;> norm_num⟩
/-- Every `captionBasisH` vector lies in `interactionH.mapPhi` (`irrq.tex:426`). -/
theorem captionBasisH_mem_mapPhi (r : Fin 1) : captionBasisH r ∈ interactionH.mapPhi :=
  mem5 interactionH_def certH r
/-- `interactionH.mapPhi` is spanned by constants and `captionBasisH` (`irrq.tex:426`). -/
theorem interactionH_mapPhi_eq_span : interactionH.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisH)) :=
  span5 interactionH_def certH
/-- Basis of `interactionH.consvPhi` given by `captionBasisH` (`irrq.tex:426`). -/
noncomputable def interactionH_consvPhiBasis : Module.Basis (Fin 1) ℝ interactionH.consvPhi :=
  basis5 interactionH_def certH
@[simp] theorem interactionH_consvPhiBasis_apply (r : Fin 1) : interactionH_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisH r, captionBasisH_mem_mapPhi r⟩ :=
  basis5_apply interactionH_def certH captionBasisH_mem_mapPhi r
private lemma certI : IsPB5 interactionIArcs captionBasisI :=
  ⟨[[0, 1, -1, 2, -4]], [1], by rw [interactionIArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisI, v5] <;> norm_num⟩
/-- Every `captionBasisI` vector lies in `interactionI.mapPhi` (`irrq.tex:480`). -/
theorem captionBasisI_mem_mapPhi (r : Fin 1) : captionBasisI r ∈ interactionI.mapPhi :=
  mem5 interactionI_def certI r
/-- `interactionI.mapPhi` is spanned by constants and `captionBasisI` (`irrq.tex:480`). -/
theorem interactionI_mapPhi_eq_span : interactionI.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisI)) :=
  span5 interactionI_def certI
/-- Basis of `interactionI.consvPhi` given by `captionBasisI` (`irrq.tex:480`). -/
noncomputable def interactionI_consvPhiBasis : Module.Basis (Fin 1) ℝ interactionI.consvPhi :=
  basis5 interactionI_def certI
@[simp] theorem interactionI_consvPhiBasis_apply (r : Fin 1) : interactionI_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisI r, captionBasisI_mem_mapPhi r⟩ :=
  basis5_apply interactionI_def certI captionBasisI_mem_mapPhi r
private lemma certJ : IsPB5 interactionJArcs captionBasisJ :=
  ⟨[[0, 2, -2, 1, 0], [0, 0, 0, 0, 2]], [1, 4], by rw [interactionJArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisJ, v5] <;> norm_num⟩
/-- Every `captionBasisJ` vector lies in `interactionJ.mapPhi` (`irrq.tex:532`). -/
theorem captionBasisJ_mem_mapPhi (r : Fin 2) : captionBasisJ r ∈ interactionJ.mapPhi :=
  mem5 interactionJ_def certJ r
/-- `interactionJ.mapPhi` is spanned by constants and `captionBasisJ` (`irrq.tex:532`). -/
theorem interactionJ_mapPhi_eq_span : interactionJ.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisJ)) :=
  span5 interactionJ_def certJ
/-- Basis of `interactionJ.consvPhi` given by `captionBasisJ` (`irrq.tex:532`). -/
noncomputable def interactionJ_consvPhiBasis : Module.Basis (Fin 2) ℝ interactionJ.consvPhi :=
  basis5 interactionJ_def certJ
@[simp] theorem interactionJ_consvPhiBasis_apply (r : Fin 2) : interactionJ_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisJ r, captionBasisJ_mem_mapPhi r⟩ :=
  basis5_apply interactionJ_def certJ captionBasisJ_mem_mapPhi r
private lemma certK : IsPB5 interactionKArcs captionBasisK :=
  ⟨[[0, 4, -4, 2, 1]], [1], by rw [interactionKArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisK, v5] <;> norm_num⟩
/-- Every `captionBasisK` vector lies in `interactionK.mapPhi` (`irrq.tex:585`). -/
theorem captionBasisK_mem_mapPhi (r : Fin 1) : captionBasisK r ∈ interactionK.mapPhi :=
  mem5 interactionK_def certK r
/-- `interactionK.mapPhi` is spanned by constants and `captionBasisK` (`irrq.tex:585`). -/
theorem interactionK_mapPhi_eq_span : interactionK.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisK)) :=
  span5 interactionK_def certK
/-- Basis of `interactionK.consvPhi` given by `captionBasisK` (`irrq.tex:585`). -/
noncomputable def interactionK_consvPhiBasis : Module.Basis (Fin 1) ℝ interactionK.consvPhi :=
  basis5 interactionK_def certK
@[simp] theorem interactionK_consvPhiBasis_apply (r : Fin 1) : interactionK_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisK r, captionBasisK_mem_mapPhi r⟩ :=
  basis5_apply interactionK_def certK captionBasisK_mem_mapPhi r
private lemma certL : IsPB5 interactionLArcs captionBasisL :=
  ⟨[[0, 4, -4, 2, 3]], [1], by rw [interactionLArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisL, v5] <;> norm_num⟩
/-- Every `captionBasisL` vector lies in `interactionL.mapPhi` (`irrq.tex:638`). -/
theorem captionBasisL_mem_mapPhi (r : Fin 1) : captionBasisL r ∈ interactionL.mapPhi :=
  mem5 interactionL_def certL r
/-- `interactionL.mapPhi` is spanned by constants and `captionBasisL` (`irrq.tex:638`). -/
theorem interactionL_mapPhi_eq_span : interactionL.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisL)) :=
  span5 interactionL_def certL
/-- Basis of `interactionL.consvPhi` given by `captionBasisL` (`irrq.tex:638`). -/
noncomputable def interactionL_consvPhiBasis : Module.Basis (Fin 1) ℝ interactionL.consvPhi :=
  basis5 interactionL_def certL
@[simp] theorem interactionL_consvPhiBasis_apply (r : Fin 1) : interactionL_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisL r, captionBasisL_mem_mapPhi r⟩ :=
  basis5_apply interactionL_def certL captionBasisL_mem_mapPhi r
private lemma certM : IsPB5 interactionMArcs captionBasisM :=
  ⟨[[0, 4, -4, 2, -1]], [1], by rw [interactionMArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisM, v5] <;> norm_num⟩
/-- Every `captionBasisM` vector lies in `interactionM.mapPhi` (`irrq.tex:691`). -/
theorem captionBasisM_mem_mapPhi (r : Fin 1) : captionBasisM r ∈ interactionM.mapPhi :=
  mem5 interactionM_def certM r
/-- `interactionM.mapPhi` is spanned by constants and `captionBasisM` (`irrq.tex:691`). -/
theorem interactionM_mapPhi_eq_span : interactionM.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisM)) :=
  span5 interactionM_def certM
/-- Basis of `interactionM.consvPhi` given by `captionBasisM` (`irrq.tex:691`). -/
noncomputable def interactionM_consvPhiBasis : Module.Basis (Fin 1) ℝ interactionM.consvPhi :=
  basis5 interactionM_def certM
@[simp] theorem interactionM_consvPhiBasis_apply (r : Fin 1) : interactionM_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisM r, captionBasisM_mem_mapPhi r⟩ :=
  basis5_apply interactionM_def certM captionBasisM_mem_mapPhi r
private lemma certN : IsPB5 interactionNArcs captionBasisN :=
  ⟨[[0, 1, -1, 0, 1], [0, 0, 0, 1, -1]], [1, 3], by rw [interactionNArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisN, v5] <;> norm_num⟩
/-- Every `captionBasisN` vector lies in `interactionN.mapPhi` (`irrq.tex:743`). -/
theorem captionBasisN_mem_mapPhi (r : Fin 2) : captionBasisN r ∈ interactionN.mapPhi :=
  mem5 interactionN_def certN r
/-- `interactionN.mapPhi` is spanned by constants and `captionBasisN` (`irrq.tex:743`). -/
theorem interactionN_mapPhi_eq_span : interactionN.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisN)) :=
  span5 interactionN_def certN
/-- Basis of `interactionN.consvPhi` given by `captionBasisN` (`irrq.tex:743`). -/
noncomputable def interactionN_consvPhiBasis : Module.Basis (Fin 2) ℝ interactionN.consvPhi :=
  basis5 interactionN_def certN
@[simp] theorem interactionN_consvPhiBasis_apply (r : Fin 2) : interactionN_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisN r, captionBasisN_mem_mapPhi r⟩ :=
  basis5_apply interactionN_def certN captionBasisN_mem_mapPhi r
private lemma certO : IsPB5 interactionOArcs captionBasisO :=
  ⟨[[0, 1, -1, 0, -1], [0, 0, 0, 1, 1]], [1, 3], by rw [interactionOArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisO, v5] <;> norm_num⟩
/-- Every `captionBasisO` vector lies in `interactionO.mapPhi` (`irrq.tex:796`). -/
theorem captionBasisO_mem_mapPhi (r : Fin 2) : captionBasisO r ∈ interactionO.mapPhi :=
  mem5 interactionO_def certO r
/-- `interactionO.mapPhi` is spanned by constants and `captionBasisO` (`irrq.tex:796`). -/
theorem interactionO_mapPhi_eq_span : interactionO.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisO)) :=
  span5 interactionO_def certO
/-- Basis of `interactionO.consvPhi` given by `captionBasisO` (`irrq.tex:796`). -/
noncomputable def interactionO_consvPhiBasis : Module.Basis (Fin 2) ℝ interactionO.consvPhi :=
  basis5 interactionO_def certO
@[simp] theorem interactionO_consvPhiBasis_apply (r : Fin 2) : interactionO_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisO r, captionBasisO_mem_mapPhi r⟩ :=
  basis5_apply interactionO_def certO captionBasisO_mem_mapPhi r
private lemma certP : IsPB5 interactionPArcs captionBasisP :=
  ⟨[[0, 1, -1, 0, 0], [0, 0, 0, 2, 1]], [1, 3], by rw [interactionPArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisP, v5] <;> norm_num⟩
/-- Every `captionBasisP` vector lies in `interactionP.mapPhi` (`irrq.tex:848`). -/
theorem captionBasisP_mem_mapPhi (r : Fin 2) : captionBasisP r ∈ interactionP.mapPhi :=
  mem5 interactionP_def certP r
/-- `interactionP.mapPhi` is spanned by constants and `captionBasisP` (`irrq.tex:848`). -/
theorem interactionP_mapPhi_eq_span : interactionP.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisP)) :=
  span5 interactionP_def certP
/-- Basis of `interactionP.consvPhi` given by `captionBasisP` (`irrq.tex:848`). -/
noncomputable def interactionP_consvPhiBasis : Module.Basis (Fin 2) ℝ interactionP.consvPhi :=
  basis5 interactionP_def certP
@[simp] theorem interactionP_consvPhiBasis_apply (r : Fin 2) : interactionP_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisP r, captionBasisP_mem_mapPhi r⟩ :=
  basis5_apply interactionP_def certP captionBasisP_mem_mapPhi r
private lemma certQ : IsPB5 interactionQArcs captionBasisQ :=
  ⟨[[0, 1, -1, 0, 2], [0, 0, 0, 1, 1]], [1, 3], by rw [interactionQArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisQ, v5] <;> norm_num⟩
/-- Every `captionBasisQ` vector lies in `interactionQ.mapPhi` (`irrq.tex:900`). -/
theorem captionBasisQ_mem_mapPhi (r : Fin 2) : captionBasisQ r ∈ interactionQ.mapPhi :=
  mem5 interactionQ_def certQ r
/-- `interactionQ.mapPhi` is spanned by constants and `captionBasisQ` (`irrq.tex:900`). -/
theorem interactionQ_mapPhi_eq_span : interactionQ.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisQ)) :=
  span5 interactionQ_def certQ
/-- Basis of `interactionQ.consvPhi` given by `captionBasisQ` (`irrq.tex:900`). -/
noncomputable def interactionQ_consvPhiBasis : Module.Basis (Fin 2) ℝ interactionQ.consvPhi :=
  basis5 interactionQ_def certQ
@[simp] theorem interactionQ_consvPhiBasis_apply (r : Fin 2) : interactionQ_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisQ r, captionBasisQ_mem_mapPhi r⟩ :=
  basis5_apply interactionQ_def certQ captionBasisQ_mem_mapPhi r
private lemma certR : IsPB5 interactionRArcs captionBasisR :=
  ⟨[[0, 2, -2, 0, 1], [0, 0, 0, 2, 1]], [1, 3], by rw [interactionRArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisR, v5] <;> norm_num⟩
/-- Every `captionBasisR` vector lies in `interactionR.mapPhi` (`irrq.tex:952`). -/
theorem captionBasisR_mem_mapPhi (r : Fin 2) : captionBasisR r ∈ interactionR.mapPhi :=
  mem5 interactionR_def certR r
/-- `interactionR.mapPhi` is spanned by constants and `captionBasisR` (`irrq.tex:952`). -/
theorem interactionR_mapPhi_eq_span : interactionR.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisR)) :=
  span5 interactionR_def certR
/-- Basis of `interactionR.consvPhi` given by `captionBasisR` (`irrq.tex:952`). -/
noncomputable def interactionR_consvPhiBasis : Module.Basis (Fin 2) ℝ interactionR.consvPhi :=
  basis5 interactionR_def certR
@[simp] theorem interactionR_consvPhiBasis_apply (r : Fin 2) : interactionR_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisR r, captionBasisR_mem_mapPhi r⟩ :=
  basis5_apply interactionR_def certR captionBasisR_mem_mapPhi r
private lemma certS : IsPB5 interactionSArcs captionBasisS :=
  ⟨[[0, 1, 0, 1, 0], [0, 0, 1, -1, 0], [0, 0, 0, 0, 1]], [1, 2, 4],
   by rw [interactionSArcs_def]; decide,
   fun r s ↦ by fin_cases r <;> fin_cases s <;> dsimp only [captionBasisS, v5] <;> norm_num⟩
/-- Every `captionBasisS` vector lies in `interactionS.mapPhi` (`irrq.tex:1003`). -/
theorem captionBasisS_mem_mapPhi (r : Fin 3) : captionBasisS r ∈ interactionS.mapPhi :=
  mem5 interactionS_def certS r
/-- `interactionS.mapPhi` is spanned by constants and `captionBasisS` (`irrq.tex:1003`). -/
theorem interactionS_mapPhi_eq_span : interactionS.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisS)) :=
  span5 interactionS_def certS
/-- Basis of `interactionS.consvPhi` given by `captionBasisS` (`irrq.tex:1003`). -/
noncomputable def interactionS_consvPhiBasis : Module.Basis (Fin 3) ℝ interactionS.consvPhi :=
  basis5 interactionS_def certS
@[simp] theorem interactionS_consvPhiBasis_apply (r : Fin 3) : interactionS_consvPhiBasis r =
    Submodule.Quotient.mk ⟨captionBasisS r, captionBasisS_mem_mapPhi r⟩ :=
  basis5_apply interactionS_def certS captionBasisS_mem_mapPhi r

private lemma certNotIrreqA : IsPB5 interactionNotIrreqAArcs captionBasisNotIrreqA :=
  ⟨[[0, 2, -2, 1, -3]], [1], by rw [interactionNotIrreqAArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisNotIrreqA, v5] <;> norm_num⟩
/-- `captionBasisNotIrreqA` lies in `interactionNotIrreqA.mapPhi` (`not_irreq.tex:54`). -/
theorem captionBasisNotIrreqA_mem_mapPhi (r : Fin 1) :
    captionBasisNotIrreqA r ∈ interactionNotIrreqA.mapPhi :=
  mem5 interactionNotIrreqA_def certNotIrreqA r
/-- Span characterization of `interactionNotIrreqA.mapPhi` (`not_irreq.tex:54`). -/
theorem interactionNotIrreqA_mapPhi_eq_span : interactionNotIrreqA.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisNotIrreqA)) :=
  span5 interactionNotIrreqA_def certNotIrreqA
/-- Basis of `interactionNotIrreqA.consvPhi` (`not_irreq.tex:54`). -/
noncomputable def interactionNotIrreqA_consvPhiBasis :
    Module.Basis (Fin 1) ℝ interactionNotIrreqA.consvPhi :=
  basis5 interactionNotIrreqA_def certNotIrreqA
@[simp] theorem interactionNotIrreqA_consvPhiBasis_apply (r : Fin 1) :
    interactionNotIrreqA_consvPhiBasis r =
      Submodule.Quotient.mk ⟨captionBasisNotIrreqA r, captionBasisNotIrreqA_mem_mapPhi r⟩ :=
  basis5_apply interactionNotIrreqA_def certNotIrreqA captionBasisNotIrreqA_mem_mapPhi r
private lemma certNotIrreqB : IsPB5 interactionNotIrreqBArcs captionBasisNotIrreqB :=
  ⟨[[0, 2, -2, 1, 5]], [1], by rw [interactionNotIrreqBArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisNotIrreqB, v5] <;> norm_num⟩
/-- `captionBasisNotIrreqB` lies in `interactionNotIrreqB.mapPhi` (`not_irreq.tex:108`). -/
theorem captionBasisNotIrreqB_mem_mapPhi (r : Fin 1) :
    captionBasisNotIrreqB r ∈ interactionNotIrreqB.mapPhi :=
  mem5 interactionNotIrreqB_def certNotIrreqB r
/-- Span characterization of `interactionNotIrreqB.mapPhi` (`not_irreq.tex:108`). -/
theorem interactionNotIrreqB_mapPhi_eq_span : interactionNotIrreqB.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisNotIrreqB)) :=
  span5 interactionNotIrreqB_def certNotIrreqB
/-- Basis of `interactionNotIrreqB.consvPhi` (`not_irreq.tex:108`). -/
noncomputable def interactionNotIrreqB_consvPhiBasis :
    Module.Basis (Fin 1) ℝ interactionNotIrreqB.consvPhi :=
  basis5 interactionNotIrreqB_def certNotIrreqB
@[simp] theorem interactionNotIrreqB_consvPhiBasis_apply (r : Fin 1) :
    interactionNotIrreqB_consvPhiBasis r =
      Submodule.Quotient.mk ⟨captionBasisNotIrreqB r, captionBasisNotIrreqB_mem_mapPhi r⟩ :=
  basis5_apply interactionNotIrreqB_def certNotIrreqB captionBasisNotIrreqB_mem_mapPhi r
private lemma certNotIrreqC : IsPB5 interactionNotIrreqCArcs captionBasisNotIrreqC :=
  ⟨[[0, 2, -2, 1, -5]], [1], by rw [interactionNotIrreqCArcs_def]; decide,
   fun r s ↦ by fin_cases r; fin_cases s <;> dsimp only [captionBasisNotIrreqC, v5] <;> norm_num⟩
/-- `captionBasisNotIrreqC` lies in `interactionNotIrreqC.mapPhi` (`not_irreq.tex:162`). -/
theorem captionBasisNotIrreqC_mem_mapPhi (r : Fin 1) :
    captionBasisNotIrreqC r ∈ interactionNotIrreqC.mapPhi :=
  mem5 interactionNotIrreqC_def certNotIrreqC r
/-- Span characterization of `interactionNotIrreqC.mapPhi` (`not_irreq.tex:162`). -/
theorem interactionNotIrreqC_mapPhi_eq_span : interactionNotIrreqC.mapPhi =
    Submodule.span ℝ (insert (Function.const (Fin 5) 1) (Set.range captionBasisNotIrreqC)) :=
  span5 interactionNotIrreqC_def certNotIrreqC
/-- Basis of `interactionNotIrreqC.consvPhi` (`not_irreq.tex:162`). -/
noncomputable def interactionNotIrreqC_consvPhiBasis :
    Module.Basis (Fin 1) ℝ interactionNotIrreqC.consvPhi :=
  basis5 interactionNotIrreqC_def certNotIrreqC
@[simp] theorem interactionNotIrreqC_consvPhiBasis_apply (r : Fin 1) :
    interactionNotIrreqC_consvPhiBasis r =
      Submodule.Quotient.mk ⟨captionBasisNotIrreqC r, captionBasisNotIrreqC_mem_mapPhi r⟩ :=
  basis5_apply interactionNotIrreqC_def certNotIrreqC captionBasisNotIrreqC_mem_mapPhi r

end Papers.arxiv_2410_11292

end
