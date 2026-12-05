module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.ExtendedFissionTree

/-!
# Enumeration of Extended and Tame Fission Trees (§5)

This module formalizes Corollary 15, the rank-$n$ tame fission tree count of Lemma 12, and the
Figure 11 concrete example in §5 (`Extended fission trees`, `lines 1634–1688, 1751–1758`) of
Philip Boalch, *Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`):

1. **Corollary 15(a) (`card_extendedFissionTreeClass_slope_pos`)**: for $n, k \ge 1$, the number
   of isomorphism classes of rank-$n$ untwisted extended fission trees of slope $k$ is
   $\psi(k + 2, n)$.
2. **Corollary 15(b) (`card_semisimple_extendedFissionTreeClass_slope_pos`)**: for $n, k \ge 1$,
   the number of isomorphism classes of rank-$n$ untwisted semisimple extended fission trees of
   slope $k$ is $\phi(k + 2, n)$.
3. **Corollary 15(c) (`card_extendedFissionTreeClass_slope_zero`,
   `card_semisimple_extendedFissionTreeClass_slope_zero`)**: for $n \ge 1$, the slope-$0$ counts
   equal $\Phi(3, n) = \psi(2, n) + \psi(1, n) + \psi(0, n)$ and
   $\phi(2, n) + \phi(1, n) + \phi(0, n) = p(n)$.
4. **Lemma 12(a) (`card_tameFissionTreeClass_rank`)**: isomorphism classes of rank-$n$ tame
   fission trees are counted by $\Phi(3, n)$.
5. **Figure 11 witness (`extendedFissionTreeFig11`)**: explicit slope-$1$, rank-$11$ extended
   fission tree with leaf tame Jordan block partitions $(2, 3)$ and $(1, 5)$.
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

private theorem extendedClass_of_out (c : ExtendedFissionTreeClass) :
    ExtendedFissionTreeClass.of
      (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c).toExtendedFissionTree = c := by
  let C := Quotient.out (s := canonicalExtendedFissionTreeSetoid) c
  exact (Quotient.sound (s := canonicalExtendedFissionTreeSetoid)
    ⟨C.toExtendedFissionTree.isoToCanonical⟩).trans
    (Quotient.out_eq (s := canonicalExtendedFissionTreeSetoid) c)

private theorem weightedClass_of_out (c : WeightedFissionTreeClass) :
    WeightedFissionTreeClass.of
      (Quotient.out (s := canonicalWeightedFissionTreeSetoid) c).toWeightedFissionTree = c := by
  let C := Quotient.out (s := canonicalWeightedFissionTreeSetoid) c
  exact (Quotient.sound (s := canonicalWeightedFissionTreeSetoid)
    ⟨C.toWeightedFissionTree.isoToCanonical⟩).trans
    (Quotient.out_eq (s := canonicalWeightedFissionTreeSetoid) c)

private theorem fissionClass_of_out (c : FissionTreeClass) :
    FissionTreeClass.of
      (Quotient.out (s := canonicalFissionTreeSetoid) c).toFissionTree = c := by
  let C := Quotient.out (s := canonicalFissionTreeSetoid) c
  exact (Quotient.sound (s := canonicalFissionTreeSetoid)
    ⟨C.toFissionTree.isoToCanonical⟩).trans
    (Quotient.out_eq (s := canonicalFissionTreeSetoid) c)

private theorem tameClass_of_out (c : TameFissionTreeClass) :
    TameFissionTreeClass.of
      (Quotient.out (s := canonicalTameFissionTreeSetoid) c).toTameFissionTree = c := by
  let C : TameFissionTree.CanonicalTameFissionTree :=
    Quotient.out (s := canonicalTameFissionTreeSetoid) c
  have h1 : Quotient.mk canonicalTameFissionTreeSetoid C.toTameFissionTree.toCanonical =
      Quotient.mk canonicalTameFissionTreeSetoid C :=
    Quotient.sound (s := canonicalTameFissionTreeSetoid) ⟨C.toTameFissionTree.isoToCanonical.symm⟩
  exact h1.trans (Quotient.out_eq (s := canonicalTameFissionTreeSetoid) c)

private theorem slope_shiftClass_of_pos {c : ExtendedFissionTreeClass} {k : ℕ} (hk : 1 ≤ k)
    (hc : c.slope = k) :
    (extendedFissionTreeClassEquivWeightedFissionTreeClass c.rank ⟨c, rfl⟩).1.slope = k + 2 := by
  let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c).toExtendedFissionTree
  have hE : ExtendedFissionTreeClass.of E = c := extendedClass_of_out c
  have hs : E.slope = k := by rw [← ExtendedFissionTreeClass.slope_of, hE]; exact hc
  change (WeightedFissionTreeClass.of (shiftHeightByTwo E)).slope = k + 2
  rw [WeightedFissionTreeClass.slope_of, slope_shiftHeightByTwo_of_pos (by omega), hs]

private theorem slope_unShiftClass_of_pos {w : WeightedFissionTreeClass} {k : ℕ} (hk : 1 ≤ k)
    (hw : w.slope = k + 2) :
    ((extendedFissionTreeClassEquivWeightedFissionTreeClass w.rank).symm ⟨w, rfl⟩).1.slope = k := by
  let W := (Quotient.out (s := canonicalWeightedFissionTreeSetoid) w).toWeightedFissionTree
  have hW : WeightedFissionTreeClass.of W = w := weightedClass_of_out w
  have hs : W.slope = k + 2 := by rw [← WeightedFissionTreeClass.slope_of, hW]; exact hw
  change (ExtendedFissionTreeClass.of (unShiftHeightByTwo W)).slope = k
  rw [ExtendedFissionTreeClass.slope_of]
  by_contra hne
  rcases Nat.eq_zero_or_pos (unShiftHeightByTwo W).slope with hz | hpos
  · have hle := slope_shiftHeightByTwo_le_two_of_zero hz
    have hseq := (isoShiftUnShift W).toIso.slope_eq
    omega
  · have hsp := slope_shiftHeightByTwo_of_pos hpos
    have hseq := (isoShiftUnShift W).toIso.slope_eq
    omega

private theorem slope_shiftClass_le_two_of_zero {c : ExtendedFissionTreeClass} (hc : c.slope = 0) :
    (extendedFissionTreeClassEquivWeightedFissionTreeClass c.rank ⟨c, rfl⟩).1.slope ≤ 2 := by
  let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c).toExtendedFissionTree
  have hE : ExtendedFissionTreeClass.of E = c := extendedClass_of_out c
  have hs : E.slope = 0 := by rw [← ExtendedFissionTreeClass.slope_of, hE]; exact hc
  change (WeightedFissionTreeClass.of (shiftHeightByTwo E)).slope ≤ 2
  rw [WeightedFissionTreeClass.slope_of]
  exact slope_shiftHeightByTwo_le_two_of_zero hs

private theorem slope_unShiftClass_eq_zero {w : WeightedFissionTreeClass} (hw : w.slope ≤ 2) :
    ((extendedFissionTreeClassEquivWeightedFissionTreeClass w.rank).symm ⟨w, rfl⟩).1.slope = 0 := by
  let W := (Quotient.out (s := canonicalWeightedFissionTreeSetoid) w).toWeightedFissionTree
  have hW : WeightedFissionTreeClass.of W = w := weightedClass_of_out w
  have hs : W.slope ≤ 2 := by rw [← WeightedFissionTreeClass.slope_of, hW]; exact hw
  change (ExtendedFissionTreeClass.of (unShiftHeightByTwo W)).slope = 0
  rw [ExtendedFissionTreeClass.slope_of]
  by_contra hne
  have hsp := slope_shiftHeightByTwo_of_pos (Nat.pos_of_ne_zero hne)
  have hseq := (isoShiftUnShift W).toIso.slope_eq
  omega

/-- Equip a multiplicity-$1$ fission tree with unit multiplicities `1`. -/
def unitMultTree (T : FissionTree) : WeightedFissionTree where
  toFissionTree := T
  mult _ := 1

theorem rank_unitMultTree (T : FissionTree) : (unitMultTree T).rank = T.numLeaves := by
  let _ : Fintype ((unitMultTree T).J 1) := Fintype.ofFinite _
  let _ : Fintype (T.J 1) := Fintype.ofFinite _
  rw [T.numLeaves_def, Nat.card_eq_fintype_card, (unitMultTree T).rank_eq_sum]
  change ∑ _ : T.J 1, ((1 : ℕ+) : ℕ) = Fintype.card (T.J 1)
  simp

/-- **Corollary 15(a) (`counting.tex:1678–1680`)**: for $n, k \ge 1$, the number of isomorphism
classes of rank-$n$ untwisted extended fission trees of slope $k$ is $\psi(k + 2, n)$. -/
theorem card_extendedFissionTreeClass_slope_pos {n k : ℕ} (hk : 1 ≤ k) :
    Nat.card {c : ExtendedFissionTreeClass // c.slope = k ∧ c.rank = n} = psi (k + 2) n := by
  rw [psi_def]
  let eqv := extendedFissionTreeClassEquivWeightedFissionTreeClass n
  have e1 : {c : ExtendedFissionTreeClass // c.slope = k ∧ c.rank = n} ≃
      {c : {c : ExtendedFissionTreeClass // c.rank = n} // c.1.slope = k} :=
    { toFun := fun c ↦ ⟨⟨c.1, c.2.2⟩, c.2.1⟩
      invFun := fun c ↦ ⟨c.1.1, c.2, c.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have e2 : {c : {c : ExtendedFissionTreeClass // c.rank = n} // c.1.slope = k} ≃
      {w : {w : WeightedFissionTreeClass // w.rank = n} // w.1.slope = k + 2} :=
    Equiv.subtypeEquiv eqv fun c ↦
      ⟨fun hs ↦ by
        rcases c with ⟨c, rfl⟩
        exact slope_shiftClass_of_pos hk hs,
       fun hs ↦ by
        have hback := eqv.symm_apply_apply c
        have h1 : (eqv.symm (eqv c)).1.slope = k := by
          rcases hwc : eqv c with ⟨w, hw⟩
          subst hw
          have hs' : w.slope = k + 2 := by simpa [hwc] using hs
          exact slope_unShiftClass_of_pos hk hs'
        rw [hback] at h1
        exact h1⟩
  have e3 : {w : {w : WeightedFissionTreeClass // w.rank = n} // w.1.slope = k + 2} ≃
      {w : WeightedFissionTreeClass // w.slope = k + 2 ∧ w.rank = n} :=
    { toFun := fun w ↦ ⟨w.1.1, w.2, w.1.2⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.2⟩, w.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr ((e1.trans e2).trans e3)

private noncomputable def semisimpleExtendedEquivFission (n : ℕ) :
    {c : ExtendedFissionTreeClass // c.rank = n ∧ c.IsSemisimple} ≃
      {t : FissionTreeClass // t.numLeaves = n} where
  toFun c :=
    let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c.1).toExtendedFissionTree
    have hE : ExtendedFissionTreeClass.of E = c.1 := extendedClass_of_out c.1
    have hr : E.rank = n := by rw [← ExtendedFissionTreeClass.rank_of, hE]; exact c.2.1
    have hss : E.IsSemisimple := by
      rw [← ExtendedFissionTreeClass.isSemisimple_of, hE]; exact c.2.2
    let _ : Fintype ((shiftHeightByTwo E).J 1) := Fintype.ofFinite _
    have hsum : (shiftHeightByTwo E).rank = (shiftHeightByTwo E).numLeaves := by
      rw [(shiftHeightByTwo E).rank_eq_sum, FissionTree.numLeaves_def, Nat.card_eq_fintype_card]
      calc ∑ p : (shiftHeightByTwo E).J 1, ((shiftHeightByTwo E).mult p : ℕ)
          = ∑ _ : (shiftHeightByTwo E).J 1, 1 :=
              Finset.sum_congr rfl fun p _ ↦ congrArg PNat.val (hss p.1 p.2)
        _ = Fintype.card ((shiftHeightByTwo E).J 1) := by simp
    have hrk := rank_shiftHeightByTwo E
    ⟨FissionTreeClass.of (shiftHeightByTwo E).toFissionTree, by
      rw [FissionTreeClass.numLeaves_of]; omega⟩
  invFun t :=
    let T := (Quotient.out (s := canonicalFissionTreeSetoid) t.1).toFissionTree
    have hT : FissionTreeClass.of T = t.1 := fissionClass_of_out t.1
    have hn : T.numLeaves = n := by rw [← FissionTreeClass.numLeaves_of, hT]; exact t.2
    have hrs := rank_shiftHeightByTwo (unShiftHeightByTwo (unitMultTree T))
    have hsh := (isoShiftUnShift (unitMultTree T)).rank_eq
    have hru := rank_unitMultTree T
    ⟨ExtendedFissionTreeClass.of (unShiftHeightByTwo (unitMultTree T)), by
      rw [ExtendedFissionTreeClass.rank_of, ExtendedFissionTreeClass.isSemisimple_of]
      exact ⟨by omega, fun _ _ ↦ rfl⟩⟩
  left_inv c := by
    apply Subtype.ext
    let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c.1).toExtendedFissionTree
    have hE : ExtendedFissionTreeClass.of E = c.1 := extendedClass_of_out c.1
    have hss : E.IsSemisimple := by
      rw [← ExtendedFissionTreeClass.isSemisimple_of, hE]; exact c.2.2
    let W := shiftHeightByTwo E
    have hmult : (fun (p : (shiftHeightByTwo E).J 1) ↦ (1 : ℕ+)) =
        (shiftHeightByTwo E).mult :=
      funext fun (p : (shiftHeightByTwo E).J 1) ↦ (hss p.1 p.2).symm
    have hWunit : unitMultTree W.toFissionTree = W := by
      change WeightedFissionTree.mk W.toFissionTree (fun _ ↦ 1) =
        WeightedFissionTree.mk W.toFissionTree W.mult
      exact congrArg (WeightedFissionTree.mk W.toFissionTree) hmult
    let T' := (Quotient.out (s := canonicalFissionTreeSetoid)
      (FissionTreeClass.of W.toFissionTree)).toFissionTree
    have hT0 : FissionTreeClass.of T' = FissionTreeClass.of W.toFissionTree :=
      fissionClass_of_out _
    obtain ⟨eT⟩ := (FissionTreeClass.of_eq_iff (T₁ := T') (T₂ := W.toFissionTree)).mp hT0
    let isoF2 (i : T'.J 3) :
        {p : T'.J 1 // T'.π 2 (T'.π 1 p) = i} ≃
          {q : W.toFissionTree.J 1 //
            W.toFissionTree.π 2 (W.toFissionTree.π 1 q) = eT.levelEquiv 3 i} :=
      { toFun := fun p ↦ ⟨eT.levelEquiv 1 p.1, by
          have hc1 : eT.levelEquiv 2 (T'.π 1 p.1) =
              W.toFissionTree.π 1 (eT.levelEquiv 1 p.1) := eT.comm 1 p.1
          have hc2 : eT.levelEquiv 3 (T'.π 2 (T'.π 1 p.1)) =
              W.toFissionTree.π 2 (eT.levelEquiv 2 (T'.π 1 p.1)) := eT.comm 2 (T'.π 1 p.1)
          rw [← hc1, ← hc2]
          exact congrArg (eT.levelEquiv 3) p.2⟩
        invFun := fun q ↦ ⟨(eT.levelEquiv 1).symm q.1, by
          apply (eT.levelEquiv 3).injective
          have hc1 : eT.levelEquiv 2 (T'.π 1 ((eT.levelEquiv 1).symm q.1)) =
              W.toFissionTree.π 1 (eT.levelEquiv 1 ((eT.levelEquiv 1).symm q.1)) :=
            eT.comm 1 ((eT.levelEquiv 1).symm q.1)
          have hc2 : eT.levelEquiv 3 (T'.π 2 (T'.π 1 ((eT.levelEquiv 1).symm q.1))) =
              W.toFissionTree.π 2
                (eT.levelEquiv 2 (T'.π 1 ((eT.levelEquiv 1).symm q.1))) :=
            eT.comm 2 (T'.π 1 ((eT.levelEquiv 1).symm q.1))
          rw [Equiv.apply_symm_apply] at hc1
          rw [hc1] at hc2
          exact hc2.trans q.2⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.symm_apply_apply _ _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply _ _) }
    have hIso' : ExtendedFissionTree.Iso
        (unShiftHeightByTwo (unitMultTree T'))
        (unShiftHeightByTwo (unitMultTree W.toFissionTree)) :=
      { toWeightedIso :=
          { levelEquiv := fun h ↦ eT.levelEquiv (h + 2)
            comm := fun h x ↦ eT.comm (h + 2) x
            mult_comm := fun (i : T'.J 3) ↦ by
              apply Subtype.ext
              change ((unShiftHeightByTwo (unitMultTree W.toFissionTree)).mult
                (eT.levelEquiv 3 i) : ℕ) =
                ((unShiftHeightByTwo (unitMultTree T')).mult i : ℕ)
              let _ : Fintype ((unShiftHeightByTwo (unitMultTree T')).tame i).JNeg1 :=
                Fintype.ofFinite _
              let _ : Fintype ((unShiftHeightByTwo (unitMultTree W.toFissionTree)).tame
                (eT.levelEquiv 3 i)).JNeg1 := Fintype.ofFinite _
              rw [← (unShiftHeightByTwo (unitMultTree T')).rank_tame i,
                ← (unShiftHeightByTwo (unitMultTree W.toFissionTree)).rank_tame
                  (eT.levelEquiv 3 i),
                TameFissionTree.rank_eq_sum, TameFissionTree.rank_eq_sum]
              exact (@Fintype.sum_equiv
                ((unShiftHeightByTwo (unitMultTree T')).tame i).JNeg1
                ((unShiftHeightByTwo (unitMultTree W.toFissionTree)).tame
                  (eT.levelEquiv 3 i)).JNeg1
                ℕ (Fintype.ofFinite _) (Fintype.ofFinite _) _
                (isoF2 i) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ rfl)).symm }
        tameIso := fun (i : T'.J 3) ↦
          { equiv₀ :=
              { toFun := fun (y : {y : T'.J 2 // T'.π 2 y = i}) ↦
                  (⟨eT.levelEquiv 2 y.1, by
                    have hc2 : eT.levelEquiv 3 (T'.π 2 y.1) =
                        W.toFissionTree.π 2 (eT.levelEquiv 2 y.1) := eT.comm 2 y.1
                    rw [← hc2]
                    exact congrArg (eT.levelEquiv 3) y.2⟩ :
                    {z : W.toFissionTree.J 2 // W.toFissionTree.π 2 z = eT.levelEquiv 3 i})
                invFun := fun (z : {z : W.toFissionTree.J 2 //
                    W.toFissionTree.π 2 z = eT.levelEquiv 3 i}) ↦
                  (⟨(eT.levelEquiv 2).symm z.1, by
                    have h23 : (2 : ℕ+) + 1 = 3 := Subtype.ext rfl
                    have hc0 : eT.levelEquiv ((2 : ℕ+) + 1)
                        (T'.π 2 ((eT.levelEquiv 2).symm z.1)) =
                        W.toFissionTree.π 2 z.1 := by
                      simpa using eT.comm 2 ((eT.levelEquiv 2).symm z.1)
                    have hc1 : eT.levelEquiv ((2 : ℕ+) + 1)
                        (T'.π 2 ((eT.levelEquiv 2).symm z.1)) = eT.levelEquiv 3 i :=
                      hc0.trans z.2
                    have hinj : ∀ (a b : ℕ+) (hab : a = b) (u : T'.J a) (v : T'.J b),
                        HEq (eT.levelEquiv a u) (eT.levelEquiv b v) → HEq u v := by
                      intro a b hab u v h
                      subst hab
                      exact heq_of_eq ((eT.levelEquiv a).injective (eq_of_heq h))
                    exact eq_of_heq (hinj ((2 : ℕ+) + 1) 3 h23 _ _ (heq_of_eq hc1))⟩ :
                    {y : T'.J 2 // T'.π 2 y = i})
                left_inv := fun y ↦ Subtype.ext ((eT.levelEquiv 2).symm_apply_apply y.1)
                right_inv := fun z ↦ Subtype.ext ((eT.levelEquiv 2).apply_symm_apply z.1) }
            equivNeg1 := isoF2 i
            comm := by
              ext ⟨p, _⟩
              apply Subtype.ext
              exact eT.comm 1 p
            μ_comm := fun _ ↦ rfl } }
    have h1 : ExtendedFissionTreeClass.of (unShiftHeightByTwo (unitMultTree T')) =
        ExtendedFissionTreeClass.of (unShiftHeightByTwo (unitMultTree W.toFissionTree)) :=
      (ExtendedFissionTreeClass.of_eq_iff
        (E₁ := unShiftHeightByTwo (unitMultTree T'))
        (E₂ := unShiftHeightByTwo (unitMultTree W.toFissionTree))).mpr ⟨hIso'⟩
    have h2 : ExtendedFissionTreeClass.of (unShiftHeightByTwo W) = ExtendedFissionTreeClass.of E :=
      (ExtendedFissionTreeClass.of_eq_iff
        (E₁ := unShiftHeightByTwo W) (E₂ := E)).mpr ⟨isoUnShiftShift E⟩
    change ExtendedFissionTreeClass.of (unShiftHeightByTwo (unitMultTree T')) = c.1
    rw [h1, hWunit, h2, hE]
  right_inv t := by
    apply Subtype.ext
    let T := (Quotient.out (s := canonicalFissionTreeSetoid) t.1).toFissionTree
    have hT : FissionTreeClass.of T = t.1 := fissionClass_of_out t.1
    let W := unitMultTree T
    let E := unShiftHeightByTwo W
    let E' := (Quotient.out (s := canonicalExtendedFissionTreeSetoid)
      (ExtendedFissionTreeClass.of E)).toExtendedFissionTree
    have hE : ExtendedFissionTreeClass.of E' = ExtendedFissionTreeClass.of E :=
      extendedClass_of_out _
    obtain ⟨eE⟩ := (ExtendedFissionTreeClass.of_eq_iff (E₁ := E') (E₂ := E)).mp hE
    have h1 : FissionTreeClass.of (shiftHeightByTwo E').toFissionTree =
        FissionTreeClass.of (shiftHeightByTwo E).toFissionTree :=
      (FissionTreeClass.of_eq_iff
        (T₁ := (shiftHeightByTwo E').toFissionTree)
        (T₂ := (shiftHeightByTwo E).toFissionTree)).mpr
        ⟨{ levelEquiv := fun h ↦ match h with
            | ⟨1, _⟩ => Equiv.sigmaCongr (eE.toWeightedIso.levelEquiv 1) fun i ↦
                (eE.tameIso i).equivNeg1
            | ⟨2, _⟩ => Equiv.sigmaCongr (eE.toWeightedIso.levelEquiv 1) fun i ↦
                (eE.tameIso i).equiv₀
            | ⟨h' + 3, _⟩ => eE.toWeightedIso.levelEquiv ⟨h' + 1, Nat.succ_pos h'⟩
           comm := fun h x ↦ by
            rcases h with ⟨_ | _ | _ | h', hp⟩
            · omega
            · rcases x with ⟨i, j⟩
              exact Sigma.ext rfl (heq_of_eq (congrFun (eE.tameIso i).comm j))
            · rcases x with ⟨i, y⟩; rfl
            · exact eE.toWeightedIso.comm ⟨h' + 1, Nat.succ_pos h'⟩ x }⟩
    have h2 : FissionTreeClass.of (shiftHeightByTwo E).toFissionTree = FissionTreeClass.of T :=
      (FissionTreeClass.of_eq_iff
        (T₁ := (shiftHeightByTwo E).toFissionTree) (T₂ := T)).mpr ⟨(isoShiftUnShift W).toIso⟩
    exact h1.trans (h2.trans hT)

/-- **Corollary 15(b) (`counting.tex:1682–1683`)**: for $n, k \ge 1$, the number of isomorphism
classes of rank-$n$ untwisted semisimple extended fission trees of slope $k$ is $\phi(k + 2, n)$. -/
theorem card_semisimple_extendedFissionTreeClass_slope_pos {n k : ℕ} (hk : 1 ≤ k) :
    Nat.card {c : ExtendedFissionTreeClass // c.slope = k ∧ c.rank = n ∧ c.IsSemisimple} =
      phi (k + 2) n := by
  rw [phi_def]
  let eqv := semisimpleExtendedEquivFission n
  have e1 : {c : ExtendedFissionTreeClass // c.slope = k ∧ c.rank = n ∧ c.IsSemisimple} ≃
      {c : {c : ExtendedFissionTreeClass // c.rank = n ∧ c.IsSemisimple} // c.1.slope = k} :=
    { toFun := fun c ↦ ⟨⟨c.1, c.2.2⟩, c.2.1⟩
      invFun := fun c ↦ ⟨c.1.1, c.2, c.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have e2 : {c : {c : ExtendedFissionTreeClass // c.rank = n ∧ c.IsSemisimple} // c.1.slope = k} ≃
      {t : {t : FissionTreeClass // t.numLeaves = n} // t.1.slope = k + 2} :=
    Equiv.subtypeEquiv eqv fun c ↦
      ⟨fun hs ↦ by
        let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c.1).toExtendedFissionTree
        have hE : ExtendedFissionTreeClass.of E = c.1 := extendedClass_of_out c.1
        have hEs : E.slope = k := by rw [← ExtendedFissionTreeClass.slope_of, hE]; exact hs
        change (FissionTreeClass.of (shiftHeightByTwo E).toFissionTree).slope = k + 2
        rw [FissionTreeClass.slope_of, slope_shiftHeightByTwo_of_pos (by omega), hEs],
       fun hs ↦ by
        let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c.1).toExtendedFissionTree
        have hE : ExtendedFissionTreeClass.of E = c.1 := extendedClass_of_out c.1
        have hEs : (shiftHeightByTwo E).slope = k + 2 := by
          change (FissionTreeClass.of (shiftHeightByTwo E).toFissionTree).slope = k + 2 at hs
          rwa [FissionTreeClass.slope_of] at hs
        rw [← hE, ExtendedFissionTreeClass.slope_of]
        by_contra hne
        rcases Nat.eq_zero_or_pos E.slope with hz | hpos
        · have hle := slope_shiftHeightByTwo_le_two_of_zero hz; omega
        · have hsp := slope_shiftHeightByTwo_of_pos hpos; omega⟩
  have e3 : {t : {t : FissionTreeClass // t.numLeaves = n} // t.1.slope = k + 2} ≃
      {t : FissionTreeClass // t.slope = k + 2 ∧ t.numLeaves = n} :=
    { toFun := fun t ↦ ⟨t.1.1, t.2, t.1.2⟩
      invFun := fun t ↦ ⟨⟨t.1, t.2.2⟩, t.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr ((e1.trans e2).trans e3)

private theorem finite_weightedSlopeEq (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Finite {c : WeightedFissionTreeClass // c.slope = k ∧ c.rank = n} := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have hc := psi_zero_of_pos hn
    rw [psi_def] at hc
    let _ : Subsingleton {c : WeightedFissionTreeClass // c.slope = 0 ∧ c.rank = n} :=
      (Nat.card_eq_one_iff_unique.mp hc).1
    exact Finite.of_subsingleton
  · have ek := fissionTreeSlopeSuccEquivWeightedFissionTree hpos n
    let _ : Finite {c : FissionTreeClass // c.slope = k + 1 ∧ c.numLeaves = n} :=
      Finite.of_injective
        (f := fun c : {c : FissionTreeClass // c.slope = k + 1 ∧ c.numLeaves = n} ↦
          (⟨c.1, by omega, c.2.2⟩ : FissionTreeSlopeLeGraded (k + 1) ⟨n, hn⟩))
        (fun _ _ h ↦
          Subtype.ext (congrArg (fun x : FissionTreeSlopeLeGraded (k + 1) ⟨n, hn⟩ ↦ x.1) h))
    exact Finite.of_equiv _ ek

/-- **Corollary 15(c) (`counting.tex:1685–1687`, general part)**: for every $n \ge 1$, the number
of isomorphism classes of rank-$n$ untwisted extended fission trees of slope $0$ equals
$\Phi(3, n) = \psi(2, n) + \psi(1, n) + \psi(0, n)$. -/
theorem card_extendedFissionTreeClass_slope_zero {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {c : ExtendedFissionTreeClass // c.slope = 0 ∧ c.rank = n} = Phi 3 n ∧
      Phi 3 n = psi 2 n + psi 1 n + psi 0 n := by
  have hsum : Phi 3 n = psi 2 n + psi 1 n + psi 0 n := by
    rw [Phi_succ, Phi_succ, Phi_succ, Phi_zero,
      psi_eq_phi_succ (by omega : 1 ≤ 2), psi_eq_phi_succ (by omega : 1 ≤ 1),
      psi_zero_of_pos hn]
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · rw [phi_zero_one, phi_of_ne_one_zero (by omega), phi_of_ne_one_zero (by omega),
        phi_of_ne_one_zero (by omega)]
    · rw [phi_zero_of_one_lt hgt, phi_one_of_one_lt hgt]; omega
  refine ⟨?_, hsum⟩
  rw [hsum, psi_def, psi_def, psi_def]
  let eqv := extendedFissionTreeClassEquivWeightedFissionTreeClass n
  have e1 : {c : ExtendedFissionTreeClass // c.slope = 0 ∧ c.rank = n} ≃
      {c : {c : ExtendedFissionTreeClass // c.rank = n} // c.1.slope = 0} :=
    { toFun := fun c ↦ ⟨⟨c.1, c.2.2⟩, c.2.1⟩
      invFun := fun c ↦ ⟨c.1.1, c.2, c.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have e2 : {c : {c : ExtendedFissionTreeClass // c.rank = n} // c.1.slope = 0} ≃
      {w : {w : WeightedFissionTreeClass // w.rank = n} // w.1.slope ≤ 2} :=
    Equiv.subtypeEquiv eqv fun c ↦
      ⟨fun hs ↦ by
        rcases c with ⟨c, rfl⟩
        exact slope_shiftClass_le_two_of_zero hs,
       fun hs ↦ by
        have hback := eqv.symm_apply_apply c
        have h1 : (eqv.symm (eqv c)).1.slope = 0 := by
          rcases hwc : eqv c with ⟨w, hw⟩
          subst hw
          have hs' : w.slope ≤ 2 := by simpa [hwc] using hs
          exact slope_unShiftClass_eq_zero hs'
        rw [hback] at h1
        exact h1⟩
  have e3 : {w : {w : WeightedFissionTreeClass // w.rank = n} // w.1.slope ≤ 2} ≃
      ({w : WeightedFissionTreeClass // w.slope = 2 ∧ w.rank = n} ⊕
        {w : WeightedFissionTreeClass // w.slope = 1 ∧ w.rank = n}) ⊕
      {w : WeightedFissionTreeClass // w.slope = 0 ∧ w.rank = n} :=
    { toFun := fun w ↦
        if h2 : w.1.1.slope = 2 then Sum.inl (Sum.inl ⟨w.1.1, h2, w.1.2⟩)
        else if h1 : w.1.1.slope = 1 then Sum.inl (Sum.inr ⟨w.1.1, h1, w.1.2⟩)
        else Sum.inr ⟨w.1.1, by have := w.2; omega, w.1.2⟩
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl x) => ⟨⟨x.1, x.2.2⟩, le_of_eq x.2.1⟩
        | Sum.inl (Sum.inr x) => ⟨⟨x.1, x.2.2⟩, by have hs := x.2.1; dsimp only; omega⟩
        | Sum.inr x => ⟨⟨x.1, x.2.2⟩, by have hs := x.2.1; dsimp only; omega⟩
      left_inv := fun w ↦ by
        apply Subtype.ext; apply Subtype.ext
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with (⟨x, hs, hr⟩ | ⟨x, hs, hr⟩) | ⟨x, hs, hr⟩ <;> simp [hs] }
  let _ := finite_weightedSlopeEq 2 hn
  let _ := finite_weightedSlopeEq 1 hn
  let _ := finite_weightedSlopeEq 0 hn
  rw [Nat.card_congr ((e1.trans e2).trans e3), Nat.card_sum, Nat.card_sum]

/-- **Corollary 15(c) (`counting.tex:1686–1687`, semisimple part)**: for every $n \ge 1$, the
number of isomorphism classes of rank-$n$ untwisted semisimple extended fission trees of slope $0$
equals $\phi(2, n) + \phi(1, n) + \phi(0, n) = p(n)$. -/
theorem card_semisimple_extendedFissionTreeClass_slope_zero {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {c : ExtendedFissionTreeClass // c.slope = 0 ∧ c.rank = n ∧ c.IsSemisimple} =
      phi 2 n + phi 1 n + phi 0 n ∧
      phi 2 n + phi 1 n + phi 0 n = Fintype.card (Nat.Partition n) := by
  have hsum : phi 2 n + phi 1 n + phi 0 n = Fintype.card (Nat.Partition n) := by
    rw [← Phi_two_eq_partition hn, Phi_succ, Phi_succ, Phi_zero]
    ring
  refine ⟨?_, hsum⟩
  have hphi2 : phi 2 n + phi 1 n + phi 0 n = Phi 2 n := by
    rw [Phi_succ, Phi_succ, Phi_zero]
    ring
  rw [hphi2, Phi_def]
  let eqv := semisimpleExtendedEquivFission n
  have e1 : {c : ExtendedFissionTreeClass // c.slope = 0 ∧ c.rank = n ∧ c.IsSemisimple} ≃
      {c : {c : ExtendedFissionTreeClass // c.rank = n ∧ c.IsSemisimple} // c.1.slope = 0} :=
    { toFun := fun c ↦ ⟨⟨c.1, c.2.2⟩, c.2.1⟩
      invFun := fun c ↦ ⟨c.1.1, c.2, c.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have e2 : {c : {c : ExtendedFissionTreeClass // c.rank = n ∧ c.IsSemisimple} // c.1.slope = 0} ≃
      {t : {t : FissionTreeClass // t.numLeaves = n} // t.1.slope ≤ 2} :=
    Equiv.subtypeEquiv eqv fun c ↦
      ⟨fun hs ↦ by
        let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c.1).toExtendedFissionTree
        have hE : ExtendedFissionTreeClass.of E = c.1 := extendedClass_of_out c.1
        have hEs : E.slope = 0 := by rw [← ExtendedFissionTreeClass.slope_of, hE]; exact hs
        change (FissionTreeClass.of (shiftHeightByTwo E).toFissionTree).slope ≤ 2
        rw [FissionTreeClass.slope_of]
        exact slope_shiftHeightByTwo_le_two_of_zero hEs,
       fun hs ↦ by
        let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c.1).toExtendedFissionTree
        have hE : ExtendedFissionTreeClass.of E = c.1 := extendedClass_of_out c.1
        have hEs : (shiftHeightByTwo E).slope ≤ 2 := by
          change (FissionTreeClass.of (shiftHeightByTwo E).toFissionTree).slope ≤ 2 at hs
          rwa [FissionTreeClass.slope_of] at hs
        rw [← hE, ExtendedFissionTreeClass.slope_of]
        by_contra hne
        have hsp := slope_shiftHeightByTwo_of_pos (Nat.pos_of_ne_zero hne)
        omega⟩
  have e3 : {t : {t : FissionTreeClass // t.numLeaves = n} // t.1.slope ≤ 2} ≃
      {t : FissionTreeClass // t.slope ≤ 2 ∧ t.numLeaves = n} :=
    { toFun := fun t ↦ ⟨t.1.1, t.2, t.1.2⟩
      invFun := fun t ↦ ⟨⟨t.1, t.2.2⟩, t.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr ((e1.trans e2).trans e3)

/-- Multiset of nonzero integer partitions attached to the residual eigenspaces of a tame fission
tree (`counting.tex:1626–1636`). -/
noncomputable def TameFissionTree.partitionMultiset (τ : TameFissionTree) :
    Multiset (Σ m : ℕ+, (m : ℕ).Partition) :=
  let _ := Fintype.ofFinite τ.J₀
  (Finset.univ : Finset τ.J₀).val.map τ.fiberPartition

/-- Explicit formula for `TameFissionTree.partitionMultiset` given a `Fintype` instance on `J₀`. -/
theorem TameFissionTree.partitionMultiset_eq (τ : TameFissionTree) [Fintype τ.J₀] :
    τ.partitionMultiset = (Finset.univ : Finset τ.J₀).val.map τ.fiberPartition := by
  unfold TameFissionTree.partitionMultiset
  convert rfl

/-- Isomorphism invariance of `TameFissionTree.partitionMultiset`. -/
theorem partitionMultiset_eq_of_iso {τ₁ τ₂ : TameFissionTree}
    (e : TameFissionTree.Iso τ₁ τ₂) :
    τ₁.partitionMultiset = τ₂.partitionMultiset := by
  let _ := Fintype.ofFinite τ₁.J₀
  let _ := Fintype.ofFinite τ₂.J₀
  rw [τ₁.partitionMultiset_eq, τ₂.partitionMultiset_eq]
  have hu : (Finset.univ : Finset τ₂.J₀) = (Finset.univ : Finset τ₁.J₀).map e.equiv₀.toEmbedding :=
    (Finset.map_univ_equiv e.equiv₀).symm
  rw [hu, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ (e.fiberPartition_eq i).symm

/-- Tame fission tree built from an ordered list of nonzero integer partitions. -/
noncomputable def ofPartitionList (L : List (Σ m : ℕ+, (m : ℕ).Partition)) :
    TameFissionTree :=
  TameFissionTree.ofIndexedPartitions (Fin L.length) fun i ↦ L[i]

/-- Isomorphism between `ofPartitionList`s induced by an index bijection preserving elements. -/
noncomputable def isoOfPartitionListEquiv
    {L₁ L₂ : List (Σ m : ℕ+, (m : ℕ).Partition)}
    (e : Fin L₁.length ≃ Fin L₂.length) (he : ∀ i : Fin L₁.length, L₁[i] = L₂[e i]) :
    TameFissionTree.Iso (ofPartitionList L₁) (ofPartitionList L₂) where
  equiv₀ := e
  equivNeg1 := Equiv.sigmaCongr e fun i ↦
    finCongr (congrArg (fun p : Σ m : ℕ+, (m : ℕ).Partition ↦ p.2.parts.card) (he i))
  comm := by ext ⟨i, _⟩; rfl
  μ_comm := fun ⟨i, k⟩ ↦ Subtype.ext (by
    have hsort : (L₂[(e i).val]).2.parts.sort (· ≤ ·) = (L₁[i.val]).2.parts.sort (· ≤ ·) :=
      congrArg (fun p : Σ m : ℕ+, (m : ℕ).Partition ↦ p.2.parts.sort (· ≤ ·)) (he i).symm
    change ((L₂[(e i).val]).2.parts.sort (· ≤ ·))[k.val]'(by
      rw [hsort, Multiset.length_sort]; exact k.isLt) =
      ((L₁[i.val]).2.parts.sort (· ≤ ·))[k.val]'(by rw [Multiset.length_sort]; exact k.isLt)
    simp only [hsort])

/-- Explicit list formula for `partitionMultiset` when `τ.J₀` is definitionally `Fin m`. -/
theorem partitionMultiset_eq_of_fin (τ : TameFissionTree) (m : ℕ) (hJ : τ.J₀ = Fin m) :
    τ.partitionMultiset =
      ↑((List.finRange m).map fun i : Fin m ↦ τ.fiberPartition (hJ.symm ▸ i)) := by
  let _ := Fintype.ofFinite τ.J₀
  rw [τ.partitionMultiset_eq]
  let e : Fin m ≃ τ.J₀ := Equiv.cast hJ.symm
  have hu : (Finset.univ : Finset τ.J₀) = (Finset.univ : Finset (Fin m)).map e.toEmbedding :=
    (Finset.map_univ_equiv e).symm
  have hfin : (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := by
    have h1 : (List.finRange m).toFinset = Finset.univ := by ext x; simp
    rw [← h1, List.toFinset_val, (List.nodup_finRange m).dedup]
  rw [hu, Finset.map_val, hfin, Multiset.map_map, Multiset.map_coe]
  rfl

/-- **Lemma 12 (`counting.tex:1626–1636`, explicit double-partition equivalence)**:
isomorphism classes of tame fission trees are in canonical bijection with finite multisets of
nonzero integer partitions. -/
noncomputable def tameFissionTreeClassEquivMultiset :
    TameFissionTreeClass ≃ Multiset (Σ m : ℕ+, (m : ℕ).Partition) where
  toFun c :=
    Quotient.liftOn c (fun C ↦ C.toTameFissionTree.partitionMultiset)
      fun _ _ ⟨e⟩ ↦ partitionMultiset_eq_of_iso e
  invFun M :=
    Quotient.liftOn M (fun L ↦ TameFissionTreeClass.of (ofPartitionList L))
      fun _ _ hp ↦ by
        obtain ⟨e, he⟩ := TameFissionTree.exists_finEquiv_of_perm hp
        exact TameFissionTreeClass.of_eq_iff.mpr ⟨isoOfPartitionListEquiv e he⟩
  left_inv c := by
    obtain ⟨C, rfl⟩ := Quotient.exists_rep c
    have hm : C.toTameFissionTree.partitionMultiset =
        ↑((List.finRange C.size₀).map fun i : Fin C.size₀ ↦
          C.toTameFissionTree.fiberPartition i) :=
      partitionMultiset_eq_of_fin C.toTameFissionTree C.size₀ rfl
    change Quotient.liftOn C.toTameFissionTree.partitionMultiset _ _ =
      Quotient.mk canonicalTameFissionTreeSetoid C
    rw [hm]
    let f : Fin C.size₀ → Σ m : ℕ+, (m : ℕ).Partition :=
      fun i ↦ C.toTameFissionTree.fiberPartition i
    let L := (List.finRange C.size₀).map f
    have hlen : L.length = C.size₀ :=
      (List.length_map _).trans List.length_finRange
    have hi_eq : ∀ i : Fin L.length, L[i] = f (finCongr hlen i) := fun i ↦ by
      change ((List.finRange C.size₀).map f)[i.val] = f (finCongr hlen i)
      rw [List.getElem_map, List.getElem_finRange]
      exact congrArg f (Fin.ext rfl)
    let eL : TameFissionTree.Iso (ofPartitionList L)
        (TameFissionTree.ofIndexedPartitions (Fin C.size₀) C.toTameFissionTree.fiberPartition) :=
      { equiv₀ := finCongr hlen
        equivNeg1 := Equiv.sigmaCongr (finCongr hlen) fun i ↦
          finCongr (congrArg (fun p : Σ m : ℕ+, (m : ℕ).Partition ↦ p.2.parts.card) (hi_eq i))
        comm := by ext ⟨i, _⟩; rfl
        μ_comm := fun ⟨i, k⟩ ↦ Subtype.ext (by
          have hsort : (f (finCongr hlen i)).2.parts.sort (· ≤ ·) =
              (L[i.val]).2.parts.sort (· ≤ ·) :=
            congrArg (fun p : Σ m : ℕ+, (m : ℕ).Partition ↦ p.2.parts.sort (· ≤ ·)) (hi_eq i).symm
          change ((f (finCongr hlen i)).2.parts.sort (· ≤ ·))[k.val]'(by
            rw [hsort, Multiset.length_sort]; exact k.isLt) =
            ((L[i.val]).2.parts.sort (· ≤ ·))[k.val]'(by rw [Multiset.length_sort]; exact k.isLt)
          simp only [hsort]) }
    have hIso : TameFissionTree.Iso (ofPartitionList L) C.toTameFissionTree :=
      eL.trans C.toTameFissionTree.isoOfIndexedPartitions
    exact (TameFissionTreeClass.of_eq_iff.mpr ⟨hIso⟩).trans
      (Quotient.sound (s := canonicalTameFissionTreeSetoid)
        ⟨C.toTameFissionTree.isoToCanonical.symm⟩)
  right_inv M := by
    refine Quotient.inductionOn M fun L ↦ ?_
    rw [Multiset.quot_mk_to_coe]
    change ((ofPartitionList L).toCanonical.toTameFissionTree).partitionMultiset = ↑L
    have heq : ((ofPartitionList L).toCanonical.toTameFissionTree).partitionMultiset =
        (ofPartitionList L).partitionMultiset :=
      partitionMultiset_eq_of_iso (ofPartitionList L).isoToCanonical.symm
    rw [heq, partitionMultiset_eq_of_fin (ofPartitionList L) L.length rfl]
    congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_map, List.getElem_finRange]
    exact TameFissionTree.fiberPartition_ofIndexedPartitions (Fin L.length) (fun k ↦ L[k]) ⟨i, hi2⟩

/-- Under `tameFissionTreeClassEquivMultiset`, the rank of a tame fission tree class equals the sum
of the sizes of its constituent partitions (`counting.tex:1626–1628`). -/
theorem tameFissionTreeClass_rank_eq_multiset_sum (c : TameFissionTreeClass) :
    c.rank = ((tameFissionTreeClassEquivMultiset c).map fun p ↦ (p.1 : ℕ)).sum := by
  let M := tameFissionTreeClassEquivMultiset c
  have hc : c = tameFissionTreeClassEquivMultiset.symm M :=
    (tameFissionTreeClassEquivMultiset.symm_apply_apply c).symm
  rw [hc, Equiv.apply_symm_apply]
  refine Quotient.inductionOn M fun L ↦ ?_
  rw [Multiset.quot_mk_to_coe]
  change (TameFissionTreeClass.of (ofPartitionList L)).rank =
    ((L : Multiset (Σ m : ℕ+, (m : ℕ).Partition)).map fun p ↦ (p.1 : ℕ)).sum
  rw [TameFissionTreeClass.rank_of]
  dsimp only [ofPartitionList]
  rw [TameFissionTree.rank_ofIndexedPartitions (Fin L.length) (fun i ↦ L[i])]
  rw [Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private def trivialExtendedOfTame (n : ℕ) (hn : 1 ≤ n) (τ : TameFissionTree)
    (hr : τ.rank = n) : ExtendedFissionTree where
  J _ := PUnit
  finiteJ _ := inferInstance
  π _ _ := PUnit.unit
  surjective_π _ _ := ⟨PUnit.unit, rfl⟩
  eventually_card_one := ⟨1, fun _ _ ↦ Nat.card_unique⟩
  mult _ := ⟨n, hn⟩
  tame _ := τ
  rank_tame _ := hr

/-- **Lemma 12 (`counting.tex:1634–1636`, double-partition count)**:
isomorphism classes of rank-$n$ tame fission trees are in bijection with slope-$0$ extended
fission trees of rank $n$ (double partitions of $n$), so there are $\Phi(3, n)$ of them. -/
theorem card_tameFissionTreeClass_rank {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {c : TameFissionTreeClass // c.rank = n} = Phi 3 n := by
  rw [← (card_extendedFissionTreeClass_slope_zero hn).1]
  refine Nat.card_congr ?_
  refine
    { toFun := fun c ↦
        let C : TameFissionTree.CanonicalTameFissionTree :=
          Quotient.out (s := canonicalTameFissionTreeSetoid) c.1
        have hτ : TameFissionTreeClass.of C.toTameFissionTree = c.1 := tameClass_of_out c.1
        have hr : C.toTameFissionTree.rank = n := by
          rw [← TameFissionTreeClass.rank_of, hτ]; exact c.2
        ⟨ExtendedFissionTreeClass.of (trivialExtendedOfTame n hn C.toTameFissionTree hr), by
          rw [ExtendedFissionTreeClass.slope_of, ExtendedFissionTreeClass.rank_of]
          dsimp only [trivialExtendedOfTame]
          rw [FissionTree.slope_eq_zero_iff]
          refine ⟨Nat.card_unique, ?_⟩
          rw [WeightedFissionTree.rank_eq_sum]
          simp⟩
      invFun := fun c ↦
        let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c.1).toExtendedFissionTree
        have hE : ExtendedFissionTreeClass.of E = c.1 := extendedClass_of_out c.1
        have hs : E.slope = 0 := by rw [← ExtendedFissionTreeClass.slope_of, hE]; exact c.2.1
        have hr : E.rank = n := by rw [← ExtendedFissionTreeClass.rank_of, hE]; exact c.2.2
        have hcard1 : Nat.card (E.J 1) = 1 := E.slope_eq_zero_iff.mp hs
        let _ : Subsingleton (E.J 1) := E.subsingleton_of_card_eq_one 1 hcard1
        let _ : Fintype (E.J 1) := Fintype.ofFinite _
        let x₀ : E.J 1 := Classical.choice (E.nonempty_J 1)
        ⟨TameFissionTreeClass.of (E.tame x₀), by
          rw [TameFissionTreeClass.rank_of, E.rank_tame]
          rw [WeightedFissionTree.rank_eq_sum,
            Finset.sum_eq_single x₀ (fun x _ hx ↦ absurd (Subsingleton.elim x x₀) hx)
              (fun h ↦ absurd (Finset.mem_univ x₀) h)] at hr
          exact hr⟩
      left_inv := fun c ↦ by
        apply Subtype.ext
        let C : TameFissionTree.CanonicalTameFissionTree :=
          Quotient.out (s := canonicalTameFissionTreeSetoid) c.1
        have hτ : TameFissionTreeClass.of C.toTameFissionTree = c.1 := tameClass_of_out c.1
        have hr : C.toTameFissionTree.rank = n := by
          rw [← TameFissionTreeClass.rank_of, hτ]; exact c.2
        let E := trivialExtendedOfTame n hn C.toTameFissionTree hr
        let E' := (Quotient.out (s := canonicalExtendedFissionTreeSetoid)
          (ExtendedFissionTreeClass.of E)).toExtendedFissionTree
        have hE : ExtendedFissionTreeClass.of E' = ExtendedFissionTreeClass.of E :=
          extendedClass_of_out _
        obtain ⟨eE⟩ := (ExtendedFissionTreeClass.of_eq_iff (E₁ := E') (E₂ := E)).mp hE
        have hne1 : Nonempty (E'.J 1) := E'.nonempty_J 1
        have hcard1' : Nat.card (E'.J 1) = 1 :=
          (Nat.card_congr (eE.toWeightedIso.levelEquiv 1)).trans
            (by dsimp only [E, trivialExtendedOfTame]; exact Nat.card_unique)
        let _ : Subsingleton (E'.J 1) := E'.subsingleton_of_card_eq_one 1 hcard1'
        let x₀ : E'.J 1 := Classical.choice hne1
        exact ((TameFissionTreeClass.of_eq_iff
          (τ₁ := E'.tame x₀) (τ₂ := E.tame PUnit.unit)).mpr ⟨eE.tameIso x₀⟩).trans hτ
      right_inv := fun c ↦ by
        apply Subtype.ext
        let E := (Quotient.out (s := canonicalExtendedFissionTreeSetoid) c.1).toExtendedFissionTree
        have hE : ExtendedFissionTreeClass.of E = c.1 := extendedClass_of_out c.1
        have hs : E.slope = 0 := by rw [← ExtendedFissionTreeClass.slope_of, hE]; exact c.2.1
        have hr : E.rank = n := by rw [← ExtendedFissionTreeClass.rank_of, hE]; exact c.2.2
        have hcard : ∀ h : ℕ+, Nat.card (E.J h) = 1 := fun h ↦ by
          have h1le : (1 : ℕ+) ≤ h := Subtype.mk_le_mk.mpr h.pos
          have hanti := E.card_J_anti h1le
          have hge := E.one_le_card_J h
          have hc1 : Nat.card (E.J 1) = 1 := E.slope_eq_zero_iff.mp hs
          omega
        let _ : Subsingleton (E.J 1) := E.subsingleton_of_card_eq_one 1 (hcard 1)
        let _ : Fintype (E.J 1) := Fintype.ofFinite _
        let x₀ : E.J 1 := Classical.choice (E.nonempty_J 1)
        have hrx : (E.tame x₀).rank = n := by
          rw [E.rank_tame]
          rw [WeightedFissionTree.rank_eq_sum,
            Finset.sum_eq_single x₀ (fun x _ hx ↦ absurd (Subsingleton.elim x x₀) hx)
              (fun h ↦ absurd (Finset.mem_univ x₀) h)] at hr
          exact hr
        let C' : TameFissionTree.CanonicalTameFissionTree :=
          Quotient.out (s := canonicalTameFissionTreeSetoid) (TameFissionTreeClass.of (E.tame x₀))
        have hτ' : TameFissionTreeClass.of C'.toTameFissionTree =
            TameFissionTreeClass.of (E.tame x₀) := tameClass_of_out _
        have hr' : C'.toTameFissionTree.rank = n := by
          rw [← TameFissionTreeClass.rank_of, hτ', TameFissionTreeClass.rank_of]
          exact hrx
        obtain ⟨eτ⟩ := (TameFissionTreeClass.of_eq_iff
          (τ₁ := C'.toTameFissionTree) (τ₂ := E.tame x₀)).mp hτ'
        let E0 := trivialExtendedOfTame n hn C'.toTameFissionTree hr'
        have eE : ExtendedFissionTree.Iso E0 E :=
          { toWeightedIso :=
              { levelEquiv := fun h ↦
                  { toFun := fun _ ↦ Classical.choice (E.nonempty_J h)
                    invFun := fun _ ↦ PUnit.unit
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ by
                      let _ : Subsingleton (E.J h) := E.subsingleton_of_card_eq_one h (hcard h)
                      exact Subsingleton.elim _ _ }
                comm := fun h _ ↦ by
                  let _ : Subsingleton (E.J (h + 1)) :=
                    E.subsingleton_of_card_eq_one (h + 1) (hcard (h + 1))
                  exact Subsingleton.elim _ _
                mult_comm := fun _ ↦ Subtype.ext (by
                  rw [WeightedFissionTree.rank_eq_sum,
                    Finset.sum_eq_single x₀ (fun x _ hx ↦ absurd (Subsingleton.elim x x₀) hx)
                      (fun h ↦ absurd (Finset.mem_univ x₀) h)] at hr
                  have hdef : Classical.choice (E.nonempty_J 1) = x₀ := Subsingleton.elim _ _
                  change (E.mult (Classical.choice (E.nonempty_J 1)) : ℕ) = n
                  rw [hdef]
                  exact hr) }
            tameIso := fun _ ↦ by
              have hdef : Classical.choice (E.nonempty_J 1) = x₀ := Subsingleton.elim _ _
              dsimp only [E0, trivialExtendedOfTame]
              rw [hdef]
              exact eτ }
        exact ((ExtendedFissionTreeClass.of_eq_iff (E₁ := E0) (E₂ := E)).mpr ⟨eE⟩).trans hE }

/-- Left leaf tame fission tree of Figure 11 (Jordan block sizes `(2, 3)`). -/
def fig11Tame0 : TameFissionTree where
  J₀ := Fin 1
  JNeg1 := Fin 2
  finiteJ₀ := Finite.of_fintype _
  finiteJNeg1 := Finite.of_fintype _
  π _ := 0
  surjective_π x := ⟨0, Subsingleton.elim _ x⟩
  μ j := match j with | 0 => ⟨2, by omega⟩ | 1 => ⟨3, by omega⟩

theorem rank_fig11Tame0 : fig11Tame0.rank = 5 := by
  let _ : Fintype fig11Tame0.JNeg1 := Fintype.ofFinite _
  rw [fig11Tame0.rank_eq_sum]
  rw [@Fintype.sum_equiv fig11Tame0.JNeg1 (Fin 2) ℕ
    (Fintype.ofFinite fig11Tame0.JNeg1) (inferInstanceAs (Fintype (Fin 2))) _
    (Equiv.refl (Fin 2))
    (fun j : fig11Tame0.JNeg1 ↦ (fig11Tame0.μ j : ℕ))
    (fun j : Fin 2 ↦ (fig11Tame0.μ j : ℕ))
    (fun _ ↦ rfl)]
  decide

/-- Right leaf tame fission tree of Figure 11 (Jordan block sizes `(1, 5)`). -/
def fig11Tame1 : TameFissionTree where
  J₀ := Fin 2
  JNeg1 := Fin 2
  finiteJ₀ := Finite.of_fintype _
  finiteJNeg1 := Finite.of_fintype _
  π := id
  surjective_π := Function.surjective_id
  μ j := match j with | 0 => ⟨1, by omega⟩ | 1 => ⟨5, by omega⟩

theorem rank_fig11Tame1 : fig11Tame1.rank = 6 := by
  let _ : Fintype fig11Tame1.JNeg1 := Fintype.ofFinite _
  rw [fig11Tame1.rank_eq_sum]
  rw [@Fintype.sum_equiv fig11Tame1.JNeg1 (Fin 2) ℕ
    (Fintype.ofFinite fig11Tame1.JNeg1) (inferInstanceAs (Fintype (Fin 2))) _
    (Equiv.refl (Fin 2))
    (fun j : fig11Tame1.JNeg1 ↦ (fig11Tame1.μ j : ℕ))
    (fun j : Fin 2 ↦ (fig11Tame1.μ j : ℕ))
    (fun _ ↦ rfl)]
  decide

/-- **Figure 11 witness (`counting.tex:1751–1758`, `extendedfissiontree2.png`)**:
extended fission tree $\widehat{\mathcal{T}}$ of slope $1$, rank $11$, and $2$ leaves with
tame Jordan block partitions $(2, 3)$ and $(1, 5)$. -/
def extendedFissionTreeFig11 : ExtendedFissionTree where
  J h := TruncNode (h = 1) (Fin 2)
  finiteJ _ := inferInstance
  π h _ := TruncNode.above (Subtype.coe_ne_coe.mp (by
    change (h : ℕ) + 1 ≠ 1; have := h.pos; omega))
  surjective_π h y := by
    rcases y with ⟨h1, _⟩ | hne
    · exfalso; have h1' : (h : ℕ) + 1 = 1 := Subtype.ext_iff.mp h1; have := h.pos; omega
    · by_cases hh1 : h = 1
      · exact ⟨TruncNode.below hh1 0, rfl⟩
      · exact ⟨TruncNode.above hh1, rfl⟩
  eventually_card_one := ⟨2, fun h hh ↦ by
    have hne : h ≠ 1 := Subtype.coe_ne_coe.mp (by
      change (h : ℕ) ≠ 1; change 2 ≤ (h : ℕ) at hh; omega)
    have huniq : Unique (TruncNode (h = 1) (Fin 2)) :=
      { default := TruncNode.above hne
        uniq := fun x ↦ by rcases x with ⟨h1, _⟩ | _ <;> [exact absurd h1 hne; rfl] }
    exact Nat.card_unique⟩
  mult x := match x with
    | .below _ 0 => ⟨5, by omega⟩
    | .below _ 1 => ⟨6, by omega⟩
    | .above hne => absurd rfl hne
  tame x := match x with
    | .below _ 0 => fig11Tame0
    | .below _ 1 => fig11Tame1
    | .above hne => absurd rfl hne
  rank_tame x := by
    rcases x with ⟨h1, i⟩ | hne
    · fin_cases i
      · exact rank_fig11Tame0
      · exact rank_fig11Tame1
    · exact absurd rfl hne

theorem rank_extendedFissionTreeFig11 : extendedFissionTreeFig11.rank = 11 := by
  let _ : Fintype (extendedFissionTreeFig11.J 1) := Fintype.ofFinite _
  rw [extendedFissionTreeFig11.rank_eq_sum]
  let e : extendedFissionTreeFig11.J 1 ≃ Fin 2 :=
    { toFun := fun (x : TruncNode ((1 : ℕ+) = 1) (Fin 2)) ↦ match x with
        | TruncNode.below _ i => i
        | TruncNode.above hne => absurd rfl hne
      invFun := fun i ↦ TruncNode.below rfl i
      left_inv := fun (x : TruncNode ((1 : ℕ+) = 1) (Fin 2)) ↦ by
        rcases x with ⟨h1, i⟩ | hne
        · rfl
        · exact absurd rfl hne
      right_inv := fun _ ↦ rfl }
  rw [@Fintype.sum_equiv (extendedFissionTreeFig11.J 1) (Fin 2) ℕ
    (Fintype.ofFinite (extendedFissionTreeFig11.J 1)) (inferInstanceAs (Fintype (Fin 2))) _
    e
    (fun x : extendedFissionTreeFig11.J 1 ↦ (extendedFissionTreeFig11.mult x : ℕ))
    (fun i : Fin 2 ↦ (extendedFissionTreeFig11.mult (TruncNode.below rfl i) : ℕ))
    (fun (x : TruncNode ((1 : ℕ+) = 1) (Fin 2)) ↦ by
      rcases x with ⟨h1, i⟩ | hne
      · rfl
      · exact absurd rfl hne)]
  decide

end Papers.arxiv_2410_23358
