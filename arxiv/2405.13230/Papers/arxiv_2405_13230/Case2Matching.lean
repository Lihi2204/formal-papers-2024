module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v1, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.Case2OrbitDataStab

import Mathlib.Tactic.FinCases

/-!
# Case 2 Coplanarity Matching and 35-Tuple Reduction

Proves the coplanarity-matching reduction for Case 2 of Crnković, De Boeck, Pavese, and Švob
(`arXiv:2405.13230`): given a 2-regular subspace graph $\mathcal{E}$ in $\mathrm{PG}(5, 2)$
containing `badex6Lines`, `mappedBadexLines m1 0 phi1Sub`, and `mappedBadexLines m2 t2 phi2Sub`,
coplanarity of the lines of $\mathcal{E}$ through the points of $\Sigma_0 \setminus r_1$ forces
`(m1, m2, t2)` to belong to the exact $35$-element list `case2MatchingTriples`
(corresponding to the $1120 = 35 \times 32$ couples in `main.tex`, line 683).
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section CoplanarTripleBasics

/-- Bitmask representation of the $12$ points of $\Sigma_0 \setminus r_1$ in $\mathrm{PG}(5, 2)$. -/
@[expose] def sigma0MinusR1Bits : List (Fin 64) :=
  [3, 7, 9, 13, 17, 18, 21, 22, 24, 27, 28, 31]

/-- First point bitmasks along the $E_0$-line through each point of `sigma0MinusR1Bits`. -/
@[expose] def badex0Other5Bits : List (Fin 64) :=
  [1, 2, 16, 19, 16, 1, 26, 11, 8, 12, 8, 19]

/-- Given a point bit `pt` on a line list `pairs`, returns another point bit on that line. -/
@[expose] def lineOtherBit6 (pairs : List (Fin 64 × Fin 64)) (pt : Fin 64) : Fin 64 :=
  (pairs.findSome? fun pr ↦
    if pt == pr.1 then some pr.2
    else if pt == pr.2 then some pr.1
    else if pt == bitAdd6 pr.1 pr.2 then some pr.1
    else none).getD 0

/-- Given `(m, t, phi)`, maps the $15$ line pairs of `badex5Pairs` into $\mathrm{PG}(5, 2)$. -/
@[expose] def mappedPairs (m : Fin 96) (t : Fin 16) (phi : BitMat56) :
    List (Fin 64 × Fin 64) :=
  badex5Pairs.map fun pr ↦
    (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr.1)),
     phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr.2)))

/-- `badexQ` bitmasks in `Fin 32`. -/
@[expose] def badexQBits : List (Fin 32) := [1, 2, 4, 8, 16, 19, 12]

/-- Mapped special points `badexQ` under `(m, t, phi)`. -/
@[expose] def mappedQ (m : Fin 96) (t : Fin 16) (phi : BitMat56) : List (Fin 64) :=
  badexQBits.map fun q ↦ phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul q))

/-- Other nonzero point on the line of `m96Bit m` pushed forward by `phi` through `p6`. -/
@[expose] def lineOtherM96 (m : Fin 96) (phi : BitMat56) (p6 : Fin 64) : Fin 64 :=
  (badex5Pairs.findSome? fun pr ↦
    let a := phi.vecMul ((m96Bit m).vecMul pr.1)
    let b := phi.vecMul ((m96Bit m).vecMul pr.2)
    if p6 == a then some b
    else if p6 == b then some a
    else if p6 == bitAdd6 a b then some a
    else none).getD 0

/-- Shift vector in $\mathbb{F}_2^5$ outside `badexSolid1` for the transvection `t16Bit t`. -/
@[expose] def t16Shift5 (t : Fin 16) : Fin 32 :=
  ⟨16 ^^^ ((t16Bit t).vecMul 16).1,
    Nat.xor_lt_two_pow (n := 5) (by decide) ((t16Bit t).vecMul 16).2⟩

/-- Shift vector in $\Sigma_0 \le \mathbb{F}_2^6$ for `phi2Sub (u_5(t))`. -/
@[expose] def t16Shift6 (t : Fin 16) : Fin 64 :=
  phi2BitMat.vecMul (t16Shift5 t)

/-- Image of `badexLines` under `rowEquiv (m96GL m * t16GL t)` followed by linear embedding `φ`. -/
def mappedBadexLines (m : Fin 96) (t : Fin 16)
    (φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)) :
    Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  (Submodule.map φ) '' ((Submodule.map (rowEquiv (m96GL m * t16GL t)).toLinearMap) '' badexLines)

lemma mappedBadexLines_def (m : Fin 96) (t : Fin 16)
    (φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)) :
    mappedBadexLines m t φ =
      (Submodule.map φ) ''
        ((Submodule.map (rowEquiv (m96GL m * t16GL t)).toLinearMap) '' badexLines) := by
  unfold mappedBadexLines; rfl

/-- The exact $35$ coplanar-matching triples `(m1, m2, t2)` modulo `liftT16GL`. -/
@[expose] def case2MatchingTriples : List (Fin 96 × Fin 96 × Fin 16) :=
  [(16, 0, 0), (17, 77, 7), (18, 49, 6), (19, 5, 5), (20, 65, 0), (21, 3, 7), (22, 50, 13),
   (23, 9, 14), (24, 8, 4), (25, 7, 10), (26, 51, 0), (27, 69, 10), (30, 14, 6), (33, 4, 0),
   (35, 67, 6), (37, 11, 14), (38, 76, 14), (40, 63, 0), (42, 53, 15), (43, 58, 11),
   (44, 70, 10), (45, 1, 5), (80, 48, 0), (81, 2, 6), (82, 6, 11), (83, 10, 0), (85, 74, 9),
   (86, 61, 0), (87, 62, 11), (89, 57, 4), (90, 75, 13), (91, 59, 0), (93, 54, 0),
   (94, 55, 13), (95, 72, 0)]

lemma rowEquiv_t16GL_of_notMem_badexSolid1 (t : Fin 16) {w : Fin 5 → ZMod 2}
    (hw : w ∉ badexSolid1) :
    rowEquiv (t16GL t) w = w + vec5Equiv.symm (t16Shift5 t) := by
  have hdec : (List.finRange 16).all (fun s ↦ (List.finRange 32).all (fun k ↦
      dotZeroBit6 32 ⟨k.1, by omega⟩ && dotZeroBit6 27 ⟨k.1, by omega⟩ ||
        (t16Bit s).vecMul k == bitAdd5 k (t16Shift5 s))) = true := by decide
  have hnot : ¬ (dotZeroBit6 32 ⟨(vec5Equiv w).1, by omega⟩ = true ∧
      dotZeroBit6 27 ⟨(vec5Equiv w).1, by omega⟩ = true) := by
    rintro ⟨h32, h27⟩
    apply hw
    rw [dotZeroBit6_eq_true_iff] at h27
    rw [mem_badexSolid1_iff]
    have heq : embed5to6 w = vec6Equiv.symm ⟨(vec5Equiv w).1, by omega⟩ :=
      vec6Equiv.injective (Fin.ext (by rw [vec6Equiv_embed5to6, vec6Equiv.apply_symm_apply]))
    have hv := congrArg (fun x ↦ vec6Equiv.symm 27 ⬝ᵥ x) heq
    rw [← hv, symm_bit6_eq (by decide : vec6Equiv ![(1 : ZMod 2), 1, 0, 1, 1, 0] = 27)] at h27
    simpa [dotProduct, Fin.sum_univ_six, embed5to6_apply, add_assoc] using h27
  have hd := List.all_eq_true.mp (List.all_eq_true.mp hdec t (List.mem_finRange _))
    (vec5Equiv w) (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
  have hvec : (t16Bit t).vecMul (vec5Equiv w) = bitAdd5 (vec5Equiv w) (t16Shift5 t) :=
    hd.resolve_left hnot
  apply vec5Equiv.injective
  rw [vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t), vec5Equiv_add,
    vec5Equiv.apply_symm_apply, hvec]

private lemma phi_vecMul_pair_mem_mappedBadexLines {m : Fin 96} {t : Fin 16}
    {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)} {phi : BitMat56}
    (hφ : ∀ v, vec6Equiv (φ v) = phi.vecMul (vec5Equiv v))
    {pr : Fin 32 × Fin 32} (hpr : pr ∈ badex5Pairs) :
    line6OfBits (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr.1)))
        (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul pr.2))) ∈
      mappedBadexLines m t φ := by
  have he5 : line5OfBits pr.1 pr.2 ∈ badexLines := by
    rw [badexLines_eq_badex5Pairs]
    exact ⟨pr, hpr, rfl⟩
  have hmap : (k : Fin 32) →
      φ (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm k)) =
        vec6Equiv.symm (phi.vecMul ((t16Bit t).vecMul ((m96Bit m).vecMul k))) := fun k ↦ by
    apply vec6Equiv.injective
    rw [hφ, rowEquiv_mul, vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_t16GL t),
      vec5Equiv_rowEquiv_bit _ _ (matrix5ToBit_m96GL m), vec5Equiv.apply_symm_apply,
      vec6Equiv.apply_symm_apply]
  refine ⟨(line5OfBits pr.1 pr.2).map (rowEquiv (m96GL m * t16GL t)).toLinearMap,
    ⟨_, he5, rfl⟩, ?_⟩
  rw [← Submodule.map_comp, line5OfBits_def, line6OfBits_def, Submodule.map_span,
    Set.image_insert_eq, Set.image_singleton]
  change Submodule.span (ZMod 2)
      {φ (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm pr.1)),
       φ (rowEquiv (m96GL m * t16GL t) (vec5Equiv.symm pr.2))} = _
  rw [hmap pr.1, hmap pr.2]

private lemma findSome_lineOtherM96_spec (l : List (Fin 32 × Fin 32))
    (m : Fin 96) (phi : BitMat56) (p6 : Fin 64)
    (hl : ∀ pr ∈ l,
      let a := phi.vecMul ((m96Bit m).vecMul pr.1)
      let b := phi.vecMul ((m96Bit m).vecMul pr.2)
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b)
    (hex : ∃ pr ∈ l,
      let a := phi.vecMul ((m96Bit m).vecMul pr.1)
      let b := phi.vecMul ((m96Bit m).vecMul pr.2)
      p6 = a ∨ p6 = b ∨ p6 = bitAdd6 a b) :
    ∃ pr ∈ l,
      let a := phi.vecMul ((m96Bit m).vecMul pr.1)
      let b := phi.vecMul ((m96Bit m).vecMul pr.2)
      let y := (l.findSome? fun q ↦
        let qa := phi.vecMul ((m96Bit m).vecMul q.1)
        let qb := phi.vecMul ((m96Bit m).vecMul q.2)
        if p6 == qa then some qb else if p6 == qb then some qa
        else if p6 == bitAdd6 qa qb then some qa else none).getD 0
      (p6 = a ∨ p6 = b ∨ p6 = bitAdd6 a b) ∧ (y = a ∨ y = b) ∧ y ≠ p6 := by
  induction l with
  | nil =>
    obtain ⟨pr, hmem, _⟩ := hex
    simp at hmem
  | cons hd tl ih =>
    let a := phi.vecMul ((m96Bit m).vecMul hd.1)
    let b := phi.vecMul ((m96Bit m).vecMul hd.2)
    have hhd := hl hd List.mem_cons_self
    by_cases hpa : p6 = a
    · refine ⟨hd, List.mem_cons_self, Or.inl hpa, ?_⟩
      have hhd_eval : (if p6 == a then some b else if p6 == b then some a
          else if p6 == bitAdd6 a b then some a else none) = some b := by
        rw [beq_iff_eq.mpr hpa]; rfl
      have hy : ((hd :: tl).findSome? fun q ↦
          let qa := phi.vecMul ((m96Bit m).vecMul q.1)
          let qb := phi.vecMul ((m96Bit m).vecMul q.2)
          if p6 == qa then some qb else if p6 == qb then some qa
          else if p6 == bitAdd6 qa qb then some qa else none).getD 0 = b := by
        rw [List.findSome?_cons]; dsimp only [a, b] at hhd_eval ⊢
        rw [hhd_eval]; rfl
      rw [hy]
      exact ⟨Or.inr rfl, hpa ▸ hhd.2.2.symm⟩
    · by_cases hpb : p6 = b
      · have hpab : (p6 == a) = false := beq_false_of_ne hpa
        refine ⟨hd, List.mem_cons_self, Or.inr (Or.inl hpb), ?_⟩
        have hhd_eval : (if p6 == a then some b else if p6 == b then some a
            else if p6 == bitAdd6 a b then some a else none) = some a := by
          rw [hpab, beq_iff_eq.mpr hpb]; rfl
        have hy : ((hd :: tl).findSome? fun q ↦
            let qa := phi.vecMul ((m96Bit m).vecMul q.1)
            let qb := phi.vecMul ((m96Bit m).vecMul q.2)
            if p6 == qa then some qb else if p6 == qb then some qa
            else if p6 == bitAdd6 qa qb then some qa else none).getD 0 = a := by
          rw [List.findSome?_cons]; dsimp only [a, b] at hhd_eval ⊢
          rw [hhd_eval]; rfl
        rw [hy]
        exact ⟨Or.inl rfl, hpb ▸ hhd.2.2⟩
      · by_cases hpc : p6 = bitAdd6 a b
        · have hpab : (p6 == a) = false := beq_false_of_ne hpa
          have hpbb : (p6 == b) = false := beq_false_of_ne hpb
          have hne_ca : a ≠ bitAdd6 a b := fun h ↦ hhd.2.1 (by
            have h1 := congrArg (bitAdd6 a) h
            have hxor : ∀ x y : Fin 64, bitAdd6 x (bitAdd6 x y) = y := by decide
            have hxx : ∀ x : Fin 64, bitAdd6 x x = 0 := by decide
            rw [hxor, hxx] at h1
            exact h1.symm)
          refine ⟨hd, List.mem_cons_self, Or.inr (Or.inr hpc), ?_⟩
          have hhd_eval : (if p6 == a then some b else if p6 == b then some a
              else if p6 == bitAdd6 a b then some a else none) = some a := by
            rw [hpab, hpbb, beq_iff_eq.mpr hpc]; rfl
          have hy : ((hd :: tl).findSome? fun q ↦
              let qa := phi.vecMul ((m96Bit m).vecMul q.1)
              let qb := phi.vecMul ((m96Bit m).vecMul q.2)
              if p6 == qa then some qb else if p6 == qb then some qa
              else if p6 == bitAdd6 qa qb then some qa else none).getD 0 = a := by
            rw [List.findSome?_cons]; dsimp only [a, b] at hhd_eval ⊢
            rw [hhd_eval]; rfl
          rw [hy]
          exact ⟨Or.inl rfl, hpc ▸ hne_ca⟩
        · have hex_tl : ∃ pr ∈ tl,
              let qa := phi.vecMul ((m96Bit m).vecMul pr.1)
              let qb := phi.vecMul ((m96Bit m).vecMul pr.2)
              p6 = qa ∨ p6 = qb ∨ p6 = bitAdd6 qa qb := by
            obtain ⟨pr, hmem, hpr⟩ := hex
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · rcases hpr with h | h | h
              exacts [absurd h hpa, absurd h hpb, absurd h hpc]
            · exact ⟨pr, hmem', hpr⟩
          obtain ⟨pr, hmem, hpab', hy, hyp⟩ :=
            ih (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) hex_tl
          have f1 : (p6 == a) = false := beq_false_of_ne hpa
          have f2 : (p6 == b) = false := beq_false_of_ne hpb
          have f3 : (p6 == bitAdd6 a b) = false := beq_false_of_ne hpc
          have hhd_eval : (if p6 == a then some b else if p6 == b then some a
              else if p6 == bitAdd6 a b then some a else none) = none := by
            rw [f1, f2, f3]; rfl
          have hcons : ((hd :: tl).findSome? fun q ↦
              let qa := phi.vecMul ((m96Bit m).vecMul q.1)
              let qb := phi.vecMul ((m96Bit m).vecMul q.2)
              if p6 == qa then some qb else if p6 == qb then some qa
              else if p6 == bitAdd6 qa qb then some qa else none) =
              (tl.findSome? fun q ↦
                let qa := phi.vecMul ((m96Bit m).vecMul q.1)
                let qb := phi.vecMul ((m96Bit m).vecMul q.2)
                if p6 == qa then some qb else if p6 == qb then some qa
                else if p6 == bitAdd6 qa qb then some qa else none) := by
            rw [List.findSome?_cons]; dsimp only [a, b] at hhd_eval ⊢
            rw [hhd_eval]
          refine ⟨pr, List.mem_cons_of_mem _ hmem, hpab', ?_⟩
          rw [hcons]
          exact ⟨hy, hyp⟩

private lemma t16Bit_zero_vecMul (k : Fin 32) : (t16Bit 0).vecMul k = k := by
  have hdec : (List.finRange 32).all (fun x ↦ (t16Bit 0).vecMul x == x) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hdec k (List.mem_finRange _))

private lemma lineOther_m96_exists (m : Fin 96)
    {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)} {phi : BitMat56}
    (hφ : ∀ v, vec6Equiv (φ v) = phi.vecMul (vec5Equiv v))
    (hl : (List.finRange 96).all (fun mk ↦ badex5Pairs.all fun pr ↦
      let a := phi.vecMul ((m96Bit mk).vecMul pr.1)
      let b := phi.vecMul ((m96Bit mk).vecMul pr.2)
      a != 0 && b != 0 && a != b) = true)
    (hhex : sigma0MinusR1Bits.all (fun p6 ↦ (List.finRange 96).all fun mk ↦
      badex5Pairs.any fun pr ↦
        let a := phi.vecMul ((m96Bit mk).vecMul pr.1)
        let b := phi.vecMul ((m96Bit mk).vecMul pr.2)
        (p6 == a || p6 == b || p6 == bitAdd6 a b) &&
          !dotZeroBit6 32 (lineOtherM96 mk phi p6)) = true)
    {p6 : Fin 64} (hp : p6 ∈ sigma0MinusR1Bits) :
    ∃ l ∈ mappedBadexLines m 0 φ,
      vec6Equiv.symm p6 ∈ l ∧
      vec6Equiv.symm (lineOtherM96 m phi p6) ∈ l ∧
      lineOtherM96 m phi p6 ≠ p6 ∧
      vec6Equiv.symm (lineOtherM96 m phi p6) ∉ h0Sub := by
  have hl' : ∀ pr ∈ badex5Pairs,
      let a := phi.vecMul ((m96Bit m).vecMul pr.1)
      let b := phi.vecMul ((m96Bit m).vecMul pr.2)
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := fun pr hpr ↦ by
    have hd := List.all_eq_true.mp (List.all_eq_true.mp hl m (List.mem_finRange _)) pr hpr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have hd := List.all_eq_true.mp (List.all_eq_true.mp hhex p6 hp) m (List.mem_finRange _)
  obtain ⟨pr0, hpr0, hcond⟩ := List.any_eq_true.mp hd
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
  obtain ⟨pr, hpr, hpab, hy, hyp⟩ :=
    findSome_lineOtherM96_spec badex5Pairs m phi p6 hl' ⟨pr0, hpr0,
      by simpa [or_assoc] using hcond.1⟩
  have hmem := phi_vecMul_pair_mem_mappedBadexLines (t := 0) hφ hpr (m := m)
  simp only [t16Bit_zero_vecMul] at hmem
  refine ⟨line6OfBits (phi.vecMul ((m96Bit m).vecMul pr.1))
      (phi.vecMul ((m96Bit m).vecMul pr.2)), hmem, ?_, ?_, hyp, ?_⟩
  · rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply]
    right; change (p6 == _ || p6 == _ || p6 == _) = true
    simp only [Bool.or_eq_true, beq_iff_eq]; simpa [or_assoc] using hpab
  · rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply]
    right; change (lineOtherM96 m phi p6 == _ || lineOtherM96 m phi p6 == _ || _) = true
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hy with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · intro hm0
    have hz : dotZeroBit6 32 (lineOtherM96 m phi p6) = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h0Sub_def]
      exact hm0
    rw [hz] at hcond
    exact Bool.false_ne_true hcond.2.symm

private lemma phi1_badex_pairs_ok :
    (List.finRange 96).all (fun mk ↦ badex5Pairs.all fun pr ↦
      let a := phi1BitMat.vecMul ((m96Bit mk).vecMul pr.1)
      let b := phi1BitMat.vecMul ((m96Bit mk).vecMul pr.2)
      a != 0 && b != 0 && a != b) = true := by decide

private lemma phi2_badex_pairs_ok :
    (List.finRange 96).all (fun mk ↦ badex5Pairs.all fun pr ↦
      let a := phi2BitMat.vecMul ((m96Bit mk).vecMul pr.1)
      let b := phi2BitMat.vecMul ((m96Bit mk).vecMul pr.2)
      a != 0 && b != 0 && a != b) = true := by decide

private lemma phi1_lineOther_exists_dec :
    sigma0MinusR1Bits.all (fun p6 ↦ (List.finRange 96).all fun mk ↦
      badex5Pairs.any fun pr ↦
        let a := phi1BitMat.vecMul ((m96Bit mk).vecMul pr.1)
        let b := phi1BitMat.vecMul ((m96Bit mk).vecMul pr.2)
        (p6 == a || p6 == b || p6 == bitAdd6 a b) &&
          !dotZeroBit6 32 (lineOtherM96 mk phi1BitMat p6)) = true := by decide

private lemma phi2_lineOther_exists_dec :
    sigma0MinusR1Bits.all (fun p6 ↦ (List.finRange 96).all fun mk ↦
      badex5Pairs.any fun pr ↦
        let a := phi2BitMat.vecMul ((m96Bit mk).vecMul pr.1)
        let b := phi2BitMat.vecMul ((m96Bit mk).vecMul pr.2)
        (p6 == a || p6 == b || p6 == bitAdd6 a b) &&
          !dotZeroBit6 32 (lineOtherM96 mk phi2BitMat p6)) = true := by decide

lemma lineOtherM96_phi1_spec (m : Fin 96) {p6 : Fin 64} (hp : p6 ∈ sigma0MinusR1Bits) :
    ∃ l ∈ mappedBadexLines m 0 phi1Sub,
      vec6Equiv.symm p6 ∈ l ∧
      vec6Equiv.symm (lineOtherM96 m phi1BitMat p6) ∈ l ∧
      lineOtherM96 m phi1BitMat p6 ≠ p6 ∧
      vec6Equiv.symm (lineOtherM96 m phi1BitMat p6) ∉ h0Sub :=
  lineOther_m96_exists m vec6Equiv_phi1Sub phi1_badex_pairs_ok phi1_lineOther_exists_dec hp

lemma lineOtherM96_phi2_shifted_spec (m : Fin 96) (t : Fin 16)
    {p6 : Fin 64} (hp : p6 ∈ sigma0MinusR1Bits) :
    ∃ l ∈ mappedBadexLines m t phi2Sub,
      vec6Equiv.symm p6 ∈ l ∧
      vec6Equiv.symm (bitAdd6 (lineOtherM96 m phi2BitMat p6) (t16Shift6 t)) ∈ l ∧
      bitAdd6 (lineOtherM96 m phi2BitMat p6) (t16Shift6 t) ≠ p6 := by
  obtain ⟨l₀, hl₀, hp_l₀, hy_l₀, hyp, hnot_h0⟩ :=
    lineOther_m96_exists m vec6Equiv_phi2Sub phi2_badex_pairs_ok phi2_lineOther_exists_dec hp
  rw [mappedBadexLines_def] at hl₀
  obtain ⟨e₅, ⟨e₀, he₀, rfl⟩, rfl⟩ := hl₀
  have ht0 : t16GL 0 = 1 := Units.ext (matrix5ToBit_injective (by
    rw [matrix5ToBit_t16GL, Units.val_one]
    ext i; fin_cases i <;> decide))
  have hm0 : (rowEquiv (m96GL m * t16GL 0)).toLinearMap =
      (rowEquiv (m96GL m)).toLinearMap := by
    rw [ht0, mul_one]
  rw [hm0] at hp_l₀ hy_l₀
  let l := ((e₀.map (rowEquiv (m96GL m)).toLinearMap).map
    (rowEquiv (t16GL t)).toLinearMap).map phi2Sub
  have hl_mem : l ∈ mappedBadexLines m t phi2Sub := by
    rw [mappedBadexLines_def]
    refine ⟨(e₀.map (rowEquiv (m96GL m)).toLinearMap).map (rowEquiv (t16GL t)).toLinearMap,
      ⟨e₀, he₀, ?_⟩, rfl⟩
    rw [← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro v
    exact rowEquiv_mul (m96GL m) (t16GL t) v
  have hp_sig : vec6Equiv.symm p6 ∈ sigma0Sub := by
    have hdec : sigma0MinusR1Bits.all (fun k ↦ dotZeroBit6 32 k && dotZeroBit6 27 k) = true := by
      decide
    have h := List.all_eq_true.mp hdec p6 hp
    simp only [Bool.and_eq_true] at h
    rw [sigma0Sub_def, Submodule.mem_inf, h0Sub_def, h1Sub_def, mem_hyperplane6OfNormal_iff,
      mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff, ← dotZeroBit6_eq_true_iff]
    simpa [vec6Equiv.apply_symm_apply] using h
  obtain ⟨w_p, hwp_mem, hwp_eq⟩ := Submodule.mem_map.mp hp_l₀
  have hwp_solid : w_p ∈ badexSolid1 := by
    have hsig : badexSolid1.map phi2Sub = sigma0Sub := badexSolid1_map_phi2Sub
    rw [← hsig, Submodule.mem_map] at hp_sig
    obtain ⟨w', hw', hw'_eq⟩ := hp_sig
    exact (phi2Sub_injective (hw'_eq.trans hwp_eq.symm)) ▸ hw'
  obtain ⟨w_y, hwy_mem, hwy_eq⟩ := Submodule.mem_map.mp hy_l₀
  have hwy_not_solid : w_y ∉ badexSolid1 := fun h ↦ hnot_h0 <| by
    have hm : phi2Sub w_y ∈ sigma0Sub := badexSolid1_map_phi2Sub ▸ Submodule.mem_map_of_mem h
    rw [hwy_eq] at hm
    exact (sigma0Sub_def ▸ hm).1
  refine ⟨l, hl_mem, ?_, ?_, ?_⟩
  · refine Submodule.mem_map.mpr ⟨rowEquiv (t16GL t) w_p,
      Submodule.mem_map_of_mem hwp_mem, ?_⟩
    rw [t16GL_fix_badexSolid1 t hwp_solid, hwp_eq]
  · refine Submodule.mem_map.mpr ⟨rowEquiv (t16GL t) w_y,
      Submodule.mem_map_of_mem hwy_mem, ?_⟩
    rw [rowEquiv_t16GL_of_notMem_badexSolid1 t hwy_not_solid, map_add, hwy_eq]
    apply vec6Equiv.injective
    rw [vec6Equiv_add, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply,
      vec6Equiv_phi2Sub, vec5Equiv.apply_symm_apply]
    rfl
  · intro heq
    have hsig_t : vec6Equiv.symm (t16Shift6 t) ∈ sigma0Sub := by
      have hdec : (List.finRange 16).all (fun s ↦
          dotZeroBit6 32 (t16Shift6 s) && dotZeroBit6 27 (t16Shift6 s)) = true := by decide
      have h := List.all_eq_true.mp hdec t (List.mem_finRange _)
      simp only [Bool.and_eq_true] at h
      rw [sigma0Sub_def, Submodule.mem_inf, h0Sub_def, h1Sub_def, mem_hyperplane6OfNormal_iff,
        mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff, ← dotZeroBit6_eq_true_iff]
      simpa [vec6Equiv.apply_symm_apply] using h
    have hy_mem_h0 : vec6Equiv.symm (lineOtherM96 m phi2BitMat p6) ∈ h0Sub := by
      have hadd := congrArg vec6Equiv.symm heq
      have hsum : vec6Equiv.symm (lineOtherM96 m phi2BitMat p6) +
          vec6Equiv.symm (t16Shift6 t) = vec6Equiv.symm p6 := by
        rw [← hadd]
        apply vec6Equiv.injective
        rw [vec6Equiv_add, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply,
          vec6Equiv.apply_symm_apply]
      have hsub : vec6Equiv.symm (lineOtherM96 m phi2BitMat p6) =
          vec6Equiv.symm p6 - vec6Equiv.symm (t16Shift6 t) := eq_sub_of_add_eq hsum
      rw [hsub]
      exact h0Sub.sub_mem (sigma0Sub_def ▸ hp_sig).1 (sigma0Sub_def ▸ hsig_t).1
    exact hnot_h0 hy_mem_h0

end CoplanarTripleBasics

section CoplanarityMatchingProof

private lemma mem_badex6Lines_other_of_sigma0MinusR1 {p6 a0 : Fin 64}
    (hmem : (p6, a0) ∈ sigma0MinusR1Bits.zip badex0Other5Bits) :
    ∃ l₀ ∈ badex6Lines,
      vec6Equiv.symm p6 ∈ l₀ ∧ vec6Equiv.symm a0 ∈ l₀ ∧ a0 ≠ p6 ∧
      vec6Equiv.symm a0 ∉ h1Sub := by
  have hdec : (sigma0MinusR1Bits.zip badex0Other5Bits).all (fun qa ↦
      badex6Pairs.any (fun pr ↦
        (qa.1 == pr.1 || qa.1 == pr.2 || qa.1 == bitAdd6 pr.1 pr.2) &&
        (qa.2 == pr.1 || qa.2 == pr.2)) &&
      qa.2 != qa.1 && !dotZeroBit6 27 qa.2) = true := by decide
  have hd := List.all_eq_true.mp hdec (p6, a0) hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hd
  obtain ⟨⟨hpair, hne⟩, hnot27⟩ := hd
  obtain ⟨pr, hpr, hcond⟩ := List.any_eq_true.mp hpair
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  refine ⟨line6OfBits pr.1 pr.2, ?_, ?_, ?_, hne, ?_⟩
  · rw [badex6Lines_eq_badex6Pairs]; exact ⟨pr, hpr, rfl⟩
  · rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply]
    right; change (p6 == pr.1 || p6 == pr.2 || p6 == bitAdd6 pr.1 pr.2) = true
    simp only [Bool.or_eq_true, beq_iff_eq]; simpa [or_assoc] using hcond.1
  · rw [mem_line6OfBits_iff, vec6Equiv.apply_symm_apply]
    right; change (a0 == pr.1 || a0 == pr.2 || a0 == bitAdd6 pr.1 pr.2) = true
    simp only [Bool.or_eq_true, beq_iff_eq]
    rcases hcond.2 with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · intro hm1
    have hz : dotZeroBit6 27 a0 = true := by
      rw [dotZeroBit6_eq_true_iff, ← mem_hyperplane6OfNormal_iff, ← h1Sub_def]
      exact hm1
    rw [hz] at hnot27
    exact Bool.false_ne_true hnot27.symm

private lemma mappedBadexLines_subset_h1 {m : Fin 96} {t : Fin 16}
    {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (he : e ∈ mappedBadexLines m t phi1Sub) : e ≤ h1Sub := by
  obtain ⟨e', -, rfl⟩ := he
  rintro _ ⟨v, _, rfl⟩
  exact phi1Sub_mem_h1Sub v

private lemma mappedBadexLines_subset_h2 {m : Fin 96} {t : Fin 16}
    {e : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    (he : e ∈ mappedBadexLines m t phi2Sub) : e ≤ h2Sub := by
  obtain ⟨e', -, rfl⟩ := he
  rintro _ ⟨v, _, rfl⟩
  exact phi2Sub_mem_h2Sub v

private lemma coplanar_point_condition {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hreg : IsRegular E 2) {m1 m2 : Fin 96} {t2 : Fin 16}
    (h0 : badex6Lines ⊆ E) (h1 : mappedBadexLines m1 0 phi1Sub ⊆ E)
    (h2 : mappedBadexLines m2 t2 phi2Sub ⊆ E)
    {p6 a0 : Fin 64} (hp_mem : p6 ∈ sigma0MinusR1Bits)
    (ha0_mem : (p6, a0) ∈ sigma0MinusR1Bits.zip badex0Other5Bits) :
    let req := bitAdd6 a0 (lineOtherM96 m1 phi1BitMat p6)
    let c2 := lineOtherM96 m2 phi2BitMat p6
    bitAdd6 c2 req = t16Shift6 t2 ∨ bitAdd6 c2 req = bitAdd6 (t16Shift6 t2) p6 := by
  have hp_sig : vec6Equiv.symm p6 ∈ sigma0Sub := by
    have hdec : sigma0MinusR1Bits.all (fun k ↦ dotZeroBit6 32 k && dotZeroBit6 27 k) = true := by
      decide
    have h := List.all_eq_true.mp hdec p6 hp_mem
    simp only [Bool.and_eq_true] at h
    rw [sigma0Sub_def, Submodule.mem_inf, h0Sub_def, h1Sub_def, mem_hyperplane6OfNormal_iff,
      mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff, ← dotZeroBit6_eq_true_iff]
    simpa [vec6Equiv.apply_symm_apply] using h
  have hp_ne : vec6Equiv.symm p6 ≠ 0 := fun hz ↦ by
    have hdec : sigma0MinusR1Bits.all (fun k ↦ k != 0) = true := by decide
    have h := bne_iff_ne.mp (List.all_eq_true.mp hdec p6 hp_mem)
    exact h (by rw [← vec6Equiv.apply_symm_apply p6, hz, vec6Equiv_zero])
  let P := lineVertex (ZMod 2) hp_ne
  obtain ⟨l₀, hl₀, hp_l₀, ha0_l₀, _, ha0_nh1⟩ :=
    mem_badex6Lines_other_of_sigma0MinusR1 ha0_mem
  obtain ⟨l₁, hl₁, hp_l₁, hb1_l₁, _, hb1_nh0⟩ :=
    lineOtherM96_phi1_spec m1 hp_mem
  obtain ⟨l₂, hl₂, hp_l₂, hc2_l₂, _⟩ :=
    lineOtherM96_phi2_shifted_spec m2 t2 hp_mem
  have ha0_h0 : vec6Equiv.symm a0 ∈ h0Sub := badex6Lines_subset_le_h0Sub hl₀ ha0_l₀
  have hb1_h1 : vec6Equiv.symm (lineOtherM96 m1 phi1BitMat p6) ∈ h1Sub :=
    mappedBadexLines_subset_h1 hl₁ hb1_l₁
  have hc2_h2 : vec6Equiv.symm (bitAdd6 (lineOtherM96 m2 phi2BitMat p6) (t16Shift6 t2)) ∈ h2Sub :=
    mappedBadexLines_subset_h2 hl₂ hc2_l₂
  let p := vec6Equiv.symm p6
  let a := vec6Equiv.symm a0
  let b := vec6Equiv.symm (lineOtherM96 m1 phi1BitMat p6)
  let c := vec6Equiv.symm (bitAdd6 (lineOtherM96 m2 phi2BitMat p6) (t16Shift6 t2))
  have ha_h0 : a ∈ h0Sub := ha0_h0
  have hb_h1 : b ∈ h1Sub := hb1_h1
  have hc_h2 : c ∈ h2Sub := hc2_h2
  have hP_le : ∀ {l : Submodule (ZMod 2) (Fin 6 → ZMod 2)}, p ∈ l → P.1 ≤ l := fun hl ↦ by
    rwa [lineVertex_le_iff_mem]
  have ha_nhd : a ∈ hreg.nhdSubspace P :=
    le_nhdSubspace_of_mem_of_le hreg (h0 hl₀) (hP_le hp_l₀) ha0_l₀
  have hb_nhd : b ∈ hreg.nhdSubspace P :=
    le_nhdSubspace_of_mem_of_le hreg (h1 hl₁) (hP_le hp_l₁) hb1_l₁
  have hc_nhd : c ∈ hreg.nhdSubspace P :=
    le_nhdSubspace_of_mem_of_le hreg (h2 hl₂) (hP_le hp_l₂) hc2_l₂
  have hp_nhd : p ∈ hreg.nhdSubspace P :=
    (lineVertex_le_iff_mem hp_ne).mp (hreg.le_nhdSubspace_self P)
  let N := Submodule.span (ZMod 2) {p, a, b}
  have hN_le : N ≤ hreg.nhdSubspace P := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    exacts [hp_nhd, ha_nhd, hb_nhd]
  have hp_h0 : p ∈ h0Sub := (sigma0Sub_def ▸ hp_sig).1
  have hp_h1 : p ∈ h1Sub := (sigma0Sub_def ▸ hp_sig).2
  have hdot0 : ∀ u ∈ h0Sub, u 5 = 0 := fun u hu ↦ mem_h0Sub_iff.mp hu
  have hdot1 : ∀ u ∈ h1Sub, u 0 + u 1 + u 3 + u 4 = 0 := fun u hu ↦ mem_h1Sub_iff.mp hu
  have h5b : b 5 = 1 :=
    (zmod_two_eq_zero_or_one (b 5)).resolve_left fun h ↦ hb1_nh0 (mem_h0Sub_iff.mpr h)
  have h1a : a 0 + a 1 + a 3 + a 4 = 1 :=
    (zmod_two_eq_zero_or_one _).resolve_left fun h ↦ ha0_nh1 (mem_h1Sub_iff.mpr h)
  have h1b : b 0 + b 1 + b 3 + b 4 = 0 := hdot1 b hb_h1
  have h1p : p 0 + p 1 + p 3 + p 4 = 0 := hdot1 p hp_h1
  have hlin : LinearIndependent (ZMod 2) ![p, a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro coef hsum i
    have hsum' : coef 0 • p + coef 1 • a + coef 2 • b = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have hsum5 := congrArg (fun v : Fin 6 → ZMod 2 ↦ v 5) hsum'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hdot0 p hp_h0, hdot0 a ha_h0, mul_zero, zero_add, h5b, mul_one] at hsum5
    have hc2 : coef 2 = 0 := hsum5
    have hsum1 := congrArg (fun v : Fin 6 → ZMod 2 ↦ v 0 + v 1 + v 3 + v 4) hsum'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum1
    have hlin1 : coef 0 * (p 0 + p 1 + p 3 + p 4) + coef 1 * (a 0 + a 1 + a 3 + a 4) +
        coef 2 * (b 0 + b 1 + b 3 + b 4) = 0 := by
      linear_combination hsum1
    rw [h1p, h1a, h1b, mul_zero, mul_one, mul_zero, zero_add, add_zero] at hlin1
    have hc1 : coef 1 = 0 := hlin1
    rw [hc1, hc2, zero_smul, zero_smul, add_zero, add_zero] at hsum'
    have hc0 : coef 0 = 0 := (smul_eq_zero.mp hsum').resolve_right hp_ne
    fin_cases i <;> assumption
  have hsr : Set.range ![p, a, b] = {p, a, b} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    constructor
    · rintro (h | h | h | ⟨i, _⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Fin.elim0 i
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  have hN_dim : Module.finrank (ZMod 2) N = 3 := by
    have hN_eq_range : N = Submodule.span (ZMod 2) (Set.range ![p, a, b]) := by
      dsimp [N]; rw [hsr]
    rw [hN_eq_range, finrank_span_eq_card hlin, Fintype.card_fin]
  have hN_eq : N = hreg.nhdSubspace P := by
    have : FiniteDimensional (ZMod 2) (hreg.nhdSubspace P) :=
      Module.finite_of_finrank_pos (by rw [hreg.finrank_nhdSubspace P]; decide)
    exact Submodule.eq_of_le_of_finrank_eq hN_le (by rw [hN_dim, hreg.finrank_nhdSubspace P])
  have hc_N : c ∈ N := hN_eq ▸ hc_nhd
  have hspan3 : ∀ u ∈ N, ∃ α β γ : ZMod 2, u = α • p + β • a + γ • b := by
    intro u hu
    have hu' : u ∈ Submodule.span (ZMod 2) (Set.range ![p, a, b]) := by
      dsimp [N] at hu; rwa [hsr]
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu'
    obtain ⟨f, rfl⟩ := hu'
    exact ⟨f 0, f 1, f 2, by simp [Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc]⟩
  obtain ⟨α, β, γ, hc_eq⟩ := hspan3 c hc_N
  have hc_nh0 : c ∉ h0Sub := by
    intro hm0
    have hc_sig : c ∈ sigma0Sub := h0Sub_inf_h2Sub ▸ ⟨hm0, hc_h2⟩
    have hc_vec : c = vec6Equiv.symm (lineOtherM96 m2 phi2BitMat p6) +
        vec6Equiv.symm (t16Shift6 t2) := vec6Equiv.injective (by simp [c, vec6Equiv_add])
    have hsig_t : vec6Equiv.symm (t16Shift6 t2) ∈ sigma0Sub := by
      have hdec : (List.finRange 16).all (fun s ↦
          dotZeroBit6 32 (t16Shift6 s) && dotZeroBit6 27 (t16Shift6 s)) = true := by decide
      have h := List.all_eq_true.mp hdec t2 (List.mem_finRange _)
      simp only [Bool.and_eq_true] at h
      rw [sigma0Sub_def, Submodule.mem_inf, h0Sub_def, h1Sub_def, mem_hyperplane6OfNormal_iff,
        mem_hyperplane6OfNormal_iff, ← dotZeroBit6_eq_true_iff, ← dotZeroBit6_eq_true_iff]
      simpa [vec6Equiv.apply_symm_apply] using h
    have hy0 : vec6Equiv.symm (lineOtherM96 m2 phi2BitMat p6) ∈ h0Sub := by
      have hsub : vec6Equiv.symm (lineOtherM96 m2 phi2BitMat p6) =
          c - vec6Equiv.symm (t16Shift6 t2) := eq_sub_of_add_eq hc_vec.symm
      rw [hsub]
      exact h0Sub.sub_mem (sigma0Sub_def ▸ hc_sig).1 (sigma0Sub_def ▸ hsig_t).1
    obtain ⟨_, _, _, hy_l₀, _, hy_nh0⟩ :=
      lineOther_m96_exists m2 vec6Equiv_phi2Sub phi2_badex_pairs_ok phi2_lineOther_exists_dec hp_mem
    exact hy_nh0 hy0
  have h5c : c 5 = 1 :=
    (zmod_two_eq_zero_or_one (c 5)).resolve_left fun h ↦ hc_nh0 (mem_h0Sub_iff.mpr h)
  have h5_eq := congrArg (fun v : Fin 6 → ZMod 2 ↦ v 5) hc_eq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hdot0 p hp_h0, hdot0 a ha_h0, h5b, h5c, mul_zero, zero_add, mul_one] at h5_eq
  have hγ : γ = 1 := h5_eq.symm
  have h2c : c 0 + c 1 + c 3 + c 4 + c 5 = 0 := mem_h2Sub_iff.mp hc_h2
  have hc_lin : α * (p 0 + p 1 + p 3 + p 4 + p 5) +
      β * (a 0 + a 1 + a 3 + a 4 + a 5) +
      γ * (b 0 + b 1 + b 3 + b 4 + b 5) =
      c 0 + c 1 + c 3 + c 4 + c 5 := by
    have hv := congrArg (fun v : Fin 6 → ZMod 2 ↦ v 0 + v 1 + v 3 + v 4 + v 5) hc_eq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv
    have hs : c 0 + c 1 + c 3 + c 4 + c 5 =
        α * (p 0 + p 1 + p 3 + p 4 + p 5) +
        β * (a 0 + a 1 + a 3 + a 4 + a 5) +
        γ * (b 0 + b 1 + b 3 + b 4 + b 5) := by
      rw [hv]; ring
    exact hs.symm
  rw [h2c, h1p, hdot0 p hp_h0, h1a, hdot0 a ha_h0, h1b, h5b, hγ] at hc_lin
  simp only [add_zero, mul_zero, zero_add, mul_one] at hc_lin
  have hβ : β = 1 := by
    rcases zmod_two_eq_zero_or_one β with rfl | rfl
    · simp at hc_lin
    · rfl
  rw [hβ, hγ, one_smul, one_smul] at hc_eq
  have hxor_vec : c + (a + b) = vec6Equiv.symm (bitAdd6 (bitAdd6 (lineOtherM96 m2 phi2BitMat p6)
      (bitAdd6 a0 (lineOtherM96 m1 phi1BitMat p6))) (t16Shift6 t2)) := by
    apply vec6Equiv.injective
    simp only [c, a, b, vec6Equiv_add, vec6Equiv.apply_symm_apply]
    apply Fin.ext
    simp only [bitAdd6_val]
    ac_rfl
  have hid : ∀ u v : Fin 64, bitAdd6 u v = 0 → u = v := fun u v huv ↦ Fin.ext (by
    have h := congrArg Fin.val huv
    rw [bitAdd6_val] at h
    calc u.1 = u.1 ^^^ (u.1 ^^^ v.1) := by
          rw [h]; exact (Nat.xor_zero u.1).symm
      _ = (u.1 ^^^ u.1) ^^^ v.1 := (Nat.xor_assoc u.1 u.1 v.1).symm
      _ = v.1 := by rw [Nat.xor_self, Nat.zero_xor])
  have hidp : ∀ u v w : Fin 64, bitAdd6 u v = w → u = bitAdd6 v w := fun u v w huv ↦ Fin.ext (by
    have h := congrArg Fin.val huv
    rw [bitAdd6_val] at h ⊢
    calc u.1 = (v.1 ^^^ v.1) ^^^ u.1 := by rw [Nat.xor_self, Nat.zero_xor]
      _ = v.1 ^^^ (u.1 ^^^ v.1) := by ac_rfl
      _ = v.1 ^^^ w.1 := by rw [h])
  rcases zmod_two_eq_zero_or_one α with rfl | rfl
  · left
    rw [zero_smul, zero_add] at hc_eq
    have h0 : c + (a + b) = 0 := by
      rw [hc_eq]
      ext i
      exact zmod_two_add_self (a i + b i)
    have hbit := congrArg vec6Equiv h0
    rw [hxor_vec, vec6Equiv.apply_symm_apply, vec6Equiv_zero] at hbit
    exact hid _ _ hbit
  · right
    rw [one_smul] at hc_eq
    have hp_sum : c + (a + b) = p := by
      rw [hc_eq]
      calc p + a + b + (a + b) = p + (a + a) + (b + b) := by ac_rfl
        _ = p := by
          have ha2 : a + a = 0 := by ext i; exact zmod_two_add_self (a i)
          have hb2 : b + b = 0 := by ext i; exact zmod_two_add_self (b i)
          rw [ha2, hb2, add_zero, add_zero]
    have hbit := congrArg vec6Equiv hp_sum
    rw [hxor_vec, vec6Equiv.apply_symm_apply, vec6Equiv.apply_symm_apply] at hbit
    exact hidp _ _ _ hbit

private def reqBlocks : List (List (Nat × Nat × Nat × Nat × Nat × Nat)) :=
  [[(0, 33, 51, 51, 33, 33), (1, 33, 57, 51, 43, 47), (2, 33, 55, 51, 37, 61),
    (3, 33, 61, 51, 47, 44), (4, 40, 58, 48, 34, 33), (5, 40, 48, 48, 40, 47),
    (6, 40, 62, 48, 38, 55), (7, 40, 52, 48, 44, 38), (8, 48, 34, 38, 52, 33),
    (9, 58, 34, 44, 52, 47), (10, 52, 34, 34, 52, 57), (11, 62, 34, 40, 52, 40),
    (12, 61, 47, 33, 51, 33), (13, 55, 47, 43, 51, 47), (14, 57, 47, 37, 51, 51),
    (15, 51, 47, 47, 51, 34)],
   [(16, 33, 48, 51, 34, 48), (17, 33, 58, 51, 40, 52), (18, 33, 52, 51, 38, 55),
    (19, 33, 62, 51, 44, 55), (20, 40, 57, 48, 33, 52), (21, 40, 51, 48, 43, 48),
    (22, 40, 61, 48, 37, 61), (23, 40, 55, 48, 47, 61), (24, 51, 34, 37, 52, 51),
    (25, 57, 34, 47, 52, 51), (26, 55, 34, 33, 52, 48), (27, 61, 34, 43, 52, 52),
    (28, 62, 47, 34, 51, 57), (29, 52, 47, 40, 51, 57), (30, 58, 47, 38, 51, 52),
    (31, 48, 47, 44, 51, 48)],
   [(32, 34, 61, 55, 33, 48), (33, 44, 58, 57, 44, 48), (34, 62, 37, 38, 48, 48),
    (35, 61, 43, 47, 62, 48), (36, 34, 55, 55, 43, 43), (37, 44, 48, 57, 38, 43),
    (38, 52, 37, 44, 48, 43), (39, 55, 43, 37, 62, 43), (40, 34, 57, 55, 37, 51),
    (41, 44, 62, 57, 40, 57), (42, 58, 37, 34, 48, 55), (43, 57, 43, 43, 62, 61),
    (44, 34, 51, 55, 47, 44), (45, 44, 52, 57, 34, 38), (46, 48, 37, 40, 48, 40),
    (47, 51, 43, 33, 62, 34)],
   [(48, 33, 55, 52, 38, 48), (49, 37, 55, 48, 38, 48), (50, 52, 34, 37, 55, 48),
    (51, 52, 38, 37, 51, 48), (52, 37, 61, 48, 44, 43), (53, 33, 61, 52, 44, 43),
    (54, 62, 38, 47, 51, 43), (55, 62, 34, 47, 55, 43), (56, 48, 34, 33, 55, 34),
    (57, 48, 38, 33, 51, 40), (58, 33, 51, 52, 34, 38), (59, 37, 51, 48, 34, 44),
    (60, 58, 38, 43, 51, 61), (61, 58, 34, 43, 55, 55), (62, 37, 57, 48, 40, 57),
    (63, 33, 57, 52, 40, 51)],
   [(64, 34, 62, 55, 34, 48), (65, 44, 57, 57, 47, 52), (66, 61, 37, 37, 48, 38),
    (67, 62, 43, 44, 62, 38), (68, 34, 52, 55, 40, 52), (69, 44, 51, 57, 37, 48),
    (70, 55, 37, 47, 48, 44), (71, 52, 43, 38, 62, 44), (72, 34, 58, 55, 38, 34),
    (73, 44, 61, 57, 43, 34), (74, 57, 37, 33, 48, 48), (75, 58, 43, 40, 62, 52),
    (76, 34, 48, 55, 44, 40), (77, 44, 55, 57, 33, 40), (78, 51, 37, 43, 48, 52),
    (79, 48, 43, 34, 62, 48)],
   [(80, 33, 52, 52, 37, 33), (81, 37, 52, 48, 37, 47), (82, 55, 34, 38, 55, 44),
    (83, 55, 38, 38, 51, 61), (84, 37, 62, 48, 47, 33), (85, 33, 62, 52, 47, 47),
    (86, 61, 38, 44, 51, 38), (87, 61, 34, 44, 55, 55), (88, 51, 34, 34, 55, 33),
    (89, 51, 38, 34, 51, 47), (90, 33, 48, 52, 33, 40), (91, 37, 48, 48, 33, 57),
    (92, 57, 38, 40, 51, 33), (93, 57, 34, 40, 55, 47), (94, 37, 58, 48, 43, 34),
    (95, 33, 58, 52, 43, 51)]]

private def c2Blocks : List (List (Nat × Nat × Nat × Nat × Nat × Nat)) :=
  [[(0, 33, 48, 51, 34, 48), (1, 33, 62, 61, 34, 58), (2, 33, 52, 55, 34, 40),
    (3, 33, 58, 57, 34, 57), (4, 44, 61, 48, 33, 48), (5, 44, 51, 62, 33, 58),
    (6, 44, 57, 52, 33, 38), (7, 44, 55, 58, 33, 55), (8, 48, 33, 38, 55, 48),
    (9, 62, 33, 38, 57, 58), (10, 52, 33, 38, 51, 44), (11, 58, 33, 38, 61, 61),
    (12, 57, 40, 33, 48, 48), (13, 55, 40, 33, 62, 58), (14, 61, 40, 33, 52, 34),
    (15, 51, 40, 33, 58, 51)],
   [(16, 33, 51, 48, 34, 33), (17, 33, 61, 62, 34, 37), (18, 33, 55, 52, 34, 38),
    (19, 33, 57, 58, 34, 38), (20, 44, 62, 51, 33, 37), (21, 44, 48, 61, 33, 33),
    (22, 44, 58, 55, 33, 40), (23, 44, 52, 57, 33, 40), (24, 51, 33, 38, 52, 34),
    (25, 61, 33, 38, 58, 34), (26, 55, 33, 38, 48, 33), (27, 57, 33, 38, 62, 37),
    (28, 58, 40, 33, 51, 44), (29, 52, 40, 33, 61, 44), (30, 62, 40, 33, 55, 37),
    (31, 48, 40, 33, 57, 33)],
   [(32, 34, 58, 51, 38, 33), (33, 40, 61, 58, 44, 33), (34, 58, 38, 34, 55, 33),
    (35, 57, 44, 40, 58, 33), (36, 34, 52, 61, 38, 62), (37, 40, 51, 52, 44, 62),
    (38, 52, 38, 34, 57, 62), (39, 55, 44, 40, 52, 62), (40, 34, 62, 55, 38, 34),
    (41, 40, 57, 62, 44, 44), (42, 62, 38, 34, 51, 38), (43, 61, 44, 40, 62, 40),
    (44, 34, 48, 57, 38, 57), (45, 40, 55, 48, 44, 55), (46, 48, 38, 34, 61, 61),
    (47, 51, 44, 40, 48, 51)],
   [(48, 33, 52, 52, 37, 33), (49, 37, 52, 52, 33, 33), (50, 52, 33, 37, 52, 33),
    (51, 52, 37, 33, 52, 33), (52, 37, 58, 58, 33, 62), (53, 33, 58, 58, 37, 62),
    (54, 58, 37, 33, 58, 62), (55, 58, 33, 37, 58, 62), (56, 48, 33, 37, 48, 51),
    (57, 48, 37, 33, 48, 61), (58, 33, 48, 48, 37, 55), (59, 37, 48, 48, 33, 57),
    (60, 62, 37, 33, 62, 40), (61, 62, 33, 37, 62, 38), (62, 37, 62, 62, 33, 44),
    (63, 33, 62, 62, 37, 34)],
   [(64, 34, 57, 48, 38, 33), (65, 40, 62, 57, 44, 37), (66, 57, 38, 34, 52, 55),
    (67, 58, 44, 40, 57, 55), (68, 34, 55, 62, 38, 37), (69, 40, 48, 55, 44, 33),
    (70, 55, 38, 34, 58, 57), (71, 52, 44, 40, 55, 57), (72, 34, 61, 52, 38, 51),
    (73, 40, 58, 61, 44, 51), (74, 61, 38, 34, 48, 33), (75, 62, 44, 40, 61, 37),
    (76, 34, 51, 58, 38, 61), (77, 40, 52, 51, 44, 61), (78, 51, 38, 34, 62, 37),
    (79, 48, 44, 40, 51, 33)],
   [(80, 33, 55, 55, 37, 48), (81, 37, 55, 55, 33, 58), (82, 55, 33, 37, 55, 57),
    (83, 55, 37, 33, 55, 40), (84, 37, 57, 57, 33, 48), (85, 33, 57, 57, 37, 58),
    (86, 57, 37, 33, 57, 55), (87, 57, 33, 37, 57, 38), (88, 51, 33, 37, 51, 48),
    (89, 51, 37, 33, 51, 58), (90, 33, 51, 51, 37, 61), (91, 37, 51, 51, 33, 44),
    (92, 61, 37, 33, 61, 48), (93, 61, 33, 37, 61, 58), (94, 37, 61, 61, 33, 51),
    (95, 33, 61, 61, 37, 34)]]

private def okPair (r c : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let u0 := c.2.1 ^^^ r.2.1
  let u1 := u0 ^^^ 3
  let okU (u : Nat) : Bool :=
    let x1 := c.2.2.1 ^^^ u; (x1 == r.2.2.1 || x1 == (r.2.2.1 ^^^ 7)) &&
    (let x2 := c.2.2.2.1 ^^^ u; (x2 == r.2.2.2.1 || x2 == (r.2.2.2.1 ^^^ 9)) &&
    (let x3 := c.2.2.2.2.1 ^^^ u; (x3 == r.2.2.2.2.1 || x3 == (r.2.2.2.2.1 ^^^ 13)) &&
    (let x4 := c.2.2.2.2.2 ^^^ u; (x4 == r.2.2.2.2.2 || x4 == (r.2.2.2.2.2 ^^^ 17)))))
  okU u0 || okU u1

private def matchPairs35 : List (Nat × Nat) :=
  case2MatchingTriples.map fun x ↦ (x.1.1, x.2.1.1)

private lemma check_reqBlocks :
    (List.finRange 6).all (fun b ↦ (List.finRange 16).all (fun j ↦
      let m : Fin 96 := ⟨b.1 * 16 + j.1, by omega⟩
      let row := (reqBlocks[b.1]!)[j.1]!
      row.1 == m.1 &&
      row.2.1 == (bitAdd6 1 (lineOtherM96 m phi1BitMat 3)).1 &&
      row.2.2.1 == (bitAdd6 2 (lineOtherM96 m phi1BitMat 7)).1 &&
      row.2.2.2.1 == (bitAdd6 16 (lineOtherM96 m phi1BitMat 9)).1 &&
      row.2.2.2.2.1 == (bitAdd6 19 (lineOtherM96 m phi1BitMat 13)).1 &&
      row.2.2.2.2.2 == (bitAdd6 16 (lineOtherM96 m phi1BitMat 17)).1)) = true := by decide

private lemma check_c2Blocks :
    (List.finRange 6).all (fun b ↦ (List.finRange 16).all (fun j ↦
      let m : Fin 96 := ⟨b.1 * 16 + j.1, by omega⟩
      let row := (c2Blocks[b.1]!)[j.1]!
      row.1 == m.1 &&
      row.2.1 == (lineOtherM96 m phi2BitMat 3).1 &&
      row.2.2.1 == (lineOtherM96 m phi2BitMat 7).1 &&
      row.2.2.2.1 == (lineOtherM96 m phi2BitMat 9).1 &&
      row.2.2.2.2.1 == (lineOtherM96 m phi2BitMat 13).1 &&
      row.2.2.2.2.2 == (lineOtherM96 m phi2BitMat 17).1)) = true := by decide

private lemma check_okPair_all :
    reqBlocks.all (fun rb ↦ c2Blocks.all (fun cb ↦
      rb.all (fun r ↦ cb.all (fun c ↦
        !okPair r c || matchPairs35.any (fun p ↦ p.1 == r.1 && p.2 == c.1))))) = true := by
  decide

private lemma check_t2_unique_35 :
    case2MatchingTriples.all (fun tr ↦
      let m1 := tr.1; let m2 := tr.2.1; let et2 := tr.2.2
      (List.finRange 16).all fun t2 ↦
        let u := (t16Shift6 t2).1
        let c3 := (lineOtherM96 m2 phi2BitMat 3).1
        let r3 := (bitAdd6 1 (lineOtherM96 m1 phi1BitMat 3)).1
        let c7 := (lineOtherM96 m2 phi2BitMat 7).1
        let r7 := (bitAdd6 2 (lineOtherM96 m1 phi1BitMat 7)).1
        !(((c3 ^^^ r3 == u) || (c3 ^^^ r3 == (u ^^^ 3))) &&
          ((c7 ^^^ r7 == u) || (c7 ^^^ r7 == (u ^^^ 7)))) ||
          t2 == et2) = true := by decide

/-- **Coplanarity matching reduction**: if $\mathcal{E}$ is a 2-regular subspace graph containing
`badex6Lines`, `mappedBadexLines m1 0 phi1Sub`, and `mappedBadexLines m2 t2 phi2Sub`, then
`(m1, m2, t2) ∈ case2MatchingTriples`. -/
theorem mem_case2MatchingTriples_of_coplanar {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    (hreg : IsRegular E 2) {m1 m2 : Fin 96} {t2 : Fin 16}
    (h0 : badex6Lines ⊆ E) (h1 : mappedBadexLines m1 0 phi1Sub ⊆ E)
    (h2 : mappedBadexLines m2 t2 phi2Sub ⊆ E) :
    (m1, m2, t2) ∈ case2MatchingTriples := by
  have hc3 := coplanar_point_condition hreg h0 h1 h2 (p6 := 3) (a0 := 1) (by decide) (by decide)
  have hc7 := coplanar_point_condition hreg h0 h1 h2 (p6 := 7) (a0 := 2) (by decide) (by decide)
  have hc9 := coplanar_point_condition hreg h0 h1 h2 (p6 := 9) (a0 := 16) (by decide) (by decide)
  have hc13 := coplanar_point_condition hreg h0 h1 h2 (p6 := 13) (a0 := 19) (by decide) (by decide)
  have hc17 := coplanar_point_condition hreg h0 h1 h2 (p6 := 17) (a0 := 16) (by decide) (by decide)
  let b1 : Fin 6 := ⟨m1.1 / 16, by omega⟩
  let j1 : Fin 16 := ⟨m1.1 % 16, by omega⟩
  let b2 : Fin 6 := ⟨m2.1 / 16, by omega⟩
  let j2 : Fin 16 := ⟨m2.1 % 16, by omega⟩
  have hm1_eq : m1 = ⟨b1.1 * 16 + j1.1, by omega⟩ := Fin.ext (by dsimp [b1, j1]; omega)
  have hm2_eq : m2 = ⟨b2.1 * 16 + j2.1, by omega⟩ := Fin.ext (by dsimp [b2, j2]; omega)
  have hr_dec := List.all_eq_true.mp (List.all_eq_true.mp check_reqBlocks b1 (List.mem_finRange _))
    j1 (List.mem_finRange _)
  have hc_dec := List.all_eq_true.mp (List.all_eq_true.mp check_c2Blocks b2 (List.mem_finRange _))
    j2 (List.mem_finRange _)
  simp only [Bool.and_eq_true, beq_iff_eq] at hr_dec hc_dec
  obtain ⟨⟨⟨⟨⟨hr_m, hr3⟩, hr7⟩, hr9⟩, hr13⟩, hr17⟩ := hr_dec
  obtain ⟨⟨⟨⟨⟨hc_m, hc3'⟩, hc7'⟩, hc9'⟩, hc13'⟩, hc17'⟩ := hc_dec
  have hm1_val : b1.1 * 16 + j1.1 = m1.1 := by rw [hm1_eq]
  have hm2_val : b2.1 * 16 + j2.1 = m2.1 := by rw [hm2_eq]
  rw [← hm1_eq] at hr3 hr7 hr9 hr13 hr17
  rw [← hm2_eq] at hc3' hc7' hc9' hc13' hc17'
  rw [hm1_val] at hr_m
  rw [hm2_val] at hc_m
  let r := (reqBlocks[b1.1]!)[j1.1]!
  let c := (c2Blocks[b2.1]!)[j2.1]!
  have hr_mem : r ∈ reqBlocks[b1.1]! := by
    have hlen : reqBlocks.length = 6 ∧ reqBlocks.all (fun rb ↦ rb.length == 16) = true := by
      decide
    have hbl := beq_iff_eq.mp (List.all_eq_true.mp hlen.2 _
      (List.getElem_mem (by omega : b1.1 < reqBlocks.length)))
    have hmem' : reqBlocks[b1.1][j1.1] ∈ reqBlocks[b1.1] := List.getElem_mem (by omega)
    simp only [r, getElem!_def, List.getElem?_eq_getElem (by omega : b1.1 < reqBlocks.length),
      List.getElem?_eq_getElem (by omega : j1.1 < (reqBlocks[b1.1]).length)]
    exact hmem'
  have hc_mem : c ∈ c2Blocks[b2.1]! := by
    have hlen : c2Blocks.length = 6 ∧ c2Blocks.all (fun cb ↦ cb.length == 16) = true := by
      decide
    have hbl := beq_iff_eq.mp (List.all_eq_true.mp hlen.2 _
      (List.getElem_mem (by omega : b2.1 < c2Blocks.length)))
    have hmem' : c2Blocks[b2.1][j2.1] ∈ c2Blocks[b2.1] := List.getElem_mem (by omega)
    simp only [c, getElem!_def, List.getElem?_eq_getElem (by omega : b2.1 < c2Blocks.length),
      List.getElem?_eq_getElem (by omega : j2.1 < (c2Blocks[b2.1]).length)]
    exact hmem'
  have hrb_mem : reqBlocks[b1.1]! ∈ reqBlocks := by
    have hlen : reqBlocks.length = 6 := by decide
    simp only [getElem!_def, List.getElem?_eq_getElem (by omega : b1.1 < reqBlocks.length)]
    exact List.getElem_mem (by omega : b1.1 < reqBlocks.length)
  have hcb_mem : c2Blocks[b2.1]! ∈ c2Blocks := by
    have hlen : c2Blocks.length = 6 := by decide
    simp only [getElem!_def, List.getElem?_eq_getElem (by omega : b2.1 < c2Blocks.length)]
    exact List.getElem_mem (by omega : b2.1 < c2Blocks.length)
  have hok_rc : okPair r c = true := by
    dsimp [okPair]
    have h1_step : ∀ {c0 r0 u p : Nat},
        (c0 ^^^ r0 = u ∨ c0 ^^^ r0 = u ^^^ p) →
        (c0 ^^^ u = r0 ∨ c0 ^^^ u = r0 ^^^ p) := by
      intro c0 r0 u p h
      have hx2 : ∀ x y z : Nat, x ^^^ y = z → x ^^^ z = y := fun x y z hxyz ↦ by
        calc x ^^^ z = x ^^^ (x ^^^ y) := by rw [hxyz]
          _ = (x ^^^ x) ^^^ y := (Nat.xor_assoc x x y).symm
          _ = y := by rw [Nat.xor_self, Nat.zero_xor]
      have hx_fin : ∀ x y z w : Nat, x ^^^ y = z ^^^ w → x ^^^ z = y ^^^ w := fun x y z w hxyz ↦ by
        calc x ^^^ z = x ^^^ (0 ^^^ z) := by rw [Nat.zero_xor]
          _ = x ^^^ ((y ^^^ y) ^^^ z) := by rw [Nat.xor_self]
          _ = (x ^^^ y) ^^^ (y ^^^ z) := by ac_rfl
          _ = (z ^^^ w) ^^^ (y ^^^ z) := by rw [hxyz]
          _ = (z ^^^ z) ^^^ (y ^^^ w) := by ac_rfl
          _ = y ^^^ w := by rw [Nat.xor_self, Nat.zero_xor]
      rcases h with h | h
      · left; exact hx2 _ _ _ h
      · right; exact hx_fin _ _ _ _ h
    have hpt : ∀ {p6 : Fin 64} {a0 : Fin 64} {c_i r_i : Nat}
        (hc_i : c_i = (lineOtherM96 m2 phi2BitMat p6).1)
        (hr_i : r_i = (bitAdd6 a0 (lineOtherM96 m1 phi1BitMat p6)).1)
        (hco : bitAdd6 (lineOtherM96 m2 phi2BitMat p6)
          (bitAdd6 a0 (lineOtherM96 m1 phi1BitMat p6)) = t16Shift6 t2 ∨
          bitAdd6 (lineOtherM96 m2 phi2BitMat p6)
            (bitAdd6 a0 (lineOtherM96 m1 phi1BitMat p6)) = bitAdd6 (t16Shift6 t2) p6),
        c_i ^^^ (t16Shift6 t2).1 = r_i ∨ c_i ^^^ (t16Shift6 t2).1 = r_i ^^^ p6.1 := by
      intro p6 a0 c_i r_i hc_i hr_i hco
      rw [hc_i, hr_i]
      apply h1_step
      rcases hco with h | h
      · left; simpa [bitAdd6_val] using congrArg Fin.val h
      · right; simpa [bitAdd6_val] using congrArg Fin.val h
    have hp7 := hpt hc7' hr7 hc7
    have hp9 := hpt hc9' hr9 hc9
    have hp13 := hpt hc13' hr13 hc13
    have hp17 := hpt hc17' hr17 hc17
    have hokU : ((c.2.2.1 ^^^ (t16Shift6 t2).1 == r.2.2.1 ||
          c.2.2.1 ^^^ (t16Shift6 t2).1 == r.2.2.1 ^^^ 7) &&
        ((c.2.2.2.1 ^^^ (t16Shift6 t2).1 == r.2.2.2.1 ||
          c.2.2.2.1 ^^^ (t16Shift6 t2).1 == r.2.2.2.1 ^^^ 9) &&
        ((c.2.2.2.2.1 ^^^ (t16Shift6 t2).1 == r.2.2.2.2.1 ||
          c.2.2.2.2.1 ^^^ (t16Shift6 t2).1 == r.2.2.2.2.1 ^^^ 13) &&
        (c.2.2.2.2.2 ^^^ (t16Shift6 t2).1 == r.2.2.2.2.2 ||
          c.2.2.2.2.2 ^^^ (t16Shift6 t2).1 == r.2.2.2.2.2 ^^^ 17)))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨hp7, hp9, hp13, hp17⟩
    have hu0_or : (t16Shift6 t2).1 = c.2.1 ^^^ r.2.1 ∨
        (t16Shift6 t2).1 = (c.2.1 ^^^ r.2.1) ^^^ 3 := by
      rw [hc3', hr3]
      rcases hc3 with h | h
      · left; simpa [bitAdd6_val] using (congrArg Fin.val h).symm
      · right
        have h' := (congrArg Fin.val h).symm
        rw [bitAdd6_val, bitAdd6_val] at h'
        have h3 : (3 : Fin 64).1 = 3 := rfl
        rw [h3] at h'
        calc (t16Shift6 t2).1 = ((t16Shift6 t2).1 ^^^ 3) ^^^ 3 := by
              rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          _ = ((lineOtherM96 m2 phi2BitMat 3).1 ^^^
                (bitAdd6 1 (lineOtherM96 m1 phi1BitMat 3)).1) ^^^ 3 := by
              rw [← h']
    simp only [Bool.or_eq_true]
    rcases hu0_or with hu | hu
    · left; simpa [← hu] using hokU
    · right; simpa [← hu] using hokU
  have hall := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check_okPair_all _ hrb_mem) _ hcb_mem) r hr_mem) c hc_mem
  simp only [Bool.or_eq_true, Bool.not_eq_true', hok_rc, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hall
  obtain ⟨pr, hpr_mem, hpr1, hpr2⟩ := hall.resolve_left (by decide)
  dsimp [matchPairs35] at hpr_mem
  rw [List.mem_map] at hpr_mem
  obtain ⟨tr, htr_mem, rfl⟩ := hpr_mem
  have hm1_tr : m1 = tr.1 := Fin.ext (hpr1.trans hr_m).symm
  have hm2_tr : m2 = tr.2.1 := Fin.ext (hpr2.trans hc_m).symm
  subst hm1_tr hm2_tr
  have ht2_dec := List.all_eq_true.mp (List.all_eq_true.mp check_t2_unique_35 tr htr_mem)
    t2 (List.mem_finRange _)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ht2_dec
  have hcond3 : (lineOtherM96 tr.2.1 phi2BitMat 3).1 ^^^
        (bitAdd6 1 (lineOtherM96 tr.1 phi1BitMat 3)).1 = (t16Shift6 t2).1 ∨
      (lineOtherM96 tr.2.1 phi2BitMat 3).1 ^^^
        (bitAdd6 1 (lineOtherM96 tr.1 phi1BitMat 3)).1 = (t16Shift6 t2).1 ^^^ 3 := by
    rcases hc3 with h | h
    · left; simpa [bitAdd6_val] using congrArg Fin.val h
    · right; simpa [bitAdd6_val] using congrArg Fin.val h
  have hcond7 : (lineOtherM96 tr.2.1 phi2BitMat 7).1 ^^^
        (bitAdd6 2 (lineOtherM96 tr.1 phi1BitMat 7)).1 = (t16Shift6 t2).1 ∨
      (lineOtherM96 tr.2.1 phi2BitMat 7).1 ^^^
        (bitAdd6 2 (lineOtherM96 tr.1 phi1BitMat 7)).1 = (t16Shift6 t2).1 ^^^ 7 := by
    rcases hc7 with h | h
    · left; simpa [bitAdd6_val] using congrArg Fin.val h
    · right; simpa [bitAdd6_val] using congrArg Fin.val h
  rcases ht2_dec with hbad | heq_t2
  · exfalso
    have hnot' : ¬ (((lineOtherM96 tr.2.1 phi2BitMat 3).1 ^^^
          (bitAdd6 1 (lineOtherM96 tr.1 phi1BitMat 3)).1 == (t16Shift6 t2).1 ||
        (lineOtherM96 tr.2.1 phi2BitMat 3).1 ^^^
          (bitAdd6 1 (lineOtherM96 tr.1 phi1BitMat 3)).1 == (t16Shift6 t2).1 ^^^ 3) &&
        ((lineOtherM96 tr.2.1 phi2BitMat 7).1 ^^^
          (bitAdd6 2 (lineOtherM96 tr.1 phi1BitMat 7)).1 == (t16Shift6 t2).1 ||
        (lineOtherM96 tr.2.1 phi2BitMat 7).1 ^^^
          (bitAdd6 2 (lineOtherM96 tr.1 phi1BitMat 7)).1 == (t16Shift6 t2).1 ^^^ 7)) = true :=
      fun ht ↦ absurd ht (by rw [hbad]; decide)
    apply hnot'
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨hcond3, hcond7⟩
  · have htr_eq : (tr.1, tr.2.1, t2) = tr := by
      rcases tr with ⟨a, b, c⟩
      dsimp at heq_t2 ⊢
      subst heq_t2; rfl
    rwa [htr_eq]

end CoplanarityMatchingProof

end Papers.arxiv_2405_13230
