module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13163.TotJumpChoiceNatCantor

/-!
# Totalizing Jump of Cantor Choice $\mathsf{C}_{2^\mathbb{N}}$

This module formalizes Theorem 4.16 of Section 4.2 under standard Lean axioms for Andrews, Lempp,
Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`):

- Theorem 4.16 (`weihrauchEquiv_totJump_choiceCantor_totalize_prod_wPi02Pi01`):
  $\mathsf{tJ}(\mathsf{C}_{2^\mathbb{N}}) \equiv_{\mathrm{W}}
  \mathsf{T}(\mathsf{C}_{2^\mathbb{N}} \times \mathsf{W})$.

## Main declarations

- `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_choiceCantor_totalize_prod_wPi02Pi01`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 4.2, Theorem 4.16,
  lines 1756–1779).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section TheoremTotJumpChoiceCantor

private lemma isType2Computable_some_comp {f g : (ℕ → ℕ) → (ℕ → ℕ)}
    (hg : IsType2Computable (fun p ↦ Part.some (g p)))
    (hf : IsType2Computable (fun p ↦ Part.some (f p))) :
    IsType2Computable (fun p ↦ Part.some (g (f p))) := by
  simpa only [Part.bind_some] using hg.comp hf

private lemma isType2Computable_comp_some (F : (ℕ → ℕ) →. (ℕ → ℕ))
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hF : IsType2Computable F)
    (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ F (g p)) := by
  have heq : (fun p ↦ (Part.some (g p)).bind fun x ↦ F x) = fun p ↦ F (g p) :=
    funext fun p ↦ Part.bind_some (g p) F
  exact heq ▸ hF.comp hg

private lemma isType2Computable_tail2 :
    IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (tailStream (tailStream p))) :=
  isType2Computable_some_comp isType2Computable_tailStream isType2Computable_tailStream

private lemma isType2Computable_prependTag_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (prependTag (p c) (g p))) := by
  have hstep : IsType2Computable (fun u : ℕ → ℕ ↦ Part.some (prependTag (u 0) (sndStream u))) := by
    let gStep : List ℕ → ℕ → ℕ := fun w i ↦
      if i = 0 then w.getD 0 0 else w.getD (2 * (i - 1) + 1) 0
    have hgStep : Computable₂ gStep :=
      (computable_ite_prop
        ((Primrec.eq (α := ℕ)).decide.to_comp.comp Computable.snd (Computable.const 0))
        (computable_list_getD0.comp Computable.fst (Computable.const 0))
        (computable_list_getD0.comp Computable.fst
          (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
            (Computable.pred.comp Computable.snd))))).to₂
    refine isType2Computable_bounded (bound := fun i ↦ 2 * i + 2)
      (Computable.succ.comp (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
        Computable.id))) hgStep fun u i ↦ ?_
    cases i with
    | zero =>
      dsimp only [gStep]
      simp only [↓reduceIte, getD_prefixWord u (by omega : 0 < 2) 0, prependTag_zero]
    | succ m =>
      dsimp only [gStep]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        getD_prefixWord u (by omega : 2 * m + 1 < 2 * (m + 1) + 2) 0,
        prependTag_succ, sndStream_apply]
  have hpre := isType2Computable_some_pair
    (isType2Computable_constCoord Computable.id c) hg
  have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (pairStream (fun _ ↦ p c) (g p) 0)
        (sndStream (pairStream (fun _ ↦ p c) (g p))))) =
      fun p : ℕ → ℕ ↦ Part.some (prependTag (p c) (g p)) := by
    funext p; rw [pairStream_two_mul _ _ 0, sndStream_pairStream]
  exact heq ▸ isType2Computable_some_comp hstep hpre

private def cantLevelOkJ (w : List ℕ) (j : ℕ) : Bool :=
  (allBinaryWords j).all (fun u ↦
    let k := binaryWordEquiv.symm u
    decide (w.getD k 0 ≤ 1) && (!decide (w.getD k 0 = 1) ||
      (decide (u = []) ||
        decide (w.getD (binaryWordEquiv.symm (u.take (u.length - 1))) 0 = 1)))) &&
  (allBinaryWords j).any fun u ↦ decide (w.getD (binaryWordEquiv.symm u) 0 = 1)

private def cantWordOkJ (w : List ℕ) (d : ℕ) : Bool := (List.range (d + 1)).all (cantLevelOkJ w)

private lemma computable_cantWordOkJ : Computable₂ cantWordOkJ := by
  have hwk : Computable fun wu : List ℕ × List Bool ↦ wu.1.getD (binaryWordEquiv.symm wu.2) 0 :=
    computable_list_getD0.comp Computable.fst (computable_binaryWordEquiv_symm.comp Computable.snd)
  have hwk' : Computable₂ fun (wd : List ℕ × ℕ) (u : List Bool) ↦
      wd.1.getD (binaryWordEquiv.symm u) 0 :=
    (hwk.comp ((Computable.fst.comp Computable.fst).pair Primrec.snd.to_comp)).to₂
  have hnodel := (computable_and.comp (computable_nat_le.comp hwk' (Computable.const 1))
    (computable_or.comp (computable_not.comp (computable_eq.comp hwk' (Computable.const 1)))
      (computable_or.comp (computable_eq.comp Computable.snd (Computable.const []))
        (computable_eq.comp (hwk.comp ((Computable.fst.comp Computable.fst).pair
          (computable_list_take.comp (Computable.pred.comp
            (Computable.list_length.comp Computable.snd)) Computable.snd)))
          (Computable.const 1))))).to₂
  have hlvl : Computable₂ cantLevelOkJ := (computable_and.comp
    (computable_list_all (primrec_allBinaryWords.to_comp.comp Computable.snd) hnodel)
    (computable_list_any (primrec_allBinaryWords.to_comp.comp Computable.snd)
      (computable_eq.comp hwk' (Computable.const 1)).to₂)).to₂
  exact (computable_list_all
    (computable_list_range.comp (Computable.succ.comp Computable.snd))
    (hlvl.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂

private lemma cantWordOkJ_prefixWord (r : ℕ → ℕ) {d N : ℕ} (hN : powTwo (d + 2) ≤ N) :
    cantWordOkJ (prefixWord r N) d = true ↔
      ∀ j ≤ d, (∀ u ∈ allBinaryWords j, r (binaryWordEquiv.symm u) ≤ 1 ∧
          (r (binaryWordEquiv.symm u) = 1 →
            u = [] ∨ r (binaryWordEquiv.symm (u.take (u.length - 1))) = 1)) ∧
        ∃ u ∈ allBinaryWords j, r (binaryWordEquiv.symm u) = 1 := by
  simp only [cantWordOkJ, cantLevelOkJ, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.any_eq_true]
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ and_congr ?_ ?_
  · refine forall_congr' fun u ↦ imp_congr_right fun hu ↦ ?_
    have _ := mem_allBinaryWords_iff.mp hu
    have h1 := (binaryWordEquiv_symm_lt_powTwo u).trans_le ((monotone_powTwo (by omega)).trans hN)
    have h2 := (binaryWordEquiv_symm_lt_powTwo (u.take (u.length - 1))).trans_le
      ((monotone_powTwo (by have := List.length_take_le (u.length - 1) u; omega)).trans hN)
    rw [getD_prefixWord r h1 0, getD_prefixWord r h2 0]; tauto
  · refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    have _ := mem_allBinaryWords_iff.mp hu
    rw [getD_prefixWord r ((binaryWordEquiv_symm_lt_powTwo u).trans_le
      ((monotone_powTwo (by omega)).trans hN)) 0]

private lemma prefix_downward_of_cantWordOkJ {r : ℕ → ℕ}
    (hall : ∀ d : ℕ, cantWordOkJ (prefixWord r (powTwo (d + 2))) d = true)
    {u v : List Bool} (huv : u <+: v) (hrv : r (binaryWordEquiv.symm v) = 1) :
    r (binaryWordEquiv.symm u) = 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv.length_le
  induction d generalizing v with
  | zero => rwa [huv.eq_of_length_le (by omega)]
  | succ n ih =>
    have hok := (cantWordOkJ_prefixWord r le_rfl).mp (hall v.length) v.length le_rfl
    rcases (hok.1 v (mem_allBinaryWords_iff.mpr rfl)).2 hrv with rfl | hpd
    · simp at hd
    · exact ih (List.prefix_iff_eq_take.mpr (by rw [List.take_take, min_eq_left (by omega),
        ← List.prefix_iff_eq_take.mp huv])) hpd
        (by rw [List.length_take, min_eq_left (by omega)]; omega)

private def treeKleeneCore (outE : List ℕ) (v : List Bool) : ℕ :=
  if (List.range (v.length + 1)).all fun n ↦
      let idx := binaryWordEquiv.symm (v.take n)
      decide (outE.length ≤ idx) || decide (outE.getD idx 0 = 1)
  then 1 else 0

private def cantTreeCheckCore (outE : List ℕ) (k : ℕ) : Bool :=
  decide (powTwo (k + 2) ≤ outE.length) && cantWordOkJ outE k

private def cantNodeOkCore (outE outI : List ℕ) (u : List Bool) (coord : ℕ) : Bool :=
  !decide (outE.getD (binaryWordEquiv.symm u) 0 = 1) || decide (coord < outI.length)

private def cantInterleave (wp wq : List ℕ) (d : ℕ) : List ℕ :=
  (List.range (2 * d)).map fun j ↦
    if j % 2 = 0 then wp.getD (j / 2) 0 else wq.getD (j / 2) 0

private lemma computable_cantInterleave_comp {α : Type*} [Primcodable α]
    {fwp fwq : α → List ℕ} {fd : α → ℕ}
    (hwp : Computable fwp) (hwq : Computable fwq) (hd : Computable fd) :
    Computable fun a ↦ cantInterleave (fwp a) (fwq a) (fd a) :=
  Computable.list_map
    (computable_list_range.comp (computable_nat_mul.comp (Computable.const 2) hd))
    (computable_ite_prop
      (computable_eq.comp (computable_nat_mod.comp Computable.snd (Computable.const 2))
        (Computable.const 0))
      (computable_list_getD0.comp (hwp.comp Computable.fst)
        (computable_nat_div.comp Computable.snd (Computable.const 2)))
      (computable_list_getD0.comp (hwq.comp Computable.fst)
        (computable_nat_div.comp Computable.snd (Computable.const 2)))).to₂

private lemma cantInterleave_prefixWord (p q : ℕ → ℕ) {d M N : ℕ} (hdM : d ≤ M) (hdN : d ≤ N) :
    cantInterleave (prefixWord p M) (prefixWord q N) d =
      prefixWord (pairStream p q) (2 * d) := by
  refine List.ext_getElem (by simp [cantInterleave]) fun j hj₁ _ ↦ ?_
  simp only [cantInterleave, List.length_map, List.length_range] at hj₁
  simp only [cantInterleave, List.getElem_map, List.getElem_range, getElem_prefixWord]
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), show 2 * k / 2 = k by omega,
      getD_prefixWord p (by omega : k < M) 0, pairStream_two_mul]
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
    have hne : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), show (2 * k + 1) / 2 = k by omega,
      getD_prefixWord q (by omega : k < N) 0, pairStream_two_mul_add_one]

private lemma cantInterleave_eq_of_eq {wp₁ wp₂ wq₁ wq₂ : List ℕ} {d : ℕ}
    (hp : ∀ j < d, wp₁.getD j 0 = wp₂.getD j 0) (hq : ∀ j < d, wq₁.getD j 0 = wq₂.getD j 0) :
    cantInterleave wp₁ wq₁ d = cantInterleave wp₂ wq₂ d := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hlt : j / 2 < d := by have := List.mem_range.mp hj; omega
  split_ifs <;> [exact hp _ hlt; exact hq _ hlt]

private lemma cantInterleave_prefix_of_le (wp wq : List ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    cantInterleave wp wq d₁ <+: cantInterleave wp wq d₂ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  dsimp only [cantInterleave]
  rw [Nat.mul_add, List.range_add, List.map_append]
  exact List.prefix_append _ _

private def cantStagePred (wx : List ℕ) (a : ℕ) : Bool :=
  let e := wx.getD 0 0; let i := wx.getD 1 0; let wp := wx.tail.tail
  let outE := wordMachineType2 e wp
  let k := a.unpair.1; let coord := a.unpair.2
  decide (2 ≤ wx.length) && cantTreeCheckCore outE k &&
    (List.range (wp.length + 1)).any fun d ↦
      decide (powTwo (d + 1) ≤ outE.length) &&
        (allBinaryWords d).all fun u ↦
          cantNodeOkCore outE
            (wordMachineType2 i (cantInterleave wp (u.map Bool.toNat) d)) u coord

private lemma computable_cantStagePred : Computable₂ cantStagePred := by
  have hchk : Computable fun x : List ℕ × ℕ ↦ cantTreeCheckCore x.1 x.2 :=
    computable_and.comp
      (computable_nat_le.comp (computable_powTwo.comp
        (Computable.succ.comp (Computable.succ.comp Computable.snd)))
        (Computable.list_length.comp Computable.fst))
      (computable_cantWordOkJ.comp Computable.fst Computable.snd)
  let wpOf : List ℕ × ℕ → List ℕ := fun xa ↦ xa.1.tail.tail
  have hwp : Computable wpOf :=
    computable_list_tail.comp (computable_list_tail.comp Computable.fst)
  have houtE : Computable fun xa : List ℕ × ℕ ↦ wordMachineType2 (xa.1.getD 0 0) (wpOf xa) :=
    computable_wordMachineType2.comp
      (computable_list_getD0.comp Computable.fst (Computable.const 0)) hwp
  have hk : Computable fun xa : List ℕ × ℕ ↦ xa.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hmapBool : Computable fun u : List Bool ↦ u.map Bool.toNat :=
    Computable.list_map Computable.id (computable_bool_toNat.comp Computable.snd).to₂
  have huPacked : Computable₂ fun (wxad : List ℕ × ℕ) (u : List Bool) ↦
      let ad := Denumerable.ofNat (ℕ × ℕ) wxad.2
      cantNodeOkCore (wordMachineType2 (wxad.1.getD 0 0) wxad.1.tail.tail)
        (wordMachineType2 (wxad.1.getD 1 0)
          (cantInterleave wxad.1.tail.tail (u.map Bool.toNat) ad.2))
        u ad.1.unpair.2 := by
    let S := (List ℕ × ℕ) × List Bool
    have hwx : Computable fun s : S ↦ s.1.1 := Computable.fst.comp Computable.fst
    have had : Computable fun s : S ↦ Denumerable.ofNat (ℕ × ℕ) s.1.2 :=
      (Primrec.ofNat (ℕ × ℕ)).to_comp.comp (Computable.snd.comp Computable.fst)
    have he1 : Computable fun s : S ↦ wordMachineType2 (s.1.1.getD 0 0) s.1.1.tail.tail :=
      houtE.comp Computable.fst
    have hi_idx : Computable fun s : S ↦ s.1.1.getD 1 0 :=
      computable_list_getD0.comp hwx (Computable.const 1)
    have hd_val : Computable fun s : S ↦ (Denumerable.ofNat (ℕ × ℕ) s.1.2).2 :=
      Computable.snd.comp had
    have hcoord_val : Computable fun s : S ↦ (Denumerable.ofNat (ℕ × ℕ) s.1.2).1.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp had))
    have hi_in : Computable fun s : S ↦
        cantInterleave s.1.1.tail.tail (s.2.map Bool.toNat)
          (Denumerable.ofNat (ℕ × ℕ) s.1.2).2 :=
      computable_cantInterleave_comp
        (hwp.comp Computable.fst) (hmapBool.comp Computable.snd) hd_val
    have houtI : Computable fun s : S ↦
        wordMachineType2 (s.1.1.getD 1 0)
          (cantInterleave s.1.1.tail.tail (s.2.map Bool.toNat)
            (Denumerable.ofNat (ℕ × ℕ) s.1.2).2) :=
      computable_wordMachineType2.comp hi_idx hi_in
    exact (computable_or.comp
      (computable_not.comp (computable_eq.comp
        (computable_list_getD0.comp he1
          (computable_binaryWordEquiv_symm.comp Computable.snd))
        (Computable.const 1)))
      (computable_nat_lt.comp hcoord_val (Computable.list_length.comp houtI))).to₂
  have hallPacked : Computable fun wxad : List ℕ × ℕ ↦
      let ad := Denumerable.ofNat (ℕ × ℕ) wxad.2
      (allBinaryWords ad.2).all fun u ↦
        cantNodeOkCore (wordMachineType2 (wxad.1.getD 0 0) wxad.1.tail.tail)
          (wordMachineType2 (wxad.1.getD 1 0)
            (cantInterleave wxad.1.tail.tail (u.map Bool.toNat) ad.2))
          u ad.1.unpair.2 :=
    computable_list_all
      (primrec_allBinaryWords.to_comp.comp
        (Computable.snd.comp ((Primrec.ofNat (ℕ × ℕ)).to_comp.comp Computable.snd)))
      huPacked
  have hallD : Computable fun xad : (List ℕ × ℕ) × ℕ ↦
      (allBinaryWords xad.2).all fun u ↦
        cantNodeOkCore (wordMachineType2 (xad.1.1.getD 0 0) (wpOf xad.1))
          (wordMachineType2 (xad.1.1.getD 1 0)
            (cantInterleave (wpOf xad.1) (u.map Bool.toNat) xad.2))
          u xad.1.2.unpair.2 := by
    refine (hallPacked.comp ((Computable.fst.comp Computable.fst).pair
      (Primrec.encode.to_comp.comp
        ((Computable.snd.comp Computable.fst).pair Computable.snd)))).of_eq ?_
    rintro ⟨⟨wx, a⟩, d⟩
    simp only [Denumerable.ofNat_encode, wpOf]
  have hdPred : Computable₂ fun (xa : List ℕ × ℕ) (d : ℕ) ↦
      decide (powTwo (d + 1) ≤ (wordMachineType2 (xa.1.getD 0 0) (wpOf xa)).length) &&
        (allBinaryWords d).all fun u ↦
          cantNodeOkCore (wordMachineType2 (xa.1.getD 0 0) (wpOf xa))
            (wordMachineType2 (xa.1.getD 1 0)
              (cantInterleave (wpOf xa) (u.map Bool.toNat) d)) u xa.2.unpair.2 :=
    (computable_and.comp
      (computable_nat_le.comp (computable_powTwo.comp (Computable.succ.comp Computable.snd))
        (Computable.list_length.comp (houtE.comp Computable.fst)))
      hallD).to₂
  exact (computable_and.comp
    (computable_and.comp
      (computable_nat_le.comp (Computable.const 2) (Computable.list_length.comp Computable.fst))
      (hchk.comp (houtE.pair hk)))
    (computable_list_any (computable_list_range.comp
      (Computable.succ.comp (Computable.list_length.comp hwp))) hdPred)).to₂

private lemma lt_powTwo_self : ∀ n : ℕ, n < powTwo n
  | 0 => by simp
  | n + 1 => by
    have ih := lt_powTwo_self n
    rw [powTwo_succ]
    omega

/-- **Theorem 4.16** (`jump.tex:1756-1779`):
$\mathsf{tJ}(\mathsf{C}_{2^\mathbb{N}}) \equiv_{\mathrm{W}}
\mathsf{T}(\mathsf{C}_{2^\mathbb{N}} \times \mathsf{W})$. -/
theorem weihrauchEquiv_totJump_choiceCantor_totalize_prod_wPi02Pi01 :
    WeihrauchEquiv (totJump choiceCantor) (totalize (choiceCantor.prod wPi02Pi01)) := by
  classical
  refine ⟨?_, weihrauchReducible_totalize_prod_wPi02Pi01_totJump choiceCantor_ρX choiceCantor_ρY⟩
  suffices hred : WeihrauchReducible (totJump choiceCantor)
      (totalize (choiceCantor.prod wPi02Pi01).toBaire) from
    hred.trans (strongWeihrauchEquiv_totalize_prod_toBaire choiceCantor_ρX choiceCantor_ρY
      wPi02Pi01_ρX wPi02Pi01_ρY).2.weihrauchReducible
  obtain ⟨Z, hcZ, _, hZ_iff⟩ := exists_isType2Computable_frequently_zero_iff
    computable_cantStagePred
  let S₂ (x : ℕ → ℕ) (k : ℕ) : ℕ :=
    let v := binaryWordEquiv k
    treeKleeneCore (wordMachineType2 (x 0) (prefixWord (tailStream (tailStream x)) v.length)) v
  have hcS₂ : IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (S₂ x)) := by
    have hcore : Computable fun p : List ℕ × List Bool ↦ treeKleeneCore p.1 p.2 :=
      computable_ite_bool
        (computable_list_all
          (computable_list_range.comp (Computable.succ.comp
            (Computable.list_length.comp Computable.snd)))
          (computable_or.comp
            (computable_nat_le.comp
              (Computable.list_length.comp (Computable.fst.comp Computable.fst))
              (computable_binaryWordEquiv_symm.comp (computable_list_take.comp Computable.snd
                (Computable.snd.comp Computable.fst))))
            (computable_eq.comp
              (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
                (computable_binaryWordEquiv_symm.comp (computable_list_take.comp Computable.snd
                  (Computable.snd.comp Computable.fst))))
              (Computable.const 1))).to₂)
        (Computable.const 1) (Computable.const 0)
    have hv := computable_binaryWordEquiv.comp (Computable.snd (α := List ℕ) (β := ℕ))
    have hwm := computable_wordMachineType2.comp
      (computable_list_getD0.comp Computable.fst (Computable.const 0))
      (computable_list_take.comp (Computable.list_length.comp hv)
        (computable_list_tail.comp (computable_list_tail.comp Computable.fst)))
    refine isType2Computable_bounded
      (bound := fun k ↦ (binaryWordEquiv k).length + 2)
      (Computable.succ.comp (Computable.succ.comp
        (Computable.list_length.comp computable_binaryWordEquiv)))
      (hcore.comp (hwm.pair hv)).to₂ fun x k ↦ ?_
    have htt : ((prefixWord x ((binaryWordEquiv k).length + 2)).tail.tail).take
        (binaryWordEquiv k).length =
        prefixWord (tailStream (tailStream x)) (binaryWordEquiv k).length := by
      simp [prefixWord_def, List.ofFn_succ]
    have hg0 : (prefixWord x ((binaryWordEquiv k).length + 2)).getD 0 0 = x 0 :=
      getD_prefixWord x (by omega) 0
    dsimp only [S₂]; simp only [htt, hg0]
  let Φ (x : ℕ → ℕ) : ℕ → ℕ := pairStream (S₂ x) (Z x)
  have hcΦ : IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (Φ x)) :=
    isType2Computable_some_pair hcS₂ hcZ
  let pzOf (xout : ℕ → ℕ) : ℕ → ℕ :=
    pairStream (tailStream (tailStream (fstStream xout))) (fstStream (sndStream xout))
  have hcPz : IsType2Computable (fun xout : ℕ → ℕ ↦ Part.some (pzOf xout)) :=
    isType2Computable_some_pair
      (isType2Computable_some_comp (g := fun p ↦ tailStream (tailStream p))
        isType2Computable_tail2 isType2Computable_fstStream)
      (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream)
  let errOf (xout : ℕ → ℕ) : ℕ → ℕ :=
    errW (pairStream (sndStream (sndStream xout)) (Z (fstStream xout)))
  have hcErr : IsType2Computable (fun xout : ℕ → ℕ ↦ Part.some (errOf xout)) := by
    dsimp only [errOf]
    exact isType2Computable_some_comp isType2Computable_errW
      (isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)
        (isType2Computable_some_comp hcZ isType2Computable_fstStream))
  let bundle (xout : ℕ → ℕ) : ℕ → ℕ :=
    prependTag (xout 2) (pairStream (pzOf xout) (errOf xout))
  let Ψ : (ℕ → ℕ) →. (ℕ → ℕ) := fun xout ↦ abortOnErr (bundle xout)
  have hcΨ : IsType2Computable Ψ := isType2Computable_comp_some _ isType2Computable_abortOnErr
    (isType2Computable_prependTag_coord 2 (isType2Computable_some_pair hcPz hcErr))
  refine (weihrauchReducible_baire_iff (totJump_ρX _) (totJump_ρY _)
    (by simp) (by simp)).mpr ⟨fun x ↦ Part.some (Φ x), Ψ, hcΦ, hcΨ,
      fun x _ ↦ ⟨Φ x, Part.mem_some _, by simp, fun out hout ↦ ?_⟩⟩
  let e := x 0; let i := x 1; let p := tailStream (tailStream x)
  have hx_eq : prependTag e (prependTag i p) = x := by ext (_ | _ | k) <;> simp [e, i, p]
  let z := fstStream out; let t := sndStream out
  have hbun : bundle (pairStream x out) =
      prependTag i (pairStream (pairStream p z) (errW (pairStream t (Z x)))) := by
    have hx2 : pairStream x out 2 = i := by
      change pairStream x out (2 * 1) = x 1; rw [pairStream_two_mul]
    dsimp only [bundle, pzOf, errOf]; rw [hx2, fstStream_pairStream, sndStream_pairStream]
  have hwm_prefix_r : ∀ {r : ℕ → ℕ}, r ∈ evalType2 e p → ∀ L : ℕ,
      wordMachineType2 e (prefixWord p L) =
        prefixWord r (wordMachineType2 e (prefixWord p L)).length := fun {r} hr L ↦ by
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    rw [getElem_prefixWord]
    obtain ⟨M, hM⟩ := mem_evalType2_iff_exists_getElem?.mp hr j
    have h1 := (isPrefixMonotone_wordMachineType2 e).getElem?_eq_some
      (prefixWord_isPrefix_iff.mpr (le_max_left L M)) (List.getElem?_eq_getElem hj₁)
    have h2 := (isPrefixMonotone_wordMachineType2 e).getElem?_eq_some
      (prefixWord_isPrefix_iff.mpr (le_max_right L M)) hM
    exact Option.some.inj (h1.symm.trans h2)
  have hmap_bool : ∀ {q : ℕ → ℕ}, (∀ j : ℕ, q j ≤ 1) → ∀ d : ℕ,
      (List.ofFn fun j : Fin d ↦ decide (q j = 1)).map Bool.toNat = prefixWord q d :=
    fun {q} hq d ↦ List.ext_getElem (by simp) fun j hj₁ _ ↦ by
      simp only [List.getElem_map, List.getElem_ofFn, getElem_prefixWord]
      have hqj := hq j
      rcases (by omega : q j = 0 ∨ q j = 1) with h0 | h1
      · simp [h0]
      · simp [h1]
  have hZ_valid : (∃ᶠ s in Filter.atTop, Z x s = 0) ↔ totJumpValid choiceCantor e i p := by
    rw [hZ_iff x, totJumpValid_iff, toBaire_choiceCantor]
    refine ⟨fun hall ↦ ?_, fun ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ a ↦ ?_⟩
    · have hex_chk : ∀ k coord : ℕ, ∃ L : ℕ,
          let outE := wordMachineType2 e (prefixWord p L)
          powTwo (k + 2) ≤ outE.length ∧ cantWordOkJ outE k = true ∧
          ∃ d ≤ L, powTwo (d + 1) ≤ outE.length ∧
            ∀ u ∈ allBinaryWords d, outE.getD (binaryWordEquiv.symm u) 0 = 1 →
              coord < (wordMachineType2 i
                (cantInterleave (prefixWord p L) (u.map Bool.toNat) d)).length := by
        intro k coord
        obtain ⟨M, hM⟩ := hall (Nat.pair k coord)
        rcases M with _ | _ | L
        · simp [cantStagePred] at hM
        · simp [cantStagePred] at hM
        · have h2 : prefixWord x (L + 2) = e :: i :: prefixWord p L := by
            rw [← hx_eq]; simp [prefixWord_def, List.ofFn_succ]
          dsimp only [cantStagePred, cantTreeCheckCore, cantNodeOkCore] at hM
          rw [h2] at hM
          simp only [List.length_cons, length_prefixWord, show 2 ≤ L + 1 + 1 by omega,
            decide_true, Bool.true_and, List.getD_cons_zero, List.getD_cons_succ, List.tail_cons,
            Nat.unpair_pair, Bool.and_eq_true, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
            List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq] at hM
          obtain ⟨⟨hpow, hok⟩, d, hdL, hd_pow, hd_all⟩ := hM
          exact ⟨L, hpow, hok, d, hdL, hd_pow, fun u hu h1 ↦
            (hd_all u hu).resolve_left (not_not.mpr h1)⟩
      have he_dom : (evalType2 e p).Dom := evalType2_dom_iff.mpr fun idx ↦ by
        obtain ⟨L, hpow, _⟩ := hex_chk idx 0
        exact ⟨L, lt_of_lt_of_le
          ((lt_powTwo_self idx).trans_le (monotone_powTwo (by omega))) hpow⟩
      obtain ⟨r, hr⟩ := Part.dom_iff_mem.mp he_dom
      have hall_ok : ∀ d : ℕ, cantWordOkJ (prefixWord r (powTwo (d + 2))) d = true := fun d ↦ by
        obtain ⟨L, hpow, hok, _⟩ := hex_chk d 0
        rw [hwm_prefix_r hr L] at hok
        exact (cantWordOkJ_prefixWord r le_rfl).mpr
          ((cantWordOkJ_prefixWord r hpow).mp hok)
      have hr_le : ∀ idx : ℕ, r idx ≤ 1 := fun idx ↦ by
        let u := binaryWordEquiv idx
        have h := ((cantWordOkJ_prefixWord r le_rfl).mp (hall_ok u.length) u.length le_rfl).1
          u (mem_allBinaryWords_iff.mpr rfl)
        simpa [u] using h.1
      have hr_bin : IsBinaryTree (treeOfCantor fun idx ↦ decide (r idx = 1)) :=
        isBinaryTree_iff.mpr fun u v huv hv ↦ by
          rw [mem_treeOfCantor_iff, decide_eq_true_eq] at hv ⊢
          exact prefix_downward_of_cantWordOkJ hall_ok huv hv
      have hr_inf : (treeOfCantor fun idx ↦ decide (r idx = 1)).Infinite := by
        choose f hf using fun n : ℕ ↦
          ((cantWordOkJ_prefixWord r le_rfl).mp (hall_ok n) n le_rfl).2
        refine Set.infinite_of_injective_forall_mem (f := f) (fun m n hmn ↦ ?_) fun n ↦ ?_
        · exact (mem_allBinaryWords_iff.mp (hf m).1).symm.trans
            ((congrArg List.length hmn).trans (mem_allBinaryWords_iff.mp (hf n).1))
        · rw [mem_treeOfCantor_iff, decide_eq_true_eq]; exact (hf n).2
      have hr_dom : r ∈ choiceCantor.dom := mem_choiceCantor_dom_iff.mpr ⟨hr_le, hr_bin, hr_inf⟩
      refine ⟨⟨r, hr, hr_dom⟩, fun r' hr' q hq ↦ ?_⟩
      have hr'_eq : r' = r := Part.mem_unique hr' hr
      rw [hr'_eq] at hq
      obtain ⟨_, hq_le, _, _, hq_pth⟩ := mem_choiceCantor_toMultifunction_iff.mp hq
      refine evalType2_dom_iff.mpr fun coord ↦ ?_
      obtain ⟨L, _, _, d, hdL, hd_pow, hd_all⟩ := hex_chk 0 coord
      let u := List.ofFn fun j : Fin d ↦ decide (q j = 1)
      have hu_mem : u ∈ allBinaryWords d := mem_allBinaryWords_iff.mpr List.length_ofFn
      have hu_tree : r (binaryWordEquiv.symm u) = 1 :=
        of_decide_eq_true (mem_treeOfCantor_iff.mp (mem_infinitePaths_iff.mp hq_pth d))
      have hu_get : (wordMachineType2 e (prefixWord p L)).getD (binaryWordEquiv.symm u) 0 = 1 := by
        rw [hwm_prefix_r hr L, getD_prefixWord r
          ((List.length_ofFn (f := fun j : Fin d ↦ decide (q j = 1)) ▸
            binaryWordEquiv_symm_lt_powTwo u).trans_le hd_pow) 0, hu_tree]
      have hlt := hd_all u hu_mem hu_get
      have hmap : u.map Bool.toNat = prefixWord q d := hmap_bool hq_le d
      have hint : cantInterleave (prefixWord p L) (u.map Bool.toNat) d =
          prefixWord (pairStream p q) (2 * d) := by
        rw [hmap]; exact cantInterleave_prefixWord p q hdL le_rfl
      exact ⟨2 * d, hint ▸ hlt⟩
    · obtain ⟨hr_le, hr_bin, hr_inf⟩ := mem_choiceCantor_dom_iff.mp hr_dom
      let k := a.unpair.1; let coord := a.unpair.2
      have hex_d : ∃ d : ℕ, ∀ u ∈ allBinaryWords d, r (binaryWordEquiv.symm u) = 1 →
          coord < (wordMachineType2 i
            (cantInterleave (prefixWord p d) (u.map Bool.toNat) d)).length := by
        by_contra hno; push Not at hno
        let B : Set (List Bool) := {u : List Bool | r (binaryWordEquiv.symm u) = 1 ∧
          (wordMachineType2 i
            (cantInterleave (prefixWord p u.length) (u.map Bool.toNat) u.length)).length ≤ coord}
        have hB_bin : IsBinaryTree B := isBinaryTree_iff.mpr fun u₁ u₂ hu₁₂ ⟨hr₂, hle₂⟩ ↦ by
          have hr₁ : r (binaryWordEquiv.symm u₁) = 1 :=
            of_decide_eq_true (mem_treeOfCantor_iff.mp ((isBinaryTree_iff.mp hr_bin) hu₁₂
              (mem_treeOfCantor_iff.mpr (decide_eq_true hr₂))))
          have hd₁₂ : u₁.length ≤ u₂.length := hu₁₂.length_le
          have hint_eq : cantInterleave (prefixWord p u₁.length) (u₁.map Bool.toNat) u₁.length =
              cantInterleave (prefixWord p u₂.length) (u₂.map Bool.toNat) u₁.length :=
            cantInterleave_eq_of_eq
              (fun j hj ↦ by
                rw [getD_prefixWord p hj 0, getD_prefixWord p (hj.trans_le hd₁₂) 0])
              (fun j hj ↦ by
                rcases hu₁₂ with ⟨tl, rfl⟩
                rw [List.map_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by simpa using hj)])
          have hpfx : cantInterleave (prefixWord p u₁.length) (u₁.map Bool.toNat) u₁.length <+:
              cantInterleave (prefixWord p u₂.length) (u₂.map Bool.toNat) u₂.length :=
            hint_eq ▸ cantInterleave_prefix_of_le _ _ hd₁₂
          exact ⟨hr₁, ((isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 i)
            hpfx).length_le).trans hle₂⟩
        have hB_inf : B.Infinite := by
          choose f hf using hno
          refine Set.infinite_of_injective_forall_mem (f := f) (fun m n hmn ↦ ?_) fun n ↦ ?_
          · exact (mem_allBinaryWords_iff.mp (hf m).1).symm.trans
              ((congrArg List.length hmn).trans (mem_allBinaryWords_iff.mp (hf n).1))
          · have hlen := mem_allBinaryWords_iff.mp (hf n).1
            exact ⟨(hf n).2.1, hlen.symm ▸ (hf n).2.2⟩
        obtain ⟨X, hX⟩ := hB_bin.nonempty_infinitePaths hB_inf
        let q (n : ℕ) : ℕ := (X n).toNat
        have hq_le : ∀ n : ℕ, q n ≤ 1 := fun n ↦ by dsimp only [q]; cases X n <;> decide
        have hq_dec : (fun n : ℕ ↦ decide (q n = 1)) = X :=
          funext fun n ↦ by
            by_cases hXn : X n = true
            · simp [q, hXn]
            · rw [Bool.not_eq_true] at hXn; simp [q, hXn]
        have hq_mem : q ∈ choiceCantor.toMultifunction r :=
          mem_choiceCantor_toMultifunction_iff.mpr ⟨hr_le, hq_le, hr_bin, hr_inf,
            hq_dec ▸ mem_infinitePaths_iff.mpr fun n ↦
              mem_treeOfCantor_iff.mpr (decide_eq_true (mem_infinitePaths_iff.mp hX n).1)⟩
        obtain ⟨N, hN⟩ := evalType2_dom_iff.mp (hdom_i r hr q hq_mem) coord
        have hle_2N : coord <
            (wordMachineType2 i (prefixWord (pairStream p q) (2 * N))).length :=
          lt_of_lt_of_le hN ((isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 i)
            ((prefixWord_isPrefix_iff (p := pairStream p q)).mpr (by omega : N ≤ 2 * N))).length_le)
        have hBN := (mem_infinitePaths_iff.mp hX N).2
        have huN_len : (List.ofFn fun j : Fin N ↦ X j).length = N := List.length_ofFn
        have huN_map : (List.ofFn fun j : Fin N ↦ X j).map Bool.toNat = prefixWord q N := by
          rw [← hq_dec]; exact hmap_bool hq_le N
        rw [huN_len, huN_map, cantInterleave_prefixWord p q le_rfl le_rfl] at hBN
        omega
      obtain ⟨d, hd_spec⟩ := hex_d
      let reqLen := powTwo (max (k + 2) (d + 1))
      obtain ⟨L₁, hL₁⟩ := evalType2_dom_iff.mp (Part.dom_iff_mem.mpr ⟨r, hr⟩) reqLen
      let L := max d L₁
      refine ⟨L + 2, ?_⟩
      have h2 : prefixWord x (L + 2) = e :: i :: prefixWord p L := by
        rw [← hx_eq]; simp [prefixWord_def, List.ofFn_succ]
      have houtE_ge : reqLen ≤ (wordMachineType2 e (prefixWord p L)).length :=
        (Nat.le_of_lt hL₁).trans ((isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 e)
          ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_right d L₁))).length_le)
      have hpow_k : powTwo (k + 2) ≤ (wordMachineType2 e (prefixWord p L)).length :=
        (monotone_powTwo (le_max_left _ _)).trans houtE_ge
      have hpow_d : powTwo (d + 1) ≤ (wordMachineType2 e (prefixWord p L)).length :=
        (monotone_powTwo (le_max_right _ _)).trans houtE_ge
      obtain ⟨q₀, hq₀⟩ := hr_dom
      obtain ⟨_, _, _, _, hq₀_pth⟩ := mem_choiceCantor_toMultifunction_iff.mp hq₀
      have hok_k : cantWordOkJ (wordMachineType2 e (prefixWord p L)) k = true := by
        rw [hwm_prefix_r hr L]
        refine (cantWordOkJ_prefixWord r hpow_k).mpr fun j _ ↦ ⟨fun u _ ↦ ⟨hr_le _, fun hru ↦ ?_⟩,
          ⟨List.ofFn fun idx : Fin j ↦ decide (q₀ idx = 1),
            mem_allBinaryWords_iff.mpr List.length_ofFn,
            of_decide_eq_true (mem_treeOfCantor_iff.mp (mem_infinitePaths_iff.mp hq₀_pth j))⟩⟩
        cases u with
        | nil => exact .inl rfl
        | cons _ _ =>
          exact .inr (of_decide_eq_true (mem_treeOfCantor_iff.mp ((isBinaryTree_iff.mp hr_bin)
            (List.take_prefix _ _) (mem_treeOfCantor_iff.mpr (decide_eq_true hru)))))
      dsimp only [cantStagePred, cantTreeCheckCore, cantNodeOkCore]
      rw [h2]
      simp only [List.length_cons, length_prefixWord, show 2 ≤ L + 1 + 1 by omega, decide_true,
        Bool.true_and, List.getD_cons_zero, List.getD_cons_succ, List.tail_cons, Bool.and_eq_true,
        List.any_eq_true, List.mem_range, Nat.lt_succ_iff, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      refine ⟨⟨hpow_k, hok_k⟩, d, le_max_left d L₁, hpow_d, fun u hu ↦ ?_⟩
      by_cases h1 : (wordMachineType2 e (prefixWord p L)).getD (binaryWordEquiv.symm u) 0 = 1
      · refine .inr ?_
        have hru : r (binaryWordEquiv.symm u) = 1 := by
          rw [hwm_prefix_r hr L, getD_prefixWord r
            ((mem_allBinaryWords_iff.mp hu ▸ binaryWordEquiv_symm_lt_powTwo u).trans_le hpow_d) 0]
            at h1
          exact h1
        have hint : cantInterleave (prefixWord p L) (u.map Bool.toNat) d =
            cantInterleave (prefixWord p d) (u.map Bool.toNat) d :=
          cantInterleave_eq_of_eq
            (fun j hj ↦ by
              rw [getD_prefixWord p (hj.trans_le (le_max_left d L₁)) 0, getD_prefixWord p hj 0])
            (fun _ _ ↦ rfl)
        rw [hint]
        exact hd_spec u hu hru
      · exact .inl h1
  by_cases hval : totJumpValid choiceCantor e i p
  · obtain ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
    rw [toBaire_choiceCantor] at hr_dom hdom_i
    obtain ⟨hr_le, hr_bin, hr_inf⟩ := mem_choiceCantor_dom_iff.mp hr_dom
    have hS₂_le : ∀ k : ℕ, S₂ x k ≤ 1 := fun k ↦ by
      dsimp only [S₂, treeKleeneCore]; split_ifs <;> omega
    have hS₂_iff : ∀ v : List Bool, S₂ x (binaryWordEquiv.symm v) = 1 ↔
        ∀ n ≤ v.length,
          binaryWordEquiv.symm (v.take n) <
            (wordMachineType2 e (prefixWord p v.length)).length →
          (wordMachineType2 e (prefixWord p v.length)).getD
            (binaryWordEquiv.symm (v.take n)) 0 = 1 := fun v ↦ by
      dsimp only [S₂, treeKleeneCore]
      rw [Equiv.apply_symm_apply]
      have hcond : ((List.range (v.length + 1)).all fun n ↦
            let idx := binaryWordEquiv.symm (v.take n)
            let outE := wordMachineType2 e (prefixWord p v.length)
            decide (outE.length ≤ idx) || decide (outE.getD idx 0 = 1)) = true ↔
          ∀ n ≤ v.length,
            binaryWordEquiv.symm (v.take n) <
              (wordMachineType2 e (prefixWord p v.length)).length →
            (wordMachineType2 e (prefixWord p v.length)).getD
              (binaryWordEquiv.symm (v.take n)) 0 = 1 := by
        simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.or_eq_true,
          decide_eq_true_eq]
        exact forall_congr' fun n ↦ imp_congr_right fun _ ↦
          ⟨fun h hlt ↦ h.resolve_left (not_le_of_gt hlt),
            fun h ↦ (le_or_gt _ _).imp_right h⟩
      rw [← hcond]
      cases ((List.range (v.length + 1)).all fun n ↦
        let idx := binaryWordEquiv.symm (v.take n)
        let outE := wordMachineType2 e (prefixWord p v.length)
        decide (outE.length ≤ idx) || decide (outE.getD idx 0 = 1)) <;> simp
    have hS₂_bin : IsBinaryTree (treeOfCantor fun k ↦ decide (S₂ x k = 1)) :=
      isBinaryTree_iff.mpr fun u v huv hv ↦ by
        rw [mem_treeOfCantor_iff, decide_eq_true_eq, hS₂_iff] at hv ⊢
        intro n hnu hlt
        have hnv : n ≤ v.length := hnu.trans huv.length_le
        have htake : u.take n = v.take n := by
          rcases huv with ⟨tl, rfl⟩; exact (List.take_append_of_le_length hnu).symm
        have hpfx : wordMachineType2 e (prefixWord p u.length) <+:
            wordMachineType2 e (prefixWord p v.length) :=
          isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 e)
            ((prefixWord_isPrefix_iff (p := p)).mpr huv.length_le)
        have hlt_v : binaryWordEquiv.symm (v.take n) <
            (wordMachineType2 e (prefixWord p v.length)).length :=
          (by rwa [← htake] : binaryWordEquiv.symm (v.take n) <
            (wordMachineType2 e (prefixWord p u.length)).length).trans_le hpfx.length_le
        have hgv := hv n hnv hlt_v
        rcases hpfx with ⟨tl, htl⟩
        rw [← htl, ← htake, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          ← List.getD_eq_getElem?_getD] at hgv
        exact hgv
    have hpth_eq : infinitePaths (treeOfCantor fun k ↦ decide (S₂ x k = 1)) =
        infinitePaths (treeOfCantor fun k ↦ decide (r k = 1)) := by
      ext X; simp only [mem_infinitePaths_iff, mem_treeOfCantor_iff, decide_eq_true_eq, hS₂_iff]
      refine ⟨fun hX n ↦ ?_, fun hX d n hnd hlt ↦ ?_⟩
      · let u := List.ofFn fun j : Fin n ↦ X j
        obtain ⟨L, hL⟩ := evalType2_dom_iff.mp (Part.dom_iff_mem.mpr ⟨r, hr⟩)
          (binaryWordEquiv.symm u)
        let d := max n L
        have hnd : n ≤ d := le_max_left n L
        have htake : (List.ofFn fun j : Fin d ↦ X j).take n = u := by
          refine List.ext_getElem (by simp [u, hnd]) fun j hj₁ _ ↦ ?_
          simp [u]
        have hlt_d : binaryWordEquiv.symm ((List.ofFn fun j : Fin d ↦ X j).take n) <
            (wordMachineType2 e (prefixWord p (List.ofFn fun j : Fin d ↦ X j).length)).length := by
          rw [htake, List.length_ofFn]
          exact hL.trans_le ((isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 e)
            ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_right n L))).length_le)
        have h1 := hX d n (by rw [List.length_ofFn]; exact hnd) hlt_d
        rw [List.length_ofFn, htake, hwm_prefix_r hr d,
          getD_prefixWord r (by simpa [htake] using hlt_d) 0] at h1
        exact h1
      · have htake : (List.ofFn fun j : Fin d ↦ X j).take n = List.ofFn fun j : Fin n ↦ X j := by
          rw [List.length_ofFn] at hnd
          exact List.ext_getElem (by simp [min_eq_left hnd]) fun j _ _ ↦ by simp
        rw [List.length_ofFn] at hlt ⊢
        rw [hwm_prefix_r hr d, getD_prefixWord r hlt 0, htake]
        exact hX n
    obtain ⟨q₀, hq₀⟩ := hr_dom
    obtain ⟨_, _, _, _, hq₀_pth⟩ := mem_choiceCantor_toMultifunction_iff.mp hq₀
    have hq₀_S₂ : (fun k ↦ decide (q₀ k = 1)) ∈
        infinitePaths (treeOfCantor fun k ↦ decide (S₂ x k = 1)) := hpth_eq.symm ▸ hq₀_pth
    have hS₂_inf : (treeOfCantor fun k ↦ decide (S₂ x k = 1)).Infinite :=
      Set.infinite_of_injective_forall_mem
        (f := fun d : ℕ ↦ List.ofFn fun j : Fin d ↦ decide (q₀ j = 1))
        (fun m n hmn ↦ by simpa using congrArg List.length hmn)
        (fun d ↦ mem_infinitePaths_iff.mp hq₀_S₂ d)
    have hS₂_dom : S₂ x ∈ choiceCantor.dom :=
      mem_choiceCantor_dom_iff.mpr ⟨hS₂_le, hS₂_bin, hS₂_inf⟩
    have hZ_dom : Z x ∈ wPi02Pi01.dom :=
      mem_wPi02Pi01_dom_iff.mpr (hZ_valid.mpr hval)
    have hΦ_dom : Φ x ∈ (choiceCantor.prod wPi02Pi01).toBaire.dom := by
      rw [toBaire_dom, Problem.mem_realizerDom_iff]
      refine ⟨(S₂ x, Z x), Representation.mem_prod_iff.mpr ?_,
        mem_prod_dom_iff.mpr ⟨hS₂_dom, hZ_dom⟩⟩
      rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, choiceCantor_ρX, wPi02Pi01_ρX]
      exact ⟨by simp [Φ], by simp [Φ]⟩
    have hout_mem := mem_totalize_toMultifunction_iff.mp hout hΦ_dom
    rw [Problem.mem_toBaire_toMultifunction_iff] at hout_mem
    obtain ⟨⟨x₁, x₂⟩, hΦx, _, ⟨y₁, y₂⟩, houty, hy₁, hy₂⟩ := hout_mem
    obtain ⟨hx1, hx2⟩ := Representation.mem_prod_iff.mp hΦx
    rw [← fstStream_eq_evenSubseq, choiceCantor_ρX, Representation.mem_idBaire_iff] at hx1
    rw [← sndStream_eq_oddSubseq, wPi02Pi01_ρX, Representation.mem_idBaire_iff] at hx2
    obtain ⟨hy1', hy2'⟩ := Representation.mem_prod_iff.mp houty
    rw [← fstStream_eq_evenSubseq, choiceCantor_ρY, Representation.mem_idBaire_iff] at hy1'
    rw [← sndStream_eq_oddSubseq, wPi02Pi01_ρY, Representation.mem_idBaire_iff] at hy2'
    have hz_S₂ : z ∈ choiceCantor.toMultifunction (S₂ x) := by
      have : y₁ = z := hy1'; have : x₁ = S₂ x := by simpa [Φ] using hx1
      subst_vars; exact hy₁
    have ht_mem : t ∈ wPi02Pi01.toMultifunction (Z x) := by
      have : y₂ = t := hy2'; have : x₂ = Z x := by simpa [Φ] using hx2
      subst_vars; exact hy₂
    obtain ⟨_, hz_le, _, _, hz_pth⟩ := mem_choiceCantor_toMultifunction_iff.mp hz_S₂
    have hz_r : z ∈ choiceCantor.toMultifunction r :=
      mem_choiceCantor_toMultifunction_iff.mpr ⟨hr_le, hz_le, hr_bin, hr_inf, hpth_eq ▸ hz_pth⟩
    obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp (hdom_i r hr z hz_r)
    refine ⟨ans, ?_, mem_totJump_toMultifunction_iff.mpr fun _ ↦
      ⟨r, hr, z, toBaire_choiceCantor.symm ▸ hz_r, hans⟩⟩
    dsimp only [Ψ]; rw [hbun]
    exact mem_abortOnErr_of_forall_zero (errW_eq_zero_of_mem_wPi02Pi01 ht_mem) hans
  · have ht_not : t ∉ wPi02Pi01.toMultifunction (Z x) := fun ht_in ↦ by
      have ⟨hmono, h0⟩ := mem_wPi02Pi01_toMultifunction_iff.mp ht_in
      exact hval (hZ_valid.mp (Filter.frequently_atTop.mpr fun N ↦ ⟨t N, hmono.id_le N, h0 N⟩))
    have hdom_Ψ : (abortOnErr (bundle (pairStream x out))).Dom := by
      rw [hbun]
      exact abortOnErr_dom (.inr (exists_errW_ne_zero_of_notMem_wPi02Pi01 ht_not))
    obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp hdom_Ψ
    exact ⟨ans, hans, mem_totJump_toMultifunction_iff.mpr fun hv ↦ (hval hv).elim⟩

end TheoremTotJumpChoiceCantor

end Papers.arxiv_2402_13163

end
