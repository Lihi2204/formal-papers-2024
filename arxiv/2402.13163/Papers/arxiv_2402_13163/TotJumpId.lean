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

public import Papers.arxiv_2402_13163.CoTotalAndDis
public import Papers.arxiv_2402_13163.TotJumpCompProd
public import Papers.arxiv_2402_13163.ChoiceBaireAndLim

/-!
# The Totalizing Jump of `id`, Range Exclusion Below $\mathsf{tJ}(\mathrm{id})$, and $\mathrm{LPO}$

This module formalizes Section 4.1 (except the $n$-th iterate characterization in `TotJumpIdIter`
and principal ideals in `TotJumpDensityAndIdeals`) and Proposition 4.11 of Andrews, Lempp, Marcone,
Miller, and Valenti, *A jump operator on the Weihrauch degrees* (`arXiv:2402.13163v2`) under
standard Lean axioms:

- Theorem 4.4 (`weihrauchEquiv_totJump_idBaire_chiPi02Pi01`,
  `weihrauchEquiv_totJump_idBaire_isFiniteSierpinski`):
  $\mathsf{tJ}(\mathrm{id}) \equiv_{\mathrm{W}} \chi_{\Pi^0_2 \to \Pi^0_1} \equiv_{\mathrm{W}}
  \mathsf{isFinite}_{\mathbb{S}}$.
- Proposition 4.11 (`not_weihrauchReducible_chiPi02Pi01_totalChoiceNat`,
  `not_weihrauchReducible_totJump_idBaire_totalChoiceNat`) and incomparability with
  $\mathsf{C}_{\mathbb{N}}$ (`not_weihrauchReducible_totJump_idBaire_choiceNat`,
  `not_weihrauchReducible_choiceNat_totJump_idBaire`).
- Theorem 4.6 (`not_weihrauchEquiv_totJump_of_lt_totJump_idBaire_of_computable_dom`).
- Theorem 4.7 (`weihrauchStrictLt_lpoProblem_totJump_idBaire`,
  `weihrauchStrictLt_totJump_idBaire_parallelize`,
  `weihrauchEquiv_parallelize_totJump_idBaire_lim`):
  $\mathrm{LPO} <_{\mathrm{W}} \mathsf{tJ}(\mathrm{id}) <_{\mathrm{W}}
  \widehat{\mathsf{tJ}(\mathrm{id})} \equiv_{\mathrm{W}} \lim$.
- Corollary 4.8 (`not_weihrauchEquiv_disProblem_totJump`, `not_weihrauchEquiv_lpoProblem_totJump`)
  and Corollary 4.9 (`exists_total_not_isBaireCoTotal_joinIrreducible_notMem_range_totJump`).

## Main declarations

- `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_idBaire_chiPi02Pi01`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_idBaire_isFiniteSierpinski`.
- `Papers.arxiv_2402_13163.not_weihrauchReducible_chiPi02Pi01_totalChoiceNat`,
  `Papers.arxiv_2402_13163.not_weihrauchReducible_totJump_idBaire_totalChoiceNat`.
- `Papers.arxiv_2402_13163.not_weihrauchEquiv_totJump_of_lt_totJump_idBaire_of_computable_dom`.
- `Papers.arxiv_2402_13163.weihrauchStrictLt_lpoProblem_totJump_idBaire`,
  `Papers.arxiv_2402_13163.weihrauchStrictLt_totJump_idBaire_parallelize`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_parallelize_totJump_idBaire_lim`.
- `Papers.arxiv_2402_13163.not_weihrauchEquiv_disProblem_totJump`,
  `Papers.arxiv_2402_13163.not_weihrauchEquiv_lpoProblem_totJump`,
  `Papers.arxiv_2402_13163.exists_total_not_isBaireCoTotal_joinIrreducible_notMem_range_totJump`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 4): Theorem 4.4
  (`\thlabel{thm:j(id)=x_pi}`, lines 1321–1350), Theorem 4.6 (`\thlabel{thm:id<f<tJ(id)}`, lines
  1478–1495), Theorem 4.7 (`\thlabel{thm:LPO<=J(id)}`, lines 1497–1525), Corollary 4.8
  (`\thlabel{cor:DIS_notin_ran(tJ)}`, lines 1529–1531), Corollary 4.9
  (`\thlabel{thm:j_not_onto_total_join-irred}`, lines 1535–1537), and Proposition 4.11
  (`\thlabel{thm:j(id)not<=TCN}`, lines 1621–1633).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section Helpers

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
      (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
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
  have hpre := isType2Computable_some_pair (isType2Computable_precomp (Computable.const c)) hg
  have heq : (fun p : ℕ → ℕ ↦ Part.some (prependTag (pairStream (fun _ ↦ p c) (g p) 0)
        (sndStream (pairStream (fun _ ↦ p c) (g p))))) =
      fun p : ℕ → ℕ ↦ Part.some (prependTag (p c) (g p)) := by
    funext p; rw [pairStream_two_mul _ _ 0, sndStream_pairStream]
  exact heq ▸ isType2Computable_some_comp hstep hpre

private lemma isType2Computable_evalType2_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p : ℕ → ℕ ↦ evalType2 (p c) (g p)) := by
  have hut : IsType2Computable (fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) :=
    (funext univType2_def : univType2 = fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) ▸
      isType2Computable_univType2
  simpa only [prependTag_zero, tailStream_prependTag] using
    isType2Computable_comp_some _ hut (isType2Computable_prependTag_coord c hg)

private def evenHalf (w : List ℕ) : List ℕ :=
  (List.range (w.length / 2)).map fun j ↦ w.getD (2 * j) 0

private def oddHalf (w : List ℕ) : List ℕ :=
  (List.range (w.length / 2)).map fun j ↦ w.getD (2 * j + 1) 0

private lemma computable_evenHalf : Computable evenHalf :=
  Computable.list_map
    (computable_list_range.comp (Computable.nat_div2.comp Computable.list_length))
    (computable_list_getD0.comp Computable.fst
      (computable_nat_mul.comp (Computable.const 2) Computable.snd)).to₂ |>.of_eq
    fun w ↦ by simp [evenHalf, Nat.div2_val]

private lemma computable_oddHalf : Computable oddHalf :=
  Computable.list_map
    (computable_list_range.comp (Computable.nat_div2.comp Computable.list_length))
    (computable_list_getD0.comp Computable.fst
      (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2) Computable.snd))).to₂
    |>.of_eq fun w ↦ by simp [oddHalf, Nat.div2_val]

private lemma evenHalf_prefixWord (pq : ℕ → ℕ) {n : ℕ} :
    evenHalf (prefixWord pq n) = prefixWord (fstStream pq) (n / 2) := by
  refine List.ext_getElem (by simp [evenHalf]) fun j hj₁ _ ↦ ?_
  simp only [evenHalf, List.length_map, List.length_range, length_prefixWord] at hj₁
  simp only [evenHalf, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j < n) 0]
  simp

private lemma oddHalf_prefixWord (pq : ℕ → ℕ) {n : ℕ} :
    oddHalf (prefixWord pq n) = prefixWord (sndStream pq) (n / 2) := by
  refine List.ext_getElem (by simp [oddHalf]) fun j hj₁ _ ↦ ?_
  simp only [oddHalf, List.length_map, List.length_range, length_prefixWord] at hj₁
  simp only [oddHalf, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j + 1 < n) 0]
  simp

private lemma isType2Computable_congr {F G : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : IsType2Computable F) (heq : ∀ x, F x = G x) : IsType2Computable G :=
  (funext heq) ▸ hF

private lemma head?_filterMap_range_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) {b : β}
    (hb : ((List.range L₁).filterMap g₁).head? = some b) :
    ((List.range L₂).filterMap g₂).head? = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  have hfc : (List.range L₁).filterMap g₂ = (List.range L₁).filterMap g₁ :=
    List.filterMap_congr fun i hi ↦ (hg i (List.mem_range.mp hi)).symm
  rw [List.range_add, List.filterMap_append, hfc]
  cases hxs : (List.range L₁).filterMap g₁ with
  | nil =>
    have hn : ([] : List β).head? = some b := hxs ▸ hb
    cases hn
  | cons a xs =>
    have hc : (a :: xs).head? = some b := hxs ▸ hb
    simpa using hc

end Helpers

section TotJumpId

private def idJumpBackItem (g₀ : ℕ) (w : List ℕ) (k : ℕ) : Option ℕ :=
  match (wordMachineType2 g₀ (evenHalf w))[k]? with
  | some v => some v
  | none => bif (oddHalf w).any (fun a ↦ decide (a ≠ 0)) then some 0 else none

private def idJumpBackStep (g₀ : ℕ) (w : List ℕ) (k : ℕ) : Option ℕ :=
  ((List.range (w.length + 1)).filterMap fun m ↦ idJumpBackItem g₀ (w.take m) k).head?

private lemma isPrefixConsistent_idJumpBackStep (g₀ : ℕ) :
    IsPrefixConsistent (idJumpBackStep g₀) :=
  isPrefixConsistent_iff.mpr fun u v huv k b hb ↦
    head?_filterMap_range_of_le (Nat.succ_le_succ huv.length_le)
      (fun m hm ↦ by
        rcases huv with ⟨r, rfl⟩
        rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp hm)]) hb

private lemma computable_idJumpBackStep (g₀ : ℕ) : Computable₂ (idJumpBackStep g₀) := by
  have hwm : Computable fun wk : List ℕ × ℕ ↦
      (wordMachineType2 g₀ (evenHalf wk.1))[wk.2]? :=
    Computable.list_getElem?.comp
      (computable_wordMachineType2.comp (Computable.const g₀)
        (computable_evenHalf.comp Computable.fst)) Computable.snd
  have hany : Computable fun wk : List ℕ × ℕ ↦
      (oddHalf wk.1).any (fun a ↦ decide (a ≠ 0)) :=
    computable_list_any (computable_oddHalf.comp Computable.fst)
      (computable_not.comp
        ((computable_eq (α := ℕ)).comp Computable.snd (Computable.const 0))).to₂ |>.of_eq
      fun _ ↦ by rfl
  have hitem_p : Computable fun wk : List ℕ × ℕ ↦ idJumpBackItem g₀ wk.1 wk.2 :=
    Computable.of_eq
      (Computable.option_casesOn hwm
        (Computable.cond hany (Computable.const (some 0)) (Computable.const none))
        (Computable.option_some.comp Computable.snd).to₂)
      fun ⟨w, k⟩ ↦ by
        dsimp only [idJumpBackItem]
        cases (wordMachineType2 g₀ (evenHalf w))[k]? <;> rfl
  have hitem : Computable₂ (idJumpBackItem g₀) := hitem_p.to₂
  exact (computable_list_head?.comp
    (computable_list_filterMap
      (computable_list_range.comp (Computable.succ.comp
        (Computable.list_length.comp Computable.fst)))
      (hitem.comp
        (computable_list_take.comp Computable.snd (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)).to₂)).to₂

/-- **Theorem 4.4** (`thm:j(id)=x_pi`, `jump.tex:1321-1350`):
$\mathsf{tJ}(\mathrm{id}) \equiv_{\mathrm{W}} \chi_{\Pi^0_2 \to \Pi^0_1}$. -/
theorem weihrauchEquiv_totJump_idBaire_chiPi02Pi01 :
    WeihrauchEquiv (totJump Problem.idBaire) chiPi02Pi01 := by
  classical
  refine ⟨?_, weihrauchEquiv_chiPi02Pi01_totalize_wPi02Pi01.1.trans
    (weihrauchReducible_totalize_totJump_of_weihrauchReducible wPi02Pi01_ρX wPi02Pi01_ρY
      weihrauchReducible_wPi02Pi01_idBaire)⟩
  let G : (ℕ → ℕ) →. (ℕ → ℕ) := fun x ↦
    (evalType2 (x 0) (tailStream (tailStream x))).bind fun r ↦
      evalType2 (x 1) (pairStream (tailStream (tailStream x)) r)
  have hcG : IsType2Computable G := by
    have hmid : IsType2Computable (fun xr : ℕ → ℕ ↦
        evalType2 (fstStream xr 1)
          (pairStream (tailStream (tailStream (fstStream xr))) (sndStream xr))) := by
      have hp := isType2Computable_evalType2_coord 2
        (isType2Computable_some_pair
          (isType2Computable_some_comp isType2Computable_tail2 isType2Computable_fstStream)
          isType2Computable_sndStream)
      have heq : (fun xr : ℕ → ℕ ↦ evalType2 (xr 2)
            (pairStream (tailStream (tailStream (fstStream xr))) (sndStream xr))) =
          fun xr : ℕ → ℕ ↦ evalType2 (fstStream xr 1)
            (pairStream (tailStream (tailStream (fstStream xr))) (sndStream xr)) :=
        funext fun xr ↦ by rw [fstStream_apply]
      exact heq ▸ hp
    have hcomp := hmid.comp
      (IsType2Computable.id.pair (isType2Computable_evalType2_coord 0 isType2Computable_tail2))
    refine isType2Computable_congr hcomp fun x ↦ Part.ext fun ans ↦ ?_
    simp only [G, PFun.id_apply, Part.mem_bind_iff, Part.mem_some_iff, Part.mem_map_iff,
      exists_eq_left]
    refine ⟨fun ⟨u, ⟨r, hr, hpair⟩, hans⟩ ↦ ⟨r, hr, ?_⟩,
      fun ⟨r, hr, hans⟩ ↦ ⟨pairStream x r, ⟨r, hr, rfl⟩, ?_⟩⟩
    · subst hpair; simpa only [fstStream_pairStream, sndStream_pairStream] using hans
    · simpa only [fstStream_pairStream, sndStream_pairStream] using hans
  obtain ⟨g₀, hg₀⟩ := exists_evalType2_eq hcG
  obtain ⟨Z, hZ_comp, _, hZ_iff⟩ := exists_isType2Computable_dom_evalType2_iff
  let Φ (x : ℕ → ℕ) : ℕ → ℕ := Z (prependTag g₀ x)
  have hcΦ : IsType2Computable (fun x ↦ Part.some (Φ x)) :=
    isType2Computable_some_comp (g := Z) (f := prependTag g₀) hZ_comp
      (isType2Computable_prependTag g₀)
  let Ψ : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep (idJumpBackStep g₀))
  have hcΨ : IsType2Computable Ψ :=
    IsType2Computable.of_step (computable_idJumpBackStep g₀)
      (isPrefixConsistent_idJumpBackStep g₀)
      fun _ _ ↦ (isPrefixConsistent_idJumpBackStep g₀).mem_evalWordMachine_wordMachineOfStep_iff
  refine (weihrauchReducible_baire_iff (totJump_ρX _) (totJump_ρY _)
    chiPi02Pi01_ρX chiPi02Pi01_ρY).mpr ⟨fun x ↦ Part.some (Φ x), Ψ, hcΦ, hcΨ, fun x _ ↦ ?_⟩
  have htb : Problem.idBaire.toBaire = Problem.idBaire :=
    toBaire_eq_self Problem.idBaire_ρX Problem.idBaire_ρY
  have hvalid_iff : totJumpValid Problem.idBaire (x 0) (x 1) (tailStream (tailStream x)) ↔
      (evalType2 g₀ x).Dom := by
    rw [totJumpValid_iff, htb, hg₀]
    simp only [G, Problem.idBaire_dom, Set.mem_univ, and_true, Problem.idBaire_toMultifunction,
      Multifunction.id_apply, Set.mem_singleton_iff, Part.dom_iff_mem, Part.mem_bind_iff]
    refine ⟨fun ⟨⟨r, hr⟩, hall⟩ ↦ ?_, fun ⟨ans, r, hr, hans⟩ ↦ ⟨⟨r, hr⟩, fun r' hr' q hq ↦ ?_⟩⟩
    · obtain ⟨ans, hans⟩ := hall r hr r rfl
      exact ⟨ans, r, hr, hans⟩
    · subst q
      have hrr : r' = r := Part.mem_unique hr' hr
      subst r'
      exact ⟨ans, hans⟩
  refine ⟨Φ x, Part.mem_some _, by rw [chiPi02Pi01_dom]; trivial, fun q hq ↦ ?_⟩
  rw [mem_chiPi02Pi01_toMultifunction_iff] at hq
  by_cases hv : totJumpValid Problem.idBaire (x 0) (x 1) (tailStream (tailStream x))
  · have hdom_g₀ : (evalType2 g₀ x).Dom := hvalid_iff.mp hv
    have hq_zero : ∀ n : ℕ, q n = 0 := hq.mp ((hZ_iff g₀ x).mpr hdom_g₀)
    obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp hdom_g₀
    have hans_Ψ : ans ∈ Ψ (pairStream x q) := by
      rw [(isPrefixConsistent_idJumpBackStep g₀).mem_evalWordMachine_wordMachineOfStep_iff]
      intro k
      obtain ⟨n₀, hn₀⟩ := mem_evalType2_iff_exists_getElem?.mp hans k
      let N := 2 * n₀
      have hmem : ans k ∈ (List.range ((prefixWord (pairStream x q) N).length + 1)).filterMap
          fun m ↦ idJumpBackItem g₀ ((prefixWord (pairStream x q) N).take m) k := by
        refine List.mem_filterMap.mpr ⟨N, List.mem_range.mpr (by simp [N]), ?_⟩
        rw [take_prefixWord_of_le _ le_rfl]
        dsimp only [idJumpBackItem]
        rw [evenHalf_prefixWord, fstStream_pairStream, show 2 * n₀ / 2 = n₀ by omega, hn₀]
      cases hhead : idJumpBackStep g₀ (prefixWord (pairStream x q) N) k with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
      | some b =>
        obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_filterMap.mp (List.mem_of_head? hhead)
        rw [length_prefixWord] at hm_lt
        rw [take_prefixWord_of_le _ (Nat.lt_succ_iff.mp (List.mem_range.mp hm_lt))] at hm_eq
        dsimp only [idJumpBackItem] at hm_eq
        rw [evenHalf_prefixWord, oddHalf_prefixWord, fstStream_pairStream,
          sndStream_pairStream] at hm_eq
        cases hwm : (wordMachineType2 g₀ (prefixWord x (m / 2)))[k]? with
        | none =>
          rw [hwm] at hm_eq
          have hany_f : (prefixWord q (m / 2)).any (fun a ↦ decide (a ≠ 0)) = false := by
            rw [Bool.eq_false_iff]; intro ht
            obtain ⟨a, ha_in, ha_ne⟩ := List.any_eq_true.mp ht
            obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ha_in
            rw [getElem_prefixWord, hq_zero idx] at ha_ne
            simp at ha_ne
          rw [hany_f] at hm_eq; simp at hm_eq
        | some v =>
          rw [hwm] at hm_eq
          have hbv : b = v := Option.some.inj hm_eq.symm
          subst hbv
          have h1 := (isPrefixMonotone_wordMachineType2 g₀).getElem?_eq_some
            (prefixWord_isPrefix_iff.mpr (le_max_left (m / 2) n₀)) hwm
          have h2 := (isPrefixMonotone_wordMachineType2 g₀).getElem?_eq_some
            (prefixWord_isPrefix_iff.mpr (le_max_right (m / 2) n₀)) hn₀
          exact ⟨N, Option.some.inj (h1.symm.trans h2) ▸ hhead⟩
    refine ⟨ans, hans_Ψ, mem_totJump_toMultifunction_iff.mpr fun _ ↦ ?_⟩
    rw [hg₀] at hans
    obtain ⟨r, hr, hans_i⟩ := Part.mem_bind_iff.mp hans
    exact ⟨r, hr, r, by simp, hans_i⟩
  · have hndom : ¬ (evalType2 g₀ x).Dom := mt hvalid_iff.mpr hv
    have hnot_all : ¬ ∀ n : ℕ, q n = 0 := fun hall ↦ hndom ((hZ_iff g₀ x).mp (hq.mpr hall))
    push Not at hnot_all
    obtain ⟨n₀, hn₀⟩ := hnot_all
    have hall_k : ∀ k : ℕ, ∃ N b : ℕ,
        idJumpBackStep g₀ (prefixWord (pairStream x q) N) k = some b := fun k ↦ by
      let N := 2 * (n₀ + 1)
      have hne_nil : ((List.range ((prefixWord (pairStream x q) N).length + 1)).filterMap
          fun m ↦ idJumpBackItem g₀ ((prefixWord (pairStream x q) N).take m) k) ≠ [] := by
        obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℕ,
            idJumpBackItem g₀ ((prefixWord (pairStream x q) N).take N) k = some b₀ := by
          rw [take_prefixWord_of_le _ le_rfl]
          dsimp only [idJumpBackItem]
          cases hwm : (wordMachineType2 g₀ (evenHalf (prefixWord (pairStream x q) N)))[k]? with
          | some v => exact ⟨v, rfl⟩
          | none =>
            have hany_t : (oddHalf (prefixWord (pairStream x q) N)).any
                (fun a ↦ decide (a ≠ 0)) = true := by
              rw [oddHalf_prefixWord, sndStream_pairStream,
                show N / 2 = n₀ + 1 by simp [N]]
              exact List.any_eq_true.mpr ⟨q n₀, by
                rw [List.mem_iff_getElem]
                exact ⟨n₀, by simp, by simp⟩, decide_eq_true hn₀⟩
            exact ⟨0, by rw [hany_t]; rfl⟩
        exact List.ne_nil_of_mem (List.mem_filterMap.mpr
          ⟨N, List.mem_range.mpr (by simp [N]), hb₀⟩)
      cases hhead : idJumpBackStep g₀ (prefixWord (pairStream x q) N) k with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) hne_nil
      | some b => exact ⟨N, b, hhead⟩
    choose Nf out hNf using hall_k
    exact ⟨out,
      (isPrefixConsistent_idJumpBackStep g₀).mem_evalWordMachine_wordMachineOfStep_iff.mpr
        fun k ↦ ⟨Nf k, hNf k⟩,
      mem_totJump_toMultifunction_iff.mpr fun hv' ↦ (hv hv').elim⟩

/-- **Theorem 4.4** (`jump.tex:1322, 1508`):
$\mathsf{tJ}(\mathrm{id}) \equiv_{\mathrm{W}} \mathsf{isFinite}_{\mathbb{S}}$. -/
theorem weihrauchEquiv_totJump_idBaire_isFiniteSierpinski :
    WeihrauchEquiv (totJump Problem.idBaire) isFiniteSierpinski :=
  weihrauchEquiv_totJump_idBaire_chiPi02Pi01.trans
    strongWeihrauchEquiv_chiPi02Pi01_isFiniteSierpinski.weihrauchEquiv

end TotJumpId

section NotBelowTotalChoiceNat

private def extendWordStream (w : List ℕ) (tailVal : ℕ) : ℕ → ℕ :=
  fun i ↦ if hi : i < w.length then w[i] else tailVal

private lemma prefixWord_extendWordStream (w : List ℕ) (tailVal : ℕ) :
    prefixWord (extendWordStream w tailVal) w.length = w := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_prefixWord] at hi₁
  simp [extendWordStream, hi₁]

private lemma frequently_zero_extendWordStream_zero (w : List ℕ) :
    ∃ᶠ i in Filter.atTop, extendWordStream w 0 i = 0 := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨max N w.length, le_max_left N w.length, ?_⟩
  have hge : ¬ max N w.length < w.length := by omega
  simp [extendWordStream, hge]

private lemma not_frequently_zero_extendWordStream_one (w : List ℕ) :
    ¬ ∃ᶠ i in Filter.atTop, extendWordStream w 1 i = 0 := by
  rw [Filter.frequently_atTop]
  push Not
  refine ⟨w.length, fun i hi ↦ ?_⟩
  have hge : ¬ i < w.length := by omega
  simp [extendWordStream, hge]

/-- **Proposition 4.11** (`thm:j(id)not<=TCN`, `jump.tex:1628-1633`, proving `[NP18, Prop. 24(5)]`
directly): $\chi_{\Pi^0_2 \to \Pi^0_1} \not\le_{\mathrm{W}} \mathsf{TC}_{\mathbb{N}}$. -/
theorem not_weihrauchReducible_chiPi02Pi01_totalChoiceNat :
    ¬ WeihrauchReducible chiPi02Pi01 totalChoiceNat := by
  classical
  intro hred
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ :=
    (weihrauchReducible_baire_iff chiPi02Pi01_ρX chiPi02Pi01_ρY
      totalChoiceNat_ρX totalChoiceNat_ρY).mp hred
  obtain ⟨φ, _, hφ_mono, rfl⟩ := isType2Computable_iff.mp hcΦ
  let p₀ : ℕ → ℕ := fun _ ↦ 1
  have hp₀_nf : ¬ ∃ᶠ n in Filter.atTop, p₀ n = 0 := by
    rw [Filter.frequently_atTop]; push Not; exact ⟨0, fun _ _ ↦ Nat.one_ne_zero⟩
  obtain ⟨r₀, hr₀, _, hK₀⟩ := hpt p₀ (by rw [chiPi02Pi01_dom]; trivial)
  obtain ⟨q₀, hq₀⟩ : (totalChoiceNat.toMultifunction r₀).Nonempty := by
    rw [← Multifunction.mem_dom_iff, totalChoiceNat_toMultifunction_dom]; trivial
  obtain ⟨t₀, ht₀_Ψ, ht₀_chi⟩ := hK₀ q₀ hq₀
  have hnot_all₀ : ¬ ∀ j : ℕ, t₀ j = 0 :=
    fun hall ↦ hp₀_nf ((mem_chiPi02Pi01_toMultifunction_iff.mp ht₀_chi).mpr hall)
  push Not at hnot_all₀
  obtain ⟨j₀, hj₀⟩ := hnot_all₀
  obtain ⟨M₀, hM₀⟩ := hcΨ.isType2Continuous.exists_cylinder_eq_of_mem ht₀_Ψ (j₀ + 1)
  by_cases hex_avoid : ∃ (τ : List ℕ) (n_star : ℕ),
      prefixWord p₀ M₀ <+: τ ∧ ∀ w : List ℕ, τ <+: w → n_star + 1 ∉ φ w
  · obtain ⟨τ, n_star, _, hτ_avoid⟩ := hex_avoid
    have havoid_stream : ∀ (p : ℕ → ℕ) (r : ℕ → ℕ),
        τ <+: prefixWord p τ.length → r ∈ evalWordMachine φ p →
        (fun _ ↦ n_star) ∈ totalChoiceNat.toMultifunction r := fun p r hτ_p hr ↦ by
      rw [mem_totalChoiceNat_toMultifunction_iff]
      rintro _ ⟨k, hrk⟩
      obtain ⟨N, hN⟩ := (hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hr) k
      have hN' := hφ_mono.getElem?_eq_some
        ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_left N τ.length)) hN
      have hτ_N' : τ <+: prefixWord p (max N τ.length) :=
        hτ_p.trans ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_right N τ.length))
      exact hτ_avoid _ hτ_N' (hrk ▸ List.mem_of_getElem? hN')
    let p₁ : ℕ → ℕ := extendWordStream τ 1
    have hp₁_pre : τ <+: prefixWord p₁ τ.length := by
      rw [prefixWord_extendWordStream]
    obtain ⟨r₁, hr₁, _, hK₁⟩ := hpt p₁ (by rw [chiPi02Pi01_dom]; trivial)
    obtain ⟨t₁, ht₁_Ψ, ht₁_chi⟩ := hK₁ (fun _ ↦ n_star) (havoid_stream p₁ r₁ hp₁_pre hr₁)
    have hnot_all₁ : ¬ ∀ j : ℕ, t₁ j = 0 := fun hall ↦
      not_frequently_zero_extendWordStream_one τ
        ((mem_chiPi02Pi01_toMultifunction_iff.mp ht₁_chi).mpr hall)
    push Not at hnot_all₁
    obtain ⟨j₁, hj₁⟩ := hnot_all₁
    obtain ⟨M₁, hM₁⟩ := hcΨ.isType2Continuous.exists_cylinder_eq_of_mem ht₁_Ψ (j₁ + 1)
    let L₁ := max τ.length M₁
    let p₂ : ℕ → ℕ := extendWordStream (prefixWord p₁ L₁) 0
    have hp₂_L₁ : prefixWord p₂ L₁ = prefixWord p₁ L₁ := by
      have h := prefixWord_extendWordStream (prefixWord p₁ L₁) 0
      rwa [length_prefixWord] at h
    have hp₂_pre : τ <+: prefixWord p₂ τ.length := by
      have h1 : prefixWord p₁ τ.length <+: prefixWord p₁ L₁ :=
        (prefixWord_isPrefix_iff (p := p₁)).mpr (le_max_left τ.length M₁)
      have h2 : prefixWord p₂ τ.length <+: prefixWord p₂ L₁ :=
        (prefixWord_isPrefix_iff (p := p₂)).mpr (le_max_left τ.length M₁)
      rw [hp₂_L₁] at h2
      have heq_len : (prefixWord p₂ τ.length).length = (prefixWord p₁ τ.length).length := by simp
      have h12 : prefixWord p₂ τ.length = prefixWord p₁ τ.length := by
        rw [List.prefix_iff_eq_take] at h1 h2
        rw [h1, h2, heq_len]
      rw [h12]; exact hp₁_pre
    obtain ⟨r₂, hr₂, _, hK₂⟩ := hpt p₂ (by rw [chiPi02Pi01_dom]; trivial)
    obtain ⟨t₂, ht₂_Ψ, ht₂_chi⟩ := hK₂ (fun _ ↦ n_star) (havoid_stream p₂ r₂ hp₂_pre hr₂)
    have hp₂_cyl : pairStream p₂ (fun _ ↦ n_star) ∈
        PiNat.cylinder (pairStream p₁ (fun _ ↦ n_star)) M₁ := by
      refine PiNat.mem_cylinder_iff.mpr fun idx hidx ↦ ?_
      have hdiv : idx.div2 < L₁ := by rw [Nat.div2_val]; omega
      cases hbodd : idx.bodd
      · simp only [pairStream_apply, hbodd, Bool.cond_false]
        have hget : (prefixWord p₂ L₁)[idx.div2]? = (prefixWord p₁ L₁)[idx.div2]? := by
          rw [hp₂_L₁]
        rw [getElem?_prefixWord p₂ hdiv, getElem?_prefixWord p₁ hdiv] at hget
        exact Option.some.inj hget
      · simp [pairStream_apply, hbodd]
    have ht₂_j₁ : t₂ j₁ = t₁ j₁ :=
      hM₁ _ hp₂_cyl t₂ ht₂_Ψ j₁ (Nat.lt_succ_self j₁)
    have ht₂_zero : ∀ j : ℕ, t₂ j = 0 :=
      (mem_chiPi02Pi01_toMultifunction_iff.mp ht₂_chi).mp
        (frequently_zero_extendWordStream_zero (prefixWord p₁ L₁))
    exact hj₁ (ht₂_j₁ ▸ ht₂_zero j₁)
  · push Not at hex_avoid
    let nextW (τ : List ℕ) (n : ℕ) (hτ : prefixWord p₀ M₀ <+: τ) : List ℕ :=
      Classical.choose (hex_avoid τ n hτ)
    have hnextW_spec : ∀ (τ : List ℕ) (n : ℕ) (hτ : prefixWord p₀ M₀ <+: τ),
        τ <+: nextW τ n hτ ∧ n + 1 ∈ φ (nextW τ n hτ) :=
      fun τ n hτ ↦ Classical.choose_spec (hex_avoid τ n hτ)
    let wordChain : ℕ → {τ : List ℕ // prefixWord p₀ M₀ <+: τ} :=
      Nat.rec ⟨prefixWord p₀ M₀, List.prefix_rfl⟩ fun n prev ↦
        ⟨nextW prev.1 n prev.2 ++ [0],
          prev.2.trans ((hnextW_spec prev.1 n prev.2).1.trans (List.prefix_append _ _))⟩
    have hchain_succ : ∀ n : ℕ,
        (wordChain (n + 1)).1 = nextW (wordChain n).1 n (wordChain n).2 ++ [0] := fun _ ↦ rfl
    have hchain_step : ∀ n : ℕ, (wordChain n).1 <+: (wordChain (n + 1)).1 := fun n ↦
      (hnextW_spec (wordChain n).1 n (wordChain n).2).1.trans (List.prefix_append _ _)
    have hchain_len_lt : ∀ n : ℕ, (wordChain n).1.length < (wordChain (n + 1)).1.length :=
      fun n ↦ by
        have hle := (hnextW_spec (wordChain n).1 n (wordChain n).2).1.length_le
        rw [hchain_succ n, List.length_append, List.length_singleton]
        omega
    have hchain_len_ge : ∀ n : ℕ, n ≤ (wordChain n).1.length := fun n ↦ by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => have h := hchain_len_lt n; omega
    have hchain_mono : ∀ {a b : ℕ}, a ≤ b → (wordChain a).1 <+: (wordChain b).1 := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => exact List.prefix_rfl
      | succ d ih => exact ih.trans (hchain_step (a + d))
    let p_inf (i : ℕ) : ℕ :=
      (wordChain (i + 1)).1[i]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hchain_len_ge (i + 1)))
    have hp_inf_pre : ∀ n : ℕ, prefixWord p_inf (wordChain n).1.length = (wordChain n).1 :=
      fun n ↦ by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        rw [getElem_prefixWord]
        dsimp only [p_inf]
        have h1 := List.prefix_iff_getElem?.mp (hchain_mono (le_max_left n (i + 1))) i hi₂
        have h2 := List.prefix_iff_getElem?.mp (hchain_mono (le_max_right n (i + 1))) i
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (hchain_len_ge (i + 1)))
        exact Option.some.inj (h2.symm.trans h1)
    have hp_inf_freq : ∃ᶠ i in Filter.atTop, p_inf i = 0 := by
      rw [Filter.frequently_atTop]
      intro N
      let wN := nextW (wordChain N).1 N (wordChain N).2
      have hwN_ge : N ≤ wN.length :=
        (hchain_len_ge N).trans (hnextW_spec (wordChain N).1 N (wordChain N).2).1.length_le
      have hlt : wN.length < (wordChain (N + 1)).1.length := by
        rw [hchain_succ N]; simp [wN]
      have hget0 : (wordChain (N + 1)).1[wN.length]'hlt = 0 := by
        have hq : ((wordChain (N + 1)).1)[wN.length]? = some 0 := by
          rw [hchain_succ N]; simp [wN]
        exact Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hq)
      have hp_eq := hp_inf_pre (N + 1)
      have hval : (prefixWord p_inf (wordChain (N + 1)).1.length)[wN.length]? =
          ((wordChain (N + 1)).1)[wN.length]? := by rw [hp_eq]
      rw [getElem?_prefixWord p_inf hlt, List.getElem?_eq_getElem hlt, hget0] at hval
      exact ⟨wN.length, hwN_ge, Option.some.inj hval⟩
    obtain ⟨r_inf, hr_inf, _, hK_inf⟩ := hpt p_inf (by rw [chiPi02Pi01_dom]; trivial)
    have hr_inf_surj : ∀ n : ℕ, n + 1 ∈ Set.range r_inf := fun n ↦ by
      let wn := nextW (wordChain n).1 n (wordChain n).2
      have hmem_wn : n + 1 ∈ φ wn := (hnextW_spec (wordChain n).1 n (wordChain n).2).2
      have hwn_pre : wn <+: prefixWord p_inf (wordChain (n + 1)).1.length := by
        rw [hp_inf_pre (n + 1), hchain_succ n]; exact List.prefix_append wn [0]
      have hφ_pre : φ wn <+: φ (prefixWord p_inf (wordChain (n + 1)).1.length) :=
        isPrefixMonotone_iff.mp hφ_mono hwn_pre
      obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem_wn
      have hk_get : (φ (prefixWord p_inf (wordChain (n + 1)).1.length))[k]? = some (n + 1) :=
        (List.prefix_iff_getElem?.mp hφ_pre k hk_lt).trans (congrArg some hk_eq)
      obtain ⟨N', hN'⟩ := (hφ_mono.mem_evalWordMachine_iff_exists_getElem?.mp hr_inf) k
      have ha := hφ_mono.getElem?_eq_some ((prefixWord_isPrefix_iff (p := p_inf)).mpr
        (le_max_left (wordChain (n + 1)).1.length N')) hk_get
      have hb := hφ_mono.getElem?_eq_some ((prefixWord_isPrefix_iff (p := p_inf)).mpr
        (le_max_right (wordChain (n + 1)).1.length N')) hN'
      exact ⟨k, Option.some.inj (hb.symm.trans ha)⟩
    have hq₀_inf : q₀ ∈ totalChoiceNat.toMultifunction r_inf := by
      rw [mem_totalChoiceNat_toMultifunction_iff]
      rintro ⟨n, hn⟩; exact (hn (hr_inf_surj n)).elim
    obtain ⟨t_inf, ht_inf_Ψ, ht_inf_chi⟩ := hK_inf q₀ hq₀_inf
    have hp_inf_cyl : pairStream p_inf q₀ ∈ PiNat.cylinder (pairStream p₀ q₀) M₀ := by
      refine PiNat.mem_cylinder_iff.mpr fun idx hidx ↦ ?_
      have hdiv : idx.div2 < M₀ := by rw [Nat.div2_val]; omega
      cases hbodd : idx.bodd
      · simp only [pairStream_apply, hbodd, Bool.cond_false]
        have hp0_pre : prefixWord p₀ M₀ <+: prefixWord p_inf (wordChain 0).1.length := by
          rw [hp_inf_pre 0]; exact (wordChain 0).2
        have hlt0 : idx.div2 < (prefixWord p₀ M₀).length := by simpa using hdiv
        have h1 := List.prefix_iff_getElem?.mp hp0_pre idx.div2 hlt0
        have hdiv' : idx.div2 < (wordChain 0).1.length :=
          lt_of_lt_of_le hdiv (by simpa using (wordChain 0).2.length_le)
        rw [getElem?_prefixWord p_inf hdiv', getElem_prefixWord] at h1
        exact Option.some.inj h1
      · simp [pairStream_apply, hbodd]
    have ht_inf_j₀ : t_inf j₀ = t₀ j₀ :=
      hM₀ _ hp_inf_cyl t_inf ht_inf_Ψ j₀ (Nat.lt_succ_self j₀)
    have ht_inf_zero : ∀ j : ℕ, t_inf j = 0 :=
      (mem_chiPi02Pi01_toMultifunction_iff.mp ht_inf_chi).mp hp_inf_freq
    exact hj₀ (ht_inf_j₀ ▸ ht_inf_zero j₀)

/-- **Proposition 4.11** (`thm:j(id)not<=TCN`, `jump.tex:1628-1633`):
$\mathsf{tJ}(\mathrm{id}) \not\le_{\mathrm{W}} \mathsf{TC}_{\mathbb{N}}$. -/
theorem not_weihrauchReducible_totJump_idBaire_totalChoiceNat :
    ¬ WeihrauchReducible (totJump Problem.idBaire) totalChoiceNat :=
  fun h ↦ not_weihrauchReducible_chiPi02Pi01_totalChoiceNat
    (weihrauchEquiv_totJump_idBaire_chiPi02Pi01.2.trans h)

/-- $\mathsf{tJ}(\mathrm{id}) \not\le_{\mathrm{W}} \mathsf{C}_{\mathbb{N}}$ (`jump.tex:1626`). -/
theorem not_weihrauchReducible_totJump_idBaire_choiceNat :
    ¬ WeihrauchReducible (totJump Problem.idBaire) choiceNat :=
  fun h ↦ not_weihrauchReducible_totJump_idBaire_totalChoiceNat
    (h.trans (totalChoiceNat_def ▸ weihrauchReducible_totalize choiceNat))

/-- $\mathsf{C}_{\mathbb{N}} \not\le_{\mathrm{W}} \mathsf{tJ}(\mathrm{id})$ (`jump.tex:1623-1625`).
-/
theorem not_weihrauchReducible_choiceNat_totJump_idBaire :
    ¬ WeihrauchReducible choiceNat (totJump Problem.idBaire) :=
  fun h ↦ weihrauchStrictLt_idBaire_choiceNat.2
    ((isBaireCoTotal_iff_forall_weihrauchReducible_totJump.mp isBaireCoTotal_choiceNat
      (ℕ → ℕ) (ℕ → ℕ) Problem.idBaire).mp h)

end NotBelowTotalChoiceNat

section RangeExclusionBelowTotJumpId

/-- **Theorem 4.6** (`thm:id<f<tJ(id)`, `jump.tex:1478-1495`): let
$f <_{\mathrm{W}} \mathsf{tJ}(\mathrm{id})$ with Baire input space (`f.ρX = Representation.idBaire`)
and let $X := \{p \in \mathrm{dom}(f) \mid p\text{ is computable}\}$. If
$\mathrm{id} <_{\mathrm{W}} f|_X$, then there is no computational problem $h$ such that
$f \equiv_{\mathrm{W}} \mathsf{tJ}(h)$. -/
theorem not_weihrauchEquiv_totJump_of_lt_totJump_idBaire_of_computable_dom {Y U V : Type*}
    {f : Problem (ℕ → ℕ) Y} (hfX : f.ρX = Representation.idBaire)
    (hlt_top : WeihrauchStrictLt f (totJump Problem.idBaire))
    (hlt_bot : WeihrauchStrictLt Problem.idBaire
      (restrictDom f {p : ℕ → ℕ | p ∈ f.dom ∧ Computable p}))
    (h : Problem U V) : ¬ WeihrauchEquiv f (totJump h) := by
  intro heqv
  have hlt_tj : WeihrauchStrictLt (totJump h) (totJump Problem.idBaire) :=
    ⟨heqv.2.trans hlt_top.1, fun hle ↦ hlt_top.2 (hle.trans heqv.2)⟩
  have hlt_h : WeihrauchStrictLt h Problem.idBaire :=
    ⟨weihrauchReducible_totJump_iff.mp hlt_tj.1,
      fun hid ↦ hlt_tj.2 (weihrauchReducible_totJump_of_weihrauchReducible hid)⟩
  obtain ⟨A, hA_nc, heqv_hA⟩ := weihrauchStrictLt_idBaire_iff_exists_restrictDom.mp hlt_h
  let fX := restrictDom f {p : ℕ → ℕ | p ∈ f.dom ∧ Computable p}
  have hfX_le : WeihrauchReducible fX (totJump (restrictDom Problem.idBaire A)) :=
    (weihrauchReducible_restrictDom f _).trans
      (heqv.1.trans (weihrauchEquiv_totJump_of_weihrauchEquiv heqv_hA).1)
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ := weihrauchReducible_iff_pointwise.mp hfX_le
  let R : (ℕ → ℕ) →. (ℕ → ℕ) := fun p ↦
    ((PFun.id (ℕ → ℕ) p).bind fun p' ↦ (Φ p).map (pairStream p')).bind fun py ↦
      Ψ (pairStream (fstStream py) (fun _ ↦ 0))
  have hcR : IsType2Computable R :=
    (isType2Computable_comp_some Ψ hcΨ
      (isType2Computable_some_pair isType2Computable_fstStream
        (IsType2Computable.const (Computable.const 0)))).comp
      (IsType2Computable.id.pair hcΦ)
  refine hlt_bot.2 (weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mpr ⟨R, hcR, ?_⟩)
  rw [Problem.isPartialRealizer_iff]
  intro p x hxp hne
  have hxp_eq : x = p := by simpa [fX, hfX] using hxp
  subst x
  rcases hne with ⟨y₀, hy₀⟩
  obtain ⟨⟨_, hp_comp⟩, _⟩ := mem_restrictDom_toMultifunction_iff.mp hy₀
  obtain ⟨u, huΦ, u', hu'u, -, hK⟩ := hpt hxp ⟨y₀, hy₀⟩
  have hu'_eq : u' = u := by simpa using hu'u
  subst u'
  have hu_comp : Computable u := hcΦ.computable_of_mem hp_comp huΦ
  have hnv : ¬ totJumpValid (restrictDom Problem.idBaire A)
      (u 0) (u 1) (tailStream (tailStream u)) := by
    rw [totJumpValid_iff]
    rintro ⟨⟨r, hr, hr_rdom⟩, _⟩
    have htt_comp : Computable (tailStream (tailStream u)) :=
      (isType2Computable_tail2.computable_of_mem hu_comp (Part.mem_some _))
    have hr_comp : Computable r :=
      (isType2Computable_evalType2 (u 0)).computable_of_mem htt_comp hr
    have hrA : r ∈ A := by
      have htbA : (restrictDom Problem.idBaire A).toBaire = restrictDom Problem.idBaire A :=
        toBaire_eq_self (by simp) (by simp)
      rw [htbA] at hr_rdom
      rcases hr_rdom with ⟨q', hq'⟩
      exact (mem_restrictDom_toMultifunction_iff.mp hq').1
    exact (mem_noncomputableStreams_iff.mp (hA_nc hrA)) hr_comp
  have h0_mem : (fun _ : ℕ ↦ 0) ∈ (totJump (restrictDom Problem.idBaire A)).toMultifunction u :=
    mem_totJump_toMultifunction_iff.mpr fun hv ↦ (hnv hv).elim
  obtain ⟨q, hqΨ, y, hyq, hy_rel⟩ :=
    hK (by simp : (fun _ ↦ 0) ∈ (totJump _).ρY (fun _ ↦ 0)) h0_mem
  refine ⟨q, Part.mem_bind_iff.mpr ⟨pairStream p u,
    Part.mem_bind_iff.mpr ⟨p, Part.mem_some p, (Part.mem_map_iff _).mpr ⟨u, huΦ, rfl⟩⟩, ?_⟩,
    y, hyq, hy_rel⟩
  simpa only [fstStream_pairStream] using hqΨ

end RangeExclusionBelowTotJumpId

section LpoAndParallelization

private def lpoSearchItem (w : List ℕ) : Option ℕ :=
  if (evenHalf w).any (fun a ↦ decide (a ≠ 0)) then some 1
  else if (oddHalf w).any (fun a ↦ decide (a ≠ 0)) then some 0
  else none

private def lpoSearchStep (w : List ℕ) (_ : ℕ) : Option ℕ :=
  ((List.range (w.length + 1)).filterMap fun m ↦ lpoSearchItem (w.take m)).head?

private lemma isPrefixConsistent_lpoSearchStep : IsPrefixConsistent lpoSearchStep :=
  isPrefixConsistent_iff.mpr fun u v huv _ b hb ↦
    head?_filterMap_range_of_le (Nat.succ_le_succ huv.length_le)
      (fun m hm ↦ by
        rcases huv with ⟨r, rfl⟩
        rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp hm)]) hb

private lemma computable_lpoSearchStep : Computable₂ lpoSearchStep := by
  have hev : Computable fun u : List ℕ ↦ (evenHalf u).any (fun a ↦ decide (a ≠ 0)) :=
    computable_list_any computable_evenHalf
      (computable_not.comp (computable_eq.comp Computable.snd (Computable.const 0))).to₂ |>.of_eq
      fun _ ↦ by rfl
  have hod : Computable fun u : List ℕ ↦ (oddHalf u).any (fun a ↦ decide (a ≠ 0)) :=
    computable_list_any computable_oddHalf
      (computable_not.comp (computable_eq.comp Computable.snd (Computable.const 0))).to₂ |>.of_eq
      fun _ ↦ by rfl
  have hitem : Computable lpoSearchItem :=
    computable_ite_bool hev (Computable.const (some 1))
      (computable_ite_bool hod (Computable.const (some 0)) (Computable.const none))
  exact (computable_list_head?.comp
    (computable_list_filterMap
      (computable_list_range.comp (Computable.succ.comp
        (Computable.list_length.comp Computable.fst)))
      (hitem.comp (computable_list_take.comp Computable.snd
        (Computable.fst.comp Computable.fst))).to₂)).to₂

/-- $\mathrm{LPO} \le_{\mathrm{W}} \chi_{\Pi^0_2 \to \Pi^0_1}$ (`jump.tex:1504-1508`). -/
theorem weihrauchReducible_lpoProblem_chiPi02Pi01 :
    WeihrauchReducible lpoProblem chiPi02Pi01 := by
  classical
  let gForward (w : List ℕ) (n : ℕ) : ℕ :=
    if (List.range (n + 1)).any (fun k ↦ decide (w.getD k 0 ≠ 0)) then 0 else 1
  have hgF : Computable₂ gForward :=
    (computable_ite_bool
      (computable_list_any (computable_list_range.comp (Computable.succ.comp Computable.snd))
        (computable_not.comp
          (computable_eq.comp
            (computable_list_getD0.comp (Computable.fst.comp Computable.fst) Computable.snd)
            (Computable.const 0))).to₂ |>.of_eq fun _ ↦ by rfl)
      (Computable.const 0) (Computable.const 1)).to₂
  let Φ (p : ℕ → ℕ) (n : ℕ) : ℕ := gForward (prefixWord p (n + 1)) n
  have hcΦ : IsType2Computable (fun p ↦ Part.some (Φ p)) :=
    isType2Computable_bounded Computable.succ hgF fun _ _ ↦ rfl
  let Ψ : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep lpoSearchStep)
  have hcΨ : IsType2Computable Ψ :=
    IsType2Computable.of_step computable_lpoSearchStep isPrefixConsistent_lpoSearchStep
      fun _ _ ↦ isPrefixConsistent_lpoSearchStep.mem_evalWordMachine_wordMachineOfStep_iff
  refine weihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (Φ p), Ψ, hcΦ, hcΨ, fun p x hxp _ ↦ ?_⟩
  have hxp_eq : x = p := by simpa [lpoProblem_ρX] using hxp
  subst x
  have hΦ_freq : (∃ᶠ n in Filter.atTop, Φ p n = 0) ↔ ∃ k : ℕ, p k ≠ 0 := by
    rw [Filter.frequently_atTop]
    refine ⟨fun hf ↦ ?_, fun ⟨k₀, hk₀⟩ N ↦ ⟨max N k₀, le_max_left N k₀, ?_⟩⟩
    · obtain ⟨n, _, hn0⟩ := hf 0
      dsimp only [Φ, gForward] at hn0
      split_ifs at hn0 with hany
      obtain ⟨k, hk_lt, hne⟩ := List.any_eq_true.mp hany
      rw [List.mem_range] at hk_lt
      rw [getD_prefixWord p hk_lt 0] at hne
      exact ⟨k, of_decide_eq_true hne⟩
    · dsimp only [Φ, gForward]
      have hany : ((List.range (max N k₀ + 1)).any fun k ↦
          decide ((prefixWord p (max N k₀ + 1)).getD k 0 ≠ 0)) = true :=
        List.any_eq_true.mpr ⟨k₀, List.mem_range.mpr (by omega), by
          rw [getD_prefixWord p (by omega : k₀ < max N k₀ + 1) 0]; exact decide_eq_true hk₀⟩
      rw [hany]; simp
  refine ⟨Φ p, Part.mem_some _, Φ p, by simp,
    (by rw [← Multifunction.mem_dom_iff, chiPi02Pi01_toMultifunction_dom]; trivial),
    fun q v hvq hv_chi ↦ ?_⟩
  have hv_eq : v = q := by simpa using hvq
  subst v
  rw [mem_chiPi02Pi01_toMultifunction_iff, hΦ_freq] at hv_chi
  by_cases hex : ∃ k : ℕ, p k ≠ 0
  · have hq0 : ∀ n : ℕ, q n = 0 := hv_chi.mp hex
    obtain ⟨k₀, hk₀⟩ := hex
    let N := 2 * (k₀ + 1)
    have hstepN : lpoSearchStep (prefixWord (pairStream p q) N) 0 = some 1 := by
      have hmem1 : (1 : ℕ) ∈ (List.range ((prefixWord (pairStream p q) N).length + 1)).filterMap
          fun m ↦ lpoSearchItem ((prefixWord (pairStream p q) N).take m) := by
        refine List.mem_filterMap.mpr ⟨N, List.mem_range.mpr (by simp [N]), ?_⟩
        rw [take_prefixWord_of_le _ le_rfl]; dsimp only [lpoSearchItem]
        have hev_t : (evenHalf (prefixWord (pairStream p q) N)).any
            (fun a ↦ decide (a ≠ 0)) = true := by
          rw [evenHalf_prefixWord, fstStream_pairStream, show N / 2 = k₀ + 1 by simp [N]]
          exact List.any_eq_true.mpr ⟨p k₀, by
            rw [List.mem_iff_getElem]; exact ⟨k₀, by simp, by simp⟩, decide_eq_true hk₀⟩
        rw [hev_t]; simp
      cases hhead : lpoSearchStep (prefixWord (pairStream p q) N) 0 with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem1)
      | some b =>
        obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_filterMap.mp (List.mem_of_head? hhead)
        rw [length_prefixWord] at hm_lt
        rw [take_prefixWord_of_le _ (Nat.lt_succ_iff.mp (List.mem_range.mp hm_lt))] at hm_eq
        dsimp only [lpoSearchItem] at hm_eq
        split_ifs at hm_eq with hev_m hod_m
        · exact Option.some.inj hm_eq ▸ rfl
        · rw [oddHalf_prefixWord, sndStream_pairStream] at hod_m
          obtain ⟨a, ha_in, ha_ne⟩ := List.any_eq_true.mp hod_m
          obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ha_in
          rw [getElem_prefixWord, hq0 idx] at ha_ne; simp at ha_ne
    have hconst1 : (fun _ ↦ 1) ∈ Ψ (pairStream p q) :=
      isPrefixConsistent_lpoSearchStep.mem_evalWordMachine_wordMachineOfStep_iff.mpr
        fun _ ↦ ⟨N, hstepN⟩
    exact ⟨fun _ ↦ 1, hconst1, true, by rw [lpoProblem_ρY, Representation.mem_bool_iff]; simp,
      (mem_lpoProblem_toMultifunction_iff.mpr (iff_of_true rfl ⟨k₀, hk₀⟩))⟩
  · have hp0 : ∀ k : ℕ, p k = 0 := fun k ↦ by_contra fun hk ↦ hex ⟨k, hk⟩
    have hnot_q0 : ¬ ∀ n : ℕ, q n = 0 := mt hv_chi.mpr hex
    push Not at hnot_q0
    obtain ⟨n₀, hn₀⟩ := hnot_q0
    let N := 2 * (n₀ + 1)
    have hstepN : lpoSearchStep (prefixWord (pairStream p q) N) 0 = some 0 := by
      have hmem0 : (0 : ℕ) ∈ (List.range ((prefixWord (pairStream p q) N).length + 1)).filterMap
          fun m ↦ lpoSearchItem ((prefixWord (pairStream p q) N).take m) := by
        refine List.mem_filterMap.mpr ⟨N, List.mem_range.mpr (by simp [N]), ?_⟩
        rw [take_prefixWord_of_le _ le_rfl]; dsimp only [lpoSearchItem]
        have hev_f : (evenHalf (prefixWord (pairStream p q) N)).any
            (fun a ↦ decide (a ≠ 0)) = false := by
          rw [evenHalf_prefixWord, fstStream_pairStream, Bool.eq_false_iff]
          intro ht; obtain ⟨a, ha_in, ha_ne⟩ := List.any_eq_true.mp ht
          obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ha_in
          rw [getElem_prefixWord, hp0 idx] at ha_ne; simp at ha_ne
        have hod_t : (oddHalf (prefixWord (pairStream p q) N)).any
            (fun a ↦ decide (a ≠ 0)) = true := by
          rw [oddHalf_prefixWord, sndStream_pairStream, show N / 2 = n₀ + 1 by simp [N]]
          exact List.any_eq_true.mpr ⟨q n₀, by
            rw [List.mem_iff_getElem]; exact ⟨n₀, by simp, by simp⟩, decide_eq_true hn₀⟩
        rw [hev_f, hod_t]; simp
      cases hhead : lpoSearchStep (prefixWord (pairStream p q) N) 0 with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem0)
      | some b =>
        obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_filterMap.mp (List.mem_of_head? hhead)
        rw [length_prefixWord] at hm_lt
        rw [take_prefixWord_of_le _ (Nat.lt_succ_iff.mp (List.mem_range.mp hm_lt))] at hm_eq
        dsimp only [lpoSearchItem] at hm_eq
        split_ifs at hm_eq with hev_m hod_m
        · rw [evenHalf_prefixWord, fstStream_pairStream] at hev_m
          obtain ⟨a, ha_in, ha_ne⟩ := List.any_eq_true.mp hev_m
          obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ha_in
          rw [getElem_prefixWord, hp0 idx] at ha_ne; simp at ha_ne
        · exact Option.some.inj hm_eq ▸ rfl
    have hconst0 : (fun _ ↦ 0) ∈ Ψ (pairStream p q) :=
      isPrefixConsistent_lpoSearchStep.mem_evalWordMachine_wordMachineOfStep_iff.mpr
        fun _ ↦ ⟨N, hstepN⟩
    exact ⟨fun _ ↦ 0, hconst0, false, by rw [lpoProblem_ρY, Representation.mem_bool_iff]; simp,
      mem_lpoProblem_toMultifunction_iff.mpr (iff_of_false Bool.false_ne_true hex)⟩

/-- $\mathrm{LPO} \le_{\mathrm{sW}} \mathsf{C}_{\mathbb{N}}$. -/
theorem strongWeihrauchReducible_lpoProblem_choiceNat :
    StrongWeihrauchReducible lpoProblem choiceNat := by
  classical
  let bound (idx : ℕ) : ℕ := max (idx.unpair.2 + 1) idx.unpair.1
  have hbound : Computable bound :=
    computable_nat_max.comp
      (Computable.succ.comp (Computable.snd.comp Computable.unpair))
      (Computable.fst.comp Computable.unpair)
  let gStep (w : List ℕ) (idx : ℕ) : ℕ :=
    let c := idx.unpair.1
    let t := idx.unpair.2
    if c = 0 then
      if w.getD t 0 ≠ 0 then 1 else 0
    else
      let j := c - 1
      if w.getD j 0 = 0 || (List.range j).any (fun i ↦ decide (w.getD i 0 ≠ 0))
      then j + 2 else 0
  have hgStep : Computable₂ gStep := by
    have hc : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have ht : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have hj : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.1 - 1 := Computable.pred.comp hc
    have hbr0 : Computable fun wi : List ℕ × ℕ ↦ if wi.1.getD wi.2.unpair.2 0 ≠ 0 then 1 else 0 :=
      computable_ite_prop
        (computable_not.comp ((computable_eq (α := ℕ)).comp
          (computable_list_getD0.comp Computable.fst ht) (Computable.const 0)))
        (Computable.const 1) (Computable.const 0)
    have hany_j : Computable fun wi : List ℕ × ℕ ↦
        (List.range (wi.2.unpair.1 - 1)).any (fun i ↦ decide (wi.1.getD i 0 ≠ 0)) :=
      computable_list_any (computable_list_range.comp hj)
        (computable_not.comp ((computable_eq (α := ℕ)).comp
          (computable_list_getD0.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (Computable.const 0))).to₂ |>.of_eq fun _ ↦ by rfl
    have hbr1 : Computable fun wi : List ℕ × ℕ ↦
        if decide (wi.1.getD (wi.2.unpair.1 - 1) 0 = 0) ||
            (List.range (wi.2.unpair.1 - 1)).any (fun i ↦ decide (wi.1.getD i 0 ≠ 0))
        then (wi.2.unpair.1 - 1) + 2 else 0 :=
      computable_ite_bool
        (computable_or.comp
          ((computable_eq (α := ℕ)).comp (computable_list_getD0.comp Computable.fst hj)
            (Computable.const 0))
          hany_j)
        (Computable.succ.comp (Computable.succ.comp hj)) (Computable.const 0)
    exact (computable_ite_prop ((computable_eq (α := ℕ)).comp hc (Computable.const 0)) hbr0 hbr1
      ).of_eq (g := fun x : List ℕ × ℕ ↦ gStep x.1 x.2) (fun ⟨w, idx⟩ ↦ by rfl) |>.to₂
  let H (p : ℕ → ℕ) (idx : ℕ) : ℕ := gStep (prefixWord p (bound idx)) idx
  let K (q : ℕ → ℕ) : ℕ → ℕ := fun _ ↦ if q 0 = 0 then 0 else 1
  have hcK : IsType2Computable (fun q ↦ Part.some (K q)) :=
    isType2Computable_constCoord
      (computable_ite_prop ((computable_eq (α := ℕ)).comp Computable.id (Computable.const 0))
        (Computable.const 0) (Computable.const 1)) 0
  refine strongWeihrauchReducible_iff_pointwise.mpr
    ⟨fun p ↦ Part.some (H p), fun q ↦ Part.some (K q),
      isType2Computable_bounded hbound hgStep (fun _ _ ↦ rfl), hcK, fun p x hxp _ ↦ ?_⟩
  have hxp_eq : x = p := by simpa [lpoProblem_ρX] using hxp
  subst x
  have h1_iff : (1 : ℕ) ∈ Set.range (H p) ↔ ∃ t : ℕ, p t ≠ 0 := by
    refine ⟨fun ⟨idx, hidx⟩ ↦ ?_, fun ⟨t, hpt⟩ ↦ ⟨Nat.pair 0 t, ?_⟩⟩
    · dsimp only [H, gStep] at hidx
      by_cases hc0 : idx.unpair.1 = 0
      · simp only [hc0, ↓reduceIte] at hidx
        by_cases hgt : (prefixWord p (bound idx)).getD idx.unpair.2 0 ≠ 0
        · rw [getD_prefixWord p (by dsimp only [bound]; omega) 0] at hgt
          exact ⟨idx.unpair.2, hgt⟩
        · simp only [hgt, ↓reduceIte] at hidx
          cases hidx
      · simp only [hc0, ↓reduceIte] at hidx
        split_ifs at hidx; omega
    · dsimp only [H, gStep]
      simp only [Nat.unpair_pair, ↓reduceIte]
      rw [getD_prefixWord p (by dsimp only [bound]; simp) 0]
      simp [hpt]
  have hj2_iff : ∀ j : ℕ, j + 2 ∈ Set.range (H p) ↔ (p j = 0 ∨ ∃ i < j, p i ≠ 0) := fun j ↦ by
    refine ⟨fun ⟨idx, hidx⟩ ↦ ?_, fun hcond ↦ ⟨Nat.pair (j + 1) 0, ?_⟩⟩
    · dsimp only [H, gStep] at hidx
      by_cases hc0 : idx.unpair.1 = 0
      · simp only [hc0, ↓reduceIte] at hidx
        split_ifs at hidx; omega
      · simp only [hc0, ↓reduceIte] at hidx
        by_cases hdisj :
            (decide ((prefixWord p (bound idx)).getD (idx.unpair.1 - 1) 0 = 0) ||
              (List.range (idx.unpair.1 - 1)).any fun i ↦
                decide ((prefixWord p (bound idx)).getD i 0 ≠ 0)) = true
        · simp only [hdisj, ↓reduceIte] at hidx
          have hj_eq : idx.unpair.1 - 1 = j := by omega
          have hlt_b : j < bound idx := by dsimp only [bound]; omega
          rcases Bool.or_eq_true_iff.mp hdisj with hj0 | hany
          · rw [hj_eq, getD_prefixWord p hlt_b 0] at hj0
            exact .inl (of_decide_eq_true hj0)
          · rw [hj_eq] at hany
            obtain ⟨i, hi_lt, hi_ne⟩ := List.any_eq_true.mp hany
            rw [List.mem_range] at hi_lt
            rw [getD_prefixWord p (by omega : i < bound idx) 0] at hi_ne
            exact .inr ⟨i, hi_lt, of_decide_eq_true hi_ne⟩
        · simp only [hdisj] at hidx
          cases hidx
    · dsimp only [H, gStep]
      simp only [Nat.unpair_pair, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hcond_b : (decide ((prefixWord p (bound (Nat.pair (j + 1) 0))).getD j 0 = 0) ||
          (List.range j).any (fun i ↦
            decide ((prefixWord p (bound (Nat.pair (j + 1) 0))).getD i 0 ≠ 0))) = true := by
        have hlt_b : j < bound (Nat.pair (j + 1) 0) := by
          dsimp only [bound]; simp
        rcases hcond with hj0 | ⟨i, hij, hi_ne⟩
        · rw [getD_prefixWord p hlt_b 0, hj0]; simp
        · refine Bool.or_eq_true_iff.mpr (.inr ?_)
          exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hij, by
            rw [getD_prefixWord p (by omega) 0]; exact decide_eq_true hi_ne⟩
      rw [hcond_b]; simp
  have hH_dom : H p ∈ choiceNat.dom := by
    rw [mem_choiceNat_dom_iff]
    by_cases hex : ∃ t : ℕ, p t ≠ 0
    · let j₀ := Nat.find hex
      refine ⟨j₀ + 1, fun hmem ↦ ?_⟩
      rcases (hj2_iff j₀).mp hmem with hj0 | ⟨i, hij, hi_ne⟩
      · exact Nat.find_spec hex hj0
      · exact Nat.find_min hex hij hi_ne
    · exact ⟨0, mt h1_iff.mp hex⟩
  refine ⟨H p, Part.mem_some _, H p, by simp,
    (by rwa [← Multifunction.mem_dom_iff, ← Problem.dom_eq]), fun q v hvq hv_cn ↦ ?_⟩
  have hv_eq : v = q := by simpa using hvq
  subst v
  rw [mem_choiceNat_toMultifunction_iff] at hv_cn
  by_cases hq0 : q 0 = 0
  · have hno_ex : ¬ ∃ t : ℕ, p t ≠ 0 := fun hex ↦ hv_cn (by rw [hq0]; exact h1_iff.mpr hex)
    exact ⟨K q, Part.mem_some _, false,
      by rw [lpoProblem_ρY, Representation.mem_bool_iff]; simp [K, hq0],
      mem_lpoProblem_toMultifunction_iff.mpr (iff_of_false Bool.false_ne_true hno_ex)⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hq0
    have hex : ∃ t : ℕ, p t ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hv_cn (by rw [hj]; exact (hj2_iff j).mpr (.inl (hno j)))
    exact ⟨K q, Part.mem_some _, true,
      by rw [lpoProblem_ρY, Representation.mem_bool_iff]; simp [K, hq0],
      mem_lpoProblem_toMultifunction_iff.mpr (iff_of_true rfl hex)⟩

/-- **Theorem 4.7, Part 1** (`thm:LPO<=J(id)`, `jump.tex:1498, 1504-1508`):
$\mathrm{LPO} <_{\mathrm{W}} \mathsf{tJ}(\mathrm{id})$. -/
theorem weihrauchStrictLt_lpoProblem_totJump_idBaire :
    WeihrauchStrictLt lpoProblem (totJump Problem.idBaire) := by
  refine ⟨weihrauchReducible_lpoProblem_chiPi02Pi01.trans
    weihrauchEquiv_totJump_idBaire_chiPi02Pi01.2, fun hle ↦ ?_⟩
  exact not_weihrauchReducible_totJump_idBaire_totalChoiceNat
    (hle.trans (strongWeihrauchReducible_lpoProblem_choiceNat.weihrauchReducible.trans
      (totalChoiceNat_def ▸ weihrauchReducible_totalize choiceNat)))

/-- $\chi_{\Pi^0_2 \to \Pi^0_1} \le_{\mathrm{sW}} \lim$ (`jump.tex:1516-1521`). -/
theorem strongWeihrauchReducible_chiPi02Pi01_lim :
    StrongWeihrauchReducible chiPi02Pi01 Problem.lim := by
  let bound (idx : ℕ) : ℕ := idx.unpair.1 + 1
  have hbound : Computable bound :=
    Computable.succ.comp (Computable.fst.comp Computable.unpair)
  let gLim (w : List ℕ) (idx : ℕ) : ℕ :=
    let n := idx.unpair.1
    let m := idx.unpair.2
    if (List.range (n + 1)).any (fun j ↦ decide (m ≤ j ∧ w.getD j 0 = 0)) then 0 else 1
  have hgLim : Computable₂ gLim := by
    have hn : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hm : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have hany : Computable fun wi : List ℕ × ℕ ↦
        (List.range (wi.2.unpair.1 + 1)).any
          (fun j ↦ decide (wi.2.unpair.2 ≤ j ∧ wi.1.getD j 0 = 0)) :=
      computable_list_any (computable_list_range.comp (Computable.succ.comp hn))
        (computable_and.comp
          (computable_nat_le.comp (hm.comp Computable.fst) Computable.snd)
          ((computable_eq (α := ℕ)).comp
            (computable_list_getD0.comp (Computable.fst.comp Computable.fst) Computable.snd)
            (Computable.const 0))).to₂ |>.of_eq fun _ ↦
        congrArg _ (funext fun j ↦ by simp [Bool.decide_and])
    exact (computable_ite_bool hany (Computable.const 0) (Computable.const 1)).to₂
  let Φ (p : ℕ → ℕ) (idx : ℕ) : ℕ := gLim (prefixWord p (bound idx)) idx
  refine strong_baire_of_total chiPi02Pi01_ρX chiPi02Pi01_ρY Problem.lim_ρX Problem.lim_ρY
    (isType2Computable_bounded hbound hgLim fun _ _ ↦ rfl) IsType2Computable.id
    fun p _ ↦ ?_
  classical
  let qLim (m : ℕ) : ℕ := if ∃ j ≥ m, p j = 0 then 0 else 1
  have hconv : qLim ∈ Problem.lim.toMultifunction (Φ p) := by
    rw [Problem.lim_toMultifunction, Weihrauch.mem_limMulti_iff, tendsto_pi_nhds]
    intro m
    rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop]
    by_cases hex : ∃ j ≥ m, p j = 0
    · rcases hex with ⟨j₀, hmj₀, hpj₀⟩
      have hex' : ∃ j ≥ m, p j = 0 := ⟨j₀, hmj₀, hpj₀⟩
      refine ⟨j₀, fun n hn ↦ ?_⟩
      simp only [← untupleStream_eq_unpairSeq, untupleStream_apply, Φ, gLim, bound,
        Nat.unpair_pair, qLim, hex', ↓reduceIte]
      have hany : ((List.range (n + 1)).any fun j ↦
          decide (m ≤ j ∧ (prefixWord p (n + 1)).getD j 0 = 0)) = true :=
        List.any_eq_true.mpr ⟨j₀, List.mem_range.mpr (by omega), by
          rw [getD_prefixWord p (by omega : j₀ < n + 1) 0]; simp [hmj₀, hpj₀]⟩
      rw [hany]; simp
    · refine ⟨0, fun n _ ↦ ?_⟩
      simp only [← untupleStream_eq_unpairSeq, untupleStream_apply, Φ, gLim, bound,
        Nat.unpair_pair, qLim, hex, ↓reduceIte]
      have hany : ((List.range (n + 1)).any fun j ↦
          decide (m ≤ j ∧ (prefixWord p (n + 1)).getD j 0 = 0)) = false := by
        rw [Bool.eq_false_iff]; intro ht
        obtain ⟨j, hj_lt, hj_ok⟩ := List.any_eq_true.mp ht
        rw [List.mem_range] at hj_lt
        have hj_and := of_decide_eq_true hj_ok
        rw [getD_prefixWord p hj_lt 0] at hj_and
        exact hex ⟨j, hj_and.1, hj_and.2⟩
      rw [hany]; simp
  refine ⟨⟨qLim, hconv⟩, fun q hq ↦ ?_⟩
  have hq_eq : q = qLim := by
    rw [Problem.lim_toMultifunction, Weihrauch.mem_limMulti_iff] at hq hconv
    exact tendsto_nhds_unique hq hconv
  subst q
  rw [mem_chiPi02Pi01_toMultifunction_iff, Filter.frequently_atTop]
  refine ⟨fun hf m ↦ ?_, fun hall m ↦ ?_⟩
  · simp [qLim, hf m]
  · have hm0 := hall m; dsimp only [qLim] at hm0
    split_ifs at hm0 with hex
    exact hex

/-- **Theorem 4.7, Part 3** (`thm:LPO<=J(id)`, `jump.tex:1499, 1510-1521`):
$\widehat{\mathsf{tJ}(\mathrm{id})} \equiv_{\mathrm{W}} \lim$. -/
theorem weihrauchEquiv_parallelize_totJump_idBaire_lim :
    WeihrauchEquiv (totJump Problem.idBaire).infParallel Problem.lim := by
  refine ⟨?_, strongWeihrauchEquiv_lim_parallelize_lpoProblem.1.weihrauchReducible.trans
    weihrauchStrictLt_lpoProblem_totJump_idBaire.1.parallelize⟩
  have h1 : WeihrauchReducible (totJump Problem.idBaire) limProblem :=
    weihrauchEquiv_totJump_idBaire_chiPi02Pi01.1.trans
      (strongWeihrauchReducible_chiPi02Pi01_lim.weihrauchReducible.trans
        strongWeihrauchEquiv_lim_limProblem.1.weihrauchReducible)
  exact h1.parallelize.trans
    (strongWeihrauchReducible_parallelize_lim_lim.weihrauchReducible.trans
      strongWeihrauchEquiv_lim_limProblem.2.weihrauchReducible)

private lemma not_weihrauchReducible_lim_chiPi02Pi01 :
    ¬ WeihrauchReducible limProblem chiPi02Pi01 := by
  classical
  intro hred
  obtain ⟨_, K, _, hcK, hpt⟩ := weihrauchReducible_iff_pointwise.mp hred
  obtain ⟨A, -, hA_not_comp, a, ha_comp, -, ha_range⟩ :=
    exists_computable_injective_not_computablePred_range
  let ps : ℕ → ℕ → ℕ := fun k e ↦ ((List.range (k + 1)).any fun j ↦ decide (a j = e)).toNat
  have hps_comp : Computable₂ ps := by
    have htest : Computable fun q : (ℕ × ℕ) × ℕ ↦ decide (a q.2 = q.1.2) :=
      computable_eq.comp (ha_comp.comp Computable.snd) (Computable.snd.comp Computable.fst)
    exact (computable_bool_toNat.comp
      (computable_list_any (computable_list_range.comp (Computable.succ.comp Computable.fst))
        htest.to₂)).to₂
  let p : ℕ → ℕ := tupleStream ps
  have hp_comp : Computable p := computable_tupleStream hps_comp
  have hps_mem : ps ∈ limProblem.ρX p := by
    rw [limProblem_ρX, Representation.mem_seqRep_iff]; intro k; simp [p]
  let qA : ℕ → ℕ := fun e ↦ (decide (e ∈ A)).toNat
  have hqA_lim : qA ∈ limProblem.toMultifunction ps := by
    rw [mem_limProblem_toMultifunction_iff_forall_exists]; intro e
    by_cases he : e ∈ A
    · obtain ⟨j₀, hj₀⟩ : e ∈ Set.range a := ha_range ▸ he
      refine ⟨j₀, fun k hk ↦ ?_⟩
      have hany : ((List.range (k + 1)).any fun j ↦ decide (a j = e)) = true :=
        List.any_eq_true.mpr ⟨j₀, List.mem_range.mpr (by omega), decide_eq_true hj₀⟩
      simp [ps, qA, he, hany]
    · refine ⟨0, fun k _ ↦ ?_⟩
      have hany : ((List.range (k + 1)).any fun j ↦ decide (a j = e)) = false :=
        Bool.eq_false_iff.mpr fun htrue ↦
          let ⟨j, _, hje⟩ := List.any_eq_true.mp htrue
          he (ha_range ▸ ⟨j, of_decide_eq_true hje⟩)
      simp [ps, qA, he, hany]
  obtain ⟨u', _, u, hu, -, hK⟩ := hpt hps_mem ⟨qA, hqA_lim⟩
  have hu_eq : u = u' := by simpa using hu
  subst hu_eq
  let r : ℕ → ℕ := if ∃ᶠ n in Filter.atTop, u n = 0 then fun _ ↦ 0 else fun _ ↦ 1
  have hr_comp : Computable r := by
    by_cases hf : ∃ᶠ n in Filter.atTop, u n = 0 <;> simp only [r, hf, ↓reduceIte]
    · exact Computable.const 0
    · exact Computable.const 1
  have hr_chi : r ∈ chiPi02Pi01.toMultifunction u := by
    rw [mem_chiPi02Pi01_toMultifunction_iff]
    by_cases hf : ∃ᶠ n in Filter.atTop, u n = 0 <;> simp [r, hf]
  obtain ⟨q, hq, y, hyq, hy_rel⟩ := hK (by simp : r ∈ chiPi02Pi01.ρY r) hr_chi
  have hy_eq_q : y = q := by simpa using hyq
  have hy_eq_qA : y = qA :=
    tendsto_nhds_unique (mem_limProblem_toMultifunction_iff.mp hy_rel)
      (mem_limProblem_toMultifunction_iff.mp hqA_lim)
  have hqA_comp : Computable qA :=
    hy_eq_qA ▸ hy_eq_q ▸ hcK.computable_of_mem (computable_pairStream hp_comp hr_comp) hq
  refine hA_not_comp ((Computable.computablePred
    (computable_eq.comp hqA_comp (Computable.const 1))).of_eq fun e ↦ ?_)
  by_cases he : e ∈ A <;> simp [qA, he]

/-- **Theorem 4.7, Part 2** (`thm:LPO<=J(id)`, `jump.tex:1498-1499, 1523-1525`):
$\mathsf{tJ}(\mathrm{id}) <_{\mathrm{W}} \widehat{\mathsf{tJ}(\mathrm{id})}$. -/
theorem weihrauchStrictLt_totJump_idBaire_parallelize :
    WeihrauchStrictLt (totJump Problem.idBaire) (totJump Problem.idBaire).infParallel := by
  refine ⟨weihrauchReducible_parallelize _, fun hle ↦ not_weihrauchReducible_lim_chiPi02Pi01 ?_⟩
  exact strongWeihrauchEquiv_lim_limProblem.2.weihrauchReducible.trans
    (weihrauchEquiv_parallelize_totJump_idBaire_lim.2.trans
      (hle.trans weihrauchEquiv_totJump_idBaire_chiPi02Pi01.1))

/-- **Corollary 4.8(1)** (`cor:DIS_notin_ran(tJ)`, `jump.tex:1529-1531`): $\mathsf{DIS}$ is not
Weihrauch equivalent to `totJump h` for any computational problem `h`. -/
theorem not_weihrauchEquiv_disProblem_totJump {X Y : Type*} (h : Problem X Y) :
    ¬ WeihrauchEquiv disProblem (totJump h) := by
  have hlt_top : WeihrauchStrictLt disProblem (totJump Problem.idBaire) :=
    ⟨weihrauchReducible_disProblem_lpoProblem.trans weihrauchStrictLt_lpoProblem_totJump_idBaire.1,
      fun hle ↦ weihrauchStrictLt_lpoProblem_totJump_idBaire.2
        (hle.trans weihrauchReducible_disProblem_lpoProblem)⟩
  have h0_mem : (fun _ : ℕ ↦ 0) ∈
      (restrictDom disProblem {p : ℕ → ℕ | p ∈ disProblem.dom ∧ Computable p}).realizerDom := by
    rw [Problem.mem_realizerDom_iff]
    obtain ⟨q₀, hq₀⟩ : (disProblem.toMultifunction (fun _ ↦ 0)).Nonempty := by
      rw [← Multifunction.mem_dom_iff, disProblem_toMultifunction_dom]; trivial
    exact ⟨fun _ ↦ 0, by simp, q₀, mem_restrictDom_toMultifunction_iff.mpr
      ⟨⟨by rw [disProblem_dom]; trivial, Computable.const 0⟩, hq₀⟩⟩
  have hlt_bot : WeihrauchStrictLt Problem.idBaire
      (restrictDom disProblem {p : ℕ → ℕ | p ∈ disProblem.dom ∧ Computable p}) := by
    refine ⟨weihrauchReducible_idBaire_of_mem_realizerDom h0_mem (Computable.const 0),
      fun hred ↦ ?_⟩
    obtain ⟨R, hcR, hR⟩ := weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mp hred
    obtain ⟨e, he⟩ := exists_evalType2_eq hcR
    obtain ⟨q₀, hq₀⟩ : (disProblem.toMultifunction (fun _ ↦ e)).Nonempty := by
      rw [← Multifunction.mem_dom_iff, disProblem_toMultifunction_dom]; trivial
    have hne : ((restrictDom disProblem
        {p : ℕ → ℕ | p ∈ disProblem.dom ∧ Computable p}).toMultifunction (fun _ ↦ e)).Nonempty :=
      ⟨q₀, mem_restrictDom_toMultifunction_iff.mpr
        ⟨⟨by rw [disProblem_dom]; trivial, Computable.const e⟩, hq₀⟩⟩
    obtain ⟨q, hqR, y, hyq, hy_rel⟩ :=
      Problem.isPartialRealizer_iff.mp hR (p := fun _ ↦ e) (x := fun _ ↦ e) (by simp) hne
    have hy_eq : y = q := by simpa using hyq
    subst hy_eq
    have hq_dis := mem_disProblem_toMultifunction_iff.mp
      (mem_restrictDom_toMultifunction_iff.mp hy_rel).2
    exact hq_dis (by simpa [univType2_def, tailStream_def, he] using hqR)
  exact not_weihrauchEquiv_totJump_of_lt_totJump_idBaire_of_computable_dom
    disProblem_ρX hlt_top hlt_bot h

/-- **Corollary 4.8(2)** (`cor:DIS_notin_ran(tJ)`, `jump.tex:1529-1531`): $\mathrm{LPO}$ is not
Weihrauch equivalent to `totJump h` for any computational problem `h`. -/
theorem not_weihrauchEquiv_lpoProblem_totJump {X Y : Type*} (h : Problem X Y) :
    ¬ WeihrauchEquiv lpoProblem (totJump h) := by
  have hdom_lpo : lpoProblem.dom = Set.univ := by
    classical
    ext p; simp only [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def, Set.mem_univ,
      iff_true]
    exact ⟨decide (∃ n : ℕ, p n ≠ 0), by rw [mem_lpoProblem_toMultifunction_iff, decide_eq_true_eq]⟩
  have h0_mem : (fun _ : ℕ ↦ 0) ∈
      (restrictDom lpoProblem {p : ℕ → ℕ | p ∈ lpoProblem.dom ∧ Computable p}).realizerDom := by
    rw [Problem.mem_realizerDom_iff]
    exact ⟨fun _ ↦ 0, by simp [lpoProblem_ρX], false, mem_restrictDom_toMultifunction_iff.mpr
      ⟨⟨by rw [hdom_lpo]; trivial, Computable.const 0⟩, by simp⟩⟩
  have hlt_bot : WeihrauchStrictLt Problem.idBaire
      (restrictDom lpoProblem {p : ℕ → ℕ | p ∈ lpoProblem.dom ∧ Computable p}) := by
    refine ⟨weihrauchReducible_idBaire_of_mem_realizerDom h0_mem (Computable.const 0),
      fun hred ↦ ?_⟩
    obtain ⟨R, hcR, hR⟩ := weihrauchReducible_idBaire_iff_exists_isPartialRealizer.mp hred
    let z₀ : ℕ → ℕ := fun _ ↦ 0
    have hz₀_ne : ((restrictDom lpoProblem
        {p : ℕ → ℕ | p ∈ lpoProblem.dom ∧ Computable p}).toMultifunction z₀).Nonempty :=
      ⟨false, mem_restrictDom_toMultifunction_iff.mpr
        ⟨⟨by rw [hdom_lpo]; trivial, Computable.const 0⟩, by simp [z₀]⟩⟩
    obtain ⟨q₀, hq₀, b₀, hb₀_q, hb₀_rel⟩ :=
      Problem.isPartialRealizer_iff.mp hR (p := z₀) (x := z₀) (by simp [lpoProblem_ρX]) hz₀_ne
    have hb₀_f : b₀ = false := by
      have hm := (mem_restrictDom_toMultifunction_iff.mp hb₀_rel).2
      rw [mem_lpoProblem_toMultifunction_iff] at hm
      cases b₀
      · rfl
      · obtain ⟨k, hk⟩ := hm.mp rfl; simp [z₀] at hk
    subst hb₀_f
    have hq₀_0 : q₀ 0 = 0 := by
      rw [restrictDom_ρY, lpoProblem_ρY, Representation.mem_bool_iff] at hb₀_q
      rcases hb₀_q with ⟨_, h0⟩ | ⟨h, _⟩
      · exact h0
      · cases h
    obtain ⟨M, hM⟩ := hcR.isType2Continuous.exists_cylinder_eq_of_mem hq₀ 1
    let p₁ : ℕ → ℕ := fun n ↦ if n = M then 1 else 0
    have hp₁_comp : Computable p₁ :=
      computable_ite_prop (computable_eq.comp Computable.id (Computable.const M))
        (Computable.const 1) (Computable.const 0)
    have hp₁_ne : ((restrictDom lpoProblem
        {p : ℕ → ℕ | p ∈ lpoProblem.dom ∧ Computable p}).toMultifunction p₁).Nonempty :=
      ⟨true, mem_restrictDom_toMultifunction_iff.mpr
        ⟨⟨by rw [hdom_lpo]; trivial, hp₁_comp⟩,
          mem_lpoProblem_toMultifunction_iff.mpr (iff_of_true rfl ⟨M, by simp [p₁]⟩)⟩⟩
    obtain ⟨q₁, hq₁, b₁, hb₁_q, hb₁_rel⟩ :=
      Problem.isPartialRealizer_iff.mp hR (p := p₁) (x := p₁) (by simp [lpoProblem_ρX]) hp₁_ne
    have hp₁_cyl : p₁ ∈ PiNat.cylinder z₀ M := PiNat.mem_cylinder_iff.mpr fun j hj ↦ by
      simp [p₁, z₀, show j ≠ M by omega]
    have hq₁_0 : q₁ 0 = 0 := (hM p₁ hp₁_cyl q₁ hq₁ 0 Nat.zero_lt_one).trans hq₀_0
    have hb₁_f : b₁ = false := by
      rw [restrictDom_ρY, lpoProblem_ρY, Representation.mem_bool_iff] at hb₁_q
      rcases hb₁_q with ⟨hf, _⟩ | ⟨_, h1⟩
      · exact hf
      · omega
    subst hb₁_f
    have hm₁ := (mem_restrictDom_toMultifunction_iff.mp hb₁_rel).2
    rw [mem_lpoProblem_toMultifunction_iff] at hm₁
    have hno : ¬ ∃ n : ℕ, p₁ n ≠ 0 := mt hm₁.mpr Bool.false_ne_true
    exact hno ⟨M, by simp [p₁]⟩
  exact not_weihrauchEquiv_totJump_of_lt_totJump_idBaire_of_computable_dom
    lpoProblem_ρX weihrauchStrictLt_lpoProblem_totJump_idBaire hlt_bot h

/-- **Corollary 4.8** (degree form): neither `disProblem.degree` nor `lpoProblem.degree` belongs to
`Set.range totJumpDegree`. -/
theorem disProblem_and_lpoProblem_degree_notMem_range_totJumpDegree :
    disProblem.degree ∉ Set.range totJumpDegree ∧ lpoProblem.degree ∉ Set.range totJumpDegree := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩
    obtain ⟨h, rfl⟩ : ∃ h : Problem (ℕ → ℕ) (ℕ → ℕ), h.degree = d :=
      Quotient.inductionOn' d fun f ↦
        ⟨f, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire f).symm⟩
    rw [totJumpDegree_degree] at hd
    exact not_weihrauchEquiv_disProblem_totJump h (Problem.degree_eq_degree_iff.mp hd.symm)
  · rintro ⟨d, hd⟩
    obtain ⟨h, rfl⟩ : ∃ h : Problem (ℕ → ℕ) (ℕ → ℕ), h.degree = d :=
      Quotient.inductionOn' d fun f ↦
        ⟨f, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire f).symm⟩
    rw [totJumpDegree_degree] at hd
    exact not_weihrauchEquiv_lpoProblem_totJump h (Problem.degree_eq_degree_iff.mp hd.symm)

/-- **Corollary 4.9** (`thm:j_not_onto_total_join-irred`, `jump.tex:1535-1537`): `totJump` is not
surjective onto the class of total (`f.dom = Set.univ`), non-Baire-co-total, join-irreducible
Baire-space problems (and Weihrauch degrees), witnessed by `disProblem`. -/
theorem exists_total_not_isBaireCoTotal_joinIrreducible_notMem_range_totJump :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ),
      f.ρX = Representation.idBaire ∧ f.ρY = Representation.idBaire ∧
      f.dom = Set.univ ∧ ¬ IsBaireCoTotal f ∧ IsJoinIrreducibleProblem f ∧
      IsJoinIrreducibleDegree f.degree ∧ f.degree ∉ Set.range totJumpDegree ∧
      ∀ (U V : Type) (h : Problem U V), ¬ WeihrauchEquiv f (totJump h) :=
  ⟨disProblem, disProblem_ρX, disProblem_ρY, disProblem_dom, not_isBaireCoTotal_disProblem,
    isJoinIrreducibleProblem_disProblem, isJoinIrreducibleDegree_disProblem,
    disProblem_and_lpoProblem_degree_notMem_range_totJumpDegree.1,
    fun _ _ h ↦ not_weihrauchEquiv_disProblem_totJump h⟩

end LpoAndParallelization

end Papers.arxiv_2402_13163
