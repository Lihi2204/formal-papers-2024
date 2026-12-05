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

public import Papers.arxiv_2402_13163.MonotoneTailProblem

/-!
# Finite Iterates of the Totalizing Jump on `Problem.idBaire`

This module proves the inductive step $\mathsf{tJ}(g_n) \equiv_{\mathrm{W}} g_{n+1}$ and
Theorem 4.5 ($\mathsf{tJ}^n(\mathrm{id}) \equiv_{\mathrm{W}} g_n$ for all $n > 0$) of Andrews,
Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees*
(`arXiv:2402.13163v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_13163.weihrauchReducible_totJump_monotoneTailProblem`,
  `Papers.arxiv_2402_13163.weihrauchReducible_monotoneTailProblem_succ_totJump`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_monotoneTailProblem`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJumpIter_idBaire_monotoneTailProblem`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 4, Theorem 4.5,
  lines 1360–1472).

## Formalization Notes

- Proof-level note on `jump.tex:1455-1457` (Theorem 4.5, backward map $\Psi$ of
  $g_{n+1} \le_{\mathrm{W}} \mathsf{tJ}(g_n)$): the prose defines $\Psi(p, z)(j+1) := p(z(j+1))$
  locally whenever $p(z(j)) \le p(z(j+1)) \le n$ and $z(j+1) > z(j)$, and $n + 1$ otherwise. When
  $A^p_{n+1} = \emptyset$ (`totJump` outputs all of $\mathbb{N}^\mathbb{N}$), a non-strictly-
  increasing stream such as $z = (0, 0, 1, 2, \dots)$ on an initial run of zeroes can resume valid
  local steps after outputting $n + 1$, violating monotonicity. Latching the $n + 1$ fallback once
  any prefix violation occurs makes $\Psi(p, z)$ monotone and eventually equal to $n + 1$ on every
  $z \in \mathbb{N}^\mathbb{N}$ without altering Theorem 4.5's statement.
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

private lemma isType2Computable_prependTag_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p ↦ Part.some (prependTag (p c) (g p))) := by
  have hstep : IsType2Computable (fun u : ℕ → ℕ ↦ Part.some (prependTag (u 0) (sndStream u))) := by
    let gStep : List ℕ → ℕ → ℕ := fun w i ↦
      if i = 0 then w.getD 0 0 else w.getD (2 * (i - 1) + 1) 0
    have hgStep : Computable₂ gStep :=
      (computable_ite_prop ((computable_eq (α := ℕ)).comp Computable.snd (Computable.const 0))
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

private def evenSubword (w : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun j ↦ w.getD (2 * j) 0

private def oddSubword (w : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun j ↦ w.getD (2 * j + 1) 0

private lemma computable_evenSubword : Computable₂ evenSubword :=
  (Computable.list_map (computable_list_range.comp Computable.snd)
    (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
      (computable_nat_mul.comp (Computable.const 2) Computable.snd)).to₂).to₂

private lemma computable_oddSubword : Computable₂ oddSubword :=
  (Computable.list_map (computable_list_range.comp Computable.snd)
    (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
      (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
        Computable.snd))).to₂).to₂

private lemma oddSubword_prefix {u v : List ℕ} (huv : u <+: v) {k : ℕ}
    (hk : 2 * k ≤ u.length) : oddSubword v k = oddSubword u k := by
  rcases huv with ⟨t, rfl⟩
  refine List.map_congr_left fun j hj ↦ ?_
  have hj' := List.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 2 * j + 1 < u.length)]

private lemma evenSubword_prefixWord (pq : ℕ → ℕ) {n k : ℕ} (hk : 2 * k ≤ n) :
    evenSubword (prefixWord pq n) k = prefixWord (fstStream pq) k := by
  refine List.ext_getElem (by simp [evenSubword]) fun j hj₁ _ ↦ ?_
  simp only [evenSubword, List.length_map, List.length_range] at hj₁
  simp only [evenSubword, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j < n) 0]
  simp

private lemma oddSubword_prefixWord (pq : ℕ → ℕ) {n k : ℕ} (hk : 2 * k ≤ n) :
    oddSubword (prefixWord pq n) k = prefixWord (sndStream pq) k := by
  refine List.ext_getElem (by simp [oddSubword]) fun j hj₁ _ ↦ ?_
  simp only [oddSubword, List.length_map, List.length_range] at hj₁
  simp only [oddSubword, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j + 1 < n) 0]
  simp

end Helpers

section InductiveForward

private def tupleOfCode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cs => cs.unpair.1 :: tupleOfCode k cs.unpair.2

private lemma computable_tupleOfCode (k : ℕ) : Computable (tupleOfCode k) := by
  induction k with
  | zero => exact Computable.const ([] : List ℕ)
  | succ k ih =>
    exact Computable.list_cons.comp
      (Computable.fst.comp Computable.unpair)
      (ih.comp (Computable.snd.comp Computable.unpair))

private lemma exists_tupleOfCode_eq :
    ∀ {k : ℕ} (l : List ℕ), l.length = k → ∃ cs : ℕ, tupleOfCode k cs = l
  | 0, [], _ => ⟨0, rfl⟩
  | k + 1, a :: l, hl => by
    obtain ⟨cs', hcs'⟩ := exists_tupleOfCode_eq l (Nat.succ.inj hl)
    exact ⟨Nat.pair a cs', by simp [tupleOfCode, hcs']⟩

private def interleaveAt (u v : List ℕ) (L : ℕ) : List ℕ :=
  (List.range (2 * L)).map fun j ↦ if j % 2 = 0 then u.getD (j / 2) 0 else v.getD (j / 2) 0

private lemma computable_interleaveAt :
    Computable fun x : (List ℕ × List ℕ) × ℕ ↦ interleaveAt x.1.1 x.1.2 x.2 :=
  Computable.list_map
    (computable_list_range.comp (computable_nat_mul.comp (Computable.const 2) Computable.snd))
    (computable_ite_prop
      ((computable_eq (α := ℕ)).comp (computable_nat_mod.comp Computable.snd (Computable.const 2))
        (Computable.const 0))
      (computable_list_getD0.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (computable_nat_div.comp Computable.snd (Computable.const 2)))
      (computable_list_getD0.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (computable_nat_div.comp Computable.snd (Computable.const 2)))).to₂

private lemma interleaveAt_prefixWord (p q : ℕ → ℕ) (L : ℕ) :
    interleaveAt (prefixWord p L) ((List.range L).map (fun j ↦ q j)) L =
      prefixWord (pairStream p q) (2 * L) := by
  refine List.ext_getElem (by simp [interleaveAt]) fun j hj₁ _ ↦ ?_
  simp only [interleaveAt, List.length_map, List.length_range] at hj₁
  simp only [interleaveAt, List.getElem_map, List.getElem_range, getElem_prefixWord]
  rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
  · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d := ⟨j / 2, by omega⟩
    simp only [show 2 * d % 2 = 0 by omega, ↓reduceIte, show 2 * d / 2 = d by omega,
      getD_prefixWord p (by omega : d < L) 0, pairStream_two_mul]
  · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d + 1 := ⟨j / 2, by omega⟩
    have hd : d < L := by omega
    simp only [show (2 * d + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
      show (2 * d + 1) / 2 = d by omega, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hd, Option.map_some, Option.getD_some,
      pairStream_two_mul_add_one]

private def branchStageCore (n k : ℕ) (W : List ℕ) (a : ℕ) (outE outI : List ℕ) : Bool :=
  let c1 := decide (2 ≤ W.length) && decide (a < outE.length)
  let c2 :=
    if k < n then
      (List.range outE.length).any (fun j ↦ decide (a ≤ j) && decide (outE.getD j 0 = k))
    else
      (List.range outE.length).any (fun j ↦ decide (a ≤ j) && decide (n ≤ outE.getD j 0))
  let c3 := decide (a.unpair.2 < outI.length)
  c1 && (c2 && c3)

private lemma computable_branchStageCore (n k : ℕ) :
    Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦
      branchStageCore n k x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hW : Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦ x.1.1 :=
    Computable.fst.comp Computable.fst
  have ha : Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦ x.1.2 :=
    Computable.snd.comp Computable.fst
  have houtE : Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦ x.2.1 :=
    Computable.fst.comp Computable.snd
  have houtI : Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦ x.2.2 :=
    Computable.snd.comp Computable.snd
  have hc1 : Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦
      decide (2 ≤ x.1.1.length) && decide (x.1.2 < x.2.1.length) :=
    computable_and.comp
      (computable_nat_le.comp (Computable.const 2) (Computable.list_length.comp hW))
      (computable_nat_lt.comp ha (Computable.list_length.comp houtE))
  have hc2_lt : Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦
      (List.range x.2.1.length).any
        fun j ↦ decide (x.1.2 ≤ j) && decide (x.2.1.getD j 0 = k) :=
    computable_list_any (computable_list_range.comp (Computable.list_length.comp houtE))
      (computable_and.comp
        (computable_nat_le.comp (ha.comp Computable.fst) Computable.snd)
        ((computable_eq (α := ℕ)).comp
          (computable_list_getD0.comp (houtE.comp Computable.fst) Computable.snd)
          (Computable.const k))).to₂
  have hc2_ge : Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦
      (List.range x.2.1.length).any
        fun j ↦ decide (x.1.2 ≤ j) && decide (n ≤ x.2.1.getD j 0) :=
    computable_list_any (computable_list_range.comp (Computable.list_length.comp houtE))
      (computable_and.comp
        (computable_nat_le.comp (ha.comp Computable.fst) Computable.snd)
        (computable_nat_le.comp (Computable.const n)
          (computable_list_getD0.comp (houtE.comp Computable.fst) Computable.snd))).to₂
  have hc3 : Computable fun x : (List ℕ × ℕ) × (List ℕ × List ℕ) ↦
      decide (x.1.2.unpair.2 < x.2.2.length) :=
    computable_nat_lt.comp (Computable.snd.comp (Computable.unpair.comp ha))
      (Computable.list_length.comp houtI)
  by_cases hkn : k < n
  · exact (computable_and.comp hc1 (computable_and.comp hc2_lt hc3)).of_eq
      fun ⟨⟨W, a⟩, ⟨outE, outI⟩⟩ ↦ by
        dsimp only [branchStageCore, Function.comp_def]; simp only [hkn, ↓reduceIte]
  · exact (computable_and.comp hc1 (computable_and.comp hc2_ge hc3)).of_eq
      fun ⟨⟨W, a⟩, ⟨outE, outI⟩⟩ ↦ by
        dsimp only [branchStageCore, Function.comp_def]; simp only [hkn, ↓reduceIte]

private def branchStageInI (k : ℕ) (W : List ℕ) (a : ℕ) : List ℕ :=
  let wx := W.drop 2
  let s := tupleOfCode k a.unpair.1
  interleaveAt wx ((List.range wx.length).map (fun j ↦ blockStreamOfList k s j)) wx.length

private lemma computable_branchStageInI (k : ℕ) : Computable₂ (branchStageInI k) := by
  have hwx : Computable fun wa : List ℕ × ℕ ↦ wa.1.drop 2 :=
    computable_list_drop.comp (Computable.const 2) Computable.fst
  have hL : Computable fun wa : List ℕ × ℕ ↦ (wa.1.drop 2).length :=
    Computable.list_length.comp hwx
  have hs : Computable fun wa : List ℕ × ℕ ↦ tupleOfCode k wa.2.unpair.1 :=
    (computable_tupleOfCode k).comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))
  have hv : Computable fun wa : List ℕ × ℕ ↦
      (List.range (wa.1.drop 2).length).map
        (fun j ↦ blockStreamOfList k (tupleOfCode k wa.2.unpair.1) j) :=
    Computable.list_map (computable_list_range.comp hL)
      ((computable_blockStreamOfList k).comp (hs.comp Computable.fst) Computable.snd).to₂
  exact (computable_interleaveAt.comp ((hwx.pair hv).pair hL)).to₂

private def branchStagePred (n k : ℕ) (W : List ℕ) (a : ℕ) : Bool :=
  branchStageCore n k W a
    (wordMachineType2 (W.getD 0 0) (W.drop 2))
    (wordMachineType2 (W.getD 1 0) (branchStageInI k W a))

private lemma computable_branchStagePred (n k : ℕ) : Computable₂ (branchStagePred n k) := by
  have houtE : Computable fun wa : List ℕ × ℕ ↦ wordMachineType2 (wa.1.getD 0 0) (wa.1.drop 2) :=
    computable_wordMachineType2.comp
      (computable_list_getD0.comp Computable.fst (Computable.const 0))
      (computable_list_drop.comp (Computable.const 2) Computable.fst)
  have houtI : Computable fun wa : List ℕ × ℕ ↦
      wordMachineType2 (wa.1.getD 1 0) (branchStageInI k wa.1 wa.2) :=
    computable_wordMachineType2.comp
      (computable_list_getD0.comp Computable.fst (Computable.const 1))
      (computable_branchStageInI k)
  exact ((computable_branchStageCore n k).comp (Computable.id.pair (houtE.pair houtI))).to₂

private lemma drop_two_prefixWord_prependTag (e i : ℕ) (p : ℕ → ℕ) (L : ℕ) :
    (prefixWord (prependTag e (prependTag i p)) (L + 2)).drop 2 = prefixWord p L := by
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  simp only [List.length_drop, length_prefixWord, Nat.add_sub_cancel] at hj₁
  simp only [List.getElem_drop, getElem_prefixWord]
  have h2j : 2 + j = j + 2 := by omega
  rw [h2j]
  simp

private lemma branchStagePred_step_iff (n k e i : ℕ) (p : ℕ → ℕ) (L a : ℕ) :
    branchStagePred n k (prefixWord (prependTag e (prependTag i p)) (L + 2)) a = true ↔
      a < (wordMachineType2 e (prefixWord p L)).length ∧
        (if k < n then
          ∃ j < (wordMachineType2 e (prefixWord p L)).length,
            a ≤ j ∧ (wordMachineType2 e (prefixWord p L)).getD j 0 = k
        else
          ∃ j < (wordMachineType2 e (prefixWord p L)).length,
            a ≤ j ∧ n ≤ (wordMachineType2 e (prefixWord p L)).getD j 0) ∧
        a.unpair.2 < (wordMachineType2 i
          (prefixWord (pairStream p
            (blockStreamOfList k (tupleOfCode k a.unpair.1))) (2 * L))).length := by
  simp only [branchStagePred, branchStageCore, branchStageInI, length_prefixWord,
    show 2 ≤ L + 2 by omega, decide_true, Bool.true_and,
    getD_prefixWord (prependTag e (prependTag i p)) (by omega : 0 < L + 2) 0,
    getD_prefixWord (prependTag e (prependTag i p)) (by omega : 1 < L + 2) 0,
    drop_two_prefixWord_prependTag e i p L, interleaveAt_prefixWord p _ L,
    prependTag_zero, prependTag_succ, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  by_cases hkn : k < n <;>
    simp only [hkn, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]

private lemma branchStagePred_mono (n k e i : ℕ) (p : ℕ → ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (a : ℕ)
    (h1 : branchStagePred n k (prefixWord (prependTag e (prependTag i p)) m₁) a = true) :
    branchStagePred n k (prefixWord (prependTag e (prependTag i p)) m₂) a = true := by
  have hm₁_ge : 2 ≤ m₁ := by
    simp only [branchStagePred, branchStageCore, Bool.and_eq_true, decide_eq_true_eq,
      length_prefixWord] at h1
    exact h1.1.1
  obtain ⟨L₁, hL₁_eq⟩ : ∃ L₁, m₁ = L₁ + 2 := ⟨m₁ - 2, by omega⟩
  obtain ⟨L₂, hL₂_eq⟩ : ∃ L₂, m₂ = L₂ + 2 := ⟨m₂ - 2, by omega⟩
  have hL_le : L₁ ≤ L₂ := by omega
  rw [hL₁_eq, branchStagePred_step_iff] at h1
  rw [hL₂_eq, branchStagePred_step_iff]
  obtain ⟨ha_lt, hc2, hc3⟩ := h1
  have hpfx_e : wordMachineType2 e (prefixWord p L₁) <+:
      wordMachineType2 e (prefixWord p L₂) :=
    isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 e)
      (prefixWord_isPrefix_iff.mpr hL_le)
  have hpfx_i : wordMachineType2 i (prefixWord (pairStream p
        (blockStreamOfList k (tupleOfCode k a.unpair.1))) (2 * L₁)) <+:
      wordMachineType2 i (prefixWord (pairStream p
        (blockStreamOfList k (tupleOfCode k a.unpair.1))) (2 * L₂)) :=
    isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 i)
      (prefixWord_isPrefix_iff.mpr (by omega))
  refine ⟨ha_lt.trans_le hpfx_e.length_le, ?_, hc3.trans_le hpfx_i.length_le⟩
  rcases hpfx_e with ⟨tl, htl⟩
  have hlen_le : (wordMachineType2 e (prefixWord p L₁)).length ≤
      (wordMachineType2 e (prefixWord p L₂)).length := by rw [← htl]; simp
  split_ifs at hc2 ⊢ with hkn
  · obtain ⟨j, hj_lt, hja, hjk⟩ := hc2
    refine ⟨j, hj_lt.trans_le hlen_le, hja, ?_⟩
    rw [← htl, List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt,
      ← List.getD_eq_getElem?_getD]
    exact hjk
  · obtain ⟨j, hj_lt, hja, hjn⟩ := hc2
    refine ⟨j, hj_lt.trans_le hlen_le, hja, ?_⟩
    rw [← htl, List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt,
      ← List.getD_eq_getElem?_getD]
    exact hjn

private lemma forall_exists_branchStagePred_iff (n k e i : ℕ) (p : ℕ → ℕ) :
    (∀ a : ℕ, ∃ m : ℕ,
      branchStagePred n k (prefixWord (prependTag e (prependTag i p)) m) a = true) ↔
      (evalType2 e p).Dom ∧
        (∀ r ∈ evalType2 e p,
          if k < n then ∃ᶠ j in Filter.atTop, r j = k else ∃ᶠ j in Filter.atTop, n ≤ r j) ∧
        (∀ σ : Fin k → ℕ, (evalType2 i (pairStream p (blockTailStream k σ))).Dom) := by
  refine ⟨fun hall ↦ ?_, fun ⟨hdom_e, hfreq, hdom_i⟩ a ↦ ?_⟩
  · have hallL : ∀ a : ℕ, ∃ L : ℕ,
        branchStagePred n k (prefixWord (prependTag e (prependTag i p)) (L + 2)) a = true :=
      fun a ↦ by
        obtain ⟨m, hm⟩ := hall a
        exact ⟨m, branchStagePred_mono n k e i p (by omega : m ≤ m + 2) a hm⟩
    have hdom_e : (evalType2 e p).Dom :=
      evalType2_dom_iff.mpr fun a ↦
        ⟨(hallL a).choose, ((branchStagePred_step_iff n k e i p _ a).mp (hallL a).choose_spec).1⟩
    refine ⟨hdom_e, fun r hr ↦ ?_, fun σ ↦ ?_⟩
    · have hr_get := mem_evalType2_iff_exists_getElem?.mp hr
      have hval_eq : ∀ L j, j < (wordMachineType2 e (prefixWord p L)).length →
          (wordMachineType2 e (prefixWord p L)).getD j 0 = r j := fun L j hj_lt ↦ by
        obtain ⟨L', hL'⟩ := hr_get j
        have hjk : (wordMachineType2 e (prefixWord p L))[j]? =
            some ((wordMachineType2 e (prefixWord p L)).getD j 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; rfl
        have h1 := (isPrefixMonotone_wordMachineType2 e).getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_left L L')) hjk
        have h2 := (isPrefixMonotone_wordMachineType2 e).getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_right L L')) hL'
        exact Option.some.inj (h1.symm.trans h2)
      split_ifs with hkn
      · rw [Filter.frequently_atTop]
        intro a
        obtain ⟨L, hL⟩ := hallL a
        have hc2 := ((branchStagePred_step_iff n k e i p L a).mp hL).2.1
        simp only [hkn, ↓reduceIte] at hc2
        obtain ⟨j, hj_lt, hja, hjk⟩ := hc2
        exact ⟨j, hja, (hval_eq L j hj_lt).symm.trans hjk⟩
      · rw [Filter.frequently_atTop]
        intro a
        obtain ⟨L, hL⟩ := hallL a
        have hc2 := ((branchStagePred_step_iff n k e i p L a).mp hL).2.1
        simp only [hkn, ↓reduceIte] at hc2
        obtain ⟨j, hj_lt, hja, hjn⟩ := hc2
        exact ⟨j, hja, hval_eq L j hj_lt ▸ hjn⟩
    · rw [blockTailStream_def, evalType2_dom_iff]
      intro coord
      obtain ⟨cs, hcs⟩ := exists_tupleOfCode_eq (List.ofFn σ) List.length_ofFn
      obtain ⟨L, hL⟩ := hallL (Nat.pair cs coord)
      have hc3 := ((branchStagePred_step_iff n k e i p L (Nat.pair cs coord)).mp hL).2.2
      simp only [Nat.unpair_pair, hcs] at hc3
      exact ⟨2 * L, hc3⟩
  · obtain ⟨r, hr⟩ := Part.dom_iff_mem.mp hdom_e
    obtain ⟨L₁, hL₁⟩ := evalType2_dom_iff.mp hdom_e a
    have hfreq_r := hfreq r hr
    have hex2 : ∃ L₂ : ℕ, if k < n then
        ∃ j < (wordMachineType2 e (prefixWord p L₂)).length,
          a ≤ j ∧ (wordMachineType2 e (prefixWord p L₂)).getD j 0 = k
      else
        ∃ j < (wordMachineType2 e (prefixWord p L₂)).length,
          a ≤ j ∧ n ≤ (wordMachineType2 e (prefixWord p L₂)).getD j 0 := by
      split_ifs with hkn
      · simp only [hkn, ↓reduceIte] at hfreq_r
        obtain ⟨j, hja, hrj⟩ := Filter.frequently_atTop.mp hfreq_r a
        obtain ⟨L₂, hL₂⟩ := mem_evalType2_iff_exists_getElem?.mp hr j
        obtain ⟨hj_lt, _⟩ := List.getElem?_eq_some_iff.mp hL₂
        exact ⟨L₂, j, hj_lt, hja, by
          rw [List.getD_eq_getElem?_getD, hL₂, Option.getD_some]; exact hrj⟩
      · simp only [hkn, ↓reduceIte] at hfreq_r
        obtain ⟨j, hja, hrj⟩ := Filter.frequently_atTop.mp hfreq_r a
        obtain ⟨L₂, hL₂⟩ := mem_evalType2_iff_exists_getElem?.mp hr j
        obtain ⟨hj_lt, _⟩ := List.getElem?_eq_some_iff.mp hL₂
        exact ⟨L₂, j, hj_lt, hja, by
          rw [List.getD_eq_getElem?_getD, hL₂, Option.getD_some]; exact hrj⟩
    obtain ⟨L₂, hL₂⟩ := hex2
    let s := tupleOfCode k a.unpair.1
    have hdom_s : (evalType2 i (pairStream p (blockStreamOfList k s))).Dom := by
      rw [blockStreamOfList_eq_blockTailStream]; exact hdom_i _
    obtain ⟨L₃, hL₃⟩ := evalType2_dom_iff.mp hdom_s a.unpair.2
    let L := max (max L₁ L₂) L₃
    have hpfx1 : wordMachineType2 e (prefixWord p L₁) <+:
        wordMachineType2 e (prefixWord p L) :=
      isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 e)
        (prefixWord_isPrefix_iff.mpr (by omega))
    have hpfx2 : wordMachineType2 e (prefixWord p L₂) <+:
        wordMachineType2 e (prefixWord p L) :=
      isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 e)
        (prefixWord_isPrefix_iff.mpr (by omega))
    have hpfx3 : wordMachineType2 i (prefixWord (pairStream p (blockStreamOfList k s)) L₃) <+:
        wordMachineType2 i (prefixWord (pairStream p (blockStreamOfList k s)) (2 * L)) :=
      isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 i)
        (prefixWord_isPrefix_iff.mpr (by omega))
    refine ⟨L + 2, (branchStagePred_step_iff n k e i p L a).mpr
      ⟨hL₁.trans_le hpfx1.length_le, ?_, hL₃.trans_le hpfx3.length_le⟩⟩
    rcases hpfx2 with ⟨tl, htl⟩
    have hlen_le : (wordMachineType2 e (prefixWord p L₂)).length ≤
        (wordMachineType2 e (prefixWord p L)).length := by rw [← htl]; simp
    split_ifs at hL₂ ⊢ with hkn
    · obtain ⟨j, hj_lt, hja, hjk⟩ := hL₂
      refine ⟨j, hj_lt.trans_le hlen_le, hja, ?_⟩
      rw [← htl, List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt,
        ← List.getD_eq_getElem?_getD]
      exact hjk
    · obtain ⟨j, hj_lt, hja, hjn⟩ := hL₂
      refine ⟨j, hj_lt.trans_le hlen_le, hja, ?_⟩
      rw [← htl, List.getD_eq_getElem?_getD, List.getElem?_append_left hj_lt,
        ← List.getD_eq_getElem?_getD]
      exact hjn

private def muxBelow : ℕ → ℕ → (ℕ → (ℕ → ℕ) → (ℕ → ℕ)) → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, M, _, _, _ => M
  | c + 1, M, f, u, j => if j % M = c then f c u (j / M) else muxBelow c M f u j

private lemma muxBelow_apply {c M : ℕ} (f : ℕ → (ℕ → ℕ) → (ℕ → ℕ)) (u : ℕ → ℕ) (j : ℕ) :
    muxBelow c M f u j = if j % M < c then f (j % M) u (j / M) else M := by
  induction c with
  | zero => simp [muxBelow]
  | succ c ih =>
    dsimp only [muxBelow]
    rw [ih]
    by_cases heq : j % M = c
    · simp [heq]
    · have hiff : j % M < c + 1 ↔ j % M < c := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      simp [heq, hiff]

private lemma isType2Computable_muxBelow (c M : ℕ) (f : ℕ → (ℕ → ℕ) → (ℕ → ℕ))
    (hf : ∀ k < c, IsType2Computable (fun u ↦ Part.some (f k u))) :
    IsType2Computable (fun u ↦ Part.some (muxBelow c M f u)) := by
  induction c with
  | zero => exact isType2Computable_constCoord (Computable.const M) 0
  | succ c ih =>
    have ihc := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hfc := hf c (Nat.lt_succ_self c)
    let gComb (w : List ℕ) (j : ℕ) : ℕ :=
      if j % M = c then w.getD (2 * (j / M)) 0 else w.getD (2 * j + 1) 0
    have hgComb : Computable₂ gComb :=
      (computable_ite_prop
        ((computable_eq (α := ℕ)).comp (computable_nat_mod.comp Computable.snd (Computable.const M))
          (Computable.const c))
        (computable_list_getD0.comp Computable.fst
          (computable_nat_mul.comp (Computable.const 2)
            (computable_nat_div.comp Computable.snd (Computable.const M))))
        (computable_list_getD0.comp Computable.fst
          (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
            Computable.snd)))).to₂
    have hcomb : IsType2Computable (fun pq : ℕ → ℕ ↦ Part.some
        fun j ↦ if j % M = c then fstStream pq (j / M) else sndStream pq j) :=
      isType2Computable_bounded (bound := fun j ↦ 2 * j + 2)
        (Computable.succ.comp (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
          Computable.id)))
        hgComb fun pq j ↦ by
          dsimp only [gComb]
          split_ifs with hmod
          · have hle : j / M ≤ j := Nat.div_le_self j M
            rw [getD_prefixWord pq (by omega : 2 * (j / M) < 2 * j + 2) 0,
              ← fstStream_apply pq (j / M)]
          · rw [getD_prefixWord pq (by omega : 2 * j + 1 < 2 * j + 2) 0, ← sndStream_apply pq j]
    have hcomp := isType2Computable_some_comp hcomb (isType2Computable_some_pair hfc ihc)
    simpa only [muxBelow, fstStream_pairStream, sndStream_pairStream] using hcomp

private def iterBackItem (n : ℕ) (sub : List ℕ) (coord : ℕ) : Option ℕ :=
  bif decide (sub = []) then none
  else
    let wt := sub.tail
    Option.casesOn (wordMachineType2 (sub.getD 0 0) wt)[coord]?
      (bif (oddSubword wt (wt.length / 2)).any (fun a ↦ decide (n < a)) then some 0 else none)
      some

private def iterBackStep (n : ℕ) (W : List ℕ) (coord : ℕ) : Option ℕ :=
  ((List.range (W.length + 1)).filterMap fun m ↦ iterBackItem n (W.take m) coord).head?

private lemma isPrefixConsistent_iterBackStep (n : ℕ) : IsPrefixConsistent (iterBackStep n) :=
  isPrefixConsistent_iff.mpr fun u v huv coord b hb ↦
    head?_filterMap_range_of_le (Nat.succ_le_succ huv.length_le)
      (fun m hm ↦ by
        rcases huv with ⟨r, rfl⟩
        rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp hm)]) hb

private lemma computable_iterBackStep (n : ℕ) : Computable₂ (iterBackStep n) := by
  have hwt : Computable fun sc : List ℕ × ℕ ↦ sc.1.tail :=
    computable_list_tail.comp Computable.fst
  have hwm : Computable fun sc : List ℕ × ℕ ↦
      (wordMachineType2 (sc.1.getD 0 0) sc.1.tail)[sc.2]? :=
    Computable.list_getElem?.comp
      (computable_wordMachineType2.comp
        (computable_list_getD0.comp Computable.fst (Computable.const 0)) hwt)
      Computable.snd
  have hod : Computable fun sc : List ℕ × ℕ ↦
      oddSubword sc.1.tail (sc.1.tail.length / 2) :=
    (computable_oddSubword.comp hwt
      (Computable.nat_div2.comp (Computable.list_length.comp hwt))).of_eq
      fun sc ↦ by simp [Nat.div2_val]
  have hany : Computable fun sc : List ℕ × ℕ ↦
      (oddSubword sc.1.tail (sc.1.tail.length / 2)).any (fun a ↦ decide (n < a)) :=
    computable_list_any hod
      (computable_nat_lt.comp (Computable.const n) Computable.snd).to₂
  have hitem : Computable₂ (iterBackItem n) :=
    (Computable.cond
      ((computable_eq (α := List ℕ)).comp Computable.fst (Computable.const ([] : List ℕ)))
      (Computable.const none)
      (Computable.option_casesOn hwm
        (Computable.cond hany (Computable.const (some 0)) (Computable.const none))
        (Computable.option_some.comp Computable.snd).to₂)).to₂
  exact (computable_list_head?.comp
    (computable_list_filterMap
      (computable_list_range.comp (Computable.succ.comp
        (Computable.list_length.comp Computable.fst)))
      (hitem.comp
        (computable_list_take.comp Computable.snd (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)).to₂)).to₂

/-- Forward direction of the inductive step (`jump.tex:1382-1430`):
$\mathsf{tJ}(g_n) \le_{\mathrm{W}} g_{n+1}$. -/
theorem weihrauchReducible_totJump_monotoneTailProblem (n : ℕ) :
    WeihrauchReducible (totJump (monotoneTailProblem n)) (monotoneTailProblem (n + 1)) := by
  classical
  have hexZ : ∀ k : ℕ, ∃ Z : (ℕ → ℕ) → (ℕ → ℕ),
      IsType2Computable (fun u ↦ Part.some (Z u)) ∧
      ∀ u : ℕ → ℕ, (∃ᶠ s in Filter.atTop, Z u s = 0) ↔
        ∀ a : ℕ, ∃ m : ℕ, branchStagePred n k (prefixWord u m) a = true := fun k ↦ by
    obtain ⟨Z, hZc, _, hZiff⟩ :=
      exists_isType2Computable_frequently_zero_iff (computable_branchStagePred n k)
    exact ⟨Z, hZc, hZiff⟩
  choose Zf hZf_comp hZf_iff using hexZ
  let yk (k : ℕ) (u : ℕ → ℕ) (s : ℕ) : ℕ := if Zf k u s = 0 then k else n + 1
  have hyk_comp : ∀ k : ℕ, IsType2Computable (fun u ↦ Part.some (yk k u)) := fun k ↦ by
    have hmap : Computable fun a : ℕ ↦ if a = 0 then k else n + 1 :=
      (computable_ite_prop ((computable_eq (α := ℕ)).comp Computable.id (Computable.const 0))
        (Computable.const k) (Computable.const (n + 1))).of_eq fun _ ↦ rfl
    exact isType2Computable_some_comp
      (g := fun q s ↦ if q s = 0 then k else n + 1) (f := Zf k)
      (isType2Computable_mapCoord hmap) (hZf_comp k)
  let Φ (u : ℕ → ℕ) : ℕ → ℕ := muxBelow (n + 1) (n + 1) yk u
  have hcΦ : IsType2Computable (fun u ↦ Part.some (Φ u)) :=
    isType2Computable_muxBelow (n + 1) (n + 1) yk fun k _ ↦ hyk_comp k
  have hΦ_freq : ∀ (u : ℕ → ℕ) {c : ℕ} (hc : c ≤ n),
      (∃ᶠ j in Filter.atTop, Φ u j = c) ↔ (∃ᶠ s in Filter.atTop, Zf c u s = 0) :=
    fun u {c} hc ↦ by
      have hval : ∀ j : ℕ, Φ u j = c ↔ j % (n + 1) = c ∧ Zf c u (j / (n + 1)) = 0 := fun j ↦ by
        dsimp only [Φ]
        rw [muxBelow_apply]
        simp only [Nat.mod_lt j (Nat.succ_pos n), ↓reduceIte, yk]
        by_cases hm : j % (n + 1) = c
        · rw [hm]
          split_ifs with hz
          · exact iff_of_true rfl ⟨rfl, hz⟩
          · exact iff_of_false (by omega) fun ⟨_, h⟩ ↦ hz h
        · split_ifs with hz
          · exact iff_of_false hm fun ⟨h, _⟩ ↦ hm h
          · exact iff_of_false (by omega) fun ⟨h, _⟩ ↦ hm h
      rw [Filter.frequently_atTop, Filter.frequently_atTop]
      refine ⟨fun hf N ↦ ?_, fun hf J ↦ ?_⟩
      · obtain ⟨j, hj, hcj⟩ := hf (N * (n + 1))
        obtain ⟨_, hzc⟩ := (hval j).mp hcj
        exact ⟨j / (n + 1), (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hj, hzc⟩
      · obtain ⟨s, hs, hzs⟩ := hf J
        let j := (n + 1) * s + c
        have hjmod : j % (n + 1) = c := by
          dsimp only [j]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hc)]
        have hjdiv : j / (n + 1) = s := by
          dsimp only [j]
          rw [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (Nat.lt_succ_of_le hc), add_zero]
        exact ⟨j, by dsimp only [j]; nlinarith, (hval j).mpr ⟨hjmod, hjdiv ▸ hzs⟩⟩
  let bundle (uz : ℕ → ℕ) : ℕ → ℕ :=
    let u := fstStream uz
    let z := sndStream uz
    prependTag (u 1) (pairStream (tailStream (tailStream u)) z)
  have hc_bundle : IsType2Computable (fun uz ↦ Part.some (bundle uz)) := by
    have hpz := isType2Computable_some_pair
      (isType2Computable_some_comp
        (isType2Computable_some_comp isType2Computable_tailStream isType2Computable_tailStream)
        isType2Computable_fstStream)
      isType2Computable_sndStream
    have htag := isType2Computable_prependTag_coord 2 hpz
    have heq : (fun uz : ℕ → ℕ ↦ Part.some (prependTag (uz 2)
          (pairStream (tailStream (tailStream (fstStream uz))) (sndStream uz)))) =
        fun uz : ℕ → ℕ ↦ Part.some (bundle uz) :=
      funext fun uz ↦ by dsimp only [bundle]; rw [fstStream_apply]
    exact heq ▸ htag
  let backM : (ℕ → ℕ) →. (ℕ → ℕ) := evalWordMachine (wordMachineOfStep (iterBackStep n))
  have hc_backM : IsType2Computable backM :=
    IsType2Computable.of_step (computable_iterBackStep n) (isPrefixConsistent_iterBackStep n)
      fun _ _ ↦ (isPrefixConsistent_iterBackStep n).mem_evalWordMachine_wordMachineOfStep_iff
  let Ψ : (ℕ → ℕ) →. (ℕ → ℕ) := fun uz ↦ backM (bundle uz)
  refine (weihrauchReducible_baire_iff (totJump_ρX _) (totJump_ρY _)
    (monotoneTailProblem_ρX _) (monotoneTailProblem_ρY _)).mpr
    ⟨fun u ↦ Part.some (Φ u), Ψ, hcΦ, isType2Computable_comp_some _ hc_backM hc_bundle,
      fun u _ ↦ ⟨Φ u, Part.mem_some _, by rw [monotoneTailProblem_dom]; trivial, fun z hz ↦ ?_⟩⟩
  have hu_eq : prependTag (u 0) (prependTag (u 1) (tailStream (tailStream u))) = u := by
    ext (_ | _ | m) <;> simp
  let e := u 0
  let i := u 1
  let p := tailStream (tailStream u)
  let s_in := prependTag i (pairStream p z)
  have hs_cons : ∀ t : ℕ, prefixWord s_in (t + 1) = i :: prefixWord (pairStream p z) t :=
    fun t ↦ by simp [s_in, prefixWord_def, List.ofFn_succ]
  have hΨ_eq : Ψ (pairStream u z) = backM s_in := by
    dsimp only [Ψ, bundle, s_in, i, p]; rw [fstStream_pairStream, sndStream_pairStream]
  by_cases hval : totJumpValid (monotoneTailProblem n) e i p
  · obtain ⟨⟨r, hr, _⟩, hdom_i⟩ := totJumpValid_iff.mp hval
    rw [toBaire_monotoneTailProblem] at hdom_i
    set mr := freqMinOrSelf n r with hmr_def
    have hmr_le : mr ≤ n := freqMinOrSelf_le n r
    have hmy_eq : freqMinOrSelf (n + 1) (Φ u) = mr := by
      rcases lt_or_eq_of_le hmr_le with hlt | heq
      · obtain ⟨hf_mr, hno_c⟩ := (freqMinOrSelf_eq_iff_of_lt hlt).mp hmr_def.symm
        refine (freqMinOrSelf_eq_iff_of_lt (Nat.lt_succ_of_lt hlt)).mpr ⟨?_, fun c hc hfc ↦ ?_⟩
        · rw [hΦ_freq u hmr_le, hZf_iff mr u, ← hu_eq, forall_exists_branchStagePred_iff]
          refine ⟨Part.dom_iff_mem.mpr ⟨r, hr⟩, fun r' hr' ↦ ?_, fun σ ↦ hdom_i r hr _ ?_⟩
          · obtain rfl : r' = r := Part.mem_unique hr' hr
            simp [hlt, hf_mr]
          · rw [mem_monotoneTailProblem_toMultifunction_iff, ← hmr_def]; exact ⟨σ, rfl⟩
        · rw [hΦ_freq u (hc.le.trans hmr_le), hZf_iff c u, ← hu_eq,
            forall_exists_branchStagePred_iff] at hfc
          have h2 := hfc.2.1 r hr
          simp only [hc.trans hlt, ↓reduceIte] at h2
          exact hno_c c hc h2
      · have hno_c := freqMinOrSelf_eq_self_iff.mp (hmr_def.symm.trans heq)
        have hev_ge := eventually_ge_of_freqMinOrSelf_eq_self (hmr_def.symm.trans heq)
        rw [heq]
        refine (freqMinOrSelf_eq_iff_of_lt (Nat.lt_succ_self n)).mpr ⟨?_, fun c hc hfc ↦ ?_⟩
        · rw [hΦ_freq u le_rfl, hZf_iff n u, ← hu_eq, forall_exists_branchStagePred_iff]
          refine ⟨Part.dom_iff_mem.mpr ⟨r, hr⟩, fun r' hr' ↦ ?_, fun σ ↦ hdom_i r hr _ ?_⟩
          · obtain rfl : r' = r := Part.mem_unique hr' hr
            simp [hev_ge.frequently]
          · rw [mem_monotoneTailProblem_toMultifunction_iff, ← hmr_def, heq]; exact ⟨σ, rfl⟩
        · rw [hΦ_freq u hc.le, hZf_iff c u, ← hu_eq,
            forall_exists_branchStagePred_iff] at hfc
          have h2 := hfc.2.1 r hr
          simp only [hc, ↓reduceIte] at h2
          exact hno_c c hc h2
    have hz_gn : z ∈ (monotoneTailProblem n).toMultifunction r := by
      rw [mem_monotoneTailProblem_toMultifunction_iff] at hz ⊢
      rwa [hmy_eq, hmr_def] at hz
    have hz_le_n : ∀ j : ℕ, z j ≤ n := fun j ↦
      ((isMonotoneTailAt_iff.mp
        (mem_monotoneTailProblem_iff_isMonotoneTailAt.mp hz_gn)).2.1 j).trans hmr_le
    obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp (hdom_i r hr z hz_gn)
    have hans_back : ans ∈ backM s_in := by
      rw [(isPrefixConsistent_iterBackStep n).mem_evalWordMachine_wordMachineOfStep_iff]
      intro coord
      obtain ⟨n₀, hn₀⟩ := mem_evalType2_iff_exists_getElem?.mp hans coord
      let N := n₀ + 1
      have hmem : ans coord ∈ (List.range ((prefixWord s_in N).length + 1)).filterMap
          fun m ↦ iterBackItem n ((prefixWord s_in N).take m) coord := by
        refine List.mem_filterMap.mpr ⟨n₀ + 1, List.mem_range.mpr (by simp [N]), ?_⟩
        rw [take_prefixWord_of_le s_in le_rfl, hs_cons n₀]
        dsimp only [iterBackItem]
        simp [hn₀]
      cases hhead : iterBackStep n (prefixWord s_in N) coord with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
      | some b =>
        obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_filterMap.mp (List.mem_of_head? hhead)
        rw [length_prefixWord] at hm_lt
        rw [take_prefixWord_of_le s_in (Nat.lt_succ_iff.mp (List.mem_range.mp hm_lt))] at hm_eq
        cases m with
        | zero => simp [prefixWord_zero, iterBackItem] at hm_eq
        | succ t =>
          rw [hs_cons t] at hm_eq
          dsimp only [iterBackItem] at hm_eq
          simp only [List.getD_cons_zero, List.tail_cons] at hm_eq
          cases hwm : (wordMachineType2 i (prefixWord (pairStream p z) t))[coord]? with
          | none =>
            have hod_f : (oddSubword (prefixWord (pairStream p z) t)
                ((prefixWord (pairStream p z) t).length / 2)).any
                (fun a ↦ decide (n < a)) = false := by
              rw [length_prefixWord, oddSubword_prefixWord _ (by omega : 2 * (t / 2) ≤ t),
                sndStream_pairStream, Bool.eq_false_iff]
              intro ht
              obtain ⟨a, ha_in, ha_gt⟩ := List.any_eq_true.mp ht
              obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ha_in
              rw [getElem_prefixWord] at ha_gt
              exact absurd (of_decide_eq_true ha_gt) (not_lt.mpr (hz_le_n idx))
            rw [hwm, hod_f] at hm_eq
            simp at hm_eq
          | some v =>
            simp only [hwm] at hm_eq
            have hv_eq : b = v := Option.some.inj hm_eq.symm
            subst b
            have h1 := (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some
              (prefixWord_isPrefix_iff.mpr (le_max_left t n₀)) hwm
            have h2 := (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some
              (prefixWord_isPrefix_iff.mpr (le_max_right t n₀)) hn₀
            exact ⟨N, Option.some.inj (h1.symm.trans h2) ▸ hhead⟩
    exact ⟨ans, hΨ_eq.symm ▸ hans_back, mem_totJump_toMultifunction_iff.mpr fun _ ↦
      ⟨r, hr, z, (toBaire_monotoneTailProblem n).symm ▸ hz_gn, hans⟩⟩
  · have hdom_or : (evalType2 i (pairStream p z)).Dom ∨ ∃ j : ℕ, n < z j := by
      set my := freqMinOrSelf (n + 1) (Φ u) with hmy_def
      have hmy_le : my ≤ n + 1 := freqMinOrSelf_le (n + 1) (Φ u)
      rcases lt_or_eq_of_le hmy_le with hlt | heq
      · have hmy_n : my ≤ n := Nat.lt_succ_iff.mp hlt
        obtain ⟨hf_my, _⟩ := (freqMinOrSelf_eq_iff_of_lt hlt).mp hmy_def.symm
        rw [hΦ_freq u hmy_n, hZf_iff my u, ← hu_eq, forall_exists_branchStagePred_iff] at hf_my
        obtain ⟨σ, rfl⟩ := mem_monotoneTailProblem_toMultifunction_iff.mp hz
        exact .inl (hf_my.2.2 σ)
      · obtain ⟨_, _, Nz, hNz⟩ :=
          isMonotoneTailAt_iff.mp (mem_monotoneTailProblem_iff_isMonotoneTailAt.mp hz)
        exact .inr ⟨Nz, by rw [hNz Nz le_rfl, ← hmy_def, heq]; exact Nat.lt_succ_self n⟩
    suffices hdom_back : (backM s_in).Dom by
      obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp hdom_back
      exact ⟨ans, hΨ_eq.symm ▸ hans, mem_totJump_toMultifunction_iff.mpr fun hv ↦ (hval hv).elim⟩
    suffices hall_c : ∀ coord : ℕ, ∃ N b : ℕ,
        iterBackStep n (prefixWord s_in N) coord = some b by
      choose Nf qf hNf using hall_c
      exact Part.dom_iff_mem.mpr
        ⟨qf, (isPrefixConsistent_iterBackStep n).mem_evalWordMachine_wordMachineOfStep_iff.mpr
          fun coord ↦ ⟨Nf coord, hNf coord⟩⟩
    intro coord
    rcases hdom_or with hdom_i | ⟨j₀, hj₀⟩
    · obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp hdom_i
      obtain ⟨n₀, hn₀⟩ := mem_evalType2_iff_exists_getElem?.mp hans coord
      let N := n₀ + 1
      have hmem : ans coord ∈ (List.range ((prefixWord s_in N).length + 1)).filterMap
          fun m ↦ iterBackItem n ((prefixWord s_in N).take m) coord := by
        refine List.mem_filterMap.mpr ⟨n₀ + 1, List.mem_range.mpr (by simp [N]), ?_⟩
        rw [take_prefixWord_of_le s_in le_rfl, hs_cons n₀]
        dsimp only [iterBackItem]; simp [hn₀]
      cases hhead : iterBackStep n (prefixWord s_in N) coord with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
      | some b => exact ⟨N, b, hhead⟩
    · let t := 2 * (j₀ + 1)
      let N := t + 1
      have hod_t : (oddSubword (prefixWord (pairStream p z) t)
          ((prefixWord (pairStream p z) t).length / 2)).any (fun a ↦ decide (n < a)) = true := by
        rw [length_prefixWord, oddSubword_prefixWord _ (by omega : 2 * (t / 2) ≤ t),
          sndStream_pairStream, show t / 2 = j₀ + 1 by simp [t]]
        exact List.any_eq_true.mpr ⟨z j₀, by
          rw [List.mem_iff_getElem]; exact ⟨j₀, by simp, by simp⟩, decide_eq_true hj₀⟩
      have hex_v : ∃ val : ℕ, iterBackItem n ((prefixWord s_in N).take N) coord = some val := by
        rw [take_prefixWord_of_le s_in le_rfl, hs_cons t]
        dsimp only [iterBackItem]
        cases hwm : (wordMachineType2 i (prefixWord (pairStream p z) t))[coord]? with
        | none =>
          refine ⟨0, ?_⟩
          simp only [List.getD_cons_zero, List.tail_cons, hwm]
          rw [hod_t]
          rfl
        | some v => exact ⟨v, by simp [hwm]⟩
      obtain ⟨val, hval_eq⟩ := hex_v
      have hmem : val ∈ (List.range ((prefixWord s_in N).length + 1)).filterMap
          fun m ↦ iterBackItem n ((prefixWord s_in N).take m) coord :=
        List.mem_filterMap.mpr ⟨N, List.mem_range.mpr (by simp [N]), hval_eq⟩
      cases hhead : iterBackStep n (prefixWord s_in N) coord with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
      | some b => exact ⟨N, b, hhead⟩

end InductiveForward

section InductiveBackwardAndIterates

private def firstMatchAfter (ep oq : List ℕ) (minU minV : ℕ) : Option (ℕ × ℕ) :=
  (((List.range ep.length).filterMap fun idx ↦
    bif decide (minU ≤ idx.unpair.1) &&
        (decide (minV ≤ idx.unpair.2) &&
          decide (ep.getD idx.unpair.1 0 = oq.getD idx.unpair.2 0))
    then some idx else none).head?).map Nat.unpair

private lemma computable_firstMatchAfter :
    Computable fun x : (List ℕ × List ℕ) × (ℕ × ℕ) ↦
      firstMatchAfter x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hep : Computable fun x : ((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ ↦ x.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hoq : Computable fun x : ((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ ↦ x.1.1.2 :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hminU : Computable fun x : ((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ ↦ x.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hminV : Computable fun x : ((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ ↦ x.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hu : Computable fun x : ((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ ↦ x.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hv : Computable fun x : ((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ ↦ x.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hfm := computable_list_filterMap
    (computable_list_range.comp
      (Computable.list_length.comp (Computable.fst.comp Computable.fst)))
    (Computable.cond
      (computable_and.comp (computable_nat_le.comp hminU hu)
        (computable_and.comp (computable_nat_le.comp hminV hv)
          ((computable_eq (α := ℕ)).comp (computable_list_getD0.comp hep hu)
            (computable_list_getD0.comp hoq hv))))
      (Computable.option_some.comp Computable.snd)
      (Computable.const none)).to₂
  exact Computable.option_map (computable_list_head?.comp hfm)
    (Computable.unpair.comp Computable.snd).to₂

private def witnessPairAt (ep oq : List ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => firstMatchAfter ep oq 0 0
  | k + 1 =>
    Option.casesOn (witnessPairAt ep oq k) none fun uv ↦
      firstMatchAfter ep oq (uv.1 + 1) (uv.2 + 1)

private def witnessStep (w : List ℕ) (k : ℕ) : Option ℕ :=
  (witnessPairAt (evenSubword w (w.length / 2)) (oddSubword w (w.length / 2)) k).map Prod.fst

private lemma computable_witnessStep : Computable₂ witnessStep := by
  have hev : Computable fun wk : List ℕ × ℕ ↦ evenSubword wk.1 (wk.1.length / 2) :=
    (computable_evenSubword.comp Computable.fst
      (Computable.nat_div2.comp (Computable.list_length.comp Computable.fst))).of_eq
      fun wk ↦ by simp [Nat.div2_val]
  have hod : Computable fun wk : List ℕ × ℕ ↦ oddSubword wk.1 (wk.1.length / 2) :=
    (computable_oddSubword.comp Computable.fst
      (Computable.nat_div2.comp (Computable.list_length.comp Computable.fst))).of_eq
      fun wk ↦ by simp [Nat.div2_val]
  have hbase : Computable fun wk : List ℕ × ℕ ↦
      firstMatchAfter (evenSubword wk.1 (wk.1.length / 2))
        (oddSubword wk.1 (wk.1.length / 2)) 0 0 :=
    computable_firstMatchAfter.comp ((hev.pair hod).pair (Computable.const (0, 0)))
  let stepFn (wk : List ℕ × ℕ) (prev : ℕ × Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
    Option.casesOn prev.2 none fun uv ↦
      firstMatchAfter (evenSubword wk.1 (wk.1.length / 2))
        (oddSubword wk.1 (wk.1.length / 2)) (uv.1 + 1) (uv.2 + 1)
  have hstep_p : Computable fun x : (List ℕ × ℕ) × (ℕ × Option (ℕ × ℕ)) ↦ stepFn x.1 x.2 :=
    Computable.option_casesOn (Computable.snd.comp Computable.snd) (Computable.const none)
      (computable_firstMatchAfter.comp
        (((hev.comp (Computable.fst.comp Computable.fst)).pair
          (hod.comp (Computable.fst.comp Computable.fst))).pair
          ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
            (Computable.succ.comp (Computable.snd.comp Computable.snd))))).to₂
  have hwp : Computable fun wk : List ℕ × ℕ ↦
      witnessPairAt (evenSubword wk.1 (wk.1.length / 2))
        (oddSubword wk.1 (wk.1.length / 2)) wk.2 :=
    (Computable.nat_rec Computable.snd hbase hstep_p.to₂).of_eq fun ⟨w, k⟩ ↦ by
      dsimp only
      induction k with
      | zero => rfl
      | succ k ih => dsimp only [witnessPairAt, stepFn]; rw [← ih]
  exact (Computable.option_map hwp (Computable.fst.comp Computable.snd).to₂).to₂

private lemma firstMatchAfter_mono_prefix {u v : List ℕ} (huv : u <+: v)
    (minU minV : ℕ) {ab : ℕ × ℕ}
    (hab : firstMatchAfter (evenSubword u (u.length / 2)) (oddSubword u (u.length / 2))
      minU minV = some ab) :
    firstMatchAfter (evenSubword v (v.length / 2)) (oddSubword v (v.length / 2))
      minU minV = some ab := by
  let h₁ := u.length / 2
  let h₂ := v.length / 2
  have hh : h₁ ≤ h₂ := Nat.div_le_div_right huv.length_le
  rcases huv with ⟨tl, rfl⟩
  dsimp only [firstMatchAfter] at hab ⊢
  obtain ⟨idx₀, hhead₁, rfl⟩ := Option.map_eq_some_iff.mp hab
  have hhead₂ := head?_filterMap_range_of_le (L₂ := (evenSubword (u ++ tl) h₂).length)
    (by simp only [evenSubword, List.length_map, List.length_range]; exact hh)
    (g₂ := fun idx ↦
      bif decide (minU ≤ idx.unpair.1) &&
          (decide (minV ≤ idx.unpair.2) &&
            decide ((evenSubword (u ++ tl) h₂).getD idx.unpair.1 0 =
              (oddSubword (u ++ tl) h₂).getD idx.unpair.2 0))
      then some idx else none)
    (fun idx hidx ↦ by
      simp only [evenSubword, List.length_map, List.length_range] at hidx
      have hu_le : idx.unpair.1 ≤ idx := Nat.unpair_left_le idx
      have hv_le : idx.unpair.2 ≤ idx := Nat.unpair_right_le idx
      have he1 : (evenSubword u h₁).getD idx.unpair.1 0 = u.getD (2 * idx.unpair.1) 0 := by
        simp [evenSubword, List.getD_eq_getElem?_getD,
          List.getElem?_range (by omega : idx.unpair.1 < h₁)]
      have he2 : (evenSubword (u ++ tl) h₂).getD idx.unpair.1 0 =
          u.getD (2 * idx.unpair.1) 0 := by
        simp [evenSubword, List.getD_eq_getElem?_getD,
          List.getElem?_range (by omega : idx.unpair.1 < h₂),
          List.getElem?_append_left (by omega : 2 * idx.unpair.1 < u.length)]
      have ho1 : (oddSubword u h₁).getD idx.unpair.2 0 = u.getD (2 * idx.unpair.2 + 1) 0 := by
        simp [oddSubword, List.getD_eq_getElem?_getD,
          List.getElem?_range (by omega : idx.unpair.2 < h₁)]
      have ho2 : (oddSubword (u ++ tl) h₂).getD idx.unpair.2 0 =
          u.getD (2 * idx.unpair.2 + 1) 0 := by
        simp [oddSubword, List.getD_eq_getElem?_getD,
          List.getElem?_range (by omega : idx.unpair.2 < h₂),
          List.getElem?_append_left (by omega : 2 * idx.unpair.2 + 1 < u.length)]
      rw [he1, he2, ho1, ho2]) hhead₁
  rw [hhead₂]; rfl

private lemma witnessPairAt_mono_prefix {u v : List ℕ} (huv : u <+: v) :
    ∀ k ab,
      witnessPairAt (evenSubword u (u.length / 2)) (oddSubword u (u.length / 2)) k = some ab →
      witnessPairAt (evenSubword v (v.length / 2)) (oddSubword v (v.length / 2)) k = some ab
  | 0, _, h => firstMatchAfter_mono_prefix huv 0 0 h
  | k + 1, ab, hm => by
    dsimp only [witnessPairAt] at hm ⊢
    cases hprev : witnessPairAt (evenSubword u (u.length / 2)) (oddSubword u (u.length / 2)) k with
    | none => simp [hprev] at hm
    | some prev =>
      simp only [hprev] at hm
      rw [witnessPairAt_mono_prefix huv k prev hprev]
      exact firstMatchAfter_mono_prefix huv (prev.1 + 1) (prev.2 + 1) hm

private lemma witnessPairAt_prefixWord_mono (p q : ℕ → ℕ) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    {k : ℕ} {ab : ℕ × ℕ}
    (hab : witnessPairAt (prefixWord p h₁) (prefixWord q h₁) k = some ab) :
    witnessPairAt (prefixWord p h₂) (prefixWord q h₂) k = some ab := by
  have hpfx : prefixWord (pairStream p q) (2 * h₁) <+: prefixWord (pairStream p q) (2 * h₂) :=
    prefixWord_isPrefix_iff.mpr (by omega)
  have hm := witnessPairAt_mono_prefix hpfx k ab
  rw [length_prefixWord, show 2 * h₁ / 2 = h₁ by omega,
    length_prefixWord, show 2 * h₂ / 2 = h₂ by omega,
    evenSubword_prefixWord _ le_rfl, oddSubword_prefixWord _ le_rfl,
    evenSubword_prefixWord _ le_rfl, oddSubword_prefixWord _ le_rfl,
    fstStream_pairStream, sndStream_pairStream] at hm
  exact hm hab

private lemma isPrefixConsistent_witnessStep : IsPrefixConsistent witnessStep := by
  rw [isPrefixConsistent_iff]
  intro u v huv k b hb
  dsimp only [witnessStep] at hb ⊢
  obtain ⟨ab, hab, rfl⟩ := Option.map_eq_some_iff.mp hb
  rw [witnessPairAt_mono_prefix huv k ab hab]; rfl

private def latchedReq (w : List ℕ) (m : ℕ) : ℕ :=
  max (2 * (m + 1)) (2 * (listMaxNat (oddSubword w (m + 1)) + 1))

private def latchedOut (n : ℕ) (w : List ℕ) (m : ℕ) : ℕ :=
  let zAt (j : ℕ) : ℕ := w.getD (2 * j + 1) 0
  let pzAt (j : ℕ) : ℕ := w.getD (2 * zAt j) 0
  if ((List.range (m + 1)).all fun j ↦ decide (pzAt j ≤ n)) &&
      ((List.range m).all fun j ↦ decide (zAt j < zAt (j + 1)) && decide (pzAt j ≤ pzAt (j + 1)))
  then pzAt m
  else n + 1

private def latchedPsi (n : ℕ) (p z : ℕ → ℕ) (m : ℕ) : ℕ :=
  if (∀ j ≤ m, p (z j) ≤ n) ∧ (∀ j < m, z j < z (j + 1) ∧ p (z j) ≤ p (z (j + 1)))
  then p (z m)
  else n + 1

private lemma isType2Computable_latchedPsi (n : ℕ) :
    IsType2Computable
      (fun pz : ℕ → ℕ ↦ Part.some (latchedPsi n (fstStream pz) (sndStream pz))) := by
  have hlmax : Computable listMaxNat :=
    (computable_list_foldr computable_nat_max 0).of_eq fun l ↦ (listMaxNat_def l).symm
  have hreq_comp : Computable₂ latchedReq :=
    (computable_nat_max.comp
      (computable_nat_mul.comp (Computable.const 2) (Computable.succ.comp Computable.snd))
      (computable_nat_mul.comp (Computable.const 2)
        (Computable.succ.comp (hlmax.comp
          (computable_oddSubword.comp Computable.fst
            (Computable.succ.comp Computable.snd)))))).to₂
  have hzAt : Computable₂ fun (w : List ℕ) (j : ℕ) ↦ w.getD (2 * j + 1) 0 :=
    (computable_list_getD0.comp Computable.fst
      (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2) Computable.snd))).to₂
  have hpzAt : Computable₂ fun (w : List ℕ) (j : ℕ) ↦ w.getD (2 * w.getD (2 * j + 1) 0) 0 :=
    (computable_list_getD0.comp Computable.fst
      (computable_nat_mul.comp (Computable.const 2) hzAt)).to₂
  have hall1 : Computable fun wm : List ℕ × ℕ ↦
      (List.range (wm.2 + 1)).all fun j ↦
        decide (wm.1.getD (2 * wm.1.getD (2 * j + 1) 0) 0 ≤ n) :=
    computable_list_all (computable_list_range.comp (Computable.succ.comp Computable.snd))
      (computable_nat_le.comp
        (hpzAt.comp (Computable.fst.comp Computable.fst) Computable.snd)
        (Computable.const n)).to₂
  have hall2 : Computable fun wm : List ℕ × ℕ ↦
      (List.range wm.2).all fun j ↦
        decide (wm.1.getD (2 * j + 1) 0 < wm.1.getD (2 * (j + 1) + 1) 0) &&
          decide (wm.1.getD (2 * wm.1.getD (2 * j + 1) 0) 0 ≤
            wm.1.getD (2 * wm.1.getD (2 * (j + 1) + 1) 0) 0) :=
    computable_list_all (computable_list_range.comp Computable.snd)
      (computable_and.comp
        (computable_nat_lt.comp
          (hzAt.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (hzAt.comp (Computable.fst.comp Computable.fst) (Computable.succ.comp Computable.snd)))
        (computable_nat_le.comp
          (hpzAt.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (hpzAt.comp (Computable.fst.comp Computable.fst)
            (Computable.succ.comp Computable.snd)))).to₂
  have hout_comp : Computable₂ (latchedOut n) :=
    (computable_ite_bool (computable_and.comp hall1 hall2) hpzAt (Computable.const (n + 1))).to₂
  refine IsType2Computable.of_req_out hreq_comp hout_comp (fun u v m huv hle ↦ ?_)
    (fun u v m huv hle ↦ ?_) (fun pz m ↦ ?_)
  · have hm_le : 2 * (m + 1) ≤ u.length := (le_max_left _ _).trans hle
    dsimp only [latchedReq]
    rw [oddSubword_prefix huv hm_le]
  · have hm_le : 2 * (m + 1) ≤ u.length := (le_max_left _ _).trans hle
    have hmax_le : 2 * (listMaxNat (oddSubword u (m + 1)) + 1) ≤ u.length :=
      (le_max_right _ _).trans hle
    rcases huv with ⟨tl, rfl⟩
    have hz_eq : ∀ j ≤ m, (u ++ tl).getD (2 * j + 1) 0 = u.getD (2 * j + 1) 0 := fun j hj ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 2 * j + 1 < u.length),
        ← List.getD_eq_getElem?_getD]
    have hpz_eq : ∀ j ≤ m,
        (u ++ tl).getD (2 * (u ++ tl).getD (2 * j + 1) 0) 0 =
          u.getD (2 * u.getD (2 * j + 1) 0) 0 := fun j hj ↦ by
      rw [hz_eq j hj]
      have hmem_odd : u.getD (2 * j + 1) 0 ∈ oddSubword u (m + 1) := by
        dsimp only [oddSubword]
        exact List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
      have hzj_le : u.getD (2 * j + 1) 0 ≤ listMaxNat (oddSubword u (m + 1)) :=
        listMaxNat_le hmem_odd
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : 2 * u.getD (2 * j + 1) 0 < u.length),
        ← List.getD_eq_getElem?_getD]
    dsimp only [latchedOut]
    have ha1 : ((List.range (m + 1)).all fun j ↦
        decide ((u ++ tl).getD (2 * (u ++ tl).getD (2 * j + 1) 0) 0 ≤ n)) =
        ((List.range (m + 1)).all fun j ↦ decide (u.getD (2 * u.getD (2 * j + 1) 0) 0 ≤ n)) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq]
      exact forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [hpz_eq j hj]
    have ha2 : ((List.range m).all fun j ↦
        decide ((u ++ tl).getD (2 * j + 1) 0 < (u ++ tl).getD (2 * (j + 1) + 1) 0) &&
          decide ((u ++ tl).getD (2 * (u ++ tl).getD (2 * j + 1) 0) 0 ≤
            (u ++ tl).getD (2 * (u ++ tl).getD (2 * (j + 1) + 1) 0) 0)) =
        ((List.range m).all fun j ↦
          decide (u.getD (2 * j + 1) 0 < u.getD (2 * (j + 1) + 1) 0) &&
            decide (u.getD (2 * u.getD (2 * j + 1) 0) 0 ≤
              u.getD (2 * u.getD (2 * (j + 1) + 1) 0) 0)) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      exact forall_congr' fun j ↦ imp_congr_right fun hlt_m ↦ by
        rw [hpz_eq j hlt_m.le, hpz_eq (j + 1) hlt_m, hz_eq j hlt_m.le, hz_eq (j + 1) hlt_m]
    rw [ha1, ha2, hpz_eq m le_rfl]
  · let N := max (2 * (m + 1)) (2 * (listMaxNat (prefixWord (sndStream pz) (m + 1)) + 1))
    have hreq_eq : latchedReq (prefixWord pz N) m = N := by
      dsimp only [latchedReq]
      rw [oddSubword_prefixWord pz (le_max_left _ _)]
    refine ⟨N, hreq_eq.le, ?_⟩
    have hz_val : ∀ j ≤ m, (prefixWord pz N).getD (2 * j + 1) 0 = sndStream pz j := fun j hj ↦ by
      have hlt : 2 * j + 1 < N := by omega
      rw [getD_prefixWord pz hlt 0, ← sndStream_apply pz j]
    have hpz_val : ∀ j ≤ m,
        (prefixWord pz N).getD (2 * (prefixWord pz N).getD (2 * j + 1) 0) 0 =
          fstStream pz (sndStream pz j) :=
      fun j hj ↦ by
        rw [hz_val j hj]
        have hmem : sndStream pz j ∈ prefixWord (sndStream pz) (m + 1) := by
          rw [List.mem_iff_getElem]
          exact ⟨j, by simp; omega, getElem_prefixWord (sndStream pz) (m + 1) j (by simp; omega)⟩
        have hzj_le : sndStream pz j ≤ listMaxNat (prefixWord (sndStream pz) (m + 1)) :=
          listMaxNat_le hmem
        have hlt : 2 * sndStream pz j < N := by omega
        rw [getD_prefixWord pz hlt 0, ← fstStream_apply pz (sndStream pz j)]
    dsimp only [latchedOut, latchedPsi]
    have hb_iff : (((List.range (m + 1)).all fun j ↦
          decide ((prefixWord pz N).getD (2 * (prefixWord pz N).getD (2 * j + 1) 0) 0 ≤ n)) &&
        ((List.range m).all fun j ↦
          decide ((prefixWord pz N).getD (2 * j + 1) 0 <
              (prefixWord pz N).getD (2 * (j + 1) + 1) 0) &&
            decide ((prefixWord pz N).getD (2 * (prefixWord pz N).getD (2 * j + 1) 0) 0 ≤
              (prefixWord pz N).getD (2 * (prefixWord pz N).getD (2 * (j + 1) + 1) 0) 0))) =
          true ↔
        (∀ j ≤ m, fstStream pz (sndStream pz j) ≤ n) ∧
          (∀ j < m, sndStream pz j < sndStream pz (j + 1) ∧
            fstStream pz (sndStream pz j) ≤ fstStream pz (sndStream pz (j + 1))) := by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
        decide_eq_true_eq]
      exact and_congr
        (forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [hpz_val j hj])
        (forall_congr' fun j ↦ imp_congr_right fun hj ↦ by
          rw [hpz_val j hj.le, hpz_val (j + 1) hj, hz_val j hj.le, hz_val (j + 1) hj])
    rw [hpz_val m le_rfl]
    by_cases h2 : (∀ j ≤ m, fstStream pz (sndStream pz j) ≤ n) ∧
        (∀ j < m, sndStream pz j < sndStream pz (j + 1) ∧
          fstStream pz (sndStream pz j) ≤ fstStream pz (sndStream pz (j + 1)))
    · rw [hb_iff.mpr h2, ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true h2)]
    · have h1 : (((List.range (m + 1)).all fun j ↦
          decide ((prefixWord pz N).getD (2 * (prefixWord pz N).getD (2 * j + 1) 0) 0 ≤ n)) &&
        ((List.range m).all fun j ↦
          decide ((prefixWord pz N).getD (2 * j + 1) 0 <
              (prefixWord pz N).getD (2 * (j + 1) + 1) 0) &&
            decide ((prefixWord pz N).getD (2 * (prefixWord pz N).getD (2 * j + 1) 0) 0 ≤
              (prefixWord pz N).getD (2 * (prefixWord pz N).getD (2 * (j + 1) + 1) 0) 0))) =
          false := Bool.eq_false_iff.mpr (mt hb_iff.mp h2)
      rw [h1, ite_eq_right_of_eq_false _ _ (eq_false Bool.noConfusion),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- Backward direction of the inductive step (`jump.tex:1432-1472`):
$g_{n+1} \le_{\mathrm{W}} \mathsf{tJ}(g_n)$. -/
theorem weihrauchReducible_monotoneTailProblem_succ_totJump (n : ℕ) :
    WeihrauchReducible (monotoneTailProblem (n + 1)) (totJump (monotoneTailProblem n)) := by
  classical
  obtain ⟨e₀, he₀⟩ := isType2Computable_iff_exists_evalType2.mp IsType2Computable.id
  have he₀_app : ∀ x : ℕ → ℕ, evalType2 e₀ x = Part.some x :=
    fun x ↦ by simpa using congrFun he₀ x
  have hcW : IsType2Computable (evalWordMachine (wordMachineOfStep witnessStep)) :=
    IsType2Computable.of_step computable_witnessStep isPrefixConsistent_witnessStep
      fun _ _ ↦ isPrefixConsistent_witnessStep.mem_evalWordMachine_wordMachineOfStep_iff
  obtain ⟨i₀, hi₀⟩ := isType2Computable_iff_exists_evalType2.mp hcW
  have hi₀_app : ∀ x : ℕ → ℕ,
      evalType2 i₀ x = evalWordMachine (wordMachineOfStep witnessStep) x :=
    fun x ↦ congrFun hi₀ x
  let Φ (p : ℕ → ℕ) : ℕ → ℕ := prependTag e₀ (prependTag i₀ p)
  have hcΦ : IsType2Computable (fun p ↦ Part.some (Φ p)) :=
    isType2Computable_some_comp (g := prependTag e₀) (f := prependTag i₀)
      (isType2Computable_prependTag e₀) (isType2Computable_prependTag i₀)
  refine weihrauch_baire_of_total (monotoneTailProblem_ρX _) (monotoneTailProblem_ρY _)
    (totJump_ρX _) (totJump_ρY _) hcΦ (isType2Computable_latchedPsi n)
    fun p _ ↦ ⟨by rw [totJump_dom]; trivial, fun z hz ↦ ?_⟩
  rw [fstStream_pairStream, sndStream_pairStream, mem_monotoneTailProblem_iff_isMonotoneTailAt,
    isMonotoneTailAt_iff]
  have hlat_mono : ∀ z' : ℕ → ℕ, Monotone (latchedPsi n p z') := fun z' ↦
    monotone_nat_of_le_succ fun m ↦ by
      dsimp only [latchedPsi]
      by_cases h2 : (∀ j ≤ m + 1, p (z' j) ≤ n) ∧
          (∀ j < m + 1, z' j < z' (j + 1) ∧ p (z' j) ≤ p (z' (j + 1)))
      · have h1 : (∀ j ≤ m, p (z' j) ≤ n) ∧
            (∀ j < m, z' j < z' (j + 1) ∧ p (z' j) ≤ p (z' (j + 1))) :=
          ⟨fun j hj ↦ h2.1 j (Nat.le_succ_of_le hj),
           fun j hj ↦ h2.2 j (Nat.lt_succ_of_lt hj)⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        exact (h2.2 m (Nat.lt_succ_self m)).2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
        by_cases h1 : (∀ j ≤ m, p (z' j) ≤ n) ∧
            (∀ j < m, z' j < z' (j + 1) ∧ p (z' j) ≤ p (z' (j + 1)))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
          exact (h1.1 m le_rfl).trans (Nat.le_succ n)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
  have hlat_le : ∀ (z' : ℕ → ℕ) (m : ℕ), latchedPsi n p z' m ≤ n + 1 := fun z' m ↦ by
    dsimp only [latchedPsi]; split_ifs with h1
    · exact (h1.1 m le_rfl).trans (Nat.le_succ n)
    · exact le_rfl
  set mp1 := freqMinOrSelf (n + 1) p with hmp1_def
  have hmp1_le : mp1 ≤ n + 1 := freqMinOrSelf_le (n + 1) p
  rcases lt_or_eq_of_le hmp1_le with hlt | heq
  · have hmp1_n : mp1 ≤ n := Nat.lt_succ_iff.mp hlt
    obtain ⟨hf_mp, hno_c⟩ := (freqMinOrSelf_eq_iff_of_lt hlt).mp hmp1_def.symm
    have hmp_eq : freqMinOrSelf n p = mp1 := by
      rcases lt_or_eq_of_le hmp1_n with hlt_n | heq_n
      · exact (freqMinOrSelf_eq_iff_of_lt hlt_n).mpr ⟨hf_mp, hno_c⟩
      · rw [heq_n]
        exact freqMinOrSelf_eq_self_iff.mpr (heq_n ▸ hno_c)
    have hstep_conv : ∀ q ∈ (monotoneTailProblem n).toMultifunction p,
        ∃ z' ∈ evalType2 i₀ (pairStream p q), StrictMono z' ∧
          ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ m : ℕ, p (z' m) = q (v m) := by
      intro q hq
      obtain ⟨hq_mono, hq_le, Nq, hNq⟩ :=
        isMonotoneTailAt_iff.mp (mem_monotoneTailProblem_iff_isMonotoneTailAt.mp hq)
      rw [hmp_eq] at hq_le hNq
      have hex_fm : ∀ minU minV : ℕ, ∃ h₀ : ℕ, ∃ uv : ℕ × ℕ,
          firstMatchAfter (prefixWord p h₀) (prefixWord q h₀) minU minV = some uv ∧
            minU ≤ uv.1 ∧ minV ≤ uv.2 ∧ p uv.1 = q uv.2 := fun minU minV ↦ by
        obtain ⟨u₀, hu₀_ge, hpu₀⟩ := Filter.frequently_atTop.mp hf_mp minU
        let v₀ := max minV Nq
        have hqv₀ : q v₀ = mp1 := hNq v₀ (le_max_right minV Nq)
        let idx₀ := Nat.pair u₀ v₀
        let h₀ := idx₀ + 1
        have hu₀_lt : u₀ < h₀ := by
          have h1 := Nat.unpair_left_le idx₀
          simp only [idx₀, Nat.unpair_pair] at h1
          omega
        have hv₀_lt : v₀ < h₀ := by
          have h1 := Nat.unpair_right_le idx₀
          simp only [idx₀, Nat.unpair_pair] at h1
          omega
        let P₀ (idx : ℕ) : Bool :=
          decide (minU ≤ idx.unpair.1) &&
            (decide (minV ≤ idx.unpair.2) &&
              decide ((prefixWord p h₀).getD idx.unpair.1 0 =
                (prefixWord q h₀).getD idx.unpair.2 0))
        have hP₀_idx : P₀ idx₀ = true := by
          dsimp only [P₀]
          simp only [idx₀, v₀, Nat.unpair_pair, hu₀_ge, le_max_left minV Nq, decide_true,
            Bool.true_and, getD_prefixWord p hu₀_lt 0, getD_prefixWord q hv₀_lt 0, hpu₀, hqv₀]
        have hmem₀ : idx₀ ∈ (List.range (prefixWord p h₀).length).filterMap
            (fun idx ↦ bif P₀ idx then some idx else none) :=
          List.mem_filterMap.mpr ⟨idx₀, List.mem_range.mpr (by simp [h₀]), by simp [hP₀_idx]⟩
        rcases hl : (List.range (prefixWord p h₀).length).filterMap
            (fun idx ↦ bif P₀ idx then some idx else none) with _ | ⟨idx₁, tl⟩
        · rw [hl] at hmem₀; simp at hmem₀
        · have hmem₁ := List.mem_filterMap.mp (hl ▸ List.mem_cons_self)
          obtain ⟨idx₁', hlt₁', hcond₁⟩ := hmem₁
          cases hP₁ : P₀ idx₁' with
          | false => simp [hP₁] at hcond₁
          | true =>
            simp only [hP₁, Bool.cond_true, Option.some.injEq] at hcond₁
            subst idx₁'
            have hlt₁ : idx₁ < h₀ := by simpa using List.mem_range.mp hlt₁'
            dsimp only [P₀] at hP₁
            simp only [Bool.and_eq_true, decide_eq_true_eq,
              getD_prefixWord p ((Nat.unpair_left_le idx₁).trans_lt hlt₁) 0,
              getD_prefixWord q ((Nat.unpair_right_le idx₁).trans_lt hlt₁) 0] at hP₁
            exact ⟨h₀, idx₁.unpair, by dsimp only [firstMatchAfter]; rw [hl]; rfl,
              hP₁.1, hP₁.2.1, hP₁.2.2⟩
      have hchain : ∀ k : ℕ, ∃ hk : ℕ, ∃ uv : ℕ × ℕ,
          witnessStep (prefixWord (pairStream p q) (2 * hk)) k = some uv.1 ∧
            witnessPairAt (prefixWord p hk) (prefixWord q hk) k = some uv ∧
            p uv.1 = q uv.2 ∧
            (∀ prev, k > 0 →
              (∀ hp, witnessPairAt (prefixWord p hp) (prefixWord q hp) (k - 1) = some prev →
                prev.1 < uv.1 ∧ prev.2 < uv.2)) := by
        intro k; induction k with
        | zero =>
          obtain ⟨h₀, uv, hfm, _, _, hpq⟩ := hex_fm 0 0
          refine ⟨h₀, uv, ?_, hfm, hpq, fun _ hk ↦ by omega⟩
          dsimp only [witnessStep]
          rw [length_prefixWord, show 2 * h₀ / 2 = h₀ by omega,
            evenSubword_prefixWord _ le_rfl, oddSubword_prefixWord _ le_rfl,
            fstStream_pairStream, sndStream_pairStream]
          dsimp only [witnessPairAt]; rw [hfm]; rfl
        | succ k ih =>
          obtain ⟨hk, prev, _, hwp_k, _, _⟩ := ih
          obtain ⟨h₁, uv, hfm₁, hu_ge, hv_ge, hpq₁⟩ := hex_fm (prev.1 + 1) (prev.2 + 1)
          let H := max hk h₁
          have hwp_H : witnessPairAt (prefixWord p H) (prefixWord q H) k = some prev :=
            witnessPairAt_prefixWord_mono p q (le_max_left hk h₁) hwp_k
          have hfm_H : firstMatchAfter (prefixWord p H) (prefixWord q H)
              (prev.1 + 1) (prev.2 + 1) = some uv := by
            have hpfx1 : prefixWord (pairStream p q) (2 * h₁) <+:
                prefixWord (pairStream p q) (2 * H) :=
              prefixWord_isPrefix_iff.mpr (by omega)
            have hm1 := firstMatchAfter_mono_prefix (ab := uv) hpfx1 (prev.1 + 1) (prev.2 + 1)
            simpa [length_prefixWord, show 2 * H / 2 = H by omega,
              evenSubword_prefixWord _ le_rfl, oddSubword_prefixWord _ le_rfl,
              fstStream_pairStream, sndStream_pairStream] using hm1 (by
                simpa [length_prefixWord, show 2 * h₁ / 2 = h₁ by omega,
                  evenSubword_prefixWord _ le_rfl, oddSubword_prefixWord _ le_rfl,
                  fstStream_pairStream, sndStream_pairStream] using hfm₁)
          have hwp_succ : witnessPairAt (prefixWord p H) (prefixWord q H) (k + 1) = some uv := by
            dsimp only [witnessPairAt]
            rw [hwp_H]
            exact hfm_H
          refine ⟨H, uv, ?_, hwp_succ, hpq₁, fun prev' _ hp hprev' ↦ ?_⟩
          · dsimp only [witnessStep]
            rw [length_prefixWord, show 2 * H / 2 = H by omega,
              evenSubword_prefixWord _ le_rfl, oddSubword_prefixWord _ le_rfl,
              fstStream_pairStream, sndStream_pairStream, hwp_succ]; rfl
          · have h1 := witnessPairAt_prefixWord_mono p q (le_max_left hp H) hprev'
            have h2 := witnessPairAt_prefixWord_mono p q (le_max_right hp H) hwp_H
            have hprev_eq : prev' = prev := Option.some.inj (h1.symm.trans h2)
            subst prev'
            exact ⟨hu_ge, hv_ge⟩
      choose hf_len uvf hws hwp hpq_eq hlt_prev using hchain
      let zOut (k : ℕ) : ℕ := (uvf k).1
      let vOut (k : ℕ) : ℕ := (uvf k).2
      have hz_mem : zOut ∈ evalType2 i₀ (pairStream p q) := by
        rw [hi₀_app, isPrefixConsistent_witnessStep.mem_evalWordMachine_wordMachineOfStep_iff]
        exact fun k ↦ ⟨2 * hf_len k, hws k⟩
      have hsm_zv : StrictMono zOut ∧ StrictMono vOut :=
        ⟨strictMono_nat_of_lt_succ fun k ↦
          (hlt_prev (k + 1) (uvf k) (Nat.succ_pos k) (hf_len k) (hwp k)).1,
         strictMono_nat_of_lt_succ fun k ↦
          (hlt_prev (k + 1) (uvf k) (Nat.succ_pos k) (hf_len k) (hwp k)).2⟩
      exact ⟨zOut, hz_mem, hsm_zv.1, vOut, hsm_zv.2, hpq_eq⟩
    have hval : totJumpValid (monotoneTailProblem n) e₀ i₀ p := by
      refine totJumpValid_iff.mpr ⟨⟨p, ?_, ?_⟩, fun r hr q hq ↦ ?_⟩
      · rw [he₀_app]; exact Part.mem_some p
      · rw [toBaire_monotoneTailProblem, monotoneTailProblem_dom]; trivial
      · rw [he₀_app, Part.mem_some_iff] at hr; subst r
        rw [toBaire_monotoneTailProblem] at hq
        obtain ⟨z', hz', _⟩ := hstep_conv q hq
        exact Part.dom_iff_mem.mpr ⟨z', hz'⟩
    have hz_in := mem_totJump_toMultifunction_iff.mp hz
    simp only [Φ, prependTag_zero, prependTag_succ, tailStream_prependTag,
      toBaire_monotoneTailProblem] at hz_in
    obtain ⟨r, hr, q, hq, hz_ev⟩ := hz_in hval
    rw [he₀_app, Part.mem_some_iff] at hr; subst r
    obtain ⟨z', hz', hsm_z, v, hsm_v, hpz_eq⟩ := hstep_conv q hq
    obtain rfl : z = z' := Part.mem_unique hz_ev hz'
    obtain ⟨hq_mono, hq_le, Nq, hNq⟩ :=
      isMonotoneTailAt_iff.mp (mem_monotoneTailProblem_iff_isMonotoneTailAt.mp hq)
    rw [hmp_eq] at hq_le hNq
    have hlat_eq : ∀ m : ℕ, latchedPsi n p z m = q (v m) := fun m ↦ by
      dsimp only [latchedPsi]
      have hcond : (∀ j ≤ m, p (z j) ≤ n) ∧
          (∀ j < m, z j < z (j + 1) ∧ p (z j) ≤ p (z (j + 1))) :=
        ⟨fun j _ ↦ by rw [hpz_eq j]; exact (hq_le (v j)).trans hmp1_n,
         fun j _ ↦ ⟨hsm_z (Nat.lt_succ_self j), by
          rw [hpz_eq j, hpz_eq (j + 1)]; exact hq_mono (hsm_v (Nat.lt_succ_self j)).le⟩⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hpz_eq m]
    exact ⟨fun a b hab ↦ by rw [hlat_eq a, hlat_eq b]; exact hq_mono (hsm_v.monotone hab),
      fun m ↦ by rw [hlat_eq m]; exact hq_le (v m),
      Nq, fun m hm ↦ by rw [hlat_eq m]; exact hNq (v m) (hm.trans (hsm_v.id_le m))⟩
  · rw [heq]
    have hev_ge := eventually_ge_of_freqMinOrSelf_eq_self (hmp1_def.symm.trans heq)
    obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp hev_ge
    refine ⟨hlat_mono z, hlat_le z, U₀, fun m hm ↦ ?_⟩
    dsimp only [latchedPsi]
    have hnot : ¬ ((∀ j ≤ m, p (z j) ≤ n) ∧
        (∀ j < m, z j < z (j + 1) ∧ p (z j) ≤ p (z (j + 1)))) := by
      rintro ⟨hle_n, hinc⟩
      have hz_ge : ∀ j ≤ m, j ≤ z j := by
        intro j; induction j with
        | zero => exact fun _ ↦ Nat.zero_le _
        | succ j ih =>
          intro hjm
          have ihj := ih (Nat.le_of_succ_le hjm)
          have hlt_j := (hinc j (Nat.lt_of_succ_le hjm)).1
          omega
      have hp_ge : n + 1 ≤ p (z m) := hU₀ (z m) (hm.trans (hz_ge m le_rfl))
      have hp_le : p (z m) ≤ n := hle_n m le_rfl
      omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

/-- Inductive step (`jump.tex:1379-1472`):
$\mathsf{tJ}(g_n) \equiv_{\mathrm{W}} g_{n+1}$ for every $n \in \mathbb{N}$. -/
theorem weihrauchEquiv_totJump_monotoneTailProblem (n : ℕ) :
    WeihrauchEquiv (totJump (monotoneTailProblem n)) (monotoneTailProblem (n + 1)) :=
  ⟨weihrauchReducible_totJump_monotoneTailProblem n,
   weihrauchReducible_monotoneTailProblem_succ_totJump n⟩

/-- **Theorem 4.5** (`jump.tex:1360-1376`):
for every $n > 0$, $\mathsf{tJ}^n(\mathrm{id}) \equiv_{\mathrm{W}} g_n$. -/
theorem weihrauchEquiv_totJumpIter_idBaire_monotoneTailProblem {n : ℕ} (hn : 0 < n) :
    WeihrauchEquiv (totJumpIter Problem.idBaire n) (monotoneTailProblem n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction k with
  | zero =>
    rw [totJumpIter_one]
    exact weihrauchEquiv_totJump_idBaire_chiPi02Pi01.trans
      weihrauchEquiv_monotoneTailProblem_one_chiPi02Pi01.symm
  | succ k ih =>
    rw [totJumpIter_succ]
    exact (weihrauchEquiv_totJump_of_weihrauchEquiv (ih (Nat.succ_pos k))).trans
      (weihrauchEquiv_totJump_monotoneTailProblem (k + 1))

end InductiveBackwardAndIterates

end Papers.arxiv_2402_13163
