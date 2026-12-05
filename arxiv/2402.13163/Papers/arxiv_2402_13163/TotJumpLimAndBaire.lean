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

public import Papers.arxiv_2402_13163.TotJumpCompProd

/-!
# Totalizing Jumps of Iterated Limits and Baire Choice Problems

This module formalizes Theorem 4.17 and Theorem 4.18 of Section 4.2 under standard Lean axioms for
Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on the Weihrauch degrees*
(`arXiv:2402.13163v2`):

- Forward-simulation class $\mathcal{P}$ (`HasTotalForwardJumpSim`), its totalization jump theorem
  (`HasTotalForwardJumpSim.weihrauchEquiv_totJump_totalize`), membership of $\lim$
  (`hasTotalForwardJumpSim_lim`), and closure under sequential composition `compProblem`
  (`HasTotalForwardJumpSim.compProblem`).
- Theorem 4.17 (`weihrauchEquiv_totJump_lim_totalize`,
  `weihrauchEquiv_totJump_compProdIter_lim_totalize`): for every $n \ge 1$,
  $\mathsf{tJ}(\lim^{[n]}) \equiv_{\mathrm{W}} \mathsf{T}(\lim^{[n]})$.
- Theorem 4.18 (`weihrauchEquiv_totJump_uniqueChoiceBaire_totalize`,
  `weihrauchEquiv_totJump_choiceBaire_totalChoiceBaire`):
  $\mathsf{tJ}(\mathsf{UC}_{\mathbb{N}^\mathbb{N}}) \equiv_{\mathrm{W}}
  \mathsf{T}(\mathsf{UC}_{\mathbb{N}^\mathbb{N}})$ and
  $\mathsf{tJ}(\mathsf{C}_{\mathbb{N}^\mathbb{N}}) \equiv_{\mathrm{W}}
  \mathsf{TC}_{\mathbb{N}^\mathbb{N}}$.

## Main declarations

- `Papers.arxiv_2402_13163.HasTotalForwardJumpSim`,
  `Papers.arxiv_2402_13163.hasTotalForwardJumpSim_lim`,
  `Papers.arxiv_2402_13163.HasTotalForwardJumpSim.compProblem`.
- `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_lim_totalize`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_compProdIter_lim_totalize`.
- `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_uniqueChoiceBaire_totalize`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_choiceBaire_totalChoiceBaire`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 4.2):
  - Theorem 4.17 (lines 1785–1864).
  - Theorem 4.18 (lines 1883–1911).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability
open scoped Topology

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

private lemma listMaxNat_mem {l : List ℕ} (hne : l ≠ []) : listMaxNat l ∈ l := by
  rw [listMaxNat_def]
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b bs =>
      rw [List.foldr_cons]
      rcases max_choice a (List.foldr max 0 (b :: bs)) with h | h <;> rw [h]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b bs))

private def interleaveWordsLim (wp wq : List ℕ) (d : ℕ) : List ℕ :=
  (List.range (2 * d)).map fun j ↦
    if j % 2 = 0 then wp.getD (j / 2) 0 else wq.getD (j / 2) 0

private lemma computable_interleaveWordsLim_comp {α : Type*} [Primcodable α]
    {fwp fwq : α → List ℕ} {fd : α → ℕ}
    (hwp : Computable fwp) (hwq : Computable fwq) (hd : Computable fd) :
    Computable fun a ↦ interleaveWordsLim (fwp a) (fwq a) (fd a) :=
  Computable.list_map
    (computable_list_range.comp (computable_nat_mul.comp (Computable.const 2) hd))
    (computable_ite_prop
      (computable_eq.comp (computable_nat_mod.comp Computable.snd (Computable.const 2))
        (Computable.const 0))
      (computable_list_getD0.comp (hwp.comp Computable.fst)
        (computable_nat_div.comp Computable.snd (Computable.const 2)))
      (computable_list_getD0.comp (hwq.comp Computable.fst)
        (computable_nat_div.comp Computable.snd (Computable.const 2)))).to₂

private lemma interleaveWordsLim_prefixWord (p q : ℕ → ℕ) {d M N : ℕ} (hdM : d ≤ M) (hdN : d ≤ N) :
    interleaveWordsLim (prefixWord p M) (prefixWord q N) d =
      prefixWord (pairStream p q) (2 * d) := by
  refine List.ext_getElem (by simp [interleaveWordsLim]) fun j hj₁ _ ↦ ?_
  simp only [interleaveWordsLim, List.length_map, List.length_range] at hj₁
  simp only [interleaveWordsLim, List.getElem_map, List.getElem_range, getElem_prefixWord]
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), show 2 * k / 2 = k by omega,
      getD_prefixWord p (by omega : k < M) 0, pairStream_two_mul]
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
    have hne : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), show (2 * k + 1) / 2 = k by omega,
      getD_prefixWord q (by omega : k < N) 0, pairStream_two_mul_add_one]

private lemma interleaveWordsLim_eq_of_eq {wp₁ wp₂ wq₁ wq₂ : List ℕ} {d : ℕ}
    (hp : ∀ j < d, wp₁.getD j 0 = wp₂.getD j 0) (hq : ∀ j < d, wq₁.getD j 0 = wq₂.getD j 0) :
    interleaveWordsLim wp₁ wq₁ d = interleaveWordsLim wp₂ wq₂ d := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hlt : j / 2 < d := by have := List.mem_range.mp hj; omega
  split_ifs <;> [exact hp _ hlt; exact hq _ hlt]

private lemma interleaveWordsLim_prefix_of_le (wp wq : List ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    interleaveWordsLim wp wq d₁ <+: interleaveWordsLim wp wq d₂ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  dsimp only [interleaveWordsLim]
  rw [Nat.mul_add, List.range_add, List.map_append]
  exact List.prefix_append _ _

private lemma mem_lim_iff_eventually {x q : ℕ → ℕ} :
    q ∈ Problem.lim.toMultifunction x ↔
      ∀ m : ℕ, ∃ N : ℕ, ∀ j ≥ N, x (Nat.pair j m) = q m := by
  rw [Problem.lim_toMultifunction, Weihrauch.mem_limMulti_iff, tendsto_pi_nhds]
  refine forall_congr' fun m ↦ ?_
  simp [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop,
    ← untupleStream_eq_unpairSeq, untupleStream_apply]

private lemma mem_lim_dom_iff_exists {x : ℕ → ℕ} :
    x ∈ Problem.lim.dom ↔ ∃ q : ℕ → ℕ, q ∈ Problem.lim.toMultifunction x := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]

private lemma lim_unique {x q₁ q₂ : ℕ → ℕ}
    (h₁ : q₁ ∈ Problem.lim.toMultifunction x) (h₂ : q₂ ∈ Problem.lim.toMultifunction x) :
    q₁ = q₂ := by
  rw [Problem.lim_toMultifunction, Weihrauch.mem_limMulti_iff] at h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

private lemma wm_eq_prefixWord_of_mem_evalType2 {e : ℕ} {p r : ℕ → ℕ}
    (hr : r ∈ evalType2 e p) (L : ℕ) :
    wordMachineType2 e (prefixWord p L) =
      prefixWord r (wordMachineType2 e (prefixWord p L)).length := by
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  rw [getElem_prefixWord]
  obtain ⟨M, hM⟩ := mem_evalType2_iff_exists_getElem?.mp hr j
  have h1 := (isPrefixMonotone_wordMachineType2 e).getElem?_eq_some
    ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_left L M)) (List.getElem?_eq_getElem hj₁)
  have h2 := (isPrefixMonotone_wordMachineType2 e).getElem?_eq_some
    ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_right L M)) hM
  exact Option.some.inj (h1.symm.trans h2)

end Helpers

section ForwardJumpSimClass

/-- Class $\mathcal{P}$ from the proof of **Theorem 4.17** (`jump.tex:1791-1798`): Baire problems
`f` admitting a total Type-2 computable forward simulator `Φ` for `totJump f` whose outputs are
directly valid solutions without post-processing (`Ψ = sndStream`). -/
def HasTotalForwardJumpSim (f : Problem (ℕ → ℕ) (ℕ → ℕ)) : Prop :=
  f.ρX = Representation.idBaire ∧ f.ρY = Representation.idBaire ∧
  ∃ Φ : (ℕ → ℕ) → (ℕ → ℕ),
    IsType2Computable (fun x ↦ Part.some (Φ x)) ∧
    ∀ (e i : ℕ) (p : ℕ → ℕ), totJumpValid f e i p →
      let x := prependTag e (prependTag i p)
      Φ x ∈ f.dom ∧
        ∀ y ∈ f.toMultifunction (Φ x),
          ∃ r ∈ evalType2 e p, ∃ q ∈ f.toMultifunction r,
            y ∈ evalType2 i (pairStream p q)

/-- Every problem in $\mathcal{P}$ satisfies $\mathsf{tJ}(f) \equiv_{\mathrm{W}} \mathsf{T}f$
(`jump.tex:1799-1800`). -/
theorem HasTotalForwardJumpSim.weihrauchEquiv_totJump_totalize {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hf : HasTotalForwardJumpSim f) : WeihrauchEquiv (totJump f) (totalize f) := by
  obtain ⟨hfX, hfY, Φ, hcΦ, hsim⟩ := hf
  refine weihrauchEquiv_totJump_totalize_of_total_simulation hfX hfY hcΦ isType2Computable_sndStream
    fun e i p hval ↦ ?_
  obtain ⟨hdom, hsub⟩ := hsim e i p hval
  exact ⟨hdom, fun y hy ↦ by rw [sndStream_pairStream]; exact hsub y hy⟩

/-- Closure of $\mathcal{P}$ under sequential composition `compProblem` (`jump.tex:1827-1863`). -/
theorem HasTotalForwardJumpSim.compProblem {f g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hf : HasTotalForwardJumpSim f) (hg : HasTotalForwardJumpSim g) :
    HasTotalForwardJumpSim (Papers.arxiv_2402_13163.compProblem f g) := by
  obtain ⟨hfX, hfY, F, hcF, hsimF⟩ := hf
  obtain ⟨hgX, hgY, G, hcG, hsimG⟩ := hg
  have htbF : f.toBaire = f := toBaire_eq_self hfX hfY
  have htbG : g.toBaire = g := toBaire_eq_self hgX hgY
  have htbFG : (Papers.arxiv_2402_13163.compProblem f g).toBaire =
      Papers.arxiv_2402_13163.compProblem f g :=
    toBaire_eq_self ((compProblem_ρX f g).trans hgX) ((compProblem_ρY f g).trans hfY)
  obtain ⟨e_bar, he_bar⟩ := exists_evalType2_eq (F := fun pt : ℕ → ℕ ↦ Part.some (sndStream pt))
    isType2Computable_sndStream
  have hfam_i : ∃ U : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable U ∧
      ∀ (i : ℕ) (pt_q : ℕ → ℕ),
        U (prependTag (Encodable.encode i) pt_q) =
          evalType2 i (pairStream (fstStream (fstStream pt_q)) (sndStream pt_q)) := by
    have harg : IsType2Computable (fun u : ℕ → ℕ ↦
        Part.some (prependTag (u 0)
          (pairStream (fstStream (fstStream (tailStream u))) (sndStream (tailStream u))))) := by
      let gStep (w : List ℕ) (k : ℕ) : ℕ :=
        if k = 0 then w.getD 0 0
        else if (k - 1) % 2 = 0 then w.getD (4 * ((k - 1) / 2) + 1) 0
        else w.getD (2 * ((k - 1) / 2) + 2) 0
      have hgStep : Computable₂ gStep :=
        (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
          (computable_list_getD0.comp Computable.fst (Computable.const 0))
          (computable_ite_prop
            (computable_eq.comp
              (computable_nat_mod.comp (Computable.pred.comp Computable.snd) (Computable.const 2))
              (Computable.const 0))
            (computable_list_getD0.comp Computable.fst
              (Computable.succ.comp (computable_nat_mul.comp (Computable.const 4)
                (computable_nat_div.comp (Computable.pred.comp Computable.snd)
                  (Computable.const 2)))))
            (computable_list_getD0.comp Computable.fst
              (Computable.succ.comp (Computable.succ.comp
                (computable_nat_mul.comp (Computable.const 2)
                  (computable_nat_div.comp (Computable.pred.comp Computable.snd)
                    (Computable.const 2)))))))).to₂
      refine isType2Computable_bounded (bound := fun k ↦ 4 * k + 3)
        (computable_nat_add.comp (computable_nat_mul.comp (Computable.const 4) Computable.id)
          (Computable.const 3)) hgStep fun u k ↦ ?_
      cases k with
      | zero =>
        dsimp only [gStep]
        simp only [↓reduceIte, getD_prefixWord u (by omega : 0 < 3) 0, prependTag_zero]
      | succ m =>
        dsimp only [gStep]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, prependTag_succ]
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d := ⟨m / 2, by omega⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hm0), show 2 * d / 2 = d by omega,
            getD_prefixWord u (by omega : 4 * d + 1 < 4 * (2 * d + 1) + 3) 0,
            pairStream_two_mul, fstStream_apply, fstStream_apply, tailStream_apply]
          exact congrArg u (by omega)
        · obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d + 1 := ⟨m / 2, by omega⟩
          have hne : (2 * d + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne), show (2 * d + 1) / 2 = d by omega,
            getD_prefixWord u (by omega : 2 * d + 2 < 4 * (2 * d + 1 + 1) + 3) 0,
            pairStream_two_mul_add_one, sndStream_apply, tailStream_apply]
    have hut : IsType2Computable (fun v : ℕ → ℕ ↦ evalType2 (v 0) (tailStream v)) :=
      (funext univType2_def : univType2 = fun v : ℕ → ℕ ↦ evalType2 (v 0) (tailStream v)) ▸
        isType2Computable_univType2
    exact ⟨_, isType2Computable_comp_some _ hut harg, fun i pt_q ↦ by simp⟩
  obtain ⟨i_bar, hci_bar, hi_bar⟩ := exists_computable_index_of_family hfam_i
  have hfam_j : ∃ V : (ℕ → ℕ) →. (ℕ → ℕ), IsType2Computable V ∧
      ∀ (i : ℕ) (pt : ℕ → ℕ),
        V (prependTag (Encodable.encode i) pt) =
          Part.some (F (prependTag e_bar (prependTag (i_bar i) pt))) := by
    let tagStep (w : List ℕ) (k : ℕ) : ℕ :=
      if k = 0 then e_bar
      else if k = 1 then i_bar (w.getD 0 0)
      else w.getD (k - 1) 0
    have htagStep : Computable₂ tagStep :=
      (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
        (Computable.const e_bar)
        (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 1))
          (hci_bar.comp (computable_list_getD0.comp Computable.fst (Computable.const 0)))
          (computable_list_getD0.comp Computable.fst
            (Computable.pred.comp Computable.snd)))).to₂
    have htag : IsType2Computable (fun u : ℕ → ℕ ↦
        Part.some (prependTag e_bar (prependTag (i_bar (u 0)) (tailStream u)))) := by
      refine isType2Computable_bounded (bound := fun k ↦ k + 1)
        (Computable.succ.comp Computable.id) htagStep fun u k ↦ ?_
      rcases k with _ | _ | m
      · dsimp only [tagStep]; simp
      · dsimp only [tagStep]; simp
      · dsimp only [tagStep]; simp [tailStream_apply]
    exact ⟨_, isType2Computable_some_comp hcF htag, fun i pt ↦ by simp⟩
  obtain ⟨jOf, hcjOf, hjOf⟩ := exists_computable_index_of_family hfam_j
  let retag (x : ℕ → ℕ) : ℕ → ℕ :=
    prependTag (x 0) (prependTag (jOf (x 1)) (tailStream (tailStream x)))
  have hcretag : IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (retag x)) := by
    let rStep (w : List ℕ) (k : ℕ) : ℕ :=
      if k = 0 then w.getD 0 0
      else if k = 1 then jOf (w.getD 1 0)
      else w.getD k 0
    have hrStep : Computable₂ rStep :=
      (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
        (computable_list_getD0.comp Computable.fst (Computable.const 0))
        (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 1))
          (hcjOf.comp (computable_list_getD0.comp Computable.fst (Computable.const 1)))
          (computable_list_getD0.comp Computable.fst Computable.snd))).to₂
    refine isType2Computable_bounded (bound := fun k ↦ k + 2)
      (Computable.succ.comp (Computable.succ.comp Computable.id)) hrStep fun x k ↦ ?_
    rcases k with _ | _ | m
    · dsimp only [rStep, retag]; simp
    · dsimp only [rStep, retag]; simp
    · dsimp only [rStep, retag]; simp [tailStream_apply]
  refine ⟨(compProblem_ρX f g).trans hgX, (compProblem_ρY f g).trans hfY,
    fun x ↦ G (retag x), isType2Computable_some_comp hcG hcretag,
    fun e i p hval ↦ ?_⟩
  obtain ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
  rw [htbFG] at hr_dom hdom_i
  obtain ⟨hr_g, hr_gf⟩ := (compProblem_dom f g) ▸ hr_dom
  have ht_sim : ∀ t ∈ g.toMultifunction r,
      let s := F (prependTag e_bar (prependTag (i_bar i) (pairStream p t)))
      s ∈ evalType2 (jOf i) (pairStream p t) ∧ s ∈ f.dom ∧
        ∀ y ∈ f.toMultifunction s, ∃ q ∈ f.toMultifunction t,
          y ∈ evalType2 i (pairStream p q) := fun t ht ↦ by
    have he_pt := congrFun he_bar (pairStream p t)
    have hval_t : totJumpValid f e_bar (i_bar i) (pairStream p t) := by
      rw [totJumpValid_iff, htbF]
      refine ⟨⟨t, by rw [he_pt]; simp, hr_gf t ht⟩, fun r' hr' q hq ↦ ?_⟩
      rw [he_pt, sndStream_pairStream, Part.mem_some_iff] at hr'
      rw [hr'] at hq
      have hi_app := congrFun (hi_bar i) (pairStream (pairStream p t) q)
      rw [hi_app]
      simp only [fstStream_pairStream, sndStream_pairStream]
      exact hdom_i r hr q (mem_compProblem_toMultifunction_iff.mpr ⟨hr_g, hr_gf, t, ht, hq⟩)
    obtain ⟨hs_dom, hs_sub⟩ := hsimF e_bar (i_bar i) (pairStream p t) hval_t
    have hj_pt := congrFun (hjOf i) (pairStream p t)
    refine ⟨by rw [hj_pt]; exact Part.mem_some _, hs_dom, fun y hy ↦ ?_⟩
    obtain ⟨r', hr', q, hq, hy_eval⟩ := hs_sub y hy
    rw [he_pt, sndStream_pairStream, Part.mem_some_iff] at hr'
    rw [hr'] at hq
    have hi_app := congrFun (hi_bar i) (pairStream (pairStream p t) q)
    rw [hi_app] at hy_eval
    simp only [fstStream_pairStream, sndStream_pairStream] at hy_eval
    exact ⟨q, hq, hy_eval⟩
  have hval_g : totJumpValid g e (jOf i) p := by
    rw [totJumpValid_iff, htbG]
    refine ⟨⟨r, hr, hr_g⟩, fun r' hr' t ht ↦ ?_⟩
    have hr'_eq : r' = r := Part.mem_unique hr' hr
    rw [hr'_eq] at ht
    exact Part.dom_iff_mem.mpr ⟨_, (ht_sim t ht).1⟩
  have hretag_eq : retag (prependTag e (prependTag i p)) = prependTag e (prependTag (jOf i) p) := by
    dsimp only [retag]; simp
  dsimp only
  rw [hretag_eq]
  obtain ⟨hG_dom, hG_sub⟩ := hsimG e (jOf i) p hval_g
  refine ⟨by
      rw [compProblem_dom]
      refine ⟨hG_dom, fun s hs ↦ ?_⟩
      obtain ⟨r', hr', t, ht, hs_ev⟩ := hG_sub s hs
      have hr'_eq : r' = r := Part.mem_unique hr' hr
      rw [hr'_eq] at ht
      have hs_eq := Part.mem_unique hs_ev (ht_sim t ht).1
      exact hs_eq ▸ (ht_sim t ht).2.1,
    fun y hy ↦ ?_⟩
  obtain ⟨_, _, s, hs, hy_s⟩ := mem_compProblem_toMultifunction_iff.mp hy
  obtain ⟨r', hr', t, ht, hs_ev⟩ := hG_sub s hs
  have hr'_eq : r' = r := Part.mem_unique hr' hr
  rw [hr'_eq] at ht
  have hs_eq := Part.mem_unique hs_ev (ht_sim t ht).1
  obtain ⟨q, hq, hy_ev⟩ := (ht_sim t ht).2.2 y (hs_eq ▸ hy_s)
  exact ⟨r, hr, q, mem_compProblem_toMultifunction_iff.mpr ⟨hr_g, hr_gf, t, ht, hq⟩, hy_ev⟩


private lemma computable_listMaxNat : Computable listMaxNat :=
  (computable_list_foldr computable_nat_max 0).of_eq fun l ↦ (listMaxNat_def l).symm

private def limApproxVal (σ : List ℕ) (m : ℕ) : ℕ :=
  let validJs := (List.range σ.length).filter fun j ↦ decide (Nat.pair j m < σ.length)
  if validJs = [] then 0 else σ.getD (Nat.pair (listMaxNat validJs) m) 0

private lemma computable_limApproxVal : Computable₂ limApproxVal := by
  have hvalid : Computable fun sm : List ℕ × ℕ ↦
      (List.range sm.1.length).filter fun j ↦ decide (Nat.pair j sm.2 < sm.1.length) :=
    computable_list_filter
      (computable_list_range.comp (Computable.list_length.comp Computable.fst))
      (computable_nat_lt.comp
        (computable_nat_pair.comp Computable.snd (Computable.snd.comp Computable.fst))
        (Computable.list_length.comp (Computable.fst.comp Computable.fst))).to₂
  exact (computable_ite_prop (computable_eq.comp hvalid (Computable.const ([] : List ℕ)))
    (Computable.const 0)
    (computable_list_getD0.comp Computable.fst
      (computable_nat_pair.comp (computable_listMaxNat.comp hvalid) Computable.snd))).to₂

private def limApproxWord (σ : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).map (limApproxVal σ)

private lemma computable_limApproxWord : Computable₂ limApproxWord :=
  (Computable.list_map (computable_list_range.comp Computable.snd)
    (computable_limApproxVal.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂

private lemma limApproxVal_eventually_eq {e : ℕ} {p r q : ℕ → ℕ}
    (hr : r ∈ evalType2 e p) (hq : q ∈ Problem.lim.toMultifunction r) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, limApproxVal (wordMachineType2 e (prefixWord p n)) m = q m := by
  obtain ⟨J, hJ⟩ := mem_lim_iff_eventually.mp hq m
  obtain ⟨N, hN⟩ := evalType2_dom_iff.mp (Part.dom_iff_mem.mpr ⟨r, hr⟩) (Nat.pair J m)
  refine ⟨N, fun n hn ↦ ?_⟩
  let σ := wordMachineType2 e (prefixWord p n)
  have hσ_gt : Nat.pair J m < σ.length :=
    lt_of_lt_of_le hN ((isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 e)
      ((prefixWord_isPrefix_iff (p := p)).mpr hn)).length_le)
  have hJ_lt : J < σ.length := lt_of_le_of_lt (Nat.left_le_pair J m) hσ_gt
  let validJs := (List.range σ.length).filter fun j ↦ decide (Nat.pair j m < σ.length)
  have hJ_mem : J ∈ validJs := List.mem_filter.mpr ⟨List.mem_range.mpr hJ_lt, decide_eq_true hσ_gt⟩
  have hne : validJs ≠ [] := List.ne_nil_of_mem hJ_mem
  have hj_ge : J ≤ listMaxNat validJs := listMaxNat_le hJ_mem
  have hj_mem : listMaxNat validJs ∈ validJs := listMaxNat_mem hne
  have hj_lt : Nat.pair (listMaxNat validJs) m < σ.length :=
    of_decide_eq_true (List.mem_filter.mp hj_mem).2
  have hval : limApproxVal σ m = σ.getD (Nat.pair (listMaxNat validJs) m) 0 := by
    dsimp only [limApproxVal]
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)
  rw [hval]
  dsimp only [σ] at hj_lt ⊢
  rw [wm_eq_prefixWord_of_mem_evalType2 hr n, getD_prefixWord r hj_lt 0]
  exact hJ (listMaxNat validJs) hj_ge

private lemma limApproxVal_eventually_eq_lt {e : ℕ} {p r q : ℕ → ℕ}
    (hr : r ∈ evalType2 e p) (hq : q ∈ Problem.lim.toMultifunction r) (M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m < M, limApproxVal (wordMachineType2 e (prefixWord p n)) m = q m := by
  induction M with
  | zero => exact ⟨0, fun _ _ m hm ↦ (Nat.not_lt_zero m hm).elim⟩
  | succ M ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := limApproxVal_eventually_eq hr hq M
    refine ⟨max N₁ N₂, fun n hn m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hN₁ n ((le_max_left _ _).trans hn) m hlt
    · exact hN₂ n ((le_max_right _ _).trans hn)

private def limSimGen (wm : ℕ → List ℕ → List ℕ) (w : List ℕ) (idx : ℕ) : ℕ :=
  let n := idx.unpair.1
  let k := idx.unpair.2
  let wp := (w.drop 2).take n
  let σ := wm (w.getD 0 0) wp
  let wy := limApproxWord σ n
  (wm (w.getD 1 0) (interleaveWordsLim wp wy n)).getD k 0

private lemma computable_limSimGen {wm : ℕ → List ℕ → List ℕ} (hwm : Computable₂ wm) :
    Computable₂ (limSimGen wm) := by
  have hn : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hk : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hwp : Computable fun wi : List ℕ × ℕ ↦ (wi.1.drop 2).take wi.2.unpair.1 :=
    computable_list_take.comp hn
      (computable_list_drop.comp (Computable.const 2) Computable.fst)
  have hσ : Computable fun wi : List ℕ × ℕ ↦
      wm (wi.1.getD 0 0) ((wi.1.drop 2).take wi.2.unpair.1) :=
    hwm.comp (computable_list_getD0.comp Computable.fst (Computable.const 0)) hwp
  have hwy : Computable fun wi : List ℕ × ℕ ↦
      limApproxWord (wm (wi.1.getD 0 0) ((wi.1.drop 2).take wi.2.unpair.1)) wi.2.unpair.1 :=
    computable_limApproxWord.comp hσ hn
  have hint : Computable fun wi : List ℕ × ℕ ↦
      interleaveWordsLim ((wi.1.drop 2).take wi.2.unpair.1)
        (limApproxWord (wm (wi.1.getD 0 0) ((wi.1.drop 2).take wi.2.unpair.1))
          wi.2.unpair.1) wi.2.unpair.1 :=
    computable_interleaveWordsLim_comp hwp hwy hn
  have houtI : Computable fun wi : List ℕ × ℕ ↦
      wm (wi.1.getD 1 0)
        (interleaveWordsLim ((wi.1.drop 2).take wi.2.unpair.1)
          (limApproxWord (wm (wi.1.getD 0 0) ((wi.1.drop 2).take wi.2.unpair.1))
            wi.2.unpair.1) wi.2.unpair.1) :=
    hwm.comp (computable_list_getD0.comp Computable.fst (Computable.const 1)) hint
  exact (computable_list_getD0.comp houtI hk).to₂

/-- The Baire-space limit problem `Problem.lim` belongs to $\mathcal{P}$
(`jump.tex:1802-1825`). -/
theorem hasTotalForwardJumpSim_lim : HasTotalForwardJumpSim Problem.lim := by
  let Φ (x : ℕ → ℕ) (idx : ℕ) : ℕ :=
    let n := idx.unpair.1
    let k := idx.unpair.2
    let wp := prefixWord (tailStream (tailStream x)) n
    let σ := wordMachineType2 (x 0) wp
    (wordMachineType2 (x 1) (interleaveWordsLim wp (limApproxWord σ n) n)).getD k 0
  have hcΦ : IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (Φ x)) := by
    refine isType2Computable_bounded (bound := fun idx ↦ idx.unpair.1 + 2)
      (Computable.succ.comp (Computable.succ.comp (Computable.fst.comp Computable.unpair)))
      (computable_limSimGen computable_wordMachineType2) fun x idx ↦ ?_
    have hdrop : ((prefixWord x (idx.unpair.1 + 2)).drop 2).take idx.unpair.1 =
        prefixWord (tailStream (tailStream x)) idx.unpair.1 := by
      refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
      simp [tailStream_apply, add_comm 2 j]
    dsimp only [limSimGen, Φ]
    rw [getD_prefixWord x (by omega : 0 < idx.unpair.1 + 2) 0,
      getD_prefixWord x (by omega : 1 < idx.unpair.1 + 2) 0, hdrop]
  refine ⟨Problem.lim_ρX, Problem.lim_ρY, Φ, hcΦ, fun e i p hval ↦ ?_⟩
  obtain ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
  rw [toBaire_eq_self Problem.lim_ρX Problem.lim_ρY] at hr_dom hdom_i
  obtain ⟨q, hq⟩ := mem_lim_dom_iff_exists.mp hr_dom
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (hdom_i r hr q hq)
  have hy_lim : y ∈ Problem.lim.toMultifunction (Φ (prependTag e (prependTag i p))) := by
    rw [mem_lim_iff_eventually]
    intro k
    obtain ⟨M₀, hM₀⟩ := mem_evalType2_iff_exists_getElem?.mp hy k
    have hM₀_even : (wordMachineType2 i (prefixWord (pairStream p q) (2 * M₀)))[k]? =
        some (y k) :=
      (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some
        ((prefixWord_isPrefix_iff (p := pairStream p q)).mpr (by omega : M₀ ≤ 2 * M₀)) hM₀
    obtain ⟨N₁, hN₁⟩ := limApproxVal_eventually_eq_lt hr hq M₀
    refine ⟨max M₀ N₁, fun n hn ↦ ?_⟩
    have hnM : M₀ ≤ n := (le_max_left _ _).trans hn
    have hnN : N₁ ≤ n := (le_max_right _ _).trans hn
    dsimp only [Φ]
    simp only [Nat.unpair_pair, prependTag_zero, prependTag_succ, tailStream_prependTag]
    let σ := wordMachineType2 e (prefixWord p n)
    have hint_eq : interleaveWordsLim (prefixWord p n) (limApproxWord σ n) M₀ =
        prefixWord (pairStream p q) (2 * M₀) := by
      rw [← interleaveWordsLim_prefixWord p q le_rfl le_rfl]
      refine interleaveWordsLim_eq_of_eq (fun m hm ↦ ?_) (fun m hm ↦ ?_)
      · rw [getD_prefixWord p (hm.trans_le hnM) 0, getD_prefixWord p hm 0]
      · dsimp only [limApproxWord]
        have hmn : m < n := hm.trans_le hnM
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmn,
          Option.map_some, Option.getD_some, hN₁ n hnN m hm, getD_prefixWord q hm 0]
    have hpfx : prefixWord (pairStream p q) (2 * M₀) <+:
        interleaveWordsLim (prefixWord p n) (limApproxWord σ n) n :=
      hint_eq ▸ interleaveWordsLim_prefix_of_le _ _ hnM
    have hget := (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some hpfx hM₀_even
    rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
  exact ⟨mem_lim_dom_iff_exists.mpr ⟨y, hy_lim⟩,
    fun y' hy' ↦ ⟨r, hr, q, hq, lim_unique hy' hy_lim ▸ hy⟩⟩

end ForwardJumpSimClass

section IteratedLimits

/-- Iterated sequential composition of `Problem.lim` (`k = 0` is `Problem.lim`, `k + 1` is
`compProblem Problem.lim (limIter k)`). -/
noncomputable def limIter : ℕ → Problem (ℕ → ℕ) (ℕ → ℕ)
  | 0 => Problem.lim
  | k + 1 => compProblem Problem.lim (limIter k)

@[simp] private lemma limIter_ρX (k : ℕ) : (limIter k).ρX = Representation.idBaire := by
  cases k with
  | zero => exact Problem.lim_ρX
  | succ k => exact (compProblem_ρX _ _).trans (limIter_ρX k)

@[simp] private lemma limIter_ρY (k : ℕ) : (limIter k).ρY = Representation.idBaire := by
  cases k with
  | zero => exact Problem.lim_ρY
  | succ k => exact (compProblem_ρY _ _).trans Problem.lim_ρY

@[simp] private lemma toBaire_limIter (k : ℕ) : (limIter k).toBaire = limIter k :=
  toBaire_eq_self (limIter_ρX k) (limIter_ρY k)

private lemma limIter_unique {k : ℕ} {x y₁ y₂ : ℕ → ℕ}
    (h₁ : y₁ ∈ (limIter k).toMultifunction x) (h₂ : y₂ ∈ (limIter k).toMultifunction x) :
    y₁ = y₂ := by
  induction k generalizing y₁ y₂ with
  | zero => exact lim_unique h₁ h₂
  | succ k ih =>
    obtain ⟨_, _, t₁, ht₁, hy₁⟩ := mem_compProblem_toMultifunction_iff.mp h₁
    obtain ⟨_, _, t₂, ht₂, hy₂⟩ := mem_compProblem_toMultifunction_iff.mp h₂
    obtain rfl : t₁ = t₂ := ih ht₁ ht₂
    exact lim_unique hy₁ hy₂

private lemma mem_limIter_dom_iff_exists {k : ℕ} {x : ℕ → ℕ} :
    x ∈ (limIter k).dom ↔ ∃ y : ℕ → ℕ, y ∈ (limIter k).toMultifunction x := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]

private lemma hasTotalForwardJumpSim_limIter (k : ℕ) : HasTotalForwardJumpSim (limIter k) := by
  induction k with
  | zero => exact hasTotalForwardJumpSim_lim
  | succ k ih => exact hasTotalForwardJumpSim_lim.compProblem ih

private def TotalBaireStrongRed (f g : Problem (ℕ → ℕ) (ℕ → ℕ)) : Prop :=
  ∃ (H K : (ℕ → ℕ) → (ℕ → ℕ)),
    IsType2Computable (fun x ↦ Part.some (H x)) ∧
    IsType2Computable (fun y ↦ Part.some (K y)) ∧
    ∀ x ∈ f.dom, H x ∈ g.dom ∧ ∀ y ∈ g.toMultifunction (H x), K y ∈ f.toMultifunction x

private lemma lim_eventually_eq_lt {x q : ℕ → ℕ} (hq : q ∈ Problem.lim.toMultifunction x) (M : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ m < M, x (Nat.pair j m) = q m := by
  induction M with
  | zero => exact ⟨0, fun _ _ m hm ↦ (Nat.not_lt_zero m hm).elim⟩
  | succ M ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := mem_lim_iff_eventually.mp hq M
    refine ⟨max N₁ N₂, fun j hj m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact hN₁ j ((le_max_left _ _).trans hj) m hlt
    · exact hN₂ j ((le_max_right _ _).trans hj)

private lemma exists_postcomp_limIter (k : ℕ) {F : (ℕ → ℕ) → (ℕ → ℕ)}
    (hcF : IsType2Computable (fun q ↦ Part.some (F q))) :
    ∃ G : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun x ↦ Part.some (G x)) ∧
      ∀ x q, q ∈ (limIter k).toMultifunction x → F q ∈ (limIter k).toMultifunction (G x) := by
  have hbase : ∀ {F₀ : (ℕ → ℕ) → (ℕ → ℕ)},
      IsType2Computable (fun q ↦ Part.some (F₀ q)) →
      ∃ G₀ : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun x ↦ Part.some (G₀ x)) ∧
        ∀ x q, q ∈ Problem.lim.toMultifunction x → F₀ q ∈ Problem.lim.toMultifunction (G₀ x) := by
    intro F₀ hcF₀
    obtain ⟨eF, heF⟩ := exists_evalType2_eq hcF₀
    let gStep (w : List ℕ) (idx : ℕ) : ℕ :=
      let j := idx.unpair.1
      let row := (List.range j).map fun m ↦ w.getD (Nat.pair j m) 0
      (wordMachineType2 eF row).getD idx.unpair.2 0
    have hgStep : Computable₂ gStep := by
      have hj : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.1 :=
        Computable.fst.comp (Computable.unpair.comp Computable.snd)
      have hrow : Computable fun wi : List ℕ × ℕ ↦
          (List.range wi.2.unpair.1).map fun m ↦ wi.1.getD (Nat.pair wi.2.unpair.1 m) 0 :=
        Computable.list_map (computable_list_range.comp hj)
          (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
            (computable_nat_pair.comp (hj.comp Computable.fst) Computable.snd)).to₂
      exact (computable_list_getD0.comp
        (computable_wordMachineType2.comp (Computable.const eF) hrow)
        (Computable.snd.comp (Computable.unpair.comp Computable.snd))).to₂
    let G₀ (x : ℕ → ℕ) (idx : ℕ) : ℕ :=
      let j := idx.unpair.1
      (wordMachineType2 eF ((List.range j).map fun m ↦ x (Nat.pair j m))).getD idx.unpair.2 0
    have hcG₀ : IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (G₀ x)) := by
      have hbd : Computable (fun idx : ℕ ↦ Nat.pair idx.unpair.1 idx.unpair.1 + 1) :=
        Computable.succ.comp (computable_nat_pair.comp
          (Computable.fst.comp Computable.unpair) (Computable.fst.comp Computable.unpair))
      refine isType2Computable_bounded hbd hgStep fun x idx ↦ ?_
      dsimp only [gStep, G₀]
      congr 2
      refine List.map_congr_left fun m hm ↦ ?_
      have hmj : m < idx.unpair.1 := List.mem_range.mp hm
      have hlt : Nat.pair idx.unpair.1 m < Nat.pair idx.unpair.1 idx.unpair.1 + 1 :=
        Nat.lt_succ_of_lt (Nat.pair_lt_pair_right idx.unpair.1 hmj)
      exact getD_prefixWord x hlt 0
    refine ⟨G₀, hcG₀, fun x q hq ↦ mem_lim_iff_eventually.mpr fun c ↦ ?_⟩
    have hFq : F₀ q ∈ evalType2 eF q := by rw [heF]; exact Part.mem_some _
    obtain ⟨M, hM⟩ := mem_evalType2_iff_exists_getElem?.mp hFq c
    obtain ⟨J, hJ⟩ := lim_eventually_eq_lt hq M
    refine ⟨max M J, fun j hj ↦ ?_⟩
    have hjM : M ≤ j := (le_max_left _ _).trans hj
    have hjJ : J ≤ j := (le_max_right _ _).trans hj
    dsimp only [G₀]; rw [Nat.unpair_pair]
    have hpfx : prefixWord q M <+: (List.range j).map fun m ↦ x (Nat.pair j m) := by
      refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [hjM]) fun m hm₁ _ ↦ ?_)
      rw [length_prefixWord] at hm₁
      simp [hJ j hjJ m hm₁]
    have hget := (isPrefixMonotone_wordMachineType2 eF).getElem?_eq_some hpfx hM
    rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
  induction k generalizing F with
  | zero => exact hbase hcF
  | succ k ih =>
    obtain ⟨G₀, hcG₀, hG₀⟩ := hbase hcF
    obtain ⟨G, hcG, hG⟩ := ih hcG₀
    refine ⟨G, hcG, fun x q hq ↦ ?_⟩
    obtain ⟨_, _, t, ht, hqt⟩ := mem_compProblem_toMultifunction_iff.mp hq
    have hGt := hG x t ht
    refine mem_compProblem_toMultifunction_iff.mpr
      ⟨mem_limIter_dom_iff_exists.mpr ⟨G₀ t, hGt⟩, ?_, G₀ t, hGt, hG₀ t q hqt⟩
    intro s hs
    obtain rfl : s = G₀ t := limIter_unique hs hGt
    exact mem_lim_dom_iff_exists.mpr ⟨F q, hG₀ t q hqt⟩

private lemma exists_pairLeft_limIter (k : ℕ) :
    ∃ C : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun ax ↦ Part.some (C ax)) ∧
      ∀ a x q, q ∈ (limIter k).toMultifunction x →
        pairStream a q ∈ (limIter k).toMultifunction (C (pairStream a x)) := by
  have hC₀ : ∃ C₀ : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun ax ↦ Part.some (C₀ ax)) ∧
      ∀ a x q, q ∈ Problem.lim.toMultifunction x →
        pairStream a q ∈ Problem.lim.toMultifunction (C₀ (pairStream a x)) := by
    let cStep (w : List ℕ) (idx : ℕ) : ℕ :=
      let j := idx.unpair.1
      let m := idx.unpair.2
      if m % 2 = 0 then w.getD (2 * (m / 2)) 0
      else w.getD (2 * Nat.pair j (m / 2) + 1) 0
    have hcStep : Computable₂ cStep := by
      have hj : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.1 :=
        Computable.fst.comp (Computable.unpair.comp Computable.snd)
      have hm : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.2 :=
        Computable.snd.comp (Computable.unpair.comp Computable.snd)
      have hm2 : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.2 / 2 :=
        computable_nat_div.comp hm (Computable.const 2)
      exact (computable_ite_prop
        (computable_eq.comp (computable_nat_mod.comp hm (Computable.const 2)) (Computable.const 0))
        (computable_list_getD0.comp Computable.fst
          (computable_nat_mul.comp (Computable.const 2) hm2))
        (computable_list_getD0.comp Computable.fst
          (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
            (computable_nat_pair.comp hj hm2))))).to₂
    let C₀ (ax : ℕ → ℕ) (idx : ℕ) : ℕ :=
      let j := idx.unpair.1
      let m := idx.unpair.2
      if m % 2 = 0 then fstStream ax (m / 2) else sndStream ax (Nat.pair j (m / 2))
    have hcC₀ : IsType2Computable (fun ax : ℕ → ℕ ↦ Part.some (C₀ ax)) := by
      let bd (idx : ℕ) : ℕ :=
        max (2 * (idx.unpair.2 / 2) + 1) (2 * Nat.pair idx.unpair.1 (idx.unpair.2 / 2) + 2)
      have hbd : Computable bd := by
        have hm2 := computable_nat_div.comp
          (Computable.snd.comp (Computable.unpair : Computable Nat.unpair)) (Computable.const 2)
        exact computable_nat_max.comp
          (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2) hm2))
          (Computable.succ.comp (Computable.succ.comp (computable_nat_mul.comp
            (Computable.const 2) (computable_nat_pair.comp
              (Computable.fst.comp Computable.unpair) hm2))))
      refine isType2Computable_bounded hbd hcStep fun ax idx ↦ ?_
      dsimp only [cStep, C₀, bd]
      split_ifs
      · rw [getD_prefixWord ax (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) 0,
          fstStream_apply]
      · rw [getD_prefixWord ax (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) 0,
          sndStream_apply]
    refine ⟨C₀, hcC₀, fun a x q hq ↦ mem_lim_iff_eventually.mpr fun m ↦ ?_⟩
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d := ⟨m / 2, by omega⟩
      refine ⟨0, fun j _ ↦ ?_⟩
      dsimp only [C₀]
      simp [Nat.unpair_pair, hm0, show 2 * d / 2 = d by omega]
    · obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d + 1 := ⟨m / 2, by omega⟩
      obtain ⟨N, hN⟩ := mem_lim_iff_eventually.mp hq d
      refine ⟨N, fun j hj ↦ ?_⟩
      have hne : (2 * d + 1) % 2 ≠ 0 := by omega
      dsimp only [C₀]
      rw [Nat.unpair_pair, ite_eq_right_of_eq_false _ _ (eq_false hne),
        show (2 * d + 1) / 2 = d by omega, sndStream_pairStream, pairStream_two_mul_add_one]
      exact hN j hj
  obtain ⟨C₀, hcC₀, hC₀_spec⟩ := hC₀
  induction k with
  | zero => exact ⟨C₀, hcC₀, hC₀_spec⟩
  | succ k ih =>
    obtain ⟨Ck, hcCk, hCk_spec⟩ := ih
    obtain ⟨G, hcG, hG_spec⟩ := exists_postcomp_limIter k hcC₀
    refine ⟨fun ax ↦ G (Ck ax), isType2Computable_some_comp hcG hcCk, fun a x q hq ↦ ?_⟩
    obtain ⟨_, _, t, ht, hqt⟩ := mem_compProblem_toMultifunction_iff.mp hq
    have hCk_mem := hCk_spec a x t ht
    have hG_mem := hG_spec (Ck (pairStream a x)) (pairStream a t) hCk_mem
    have hC₀_mem := hC₀_spec a t q hqt
    refine mem_compProblem_toMultifunction_iff.mpr
      ⟨mem_limIter_dom_iff_exists.mpr ⟨C₀ (pairStream a t), hG_mem⟩, ?_,
        C₀ (pairStream a t), hG_mem, hC₀_mem⟩
    intro s hs
    obtain rfl : s = C₀ (pairStream a t) := limIter_unique hs hG_mem
    exact mem_lim_dom_iff_exists.mpr ⟨pairStream a q, hC₀_mem⟩


private lemma totalBaireStrongRed_limIter_compProdIter (k : ℕ) :
    TotalBaireStrongRed (limIter k) (compProdIter Problem.lim (k + 1)) := by
  induction k with
  | zero =>
    rw [compProdIter_one, toBaire_eq_self Problem.lim_ρX Problem.lim_ρY]
    exact ⟨id, id, IsType2Computable.id, IsType2Computable.id, fun _ hx ↦ ⟨hx, fun _ hy ↦ hy⟩⟩
  | succ k ih =>
    obtain ⟨Hk, Kk, hcHk, hcKk, hspec⟩ := ih
    rw [compProdIter_add_two]
    have hK_fam : IsType2Computable (fun xw : ℕ → ℕ ↦ Part.some (Kk (sndStream xw))) :=
      isType2Computable_some_comp hcKk isType2Computable_sndStream
    obtain ⟨γ, hcγ, hγ⟩ := exists_isType2Computable_evalCont_curry hK_fam
    refine ⟨fun x ↦ pairStream (γ x) (Hk x), fstStream,
      isType2Computable_some_pair hcγ hcHk, isType2Computable_fstStream, fun x hx ↦ ?_⟩
    obtain ⟨hx_k, hx_sub⟩ := (compProblem_dom Problem.lim (limIter k)) ▸ hx
    obtain ⟨hHk_dom, hKk_sub⟩ := hspec x hx_k
    have hHk_rdom : Hk x ∈ (compProdIter Problem.lim (k + 1)).realizerDom := by
      rwa [← toBaire_toMultifunction_dom, toBaire_compProdIter, ← Problem.dom_eq]
    refine ⟨by
        rw [compProd_dom]
        refine ⟨by simpa using hHk_rdom, fun w hw ↦ ?_⟩
        simp only [sndStream_pairStream, fstStream_pairStream, toBaire_compProdIter] at hw ⊢
        have ht := hKk_sub w hw
        have hlt_dom : Kk w ∈ Problem.lim.realizerDom := by
          rw [← toBaire_toMultifunction_dom, toBaire_eq_self Problem.lim_ρX Problem.lim_ρY,
            ← Problem.dom_eq]
          exact hx_sub (Kk w) ht
        exact ⟨Kk w, by rw [hγ]; simp, hlt_dom⟩,
      fun yw hyw ↦ ?_⟩
    rw [mem_compProd_toMultifunction_iff, fstStream_pairStream, sndStream_pairStream,
      toBaire_compProdIter, toBaire_eq_self Problem.lim_ρX Problem.lim_ρY] at hyw
    obtain ⟨_, _, hw, u, hu_ev, hy_u⟩ := hyw
    rw [hγ, sndStream_pairStream, Part.mem_some_iff] at hu_ev
    subst hu_ev
    exact mem_compProblem_toMultifunction_iff.mpr
      ⟨hx_k, hx_sub, Kk (sndStream yw), hKk_sub _ hw, hy_u⟩

private lemma exists_approxLimCont :
    ∃ A : (ℕ → ℕ) → (ℕ → ℕ), IsType2Computable (fun Pw ↦ Part.some (A Pw)) ∧
      ∀ (P w u y : ℕ → ℕ), u ∈ evalCont P w → y ∈ Problem.lim.toMultifunction u →
        pairStream y w ∈ Problem.lim.toMultifunction (A (pairStream P w)) := by
  obtain ⟨ec, hec⟩ := exists_evalType2_eq isType2Computable_evalCont_pair
  let aStep (W : List ℕ) (idx : ℕ) : ℕ :=
    let n := idx.unpair.1
    let m := idx.unpair.2
    if m % 2 = 0 then limApproxVal (wordMachineType2 ec (W.take n)) (m / 2)
    else W.getD (2 * (m / 2) + 1) 0
  have haStep : Computable₂ aStep := by
    have hn : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hm : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have hm2 : Computable fun wi : List ℕ × ℕ ↦ wi.2.unpair.2 / 2 :=
      computable_nat_div.comp hm (Computable.const 2)
    have hwm : Computable fun wi : List ℕ × ℕ ↦ wordMachineType2 ec (wi.1.take wi.2.unpair.1) :=
      computable_wordMachineType2.comp (Computable.const ec)
        (computable_list_take.comp hn Computable.fst)
    exact (computable_ite_prop
      (computable_eq.comp (computable_nat_mod.comp hm (Computable.const 2)) (Computable.const 0))
      (computable_limApproxVal.comp hwm hm2)
      (computable_list_getD0.comp Computable.fst
        (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2) hm2)))).to₂
  let A (Pw : ℕ → ℕ) (idx : ℕ) : ℕ :=
    let n := idx.unpair.1
    let m := idx.unpair.2
    if m % 2 = 0 then limApproxVal (wordMachineType2 ec (prefixWord Pw n)) (m / 2)
    else sndStream Pw (m / 2)
  have hcA : IsType2Computable (fun Pw : ℕ → ℕ ↦ Part.some (A Pw)) := by
    let bd (idx : ℕ) : ℕ := max idx.unpair.1 (2 * (idx.unpair.2 / 2) + 2)
    have hbd : Computable bd :=
      computable_nat_max.comp (Computable.fst.comp Computable.unpair)
        (Computable.succ.comp (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
          (computable_nat_div.comp (Computable.snd.comp Computable.unpair) (Computable.const 2)))))
    refine isType2Computable_bounded hbd haStep fun Pw idx ↦ ?_
    dsimp only [aStep, A, bd]
    split_ifs
    · rw [take_prefixWord_of_le Pw (le_max_left _ _)]
    · rw [getD_prefixWord Pw (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) 0,
        sndStream_apply]
  refine ⟨A, hcA, fun P w u y hu hy ↦ mem_lim_iff_eventually.mpr fun m ↦ ?_⟩
  have hu_ec : u ∈ evalType2 ec (pairStream P w) := by
    have hec_pw := congrFun hec (pairStream P w)
    rw [hec_pw, fstStream_pairStream, sndStream_pairStream]; exact hu
  rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d := ⟨m / 2, by omega⟩
    obtain ⟨N, hN⟩ := limApproxVal_eventually_eq hu_ec hy d
    refine ⟨N, fun n hn ↦ ?_⟩
    dsimp only [A]
    rw [Nat.unpair_pair, ite_eq_left_of_eq_true _ _ (eq_true hm0), show 2 * d / 2 = d by omega,
      pairStream_two_mul]
    exact hN n hn
  · obtain ⟨d, rfl⟩ : ∃ d, m = 2 * d + 1 := ⟨m / 2, by omega⟩
    refine ⟨0, fun n _ ↦ ?_⟩
    have hne : (2 * d + 1) % 2 ≠ 0 := by omega
    dsimp only [A]
    rw [Nat.unpair_pair, ite_eq_right_of_eq_false _ _ (eq_false hne),
      show (2 * d + 1) / 2 = d by omega, sndStream_pairStream, pairStream_two_mul_add_one]

private lemma totalBaireStrongRed_compProdIter_limIter (k : ℕ) :
    TotalBaireStrongRed (compProdIter Problem.lim (k + 1)) (limIter k) := by
  obtain ⟨A, hcA, hA_spec⟩ := exists_approxLimCont
  induction k with
  | zero =>
    rw [compProdIter_one, toBaire_eq_self Problem.lim_ρX Problem.lim_ρY]
    exact ⟨id, id, IsType2Computable.id, IsType2Computable.id, fun _ hx ↦ ⟨hx, fun _ hy ↦ hy⟩⟩
  | succ k ih =>
    obtain ⟨Hk, Kk, hcHk, hcKk, hspec⟩ := ih
    obtain ⟨Ck, hcCk, hCk_spec⟩ := exists_pairLeft_limIter k
    let mapPt (Pt : ℕ → ℕ) : ℕ → ℕ := A (pairStream (fstStream Pt) (Kk (sndStream Pt)))
    have hcMapPt : IsType2Computable (fun Pt : ℕ → ℕ ↦ Part.some (mapPt Pt)) := by
      dsimp only [mapPt]
      exact isType2Computable_some_comp hcA (isType2Computable_some_pair isType2Computable_fstStream
        (isType2Computable_some_comp hcKk isType2Computable_sndStream))
    obtain ⟨G, hcG, hG_spec⟩ := exists_postcomp_limIter k hcMapPt
    let Hnext (px : ℕ → ℕ) : ℕ → ℕ := G (Ck (pairStream (fstStream px) (Hk (sndStream px))))
    have hcHnext : IsType2Computable (fun px : ℕ → ℕ ↦ Part.some (Hnext px)) := by
      dsimp only [Hnext]
      exact isType2Computable_some_comp hcG (isType2Computable_some_comp hcCk
        (isType2Computable_some_pair isType2Computable_fstStream
          (isType2Computable_some_comp hcHk isType2Computable_sndStream)))
    rw [compProdIter_add_two]
    refine ⟨Hnext, id, hcHnext, IsType2Computable.id, fun px hpx ↦ ?_⟩
    obtain ⟨hpx_rdom, hpx_all⟩ := (compProd_dom Problem.lim (compProdIter Problem.lim (k + 1))) ▸
      hpx
    have hpx_dom : sndStream px ∈ (compProdIter Problem.lim (k + 1)).dom := by
      rwa [Problem.dom_eq, ← toBaire_compProdIter (f := Problem.lim) (n := k + 1),
        toBaire_toMultifunction_dom]
    obtain ⟨hHk_dom, hKk_sub⟩ := hspec (sndStream px) hpx_dom
    obtain ⟨t₀, ht₀⟩ := mem_limIter_dom_iff_exists.mp hHk_dom
    have hw₀ :
        Kk t₀ ∈ (compProdIter Problem.lim (k + 1)).toBaire.toMultifunction (sndStream px) := by
      rw [toBaire_compProdIter]; exact hKk_sub t₀ ht₀
    obtain ⟨u₀, hu₀, hu₀_rdom⟩ := hpx_all (Kk t₀) hw₀
    have hu₀_dom : u₀ ∈ Problem.lim.dom := by
      rwa [Problem.dom_eq, ← toBaire_eq_self Problem.lim_ρX Problem.lim_ρY,
        toBaire_toMultifunction_dom]
    obtain ⟨y₀, hy₀⟩ := mem_lim_dom_iff_exists.mp hu₀_dom
    have hCk_mem := hCk_spec (fstStream px) (Hk (sndStream px)) t₀ ht₀
    have hG_mem := hG_spec _ _ hCk_mem
    have hmap_eq :
        mapPt (pairStream (fstStream px) t₀) = A (pairStream (fstStream px) (Kk t₀)) := by
      dsimp only [mapPt]; rw [fstStream_pairStream, sndStream_pairStream]
    rw [hmap_eq] at hG_mem
    have hA_mem := hA_spec (fstStream px) (Kk t₀) u₀ y₀ hu₀ hy₀
    have hcomp_mem : pairStream y₀ (Kk t₀) ∈
        (compProblem Problem.lim (limIter k)).toMultifunction (Hnext px) := by
      refine mem_compProblem_toMultifunction_iff.mpr
        ⟨mem_limIter_dom_iff_exists.mpr ⟨_, hG_mem⟩, fun s hs ↦ ?_, _, hG_mem, hA_mem⟩
      obtain rfl : s = A (pairStream (fstStream px) (Kk t₀)) := limIter_unique hs hG_mem
      exact mem_lim_dom_iff_exists.mpr ⟨_, hA_mem⟩
    refine ⟨mem_limIter_dom_iff_exists.mpr ⟨_, hcomp_mem⟩, fun z hz ↦ ?_⟩
    obtain rfl : z = pairStream y₀ (Kk t₀) :=
      limIter_unique (k := k + 1) hz hcomp_mem
    dsimp only [id]
    rw [mem_compProd_toMultifunction_iff, fstStream_pairStream, sndStream_pairStream,
      toBaire_eq_self Problem.lim_ρX Problem.lim_ρY]
    exact ⟨hpx_rdom, hpx_all, hw₀, u₀, hu₀, hy₀⟩

/-- **Theorem 4.17** (`thm:tj(lim)`, `jump.tex:1785-1864`): for every $n \ge 1$,
$\mathsf{tJ}(\lim^{[n]}) \equiv_{\mathrm{W}} \mathsf{T}(\lim^{[n]})$. -/
theorem weihrauchEquiv_totJump_compProdIter_lim_totalize {n : ℕ} (hn : 1 ≤ n) :
    WeihrauchEquiv (totJump (compProdIter Problem.lim n))
      (totalize (compProdIter Problem.lim n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨H₁, K₁, hcH₁, hcK₁, hs₁⟩ := totalBaireStrongRed_limIter_compProdIter k
  obtain ⟨H₂, K₂, hcH₂, hcK₂, hs₂⟩ := totalBaireStrongRed_compProdIter_limIter k
  have hred₁ : StrongWeihrauchReducible (limIter k) (compProdIter Problem.lim (k + 1)) :=
    strong_baire_of_total (limIter_ρX k) (limIter_ρY k)
      (compProdIter_ρX Problem.lim (k + 1)) (compProdIter_ρY Problem.lim (k + 1)) hcH₁ hcK₁ hs₁
  have hred₂ : StrongWeihrauchReducible (compProdIter Problem.lim (k + 1)) (limIter k) :=
    strong_baire_of_total
      (compProdIter_ρX Problem.lim (k + 1)) (compProdIter_ρY Problem.lim (k + 1))
      (limIter_ρX k) (limIter_ρY k) hcH₂ hcK₂ hs₂
  have htot₁ : StrongWeihrauchReducible (totalize (limIter k))
      (totalize (compProdIter Problem.lim (k + 1))) :=
    strongWeihrauchReducible_totalize_of_total_baire (limIter_ρX k) (limIter_ρY k)
      (compProdIter_ρX Problem.lim (k + 1)) (compProdIter_ρY Problem.lim (k + 1)) hcH₁ hcK₁ hs₁
  have htot₂ : StrongWeihrauchReducible (totalize (compProdIter Problem.lim (k + 1)))
      (totalize (limIter k)) :=
    strongWeihrauchReducible_totalize_of_total_baire
      (compProdIter_ρX Problem.lim (k + 1)) (compProdIter_ρY Problem.lim (k + 1))
      (limIter_ρX k) (limIter_ρY k) hcH₂ hcK₂ hs₂
  have htj_eq : WeihrauchEquiv (totJump (compProdIter Problem.lim (k + 1))) (totJump (limIter k)) :=
    weihrauchEquiv_totJump_of_weihrauchEquiv ⟨hred₂.weihrauchReducible, hred₁.weihrauchReducible⟩
  have htot_eq : WeihrauchEquiv (totalize (limIter k))
      (totalize (compProdIter Problem.lim (k + 1))) :=
    ⟨htot₁.weihrauchReducible, htot₂.weihrauchReducible⟩
  exact (htj_eq.trans (hasTotalForwardJumpSim_limIter k).weihrauchEquiv_totJump_totalize).trans
    htot_eq

/-- Base case $n = 1$ of **Theorem 4.17**:
$\mathsf{tJ}(\lim) \equiv_{\mathrm{W}} \mathsf{T}\lim$. -/
theorem weihrauchEquiv_totJump_lim_totalize :
    WeihrauchEquiv (totJump Problem.lim) (totalize Problem.lim) :=
  hasTotalForwardJumpSim_lim.weihrauchEquiv_totJump_totalize

end IteratedLimits


section BaireChoiceJump

private def baireEvenWord (w : List ℕ) (m : ℕ) : List ℕ :=
  (List.range m).map fun j ↦ w.getD (2 * j) 0

private lemma computable_baireEvenWord : Computable₂ baireEvenWord :=
  (Computable.list_map (computable_list_range.comp Computable.snd)
    (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
      (computable_nat_mul.comp (Computable.const 2) Computable.snd)).to₂).to₂

private def baireLevelOk (outE outI w : List ℕ) (m : ℕ) : Bool :=
  let wx := baireEvenWord w m
  ((List.range (m + 1)).all fun n ↦
    let idx := Encodable.encode (wx.take n)
    decide (outE.length ≤ idx) || decide (outE.getD idx 0 = 1)) &&
  ((List.range m).all fun k ↦
    decide (outI.length ≤ k) || decide (outI.getD k 0 = w.getD (2 * k + 1) 0))

private lemma computable_baireLevelOk_comp {α : Type*} [Primcodable α]
    {foE foI fw : α → List ℕ} {fm : α → ℕ}
    (hoE : Computable foE) (hoI : Computable foI) (hw : Computable fw) (hm : Computable fm) :
    Computable fun a ↦ baireLevelOk (foE a) (foI a) (fw a) (fm a) := by
  have hwx : Computable fun a ↦ baireEvenWord (fw a) (fm a) :=
    computable_baireEvenWord.comp hw hm
  have hidx : Computable fun an : α × ℕ ↦
      Encodable.encode ((baireEvenWord (fw an.1) (fm an.1)).take an.2) :=
    Primrec.encode.to_comp.comp
      (computable_list_take.comp Computable.snd (hwx.comp Computable.fst))
  have hp1 : Computable fun a ↦
      (List.range (fm a + 1)).all fun n ↦
        let idx := Encodable.encode ((baireEvenWord (fw a) (fm a)).take n)
        decide ((foE a).length ≤ idx) || decide ((foE a).getD idx 0 = 1) :=
    computable_list_all (computable_list_range.comp (Computable.succ.comp hm))
      (computable_or.comp
        (computable_nat_le.comp (Computable.list_length.comp (hoE.comp Computable.fst)) hidx)
        (computable_eq.comp (computable_list_getD0.comp (hoE.comp Computable.fst) hidx)
          (Computable.const 1))).to₂
  have hp2 : Computable fun a ↦
      (List.range (fm a)).all fun k ↦
        decide ((foI a).length ≤ k) ||
          decide ((foI a).getD k 0 = (fw a).getD (2 * k + 1) 0) :=
    computable_list_all (computable_list_range.comp hm)
      (computable_or.comp
        (computable_nat_le.comp (Computable.list_length.comp (hoI.comp Computable.fst))
          Computable.snd)
        (computable_eq.comp (computable_list_getD0.comp (hoI.comp Computable.fst) Computable.snd)
          (computable_list_getD0.comp (hw.comp Computable.fst)
            (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
              Computable.snd))))).to₂
  exact computable_and.comp hp1 hp2

private lemma baireLevelOk_iff {outE outI w : List ℕ} {m : ℕ} :
    baireLevelOk outE outI w m = true ↔
      (∀ n ≤ m,
        let idx := Encodable.encode ((baireEvenWord w m).take n)
        idx < outE.length → outE.getD idx 0 = 1) ∧
      (∀ k < m, k < outI.length → outI.getD k 0 = w.getD (2 * k + 1) 0) := by
  dsimp only [baireLevelOk]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.or_eq_true,
    decide_eq_true_eq]
  exact and_congr
    (forall_congr' fun n ↦ imp_congr_right fun _ ↦
      ⟨fun h hlt ↦ h.resolve_left (not_le_of_gt hlt), fun h ↦ (le_or_gt _ _).imp_right h⟩)
    (forall_congr' fun k ↦ imp_congr_right fun _ ↦
      ⟨fun h hlt ↦ h.resolve_left (not_le_of_gt hlt), fun h ↦ (le_or_gt _ _).imp_right h⟩)

private def baireSimGen (wm : ℕ → List ℕ → List ℕ) (wu : List ℕ) (c : ℕ) : ℕ :=
  let w := Denumerable.ofNat (List ℕ) c
  let ok := (List.range (w.length / 2 + 1)).all fun m ↦
    let wp := (wu.drop 2).take m
    let wx := baireEvenWord w m
    let outE := wm (wu.getD 0 0) wp
    let outI := wm (wu.getD 1 0) (interleaveWordsLim wp wx m)
    baireLevelOk outE outI w m
  if ok then 1 else 0

private lemma list_all_congr {l : List ℕ} {f g : ℕ → Bool} (h : ∀ m ∈ l, f m = g m) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp [List.all_cons, h a List.mem_cons_self, ih fun m hm ↦ h m (List.mem_cons_of_mem a hm)]

private lemma computable_baireSimGen {wm : ℕ → List ℕ → List ℕ} (hwm : Computable₂ wm) :
    Computable₂ (baireSimGen wm) := by
  have hw : Computable fun wc : List ℕ × ℕ ↦ Denumerable.ofNat (List ℕ) wc.2 :=
    (Primrec.ofNat (List ℕ)).to_comp.comp Computable.snd
  have hwp : Computable fun wcm : (List ℕ × ℕ) × ℕ ↦ (wcm.1.1.drop 2).take wcm.2 :=
    computable_list_take.comp Computable.snd
      (computable_list_drop.comp (Computable.const 2) (Computable.fst.comp Computable.fst))
  have hwx : Computable fun wcm : (List ℕ × ℕ) × ℕ ↦
      baireEvenWord (Denumerable.ofNat (List ℕ) wcm.1.2) wcm.2 :=
    computable_baireEvenWord.comp (hw.comp Computable.fst) Computable.snd
  have hoE : Computable fun wcm : (List ℕ × ℕ) × ℕ ↦
      wm (wcm.1.1.getD 0 0) ((wcm.1.1.drop 2).take wcm.2) :=
    hwm.comp
      (computable_list_getD0.comp (Computable.fst.comp Computable.fst) (Computable.const 0)) hwp
  have hoI : Computable fun wcm : (List ℕ × ℕ) × ℕ ↦
      wm (wcm.1.1.getD 1 0)
        (interleaveWordsLim ((wcm.1.1.drop 2).take wcm.2)
          (baireEvenWord (Denumerable.ofNat (List ℕ) wcm.1.2) wcm.2) wcm.2) :=
    hwm.comp
      (computable_list_getD0.comp (Computable.fst.comp Computable.fst) (Computable.const 1))
      (computable_interleaveWordsLim_comp hwp hwx Computable.snd)
  have hok : Computable fun wc : List ℕ × ℕ ↦
      (List.range ((Denumerable.ofNat (List ℕ) wc.2).length / 2 + 1)).all fun m ↦
        let wp := (wc.1.drop 2).take m
        let wx := baireEvenWord (Denumerable.ofNat (List ℕ) wc.2) m
        baireLevelOk (wm (wc.1.getD 0 0) wp)
          (wm (wc.1.getD 1 0) (interleaveWordsLim wp wx m))
          (Denumerable.ofNat (List ℕ) wc.2) m :=
    computable_list_all
      (computable_list_range.comp (Computable.succ.comp
        (computable_nat_div.comp (Computable.list_length.comp hw) (Computable.const 2))))
      (computable_baireLevelOk_comp hoE hoI (hw.comp Computable.fst) Computable.snd).to₂
  have hsim : Computable fun wc : List ℕ × ℕ ↦ baireSimGen wm wc.1 wc.2 :=
    (Computable.cond hok (Computable.const 1) (Computable.const 0)).of_eq
      fun ⟨_, _⟩ ↦ Bool.cond_eq_ite _ 1 0
  exact hsim.to₂

private lemma exists_baire_jump_tree_sim :
    ∃ Φ : (ℕ → ℕ) → (ℕ → ℕ),
      IsType2Computable (fun u ↦ Part.some (Φ u)) ∧
      (∀ u c, Φ u c ≤ 1) ∧
      (∀ u, IsBaireTree (baireTreeOfStream (Φ u))) ∧
      (∀ (e i : ℕ) (p r : ℕ → ℕ),
        r ∈ evalType2 e p →
        (∀ x ∈ baireInfinitePaths (baireTreeOfStream r), (evalType2 i (pairStream p x)).Dom) →
        ∀ z : ℕ → ℕ,
          z ∈ baireInfinitePaths (baireTreeOfStream (Φ (prependTag e (prependTag i p)))) ↔
            fstStream z ∈ baireInfinitePaths (baireTreeOfStream r) ∧
            sndStream z ∈ evalType2 i (pairStream p (fstStream z))) := by
  let Φ (u : ℕ → ℕ) (c : ℕ) : ℕ :=
    let w := Denumerable.ofNat (List ℕ) c
    let ok := (List.range (w.length / 2 + 1)).all fun m ↦
      let wp := prefixWord (tailStream (tailStream u)) m
      let wx := baireEvenWord w m
      baireLevelOk (wordMachineType2 (u 0) wp)
        (wordMachineType2 (u 1) (interleaveWordsLim wp wx m)) w m
    if ok then 1 else 0
  have hcΦ : IsType2Computable (fun u : ℕ → ℕ ↦ Part.some (Φ u)) := by
    have hbd : Computable fun c : ℕ ↦ (Denumerable.ofNat (List ℕ) c).length + 2 :=
      Computable.succ.comp (Computable.succ.comp
        (Computable.list_length.comp (Primrec.ofNat (List ℕ)).to_comp))
    refine isType2Computable_bounded hbd (computable_baireSimGen computable_wordMachineType2)
      fun u c ↦ ?_
    let w := Denumerable.ofNat (List ℕ) c
    let L := w.length
    dsimp only [baireSimGen, Φ]
    rw [getD_prefixWord u (by omega : 0 < L + 2) 0, getD_prefixWord u (by omega : 1 < L + 2) 0]
    have hok_eq : ((List.range (w.length / 2 + 1)).all fun m ↦
          let wp := ((prefixWord u (L + 2)).drop 2).take m
          baireLevelOk (wordMachineType2 (u 0) wp)
            (wordMachineType2 (u 1) (interleaveWordsLim wp (baireEvenWord w m) m)) w m) =
        ((List.range (w.length / 2 + 1)).all fun m ↦
          let wp := prefixWord (tailStream (tailStream u)) m
          baireLevelOk (wordMachineType2 (u 0) wp)
            (wordMachineType2 (u 1) (interleaveWordsLim wp (baireEvenWord w m) m)) w m) :=
      list_all_congr fun m hm ↦ by
        have hm_le : m ≤ L := by dsimp only [L]; have := List.mem_range.mp hm; omega
        have hdrop : ((prefixWord u (L + 2)).drop 2).take m =
            prefixWord (tailStream (tailStream u)) m := by
          refine List.ext_getElem (by simp [hm_le]) fun j hj₁ _ ↦ ?_
          simp [tailStream_apply, add_comm 2 j]
        rw [hdrop]
    rw [hok_eq]
  have hmem_tree : ∀ (u : ℕ → ℕ) (w : List ℕ),
      w ∈ baireTreeOfStream (Φ u) ↔
        ∀ m ≤ w.length / 2,
          let wp := prefixWord (tailStream (tailStream u)) m
          baireLevelOk (wordMachineType2 (u 0) wp)
            (wordMachineType2 (u 1) (interleaveWordsLim wp (baireEvenWord w m) m)) w m = true := by
    intro u w
    rw [mem_baireTreeOfStream_iff]
    dsimp only [Φ]
    rw [Denumerable.ofNat_encode]
    have h1 : (if ((List.range (w.length / 2 + 1)).all fun m ↦
          let wp := prefixWord (tailStream (tailStream u)) m
          baireLevelOk (wordMachineType2 (u 0) wp)
            (wordMachineType2 (u 1) (interleaveWordsLim wp (baireEvenWord w m) m)) w m)
        then (1 : ℕ) else 0) = 1 ↔
        ((List.range (w.length / 2 + 1)).all fun m ↦
          let wp := prefixWord (tailStream (tailStream u)) m
          baireLevelOk (wordMachineType2 (u 0) wp)
            (wordMachineType2 (u 1) (interleaveWordsLim wp (baireEvenWord w m) m)) w m) = true := by
      cases ((List.range (w.length / 2 + 1)).all fun m ↦
        let wp := prefixWord (tailStream (tailStream u)) m
        baireLevelOk (wordMachineType2 (u 0) wp)
          (wordMachineType2 (u 1) (interleaveWordsLim wp (baireEvenWord w m) m)) w m) <;> simp
    rw [h1, List.all_eq_true]
    simp
  refine ⟨Φ, hcΦ, fun u c ↦ by dsimp only [Φ]; split_ifs <;> omega,
    fun u ↦ isBaireTree_iff.mpr fun w₁ w₂ hw₁₂ hw₂ ↦ ?_,
    fun e i p r hr hdom_i z ↦ ?_⟩
  · rw [hmem_tree] at hw₂ ⊢
    intro m hm₁
    have hm₂ : m ≤ w₂.length / 2 := hm₁.trans (Nat.div_le_div_right hw₁₂.length_le)
    have h2m : 2 * m ≤ w₁.length := by omega
    have hwx : baireEvenWord w₁ m = baireEvenWord w₂ m := by
      refine List.map_congr_left fun j hj ↦ ?_
      have hlt₁ : 2 * j < w₁.length := by have := List.mem_range.mp hj; omega
      have hlt₂ : 2 * j < w₂.length := lt_of_lt_of_le hlt₁ hw₁₂.length_le
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂, Option.getD_some,
        Option.getD_some]
      exact hw₁₂.getElem hlt₁
    have hl₂ := baireLevelOk_iff.mp (hw₂ m hm₂)
    rw [← hwx] at hl₂
    refine baireLevelOk_iff.mpr ⟨hl₂.1, fun k hk hlt ↦ ?_⟩
    have hlt₁ : 2 * k + 1 < w₁.length := by omega
    have hlt₂ : 2 * k + 1 < w₂.length := lt_of_lt_of_le hlt₁ hw₁₂.length_le
    rw [hl₂.2 k hk hlt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂, Option.getD_some,
      Option.getD_some]
    exact (hw₁₂.getElem hlt₁).symm
  · have hev_z : ∀ (d m : ℕ), 2 * m ≤ d →
        baireEvenWord (prefixWord z d) m = prefixWord (fstStream z) m := fun d m h2m ↦ by
      refine List.ext_getElem (by simp [baireEvenWord]) fun j hj₁ _ ↦ ?_
      simp only [baireEvenWord, List.length_map, List.length_range] at hj₁
      simp only [baireEvenWord, List.getElem_map, List.getElem_range, getElem_prefixWord,
        fstStream_apply]
      exact getD_prefixWord z (by omega : 2 * j < d) 0
    have hz_pair : pairStream (fstStream z) (sndStream z) = z := funext fun idx ↦ by
      rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1
      · obtain ⟨k, rfl⟩ : ∃ k, idx = 2 * k := ⟨idx / 2, by omega⟩
        simp [fstStream_apply]
      · obtain ⟨k, rfl⟩ : ∃ k, idx = 2 * k + 1 := ⟨idx / 2, by omega⟩
        simp [sndStream_apply]
    refine ⟨fun hz ↦ ?_, fun ⟨hx_pth, hy_ev⟩ ↦ ?_⟩
    · have hpath : ∀ m : ℕ,
          baireLevelOk (wordMachineType2 e (prefixWord p m))
            (wordMachineType2 i (prefixWord (pairStream p (fstStream z)) (2 * m)))
            (prefixWord z (2 * m)) m = true := fun m ↦ by
        have hw_mem := (hmem_tree _ _).mp (mem_baireInfinitePaths_iff.mp hz (2 * m)) m
          (by simp)
        simp only [prependTag_zero, prependTag_succ, tailStream_prependTag] at hw_mem
        rw [hev_z (2 * m) m le_rfl, interleaveWordsLim_prefixWord p (fstStream z) le_rfl le_rfl]
          at hw_mem
        exact hw_mem
      have hx_in : fstStream z ∈ baireInfinitePaths (baireTreeOfStream r) := by
        rw [mem_baireInfinitePaths_iff]
        intro n
        rw [mem_baireTreeOfStream_iff]
        obtain ⟨L, hL⟩ := evalType2_dom_iff.mp (Part.dom_iff_mem.mpr ⟨r, hr⟩)
          (Encodable.encode (prefixWord (fstStream z) n))
        let m := max n L
        have hlt_m : Encodable.encode (prefixWord (fstStream z) n) <
            (wordMachineType2 e (prefixWord p m)).length :=
          lt_of_lt_of_le hL ((isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 e)
            ((prefixWord_isPrefix_iff (p := p)).mpr (le_max_right n L))).length_le)
        have hl := (baireLevelOk_iff.mp (hpath m)).1 n (le_max_left n L)
        rw [hev_z (2 * m) m le_rfl, take_prefixWord_of_le (fstStream z) (le_max_left n L)] at hl
        have h1 := hl hlt_m
        rwa [wm_eq_prefixWord_of_mem_evalType2 hr m, getD_prefixWord r hlt_m 0] at h1
      obtain ⟨y', hy'⟩ := Part.dom_iff_mem.mp (hdom_i (fstStream z) hx_in)
      have hy_eq : sndStream z = y' := funext fun k ↦ by
        obtain ⟨L, hL⟩ := mem_evalType2_iff_exists_getElem?.mp hy' k
        let m := max (k + 1) L
        have hget : (wordMachineType2 i (prefixWord (pairStream p (fstStream z)) (2 * m)))[k]? =
            some (y' k) :=
          (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some
            ((prefixWord_isPrefix_iff (p := pairStream p (fstStream z))).mpr
              (by omega : L ≤ 2 * m)) hL
        obtain ⟨hlt_out, hval_out⟩ := List.getElem?_eq_some_iff.mp hget
        have hl := (baireLevelOk_iff.mp (hpath m)).2 k
          (Nat.lt_succ_self k |>.trans_le (le_max_left _ _)) hlt_out
        rw [List.getD_eq_getElem?_getD, hget, Option.getD_some,
          getD_prefixWord z (by omega : 2 * k + 1 < 2 * m) 0] at hl
        rw [sndStream_apply]
        exact hl.symm
      exact ⟨hx_in, hy_eq ▸ hy'⟩
    · rw [mem_baireInfinitePaths_iff]
      intro d
      rw [hmem_tree]
      simp only [prependTag_zero, prependTag_succ, tailStream_prependTag]
      intro m hm
      have h2m : 2 * m ≤ d := by rw [length_prefixWord] at hm; omega
      rw [hev_z d m h2m, interleaveWordsLim_prefixWord p (fstStream z) le_rfl le_rfl]
      refine baireLevelOk_iff.mpr ⟨fun n hnm hlt ↦ ?_, fun k hkm hlt ↦ ?_⟩
      · rw [hev_z d m h2m, take_prefixWord_of_le (fstStream z) hnm] at hlt ⊢
        rw [wm_eq_prefixWord_of_mem_evalType2 hr m, getD_prefixWord r hlt 0]
        exact mem_baireTreeOfStream_iff.mp (mem_baireInfinitePaths_iff.mp hx_pth n)
      · rw [wm_eq_prefixWord_of_mem_evalType2 hy_ev (2 * m), getD_prefixWord (sndStream z) hlt 0,
          getD_prefixWord z (by omega : 2 * k + 1 < d) 0, sndStream_apply]

/-- **Theorem 4.18(1)** (`thm:tj(baire)`, `jump.tex:1883-1911`):
$\mathsf{tJ}(\mathsf{UC}_{\mathbb{N}^\mathbb{N}}) \equiv_{\mathrm{W}}
\mathsf{T}(\mathsf{UC}_{\mathbb{N}^\mathbb{N}})$. -/
theorem weihrauchEquiv_totJump_uniqueChoiceBaire_totalize :
    WeihrauchEquiv (totJump uniqueChoiceBaire) (totalize uniqueChoiceBaire) := by
  obtain ⟨Φ, hcΦ, hΦ_le, hΦ_tree, hΦ_iff⟩ := exists_baire_jump_tree_sim
  refine weihrauchEquiv_totJump_totalize_of_total_simulation
    uniqueChoiceBaire_ρX uniqueChoiceBaire_ρY hcΦ
    (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)
    fun e i p hval ↦ ?_
  obtain ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
  rw [toBaire_uniqueChoiceBaire] at hr_dom hdom_i
  obtain ⟨hr_le, hr_tree, x₀, hx₀, hx₀_uniq⟩ := mem_uniqueChoiceBaire_dom_iff.mp hr_dom
  have hx₀_uc : x₀ ∈ uniqueChoiceBaire.toMultifunction r :=
    mem_uniqueChoiceBaire_toMultifunction_iff.mpr ⟨hr_le, hr_tree, ⟨x₀, hx₀, hx₀_uniq⟩, hx₀⟩
  obtain ⟨y₀, hy₀⟩ := Part.dom_iff_mem.mp (hdom_i r hr x₀ hx₀_uc)
  have hdom_all : ∀ x ∈ baireInfinitePaths (baireTreeOfStream r),
      (evalType2 i (pairStream p x)).Dom := fun x hx ↦ by
    obtain rfl : x = x₀ := hx₀_uniq x hx
    exact Part.dom_iff_mem.mpr ⟨y₀, hy₀⟩
  have hz₀_mem : pairStream x₀ y₀ ∈
      baireInfinitePaths (baireTreeOfStream (Φ (prependTag e (prependTag i p)))) := by
    rw [hΦ_iff e i p r hr hdom_all, fstStream_pairStream, sndStream_pairStream]
    exact ⟨hx₀, hy₀⟩
  have hz₀_uniq : ∀ z, z ∈
      baireInfinitePaths (baireTreeOfStream (Φ (prependTag e (prependTag i p)))) →
      z = pairStream x₀ y₀ := fun z hz ↦ by
    obtain ⟨hxz, hyz⟩ := (hΦ_iff e i p r hr hdom_all z).mp hz
    have hx_eq : fstStream z = x₀ := hx₀_uniq (fstStream z) hxz
    have hy_eq : sndStream z = y₀ := Part.mem_unique (hx_eq ▸ hyz) hy₀
    funext idx
    rcases Nat.mod_two_eq_zero_or_one idx with h0 | h1
    · obtain ⟨k, rfl⟩ : ∃ k, idx = 2 * k := ⟨idx / 2, by omega⟩
      simpa [fstStream_apply] using congrFun hx_eq k
    · obtain ⟨k, rfl⟩ : ∃ k, idx = 2 * k + 1 := ⟨idx / 2, by omega⟩
      simpa [sndStream_apply] using congrFun hy_eq k
  refine ⟨mem_uniqueChoiceBaire_dom_iff.mpr ⟨hΦ_le _, hΦ_tree _, pairStream x₀ y₀,
      hz₀_mem, hz₀_uniq⟩,
    fun z hz ↦ ?_⟩
  rw [sndStream_pairStream]
  obtain ⟨_, _, _, hz_pth⟩ := mem_uniqueChoiceBaire_toMultifunction_iff.mp hz
  obtain rfl : z = pairStream x₀ y₀ := hz₀_uniq z hz_pth
  rw [sndStream_pairStream]
  exact ⟨r, hr, x₀, hx₀_uc, hy₀⟩

/-- **Theorem 4.18(2)** (`thm:tj(baire)`, `jump.tex:1883-1911`):
$\mathsf{tJ}(\mathsf{C}_{\mathbb{N}^\mathbb{N}}) \equiv_{\mathrm{W}}
\mathsf{TC}_{\mathbb{N}^\mathbb{N}}$. -/
theorem weihrauchEquiv_totJump_choiceBaire_totalChoiceBaire :
    WeihrauchEquiv (totJump choiceBaire) totalChoiceBaire := by
  rw [totalChoiceBaire_def]
  obtain ⟨Φ, hcΦ, hΦ_le, hΦ_tree, hΦ_iff⟩ := exists_baire_jump_tree_sim
  refine weihrauchEquiv_totJump_totalize_of_total_simulation
    choiceBaire_ρX choiceBaire_ρY hcΦ
    (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)
    fun e i p hval ↦ ?_
  obtain ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
  rw [toBaire_choiceBaire] at hr_dom hdom_i
  obtain ⟨hr_le, hr_tree, x₀, hx₀⟩ := mem_choiceBaire_dom_iff.mp hr_dom
  have hdom_all : ∀ x ∈ baireInfinitePaths (baireTreeOfStream r),
      (evalType2 i (pairStream p x)).Dom := fun x hx ↦
    hdom_i r hr x (mem_choiceBaire_toMultifunction_iff.mpr ⟨hr_le, hr_tree, hx⟩)
  obtain ⟨y₀, hy₀⟩ := Part.dom_iff_mem.mp (hdom_all x₀ hx₀)
  have hz₀_mem : pairStream x₀ y₀ ∈
      baireInfinitePaths (baireTreeOfStream (Φ (prependTag e (prependTag i p)))) := by
    rw [hΦ_iff e i p r hr hdom_all, fstStream_pairStream, sndStream_pairStream]
    exact ⟨hx₀, hy₀⟩
  refine ⟨mem_choiceBaire_dom_iff.mpr ⟨hΦ_le _, hΦ_tree _, pairStream x₀ y₀, hz₀_mem⟩,
    fun z hz ↦ ?_⟩
  rw [sndStream_pairStream]
  obtain ⟨_, _, hz_pth⟩ := mem_choiceBaire_toMultifunction_iff.mp hz
  obtain ⟨hxz, hyz⟩ := (hΦ_iff e i p r hr hdom_all z).mp hz_pth
  exact ⟨r, hr, fstStream z, mem_choiceBaire_toMultifunction_iff.mpr ⟨hr_le, hr_tree, hxz⟩, hyz⟩

end BaireChoiceJump

end Papers.arxiv_2402_13163

end
