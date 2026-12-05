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

public import Papers.arxiv_2402_13163.ChoiceFinNat

/-!
# Cantor Choice Problems on Baire Space

This module defines and studies Cantor choice `choiceCantor` ($\mathsf{C}_{2^\mathbb{N}}$) and
unique Cantor choice `uniqueChoiceCantor` ($\mathsf{UC}_{2^\mathbb{N}}$) on Baire space under
standard Lean axioms for Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on the
Weihrauch degrees* (`arXiv:2402.13163v2`):

- Strong equivalence `strongWeihrauchEquiv_choiceCantor_wklProblem` with `wklProblem`.
- Totalizability $\mathsf{T}(\mathsf{C}_{2^\mathbb{N}}) \equiv_{\mathrm{W}}
  \mathsf{C}_{2^\mathbb{N}}$ (`weihrauchEquiv_totalize_choiceCantor`).
- Unique Cantor choice equivalence $\mathsf{UC}_{2^\mathbb{N}} \equiv_{\mathrm{W}}
  \mathrm{id}_{\mathbb{N}^\mathbb{N}}$ (`weihrauchEquiv_uniqueChoiceCantor_idBaire`).
- Strict separation $\mathrm{id} <_{\mathrm{W}} \mathsf{C}_{2^\mathbb{N}}$ and product
  absorption $\mathsf{DIS} \times \mathsf{C}_{2^\mathbb{N}} \le_{\mathrm{W}}
  \mathsf{C}_{2^\mathbb{N}}$ (`weihrauchReducible_disProblem_prod_choiceCantor`).

## Main declarations

- `Papers.arxiv_2402_13163.choiceCantor`,
  `Papers.arxiv_2402_13163.strongWeihrauchEquiv_choiceCantor_wklProblem`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_totalize_choiceCantor`.
- `Papers.arxiv_2402_13163.uniqueChoiceCantor`,
  `Papers.arxiv_2402_13163.weihrauchEquiv_uniqueChoiceCantor_idBaire`.
- `Papers.arxiv_2402_13163.weihrauchStrictLt_idBaire_choiceCantor`,
  `Papers.arxiv_2402_13163.weihrauchReducible_disProblem_prod_choiceCantor`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`):
  - Section 2 (lines 355–367): $\mathsf{C}_{2^\mathbb{N}}$ and $\mathsf{UC}_{2^\mathbb{N}}
    \equiv_{\mathrm{W}} \mathrm{id}$.
  - Section 3 (lines 1209–1210): $\mathsf{DIS} \times \mathsf{C}_{2^\mathbb{N}} \le_{\mathrm{W}}
    \mathsf{C}_{2^\mathbb{N}}$.
  - Section 4 (lines 1751–1754): $\mathsf{T}(\mathsf{C}_{2^\mathbb{N}}) \equiv_{\mathrm{W}}
    \mathsf{C}_{2^\mathbb{N}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

open Weihrauch Computability

section ChoiceCantor

/-- Cantor choice problem $\mathsf{C}_{2^\mathbb{N}}$ on Baire space (`wklProblem.toBaire`). -/
noncomputable def choiceCantor : Problem (ℕ → ℕ) (ℕ → ℕ) := wklProblem.toBaire
/-- Definitional equality for `choiceCantor`. -/
theorem choiceCantor_def : choiceCantor = wklProblem.toBaire := by rfl
/-- Input representation of `choiceCantor`. -/
@[simp, grind =] theorem choiceCantor_ρX : choiceCantor.ρX = Representation.idBaire :=
  Problem.toBaire_ρX wklProblem
/-- Output representation of `choiceCantor`. -/
@[simp, grind =] theorem choiceCantor_ρY : choiceCantor.ρY = Representation.idBaire :=
  Problem.toBaire_ρY wklProblem
/-- Baire reflection fixes `choiceCantor`. -/
@[simp, grind =] theorem toBaire_choiceCantor : choiceCantor.toBaire = choiceCantor :=
  toBaire_toBaire wklProblem

/-- Membership characterization for `choiceCantor.toMultifunction`. -/
@[simp, grind =] theorem mem_choiceCantor_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ choiceCantor.toMultifunction p ↔
      (∀ k : ℕ, p k ≤ 1) ∧ (∀ k : ℕ, q k ≤ 1) ∧
      IsBinaryTree (treeOfCantor fun k ↦ decide (p k = 1)) ∧
      (treeOfCantor fun k ↦ decide (p k = 1)).Infinite ∧
      (fun k ↦ decide (q k = 1)) ∈ infinitePaths (treeOfCantor fun k ↦ decide (p k = 1)) := by
  rw [choiceCantor_def, Problem.mem_toBaire_toMultifunction_iff, wklProblem_ρX, wklProblem_ρY]
  simp only [Representation.mem_cantor_iff, mem_wklProblem_toMultifunction_iff]
  exact ⟨fun ⟨_, ⟨hp, he⟩, _, _, ⟨hq, hq'⟩, hb, hi, hpth⟩ ↦ he ▸ hq' ▸ ⟨hp, hq, hb, hi, hpth⟩,
    fun ⟨hp, hq, hb, hi, hpth⟩ ↦ ⟨_, ⟨hp, rfl⟩,
      ⟨fun k ↦ decide (q k = 1), mem_wklProblem_toMultifunction_iff.mpr ⟨hb, hi, hpth⟩⟩,
      _, ⟨hq, rfl⟩, hb, hi, hpth⟩⟩

/-- Domain characterization for `choiceCantor`. -/
theorem mem_choiceCantor_dom_iff {p : ℕ → ℕ} :
    p ∈ choiceCantor.dom ↔ (∀ k : ℕ, p k ≤ 1) ∧
      IsBinaryTree (treeOfCantor fun k ↦ decide (p k = 1)) ∧
      (treeOfCantor fun k ↦ decide (p k = 1)).Infinite := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp only [mem_choiceCantor_toMultifunction_iff]
  refine ⟨fun ⟨_, hp, _, hb, hi, _⟩ ↦ ⟨hp, hb, hi⟩, fun ⟨hp, hb, hi⟩ ↦ ?_⟩
  obtain ⟨X, hX⟩ := hb.nonempty_infinitePaths hi
  exact ⟨fun k ↦ (X k).toNat, hp, fun k ↦ Nat.le_of_lt_succ (Bool.toNat_lt _), hb, hi,
    by simpa using hX⟩

/-- `choiceCantor` is strongly Weihrauch equivalent to `wklProblem`. -/
theorem strongWeihrauchEquiv_choiceCantor_wklProblem :
    StrongWeihrauchEquiv choiceCantor wklProblem := (strongWeihrauchEquiv_toBaire wklProblem).symm

/-- `choiceCantor` is Weihrauch equivalent to `wklProblem`. -/
theorem weihrauchEquiv_choiceCantor_wklProblem : WeihrauchEquiv choiceCantor wklProblem :=
  strongWeihrauchEquiv_choiceCantor_wklProblem.weihrauchEquiv

private def cantLevelOk (w : List ℕ) (j : ℕ) : Bool :=
  (allBinaryWords j).all (fun u ↦
    let k := binaryWordEquiv.symm u
    decide (w.getD k 0 ≤ 1) && (!decide (w.getD k 0 = 1) ||
      (decide (u = []) ||
        decide (w.getD (binaryWordEquiv.symm (u.take (u.length - 1))) 0 = 1)))) &&
  (allBinaryWords j).any fun u ↦ decide (w.getD (binaryWordEquiv.symm u) 0 = 1)

private def cantWordOk (w : List ℕ) (d : ℕ) : Bool := (List.range (d + 1)).all (cantLevelOk w)

private def cantBadWord (w : List ℕ) (bad : ℕ) : List Bool :=
  if bad = 0 then []
  else ((allBinaryWords (bad - 1)).filter
    fun u ↦ decide (w.getD (binaryWordEquiv.symm u) 0 = 1)).head?.getD [] ++ [false]

private def cantTotVal (w : List ℕ) (k : ℕ) : ℕ :=
  let v := binaryWordEquiv k; let d := v.length
  if cantWordOk w d then if w.getD k 0 = 1 then 1 else 0
  else
    let w₀ := cantBadWord w (((List.range (d + 1)).filter fun j ↦ !cantWordOk w j).head?.getD 0)
    if w₀.length ≤ d ∧ v.take w₀.length = w₀ ∧ (v.drop w₀.length).all (!·) then 1 else 0

private lemma computable_cantTotVal : Computable₂ cantTotVal := by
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
  have hlvl : Computable₂ cantLevelOk := (computable_and.comp
    (computable_list_all (primrec_allBinaryWords.to_comp.comp Computable.snd) hnodel)
    (computable_list_any (primrec_allBinaryWords.to_comp.comp Computable.snd)
      (computable_eq.comp hwk' (Computable.const 1)).to₂)).to₂
  have hok : Computable₂ cantWordOk := (computable_list_all
    (computable_list_range.comp (Computable.succ.comp Computable.snd))
    (hlvl.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).to₂
  have hbadw : Computable₂ cantBadWord :=
    (computable_ite_prop (computable_eq.comp Computable.snd (Computable.const 0))
      (Computable.const ([] : List Bool))
      (Computable.list_concat.comp (Computable.option_getD (computable_list_head?.comp
        (computable_list_filter (primrec_allBinaryWords.to_comp.comp
            (Computable.pred.comp Computable.snd))
          (computable_eq.comp hwk' (Computable.const 1)).to₂)) (Computable.const ([] : List Bool)))
        (Computable.const false))).to₂
  have hbad : Computable fun wd : List ℕ × ℕ ↦
      ((List.range (wd.2 + 1)).filter fun j ↦ !cantWordOk wd.1 j).head?.getD 0 :=
    Computable.option_getD (computable_list_head?.comp (computable_list_filter
      (computable_list_range.comp (Computable.succ.comp Computable.snd))
      (computable_not.comp (hok.comp (Computable.fst.comp Computable.fst) Computable.snd)).to₂))
      (Computable.const 0)
  have hv := computable_binaryWordEquiv.comp (Computable.snd (α := List ℕ) (β := ℕ))
  have hd := Computable.list_length.comp hv
  have hw0 := hbadw.comp Computable.fst (hbad.comp (Computable.fst.pair hd))
  have hcond := computable_and.comp (computable_and.comp
    (computable_nat_le.comp (Computable.list_length.comp hw0) hd)
    (computable_eq.comp (computable_list_take.comp (Computable.list_length.comp hw0) hv) hw0))
    (computable_list_all (computable_list_drop.comp (Computable.list_length.comp hw0) hv)
      (computable_not.comp Computable.snd).to₂)
  exact ((computable_ite_bool (hok.comp Computable.fst hd)
    (computable_ite_prop (computable_eq.comp (computable_list_getD0.comp Computable.fst
        Computable.snd) (Computable.const 1)) (Computable.const 1) (Computable.const 0))
    (computable_ite_bool hcond (Computable.const 1) (Computable.const 0))).of_eq
    (g := fun x : List ℕ × ℕ ↦ cantTotVal x.1 x.2)
    fun ⟨w, k⟩ ↦ by dsimp only [cantTotVal]; simp [Bool.and_eq_true, and_assoc]).to₂

private lemma cantWordOk_prefixWord (p : ℕ → ℕ) {d N : ℕ} (hN : powTwo (d + 2) ≤ N) :
    cantWordOk (prefixWord p N) d = true ↔
      ∀ j ≤ d, (∀ u ∈ allBinaryWords j, p (binaryWordEquiv.symm u) ≤ 1 ∧
          (p (binaryWordEquiv.symm u) = 1 →
            u = [] ∨ p (binaryWordEquiv.symm (u.take (u.length - 1))) = 1)) ∧
        ∃ u ∈ allBinaryWords j, p (binaryWordEquiv.symm u) = 1 := by
  simp only [cantWordOk, cantLevelOk, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.any_eq_true]
  refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ and_congr ?_ ?_
  · refine forall_congr' fun u ↦ imp_congr_right fun hu ↦ ?_
    have _ := mem_allBinaryWords_iff.mp hu
    have h1 := (binaryWordEquiv_symm_lt_powTwo u).trans_le ((monotone_powTwo (by omega)).trans hN)
    have h2 := (binaryWordEquiv_symm_lt_powTwo (u.take (u.length - 1))).trans_le
      ((monotone_powTwo (by have := List.length_take_le (u.length - 1) u; omega)).trans hN)
    rw [getD_prefixWord p h1 0, getD_prefixWord p h2 0]; tauto
  · refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
    have _ := mem_allBinaryWords_iff.mp hu
    rw [getD_prefixWord p ((binaryWordEquiv_symm_lt_powTwo u).trans_le
      ((monotone_powTwo (by omega)).trans hN)) 0]

private lemma prefix_downward_of_cantWordOk {p : ℕ → ℕ} {ok : ℕ → Bool}
    (hok : ∀ d, ok d = true ↔
      ∀ j ≤ d, (∀ u ∈ allBinaryWords j, p (binaryWordEquiv.symm u) ≤ 1 ∧
          (p (binaryWordEquiv.symm u) = 1 →
            u = [] ∨ p (binaryWordEquiv.symm (u.take (u.length - 1))) = 1)) ∧
        ∃ u ∈ allBinaryWords j, p (binaryWordEquiv.symm u) = 1)
    {M : ℕ} (hM : ok M = true) {u v : List Bool} (huv : u <+: v) (hvM : v.length ≤ M)
    (hpv : p (binaryWordEquiv.symm v) = 1) : p (binaryWordEquiv.symm u) = 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv.length_le
  induction d generalizing v with
  | zero => rwa [huv.eq_of_length_le (by omega)]
  | succ n ih =>
    rcases ((hok M).mp hM v.length hvM).1 v (mem_allBinaryWords_iff.mpr rfl) |>.2 hpv with
      rfl | hpd
    · simp at hd
    · exact ih (List.prefix_iff_eq_take.mpr (by rw [List.take_take, min_eq_left (by omega),
        ← List.prefix_iff_eq_take.mp huv])) (by rw [List.length_take]; omega)
        hpd (by rw [List.length_take, min_eq_left (by omega)]; omega)

/-- Totalizability of Cantor choice (`jump.tex:1751-1753`):
$\mathsf{T}(\mathsf{C}_{2^\mathbb{N}}) \equiv_{\mathrm{W}} \mathsf{C}_{2^\mathbb{N}}$. -/
theorem weihrauchEquiv_totalize_choiceCantor :
    WeihrauchEquiv (totalize choiceCantor) choiceCantor := by
  refine ⟨?_, weihrauchReducible_totalize choiceCantor⟩
  let Φ (p : ℕ → ℕ) (k : ℕ) : ℕ :=
    cantTotVal (prefixWord p (powTwo ((binaryWordEquiv k).length + 2))) k
  refine weihrauch_baire_of_total (totalize_ρX choiceCantor |>.trans choiceCantor_ρX)
    (totalize_ρY choiceCantor |>.trans choiceCantor_ρY) choiceCantor_ρX choiceCantor_ρY
    (isType2Computable_of_bounded_prefix (computable_powTwo.comp (Computable.succ.comp
      (Computable.succ.comp (Computable.list_length.comp computable_binaryWordEquiv))))
      computable_cantTotVal)
    isType2Computable_sndStream fun p _ ↦ ?_
  let ok (d : ℕ) : Bool := cantWordOk (prefixWord p (powTwo (d + 2))) d
  have hok_iff : ∀ d, ok d = true ↔ _ := fun _ ↦ cantWordOk_prefixWord p le_rfl
  have hok_mono : ∀ {j d}, j ≤ d → ok d = true → ok j = true := fun hjd hd ↦
    (hok_iff _).mpr fun i hi ↦ (hok_iff _).mp hd i (hi.trans hjd)
  have hΦ_eq_if : ∀ v : List Bool, Φ p (binaryWordEquiv.symm v) =
      if ok v.length then if p (binaryWordEquiv.symm v) = 1 then 1 else 0
      else
        let bad := ((List.range (v.length + 1)).filter fun j ↦ !ok j).head?.getD 0
        let w₀ := cantBadWord (prefixWord p (powTwo (bad + 1))) bad
        if w₀.length ≤ v.length ∧ v.take w₀.length = w₀ ∧ (v.drop w₀.length).all (!·) then 1
        else 0 := fun v ↦ by
    dsimp only [Φ, cantTotVal]; rw [Equiv.apply_symm_apply, getD_prefixWord p
      ((binaryWordEquiv_symm_lt_powTwo v).trans_le (monotone_powTwo (by omega))) 0]
    have hfilt : ((List.range (v.length + 1)).filter fun j ↦
          !cantWordOk (prefixWord p (powTwo (v.length + 2))) j) =
        (List.range (v.length + 1)).filter fun j ↦ !ok j := List.filter_congr fun j hj ↦ by
      have := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      rw [Bool.eq_iff_iff.mpr ((cantWordOk_prefixWord p (monotone_powTwo (by omega))).trans
        (cantWordOk_prefixWord p le_rfl).symm)]
    by_cases hokv : ok v.length = true
    · have hokv' : cantWordOk (prefixWord p (powTwo (v.length + 2))) v.length = true := hokv
      simp only [hokv', hokv, ↓reduceIte]
    · have hne : ((List.range (v.length + 1)).filter fun j ↦ !ok j) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_self _),
          by simp [hokv]⟩)
      have hbad_le := Nat.lt_succ_iff.mp
        (List.mem_range.mp (mem_head?_getD_of_filter_ne_nil 0 hne).1)
      have hbad_eq : ∀ {d N₁ N₂ : ℕ}, powTwo (d + 1) ≤ N₁ → powTwo (d + 1) ≤ N₂ →
          cantBadWord (prefixWord p N₁) d = cantBadWord (prefixWord p N₂) d :=
        fun {d N₁ N₂} h1 h2 ↦ by
          cases d with
          | zero => rfl
          | succ m =>
            have hf : (allBinaryWords m).filter
                (fun u ↦ decide ((prefixWord p N₁).getD (binaryWordEquiv.symm u) 0 = 1)) =
                (allBinaryWords m).filter
                  (fun u ↦ decide ((prefixWord p N₂).getD (binaryWordEquiv.symm u) 0 = 1)) :=
              List.filter_congr fun u hu ↦ by
                have := mem_allBinaryWords_iff.mp hu
                rw [getD_prefixWord p ((binaryWordEquiv_symm_lt_powTwo u).trans_le
                    ((monotone_powTwo (by omega)).trans h1)) 0,
                  getD_prefixWord p ((binaryWordEquiv_symm_lt_powTwo u).trans_le
                    ((monotone_powTwo (by omega)).trans h2)) 0]
            simp only [cantBadWord, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hf]
      have hokv' : cantWordOk (prefixWord p (powTwo (v.length + 2))) v.length = false :=
        Bool.eq_false_iff.mpr hokv
      have hbad_cur := hbad_eq
        (d := ((List.range (v.length + 1)).filter fun j ↦ !ok j).head?.getD 0)
        (N₁ := powTwo (v.length + 2))
        (N₂ := powTwo (((List.range (v.length + 1)).filter fun j ↦ !ok j).head?.getD 0 + 1))
        (monotone_powTwo (by omega)) le_rfl
      simp only [hokv', hokv, Bool.false_eq_true, ↓reduceIte, hfilt, hbad_cur]
  have hΦ_le : ∀ k : ℕ, Φ p k ≤ 1 := fun k ↦ by dsimp only [Φ, cantTotVal]; split_ifs <;> omega
  have hΦ_dom_ok : ∀ d : ℕ, p ∈ choiceCantor.dom → ok d = true := fun d hp ↦ by
    obtain ⟨hp_le, hbin, hinf⟩ := mem_choiceCantor_dom_iff.mp hp
    refine (hok_iff d).mpr fun j _ ↦ ⟨fun u _ ↦ ⟨hp_le _, fun hpu ↦ ?_⟩, ?_⟩
    · cases u with | nil => exact .inl rfl | cons _ _ =>
        exact .inr (of_decide_eq_true (mem_treeOfCantor_iff.mp ((isBinaryTree_iff.mp hbin)
          (List.take_prefix _ _) (mem_treeOfCantor_iff.mpr (decide_eq_true hpu)))))
    · have heq : {v ∈ treeOfCantor fun k ↦ decide (p k = 1) | [] <+: v} =
          treeOfCantor fun k ↦ decide (p k = 1) := by ext; simp
      obtain ⟨u, hu, hwu⟩ := hbin.forall_depth_exists_ext_of_infinite (heq ▸ hinf) j
      exact ⟨u, hu, of_decide_eq_true (by simpa using mem_treeOfCantor_iff.mp hwu)⟩
  have hTΦ : IsBinaryTree (treeOfCantor fun k ↦ decide (Φ p k = 1)) ∧
      (treeOfCantor fun k ↦ decide (Φ p k = 1)).Infinite := by
    by_cases hall : ∀ d : ℕ, ok d = true
    · refine ⟨isBinaryTree_iff.mpr fun u v huv hv ↦ ?_, ?_⟩
      · rw [mem_treeOfCantor_iff, decide_eq_true_eq, hΦ_eq_if, hall] at hv ⊢
        have hpv : p (binaryWordEquiv.symm v) = 1 := by split_ifs at hv <;> simp_all
        simp [prefix_downward_of_cantWordOk hok_iff (hall v.length) huv le_rfl hpv]
      · choose f hf using fun n : ℕ ↦ ((hok_iff n).mp (hall n) n le_rfl).2
        refine Set.infinite_of_injective_forall_mem (f := f) (fun m n hmn ↦ ?_) fun n ↦ ?_
        · exact (mem_allBinaryWords_iff.mp (hf m).1).symm.trans
            ((congrArg List.length hmn).trans (mem_allBinaryWords_iff.mp (hf n).1))
        · rw [mem_treeOfCantor_iff, decide_eq_true_eq, hΦ_eq_if, hall]; simp [(hf n).2]
    · push Not at hall; let d₀ := Nat.find hall
      have hd₀_f : ok d₀ = false := Bool.eq_false_iff.mpr (Nat.find_spec hall)
      have hbad_eq' : ∀ d ≥ d₀, ((List.range (d + 1)).filter fun j ↦ !ok j).head?.getD 0 = d₀ :=
        fun d hd ↦ by
          have hm' : d₀ ∈ (List.range (d + 1)).filter fun j ↦ !ok j :=
            List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_iff.mpr hd), by simp [hd₀_f]⟩
          have hne := List.ne_nil_of_mem hm'
          have hlt : d₀ ≤ ((List.range (d + 1)).filter fun j ↦ !ok j).head?.getD 0 :=
            Nat.find_le (p := fun j ↦ ok j ≠ true)
              (by simpa using (mem_head?_getD_of_filter_ne_nil 0 hne).2)
          rcases hl : (List.range (d + 1)).filter fun j ↦ !ok j with _ | ⟨a, l⟩
          · exact absurd hl hne
          · have hpw : (a :: l).Pairwise (· < ·) := hl ▸ List.pairwise_lt_range.filter _
            rw [hl] at hlt; simp only [List.head?_cons, Option.getD_some] at hlt
            rcases List.mem_cons.mp (hl ▸ hm') with rfl | hm_l
            · simp
            · have := List.rel_of_pairwise_cons hpw hm_l; omega
      let w₀ := cantBadWord (prefixWord p (powTwo (d₀ + 1))) d₀
      have hw₀ : w₀.length = d₀ ∧
          ∀ u : List Bool, u <+: w₀ → u.length < d₀ → p (binaryWordEquiv.symm u) = 1 := by
        cases hd : d₀ with
        | zero => exact ⟨by simp [w₀, cantBadWord, hd], fun _ _ h ↦ by omega⟩
        | succ m =>
          have hm_ok : ok m = true := Bool.eq_true_of_not_eq_false
            fun hmf ↦ Nat.find_min hall (by omega : m < d₀) (by simp [hmf])
          let filt := (allBinaryWords m).filter fun u ↦
            decide ((prefixWord p (powTwo (m + 2))).getD (binaryWordEquiv.symm u) 0 = 1)
          have hfilt_ne : filt ≠ [] := by
            obtain ⟨u, hu, hpu⟩ := ((hok_iff m).mp hm_ok m le_rfl).2
            refine List.ne_nil_of_mem (List.mem_filter.mpr ⟨hu, ?_⟩)
            have hlt : binaryWordEquiv.symm u < powTwo (m + 2) :=
              (binaryWordEquiv_symm_lt_powTwo u).trans_le
                (monotone_powTwo (by rw [mem_allBinaryWords_iff.mp hu]; omega))
            rw [getD_prefixWord p hlt 0, hpu]; decide
          have hm := mem_head?_getD_of_filter_ne_nil ([] : List Bool) hfilt_ne
          have hhl : (filt.head?.getD []).length = m := mem_allBinaryWords_iff.mp hm.1
          have hhp : p (binaryWordEquiv.symm (filt.head?.getD [])) = 1 := by
            have hlt : binaryWordEquiv.symm (filt.head?.getD []) < powTwo (m + 2) :=
              (binaryWordEquiv_symm_lt_powTwo _).trans_le (monotone_powTwo (by omega))
            have hm2 := of_decide_eq_true hm.2; rwa [getD_prefixWord p hlt 0] at hm2
          have hw₀_eq : w₀ = filt.head?.getD [] ++ [false] := by simp [w₀, hd, cantBadWord, filt]
          refine ⟨by simp [hw₀_eq, hhl], fun u huw hlt ↦ ?_⟩
          have hu_pre : u <+: filt.head?.getD [] := List.prefix_iff_eq_take.mpr (by
            have ht := congrArg (List.take u.length) (List.prefix_iff_eq_take.mp (hw₀_eq ▸ huw))
            rwa [List.take_of_length_le le_rfl, List.take_append_of_le_length (by omega),
              List.take_of_length_le (List.length_take_le _ _)] at ht)
          exact prefix_downward_of_cantWordOk hok_iff hm_ok hu_pre hhl.le hhp
      have htree_iff : ∀ v : List Bool, v ∈ treeOfCantor (fun k ↦ decide (Φ p k = 1)) ↔
          (v.length < d₀ ∧ p (binaryWordEquiv.symm v) = 1) ∨
            (d₀ ≤ v.length ∧ w₀ <+: v ∧ (v.drop d₀).all (!·)) := fun v ↦ by
        rw [mem_treeOfCantor_iff, decide_eq_true_eq, hΦ_eq_if]
        by_cases hv_lt : v.length < d₀
        · have hv_ok : ok v.length = true := Bool.eq_true_of_not_eq_false
            fun hnf ↦ Nat.find_min hall hv_lt (by simp [hnf])
          simp only [hv_ok, ↓reduceIte, hv_lt, not_le.mpr hv_lt, false_and, or_false, true_and]
          split_ifs with h <;> simp [h]
        · have hv_ge : d₀ ≤ v.length := not_lt.mp hv_lt
          have hv_ok : ok v.length = false := Bool.eq_false_iff.mpr fun h ↦
            by have := hok_mono hv_ge h; simp [hd₀_f] at this
          simp only [hv_ok, Bool.false_eq_true, ↓reduceIte, hbad_eq' v.length hv_ge]
          change (if w₀.length ≤ v.length ∧ v.take w₀.length = w₀ ∧ (v.drop w₀.length).all (!·)
              then 1 else 0) = 1 ↔ _
          rw [hw₀.1]
          have hpre : v.take d₀ = w₀ ↔ w₀ <+: v := ⟨fun h ↦ List.prefix_iff_eq_take.mpr
            (by rw [hw₀.1, h]), fun h ↦ by
              rw [← hw₀.1]; exact (List.prefix_iff_eq_take.mp h).symm⟩
          simp only [hv_lt, false_and, false_or, hv_ge, true_and, hpre]
          by_cases hc : w₀ <+: v ∧ (v.drop d₀).all (!·) = true <;> simp [hc]
      refine ⟨isBinaryTree_iff.mpr fun u v huv hv ↦ ?_,
        Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ w₀ ++ List.replicate n false)
          (fun m n hmn ↦ by simpa using congrArg List.length hmn) fun n ↦ ?_⟩
      · rcases (htree_iff v).mp hv with ⟨hv_lt, hpv⟩ | ⟨_, hwv, hdropv⟩
        · have hok : ok v.length = true := Bool.eq_true_of_not_eq_false
            fun hnf ↦ Nat.find_min hall hv_lt (by simp [hnf])
          exact (htree_iff u).mpr (.inl ⟨lt_of_le_of_lt huv.length_le hv_lt,
            prefix_downward_of_cantWordOk hok_iff hok huv le_rfl hpv⟩)
        · by_cases hu_lt : u.length < d₀
          · exact (htree_iff u).mpr (.inl ⟨hu_lt, hw₀.2 u (List.prefix_iff_eq_take.mpr (by
              have ht := congrArg (List.take u.length) (List.prefix_iff_eq_take.mp hwv)
              rw [hw₀.1, List.take_take, min_eq_left (by omega)] at ht
              exact (List.prefix_iff_eq_take.mp huv).trans ht.symm)) hu_lt⟩)
          · have hu_ge : d₀ ≤ u.length := not_lt.mp hu_lt
            refine (htree_iff u).mpr (.inr ⟨hu_ge, List.prefix_iff_eq_take.mpr (by
              have ht2 := congrArg (List.take d₀) (List.prefix_iff_eq_take.mp huv)
              rw [List.take_take, min_eq_left hu_ge] at ht2
              have hwv' := List.prefix_iff_eq_take.mp hwv
              rw [hw₀.1] at hwv' ⊢; exact hwv'.trans ht2.symm),
              List.all_eq_true.mpr fun b hb ↦ by
                rcases huv with ⟨tu, rfl⟩; rw [List.drop_append_of_le_length hu_ge] at hdropv
                exact List.all_eq_true.mp hdropv b (List.mem_append_left _ hb)⟩)
      · exact (htree_iff _).mpr (.inr ⟨by simp [hw₀.1], List.prefix_append _ _,
          by rw [← hw₀.1, List.drop_left]; simp⟩)
  refine ⟨mem_choiceCantor_dom_iff.mpr ⟨hΦ_le, hTΦ.1, hTΦ.2⟩,
    fun q hq ↦ mem_totalize_toMultifunction_iff.mpr fun hp_dom ↦ ?_⟩
  have hΦ_eq_p : Φ p = p := by
    ext k; have h1 := hΦ_eq_if (binaryWordEquiv k)
    simp only [Equiv.symm_apply_apply, hΦ_dom_ok _ hp_dom, ↓reduceIte] at h1
    have := (mem_choiceCantor_dom_iff.mp hp_dom).1 k; rw [h1]; split_ifs <;> omega
  rw [sndStream_pairStream]; have hq' : q ∈ choiceCantor.toMultifunction (Φ p) := hq
  rwa [hΦ_eq_p] at hq'

/-- Unique Cantor choice problem $\mathsf{UC}_{2^\mathbb{N}}$. -/
noncomputable def uniqueChoiceCantor : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | (∀ k : ℕ, p k ≤ 1) ∧ (∀ k : ℕ, q k ≤ 1) ∧
    IsBinaryTree (treeOfCantor fun k ↦ decide (p k = 1)) ∧
    (∃! X : ℕ → Bool, X ∈ infinitePaths (treeOfCantor fun k ↦ decide (p k = 1))) ∧
    (fun k ↦ decide (q k = 1)) ∈ infinitePaths (treeOfCantor fun k ↦ decide (p k = 1))}⟩
/-- Definitional equality for `uniqueChoiceCantor`. -/
theorem uniqueChoiceCantor_def : uniqueChoiceCantor = ofBaireMulti ⟨fun p ↦
    {q : ℕ → ℕ | (∀ k : ℕ, p k ≤ 1) ∧ (∀ k : ℕ, q k ≤ 1) ∧
      IsBinaryTree (treeOfCantor fun k ↦ decide (p k = 1)) ∧
      (∃! X : ℕ → Bool, X ∈ infinitePaths (treeOfCantor fun k ↦ decide (p k = 1))) ∧
      (fun k ↦ decide (q k = 1)) ∈ infinitePaths (treeOfCantor fun k ↦ decide (p k = 1))}⟩ := by
  rfl
/-- Input representation of `uniqueChoiceCantor`. -/
@[simp, grind =] theorem uniqueChoiceCantor_ρX :
    uniqueChoiceCantor.ρX = Representation.idBaire := ofBaireMulti_ρX _
/-- Output representation of `uniqueChoiceCantor`. -/
@[simp, grind =] theorem uniqueChoiceCantor_ρY :
    uniqueChoiceCantor.ρY = Representation.idBaire := ofBaireMulti_ρY _
/-- Baire reflection fixes `uniqueChoiceCantor`. -/
@[simp, grind =] theorem toBaire_uniqueChoiceCantor :
    uniqueChoiceCantor.toBaire = uniqueChoiceCantor := toBaire_ofBaireMulti _
/-- Membership characterization for `uniqueChoiceCantor.toMultifunction`. -/
@[simp, grind =] theorem mem_uniqueChoiceCantor_toMultifunction_iff {p q : ℕ → ℕ} :
    q ∈ uniqueChoiceCantor.toMultifunction p ↔
      (∀ k : ℕ, p k ≤ 1) ∧ (∀ k : ℕ, q k ≤ 1) ∧
      IsBinaryTree (treeOfCantor fun k ↦ decide (p k = 1)) ∧
      (∃! X : ℕ → Bool, X ∈ infinitePaths (treeOfCantor fun k ↦ decide (p k = 1))) ∧
      (fun k ↦ decide (q k = 1)) ∈ infinitePaths (treeOfCantor fun k ↦ decide (p k = 1)) := by
  simp [uniqueChoiceCantor]
/-- Domain characterization for `uniqueChoiceCantor`. -/
theorem mem_uniqueChoiceCantor_dom_iff {p : ℕ → ℕ} :
    p ∈ uniqueChoiceCantor.dom ↔ (∀ k : ℕ, p k ≤ 1) ∧
      IsBinaryTree (treeOfCantor fun k ↦ decide (p k = 1)) ∧
      ∃! X : ℕ → Bool, X ∈ infinitePaths (treeOfCantor fun k ↦ decide (p k = 1)) := by
  rw [Problem.dom_eq, Multifunction.mem_dom_iff, Set.nonempty_def]
  simp only [mem_uniqueChoiceCantor_toMultifunction_iff]
  exact ⟨fun ⟨_, hp, _, hb, hu, _⟩ ↦ ⟨hp, hb, hu⟩, fun ⟨hp, hb, X, hX, hu⟩ ↦
    ⟨fun k ↦ (X k).toNat, hp, fun k ↦ Nat.le_of_lt_succ (Bool.toNat_lt _),
      hb, ⟨X, hX, hu⟩, by simpa using hX⟩⟩

private def ucCantorCands (w : List ℕ) (d : ℕ) : List (List Bool) :=
  (allBinaryWords d).filter fun u ↦
    (List.range (d + 1)).all fun j ↦ decide (w.getD (binaryWordEquiv.symm (u.take j)) 0 = 1)

private def ucCantorBit (w : List ℕ) (n d : ℕ) : Option Bool :=
  (ucCantorCands w d).head?.bind fun u ↦ (u[n]?).bind fun b ↦
    bif (ucCantorCands w d).all fun v ↦ decide (v[n]? = some b) then some b else none

private def ucCantorCand (w : List ℕ) (n : ℕ) : Option ℕ :=
  ((List.range w.length).filterMap fun d ↦
    if n < d ∧ powTwo (d + 1) ≤ w.length then (ucCantorBit w n d).map Bool.toNat else none).head?

private lemma computable₂_ucCantorCand : Computable₂ ucCantorCand := by
  have hcands : Computable₂ ucCantorCands :=
    (computable_list_filter (primrec_allBinaryWords.to_comp.comp Computable.snd)
      (computable_list_all (computable_list_range.comp
          (Computable.succ.comp (Computable.snd.comp Computable.fst)))
        (computable_eq.comp (computable_list_getD0.comp (Computable.fst.comp
          (Computable.fst.comp Computable.fst)) (computable_binaryWordEquiv_symm.comp
            (computable_list_take.comp Computable.snd (Computable.snd.comp Computable.fst))))
          (Computable.const 1)).to₂).to₂).to₂
  have hc : Computable fun wnd : (List ℕ × ℕ) × ℕ ↦ ucCantorCands wnd.1.1 wnd.2 :=
    hcands.comp (Computable.fst.comp Computable.fst) Computable.snd
  have hbit : Computable fun wnd : (List ℕ × ℕ) × ℕ ↦ ucCantorBit wnd.1.1 wnd.1.2 wnd.2 :=
    Computable.option_bind (computable_list_head?.comp hc)
      (Computable.option_bind (Computable.list_getElem?.comp Computable.snd
          (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        (Computable.cond (computable_list_all (hc.comp (Computable.fst.comp Computable.fst))
          (computable_eq.comp (Computable.list_getElem?.comp Computable.snd (Computable.snd.comp
            (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))))
            (Computable.option_some.comp (Computable.snd.comp Computable.fst))).to₂)
          (Computable.option_some.comp Computable.snd) (Computable.const none)).to₂).to₂
  exact ((computable_list_head?.comp (computable_list_filterMap
    (computable_list_range.comp (Computable.list_length.comp Computable.fst))
    (computable_ite_bool (computable_and.comp
        (computable_nat_lt.comp (Computable.snd.comp Computable.fst) Computable.snd)
        (computable_nat_le.comp (computable_powTwo.comp (Computable.succ.comp Computable.snd))
          (Computable.list_length.comp (Computable.fst.comp Computable.fst))))
      (Computable.option_map (hbit.comp (Computable.fst.pair Computable.snd))
        (computable_bool_toNat.comp Computable.snd).to₂)
      (Computable.const none)).to₂)).of_eq
      (g := fun wn : List ℕ × ℕ ↦ ucCantorCand wn.1 wn.2) fun ⟨w, n⟩ ↦ by
        simp [ucCantorCand, Bool.and_eq_true]).to₂

/-- Unique Cantor choice is Weihrauch equivalent to `Problem.idBaire` (`jump.tex:365-367`). -/
theorem weihrauchEquiv_uniqueChoiceCantor_idBaire :
    WeihrauchEquiv uniqueChoiceCantor Problem.idBaire := by
  classical
  refine ⟨?_, ?_⟩
  · refine weihrauchReducible_idBaire_of_firstPrefixStage uniqueChoiceCantor_ρX
      uniqueChoiceCantor_ρY computable₂_ucCantorCand fun p hp ↦ ?_
    obtain ⟨hp_le, hbin, X, hX, hu⟩ := mem_uniqueChoiceCantor_dom_iff.mp hp
    let T := treeOfCantor fun k ↦ decide (p k = 1)
    have hcand_eq : ∀ {w : List ℕ} {d : ℕ}, powTwo (d + 1) ≤ w.length →
        (∀ k < w.length, w.getD k 0 = p k) → ∀ u ∈ allBinaryWords d,
        (u ∈ ucCantorCands w d ↔ u ∈ T) := fun {w d} hle hw u hu ↦ by
      have hud := mem_allBinaryWords_iff.mp hu
      simp only [ucCantorCands, List.mem_filter, hu, true_and, List.all_eq_true, List.mem_range,
        Nat.lt_succ_iff, decide_eq_true_eq]
      refine ⟨fun hall ↦ mem_treeOfCantor_iff.mpr (by
          have h1 := hall d le_rfl; rw [List.take_of_length_le hud.le, hw _
            ((hud ▸ binaryWordEquiv_symm_lt_powTwo u).trans_le hle)] at h1; simp [h1]),
        fun huT j hj ↦ by
          rw [hw _ ((binaryWordEquiv_symm_lt_powTwo (u.take j)).trans_le
            ((monotone_powTwo (by have := List.length_take_le j u; omega)).trans hle))]
          exact of_decide_eq_true (mem_treeOfCantor_iff.mp
            ((isBinaryTree_iff.mp hbin) (List.take_prefix j u) huT))⟩
    have hXd_in : ∀ m d, powTwo (d + 1) ≤ m →
        List.ofFn (fun i : Fin d ↦ X i) ∈ ucCantorCands (prefixWord p m) d := fun m d hle ↦
      (hcand_eq (by simpa using hle) (fun k hk ↦ getD_prefixWord p (by simpa using hk) 0) _
        (mem_allBinaryWords_iff.mpr List.length_ofFn)).mpr (mem_infinitePaths_iff.mp hX d)
    have huniq_bit : ∀ m n b, ucCantorCand (prefixWord p m) n = some b → b = (X n).toNat := by
      intro m n b hmb; dsimp only [ucCantorCand] at hmb
      obtain ⟨d, _, hmap⟩ := List.mem_filterMap.mp (List.mem_of_head? hmb)
      split_ifs at hmap with hnd
      obtain ⟨bit, hbit, rfl⟩ := Option.map_eq_some_iff.mp hmap
      dsimp only [ucCantorBit] at hbit
      obtain ⟨u₀, _, hbit₁⟩ := Option.bind_eq_some_iff.mp hbit
      obtain ⟨c, _, hbit₂⟩ := Option.bind_eq_some_iff.mp hbit₁
      cases hall : (ucCantorCands (prefixWord p m) d).all fun v ↦ decide (v[n]? = some c)
      · simp [hall] at hbit₂
      · simp only [hall, Bool.cond_true, Option.some.injEq] at hbit₂; cases hbit₂
        have hc1 := of_decide_eq_true (List.all_eq_true.mp hall _
          (hXd_in m d (by simpa using hnd.2)))
        rw [List.getElem?_eq_getElem (by simp [hnd.1]), List.getElem_ofFn] at hc1
        rw [Option.some.inj hc1]
    have hex_stage : ∀ n : ℕ, ∃ M : ℕ, ucCantorCand (prefixWord p M) n = some (X n).toNat := by
      intro n; let T' : Set (List Bool) := {v ∈ T | v.length ≤ n ∨ v[n]? = some (!X n)}
      have hfin : {v ∈ T' | ([] : List Bool) <+: v}.Finite := by
        by_contra hinf
        have hbin' : IsBinaryTree T' := isBinaryTree_iff.mpr fun u v huv ⟨hvT, hd⟩ ↦
          ⟨(isBinaryTree_iff.mp hbin) huv hvT, (le_or_gt u.length n).imp id fun hgt ↦ hd.elim
            (fun hv_le ↦ absurd (huv.length_le.trans hv_le) (not_le_of_gt hgt)) fun hvn ↦ by
              obtain ⟨_, hvn_eq⟩ := List.getElem?_eq_some_iff.mp hvn
              rw [List.getElem?_eq_getElem hgt, huv.getElem hgt, hvn_eq]⟩
        have hT'_inf : T'.Infinite := by
          rwa [show {v ∈ T' | ([] : List Bool) <+: v} = T' by ext; simp] at hinf
        obtain ⟨Y, hY⟩ := hbin'.nonempty_infinitePaths hT'_inf
        have hYX := hu Y (mem_infinitePaths_iff.mpr fun m ↦ (mem_infinitePaths_iff.mp hY m).1)
        rcases (mem_infinitePaths_iff.mp hY (n + 1)).2 with hle | hvn
        · simp at hle
        · rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn, congrFun hYX n] at hvn
          cases hxn : X n <;> simp [hxn] at hvn
      obtain ⟨d₀, hd₀⟩ := exists_depth_no_ext_of_finite hfin
      let d := max (n + 1) d₀; let M := powTwo (d + 1) + 1; refine ⟨M, ?_⟩
      have hd_bit : ucCantorBit (prefixWord p M) n d = some (X n) := by
        have hall_un : ∀ u ∈ ucCantorCands (prefixWord p M) d, u[n]? = some (X n) := fun u hu ↦ by
          have hud := mem_allBinaryWords_iff.mp (List.mem_filter.mp hu).1
          have huT := (hcand_eq (by simp [M])
            (fun k hk ↦ getD_prefixWord p (by simpa using hk) 0) u
            (List.mem_filter.mp hu).1).mp hu
          rw [List.getElem?_eq_getElem (by omega)]; congr 1; by_contra hne
          have htake_T : u.take d₀ ∈ T := (isBinaryTree_iff.mp hbin) (List.take_prefix d₀ u) huT
          refine hd₀ (u.take d₀) (mem_allBinaryWords_iff.mpr
              (by rw [List.length_take, hud]; exact min_eq_left (le_max_right _ _))) ?_
          have hmemT' : u.take d₀ ∈ T' := by
            refine ⟨htake_T, ?_⟩
            by_cases hle : (u.take d₀).length ≤ n
            · exact .inl hle
            · exact .inr (by rw [List.getElem?_eq_getElem (not_le.mp hle),
                List.getElem_take, Bool.eq_not_iff.mpr hne])
          simpa using hmemT'
        dsimp only [ucCantorBit]
        cases hc : (ucCantorCands (prefixWord p M) d).head? with
        | none =>
          exact absurd (List.head?_eq_none_iff.mp hc)
            (List.ne_nil_of_mem (hXd_in M d (by simp [M])))
        | some u₀ =>
          simp only [Option.bind_some, hall_un u₀ (List.mem_of_head? hc),
            List.all_eq_true.mpr fun v hv ↦ decide_eq_true (hall_un v hv), Bool.cond_true]
      have hd_mem : (X n).toNat ∈ (List.range (prefixWord p M).length).filterMap fun j ↦
          if n < j ∧ powTwo (j + 1) ≤ (prefixWord p M).length then
            (ucCantorBit (prefixWord p M) n j).map Bool.toNat else none :=
        List.mem_filterMap.mpr ⟨d, List.mem_range.mpr (by
          rw [length_prefixWord]; exact (lt_powTwo_succ d).trans_le (by simp [M])),
          by rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by simp [M]⟩ h, hd_bit]; rfl⟩
      cases hres : ucCantorCand (prefixWord p M) n with
      | none => exact absurd (List.head?_eq_none_iff.mp hres) (List.ne_nil_of_mem hd_mem)
      | some b => exact congrArg some (huniq_bit M n b hres)
    exact ⟨fun n ↦ (X n).toNat, mem_uniqueChoiceCantor_toMultifunction_iff.mpr ⟨hp_le,
      fun k ↦ Nat.le_of_lt_succ (Bool.toNat_lt _), hbin, ⟨X, hX, hu⟩, by simpa using hX⟩,
      fun n ↦ ⟨fun m b ↦ huniq_bit m n b, hex_stage n⟩⟩
  · let p₀ : ℕ → ℕ := fun k ↦ if (binaryWordEquiv k).all (!·) then 1 else 0
    have hp₀_mem : ∀ v : List Bool,
        v ∈ treeOfCantor (fun k ↦ decide (p₀ k = 1)) ↔ v.all (!·) = true := fun v ↦ by
      rw [mem_treeOfCantor_iff, decide_eq_true_eq]; dsimp only [p₀]; rw [Equiv.apply_symm_apply]
      cases v.all (!·) <;> simp
    have hp₀_real : p₀ ∈ uniqueChoiceCantor.realizerDom := (Problem.mem_realizerDom_iff _).mpr
      ⟨p₀, by simp, ⟨fun _ ↦ 0, mem_uniqueChoiceCantor_toMultifunction_iff.mpr
        ⟨fun k ↦ by dsimp [p₀]; split_ifs <;> omega, fun _ ↦ by omega,
        isBinaryTree_iff.mpr fun _ _ huv hv ↦ (hp₀_mem _).mpr (List.all_eq_true.mpr fun b hb ↦
          List.all_eq_true.mp ((hp₀_mem _).mp hv) b (huv.mem hb)),
        ⟨fun _ ↦ false, mem_infinitePaths_iff.mpr fun n ↦ by rw [hp₀_mem, List.all_eq_true]; simp,
          fun Y hY ↦ funext fun n ↦ by
            have hm := (hp₀_mem _).mp ((mem_infinitePaths_iff.mp hY) (n + 1))
            simpa using List.all_eq_true.mp hm (Y n) (List.mem_ofFn.mpr ⟨⟨n, by omega⟩, rfl⟩)⟩,
        mem_infinitePaths_iff.mpr fun n ↦ by rw [hp₀_mem, List.all_eq_true]; simp⟩⟩⟩
    exact weihrauchReducible_idBaire_of_mem_realizerDom hp₀_real (Computable.cond
      (computable_list_all computable_binaryWordEquiv (computable_not.comp Computable.snd).to₂)
      (Computable.const 1) (Computable.const 0) |>.of_eq fun _ ↦ by simp [p₀, Bool.cond_eq_ite])

/-- Strict Weihrauch separation $\mathrm{id}_{\mathbb{N}^\mathbb{N}} <_{\mathrm{W}}
\mathsf{C}_{2^\mathbb{N}}$. -/
theorem weihrauchStrictLt_idBaire_choiceCantor : WeihrauchStrictLt Problem.idBaire choiceCantor :=
  let heqv := weihrauchEquiv_choiceCantor_wklProblem
  ⟨(weihrauchStrictLt_id_llpo.1.trans weihrauchStrictLt_llpo_wkl.1).trans heqv.2,
    fun h ↦ weihrauchStrictLt_id_llpo.2 (weihrauchStrictLt_llpo_wkl.1.trans (heqv.2.trans h))⟩

private def disProdChoiceVal (w : List ℕ) (k : ℕ) : ℕ :=
  match binaryWordEquiv k with
  | [] => 1
  | b :: u =>
    if w.getD (2 * binaryWordEquiv.symm u + 1) 0 = 1 ∧
        (List.range (u.length + 1)).all (fun t ↦ !decide (w.getD (2 * t) 0 = b.toNat + 1))
    then 1 else 0

/-- Cantor choice absorbs product with the discontinuity problem:
$\mathsf{DIS} \times \mathsf{C}_{2^\mathbb{N}} \le_{\mathrm{W}} \mathsf{C}_{2^\mathbb{N}}$. -/
theorem weihrauchReducible_disProblem_prod_choiceCantor :
    WeihrauchReducible (disProblem.prod choiceCantor) choiceCantor := by
  have h1 := strongWeihrauchReducible_prod strongWeihrauchReducible_disProblem_choiceFin_two
    (.refl choiceCantor)
  have h2 : StrongWeihrauchReducible ((choiceFin 2).prod choiceCantor) choiceCantor := by
    have hsub : Computable₂ fun (w : List ℕ) (bu : Bool × List Bool) ↦
        if w.getD (2 * binaryWordEquiv.symm bu.2 + 1) 0 = 1 ∧
            (List.range (bu.2.length + 1)).all
              (fun t ↦ !decide (w.getD (2 * t) 0 = bu.1.toNat + 1)) then 1 else 0 := by
      have hw := computable_list_getD0.comp (Computable.fst (α := List ℕ) (β := Bool × List Bool))
        (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
          (computable_binaryWordEquiv_symm.comp (Computable.snd.comp
            (Computable.snd (α := List ℕ) (β := Bool × List Bool))))))
      have hcheck := computable_list_all (computable_list_range.comp (Computable.succ.comp
        (Computable.list_length.comp (Computable.snd.comp
          (Computable.snd (α := List ℕ) (β := Bool × List Bool))))))
        (computable_not.comp (computable_eq.comp
          (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
            (computable_nat_mul.comp (Computable.const 2) Computable.snd))
          (Computable.succ.comp (computable_bool_toNat.comp
            (Computable.fst.comp (Computable.snd.comp Computable.fst)))))).to₂
      exact ((Computable.cond (computable_and.comp (computable_eq.comp hw (Computable.const 1))
          hcheck)
        (Computable.const 1) (Computable.const 0)).of_eq
          (g := fun x : List ℕ × Bool × List Bool ↦
            if x.1.getD (2 * binaryWordEquiv.symm x.2.2 + 1) 0 = 1 ∧
                (List.range (x.2.2.length + 1)).all
                  (fun t ↦ !decide (x.1.getD (2 * t) 0 = x.2.1.toNat + 1)) then 1 else 0)
          fun ⟨w, bu⟩ ↦ by dsimp only; simp [Bool.cond_eq_ite]).to₂
    have hval_c : Computable₂ disProdChoiceVal :=
      ((Computable.option_casesOn (computable_list_head?.comp
          (computable_binaryWordEquiv.comp Computable.snd))
        (Computable.const 1)
        (hsub.comp (Computable.fst.comp Computable.fst)
          (Computable.snd.pair (computable_list_tail.comp (computable_binaryWordEquiv.comp
            (Computable.snd.comp Computable.fst))))).to₂).of_eq
        (g := fun x : List ℕ × ℕ ↦ disProdChoiceVal x.1 x.2) fun ⟨w, k⟩ ↦ by
        dsimp only [disProdChoiceVal]
        exact (show ∀ l : List Bool, Option.casesOn l.head? 1 (fun val ↦
            if w.getD (2 * binaryWordEquiv.symm l.tail + 1) 0 = 1 ∧
                (List.range (l.tail.length + 1)).all
                  (fun t ↦ !decide (w.getD (2 * t) 0 = val.toNat + 1)) then 1 else 0) =
            match l with
            | [] => 1
            | b :: u => if w.getD (2 * binaryWordEquiv.symm u + 1) 0 = 1 ∧
                (List.range (u.length + 1)).all
                  (fun t ↦ !decide (w.getD (2 * t) 0 = b.toNat + 1)) then 1 else 0
          from fun l ↦ by cases l <;> rfl) (binaryWordEquiv k)).to₂
    let bound (k : ℕ) : ℕ := max (2 * k + 2) (2 * ((binaryWordEquiv k).length + 1))
    have hbound : Computable bound := computable_nat_max.comp
      (Computable.succ.comp (Computable.succ.comp
        (computable_nat_mul.comp (Computable.const 2) Computable.id)))
      (computable_nat_mul.comp (Computable.const 2) (Computable.succ.comp
        (Computable.list_length.comp computable_binaryWordEquiv)))
    let H (p : ℕ → ℕ) (k : ℕ) : ℕ := disProdChoiceVal (prefixWord p (bound k)) k
    have hH_val : ∀ (p : ℕ → ℕ) (v : List Bool), H p (binaryWordEquiv.symm v) =
        match v with
        | [] => 1
        | b :: u => if sndStream p (binaryWordEquiv.symm u) = 1 ∧
            ∀ t < u.length + 1, fstStream p t ≠ b.toNat + 1 then 1 else 0 := fun p v ↦ by
      dsimp only [H, disProdChoiceVal]; rw [Equiv.apply_symm_apply]
      cases v with | nil => rfl | cons b u =>
        have hlt_u : binaryWordEquiv.symm u < binaryWordEquiv.symm (b :: u) := by
          cases b <;> simp [binaryWordEquiv_symm_cons] <;> omega
        have hall_eq : (List.range (u.length + 1)).all (fun t ↦
            !decide ((prefixWord p (bound (binaryWordEquiv.symm (b :: u)))).getD (2 * t) 0 =
              b.toNat + 1)) = true ↔ ∀ t < u.length + 1, fstStream p t ≠ b.toNat + 1 := by
          simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
          refine forall_congr' fun t ↦ imp_congr_right fun ht ↦ ?_
          have hle : 2 * ((binaryWordEquiv (binaryWordEquiv.symm (b :: u))).length + 1) ≤
              bound (binaryWordEquiv.symm (b :: u)) := le_max_right _ _
          rw [Equiv.apply_symm_apply] at hle; simp only [List.length_cons] at hle
          rw [getD_prefixWord p (by omega : 2 * t < _) 0, fstStream_apply]
        dsimp only; rw [getD_prefixWord p (lt_of_lt_of_le (by omega) (le_max_left _ _)) 0]
        change (if p (2 * binaryWordEquiv.symm u + 1) = 1 ∧ _ then 1 else 0) = _
        rw [← sndStream_apply p (binaryWordEquiv.symm u)]
        by_cases h1 : sndStream p (binaryWordEquiv.symm u) = 1 <;>
          by_cases h2 : ∀ t < u.length + 1, fstStream p t ≠ b.toNat + 1 <;>
          simp only [h1, h2, hall_eq, and_self, and_false, false_and, ↓reduceIte]
    refine strongWeihrauchReducible_iff_pointwise.mpr
      ⟨fun p ↦ Part.some (H p), fun q ↦ Part.some (pairStream (fun _ ↦ q 0) (tailStream q)),
        isType2Computable_bounded hbound hval_c (fun _ _ ↦ rfl),
        isType2Computable_some_pair (isType2Computable_constCoord Computable.id 0)
          isType2Computable_tailStream, fun p x hxp ⟨y₀, hy₀⟩ ↦ ?_⟩
    obtain ⟨hx1, hx2⟩ := Representation.mem_prod_iff.mp hxp
    have hp1 : x.1 = fstStream p := by simpa [← fstStream_eq_evenSubseq] using hx1
    have hp2 : x.2 = sndStream p := by simpa [← sndStream_eq_oddSubseq] using hx2
    obtain ⟨hp1_le, _, hb₀_out⟩ := mem_choiceFin_toMultifunction_iff.mp hy₀.1
    obtain ⟨hp2_le, -, hbin2, hinf2, _⟩ := mem_choiceCantor_toMultifunction_iff.mp hy₀.2
    obtain ⟨X₂, hX₂⟩ := hbin2.nonempty_infinitePaths hinf2
    let b₀ : Bool := decide (y₀.1 0 = 1)
    have hb₀_nat : b₀.toNat = y₀.1 0 := by
      rcases (Nat.lt_succ_iff.mp (by omega : y₀.1 0 < 2) : y₀.1 0 ≤ 1).eq_or_lt with h1' | _
      · simp [b₀, h1']
      · simp [b₀, show y₀.1 0 = 0 by omega]
    let T := treeOfCantor fun k ↦ decide (H p k = 1)
    have hT_mem : ∀ v : List Bool, v ∈ T ↔
        (match v with
        | [] => True
        | b :: u => sndStream p (binaryWordEquiv.symm u) = 1 ∧
            ∀ t < u.length + 1, fstStream p t ≠ b.toNat + 1) := fun v ↦ by
      rw [mem_treeOfCantor_iff, decide_eq_true_eq, hH_val]; cases v <;> simp
    have hT_bin : IsBinaryTree T := isBinaryTree_iff.mpr fun u v huv hv ↦ by
      cases u with | nil => exact (hT_mem []).mpr trivial | cons bu uu =>
        cases v with | nil => rcases huv with ⟨t, ht⟩; simp at ht | cons bv vv =>
          obtain ⟨rfl, huu⟩ := List.cons_prefix_cons.mp huv
          obtain ⟨hvv, hfor⟩ := (hT_mem (bu :: vv)).mp hv
          refine (hT_mem (bu :: uu)).mpr ⟨?_, fun t ht ↦ hfor t (lt_of_lt_of_le ht (by
            simpa using Nat.succ_le_succ huu.length_le))⟩
          simpa [hp2, mem_treeOfCantor_iff] using (isBinaryTree_iff.mp hbin2) huu
            (mem_treeOfCantor_iff.mpr (decide_eq_true (by simpa [hp2] using hvv)))
    let pathWord (n : ℕ) : List Bool :=
      match n with | 0 => [] | m + 1 => b₀ :: List.ofFn (fun i : Fin m ↦ X₂ i)
    have hT_inf : T.Infinite := Set.infinite_of_injective_forall_mem (f := pathWord)
      (fun m n hmn ↦ by
        have hlen := congrArg List.length hmn
        cases m <;> cases n <;> simp only [pathWord, List.length_nil, List.length_cons,
          List.length_ofFn] at hlen <;> first | rfl | omega)
      fun
      | 0 => (hT_mem []).mpr trivial
      | m + 1 => (hT_mem _).mpr ⟨by
          have hmx := mem_treeOfCantor_iff.mp (mem_infinitePaths_iff.mp hX₂ m)
          simpa [hp2] using of_decide_eq_true hmx,
          fun t _ ↦ hb₀_nat ▸ fun h ↦ hb₀_out ⟨t, by simpa [hp1] using h⟩⟩
    have hdom_c : (choiceCantor.toMultifunction (H p)).Nonempty := by
      rw [← Multifunction.mem_dom_iff, ← Problem.dom_eq, mem_choiceCantor_dom_iff]
      exact ⟨fun k ↦ by dsimp only [H, disProdChoiceVal]; cases binaryWordEquiv k with
        | nil => exact le_rfl | cons _ _ => dsimp only; split_ifs <;> omega, hT_bin, hT_inf⟩
    refine ⟨H p, Part.mem_some _, H p, by simp, hdom_c, fun q r hqr hq_rel ↦ ?_⟩
    obtain rfl : r = q := by simpa using hqr
    obtain ⟨-, hq_le, -, -, hq_path⟩ := mem_choiceCantor_toMultifunction_iff.mp hq_rel
    refine ⟨pairStream (fun _ ↦ r 0) (tailStream r), Part.mem_some _,
      (fun _ ↦ r 0, tailStream r), ?_, ?_, ?_⟩
    · rw [Problem.prod_ρY, Representation.mem_prod_iff, choiceFin_ρY, choiceCantor_ρY,
        ← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq]; simp
    · refine mem_choiceFin_toMultifunction_iff.mpr ⟨by simpa [hp1] using hp1_le,
        by change r 0 < 2; have := hq_le 0; omega, fun ⟨t, ht⟩ ↦ ?_⟩
      have hm := mem_infinitePaths_iff.mp hq_path (t + 1); rw [List.ofFn_succ, hT_mem] at hm
      have hq0_nat : (decide (r 0 = 1)).toNat = r 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hq_le 0) with h | h <;> simp [h]
      exact hm.2 t (by simp) (by
        change fstStream p t = (decide (r 0 = 1)).toNat + 1; rw [hq0_nat]; simpa [hp1] using ht)
    · refine mem_choiceCantor_toMultifunction_iff.mpr
        ⟨by simpa [hp2] using hp2_le, fun k ↦ by simpa [tailStream_apply] using hq_le (k + 1),
          by simpa [hp2] using hbin2, by simpa [hp2] using hinf2,
          mem_infinitePaths_iff.mpr fun n ↦ ?_⟩
      have hm := mem_infinitePaths_iff.mp hq_path (n + 1); rw [List.ofFn_succ, hT_mem] at hm
      exact mem_treeOfCantor_iff.mpr (decide_eq_true (by simpa [hp2] using hm.1))
  exact (h1.trans h2).weihrauchReducible

end ChoiceCantor

end Papers.arxiv_2402_13163
