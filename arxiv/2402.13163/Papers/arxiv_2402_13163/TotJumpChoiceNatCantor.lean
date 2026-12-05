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

public import Papers.arxiv_2402_13163.TotJumpId

/-!
# Totalizing Jump of $\mathsf{C}_{\mathbb{N}}$ and Range Exclusion of $\mathsf{TC}_{\mathbb{N}}$

This module formalizes Theorem 4.13, Remark 4.14, and Theorem 4.15 of Section 4.2, together with
shared error-aborting evaluation infrastructure for totalized parallel products with $\mathsf{W}$,
under standard Lean axioms for Andrews, Lempp, Marcone, Miller, and Valenti, *A jump operator on
the Weihrauch degrees* (`arXiv:2402.13163v2`):

- Strict separation $\mathsf{C}_{\mathbb{N}} <_{\mathrm{W}} \mathsf{TC}_{\mathbb{N}}$
  (`weihrauchStrictLt_choiceNat_totalChoiceNat`) and Remark 4.14
  (`not_isBaireCoTotal_totalChoiceNat`, showing that $\mathsf{TC}_{\mathbb{N}}$ is total,
  non-Baire-co-total, join-irreducible, and outside $\mathrm{ran}(\mathsf{tJ})$).
- Theorem 4.13 (`weihrauchStrictLt_totalChoiceNat_totJump_choiceNat`,
  `weihrauchReducible_choiceNat_of_totalChoiceNat_weihrauchReducible_totJump`,
  `not_weihrauchEquiv_totalChoiceNat_totJump`, `totalChoiceNat_degree_notMem_range_totJumpDegree`):
  no problem $f$ satisfies $\mathsf{TC}_{\mathbb{N}} \equiv_{\mathrm{W}} \mathsf{tJ}(f)$.
- Theorem 4.15 (`weihrauchEquiv_totJump_choiceNat_totalize_prod_wPi02Pi01`):
  $\mathsf{tJ}(\mathsf{C}_{\mathbb{N}}) \equiv_{\mathrm{W}}
  \mathsf{T}(\mathsf{C}_{\mathbb{N}} \times \mathsf{W})$.

## Main declarations

- `Papers.arxiv_2402_13163.weihrauchStrictLt_choiceNat_totalChoiceNat`,
  `Papers.arxiv_2402_13163.not_isBaireCoTotal_totalChoiceNat`.
- `Papers.arxiv_2402_13163.weihrauchStrictLt_totalChoiceNat_totJump_choiceNat`,
  `Papers.arxiv_2402_13163.not_weihrauchEquiv_totalChoiceNat_totJump`,
  `Papers.arxiv_2402_13163.totalChoiceNat_degree_notMem_range_totJumpDegree`.
- `Papers.arxiv_2402_13163.weihrauchEquiv_totJump_choiceNat_totalize_prod_wPi02Pi01`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`, Section 4.2):
  - Theorem 4.13 (`\thlabel{thm:tcn_notin_ran(j)}`, lines 1665–1704).
  - Remark 4.14 (lines 1710–1714).
  - Theorem 4.15 (lines 1716–1749).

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

private lemma isType2Computable_evalType2_coord (c : ℕ)
    {g : (ℕ → ℕ) → (ℕ → ℕ)} (hg : IsType2Computable (fun p ↦ Part.some (g p))) :
    IsType2Computable (fun p : ℕ → ℕ ↦ evalType2 (p c) (g p)) := by
  have hut : IsType2Computable (fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) :=
    (funext univType2_def : univType2 = fun x : ℕ → ℕ ↦ evalType2 (x 0) (tailStream x)) ▸
      isType2Computable_univType2
  simpa only [prependTag_zero, tailStream_prependTag] using
    isType2Computable_comp_some _ hut (isType2Computable_prependTag_coord c hg)

private lemma exists_baire_problem_degree_eq (d : WeihrauchDegree) :
    ∃ f : Problem (ℕ → ℕ) (ℕ → ℕ), f.degree = d :=
  Quotient.inductionOn' d fun f ↦
    ⟨f, Quotient.sound (s := baireWeihrauchSetoid) (weihrauchEquiv_toBaire f).symm⟩

private lemma head?_filterMap_range_of_le {β : Type*} {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    {g₁ g₂ : ℕ → Option β} (hg : ∀ i < L₁, g₁ i = g₂ i) {b : β}
    (hb : ((List.range L₁).filterMap g₁).head? = some b) :
    ((List.range L₂).filterMap g₂).head? = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [List.range_add, List.filterMap_append,
    ← List.filterMap_congr fun i hi ↦ hg i (List.mem_range.mp hi)]
  cases hxs : (List.range L₁).filterMap g₁ with
  | nil => simp [hxs] at hb
  | cons a xs' => simpa [hxs] using hb

private def evenSubword (w : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).map fun j ↦ w.getD (2 * j) 0

private lemma computable_evenSubword : Computable₂ evenSubword :=
  (Computable.list_map (computable_list_range.comp Computable.snd)
    (computable_list_getD0.comp (Computable.fst.comp Computable.fst)
      (computable_nat_mul.comp (Computable.const 2) Computable.snd)).to₂).to₂

private lemma evenSubword_prefixWord (pq : ℕ → ℕ) {n k : ℕ} (hk : 2 * k ≤ n) :
    evenSubword (prefixWord pq n) k = prefixWord (fstStream pq) k := by
  refine List.ext_getElem (by simp [evenSubword]) fun j hj₁ _ ↦ ?_
  simp only [evenSubword, List.length_map, List.length_range] at hj₁
  simp only [evenSubword, List.getElem_map, List.getElem_range]
  rw [getD_prefixWord pq (by omega : 2 * j < n) 0]
  simp

end Helpers

section TotalChoiceNatNotInRange

/-- Strict Weihrauch separation $\mathsf{C}_{\mathbb{N}} <_{\mathrm{W}}
\mathsf{TC}_{\mathbb{N}}$ (`jump.tex:1714`). -/
theorem weihrauchStrictLt_choiceNat_totalChoiceNat :
    WeihrauchStrictLt choiceNat totalChoiceNat := by
  classical
  refine ⟨totalChoiceNat_def ▸ weihrauchReducible_totalize choiceNat, fun hred ↦ ?_⟩
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ :=
    (weihrauchReducible_baire_iff totalChoiceNat_ρX totalChoiceNat_ρY
      choiceNat_ρX choiceNat_ρY).mp hred
  have hstep : ∀ (w : List ℕ) (m : ℕ), ∃ w' : List ℕ,
      w <+: w' ∧ w.length + 1 ≤ w'.length ∧
      ∀ p ∈ PiNat.wordCylinder w', ∀ y ∈ Φ p, m + 1 ∈ Set.range y := fun w m ↦ by
    let pw : ℕ → ℕ := PiNat.prependWord w (fun _ ↦ 0)
    have hpw_fin : ∃ B : ℕ, ∀ i : ℕ, pw i ≤ B := by
      refine ⟨listMaxNat w, fun i ↦ ?_⟩
      dsimp only [pw]
      by_cases hi : i < w.length
      · rw [PiNat.prependWord_apply_of_lt hi]
        exact listMaxNat_le (List.getElem_mem hi)
      · rw [PiNat.prependWord_apply_of_le (not_lt.mp hi)]; exact Nat.zero_le _
    have hpw_dom : pw ∈ choiceNat.dom := by
      obtain ⟨B, hB⟩ := hpw_fin
      exact mem_choiceNat_dom_iff.mpr ⟨B, fun ⟨i, hi⟩ ↦ by have := hB i; omega⟩
    obtain ⟨y₀, hy₀, _, hKy₀⟩ := hpt pw (by rw [totalChoiceNat_dom]; trivial)
    by_cases hm_in : m + 1 ∈ Set.range y₀
    · obtain ⟨j, hj⟩ := hm_in
      obtain ⟨M₀, hM₀⟩ := hcΦ.isType2Continuous.exists_cylinder_eq_of_mem hy₀ (j + 1)
      let M := max M₀ (w.length + 1)
      refine ⟨prefixWord pw M, ?_, by simp [M], fun p hp y hy ↦ ?_⟩
      · refine List.prefix_iff_eq_take.mpr (List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_)
        · simp [M]
        · dsimp only [pw]
          rw [List.getElem_take, getElem_prefixWord,
            PiNat.prependWord_apply_of_lt (by simpa using hi₁)]
      · have hp_cyl : p ∈ PiNat.cylinder pw M₀ := PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
          have hiM : i < M := hi.trans_le (le_max_left _ _)
          have hw_eq := PiNat.mem_wordCylinder_iff.mp hp i (by simpa [M] using hiM)
          simpa [getElem_prefixWord] using hw_eq
        exact ⟨j, (hM₀ p hp_cyl y hy j (Nat.lt_succ_self j)).trans hj⟩
    · have hqm_mem : (fun _ ↦ m) ∈ choiceNat.toMultifunction y₀ :=
        mem_choiceNat_toMultifunction_iff.mpr hm_in
      obtain ⟨r₀, hr₀, hr₀_tot⟩ := hKy₀ (fun _ ↦ m) hqm_mem
      obtain ⟨M₁, hM₁⟩ := hcΨ.isType2Continuous.exists_cylinder_eq_of_mem hr₀ 1
      let L₁ := max M₁ w.length
      let w₁ : List ℕ := prefixWord pw L₁ ++ [r₀ 0 + 1]
      let p₁ : ℕ → ℕ := PiNat.prependWord w₁ (fun _ ↦ 0)
      have hp₁_dom : p₁ ∈ choiceNat.dom := by
        refine mem_choiceNat_dom_iff.mpr ⟨listMaxNat w₁, fun ⟨i, hi⟩ ↦ ?_⟩
        dsimp only [p₁] at hi
        by_cases hiw : i < w₁.length
        · have := listMaxNat_le (List.getElem_mem hiw)
          rw [PiNat.prependWord_apply_of_lt hiw] at hi; omega
        · rw [PiNat.prependWord_apply_of_le (not_lt.mp hiw)] at hi; omega
      have hp₁_has : r₀ 0 + 1 ∈ Set.range p₁ := ⟨L₁, by
        have hlt : L₁ < w₁.length := by simp [w₁]
        dsimp only [p₁]
        rw [PiNat.prependWord_apply_of_lt hlt]
        simp [w₁]⟩
      have hpq_cyl : pairStream p₁ (fun _ ↦ m) ∈
          PiNat.cylinder (pairStream pw (fun _ ↦ m)) M₁ :=
        PiNat.mem_cylinder_iff.mpr fun j hj ↦ by
          rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
          · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d := ⟨j / 2, by omega⟩
            have hdL : d < L₁ := lt_of_lt_of_le (by omega : d < M₁) (le_max_left _ _)
            have hdw : d < w₁.length := by simp [w₁]; omega
            simp only [pairStream_two_mul]
            dsimp only [p₁]
            rw [PiNat.prependWord_apply_of_lt hdw]
            simp [w₁, List.getElem_append_left (by simp [hdL] : d < (prefixWord pw L₁).length)]
          · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d + 1 := ⟨j / 2, by omega⟩
            simp [pairStream_two_mul_add_one]
      obtain ⟨y₁, hy₁, _, hKy₁⟩ := hpt p₁ (by rw [totalChoiceNat_dom]; trivial)
      have hm_y₁ : m + 1 ∈ Set.range y₁ := by
        by_contra hm_not
        obtain ⟨r₁, hr₁, hr₁_tot⟩ := hKy₁ (fun _ ↦ m)
          (mem_choiceNat_toMultifunction_iff.mpr hm_not)
        have hr₁_not : r₁ 0 + 1 ∉ Set.range p₁ :=
          mem_totalChoiceNat_toMultifunction_iff.mp hr₁_tot (mem_choiceNat_dom_iff.mp hp₁_dom)
        have hr₁_eq : r₁ 0 = r₀ 0 :=
          hM₁ (pairStream p₁ (fun _ ↦ m)) hpq_cyl r₁ hr₁ 0 Nat.zero_lt_one
        exact hr₁_not (hr₁_eq ▸ hp₁_has)
      obtain ⟨j, hj⟩ := hm_y₁
      obtain ⟨M₂, hM₂⟩ := hcΦ.isType2Continuous.exists_cylinder_eq_of_mem hy₁ (j + 1)
      let M := max M₂ w₁.length
      refine ⟨prefixWord p₁ M, ?_, ?_, fun p hp y hy ↦ ?_⟩
      · have hww₁ : w <+: w₁ := by
          have h1 : w <+: prefixWord pw L₁ := by
            refine List.prefix_iff_eq_take.mpr (List.ext_getElem ?_ fun i hi₁ _ ↦ ?_)
            · simp [L₁]
            · dsimp only [pw]
              rw [List.getElem_take, getElem_prefixWord,
                PiNat.prependWord_apply_of_lt (by simpa using hi₁)]
          exact h1.trans (List.prefix_append _ _)
        have hw₁p : w₁ <+: prefixWord p₁ M := by
          refine List.prefix_iff_eq_take.mpr (List.ext_getElem ?_ fun i hi₁ _ ↦ ?_)
          · simp [M]
          · dsimp only [p₁]
            rw [List.getElem_take, getElem_prefixWord, PiNat.prependWord_apply_of_lt hi₁]
        exact hww₁.trans hw₁p
      · have : w.length + 1 ≤ w₁.length := by simp [w₁, L₁]
        simp only [length_prefixWord, M]
        omega
      · have hp_cyl : p ∈ PiNat.cylinder p₁ M₂ := PiNat.mem_cylinder_iff.mpr fun i hi ↦ by
          have hiM : i < M := hi.trans_le (le_max_left _ _)
          have hw_eq := PiNat.mem_wordCylinder_iff.mp hp i (by simpa [M] using hiM)
          simpa [getElem_prefixWord] using hw_eq
        exact ⟨j, (hM₂ p hp_cyl y hy j (Nat.lt_succ_self j)).trans hj⟩
  let wf : ℕ → List ℕ := Nat.rec [] fun m w ↦ (hstep w m).choose
  have hwf_spec : ∀ m : ℕ, wf m <+: wf (m + 1) ∧ (wf m).length + 1 ≤ (wf (m + 1)).length ∧
      ∀ p ∈ PiNat.wordCylinder (wf (m + 1)), ∀ y ∈ Φ p, m + 1 ∈ Set.range y :=
    fun m ↦ (hstep (wf m) m).choose_spec
  have hwf_len : ∀ m : ℕ, m ≤ (wf m).length := by
    intro m; induction m with
    | zero => simp [wf]
    | succ m ih => exact (Nat.succ_le_succ ih).trans (hwf_spec m).2.1
  have hwf_pfx : ∀ {a b : ℕ}, a ≤ b → wf a <+: wf b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih => exact ih.trans (hwf_spec (a + d)).1
  let pInf (i : ℕ) : ℕ := (wf (i + 1)).getD i 0
  have hpInf_cyl : ∀ m : ℕ, pInf ∈ PiNat.wordCylinder (wf m) := fun m ↦
    PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      dsimp only [pInf]
      have hi1 : i < (wf (i + 1)).length := Nat.lt_succ_self i |>.trans_le (hwf_len (i + 1))
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
      by_cases him : i + 1 ≤ m
      · exact (hwf_pfx him).getElem hi1
      · exact ((hwf_pfx (by omega : m ≤ i + 1)).getElem hi).symm
  obtain ⟨yInf, hyInf, hyInf_dom, _⟩ := hpt pInf (by rw [totalChoiceNat_dom]; trivial)
  obtain ⟨m₀, hm₀⟩ := mem_choiceNat_dom_iff.mp hyInf_dom
  exact hm₀ ((hwf_spec m₀).2.2 pInf (hpInf_cyl (m₀ + 1)) yInf hyInf)

/-- Strict upper bound $\mathsf{TC}_{\mathbb{N}} <_{\mathrm{W}}
\mathsf{tJ}(\mathsf{C}_{\mathbb{N}})$ (`jump.tex:1670-1675`). -/
theorem weihrauchStrictLt_totalChoiceNat_totJump_choiceNat :
    WeihrauchStrictLt totalChoiceNat (totJump choiceNat) := by
  refine ⟨totalChoiceNat_def ▸ weihrauchReducible_totalize_totJump_of_weihrauchReducible
      choiceNat_ρX choiceNat_ρY (WeihrauchReducible.refl choiceNat), fun hle ↦ ?_⟩
  exact not_weihrauchReducible_totJump_idBaire_totalChoiceNat
    ((weihrauchReducible_totJump_of_weihrauchReducible
      weihrauchStrictLt_idBaire_choiceNat.1).trans hle)

/-- **Remark 4.14** (`jump.tex:1710-1714`): `totalChoiceNat` is not Baire co-total. -/
theorem not_isBaireCoTotal_totalChoiceNat : ¬ IsBaireCoTotal totalChoiceNat := fun hco ↦
  weihrauchStrictLt_choiceNat_totalChoiceNat.2
    ((isBaireCoTotal_iff_forall_weihrauchReducible_totJump.mp hco _ _ choiceNat).mp
      weihrauchStrictLt_totalChoiceNat_totJump_choiceNat.1)

/-- Key step of **Theorem 4.13** (`jump.tex:1679-1703`): if $\mathsf{TC}_{\mathbb{N}}
\le_{\mathrm{W}} \mathsf{tJ}(f)$, then $\mathsf{C}_{\mathbb{N}} \le_{\mathrm{W}} f$. -/
theorem weihrauchReducible_choiceNat_of_totalChoiceNat_weihrauchReducible_totJump
    {X Y : Type*} {f : Problem X Y}
    (hred : WeihrauchReducible totalChoiceNat (totJump f)) :
    WeihrauchReducible choiceNat f := by
  classical
  obtain ⟨Φ, Ψ, hcΦ, hcΨ, hpt⟩ :=
    (weihrauchReducible_baire_iff totalChoiceNat_ρX totalChoiceNat_ρY
      (totJump_ρX f) (totJump_ρY f)).mp hred
  let p₀ : ℕ → ℕ := fun _ ↦ 0
  obtain ⟨x₀, hx₀, hx₀_dom, hKx₀⟩ := hpt p₀ (by rw [totalChoiceNat_dom]; trivial)
  obtain ⟨z₀, hz₀⟩ := hx₀_dom
  obtain ⟨r₀, hr₀, _⟩ := hKx₀ z₀ hz₀
  let m := r₀ 0
  obtain ⟨k, hk⟩ := hcΨ.isType2Continuous.exists_cylinder_eq_of_mem hr₀ 1
  let σ : List ℕ := List.replicate k 0 ++ [m + 1]
  have hσ_len : σ.length = k + 1 := by simp [σ]
  have hq_valid : ∀ q ∈ (restrictDom choiceNat (PiNat.wordCylinder σ)).dom,
      ∃ x ∈ Φ q, totJumpValid f (x 0) (x 1) (tailStream (tailStream x)) ∧
        ∀ z ∈ (totJump f).toMultifunction x,
          ∃ r ∈ Ψ (pairStream q z), r ∈ choiceNat.toMultifunction q := fun q hq_dom ↦ by
    obtain ⟨hq_cyl, hq_cn⟩ := (restrictDom_dom choiceNat (PiNat.wordCylinder σ)) ▸ hq_dom
    obtain ⟨x, hx, _, hKx⟩ := hpt q (by rw [totalChoiceNat_dom]; trivial)
    have hqm_mem : m + 1 ∈ Set.range q := ⟨k, by
      have hlt : k < σ.length := by simp [σ]
      have hget := PiNat.mem_wordCylinder_iff.mp hq_cyl k hlt
      simpa [σ] using hget⟩
    have hqz₀_cyl : pairStream q z₀ ∈ PiNat.cylinder (pairStream p₀ z₀) k :=
      PiNat.mem_cylinder_iff.mpr fun j hj ↦ by
        rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
        · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d := ⟨j / 2, by omega⟩
          have hdk : d < k := by omega
          have hdσ : d < σ.length := by simp [σ]; omega
          have hget := PiNat.mem_wordCylinder_iff.mp hq_cyl d hdσ
          simp only [pairStream_two_mul, p₀]
          rw [hget]
          simp [σ, List.getElem_append_left (by simp [hdk] : d < (List.replicate k 0).length)]
        · obtain ⟨d, rfl⟩ : ∃ d, j = 2 * d + 1 := ⟨j / 2, by omega⟩
          simp [pairStream_two_mul_add_one]
    have hval : totJumpValid f (x 0) (x 1) (tailStream (tailStream x)) := by
      by_contra hnv
      have hz₀_in : z₀ ∈ (totJump f).toMultifunction x :=
        mem_totJump_toMultifunction_iff.mpr fun hv ↦ (hnv hv).elim
      obtain ⟨r, hr, hr_tot⟩ := hKx z₀ hz₀_in
      have hr_cn : r 0 + 1 ∉ Set.range q :=
        mem_totalChoiceNat_toMultifunction_iff.mp hr_tot (mem_choiceNat_dom_iff.mp hq_cn)
      have hr0_eq : r 0 = m := hk (pairStream q z₀) hqz₀_cyl r hr 0 Nat.zero_lt_one
      exact hr_cn (hr0_eq ▸ hqm_mem)
    refine ⟨x, hx, hval, fun z hz ↦ ?_⟩
    obtain ⟨r, hr, hr_tot⟩ := hKx z hz
    exact ⟨r, hr, mem_choiceNat_toMultifunction_iff.mpr
      (mem_totalChoiceNat_toMultifunction_iff.mp hr_tot (mem_choiceNat_dom_iff.mp hq_cn))⟩
  let Hf : (ℕ → ℕ) →. (ℕ → ℕ) := fun q ↦
    (Φ q).bind fun x ↦ evalType2 (x 0) (tailStream (tailStream x))
  have hcHf : IsType2Computable Hf :=
    (isType2Computable_evalType2_coord 0 isType2Computable_tail2).comp hcΦ
  let innerEval : (ℕ → ℕ) →. (ℕ → ℕ) := fun x_qy ↦
    evalType2 (fstStream x_qy 1)
      (pairStream (tailStream (tailStream (fstStream x_qy))) (sndStream (sndStream x_qy)))
  have hc_inner : IsType2Computable innerEval := by
    have hpz := isType2Computable_some_pair
      (isType2Computable_some_comp (g := fun p ↦ tailStream (tailStream p))
        isType2Computable_tail2 isType2Computable_fstStream)
      (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)
    have h2 := isType2Computable_evalType2_coord 2 hpz
    have heq : (fun u : ℕ → ℕ ↦ evalType2 (u 2)
          (pairStream (tailStream (tailStream (fstStream u))) (sndStream (sndStream u)))) =
        innerEval := funext fun u ↦ by dsimp only [innerEval]; rw [fstStream_apply]
    exact heq ▸ h2
  let Kf : (ℕ → ℕ) →. (ℕ → ℕ) := fun qy ↦
    (((Φ (fstStream qy)).bind fun x ↦ Part.some (pairStream x qy)).bind fun x_qy ↦
      (innerEval x_qy).map fun z ↦ pairStream (fstStream (sndStream x_qy)) z).bind Ψ
  have hcKf : IsType2Computable Kf := by
    have hstep1 : IsType2Computable (fun qy : ℕ → ℕ ↦
        (Φ (fstStream qy)).bind fun x ↦ Part.some (pairStream x qy)) := by
      have hp := (isType2Computable_comp_some Φ hcΦ isType2Computable_fstStream).pair
        IsType2Computable.id
      have heq : (fun qy : ℕ → ℕ ↦ (Φ (fstStream qy)).bind fun x ↦
            (PFun.id (ℕ → ℕ) qy).map (pairStream x)) =
          fun qy ↦ (Φ (fstStream qy)).bind fun x ↦ Part.some (pairStream x qy) :=
        funext fun qy ↦ by simp [PFun.id]
      exact heq ▸ hp
    have hstep2 : IsType2Computable (fun x_qy : ℕ → ℕ ↦
        (innerEval x_qy).map fun z ↦ pairStream (fstStream (sndStream x_qy)) z) := by
      have hp := (isType2Computable_some_comp isType2Computable_fstStream
        isType2Computable_sndStream).pair hc_inner
      have heq : (fun u : ℕ → ℕ ↦ (Part.some (fstStream (sndStream u))).bind fun q ↦
            (innerEval u).map (pairStream q)) =
          fun u ↦ (innerEval u).map fun z ↦ pairStream (fstStream (sndStream u)) z :=
        funext fun u ↦ by simp
      exact heq ▸ hp
    exact hcΨ.comp (hstep2.comp hstep1)
  have hsub_red : WeihrauchReducible
      (restrictDom choiceNat (PiNat.wordCylinder σ)) f.toBaire := by
    refine (weihrauchReducible_baire_iff (by simp) (by simp)
      (Problem.toBaire_ρX f) (Problem.toBaire_ρY f)).mpr
      ⟨Hf, Kf, hcHf, hcKf, fun q hq_dom ↦ ?_⟩
    obtain ⟨x, hx, hval, hKx⟩ := hq_valid q hq_dom
    obtain ⟨⟨v, hv, hv_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
    have hq_cyl : q ∈ PiNat.wordCylinder σ :=
      ((restrictDom_dom choiceNat (PiNat.wordCylinder σ)) ▸ hq_dom).1
    refine ⟨v, Part.mem_bind_iff.mpr ⟨x, hx, hv⟩, hv_dom, fun y hy ↦ ?_⟩
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp (hdom_i v hv y hy)
    have hz_tj : z ∈ (totJump f).toMultifunction x :=
      mem_totJump_toMultifunction_iff.mpr fun _ ↦ ⟨v, hv, y, hy, hz⟩
    obtain ⟨r, hr, hr_cn⟩ := hKx z hz_tj
    refine ⟨r, ?_, mem_restrictDom_toMultifunction_iff.mpr ⟨hq_cyl, hr_cn⟩⟩
    refine Part.mem_bind_iff.mpr ⟨pairStream q z, Part.mem_bind_iff.mpr
      ⟨pairStream x (pairStream q y), ?_, ?_⟩, hr⟩
    · simp only [fstStream_pairStream]
      exact Part.mem_bind_iff.mpr ⟨x, hx, Part.mem_some _⟩
    · refine (Part.mem_map_iff _).mpr ⟨z, ?_, ?_⟩
      · have hx12 : fstStream (pairStream x (pairStream q y)) 1 = x 1 := by
          rw [fstStream_pairStream]
        dsimp only [innerEval]
        rwa [hx12, fstStream_pairStream, sndStream_pairStream, sndStream_pairStream]
      · simp
  exact ((isBaireFractal_iff.mp isBaireFractal_choiceNat).2 σ).1.trans
    (hsub_red.trans (weihrauchEquiv_toBaire f).symm.1)

/-- **Theorem 4.13** (`thm:tcn_notin_ran(j)`, `jump.tex:1665-1704`): there is no computational
problem $f$ such that $\mathsf{TC}_{\mathbb{N}} \equiv_{\mathrm{W}} \mathsf{tJ}(f)$. -/
theorem not_weihrauchEquiv_totalChoiceNat_totJump {X Y : Type*} (f : Problem X Y) :
    ¬ WeihrauchEquiv totalChoiceNat (totJump f) := fun ⟨hle, hge⟩ ↦
  weihrauchStrictLt_totalChoiceNat_totJump_choiceNat.2
    ((weihrauchReducible_totJump_of_weihrauchReducible
      (weihrauchReducible_choiceNat_of_totalChoiceNat_weihrauchReducible_totJump hle)).trans hge)

/-- **Theorem 4.13** (degree form): `totalChoiceNat.degree ∉ Set.range totJumpDegree`. -/
theorem totalChoiceNat_degree_notMem_range_totJumpDegree :
    totalChoiceNat.degree ∉ Set.range totJumpDegree := by
  rintro ⟨d, hd⟩
  obtain ⟨f, rfl⟩ := exists_baire_problem_degree_eq d
  rw [totJumpDegree_degree, Problem.degree_eq_degree_iff] at hd
  exact not_weihrauchEquiv_totalChoiceNat_totJump f hd.symm

end TotalChoiceNatNotInRange

section SharedAbortInfrastructure

/-- Domain characterization for `Problem.prod` on a pair `(x₁, x₂)`. -/
lemma mem_prod_dom_iff {U₁ V₁ U₂ V₂ : Type*} {f₁ : Problem U₁ V₁} {f₂ : Problem U₂ V₂}
    {x₁ : U₁} {x₂ : U₂} :
    (x₁, x₂) ∈ (f₁.prod f₂).dom ↔ x₁ ∈ f₁.dom ∧ x₂ ∈ f₂.dom :=
  ⟨fun ⟨⟨y₁, y₂⟩, hy₁, hy₂⟩ ↦ ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩,
    fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ⟨(y₁, y₂), hy₁, hy₂⟩⟩

/-- Strong Weihrauch equivalence between `totalize (f.prod g)` and `totalize (f.prod g).toBaire`
for Baire-space problems `f, g` equipped with `Representation.idBaire`. -/
lemma strongWeihrauchEquiv_totalize_prod_toBaire
    {f g : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire)
    (hgX : g.ρX = Representation.idBaire) (hgY : g.ρY = Representation.idBaire) :
    StrongWeihrauchEquiv (totalize (f.prod g)) (totalize (f.prod g).toBaire) := by
  have hmem_dom : ∀ p : ℕ → ℕ,
      p ∈ (f.prod g).toBaire.dom ↔ fstStream p ∈ f.dom ∧ sndStream p ∈ g.dom := fun p ↦ by
    rw [toBaire_dom, Problem.mem_realizerDom_iff]
    refine ⟨fun ⟨⟨x₁, x₂⟩, hpx, hx⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · obtain ⟨k1, k2⟩ := Representation.mem_prod_iff.mp hpx
      rw [← fstStream_eq_evenSubseq, hfX, Representation.mem_idBaire_iff] at k1
      rw [← sndStream_eq_oddSubseq, hgX, Representation.mem_idBaire_iff] at k2
      subst k1; subst k2; exact mem_prod_dom_iff.mp hx
    · refine ⟨(fstStream p, sndStream p), Representation.mem_prod_iff.mpr ?_,
        mem_prod_dom_iff.mpr ⟨h1, h2⟩⟩
      rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, hfX, hgX]
      exact ⟨by simp, by simp⟩
  have hmem_mf : ∀ p r : ℕ → ℕ,
      r ∈ (f.prod g).toBaire.toMultifunction p ↔
        fstStream p ∈ f.dom ∧ sndStream p ∈ g.dom ∧
        fstStream r ∈ f.toMultifunction (fstStream p) ∧
        sndStream r ∈ g.toMultifunction (sndStream p) := fun p r ↦ by
    rw [Problem.mem_toBaire_toMultifunction_iff]
    refine ⟨fun ⟨⟨x₁, x₂⟩, hpx, hdom, ⟨y₁, y₂⟩, hry, hy⟩ ↦ ?_,
      fun ⟨hd1, hd2, hy1, hy2⟩ ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := Representation.mem_prod_iff.mp hpx
      rw [← fstStream_eq_evenSubseq, hfX, Representation.mem_idBaire_iff] at h1
      rw [← sndStream_eq_oddSubseq, hgX, Representation.mem_idBaire_iff] at h2
      obtain ⟨k1, k2⟩ := Representation.mem_prod_iff.mp hry
      rw [← fstStream_eq_evenSubseq, hfY, Representation.mem_idBaire_iff] at k1
      rw [← sndStream_eq_oddSubseq, hgY, Representation.mem_idBaire_iff] at k2
      subst h1; subst h2; subst k1; subst k2
      have hd' := mem_prod_dom_iff.mp hdom
      exact ⟨hd'.1, hd'.2, hy.1, hy.2⟩
    · refine ⟨(fstStream p, sndStream p), ?_, mem_prod_dom_iff.mpr ⟨hd1, hd2⟩,
        (fstStream r, sndStream r), ?_, hy1, hy2⟩
      · rw [Problem.prod_ρX, Representation.mem_prod_iff, ← fstStream_eq_evenSubseq,
          ← sndStream_eq_oddSubseq, hfX, hgX]; exact ⟨by simp, by simp⟩
      · rw [Problem.prod_ρY, Representation.mem_prod_iff, ← fstStream_eq_evenSubseq,
          ← sndStream_eq_oddSubseq, hfY, hgY]; exact ⟨by simp, by simp⟩
  refine ⟨strongWeihrauchReducible_iff_pointwise.mpr
      ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
        fun p x hxp _ ↦ ?_⟩,
    strongWeihrauchReducible_iff_pointwise.mpr
      ⟨PFun.id (ℕ → ℕ), PFun.id (ℕ → ℕ), IsType2Computable.id, IsType2Computable.id,
        fun p x hxp _ ↦ ?_⟩⟩
  · rw [totalize_ρX, Problem.prod_ρX, Representation.mem_prod_iff, ← fstStream_eq_evenSubseq,
      ← sndStream_eq_oddSubseq, hfX, hgX, Representation.mem_idBaire_iff,
      Representation.mem_idBaire_iff] at hxp
    rcases x with ⟨x₁, x₂⟩; obtain ⟨rfl, rfl⟩ := hxp
    refine ⟨p, Part.mem_some p, p, by simp,
      by rw [← Multifunction.mem_dom_iff, totalize_toMultifunction_dom]; trivial,
      fun r v hvr hv_rel ↦ ?_⟩
    have hv_eq : v = r := by simpa using hvr
    refine ⟨r, Part.mem_some r, (fstStream r, sndStream r), ?_,
      mem_totalize_toMultifunction_iff.mpr fun hdom ↦ ?_⟩
    · rw [totalize_ρY, Problem.prod_ρY, Representation.mem_prod_iff, ← fstStream_eq_evenSubseq,
        ← sndStream_eq_oddSubseq, hfY, hgY]; exact ⟨by simp, by simp⟩
    · have hdom' : p ∈ (f.prod g).toBaire.dom := (hmem_dom p).mpr (mem_prod_dom_iff.mp hdom)
      rw [hv_eq] at hv_rel
      have hr' := mem_totalize_toMultifunction_iff.mp hv_rel hdom'
      exact ⟨((hmem_mf p r).mp hr').2.2.1, ((hmem_mf p r).mp hr').2.2.2⟩
  · have hx_eq : x = p := by simpa using hxp
    rw [hx_eq]
    refine ⟨p, Part.mem_some p, (fstStream p, sndStream p), ?_,
      by rw [← Multifunction.mem_dom_iff, totalize_toMultifunction_dom]; trivial,
      fun r v hvr hv_rel ↦ ?_⟩
    · rw [totalize_ρX, Problem.prod_ρX, Representation.mem_prod_iff, ← fstStream_eq_evenSubseq,
        ← sndStream_eq_oddSubseq, hfX, hgX]; exact ⟨by simp, by simp⟩
    · rw [totalize_ρY, Problem.prod_ρY, Representation.mem_prod_iff, ← fstStream_eq_evenSubseq,
        ← sndStream_eq_oddSubseq, hfY, hgY, Representation.mem_idBaire_iff,
        Representation.mem_idBaire_iff] at hvr
      rcases v with ⟨v₁, v₂⟩; obtain ⟨rfl, rfl⟩ := hvr
      refine ⟨r, Part.mem_some r, r, by simp, mem_totalize_toMultifunction_iff.mpr fun hdom ↦ ?_⟩
      have hdom' := (hmem_dom p).mp hdom
      have hv' := mem_totalize_toMultifunction_iff.mp hv_rel (mem_prod_dom_iff.mpr hdom')
      exact (hmem_mf p r).mpr ⟨hdom'.1, hdom'.2, hv'.1, hv'.2⟩

private lemma weihrauchReducible_prod_idBaire_right {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire) :
    WeihrauchReducible (f.prod Problem.idBaire).toBaire f := by
  refine weihrauch_baire_of_total (Problem.toBaire_ρX _) (Problem.toBaire_ρY _) hfX hfY
    isType2Computable_fstStream
    (isType2Computable_some_pair isType2Computable_sndStream
      (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_fstStream))
    fun p hp ↦ ?_
  rw [toBaire_dom, Problem.mem_realizerDom_iff] at hp
  obtain ⟨⟨x₁, x₂⟩, hpx, hdom⟩ := hp
  obtain ⟨hx₁, _⟩ := mem_prod_dom_iff.mp hdom
  obtain ⟨h1, h2⟩ := Representation.mem_prod_iff.mp hpx
  rw [← fstStream_eq_evenSubseq, hfX, Representation.mem_idBaire_iff] at h1
  rw [← sndStream_eq_oddSubseq, Problem.idBaire_ρX, Representation.mem_idBaire_iff] at h2
  subst h1; subst h2
  refine ⟨hx₁, fun q hq ↦ ?_⟩
  rw [fstStream_pairStream, sndStream_pairStream, Problem.mem_toBaire_toMultifunction_iff]
  refine ⟨(fstStream p, sndStream p), Representation.mem_prod_iff.mpr ?_,
    mem_prod_dom_iff.mpr ⟨hx₁, by simp⟩,
    (q, sndStream p), Representation.mem_prod_iff.mpr ?_, hq, by simp⟩
  · rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, hfX, Problem.idBaire_ρX]
    exact ⟨by simp, by simp⟩
  · rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, hfY, Problem.idBaire_ρY]
    exact ⟨by simp, by simp⟩

/-- Upper bound $\mathsf{T}(f \times \mathsf{W}) \le_{\mathrm{W}} \mathsf{tJ}(f)$ for any Baire
problem $f$ equipped with `Representation.idBaire`. -/
lemma weihrauchReducible_totalize_prod_wPi02Pi01_totJump
    {f : Problem (ℕ → ℕ) (ℕ → ℕ)}
    (hfX : f.ρX = Representation.idBaire) (hfY : f.ρY = Representation.idBaire) :
    WeihrauchReducible (totalize (f.prod wPi02Pi01)) (totJump f) := by
  have h1 : WeihrauchReducible (f.prod wPi02Pi01).toBaire f :=
    ((strongWeihrauchEquiv_toBaire (f.prod wPi02Pi01)).2.weihrauchReducible.trans
      (weihrauchReducible_prod (WeihrauchReducible.refl f) weihrauchReducible_wPi02Pi01_idBaire)
        |>.trans (strongWeihrauchEquiv_toBaire (f.prod Problem.idBaire)).1.weihrauchReducible).trans
      (weihrauchReducible_prod_idBaire_right hfX hfY)
  exact (strongWeihrauchEquiv_totalize_prod_toBaire hfX hfY
    wPi02Pi01_ρX wPi02Pi01_ρY).1.weihrauchReducible.trans
    (weihrauchReducible_totalize_totJump_of_weihrauchReducible
      (Problem.toBaire_ρX _) (Problem.toBaire_ρY _) h1)

private def badWWord (w : List ℕ) : Bool :=
  (List.range w.length).any fun j ↦
    Option.casesOn w[2 * j]? false fun a ↦
      Option.casesOn w[2 * (j + 1)]? false fun b ↦
        !decide (a < b) || Option.casesOn w[2 * a + 1]? false fun c ↦ !decide (c = 0)

private lemma computable_badWWord : Computable badWWord := by
  have h2j : Computable fun x : List ℕ × ℕ ↦ 2 * x.2 :=
    computable_nat_mul.comp (Computable.const 2) Computable.snd
  have h2j' : Computable fun x : List ℕ × ℕ ↦ 2 * (x.2 + 1) :=
    computable_nat_mul.comp (Computable.const 2) (Computable.succ.comp Computable.snd)
  have innerC : Computable₂ fun (xa : (List ℕ × ℕ) × ℕ) (b : ℕ) ↦
      !decide (xa.2 < b) ||
        Option.casesOn xa.1.1[2 * xa.2 + 1]? false fun c ↦ !decide (c = 0) :=
    (computable_or.comp
      (computable_not.comp (computable_nat_lt.comp (Computable.snd.comp Computable.fst)
        Computable.snd))
      (Computable.option_casesOn
        (Computable.list_getElem?.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
            (Computable.snd.comp Computable.fst))))
        (Computable.const false)
        (computable_not.comp (computable_eq.comp Computable.snd
          (Computable.const 0))).to₂)).to₂
  exact computable_list_any (computable_list_range.comp Computable.list_length)
    (Computable.option_casesOn (Computable.list_getElem?.comp Computable.fst h2j)
      (Computable.const false)
      (Computable.option_casesOn
        (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst)
          (h2j'.comp Computable.fst))
        (Computable.const false) innerC).to₂).to₂

/-- Bounded stagewise error detector for `wPi02Pi01` on `pairStream t q`. -/
def errW (tq : ℕ → ℕ) (s : ℕ) : ℕ := (badWWord (prefixWord tq s)).toNat

/-- `errW` is a total Type-2 computable stream map. -/
lemma isType2Computable_errW :
    IsType2Computable (fun tq : ℕ → ℕ ↦ Part.some (errW tq)) :=
  isType2Computable_bounded (bound := id) Computable.id
    (computable_bool_toNat.comp (computable_badWWord.comp Computable.fst)).to₂
    fun _ _ ↦ rfl

/-- When `t ∈ wPi02Pi01.toMultifunction q`, `errW (pairStream t q)` vanishes everywhere. -/
lemma errW_eq_zero_of_mem_wPi02Pi01 {t q : ℕ → ℕ}
    (ht : t ∈ wPi02Pi01.toMultifunction q) (s : ℕ) :
    errW (pairStream t q) s = 0 := by
  obtain ⟨hmono, hq0⟩ := mem_wPi02Pi01_toMultifunction_iff.mp ht
  dsimp only [errW]
  suffices hfalse : badWWord (prefixWord (pairStream t q) s) = false by simp [hfalse]
  rw [Bool.eq_false_iff]; intro htrue
  simp only [badWWord, List.any_eq_true, List.mem_range, length_prefixWord] at htrue
  obtain ⟨j, _, hj⟩ := htrue
  cases ha : (prefixWord (pairStream t q) s)[2 * j]? with
  | none => simp [ha] at hj
  | some a =>
    cases hb : (prefixWord (pairStream t q) s)[2 * (j + 1)]? with
    | none => simp [ha, hb] at hj
    | some b =>
      obtain ⟨hla, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨hlb, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      have hja : (prefixWord (pairStream t q) s)[2 * j] = t j := by
        rw [getElem_prefixWord, pairStream_two_mul]
      have hjb : (prefixWord (pairStream t q) s)[2 * (j + 1)] = t (j + 1) := by
        rw [getElem_prefixWord, pairStream_two_mul]
      simp only [ha, hb, hja, hjb, hmono (Nat.lt_succ_self j), decide_true, Bool.not_true,
        Bool.false_or] at hj
      cases hc : (prefixWord (pairStream t q) s)[2 * t j + 1]? with
      | none => simp [hc] at hj
      | some c =>
        obtain ⟨hlc, rfl⟩ := List.getElem?_eq_some_iff.mp hc
        have hjc : (prefixWord (pairStream t q) s)[2 * t j + 1] = q (t j) := by
          rw [getElem_prefixWord, pairStream_two_mul_add_one]
        simp [hc, hjc, hq0 j] at hj

/-- When `t ∉ wPi02Pi01.toMultifunction q`, `errW (pairStream t q)` takes a nonzero value. -/
lemma exists_errW_ne_zero_of_notMem_wPi02Pi01 {t q : ℕ → ℕ}
    (hnot : t ∉ wPi02Pi01.toMultifunction q) :
    ∃ s : ℕ, errW (pairStream t q) s ≠ 0 := by
  rw [mem_wPi02Pi01_toMultifunction_iff, not_and_or] at hnot
  rcases hnot with hnm | hnq
  · have hex : ∃ j : ℕ, ¬ t j < t (j + 1) := by
      by_contra hall; push Not at hall; exact hnm (strictMono_nat_of_lt_succ hall)
    obtain ⟨j, hj⟩ := hex
    let s := 2 * (j + 1) + 1
    refine ⟨s, ?_⟩
    suffices htrue : badWWord (prefixWord (pairStream t q) s) = true by simp [errW, htrue]
    simp only [badWWord, List.any_eq_true, List.mem_range, length_prefixWord]
    refine ⟨j, by omega, ?_⟩
    have ha : (prefixWord (pairStream t q) s)[2 * j]? = some (t j) := by
      rw [getElem?_prefixWord _ (by omega : 2 * j < s), pairStream_two_mul]
    have hb : (prefixWord (pairStream t q) s)[2 * (j + 1)]? = some (t (j + 1)) := by
      rw [getElem?_prefixWord _ (by omega : 2 * (j + 1) < s), pairStream_two_mul]
    simp [ha, hb, hj]
  · push Not at hnq; obtain ⟨j, hj⟩ := hnq
    let s := max (2 * (j + 1) + 1) (2 * t j + 2)
    refine ⟨s, ?_⟩
    suffices htrue : badWWord (prefixWord (pairStream t q) s) = true by simp [errW, htrue]
    simp only [badWWord, List.any_eq_true, List.mem_range, length_prefixWord]
    refine ⟨j, by omega, ?_⟩
    have ha : (prefixWord (pairStream t q) s)[2 * j]? = some (t j) := by
      rw [getElem?_prefixWord _ (by omega : 2 * j < s), pairStream_two_mul]
    have hb : (prefixWord (pairStream t q) s)[2 * (j + 1)]? = some (t (j + 1)) := by
      rw [getElem?_prefixWord _ (by omega : 2 * (j + 1) < s), pairStream_two_mul]
    have hc : (prefixWord (pairStream t q) s)[2 * t j + 1]? = some (q (t j)) := by
      rw [getElem?_prefixWord _ (by omega : 2 * t j + 1 < s), pairStream_two_mul_add_one]
    simp [ha, hb, hc, hj]

private def abortOnErrCore (outI wt : List ℕ) (k : ℕ) : Option ℕ :=
  Option.casesOn outI[k]?
    (bif (List.range (wt.length / 2)).any (fun j ↦ !decide (wt.getD (2 * j + 1) 0 = 0))
      then some 0 else none)
    some

private def abortOnErrItem (sub : List ℕ) (k : ℕ) : Option ℕ :=
  bif decide (sub = []) then none
  else
    let wt := sub.tail
    abortOnErrCore (wordMachineType2 (sub.getD 0 0) (evenSubword wt (wt.length / 2))) wt k

private lemma abortOnErrItem_cons (i : ℕ) (wt : List ℕ) (k : ℕ) :
    abortOnErrItem (i :: wt) k =
      abortOnErrCore (wordMachineType2 i (evenSubword wt (wt.length / 2))) wt k := by
  simp [abortOnErrItem]

private def abortOnErrStep (W : List ℕ) (k : ℕ) : Option ℕ :=
  ((List.range (W.length + 1)).filterMap fun m ↦ abortOnErrItem (W.take m) k).head?

private lemma computable_abortOnErrStep : Computable₂ abortOnErrStep := by
  have hcore : Computable fun x : (List ℕ × List ℕ) × ℕ ↦
      abortOnErrCore x.1.1 x.1.2 x.2 := by
    have hany : Computable fun wt : List ℕ ↦
        (List.range (wt.length / 2)).any fun j ↦ !decide (wt.getD (2 * j + 1) 0 = 0) :=
      computable_list_any
        (computable_list_range.comp (computable_nat_div.comp Computable.list_length
          (Computable.const 2)))
        (computable_not.comp (computable_eq.comp
          (computable_list_getD0.comp Computable.fst
            (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2) Computable.snd)))
          (Computable.const 0))).to₂
    exact Computable.option_casesOn
      (Computable.list_getElem?.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.cond (hany.comp (Computable.snd.comp Computable.fst))
        (Computable.const (some 0)) (Computable.const none))
      (Computable.option_some.comp Computable.snd).to₂
  have hitem : Computable₂ abortOnErrItem := by
    let wtOf : List ℕ × ℕ → List ℕ := fun sk ↦ sk.1.tail
    have hwt : Computable wtOf := computable_list_tail.comp Computable.fst
    have hev : Computable fun sk : List ℕ × ℕ ↦ evenSubword (wtOf sk) ((wtOf sk).length / 2) :=
      computable_evenSubword.comp hwt
        (computable_nat_div.comp (Computable.list_length.comp hwt) (Computable.const 2))
    have hwm : Computable fun sk : List ℕ × ℕ ↦
        wordMachineType2 (sk.1.getD 0 0) (evenSubword (wtOf sk) ((wtOf sk).length / 2)) :=
      computable_wordMachineType2.comp
        (computable_list_getD0.comp Computable.fst (Computable.const 0)) hev
    exact (Computable.cond (computable_eq.comp Computable.fst (Computable.const ([] : List ℕ)))
      (Computable.const none)
      (hcore.comp ((hwm.pair hwt).pair Computable.snd))).to₂
  exact (computable_list_head?.comp
    (computable_list_filterMap
      (computable_list_range.comp (Computable.succ.comp
        (Computable.list_length.comp Computable.fst)))
      (hitem.comp
        (computable_list_take.comp Computable.snd (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst)).to₂)).to₂

private lemma isPrefixConsistent_abortOnErrStep : IsPrefixConsistent abortOnErrStep :=
  isPrefixConsistent_iff.mpr fun u v huv k b hb ↦
    head?_filterMap_range_of_le (Nat.succ_le_succ huv.length_le)
      (fun m hm ↦ by
        rcases huv with ⟨r, rfl⟩
        rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp hm)]) hb

/-- Partial Type-2 computable evaluator on `prependTag i (pairStream pz errStream)` that simulates
`evalType2 i pz` and pads remaining coordinates with `0` once `errStream` becomes nonzero. -/
noncomputable def abortOnErr : (ℕ → ℕ) →. (ℕ → ℕ) :=
  evalWordMachine (wordMachineOfStep abortOnErrStep)

/-- `abortOnErr` is Type-2 computable. -/
lemma isType2Computable_abortOnErr : IsType2Computable abortOnErr :=
  IsType2Computable.of_step computable_abortOnErrStep isPrefixConsistent_abortOnErrStep
    fun _ _ ↦ isPrefixConsistent_abortOnErrStep.mem_evalWordMachine_wordMachineOfStep_iff

/-- `abortOnErr` converges whenever `evalType2 i pz` converges or `errStream` hits nonzero. -/
lemma abortOnErr_dom {i : ℕ} {pz errStream : ℕ → ℕ}
    (h : (evalType2 i pz).Dom ∨ ∃ s : ℕ, errStream s ≠ 0) :
    (abortOnErr (prependTag i (pairStream pz errStream))).Dom := by
  classical
  let S := prependTag i (pairStream pz errStream)
  have hS_cons : ∀ t : ℕ, prefixWord S (t + 1) =
      i :: prefixWord (pairStream pz errStream) t := fun t ↦ by
    simp [S, prefixWord_def, List.ofFn_succ]
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∃ b : ℕ, abortOnErrStep (prefixWord S N) k = some b := by
    intro k
    rcases h with hdom | ⟨s₀, hs₀⟩
    · obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨n₀, hn₀⟩ := mem_evalType2_iff_exists_getElem?.mp hans k
      let N := 2 * n₀ + 1
      have hmem : ans k ∈ (List.range ((prefixWord S N).length + 1)).filterMap
          fun m ↦ abortOnErrItem ((prefixWord S N).take m) k := by
        refine List.mem_filterMap.mpr ⟨2 * n₀ + 1, List.mem_range.mpr (by simp [N]), ?_⟩
        rw [take_prefixWord_of_le S (le_rfl : N ≤ N), hS_cons (2 * n₀), abortOnErrItem_cons]
        dsimp only [abortOnErrCore]
        simp [length_prefixWord, show 2 * n₀ / 2 = n₀ by omega,
          evenSubword_prefixWord _ le_rfl, fstStream_pairStream, hn₀]
      cases hhead : abortOnErrStep (prefixWord S N) k with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
      | some b => exact ⟨N, b, hhead⟩
    · let N := 2 * (s₀ + 1) + 1
      have hne : ((List.range ((prefixWord S N).length + 1)).filterMap
          fun m ↦ abortOnErrItem ((prefixWord S N).take m) k) ≠ [] := by
        have hm_in : 2 * (s₀ + 1) + 1 ∈ List.range ((prefixWord S N).length + 1) := by simp [N]
        cases hval : abortOnErrItem ((prefixWord S N).take N) k with
        | some v => exact List.ne_nil_of_mem (List.mem_filterMap.mpr ⟨N, hm_in, hval⟩)
        | none =>
          rw [take_prefixWord_of_le S le_rfl, hS_cons (2 * (s₀ + 1)), abortOnErrItem_cons] at hval
          dsimp only [abortOnErrCore] at hval
          rw [length_prefixWord, show 2 * (s₀ + 1) / 2 = s₀ + 1 by omega] at hval
          have hany : ((List.range (s₀ + 1)).any fun j ↦
              !decide ((prefixWord (pairStream pz errStream) (2 * (s₀ + 1))).getD
                (2 * j + 1) 0 = 0)) = true := by
            rw [List.any_eq_true]
            refine ⟨s₀, List.mem_range.mpr (Nat.lt_succ_self s₀), ?_⟩
            rw [getD_prefixWord _ (by omega : 2 * s₀ + 1 < 2 * (s₀ + 1)) 0,
              pairStream_two_mul_add_one]
            simp [hs₀]
          cases hwm : (wordMachineType2 i (evenSubword (prefixWord (pairStream pz errStream)
              (2 * (s₀ + 1))) (s₀ + 1)))[k]? with
          | none =>
            rw [hwm] at hval; dsimp only [Option.casesOn] at hval; rw [hany] at hval; simp at hval
          | some v => simp [hwm] at hval
      cases hhead : abortOnErrStep (prefixWord S N) k with
      | none => exact absurd (List.head?_eq_none_iff.mp hhead) hne
      | some b => exact ⟨N, b, hhead⟩
  choose Nf bf hNbf using hex
  exact Part.dom_iff_mem.mpr ⟨bf, by
    rw [abortOnErr, isPrefixConsistent_abortOnErrStep.mem_evalWordMachine_wordMachineOfStep_iff]
    exact fun k ↦ ⟨Nf k, hNbf k⟩⟩

/-- When `errStream` vanishes everywhere, `abortOnErr` agrees with `evalType2 i pz`. -/
lemma mem_abortOnErr_of_forall_zero {i : ℕ} {pz errStream ans : ℕ → ℕ}
    (herr : ∀ s : ℕ, errStream s = 0) (hans : ans ∈ evalType2 i pz) :
    ans ∈ abortOnErr (prependTag i (pairStream pz errStream)) := by
  let S := prependTag i (pairStream pz errStream)
  have hS_cons : ∀ t : ℕ, prefixWord S (t + 1) =
      i :: prefixWord (pairStream pz errStream) t := fun t ↦ by
    simp [S, prefixWord_def, List.ofFn_succ]
  rw [abortOnErr, isPrefixConsistent_abortOnErrStep.mem_evalWordMachine_wordMachineOfStep_iff]
  intro k
  obtain ⟨n₀, hn₀⟩ := mem_evalType2_iff_exists_getElem?.mp hans k
  let N := 2 * n₀ + 1
  have hmem : ans k ∈ (List.range ((prefixWord S N).length + 1)).filterMap
      fun m ↦ abortOnErrItem ((prefixWord S N).take m) k := by
    refine List.mem_filterMap.mpr ⟨2 * n₀ + 1, List.mem_range.mpr (by simp [N]), ?_⟩
    rw [take_prefixWord_of_le S (le_rfl : N ≤ N), hS_cons (2 * n₀), abortOnErrItem_cons]
    dsimp only [abortOnErrCore]
    simp [length_prefixWord, show 2 * n₀ / 2 = n₀ by omega,
      evenSubword_prefixWord _ le_rfl, fstStream_pairStream, hn₀]
  cases hhead : abortOnErrStep (prefixWord S N) k with
  | none => exact absurd (List.head?_eq_none_iff.mp hhead) (List.ne_nil_of_mem hmem)
  | some b =>
    obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_filterMap.mp (List.mem_of_head? hhead)
    rw [length_prefixWord] at hm_lt
    have hm_le : m ≤ N := Nat.lt_succ_iff.mp (List.mem_range.mp hm_lt)
    rw [take_prefixWord_of_le S hm_le] at hm_eq
    cases m with
    | zero => simp [prefixWord_zero, abortOnErrItem] at hm_eq
    | succ t =>
      rw [hS_cons t, abortOnErrItem_cons] at hm_eq
      dsimp only [abortOnErrCore] at hm_eq
      rw [length_prefixWord, evenSubword_prefixWord _ (by omega : 2 * (t / 2) ≤ t),
        fstStream_pairStream] at hm_eq
      have hany_f : ((List.range (t / 2)).any fun j ↦
          !decide ((prefixWord (pairStream pz errStream) t).getD (2 * j + 1) 0 = 0)) = false := by
        rw [Bool.eq_false_iff]; intro htr
        rw [List.any_eq_true] at htr
        obtain ⟨j, hj, hjb⟩ := htr
        have hjlt : 2 * j + 1 < t := by have := List.mem_range.mp hj; omega
        rw [getD_prefixWord _ hjlt 0, pairStream_two_mul_add_one, herr j] at hjb
        simp at hjb
      cases hwm : (wordMachineType2 i (prefixWord pz (t / 2)))[k]? with
      | none =>
        rw [hwm] at hm_eq; dsimp only [Option.casesOn] at hm_eq; rw [hany_f] at hm_eq
        simp at hm_eq
      | some v =>
        simp only [hwm] at hm_eq
        have hv_eq : b = v := Option.some.inj hm_eq.symm
        subst hv_eq
        have h1 := (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_left (t / 2) n₀)) hwm
        have h2 := (isPrefixMonotone_wordMachineType2 i).getElem?_eq_some
          (prefixWord_isPrefix_iff.mpr (le_max_right (t / 2) n₀)) hn₀
        exact ⟨N, Option.some.inj (h1.symm.trans h2) ▸ hhead⟩

/-- Interleaves the first `d` entries of two finite words `wp, wq`. -/
def interleaveWords (wp wq : List ℕ) (d : ℕ) : List ℕ :=
  (List.range (2 * d)).map fun j ↦
    if j % 2 = 0 then wp.getD (j / 2) 0 else wq.getD (j / 2) 0

/-- `interleaveWords` is computable. -/
lemma computable_interleaveWords :
    Computable fun x : (List ℕ × List ℕ) × ℕ ↦ interleaveWords x.1.1 x.1.2 x.2 :=
  Computable.list_map
    (computable_list_range.comp (computable_nat_mul.comp (Computable.const 2) Computable.snd))
    (computable_ite_prop
      (computable_eq.comp (computable_nat_mod.comp Computable.snd (Computable.const 2))
        (Computable.const 0))
      (computable_list_getD0.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (computable_nat_div.comp Computable.snd (Computable.const 2)))
      (computable_list_getD0.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        (computable_nat_div.comp Computable.snd (Computable.const 2)))).to₂

/-- `interleaveWords` on prefixes of `p` and `q` produces `prefixWord (pairStream p q) (2 * d)`. -/
lemma interleaveWords_prefixWord (p q : ℕ → ℕ) {d M N : ℕ} (hdM : d ≤ M) (hdN : d ≤ N) :
    interleaveWords (prefixWord p M) (prefixWord q N) d = prefixWord (pairStream p q) (2 * d) := by
  refine List.ext_getElem (by simp [interleaveWords]) fun j hj₁ _ ↦ ?_
  simp only [interleaveWords, List.length_map, List.length_range] at hj₁
  simp only [interleaveWords, List.getElem_map, List.getElem_range, getElem_prefixWord]
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0), show 2 * k / 2 = k by omega,
      getD_prefixWord p (by omega : k < M) 0, pairStream_two_mul]
  · obtain ⟨k, rfl⟩ : ∃ k, j = 2 * k + 1 := ⟨j / 2, by omega⟩
    have hne : (2 * k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne), show (2 * k + 1) / 2 = k by omega,
      getD_prefixWord q (by omega : k < N) 0, pairStream_two_mul_add_one]

/-- Pointwise congruence for `interleaveWords` on the first `d` coordinates. -/
lemma interleaveWords_eq_of_eq {wp₁ wp₂ wq₁ wq₂ : List ℕ} {d : ℕ}
    (hp : ∀ j < d, wp₁.getD j 0 = wp₂.getD j 0) (hq : ∀ j < d, wq₁.getD j 0 = wq₂.getD j 0) :
    interleaveWords wp₁ wq₁ d = interleaveWords wp₂ wq₂ d := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hlt : j / 2 < d := by have := List.mem_range.mp hj; omega
  split_ifs <;> [exact hp _ hlt; exact hq _ hlt]

end SharedAbortInfrastructure

section TheoremTotJumpChoiceNat

private def choiceNatConst : Problem (ℕ → ℕ) (ℕ → ℕ) :=
  ofBaireMulti ⟨fun p ↦ {q : ℕ → ℕ | (∀ k : ℕ, q k = q 0) ∧ q 0 + 1 ∉ Set.range p}⟩

private lemma toBaire_choiceNatConst : choiceNatConst.toBaire = choiceNatConst :=
  toBaire_ofBaireMulti _

private lemma mem_choiceNatConst_iff {p q : ℕ → ℕ} :
    q ∈ choiceNatConst.toMultifunction p ↔ (∀ k : ℕ, q k = q 0) ∧ q 0 + 1 ∉ Set.range p := by
  simp [choiceNatConst]

private lemma strongWeihrauchEquiv_choiceNat_choiceNatConst :
    StrongWeihrauchEquiv choiceNat choiceNatConst := by
  refine ⟨strong_baire_of_total choiceNat_ρX choiceNat_ρY
      (ofBaireMulti_ρX _) (ofBaireMulti_ρY _)
      IsType2Computable.id IsType2Computable.id
      fun p hp ↦ ?_,
    strong_baire_of_total (ofBaireMulti_ρX _) (ofBaireMulti_ρY _)
      choiceNat_ρX choiceNat_ρY
      IsType2Computable.id (isType2Computable_constCoord Computable.id 0)
      fun p hp ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_choiceNat_dom_iff.mp hp
    exact ⟨⟨fun _ ↦ n, mem_choiceNatConst_iff.mpr ⟨fun _ ↦ rfl, hn⟩⟩,
      fun q hq ↦ mem_choiceNat_toMultifunction_iff.mpr (mem_choiceNatConst_iff.mp hq).2⟩
  · obtain ⟨q₀, hq₀⟩ := hp
    exact ⟨mem_choiceNat_dom_iff.mpr ⟨q₀ 0, (mem_choiceNatConst_iff.mp hq₀).2⟩,
      fun q hq ↦ mem_choiceNatConst_iff.mpr ⟨fun _ ↦ rfl, mem_choiceNat_toMultifunction_iff.mp hq⟩⟩

private def interleaveConst (wp : List ℕ) (n : ℕ) : List ℕ :=
  interleaveWords wp ((List.range wp.length).map fun _ ↦ n) wp.length

private lemma computable_interleaveConst : Computable₂ interleaveConst := by
  have hrep : Computable fun wn : List ℕ × ℕ ↦
      (List.range wn.1.length).map fun _ ↦ wn.2 :=
    Computable.list_map
      (computable_list_range.comp (Computable.list_length.comp Computable.fst))
      (Computable.snd.comp Computable.fst).to₂
  exact (computable_interleaveWords.comp
    ((Computable.fst.pair hrep).pair (Computable.list_length.comp Computable.fst))).to₂

private def natStageCore (outE outI : List ℕ) (n coord : ℕ) : Bool :=
  (outE.any fun v ↦ decide (v = n + 1)) || decide (coord < outI.length)

private def natStagePred (wx : List ℕ) (a : ℕ) : Bool :=
  let e := wx.getD 0 0
  let i := wx.getD 1 0
  let wp := wx.tail.tail
  let n := a.unpair.1
  let coord := a.unpair.2
  decide (2 ≤ wx.length) && natStageCore (wordMachineType2 e wp)
    (wordMachineType2 i (interleaveConst wp n)) n coord

private lemma computable_natStagePred : Computable₂ natStagePred := by
  have hcore : Computable fun x : ((List ℕ × List ℕ) × ℕ) × ℕ ↦
      natStageCore x.1.1.1 x.1.1.2 x.1.2 x.2 :=
    computable_or.comp
      (computable_list_any (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (computable_eq.comp Computable.snd
          (Computable.succ.comp (Computable.snd.comp
            (Computable.fst.comp Computable.fst)))).to₂)
      (computable_nat_lt.comp Computable.snd
        (Computable.list_length.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))))
  let wpOf : List ℕ × ℕ → List ℕ := fun xa ↦ xa.1.tail.tail
  have hwp : Computable wpOf := computable_list_tail.comp (computable_list_tail.comp Computable.fst)
  have hn : Computable fun xa : List ℕ × ℕ ↦ xa.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hcoord : Computable fun xa : List ℕ × ℕ ↦ xa.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have houtE : Computable fun xa : List ℕ × ℕ ↦ wordMachineType2 (xa.1.getD 0 0) (wpOf xa) :=
    computable_wordMachineType2.comp
      (computable_list_getD0.comp Computable.fst (Computable.const 0)) hwp
  have houtI : Computable fun xa : List ℕ × ℕ ↦
      wordMachineType2 (xa.1.getD 1 0) (interleaveConst (wpOf xa) xa.2.unpair.1) :=
    computable_wordMachineType2.comp
      (computable_list_getD0.comp Computable.fst (Computable.const 1))
      (computable_interleaveConst.comp hwp hn)
  exact (computable_and.comp
    (computable_nat_le.comp (Computable.const 2) (Computable.list_length.comp Computable.fst))
    (hcore.comp (((houtE.pair houtI).pair hn).pair hcoord))).to₂

/-- **Theorem 4.15** (`jump.tex:1716-1749`):
$\mathsf{tJ}(\mathsf{C}_{\mathbb{N}}) \equiv_{\mathrm{W}}
\mathsf{T}(\mathsf{C}_{\mathbb{N}} \times \mathsf{W})$. -/
theorem weihrauchEquiv_totJump_choiceNat_totalize_prod_wPi02Pi01 :
    WeihrauchEquiv (totJump choiceNat) (totalize (choiceNat.prod wPi02Pi01)) := by
  classical
  refine ⟨?_, weihrauchReducible_totalize_prod_wPi02Pi01_totJump choiceNat_ρX choiceNat_ρY⟩
  suffices hred : WeihrauchReducible (totJump choiceNatConst)
      (totalize (choiceNat.prod wPi02Pi01).toBaire) from
    ((weihrauchReducible_totJump_of_weihrauchReducible
      strongWeihrauchEquiv_choiceNat_choiceNatConst.1.weihrauchReducible).trans hred).trans
      (strongWeihrauchEquiv_totalize_prod_toBaire choiceNat_ρX choiceNat_ρY
        wPi02Pi01_ρX wPi02Pi01_ρY).2.weihrauchReducible
  obtain ⟨Z, hcZ, _, hZ_iff⟩ := exists_isType2Computable_frequently_zero_iff computable_natStagePred
  let S₁ (x : ℕ → ℕ) : ℕ → ℕ := stutterZeroStream (x 0) (tailStream (tailStream x))
  have hcS₁ : IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (S₁ x)) := by
    have hp := isType2Computable_some_comp isType2Computable_stutterZeroStream_uncurry
      (isType2Computable_prependTag_coord 0 isType2Computable_tail2)
    have heq : (fun x : ℕ → ℕ ↦ Part.some (stutterZeroStream
          (prependTag (x 0) (tailStream (tailStream x)) 0)
          (tailStream (prependTag (x 0) (tailStream (tailStream x)))))) =
        fun x ↦ Part.some (S₁ x) := funext fun x ↦ by simp [S₁]
    exact heq ▸ hp
  let Φ (x : ℕ → ℕ) : ℕ → ℕ := pairStream (S₁ x) (Z x)
  have hcΦ : IsType2Computable (fun x : ℕ → ℕ ↦ Part.some (Φ x)) :=
    isType2Computable_some_pair hcS₁ hcZ
  let errE (xout : ℕ → ℕ) (s : ℕ) : ℕ :=
    let x := fstStream xout
    let n := fstStream (sndStream xout) 0
    if (wordMachineType2 (x 0) (prefixWord (tailStream (tailStream x)) s)).any
        (fun v ↦ decide (v = n + 1)) then 1 else 0
  have hcErrE : IsType2Computable (fun xout : ℕ → ℕ ↦ Part.some (errE xout)) := by
    have hcore : Computable fun p : List ℕ × ℕ ↦
        if p.1.any (fun v ↦ decide (v = p.2 + 1)) then (1 : ℕ) else 0 :=
      computable_ite_bool
        (computable_list_any Computable.fst
          (computable_eq.comp Computable.snd
            (Computable.succ.comp (Computable.snd.comp Computable.fst))).to₂)
        (Computable.const 1) (Computable.const 0)
    have hstep : Computable₂ fun (w : List ℕ) (s : ℕ) ↦
        let e := w.getD 0 0
        let n := w.getD 1 0
        let wp := ((evenSubword w (s + 2)).tail).tail
        if (wordMachineType2 e wp).any (fun v ↦ decide (v = n + 1)) then 1 else 0 := by
      have he : Computable fun ws : List ℕ × ℕ ↦ ws.1.getD 0 0 :=
        computable_list_getD0.comp Computable.fst (Computable.const 0)
      have hn : Computable fun ws : List ℕ × ℕ ↦ ws.1.getD 1 0 :=
        computable_list_getD0.comp Computable.fst (Computable.const 1)
      have hwp : Computable fun ws : List ℕ × ℕ ↦
          ((evenSubword ws.1 (ws.2 + 2)).tail).tail :=
        computable_list_tail.comp (computable_list_tail.comp
          (computable_evenSubword.comp Computable.fst
            (Computable.succ.comp (Computable.succ.comp Computable.snd))))
      exact (hcore.comp ((computable_wordMachineType2.comp he hwp).pair hn)).to₂
    refine isType2Computable_bounded (bound := fun s ↦ 2 * s + 4)
      (computable_nat_add.comp (computable_nat_mul.comp (Computable.const 2) Computable.id)
        (Computable.const 4)) hstep fun xout s ↦ ?_
    have hev : evenSubword (prefixWord xout (2 * s + 4)) (s + 2) =
        prefixWord (fstStream xout) (s + 2) :=
      evenSubword_prefixWord xout (by omega : 2 * (s + 2) ≤ 2 * s + 4)
    have htt : ((prefixWord (fstStream xout) (s + 2)).tail).tail =
        prefixWord (tailStream (tailStream (fstStream xout))) s := by
      simp [prefixWord_def, List.ofFn_succ]
    have hg0 : (prefixWord xout (2 * s + 4)).getD 0 0 = fstStream xout 0 := by
      rw [getD_prefixWord _ (by omega : 0 < 2 * s + 4) 0, fstStream_apply]
    have hg1 : (prefixWord xout (2 * s + 4)).getD 1 0 = fstStream (sndStream xout) 0 := by
      rw [getD_prefixWord _ (by omega : 1 < 2 * s + 4) 0,
        show (1 : ℕ) = 2 * 0 + 1 by omega, fstStream_apply, sndStream_apply]
    dsimp only [errE]; simp only [hev, htt, hg0, hg1]
  let errTot (xout : ℕ → ℕ) (s : ℕ) : ℕ :=
    errW (pairStream (sndStream (sndStream xout)) (Z (fstStream xout))) s + errE xout s
  have hcErrTot : IsType2Computable (fun xout : ℕ → ℕ ↦ Part.some (errTot xout)) := by
    have h1 := isType2Computable_some_comp isType2Computable_errW
      (isType2Computable_some_pair
        (isType2Computable_some_comp isType2Computable_sndStream isType2Computable_sndStream)
        (isType2Computable_some_comp hcZ isType2Computable_fstStream))
    have hpair := isType2Computable_some_pair h1 hcErrE
    have hsum : IsType2Computable
        (fun ab : ℕ → ℕ ↦ Part.some (fun s ↦ fstStream ab s + sndStream ab s)) :=
      isType2Computable_bounded (bound := fun s ↦ 2 * s + 2)
        (Computable.succ.comp (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
          Computable.id)))
        (computable_nat_add.comp
          (computable_list_getD0.comp Computable.fst
            (computable_nat_mul.comp (Computable.const 2) Computable.snd))
          (computable_list_getD0.comp Computable.fst
            (Computable.succ.comp (computable_nat_mul.comp (Computable.const 2)
              Computable.snd)))).to₂
        fun ab s ↦ by
          rw [getD_prefixWord _ (by omega) 0, getD_prefixWord _ (by omega) 0,
            fstStream_apply, sndStream_apply]
    have heq : (fun xout : ℕ → ℕ ↦ Part.some (fun s ↦
          fstStream (pairStream (errW (pairStream (sndStream (sndStream xout))
            (Z (fstStream xout)))) (errE xout)) s +
          sndStream (pairStream (errW (pairStream (sndStream (sndStream xout))
            (Z (fstStream xout)))) (errE xout)) s)) =
        fun xout ↦ Part.some (errTot xout) := by
      funext xout; congr 1; funext s; dsimp only [errTot]
      rw [fstStream_pairStream, sndStream_pairStream]
    exact heq ▸ isType2Computable_some_comp hsum hpair
  let pzOf (xout : ℕ → ℕ) : ℕ → ℕ :=
    pairStream (tailStream (tailStream (fstStream xout)))
      (fun _ ↦ fstStream (sndStream xout) 0)
  have hcPz : IsType2Computable (fun xout : ℕ → ℕ ↦ Part.some (pzOf xout)) :=
    isType2Computable_some_pair
      (isType2Computable_some_comp (g := fun p ↦ tailStream (tailStream p))
        isType2Computable_tail2 isType2Computable_fstStream)
      (isType2Computable_some_comp (isType2Computable_constCoord Computable.id 0)
        (isType2Computable_some_comp isType2Computable_fstStream isType2Computable_sndStream))
  let bundle (xout : ℕ → ℕ) : ℕ → ℕ :=
    prependTag (xout 2) (pairStream (pzOf xout) (errTot xout))
  have hcBundle : IsType2Computable (fun xout : ℕ → ℕ ↦ Part.some (bundle xout)) :=
    isType2Computable_prependTag_coord 2 (isType2Computable_some_pair hcPz hcErrTot)
  let Ψ : (ℕ → ℕ) →. (ℕ → ℕ) := fun xout ↦ abortOnErr (bundle xout)
  have hcΨ : IsType2Computable Ψ := isType2Computable_comp_some _ isType2Computable_abortOnErr
    hcBundle
  refine (weihrauchReducible_baire_iff (totJump_ρX _) (totJump_ρY _)
    (by simp) (by simp)).mpr ⟨fun x ↦ Part.some (Φ x), Ψ, hcΦ, hcΨ,
      fun x _ ↦ ⟨Φ x, Part.mem_some _, by simp, fun out hout ↦ ?_⟩⟩
  let e := x 0; let i := x 1; let p := tailStream (tailStream x)
  have hx_eq : prependTag e (prependTag i p) = x := by ext (_ | _ | k) <;> simp [e, i, p]
  let z := fstStream out; let t := sndStream out; let n := z 0
  have hbun : bundle (pairStream x out) =
      prependTag i (pairStream (pairStream p (fun _ ↦ n)) (errTot (pairStream x out))) := by
    have hx2 : pairStream x out 2 = i := by
      change pairStream x out (2 * 1) = x 1; rw [pairStream_two_mul]
    dsimp only [bundle, pzOf]; rw [hx2, fstStream_pairStream, sndStream_pairStream]
  have hmap_const : ∀ (m L : ℕ),
      ((List.range L).map fun _ ↦ m) = prefixWord (fun _ ↦ m) L := fun m L ↦
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hZ_char : (∃ᶠ s in Filter.atTop, Z x s = 0) ↔
      ∀ (m coord : ℕ), ∃ L : ℕ, m + 1 ∈ wordMachineType2 e (prefixWord p L) ∨
        coord < (wordMachineType2 i (prefixWord (pairStream p (fun _ ↦ m)) (2 * L))).length := by
    rw [hZ_iff x]
    refine ⟨fun hall m coord ↦ ?_, fun hall a ↦ ?_⟩
    · obtain ⟨M, hM⟩ := hall (Nat.pair m coord)
      rcases M with _ | _ | L
      · simp [natStagePred] at hM
      · simp [natStagePred] at hM
      · have h2 : prefixWord x (L + 2) = e :: i :: prefixWord p L := by
          rw [← hx_eq]; simp [prefixWord_def, List.ofFn_succ]
        dsimp only [natStagePred, natStageCore, interleaveConst] at hM
        rw [h2] at hM
        simp only [List.length_cons, length_prefixWord, show 2 ≤ L + 1 + 1 by omega, decide_true,
          Bool.true_and, List.getD_cons_zero, List.getD_cons_succ, List.tail_cons,
          Nat.unpair_pair, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hM
        have hint : interleaveWords (prefixWord p L) ((List.range L).map fun _ ↦ m) L =
            prefixWord (pairStream p (fun _ ↦ m)) (2 * L) := by
          rw [hmap_const m L]
          exact interleaveWords_prefixWord p (fun _ ↦ m) le_rfl le_rfl
        rw [hint] at hM
        rcases hM with ⟨v, hv, rfl⟩ | hc
        · exact ⟨L, .inl hv⟩
        · exact ⟨L, .inr hc⟩
    · obtain ⟨L, hL⟩ := hall a.unpair.1 a.unpair.2
      refine ⟨L + 2, ?_⟩
      have h2 : prefixWord x (L + 2) = e :: i :: prefixWord p L := by
        rw [← hx_eq]; simp [prefixWord_def, List.ofFn_succ]
      dsimp only [natStagePred, natStageCore, interleaveConst]
      rw [h2]
      simp only [List.length_cons, length_prefixWord, show 2 ≤ L + 1 + 1 by omega, decide_true,
        Bool.true_and, List.getD_cons_zero, List.getD_cons_succ, List.tail_cons,
        Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      have hint : interleaveWords (prefixWord p L) ((List.range L).map fun _ ↦ a.unpair.1) L =
          prefixWord (pairStream p (fun _ ↦ a.unpair.1)) (2 * L) := by
        rw [hmap_const a.unpair.1 L]
        exact interleaveWords_prefixWord p (fun _ ↦ a.unpair.1) le_rfl le_rfl
      rw [hint]
      rcases hL with hv | hc
      · exact .inl ⟨a.unpair.1 + 1, hv, rfl⟩
      · exact .inr hc
  by_cases hval : totJumpValid choiceNatConst e i p
  · obtain ⟨⟨r, hr, hr_dom⟩, hdom_i⟩ := totJumpValid_iff.mp hval
    rw [toBaire_choiceNatConst] at hr_dom hdom_i
    have hr_cn : ∃ m : ℕ, m + 1 ∉ Set.range r := by
      obtain ⟨q₀, hq₀⟩ := hr_dom; exact ⟨q₀ 0, (mem_choiceNatConst_iff.mp hq₀).2⟩
    have hS₁_dom : S₁ x ∈ choiceNat.dom := by
      obtain ⟨m, hm⟩ := hr_cn
      exact mem_choiceNat_dom_iff.mpr ⟨m, fun hmem ↦
        hm ((mem_range_stutterZeroStream_succ_iff_of_mem_evalType2 hr m).mp hmem)⟩
    have hZ_dom : Z x ∈ wPi02Pi01.dom := by
      rw [mem_wPi02Pi01_dom_iff, hZ_char]
      intro m coord
      by_cases hm : m + 1 ∈ Set.range r
      · obtain ⟨L, hL⟩ := (mem_range_stutterZeroStream_succ_iff e p m).mp
          ((mem_range_stutterZeroStream_succ_iff_of_mem_evalType2 hr m).mpr hm)
        exact ⟨L, .inl hL⟩
      · have hq_in : (fun _ ↦ m) ∈ choiceNatConst.toMultifunction r :=
          mem_choiceNatConst_iff.mpr ⟨fun _ ↦ rfl, hm⟩
        obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp (hdom_i r hr (fun _ ↦ m) hq_in)
        obtain ⟨N, hN⟩ := mem_evalType2_iff_exists_getElem?.mp hans coord
        have hlt : coord < (wordMachineType2 i (prefixWord (pairStream p (fun _ ↦ m)) N)).length :=
          by obtain ⟨hl, _⟩ := List.getElem?_eq_some_iff.mp hN; exact hl
        have hle := (isPrefixMonotone_iff.mp (isPrefixMonotone_wordMachineType2 i)
          ((prefixWord_isPrefix_iff (p := pairStream p (fun _ ↦ m))).mpr
            (by omega : N ≤ 2 * N))).length_le
        exact ⟨N, .inr (lt_of_lt_of_le hlt hle)⟩
    have hΦ_dom : Φ x ∈ (choiceNat.prod wPi02Pi01).toBaire.dom := by
      rw [toBaire_dom, Problem.mem_realizerDom_iff]
      refine ⟨(S₁ x, Z x), Representation.mem_prod_iff.mpr ?_,
        mem_prod_dom_iff.mpr ⟨hS₁_dom, hZ_dom⟩⟩
      rw [← fstStream_eq_evenSubseq, ← sndStream_eq_oddSubseq, choiceNat_ρX, wPi02Pi01_ρX]
      exact ⟨by simp [Φ], by simp [Φ]⟩
    have hout_mem := mem_totalize_toMultifunction_iff.mp hout hΦ_dom
    rw [Problem.mem_toBaire_toMultifunction_iff] at hout_mem
    obtain ⟨⟨x₁, x₂⟩, hΦx, _, ⟨y₁, y₂⟩, houty, hy₁, hy₂⟩ := hout_mem
    obtain ⟨hx1, hx2⟩ := Representation.mem_prod_iff.mp hΦx
    rw [← fstStream_eq_evenSubseq, choiceNat_ρX, Representation.mem_idBaire_iff] at hx1
    rw [← sndStream_eq_oddSubseq, wPi02Pi01_ρX, Representation.mem_idBaire_iff] at hx2
    obtain ⟨hy1', hy2'⟩ := Representation.mem_prod_iff.mp houty
    rw [← fstStream_eq_evenSubseq, choiceNat_ρY, Representation.mem_idBaire_iff] at hy1'
    rw [← sndStream_eq_oddSubseq, wPi02Pi01_ρY, Representation.mem_idBaire_iff] at hy2'
    have hz_mem : z ∈ choiceNat.toMultifunction (S₁ x) := by
      have : y₁ = z := hy1'; have : x₁ = S₁ x := by simpa [Φ] using hx1
      subst_vars; exact hy₁
    have ht_mem : t ∈ wPi02Pi01.toMultifunction (Z x) := by
      have : y₂ = t := hy2'; have : x₂ = Z x := by simpa [Φ] using hx2
      subst_vars; exact hy₂
    have hn_not_S₁ : n + 1 ∉ Set.range (S₁ x) := mem_choiceNat_toMultifunction_iff.mp hz_mem
    have hn_not_r : n + 1 ∉ Set.range r := fun hm ↦
      hn_not_S₁ ((mem_range_stutterZeroStream_succ_iff_of_mem_evalType2 hr n).mpr hm)
    have hconst_mem : (fun _ ↦ n) ∈ choiceNatConst.toMultifunction r :=
      mem_choiceNatConst_iff.mpr ⟨fun _ ↦ rfl, hn_not_r⟩
    obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp (hdom_i r hr (fun _ ↦ n) hconst_mem)
    have herr0 : ∀ s : ℕ, errTot (pairStream x out) s = 0 := fun s ↦ by
      dsimp only [errTot, errE]
      rw [fstStream_pairStream, sndStream_pairStream, errW_eq_zero_of_mem_wPi02Pi01 ht_mem s,
        zero_add]
      have hnot_wm : n + 1 ∉ wordMachineType2 e (prefixWord p s) := fun hmem ↦
        hn_not_S₁ ((mem_range_stutterZeroStream_succ_iff e p n).mpr ⟨s, hmem⟩)
      have hany_f : ((wordMachineType2 e (prefixWord p s)).any
          fun v ↦ decide (v = n + 1)) = false := by
        rw [Bool.eq_false_iff]; intro htr
        obtain ⟨v, hv, hveq⟩ := List.any_eq_true.mp htr
        rw [decide_eq_true_eq] at hveq; subst hveq; exact hnot_wm hv
      change (if (wordMachineType2 e (prefixWord p s)).any (fun v ↦ decide (v = n + 1))
        then 1 else 0) = 0
      simp [hany_f]
    refine ⟨ans, ?_, mem_totJump_toMultifunction_iff.mpr fun _ ↦
      ⟨r, hr, fun _ ↦ n, toBaire_choiceNatConst.symm ▸ hconst_mem, hans⟩⟩
    dsimp only [Ψ]; rw [hbun]
    exact mem_abortOnErr_of_forall_zero herr0 hans
  · have hΨ_dom : (Ψ (pairStream x out)).Dom := by
      dsimp only [Ψ]; rw [hbun]
      apply abortOnErr_dom
      by_cases ht_mem : t ∈ wPi02Pi01.toMultifunction (Z x)
      · by_cases hex_e : ∃ s : ℕ, n + 1 ∈ wordMachineType2 e (prefixWord p s)
        · obtain ⟨s, hs⟩ := hex_e
          refine .inr ⟨s, ?_⟩
          dsimp only [errTot, errE]
          rw [fstStream_pairStream, sndStream_pairStream]
          have hany_t : ((wordMachineType2 e (prefixWord p s)).any
              fun v ↦ decide (v = n + 1)) = true :=
            List.any_eq_true.mpr ⟨n + 1, hs, decide_eq_true rfl⟩
          change errW (pairStream t (Z x)) s +
            (if (wordMachineType2 e (prefixWord p s)).any (fun v ↦ decide (v = n + 1))
              then 1 else 0) ≠ 0
          simp [hany_t]
        · push Not at hex_e
          have hfreq : ∃ᶠ s in Filter.atTop, Z x s = 0 := by
            have ⟨hmono, h0⟩ := mem_wPi02Pi01_toMultifunction_iff.mp ht_mem
            exact Filter.frequently_atTop.mpr fun N ↦
              ⟨t N, hmono.id_le N, h0 N⟩
          have hall := hZ_char.mp hfreq n
          refine .inl (evalType2_dom_iff.mpr fun coord ↦ ?_)
          rcases hall coord with ⟨L, h1 | h2⟩
          · exact (hex_e L h1).elim
          · exact ⟨2 * L, h2⟩
      · obtain ⟨s, hs⟩ := exists_errW_ne_zero_of_notMem_wPi02Pi01 ht_mem
        refine .inr ⟨s, ?_⟩
        dsimp only [errTot]; rw [fstStream_pairStream, sndStream_pairStream]
        exact Nat.ne_of_gt (Nat.add_pos_left (Nat.pos_of_ne_zero hs) _)
    obtain ⟨ans, hans⟩ := Part.dom_iff_mem.mp hΨ_dom
    exact ⟨ans, hans, mem_totJump_toMultifunction_iff.mpr fun hv ↦ (hval hv).elim⟩

end TheoremTotJumpChoiceNat

end Papers.arxiv_2402_13163

end
