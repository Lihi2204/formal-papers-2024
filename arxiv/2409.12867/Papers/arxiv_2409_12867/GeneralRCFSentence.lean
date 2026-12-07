module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.GeneralRCFSentenceDefs


import Papers.arxiv_2409_12867.BirationalWitness
import Papers.arxiv_2409_12867.DimensionDichotomy
import Papers.arxiv_2409_12867.GeneralRCFRealize
import Papers.arxiv_2409_12867.GeneralRCFSentenceComp
import Papers.arxiv_2409_12867.LocalTorusDensity
import Papers.arxiv_2409_12867.SharpnessAndExamples
import TauCeti.ModelTheory.Order
/-!
# Semantic Equivalence for General `RCF` Witnesses (`arXiv:2409.12867v1`, Proposition 3.3)

This module proves the unrestricted semantic equivalence theorems over `ℝ` for
`negWitnessSentence` (`exists_negWitnessSentence_iff`) and `posWitnessSentence`
(`exists_posWitnessSentence_iff`) without requiring pre-supplied dimension, irreducibility, or
component decomposition hypotheses.
-/

public section

namespace Papers.arxiv_2409_12867

open AlgebraicGeometry FirstOrder FirstOrder.Language FirstOrder.OrderedRing FirstOrder.Ring Set

section GeneralSentenceSemantics

private local instance instCompatibleRingRealGen : CompatibleRing ℝ := compatibleRingOfRing ℝ
private local instance instOrderStructureRealGen : Language.order.Structure ℝ :=
  Language.orderStructure ℝ


/-! ### Negative Witness Equivalence -/

private lemma realize_negWitnessSentence (n : ℕ) (P : List QIPoly) (exps : List (List ℕ)) :
    (ℝ ⊨ negWitnessSentence n P exps) ↔
      ∃ c : Fin exps.length → ℂ,
        (∀ x ∈ varietyOfQISystem n P ∩ unitTorus n,
          MvPolynomial.eval x (mvPolyOfCoeffs n exps c) = 0) ∧
        ∃ x ∈ varietyOfQISystem n P, MvPolynomial.eval x (mvPolyOfCoeffs n exps c) ≠ 0 := by
  rw [negWitnessSentence_def, realize_iterEx0_iff]
  simp only [BoundedFormula.realize_inf, realize_iterAll_iff, realize_iterEx_iff,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_varietyFormula,
    realize_unitTorusFormula, realize_cpxZero, realizeCpx_evalCpxPolyTerm]
  constructor
  · rintro ⟨xs, hvan, ys, hyV, hq⟩
    let c := tupleAt xs exps.length 0 (Nat.zero_add _).le
    refine ⟨c, fun x ⟨hxV, hxT⟩ ↦ ?_, ⟨tupleAt ys n 0 (Nat.zero_add _).le, ?_, ?_⟩⟩
    · have hc1 : tupleAt (finAppend xs (cpxToRealVec x)) exps.length 0 (by omega) = c :=
        tupleAt_finAppend_left xs (cpxToRealVec x) exps.length 0 (Nat.zero_add _).le
      have hx1 : tupleAt (finAppend xs (cpxToRealVec x)) n (2 * exps.length) (by omega) = x := by
        simpa using (tupleAt_finAppend_right xs (cpxToRealVec x) n 0 (Nat.zero_add _).le).trans
          (tupleAt_cpxToRealVec x)
      have h0 := hvan (cpxToRealVec x) ⟨by rwa [hx1], by rwa [hx1]⟩
      rwa [hc1, hx1] at h0
    · have hy1 : tupleAt (finAppend xs ys) n (2 * exps.length) le_rfl =
          tupleAt ys n 0 (Nat.zero_add _).le :=
        tupleAt_finAppend_right xs ys n 0 (Nat.zero_add _).le
      rwa [hy1] at hyV
    · have hc1 : tupleAt (finAppend xs ys) exps.length 0 (by omega) = c :=
        tupleAt_finAppend_left xs ys exps.length 0 (Nat.zero_add _).le
      have hy1 : tupleAt (finAppend xs ys) n (2 * exps.length) le_rfl =
          tupleAt ys n 0 (Nat.zero_add _).le :=
        tupleAt_finAppend_right xs ys n 0 (Nat.zero_add _).le
      rwa [hc1, hy1] at hq
  · rintro ⟨c, hvan, x, hxV, hq⟩
    refine ⟨cpxToRealVec c, fun ys ⟨hyV, hyT⟩ ↦ ?_, cpxToRealVec x, ?_, ?_⟩
    · have hc1 : tupleAt (finAppend (cpxToRealVec c) ys) exps.length 0 (by omega) = c := by
        rw [tupleAt_finAppend_left _ _ _ _ (Nat.zero_add _).le, tupleAt_cpxToRealVec]
      have hy1 : tupleAt (finAppend (cpxToRealVec c) ys) n (2 * exps.length) le_rfl =
          tupleAt ys n 0 (Nat.zero_add _).le :=
        tupleAt_finAppend_right _ _ _ _ (Nat.zero_add _).le
      rw [hc1, hy1]
      exact hvan _ ⟨by rwa [← hy1], by rwa [← hy1]⟩
    · have hx1 : tupleAt (finAppend (cpxToRealVec c) (cpxToRealVec x)) n (2 * exps.length)
          le_rfl = x := by
        simpa using (tupleAt_finAppend_right (cpxToRealVec c) (cpxToRealVec x) n 0
          (Nat.zero_add _).le).trans (tupleAt_cpxToRealVec x)
      rwa [hx1]
    · have hc1 : tupleAt (finAppend (cpxToRealVec c) (cpxToRealVec x)) exps.length 0
          (by omega) = c := by
        rw [tupleAt_finAppend_left _ _ _ _ (Nat.zero_add _).le, tupleAt_cpxToRealVec]
      have hx1 : tupleAt (finAppend (cpxToRealVec c) (cpxToRealVec x)) n (2 * exps.length)
          le_rfl = x := by
        simpa using (tupleAt_finAppend_right (cpxToRealVec c) (cpxToRealVec x) n 0
          (Nat.zero_add _).le).trans (tupleAt_cpxToRealVec x)
      rwa [hc1, hx1]

/-- **Semantic completeness & soundness of `negWitnessSentence`**: `V ∩ 𝕊₁^n` fails to be Zariski
dense in `V = varietyOfQISystem n P` iff there exists a degree bound `D : ℕ` such that
`ℝ ⊨ negWitnessSentence n P (expsBox n D)`. -/
theorem exists_negWitnessSentence_iff (n : ℕ) (P : List QIPoly) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ¬ ZariskiDenseIn (varietyOfQISystem n P ∩ unitTorus n) (varietyOfQISystem n P) ↔
      ∃ D : ℕ, ℝ ⊨ negWitnessSentence n P (expsBox n D) := by
  intro _ _
  constructor
  · intro hnot
    rw [zariskiDenseIn_iff] at hnot
    push Not at hnot
    obtain ⟨q, hvan, x, hxV, hqx⟩ := hnot Set.inter_subset_left
    have hdeg : ∀ i : Fin n, q.degreeOf i ≤ q.totalDegree := fun i ↦
      MvPolynomial.degreeOf_le_iff.2 fun s hs ↦ by
        by_cases hi : s i = 0
        · simp [hi]
        · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hi)).trans (MvPolynomial.le_totalDegree hs)
    obtain ⟨c, hc⟩ := exists_mvPolyOfCoeffs_expsBox q hdeg
    refine ⟨q.totalDegree, (realize_negWitnessSentence n P _).2 ⟨c, ?_, x, hxV, ?_⟩⟩
    · simpa [hc] using hvan
    · simpa [hc] using hqx
  · rintro ⟨D, hsat⟩ hzd
    obtain ⟨c, hvan, x, hxV, hqx⟩ := (realize_negWitnessSentence n P _).1 hsat
    exact hqx ((zariskiDenseIn_iff.1 hzd).2 (mvPolyOfCoeffs n (expsBox n D) c) hvan x hxV)


/-! ### Positive Witness Equivalence -/

private lemma realize_posWitnessBody_val {K : ℕ} (n : ℕ) (P : List QIPoly)
    (xs : Fin K → ℝ) :
    ∀ (l : List (List ℕ × ℕ × ℕ)) (off : ℕ) (φ : lOring.BoundedFormula Empty K),
      off + totalCompVars n l ≤ K →
      (∀ s ∈ l, validCompSpecBool n s = true) →
      ((l.foldl (fun (st : ℕ × lOring.BoundedFormula Empty K) s ↦
        if hst : st.1 + compVarCount n s ≤ K then
          (st.1 + compVarCount n s, st.2 ⊓ compValidFormula (k := K) n P st.1 s hst)
        else (st.1 + compVarCount n s, st.2)) (off, φ)).2.Realize Empty.elim xs ↔
        φ.Realize Empty.elim xs ∧
        ∀ (i : Fin l.length),
          let off_i := off + totalCompVars n (l.take i.1)
          ∃ hlt : off_i + compVarCount n l[i.1] ≤ K,
            (compValidFormula (k := K) n P off_i l[i.1] hlt).Realize Empty.elim xs)
  | [], _, _, _, _ => by simp
  | s :: rest, off, φ, hle, hval => by
    have hs_val : validCompSpecBool n s = true := hval s List.mem_cons_self
    have hrest_val : ∀ s' ∈ rest, validCompSpecBool n s' = true :=
      fun s' hs' ↦ hval s' (List.mem_cons_of_mem s hs')
    have hst : off + compVarCount n s ≤ K := by
      simp only [totalCompVars_def, List.map_cons, List.sum_cons] at hle; omega
    have hrest_le : (off + compVarCount n s) + totalCompVars n rest ≤ K := by
      simp only [totalCompVars_def, List.map_cons, List.sum_cons] at hle ⊢; omega
    simp only [List.foldl_cons, hst, ↓reduceDIte]
    rw [realize_posWitnessBody_val n P xs rest (off + compVarCount n s) _ hrest_le hrest_val,
      BoundedFormula.realize_inf]
    constructor
    · rintro ⟨⟨hφ, hs⟩, hrest⟩
      refine ⟨hφ, fun i ↦ Fin.cases ?_ (fun i' ↦ ?_) i⟩
      · exact ⟨by simpa [totalCompVars_def] using hst, by simpa [totalCompVars_def] using hs⟩
      · obtain ⟨hlt, hcomp⟩ := hrest i'
        exact ⟨by simpa [totalCompVars_def, List.take_succ_cons, Nat.add_assoc] using hlt,
          by simpa [totalCompVars_def, List.take_succ_cons, Nat.add_assoc] using hcomp⟩
    · rintro ⟨hφ, hall⟩
      refine ⟨⟨hφ, ?_⟩, fun i' ↦ ?_⟩
      · obtain ⟨_, hs⟩ := hall 0
        simpa [totalCompVars_def] using hs
      · obtain ⟨hlt, hcomp⟩ := hall i'.succ
        exact ⟨by simpa [totalCompVars_def, List.take_succ_cons, Nat.add_assoc] using hlt,
          by simpa [totalCompVars_def, List.take_succ_cons, Nat.add_assoc] using hcomp⟩

private lemma realize_posWitnessBody_cov {K : ℕ} (n : ℕ) (xs : Fin K → ℝ)
    (z : Fin n → ℂ) :
    ∀ (l : List (List ℕ × ℕ × ℕ)) (off : ℕ) (ψ : lOring.BoundedFormula Empty (K + 2 * n)),
      off + totalCompVars n l ≤ K →
      ((l.foldl (fun (st : ℕ × lOring.BoundedFormula Empty (K + 2 * n)) s ↦
        if hst : st.1 + compVarCount n s ≤ K + 2 * n then
          (st.1 + compVarCount n s,
            st.2 ⊔ memClosureCFormula (k := K + 2 * n) n st.1 K s hst le_rfl)
        else (st.1 + compVarCount n s, st.2)) (off, ψ)).2.Realize
          Empty.elim (finAppend xs (cpxToRealVec z)) ↔
        ψ.Realize Empty.elim (finAppend xs (cpxToRealVec z)) ∨
        ∃ (i : Fin l.length),
          let off_i := off + totalCompVars n (l.take i.1)
          ∃ hlt : off_i + compVarCount n l[i.1] ≤ K,
            z ∈ closure (rationalImage
              (compF n xs off_i l[i.1] hlt)
              (compH n xs off_i l[i.1] hlt)
              (compG n xs off_i l[i.1] hlt))) := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons s rest ih =>
    intro off ψ hle
    have hstK : off + compVarCount n s ≤ K := by
      simp only [totalCompVars_def, List.map_cons, List.sum_cons] at hle; omega
    have hst : off + compVarCount n s ≤ K + 2 * n := by omega
    have hrest_le : (off + compVarCount n s) + totalCompVars n rest ≤ K := by
      simp only [totalCompVars_def, List.map_cons, List.sum_cons] at hle ⊢; omega
    simp only [List.foldl_cons, hst, ↓reduceDIte]
    have hm := realize_memClosureCFormula (finAppend xs (cpxToRealVec z)) n off K s hst le_rfl
    dsimp only at hm
    rw [ih (off + compVarCount n s) _ hrest_le, BoundedFormula.realize_sup, hm]
    have hz_eq : tupleAt (finAppend xs (cpxToRealVec z)) n K le_rfl = z := by
      simpa using (tupleAt_finAppend_right xs (cpxToRealVec z) n 0 (Nat.zero_add _).le).trans
        (tupleAt_cpxToRealVec z)
    have hF_eq : mvPolyOfCoeffs (s.1.length + 1) (expsBoxTU s.1.length s.2.1 s.2.2)
        (tupleAt (finAppend xs (cpxToRealVec z)) _ off _) = compF n xs off s hstK :=
      (compF_def n (finAppend xs (cpxToRealVec z)) off s hst).symm.trans
        (compF_finAppend_left n xs (cpxToRealVec z) off s hstK)
    have hH_eq : mvPolyOfCoeffs s.1.length (expsBox s.1.length s.2.1)
        (tupleAt (finAppend xs (cpxToRealVec z)) _ _ _) = compH n xs off s hstK :=
      (compH_def n (finAppend xs (cpxToRealVec z)) off s hst).symm.trans
        (compH_finAppend_left n xs (cpxToRealVec z) off s hstK)
    have hG_eq :
        (fun j : Fin n ↦
          mvPolyOfCoeffs (s.1.length + 1) (expsBoxTU s.1.length s.2.1 s.2.2) fun t ↦
            tupleAt (finAppend xs (cpxToRealVec z))
              (n * (expsBoxTU s.1.length s.2.1 s.2.2).length)
              (off + 2 * (expsBoxTU s.1.length s.2.1 s.2.2).length +
                2 * (expsBox s.1.length s.2.1).length)
              (by
                have h := compVarCount_def n s ▸ hst
                dsimp only at h
                rw [Nat.mul_assoc] at h
                omega)
              ⟨j.1 * (expsBoxTU s.1.length s.2.1 s.2.2).length + t.1, by
                have := t.2; nlinarith [j.2]⟩) =
        compG n xs off s hstK :=
      (compG_def n (finAppend xs (cpxToRealVec z)) off s hst).symm.trans
        (compG_finAppend_left n xs (cpxToRealVec z) off s hstK)
    rw [hz_eq, hF_eq, hH_eq, hG_eq]
    have hclosure_eq : ∀ {off₁ off₂ : ℕ} {s₁ s₂ : List ℕ × ℕ × ℕ}
        (hs : s₁ = s₂) (hoff : off₁ = off₂)
        {h₁ : off₁ + compVarCount n s₁ ≤ K} {h₂ : off₂ + compVarCount n s₂ ≤ K},
        z ∈ closure (rationalImage (compF n xs off₁ s₁ h₁) (compH n xs off₁ s₁ h₁)
          (compG n xs off₁ s₁ h₁)) →
        z ∈ closure (rationalImage (compF n xs off₂ s₂ h₂) (compH n xs off₂ s₂ h₂)
          (compG n xs off₂ s₂ h₂)) := by
      rintro off₁ _ s₁ _ rfl rfl h₁ h₂ hz; exact hz
    constructor
    · rintro ((hψ | hz0) | ⟨i', hlt', hzi'⟩)
      · exact Or.inl hψ
      · refine Or.inr ⟨0, ?_, ?_⟩
        · simp only [Fin.val_zero, List.take_zero, totalCompVars_def, List.map_nil,
            List.sum_nil, List.getElem_cons_zero]
          omega
        · exact hclosure_eq (by simp)
            (by simp only [Fin.val_zero, List.take_zero, totalCompVars_def,
              List.map_nil, List.sum_nil]; omega) hz0
      · refine Or.inr ⟨i'.succ, ?_, ?_⟩
        · simp only [Fin.val_succ, List.take_succ_cons, totalCompVars_def,
            List.map_cons, List.sum_cons, List.getElem_cons_succ] at hlt' ⊢
          omega
        · exact hclosure_eq (by simp)
            (by simp only [Fin.val_succ, List.take_succ_cons, totalCompVars_def,
              List.map_cons, List.sum_cons]; omega) hzi'
    · rintro (hψ | ⟨i, hlt, hzi⟩)
      · exact Or.inl (Or.inl hψ)
      · refine Fin.cases (fun hlt0 hz0 ↦ Or.inl (Or.inr ?_)) (fun i' hlt' hzi' ↦ Or.inr ?_) i
            hlt hzi
        · exact hclosure_eq (by simp)
            (by simp only [Fin.val_zero, List.take_zero, totalCompVars_def,
              List.map_nil, List.sum_nil]; omega) hz0
        · refine ⟨i', ?_, ?_⟩
          · simp only [Fin.val_succ, List.take_succ_cons, totalCompVars_def,
              List.map_cons, List.sum_cons, List.getElem_cons_succ] at hlt' ⊢
            omega
          · exact hclosure_eq (by simp)
              (by simp only [Fin.val_succ, List.take_succ_cons, totalCompVars_def,
                List.map_cons, List.sum_cons]; omega) hzi'

private def concatRealVecs (n : ℕ) :
    (ws : List (Σ s : List ℕ × ℕ × ℕ, Fin (compVarCount n s) → ℝ)) →
      Fin (totalCompVars n (ws.map Sigma.fst)) → ℝ
  | [], i => Fin.elim0 (Fin.cast (by simp [totalCompVars_def]) i)
  | ⟨s, v⟩ :: rest, i =>
    if h : i.1 < compVarCount n s then v ⟨i.1, h⟩
    else concatRealVecs n rest ⟨i.1 - compVarCount n s, by
      have hi := i.2
      simp only [totalCompVars_def, List.map_cons, List.sum_cons] at hi ⊢
      omega⟩

private lemma concatRealVecs_slice (n : ℕ) :
    ∀ (ws : List (Σ s : List ℕ × ℕ × ℕ, Fin (compVarCount n s) → ℝ))
      {K off : ℕ} (xs : Fin K → ℝ) (hlen : off + totalCompVars n (ws.map Sigma.fst) ≤ K),
      (∀ (j : Fin (totalCompVars n (ws.map Sigma.fst))),
        xs ⟨off + j.1, by omega⟩ = concatRealVecs n ws j) →
      ∀ (i : Fin ws.length)
        (hlt : off + totalCompVars n ((ws.map Sigma.fst).take i.1) +
          compVarCount n ws[i.1].1 ≤ K),
        ∀ (a : Fin (compVarCount n ws[i.1].1)),
          xs ⟨off + totalCompVars n ((ws.map Sigma.fst).take i.1) + a.1, by omega⟩ = ws[i.1].2 a
  | [], _, _, _, _, _, i, _, _ => i.elim0
  | ⟨s, v⟩ :: rest, K, off, xs, hlen, heq, i, hlt, a => by
    refine Fin.cases (fun hlt0 a ↦ ?_) (fun i' hlt' a ↦ ?_) i hlt a
    · dsimp only [Fin.val_zero, List.getElem_cons_zero] at *
      have ha_s : a.1 < compVarCount n s := a.2
      have ha : a.1 < totalCompVars n ((⟨s, v⟩ :: rest).map Sigma.fst) := by
        simp only [totalCompVars_def, List.map_cons, List.sum_cons]; omega
      have h0 := heq ⟨a.1, ha⟩
      simp only [concatRealVecs, ha_s, ↓reduceDIte] at h0
      refine Eq.trans ?_ (h0.trans (congrArg v (Fin.ext rfl)))
      congr 1; ext; simp [totalCompVars_def]
    · have hs_le : compVarCount n s + totalCompVars n (rest.map Sigma.fst) =
          totalCompVars n ((⟨s, v⟩ :: rest).map Sigma.fst) := by
        simp [totalCompVars_def]
      have hrest_len : (off + compVarCount n s) + totalCompVars n (rest.map Sigma.fst) ≤ K := by
        omega
      have hrest_eq : ∀ j : Fin (totalCompVars n (rest.map Sigma.fst)),
          xs ⟨(off + compVarCount n s) + j.1, by omega⟩ = concatRealVecs n rest j := fun j ↦ by
        have hj := heq ⟨compVarCount n s + j.1, by omega⟩
        have hnot : ¬ (compVarCount n s + j.1 < compVarCount n s) := by omega
        simpa [concatRealVecs, hnot, Nat.add_assoc] using hj
      have ih := concatRealVecs_slice n rest xs hrest_len hrest_eq i'
        (by simpa [totalCompVars_def, List.take_succ_cons, Nat.add_assoc] using hlt') a
      simpa [totalCompVars_def, List.take_succ_cons, Nat.add_assoc] using ih

private lemma totalCompVars_take_add_le (n : ℕ) :
    ∀ (l : List (List ℕ × ℕ × ℕ)) (i : Fin l.length),
      totalCompVars n (l.take i.1) + compVarCount n l[i.1] ≤ totalCompVars n l
  | [], i => i.elim0
  | s :: rest, ⟨0, _⟩ => by
    simp only [totalCompVars_def, List.take_zero, List.map_nil, List.sum_nil, zero_add,
      List.getElem_cons_zero, List.map_cons, List.sum_cons]
    omega
  | s :: rest, ⟨k + 1, hk⟩ => by
    have ih := totalCompVars_take_add_le n rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    simp only [totalCompVars_def, List.take_succ_cons, List.map_cons, List.sum_cons,
      List.getElem_cons_succ] at ih ⊢
    omega

private lemma cpxToRealVec_tupleAt {m : ℕ} (ys : Fin (2 * m) → ℝ) :
    cpxToRealVec (tupleAt ys m 0 (Nat.zero_add _).le) = ys := by
  ext r
  by_cases hr : r.1 % 2 = 0
  · have he : 2 * (r.1 / 2) = r.1 := by omega
    simp [cpxToRealVec_def, tupleAt_def, hr, he]
  · have hr1 : r.1 % 2 = 1 := by omega
    have he : 2 * (r.1 / 2) + 1 = r.1 := by omega
    simp [cpxToRealVec_def, tupleAt_def, hr1, he]

private lemma tupleAt_eq_of_slice {k k' m off off' : ℕ} (xs : Fin k → ℝ) (ys : Fin k' → ℝ)
    (hx : off + 2 * m ≤ k) (hy : off' + 2 * m ≤ k')
    (hslice : ∀ j : Fin (2 * m), xs ⟨off + j.1, by omega⟩ = ys ⟨off' + j.1, by omega⟩) :
    tupleAt xs m off hx = tupleAt ys m off' hy := by
  rw [tupleAt_def, tupleAt_def]
  funext j
  refine Complex.ext ?_ ?_
  · exact hslice ⟨2 * j.1, by omega⟩
  · exact hslice ⟨2 * j.1 + 1, by omega⟩

private lemma compF_eq_of_slice {k k' : ℕ} (n : ℕ) (xs : Fin k → ℝ) (ys : Fin k' → ℝ)
    (off off' : ℕ) (s : List ℕ × ℕ × ℕ)
    (hx : off + compVarCount n s ≤ k) (hy : off' + compVarCount n s ≤ k')
    (hslice : ∀ a : Fin (compVarCount n s),
      xs ⟨off + a.1, by omega⟩ = ys ⟨off' + a.1, by omega⟩) :
    compF n xs off s hx = compF n ys off' s hy := by
  rw [compF_def, compF_def]
  rw [tupleAt_eq_of_slice xs ys _ _ fun j ↦
    hslice ⟨j.1, by have := j.2; have hc := compVarCount_def n s; dsimp only at hc; omega⟩]

private lemma compH_eq_of_slice {k k' : ℕ} (n : ℕ) (xs : Fin k → ℝ) (ys : Fin k' → ℝ)
    (off off' : ℕ) (s : List ℕ × ℕ × ℕ)
    (hx : off + compVarCount n s ≤ k) (hy : off' + compVarCount n s ≤ k')
    (hslice : ∀ a : Fin (compVarCount n s),
      xs ⟨off + a.1, by omega⟩ = ys ⟨off' + a.1, by omega⟩) :
    compH n xs off s hx = compH n ys off' s hy := by
  rw [compH_def, compH_def]
  congr 1
  rw [tupleAt_def, tupleAt_def]
  funext j
  refine Complex.ext ?_ ?_
  · simpa [Nat.add_assoc] using hslice ⟨2 * (expsBoxTU s.1.length s.2.1 s.2.2).length + 2 * j.1,
      by have := j.2; have hc := compVarCount_def n s; dsimp only at hc; omega⟩
  · simpa [Nat.add_assoc] using hslice
      ⟨2 * (expsBoxTU s.1.length s.2.1 s.2.2).length + 2 * j.1 + 1,
        by have := j.2; have hc := compVarCount_def n s; dsimp only at hc; omega⟩

private lemma compG_eq_of_slice {k k' : ℕ} (n : ℕ) (xs : Fin k → ℝ) (ys : Fin k' → ℝ)
    (off off' : ℕ) (s : List ℕ × ℕ × ℕ)
    (hx : off + compVarCount n s ≤ k) (hy : off' + compVarCount n s ≤ k')
    (hslice : ∀ a : Fin (compVarCount n s),
      xs ⟨off + a.1, by omega⟩ = ys ⟨off' + a.1, by omega⟩) :
    compG n xs off s hx = compG n ys off' s hy := by
  funext j
  rw [compG_def, compG_def]
  dsimp only
  congr 1
  rw [tupleAt_def, tupleAt_def]
  funext t
  refine Complex.ext ?_ ?_
  · simpa [Nat.add_assoc] using hslice
      ⟨2 * (expsBoxTU s.1.length s.2.1 s.2.2).length +
        2 * (expsBox s.1.length s.2.1).length +
        2 * (j.1 * (expsBoxTU s.1.length s.2.1 s.2.2).length + t.1),
        by have := j.2; have := t.2; have hc := compVarCount_def n s; dsimp only at hc; nlinarith⟩
  · simpa [Nat.add_assoc] using hslice
      ⟨2 * (expsBoxTU s.1.length s.2.1 s.2.2).length +
        2 * (expsBox s.1.length s.2.1).length +
        2 * (j.1 * (expsBoxTU s.1.length s.2.1 s.2.2).length + t.1) + 1,
        by have := j.2; have := t.2; have hc := compVarCount_def n s; dsimp only at hc; nlinarith⟩

private lemma realize_compValidFormula_of_slice {k k' : ℕ} (n : ℕ) (P : List QIPoly)
    (xs : Fin k → ℝ) (ys : Fin k' → ℝ) (off off' : ℕ) (s₁ s₂ : List ℕ × ℕ × ℕ)
    (hs : s₁ = s₂)
    (hx : off + compVarCount n s₁ ≤ k) (hy : off' + compVarCount n s₂ ≤ k')
    (hvalid : validCompSpecBool n s₂ = true)
    (hslice : ∀ a : Fin (compVarCount n s₁),
      xs ⟨off + a.1, by omega⟩ = ys ⟨off' + a.1, by rw [← hs] at hy; have := a.2; omega⟩) :
    let hvs := (validCompSpecBool_iff n s₂).1 hvalid
    let F := compF n ys off' s₂ hy
    let h := compH n ys off' s₂ hy
    let g := compG n ys off' s₂ hy
    let κ := compEmb s₂ hvs.1 hvs.2.1
    (h ≠ 0 ∧
      (∀ T : Fin s₂.1.length → ℂ, MvPolynomial.eval T h ≠ 0 →
        MvPolynomial.eval T ((finLastEquiv s₂.1.length ℂ F).coeff s₂.2.2) ≠ 0) ∧
      Irreducible F ∧
      (∀ i : Fin s₂.1.length, ∀ (T : Fin s₂.1.length → ℂ) (U : ℂ),
        MvPolynomial.eval (Fin.snoc T U) (g (κ i)) = MvPolynomial.eval T h * T i) ∧
      rationalImage F h g ⊆ varietyOfQISystem n P ∧
      localTorusDensitySumSqCond κ (closure (rationalImage F h g))) →
    (compValidFormula n P off s₁ hx).Realize Empty.elim xs := by
  cases hs
  intro hvs F h g κ hprop
  have hrc := realize_compValidFormula xs n P off s₁ hx hvalid
  dsimp only at hrc
  rw [hrc,
    compF_eq_of_slice n xs ys off off' s₁ hx hy hslice,
    compH_eq_of_slice n xs ys off off' s₁ hx hy hslice,
    compG_eq_of_slice n xs ys off off' s₁ hx hy hslice]
  exact hprop

private lemma mem_closure_rationalImage_of_slice {k k' : ℕ} (n : ℕ)
    (xs : Fin k → ℝ) (ys : Fin k' → ℝ) (off off' : ℕ) (s₁ s₂ : List ℕ × ℕ × ℕ)
    (hs : s₁ = s₂)
    (hx : off + compVarCount n s₁ ≤ k) (hy : off' + compVarCount n s₂ ≤ k')
    (hslice : ∀ a : Fin (compVarCount n s₁),
      xs ⟨off + a.1, by omega⟩ = ys ⟨off' + a.1, by rw [← hs] at hy; have := a.2; omega⟩)
    {z : Fin n → ℂ}
    (hz : z ∈ closure (rationalImage (compF n ys off' s₂ hy)
      (compH n ys off' s₂ hy) (compG n ys off' s₂ hy))) :
    z ∈ closure (rationalImage (compF n xs off s₁ hx)
      (compH n xs off s₁ hx) (compG n xs off s₁ hx)) := by
  cases hs
  rwa [compF_eq_of_slice n xs ys off off' s₁ hx hy hslice,
    compH_eq_of_slice n xs ys off off' s₁ hx hy hslice,
    compG_eq_of_slice n xs ys off off' s₁ hx hy hslice]

private lemma comp_witness_of_spec_data
    {n : ℕ} {V W : Set (Fin n → ℂ)}
    (d : ℕ) (coords : List ℕ) (hc_len : coords.length = d)
    (hc_nodup : coords.Nodup) (hc_bd : ∀ c ∈ coords, c < n)
    (κ : Fin d ↪ Fin n)
    (hκ_eq : ∀ (i : Fin coords.length),
      (⟨coords[i.1], hc_bd _ (List.getElem_mem i.2)⟩ : Fin n) = κ ⟨i.1, hc_len ▸ i.2⟩)
    (F : MvPolynomial (Fin (d + 1)) ℂ)
    (h : MvPolynomial (Fin d) ℂ)
    (g : Fin n → MvPolynomial (Fin (d + 1)) ℂ)
    (D m : ℕ) (hm1 : 1 ≤ m) (hmD : m ≤ D)
    (cF : Fin (expsBoxTU d D m).length → ℂ)
    (hcF : mvPolyOfCoeffs (d + 1) (expsBoxTU d D m) cF = F)
    (ch : Fin (expsBox d D).length → ℂ)
    (hch : mvPolyOfCoeffs d (expsBox d D) ch = h)
    (cg : Fin n → Fin (expsBoxTU d D m).length → ℂ)
    (hcg : ∀ j : Fin n, mvPolyOfCoeffs (d + 1) (expsBoxTU d D m) (cg j) = g j)
    (hF_irr : Irreducible F)
    (hh0 : h ≠ 0)
    (hlead : ∀ T : Fin d → ℂ, MvPolynomial.eval T h ≠ 0 →
      MvPolynomial.eval T ((finLastEquiv d ℂ F).coeff m) ≠ 0)
    (hgκ : ∀ (i : Fin d) (T : Fin d → ℂ) (U : ℂ),
      MvPolynomial.eval (Fin.snoc T U) (g (κ i)) = MvPolynomial.eval T h * T i)
    (hCsubV : rationalImage F h g ⊆ V)
    (hCl_eq_W : closure (rationalImage F h g) = W)
    (hloc : localTorusDensitySumSqCond κ (closure (rationalImage F h g))) :
    ∃ s : List ℕ × ℕ × ℕ, ∃ hvs : validCompSpecBool n s = true,
      ∃ v : Fin (compVarCount n s) → ℝ,
        let hs := (validCompSpecBool_iff n s).1 hvs
        let F' := compF n v 0 s (Nat.zero_add _).le
        let h' := compH n v 0 s (Nat.zero_add _).le
        let g' := compG n v 0 s (Nat.zero_add _).le
        let κ' := compEmb s hs.1 hs.2.1
        (h' ≠ 0 ∧
          (∀ T : Fin s.1.length → ℂ, MvPolynomial.eval T h' ≠ 0 →
            MvPolynomial.eval T ((finLastEquiv s.1.length ℂ F').coeff s.2.2) ≠ 0) ∧
          Irreducible F' ∧
          (∀ i : Fin s.1.length, ∀ (T : Fin s.1.length → ℂ) (U : ℂ),
            MvPolynomial.eval (Fin.snoc T U) (g' (κ' i)) = MvPolynomial.eval T h' * T i) ∧
          rationalImage F' h' g' ⊆ V ∧
          localTorusDensitySumSqCond κ' (closure (rationalImage F' h' g'))) ∧
        closure (rationalImage F' h' g') = W := by
  cases hc_len
  let s : List ℕ × ℕ × ℕ := (coords, D, m)
  have hs_val : validCompSpecBool n s = true :=
    (validCompSpecBool_iff n s).2 ⟨hc_nodup, hc_bd, hm1, hmD⟩
  let ltu := (expsBoxTU coords.length D m).length
  let lt := (expsBox coords.length D).length
  let cgFlat : Fin (n * ltu) → ℂ := fun idx ↦
    cg ⟨idx.1 / ltu, Nat.div_lt_of_lt_mul (mul_comm n ltu ▸ idx.2)⟩
      ⟨idx.1 % ltu, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by
        have ht := idx.2; simp [h0] at ht)⟩
  let v : Fin (compVarCount n s) → ℝ := fun r ↦
    if h1 : r.1 < 2 * ltu then cpxToRealVec cF ⟨r.1, h1⟩
    else if h2 : r.1 < 2 * ltu + 2 * lt then cpxToRealVec ch ⟨r.1 - 2 * ltu, by omega⟩
    else cpxToRealVec cgFlat ⟨r.1 - (2 * ltu + 2 * lt), by
      have hr : r.1 < 2 * ltu + 2 * lt + 2 * (n * ltu) := by
        have hr0 := r.2.trans_eq (compVarCount_def n s)
        dsimp only [s, ltu, lt] at hr0 ⊢
        rw [Nat.mul_assoc] at hr0
        exact hr0
      omega⟩
  have hF_eq : compF n v 0 s (Nat.zero_add _).le = F := by
    rw [compF_def, ← hcF]
    congr 1
    funext t
    dsimp only [s] at t ⊢
    have ht : t.1 < ltu := t.2
    refine Complex.ext ?_ ?_
    · have h0 : 2 * t.1 < 2 * ltu := by omega
      simp only [tupleAt_def, Nat.zero_add, v, h0, ↓reduceDIte, cpxToRealVec_def,
        show (2 * t.1) % 2 = 0 by omega, show (2 * t.1) / 2 = t.1 by omega, ↓reduceIte]
    · have h1 : 2 * t.1 + 1 < 2 * ltu := by omega
      simp only [tupleAt_def, Nat.zero_add, v, h1, ↓reduceDIte, cpxToRealVec_def,
        show (2 * t.1 + 1) % 2 = 1 by omega, show (2 * t.1 + 1) / 2 = t.1 by omega]
      rfl
  have hH_eq : compH n v 0 s (Nat.zero_add _).le = h := by
    rw [compH_def, ← hch]
    congr 1
    funext t
    dsimp only [s] at t ⊢
    have ht : t.1 < lt := t.2
    refine Complex.ext ?_ ?_
    · have h1 : ¬ (2 * ltu + 2 * t.1 < 2 * ltu) := by omega
      have h2 : 2 * ltu + 2 * t.1 < 2 * ltu + 2 * lt := by omega
      simp only [tupleAt_def, Nat.zero_add, v]
      dsimp only [ltu, lt] at h1 h2 ⊢
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, cpxToRealVec_def,
        show (2 * t.1) % 2 = 0 by omega, show (2 * t.1) / 2 = t.1 by omega, ↓reduceIte]
    · have h1 : ¬ (2 * ltu + 2 * t.1 + 1 < 2 * ltu) := by omega
      have h2 : 2 * ltu + 2 * t.1 + 1 < 2 * ltu + 2 * lt := by omega
      have hsub : 2 * ltu + 2 * t.1 + 1 - 2 * ltu = 2 * t.1 + 1 := by omega
      simp only [tupleAt_def, Nat.zero_add, v]
      dsimp only [ltu, lt] at h1 h2 hsub ⊢
      simp only [h1, h2, ↓reduceDIte, hsub, cpxToRealVec_def,
        show (2 * t.1 + 1) % 2 = 1 by omega, show (2 * t.1 + 1) / 2 = t.1 by omega]
      rfl
  have hG_eq : compG n v 0 s (Nat.zero_add _).le = g := by
    funext j
    rw [compG_def, ← hcg j]
    dsimp only
    congr 1
    funext t
    dsimp only [s] at t ⊢
    have ht : t.1 < ltu := t.2
    refine Complex.ext ?_ ?_
    · have h1 : ¬ (2 * ltu + 2 * lt + 2 * (j.1 * ltu + t.1) < 2 * ltu) := by omega
      have h2 : ¬ (2 * ltu + 2 * lt + 2 * (j.1 * ltu + t.1) < 2 * ltu + 2 * lt) := by omega
      have hsub : 2 * ltu + 2 * lt + 2 * (j.1 * ltu + t.1) - (2 * ltu + 2 * lt) =
          2 * (j.1 * ltu + t.1) := by omega
      have hdiv : (j.1 * ltu + t.1) / ltu = j.1 := by
        rw [mul_comm, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) ht),
          Nat.div_eq_of_lt ht, add_zero]
      have hmod : (j.1 * ltu + t.1) % ltu = t.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      simp only [tupleAt_def, Nat.zero_add, v]
      dsimp only [cgFlat, ltu, lt] at h1 h2 hsub hdiv hmod ⊢
      simp only [h1, h2, ↓reduceDIte, hsub, cpxToRealVec_def, hdiv, hmod,
        show (2 * (j.1 * (expsBoxTU coords.length D m).length + t.1)) % 2 = 0 by omega,
        show (2 * (j.1 * (expsBoxTU coords.length D m).length + t.1)) / 2 =
          j.1 * (expsBoxTU coords.length D m).length + t.1 by omega, ↓reduceIte]
    · have h1 : ¬ (2 * ltu + 2 * lt + 2 * (j.1 * ltu + t.1) + 1 < 2 * ltu) := by omega
      have h2 : ¬ (2 * ltu + 2 * lt + 2 * (j.1 * ltu + t.1) + 1 < 2 * ltu + 2 * lt) := by omega
      have hsub : 2 * ltu + 2 * lt + 2 * (j.1 * ltu + t.1) + 1 - (2 * ltu + 2 * lt) =
          2 * (j.1 * ltu + t.1) + 1 := by omega
      have hdiv : (j.1 * ltu + t.1) / ltu = j.1 := by
        rw [mul_comm, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) ht),
          Nat.div_eq_of_lt ht, add_zero]
      have hmod : (j.1 * ltu + t.1) % ltu = t.1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      simp only [tupleAt_def, Nat.zero_add, v]
      dsimp only [cgFlat, ltu, lt] at h1 h2 hsub hdiv hmod ⊢
      simp only [h1, h2, ↓reduceDIte, hsub, cpxToRealVec_def, hdiv, hmod,
        show (2 * (j.1 * (expsBoxTU coords.length D m).length + t.1) + 1) % 2 = 1 by omega,
        show (2 * (j.1 * (expsBoxTU coords.length D m).length + t.1) + 1) / 2 =
          j.1 * (expsBoxTU coords.length D m).length + t.1 by omega,
        Nat.one_ne_zero, ↓reduceIte, Fin.eta]
  have hκ_eq' : compEmb s ((validCompSpecBool_iff n s).1 hs_val).1
      ((validCompSpecBool_iff n s).1 hs_val).2.1 = κ := by
    ext i
    rw [compEmb_apply]
    exact congrArg Fin.val (hκ_eq i)
  refine ⟨s, hs_val, v, ?_, ?_⟩
  · rw [hF_eq, hH_eq, hG_eq, hκ_eq']
    exact ⟨hh0, hlead, hF_irr, hgκ, hCsubV, hloc⟩
  · rw [hF_eq, hH_eq, hG_eq]
    exact hCl_eq_W

private lemma exists_posWitnessSentence_mp (n : ℕ) (P : List QIPoly) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ZariskiDenseIn (varietyOfQISystem n P ∩ unitTorus n) (varietyOfQISystem n P) →
      ∃ specs : List (List ℕ × ℕ × ℕ), ℝ ⊨ posWitnessSentence n P specs := by
  intro _ _ hzd
  let V := varietyOfQISystem n P
  have hV_alg : IsAlgebraicVariety V := isAlgebraicVariety_varietyOfQISystem n P
  by_cases hV_empty : V = ∅
  · refine ⟨[], ?_⟩
    rw [posWitnessSentence_def]
    simp only [List.all_nil, ↓reduceIte]
    rw [realize_iterEx0_iff]
    refine ⟨fun i ↦ Fin.elim0 (Fin.cast (by simp [totalCompVars_def]) i), ?_⟩
    rw [posWitnessBody_def]
    dsimp only
    rw [BoundedFormula.realize_inf]
    refine ⟨by simp, ?_⟩
    rw [realize_iterAll_iff]
    intro ys
    rw [BoundedFormula.realize_imp, realize_varietyFormula]
    intro hyV
    change tupleAt _ n _ _ ∈ V at hyV
    rw [hV_empty] at hyV
    exact hyV.elim
  · obtain ⟨S, hSf, hSc, hSi, hSa, hV_eq⟩ := exists_irreducible_decomposition_of_variety hV_alg
    have hW_zd := zariskiDenseIn_components_of_antichain hSf hSc hSi hSa hV_eq hzd
    have hcomp_ex : ∀ W : {W : Set (Fin n → ℂ) // W ∈ S},
        ∃ s : List ℕ × ℕ × ℕ, ∃ hvs : validCompSpecBool n s = true,
          ∃ v : Fin (compVarCount n s) → ℝ,
            let hs := (validCompSpecBool_iff n s).1 hvs
            let F := compF n v 0 s (Nat.zero_add _).le
            let h := compH n v 0 s (Nat.zero_add _).le
            let g := compG n v 0 s (Nat.zero_add _).le
            let κ := compEmb s hs.1 hs.2.1
            (h ≠ 0 ∧
              (∀ T : Fin s.1.length → ℂ, MvPolynomial.eval T h ≠ 0 →
                MvPolynomial.eval T ((finLastEquiv s.1.length ℂ F).coeff s.2.2) ≠ 0) ∧
              Irreducible F ∧
              (∀ i : Fin s.1.length, ∀ (T : Fin s.1.length → ℂ) (U : ℂ),
                MvPolynomial.eval (Fin.snoc T U) (g (κ i)) = MvPolynomial.eval T h * T i) ∧
              rationalImage F h g ⊆ V ∧
              localTorusDensitySumSqCond κ (closure (rationalImage F h g))) ∧
            closure (rationalImage F h g) = W.1 := by
      rintro ⟨W, hWS⟩
      have hW_cl := hSc W hWS
      have hW_irr := hSi W hWS
      have hW_ne : W.Nonempty := (isIrreducibleVariety_def W ▸ hW_irr).1
      obtain ⟨d, _, hd_dim⟩ := exists_nat_eq_complexDim_of_nonempty' hW_cl hW_ne
      obtain ⟨κ, hdom⟩ := exists_dominantProj_of_complexDim hW_cl hW_irr hd_dim
      obtain ⟨F, h, g, m, hm1, hF_irr, hF_deg, hh0, hlead, hg_deg, hgκ, hCsubW, hWsubCl⟩ :=
        exists_birational_hypersurface_of_irreducible hW_cl hW_irr hd_dim κ hdom
      have hloc := localTorusDensitySumSqCond_of_dominant hW_cl hW_irr hd_dim κ hdom
        (hW_zd W hWS)
      have hW_eucl : IsClosed W := isClosed_euclidean_of_isAlgebraicVariety hW_cl
      have hCl_eq_W : closure (rationalImage F h g) = W :=
        le_antisymm (hW_eucl.closure_subset_iff.2 hCsubW) hWsubCl
      have hW_sub_V : W ⊆ V := by
        rw [hV_eq]
        exact Set.subset_sUnion_of_mem hWS
      let degT : MvPolynomial (Fin d) ℂ → ℕ :=
        fun p ↦ Finset.univ.sup fun i : Fin d ↦ p.degreeOf i
      let degTU : MvPolynomial (Fin (d + 1)) ℂ → ℕ :=
        fun p ↦ Finset.univ.sup fun i : Fin d ↦ p.degreeOf i.castSucc
      let D := max m (max (degTU F) (max (degT h) (Finset.univ.sup fun j : Fin n ↦ degTU (g j))))
      have hF_T : ∀ i : Fin d, F.degreeOf i.castSucc ≤ D := fun i ↦
        (Finset.le_sup (f := fun i : Fin d ↦ F.degreeOf i.castSucc) (Finset.mem_univ i)).trans
          (le_trans (le_max_left _ _) (le_max_right _ _))
      have hF_U : F.degreeOf (Fin.last d) ≤ m := by
        rw [← natDegree_finLastEquiv_eq_degreeOf, hF_deg]
      have hh_T : ∀ i : Fin d, h.degreeOf i ≤ D := fun i ↦
        (Finset.le_sup (f := fun i : Fin d ↦ h.degreeOf i) (Finset.mem_univ i)).trans
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hg_T : ∀ (j : Fin n) (i : Fin d), (g j).degreeOf i.castSucc ≤ D := fun j i ↦
        (Finset.le_sup (f := fun i : Fin d ↦ (g j).degreeOf i.castSucc) (Finset.mem_univ i)).trans
          ((Finset.le_sup (f := fun j : Fin n ↦ degTU (g j)) (Finset.mem_univ j)).trans
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      have hg_U : ∀ j : Fin n, (g j).degreeOf (Fin.last d) ≤ m := fun j ↦ by
        rw [← natDegree_finLastEquiv_eq_degreeOf]; exact hg_deg j
      obtain ⟨cF, hcF⟩ := exists_mvPolyOfCoeffs_expsBoxTU F hF_T hF_U
      obtain ⟨ch, hch⟩ := exists_mvPolyOfCoeffs_expsBox h hh_T
      have hcg_ex : ∀ j : Fin n, ∃ cg : Fin (expsBoxTU d D m).length → ℂ,
          mvPolyOfCoeffs (d + 1) (expsBoxTU d D m) cg = g j :=
        fun j ↦ exists_mvPolyOfCoeffs_expsBoxTU (g j) (hg_T j) (hg_U j)
      choose cg hcg using hcg_ex
      let coords : List ℕ := List.ofFn fun i : Fin d ↦ (κ i).1
      have hcoords_len : coords.length = d := List.length_ofFn
      have hcoords_nodup : coords.Nodup :=
        List.nodup_ofFn.2 fun i j hij ↦ κ.injective (Fin.ext hij)
      have hcoords_bd : ∀ c ∈ coords, c < n := fun c hc ↦ by
        rw [List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; exact (κ i).2
      have hlead' : ∀ T : Fin d → ℂ, MvPolynomial.eval T h ≠ 0 →
          MvPolynomial.eval T ((finLastEquiv d ℂ F).coeff m) ≠ 0 := by
        intro T hT
        simpa [Polynomial.leadingCoeff, hF_deg] using hlead T hT
      exact comp_witness_of_spec_data d coords hcoords_len hcoords_nodup hcoords_bd κ
        (fun i ↦ Fin.ext (by simp [coords])) F h g D m hm1 (le_max_left _ _) cF hcF ch hch
        cg hcg hF_irr hh0 hlead' hgκ (hCsubW.trans hW_sub_V) hCl_eq_W (hCl_eq_W.symm ▸ hloc)
    choose s_fn hs_val v_fn hv_prop hv_cl using hcomp_ex
    let L : List {W : Set (Fin n → ℂ) // W ∈ S} := hSf.toFinset.attach.toList.map
      fun W ↦ ⟨W.1, hSf.mem_toFinset.1 W.2⟩
    have hmemL : ∀ (W : Set (Fin n → ℂ)) (hWS : W ∈ S),
        (⟨W, hWS⟩ : {W : Set (Fin n → ℂ) // W ∈ S}) ∈ L := fun W hWS ↦ by
      rw [List.mem_map]
      exact ⟨⟨W, hSf.mem_toFinset.2 hWS⟩,
        Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩
    let specs : List (List ℕ × ℕ × ℕ) := L.map s_fn
    let ws : List (Σ s : List ℕ × ℕ × ℕ, Fin (compVarCount n s) → ℝ) :=
      L.map fun W ↦ ⟨s_fn W, v_fn W⟩
    have hws_map : ws.map Sigma.fst = specs := by
      simp [ws, specs, List.map_map, Function.comp_def]
    let xs : Fin (totalCompVars n specs) → ℝ :=
      fun j ↦ concatRealVecs n ws ⟨j.1, by simp [hws_map]⟩
    refine ⟨specs, ?_⟩
    rw [posWitnessSentence_def]
    have hspecs_val : specs.all (validCompSpecBool n) = true := by
      rw [List.all_eq_true]
      intro s hs
      rw [List.mem_map] at hs
      obtain ⟨W, _, rfl⟩ := hs
      exact hs_val W
    simp only [hspecs_val, ↓reduceIte]
    rw [realize_iterEx0_iff]
    refine ⟨xs, ?_⟩
    rw [posWitnessBody_def]
    dsimp only
    rw [BoundedFormula.realize_inf]
    have hslice : ∀ (i : Fin specs.length)
        (hlt : totalCompVars n (specs.take i.1) + compVarCount n specs[i.1] ≤
          totalCompVars n specs)
        (a : Fin (compVarCount n specs[i.1])),
        xs ⟨totalCompVars n (specs.take i.1) + a.1, by omega⟩ =
          v_fn (L[i.1]'(by simpa [specs] using i.2)) (Fin.cast (by simp [specs]) a) := by
      intro i hlt a
      have hiL : i.1 < L.length := by simpa [specs] using i.2
      let i_ws : Fin ws.length := ⟨i.1, by simpa [ws, specs] using i.2⟩
      have hslice0 := concatRealVecs_slice n ws xs (off := 0)
        (by simp [hws_map]) (fun j ↦ by simp [xs]) i_ws
        (by simpa [hws_map, ws, specs] using hlt)
      have hws_i : ws[i_ws.1] = ⟨s_fn (L[i.1]'hiL), v_fn (L[i.1]'hiL)⟩ := by
        simp [ws, i_ws]
      have ha' : a.1 < compVarCount n ws[i_ws.1].1 := by
        simpa [ws, specs, i_ws] using a.2
      have hdep : ∀ (p q : Σ s : List ℕ × ℕ × ℕ, Fin (compVarCount n s) → ℝ),
          p = q → ∀ (x : Fin (compVarCount n p.1)) (y : Fin (compVarCount n q.1)),
            x.1 = y.1 → p.2 x = q.2 y := by
        rintro p _ rfl x y hxy; exact congrArg p.2 (Fin.ext hxy)
      have hsl := hslice0 ⟨a.1, ha'⟩
      have hrhs : ws[i_ws.1].2 ⟨a.1, ha'⟩ =
          v_fn (L[i.1]'hiL) (Fin.cast (by simp [specs]) a) :=
        hdep _ ⟨s_fn (L[i.1]'hiL), v_fn (L[i.1]'hiL)⟩ hws_i _ _ rfl
      rw [hrhs] at hsl
      refine Eq.trans ?_ hsl
      congr 1
      ext
      simp [hws_map, i_ws]
    refine ⟨?_, ?_⟩
    · rw [realize_posWitnessBody_val n P xs specs 0 ⊤ (Nat.zero_add _).le
          (List.all_eq_true.1 hspecs_val)]
      refine ⟨by simp, fun i ↦ ?_⟩
      have hlt : 0 + totalCompVars n (specs.take i.1) + compVarCount n specs[i.1] ≤
          totalCompVars n specs := by
        simpa using totalCompVars_take_add_le n specs i
      refine ⟨hlt, ?_⟩
      let Wi := L[i.1]'(by simpa [specs] using i.2)
      exact realize_compValidFormula_of_slice n P xs (v_fn Wi)
        (0 + totalCompVars n (specs.take i.1)) 0 specs[i.1] (s_fn Wi)
        (by simp [specs, Wi]) hlt (Nat.zero_add _).le (hs_val Wi)
        (fun a ↦ by
          have hsl := hslice i (by simpa using hlt) a
          have hlhs : xs ⟨0 + totalCompVars n (specs.take i.1) + a.1, by omega⟩ =
              xs ⟨totalCompVars n (specs.take i.1) + a.1, by omega⟩ :=
            congrArg xs (Fin.ext (by simp))
          have hrhs :
              v_fn (L[i.1]'(by simpa [specs] using i.2)) (Fin.cast (by simp [specs]) a) =
              v_fn Wi ⟨0 + a.1, by
                have := a.2; simp only [specs, List.getElem_map] at this
                dsimp only [Wi]; omega⟩ :=
            congrArg (v_fn Wi) (Fin.ext (by simp))
          exact hlhs.trans (hsl.trans hrhs))
        (hv_prop Wi)
    · rw [realize_iterAll_iff]
      intro ys
      rw [BoundedFormula.realize_imp, realize_varietyFormula]
      intro hzV
      have hz_eq : tupleAt (finAppend xs ys) n (totalCompVars n specs) le_rfl =
          tupleAt ys n 0 (Nat.zero_add _).le :=
        tupleAt_finAppend_right _ _ _ _ (Nat.zero_add _).le
      change tupleAt (finAppend xs ys) n (totalCompVars n specs) le_rfl ∈ V at hzV
      rw [hz_eq, hV_eq] at hzV
      simp only [Set.mem_sUnion] at hzV
      obtain ⟨W, hWS, hzW⟩ := hzV
      have hWin : (⟨W, hWS⟩ : {W : Set (Fin n → ℂ) // W ∈ S}) ∈ L := hmemL W hWS
      obtain ⟨k_L, hk_L_lt, hk_L_eq⟩ := List.mem_iff_getElem.1 hWin
      let i : Fin specs.length := ⟨k_L, by simpa [specs] using hk_L_lt⟩
      have hlt : 0 + totalCompVars n (specs.take i.1) + compVarCount n specs[i.1] ≤
          totalCompVars n specs := by
        simpa using totalCompVars_take_add_le n specs i
      let Wi : {W : Set (Fin n → ℂ) // W ∈ S} := ⟨W, hWS⟩
      have hWcl : closure (rationalImage (compF n (v_fn Wi) 0 (s_fn Wi) (Nat.zero_add _).le)
          (compH n (v_fn Wi) 0 (s_fn Wi) (Nat.zero_add _).le)
          (compG n (v_fn Wi) 0 (s_fn Wi) (Nat.zero_add _).le)) = W := hv_cl Wi
      have hz_in_c : tupleAt ys n 0 (Nat.zero_add _).le ∈ closure (rationalImage
          (compF n xs (0 + totalCompVars n (specs.take i.1)) specs[i.1] hlt)
          (compH n xs (0 + totalCompVars n (specs.take i.1)) specs[i.1] hlt)
          (compG n xs (0 + totalCompVars n (specs.take i.1)) specs[i.1] hlt)) :=
        mem_closure_rationalImage_of_slice n xs (v_fn Wi)
          (0 + totalCompVars n (specs.take i.1)) 0 specs[i.1] (s_fn Wi)
          (by simp [specs, Wi, ← hk_L_eq, i]) hlt (Nat.zero_add _).le
          (fun a ↦ by
            have hsl := hslice i (by simpa using hlt) a
            have hlhs : xs ⟨0 + totalCompVars n (specs.take i.1) + a.1, by omega⟩ =
                xs ⟨totalCompVars n (specs.take i.1) + a.1, by omega⟩ :=
              congrArg xs (Fin.ext (by simp))
            have hdep : ∀ (W₁ W₂ : {W : Set (Fin n → ℂ) // W ∈ S}) (hW : W₁ = W₂)
                (x₁ : Fin (compVarCount n (s_fn W₁))) (x₂ : Fin (compVarCount n (s_fn W₂))),
                x₁.1 = x₂.1 → v_fn W₁ x₁ = v_fn W₂ x₂ := by
              rintro W₁ _ rfl x₁ x₂ hx; exact congrArg (v_fn W₁) (Fin.ext hx)
            have hrhs :
                v_fn (L[i.1]'(by simpa [specs] using i.2)) (Fin.cast (by simp [specs]) a) =
                v_fn Wi ⟨0 + a.1, by
                  have := a.2; simp only [specs, List.getElem_map, i] at this
                  dsimp only [Wi]; rw [hk_L_eq] at this; omega⟩ :=
              hdep _ Wi hk_L_eq _ _ (by simp)
            exact hlhs.trans (hsl.trans hrhs))
          (hWcl.symm ▸ hzW)
      have hcov_r := (realize_posWitnessBody_cov n xs (tupleAt ys n 0 (Nat.zero_add _).le)
        specs 0 ⊥ (Nat.zero_add _).le).2 (Or.inr ⟨i, hlt, hz_in_c⟩)
      rwa [cpxToRealVec_tupleAt] at hcov_r

private lemma exists_posWitnessSentence_mpr (n : ℕ) (P : List QIPoly) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    (∃ specs : List (List ℕ × ℕ × ℕ), ℝ ⊨ posWitnessSentence n P specs) →
      ZariskiDenseIn (varietyOfQISystem n P ∩ unitTorus n) (varietyOfQISystem n P) := by
  intro _ _
  rintro ⟨specs, hsat⟩
  let V := varietyOfQISystem n P
  have hV_alg : IsAlgebraicVariety V := isAlgebraicVariety_varietyOfQISystem n P
  have hV_cl : IsClosed V := isClosed_euclidean_of_isAlgebraicVariety hV_alg
  rw [posWitnessSentence_def] at hsat
  split_ifs at hsat with hval
  · rw [realize_iterEx0_iff] at hsat
    obtain ⟨xs, hbody⟩ := hsat
    rw [posWitnessBody_def] at hbody
    dsimp only at hbody
    rw [BoundedFormula.realize_inf] at hbody
    obtain ⟨hvalidAll, hcoverAll⟩ := hbody
    have hvals := (realize_posWitnessBody_val n P xs specs 0 ⊤ (Nat.zero_add _).le
      (List.all_eq_true.1 hval)).1 hvalidAll
    have hcomps : ∀ i : Fin specs.length,
        let off_i := 0 + totalCompVars n (specs.take i.1)
        ∃ hlt : off_i + compVarCount n specs[i.1] ≤ totalCompVars n specs,
          let C := closure (rationalImage
            (compF n xs off_i specs[i.1] hlt)
            (compH n xs off_i specs[i.1] hlt)
            (compG n xs off_i specs[i.1] hlt))
          C ⊆ V ∧ ZariskiDenseIn (C ∩ unitTorus n) C := fun i ↦ by
      let off_i := 0 + totalCompVars n (specs.take i.1)
      obtain ⟨hlt, hcv⟩ := hvals.2 i
      have hsi_val := List.all_eq_true.1 hval specs[i.1] (List.getElem_mem i.2)
      have hsi_bd := (validCompSpecBool_iff n specs[i.1]).1 hsi_val
      have hrc := realize_compValidFormula xs n P off_i specs[i.1] hlt hsi_val
      dsimp only at hrc
      obtain ⟨hh0, hlead0, hF_irr, hgκ, hsubV, hloc⟩ := hrc.1 hcv
      have hcoeff_ne : (finLastEquiv specs[i.1].1.length ℂ
          (compF n xs off_i specs[i.1] hlt)).coeff specs[i.1].2.2 ≠ 0 := by
        have hex : ∃ T : Fin specs[i.1].1.length → ℂ,
            MvPolynomial.eval T (compH n xs off_i specs[i.1] hlt) ≠ 0 := by
          by_contra hall; push Not at hall; exact hh0 (mvPoly_eq_zero_of_forall_eval _ hall)
        obtain ⟨T, hT⟩ := hex
        intro hc0
        exact absurd (by rw [hc0, map_zero]) (hlead0 T hT)
      have hF_deg : (finLastEquiv specs[i.1].1.length ℂ
          (compF n xs off_i specs[i.1] hlt)).natDegree = specs[i.1].2.2 := by
        refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
        rw [natDegree_finLastEquiv_eq_degreeOf, compF_def]
        exact (degreeOf_mvPolyOfCoeffs_expsBoxTU _).2
      have hlead' : ∀ T : Fin specs[i.1].1.length → ℂ,
          MvPolynomial.eval T (compH n xs off_i specs[i.1] hlt) ≠ 0 →
          MvPolynomial.eval T
            (finLastEquiv specs[i.1].1.length ℂ
              (compF n xs off_i specs[i.1] hlt)).leadingCoeff ≠ 0 := by
        intro T hT
        rw [Polynomial.leadingCoeff, hF_deg]
        exact hlead0 T hT
      have hbir := birational_hypersurface_irreducible_dim
        (compF n xs off_i specs[i.1] hlt) (compH n xs off_i specs[i.1] hlt)
        (compG n xs off_i specs[i.1] hlt) specs[i.1].2.2 hsi_bd.2.2.1 hF_irr hF_deg hh0 hlead'
        (compEmb specs[i.1] hsi_bd.1 hsi_bd.2.1) hgκ
      dsimp only at hbir
      obtain ⟨hC_cl, hC_irr, hC_dim⟩ := hbir
      exact ⟨hlt, hV_cl.closure_subset_iff.2 hsubV,
        zariskiDense_of_localTorusDensitySumSq
          (compEmb specs[i.1] hsi_bd.1 hsi_bd.2.1) hC_cl hC_irr hC_dim hloc⟩
    rw [realize_iterAll_iff] at hcoverAll
    rw [zariskiDenseIn_iff]
    refine ⟨Set.inter_subset_left, fun p hp z hzV ↦ ?_⟩
    have hcov := hcoverAll (cpxToRealVec z)
    rw [BoundedFormula.realize_imp, realize_varietyFormula] at hcov
    have hz_eq : tupleAt (finAppend xs (cpxToRealVec z)) n (totalCompVars n specs) le_rfl = z := by
      simpa using (tupleAt_finAppend_right xs (cpxToRealVec z) n 0
        (Nat.zero_add _).le).trans (tupleAt_cpxToRealVec z)
    have hcov_z := hcov (by change tupleAt _ n _ _ ∈ V; rwa [hz_eq])
    rw [realize_posWitnessBody_cov n xs z specs 0 ⊥ (Nat.zero_add _).le] at hcov_z
    simp only [BoundedFormula.realize_bot, false_or] at hcov_z
    obtain ⟨i, hlt, hzCi⟩ := hcov_z
    obtain ⟨hlt', hCsubV, hCzd⟩ := hcomps i
    have hpC : ∀ w ∈ closure (rationalImage
        (compF n xs (0 + totalCompVars n (specs.take i.1)) specs[i.1] hlt')
        (compH n xs (0 + totalCompVars n (specs.take i.1)) specs[i.1] hlt')
        (compG n xs (0 + totalCompVars n (specs.take i.1)) specs[i.1] hlt')) ∩ unitTorus n,
        MvPolynomial.eval w p = 0 :=
      fun w ⟨hwC, hwT⟩ ↦ hp w ⟨hCsubV hwC, hwT⟩
    exact (zariskiDenseIn_iff.1 hCzd).2 p hpC z hzCi
  · exact absurd hsat (by simp [Sentence.Realize, Formula.Realize])

/-- **Semantic completeness & soundness of `posWitnessSentence`**: `V ∩ 𝕊₁^n` is Zariski dense in
`V = varietyOfQISystem n P` iff there exists a list of component specifications
`specs : List (List ℕ × ℕ × ℕ)` such that `ℝ ⊨ posWitnessSentence n P specs`. -/
theorem exists_posWitnessSentence_iff (n : ℕ) (P : List QIPoly) :
    let _ := compatibleRingOfRing ℝ
    let _ := Language.orderStructure ℝ
    ZariskiDenseIn (varietyOfQISystem n P ∩ unitTorus n) (varietyOfQISystem n P) ↔
      ∃ specs : List (List ℕ × ℕ × ℕ), ℝ ⊨ posWitnessSentence n P specs :=
  ⟨exists_posWitnessSentence_mp n P, exists_posWitnessSentence_mpr n P⟩

end GeneralSentenceSemantics

end Papers.arxiv_2409_12867

end
