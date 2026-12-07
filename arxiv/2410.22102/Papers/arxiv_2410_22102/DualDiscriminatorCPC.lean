module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpitha P. Bharathi, Monaldo Mastrolilli,
   "Ideal Membership Problem for Boolean Minority and Dual Discriminator", arXiv:2410.22102,
   https://arxiv.org/abs/2410.22102, DOI: https://doi.org/10.1137/23m1556010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22102.DualDiscriminatorGB
import Mathlib.Algebra.MvPolynomial.Variables

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Dual Discriminator: Binary Classifier, Generator, and CPC FGLM Specifications

This module proves exact specifications for the path-consistency binary-relation classifiers
(`netIsComplete_iff`, `netFindTwoFan_spec`, `netPermPartner_spec`), the raw polynomial generators
(`rawDomainPoly_spec`, `rawTwoFanPoly_spec`, `rawLinePoly_spec`, `rawEqSubPoly_spec`), and the
embedded FGLM Gröbner basis of each chained permutation constraint (`cpcClassRawGB_spec`).

## Main results

* `Papers.arxiv_2410_22102.netIsComplete_iff`, `Papers.arxiv_2410_22102.netFindTwoFan_spec`,
  `Papers.arxiv_2410_22102.netPermPartner_spec`: classifier correctness on `RawNet`.
* `Papers.arxiv_2410_22102.rawDomainPoly_spec`, `Papers.arxiv_2410_22102.rawTwoFanPoly_spec`,
  `Papers.arxiv_2410_22102.rawLinePoly_spec`: generator leading terms and vanishing loci.
* `Papers.arxiv_2410_22102.cpcClassRawGB_spec`: exact reduced `degLex` Gröbner basis for each
  `CPC_i` variable class.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism

section ClassifierSpecs

/-- On a path-consistent network, the first and second projections of `netRel n net p q` equal
`netDom n net p` and `netDom n net q`. -/
theorem fstProj_sndProj_netRel {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net)) (p q : Fin n) :
    fstProj (netRel (D := D) n net p q) = netDom n net p ∧
      sndProj (netRel (D := D) n net p q) = netDom n net q := by
  refine ⟨Set.ext fun x ↦ ⟨fun ⟨⟨_, y⟩, h, he⟩ ↦ he ▸ hpc.fst_diag p q _ y h,
      fun hx ↦ let ⟨y, _, hxy⟩ := pc_exists_right hpc p q hx; ⟨(x, y), hxy, rfl⟩⟩,
    Set.ext fun y ↦ ⟨fun ⟨⟨x, _⟩, h, he⟩ ↦ he ▸ hpc.snd_diag h,
      fun hy ↦ let ⟨x, _, hxy⟩ := pc_exists_left hpc p q hy; ⟨(x, y), hxy, rfl⟩⟩⟩

/-- Membership characterization for `netDomIndices`. -/
theorem mem_netDomIndices_iff {D : Finset ℚ} {n : ℕ} {net : RawNet} (p : Fin n) (a : ℕ) :
    a ∈ netDomIndices n D.card net p.1 ↔
      ∃ ha : a < D.card, idxToDom (D := D) ⟨a, ha⟩ ∈ netDom n net p := by
  simp only [netDomIndices_eq_filter, List.mem_filter, List.mem_range]
  refine ⟨fun ⟨ha, h⟩ ↦ ⟨ha, ?_⟩, fun ⟨ha, h⟩ ↦ ⟨ha, ?_⟩⟩
  · change netDomEntry n D.card net p.1 (domToIdx (idxToDom ⟨a, ha⟩)).1 = true
    rwa [domToIdx_idxToDom ⟨a, ha⟩]
  · change netDomEntry n D.card net p.1 (domToIdx (idxToDom ⟨a, ha⟩)).1 = true at h
    rwa [domToIdx_idxToDom ⟨a, ha⟩] at h

/-- Exact equivalence between `(netDomIndices n D.card net p.1).length` and
`(netDom n net p).ncard`. -/
theorem length_netDomIndices_eq_ncard {D : Finset ℚ} {n : ℕ} {net : RawNet} (p : Fin n) :
    (netDomIndices n D.card net p.1).length = (netDom (D := D) n net p).ncard := by
  classical
  set S : Finset D := Finset.univ.filter fun x ↦ x ∈ netDom (D := D) n net p
  have hS : (S : Set D) = netDom n net p := by ext x; simp [S]
  rw [← hS, Set.ncard_coe_finset]
  have hnd : (netDomIndices n D.card net p.1).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun a ha ↦ idxToDom ⟨a, ((mem_netDomIndices_iff p a).1
      (List.mem_toFinset.1 ha)).1⟩)
    (fun a ha ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ((mem_netDomIndices_iff p a).1 (List.mem_toFinset.1 ha)).2⟩)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      have := congrArg (fun d ↦ (domToIdx d).1) heq
      simpa [domToIdx_idxToDom] using this)
    (fun x hx ↦ ⟨(domToIdx x).1, List.mem_toFinset.2 ((mem_netDomIndices_iff p _).2
      ⟨(domToIdx x).2, by simpa [idxToDom_domToIdx] using (Finset.mem_filter.1 hx).2⟩),
      idxToDom_domToIdx x⟩)

/-- Exact equivalence between `netIsComplete` and `IsCompleteBinaryRel` on a path-consistent
network. -/
theorem netIsComplete_iff {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net))
    (hdom : ∀ r : Fin n, (netDom (D := D) n net r).Nonempty) (p q : Fin n) :
    netIsComplete n D.card net p.1 q.1 = true ↔
      IsCompleteBinaryRel (netRel (D := D) n net p q) := by
  obtain ⟨hfst, hsnd⟩ := fstProj_sndProj_netRel hpc p q
  simp only [netIsComplete_eq_and, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    isCompleteBinaryRel_iff, hfst, hsnd]
  constructor
  · rintro ⟨⟨_, _⟩, hall⟩
    ext ⟨x, y⟩
    refine ⟨fun h ↦ ⟨hpc.fst_diag p q x y h, hpc.snd_diag h⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
    have ha : (domToIdx x).1 ∈ netDomIndices n D.card net p.1 :=
      (mem_netDomIndices_iff p _).2 ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx]⟩
    have hb : (domToIdx y).1 ∈ netDomIndices n D.card net q.1 :=
      (mem_netDomIndices_iff q _).2 ⟨(domToIdx y).2, by rwa [idxToDom_domToIdx]⟩
    exact hall _ ha _ hb
  · intro heq
    have hnep : (netDomIndices n D.card net p.1).isEmpty = false := by
      obtain ⟨x, hx⟩ := hdom p
      have hm := (mem_netDomIndices_iff p (domToIdx x).1).2
        ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx]⟩
      cases hl : netDomIndices n D.card net p.1 with
      | nil => rw [hl] at hm; cases hm
      | cons _ _ => rfl
    have hneq : (netDomIndices n D.card net q.1).isEmpty = false := by
      obtain ⟨y, hy⟩ := hdom q
      have hm := (mem_netDomIndices_iff q (domToIdx y).1).2
        ⟨(domToIdx y).2, by rwa [idxToDom_domToIdx]⟩
      cases hl : netDomIndices n D.card net q.1 with
      | nil => rw [hl] at hm; cases hm
      | cons _ _ => rfl
    refine ⟨⟨hnep, hneq⟩, fun a ha b hb ↦ ?_⟩
    obtain ⟨ham, hx⟩ := (mem_netDomIndices_iff p a).1 ha
    obtain ⟨hbm, hy⟩ := (mem_netDomIndices_iff q b).1 hb
    have hmem : (idxToDom ⟨a, ham⟩, idxToDom ⟨b, hbm⟩) ∈ netRel n net p q := by
      rw [heq]; exact ⟨hx, hy⟩
    simpa [mem_netRel_iff, domToIdx_idxToDom] using hmem

/-- Exact soundness and completeness of `netFindTwoFan` on a path-consistent network. -/
theorem netFindTwoFan_spec {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net)) (p q : Fin n) :
    (∀ ab, netFindTwoFan n D.card net p.1 q.1 = some ab →
      ∃ (ha : ab.1 < D.card) (hb : ab.2 < D.card),
        idxToDom (D := D) ⟨ab.1, ha⟩ ∈ netDom n net p ∧
        idxToDom (D := D) ⟨ab.2, hb⟩ ∈ netDom n net q ∧
        netRel (D := D) n net p q =
          ({idxToDom ⟨ab.1, ha⟩} ×ˢ netDom n net q) ∪
            (netDom n net p ×ˢ {idxToDom ⟨ab.2, hb⟩})) ∧
    (IsTwoFanBinaryRel (netRel (D := D) n net p q) →
      ∃ ab, netFindTwoFan n D.card net p.1 q.1 = some ab) := by
  obtain ⟨hfst, hsnd⟩ := fstProj_sndProj_netRel hpc p q
  let pred : ℕ × ℕ → Bool := fun ab ↦
    (netDomIndices n D.card net q.1).all (fun b ↦ netEntry n D.card net p.1 q.1 ab.1 b) &&
    (netDomIndices n D.card net p.1).all (fun a ↦ netEntry n D.card net p.1 q.1 a ab.2) &&
    (netDomIndices n D.card net p.1).all (fun a ↦ (netDomIndices n D.card net q.1).all fun b ↦
      !netEntry n D.card net p.1 q.1 a b || decide (a = ab.1) || decide (b = ab.2))
  constructor
  · intro ab hsome
    have hmem := List.mem_of_find?_eq_some hsome
    have hok : pred ab = true := List.find?_some hsome
    simp only [List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨ai, hai, bi, hbi, rfl⟩ := hmem
    obtain ⟨ha, had⟩ := (mem_netDomIndices_iff p ai).1 hai
    obtain ⟨hb, hbd⟩ := (mem_netDomIndices_iff q bi).1 hbi
    simp only [pred, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hok
    obtain ⟨⟨hrow, hcol⟩, hcov⟩ := hok
    refine ⟨ha, hb, had, hbd, Set.ext fun ⟨x, y⟩ ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩⟩
    · have hxd := hpc.fst_diag p q x y hxy
      have hyd := hpc.snd_diag hxy
      have hxi := (mem_netDomIndices_iff p (domToIdx x).1).2
        ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx]⟩
      have hyi := (mem_netDomIndices_iff q (domToIdx y).1).2
        ⟨(domToIdx y).2, by rwa [idxToDom_domToIdx]⟩
      rcases hcov _ hxi _ hyi with (hf | hxa) | hyb
      · exact absurd hxy (by simp [mem_netRel_iff, hf])
      · refine Or.inl ⟨Set.mem_singleton_iff.2 ?_, hyd⟩
        dsimp only at hxa ⊢
        rw [← idxToDom_domToIdx x]; congr 1; exact Fin.ext hxa
      · refine Or.inr ⟨hxd, Set.mem_singleton_iff.2 ?_⟩
        dsimp only at hyb ⊢
        rw [← idxToDom_domToIdx y]; congr 1; exact Fin.ext hyb
    · rcases hxy with ⟨hxa, hyd⟩ | ⟨hxd, hyb⟩
      · dsimp only at hxa; rw [Set.mem_singleton_iff.1 hxa]
        have hyi := (mem_netDomIndices_iff q (domToIdx y).1).2
          ⟨(domToIdx y).2, by rwa [idxToDom_domToIdx]⟩
        simpa [mem_netRel_iff, domToIdx_idxToDom] using hrow _ hyi
      · dsimp only at hyb; rw [Set.mem_singleton_iff.1 hyb]
        have hxi := (mem_netDomIndices_iff p (domToIdx x).1).2
          ⟨(domToIdx x).2, by rwa [idxToDom_domToIdx]⟩
        simpa [mem_netRel_iff, domToIdx_idxToDom] using hcol _ hxi
  · rintro ⟨a, ha, b, hb, hfan⟩
    rw [hfst] at ha hfan; rw [hsnd] at hb hfan
    have hai := (mem_netDomIndices_iff p (domToIdx a).1).2
      ⟨(domToIdx a).2, by rwa [idxToDom_domToIdx]⟩
    have hbi := (mem_netDomIndices_iff q (domToIdx b).1).2
      ⟨(domToIdx b).2, by rwa [idxToDom_domToIdx]⟩
    have hcand : ((domToIdx a).1, (domToIdx b).1) ∈
        (netDomIndices n D.card net p.1).flatMap
          (fun ai ↦ (netDomIndices n D.card net q.1).map fun bi ↦ (ai, bi)) :=
      List.mem_flatMap.2 ⟨_, hai, List.mem_map.2 ⟨_, hbi, rfl⟩⟩
    have hpred : pred ((domToIdx a).1, (domToIdx b).1) = true := by
      simp only [pred, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨⟨fun bi' hbi' ↦ ?_, fun ai' hai' ↦ ?_⟩, fun ai' hai' bi' hbi' ↦ ?_⟩
      · obtain ⟨hbm, hyd⟩ := (mem_netDomIndices_iff q bi').1 hbi'
        have hm : (a, idxToDom ⟨bi', hbm⟩) ∈ netRel n net p q := by
          rw [hfan]; exact Or.inl ⟨rfl, hyd⟩
        simpa [mem_netRel_iff, domToIdx_idxToDom] using hm
      · obtain ⟨ham, hxd⟩ := (mem_netDomIndices_iff p ai').1 hai'
        have hm : (idxToDom ⟨ai', ham⟩, b) ∈ netRel n net p q := by
          rw [hfan]; exact Or.inr ⟨hxd, rfl⟩
        simpa [mem_netRel_iff, domToIdx_idxToDom] using hm
      · cases he : netEntry n D.card net p.1 q.1 ai' bi'
        · exact Or.inl (Or.inl rfl)
        · obtain ⟨ham, _⟩ := (mem_netDomIndices_iff p ai').1 hai'
          obtain ⟨hbm, _⟩ := (mem_netDomIndices_iff q bi').1 hbi'
          have hm : (idxToDom ⟨ai', ham⟩, idxToDom ⟨bi', hbm⟩) ∈ netRel n net p q := by
            simpa [mem_netRel_iff, domToIdx_idxToDom] using he
          rw [hfan] at hm
          rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := congrArg (fun d ↦ (domToIdx d).1) (Set.mem_singleton_iff.1 h1)
            rw [domToIdx_idxToDom] at this
            exact Or.inl (Or.inr this)
          · have := congrArg (fun d ↦ (domToIdx d).1) (Set.mem_singleton_iff.1 h2)
            rw [domToIdx_idxToDom] at this
            exact Or.inr this
    cases hf : netFindTwoFan n D.card net p.1 q.1 with
    | some ab => exact ⟨ab, rfl⟩
    | none =>
      have := List.find?_eq_none.1 hf _ hcand
      change ¬ pred ((domToIdx a).1, (domToIdx b).1) = true at this
      exact absurd hpred this

/-- Partner-existence lemma for `netPermPartner` on a path-consistent network. -/
theorem netPermPartner_spec {D : Finset ℚ} {n : ℕ} {net : RawNet}
    (hpc : IsPathConsistentNetwork (netRel (D := D) n net)) (p q : Fin n) {a : ℕ}
    (ha : a < D.card) (hxa : idxToDom (D := D) ⟨a, ha⟩ ∈ netDom n net p) :
    ∃ hb : netPermPartner n D.card net p.1 q.1 a < D.card,
      idxToDom (D := D) ⟨_, hb⟩ ∈ netDom n net q ∧
      (idxToDom ⟨a, ha⟩, idxToDom ⟨_, hb⟩) ∈ netRel (D := D) n net p q := by
  obtain ⟨y, _, hxy⟩ := pc_exists_right hpc p q hxa
  cases hf : (List.range D.card).find? (fun b ↦ netEntry n D.card net p.1 q.1 a b) with
  | none =>
    have := List.find?_eq_none.1 hf (domToIdx y).1 (List.mem_range.2 (domToIdx y).2)
    have he : netEntry n D.card net p.1 q.1 a (domToIdx y).1 = true := by
      simpa [mem_netRel_iff, domToIdx_idxToDom] using hxy
    simp [he] at this
  | some b =>
    have hbm := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    have hrel : (idxToDom ⟨a, ha⟩, idxToDom ⟨b, hbm⟩) ∈ netRel n net p q := by
      simpa [mem_netRel_iff, domToIdx_idxToDom] using List.find?_some hf
    refine ⟨by simp [netPermPartner_eq_getD, hf, hbm], ?_, ?_⟩
    · simp only [netPermPartner_eq_getD, hf, Option.getD_some]; exact hpc.snd_diag hrel
    · simp only [netPermPartner_eq_getD, hf, Option.getD_some]; exact hrel

end ClassifierSpecs

/-! ### Raw generator specifications (`rawDomainPoly`, `rawTwoFanPoly`, `rawLinePoly`) -/

section RawGenSpecs

/-- Specification of `rawDomainPoly p as`: well-formed, equals `domainPoly as.toFinset ⟨p, hp⟩`
when `as.Nodup`, monic with leading monomial `X p ^ as.length`, degree `as.length`,
  and in `setD`. -/
theorem rawDomainPoly_spec {n p : ℕ} (hp : p < n) (as : List ℚ) :
    RawPoly.WF n (rawDomainPoly p as) ∧
    rawToMvPoly n (rawDomainPoly p as) = (as.map fun a ↦ X ⟨p, hp⟩ - C a).prod ∧
    (∃ tl, rawDomainPoly p as = (List.replicate as.length p, 1) :: tl) ∧
    (as.Nodup → rawToMvPoly n (rawDomainPoly p as) = domainPoly as.toFinset ⟨p, hp⟩) := by
  have hwfp : RawMonom.WF n [p] := ⟨List.pairwise_singleton _ p, by simp [hp]⟩
  have hbase_wf : RawPoly.WF n [([], (1 : ℚ))] :=
    ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨RawMonom.wf_nil n, one_ne_zero⟩,
      List.pairwise_singleton _ _⟩
  have hbase_mv : rawToMvPoly n ([([], (1 : ℚ))] : RawPoly) = 1 := rawToMvPoly_const_one n
  have hfold : ∀ (ls : List ℚ),
      let g := rawDomainPoly p ls
      RawPoly.WF n g ∧ rawToMvPoly n g = (ls.map fun a ↦ X ⟨p, hp⟩ - C a).prod ∧
      _root_.MonomialOrder.degLex.degree (rawToMvPoly n g) =
        Finsupp.single ⟨p, hp⟩ ls.length ∧
      _root_.MonomialOrder.degLex.leadingCoeff (rawToMvPoly n g) = 1 ∧
      rawToMvPoly n g ≠ 0 := by
    intro ls; induction ls using List.reverseRecOn with
    | nil =>
      refine ⟨hbase_wf, by simp [rawDomainPoly_nil, hbase_mv], ?_, ?_,
        by simp [rawDomainPoly_nil, hbase_mv]⟩
      · simp [rawDomainPoly_nil, hbase_mv]
      · simp [rawDomainPoly_nil, hbase_mv]
    | append_singleton rs a ih =>
      obtain ⟨hwf, hmv, hdeg, hlc, hnz⟩ := ih
      have hstep : rawDomainPoly p (rs ++ [a]) =
          rawPolySub (rawPolyMonomMul 1 [p] (rawDomainPoly p rs))
            (rawPolySmul a (rawDomainPoly p rs)) :=
        rawDomainPoly_append_singleton p rs a
      obtain ⟨hw1, hm1⟩ := rawPolyMonomMul_spec (n := n) (1 : ℚ) hwfp hwf
      obtain ⟨hw2, hm2⟩ := rawPolySmul_spec a hwf
      obtain ⟨hw3, hm3⟩ := rawPolySub_spec hw1 hw2
      have hxp : monomial (rawToMonom n [p]) (1 : ℚ) = X ⟨p, hp⟩ := by
        simp [rawToMonom_singleton hp, X]
      have hmv' : rawToMvPoly n (rawDomainPoly p (rs ++ [a])) =
          rawToMvPoly n (rawDomainPoly p rs) * (X ⟨p, hp⟩ - C a) := by
        rw [hstep, hm3, hm1, hm2, hxp]; ring
      have hfac := degree_domainPoly _root_.MonomialOrder.degLex ({a} : Finset ℚ) (⟨p, hp⟩ : Fin n)
      have hfac_d : _root_.MonomialOrder.degLex.degree (X (⟨p, hp⟩ : Fin n) - C a) =
          Finsupp.single ⟨p, hp⟩ 1 := by
        simpa [domainPoly_singleton] using hfac.1
      have hfac_lc : _root_.MonomialOrder.degLex.leadingCoeff (X (⟨p, hp⟩ : Fin n) - C a) = 1 := by
        simpa [domainPoly_singleton, MonomialOrder.Monic] using hfac.2
      have hfac_nz : (X (⟨p, hp⟩ : Fin n) - C a) ≠ 0 := fun h0 ↦ by
        rw [h0, MonomialOrder.leadingCoeff_zero] at hfac_lc; exact zero_ne_one hfac_lc
      refine ⟨hstep ▸ hw3, ?_, ?_, ?_, ?_⟩
      · rw [hmv', hmv, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      · rw [hmv', _root_.MonomialOrder.degLex.degree_mul hnz hfac_nz, hdeg, hfac_d,
          ← Finsupp.single_add, List.length_append, List.length_singleton]
      · rw [hmv', _root_.MonomialOrder.degLex.leadingCoeff_mul, hlc, hfac_lc, one_mul]
      · rw [hmv']; exact mul_ne_zero hnz hfac_nz
  obtain ⟨hwf, hmv, hdeg, hlc, hnz⟩ := hfold as
  have hcons : ∃ tl, rawDomainPoly p as = (List.replicate as.length p, 1) :: tl := by
    cases hg : rawDomainPoly p as with
    | nil => rw [hg] at hnz; simp [rawToMvPoly_nil] at hnz
    | cons hd tl =>
      have hwf' : RawPoly.WF n (hd :: tl) := hg ▸ hwf
      obtain ⟨_, hd_eq, hlc_eq, _⟩ := rawToMvPoly_cons_leading hwf'
      rw [← hg, hdeg] at hd_eq
      rw [← hg, hlc] at hlc_eq
      have hpw_rep : ∀ k, (List.replicate k p).Pairwise (· ≤ ·) := fun k ↦ by
        induction k with
        | zero => exact .nil
        | succ k ih =>
          exact List.pairwise_cons.2 ⟨fun _ hx ↦ (List.eq_of_mem_replicate hx).ge, ih⟩
      have hrep_wf : RawMonom.WF n (List.replicate as.length p) :=
        ⟨hpw_rep as.length, fun x hx ↦ (List.eq_of_mem_replicate hx) ▸ hp⟩
      have hrep_m : rawToMonom n (List.replicate as.length p) =
          Finsupp.single ⟨p, hp⟩ as.length := by
        have hk : ∀ k, rawToMonom n (List.replicate k p) = Finsupp.single ⟨p, hp⟩ k := by
          intro k; induction k with
          | zero => simp [rawToMonom_nil]
          | succ k ih =>
            have hcons_r : rawToMonom n (p :: List.replicate k p) =
                Finsupp.single ⟨p, hp⟩ 1 + rawToMonom n (List.replicate k p) :=
              rawToMonom_cons_of_lt hp (List.replicate k p)
            rw [List.replicate_succ, hcons_r, ih, ← Finsupp.single_add, add_comm 1 k]
        exact hk as.length
      have h1_eq : hd.1 = List.replicate as.length p := by
        have hde : rawToMonom n hd.1 = Finsupp.single ⟨p, hp⟩ as.length := hd_eq.symm
        rw [← monomToRaw_rawToMonom (hwf'.1 hd List.mem_cons_self).1, hde, ← hrep_m,
          monomToRaw_rawToMonom hrep_wf]
      rcases hd with ⟨m0, c0⟩; dsimp at h1_eq hlc_eq; subst h1_eq hlc_eq
      exact ⟨tl, rfl⟩
  refine ⟨hwf, hmv, hcons, fun hnd ↦ ?_⟩
  rw [hmv, domainPoly_eq_list_prod hnd]

/-- Specification of `rawTwoFanPoly p q a b` for `p < q < n`. -/
theorem rawTwoFanPoly_spec {n p q : ℕ} (hpq : p < q) (hq : q < n) (a b : ℚ) :
    RawPoly.WF n (rawTwoFanPoly p q a b) ∧
    rawToMvPoly n (rawTwoFanPoly p q a b) = (X ⟨p, hpq.trans hq⟩ - C a) * (X ⟨q, hq⟩ - C b) ∧
    (∃ tl, rawTwoFanPoly p q a b = ([p, q], 1) :: tl) ∧
    (rawToMvPoly n (rawTwoFanPoly p q a b)).totalDegree = 2 := by
  have hp : p < n := hpq.trans hq
  have hw_pq : RawMonom.WF n [p, q] :=
    ⟨List.pairwise_cons.2 ⟨by simp [hpq.le], List.pairwise_singleton _ q⟩,
      fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega⟩
  have hw_p : RawMonom.WF n [p] := ⟨List.pairwise_singleton _ p, by simp [hp]⟩
  have hw_q : RawMonom.WF n [q] := ⟨List.pairwise_singleton _ q, by simp [hq]⟩
  obtain ⟨hw1, hm1⟩ := rawPolyMonom_spec (n := n) hw_pq 1
  obtain ⟨hw2, hm2⟩ := rawPolyMonom_spec (n := n) hw_p b
  obtain ⟨hw3, hm3⟩ := rawPolyMonom_spec (n := n) hw_q a
  obtain ⟨hw4, hm4⟩ := rawPolyAdd_spec hw2 hw3
  obtain ⟨hw5, hm5⟩ := rawPolySub_spec hw1 hw4
  obtain ⟨hw6, hm6⟩ := rawPolyConst_spec n (-(a * b))
  obtain ⟨hw7, hm7⟩ := rawPolySub_spec hw5 hw6
  have hxpq : monomial (rawToMonom n [p, q]) (1 : ℚ) = X ⟨p, hp⟩ * X ⟨q, hq⟩ := by
    rw [X, X, monomial_mul_monomial, one_mul, rawToMonom_pair hp hq]
  have hxp : monomial (rawToMonom n [p]) b = C b * X ⟨p, hp⟩ := by
    simp [rawToMonom_singleton hp, X, C_mul_monomial]
  have hxq : monomial (rawToMonom n [q]) a = C a * X ⟨q, hq⟩ := by
    simp [rawToMonom_singleton hq, X, C_mul_monomial]
  have hmv : rawToMvPoly n (rawTwoFanPoly p q a b) =
      (X ⟨p, hp⟩ - C a) * (X ⟨q, hq⟩ - C b) := by
    change rawToMvPoly n (rawPolySub _ _) = _
    rw [hm7, hm5, hm4, hm1, hm2, hm3, hm6, hxpq, hxp, hxq, map_neg, map_mul]; ring
  have hfac_p := degree_domainPoly _root_.MonomialOrder.degLex ({a} : Finset ℚ) (⟨p, hp⟩ : Fin n)
  have hfac_q := degree_domainPoly _root_.MonomialOrder.degLex ({b} : Finset ℚ) (⟨q, hq⟩ : Fin n)
  have hdp : _root_.MonomialOrder.degLex.degree (X (⟨p, hp⟩ : Fin n) - C a) =
      Finsupp.single ⟨p, hp⟩ 1 := by
    simpa [domainPoly_singleton] using hfac_p.1
  have hdq : _root_.MonomialOrder.degLex.degree (X (⟨q, hq⟩ : Fin n) - C b) =
      Finsupp.single ⟨q, hq⟩ 1 := by
    simpa [domainPoly_singleton] using hfac_q.1
  have hlcp : _root_.MonomialOrder.degLex.leadingCoeff (X (⟨p, hp⟩ : Fin n) - C a) = 1 := by
    simpa [domainPoly_singleton, MonomialOrder.Monic] using hfac_p.2
  have hlcq : _root_.MonomialOrder.degLex.leadingCoeff (X (⟨q, hq⟩ : Fin n) - C b) = 1 := by
    simpa [domainPoly_singleton, MonomialOrder.Monic] using hfac_q.2
  have hnzp : (X (⟨p, hp⟩ : Fin n) - C a) ≠ 0 := fun h ↦
    zero_ne_one (by rw [h, MonomialOrder.leadingCoeff_zero] at hlcp; exact hlcp)
  have hnzq : (X (⟨q, hq⟩ : Fin n) - C b) ≠ 0 := fun h ↦
    zero_ne_one (by rw [h, MonomialOrder.leadingCoeff_zero] at hlcq; exact hlcq)
  have hdeg : _root_.MonomialOrder.degLex.degree (rawToMvPoly n (rawTwoFanPoly p q a b)) =
      rawToMonom n [p, q] := by
    rw [hmv, _root_.MonomialOrder.degLex.degree_mul hnzp hnzq, hdp, hdq, rawToMonom_pair hp hq]
  have hlc : _root_.MonomialOrder.degLex.leadingCoeff (rawToMvPoly n (rawTwoFanPoly p q a b)) =
    1 := by
    rw [hmv, _root_.MonomialOrder.degLex.leadingCoeff_mul, hlcp, hlcq, one_mul]
  have hcons : ∃ tl, rawTwoFanPoly p q a b = ([p, q], 1) :: tl := by
    cases hg : rawTwoFanPoly p q a b with
    | nil =>
      have : rawToMvPoly n (rawTwoFanPoly p q a b) = 0 := by simp [hg, rawToMvPoly_nil]
      exact absurd this (hmv ▸ mul_ne_zero hnzp hnzq)
    | cons hd tl =>
      have hwf' : RawPoly.WF n (hd :: tl) := hg ▸ hw7
      obtain ⟨_, hd_eq, hlc_eq, _⟩ := rawToMvPoly_cons_leading hwf'
      rw [← hg, hdeg] at hd_eq; rw [← hg, hlc] at hlc_eq
      have h1 : hd.1 = [p, q] := by
        have hde : rawToMonom n hd.1 = rawToMonom n [p, q] := hd_eq.symm
        rw [← monomToRaw_rawToMonom (hwf'.1 hd List.mem_cons_self).1, hde,
          monomToRaw_rawToMonom hw_pq]
      rcases hd with ⟨m0, c0⟩; dsimp at h1 hlc_eq; subst h1 hlc_eq
      exact ⟨tl, rfl⟩
  have htd : (rawToMvPoly n (rawTwoFanPoly p q a b)).totalDegree = 2 := by
    obtain ⟨tl, hge⟩ := hcons
    rw [hge]; exact (rawToMvPoly_cons_leading (hge ▸ hw7)).2.2.2.1
  exact ⟨hw7, hmv, hcons, htd⟩

/-- Specification of `rawLinePoly j r a₁ b₁ a₂ b₂` for `j < r < n`, `a₁ ≠ a₂`, `b₁ ≠ b₂`. -/
theorem rawLinePoly_spec {n j r : ℕ} (hjr : j < r) (hr : r < n)
    {a₁ b₁ a₂ b₂ : ℚ} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    RawPoly.WF n (rawLinePoly j r a₁ b₁ a₂ b₂) ∧
    rawToMvPoly n (rawLinePoly j r a₁ b₁ a₂ b₂) =
      X ⟨j, hjr.trans hr⟩ - C ((a₂ - a₁) / (b₂ - b₁)) * X ⟨r, hr⟩ -
        C (a₁ - (a₂ - a₁) / (b₂ - b₁) * b₁) ∧
    (∃ tl, rawLinePoly j r a₁ b₁ a₂ b₂ = ([j], 1) :: tl ∧
      ∀ t ∈ tl, t.1 = [r] ∨ t.1 = []) ∧
    (rawToMvPoly n (rawLinePoly j r a₁ b₁ a₂ b₂)).totalDegree = 1 ∧
    (∀ w : Fin n → ℚ,
      (w ⟨j, hjr.trans hr⟩ = a₁ ∧ w ⟨r, hr⟩ = b₁) ∨
        (w ⟨j, hjr.trans hr⟩ = a₂ ∧ w ⟨r, hr⟩ = b₂) →
      eval w (rawToMvPoly n (rawLinePoly j r a₁ b₁ a₂ b₂)) = 0) ∧
    (∀ D : Finset ℚ, a₁ ∈ D → a₂ ∈ D → b₁ ∈ D → b₂ ∈ D →
      rawToMvPoly n (rawLinePoly j r a₁ b₁ a₂ b₂) ∈ setL D n) := by
  have hj : j < n := hjr.trans hr
  let α : ℚ := (a₂ - a₁) / (b₂ - b₁)
  let β : ℚ := a₁ - α * b₁
  have hw_j : RawMonom.WF n [j] := ⟨List.pairwise_singleton _ j, by simp [hj]⟩
  have hw_r : RawMonom.WF n [r] := ⟨List.pairwise_singleton _ r, by simp [hr]⟩
  obtain ⟨hw1, hm1⟩ := rawPolyMonom_spec (n := n) hw_j 1
  obtain ⟨hw2, hm2⟩ := rawPolyMonom_spec (n := n) hw_r α
  obtain ⟨hw3, hm3⟩ := rawPolySub_spec hw1 hw2
  obtain ⟨hw4, hm4⟩ := rawPolyConst_spec n β
  obtain ⟨hw5, hm5⟩ := rawPolySub_spec hw3 hw4
  have hmv : rawToMvPoly n (rawLinePoly j r a₁ b₁ a₂ b₂) =
      X ⟨j, hj⟩ - C α * X ⟨r, hr⟩ - C β := by
    change rawToMvPoly n (rawPolySub _ _) = _
    rw [hm5, hm3, hm1, hm2, hm4]
    have hxj : monomial (rawToMonom n [j]) (1 : ℚ) = X ⟨j, hj⟩ := by
      simp [rawToMonom_singleton hj, X]
    have hxr : monomial (rawToMonom n [r]) α = C α * X ⟨r, hr⟩ := by
      simp [rawToMonom_singleton hr, X, C_mul_monomial]
    rw [hxj, hxr]
  have hα_nz : α ≠ 0 := div_ne_zero (sub_ne_zero.2 ha.symm) (sub_ne_zero.2 hb.symm)
  have hne_jr : (⟨j, hj⟩ : Fin n) ≠ ⟨r, hr⟩ := fun h ↦ ne_of_lt hjr (congrArg Fin.val h)
  have hcoeff_j : (rawToMvPoly n (rawLinePoly j r a₁ b₁ a₂ b₂)).coeff
      (rawToMonom n [j]) = 1 := by
    have hmj : rawToMonom n [j] = Finsupp.single ⟨j, hj⟩ 1 := rawToMonom_singleton hj
    have hne_s : Finsupp.single (⟨r, hr⟩ : Fin n) 1 ≠ Finsupp.single ⟨j, hj⟩ 1 :=
      fun he ↦ hne_jr.symm (Finsupp.single_left_injective one_ne_zero he)
    have hne_0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single ⟨j, hj⟩ 1 :=
      (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [hmv, hmj, coeff_sub, coeff_sub, coeff_X, coeff_C_mul, coeff_X, coeff_C,
      ite_eq_left rfl, ite_eq_right hne_s, ite_eq_right hne_0]
    ring
  have hsupp : ∀ γ ∈ (rawToMvPoly n (rawLinePoly j r a₁ b₁ a₂ b₂)).support,
      monomToRaw γ = [j] ∨ monomToRaw γ = [r] ∨ monomToRaw γ = [] := by
    intro γ hγ
    have hnz := mem_support_iff.1 hγ
    rw [hmv, coeff_sub, coeff_sub, coeff_X, coeff_C_mul, coeff_X, coeff_C] at hnz
    by_cases h1 : Finsupp.single (⟨j, hj⟩ : Fin n) 1 = γ
    · refine Or.inl ?_; rw [← h1]
      have : Finsupp.single (⟨j, hj⟩ : Fin n) 1 = rawToMonom n [j] := (rawToMonom_singleton hj).symm
      rw [this, monomToRaw_rawToMonom hw_j]
    · by_cases h2 : Finsupp.single (⟨r, hr⟩ : Fin n) 1 = γ
      · refine Or.inr (Or.inl ?_); rw [← h2]
        have : Finsupp.single (⟨r, hr⟩ : Fin n) 1 = rawToMonom n [r] :=
          (rawToMonom_singleton hr).symm
        rw [this, monomToRaw_rawToMonom hw_r]
      · by_cases h3 : (0 : Fin n →₀ ℕ) = γ
        · refine Or.inr (Or.inr ?_); rw [← h3]
          have : (0 : Fin n →₀ ℕ) = rawToMonom n [] := (rawToMonom_nil n).symm
          rw [this, monomToRaw_rawToMonom ⟨.nil, by simp⟩]
        · simp [h1, h2, h3] at hnz
  have hlt_rj : rawMonomLt [r] [j] = true := rawMonomLt_singleton hjr
  have hlt_0j : rawMonomLt [] [j] = true := rawMonomLt_of_length_lt (by simp)
  have hterms : ∀ t ∈ rawLinePoly j r a₁ b₁ a₂ b₂,
      t.1 = [j] ∨ t.1 = [r] ∨ t.1 = [] := by
    intro t ht
    obtain ⟨htwf, htnz⟩ := hw5.1 t ht
    have hc := coeff_rawToMvPoly_of_wf (p := rawLinePoly j r a₁ b₁ a₂ b₂) hw5 (rawToMonom n t.1)
    rw [monomToRaw_rawToMonom htwf] at hc
    cases hf : (rawLinePoly j r a₁ b₁ a₂ b₂).find? (fun s ↦ decide (s.1 = t.1)) with
    | none =>
      have := List.find?_eq_none.1 hf t ht; simp at this
    | some s =>
      rw [hf] at hc; dsimp only at hc
      have hsm := List.mem_of_find?_eq_some hf
      have hse : s.1 = t.1 := of_decide_eq_true
        (List.find?_some (p := fun u : RawMonom × ℚ ↦ decide (u.1 = t.1)) hf)
      have hsnz : s.2 ≠ 0 := (hw5.1 s hsm).2
      have hmem := hsupp _ (mem_support_iff.2 (hc.symm ▸ hsnz))
      rwa [monomToRaw_rawToMonom htwf] at hmem
  have hj_mem : ([j], (1 : ℚ)) ∈ rawLinePoly j r a₁ b₁ a₂ b₂ := by
    have hc := coeff_rawToMvPoly_of_wf (p := rawLinePoly j r a₁ b₁ a₂ b₂) hw5 (rawToMonom n [j])
    rw [hcoeff_j, monomToRaw_rawToMonom hw_j] at hc
    cases hf : (rawLinePoly j r a₁ b₁ a₂ b₂).find? (fun s ↦ decide (s.1 = [j])) with
    | none => rw [hf] at hc; exact absurd hc one_ne_zero
    | some s =>
      rw [hf] at hc; dsimp only at hc
      have hsm := List.mem_of_find?_eq_some hf
      have hse : s.1 = [j] := of_decide_eq_true
        (List.find?_some (p := fun u : RawMonom × ℚ ↦ decide (u.1 = [j])) hf)
      rcases s with ⟨sm, sq⟩; dsimp at hse hc; subst hse hc; exact hsm
  have hcons : ∃ tl, rawLinePoly j r a₁ b₁ a₂ b₂ = ([j], 1) :: tl ∧
      ∀ t ∈ tl, t.1 = [r] ∨ t.1 = [] := by
    cases hg : rawLinePoly j r a₁ b₁ a₂ b₂ with
    | nil => rw [hg] at hj_mem; cases hj_mem
    | cons hd tl =>
      have hwf_c : RawPoly.WF n (hd :: tl) := hg ▸ hw5
      have hpw := List.pairwise_cons.1 hwf_c.2
      rcases List.mem_cons.1 (hg ▸ hj_mem) with rfl | htl
      · refine ⟨tl, rfl, fun t ht ↦ ?_⟩
        rcases hterms t (hg ▸ List.mem_cons_of_mem _ ht) with he | hrest
        · have hlt := hpw.1 t ht; rw [he, rawMonomLt_irrefl] at hlt; cases hlt
        · exact hrest
      · have hlt := hpw.1 ([j], 1) htl
        rcases hterms hd (hg ▸ List.mem_cons_self) with he | he | he
        · dsimp only at hlt; rw [he, rawMonomLt_irrefl] at hlt; cases hlt
        · dsimp only at hlt; rw [he] at hlt
          have := rawMonomLt_trans hlt hlt_rj; rw [rawMonomLt_irrefl] at this; cases this
        · dsimp only at hlt; rw [he] at hlt
          have := rawMonomLt_trans hlt hlt_0j; rw [rawMonomLt_irrefl] at this; cases this
  obtain ⟨tl, hge, htl⟩ := hcons
  have htd : (rawToMvPoly n (rawLinePoly j r a₁ b₁ a₂ b₂)).totalDegree = 1 := by
    have hwf' : RawPoly.WF n (([j], (1 : ℚ)) :: tl) := hge ▸ hw5
    rw [hge]; exact (rawToMvPoly_cons_leading hwf').2.2.2.1
  have hb_sub : b₂ - b₁ ≠ 0 := sub_ne_zero.2 hb.symm
  have ha1_eq : a₁ = α * b₁ + β := by simp [β]
  have ha2_eq : a₂ = α * b₂ + β := by
    dsimp only [β, α]
    have : (a₂ - a₁) / (b₂ - b₁) * b₂ + (a₁ - (a₂ - a₁) / (b₂ - b₁) * b₁) =
        a₁ + (a₂ - a₁) / (b₂ - b₁) * (b₂ - b₁) := by ring
    rw [this, div_mul_cancel₀ _ hb_sub]; ring
  refine ⟨hw5, hmv, ⟨tl, hge, htl⟩, htd, fun w hw ↦ ?_, fun D h1 h2 h3 h4 ↦ ?_⟩
  · rw [hmv, map_sub, map_sub, map_mul, eval_X, eval_X, eval_C, eval_C]
    rcases hw with ⟨hwj, hwr⟩ | ⟨hwj, hwr⟩
    · rw [hwj, hwr, ha1_eq]; ring
    · rw [hwj, hwr, ha2_eq]; ring
  · rw [mem_setL_iff]
    exact ⟨⟨j, hj⟩, ⟨r, hr⟩, α, β, hjr, hα_nz,
      ⟨a₁, a₂, b₁, b₂, h1, h2, h3, h4, ha, hb, ha1_eq, ha2_eq⟩, hmv⟩

/-- Specification of `[([j], 1), ([r], -1)]` for `j < r < n`. -/
theorem rawEqSubPoly_spec {n j r : ℕ} (hjr : j < r) (hr : r < n) :
    RawPoly.WF n [([j], (1 : ℚ)), ([r], (-1 : ℚ))] ∧
    rawToMvPoly n [([j], (1 : ℚ)), ([r], (-1 : ℚ))] = X ⟨j, hjr.trans hr⟩ - X ⟨r, hr⟩ ∧
    (rawToMvPoly n [([j], (1 : ℚ)), ([r], (-1 : ℚ))]).totalDegree = 1 := by
  have hj : j < n := hjr.trans hr
  let g : RawPoly := [([j], (1 : ℚ)), ([r], (-1 : ℚ))]
  change RawPoly.WF n g ∧ rawToMvPoly n g = X ⟨j, hj⟩ - X ⟨r, hr⟩ ∧
    (rawToMvPoly n g).totalDegree = 1
  have hw_j : RawMonom.WF n [j] := ⟨List.pairwise_singleton _ j, by simp [hj]⟩
  have hw_r : RawMonom.WF n [r] := ⟨List.pairwise_singleton _ r, by simp [hr]⟩
  have hwf : RawPoly.WF n g := ⟨fun t ht ↦ by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨hw_j, one_ne_zero⟩
      · rw [List.mem_singleton.1 ht]; exact ⟨hw_r, by norm_num⟩,
    List.pairwise_cons.2 ⟨fun t ht ↦ by
      rw [List.mem_singleton.1 ht]
      exact rawMonomLt_singleton hjr, List.pairwise_singleton _ _⟩⟩
  have hmv : rawToMvPoly n g = X ⟨j, hj⟩ - X ⟨r, hr⟩ := by
    simp [g, rawToMvPoly_cons, rawToMvPoly_nil, rawToMonom_singleton hj,
      rawToMonom_singleton hr, X, sub_eq_add_neg, ← map_neg]
  have htd : (rawToMvPoly n g).totalDegree = 1 := (rawToMvPoly_cons_leading hwf).2.2.2.1
  exact ⟨hwf, hmv, htd⟩

end RawGenSpecs

/-! ### CPC class Gröbner basis specification & Lemma 4.3 (`lem:GB of I_CPC_i`) -/

section CPCGroebner

/-- Restrict a monomial `γ : Fin n →₀ ℕ` to an ascending list `Y : List ℕ`
(`emb : Fin r → Fin n`). -/
noncomputable def restrictMonom {n : ℕ} (Y : List ℕ) (γ : Fin n →₀ ℕ) : Fin Y.length →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦
    if h : Y[i.1] < n then γ ⟨Y[i.1], h⟩ else 0

/-- Basic properties of `restrictMonom` along a strictly ascending list `Y` with
`∀ y ∈ Y, y < n`. -/
theorem restrictMonom_spec {n : ℕ} {Y : List ℕ} (hY_sort : Y.Pairwise (· < ·))
    (hY_lt : ∀ y ∈ Y, y < n) :
    Function.Injective (fun i : Fin Y.length ↦ (⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩ : Fin n)) ∧
    (∀ (γ : Fin n →₀ ℕ) (i : Fin Y.length),
      restrictMonom Y γ i = γ ⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩) ∧
    (∀ (α : Fin Y.length →₀ ℕ) (γ : Fin n →₀ ℕ),
      α.mapDomain (fun i : Fin Y.length ↦ (⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩ : Fin n)) ≤ γ ↔
        α ≤ restrictMonom Y γ) ∧
    (∀ (α : Fin Y.length →₀ ℕ),
      restrictMonom Y
        (α.mapDomain (fun i : Fin Y.length ↦ (⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩ : Fin n))) =
        α) ∧
    (∀ (γ : Fin n →₀ ℕ),
      (restrictMonom Y γ).mapDomain
        (fun i : Fin Y.length ↦ (⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩ : Fin n)) ≤ γ) ∧
    (∀ (γ : Fin n →₀ ℕ), (∀ p ∈ γ.support, p.1 ∈ Y) →
      (restrictMonom Y γ).mapDomain
        (fun i : Fin Y.length ↦ (⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩ : Fin n)) = γ) := by
  set r := Y.length
  let emb : Fin r → Fin n := fun i ↦ ⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩
  have hinj : Function.Injective emb :=
    (StrictMono.injective fun i j hij ↦
      List.pairwise_iff_getElem.1 hY_sort i.1 j.1 i.2 j.2 hij)
  have happ : ∀ (γ : Fin n →₀ ℕ) (i : Fin r), restrictMonom Y γ i = γ (emb i) := fun γ i ↦ by
    simp [restrictMonom, emb, hY_lt _ (List.getElem_mem i.2)]
  have hle_iff : ∀ (α : Fin r →₀ ℕ) (γ : Fin n →₀ ℕ),
      α.mapDomain emb ≤ γ ↔ α ≤ restrictMonom Y γ := fun α γ ↦ by
    refine ⟨fun h i ↦ ?_, fun h p ↦ ?_⟩
    · rw [happ]
      have hma : α.mapDomain emb (emb i) = α i := Finsupp.mapDomain_apply_of_injective hinj α i
      rw [← hma]; exact h (emb i)
    · by_cases hp : p ∈ Set.range emb
      · obtain ⟨i, rfl⟩ := hp
        have hma : α.mapDomain emb (emb i) = α i := Finsupp.mapDomain_apply_of_injective hinj α i
        rw [hma, ← happ]; exact h i
      · rw [Finsupp.mapDomain_of_notMem_range α p hp]; exact Nat.zero_le _
  refine ⟨hinj, happ, hle_iff, fun α ↦ ?_, fun γ ↦ (hle_iff _ γ).2 le_rfl, fun γ hsupp ↦ ?_⟩
  · ext i; rw [happ]; exact Finsupp.mapDomain_apply_of_injective hinj α i
  · ext p
    by_cases hp : p ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := hp
      rw [show (restrictMonom Y γ).mapDomain emb (emb i) = restrictMonom Y γ i from
        Finsupp.mapDomain_apply_of_injective hinj _ i, happ]
    · rw [Finsupp.mapDomain_of_notMem_range _ p hp]
      by_contra hnz
      have hy : p.1 ∈ Y := hsupp p (Finsupp.mem_support_iff.2 (Ne.symm hnz))
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem hy
      exact hp ⟨⟨i, hi⟩, Fin.ext he⟩

private theorem cpc_rem_eq_zero {D : Finset ℚ} {Γ : Language D} (C : Instance Γ)
    {Y xi : List ℕ} (hY_sort : Y.Pairwise (· < ·))
    (hY_xi : ∀ y ∈ Y, y ∈ xi) (hY_lt : ∀ y ∈ Y, y < C.numVars)
    {Xi : Finset (Fin C.numVars)} (hmem_Xi : ∀ p : Fin C.numVars, p ∈ Xi ↔ p.1 ∈ xi)
    {locB : List RawMonom}
    (hB_lin : ∀ P : MvPolynomial (Fin Y.length) ℚ, (∀ α ∈ P.support, monomToRaw α ∈ locB) →
      (∀ φ ∈ C.solutions,
        eval (fun i : Fin Y.length ↦ (φ ⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩ : ℚ)) P = 0) →
      P = 0)
    {rem : MvPolynomial (Fin C.numVars) ℚ} (hrem_mem : rem ∈ cpcClassIdeal C Xi)
    (hrem_supp : ∀ γ ∈ rem.support,
      (∀ p ∈ γ.support, p.1 ∈ xi → p.1 ∈ Y) ∧ monomToRaw (restrictMonom Y γ) ∈ locB) :
    rem = 0 := by
  let n := C.numVars
  let r := Y.length
  let emb : Fin r → Fin n := fun i ↦ ⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩
  obtain ⟨hemb_inj, hrest_app, _, _, hrest_map_le, _⟩ := restrictMonom_spec hY_sort hY_lt
  by_contra hrem_nz
  obtain ⟨γ₀, hγ₀⟩ := support_nonempty.2 hrem_nz
  let outM : (Fin n →₀ ℕ) → (Fin n →₀ ℕ) := fun γ ↦ γ - (restrictMonom Y γ).mapDomain emb
  set δ₀ := outM γ₀
  have hsplit : ∀ γ ∈ rem.support,
      outM γ + (restrictMonom Y γ).mapDomain emb = γ ∧
      (∀ p ∈ (outM γ).support, p.1 ∉ xi) := by
    intro γ hγ
    have hle := hrest_map_le γ
    refine ⟨by
        ext p; dsimp only [outM, Finsupp.add_apply, Finsupp.tsub_apply]
        exact Nat.sub_add_cancel (hle p),
      fun p hp hpxi ↦ ?_⟩
    have hpY : p.1 ∈ Y := (hrem_supp γ hγ).1 p
      (Finsupp.mem_support_iff.2 fun h0 ↦
        Finsupp.mem_support_iff.1 hp (by simp [outM, h0])) hpxi
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hpY
    have hpe : p = emb ⟨i, hi⟩ := Fin.ext he.symm
    apply Finsupp.mem_support_iff.1 hp
    have hma : (restrictMonom Y γ).mapDomain emb (emb ⟨i, hi⟩) = restrictMonom Y γ ⟨i, hi⟩ :=
      Finsupp.mapDomain_apply_of_injective hemb_inj _ _
    simp only [outM, hpe, Finsupp.tsub_apply, hma, hrest_app]
    exact Nat.sub_self _
  let Q : MvPolynomial (Fin r) ℚ :=
    ∑ γ ∈ rem.support.filter (fun γ ↦ outM γ = δ₀),
      monomial (restrictMonom Y γ) (rem.coeff γ)
  have hQ_supp : ∀ α ∈ Q.support, monomToRaw α ∈ locB := fun α hα ↦ by
    have hnz := mem_support_iff.1 hα
    rw [coeff_sum] at hnz
    obtain ⟨γ, hγf, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    rw [coeff_monomial] at hc; split_ifs at hc with he
    · exact he ▸ (hrem_supp γ (Finset.mem_filter.1 hγf).1).2
    · exact absurd rfl hc
  have hQ_ev : ∀ φ ∈ C.solutions, eval (fun i ↦ (φ (emb i) : ℚ)) Q = 0 := fun φ hφ ↦ by
    let gSub : Fin n → MvPolynomial (Fin n) ℚ :=
      fun p ↦ if p ∈ Xi then MvPolynomial.C (φ p : ℚ) else X p
    let Rpoly : MvPolynomial (Fin n) ℚ := eval₂ MvPolynomial.C gSub rem
    have hR_zero : Rpoly = 0 := by
      apply MvPolynomial.funext; intro u
      rw [map_zero]
      have hev : eval u Rpoly = eval (fun p : Fin n ↦ if p ∈ Xi then (φ p : ℚ) else u p) rem := by
        dsimp only [Rpoly, eval]
        rw [eval₂_comp_left]
        congr 1
        · ext q; simp
        · ext p; dsimp only [Function.comp_apply, gSub]
          by_cases hp : p ∈ Xi <;> simp [hp]
      rw [hev]
      exact hrem_mem _ ⟨φ, hφ, fun p hp ↦ by simp [hp]⟩
    have hcoeff0 : Rpoly.coeff δ₀ = 0 := by simp [hR_zero]
    have hR_expand : Rpoly = ∑ γ ∈ rem.support,
        MvPolynomial.C
          (rem.coeff γ * ∏ i : Fin r, (φ (emb i) : ℚ) ^ (restrictMonom Y γ i)) *
          monomial (outM γ) 1 := by
      conv_lhs => rw [show Rpoly = eval₂ MvPolynomial.C gSub rem from rfl, rem.as_sum]
      rw [eval₂_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      obtain ⟨hsp_eq, hout_disj⟩ := hsplit γ hγ
      rw [eval₂_monomial, ← hsp_eq,
        Finsupp.prod_add_index' (by simp) (by intros; apply pow_add)]
      have h1 : (outM γ).prod (fun p e ↦ gSub p ^ e) = monomial (outM γ) 1 := by
        have : (outM γ).prod (fun p e ↦ gSub p ^ e) =
            (outM γ).prod (fun p e ↦ (X p : MvPolynomial (Fin n) ℚ) ^ e) :=
          Finset.prod_congr rfl fun p hp ↦ by
            have hnot : p ∉ Xi := fun hm ↦ hout_disj p hp ((hmem_Xi p).1 hm)
            simp [gSub, hnot]
        rw [this, monomial_eq, map_one, one_mul]
      have h2 : ((restrictMonom Y γ).mapDomain emb).prod (fun p e ↦ gSub p ^ e) =
          MvPolynomial.C (∏ i : Fin r, (φ (emb i) : ℚ) ^ restrictMonom Y γ i) := by
        rw [Finsupp.prod_mapDomain_index_inj hemb_inj]
        have : (restrictMonom Y γ).prod (fun i e ↦ gSub (emb i) ^ e) =
            (restrictMonom Y γ).prod (fun i e ↦ MvPolynomial.C ((φ (emb i) : ℚ) ^ e)) :=
          Finset.prod_congr rfl fun i _ ↦ by
            have hm : emb i ∈ Xi := (hmem_Xi _).2 (hY_xi _ (List.getElem_mem i.2))
            simp [gSub, hm, map_pow]
        rw [this, Finsupp.prod, ← map_prod]
        congr 1
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [Finsupp.notMem_support_iff.1 hi, pow_zero]
      rw [h1, h2, hsp_eq, map_mul]; ring
    rw [hR_expand, coeff_sum] at hcoeff0
    simp only [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter] at hcoeff0
    have hQ_val : eval (fun i ↦ (φ (emb i) : ℚ)) Q =
        ∑ γ ∈ rem.support.filter (fun γ ↦ outM γ = δ₀),
          rem.coeff γ * ∏ i : Fin r, (φ (emb i) : ℚ) ^ restrictMonom Y γ i := by
      simp only [Q, map_sum, eval_monomial, Finsupp.prod]
      refine Finset.sum_congr rfl fun γ _ ↦ congrArg (rem.coeff γ * ·) ?_
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [Finsupp.notMem_support_iff.1 hi, pow_zero]
    rw [hQ_val, hcoeff0]
  have hQ0 : Q = 0 := hB_lin Q hQ_supp hQ_ev
  have hc0 : Q.coeff (restrictMonom Y γ₀) = 0 := by simp [hQ0]
  simp only [Q, coeff_sum, coeff_monomial] at hc0
  rw [Finset.sum_eq_single γ₀] at hc0
  · simp only [↓reduceIte] at hc0; exact mem_support_iff.1 hγ₀ hc0
  · intro γ hγf hne
    rw [ite_eq_right]; intro hreq
    obtain ⟨hγs, hout_eq⟩ := Finset.mem_filter.1 hγf
    exact hne (by rw [← (hsplit γ hγs).1, hout_eq, hreq, (hsplit γ₀ hγ₀).1])
  · intro hnot; exact False.elim (hnot (Finset.mem_filter.2 ⟨hγ₀, rfl⟩))

/-- Variable subset `X_i : Finset (Fin C.numVars)` corresponding to raw CPC class `xi`. -/
abbrev cpcClassVarSet (n : ℕ) (xi : List ℕ) : Finset (Fin n) :=
  (xi.filterMap fun p ↦ if h : p < n then some ⟨p, h⟩ else none).toFinset

/-- Representative column points `pts` projected to `Y` for raw CPC class `xi`. -/
@[expose] noncomputable def cpcClassPts (D : Finset ℚ) {Γ : Language D} (C : Instance Γ)
    (xi : List ℕ) : List (List ℚ) :=
  (cpcIdxPts C.numVars D.card (pcNet D C) xi
      (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2).map
    fun row ↦ row.map fun a ↦ (domList D).getD a 0

/-- Full specification of `cpcClassRawGB D n net xi` for a single CPC class `xi`. -/
theorem cpcClassRawGB_spec {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (C : Instance Γ)
    (hne_b : netHasEmptyDom C.numVars D.card (pcNet D C) = false)
    {xi : List ℕ}
    (hxi_mem : xi ∈ cpcRawClasses C.numVars D.card (pcNet D C)) :
    (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2 ≠ [] ∧
    (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.Pairwise (· < ·) ∧
    (∀ y ∈ (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2, y ∈ xi ∧ y < C.numVars) ∧
    (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length ≤ D.card.factorial ∧
    (∀ p ∈ xi, p < C.numVars) ∧
    (∀ p ∈ xi, p ∈ (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2 ∨
      ∃ r' ∈ (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2,
        (p, r') ∈ (cpcColumnSplit C.numVars D.card (pcNet D C) xi).1 ∧ p < r' ∧
        ∀ (hpn : p < C.numVars) (hrn : r' < C.numVars), ∀ φ ∈ C.solutions,
          φ ⟨p, hpn⟩ = φ ⟨r', hrn⟩) ∧
    cpcFGLMLookup D ((cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length,
        cpcIdxPts C.numVars D.card (pcNet D C) xi
          (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2) =
      (fglmRun (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length
        (cpcClassPts D C xi)).1 ∧
    (∀ g ∈ cpcClassRawGB D C.numVars (pcNet D C) xi,
      RawPoly.WF C.numVars g ∧ (∃ q tl, g = (q, 1) :: tl ∧ 1 ≤ q.length ∧ q.length ≤ D.card) ∧
      rawToMvPoly C.numVars g ∈ cpcClassIdeal C (cpcClassVarSet C.numVars xi) ∧
      rawToMvPoly C.numVars g ∈ C.combinatorialIdeal ∧
      (rawToMvPoly C.numVars g).vars ⊆ cpcClassVarSet C.numVars xi ∧
      (rawToMvPoly C.numVars g).totalDegree ≤ D.card) ∧
    [] ∈ (fglmRun (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length
      (cpcClassPts D C xi)).2 ∧
    (∀ γ : Fin C.numVars →₀ ℕ,
      (∀ g ∈ (fglmRun (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length
          (cpcClassPts D C xi)).1,
        ¬ rawToMonom C.numVars (embedRawMonom
          (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2 (g.headD ([], 0)).1) ≤ γ) →
      monomToRaw (restrictMonom (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2 γ) ∈
        (fglmRun (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length
          (cpcClassPts D C xi)).2) ∧
    (∀ P : MvPolynomial (Fin (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length) ℚ,
      (∀ α ∈ P.support, monomToRaw α ∈
        (fglmRun (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length
          (cpcClassPts D C xi)).2) →
      (∀ φ ∈ C.solutions,
        eval (fun i : Fin (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2.length ↦
          if h : (cpcColumnSplit C.numVars D.card (pcNet D C) xi).2[i.1] < C.numVars then
            (φ ⟨(cpcColumnSplit C.numVars D.card (pcNet D C) xi).2[i.1], h⟩ : ℚ)
          else 0) P = 0) →
      P = 0) ∧
    _root_.MonomialOrder.degLex.IsGroebnerBasis
      ((((cpcClassRawGB D C.numVars (pcNet D C) xi).map
          (rawToMvPoly C.numVars)).toFinset : Finset (MvPolynomial (Fin C.numVars) ℚ)) :
        Set (MvPolynomial (Fin C.numVars) ℚ))
      (cpcClassIdeal C (cpcClassVarSet C.numVars xi)) := by
  set n := C.numVars; set m := D.card
  set net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    simp [n, hn0, cpcRawClasses_zero] at hxi_mem
  obtain ⟨_, _, hnemp⟩ := stabilizePC_exact hΓ C (Or.inl hn1)
  obtain ⟨_, hpc, hdom_eq, hrel_eq, hsol⟩ := hnemp hne_b
  have hdom_ne : ∀ q : Fin n, (netDom n net q).Nonempty := fun q ↦ (hdom_eq q).1
  obtain ⟨hcl_wf, _, _, hcl_iff⟩ := buildPermClasses_spec 3 0 hpc hdom_ne
  obtain ⟨hxi_ne, hxi_sort, hxi_in⟩ := hcl_wf xi hxi_mem
  have hxi_lt : ∀ p ∈ xi, p < n := fun p hp ↦ (hxi_in p hp).1
  have hxi_perm : ∀ (p : ℕ) (hp : p ∈ xi) (q : ℕ) (hq : q ∈ xi),
      IsPermutationBinaryRel (netRel (D := D) n net ⟨p, hxi_lt p hp⟩ ⟨q, hxi_lt q hq⟩) :=
    fun p hp q hq ↦ (netIsPerm_iff hpc hdom_ne ⟨p, hxi_lt p hp⟩ ⟨q, hxi_lt q hq⟩).1
      ((hcl_iff xi hxi_mem p hp ⟨q, hxi_lt q hq⟩).1 hq)
  obtain ⟨hY_ne, hY_sort, hY_xi, hY_len, _, hsubs_compl, hsubs_spec, hid_iff, _⟩ :=
    cpcColumnSplit_card_le_factorial hpc hxi_ne hxi_sort hxi_lt hxi_perm
  set subs := (cpcColumnSplit n m net xi).1
  set Y := (cpcColumnSplit n m net xi).2
  set r := Y.length
  have hY_lt : ∀ y ∈ Y, y < n := fun y hy ↦ hxi_lt y (hY_xi y hy)
  let emb : Fin r → Fin n := fun i ↦ ⟨Y[i.1], hY_lt _ (List.getElem_mem i.2)⟩
  obtain ⟨hemb_mon, _, hemb_poly⟩ := embedRawPoly_spec hY_sort hY_lt
  obtain ⟨hemb_inj, hrest_app, hrest_le, _, _, _⟩ := restrictMonom_spec hY_sort hY_lt
  -- Analyze `idxPts` and `pts`!
  set p₀ := xi.headD 0
  have hp₀_eq : p₀ = xi.head hxi_ne := by cases xi with | nil => contradiction | cons _ _ => rfl
  have hp₀_xi : p₀ ∈ xi := hp₀_eq ▸ List.head_mem hxi_ne
  have hp₀_lt : p₀ < n := hxi_lt p₀ hp₀_xi
  set fp₀ : Fin n := ⟨p₀, hp₀_lt⟩
  set sp₀ := netDomIndices n m net p₀
  have hsp₀_sz : 3 ≤ sp₀.length := (hxi_in p₀ hp₀_xi).2.1
  have hsp₀_le : sp₀.length ≤ m := by
    have hnd : sp₀.Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    calc sp₀.toFinset.card ≤ (Finset.range m).card := Finset.card_le_card fun a ha ↦
          Finset.mem_range.2 (List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 ha)).1)
      _ = m := Finset.card_range m
  set idxPts := cpcIdxPts n m net xi Y
  have hidx_len : idxPts.length = sp₀.length := List.length_map _
  have hidx_rows : ∀ row ∈ idxPts, row.length = r ∧ ∀ b ∈ row, b < m := by
    intro row hrow
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow
    obtain ⟨ham, hda⟩ := (mem_netDomIndices_iff fp₀ a).1 ha
    refine ⟨List.length_map _, fun b hb ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    obtain ⟨hbm, _, _⟩ := netPermPartner_spec hpc fp₀ ⟨y, hY_lt y hy⟩ ham hda
    exact hbm
  have hlookup : cpcFGLMLookup D (r, idxPts) = (fglmOnIdxPts D (r, idxPts)).1 :=
    (cpcFGLMLookup_spec D).2 r idxPts hY_len (hidx_len.trans_le hsp₀_le) hidx_rows
  set pts := idxPts.map fun row ↦ row.map fun a ↦ (domList D).getD a 0
  have hpts_ne : pts ≠ [] := by
    intro h0
    have hl : pts.length = 0 := by simp [h0]
    rw [List.length_map, hidx_len] at hl; omega
  -- Exact identification of `{listToPoint r pt | pt ∈ pts}` with `{(φ ∘ emb : Fin r → ℚ) | φ ∈
  -- Sol}`!
  set Sloc : Set (Fin r → ℚ) := {listToPoint r pt | pt ∈ pts}
  have hpt_of_dom : ∀ (a : ℕ) (ha : a ∈ sp₀),
      let row := (Y.map fun y ↦ netPermPartner n m net p₀ y a).map fun b ↦ (domList D).getD b 0
      row ∈ pts ∧ ∀ i : Fin r, ∀ φ ∈ C.solutions,
        (domToIdx (φ fp₀)).1 = a → listToPoint r row i = (φ (emb i) : ℚ) := by
    intro a ha row
    have hrm : row ∈ pts := List.mem_map.2 ⟨_, List.mem_map_of_mem ha, rfl⟩
    obtain ⟨ham, hda⟩ := (mem_netDomIndices_iff fp₀ a).1 ha
    refine ⟨hrm, fun i φ hφ hφa ↦ ?_⟩
    have hy_xi : Y[i.1] ∈ xi := hY_xi _ (List.getElem_mem i.2)
    obtain ⟨hbm, _, hrel_b⟩ := netPermPartner_spec hpc fp₀ (emb i) ham hda
    have hx_eq : φ fp₀ = idxToDom ⟨a, ham⟩ := by
      rw [← idxToDom_domToIdx (φ fp₀)]; congr 1; exact Fin.ext hφa
    have hrel_φ : (idxToDom ⟨a, ham⟩, φ (emb i)) ∈ netRel n net fp₀ (emb i) :=
      hx_eq ▸ (hsol φ).1 hφ fp₀ (emb i)
    have hpartner_eq : idxToDom ⟨_, hbm⟩ = φ (emb i) :=
      (hxi_perm p₀ hp₀_xi Y[i.1] hy_xi).1 _ _ _ hrel_b hrel_φ
    simp only [listToPoint_apply, row, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem i.2, Option.map_some, Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, domList_getD_eq hbm, hpartner_eq]
  have hSloc_eq : Sloc = {v : Fin r →
    ℚ | ∃ φ ∈ C.solutions, ∀ i : Fin r, v i = (φ (emb i) : ℚ)} := by
    ext v; constructor
    · rintro ⟨pt, hpt, rfl⟩
      obtain ⟨row0, hrow0, rfl⟩ := List.mem_map.1 hpt
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hrow0
      obtain ⟨ham, hda⟩ := (mem_netDomIndices_iff fp₀ a).1 ha
      rw [(hdom_eq fp₀).2] at hda
      obtain ⟨φ, hφ, hφ_eq⟩ := hda
      have hφa : (domToIdx (φ fp₀)).1 = a := by rw [hφ_eq, domToIdx_idxToDom]
      exact ⟨φ, hφ, fun i ↦ (hpt_of_dom a ha).2 i φ hφ hφa⟩
    · rintro ⟨φ, hφ, hv⟩
      set a := (domToIdx (φ fp₀)).1
      have ha : a ∈ sp₀ := (mem_netDomIndices_iff fp₀ a).2
        ⟨(domToIdx (φ fp₀)).2, by rw [idxToDom_domToIdx]; exact (hsol φ).1 hφ fp₀ fp₀⟩
      obtain ⟨hrm, hev⟩ := hpt_of_dom a ha
      exact ⟨_, hrm, funext fun i ↦ (hev i φ hφ rfl).trans (hv i).symm⟩
  -- Apply `fglmRun_spec`!
  obtain ⟨hloc_red, hloc_G, hloc_nil, _, _, hloc_B_iff, hloc_lin⟩ :=
    fglmRun_spec r hpts_ne
  set locG := (fglmRun r pts).1
  set locB := (fglmRun r pts).2
  set Xi : Finset (Fin n) :=
    (xi.filterMap fun p ↦ if h : p < n then some ⟨p, h⟩ else none).toFinset
  have hmem_Xi : ∀ p : Fin n, p ∈ Xi ↔ p.1 ∈ xi := fun p ↦ by
    simp only [Xi, List.mem_toFinset, List.mem_filterMap]
    refine ⟨fun ⟨q, hq, he⟩ ↦ by split_ifs at he; cases he; exact hq,
      fun hp ↦ ⟨p.1, hp, by simp [p.2]⟩⟩
  have hpts_cnt : pts.length ≤ m := by rw [List.length_map, hidx_len]; exact hsp₀_le
  -- Check part 1: partition of `xi` into `Y` and `subs`!
  have hpart_xi : ∀ p ∈ xi, p ∈ Y ∨ ∃ r' ∈ Y, (p, r') ∈ subs ∧ p < r' ∧
      ∀ (hpn : p < n) (hrn : r' < n), ∀ φ ∈ C.solutions, φ ⟨p, hpn⟩ = φ ⟨r', hrn⟩ := by
    intro p hp
    by_cases hpY : p ∈ Y
    · exact Or.inl hpY
    · refine Or.inr ?_
      have hps : p ∈ subs.map Prod.fst := by
        by_contra hnot; exact hpY ((hsubs_compl p hp).2 hnot)
      obtain ⟨⟨p', r'⟩, hjr, hpe⟩ := List.mem_map.1 hps
      dsimp at hpe; subst hpe
      obtain ⟨_, hr'Y, hlt_pr, hid_pr⟩ := hsubs_spec (p', r') hjr
      refine ⟨r', hr'Y, hjr, hlt_pr, fun hpn hrn φ hφ ↦ ?_⟩
      exact (((hid_iff ⟨p', hpn⟩ ⟨r', hrn⟩).1 hid_pr _ _).1
        ((hsol φ).1 hφ _ _)).2
  -- Check part 2: every `g ∈ cpcClassRawGB D n net xi`!
  have hrawG_all : ∀ g ∈ cpcClassRawGB D n net xi,
      RawPoly.WF n g ∧ (∃ q tl, g = (q, 1) :: tl ∧ 1 ≤ q.length ∧ q.length ≤ m) ∧
      rawToMvPoly n g ∈ cpcClassIdeal C Xi ∧
      rawToMvPoly n g ∈ C.combinatorialIdeal ∧
      (rawToMvPoly n g).vars ⊆ Xi ∧
      (rawToMvPoly n g).totalDegree ≤ m := by
    intro g hg
    rw [cpcClassRawGB_eq_append] at hg
    change g ∈ (cpcFGLMLookup D (r, idxPts)).map (embedRawPoly Y) ++
      subs.map (fun jr ↦ [([jr.1], (1 : ℚ)), ([jr.2], (-1 : ℚ))]) at hg
    rw [hlookup] at hg
    have hvan_imp_comb : ∀ f : MvPolynomial (Fin n) ℚ,
        f ∈ cpcClassIdeal C Xi → f ∈ C.combinatorialIdeal := fun f hf ↦ by
      rw [Instance.mem_combinatorialIdeal_iff]
      intro φ hφ; exact hf (fun i ↦ (φ i : ℚ)) ⟨φ, hφ, fun _ _ ↦ rfl⟩
    rcases List.mem_append.1 hg with hemb | hlin
    · obtain ⟨gl, hgl, rfl⟩ := List.mem_map.1 hemb
      obtain ⟨hgl_wf, ql, tll, rfl, hql_pos, hql_le, hgl_van, _⟩ := hloc_G gl hgl
      obtain ⟨hg_wf, hg_mv⟩ := hemb_poly _ hgl_wf
      have hqw : RawMonom.WF r ql := (hgl_wf.1 (ql, 1) List.mem_cons_self).1
      have hlen_eq : (embedRawMonom Y ql).length = ql.length := (hemb_mon ql hqw).2.1
      have hvan_Xi : rawToMvPoly n (embedRawPoly Y ((ql, 1) :: tll)) ∈ cpcClassIdeal C Xi := by
        intro w ⟨φ, hφ, hw⟩
        change eval w _ = 0
        rw [hg_mv, eval_rename]
        have hcomp : w ∘ emb = fun i : Fin r ↦ (φ (emb i) : ℚ) := funext fun i ↦
          hw (emb i) ((hmem_Xi _).2 (hY_xi _ (List.getElem_mem i.2)))
        rw [hcomp]
        have hfm : (fun i : Fin r ↦ (φ (emb i) : ℚ)) ∈ Sloc := by
          rw [hSloc_eq]; exact ⟨φ, hφ, fun _ ↦ rfl⟩
        exact hgl_van _ hfm
      have hvars : (rawToMvPoly n (embedRawPoly Y ((ql, 1) :: tll))).vars ⊆ Xi := by
        rw [hg_mv]
        intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (vars_rename emb _ hp)
        exact (hmem_Xi _).2 (hY_xi _ (List.getElem_mem i.2))
      have htd : (rawToMvPoly n (embedRawPoly Y ((ql, 1) :: tll))).totalDegree ≤ m := by
        have hgw' : RawPoly.WF n ((embedRawMonom Y ql, 1) :: embedRawPoly Y tll) := hg_wf
        have hteq : (rawToMvPoly n ((embedRawMonom Y ql, 1) :: embedRawPoly Y tll)).totalDegree =
            (embedRawMonom Y ql).length := (rawToMvPoly_cons_leading hgw').2.2.2.1
        change (rawToMvPoly n ((embedRawMonom Y ql, 1) :: embedRawPoly Y tll)).totalDegree ≤ m
        rw [hteq, hlen_eq]; exact hql_le.trans hpts_cnt
      exact ⟨hg_wf, ⟨embedRawMonom Y ql, embedRawPoly Y tll, rfl,
          hlen_eq ▸ hql_pos, hlen_eq ▸ (hql_le.trans hpts_cnt)⟩,
        hvan_Xi, hvan_imp_comb _ hvan_Xi, hvars, htd⟩
    · obtain ⟨⟨j, r'⟩, hjr, rfl⟩ := List.mem_map.1 hlin
      obtain ⟨hj_xi, hr'_Y, hj_lt, hid_jr⟩ := hsubs_spec (j, r') hjr
      have hr'_lt : r' < n := hY_lt r' hr'_Y
      have hj_n : j < n := hj_lt.trans hr'_lt
      obtain ⟨hg_wf, hg_mv, hg_td⟩ := rawEqSubPoly_spec hj_lt hr'_lt
      have hvan_Xi : rawToMvPoly n [([j], (1 : ℚ)), ([r'], (-1 : ℚ))] ∈ cpcClassIdeal C Xi := by
        intro w ⟨φ, hφ, hw⟩
        change eval w _ = 0
        rw [hg_mv, map_sub, eval_X, eval_X,
          hw ⟨j, hj_n⟩ ((hmem_Xi _).2 hj_xi),
          hw ⟨r', hr'_lt⟩ ((hmem_Xi _).2 (hY_xi r' hr'_Y))]
        have heq := (((hid_iff ⟨j, hj_n⟩ ⟨r', hr'_lt⟩).1 hid_jr _ _).1
          ((hsol φ).1 hφ _ _)).2
        rw [heq, sub_self]
      have hvars : (rawToMvPoly n [([j], (1 : ℚ)), ([r'], (-1 : ℚ))]).vars ⊆ Xi := by
        rw [hg_mv]
        intro p hp
        have hsub_v : (X (⟨j, hj_n⟩ : Fin n) - X (⟨r', hr'_lt⟩ : Fin n) :
            MvPolynomial (Fin n) ℚ).vars ⊆
            (X (⟨j, hj_n⟩ : Fin n) : MvPolynomial (Fin n) ℚ).vars ∪
              (X (⟨r', hr'_lt⟩ : Fin n) : MvPolynomial (Fin n) ℚ).vars :=
          MvPolynomial.vars_sub_subset _
        rcases Finset.mem_union.1 (hsub_v hp) with h1 | h2
        · rw [vars_X] at h1; rw [Finset.mem_singleton.1 h1]; exact (hmem_Xi _).2 hj_xi
        · rw [vars_X] at h2; rw [Finset.mem_singleton.1 h2]
          exact (hmem_Xi _).2 (hY_xi r' hr'_Y)
      have hm3 : 3 ≤ m := hsp₀_sz.trans hsp₀_le
      exact ⟨hg_wf, ⟨[j], [([r'], -1)], rfl, le_rfl,
        by simp only [List.length_singleton]; omega⟩,
        hvan_Xi, hvan_imp_comb _ hvan_Xi, hvars, hg_td.le.trans (by omega)⟩
  -- Check part 3: standard monomial test & linear independence on `C.solutions`!
  have hB_test : ∀ γ : Fin n →₀ ℕ,
      (∀ g ∈ locG, ¬ rawToMonom n (embedRawMonom Y (g.headD ([], 0)).1) ≤ γ) →
      monomToRaw (restrictMonom Y γ) ∈ locB := fun γ hndiv ↦ by
    refine (hloc_B_iff _ (monomToRaw_wf _)).2 fun g hg hle ↦ hndiv g hg ?_
    obtain ⟨hgw, ql, _, rfl, _, _, _, _⟩ := hloc_G g hg
    dsimp only [List.headD_cons] at hle ⊢
    rw [rawToMonom_monomToRaw] at hle
    rw [(hemb_mon ql (hgw.1 (ql, 1) List.mem_cons_self).1).2.2.2]
    exact (hrest_le _ γ).2 hle
  have hB_lin : ∀ P : MvPolynomial (Fin r) ℚ, (∀ α ∈ P.support, monomToRaw α ∈ locB) →
      (∀ φ ∈ C.solutions,
        eval (fun i : Fin r ↦ if h : Y[i.1] < n then (φ ⟨Y[i.1], h⟩ : ℚ) else 0) P = 0) →
      P = 0 :=
    fun P hP hP0 ↦ hloc_lin P hP fun v hv ↦ by
      obtain ⟨pt, hpt, rfl⟩ := hv
      have hvm : listToPoint r pt ∈ Sloc := ⟨pt, hpt, rfl⟩
      rw [hSloc_eq] at hvm; obtain ⟨φ, hφ, hv_eq⟩ := hvm
      have hve : listToPoint r pt =
          fun i : Fin r ↦ if h : Y[i.1] < n then (φ ⟨Y[i.1], h⟩ : ℚ) else 0 :=
        funext fun i ↦ (hv_eq i).trans
          (dite_eq_left (t := fun h : Y[i.1] < n ↦ (φ ⟨Y[i.1], h⟩ : ℚ))
            (hY_lt _ (List.getElem_mem i.2))).symm
      rw [hve]; exact hP0 φ hφ
  -- Check part 4: `IsGroebnerBasis Gset (cpcClassIdeal C Xi)`!
  set rawG := cpcClassRawGB D n net xi
  let Gfin : Finset (MvPolynomial (Fin n) ℚ) := (rawG.map (rawToMvPoly n)).toFinset
  let Gset : Set (MvPolynomial (Fin n) ℚ) := (Gfin : Set (MvPolynomial (Fin n) ℚ))
  have hGB : _root_.MonomialOrder.degLex.IsGroebnerBasis Gset (cpcClassIdeal C Xi) := by
    refine (_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun _ _ hg0 ↦ _root_.MonomialOrder.degLex.isUnit_leadingCoeff.2 hg0)).2
      ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (show f ∈ Gfin from hf))
      exact (hrawG_all g hg).2.2.1
    · intro f hf hf0
      classical
      by_contra hnone; push Not at hnone
      have hGset_unit : ∀ g ∈ ((rawG.map (rawToMvPoly n)).toFinset :
          Set (MvPolynomial (Fin n) ℚ)),
          IsUnit (_root_.MonomialOrder.degLex.leadingCoeff g) := by
        intro g hg
        obtain ⟨g0, hg0m, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hg)
        obtain ⟨hgw, ⟨_, _, rfl, _, _⟩, _⟩ := hrawG_all g0 hg0m
        exact isUnit_iff_ne_zero.2 (by rw [(rawToMvPoly_cons_leading hgw).2.2.1]; exact one_ne_zero)
      obtain ⟨q, rem, hfq, hqdeg, hrem_ndiv⟩ := _root_.MonomialOrder.degLex.div_set hGset_unit f
      have hrem_mem : rem ∈ cpcClassIdeal C Xi := by
        have hlin_m : Finsupp.linearCombination _ (fun b : Gset ↦ (b : MvPolynomial (Fin n) ℚ))
            q ∈ cpcClassIdeal C Xi := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
          refine (cpcClassIdeal C Xi).sum_mem fun b _ ↦ ?_
          obtain ⟨g, hg, he⟩ := List.mem_map.1 (List.mem_toFinset.1 b.2)
          rw [smul_eq_mul]; exact (cpcClassIdeal C Xi).mul_mem_left _ (he ▸ (hrawG_all g hg).2.2.1)
        rw [show rem = f - _ from eq_sub_of_add_eq' hfq.symm]
        exact (cpcClassIdeal C Xi).sub_mem hf hlin_m
      -- Every `γ ∈ rem.support` has NO variable in `xi \ Y`, and `restrictMonom Y γ ∈ locB`!
      have hrem_supp : ∀ γ ∈ rem.support,
          (∀ p ∈ γ.support, p.1 ∈ xi → p.1 ∈ Y) ∧
          monomToRaw (restrictMonom Y γ) ∈ locB := by
        intro γ hγ
        refine ⟨fun p hp hpxi ↦ ?_, hB_test γ fun gl hgl hle ↦ ?_⟩
        · rcases hpart_xi p.1 hpxi with hpY | ⟨r', hr'Y, hjr, hlt_pr, _⟩
          · exact hpY
          · exfalso
            let glin : RawPoly := [([p.1], (1 : ℚ)), ([r'], (-1 : ℚ))]
            have hglin_mem : glin ∈ rawG := by
              dsimp only [rawG]; rw [cpcClassRawGB_eq_append]
              exact List.mem_append_right _ (List.mem_map_of_mem hjr)
            have hgm : rawToMvPoly n glin ∈ Gset :=
              List.mem_toFinset.2 (List.mem_map_of_mem hglin_mem)
            obtain ⟨hgw, _, _⟩ := rawEqSubPoly_spec hlt_pr (hY_lt r' hr'Y)
            obtain ⟨_, hgd, _, _⟩ := rawToMvPoly_cons_leading hgw
            have hle : _root_.MonomialOrder.degLex.degree (rawToMvPoly n glin) ≤ γ := by
              rw [hgd]
              have : rawToMonom n [p.1] = Finsupp.single p 1 := rawToMonom_singleton p.2
              rw [this, Finsupp.single_le_iff]
              exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)
            exact hrem_ndiv γ hγ _ hgm hle
        · have hge_mem : embedRawPoly Y gl ∈ rawG := by
            dsimp only [rawG]; rw [cpcClassRawGB_eq_append]
            refine List.mem_append_left _ ?_
            change embedRawPoly Y gl ∈ (cpcFGLMLookup D (r, idxPts)).map (embedRawPoly Y)
            rw [hlookup]; exact List.mem_map_of_mem hgl
          obtain ⟨hgl_wf, ql, tll, rfl, _, _, _, _⟩ := hloc_G gl hgl
          have hgw := (hemb_poly _ hgl_wf).1
          obtain ⟨_, hgd, _, _⟩ := rawToMvPoly_cons_leading hgw
          have hgm : rawToMvPoly n (embedRawPoly Y ((ql, 1) :: tll)) ∈ Gset :=
            List.mem_toFinset.2 (List.mem_map_of_mem hge_mem)
          exact hrem_ndiv γ hγ _ hgm (hgd ▸ hle)
      have hrem0 : rem = 0 :=
        cpc_rem_eq_zero C hY_sort hY_xi hY_lt hmem_Xi
          (fun P hP hP0 ↦ hloc_lin P hP fun v hv ↦ by
            obtain ⟨pt, hpt, rfl⟩ := hv
            have hvm : listToPoint r pt ∈ Sloc := ⟨pt, hpt, rfl⟩
            rw [hSloc_eq] at hvm; obtain ⟨φ, hφ, hve⟩ := hvm
            rw [show listToPoint r pt = fun i ↦ (φ (emb i) : ℚ) from funext hve]
            exact hP0 φ hφ)
          hrem_mem hrem_supp
      -- Since `rem = 0`, `degLex.degree f` is divisible by some `b ∈ Gset`!
      rw [hrem0, add_zero] at hfq
      set df := _root_.MonomialOrder.degLex.degree f
      have hc_nz : f.coeff df ≠ 0 :=
        _root_.MonomialOrder.degLex.coeff_degree_ne_zero_iff.2 hf0
      rw [hfq, Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum] at hc_nz
      obtain ⟨b, _, hcb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_nz
      rw [smul_eq_mul, mul_comm] at hcb
      have hqb_nz : q b ≠ 0 := fun h0 ↦ hcb (by simp [h0])
      have hb_nz : (b : MvPolynomial (Fin n) ℚ) ≠ 0 := fun h0 ↦ hcb (by simp [h0])
      have hdp_le : _root_.MonomialOrder.degLex.toSyn df ≤
          _root_.MonomialOrder.degLex.toSyn (_root_.MonomialOrder.degLex.degree (b.1 * q b)) :=
        _root_.MonomialOrder.degLex.le_degree (mem_support_iff.2 hcb)
      have heq_deg := _root_.MonomialOrder.degLex.toSyn.injective (le_antisymm (hqdeg b) hdp_le)
      rw [_root_.MonomialOrder.degLex.degree_mul hb_nz hqb_nz] at heq_deg
      exact hnone b.1 b.2 hb_nz (heq_deg ▸ le_self_add)
  exact ⟨hY_ne, hY_sort, fun y hy ↦ ⟨hY_xi y hy, hY_lt y hy⟩, hY_len, hxi_lt, hpart_xi,
    hlookup, hrawG_all, hloc_nil, hB_test, hB_lin, hGB⟩

/-! ### Polynomial-time computability of `cpcClassRawGB`, `allCPCRawGB`, and `dualDiscRawGB` -/


end CPCGroebner

end Papers.arxiv_2410_22102
