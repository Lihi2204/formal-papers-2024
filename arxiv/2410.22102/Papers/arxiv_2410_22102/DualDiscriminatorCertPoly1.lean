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

public import Papers.arxiv_2410_22102.DualDiscriminatorLocalDiv

/-!
# Dual Discriminator: Polynomial-Time Building Blocks for the Certificate Finder (Part 1)

This module proves polynomial-time computability and `RawPolyBounded` denominator/`L¹` bounds for
Stage 1 (`buildLinSubTable`, `elimLinTerm`), the CPC/quadratic generator lists (`cpcBlks`, `quadG`),
and single-term CPC block reduction (`reduceTermOneCPC`, `reduceTermAllCPC`).

## Main results

* `Papers.arxiv_2410_22102.polytime_buildLinSubTable`: polynomial-time construction of the Stage 1
  linear substitution table.
* `Papers.arxiv_2410_22102.polytime_stage1Mapped` /
  `Papers.arxiv_2410_22102.elimLinTerm_bounded`: Stage 1 polynomial-time computability and
  common-denominator / `L¹` bounds.
* `Papers.arxiv_2410_22102.polytime_cpcBlks` / `Papers.arxiv_2410_22102.polytime_quadG`:
  polynomial-time construction of CPC block tables and quadratic basis polynomials.
* `Papers.arxiv_2410_22102.polytime_reduceTermAllCPC`: polynomial-time single-term CPC reduction.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open Cslib.Complexity Turing.MultiTapeTM

section CertPolyStage1

/-- Encoding of a linear substitution table entry `(j, (g_j, tail_j))`. -/
abbrev encLinEntry : (ℕ × (RawPoly × RawPoly)) ↪ List Bool :=
  encPair encUnary (encPair encRawPoly encRawPoly)

/-- Encoding of a CPC block `(Y_i, idxPts_i)`. -/
abbrev encCPCBlk : (List ℕ × List (List ℕ)) ↪ List Bool :=
  encPair (encList encUnary) (encList (encList encUnary))

/-- Encoding of raw `IMP_d` inputs `(ri, rf)`. -/
abbrev encProveIn : (RawInstance × RawPoly) ↪ List Bool :=
  encPair encRawInstance encRawPoly

private theorem getLastD_eq_getLast_of_ne_nil {α : Type*} {l : List α} {d : α} (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  cases l using List.reverseRecOn with
  | nil => exact absurd rfl hl
  | append_singleton _ _ _ => simp

/-- Polynomial-time computability of `s2LinOne`. -/
private theorem polytime_s2LinOne (dl : List ℚ) (m : ℕ) :
    ComputableInPolyTime (fun y : (ℕ × RawNet) × List ℕ ↦
      let r := y.2.getLastD 0
      let sr := netDomIndices y.1.1 m y.1.2 r
      let b1i := sr.getD 0 0; let b2i := sr.getD 1 0
      let b1 := dl.getD b1i 0; let b2 := dl.getD b2i 0
      (y.2.filter fun j ↦ decide (j ≠ r)).map fun j ↦
        let a1 := dl.getD (netPermPartner y.1.1 m y.1.2 r j b1i) 0
        let a2 := dl.getD (netPermPartner y.1.1 m y.1.2 r j b2i) 0
        let α := (a2 - a1) / (b2 - b1)
        let β := a1 - α * b1
        (j, (rawLinePoly j r a1 b1 a2 b2, rawPolyAdd (rawPolyMonom [r] α) (rawPolyConst β))))
      (encPair (encPair encUnary encRawNet) (encList encUnary)) (encList encLinEntry) := by
  let encC := encPair (encPair encUnary encRawNet) (encList encUnary)
  have hr := polytime_getLastD0.comp (ComputableInPolyTime.snd (encPair encUnary encRawNet) _)
  have hsr := (polytime_netDomIndices m).comp ((ComputableInPolyTime.fst _ _).prod hr)
  have hgetU := ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0
  have hb1i := hgetU.comp (hsr.prod (ComputableInPolyTime.const (encOut := encUnary) 0))
  have hb2i := hgetU.comp (hsr.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hb1 := (polytime_dlLookup dl).comp hb1i
  have hb2 := (polytime_dlLookup dl).comp hb2i
  have hflt := ComputableInPolyTime.filterWith
    ((ComputableInPolyTime.bool_not.comp
      (polytime_unaryEq.comp ((ComputableInPolyTime.snd encC encUnary).prod
        (hr.comp (ComputableInPolyTime.fst encC encUnary))))).of_enc_eq
      fun z : ((ℕ × RawNet) × List ℕ) × ℕ ↦ congrArg encBool (by
        change decide (z.2 ≠ z.1.2.getLastD 0) = !(z.2 == z.1.2.getLastD 0)
        by_cases h : z.2 = z.1.2.getLastD 0
        · rw [decide_eq_false (not_not.2 h), beq_iff_eq.2 h]; rfl
        · rw [decide_eq_true h, beq_eq_false_iff_ne.2 h]; rfl))
    ComputableInPolyTime.id' (ComputableInPolyTime.snd _ _)
  have hctx := ComputableInPolyTime.fst encC encUnary
  have hj := ComputableInPolyTime.snd encC encUnary
  have ha1 := (polytime_dlLookup dl).comp ((polytime_netPermPartner m).comp
    (hctx.fst'.prod (((hr.comp hctx).prod hj).prod (hb1i.comp hctx))))
  have ha2 := (polytime_dlLookup dl).comp ((polytime_netPermPartner m).comp
    (hctx.fst'.prod (((hr.comp hctx).prod hj).prod (hb2i.comp hctx))))
  have hα := polytime_ratDiv.comp
    ((ComputableInPolyTime.rat_sub.comp (ha2.prod ha1)).prod
     (ComputableInPolyTime.rat_sub.comp ((hb2.comp hctx).prod (hb1.comp hctx))))
  have hβ := ComputableInPolyTime.rat_sub.comp
    (ha1.prod (ComputableInPolyTime.rat_mul.comp (hα.prod (hb1.comp hctx))))
  have hgl := polytime_rawLinePoly.comp
    ((hj.prod (hr.comp hctx)).prod
     ((ha1.prod (hb1.comp hctx)).prod (ha2.prod (hb2.comp hctx))))
  have htl := polytime_rawPolyAdd.comp
    ((polytime_rawPolyMonom.comp
      (((polytime_listSingleton encUnary).comp (hr.comp hctx)).prod hα)).prod
     (polytime_rawPolyConst.comp hβ))
  exact ComputableInPolyTime.mapWith (hj.prod (hgl.prod htl)) ComputableInPolyTime.id' hflt

private theorem polytime_cpcLinOne :
    ComputableInPolyTime (fun jr : ℕ × ℕ ↦
      (jr.1, (([([jr.1], (1 : ℚ)), ([jr.2], (-1 : ℚ))] : RawPoly),
        ([([jr.2], (1 : ℚ))] : RawPoly))))
      (encPair encUnary encUnary) encLinEntry := by
  have h1j := (polytime_listSingleton encUnary).comp (ComputableInPolyTime.fst encUnary encUnary)
  have h1r := (polytime_listSingleton encUnary).comp (ComputableInPolyTime.snd encUnary encUnary)
  have htr := (polytime_listSingleton encRawTerm).comp
    (h1r.prod (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)))
  have hgj := (ComputableInPolyTime.cons encRawTerm).comp
    ((h1j.prod (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))).prod
     ((polytime_listSingleton encRawTerm).comp
      (h1r.prod (ComputableInPolyTime.const (encOut := encRat) (-1 : ℚ)))))
  exact (ComputableInPolyTime.fst _ _).prod (hgj.prod htr)

/-- Polynomial-time computability of `buildLinSubTable`. -/
theorem polytime_buildLinSubTable {D : Finset ℚ} (Γ : Language D) :
    ComputableInPolyTime (fun x : RawInstance × RawPoly ↦
      buildLinSubTable (domList D) x.1.1 D.card (stabilizePC D.card (langProjTable Γ) x.1))
      encProveIn (encList encLinEntry) := by
  let m := D.card; let dl := domList D
  have hri := ComputableInPolyTime.fst encRawInstance encRawPoly
  have hn := hri.fst'
  have hnet := hn.prod ((polytime_stabilizePC m (langProjTable_wf Γ)).comp hri)
  have hdomP := (polytime_netDomIndices m).comp
    ((hnet.comp (ComputableInPolyTime.fst encProveIn encUnary)).prod
     (ComputableInPolyTime.snd encProveIn encUnary))
  have hsingFlt := ComputableInPolyTime.filterWith
    (polytime_unaryEq.comp
      (((ComputableInPolyTime.length_list encUnary).comp hdomP).prod
       (ComputableInPolyTime.const (encOut := encUnary) 1)))
    ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn)
  have hsingV := ComputableInPolyTime.mapWith
    ((ComputableInPolyTime.snd encProveIn encUnary).prod
     ((ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp hdomP))
    ComputableInPolyTime.id' hsingFlt
  have hpf := ComputableInPolyTime.fst encUnary encUnary
  have hps := ComputableInPolyTime.snd encUnary encUnary
  have ha := (polytime_dlLookup dl).comp hps
  have hsingL := (ComputableInPolyTime.map
    (hpf.prod ((polytime_rawDomainPoly1.comp (hpf.prod ha)).prod
      (polytime_rawPolyConst.comp ha)))).comp hsingV
  have hs2L := (ComputableInPolyTime.flatten encLinEntry).comp
    (ComputableInPolyTime.mapWith
      ((polytime_s2LinOne dl m).comp
        ((hnet.comp (ComputableInPolyTime.fst encProveIn (encList encUnary))).prod
         (ComputableInPolyTime.snd encProveIn (encList encUnary))))
      ComputableInPolyTime.id' ((polytime_buildPermClasses m 2 2).comp hnet))
  have hcpcL := (ComputableInPolyTime.flatten encLinEntry).comp
    (ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.map polytime_cpcLinOne).comp
        ((polytime_cpcColumnSplit m).fst'.comp
          ((hnet.comp (ComputableInPolyTime.fst encProveIn (encList encUnary))).prod
           (ComputableInPolyTime.snd encProveIn (encList encUnary)))))
      ComputableInPolyTime.id' ((polytime_buildPermClasses m 3 0).comp hnet))
  have happ := ComputableInPolyTime.listAppend encLinEntry
  exact (happ.comp ((happ.comp (hsingL.prod hs2L)).prod hcpcL)).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time multiplication `rawPolyMulSmall p (tv.take 2)` by a `≤ 2`-term tail. -/
theorem polytime_rawPolyMulSmall2 :
    ComputableInPolyTime (fun x : RawPoly × RawPoly ↦
      (x.2.take 2).foldl (fun acc t ↦ rawPolyAdd acc (rawPolyMonomMul t.2 t.1 x.1)) [])
      (encPair encRawPoly encRawPoly) encRawPoly := by
  have hp := ComputableInPolyTime.fst encRawPoly encRawPoly
  have htv := ComputableInPolyTime.snd encRawPoly encRawPoly
  have hlen := (ComputableInPolyTime.length_list encRawTerm).comp htv
  have hgetT := ComputableInPolyTime.listGetD (encA := encRawTerm) (encL := encRawPoly) ([], 0)
  have ht0 := hgetT.comp (htv.prod (ComputableInPolyTime.const (encOut := encUnary) 0))
  have ht1 := hgetT.comp (htv.prod (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hm0 := polytime_rawPolyAdd.comp
    ((ComputableInPolyTime.const (encOut := encRawPoly) []).prod
     (polytime_rawPolyMonomMul.comp ((ht0.snd'.prod ht0.fst').prod hp)))
  have hm1 := polytime_rawPolyAdd.comp
    (hm0.prod (polytime_rawPolyMonomMul.comp ((ht1.snd'.prod ht1.fst').prod hp)))
  refine ((polytime_unaryEq.comp
      (hlen.prod (ComputableInPolyTime.const (encOut := encUnary) 0))).ite
    (ComputableInPolyTime.const (encOut := encRawPoly) [])
    ((polytime_unaryEq.comp
      (hlen.prod (ComputableInPolyTime.const (encOut := encUnary) 1))).ite hm0 hm1)).of_enc_eq
    fun ⟨_, tv⟩ ↦ ?_
  cases tv with
  | nil => rfl
  | cons a rs => cases rs with | nil => rfl | cons b _ => rfl

/-- Length, well-formedness, denominator, and `L¹` bounds on every tail `entry.2.2` in
`buildLinSubTable`. -/
theorem buildLinSubTable_tail_bounds (D : Finset ℚ) {Δ_D K_D : ℕ}
    (hΔD : 1 ≤ Δ_D) (hKD : 2 ≤ K_D)
    (hdom_rat : ∀ q : ℚ,
      q = 0 ∨ q = 1 ∨ q = -1 ∨ q ∈ D ∨
      (∃ a ∈ D, ∃ b ∈ D, q = -(a + b) ∨ q = a * b ∨ q = -a ∨ q = -(a * b)) ∨
      (∃ a₁ ∈ D, ∃ a₂ ∈ D, ∃ b₁ ∈ D, ∃ b₂ ∈ D, q = (a₂ - a₁) / (b₂ - b₁) ∨
        q = a₁ - ((a₂ - a₁) / (b₂ - b₁)) * b₁) →
      q.den ∣ Δ_D ∧ |q| ≤ (K_D : ℚ))
    (n' : ℕ) (net' : RawNet) (entry : ℕ × (RawPoly × RawPoly))
    (hent : entry ∈ buildLinSubTable (domList D) n' D.card net') :
    entry.2.2.length ≤ 2 ∧ RawPoly.WF n' entry.2.2 ∧
    (∀ s ∈ entry.2.2, s.1.length ≤ 1 ∧ s.2.den ∣ Δ_D) ∧
    (entry.2.2.map fun s ↦ |s.2|).sum ≤ (2 * K_D : ℚ) := by
  set m := D.card; set dl := domList D
  have hfold_sub : ∀ (act : List ℕ) (rel : ℕ → ℕ → Bool) (ls : List ℕ) (c : List ℕ),
      c ∈ ls.foldl (fun cls p ↦ if cls.any (fun c ↦ decide (p ∈ c)) then cls
        else cls ++ [act.filter (rel p)]) [] → ∀ q ∈ c, q ∈ act := by
    intro act rel ls; induction ls using List.reverseRecOn with
    | nil => simp
    | append_singleton rs p ih =>
      intro c hc; rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
      split_ifs at hc
      · exact ih c hc
      · rcases List.mem_append.1 hc with h | h
        · exact ih c h
        · rw [List.mem_singleton.1 h]; exact fun q hq ↦ (List.mem_filter.1 hq).1
  rcases List.mem_append.1 hent with h12 | h3
  · rcases List.mem_append.1 h12 with h1 | h2
    · obtain ⟨pa, _, rfl⟩ := List.mem_map.1 h1
      have hpa_in : dl.getD pa.2 0 = 0 ∨ dl.getD pa.2 0 ∈ D := by
        by_cases hi : pa.2 < m
        · exact Or.inr (by rw [domList_getD_eq hi]; exact (idxToDom ⟨pa.2, hi⟩).2)
        · have hdl_len : dl.length = m := (domList_spec D).2.2
          exact Or.inl (by simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : dl.length ≤ pa.2)])
      obtain ⟨hd, ha⟩ := hdom_rat _ (hpa_in.elim Or.inl fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hnil_wf : RawMonom.WF n' [] := ⟨.nil, by simp⟩
      dsimp only; rw [rawPolyConst_eq_ite]; split_ifs with h0
      · exact ⟨by simp, ⟨by simp, .nil⟩, by simp, by positivity⟩
      · refine ⟨by simp,
          ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨hnil_wf, h0⟩,
            List.pairwise_singleton _ _⟩,
          fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨by simp, hd⟩, ?_⟩
        rw [List.map_singleton, List.sum_singleton]; dsimp only
        linarith [show (0 : ℚ) ≤ K_D by positivity]
    · obtain ⟨e, he, hje⟩ := List.mem_flatMap.1 h2
      obtain ⟨j, hjf, rfl⟩ := List.mem_map.1 hje
      have hene : e ≠ [] := List.ne_nil_of_mem (List.mem_filter.1 hjf).1
      set r := e.getLastD 0
      have hr_e : r ∈ e := by
        rw [show r = e.getLast hene from getLastD_eq_getLast_of_ne_nil hene]
        exact List.getLast_mem hene
      have hr_act := hfold_sub _ _ _ e he r hr_e
      obtain ⟨hrn_r, hsz_d⟩ := List.mem_filter.1 hr_act
      have hrn : r < n' := List.mem_range.1 hrn_r
      set sr := netDomIndices n' m net' r
      have hsr2 : sr.length = 2 := by
        obtain ⟨h1', h2'⟩ := of_decide_eq_true hsz_d
        exact le_antisymm (h2'.resolve_left (by decide)) h1'
      have hm_pos : 0 < m := by
        by_contra h0; simp [sr, netDomIndices_eq_filter, Nat.eq_zero_of_not_pos h0] at hsr2
      have hpp_lt : ∀ u v k, netPermPartner n' m net' u v k < m := fun u v k ↦ by
        rw [netPermPartner_eq_getD]
        cases hf : (List.range m).find? _ with
        | none => exact hm_pos
        | some b => exact List.mem_range.1 (List.mem_of_find?_eq_some hf)
      have hsr_lt : ∀ idx, idx < 2 → sr.getD idx 0 < m := fun idx hidx ↦ by
        have hlt : idx < sr.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hlt)).1
      have hinD : ∀ k, k < m → dl.getD k 0 ∈ D := fun k hk ↦ by
        rw [domList_getD_eq hk]; exact (idxToDom ⟨k, hk⟩).2
      have ha1D := hinD _ (hpp_lt r j (sr.getD 0 0))
      have ha2D := hinD _ (hpp_lt r j (sr.getD 1 0))
      have hb1D := hinD _ (hsr_lt 0 (by omega))
      have hb2D := hinD _ (hsr_lt 1 (by omega))
      set α := (dl.getD (netPermPartner n' m net' r j (sr.getD 0 0)) 0 |> fun a1 ↦
        (dl.getD (netPermPartner n' m net' r j (sr.getD 1 0)) 0 - a1) /
          (dl.getD (sr.getD 1 0) 0 - dl.getD (sr.getD 0 0) 0))
      set β := dl.getD (netPermPartner n' m net' r j (sr.getD 0 0)) 0 -
        α * dl.getD (sr.getD 0 0) 0
      obtain ⟨hαd, hαa⟩ := hdom_rat α (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, ha1D, _, ha2D, _, hb1D, _, hb2D, Or.inl rfl⟩)))))
      obtain ⟨hβd, hβa⟩ := hdom_rat β (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, ha1D, _, ha2D, _, hb1D, _, hb2D, Or.inr rfl⟩)))))
      have h1w : RawMonom.WF n' [r] :=
        ⟨List.pairwise_singleton _ _, fun v hv ↦ by rw [List.mem_singleton.1 hv]; exact hrn⟩
      have hnil_wf : RawMonom.WF n' [] := ⟨.nil, by simp⟩
      have hb_p1 : RawPolyBounded n' 1 Δ_D K_D (rawPolyMonom [r] α) := by
        rw [rawPolyMonom_eq_ite]; split_ifs with h0
        · exact ⟨⟨by simp, .nil⟩, by simp, by positivity⟩
        · exact ⟨⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨h1w, h0⟩,
              List.pairwise_singleton _ _⟩,
            fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨le_rfl, hαd⟩,
            by simp only [List.map_singleton, List.sum_singleton]; exact hαa⟩
      have hb_p2 : RawPolyBounded n' 1 Δ_D K_D (rawPolyConst β) := by
        rw [rawPolyConst_eq_ite]; split_ifs with h0
        · exact ⟨⟨by simp, .nil⟩, by simp, by positivity⟩
        · exact ⟨⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨hnil_wf, h0⟩,
              List.pairwise_singleton _ _⟩,
            fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨by simp, hβd⟩,
            by simp only [List.map_singleton, List.sum_singleton]; exact hβa⟩
      have hsum_b := rawPolyAdd_bounded hΔD hb_p1 hb_p2
      have hlen2 : (rawPolyAdd (rawPolyMonom [r] α) (rawPolyConst β)).length ≤ 2 := by
        refine (length_rawPolyAdd_le _ _).trans (Nat.add_le_add (b := 1) (d := 1) ?_ ?_)
        · rw [rawPolyMonom_eq_ite]; split_ifs <;> simp
        · rw [rawPolyConst_eq_ite]; split_ifs <;> simp
      exact ⟨hlen2, hsum_b.1, hsum_b.2.1, by linarith [hsum_b.2.2]⟩
  · obtain ⟨xi, hxi, hjr⟩ := List.mem_flatMap.1 h3
    obtain ⟨jr, hjrm, rfl⟩ := List.mem_map.1 hjr
    simp only [cpcColumnSplit_eq_pair, List.mem_flatMap, List.mem_map, List.mem_filter] at hjrm
    obtain ⟨g, hg, j, ⟨hjg, _⟩, rfl⟩ := hjrm
    have hgne : g ≠ [] := List.ne_nil_of_mem hjg
    have hr_xi : g.getLastD 0 ∈ xi := hfold_sub _ _ _ g hg _
      (by rw [getLastD_eq_getLast_of_ne_nil hgne]; exact List.getLast_mem hgne)
    have hrn : g.getLastD 0 < n' :=
      List.mem_range.1 (List.mem_filter.1 (hfold_sub _ _ _ xi hxi _ hr_xi)).1
    have h1w : RawMonom.WF n' [g.getLastD 0] :=
      ⟨List.pairwise_singleton _ _, fun v hv ↦ by rw [List.mem_singleton.1 hv]; exact hrn⟩
    refine ⟨by simp,
      ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨h1w, one_ne_zero⟩,
        List.pairwise_singleton _ _⟩,
      fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨le_rfl, one_dvd _⟩, ?_⟩
    rw [List.map_singleton, List.sum_singleton]; dsimp only; rw [abs_one]
    linarith [show (2 : ℚ) ≤ K_D by exact_mod_cast hKD]

private def elimStep2 (i : ℕ) (linTbl : List (ℕ × (RawPoly × RawPoly))) (μ : RawMonom)
    (st : RawPoly × RawCert) : RawPoly × RawCert :=
  if i < μ.length then
    let v := μ.getD i 0
    let suff := μ.drop (i + 1)
    match linTbl.find? (fun e ↦ e.1 == v) with
    | none => (rawPolyMonomMul 1 [v] st.1, st.2)
    | some e =>
        let cof := rawPolyMonomMul 1 suff st.1
        let cert' := if cof.isEmpty then st.2 else st.2 ++ [(cof, e.2.1)]
        ((e.2.2.take 2).foldl (fun acc s ↦ rawPolyAdd acc (rawPolyMonomMul s.2 s.1 st.1)) [],
          cert')
  else st

private theorem polytime_dropConst (k : ℕ) :
    ComputableInPolyTime (fun l : RawMonom ↦ l.drop k) encRawMonom encRawMonom := by
  induction k with
  | zero => exact ComputableInPolyTime.id'
  | succ k ih =>
    exact ((ComputableInPolyTime.listTail encUnary).comp ih).of_enc_eq fun l ↦
      congrArg encRawMonom (by simp only [Function.comp_apply, List.tail_drop])

private theorem polytime_elimStep2 (i : ℕ) :
    ComputableInPolyTime
      (fun x : (List (ℕ × (RawPoly × RawPoly)) × RawTerm) × (RawPoly × RawCert) ↦
        elimStep2 i x.1.1 x.1.2.1 x.2)
      (encPair (encPair (encList encLinEntry) encRawTerm) (encPair encRawPoly encRawCert))
      (encPair encRawPoly encRawCert) := by
  have hf := ComputableInPolyTime.fst
    (encPair (encList encLinEntry) encRawTerm) (encPair encRawPoly encRawCert)
  have hs := ComputableInPolyTime.snd
    (encPair (encList encLinEntry) encRawTerm) (encPair encRawPoly encRawCert)
  have htbl := hf.fst'; have hμ := hf.snd'.fst'
  have hstP := hs.fst'; have hstC := hs.snd'
  have hv := (ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
    (hμ.prod (ComputableInPolyTime.const (encOut := encUnary) i))
  have hsuff := (polytime_dropConst (i + 1)).comp hμ
  let encX := encPair (encPair (encList encLinEntry) encRawTerm) (encPair encRawPoly encRawCert)
  have hmatches := ComputableInPolyTime.filterWith
    (polytime_unaryEq.comp
      ((ComputableInPolyTime.snd encX encLinEntry).fst'.prod
       (hv.comp (ComputableInPolyTime.fst encX encLinEntry))))
    ComputableInPolyTime.id' htbl
  have hent := (ComputableInPolyTime.headD (encA := encLinEntry) (encL := encList encLinEntry)
    (0, ([], []))).comp hmatches
  have hcof := polytime_rawPolyMonomMul.comp
    (((ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)).prod hsuff).prod hstP)
  have hcert' := ((ComputableInPolyTime.listIsEmpty' encRawTerm).comp hcof).ite hstC
    ((ComputableInPolyTime.listAppend encRawCertEntry).comp
      (hstC.prod ((polytime_listSingleton encRawCertEntry).comp (hcof.prod hent.snd'.fst'))))
  have hsubP := polytime_rawPolyMulSmall2.comp (hstP.prod hent.snd'.snd')
  have hnone := (polytime_rawPolyMonomMul.comp
    (((ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)).prod
      ((polytime_listSingleton encUnary).comp hv)).prod hstP)).prod hstC
  refine ((polytime_unaryLt.comp
      ((ComputableInPolyTime.const (encOut := encUnary) i).prod
       ((ComputableInPolyTime.length_list encUnary).comp hμ))).ite
    (((ComputableInPolyTime.listIsEmpty' encLinEntry).comp hmatches).ite
      hnone (hsubP.prod hcert')) hs).of_enc_eq fun x ↦ ?_
  have hf_eq : ∀ (ls : List (ℕ × (RawPoly × RawPoly))) (p : _ → Bool),
      ls.find? p = (ls.filter p).head? := by
    intro ls p; induction ls with
    | nil => rfl
    | cons a as ih =>
      rw [List.find?_cons, List.filter_cons]
      cases p a
      · exact ih
      · rfl
  congr 1
  dsimp only [elimStep2, Function.comp_apply]
  by_cases hi : i < x.1.2.1.length
  · rw [ite_eq_left hi, ite_eq_left (decide_eq_true hi), hf_eq]
    change (match (x.1.1.filter fun e ↦ e.1 == x.1.2.1.getD i 0).head? with
        | none => _ | some e => _) =
      if (x.1.1.filter fun e ↦ e.1 == x.1.2.1.getD i 0).isEmpty = true then _ else _
    generalize (x.1.1.filter fun e ↦ e.1 == x.1.2.1.getD i 0) = fl
    cases fl <;> rfl
  · rw [ite_eq_right hi, ite_eq_right (by simp [hi])]

/-- Polynomial-time computability of Stage 1 term elimination across `rf`. -/
theorem polytime_stage1Mapped {D : Finset ℚ} (Γ : Language D) (d : ℕ) :
    ComputableInPolyTime (fun x : RawInstance × RawPoly ↦
      x.2.map (elimLinTerm d
        (buildLinSubTable (domList D) x.1.1 D.card (stabilizePC D.card (langProjTable Γ) x.1))))
      encProveIn (encList (encPair encRawPoly encRawCert)) := by
  obtain ⟨Δ_D, K_D, hΔD, hKD, hdom_rat⟩ := domain_rat_bounds D
  have hiter : ∀ k : ℕ, ComputableInPolyTime
      (fun x : List (ℕ × (RawPoly × RawPoly)) × RawTerm ↦
        (List.range k).foldl (fun st i ↦ elimStep2 i x.1 x.2.1 st) (rawPolyConst x.2.2, []))
      (encPair (encList encLinEntry) encRawTerm) (encPair encRawPoly encRawCert) := by
    intro k; induction k with
    | zero =>
      exact (polytime_rawPolyConst.comp
        (ComputableInPolyTime.snd (encList encLinEntry) encRawTerm).snd').prod
        (ComputableInPolyTime.const (encOut := encRawCert) [])
    | succ k ih =>
      exact ((polytime_elimStep2 k).comp (ComputableInPolyTime.id'.prod ih)).of_enc_eq fun _ ↦
        congrArg _ (by simp [List.range_succ, List.foldl_append])
  refine (ComputableInPolyTime.mapWith (hiter d) (polytime_buildLinSubTable Γ)
    (ComputableInPolyTime.snd encRawInstance encRawPoly)).of_enc_eq fun x ↦ ?_
  congr 1
  set linTbl := buildLinSubTable (domList D) x.1.1 D.card
    (stabilizePC D.card (langProjTable Γ) x.1)
  apply List.map_congr_left; intro t _
  have htk2 : ∀ e ∈ linTbl, e.2.2.take 2 = e.2.2 := fun e he ↦
    List.take_of_length_le (buildLinSubTable_tail_bounds D hΔD hKD hdom_rat x.1.1 _ e he).1
  have hstep_eq : ∀ i st, i < t.1.length →
      elimStep2 i linTbl t.1 st =
        (let v := t.1.getD i 0; let suff := t.1.drop (i + 1)
         match linTbl.find? (fun e ↦ e.1 == v) with
         | none => (rawPolyMonomMul 1 [v] st.1, st.2)
         | some e =>
             let cof := rawPolyMonomMul 1 suff st.1
             (rawPolyMulSmall st.1 e.2.2,
               if cof.isEmpty then st.2 else st.2 ++ [(cof, e.2.1)])) := by
    intro i st hi; simp only [elimStep2, hi, ↓reduceIte]
    cases hf : linTbl.find? _ with
    | none => rfl
    | some e => simp [rawPolyMulSmall_eq_foldl, htk2 e (List.mem_of_find?_eq_some hf)]
  have hfk : ∀ j,
      (List.range j).foldl (fun st i ↦ elimStep2 i linTbl t.1 st) (rawPolyConst t.2, []) =
      (List.range (min t.1.length j)).foldl (fun st i ↦
        let v := t.1.getD i 0; let suff := t.1.drop (i + 1)
        match linTbl.find? (fun e ↦ e.1 == v) with
        | none => (rawPolyMonomMul 1 [v] st.1, st.2)
        | some e =>
            let cof := rawPolyMonomMul 1 suff st.1
            (rawPolyMulSmall st.1 e.2.2,
              if cof.isEmpty then st.2 else st.2 ++ [(cof, e.2.1)]))
        (rawPolyConst t.2, []) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases hj : j < t.1.length
      · rw [Nat.min_eq_right (Nat.succ_le_of_lt hj), Nat.min_eq_right hj.le,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep_eq j _ hj]
      · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        simp [elimStep2, hj]
  exact (hfk d).symm

/-- `elimLinTerm` multiplies the common denominator by at most `Δ_D ^ d` and the `L¹` bound by at
most `(2 * K_D) ^ d`. -/
theorem elimLinTerm_bounded (D : Finset ℚ) (d : ℕ) {Δ_D K_D : ℕ}
    (hΔD : 1 ≤ Δ_D) (hKD : 2 ≤ K_D)
    (hdom_rat : ∀ q : ℚ,
      q = 0 ∨ q = 1 ∨ q = -1 ∨ q ∈ D ∨
      (∃ a ∈ D, ∃ b ∈ D, q = -(a + b) ∨ q = a * b ∨ q = -a ∨ q = -(a * b)) ∨
      (∃ a₁ ∈ D, ∃ a₂ ∈ D, ∃ b₁ ∈ D, ∃ b₂ ∈ D, q = (a₂ - a₁) / (b₂ - b₁) ∨
        q = a₁ - ((a₂ - a₁) / (b₂ - b₁)) * b₁) →
      q.den ∣ Δ_D ∧ |q| ≤ (K_D : ℚ))
    (n' : ℕ) (net' : RawNet) (t : RawTerm) {N Δ₀ M₀ : ℕ}
    (hΔ0 : 1 ≤ Δ₀) (hnN : n' ≤ N) (htN : ∀ v ∈ t.1, v < N)
    (htd : t.2.den ∣ Δ₀) (hta : |t.2| ≤ (M₀ : ℚ)) :
    RawPolyBounded N d (Δ₀ * Δ_D ^ d) ((M₀ * (2 * K_D) ^ d : ℕ) : ℚ)
      (elimLinTerm d (buildLinSubTable (domList D) n' D.card net') t).1 := by
  set linTbl := buildLinSubTable (domList D) n' D.card net'
  have hwf_mono : ∀ {p : RawPoly}, RawPoly.WF n' p → RawPoly.WF N p := fun hp ↦
    ⟨fun s hs ↦ ⟨⟨(hp.1 s hs).1.1, fun v hv ↦ ((hp.1 s hs).1.2 v hv).trans_le hnN⟩,
      (hp.1 s hs).2⟩, hp.2⟩
  have hstep_b : ∀ j : ℕ, j ≤ min t.1.length d →
      RawPolyBounded N j (Δ₀ * Δ_D ^ j) ((M₀ * (2 * K_D) ^ j : ℕ) : ℚ)
        ((List.range j).foldl (fun (st : RawPoly × RawCert) i ↦
          let v := t.1.getD i 0; let suff := t.1.drop (i + 1)
          match linTbl.find? (fun e ↦ e.1 == v) with
          | none => (rawPolyMonomMul 1 [v] st.1, st.2)
          | some e =>
              let cof := rawPolyMonomMul 1 suff st.1
              (rawPolyMulSmall st.1 e.2.2,
                if cof.isEmpty then st.2 else st.2 ++ [(cof, e.2.1)]))
          (rawPolyConst t.2, [])).1 := by
    intro j; induction j with
    | zero =>
      intro _; simp only [List.range_zero, List.foldl_nil, pow_zero, mul_one, rawPolyConst_eq_ite]
      split_ifs with h0
      · exact ⟨⟨by simp, .nil⟩, by simp, by positivity⟩
      · exact ⟨⟨fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨⟨.nil, by simp⟩, h0⟩,
            List.pairwise_singleton _ _⟩,
          fun s hs ↦ by rw [List.mem_singleton.1 hs]; exact ⟨le_rfl, htd⟩,
          by rw [List.map_singleton, List.sum_singleton]; exact hta⟩
    | succ j ih =>
      intro hj
      have hprev := ih (Nat.le_of_succ_le hj)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hjl : j < t.1.length := Nat.lt_of_succ_le (hj.trans (Nat.min_le_left _ _))
      have hvN : t.1.getD j 0 < N := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
        exact htN _ (List.getElem_mem hjl)
      have hΔj : 1 ≤ Δ_D * (Δ₀ * Δ_D ^ j) :=
        Nat.mul_pos hΔD (Nat.mul_pos hΔ0 (Nat.pow_pos hΔD))
      have hΔ_eq : Δ_D * (Δ₀ * Δ_D ^ j) = Δ₀ * Δ_D ^ (j + 1) := by rw [pow_succ]; ring
      dsimp only
      cases hf : linTbl.find? (fun e ↦ e.1 == t.1.getD j 0) with
      | none =>
        have h1le : |(1 : ℚ)| ≤ (2 * K_D : ℚ) := by
          rw [abs_one]; exact_mod_cast (by omega : 1 ≤ 2 * K_D)
        have hvw : RawMonom.WF N [t.1.getD j 0] :=
          ⟨List.pairwise_singleton _ _, fun v hv ↦ by rw [List.mem_singleton.1 hv]; exact hvN⟩
        have hb1 := rawPolyMonomMul_bounded (d₁ := 1) (hK := by positivity) (one_dvd Δ_D) h1le hvw
          (by simp) hprev
        rw [hΔ_eq, add_comm 1 j] at hb1
        refine ⟨hb1.1, hb1.2.1, hb1.2.2.trans_eq ?_⟩
        rw [pow_succ (2 * K_D) j]; push_cast; ring
      | some e =>
        obtain ⟨_, htvw, htvb, htvs⟩ :=
          buildLinSubTable_tail_bounds D hΔD hKD hdom_rat n' net' e (List.mem_of_find?_eq_some hf)
        have htvwN := hwf_mono htvw
        dsimp only; rw [rawPolyMulSmall_eq_foldl]
        have htv_fold : ∀ {p : RawPoly},
            RawPolyBounded N j (Δ₀ * Δ_D ^ j) ((M₀ * (2 * K_D) ^ j : ℕ) : ℚ) p →
            ∀ ls : RawPoly, (∀ s ∈ ls, s ∈ e.2.2) →
            RawPolyBounded N (j + 1) (Δ₀ * Δ_D ^ (j + 1))
              ((ls.map fun s ↦ |s.2|).sum * ((M₀ * (2 * K_D) ^ j : ℕ) : ℚ))
              (ls.foldl (fun acc s ↦ rawPolyAdd acc (rawPolyMonomMul s.2 s.1 p)) []) := by
          intro p hp_b ls; induction ls using List.reverseRecOn with
          | nil => exact fun _ ↦ ⟨⟨by simp, .nil⟩, by simp, by simp⟩
          | append_singleton rs s ihs =>
            intro hls; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hs_e := hls s (by simp)
            have h2 := rawPolyMonomMul_bounded (hK := abs_nonneg s.2)
              (htvb s hs_e).2 le_rfl (htvwN.1 s hs_e).1 (htvb s hs_e).1 hp_b
            rw [hΔ_eq, add_comm 1 j] at h2
            have h3 := rawPolyAdd_bounded (hΔ_eq ▸ hΔj)
              (ihs fun u hu ↦ hls u (List.mem_append_left _ hu)) h2
            refine ⟨h3.1, h3.2.1, h3.2.2.trans_eq ?_⟩
            rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; ring
        have hr := htv_fold hprev e.2.2 fun _ h ↦ h
        refine ⟨hr.1, hr.2.1, hr.2.2.trans ?_⟩
        refine (mul_le_mul_of_nonneg_right htvs (Nat.cast_nonneg _)).trans_eq ?_
        rw [pow_succ (2 * K_D) j]; push_cast; ring
  set k := min t.1.length d
  have hk : k ≤ d := Nat.min_le_right _ _
  obtain ⟨hw, hb, hs⟩ := hstep_b k le_rfl
  exact ⟨hw,
    fun s hs' ↦ ⟨(hb s hs').1.trans hk,
      (hb s hs').2.trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow Δ_D hk))⟩,
    hs.trans (by exact_mod_cast Nat.mul_le_mul_left M₀ (Nat.pow_le_pow_right (by omega) hk))⟩

/-- Variable-index bound on any raw input `x : RawInstance × RawPoly`. -/
theorem rawProveIn_var_bound (x : RawInstance × RawPoly) :
    x.1.1 ≤ (encProveIn x).length + 1 ∧
    ∀ t ∈ x.2, ∀ v ∈ t.1, v < (encProveIn x).length + 1 := by
  refine ⟨?_, fun t ht v hv ↦ ?_⟩
  · change x.1.1 ≤ (encPair encRawInstance encRawPoly x).length + 1
    rw [length_encPair]
    have h1 : (encUnary x.1.1).length ≤ (encRawInstance x.1).length := by
      change (encUnary x.1.1).length ≤ (encPair encUnary _ x.1).length
      rw [length_encPair]; omega
    simp only [encUnary_apply, List.length_replicate] at h1; omega
  · have h1 : (encUnary v).length ≤ (encRawMonom t.1).length :=
      SizedListEncoding.length_elem_le t.1 v hv
    have h2 : (encRawTerm t).length ≤ (encRawPoly x.2).length :=
      SizedListEncoding.length_elem_le x.2 t ht
    simp only [encUnary_apply, List.length_replicate] at h1
    change (encPair encRawMonom encRat t).length ≤ _ at h2
    change v < (encPair encRawInstance encRawPoly x).length + 1
    rw [length_encPair] at h2 ⊢; omega

/-- Polynomial-time computability of `cur0` and `cert0` after Stage 1. -/
theorem polytime_stage1CurCert {D : Finset ℚ} (Γ : Language D) (d : ℕ) :
    ComputableInPolyTime (fun x : RawInstance × RawPoly ↦
      let s1 := x.2.map (elimLinTerm d
        (buildLinSubTable (domList D) x.1.1 D.card (stabilizePC D.card (langProjTable Γ) x.1)))
      ((s1.map Prod.fst).foldl rawPolyAdd [], (s1.map Prod.snd).flatten))
      encProveIn (encPair encRawPoly encRawCert) := by
  obtain ⟨Δ_D, K_D, hΔD, hKD, hdom_rat⟩ := domain_rat_bounds D
  have hs1 := polytime_stage1Mapped Γ d
  have hcur0 := polytime_sumBoundedPolys d
    (ComputableInPolyTime.const (encOut := encRawPoly) [])
    ((ComputableInPolyTime.map (ComputableInPolyTime.fst encRawPoly encRawCert)).comp hs1)
    ⟨Δ_D ^ d + (2 * K_D) ^ d + 8, 1, fun x ↦ by
      obtain ⟨hnN, htN⟩ := rawProveIn_var_bound x
      obtain ⟨Δ₀, M₀, hΔ0, hlΔ0, hlM0, hrf_b, _⟩ := rawPoly_input_denom_l1 x.2
      have hrfL : (encRawPoly x.2).length ≤ (encProveIn x).length := by
        change _ ≤ (encPair encRawInstance encRawPoly x).length; rw [length_encPair]; omega
      have hlin_bound : ∀ a b : ℕ, a ≤ 2 * (encProveIn x).length + 2 →
          b ≤ Δ_D ^ d + (2 * K_D) ^ d →
          a + b ≤ (Δ_D ^ d + (2 * K_D) ^ d + 8) * ((encProveIn x).length + 1) ^ 1 := by
        intro a b ha hb; rw [pow_one, Nat.mul_add, Nat.mul_one]
        have : 8 * (encProveIn x).length ≤
            (Δ_D ^ d + (2 * K_D) ^ d + 8) * (encProveIn x).length :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hsz1 : (Δ₀ * Δ_D ^ d).size ≤
          (Δ_D ^ d + (2 * K_D) ^ d + 8) * ((encProveIn x).length + 1) ^ 1 :=
        (size_mul_le Δ₀ (Δ_D ^ d)).trans
          ((Nat.add_le_add le_rfl (Nat.size_le.2 Nat.lt_two_pow_self)).trans
            (hlin_bound _ _ (by omega) (by omega)))
      have hsz2 : (M₀ * (2 * K_D) ^ d).size ≤
          (Δ_D ^ d + (2 * K_D) ^ d + 8) * ((encProveIn x).length + 1) ^ 1 :=
        (size_mul_le M₀ ((2 * K_D) ^ d)).trans
          ((Nat.add_le_add le_rfl (Nat.size_le.2 Nat.lt_two_pow_self)).trans
            (hlin_bound _ _ (by omega) (by omega)))
      refine ⟨(encProveIn x).length + 1, Δ₀ * Δ_D ^ d, 0, M₀ * (2 * K_D) ^ d,
        Nat.mul_pos hΔ0 (Nat.pow_pos hΔD),
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_eq (by rw [pow_one]),
        hsz1, by simp, hsz2, ⟨⟨by simp, .nil⟩, by simp, by simp⟩, fun p hp ↦ ?_⟩
      dsimp only [Function.comp_apply] at hp
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hpr
      exact elimLinTerm_bounded D d hΔD hKD hdom_rat x.1.1 _ t hΔ0 hnN (htN t ht)
        (hrf_b t ht).1 (hrf_b t ht).2⟩
  have hcert0 := (ComputableInPolyTime.flatten encRawCertEntry).comp
    ((ComputableInPolyTime.map (ComputableInPolyTime.snd encRawPoly encRawCert)).comp hs1)
  exact hcur0.prod hcert0

/-- Build the CPC block list `[(Y_i, idxPts_i), …]` for Stage 2a. -/
@[expose]
def buildCPCBlks (n m : ℕ) (net : RawNet) : List (List ℕ × List (List ℕ)) :=
  (cpcRawClasses n m net).map fun xi ↦
    let Y := (cpcColumnSplit n m net xi).2
    (Y, cpcIdxPts n m net xi Y)

/-- Map characterization of `buildCPCBlks`. -/
theorem buildCPCBlks_eq_map (n m : ℕ) (net : RawNet) :
    buildCPCBlks n m net =
      (cpcRawClasses n m net).map fun xi ↦
        let Y := (cpcColumnSplit n m net xi).2
        (Y, cpcIdxPts n m net xi Y) := rfl

/-- Build the quadratic generator list `quadG = s2DomG ++ fanG` for Stage 2b. -/
@[expose]
def buildQuadG (dl : List ℚ) (n m : ℕ) (net : RawNet) : List RawPoly :=
  let s2Cls := size2RawClasses n m net
  let s2DomG : List RawPoly := s2Cls.map fun e ↦
    let r := e.getLastD 0
    let sr := netDomIndices n m net r
    rawDomainPoly r [dl.getD (sr.getD 0 0) 0, dl.getD (sr.getD 1 0) 0]
  let allReps := (s2Cls.map fun e ↦ [e.getLastD 0]) ++ (buildCPCBlks n m net).map Prod.fst
  let fanG : List RawPoly :=
    (List.range allReps.length).flatMap fun i ↦
      ((List.range allReps.length).filter fun j ↦ decide (i < j)).flatMap fun j ↦
        crossTwoFanRawGB dl n m net (allReps.getD i []) (allReps.getD j [])
  s2DomG ++ fanG

/-- Append characterization of `buildQuadG`. -/
theorem buildQuadG_eq_append (dl : List ℚ) (n m : ℕ) (net : RawNet) :
    buildQuadG dl n m net =
      let s2Cls := size2RawClasses n m net
      let s2DomG : List RawPoly := s2Cls.map fun e ↦
        let r := e.getLastD 0
        let sr := netDomIndices n m net r
        rawDomainPoly r [dl.getD (sr.getD 0 0) 0, dl.getD (sr.getD 1 0) 0]
      let allReps := (s2Cls.map fun e ↦ [e.getLastD 0]) ++ (buildCPCBlks n m net).map Prod.fst
      let fanG : List RawPoly :=
        (List.range allReps.length).flatMap fun i ↦
          ((List.range allReps.length).filter fun j ↦ decide (i < j)).flatMap fun j ↦
            crossTwoFanRawGB dl n m net (allReps.getD i []) (allReps.getD j [])
      s2DomG ++ fanG := rfl

/-- Polynomial-time computability of `buildCPCBlks`. -/
theorem polytime_cpcBlks {D : Finset ℚ} (Γ : Language D) :
    ComputableInPolyTime (fun x : RawInstance × RawPoly ↦
      buildCPCBlks x.1.1 D.card (stabilizePC D.card (langProjTable Γ) x.1))
      encProveIn (encList encCPCBlk) := by
  let m := D.card
  let encA := encPair (encPair encUnary encRawNet) (encList encUnary)
  have hY := (polytime_cpcColumnSplit m).snd'
  have hp0 := (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp
    (ComputableInPolyTime.snd (encPair encUnary encRawNet) (encList encUnary))
  have hsp0 := (polytime_netDomIndices m).comp ((ComputableInPolyTime.fst _ _).prod hp0)
  let encAU := encPair encA encUnary
  have hf := ComputableInPolyTime.fst encAU encUnary
  have hs := ComputableInPolyTime.snd encAU encUnary
  have hrow := ComputableInPolyTime.mapWith
    ((polytime_netPermPartner m).comp
      (hf.fst'.fst'.prod (((hp0.comp hf.fst').prod hs).prod hf.snd')))
    ComputableInPolyTime.id' (hY.comp (ComputableInPolyTime.fst encA encUnary))
  have hblk1 : ComputableInPolyTime (fun r : (ℕ × RawNet) × List ℕ ↦
      let Y := (cpcColumnSplit r.1.1 m r.1.2 r.2).2
      (Y, cpcIdxPts r.1.1 m r.1.2 r.2 Y)) encA encCPCBlk :=
    hY.prod (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id' hsp0)
  have hri := ComputableInPolyTime.fst encRawInstance encRawPoly
  have hstab := polytime_stabilizePC m (langProjTable_wf Γ)
  generalize stabilizePC m (langProjTable Γ) = stab at hstab ⊢
  have hnet := hri.fst'.prod (hstab.comp hri)
  exact (ComputableInPolyTime.mapWith
    (hblk1.comp ((hnet.comp (ComputableInPolyTime.fst encProveIn (encList encUnary))).prod
      (ComputableInPolyTime.snd encProveIn (encList encUnary))))
    ComputableInPolyTime.id' ((polytime_buildPermClasses m 3 0).comp hnet)).of_enc_eq
    fun _ ↦ rfl

/-- Polynomial-time computability of `buildQuadG`. -/
theorem polytime_quadG {D : Finset ℚ} (Γ : Language D) :
    ComputableInPolyTime (fun x : RawInstance × RawPoly ↦
      buildQuadG (domList D) x.1.1 D.card (stabilizePC D.card (langProjTable Γ) x.1))
      encProveIn (encList encRawPoly) := by
  let m := D.card; let dl := domList D
  have hcb := polytime_cpcBlks Γ
  have hstab := polytime_stabilizePC m (langProjTable_wf Γ)
  generalize stabilizePC m (langProjTable Γ) = stab at hstab hcb ⊢
  have hri := ComputableInPolyTime.fst encRawInstance encRawPoly
  have hnet := hri.fst'.prod (hstab.comp hri)
  have hs2Cls := (polytime_buildPermClasses m 2 2).comp hnet
  have hr1 := polytime_getLastD0.comp (ComputableInPolyTime.snd encProveIn (encList encUnary))
  have hsr1 := (polytime_netDomIndices m).comp
    ((hnet.comp (ComputableInPolyTime.fst encProveIn (encList encUnary))).prod hr1)
  have hgetU := ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0
  have hs2d := ComputableInPolyTime.mapWith
    (polytime_rawDomainPoly2.comp (hr1.prod
      (((polytime_dlLookup dl).comp
        (hgetU.comp (hsr1.prod (ComputableInPolyTime.const (encOut := encUnary) 0)))).prod
       ((polytime_dlLookup dl).comp
        (hgetU.comp (hsr1.prod (ComputableInPolyTime.const (encOut := encUnary) 1)))))))
    ComputableInPolyTime.id' hs2Cls
  have hallR := (ComputableInPolyTime.listAppend (encList encUnary)).comp
    (((ComputableInPolyTime.map
        ((polytime_listSingleton encUnary).comp polytime_getLastD0)).comp hs2Cls).prod
     ((ComputableInPolyTime.map
        (ComputableInPolyTime.fst (encList encUnary) (encList (encList encUnary)))).comp hcb))
  have hrR := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list (encList encUnary)).comp hallR)
  have hgetR := ComputableInPolyTime.listGetD
    (encA := encList encUnary) (encL := encList (encList encUnary)) []
  let encIU := encPair encProveIn encUnary
  have hff := ComputableInPolyTime.fst encIU encUnary
  have hfs := ComputableInPolyTime.snd encIU encUnary
  have hinner := (ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith
      ((polytime_crossTwoFanRawGB dl m).comp
        ((hnet.comp hff.fst').prod
         ((hgetR.comp ((hallR.comp hff.fst').prod hff.snd')).prod
          (hgetR.comp ((hallR.comp hff.fst').prod hfs)))))
      ComputableInPolyTime.id'
      (ComputableInPolyTime.filterWith
        (polytime_unaryLt.comp (hff.snd'.prod hfs))
        ComputableInPolyTime.id' (hrR.comp (ComputableInPolyTime.fst encProveIn encUnary))))
  have hfan := (ComputableInPolyTime.flatten encRawPoly).comp
    (ComputableInPolyTime.mapWith hinner ComputableInPolyTime.id' hrR)
  exact ((ComputableInPolyTime.listAppend encRawPoly).comp (hs2d.prod hfan)).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time computability of `reduceTermOneCPC D d`. -/
theorem polytime_reduceTermOneCPC (D : Finset ℚ) (d : ℕ) :
    ComputableInPolyTime (fun x : (List ℕ × List (List ℕ)) × RawTerm ↦
      reduceTermOneCPC D d x.1 x.2)
      (encPair encCPCBlk encRawTerm) (encPair encRawPoly encRawCert) := by
  let encX := encPair encCPCBlk encRawTerm
  have hdiv_poly := (cpcLocalDivLookup_spec D d).1
  have hY := (ComputableInPolyTime.fst encCPCBlk encRawTerm).fst'
  have hidx := (ComputableInPolyTime.fst encCPCBlk encRawTerm).snd'
  have ht := ComputableInPolyTime.snd encCPCBlk encRawTerm
  have hlenY := (ComputableInPolyTime.length_list encUnary).comp hY
  have hgetU := ComputableInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0
  let encXU := encPair encX encUnary
  have hfltI := ComputableInPolyTime.filterWith
    (polytime_unaryEq.comp
      ((hgetU.comp ((hY.comp (ComputableInPolyTime.fst encXU encUnary).fst').prod
        (ComputableInPolyTime.snd encXU encUnary))).prod
       (ComputableInPolyTime.fst encXU encUnary).snd'))
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hlenY.comp (ComputableInPolyTime.fst encX encUnary)))
  have honeV := ((ComputableInPolyTime.listIsEmpty' encUnary).comp hfltI).ite
    (ComputableInPolyTime.const (encOut := encList encUnary) [])
    ((polytime_listSingleton encUnary).comp
      ((ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp hfltI))
  have hloc : ComputableInPolyTime (fun x : (List ℕ × List (List ℕ)) × RawTerm ↦
      (splitMonomOnY x.1.1 x.2.1).1) encX encRawMonom :=
    ((ComputableInPolyTime.flatten encUnary).comp
      (ComputableInPolyTime.mapWith honeV ComputableInPolyTime.id' ht.fst')).of_enc_eq fun x ↦ by
      congr 1
      have hfm : ∀ (ls : List ℕ) (g : ℕ → Option ℕ),
          ls.filterMap g =
            (ls.map fun v ↦ match g v with | none => [] | some a => [a]).flatten := by
        intro ls g; induction ls with
        | nil => rfl
        | cons v vs ih => cases gv : g v <;> simp [gv, ih]
      have hf : ∀ (ls : List ℕ) (p : ℕ → Bool), ls.find? p = (ls.filter p).head? := by
        intro ls p; induction ls with
        | nil => rfl
        | cons a as ih =>
          rw [List.find?_cons, List.filter_cons]; cases p a
          · exact ih
          · rfl
      dsimp only [Function.comp_apply]
      rw [splitMonomOnY_eq_pair]; dsimp only; rw [hfm]
      congr 1; apply List.map_congr_left; intro v _
      rw [hf]
      change (match ((List.range x.1.1.length).filter fun i ↦ x.1.1.getD i 0 == v).head? with
          | none => [] | some a => [a]) =
        if ((List.range x.1.1.length).filter fun i ↦ x.1.1.getD i 0 == v).isEmpty = true then []
        else [((List.range x.1.1.length).filter fun i ↦ x.1.1.getD i 0 == v).headD 0]
      generalize ((List.range x.1.1.length).filter fun i ↦ x.1.1.getD i 0 == v) = fl
      cases fl <;> rfl
  have hout : ComputableInPolyTime (fun x : (List ℕ × List (List ℕ)) × RawTerm ↦
      (splitMonomOnY x.1.1 x.2.1).2) encX encRawMonom :=
    ComputableInPolyTime.filterWith
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWith
        (polytime_unaryEq.comp ((ComputableInPolyTime.snd encXU encUnary).prod
          (ComputableInPolyTime.fst encXU encUnary).snd'))
        ComputableInPolyTime.id' (hY.comp (ComputableInPolyTime.fst encX encUnary))))
      ComputableInPolyTime.id' ht.fst'
  have hres := hdiv_poly.comp ((hlenY.prod hidx).prod hloc)
  have hremP := polytime_rawPolyMonomMul.comp
    ((ht.snd'.prod hout).prod (polytime_embedRawPoly.comp (hY.prod hres.fst')))
  have hembM : ComputableInPolyTime (fun y : List ℕ × RawMonom ↦ embedRawMonom y.1 y.2)
      (encPair (encList encUnary) encRawMonom) encRawMonom :=
    ComputableInPolyTime.mapWith
      (hgetU.comp ((ComputableInPolyTime.fst (encList encUnary) encUnary).prod
        (ComputableInPolyTime.snd (encList encUnary) encUnary)))
      (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  let encS := encPair encRawTerm encRawPoly
  have hctx := ComputableInPolyTime.fst encX encS
  have hs := ComputableInPolyTime.snd encX encS
  have hq := ComputableInPolyTime.rat_mul.comp ((ht.snd'.comp hctx).prod hs.fst'.snd')
  have hmm := polytime_rawMonomMul.comp
    ((hout.comp hctx).prod (hembM.comp ((hY.comp hctx).prod hs.fst'.fst')))
  have hcof := polytime_rawPolyMonom.comp (hmm.prod hq)
  have heg := polytime_embedRawPoly.comp ((hY.comp hctx).prod hs.snd')
  have hcertStep := ((ComputableInPolyTime.listIsEmpty' encRawTerm).comp hcof).ite
    (ComputableInPolyTime.const (encOut := encRawCert) [])
    ((polytime_listSingleton encRawCertEntry).comp (hcof.prod heg))
  have hnewC := (ComputableInPolyTime.flatten encRawCertEntry).comp
    (ComputableInPolyTime.mapWith hcertStep ComputableInPolyTime.id' hres.snd')
  refine (((ComputableInPolyTime.listIsEmpty' encUnary).comp hloc).ite
    (((polytime_listSingleton encRawTerm).comp ht).prod
     (ComputableInPolyTime.const (encOut := encRawCert) []))
    (hremP.prod hnewC)).of_enc_eq fun x ↦ ?_
  have hfm : ∀ (ls : List ((RawMonom × ℚ) × RawPoly)) (g : _ → Option (RawPoly × RawPoly)),
      ls.filterMap g =
        (ls.map fun s ↦ match g s with | none => [] | some a => [a]).flatten := by
    intro ls g; induction ls with
    | nil => rfl
    | cons s ss ih => cases gs : g s <;> simp [gs, ih]
  congr 1
  have hloc_eq : (fun x : (List ℕ × List (List ℕ)) × RawTerm ↦ (splitMonomOnY x.1.1 x.2.1).1) x =
      (splitMonomOnY x.1.1 x.2.1).1 := rfl
  by_cases hc : (splitMonomOnY x.1.1 x.2.1).1.isEmpty = true
  · change (if (splitMonomOnY x.1.1 x.2.1).1.isEmpty = true then _ else _) =
      if (splitMonomOnY x.1.1 x.2.1).1.isEmpty = true then _ else _
    rw [ite_eq_left hc, ite_eq_left hc]; rfl
  · change (if (splitMonomOnY x.1.1 x.2.1).1.isEmpty = true then _ else _) =
      if (splitMonomOnY x.1.1 x.2.1).1.isEmpty = true then _ else _
    rw [ite_eq_right hc, ite_eq_right hc]
    dsimp only [Function.comp_apply]
    congr 1; rw [hfm]; congr 1; apply List.map_congr_left; intro s _
    split_ifs <;> rfl

private theorem polytime_sumConst (K : ℕ) :
    ComputableInPolyTime (fun ps : List RawPoly ↦ (ps.take K).foldl rawPolyAdd [])
      (encList encRawPoly) encRawPoly := by
  induction K with
  | zero => exact ComputableInPolyTime.const (encOut := encRawPoly) []
  | succ K ih =>
    have hgetP := ComputableInPolyTime.listGetD
      (encA := encRawPoly) (encL := encList encRawPoly) []
    refine ((polytime_unaryLt.comp
        ((ComputableInPolyTime.const (encOut := encUnary) K).prod
         ((ComputableInPolyTime.length_list encRawPoly).comp ComputableInPolyTime.id'))).ite
      (polytime_rawPolyAdd.comp (ih.prod
        (hgetP.comp (ComputableInPolyTime.id'.prod
          (ComputableInPolyTime.const (encOut := encUnary) K)))))
      ih).of_enc_eq fun ps ↦ congrArg encRawPoly ?_
    dsimp only [Function.comp_apply]
    by_cases h : K < ps.length
    · rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [decide_eq_true h, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h, Option.getD_some]
    · have hle := le_of_not_gt h
      rw [List.take_of_length_le (hle.trans (Nat.le_succ K)), List.take_of_length_le hle]
      simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]

/-- Polynomial-time computability of `reduceTermAllCPC D d`. -/
theorem polytime_reduceTermAllCPC (D : Finset ℚ) (d : ℕ) :
    ComputableInPolyTime
      (fun x : List (List ℕ × List (List ℕ)) × RawTerm ↦ reduceTermAllCPC D d x.1 x.2)
      (encPair (encList encCPCBlk) encRawTerm) (encPair encRawPoly encRawCert) := by
  obtain ⟨_, _, _, ⟨_, _, L_C, _, _, hLC, hdiv_bnd⟩⟩ := cpcLocalDivLookup_spec D d
  have hlen_one : ∀ blk t, (reduceTermOneCPC D d blk t).1.length ≤ L_C := fun blk t ↦ by
    rw [reduceTermOneCPC_eq_ite]; dsimp only; split_ifs
    · simpa using hLC
    · rw [rawPolyMonomMul_eq_ite]; split_ifs
      · exact Nat.zero_le _
      · simp only [List.length_map, embedRawPoly_eq_map]; exact (hdiv_bnd _).1
  have hlen_sum : ∀ ps : List RawPoly,
      (ps.foldl rawPolyAdd []).length ≤ (ps.map List.length).sum := by
    intro ps; induction ps using List.reverseRecOn with
    | nil => simp
    | append_singleton rs p ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      exact (length_rawPolyAdd_le _ p).trans (Nat.add_le_add_right ih _)
  let encX := encPair (encList encCPCBlk) encRawTerm
  let encXB := encPair encX encCPCBlk
  let encXBU := encPair encXB encUnary
  have htouched : ComputableInPolyTime (fun x : List (List ℕ × List (List ℕ)) × RawTerm ↦
      x.1.filter fun blk ↦ x.2.1.any fun v ↦ blk.1.any fun y ↦ y == v)
      encX (encList encCPCBlk) :=
    ComputableInPolyTime.filterWith
      (ComputableInPolyTime.anyWith
        (ComputableInPolyTime.anyWith
          (polytime_unaryEq.comp
            ((ComputableInPolyTime.snd encXBU encUnary).prod
             (ComputableInPolyTime.fst encXBU encUnary).snd'))
          ComputableInPolyTime.id' (ComputableInPolyTime.fst encXB encUnary).snd'.fst')
        ComputableInPolyTime.id' (ComputableInPolyTime.fst encX encCPCBlk).snd'.fst')
      ComputableInPolyTime.id' (ComputableInPolyTime.fst _ _)
  let stepC (k : ℕ) (tch : List (List ℕ × List (List ℕ))) (st : RawPoly × RawCert) :
      RawPoly × RawCert :=
    if k < tch.length then
      let mapped := st.1.map (reduceTermOneCPC D d (tch.getD k ([], [])))
      ((mapped.map Prod.fst).foldl rawPolyAdd [], st.2 ++ (mapped.map Prod.snd).flatten)
    else st
  have hiterC : ∀ k : ℕ,
      (∀ tch t, ((List.range k).foldl (fun st i ↦ stepC i tch st) ([t], [])).1.length ≤
        L_C ^ k) ∧
      ComputableInPolyTime (fun x : List (List ℕ × List (List ℕ)) × RawTerm ↦
        (List.range k).foldl (fun st i ↦ stepC i
          (x.1.filter fun blk ↦ x.2.1.any fun v ↦ blk.1.any fun y ↦ y == v) st) ([x.2], []))
        encX (encPair encRawPoly encRawCert) := by
    intro k; induction k with
    | zero =>
      exact ⟨by simp,
        ((polytime_listSingleton encRawTerm).comp (ComputableInPolyTime.snd _ _)).prod
          (ComputableInPolyTime.const (encOut := encRawCert) [])⟩
    | succ k ih =>
      obtain ⟨hlk, hpk⟩ := ih
      have hlen_next : ∀ tch t,
          ((List.range (k + 1)).foldl (fun st i ↦ stepC i tch st) ([t], [])).1.length ≤
            L_C ^ (k + 1) := fun tch t ↦ by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [stepC]; split_ifs
        · refine (hlen_sum _).trans ?_
          set prev := ((List.range k).foldl (fun st i ↦ stepC i tch st) ([t], [])).1
          have hbe : ∀ ls : RawPoly,
              ((ls.map (reduceTermOneCPC D d (tch.getD k ([], [])))).map
                (List.length ∘ Prod.fst)).sum ≤ ls.length * L_C := by
            intro ls; induction ls with
            | nil => simp
            | cons u us ihu =>
              simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons]
              have := hlen_one (tch.getD k ([], [])) u; nlinarith
          calc (((prev.map (reduceTermOneCPC D d (tch.getD k ([], [])))).map Prod.fst).map
                  List.length).sum
              ≤ prev.length * L_C := by
                rw [List.map_map]; exact hbe prev
            _ ≤ L_C ^ k * L_C := Nat.mul_le_mul_right _ (hlk tch t)
            _ = L_C ^ (k + 1) := (pow_succ L_C k).symm
        · exact (hlk tch t).trans (Nat.pow_le_pow_right hLC (Nat.le_succ k))
      have hblk := (ComputableInPolyTime.listGetD
        (encA := encCPCBlk) (encL := encList encCPCBlk) ([], [])).comp
        (htouched.prod (ComputableInPolyTime.const (encOut := encUnary) k))
      have hmapped := ComputableInPolyTime.mapWith (polytime_reduceTermOneCPC D d) hblk hpk.fst'
      have hnextP := (polytime_sumConst (L_C ^ k)).comp
        ((ComputableInPolyTime.map (ComputableInPolyTime.fst encRawPoly encRawCert)).comp hmapped)
      have hnextC := (ComputableInPolyTime.listAppend encRawCertEntry).comp
        (hpk.snd'.prod ((ComputableInPolyTime.flatten encRawCertEntry).comp
          ((ComputableInPolyTime.map
            (ComputableInPolyTime.snd encRawPoly encRawCert)).comp hmapped)))
      refine ⟨hlen_next, ((polytime_unaryLt.comp
          ((ComputableInPolyTime.const (encOut := encUnary) k).prod
           ((ComputableInPolyTime.length_list encCPCBlk).comp htouched))).ite
        (hnextP.prod hnextC) hpk).of_enc_eq fun x ↦ ?_⟩
      congr 1
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [stepC, Function.comp_apply]
      by_cases hk : k < (x.1.filter fun blk ↦ x.2.1.any fun v ↦ blk.1.any fun y ↦ y == v).length
      · rw [ite_eq_left hk, ite_eq_left (decide_eq_true hk)]
        congr 1
        rw [List.take_of_length_le (by rw [List.length_map, List.length_map]; exact hlk _ x.2)]
      · rw [ite_eq_right hk, ite_eq_right (by simp [hk])]
  refine (hiterC d).2.of_enc_eq fun x ↦ congrArg _ ?_
  set flt := x.1.filter fun blk ↦ x.2.1.any fun v ↦ blk.1.any fun y ↦ y == v
  have hfk : ∀ j, (List.range j).foldl (fun st i ↦ stepC i flt st) ([x.2], []) =
      (flt.take j).foldl (fun (st : RawPoly × RawCert) blk ↦
        let mapped := st.1.map (reduceTermOneCPC D d blk)
        ((mapped.map Prod.fst).foldl rawPolyAdd [], st.2 ++ (mapped.map Prod.snd).flatten))
        ([x.2], []) := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      by_cases hj : j < flt.length
      · rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [stepC, hj, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj, Option.getD_some]
      · have hle := le_of_not_gt hj
        rw [List.take_of_length_le (hle.trans (Nat.le_succ j)), List.take_of_length_le hle]
        simp only [stepC, hj, ↓reduceIte]
  exact (hfk d).symm

/-- Characterization of `dualDiscProveRaw` in terms of `buildCPCBlks` and `buildQuadG`. -/
theorem dualDiscProveRaw_eq_stage2 (D : Finset ℚ) (d : ℕ) (tbl : LangProjTable)
    (inp : RawInstance × RawPoly) :
    dualDiscProveRaw D d tbl inp =
      if rawHasEmptyRel tbl inp.1 then
        if inp.2.isEmpty then some [] else some [(inp.2, [([], 1)])]
      else if inp.1.1 = 0 then
        if inp.2.isEmpty then some [] else none
      else if D.card = 0 then
        if inp.2.isEmpty then some [] else some [(inp.2, [([], 1)])]
      else
        let net := stabilizePC D.card tbl inp.1
        if netHasEmptyDom inp.1.1 D.card net then
          if inp.2.isEmpty then some [] else some [(inp.2, [([], 1)])]
        else
          let s1 := inp.2.map (elimLinTerm d (buildLinSubTable (domList D) inp.1.1 D.card net))
          let fin := ((List.range (d + 1)).reverse).foldl
            (reduceOneLevel D d (buildCPCBlks inp.1.1 D.card net)
              (buildQuadG (domList D) inp.1.1 D.card net))
            ((s1.map Prod.fst).foldl rawPolyAdd [], [], (s1.map Prod.snd).flatten)
          if fin.2.1.isEmpty then some fin.2.2 else none := rfl

end CertPolyStage1

end Papers.arxiv_2410_22102
