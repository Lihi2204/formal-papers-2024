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

public import Papers.arxiv_2410_22102.MinorityAlg
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.2.2: Algorithm 1 Prefix Invariant and Lemma 3.6 (`lem:C`)

This module proves the complete structural, algebraic, and coefficient-size prefix invariant
`runAlg1_prefix_invariant` of Algorithm 1 (`alg:conversion`) and deduces Lemma 3.6 (`lem:C`,
`lemma_C`).

## Main results

* `Papers.arxiv_2410_22102.runAlg1_prefix_invariant`: prefix invariant of Algorithm 1, including
  monicity, ideal membership, Walsh–Hadamard dictionary equivalence, constant-in-`n` dyadic
  coefficient bounds, and the single-`±1`-same-degree-tail property.
* `Papers.arxiv_2410_22102.lemma_C`: Lemma 3.6 (`lem:C`, `main.tex:773–775`).
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open scoped _root_.MonomialOrder

section ConversionInvariant

/-- Algorithm 1 state after processing `consumed` monomials with RREF table `pivots`. -/
abbrev alg1PrefixState (n : ℕ) (pivots : List (ℕ × BVRow)) (consumed : List RawMonom) :
    Alg1State :=
  runAlg1OnMonoms n (pivotsToVarExpr n pivots) consumed

/-- Dictionary entry `idx` of Algorithm 1's state after `consumed` monomials. -/
abbrev alg1DictAt (n : ℕ) (pivots : List (ℕ × BVRow)) (consumed : List RawMonom) (idx : ℕ) :
    List Bool × RawPoly :=
  (alg1PrefixState n pivots consumed).2.getD idx ([], [])

/-- Complete loop invariant for `alg1Step` over any prefix `consumed` of `enumMonomsPosUpTo n d`. -/
theorem runAlg1_prefix_invariant {Γ : Language booleanDomain} {hΓ : Γ.IsMinorityClosed}
    (C : Instance Γ) {pivots : List (ℕ × BVRow)}
    (heq_piv : gf2RREFPivots C.numVars
      (compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C)) = some pivots)
    (d : ℕ) (consumed : List RawMonom) (hpref : consumed <+: enumMonomsPosUpTo C.numVars d) :
    ∃ B : List RawMonom,
      (alg1PrefixState C.numVars pivots consumed).1.length +
          (alg1PrefixState C.numVars pivots consumed).2.length ≤ consumed.length + 1 ∧
      (alg1PrefixState C.numVars pivots consumed).2.length = B.length ∧
      ((alg1PrefixState C.numVars pivots consumed).2.map Prod.fst).Nodup ∧
      (∀ kv ∈ (alg1PrefixState C.numVars pivots consumed).2,
        kv.1.length = C.numVars ∧ (∀ q ∈ pivots, kv.1.getD q.1 false = false)) ∧
      (∀ idx (hi : idx < B.length),
        RawMonom.WF C.numVars B[idx] ∧ B[idx].length ≤ d ∧
        (alg1DictAt C.numVars pivots consumed idx).1 =
          monomCharMask C.numVars (pivotsToVarExpr C.numVars pivots) B[idx] ∧
        RawPoly.WF C.numVars (alg1DictAt C.numVars pivots consumed idx).2 ∧
        (alg1DictAt C.numVars pivots consumed idx).2.length ≤ puTermBound B[idx].length ∧
        (rawToMvPoly C.numVars (alg1DictAt C.numVars pivots consumed idx).2 -
          whChar (maskSupport C.numVars (alg1DictAt C.numVars pivots consumed idx).1) ∈
          C.combinatorialIdeal) ∧
        (∀ t ∈ (alg1DictAt C.numVars pivots consumed idx).2,
          t.1 ∈ B ∧ (t.1 = B[idx] ∨ rawMonomLt t.1 B[idx] = true) ∧
          t.2.den = 1 ∧ t.2.num.natAbs ≤ puNumBound B[idx].length) ∧
        (B[idx] = [] ∧ (alg1DictAt C.numVars pivots consumed idx).2 = [([], 1)] ∨
         1 ≤ B[idx].length ∧
           ∃ s : ℚ, (s = (2 : ℚ) ^ B[idx].length ∨ s = -((2 : ℚ) ^ B[idx].length)) ∧
             (alg1DictAt C.numVars pivots consumed idx).2 =
               (B[idx], s) :: (alg1DictAt C.numVars pivots consumed idx).2.tail ∧
             ∀ t ∈ (alg1DictAt C.numVars pivots consumed idx).2.tail,
               t.1.length < B[idx].length)) ∧
      (∀ b ∈ B, b = [] ∨ b ∈ consumed) ∧
      (∀ g ∈ (alg1PrefixState C.numVars pivots consumed).1,
        IsMinorityBasisPoly C d B g ∧ (g.headD ([], 0)).1 ∈ consumed) ∧
      (∀ g ∈ (alg1PrefixState C.numVars pivots consumed).1, ∀ b ∈ B,
        ¬ rawToMonom C.numVars (g.headD ([], 0)).1 ≤ rawToMonom C.numVars b) ∧
      ((alg1PrefixState C.numVars pivots consumed).1.Pairwise fun g₁ g₂ ↦
        ¬ rawToMonom C.numVars (g₁.headD ([], 0)).1 ≤ rawToMonom C.numVars (g₂.headD ([], 0)).1 ∧
        ¬ rawToMonom C.numVars (g₂.headD ([], 0)).1 ≤ rawToMonom C.numVars (g₁.headD ([], 0)).1) ∧
      (∀ m ∈ consumed,
        (∃ g ∈ (alg1PrefixState C.numVars pivots consumed).1,
          rawToMonom C.numVars (g.headD ([], 0)).1 ≤ rawToMonom C.numVars m) ∨
        (m ∈ B ∧ monomCharMask C.numVars (pivotsToVarExpr C.numVars pivots) m ∈
          (alg1PrefixState C.numVars pivots consumed).2.map Prod.fst)) ∧
      (∀ m, m = [] ∨ m ∈ consumed →
        (¬ ∃ g ∈ (alg1PrefixState C.numVars pivots consumed).1,
          rawToMonom C.numVars (g.headD ([], 0)).1 ≤ rawToMonom C.numVars m) →
        monomCharMask C.numVars (pivotsToVarExpr C.numVars pivots) m ∈
          (alg1PrefixState C.numVars pivots consumed).2.map Prod.fst) := by
  dsimp only [alg1PrefixState, alg1DictAt]
  set n := C.numVars
  obtain ⟨heqs_len, heqs_sol⟩ := compileMinorityEqs_spec hΓ C
  obtain ⟨hpiv, _, hpiv_sol⟩ := (gf2RREFPivots_spec n _ heqs_len).2 pivots heq_piv
  obtain ⟨hve_len, hve_rows, hve_eval⟩ := pivotsToVarExpr_spec hpiv
  set varExpr := pivotsToVarExpr n pivots
  obtain ⟨henum_mem, henum_pw, _⟩ := enumMonomsPosUpTo_spec n d
  have hve_basic : varExpr.length = n ∧ ∀ e ∈ varExpr, e.1.length = n :=
    ⟨hve_len, fun e he ↦ (hve_rows e he).1⟩
  have hmask_free : ∀ q : RawMonom,
      (monomCharMask n varExpr q).length = n ∧
        ∀ pr ∈ pivots, (monomCharMask n varExpr q).getD pr.1 false = false := by
    intro q
    induction q using List.reverseRecOn with
    | nil =>
      exact ⟨by simp [monomCharMask_nil, zeroBits_eq_replicate], fun pr hpr ↦ by
        have hlt := hpiv.pivot_lt pr hpr
        simp [monomCharMask_nil, zeroBits_eq_replicate, List.getD_eq_getElem?_getD, hlt]⟩
    | append_singleton qs i ih =>
      rw [monomCharMask_append_singleton]
      let e := varExpr.getD i (zeroBits n, false)
      have he : e.1.length = n ∧ ∀ pr ∈ pivots, e.1.getD pr.1 false = false := by
        by_cases hi : i < varExpr.length
        · have heq : e = varExpr[i] := by simp [e, List.getD_eq_getElem?_getD, hi]
          rw [heq]; exact hve_rows _ (List.getElem_mem hi)
        · have hn : varExpr[i]? = none := List.getElem?_eq_none (not_lt.1 hi)
          refine ⟨by simp [e, List.getD_eq_getElem?_getD, hn, zeroBits_eq_replicate],
            fun pr hpr ↦ ?_⟩
          simp [e, List.getD_eq_getElem?_getD, hn, zeroBits_eq_replicate, hpiv.pivot_lt pr hpr]
      refine ⟨length_xorBits ih.1 he.1, fun pr hpr ↦ ?_⟩
      change (xorBits (monomCharMask n varExpr qs) e.1).getD pr.1 false = false
      rw [getD_xorBits (ih.1.trans he.1.symm), ih.2 pr hpr, he.2 pr hpr]; rfl
  have hsol_eval_monom : ∀ (φ : Fin n → booleanDomain) (q : RawMonom),
      φ ∈ C.solutions → RawMonom.WF n q →
      let b : Fin n → Bool := fun i ↦ booleanDomainEquivBool (φ i)
      eval (fun i ↦ (φ i : ℚ)) (monomial (rawToMonom n q) 1) =
        ((2 : ℚ) ^ q.length)⁻¹ *
          ((subseqTerms n varExpr q).map fun pr ↦
            boolSign pr.1 * eval (fun i ↦ (φ i : ℚ)) (whChar (maskSupport n pr.2))).sum := by
    intro φ q hφ hq b
    have hval : (fun i : Fin n ↦ (φ i : ℚ)) = (fun i ↦ boolToRat (b i)) := by
      funext i
      rcases mem_booleanDomain_iff.1 (φ i).2 with h0 | h1
      · have : φ i = ⟨0, by simp⟩ := Subtype.ext h0
        simp [b, this, booleanDomainEquivBool_zero, boolToRat_false]
      · have : φ i = ⟨1, by simp⟩ := Subtype.ext h1
        simp [b, this, booleanDomainEquivBool_one, boolToRat_true]
    have hsat : SatisfiesPivots pivots (fun i ↦ if h : i < n then b ⟨i, h⟩ else false) :=
      (hpiv_sol _).2 ((heqs_sol φ).2 hφ)
    have hmon_ev : eval (fun i ↦ boolToRat (b i)) (monomial (rawToMonom n q) 1) =
        (q.map fun i ↦
          let e := varExpr.getD i (zeroBits n, false)
          eval (fun k ↦ boolToRat (b k)) (regLift (maskSupport n e.1) e.2)).prod := by
      have hqlt := hq.2
      clear hq
      induction q with
      | nil => simp [rawToMonom_nil]
      | cons i qs ih =>
        have hin : i < n := hqlt i List.mem_cons_self
        have hraw : rawToMonom n (i :: qs) =
            Finsupp.single ⟨i, hin⟩ 1 + rawToMonom n qs :=
          rawToMonom_cons_of_lt hin qs
        have hmul : (monomial (rawToMonom n (i :: qs)) (1 : ℚ)) =
            X ⟨i, hin⟩ * monomial (rawToMonom n qs) 1 := by
          rw [hraw, X, monomial_mul_monomial, mul_one]
        rw [hmul, map_mul, eval_X, List.map_cons, List.prod_cons,
          ih (fun j hj ↦ hqlt j (List.mem_cons_of_mem i hj)), hve_eval b hsat ⟨i, hin⟩]
    rw [hval, hmon_ev, (subseqTerms_spec hve_basic q).2.2.2.2 b]
  -- Induct along the prefix `consumed` from the end!
  induction consumed using List.reverseRecOn with
  | nil =>
    refine ⟨[[]], by simp [runAlg1OnMonoms_nil], by simp [runAlg1OnMonoms_nil],
      by simp [runAlg1OnMonoms_nil], ?_, ?_, by simp, by simp [runAlg1OnMonoms_nil],
      by simp [runAlg1OnMonoms_nil], by simp [runAlg1OnMonoms_nil], by simp, ?_⟩
    · intro kv hkv
      rw [List.mem_singleton.1 hkv]
      exact hmask_free []
    · intro idx hi
      obtain rfl : idx = 0 := by simpa using hi
      have hwf1 : RawPoly.WF n [([], (1 : ℚ))] := (rawPolyConst_spec n 1).1
      have h1mem : rawToMvPoly n [([], 1)] - whChar (maskSupport n (zeroBits n)) ∈
          C.combinatorialIdeal := by
        rw [Instance.mem_combinatorialIdeal_iff]
        intro φ _
        have hemp : maskSupport n (zeroBits n) = ∅ := by
          ext j; simp [mem_maskSupport_iff, zeroBits_eq_replicate, List.getD_eq_getElem?_getD]
        have h0 : rawToMonom n [] = 0 := rawToMonom_nil n
        simp [rawToMvPoly_singleton, h0, hemp, whChar_empty]
      refine ⟨⟨.nil, by simp⟩, Nat.zero_le d, rfl, hwf1, le_rfl, h1mem, ?_, Or.inl ⟨rfl, rfl⟩⟩
      intro t ht
      rw [List.mem_singleton.1 ht]
      simp [puNumBound_zero]
    · rintro m (rfl | hm) _
      · simp [runAlg1OnMonoms_nil, monomCharMask_nil]
      · cases hm
  | append_singleton prev q ih =>
    have hprev_pref : prev <+: enumMonomsPosUpTo n d :=
      (List.prefix_append prev [q]).trans hpref
    obtain ⟨B, hcnt, hdlen, hnd, hkv_free, hdict, hB_mem, hG2, hG2_B, hG2_pw, hcons, hmask_in⟩ :=
      ih hprev_pref
    set st := runAlg1OnMonoms n varExpr prev
    have hq_enum : q ∈ enumMonomsPosUpTo n d := hpref.subset (by simp)
    obtain ⟨hq_wf, hq_pos, hq_le_d⟩ := (henum_mem q).1 hq_enum
    have hprev_lt_q : ∀ m ∈ prev, rawMonomLt m q = true := by
      intro m hm
      obtain ⟨rest, hfull⟩ := hpref
      rw [List.append_assoc, List.singleton_append] at hfull
      have hpw_sub := hfull ▸ henum_pw
      exact (List.pairwise_append.1 hpw_sub).2.2 m hm q List.mem_cons_self
    have hB_lt_q : ∀ b ∈ B, rawMonomLt b q = true := by
      intro b hb
      rcases hB_mem b hb with rfl | hbp
      · exact rawMonomLt_of_length_lt hq_pos
      · exact hprev_lt_q b hbp
    have hsub_in_prev : ∀ sub : RawMonom, sub.Sublist q → sub.length < q.length →
        sub = [] ∨ sub ∈ prev := by
      intro sub hsub hslen
      have hsub_wf : RawMonom.WF n sub :=
        ⟨hq_wf.1.sublist hsub, fun i hi ↦ hq_wf.2 i (hsub.subset hi)⟩
      rcases Nat.eq_zero_or_pos sub.length with h0 | hpos
      · exact Or.inl (List.eq_nil_of_length_eq_zero h0)
      · right
        have hsub_enum : sub ∈ enumMonomsPosUpTo n d :=
          (henum_mem sub).2 ⟨hsub_wf, hpos, hslen.le.trans hq_le_d⟩
        have hlt_sq : rawMonomLt sub q = true := rawMonomLt_of_length_lt hslen
        obtain ⟨rest, hfull⟩ := hpref
        rw [← hfull, List.append_assoc, List.singleton_append] at hsub_enum
        rcases List.mem_append.1 hsub_enum with hsp | hqr
        · exact hsp
        · have hpw_all := henum_pw
          rw [← hfull, List.append_assoc, List.singleton_append] at hpw_all
          have hpw_qr := (List.pairwise_append.1 hpw_all).2.1
          rcases List.mem_cons.1 hqr with rfl | hsr
          · rw [rawMonomLt_irrefl] at hlt_sq; cases hlt_sq
          · have hgt := (List.pairwise_cons.1 hpw_qr).1 sub hsr
            have := rawMonomLt_trans hlt_sq hgt
            rw [rawMonomLt_irrefl] at this; cases this
    have hstep_eq : runAlg1OnMonoms C.numVars (pivotsToVarExpr C.numVars pivots) (prev ++ [q]) =
        alg1Step n varExpr st q := by
      simp [runAlg1OnMonoms_append_singleton, st, n, varExpr]
    rw [hstep_eq]
    have hG2_head_wf : ∀ g ∈ st.1, RawMonom.WF n (g.headD ([], 0)).1 := by
      intro g hg
      obtain ⟨hwfg, ⟨qg, tg, rfl, _, _, _, _, _, _⟩⟩ := (hG2 g hg).1
      exact (hwfg.1 (qg, 1) List.mem_cons_self).1
    rw [alg1Step_eq_ite]
    by_cases hdiv : (st.1.any fun g ↦ (rawMonomDiv q (g.headD ([], 0)).1).isSome) = true
    · -- `q` is divisible by an existing `LM(g)` in `G₂`: skipped!
      rw [ite_eq_left hdiv]
      obtain ⟨g, hg, hgd⟩ := List.any_eq_true.1 hdiv
      have hgle : rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n q :=
        (rawMonomDiv_isSome_iff hq_wf (hG2_head_wf g hg)).1 hgd
      refine ⟨B, by simp; omega, hdlen, hnd, hkv_free, fun idx hi ↦ hdict idx hi,
        fun b hb ↦ (hB_mem b hb).imp_right fun h ↦ List.mem_append_left _ h,
        fun g' hg' ↦ ⟨(hG2 g' hg').1, List.mem_append_left _ (hG2 g' hg').2⟩,
        hG2_B, hG2_pw, fun m hm ↦ ?_, fun m hm hnot ↦ ?_⟩
      · rcases List.mem_append.1 hm with hmp | hmq
        · exact hcons m hmp
        · rw [List.mem_singleton.1 hmq]
          exact Or.inl ⟨g, hg, hgle⟩
      · rcases hm with rfl | hm'
        · exact hmask_in [] (Or.inl rfl) hnot
        · rcases List.mem_append.1 hm' with hmp | hmq
          · exact hmask_in m (Or.inr hmp) hnot
          · rw [List.mem_singleton.1 hmq] at hnot
            exact absurd ⟨g, hg, hgle⟩ hnot
    · -- `q` is NOT divisible by any `LM(g)` in `G₂`!
      rw [ite_eq_right hdiv]
      have hnot_div_q : ¬ ∃ g ∈ st.1, rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n q := by
        rintro ⟨g, hg, hle⟩
        apply hdiv
        exact List.any_eq_true.2 ⟨g, hg, (rawMonomDiv_isSome_iff hq_wf (hG2_head_wf g hg)).2 hle⟩
      obtain ⟨hts_len, hts_last, hts_prop, _, _⟩ := subseqTerms_spec hve_basic q
      set terms := subseqTerms n varExpr q
      set proper := terms.dropLast
      -- Prefix-monotonicity of Algorithm 1 on both `G₂` and `dict`.
      have hstep_mono : ∀ (s : Alg1State) (x : RawMonom),
          s.1 <+: (alg1Step n varExpr s x).1 ∧ s.2 <+: (alg1Step n varExpr s x).2 := by
        intro s x
        rw [alg1Step_eq_ite]
        dsimp only
        by_cases hdx : (s.1.any fun g ↦ (rawMonomDiv x (g.headD ([], 0)).1).isSome) = true
        · rw [ite_eq_left hdx]; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
        · rw [ite_eq_right hdx]
          cases s.2.find? _ with
          | none => exact ⟨List.prefix_refl _, List.prefix_append _ _⟩
          | some _ => exact ⟨List.prefix_append _ _, List.prefix_refl _⟩
      have hdict_mono : ∀ (l₁ l₂ : List RawMonom),
          (runAlg1OnMonoms n varExpr l₁).1 <+: (runAlg1OnMonoms n varExpr (l₁ ++ l₂)).1 ∧
          (runAlg1OnMonoms n varExpr l₁).2 <+: (runAlg1OnMonoms n varExpr (l₁ ++ l₂)).2 := by
        intro l₁ l₂
        induction l₂ using List.reverseRecOn with
        | nil => simp
        | append_singleton ls x ihx =>
          rw [← List.append_assoc]
          have hs := hstep_mono (runAlg1OnMonoms n varExpr (l₁ ++ ls)) x
          have heq : runAlg1OnMonoms n varExpr ((l₁ ++ ls) ++ [x]) =
              alg1Step n varExpr (runAlg1OnMonoms n varExpr (l₁ ++ ls)) x :=
            runAlg1OnMonoms_append_singleton n varExpr (l₁ ++ ls) x
          rw [heq]
          exact ⟨ihx.1.trans hs.1, ihx.2.trans hs.2⟩
      have hsort_mem : ∀ (L : RawPoly) u, u ∈ sortDescRawPoly L → u ∈ L := by
        have hins : ∀ (A : RawPoly) w u, u ∈ insertDescTerm A w → u = w ∨ u ∈ A :=
          fun _ _ _ hu ↦ mem_insertDescTerm_iff.1 hu
        have hfl : ∀ (R A : RawPoly) u, u ∈ R.foldl insertDescTerm A → u ∈ A ∨ u ∈ R := by
          intro R; induction R with
          | nil => simp
          | cons w ws ihw =>
            intro A u hu
            rcases ihw _ u hu with h1 | h2
            · rcases hins A w u h1 with rfl | hA
              · exact Or.inr List.mem_cons_self
              · exact Or.inl hA
            · exact Or.inr (List.mem_cons_of_mem w h2)
        intro L u hu; simpa using hfl L [] u hu
      -- Helper extracting `dict.find?` properties for any mask present in `dict`.
      have hdict_lookup : ∀ (u : List Bool) (kmax : ℕ),
          (∃ sub : RawMonom, sub.length ≤ kmax ∧
            (sub = [] ∨ sub ∈ prev) ∧
            (¬ ∃ g ∈ st.1, rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n sub) ∧
            u = monomCharMask n varExpr sub) →
          ∃ (idx : ℕ) (hi : idx < B.length),
            st.2.find? (fun kv ↦ decide (kv.1 = u)) = some (st.2[idx]'(by omega)) ∧
            B[idx].length ≤ kmax := by
        rintro u kmax ⟨sub, hsk, hsm, hsnd, rfl⟩
        have hmem_u : monomCharMask n varExpr sub ∈ st.2.map Prod.fst := hmask_in sub hsm hsnd
        cases hf : st.2.find? (fun kv ↦ decide (kv.1 = monomCharMask n varExpr sub)) with
        | none =>
          obtain ⟨kv, hkv, hkeq⟩ := List.mem_map.1 hmem_u
          have := List.find?_eq_none.1 hf kv hkv
          simp [hkeq] at this
        | some kv =>
          have hkv_mem := List.mem_of_find?_eq_some hf
          have hkv_eq : kv.1 = monomCharMask n varExpr sub :=
            of_decide_eq_true (List.find?_some (p := fun x : List Bool × RawPoly ↦
              decide (x.1 = monomCharMask n varExpr sub)) hf)
          obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hkv_mem
          have hiB : idx < B.length := hdlen ▸ hidx_lt
          refine ⟨idx, hiB, rfl, ?_⟩
          rcases hsm with rfl | hsp
          · obtain ⟨tl, htl⟩ := (hdict_mono [] prev).2
            simp only [runAlg1OnMonoms_nil, List.nil_append] at htl
            have hst2_eq : st.2 = (zeroBits n, [([], (1 : ℚ))]) :: tl := by
              simpa [st] using htl.symm
            have h0lt : 0 < st.2.length := by simp [hst2_eq]
            have h0 : st.2[0]'h0lt = (zeroBits n, [([], 1)]) := by simp [hst2_eq]
            have hidx0 : idx = 0 := by
              by_contra hne0
              have hpw_ne := List.pairwise_iff_getElem.1 hnd
              refine hpw_ne 0 idx (by simp [h0lt]) (by simp [hidx_lt])
                (Nat.pos_of_ne_zero hne0) ?_
              simp [h0, hkv_eq, monomCharMask_nil]
            subst hidx0
            have h0eq : (st.2[0]'h0lt).2 = [([], 1)] := congrArg Prod.snd h0
            rcases (hdict 0 hiB).2.2.2.2.2.2.2 with ⟨hb0, _⟩ | ⟨_, _, _, hkv0, _⟩
            · simp [hb0]
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0lt,
                Option.getD_some, h0eq] at hkv0
              have hb0 : B[0] = [] := (Prod.mk.inj (List.cons.inj hkv0).1).1.symm
              simp [hb0]
          · obtain ⟨p₁, p₂, hp_eq⟩ := List.append_of_mem hsp
            have heq_p : (p₁ ++ [sub]) ++ p₂ = prev := by simp [hp_eq, List.append_assoc]
            have hG1_sub : (runAlg1OnMonoms n varExpr (p₁ ++ [sub])).1 <+: st.1 := by
              have hg1 := (hdict_mono (p₁ ++ [sub]) p₂).1
              rw [heq_p] at hg1; exact hg1
            have hD1_sub : (runAlg1OnMonoms n varExpr (p₁ ++ [sub])).2 <+: st.2 := by
              have hd1 := (hdict_mono (p₁ ++ [sub]) p₂).2
              rw [heq_p] at hd1; exact hd1
            have hadd_deg : ∀ (a b : RawPoly),
                (∀ u ∈ a, u.1.length ≤ kmax) → (∀ u ∈ b, u.1.length ≤ kmax) →
                ∀ u ∈ rawPolyAdd a b, u.1.length ≤ kmax := by
              intro a b ha' hb' u hu
              rcases List.mem_append.1 (List.mem_filter.1 (hsort_mem _ u hu)).1 with h1' | h2'
              · obtain ⟨v, hv, heq'⟩ := List.mem_map.1 h1'
                have huv : u.1 = v.1 := by
                  cases hf'' : b.find? (fun s ↦ decide (s.1 = v.1)) <;>
                    rw [hf''] at heq' <;> subst heq' <;> rfl
                rw [huv]; exact ha' v hv
              · exact hb' u (List.mem_filter.1 h2').1
            have hneg_deg : ∀ (b : RawPoly), (∀ u ∈ b, u.1.length ≤ kmax) →
                ∀ u ∈ rawPolyNeg b, u.1.length ≤ kmax := by
              intro b hb' u hu
              obtain ⟨v, hv, hueq⟩ := List.mem_map.1 hu
              rw [← hueq]; exact hb' v hv
            have hmax_deg : ∀ (l : List RawMonom),
                (∀ m ∈ l, m.length ≤ kmax) →
                ∀ kv ∈ (runAlg1OnMonoms n varExpr l).2, ∀ t ∈ kv.2, t.1.length ≤ kmax := by
              intro l hl
              induction l using List.reverseRecOn with
              | nil =>
                intro kv hkv t ht
                rw [List.mem_singleton.1 hkv] at ht
                rw [List.mem_singleton.1 ht]; simp
              | append_singleton ls x ihx =>
                have hls : ∀ m ∈ ls, m.length ≤ kmax :=
                  fun m hm ↦ hl m (List.mem_append_left _ hm)
                have hxk : x.length ≤ kmax := hl x (by simp)
                have ih' : ∀ kv ∈ (runAlg1OnMonoms n varExpr ls).2,
                    ∀ t ∈ kv.2, t.1.length ≤ kmax := ihx hls
                have hstep_l : runAlg1OnMonoms n varExpr (ls ++ [x]) =
                    alg1Step n varExpr (runAlg1OnMonoms n varExpr ls) x :=
                  runAlg1OnMonoms_append_singleton n varExpr ls x
                rw [hstep_l]
                set sl := runAlg1OnMonoms n varExpr ls
                rw [alg1Step_eq_ite]
                dsimp only
                by_cases hdx :
                    (sl.1.any fun g ↦ (rawMonomDiv x (g.headD ([], 0)).1).isSome) = true
                · rw [ite_eq_left hdx]; exact ih'
                · rw [ite_eq_right hdx]
                  cases sl.2.find? _ with
                  | some _ => exact ih'
                  | none =>
                    intro kv hkv
                    rcases List.mem_append.1 hkv with h1 | h2
                    · exact ih' kv h1
                    · rw [List.mem_singleton.1 h2]
                      dsimp only
                      have hfold_deg : ∀ (ps : List (Bool × List Bool)) (acc : RawPoly),
                          (∀ t ∈ acc, t.1.length ≤ kmax) →
                          (∀ t ∈ ps.foldl (fun a pr ↦
                            let pu := ((sl.2.find?
                              fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
                            if pr.1 then rawPolySub a pu else rawPolyAdd a pu) acc,
                            t.1.length ≤ kmax) := by
                        intro ps
                        induction ps with
                        | nil => intro acc ha; exact ha
                        | cons pr prs ihp =>
                          intro acc ha
                          refine ihp _ fun t ht ↦ ?_
                          have hpu_deg : ∀ u ∈ ((sl.2.find?
                              fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD [],
                              u.1.length ≤ kmax := by
                            cases hf' : sl.2.find? (fun kv ↦ decide (kv.1 = pr.2)) with
                            | none => simp
                            | some kv' => exact ih' kv' (List.mem_of_find?_eq_some hf')
                          dsimp only at ht
                          split_ifs at ht
                          · exact hadd_deg _ _ ha (hneg_deg _ hpu_deg) t ht
                          · exact hadd_deg _ _ ha hpu_deg t ht
                      have hsp_deg := hfold_deg (subseqTerms n varExpr x).dropLast [] (by simp)
                      have hmon_deg : ∀ u ∈ rawPolyMonom x ((2 : ℚ) ^ x.length),
                          u.1.length ≤ kmax := by
                        intro u hu
                        rw [rawPolyMonom_eq_ite] at hu
                        split_ifs at hu
                        · cases hu
                        · rw [List.mem_singleton.1 hu]; exact hxk
                      have hdiff_deg := hadd_deg _ _ hmon_deg (hneg_deg _ hsp_deg)
                      split_ifs
                      · exact hneg_deg _ hdiff_deg
                      · exact hdiff_deg
            have hmem_D1 : monomCharMask n varExpr sub ∈
                (runAlg1OnMonoms n varExpr (p₁ ++ [sub])).2.map Prod.fst := by
              have hstep1 : runAlg1OnMonoms n varExpr (p₁ ++ [sub]) =
                  alg1Step n varExpr (runAlg1OnMonoms n varExpr p₁) sub :=
                runAlg1OnMonoms_append_singleton n varExpr p₁ sub
              rw [hstep1]
              set s1 := runAlg1OnMonoms n varExpr p₁
              rw [alg1Step_eq_ite]
              have hnot1 : ¬ (s1.1.any fun g ↦
                  (rawMonomDiv sub (g.headD ([], 0)).1).isSome) = true := by
                intro ha
                obtain ⟨g, hg, hgd⟩ := List.any_eq_true.1 ha
                have hgs : g ∈ st.1 := ((hdict_mono p₁ [sub]).1.trans hG1_sub).subset hg
                have hsub_wf : RawMonom.WF n sub :=
                  ((henum_mem sub).1 (hprev_pref.subset hsp)).1
                exact hsnd ⟨g, hgs,
                  (rawMonomDiv_isSome_iff hsub_wf (hG2_head_wf g hgs)).1 hgd⟩
              rw [ite_eq_right hnot1]
              dsimp only
              have hlast_sub : ((subseqTerms n varExpr sub).getLastD (false, zeroBits n)).2 =
                  monomCharMask n varExpr sub :=
                congrArg Prod.snd (subseqTerms_spec hve_basic sub).2.1
              cases hf1 : s1.2.find? (fun kv ↦ decide
                  (kv.1 = ((subseqTerms n varExpr sub).getLastD (false, zeroBits n)).2)) with
              | none =>
                exact List.mem_map.2
                  ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hlast_sub⟩
              | some kv1 =>
                have hm1 := List.mem_of_find?_eq_some hf1
                have he1 : kv1.1 =
                    ((subseqTerms n varExpr sub).getLastD (false, zeroBits n)).2 :=
                  of_decide_eq_true (List.find?_some (p := fun x : List Bool × RawPoly ↦
                    decide (x.1 =
                      ((subseqTerms n varExpr sub).getLastD (false, zeroBits n)).2)) hf1)
                rw [hlast_sub] at he1
                exact List.mem_map.2 ⟨kv1, hm1, he1⟩
            obtain ⟨kv1, hkv1, hkv1_eq⟩ := List.mem_map.1 hmem_D1
            have hkv_eq_kv1 : st.2[idx]'(by omega) = kv1 := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hD1_sub.subset hkv1)
              have hij : idx = j := by
                by_contra hne
                have hpw_ne := List.pairwise_iff_getElem.1 hnd
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact hpw_ne idx j (by simp; omega) (by simp; omega) hlt
                    (by simp [hkv_eq, hkv1_eq])
                · exact hpw_ne j idx (by simp; omega) (by simp; omega) hgt
                    (by simp [hkv_eq, hkv1_eq])
              subst hij; rfl
            have hp1_le : ∀ m ∈ p₁ ++ [sub], m.length ≤ kmax := by
              intro m hm
              rcases List.mem_append.1 hm with hmp1 | hms
              · have hlt_ms : rawMonomLt m sub = true := by
                  have hpw_prev : prev.Pairwise (fun a b ↦ rawMonomLt a b = true) :=
                    henum_pw.sublist hprev_pref.sublist
                  rw [hp_eq] at hpw_prev
                  exact (List.pairwise_append.1 hpw_prev).2.2 m hmp1 sub List.mem_cons_self
                have := length_le_of_rawMonomLt hlt_ms; omega
              · rw [List.mem_singleton.1 hms]; exact hsk
            have hall_le := hmax_deg (p₁ ++ [sub]) hp1_le kv1 hkv1
            rw [← hkv_eq_kv1] at hall_le
            have hd_i := hdict idx hiB
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hdlen.symm ▸ hiB),
              Option.getD_some] at hd_i
            rcases hd_i.2.2.2.2.2.2.2 with ⟨hb0, _⟩ | ⟨_, s, _, hhead, _⟩
            · simp [hb0]
            · exact hall_le (B[idx], s) (by rw [hhead]; exact List.mem_cons_self)
      -- Every element `pr ∈ proper` resolves in `dict` to an entry with `B[idx].length ≤ q.length -
      -- 1`!
      set m := q.length
      have hm_pos : 1 ≤ m := hq_pos
      have hproper_len : proper.length = 2 ^ m - 1 := by
        simp [proper, hts_len]
      have hsumProper_spec :
          let sumProper := proper.foldl
            (fun acc pr ↦
              let pu := ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
              if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu) []
          RawPoly.WF n sumProper ∧
          sumProper.length ≤ (2 ^ m - 1) * puTermBound (m - 1) ∧
          (∀ t ∈ sumProper, t.1 ∈ B ∧ t.1.length ≤ m - 1 ∧
            t.2.den = 1 ∧ t.2.num.natAbs ≤ (2 ^ m - 1) * puNumBound (m - 1)) ∧
          (∀ φ ∈ C.solutions,
            eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n sumProper) =
              (proper.map fun pr ↦
                boolSign pr.1 * eval (fun i ↦ (φ i : ℚ)) (whChar (maskSupport n pr.2))).sum) := by
        have hfold : ∀ (ps : List (Bool × List Bool)),
            (∀ pr ∈ ps, pr ∈ proper) →
            let sp := ps.foldl
              (fun acc pr ↦
                let pu := ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
                if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu) []
            RawPoly.WF n sp ∧
            sp.length ≤ ps.length * puTermBound (m - 1) ∧
            (∀ t ∈ sp, t.1 ∈ B ∧ t.1.length ≤ m - 1 ∧
              t.2.den = 1 ∧ t.2.num.natAbs ≤ ps.length * puNumBound (m - 1)) ∧
            (∀ φ ∈ C.solutions,
              eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n sp) =
                (ps.map fun pr ↦
                  boolSign pr.1 * eval (fun i ↦ (φ i : ℚ)) (whChar (maskSupport n pr.2))).sum) := by
          intro ps hps
          induction ps using List.reverseRecOn with
          | nil => exact ⟨⟨by simp, .nil⟩, by simp, by simp, fun _ _ ↦ by simp [rawToMvPoly_nil]⟩
          | append_singleton rs pr ihr =>
            obtain ⟨hr_wf, hr_len, hr_t, hr_ev⟩ :=
              ihr fun x hx ↦ hps x (List.mem_append_left _ hx)
            have hpr_p : pr ∈ proper := hps pr (by simp)
            obtain ⟨sub, hsub, hslen, hpr_eq⟩ := hts_prop pr hpr_p
            have hsub_nd : ¬ ∃ g ∈ st.1, rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n sub := by
              rintro ⟨g, hg, hle⟩
              refine hnot_div_q ⟨g, hg, hle.trans fun i ↦ ?_⟩
              simp only [rawToMonom_apply]
              exact hsub.count_le i.val
            obtain ⟨idx, hiB, hfind, hblen⟩ := hdict_lookup pr.2 (m - 1)
              ⟨sub, by omega, hsub_in_prev sub hsub hslen, hsub_nd, congrArg Prod.snd hpr_eq⟩
            have hd_i := hdict idx hiB
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hdlen.symm ▸ hiB),
              Option.getD_some] at hd_i
            obtain ⟨hb_wf, _, hkv_m, hpu_wf, hpu_len, hpu_mem, hpu_t, hpu_hd⟩ := hd_i
            have hpu_deg : ∀ t ∈ (st.2[idx]'(by omega)).2, t.1.length ≤ m - 1 := by
              intro t ht
              rcases (hpu_t t ht).2.1 with hteq | hlt
              · rw [hteq]; exact hblen
              · have := length_le_of_rawMonomLt hlt; omega
            have hcomb := int_poly_add_sub_bounds (d := m - 1) hr_wf hpu_wf
              hr_len (hpu_len.trans (puTermBound_mono hblen))
              (fun t ht ↦ ⟨(hr_t t ht).2.1, (hr_t t ht).2.2.1, (hr_t t ht).2.2.2⟩)
              (fun t ht ↦ ⟨hpu_deg t ht, (hpu_t t ht).2.2.1,
                (hpu_t t ht).2.2.2.trans (puNumBound_mono hblen)⟩) pr.1
            simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hfind, Option.map_some,
              Option.getD_some, List.length_append, List.length_singleton, Nat.add_mul,
              Nat.one_mul]
            refine ⟨hcomb.1, hcomb.2.1, fun t ht ↦ ?_, fun φ hφ ↦ ?_⟩
            · obtain ⟨htd, htden, htnum, htmem⟩ := hcomb.2.2 t ht
              have htB : t.1 ∈ B := by
                rcases htmem with h1 | h2
                · obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h1
                  rw [← hueq]; exact (hr_t u hu).1
                · obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h2
                  rw [← hueq]; exact (hpu_t u hu).1
              exact ⟨htB, htd, htden, htnum⟩
            · have hpu_ev : eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n (st.2[idx]'(by omega)).2) =
                  eval (fun i ↦ (φ i : ℚ)) (whChar (maskSupport n pr.2)) := by
                have h0 := (Instance.mem_combinatorialIdeal_iff.1 hpu_mem) φ hφ
                rw [map_sub, sub_eq_zero] at h0
                have hkeq : (st.2[idx]'(by omega)).1 = pr.2 :=
                  of_decide_eq_true (List.find?_some
                    (p := fun x : List Bool × RawPoly ↦ decide (x.1 = pr.2)) hfind)
                rwa [hkeq] at h0
              by_cases hpr1 : pr.1 = true
              · rw [ite_eq_left hpr1, (rawPolySub_spec hr_wf hpu_wf).2, map_sub,
                  hr_ev φ hφ, hpu_ev]
                simp [hpr1, boolSign_true, sub_eq_add_neg]
              · rw [ite_eq_right hpr1, (rawPolyAdd_spec hr_wf hpu_wf).2, map_add,
                  hr_ev φ hφ, hpu_ev]
                simp [hpr1, boolSign_false]
        simpa [hproper_len] using hfold proper (fun _ h ↦ h)
      obtain ⟨hsp_wf, hsp_len, hsp_t, hsp_ev⟩ := hsumProper_spec
      set sumProper := proper.foldl
        (fun acc pr ↦
          let pu := ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
          if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu) []
      set last := terms.getLastD (false, zeroBits n)
      have hlast_eq : last = (monomCharSign varExpr q, monomCharMask n varExpr q) := hts_last
      have hterms_split : terms = proper ++ [last] := by
        have hne : terms ≠ [] := List.ne_nil_of_length_pos (by rw [hts_len]; positivity)
        have hgd : ∀ (L : List (Bool × List Bool)) (hL : L ≠ []),
            L.getLastD (false, zeroBits n) = L.getLast hL := by
          intro L hL
          cases L using List.reverseRecOn with
          | nil => exact absurd rfl hL
          | append_singleton xs x => simp
        rw [show last = terms.getLast hne from hgd terms hne]
        exact (List.dropLast_append_getLast hne).symm
      have hsp_lt_q : ∀ t ∈ sumProper, rawMonomLt t.1 q = true := fun t ht ↦ by
        have hlt : t.1.length < q.length := lt_of_le_of_lt (hsp_t t ht).2.1 (by omega)
        exact rawMonomLt_of_length_lt hlt
      dsimp only
      change
        let st' := match st.2.find? (fun kv ↦ decide (kv.1 = last.2)) with
          | none =>
            let diff := rawPolySub (rawPolyMonom q ((2 : ℚ) ^ m)) sumProper
            let pu := if last.1 then rawPolyNeg diff else diff
            (st.1, st.2 ++ [(last.2, pu)])
          | some kv =>
            let tot := if last.1 then rawPolySub sumProper kv.2 else rawPolyAdd sumProper kv.2
            let g := rawPolySub (rawPolyMonom q 1) (rawPolySmul ((2 : ℚ) ^ m)⁻¹ tot)
            (st.1 ++ [g], st.2)
        ∃ B : List RawMonom, _
      cases hfind_last : st.2.find? (fun kv ↦ decide (kv.1 = last.2)) with
      | none =>
        -- `if` branch: `q` is added to `B(G₂)`, `(last.2, pu)` is appended to `dict`!
        dsimp only
        have h2ne : ((2 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
        have hqmon_wf := (rawPolyMonom_spec hq_wf ((2 : ℚ) ^ m)).1
        have hqmon_eq : rawPolyMonom q ((2 : ℚ) ^ m) = [(q, (2 : ℚ) ^ m)] :=
          rawPolyMonom_of_ne q h2ne
        have hdiff_b := int_poly_add_sub_bounds (d := m) hqmon_wf hsp_wf
          (M₁ := 1) (M₂ := (2 ^ m - 1) * puTermBound (m - 1))
          (A₁ := 2 ^ m) (A₂ := (2 ^ m - 1) * puNumBound (m - 1))
          (by simp [hqmon_eq]) hsp_len
          (fun t ht ↦ by
            rw [hqmon_eq, List.mem_singleton] at ht; subst ht
            have hcast : ((2 : ℚ) ^ m) = (((2 ^ m : ℕ) : ℤ) : ℚ) := by push_cast; rfl
            exact ⟨le_rfl, by rw [hcast, Rat.den_intCast],
              by rw [hcast, Rat.num_intCast, Int.natAbs_natCast]⟩)
          (fun t ht ↦ ⟨(hsp_t t ht).2.1.trans (Nat.sub_le m 1),
            (hsp_t t ht).2.2.1, (hsp_t t ht).2.2.2⟩) true
        simp only [↓reduceIte] at hdiff_b
        set diff := rawPolySub (rawPolyMonom q ((2 : ℚ) ^ m)) sumProper
        set pu := if last.1 then rawPolyNeg diff else diff
        have hdiff_eq : diff = (q, (2 : ℚ) ^ m) :: rawPolyNeg sumProper := by
          have hrhs_wf : RawPoly.WF n ((q, (2 : ℚ) ^ m) :: rawPolyNeg sumProper) := by
            have hn_wf := (rawPolyNeg_spec hsp_wf).1
            refine ⟨fun t ht ↦ ?_, List.pairwise_cons.2 ⟨fun t ht ↦ ?_, hn_wf.2⟩⟩
            · rcases List.mem_cons.1 ht with rfl | ht'
              · exact ⟨hq_wf, h2ne⟩
              · exact hn_wf.1 t ht'
            · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
              exact hsp_lt_q s hs
          have hmv_eq : rawToMvPoly n diff =
              rawToMvPoly n ((q, (2 : ℚ) ^ m) :: rawPolyNeg sumProper) := by
            have hcons_mv : rawToMvPoly n ((q, (2 : ℚ) ^ m) :: rawPolyNeg sumProper) =
                monomial (rawToMonom n q) ((2 : ℚ) ^ m) +
                  rawToMvPoly n (rawPolyNeg sumProper) :=
              rawToMvPoly_cons n (q, (2 : ℚ) ^ m) (rawPolyNeg sumProper)
            rw [(rawPolySub_spec hqmon_wf hsp_wf).2, (rawPolyMonom_spec hq_wf _).2,
              hcons_mv, (rawPolyNeg_spec hsp_wf).2, sub_eq_add_neg]
          rw [← mvPolyToRaw_rawToMvPoly hdiff_b.1, hmv_eq, mvPolyToRaw_rawToMvPoly hrhs_wf]
        have hpu_wf : RawPoly.WF n pu := by
          dsimp only [pu]
          split_ifs
          · exact (rawPolyNeg_spec hdiff_b.1).1
          · exact hdiff_b.1
        obtain ⟨km, hkm⟩ := Nat.exists_eq_add_of_le hm_pos
        have hkm' : m = km + 1 := by omega
        have hpu_len : pu.length ≤ puTermBound m := by
          have hd_len : diff.length ≤ puTermBound m := by
            refine hdiff_b.2.1.trans ?_
            rw [hkm', show km + 1 - 1 = km by omega, puTermBound_succ]
            have : (2 ^ (km + 1) - 1) * puTermBound km ≤ 2 ^ (km + 1) * puTermBound km :=
              Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            omega
          dsimp only [pu]
          split_ifs
          · simpa [rawPolyNeg_eq_map] using hd_len
          · exact hd_len
        have hpu_num_le : 2 ^ m + (2 ^ m - 1) * puNumBound (m - 1) ≤ puNumBound m := by
          rw [hkm', show km + 1 - 1 = km by omega, puNumBound_succ, Nat.mul_add, Nat.mul_one]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
        have hpu_ideal : rawToMvPoly n pu - whChar (maskSupport n last.2) ∈
            C.combinatorialIdeal := by
          rw [Instance.mem_combinatorialIdeal_iff]
          intro φ hφ
          have hqev := hsol_eval_monom φ q hφ hq_wf
          rw [show subseqTerms n varExpr q = terms from rfl, hterms_split, List.map_append,
            List.sum_append, List.map_singleton, List.sum_singleton, ← hsp_ev φ hφ] at hqev
          have hmul : (2 : ℚ) ^ m * eval (fun i ↦ (φ i : ℚ)) (monomial (rawToMonom n q) 1) -
              eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n sumProper) =
              boolSign last.1 * eval (fun i ↦ (φ i : ℚ)) (whChar (maskSupport n last.2)) := by
            have := congrArg ((2 : ℚ) ^ m * ·) hqev
            rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul] at this
            linarith
          have hdiff_ev : eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n diff) =
              boolSign last.1 * eval (fun i ↦ (φ i : ℚ)) (whChar (maskSupport n last.2)) := by
            have hcm : (monomial (rawToMonom n q) ((2 : ℚ) ^ m)) =
                MvPolynomial.C ((2 : ℚ) ^ m) * monomial (rawToMonom n q) 1 := by
              rw [C_mul_monomial, mul_one]
            rw [(rawPolySub_spec hqmon_wf hsp_wf).2, (rawPolyMonom_spec hq_wf _).2,
              map_sub, hcm, map_mul, eval_C]
            simpa [m] using hmul
          dsimp only [pu]
          cases hl1 : last.1
          · simp [Bool.false_eq_true, map_sub, hdiff_ev, hl1, boolSign_false]
          · simp [(rawPolyNeg_spec hdiff_b.1).2, map_sub, map_neg, hdiff_ev,
              hl1, boolSign_true]
        have hlast_not : last.2 ∉ st.2.map Prod.fst := by
          intro hmem
          obtain ⟨kv, hkv, hkeq⟩ := List.mem_map.1 hmem
          have := List.find?_eq_none.1 hfind_last kv hkv
          simp [hkeq] at this
        refine ⟨B ++ [q], by simp; omega, by simp [hdlen], ?_, ?_, ?_, ?_, ?_, ?_, hG2_pw,
          ?_, ?_⟩
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun a ha b hb heq ↦ ?_⟩
          rw [List.mem_singleton.1 hb] at heq
          change a = last.2 at heq
          exact hlast_not (heq ▸ ha)
        · intro kv hkv
          rcases List.mem_append.1 hkv with h1 | h2
          · exact hkv_free kv h1
          · rw [List.mem_singleton.1 h2]
            change last.2.length = n ∧ ∀ pr ∈ pivots, last.2.getD pr.1 false = false
            rw [hlast_eq]
            exact hmask_free q
        · intro idx hi
          rw [List.length_append, List.length_singleton] at hi
          set newD := st.2 ++ [(last.2, pu)]
          have hidx_new : idx < newD.length := by simp [newD]; omega
          have hnewD_get : newD.getD idx ([], []) = newD[idx]'hidx_new := by
            simp [List.getD_eq_getElem?_getD, hidx_new]
          rw [hnewD_get]
          change RawMonom.WF n (B ++ [q])[idx] ∧ (B ++ [q])[idx].length ≤ d ∧
            (newD[idx]'hidx_new).1 = monomCharMask n varExpr (B ++ [q])[idx] ∧
            RawPoly.WF n (newD[idx]'hidx_new).2 ∧
            (newD[idx]'hidx_new).2.length ≤ puTermBound (B ++ [q])[idx].length ∧
            (rawToMvPoly n (newD[idx]'hidx_new).2 -
              whChar (maskSupport n (newD[idx]'hidx_new).1) ∈ C.combinatorialIdeal) ∧
            (∀ t ∈ (newD[idx]'hidx_new).2, t.1 ∈ B ++ [q] ∧
              (t.1 = (B ++ [q])[idx] ∨ rawMonomLt t.1 (B ++ [q])[idx] = true) ∧
              t.2.den = 1 ∧ t.2.num.natAbs ≤ puNumBound (B ++ [q])[idx].length) ∧
            ((B ++ [q])[idx] = [] ∧ (newD[idx]'hidx_new).2 = [([], 1)] ∨
             1 ≤ (B ++ [q])[idx].length ∧ ∃ s : ℚ,
               (s = (2 : ℚ) ^ (B ++ [q])[idx].length ∨ s = -((2 : ℚ) ^ (B ++ [q])[idx].length)) ∧
               (newD[idx]'hidx_new).2 = ((B ++ [q])[idx], s) :: (newD[idx]'hidx_new).2.tail ∧
               ∀ t ∈ (newD[idx]'hidx_new).2.tail, t.1.length < (B ++ [q])[idx].length)
          by_cases hlt : idx < B.length
          · have hB_eq : (B ++ [q])[idx] = B[idx] := List.getElem_append_left hlt
            have hD_eq : newD[idx]'hidx_new = st.2[idx]'(by omega) :=
              List.getElem_append_left (hdlen ▸ hlt)
            rw [hB_eq, hD_eq]
            have hd_i := hdict idx hlt
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (hdlen.symm ▸ hlt), Option.getD_some] at hd_i
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hd_i
            exact ⟨h1, h2, h3, h4, h5, h6,
              fun t ht ↦ ⟨List.mem_append_left _ (h7 t ht).1, (h7 t ht).2⟩, h8⟩
          · have hidx : idx = B.length := by omega
            subst hidx
            have hB_eq : (B ++ [q])[B.length] = q := by simp
            have hD_eq : newD[B.length]'(by simp [newD, hdlen]) = (last.2, pu) := by
              simp [newD, hdlen]
            rw [hB_eq, hD_eq]
            dsimp only
            refine ⟨hq_wf, hq_le_d, congrArg Prod.snd hlast_eq, hpu_wf, hpu_len, hpu_ideal,
              fun t ht ↦ ?_, Or.inr ⟨hq_pos, ?_⟩⟩
            · have htd : t ∈ diff ∨ (t.1, -t.2) ∈ diff := by
                dsimp only [pu] at ht
                split_ifs at ht
                · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
                  exact Or.inr (by simpa using hs)
                · exact Or.inl ht
              have hcheck : ∀ u ∈ diff, u.1 ∈ B ++ [q] ∧ (u.1 = q ∨ rawMonomLt u.1 q = true) ∧
                  u.2.den = 1 ∧ u.2.num.natAbs ≤ puNumBound m := by
                intro u hu
                rw [hdiff_eq] at hu
                rcases List.mem_cons.1 hu with rfl | hu'
                · obtain ⟨_, hden, hnum, _⟩ := hdiff_b.2.2 (q, (2 : ℚ) ^ m)
                    (by rw [hdiff_eq]; exact List.mem_cons_self)
                  exact ⟨by simp, Or.inl rfl, hden, hnum.trans hpu_num_le⟩
                · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu'
                  exact ⟨List.mem_append_left _ (hsp_t s hs).1, Or.inr (hsp_lt_q s hs),
                    by rw [Rat.den_neg_eq_den, (hsp_t s hs).2.2.1],
                    by rw [Rat.num_neg_eq_neg_num, Int.natAbs_neg]
                       exact ((hsp_t s hs).2.2.2).trans (by omega)⟩
              rcases htd with hd | hd
              · exact hcheck t hd
              · obtain ⟨h1, h2, h3, h4⟩ := hcheck (t.1, -t.2) hd
                exact ⟨h1, h2, by simpa using h3, by simpa using h4⟩
            · by_cases hl1 : last.1 = true
              · have hpue : pu = rawPolyNeg diff := ite_eq_left hl1
                rw [hpue]
                refine ⟨-((2 : ℚ) ^ m), Or.inr rfl,
                  by simp [hdiff_eq, rawPolyNeg_eq_map], fun t ht ↦ ?_⟩
                simp only [hdiff_eq, rawPolyNeg_eq_map, List.map_cons, List.tail_cons] at ht
                obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
                obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
                exact lt_of_le_of_lt (hsp_t u hu).2.1 (by omega)
              · have hpue : pu = diff := ite_eq_right hl1
                rw [hpue]
                refine ⟨(2 : ℚ) ^ m, Or.inl rfl, by simp [hdiff_eq], fun t ht ↦ ?_⟩
                simp only [hdiff_eq, List.tail_cons] at ht
                obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
                exact lt_of_le_of_lt (hsp_t s hs).2.1 (by omega)
        · intro b hb
          rcases List.mem_append.1 hb with h1 | h2
          · exact (hB_mem b h1).imp_right fun h ↦ List.mem_append_left _ h
          · rw [List.mem_singleton.1 h2]; exact Or.inr (by simp)
        · intro g hg
          obtain ⟨⟨hwfg, qg, tg, hgeq, h1, h2, h3, h4, h5, h6⟩, hgc⟩ := hG2 g hg
          exact ⟨⟨hwfg, qg, tg, hgeq, h1, h2, h3, h4,
            fun t ht ↦ ⟨List.mem_append_left _ (h5 t ht).1, (h5 t ht).2⟩, h6⟩,
            List.mem_append_left _ hgc⟩
        · intro g hg b hb
          rcases List.mem_append.1 hb with h1 | h2
          · exact hG2_B g hg b h1
          · rw [List.mem_singleton.1 h2]
            exact fun hle ↦ hnot_div_q ⟨g, hg, hle⟩
        · intro x hx
          rcases List.mem_append.1 hx with hxp | hxq
          · rcases hcons x hxp with h1 | ⟨h2, h3⟩
            · exact Or.inl h1
            · exact Or.inr ⟨List.mem_append_left _ h2, by simp [h3]⟩
          · rw [List.mem_singleton.1 hxq]
            exact Or.inr ⟨by simp, List.mem_map.2
              ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
                congrArg Prod.snd hlast_eq⟩⟩
        · intro x hx hnot
          rcases hx with rfl | hx'
          · have := hmask_in [] (Or.inl rfl) hnot; simp [this]
          · rcases List.mem_append.1 hx' with hxp | hxq
            · have := hmask_in x (Or.inr hxp) hnot; simp [this]
            · rw [List.mem_singleton.1 hxq]
              exact List.mem_map.2
                ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
                  congrArg Prod.snd hlast_eq⟩
      | some kv =>
        -- `else` branch: `last.2` ALREADY appears in `dict`; emit monic reduced `g` into `G₂`!
        dsimp only
        have hkv_mem := List.mem_of_find?_eq_some hfind_last
        have hkv_eq : kv.1 = last.2 :=
          of_decide_eq_true (List.find?_some
            (p := fun x : List Bool × RawPoly ↦ decide (x.1 = last.2)) hfind_last)
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hkv_mem
        have hiB : idx < B.length := hdlen ▸ hidx_lt
        have hd_i := hdict idx hiB
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
          Option.getD_some] at hd_i
        obtain ⟨hb_wf, _, _, hpu_wf, hpu_len, hpu_mem, hpu_t, hpu_hd⟩ := hd_i
        set b := B[idx]
        have hbq : rawMonomLt b q = true := hB_lt_q b (List.getElem_mem hiB)
        have hblen : b.length ≤ m := by
          have := length_le_of_rawMonomLt hbq; omega
        have hpu_lt_q : ∀ t ∈ (st.2[idx]'(by omega)).2, rawMonomLt t.1 q = true := by
          intro t ht
          rcases (hpu_t t ht).2.1 with hteq | htb
          · rw [hteq]; exact hbq
          · exact rawMonomLt_trans htb hbq
        have hpu_deg : ∀ t ∈ (st.2[idx]'(by omega)).2, t.1.length ≤ m := by
          intro t ht
          have := length_le_of_rawMonomLt (hpu_lt_q t ht); omega
        have htot_b := int_poly_add_sub_bounds (d := m) hsp_wf hpu_wf
          (hsp_len.trans (Nat.mul_le_mul_left _ (puTermBound_mono (Nat.sub_le m 1))))
          (hpu_len.trans (puTermBound_mono hblen))
          (fun t ht ↦ ⟨(hsp_t t ht).2.1.trans (Nat.sub_le m 1), (hsp_t t ht).2.2.1,
            (hsp_t t ht).2.2.2.trans (Nat.mul_le_mul_left _ (puNumBound_mono (Nat.sub_le m 1)))⟩)
          (fun t ht ↦ ⟨hpu_deg t ht, (hpu_t t ht).2.2.1,
            (hpu_t t ht).2.2.2.trans (puNumBound_mono hblen)⟩) last.1
        set tot := if last.1 then rawPolySub sumProper (st.2[idx]'(by omega)).2
          else rawPolyAdd sumProper (st.2[idx]'(by omega)).2
        have h2pos : 0 < 2 ^ m := Nat.pow_pos (by omega)
        have h2ne : ((2 : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
        have hinv_ne : ((2 : ℚ) ^ m)⁻¹ ≠ 0 := inv_ne_zero h2ne
        set comb := rawPolySmul ((2 : ℚ) ^ m)⁻¹ tot
        have hcomb_wf : RawPoly.WF n comb := (rawPolySmul_spec _ htot_b.1).1
        set g := rawPolySub (rawPolyMonom q 1) comb
        have hq1_wf := (rawPolyMonom_spec hq_wf 1).1
        have hg_wf : RawPoly.WF n g := (rawPolySub_spec hq1_wf hcomb_wf).1
        set tail := rawPolyNeg comb
        have htot_lt_q : ∀ t ∈ tot, t.1 ∈ B ∧ rawMonomLt t.1 q = true := by
          intro t ht
          rcases (htot_b.2.2 t ht).2.2.2 with h1 | h2
          · obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h1
            rw [← hueq]; exact ⟨(hsp_t u hu).1, hsp_lt_q u hu⟩
          · obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h2
            rw [← hueq]; exact ⟨(hpu_t u hu).1, hpu_lt_q u hu⟩
        have hg_eq : g = (q, 1) :: tail := by
          have htail_wf := (rawPolyNeg_spec hcomb_wf).1
          have hrhs_wf : RawPoly.WF n ((q, 1) :: tail) := by
            refine ⟨fun t ht ↦ ?_, List.pairwise_cons.2 ⟨fun t ht ↦ ?_, htail_wf.2⟩⟩
            · rcases List.mem_cons.1 ht with rfl | ht'
              · exact ⟨hq_wf, one_ne_zero⟩
              · exact htail_wf.1 t ht'
            · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
              simp only [comb, rawPolySmul_of_ne hinv_ne] at hu
              obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
              exact (htot_lt_q v hv).2
          have hmv : rawToMvPoly n g = rawToMvPoly n ((q, 1) :: tail) := by
            have hcons_mv : rawToMvPoly n ((q, 1) :: tail) =
                monomial (rawToMonom n q) 1 + rawToMvPoly n tail :=
              rawToMvPoly_cons n (q, 1) tail
            rw [(rawPolySub_spec hq1_wf hcomb_wf).2, (rawPolyMonom_spec hq_wf 1).2,
              hcons_mv, (rawPolyNeg_spec hcomb_wf).2, sub_eq_add_neg]
          rw [← mvPolyToRaw_rawToMvPoly hg_wf, hmv, mvPolyToRaw_rawToMvPoly hrhs_wf]
        have hg_ideal : rawToMvPoly n g ∈ C.combinatorialIdeal := by
          rw [Instance.mem_combinatorialIdeal_iff]
          intro φ hφ
          have hqev := hsol_eval_monom φ q hφ hq_wf
          rw [show subseqTerms n varExpr q = terms from rfl, hterms_split, List.map_append,
            List.sum_append, List.map_singleton, List.sum_singleton, ← hsp_ev φ hφ] at hqev
          have hpu_ev : eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n (st.2[idx]'(by omega)).2) =
              eval (fun i ↦ (φ i : ℚ)) (whChar (maskSupport n last.2)) := by
            have h0 := (Instance.mem_combinatorialIdeal_iff.1 hpu_mem) φ hφ
            rw [map_sub, sub_eq_zero] at h0
            rwa [hkv_eq] at h0
          have htot_ev : eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n tot) =
              eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n sumProper) +
                boolSign last.1 * eval (fun i ↦ (φ i : ℚ)) (whChar (maskSupport n last.2)) := by
            dsimp only [tot]
            cases hl1 : last.1
            · simp [(rawPolyAdd_spec hsp_wf hpu_wf).2, hpu_ev, boolSign_false]
            · simp [(rawPolySub_spec hsp_wf hpu_wf).2, hpu_ev, boolSign_true, sub_eq_add_neg]
          rw [(rawPolySub_spec hq1_wf hcomb_wf).2, (rawPolyMonom_spec hq_wf 1).2,
            (rawPolySmul_spec _ htot_b.1).2, map_sub, map_mul, eval_C, htot_ev]
          simpa [m] using sub_eq_zero.2 hqev
        have htot_bound_len : (2 ^ m - 1) * puTermBound m + puTermBound m =
            2 ^ m * puTermBound m := by
          calc (2 ^ m - 1) * puTermBound m + puTermBound m
              = (2 ^ m - 1) * puTermBound m + 1 * puTermBound m := by rw [Nat.one_mul]
            _ = (2 ^ m - 1 + 1) * puTermBound m := (Nat.add_mul _ _ _).symm
            _ = 2 ^ m * puTermBound m := by rw [Nat.sub_add_cancel h2pos]
        have htot_bound_num : (2 ^ m - 1) * puNumBound m + puNumBound m =
            2 ^ m * puNumBound m := by
          calc (2 ^ m - 1) * puNumBound m + puNumBound m
              = (2 ^ m - 1) * puNumBound m + 1 * puNumBound m := by rw [Nat.one_mul]
            _ = (2 ^ m - 1 + 1) * puNumBound m := (Nat.add_mul _ _ _).symm
            _ = 2 ^ m * puNumBound m := by rw [Nat.sub_add_cancel h2pos]
        have htail_len : tail.length ≤ 2 ^ m * puTermBound m := by
          have : tail.length = tot.length := by
            simp [tail, comb, rawPolyNeg_eq_map, rawPolySmul_of_ne hinv_ne]
          rw [this]
          exact htot_b.2.1.trans (by linarith [htot_bound_len])
        have htail_terms : ∀ t ∈ tail, t.1 ∈ B ∧ rawMonomLt t.1 q = true ∧
            t.2.den ∣ 2 ^ m ∧ t.2.num.natAbs ≤ 2 ^ m * puNumBound m := by
          intro t ht
          simp only [tail, comb, rawPolyNeg_eq_map, rawPolySmul_of_ne hinv_ne,
            List.mem_map] at ht
          obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := ht
          obtain ⟨hvB, hvlt⟩ := htot_lt_q v hv
          obtain ⟨_, hvden, hvnum, _⟩ := htot_b.2.2 v hv
          set qv : ℚ := -(((2 : ℚ) ^ m)⁻¹ * v.2)
          set z : ℤ := v.2.num
          have hv_int : v.2 = (z : ℚ) := by
            rw [← Rat.num_div_den v.2, hvden]; simp [z]
          have hqv_eq : qv = ((-z : ℤ) : ℚ) / ((2 ^ m : ℕ) : ℚ) := by
            simp only [qv, hv_int, div_eq_inv_mul, Int.cast_neg, Nat.cast_pow, Nat.cast_ofNat]
            ring
          have hdiv_eq : qv = Rat.divInt (-z) ((2 ^ m : ℕ) : ℤ) := by
            rw [Rat.divInt_eq_div, Int.cast_natCast, hqv_eq]
          have hdvd_den : qv.den ∣ 2 ^ m := by
            have hdnz : ((2 ^ m : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 h2pos)
            rw [hdiv_eq, Rat.den_divInt, ite_eq_right hdnz, Int.natAbs_natCast]
            exact Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_left _ _))
          refine ⟨hvB, hvlt, hdvd_den, ?_⟩
          obtain ⟨kd, hkd⟩ := hdvd_den
          have hkd_pos : 1 ≤ kd := by
            rcases Nat.eq_zero_or_pos kd with rfl | hp
            · rw [Nat.mul_zero] at hkd; omega
            · exact hp
          have hcross : qv.num * (kd : ℤ) = -z := by
            have hq_rat : (qv.num : ℚ) / (qv.den : ℚ) = ((-z : ℤ) : ℚ) / ((2 ^ m : ℕ) : ℚ) := by
              rw [Rat.num_div_den, hqv_eq]
            have hden_ne : (qv.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 qv.pos.ne'
            have h2q_ne : ((2 ^ m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 h2pos)
            have hc := (div_eq_div_iff hden_ne h2q_ne).1 hq_rat
            have hc' : (qv.num : ℚ) * (qv.den : ℚ) * (kd : ℚ) = (-z : ℚ) * (qv.den : ℚ) := by
              calc (qv.num : ℚ) * (qv.den : ℚ) * (kd : ℚ)
                  = (qv.num : ℚ) * ((qv.den * kd : ℕ) : ℚ) := by push_cast; ring
                _ = (qv.num : ℚ) * ((2 ^ m : ℕ) : ℚ) := by rw [← hkd]
                _ = ((-z : ℤ) : ℚ) * (qv.den : ℚ) := hc
            have hc'' : ((qv.num * (kd : ℤ) : ℤ) : ℚ) = ((-z : ℤ) : ℚ) :=
              mul_right_cancel₀ hden_ne (by push_cast; linarith)
            exact Int.cast_injective hc''
          have habs : qv.num.natAbs ≤ z.natAbs := by
            have h1 := congrArg Int.natAbs hcross
            rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at h1
            calc qv.num.natAbs = qv.num.natAbs * 1 := (Nat.mul_one _).symm
              _ ≤ qv.num.natAbs * kd := Nat.mul_le_mul_left _ hkd_pos
              _ = z.natAbs := h1
          exact habs.trans (hvnum.trans (by linarith [htot_bound_num]))
        have htail_top : (∀ t ∈ tail, t.1.length < m) ∨
            (∃ b₀ : RawMonom, ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ (b₀, s) ∈ tail ∧ b₀.length = m ∧
              ∀ t ∈ tail, t ≠ (b₀, s) → t.1.length < m) := by
          rcases lt_or_eq_of_le hblen with hblt | hbeq
          · left
            intro t ht
            simp only [tail, comb, rawPolyNeg_eq_map, rawPolySmul_of_ne hinv_ne,
              List.mem_map] at ht
            obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := ht
            rcases (htot_b.2.2 v hv).2.2.2 with h1 | h2
            · obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h1
              rw [← hueq]; exact lt_of_le_of_lt (hsp_t u hu).2.1 (by omega)
            · obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h2
              rw [← hueq]
              rcases (hpu_t u hu).2.1 with hueq2 | hub
              · rw [hueq2]; exact hblt
              · have := length_le_of_rawMonomLt hub; omega
          · right
            rcases hpu_hd with ⟨hb0, _⟩ | ⟨_, spu, hspu, hpu_cons, hpu_tl⟩
            · rw [hb0] at hbeq; simp at hbeq; omega
            · -- `tot` has unique degree-`m` head `(b, ±2^m)`!
              let stot : ℚ := if last.1 then -spu else spu
              have hstot : stot = (2 : ℚ) ^ m ∨ stot = -((2 : ℚ) ^ m) := by
                dsimp only [stot]
                rw [hbeq] at hspu
                cases last.1 <;> rcases hspu with h | h <;> simp [h]
              have hb_coeff_tot : (rawToMvPoly n tot).coeff (rawToMonom n b) = stot := by
                have hsp_b : (rawToMvPoly n sumProper).coeff (rawToMonom n b) = 0 := by
                  rw [coeff_rawToMvPoly_of_wf hsp_wf]
                  have hnone : sumProper.find? (fun t ↦ decide (t.1 =
                    monomToRaw (rawToMonom n b))) =
                      none := List.find?_eq_none.2 fun t ht ↦ by
                    rw [monomToRaw_rawToMonom hb_wf]
                    intro htb
                    have htb' : t.1 = b := of_decide_eq_true htb
                    have := (hsp_t t ht).2.1
                    rw [htb', hbeq] at this; omega
                  simp [hnone]
                have hpu_b : (rawToMvPoly n (st.2[idx]'(by omega)).2).coeff (rawToMonom n b) =
                  spu := by
                  rw [coeff_rawToMvPoly_of_wf hpu_wf, monomToRaw_rawToMonom hb_wf, hpu_cons]
                  simp
                dsimp only [tot, stot]
                cases last.1
                · simp [(rawPolyAdd_spec hsp_wf hpu_wf).2, hsp_b, hpu_b]
                · simp [(rawPolySub_spec hsp_wf hpu_wf).2, hsp_b, hpu_b]
              let stail : ℚ := -(((2 : ℚ) ^ m)⁻¹ * stot)
              have hstail : stail = 1 ∨ stail = -1 := by
                dsimp only [stail]
                rcases hstot with h | h <;> rw [h]
                · right; rw [inv_mul_cancel₀ h2ne]
                · left; rw [mul_neg, inv_mul_cancel₀ h2ne, neg_neg]
              have hstot_ne : stot ≠ 0 := by
                rcases hstot with h | h <;> rw [h]
                · exact h2ne
                · exact neg_ne_zero.2 h2ne
              have hbstot_mem : (b, stot) ∈ tot := by
                rw [coeff_rawToMvPoly_of_wf htot_b.1, monomToRaw_rawToMonom hb_wf] at hb_coeff_tot
                cases hf : tot.find? (fun t ↦ decide (t.1 = b)) with
                | none => rw [hf] at hb_coeff_tot; exact absurd hb_coeff_tot.symm hstot_ne
                | some t =>
                  rw [hf] at hb_coeff_tot
                  have htm := List.mem_of_find?_eq_some hf
                  have hteq : t.1 = b :=
                    of_decide_eq_true (List.find?_some
                      (p := fun x : RawMonom × ℚ ↦ decide (x.1 = b)) hf)
                  rcases t with ⟨tm, tq⟩
                  dsimp at hteq hb_coeff_tot
                  subst hteq hb_coeff_tot
                  exact htm
              have hbtail_mem : (b, stail) ∈ tail := by
                simp only [tail, comb, rawPolyNeg_eq_map, rawPolySmul_of_ne hinv_ne, List.mem_map]
                exact ⟨(b, ((2 : ℚ) ^ m)⁻¹ * stot), ⟨(b, stot), hbstot_mem, rfl⟩, rfl⟩
              refine ⟨b, stail, hstail, hbtail_mem, hbeq, fun t ht hne ↦ ?_⟩
              simp only [tail, comb, rawPolyNeg_eq_map, rawPolySmul_of_ne hinv_ne,
                List.mem_map] at ht
              obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := ht
              have hvb : v.1 ≠ b := by
                intro heq
                apply hne
                have hnd_tot : tot.Pairwise (fun x y ↦ x.1 ≠ y.1) :=
                  htot_b.1.2.imp fun h hxy ↦ by rw [hxy, rawMonomLt_irrefl] at h; cases h
                have huniq : ∀ (L : RawPoly), L.Pairwise (fun x y ↦ x.1 ≠ y.1) →
                    v ∈ L → (b, stot) ∈ L → v = (b, stot) := by
                  intro L hpw hvL hbL
                  induction L with
                  | nil => cases hvL
                  | cons w ws ihw =>
                    obtain ⟨hw, hws⟩ := List.pairwise_cons.1 hpw
                    rcases List.mem_cons.1 hvL with rfl | hvs <;>
                      rcases List.mem_cons.1 hbL with rfl | hbs
                    · rfl
                    · exact absurd heq (hw _ hbs)
                    · exact absurd heq.symm (hw _ hvs)
                    · exact ihw hws hvs hbs
                rw [huniq tot hnd_tot hv hbstot_mem]
              rcases (htot_b.2.2 v hv).2.2.2 with h1 | h2
              · obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h1
                rw [← hueq]; exact lt_of_le_of_lt (hsp_t u hu).2.1 (by omega)
              · obtain ⟨u, hu, hueq⟩ := List.mem_map.1 h2
                rw [hpu_cons] at hu
                rcases List.mem_cons.1 hu with hu0 | hutl
                · rw [← hueq, hu0] at hvb; exact absurd rfl hvb
                · rw [← hueq]; exact hbeq ▸ hpu_tl u hutl
        have hg_is : IsMinorityBasisPoly C d B g :=
          ⟨hg_wf, q, tail, hg_eq, hq_pos, hq_le_d, hg_ideal, htail_len, htail_terms, htail_top⟩
        have hg_head : (g.headD ([], 0)).1 = q := by simp [hg_eq]
        refine ⟨B, by simp; omega, hdlen, hnd, hkv_free, fun idx hi ↦ hdict idx hi,
          fun x hx ↦ (hB_mem x hx).imp_right fun h ↦ List.mem_append_left _ h,
          ?_, ?_, ?_, ?_, ?_⟩
        · intro g' hg'
          rcases List.mem_append.1 hg' with h1 | h2
          · exact ⟨(hG2 g' h1).1, List.mem_append_left _ (hG2 g' h1).2⟩
          · rw [List.mem_singleton.1 h2]
            exact ⟨hg_is, by rw [hg_head]; simp⟩
        · intro g' hg' x hx
          rcases List.mem_append.1 hg' with h1 | h2
          · exact hG2_B g' h1 x hx
          · rw [List.mem_singleton.1 h2, hg_head]
            intro hle
            have hx_wf : RawMonom.WF n x := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
              exact (hdict j hj).1
            have hlt_xq := (rawMonomLt_iff_degLex_lt hx_wf hq_wf).1 (hB_lt_q x hx)
            exact not_lt_of_ge (_root_.MonomialOrder.degLex.toSyn_monotone hle) hlt_xq
        · rw [List.pairwise_append]
          refine ⟨hG2_pw, List.pairwise_singleton _ _, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
          rw [List.mem_singleton.1 hg₂, hg_head]
          refine ⟨fun hle ↦ hnot_div_q ⟨g₁, hg₁, hle⟩, fun hle ↦ ?_⟩
          have hc₁ := (hG2 g₁ hg₁).2
          have hlt₁ := (rawMonomLt_iff_degLex_lt (hG2_head_wf g₁ hg₁) hq_wf).1 (hprev_lt_q _ hc₁)
          exact not_lt_of_ge (_root_.MonomialOrder.degLex.toSyn_monotone hle) hlt₁
        · intro x hx
          rcases List.mem_append.1 hx with hxp | hxq
          · rcases hcons x hxp with ⟨g₁, hg₁, hle⟩ | h2
            · exact Or.inl ⟨g₁, List.mem_append_left _ hg₁, hle⟩
            · exact Or.inr h2
          · rw [List.mem_singleton.1 hxq]
            exact Or.inl ⟨g, by simp, by rw [hg_head]⟩
        · intro x hx hnot
          have hnot_old : ¬ ∃ g₁ ∈ st.1, rawToMonom n (g₁.headD ([], 0)).1 ≤ rawToMonom n x :=
            fun ⟨g₁, hg₁, hle⟩ ↦ hnot ⟨g₁, List.mem_append_left _ hg₁, hle⟩
          rcases hx with rfl | hx'
          · exact hmask_in [] (Or.inl rfl) hnot_old
          · rcases List.mem_append.1 hx' with hxp | hxq
            · exact hmask_in x (Or.inr hxp) hnot_old
            · rw [List.mem_singleton.1 hxq] at hnot
              exact absurd ⟨g, by simp, by rw [hg_head]⟩ hnot

private theorem runAlg1_dict_B_ext {st2 : List (List Bool × RawPoly)} {B : List RawMonom}
    (hdlen : st2.length = B.length)
    (hdict : ∀ idx (hi : idx < B.length),
      (B[idx] = [] ∧ (st2.getD idx ([], [])).2 = [([], 1)]) ∨
      ∃ s : ℚ, (st2.getD idx ([], [])).2 = (B[idx], s) :: (st2.getD idx ([], [])).2.tail) :
    B = st2.map fun kv ↦ (kv.2.headD ([], 0)).1 := by
  refine List.ext_getElem (by rw [List.length_map, hdlen]) fun idx h₁ h₂ ↦ ?_
  rw [List.getElem_map]
  have hget : st2.getD idx ([], []) = st2[idx] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hdlen.symm ▸ h₁), Option.getD_some]
  rcases hdict idx h₁ with ⟨hb0, hkv0⟩ | ⟨s, hkv_cons⟩
  · rw [hget] at hkv0
    rw [hkv0, hb0]; rfl
  · rw [← hget, hkv_cons]; rfl

private theorem runAlg1_dict_B_eq {Γ : Language booleanDomain} {hΓ : Γ.IsMinorityClosed}
    (C : Instance Γ) {pivots : List (ℕ × BVRow)}
    (heq_piv : gf2RREFPivots C.numVars
      (compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C)) = some pivots)
    (d : ℕ) :
    let n := C.numVars
    let varExpr := pivotsToVarExpr n pivots
    let henv := enumMonomsPosUpTo n d
    ∀ (consumed : List RawMonom), consumed <+: henv →
      let st := runAlg1OnMonoms n varExpr consumed
      let B := st.2.map fun kv ↦ (kv.2.headD ([], 0)).1
      [] ∈ B ∧ B.Pairwise (fun a b ↦ rawMonomLt a b = true) := by
  intro n varExpr henv consumed hpref
  obtain ⟨_, henum_pw, _⟩ := enumMonomsPosUpTo_spec n d
  have hB_eq : ∀ (l : List RawMonom) (hl : l <+: henv),
      let st := runAlg1OnMonoms n varExpr l
      let B' := st.2.map fun kv ↦ (kv.2.headD ([], 0)).1
      B'.Nodup ∧ [] ∈ B' ∧ (∀ b ∈ B', b = [] ∨ b ∈ l) ∧
        ∀ m ∈ l, (∃ g ∈ st.1, rawToMonom n (g.headD ([], 0)).1 ≤ rawToMonom n m) ∨ m ∈ B' := by
    intro l hl
    obtain ⟨B, _, hdlen, hnd, _, hdict, hB_mem, _, _, _, hcons, _⟩ :=
      runAlg1_prefix_invariant C heq_piv d l hl
    set st := runAlg1OnMonoms n varExpr l
    set B' := st.2.map fun kv ↦ (kv.2.headD ([], 0)).1
    have hBeq : B = B' := runAlg1_dict_B_ext hdlen fun idx hi ↦ by
      rcases (hdict idx hi).2.2.2.2.2.2.2 with ⟨hb0, hkv0⟩ | ⟨_, s, _, hkv_cons, _⟩
      · left; exact ⟨hb0, hkv0⟩
      · right; exact ⟨s, hkv_cons⟩
    have hB_nd : B'.Nodup := by
      rw [← hBeq, List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hij heq
      have hid : i < st.2.length := by dsimp [st, n, varExpr]; exact hdlen.symm ▸ hi
      have hjd : j < st.2.length := by dsimp [st, n, varExpr]; exact hdlen.symm ▸ hj
      have hmi := (hdict i hi).2.2.1; have hmj := (hdict j hj).2.2.1
      dsimp only [alg1DictAt, alg1PrefixState] at hmi hmj
      change (st.2.getD i ([], [])).1 = _ at hmi
      change (st.2.getD j ([], [])).1 = _ at hmj
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hid, List.getElem?_eq_getElem hjd, Option.getD_some] at hmi hmj
      have hmeq : st.2[i].1 = st.2[j].1 := by dsimp [st, n, varExpr]; rw [hmi, hmj, heq]
      exact (List.pairwise_iff_getElem.1 hnd) i j (by simpa using hid) (by simpa using hjd) hij
        (by simpa using hmeq)
    have hstep_p : ∀ (s : Alg1State) (x : RawMonom),
        s.2 <+: (alg1Step n varExpr s x).2 := by
      intro s x; rw [alg1Step_eq_ite]; dsimp only
      by_cases hdx : (s.1.any fun g ↦ (rawMonomDiv x (g.headD ([], 0)).1).isSome) = true
      · rw [ite_eq_left hdx]
      · rw [ite_eq_right hdx]
        cases s.2.find? _ with
        | none => exact List.prefix_append _ _
        | some _ => exact List.prefix_refl _
    have hpref0 : [(zeroBits n, [([], (1 : ℚ))])] <+: st.2 := by
      suffices h : ∀ xs : List RawMonom,
          [(zeroBits n, [([], (1 : ℚ))])] <+: (runAlg1OnMonoms n varExpr xs).2 from h l
      intro xs; induction xs using List.reverseRecOn with
      | nil => rw [runAlg1OnMonoms_nil]
      | append_singleton ys x ihx =>
        rw [runAlg1OnMonoms_append_singleton]; exact ihx.trans (hstep_p _ x)
    obtain ⟨tl, htl⟩ := hpref0
    have h0_mem : [] ∈ B' :=
      List.mem_map.2 ⟨(zeroBits n, [([], 1)]), by rw [← htl]; exact List.mem_cons_self, rfl⟩
    refine ⟨hB_nd, h0_mem, fun b hb ↦ hB_mem b (hBeq.symm ▸ hb), fun m hm ↦ ?_⟩
    rcases hcons m hm with h1 | ⟨hB, _⟩
    · exact Or.inl h1
    · exact Or.inr (by change m ∈ B'; rw [← hBeq]; exact hB)
  induction consumed using List.reverseRecOn with
  | nil => simp [runAlg1OnMonoms_nil]
  | append_singleton prev q ih =>
    have hprev_pref : prev <+: henv := (List.prefix_append prev [q]).trans hpref
    obtain ⟨h0_prev, hpw_prev⟩ := ih hprev_pref
    have hq_enum : q ∈ henv := hpref.subset (by simp)
    obtain ⟨_, hq_pos, _⟩ := ((enumMonomsPosUpTo_spec n d).1 q).1 hq_enum
    have hprev_lt_q : ∀ m ∈ prev, rawMonomLt m q = true := by
      intro m hm; obtain ⟨rest, hfull⟩ := hpref
      rw [List.append_assoc, List.singleton_append] at hfull
      have hpw_sub := henum_pw; dsimp only [henv] at hfull; rw [← hfull] at hpw_sub
      exact (List.pairwise_append.1 hpw_sub).2.2 m hm q List.mem_cons_self
    have hst_eq : runAlg1OnMonoms n varExpr (prev ++ [q]) =
        alg1Step n varExpr (runAlg1OnMonoms n varExpr prev) q :=
      runAlg1OnMonoms_append_singleton n varExpr prev q
    dsimp only; rw [hst_eq, alg1Step_eq_ite]; dsimp only
    set st := runAlg1OnMonoms n varExpr prev
    by_cases hdiv : (st.1.any fun g ↦ (rawMonomDiv q (g.headD ([], 0)).1).isSome) = true
    · rw [ite_eq_left hdiv]; exact ⟨h0_prev, hpw_prev⟩
    · rw [ite_eq_right hdiv]
      cases hfind : st.2.find? (fun kv ↦
          decide (kv.1 = ((subseqTerms n varExpr q).getLastD (false, zeroBits n)).2)) with
      | some kv => exact ⟨h0_prev, hpw_prev⟩
      | none =>
        rw [List.map_append, List.map_singleton]
        set pu_new :=
          if ((subseqTerms n varExpr q).getLastD (false, zeroBits n)).1 then
            rawPolyNeg (rawPolySub (rawPolyMonom q ((2 : ℚ) ^ q.length))
              ((subseqTerms n varExpr q).dropLast.foldl
                (fun acc pr ↦
                  let pu := ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
                  if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu) []))
          else
            rawPolySub (rawPolyMonom q ((2 : ℚ) ^ q.length))
              ((subseqTerms n varExpr q).dropLast.foldl
                (fun acc pr ↦
                  let pu := ((st.2.find? fun kv ↦ decide (kv.1 = pr.2)).map Prod.snd).getD []
                  if pr.1 then rawPolySub acc pu else rawPolyAdd acc pu) [])
        set b_new := (pu_new.headD ([], 0)).1
        have hst'_eq :
            (st.1, st.2 ++ [(((subseqTerms n varExpr q).getLastD (false, zeroBits n)).2, pu_new)]) =
              runAlg1OnMonoms n varExpr (prev ++ [q]) := by
          rw [hst_eq, alg1Step_eq_ite]
          change _ =
            (if (st.1.any fun g ↦ (rawMonomDiv q (g.headD ([], 0)).1).isSome) = true then st
            else match st.2.find? (fun kv ↦
                decide (kv.1 = ((subseqTerms n varExpr q).getLastD (false, zeroBits n)).2)) with
              | none => (st.1, st.2 ++
                  [(((subseqTerms n varExpr q).getLastD (false, zeroBits n)).2, pu_new)])
              | some kv => _)
          rw [ite_eq_right hdiv, hfind]
        obtain ⟨hB_nd, h0_cur, hB_mem_cur, _⟩ := hB_eq (prev ++ [q]) hpref
        obtain ⟨_, _, _, hcons_prev⟩ := hB_eq prev hprev_pref
        have hb_mem_cur : b_new ∈ (runAlg1OnMonoms n varExpr (prev ++ [q])).2.map
            fun kv ↦ (kv.2.headD ([], 0)).1 := by
          rw [← hst'_eq, List.map_append, List.map_singleton]
          exact List.mem_append_right _ (List.mem_singleton.2 rfl)
        have hb_not_prev : b_new ∉ st.2.map fun kv ↦ (kv.2.headD ([], 0)).1 := fun hmem ↦ by
          have hmap_eq : (runAlg1OnMonoms n varExpr (prev ++ [q])).2.map
              (fun kv ↦ (kv.2.headD ([], 0)).1) =
              (st.2.map fun kv ↦ (kv.2.headD ([], 0)).1) ++ [b_new] := by
            rw [← hst'_eq, List.map_append, List.map_singleton]
          rw [hmap_eq, List.nodup_append] at hB_nd
          exact hB_nd.2.2 b_new hmem b_new (List.mem_singleton.2 rfl) rfl
        have hb_ne_nil : b_new ≠ [] := fun h0 ↦ hb_not_prev (h0 ▸ h0_prev)
        have hb_not_in_prev : b_new ∉ prev := fun hmp ↦ by
          rcases hcons_prev b_new hmp with ⟨g, hg, hgle⟩ | hmB
          · obtain ⟨B_c, _, hdlen_c, _, _, hdict_c, _, _, hG2_B_c, _, _, _⟩ :=
              runAlg1_prefix_invariant C heq_piv d (prev ++ [q]) hpref
            have hBeq_c : B_c = (runAlg1OnMonoms n varExpr (prev ++ [q])).2.map
                fun kv ↦ (kv.2.headD ([], 0)).1 :=
              runAlg1_dict_B_ext hdlen_c fun idx hi ↦ by
                rcases (hdict_c idx hi).2.2.2.2.2.2.2 with ⟨hb0, hkv0⟩ | ⟨_, s, _, hkv_cons, _⟩
                · left; exact ⟨hb0, hkv0⟩
                · right; exact ⟨s, hkv_cons⟩
            exact hG2_B_c g (by dsimp only [alg1PrefixState, n, varExpr]; rw [← hst'_eq]; exact hg)
              b_new (hBeq_c ▸ hb_mem_cur) hgle
          · exact hb_not_prev hmB
        have hbq : b_new = q := by
          rcases hB_mem_cur b_new hb_mem_cur with h0 | hmem_pq
          · exact absurd h0 hb_ne_nil
          · rcases List.mem_append.1 hmem_pq with hmp | hmq
            · exact absurd hmp hb_not_in_prev
            · exact List.mem_singleton.1 hmq
        refine ⟨List.mem_append_left _ h0_prev,
          List.pairwise_append.2 ⟨hpw_prev, List.pairwise_singleton _ _, fun b hb _ hbb' ↦ ?_⟩⟩
        rw [List.mem_singleton.1 hbb', hbq]
        obtain ⟨_, _, hB_mem_prev, _⟩ := hB_eq prev hprev_pref
        rcases hB_mem_prev b hb with rfl | hbp
        · exact rawMonomLt_of_length_lt hq_pos
        · exact hprev_lt_q b hbp
/-- Ordered standard monomial list `B(G₂)` extracted from Algorithm 1's output dictionary. -/
@[expose] def alg1BasisList (n : ℕ) (pivots : List (ℕ × BVRow)) (d : ℕ) : List RawMonom :=
  (runAlg1OnMonoms n (pivotsToVarExpr n pivots) (enumMonomsPosUpTo n d)).2.map
    fun kv ↦ (kv.2.headD ([], 0)).1
/-- **Lemma 3.6 (`lem:C`, `main.tex:773–775`)**. Let `B = alg1BasisList C.numVars pivots d` be
Algorithm 1's ordered list of standard monomials `B(G₂)`. Then:
1. `B` is nonempty (`[] ∈ B`) and coincides on all degree-`≤ d` monomials with the set of
   monomials not divisible by any leading monomial in `minorityTruncatedGB hΓ d C`.
2. Every `b_i ∈ B` (corresponding to `a_i = st.2[i]`) is congruent modulo `C.combinatorialIdeal` to
   a `ℚ`-linear combination of strictly earlier `b_j ∈ B` (`j < i`, hence `b_j ≺[degLex] b_i`)
   plus a nonzero scalar multiple of its longest Boolean term's Walsh–Hadamard character. -/
theorem lemma_C {Γ : Language booleanDomain} {hΓ : Γ.IsMinorityClosed}
    (C : Instance Γ) {pivots : List (ℕ × BVRow)}
    (heq_piv : gf2RREFPivots C.numVars
      (compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C)) = some pivots)
    (d : ℕ) :
    [] ∈ alg1BasisList C.numVars pivots d ∧
    (∀ m : RawMonom, RawMonom.WF C.numVars m → m.length ≤ d →
      (m ∈ alg1BasisList C.numVars pivots d ↔
        ∀ g ∈ minorityTruncatedGB hΓ d C,
          ¬ _root_.MonomialOrder.degLex.degree g ≤ rawToMonom C.numVars m)) ∧
    ∀ (i : ℕ) (hi : i < (alg1BasisList C.numVars pivots d).length),
      ∃ (c₀ : ℚ) (linComb : MvPolynomial (Fin C.numVars) ℚ),
        c₀ ≠ 0 ∧
        (∀ α ∈ linComb.support,
          ∃ (j : ℕ) (_ : j < i),
            α = rawToMonom C.numVars (alg1BasisList C.numVars pivots d)[j] ∧
            rawMonomLt (alg1BasisList C.numVars pivots d)[j]
              (alg1BasisList C.numVars pivots d)[i] = true) ∧
        monomial (rawToMonom C.numVars (alg1BasisList C.numVars pivots d)[i]) 1 -
          (linComb + MvPolynomial.C c₀ * whChar (maskSupport C.numVars
            (monomCharMask C.numVars (pivotsToVarExpr C.numVars pivots)
              (alg1BasisList C.numVars pivots d)[i]))) ∈
          C.combinatorialIdeal := by
  set n := C.numVars; set varExpr := pivotsToVarExpr n pivots
  set st := runAlg1OnMonoms n varExpr (enumMonomsPosUpTo n d)
  set B' : List RawMonom := st.2.map fun kv ↦ (kv.2.headD ([], 0)).1
  obtain ⟨B, _, hdlen, _, _, hdict, _, hG2, hG2_B, _, hcons, _⟩ :=
    runAlg1_prefix_invariant C heq_piv d _ (List.prefix_refl _)
  obtain ⟨h0_mem, hpw_B'⟩ := runAlg1_dict_B_eq C heq_piv d _ (List.prefix_refl _)
  have hBeq : B = B' := runAlg1_dict_B_ext hdlen fun idx hi ↦ by
    rcases (hdict idx hi).2.2.2.2.2.2.2 with ⟨hb0, hkv0⟩ | ⟨_, s, _, hkv_cons, _⟩
    · left; exact ⟨hb0, hkv0⟩
    · right; exact ⟨s, hkv_cons⟩
  have htrunc_eq : minorityTruncatedGB hΓ d C = ((st.1).map (rawToMvPoly n)).toFinset := by
    rw [minorityTruncatedGB_eq_toFinset, minorityRawGB_eq_fromMonoms,
      minorityRawGBFromMonoms_eq_match]
    change ((match gf2RREFPivots n
          (compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C)) with
        | none => [[([], 1)]]
        | some pivots => canonRawBasis (runAlg1OnMonoms n (pivotsToVarExpr n pivots)
              (enumMonomsPosUpTo n d)).1).map (rawToMvPoly n)).toFinset =
      (st.1.map (rawToMvPoly n)).toFinset
    rw [heq_piv]; ext f; simp [st, varExpr, mem_canonRawBasis_iff]
  refine ⟨h0_mem, fun m hm_wf hm_d ↦ ?_, fun i hi ↦ ?_⟩
  · have hdeg_mem : ∀ gr ∈ st.1, _root_.MonomialOrder.degLex.degree (rawToMvPoly n gr) =
        rawToMonom n (gr.headD ([], 0)).1 := fun gr hgr ↦ by
      obtain ⟨hwf, qg, tg, hqg, _⟩ := (hG2 gr hgr).1
      rw [hqg] at hwf ⊢; exact (rawToMvPoly_cons_leading hwf).2.1
    rw [htrunc_eq]
    constructor
    · intro hmB g hg
      simp only [List.mem_toFinset, List.mem_map] at hg
      obtain ⟨gr, hgr, rfl⟩ := hg
      rw [hdeg_mem gr hgr]
      exact hG2_B gr hgr m (hBeq.symm ▸ hmB)
    · intro hndiv
      rcases Nat.eq_zero_or_pos m.length with h0 | hpos
      · rw [List.eq_nil_of_length_eq_zero h0]; exact h0_mem
      · have hm_enum : m ∈ enumMonomsPosUpTo n d :=
          ((enumMonomsPosUpTo_spec n d).1 m).2 ⟨hm_wf, hpos, hm_d⟩
        rcases hcons m hm_enum with ⟨gr, hgr, hgle⟩ | ⟨hmB, _⟩
        · have hmem_g : rawToMvPoly n gr ∈ (st.1.map (rawToMvPoly n)).toFinset :=
            List.mem_toFinset.2 (List.mem_map_of_mem hgr)
          exact absurd (by rw [hdeg_mem gr hgr]; exact hgle) (hndiv _ hmem_g)
        · change m ∈ B'; rw [← hBeq]; exact hmB
  · have hiB : i < B.length := hBeq ▸ hi
    have hiB' : i < B'.length := by simpa [B', alg1BasisList, st, varExpr, n] using hi
    have hb_eq : B'[i]'hiB' = B[i]'hiB := (List.ext_getElem_iff.1 hBeq.symm).2 i hiB' hiB
    change ∃ (c₀ : ℚ) (linComb : MvPolynomial (Fin n) ℚ), c₀ ≠ 0 ∧
      (∀ α ∈ linComb.support,
        ∃ (j : ℕ) (hj : j < i),
          α = rawToMonom n (B'[j]'(hj.trans hiB')) ∧
          rawMonomLt (B'[j]'(hj.trans hiB')) (B'[i]'hiB') = true) ∧
      monomial (rawToMonom n (B'[i]'hiB')) 1 -
        (linComb + MvPolynomial.C c₀ *
          whChar (maskSupport n (monomCharMask n varExpr (B'[i]'hiB')))) ∈
        C.combinatorialIdeal
    rw [hb_eq]
    have hd_i := hdict i hiB
    simp only [alg1DictAt, alg1PrefixState, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (hdlen.symm ▸ hiB), Option.getD_some] at hd_i
    obtain ⟨hb_wf, _, hkm, hpu_wf, _, hpu_mem, hpu_t, hpu_hd⟩ := hd_i
    rcases hpu_hd with ⟨hb0, _⟩ | ⟨_, s, hs, hcons_kv, _⟩
    · refine ⟨1, 0, one_ne_zero, fun α hα ↦ by simp at hα, ?_⟩
      have hemp : maskSupport n (monomCharMask n varExpr []) = ∅ := by
        ext j; simp [monomCharMask_nil, mem_maskSupport_iff, zeroBits_eq_replicate,
          List.getD_eq_getElem?_getD]
      rw [hb0]
      change monomial (rawToMonom n []) 1 -
        (0 + MvPolynomial.C 1 * whChar (maskSupport n (monomCharMask n varExpr []))) ∈
        C.combinatorialIdeal
      rw [rawToMonom_nil, hemp, whChar_empty]; simp
    · have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
      have hist : i < st.2.length := by
        simpa [alg1PrefixState, st, varExpr, n] using hdlen.symm ▸ hiB
      set tl := (st.2[i]'hist).2.tail
      have htl_wf : RawPoly.WF n tl := by
        rw [hcons_kv] at hpu_wf
        exact ⟨fun t ht ↦ hpu_wf.1 t (List.mem_cons_of_mem _ ht), (List.pairwise_cons.1 hpu_wf.2).2⟩
      let linComb : MvPolynomial (Fin n) ℚ := MvPolynomial.C (-s⁻¹) * rawToMvPoly n tl
      refine ⟨s⁻¹, linComb, inv_ne_zero hs_ne, fun α hα ↦ ?_, ?_⟩
      · have hα' : α ∈ (rawToMvPoly n tl).support :=
          mem_support_iff.2 fun h0 ↦ (mem_support_iff.1 hα) (by simp [linComb, coeff_C_mul, h0])
        have hc := coeff_rawToMvPoly_of_wf htl_wf α
        cases hf : tl.find? (fun t ↦ decide (t.1 = monomToRaw α)) with
        | none => rw [hf] at hc; exact absurd hc (mem_support_iff.1 hα')
        | some t =>
          have htm := List.mem_of_find?_eq_some hf
          have hteq : t.1 = monomToRaw α := of_decide_eq_true (List.find?_some
            (p := fun s : RawMonom × ℚ ↦ decide (s.1 = monomToRaw α)) hf)
          have htin : t ∈ (B[i], s) :: tl := List.mem_cons_of_mem _ htm
          rw [← hcons_kv] at htin
          have htB : t.1 ∈ B' := hBeq ▸ (hpu_t t htin).1
          have hlt : rawMonomLt t.1 B[i] = true := by
            rw [hcons_kv] at hpu_wf; exact (List.pairwise_cons.1 hpu_wf.2).1 t htm
          obtain ⟨j, hj_lt, hBj_eq⟩ := List.getElem_of_mem htB
          have hj_lt_i : j < i := by
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.1 hge) with rfl | hij
            · rw [← hb_eq, hBj_eq, rawMonomLt_irrefl] at hlt; cases hlt
            · have hlt2 := (List.pairwise_iff_getElem.1 hpw_B') i j hiB' hj_lt hij
              rw [hb_eq, hBj_eq] at hlt2
              have hbad := rawMonomLt_trans hlt2 hlt; rw [rawMonomLt_irrefl] at hbad; cases hbad
          exact ⟨j, hj_lt_i, by rw [hBj_eq, hteq, rawToMonom_monomToRaw], by rwa [hBj_eq]⟩
      · have hpu_split : rawToMvPoly n ((B[i], s) :: tl) =
            MvPolynomial.C s * monomial (rawToMonom n B[i]) 1 + rawToMvPoly n tl := by
          simp [rawToMvPoly_cons, C_mul_monomial]
        rw [hcons_kv, hpu_split, hkm] at hpu_mem
        have hmul := C.combinatorialIdeal.mul_mem_left (MvPolynomial.C s⁻¹) hpu_mem
        convert hmul using 1
        dsimp only [linComb]; rw [map_neg]
        have hsc : (MvPolynomial.C s⁻¹ : MvPolynomial (Fin n) ℚ) * MvPolynomial.C s = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hs_ne, map_one]
        set wc := whChar (maskSupport n (monomCharMask n varExpr B[i]))
        calc monomial (rawToMonom n B[i]) 1 -
              (-MvPolynomial.C s⁻¹ * rawToMvPoly n tl + MvPolynomial.C s⁻¹ * wc)
            = (MvPolynomial.C s⁻¹ * MvPolynomial.C s) * monomial (rawToMonom n B[i]) 1 +
              MvPolynomial.C s⁻¹ * rawToMvPoly n tl - MvPolynomial.C s⁻¹ * wc := by
                rw [hsc, one_mul]; ring
          _ = MvPolynomial.C s⁻¹ * (MvPolynomial.C s * monomial (rawToMonom n B[i]) 1 +
                rawToMvPoly n tl - wc) := by ring

end ConversionInvariant

end Papers.arxiv_2410_22102
