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

public import Papers.arxiv_2410_22102.MinorityInv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.2.2 & Appendix A: Algebraic Correctness of Algorithm 1 and 5-Variable Worked Example

This module completes the proof that Algorithm 1 (`minorityTruncatedGB`) outputs the unique
`d`-truncated reduced monic `degLex` Gröbner basis of `C.combinatorialIdeal` (algebraic half of
Theorem 3.7, `thm:correctness_algorithm`) and verifies the 5-variable worked example of Appendix A
(`sec:example`, `tab:example`).

## Main definitions

* `Papers.arxiv_2410_22102.relXor3Even`, `Papers.arxiv_2410_22102.relXor3Odd`,
  `Papers.arxiv_2410_22102.appendixMinorityLang`,
  `Papers.arxiv_2410_22102.appendixMinorityInst`: the 5-variable Boolean 3-XOR language and
  instance of Appendix A (`sec:example`).

## Main results

* `Papers.arxiv_2410_22102.minorityTruncatedGB_isTruncatedReducedGroebnerBasis`: Algorithm 1
  computes the `d`-truncated reduced monic `degLex` Gröbner basis of `I_C` (Theorem 3.7).
* `Papers.arxiv_2410_22102.appendix_minority_example_verified`: verification of Appendix A
  (`tab:example`, `main.tex:1175–1252`).
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial PaperLib PaperLib.MonomialOrder PaperLib.Polymorphism
open scoped _root_.MonomialOrder

section MinorityCorrectnessAndAppendix

/-- **Theorem 3.7 (algebraic correctness of Algorithm 1, `thm:correctness_algorithm`,
`main.tex:797–817`).** For every Boolean constraint language `Γ` closed under the minority
polymorphism, every instance `C : Instance Γ`, and every degree bound `d : ℕ`,
`minorityTruncatedGB hΓ d C` is the unique `d`-truncated reduced monic `degLex` Gröbner basis of
`C.combinatorialIdeal`. -/
theorem minorityTruncatedGB_isTruncatedReducedGroebnerBasis
    {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed) (d : ℕ) (C : Instance Γ) :
    IsTruncatedReducedGroebnerBasis _root_.MonomialOrder.degLex d
      (minorityTruncatedGB hΓ d C : Set (MvPolynomial (Fin C.numVars) ℚ))
      C.combinatorialIdeal := by
  classical
  set n := C.numVars
  let m := _root_.MonomialOrder.degLex (σ := Fin n)
  obtain ⟨heqs_len, heqs_sol⟩ := compileMinorityEqs_spec hΓ C
  set eqs := compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C)
  rw [isTruncatedReducedGroebnerBasis_degLex_iff, minorityTruncatedGB_eq_toFinset,
    minorityRawGB_eq_fromMonoms, minorityRawGBFromMonoms_eq_match]
  rw [show (instanceToRaw Γ C).1 = n from rfl,
    show compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C) = eqs from rfl]
  cases hpiv_opt : gf2RREFPivots n eqs with
  | none =>
    have hnosol : C.solutions = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro φ hφ
      exact (gf2RREFPivots_spec n eqs heqs_len).1 hpiv_opt ⟨_, (heqs_sol φ).2 hφ⟩
    have h1mem : (1 : MvPolynomial (Fin n) ℚ) ∈ C.combinatorialIdeal :=
      C.one_mem_combinatorialIdeal_iff.2 hnosol
    have hset : (([[([], (1 : ℚ))]].map (rawToMvPoly n)).toFinset :
        Set (MvPolynomial (Fin n) ℚ)) = {1} := by
      simp [rawToMvPoly_const_one]
    rw [hset]
    refine ⟨Set.singleton_subset_iff.2 h1mem,
      fun g hg ↦ by rw [Set.mem_singleton_iff.1 hg]; simp,
      fun g hg ↦ by rw [Set.mem_singleton_iff.1 hg]; exact one_ne_zero,
      fun g hg ↦ by
        rw [Set.mem_singleton_iff.1 hg, _root_.MonomialOrder.Monic,
          _root_.MonomialOrder.leadingCoeff, m.degree_one]
        simp,
      fun g hg _ _ h hh hne ↦
        absurd ((Set.mem_singleton_iff.1 hh).trans (Set.mem_singleton_iff.1 hg).symm) hne,
      fun p _ _ _ ↦ ⟨1, rfl, by simp⟩⟩
  | some pivots =>
    obtain ⟨hpiv, _, hpiv_sol⟩ := (gf2RREFPivots_spec n eqs heqs_len).2 pivots hpiv_opt
    obtain ⟨B, _, hdlen, hnd, hkv_free, hdict_raw, _, hG2, hG2_B, hG2_pw, hcons, _⟩ :=
      runAlg1_prefix_invariant C hpiv_opt d _ (List.prefix_refl _)
    set G2 := (runAlg1OnMonoms n (pivotsToVarExpr n pivots) (enumMonomsPosUpTo n d)).1
    set dict := (runAlg1OnMonoms n (pivotsToVarExpr n pivots) (enumMonomsPosUpTo n d)).2
    have hdict : ∀ (idx : ℕ) (hi : idx < B.length),
        RawMonom.WF n B[idx] ∧ B[idx].length ≤ d ∧
        (dict[idx]'(hdlen ▸ hi)).1 = monomCharMask n (pivotsToVarExpr n pivots) B[idx] ∧
        RawPoly.WF n (dict[idx]'(hdlen ▸ hi)).2 ∧
        (dict[idx]'(hdlen ▸ hi)).2.length ≤ puTermBound B[idx].length ∧
        (rawToMvPoly n (dict[idx]'(hdlen ▸ hi)).2 -
          whChar (maskSupport n (dict[idx]'(hdlen ▸ hi)).1) ∈ C.combinatorialIdeal) ∧
        (∀ t ∈ (dict[idx]'(hdlen ▸ hi)).2, t.1 ∈ B ∧
          (t.1 = B[idx] ∨ rawMonomLt t.1 B[idx] = true) ∧
          t.2.den = 1 ∧ t.2.num.natAbs ≤ puNumBound B[idx].length) ∧
        (B[idx] = [] ∧ (dict[idx]'(hdlen ▸ hi)).2 = [([], 1)] ∨
         1 ≤ B[idx].length ∧ ∃ s : ℚ,
           (s = (2 : ℚ) ^ B[idx].length ∨ s = -((2 : ℚ) ^ B[idx].length)) ∧
           (dict[idx]'(hdlen ▸ hi)).2 = (B[idx], s) :: (dict[idx]'(hdlen ▸ hi)).2.tail ∧
           ∀ t ∈ (dict[idx]'(hdlen ▸ hi)).2.tail, t.1.length < B[idx].length) := fun idx hi ↦ by
      have hi' := hdict_raw idx hi
      have hd_get : alg1DictAt C.numVars pivots (enumMonomsPosUpTo C.numVars d) idx =
          dict[idx]'(hdlen ▸ hi) := by
        have hlen : idx < dict.length := hdlen ▸ hi
        change dict.getD idx ([], []) = dict[idx]'(hdlen ▸ hi)
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [hd_get] at hi'
      exact hi'
    have hset : (((canonRawBasis G2).map (rawToMvPoly n)).toFinset :
        Set (MvPolynomial (Fin n) ℚ)) = {f | ∃ g ∈ G2, f = rawToMvPoly n g} := by
      ext f
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, mem_canonRawBasis_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨g, hg, heq⟩ ↦ ⟨g, hg, heq.symm⟩, fun ⟨g, hg, heq⟩ ↦ ⟨g, hg, heq.symm⟩⟩
    rw [hset]
    have hg_props : ∀ g ∈ G2,
        let f := rawToMvPoly n g
        f ∈ C.combinatorialIdeal ∧ f.totalDegree ≤ d ∧ f ≠ 0 ∧ m.Monic f ∧
          m.degree f = rawToMonom n (g.headD ([], 0)).1 ∧
          (∀ c ∈ f.support, c = m.degree f ∨ ∃ b ∈ B, c = rawToMonom n b) := by
      intro g hg
      obtain ⟨hwf, q, tail, rfl, _, hqd, hideal, _, htail, _⟩ := (hG2 g hg).1
      obtain ⟨hne, hdeg, hlc, htd, hsupp⟩ := rawToMvPoly_cons_leading hwf
      refine ⟨hideal, htd.trans_le hqd, hne, hlc, hdeg, fun c hc ↦ ?_⟩
      obtain ⟨t, htm, rfl⟩ := hsupp c hc
      rcases List.mem_cons.1 htm with rfl | htl
      · exact Or.inl hdeg.symm
      · exact Or.inr ⟨t.1, (htail t htl).1, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩; exact (hg_props g hg).1
    · rintro _ ⟨g, hg, rfl⟩; exact (hg_props g hg).2.1
    · rintro _ ⟨g, hg, rfl⟩; exact (hg_props g hg).2.2.1
    · rintro _ ⟨g, hg, rfl⟩; exact (hg_props g hg).2.2.2.1
    · rintro _ ⟨g, hg, rfl⟩ c hc _ ⟨h, hh, rfl⟩ hne hle
      have hne_gh : h ≠ g := fun heq ↦ hne (congrArg (rawToMvPoly n) heq)
      have hdh := (hg_props h hh).2.2.2.2.1
      rw [hdh] at hle
      rcases (hg_props g hg).2.2.2.2.2 c hc with hcd | ⟨b, hb, rfl⟩
      · rw [hcd, (hg_props g hg).2.2.2.2.1] at hle
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hh
        have hij : i ≠ j := fun heq ↦ hne_gh (by simp [heq])
        have hpw := List.pairwise_iff_getElem.1 hG2_pw
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact (hpw i j hi hj hlt).2 hle
        · exact (hpw j i hj hi hgt).1 hle
      · exact hG2_B h hh b hb hle
    · -- Completeness: every nonzero `p ∈ I_C` of total degree `≤ d` is led-divisible by `G₂`!
      intro p hp hp0 hpd
      let Sset : Set (MvPolynomial (Fin n) ℚ) := {f | ∃ g ∈ G2, f = rawToMvPoly n g}
      obtain ⟨r, hr⟩ := m.exists_isRemainder (B := Sset)
        (fun _ _ hb0 ↦ m.isUnit_leadingCoeff.2 hb0) p
      have hrd : r.totalDegree ≤ d := totalDegree_le_of_isRemainder_degLex hr hpd
      have hrI : r ∈ C.combinatorialIdeal := by
        have hsub : p - r ∈ C.combinatorialIdeal :=
          Ideal.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact (hg_props g hg).1) hr.sub_mem_span
        have := C.combinatorialIdeal.sub_mem hp hsub
        simpa using this
      have hr_in_B : ∀ c ∈ r.support, monomToRaw c ∈ B := by
        intro c hc
        have hcd : (monomToRaw c).length ≤ d := by
          rw [length_monomToRaw, finsupp_degree_eq_sum]
          exact (le_totalDegree hc).trans hrd
        rcases Nat.eq_zero_or_pos (monomToRaw c).length with h0 | hpos
        · have hnil : monomToRaw c = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil]
          have hstep_p : ∀ (s : Alg1State) (x : RawMonom),
              s.2 <+: (alg1Step n (pivotsToVarExpr n pivots) s x).2 := by
            intro s x; rw [alg1Step_eq_ite]; dsimp only
            by_cases hdx : (s.1.any fun g ↦ (rawMonomDiv x (g.headD ([], 0)).1).isSome) = true
            · rw [ite_eq_left hdx]
            · rw [ite_eq_right hdx]
              cases s.2.find? _ with
              | none => exact List.prefix_append _ _
              | some _ => exact List.prefix_refl _
          have hpref0 : ∀ l, [(zeroBits n, [([], (1 : ℚ))])] <+:
              (runAlg1OnMonoms n (pivotsToVarExpr n pivots) l).2 := by
            intro l; induction l using List.reverseRecOn with
            | nil => rw [runAlg1OnMonoms_nil]
            | append_singleton ls x ihx =>
              rw [runAlg1OnMonoms_append_singleton]
              exact ihx.trans (hstep_p _ x)
          obtain ⟨tl, htl⟩ := hpref0 (enumMonomsPosUpTo n d)
          have hdict_cons : dict = (zeroBits n, [([], (1 : ℚ))]) :: tl := htl.symm
          have hd0lt : 0 < dict.length := by simp [hdict_cons]
          have hbi : 0 < B.length := hdlen ▸ hd0lt
          have hd0 : (dict[0]'hd0lt).2 = [([], 1)] := by simp [hdict_cons]
          have h0B : B[0]'hbi = [] := by
            rcases (hdict 0 hbi).2.2.2.2.2.2.2 with ⟨hb0, _⟩ | ⟨_, _, _, hcons0, _⟩
            · exact hb0
            · rw [hd0] at hcons0
              exact (Prod.mk.inj (List.cons.inj hcons0).1).1.symm
          rw [← h0B]
          exact List.getElem_mem hbi
        · have hc_enum : monomToRaw c ∈ enumMonomsPosUpTo n d :=
            (enumMonomsPosUpTo_spec n d).1 _ |>.2 ⟨monomToRaw_wf c, hpos, hcd⟩
          rcases hcons _ hc_enum with ⟨g, hg, hle⟩ | ⟨hB, _⟩
          · rw [rawToMonom_monomToRaw, ← (hg_props g hg).2.2.2.2.1] at hle
            exact absurd hle (hr.not_degree_le hc ⟨g, hg, rfl⟩ (hg_props g hg).2.2.1)
          · exact hB
      -- Show `r = 0`: every `b ∈ B` is a triangular combination of `{dict[j].2}`, which modulo
      -- `I_C` are distinct Walsh–Hadamard characters on the free variables `F`, hence linearly
      -- independent!
      have hr0 : r = 0 := by
        by_contra hr_ne
        -- Express `r` in the basis `{rawToMvPoly n dict[j].2 : j < B.length}` by descending
        -- induction on the largest monomial of `r` in `B`!
        let F : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val ∉ pivots.map Prod.fst
        let idxSet : Finset (Fin B.length) := Finset.univ
        have hspan_B : ∀ q : MvPolynomial (Fin n) ℚ,
            (∀ c ∈ q.support, monomToRaw c ∈ B) →
            ∃ coeff : Fin B.length → ℚ,
              q = ∑ j : Fin B.length,
                MvPolynomial.C (coeff j) * rawToMvPoly n (dict[j.1]'(by omega)).2 := by
          intro q hq
          induction hdeg : m.toWithBotSyn (m.withBotDegree q) using WellFoundedLT.induction
            generalizing q with
          | ind w ihw =>
            subst hdeg
            rcases eq_or_ne q 0 with rfl | hq0
            · exact ⟨0, by simp⟩
            have hlead_mem : monomToRaw (m.degree q) ∈ B :=
              hq _ (m.degree_mem_support hq0)
            obtain ⟨j₀, hj₀, hbj₀⟩ := List.getElem_of_mem hlead_mem
            obtain ⟨hb_wf, _, _, hpu_wf, _, _, hpu_t, hpu_hd⟩ := hdict j₀ hj₀
            have hpu_lead : ∃ s : ℚ, s ≠ 0 ∧
                (rawToMvPoly n (dict[j₀]'(by omega)).2).coeff (m.degree q) = s ∧
                m.degree (rawToMvPoly n (dict[j₀]'(by omega)).2) = m.degree q := by
              rcases hpu_hd with ⟨hb0, hkv0⟩ | ⟨_, s, hs, hcons, _⟩
              · have hdq0 : m.degree q = 0 := by
                  rw [← rawToMonom_monomToRaw (m.degree q), ← hbj₀, hb0, rawToMonom_nil]
                have hraw1 : rawToMvPoly n [([], (1 : ℚ))] = 1 := rawToMvPoly_const_one n
                refine ⟨1, one_ne_zero, by simp [hkv0, hdq0, hraw1],
                  by rw [hkv0, hraw1, hdq0]; exact m.degree_one⟩
              · have hs0 : s ≠ 0 := by
                  rcases hs with rfl | rfl
                  · exact pow_ne_zero _ (by norm_num)
                  · exact neg_ne_zero.2 (pow_ne_zero _ (by norm_num))
                have hcons_wf : RawPoly.WF n ((B[j₀], s) :: (dict[j₀]'(by omega)).2.tail) :=
                  hcons ▸ hpu_wf
                obtain ⟨_, hdeg_pu, hlc_pu, _, _⟩ := rawToMvPoly_cons_leading hcons_wf
                rw [← hcons] at hdeg_pu hlc_pu
                rw [hbj₀, rawToMonom_monomToRaw] at hdeg_pu
                rw [_root_.MonomialOrder.leadingCoeff, hdeg_pu] at hlc_pu
                exact ⟨s, hs0, hlc_pu, hdeg_pu⟩
            obtain ⟨s, hs0, hscoeff, hsdeg⟩ := hpu_lead
            let a : ℚ := q.coeff (m.degree q) * s⁻¹
            let q' : MvPolynomial (Fin n) ℚ :=
              q - MvPolynomial.C a * rawToMvPoly n (dict[j₀]'(by omega)).2
            have hq'_B : ∀ c ∈ q'.support, monomToRaw c ∈ B := by
              intro c hc
              rcases Finset.mem_union.1 (support_sub (σ := Fin n) _ _ hc) with h1 | h2
              · exact hq c h1
              · have h2' : c ∈ (rawToMvPoly n (dict[j₀]'(by omega)).2).support :=
                  mem_support_iff.2 fun h0 ↦ (mem_support_iff.1 h2) (by simp [coeff_C_mul, h0])
                have hcf := coeff_rawToMvPoly_of_wf hpu_wf c
                cases hf : (dict[j₀]'(by omega)).2.find? (fun t ↦ decide (t.1 = monomToRaw c)) with
                | none => rw [hf] at hcf; exact absurd hcf (mem_support_iff.1 h2')
                | some t =>
                  rw [← of_decide_eq_true (List.find?_some
                    (p := fun x : RawMonom × ℚ ↦ decide (x.1 = monomToRaw c)) hf)]
                  exact (hpu_t t (List.mem_of_find?_eq_some hf)).1
            have hq'_lt : m.toWithBotSyn (m.withBotDegree q') <
                m.toWithBotSyn (m.withBotDegree q) := by
              refine m.withBotDegree_sub_lt hq0 ?_ ?_
              · rcases eq_or_ne (MvPolynomial.C a *
                    rawToMvPoly n (dict[j₀]'(by omega)).2) 0 with h0 | hne'
                · simp [h0]
                · rw [(m.withBotDegree_eq_coe_degree_iff _).2 hne',
                    (m.withBotDegree_eq_coe_degree_iff _).2 hq0,
                    m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe, WithBot.coe_le_coe]
                  refine m.degree_le_iff.2 fun c hc ↦ ?_
                  have hc' : c ∈ (rawToMvPoly n (dict[j₀]'(by omega)).2).support :=
                    mem_support_iff.2 fun h0 ↦ (mem_support_iff.1 hc) (by simp [coeff_C_mul, h0])
                  rw [← hsdeg]
                  exact m.le_degree hc'
              · simp [a, coeff_C_mul, hscoeff, mul_assoc, inv_mul_cancel₀ hs0]; rfl
            obtain ⟨coeff', hcoeff'⟩ := ihw _ hq'_lt q' hq'_B rfl
            refine ⟨fun j ↦ coeff' j + if j = ⟨j₀, hj₀⟩ then a else 0, ?_⟩
            have hsplit_sum :
                (∑ j : Fin B.length,
                  MvPolynomial.C (coeff' j + if j = ⟨j₀, hj₀⟩ then a else 0) *
                    rawToMvPoly n (dict[j.1]'(by omega)).2) =
                (∑ j : Fin B.length,
                  MvPolynomial.C (coeff' j) * rawToMvPoly n (dict[j.1]'(by omega)).2) +
                  MvPolynomial.C a * rawToMvPoly n (dict[j₀]'(by omega)).2 := by
              simp [map_add, add_mul, Finset.sum_add_distrib, apply_ite MvPolynomial.C]
            rw [hsplit_sum, ← hcoeff']
            dsimp [q']; ring
        obtain ⟨coeff, hr_eq⟩ := hspan_B r hr_in_B
        let Uof : Fin B.length → Finset (Fin n) :=
          fun j ↦ maskSupport n (dict[j.1]'(by omega)).1
        have hU_inj : Function.Injective Uof := by
          intro j₁ j₂ heq
          by_contra hne
          have hne_val : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
          have hj1d : j₁.1 < dict.length := by omega
          have hj2d : j₂.1 < dict.length := by omega
          have hml₁ := (hkv_free _ (List.getElem_mem hj1d)).1
          have hml₂ := (hkv_free _ (List.getElem_mem hj2d)).1
          have hmask_eq : (dict[j₁.1]'(by omega)).1 = (dict[j₂.1]'(by omega)).1 :=
            List.ext_getElem (hml₁.trans hml₂.symm) fun k hk₁ hk₂ ↦ by
              have hkn : k < n := by omega
              have hmem := Finset.ext_iff.1 heq ⟨k, hkn⟩
              simp only [Uof, mem_maskSupport_iff,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁,
                List.getElem?_eq_getElem hk₂, Option.getD_some] at hmem
              cases hb1 : (dict[j₁.1]'hj1d).1[k] <;>
                cases hb2 : (dict[j₂.1]'hj2d).1[k]
              · rfl
              · simp [hb1, hb2] at hmem
              · simp [hb1, hb2] at hmem
              · rfl
          have hpw := List.pairwise_iff_getElem.1 hnd
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · exact hpw j₁.1 j₂.1 (by simp; omega) (by simp; omega) hlt (by simpa using hmask_eq)
          · exact hpw j₂.1 j₁.1 (by simp; omega) (by simp; omega) hgt
              (by simpa using hmask_eq.symm)
        have hU_sub : ∀ j : Fin B.length, Uof j ⊆ F := by
          intro j i hi
          have htrue : (dict[j.1]'(by omega)).1.getD i.val false = true :=
            mem_maskSupport_iff.1 hi
          refine Finset.mem_filter.2 ⟨Finset.mem_univ i, fun hmem ↦ ?_⟩
          obtain ⟨pr, hpr, hpri⟩ := List.mem_map.1 hmem
          have hjd : j.1 < dict.length := by omega
          have hfalse := (hkv_free _ (List.getElem_mem hjd)).2 pr hpr
          rw [hpri, htrue] at hfalse; cases hfalse
        let 𝒰 : Finset (Finset (Fin n)) := Finset.univ.image Uof
        let cU : Finset (Fin n) → ℚ := fun U ↦
          if h : ∃ j : Fin B.length, Uof j = U then coeff h.choose else 0
        have hcU_app : ∀ j : Fin B.length, cU (Uof j) = coeff j := fun j ↦ by
          have hex : ∃ j', Uof j' = Uof j := ⟨j, rfl⟩
          simp only [cU, dite_eq_left hex]
          rw [hU_inj hex.choose_spec]
        have hzero : ∀ y : Fin n → Bool,
            ∑ U ∈ 𝒰, cU U * eval (fun i ↦ boolToRat (y i)) (whChar U) = 0 := by
          intro y
          obtain ⟨hsat_x, hfree_x⟩ := hpiv.extendFree y
          set x := fun i ↦
            match pivots.find? (fun pr ↦ decide (pr.1 = i)) with
            | none => if h : i < n then y ⟨i, h⟩ else false
            | some pr =>
                xor pr.2.2 (evalBits pr.2.1 (fun j ↦ if h : j < n then y ⟨j, h⟩ else false))
          let φ : Fin n → booleanDomain := fun i ↦ booleanDomainEquivBool.symm (x i.val)
          have hφ_sol : φ ∈ C.solutions := by
            refine (heqs_sol φ).1 ((hpiv_sol _).1 ?_)
            have hx_eq : (fun i ↦ if h : i < n then booleanDomainEquivBool (φ ⟨i, h⟩) else false) =
                x := by
              funext i
              by_cases hi : i < n
              · simp [φ, hi]
              · have hnone : pivots.find? (fun pr ↦ decide (pr.1 = i)) = none :=
                  List.find?_eq_none.2 fun pr hpr ↦ by
                    simp [ne_of_lt (lt_of_lt_of_le (hpiv.pivot_lt pr hpr) (not_lt.1 hi))]
                simp [x, hnone, hi]
            rwa [hx_eq]
          have hφ_val : (fun i : Fin n ↦ (φ i : ℚ)) = (fun i ↦ boolToRat (x i.val)) := by
            funext i; dsimp only [φ]
            cases x i.val
            · rw [booleanDomainEquivBool_symm_false, boolToRat_false]
            · rw [booleanDomainEquivBool_symm_true, boolToRat_true]
          have hwh_agree : ∀ j : Fin B.length,
              eval (fun i ↦ boolToRat (y i)) (whChar (Uof j)) =
                eval (fun i ↦ (φ i : ℚ)) (rawToMvPoly n (dict[j.1]'(by omega)).2) := by
            intro j
            have h0 := (Instance.mem_combinatorialIdeal_iff.1 (hdict j.1 j.2).2.2.2.2.2.1) φ hφ_sol
            rw [map_sub, sub_eq_zero] at h0
            rw [h0, hφ_val, whChar_eq_prod, map_prod, map_prod]
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hiF := (Finset.mem_filter.1 (hU_sub j hi)).2
            have hxi : x i.val = y i := hfree_x i hiF
            simp [hxi]
          rw [Finset.sum_image fun a _ b _ h ↦ hU_inj h]
          simp_rw [hcU_app, hwh_agree]
          have hrev := (Instance.mem_combinatorialIdeal_iff.1 hrI) φ hφ_sol
          simpa [hr_eq, map_sum, map_mul] using hrev
        have hall0 := whChar_linearIndependent_on_free F 𝒰
          (fun U hU ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hU; exact hU_sub j)
          cU hzero
        have hcoeff0 : ∀ j : Fin B.length, coeff j = 0 := fun j ↦ by
          rw [← hcU_app j]
          exact hall0 (Uof j) (Finset.mem_image_of_mem Uof (Finset.mem_univ j))
        apply hr_ne
        simp [hr_eq, hcoeff0]
      -- Since `r = 0`, `m.IsRemainder p Sset 0`, so some `g ∈ Sset` divides `m.degree p`!
      rw [hr0] at hr
      obtain ⟨f, ⟨g, hg, rfl⟩, _, hle⟩ := m.exists_degree_le_degree_of_isRemainder_zero hr hp0
      exact ⟨rawToMvPoly n g, ⟨g, hg, rfl⟩, hle⟩

/-! ### Appendix A (`sec:example`, `tab:example`,
  `main.tex:1175–1252`): 5-Variable Worked Example -/

/-- The 3-ary even-parity relation `x ⊕ y ⊕ z = 0` over `booleanDomain = {0, 1}`. -/
@[expose]
def relXor3Even : Relation booleanDomain where
  arity := 3
  tuples := Finset.univ.filter fun t ↦
    xor (booleanDomainEquivBool (t 0))
      (xor (booleanDomainEquivBool (t 1)) (booleanDomainEquivBool (t 2))) = false

/-- The 3-ary odd-parity relation `x ⊕ y ⊕ z ⊕ 1 = 0` over `booleanDomain = {0, 1}`. -/
@[expose]
def relXor3Odd : Relation booleanDomain where
  arity := 3
  tuples := Finset.univ.filter fun t ↦
    xor (booleanDomainEquivBool (t 0))
      (xor (booleanDomainEquivBool (t 1)) (booleanDomainEquivBool (t 2))) = true

/-- The Boolean constraint language `Γ_xor = {relXor3Even, relXor3Odd}` modeling Appendix A
(`sec:example`). -/
@[expose]
def appendixMinorityLang : Language booleanDomain := {relXor3Even, relXor3Odd}

/-- `relXor3Even` belongs to `appendixMinorityLang`. -/
theorem relXor3Even_mem_appendixMinorityLang : relXor3Even ∈ appendixMinorityLang := by
  simp [appendixMinorityLang]

/-- `relXor3Odd` belongs to `appendixMinorityLang`. -/
theorem relXor3Odd_mem_appendixMinorityLang : relXor3Odd ∈ appendixMinorityLang := by
  simp [appendixMinorityLang]

/-- `appendixMinorityLang` is closed under the Boolean minority polymorphism. -/
theorem appendixMinorityLang_isMinorityClosed : appendixMinorityLang.IsMinorityClosed := by
  rw [Language.isMinorityClosed_boolean_iff]
  intro R hR
  simp only [appendixMinorityLang, Finset.mem_insert, Finset.mem_singleton] at hR
  rcases hR with rfl | rfl <;>
  · intro a ha
    have h0 := (Finset.mem_filter.1 (ha (0 : Fin 3))).2
    have h1 := (Finset.mem_filter.1 (ha (1 : Fin 3))).2
    have h2 := (Finset.mem_filter.1 (ha (2 : Fin 3))).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [booleanDomainEquivBool_booleanMinorityOp]
    generalize booleanDomainEquivBool (a (0 : Fin 3) (0 : Fin 3)) = u00 at h0 ⊢
    generalize booleanDomainEquivBool (a (0 : Fin 3) (1 : Fin 3)) = u01 at h0 ⊢
    generalize booleanDomainEquivBool (a (0 : Fin 3) (2 : Fin 3)) = u02 at h0 ⊢
    generalize booleanDomainEquivBool (a (1 : Fin 3) (0 : Fin 3)) = u10 at h1 ⊢
    generalize booleanDomainEquivBool (a (1 : Fin 3) (1 : Fin 3)) = u11 at h1 ⊢
    generalize booleanDomainEquivBool (a (1 : Fin 3) (2 : Fin 3)) = u12 at h1 ⊢
    generalize booleanDomainEquivBool (a (2 : Fin 3) (0 : Fin 3)) = u20 at h2 ⊢
    generalize booleanDomainEquivBool (a (2 : Fin 3) (1 : Fin 3)) = u21 at h2 ⊢
    generalize booleanDomainEquivBool (a (2 : Fin 3) (2 : Fin 3)) = u22 at h2 ⊢
    revert h0 h1 h2
    cases u00 <;> cases u01 <;> cases u02 <;>
      cases u10 <;> cases u11 <;> cases u12 <;>
      cases u20 <;> cases u21 <;> cases u22 <;> decide

/-- The 5-variable instance `x₁ ⊕ x₃ ⊕ x₄ = 0`, `x₂ ⊕ x₃ ⊕ x₅ ⊕ 1 = 0` of Appendix A
(`sec:example`, `main.tex:1176`, 0-indexed as `x₀, x₁, x₂, x₃, x₄`). -/
@[expose]
def appendixMinorityInst : Instance appendixMinorityLang where
  numVars := 5
  constraints :=
    { ⟨relXor3Even, by simp [appendixMinorityLang], ![0, 2, 3]⟩,
      ⟨relXor3Odd, by simp [appendixMinorityLang], ![1, 2, 4]⟩ }

/-- Appendix A (`sec:example`, `tab:example`, `main.tex:1175–1252`): `appendixMinorityInst` has
nonempty solution set, Algorithm 1 computes its unique 2-truncated reduced monic `degLex` Gröbner
basis, and the characteristic Table 1 polynomials (rows 9, 10, 16, 19) all belong to
`appendixMinorityInst.combinatorialIdeal` while `X 0 ∉ appendixMinorityInst.combinatorialIdeal`. -/
theorem appendix_minority_example_verified :
    appendixMinorityInst.solutions.Nonempty ∧
      IsTruncatedReducedGroebnerBasis _root_.MonomialOrder.degLex 2
        (minorityTruncatedGB appendixMinorityLang_isMinorityClosed 2 appendixMinorityInst :
          Set (MvPolynomial (Fin appendixMinorityInst.numVars) ℚ))
        appendixMinorityInst.combinatorialIdeal ∧
      ((X 2 : MvPolynomial (Fin 5) ℚ) * X 4 -
          MvPolynomial.C (1 / 2 : ℚ) * (X 1 + X 2 + X 4 - 1) ∈
        appendixMinorityInst.combinatorialIdeal) ∧
      ((X 2 : MvPolynomial (Fin 5) ℚ) * X 3 -
          MvPolynomial.C (1 / 2 : ℚ) * (-X 0 + X 2 + X 3) ∈
        appendixMinorityInst.combinatorialIdeal) ∧
      ((X 0 : MvPolynomial (Fin 5) ℚ) * X 4 + X 1 * X 3 -
          MvPolynomial.C (1 / 2 : ℚ) * (X 0 + X 1 + X 3 + X 4 - 1) ∈
        appendixMinorityInst.combinatorialIdeal) ∧
      ((X 0 : MvPolynomial (Fin 5) ℚ) * X 1 + X 3 * X 4 -
          MvPolynomial.C (1 / 2 : ℚ) * (X 0 + X 1 + X 3 + X 4 - 1) ∈
        appendixMinorityInst.combinatorialIdeal) ∧
      (X 0 : MvPolynomial (Fin 5) ℚ) ∉ appendixMinorityInst.combinatorialIdeal := by
  have hsol_iff : ∀ φ : Fin 5 → booleanDomain, φ ∈ appendixMinorityInst.solutions ↔
      xor (booleanDomainEquivBool (φ 0))
        (xor (booleanDomainEquivBool (φ 2)) (booleanDomainEquivBool (φ 3))) = false ∧
      xor (booleanDomainEquivBool (φ 1))
        (xor (booleanDomainEquivBool (φ 2)) (booleanDomainEquivBool (φ 4))) = true := by
    intro φ
    let cEven : Constraint appendixMinorityLang 5 :=
      ⟨relXor3Even, by simp [appendixMinorityLang], ![0, 2, 3]⟩
    let cOdd : Constraint appendixMinorityLang 5 :=
      ⟨relXor3Odd, by simp [appendixMinorityLang], ![1, 2, 4]⟩
    refine (Instance.mem_solutions_iff (C := appendixMinorityInst)).trans ?_
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ c hc ↦ ?_⟩
    · exact (Finset.mem_filter.1 (h cEven (Finset.mem_insert_self cEven {cOdd}))).2
    · exact (Finset.mem_filter.1
        (h cOdd (Finset.mem_insert_of_mem (Finset.mem_singleton_self cOdd)))).2
    · rcases Finset.mem_insert.1 hc with rfl | hc'
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
      · rw [Finset.mem_singleton.1 hc']
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
  have hcheck_mem : ∀ p : MvPolynomial (Fin 5) ℚ,
      (∀ b0 b1 b2 b3 b4 : Bool,
        xor b0 (xor b2 b3) = false → xor b1 (xor b2 b4) = true →
        eval ![boolToRat b0, boolToRat b1, boolToRat b2, boolToRat b3, boolToRat b4] p = 0) →
      p ∈ appendixMinorityInst.combinatorialIdeal := by
    intro p hp
    refine (Instance.mem_combinatorialIdeal_iff (C := appendixMinorityInst)).2
      fun (φ : Fin 5 → booleanDomain) hφ ↦ ?_
    obtain ⟨he1, he2⟩ := (hsol_iff φ).1 hφ
    have hvec : (fun i : Fin 5 ↦ (φ i : ℚ)) =
        ![boolToRat (booleanDomainEquivBool (φ 0)),
          boolToRat (booleanDomainEquivBool (φ 1)),
          boolToRat (booleanDomainEquivBool (φ 2)),
          boolToRat (booleanDomainEquivBool (φ 3)),
          boolToRat (booleanDomainEquivBool (φ 4))] := by
      ext i
      have hb : ∀ j : Fin 5, (φ j : ℚ) = boolToRat (booleanDomainEquivBool (φ j)) := fun j ↦ by
        rcases mem_booleanDomain_iff.1 (φ j).2 with h0 | h1
        · have : φ j = ⟨0, by simp⟩ := Subtype.ext h0
          simp [this, booleanDomainEquivBool_zero, boolToRat_false]
        · have : φ j = ⟨1, by simp⟩ := Subtype.ext h1
          simp [this, booleanDomainEquivBool_one, boolToRat_true]
      fin_cases i <;> simpa using hb _
    change eval (fun i : Fin 5 ↦ (φ i : ℚ)) p = 0
    rw [hvec]
    exact hp _ _ _ _ _ he1 he2
  have hev5 : ∀ (v : Fin 5 → ℚ) (i : Fin 5), eval v (X i) = v i := fun _ i ↦ eval_X i
  let φ₁ : Fin 5 → booleanDomain :=
    ![⟨1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩]
  have hφ₁ : φ₁ ∈ appendixMinorityInst.solutions := by
    rw [hsol_iff]
    decide
  refine ⟨⟨φ₁, hφ₁⟩,
    minorityTruncatedGB_isTruncatedReducedGroebnerBasis appendixMinorityLang_isMinorityClosed 2 _,
    hcheck_mem _ ?_, hcheck_mem _ ?_, hcheck_mem _ ?_, hcheck_mem _ ?_, ?_⟩
  · intro b0 b1 b2 b3 b4 _ h2
    have hok : ∀ v : Fin 5 → ℚ, v 1 = boolToRat b1 → v 2 = boolToRat b2 → v 4 = boolToRat b4 →
        eval v (X 2 * X 4 - MvPolynomial.C (1 / 2 : ℚ) * (X 1 + X 2 + X 4 - 1)) = 0 := by
      intro v h1' h2' h4'
      simp only [map_sub, map_add, map_mul, map_one, eval_C, hev5, h1', h2', h4']
      cases b1 <;> cases b2 <;> cases b4 <;>
        (revert h2; norm_num [boolToRat_false, boolToRat_true])
    exact hok _ rfl rfl rfl
  · intro b0 b1 b2 b3 b4 h1 _
    have hok : ∀ v : Fin 5 → ℚ, v 0 = boolToRat b0 → v 2 = boolToRat b2 → v 3 = boolToRat b3 →
        eval v (X 2 * X 3 - MvPolynomial.C (1 / 2 : ℚ) * (-X 0 + X 2 + X 3)) = 0 := by
      intro v h0' h2' h3'
      simp only [map_sub, map_add, map_mul, map_neg, eval_C, hev5, h0', h2', h3']
      cases b0 <;> cases b2 <;> cases b3 <;>
        (revert h1; norm_num [boolToRat_false, boolToRat_true])
    exact hok _ rfl rfl rfl
  · intro b0 b1 b2 b3 b4 h1 h2
    have hok : ∀ v : Fin 5 → ℚ, v 0 = boolToRat b0 → v 1 = boolToRat b1 →
        v 3 = boolToRat b3 → v 4 = boolToRat b4 →
        eval v (X 0 * X 4 + X 1 * X 3 -
          MvPolynomial.C (1 / 2 : ℚ) * (X 0 + X 1 + X 3 + X 4 - 1)) = 0 := by
      intro v h0' h1' h3' h4'
      simp only [map_sub, map_add, map_mul, map_one, eval_C, hev5, h0', h1', h3', h4']
      cases b2 <;> cases b3 <;> cases b4 <;> cases b0 <;> cases b1 <;>
        (revert h1 h2; norm_num [boolToRat_false, boolToRat_true])
    exact hok _ rfl rfl rfl rfl
  · intro b0 b1 b2 b3 b4 h1 h2
    have hok : ∀ v : Fin 5 → ℚ, v 0 = boolToRat b0 → v 1 = boolToRat b1 →
        v 3 = boolToRat b3 → v 4 = boolToRat b4 →
        eval v (X 0 * X 1 + X 3 * X 4 -
          MvPolynomial.C (1 / 2 : ℚ) * (X 0 + X 1 + X 3 + X 4 - 1)) = 0 := by
      intro v h0' h1' h3' h4'
      simp only [map_sub, map_add, map_mul, map_one, eval_C, hev5, h0', h1', h3', h4']
      cases b2 <;> cases b3 <;> cases b4 <;> cases b0 <;> cases b1 <;>
        (revert h1 h2; norm_num [boolToRat_false, boolToRat_true])
    exact hok _ rfl rfl rfl rfl
  · intro hmem
    have h0 : eval (fun i : Fin 5 ↦ (φ₁ i : ℚ)) (X (0 : Fin 5)) = 0 :=
      ((Instance.mem_combinatorialIdeal_iff (C := appendixMinorityInst)).1 hmem) φ₁ hφ₁
    rw [eval_X] at h0
    norm_num [φ₁] at h0


end MinorityCorrectnessAndAppendix

end Papers.arxiv_2410_22102
