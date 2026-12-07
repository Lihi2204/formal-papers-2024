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

public import Papers.arxiv_2410_22102.MinorityStepPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean Minority: `n^{O(d)}` Turing Machine Complexity (Theorems 1.1 and 3.7)

This module proves the headline `n^{O(d)}` Gröbner-basis complexity theorems for Boolean
constraint languages closed under the minority polymorphism in Arpitha P. Bharathi and Monaldo
Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual Discriminator*
(`arXiv:2410.22102`), on explicit deterministic multi-tape Turing machines over binary encodings
under standard Lean axioms:

* `Papers.arxiv_2410_22102.thm_MainTheorem` (Theorem 1.1, `thm:MainTheorem`, `main.tex:93–96`):
  for every Boolean minority-closed language `Γ`, there exists a constant `k₀ : ℕ` (independent of
  `d` and `C`) such that for every `d : ℕ`, a deterministic multi-tape Turing machine computes the
  unique `d`-truncated reduced monic `degLex` Gröbner basis of `I_C` in time and space
  `C_d * (C.numVars + 1) ^ (k₀ * (d + 1)) = n^{O(d)}` (and in `ComputableInPolyTime` for every
  fixed `d`).
* `Papers.arxiv_2410_22102.thm_correctness_algorithm` (Theorem 3.7, `thm:correctness_algorithm`,
  `main.tex:797–800`): termination, exact `d`-truncated reduced `degLex` Gröbner basis output, and
  polynomial-time computability of the conversion algorithm (Algorithm 1).

## References

* Arpitha P. Bharathi, Monaldo Mastrolilli, *Ideal Membership Problem for Boolean Minority and Dual
  Discriminator*, `arXiv:2410.22102`, Sections 1 and 3.2.2.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.MonomialOrder
open scoped _root_.MonomialOrder

section MinorityGBMainTheorems

private def attachSubseqStep (s : (ℕ × List BVRow) × List (Bool × List Bool)) (idx : ℕ) :
    (ℕ × List BVRow) × List (Bool × List Bool) :=
  let e := s.1.2.getD idx (zeroBits s.1.1, false)
  (s.1, s.2.flatMap fun r ↦ [(r.1, r.2), (xor (!r.1) e.2, xorBits r.2 e.1)])

private def attachSubseqBound (p : (ℕ × List BVRow) × RawMonom) : ℕ :=
  16 * (2 ^ p.2.length + 1) *
    ((encPair (encPair encUnary (encList encBVRow)) encRawMonom p).length + 1)

/-- Single `d`-independent `ComputableInO` certificate attaching `subseqTerms n ve q` to `q`. -/
private theorem inO_attachSubseq :
    let encPar := encPair encUnary (encList encBVRow)
    let encQT := encPair encRawMonom (encList (encPair encBool encBits))
    ∃ dS : ℕ,
      ComputableInO
        (fun p : (ℕ × List BVRow) × RawMonom ↦ (p.2, subseqTerms p.1.1 p.1.2 p.2))
        (encPair encPar encRawMonom) encQT
        (fun p ↦ attachSubseqBound p ^ dS)
        (fun p ↦ attachSubseqBound p ^ dS) := by
  intro encPar encQT
  let encTerm := encPair encBool encBits
  let encTerms := encList encTerm
  let encS := encPair encPar encTerms
  let encIn := encPair encPar encRawMonom
  have hfold_eq : ∀ n ve (ls : RawMonom),
      ls.foldl attachSubseqStep ((n, ve), [(false, zeroBits n)]) =
        ((n, ve), subseqTerms n ve ls) := by
    intro n ve ls; induction ls using List.reverseRecOn with
    | nil => rfl
    | append_singleton rs idx ihr =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ihr]
      simp only [attachSubseqStep, subseqTerms_append_singleton]
  have hiS_poly : ComputableInPolyTime
      (fun p : (ℕ × List BVRow) × RawMonom ↦ (p.1, [(false, zeroBits p.1.1)])) encIn encS :=
    (ComputableInPolyTime.fst encPar encRawMonom).prod
      ((ComputableInPolyTime.cons encTerm).comp
        (((ComputableInPolyTime.const false).prod
          (polytime_zeroBits.comp (ComputableInPolyTime.fst encPar encRawMonom).fst')).prod
          (ComputableInPolyTime.const [])))
  obtain ⟨diS, hiS_O⟩ := polyTime_to_inO hiS_poly
  have hsub_poly : ComputableInPolyTime
      (fun q : ((ℕ × List BVRow) × List (Bool × List Bool)) × ℕ ↦ attachSubseqStep q.1 q.2)
      (encPair encS encUnary) encS := polytime_subseqStep
  obtain ⟨dSub, hSub_O⟩ := polyTime_to_inO hsub_poly
  have hB_pos : ∀ p, 1 ≤ attachSubseqBound p := fun p ↦
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.succ_pos _)
  have hL_le_B : ∀ p, (encIn p).length + 1 ≤ attachSubseqBound p := fun p ↦
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (Nat.succ_pos _))
  have hstate : ∀ p, ∀ i ≤ p.2.length,
      (encS ((p.2.take i).foldl attachSubseqStep (p.1, [(false, zeroBits p.1.1)]))).length ≤
        attachSubseqBound p := by
    rintro ⟨⟨n, ve⟩, q⟩ i _
    rw [hfold_eq]
    obtain ⟨hlen, hw⟩ := subseqTerms_len_and_width n ve (q.take i)
    have h2le : 2 ^ (q.take i).length ≤ 2 ^ q.length :=
      Nat.pow_le_pow_right (by omega) (List.length_take_le' i q)
    have hpar_le : (encPar (n, ve)).length ≤ (encIn ((n, ve), q)).length :=
      length_le_encPair_left encPar encRawMonom ((n, ve), q)
    have hn_le : n ≤ (encIn ((n, ve), q)).length := by
      have h0 := length_le_encPair_left encUnary (encList encBVRow) (n, ve)
      simp only [encUnary_apply, List.length_replicate] at h0
      exact h0.trans hpar_le
    have htl := length_encList_le encTerm (subseqTerms n ve (q.take i)) (b := n + 3) fun r hr ↦ by
      have := hw r hr
      rw [length_encPair]
      simp only [encBool_apply, List.length_singleton, encBits_apply]
      omega
    rw [hlen] at htl
    rw [length_encPair]
    change _ ≤ 16 * (2 ^ q.length + 1) * ((encIn ((n, ve), q)).length + 1)
    have hmul1 : 2 ^ (q.take i).length * (2 * (n + 3) + 1) ≤
        2 ^ q.length * (7 * ((encIn ((n, ve), q)).length + 1)) :=
      Nat.mul_le_mul h2le (by omega)
    calc 2 * (encPar (n, ve)).length + 1 + (encTerms (subseqTerms n ve (q.take i))).length
        ≤ 2 * ((encIn ((n, ve), q)).length + 1) +
            2 ^ q.length * (7 * ((encIn ((n, ve), q)).length + 1)) := by linarith
      _ = (2 + 7 * 2 ^ q.length) * ((encIn ((n, ve), q)).length + 1) := by ring
      _ ≤ (16 * (2 ^ q.length + 1)) * ((encIn ((n, ve), q)).length + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  have harg : ∀ p i (hi : i < p.2.length),
      ((encPair encS encUnary ((p.2.take i).foldl attachSubseqStep
        (p.1, [(false, zeroBits p.1.1)]), p.2[i])).length + 1) ^ dSub ≤
        (4 * attachSubseqBound p) ^ dSub := by
    intro p i hi
    refine Nat.pow_le_pow_left ?_ dSub
    have hs := hstate p i hi.le
    have ha : (encUnary p.2[i]).length ≤ (encIn p).length :=
      (SizedListEncoding.length_elem_le p.2 _ (List.getElem_mem hi)).trans
        (length_le_encPair_right encPar encRawMonom p)
    have hle := hL_le_B p
    have hbp := hB_pos p
    rw [length_encPair]; linarith
  have hfold := ComputableInO.foldl (encA := encUnary) (encL := encRawMonom) (encB := encS)
    (ComputableInO.snd encPar encRawMonom) hiS_O hSub_O
    (R := fun p ↦ (4 * attachSubseqBound p) ^ dSub)
    (Q := fun p ↦ (4 * attachSubseqBound p) ^ dSub)
    (B := attachSubseqBound) harg harg hstate
  have hterms : ComputableInO
      (fun p : (ℕ × List BVRow) × RawMonom ↦ subseqTerms p.1.1 p.1.2 p.2) encIn encTerms _ _ :=
    hfold.snd'.of_enc_eq fun ⟨⟨n, ve⟩, q⟩ ↦ congrArg encTerms (by rw [hfold_eq])
  have hpair := (ComputableInO.snd encPar encRawMonom).prod hterms
  let dS : ℕ := max diS (dSub + 2) + 1
  refine ⟨dS, hpair.mono (4 ^ dSub + 8) (fun p ↦ ?_) (fun p ↦ ?_)⟩
  · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hL_le := hL_le_B p
    have hq_le : (encRawMonom p.2).length ≤ (encIn p).length :=
      length_le_encPair_right encPar encRawMonom p
    have hql : p.2.length + 1 ≤ attachSubseqBound p :=
      (Nat.add_le_add_right
        ((SizedListEncoding.length_le (encA := encUnary) (encL := encRawMonom) p.2).trans hq_le)
        1).trans hL_le
    have hdi : ((encIn p).length + 1) ^ diS ≤ attachSubseqBound p ^ dS :=
      (Nat.pow_le_pow_left hL_le diS).trans
        (Nat.pow_le_pow_right (hB_pos p) (by dsimp [dS]; omega))
    have hd1 : attachSubseqBound p ≤ attachSubseqBound p ^ dS :=
      by simpa using Nat.pow_le_pow_right (hB_pos p) (by dsimp [dS]; omega : 1 ≤ dS)
    have hd0 := Nat.mul_le_mul_left (4 ^ dSub)
      (Nat.pow_le_pow_right (hB_pos p) (show dSub ≤ dSub + 1 from Nat.le_succ dSub))
    have hb1 : attachSubseqBound p ≤ attachSubseqBound p ^ (dSub + 1) :=
      by simpa using Nat.pow_le_pow_right (hB_pos p) (by omega : 1 ≤ dSub + 1)
    have hinner : (4 * attachSubseqBound p) ^ dSub + attachSubseqBound p +
        (encRawMonom p.2).length ≤ (4 ^ dSub + 2) * attachSubseqBound p ^ (dSub + 1) := by
      rw [Nat.mul_pow, Nat.add_mul]; linarith
    have hd_2 : attachSubseqBound p ^ (dSub + 2) ≤ attachSubseqBound p ^ dS :=
      Nat.pow_le_pow_right (hB_pos p) (by dsimp [dS]; omega)
    have hround : (p.2.length + 1) * ((4 * attachSubseqBound p) ^ dSub + attachSubseqBound p +
        (encRawMonom p.2).length) ≤ (4 ^ dSub + 2) * attachSubseqBound p ^ dS :=
      calc _ ≤ attachSubseqBound p * ((4 ^ dSub + 2) * attachSubseqBound p ^ (dSub + 1)) :=
            Nat.mul_le_mul hql hinner
        _ = (4 ^ dSub + 2) * attachSubseqBound p ^ (dSub + 2) := by rw [pow_succ]; ring
        _ ≤ (4 ^ dSub + 2) * attachSubseqBound p ^ dS := Nat.mul_le_mul_left _ hd_2
    rw [Nat.add_mul]; linarith
  · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    have hL_le := hL_le_B p
    have hq_le : (encRawMonom p.2).length ≤ (encIn p).length :=
      length_le_encPair_right encPar encRawMonom p
    have hdi : ((encIn p).length + 1) ^ diS ≤ attachSubseqBound p ^ dS :=
      (Nat.pow_le_pow_left hL_le diS).trans
        (Nat.pow_le_pow_right (hB_pos p) (by dsimp [dS]; omega))
    have hd1 : attachSubseqBound p ≤ attachSubseqBound p ^ dS :=
      by simpa using Nat.pow_le_pow_right (hB_pos p) (by dsimp [dS]; omega : 1 ≤ dS)
    have hds := Nat.mul_le_mul_left (4 ^ dSub)
      (Nat.pow_le_pow_right (hB_pos p) (by dsimp [dS]; omega : dSub ≤ dS))
    rw [Nat.mul_pow 4 (attachSubseqBound p) dSub, Nat.add_mul]; linarith

private theorem polytime_initAlg1State (Γ : Language booleanDomain) :
    ComputableInPolyTime
      (fun C : Instance Γ ↦
        (C.numVars, (([] : List RawPoly), [(zeroBits C.numVars, ([([], 1)] : RawPoly))])))
      (encInstance Γ) (encPair encUnary encAlg1State) := by
  have hn := (polytime_instanceToRaw Γ).fst'
  let encKV := encPair encBits encRawPoly
  have hkv := (polytime_zeroBits.comp hn).prod
    (ComputableInPolyTime.const (encOut := encRawPoly) ([([], 1)] : RawPoly))
  exact hn.prod ((ComputableInPolyTime.const (encOut := encList encRawPoly) []).prod
    ((ComputableInPolyTime.cons encKV).comp
      (hkv.prod (ComputableInPolyTime.const (encOut := encList encKV) []))))

private theorem polytime_prepRREF {Γ : Language booleanDomain}
    (templates : List (List (List ℕ × Bool))) :
    ComputableInPolyTime
      (fun C : Instance Γ ↦
        let ri := instanceToRaw Γ C
        match gf2RREFPivots ri.1 (compileMinorityEqs templates ri) with
        | none => (ri.1, none)
        | some ps => (ri.1, some (pivotsToVarExpr ri.1 ps)))
      (encInstance Γ) (encPair encUnary (encOption (encList encBVRow))) := by
  have hri := polytime_instanceToRaw Γ
  have hn := hri.fst'
  have hpopt := polytime_gf2RREFPivots.comp
    (hn.prod ((polytime_compileMinorityEqs templates).comp hri))
  have hve := polytime_pivotsToVarExpr.comp
    (hn.prod (hpopt.optionGetDWithInput
      (ComputableInPolyTime.const (encOut := encPivotList) [])))
  refine (hn.prod (hpopt.optionIsSome.ite
    ((ComputableInPolyTime.optionSome (encList encBVRow)).comp hve)
    (ComputableInPolyTime.const (encOut := encOption (encList encBVRow)) none))).of_enc_eq
    fun C ↦ congrArg (encPair encUnary (encOption (encList encBVRow))) ?_
  have haux : ∀ o : Option (List (ℕ × BVRow)),
      (match o with
        | none => ((instanceToRaw Γ C).1, none)
        | some ps => ((instanceToRaw Γ C).1, some (pivotsToVarExpr (instanceToRaw Γ C).1 ps))) =
      ((instanceToRaw Γ C).1,
        if o.isSome then some (pivotsToVarExpr (instanceToRaw Γ C).1 (o.getD [])) else none) :=
    fun o ↦ by cases o <;> rfl
  exact haux _

private theorem polytime_monStep :
    let encML := encPair encUnary (encPair (encList encRawMonom) (encList encRawMonom))
    ComputableInPolyTime
      (fun p : (ℕ × (List RawMonom × List RawMonom)) × Bool ↦
        let nxt := nextMonomLevel p.1.1 p.1.2.1
        (p.1.1, (nxt, p.1.2.2 ++ nxt)))
      (encPair encML encBool) encML := by
  intro encML
  have hs := ComputableInPolyTime.fst encML encBool
  have hnxt := polytime_nextMonomLevel.comp (hs.fst'.prod hs.snd'.fst')
  exact hs.fst'.prod (hnxt.prod ((ComputableInPolyTime.listAppend encRawMonom).comp
    (hs.snd'.snd'.prod hnxt)))

private theorem polytime_finalizeAlg1 :
    let encPrep := encPair encUnary (encOption (encList encBVRow))
    ComputableInPolyTime
      (fun p : (ℕ × Option (List BVRow)) × Alg1State ↦
        match p.1.2 with
        | none => (p.1.1, ([[([], 1)]] : List RawPoly))
        | some _ => (p.1.1, canonRawBasis p.2.1))
      (encPair encPrep encAlg1State) (encPair encUnary (encList encRawPoly)) := by
  intro encPrep
  have hp1 := ComputableInPolyTime.fst encPrep encAlg1State
  have hp2 := ComputableInPolyTime.snd encPrep encAlg1State
  refine (hp1.fst'.prod (hp1.snd'.optionIsSome.ite
    (polytime_canonBasis.comp hp2.fst')
    (ComputableInPolyTime.const (encOut := encList encRawPoly) [[([], 1)]]))).of_enc_eq
    fun ⟨⟨_, o⟩, _⟩ ↦ congrArg (encPair encUnary (encList encRawPoly))
      (by dsimp only [Function.comp_apply]; cases o <;> rfl)

private def alg1KA (d : ℕ) : ℕ :=
  let numB : ℕ := 2 ^ d * puNumBound d + 1
  let denB : ℕ := 2 ^ d + 1
  let termB : ℕ := 1 + 2 ^ d * puTermBound d
  let polyEncK : ℕ := termB * (8 * d + 4 * numB.size + 2 * denB.size + 16)
  64 + (d + 1) * (4 * polyEncK + 32)

private theorem runAlg1_state_enc_le {Γ : Language booleanDomain} {hΓ : Γ.IsMinorityClosed}
    (C : Instance Γ) {ps : List (ℕ × BVRow)}
    (heq : gf2RREFPivots C.numVars
      (compileMinorityEqs (minorityRawTemplates hΓ) (instanceToRaw Γ C)) = some ps)
    (d i : ℕ) :
    let n := C.numVars
    let st := runAlg1OnMonoms n (pivotsToVarExpr n ps) ((enumMonomsPosUpTo n d).take i)
    (encPair encUnary encAlg1State (n, st)).length ≤ alg1KA d * (n + 1) ^ (d + 1) := by
  intro n st
  let P : ℕ → ℕ := fun e ↦ (n + 1) ^ e
  have hP_pos : ∀ e, 1 ≤ P e := fun e ↦ Nat.one_le_pow e _ (Nat.succ_pos _)
  have hP_mono : ∀ {e₁ e₂}, e₁ ≤ e₂ → P e₁ ≤ P e₂ :=
    fun h ↦ Nat.pow_le_pow_right (Nat.succ_pos _) h
  have hP_mul : ∀ e₁ e₂, P e₁ * P e₂ = P (e₁ + e₂) := fun e₁ e₂ ↦ (pow_add _ e₁ e₂).symm
  have hn_le : n ≤ P (d + 1) :=
    (Nat.le_succ n).trans (by simpa [P] using hP_mono (by omega : 1 ≤ d + 1))
  have h1_le : 1 ≤ P (d + 1) := hP_pos (d + 1)
  set numB : ℕ := 2 ^ d * puNumBound d + 1
  set denB : ℕ := 2 ^ d + 1
  set termB : ℕ := 1 + 2 ^ d * puTermBound d
  set polyEncK : ℕ := termB * (8 * d + 4 * numB.size + 2 * denB.size + 16)
  set consumed := (enumMonomsPosUpTo n d).take i
  obtain ⟨B, hcnt, hdl, _, hdk, hdict, hB_mem, hG2, _, _, _, _⟩ :=
    runAlg1_prefix_invariant C heq d consumed (List.take_prefix i _)
  have hB_deg : ∀ b ∈ B, b.length ≤ d := fun b hb ↦ by
    rcases hB_mem b hb with rfl | hbc
    · simp
    · exact (((enumMonomsPosUpTo_spec n d).1 b).1 (List.mem_of_mem_take hbc)).2.2
  have hpoly_bound : ∀ p : RawPoly, RawPoly.WF n p → p.length ≤ termB →
      (∀ t ∈ p, t.1.length ≤ d ∧ t.2.num.natAbs ≤ numB ∧ t.2.den ≤ denB) →
      (encRawPoly p).length ≤ polyEncK * P 1 := fun p hwf hpl hpt ↦ by
    have hb := length_encRawPoly_of_bounds (n := n) (M := termB) (d := d)
      (A := numB) (B := denB) hpl fun t ht ↦
        ⟨(hwf.1 t ht).1, (hpt t ht).1, (hpt t ht).2.1, (hpt t ht).2.2⟩
    have hfac : 4 * d * (2 * n + 1) + 4 * numB.size + 2 * denB.size + 10 ≤
        (8 * d + 4 * numB.size + 2 * denB.size + 16) * P 1 := by
      have := hP_pos 1; dsimp [P] at this ⊢; nlinarith
    exact (hb.trans (Nat.mul_le_mul_left termB hfac)).trans_eq (by dsimp [polyEncK]; ring)
  have hG2_enc := length_encList_le encRawPoly st.1 (b := polyEncK * P 1) fun g hg ↦ by
    obtain ⟨⟨hg_wf, q, tail, rfl, _, hqd, _, htl, htt, _⟩, _⟩ := hG2 g hg
    refine hpoly_bound ((q, 1) :: tail) hg_wf ?_ fun t ht ↦ ?_
    · simp only [List.length_cons]
      have h1 : 2 ^ q.length ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hqd
      have h2 : puTermBound q.length ≤ puTermBound d := puTermBound_mono hqd
      have := Nat.mul_le_mul h1 h2; dsimp [termB]; omega
    · rcases List.mem_cons.1 ht with rfl | htm
      · exact ⟨hqd, by simp [numB], by simp [denB]⟩
      · obtain ⟨htB, _, htden, htnum⟩ := htt t htm
        have h1 : 2 ^ q.length ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hqd
        have h2 : puNumBound q.length ≤ puNumBound d := puNumBound_mono hqd
        exact ⟨hB_deg t.1 htB,
          (htnum.trans (Nat.mul_le_mul h1 h2)).trans (Nat.le_succ _),
          ((Nat.le_of_dvd (by positivity) htden).trans h1).trans (Nat.le_succ _)⟩
  let encKV := encPair encBits encRawPoly
  have hdict_enc := length_encList_le encKV st.2 (b := (polyEncK + 4) * P 1) fun kv hkv ↦ by
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hkv
    have hdict_i := hdict idx (hdl ▸ hidx)
    have hdict_get : alg1DictAt C.numVars ps consumed idx = st.2[idx] := by
      change st.2.getD idx ([], []) = st.2[idx]
      simp [List.getD_eq_getElem?_getD, hidx]
    rw [hdict_get] at hdict_i
    obtain ⟨_, hbd, _, hwf, hpl, _, htt, _⟩ := hdict_i
    have hkl : st.2[idx].1.length = n := (hdk _ (List.getElem_mem hidx)).1
    have hpe := hpoly_bound st.2[idx].2 hwf
      ((hpl.trans (puTermBound_mono hbd)).trans (by
        have : 1 * puTermBound d ≤ 2 ^ d * puTermBound d :=
          Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
        dsimp [termB]; omega))
      fun t ht ↦ by
        obtain ⟨htB, _, htden, htnum⟩ := htt t ht
        exact ⟨hB_deg t.1 htB,
          (htnum.trans (puNumBound_mono hbd)).trans (by
            have h2p : 1 * puNumBound d ≤ 2 ^ d * puNumBound d :=
              Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
            rw [one_mul] at h2p; dsimp only [numB]; linarith),
          by rw [htden]; dsimp only [denB]; linarith [Nat.one_le_pow d 2 (by omega)]⟩
    simp only [encKV, length_encPair, encBits_apply, hkl, P] at hpe ⊢
    nlinarith
  have hcnt_P : st.1.length + st.2.length ≤ (d + 1) * P d := by
    have hcl : consumed.length ≤ d * P d :=
      (List.length_take_le' i _).trans (enumMonomsPosUpTo_spec n d).2.2
    have hcnt' : st.1.length + st.2.length ≤ consumed.length + 1 := hcnt
    have hp0 := hP_pos d; rw [Nat.add_mul, Nat.one_mul]; omega
  have hsum_enc : (encList encRawPoly st.1).length + (encList encKV st.2).length ≤
      (d + 1) * (2 * polyEncK + 12) * P (d + 1) := by
    have hf1 : 2 * (polyEncK * P 1) + 1 ≤ (2 * polyEncK + 12) * P 1 := by
      have := hP_pos 1; rw [Nat.add_mul]; linarith
    have hf2 : 2 * ((polyEncK + 4) * P 1) + 1 ≤ (2 * polyEncK + 12) * P 1 := by
      have := hP_pos 1; simp only [Nat.add_mul, Nat.mul_add]; linarith
    calc (encList encRawPoly st.1).length + (encList encKV st.2).length
        ≤ st.1.length * ((2 * polyEncK + 12) * P 1) +
          st.2.length * ((2 * polyEncK + 12) * P 1) :=
          Nat.add_le_add (hG2_enc.trans (Nat.mul_le_mul_left _ hf1))
            (hdict_enc.trans (Nat.mul_le_mul_left _ hf2))
      _ = (st.1.length + st.2.length) * ((2 * polyEncK + 12) * P 1) := by ring
      _ ≤ ((d + 1) * P d) * ((2 * polyEncK + 12) * P 1) := Nat.mul_le_mul_right _ hcnt_P
      _ = (d + 1) * (2 * polyEncK + 12) * P (d + 1) := by rw [← hP_mul]; ring
  rw [length_encPair, length_encPair]
  simp only [encUnary_apply, List.length_replicate]
  have h2sum : 2 * (encList encRawPoly st.1).length + (encList encKV st.2).length ≤
      (d + 1) * (4 * polyEncK + 32) * P (d + 1) :=
    calc _ ≤ 2 * ((d + 1) * (2 * polyEncK + 12) * P (d + 1)) := by omega
      _ = (d + 1) * (4 * polyEncK + 24) * P (d + 1) := by ring
      _ ≤ (d + 1) * (4 * polyEncK + 32) * P (d + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  dsimp only [encKV] at h2sum
  change _ ≤ (64 + (d + 1) * (4 * polyEncK + 32)) * P (d + 1)
  rw [Nat.add_mul]; omega

/-- **Theorem 1.1** (`thm:MainTheorem`, `main.tex:93–96`):
For every Boolean constraint language `Γ` closed under the minority polymorphism, there exists a
single exponent multiplier `k₀ : ℕ` (independent of `d` and `C`) such that for every `d : ℕ`, a
deterministic multi-tape Turing machine over the binary alphabet computes the unique `d`-truncated
reduced monic `degLex` Gröbner basis of `I_C` in time and space
`C_d * (C.numVars + 1) ^ (k₀ * (d + 1)) = n^{O(d)}` (and in `ComputableInPolyTime` for every
fixed `d`). -/
theorem thm_MainTheorem {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed) :
    ∃ k₀ : ℕ, ∀ d : ℕ,
      (∃ C_d : ℕ,
        ComputableInTimeAndSpace
          (fun C : Instance Γ ↦ (⟨C.numVars, minorityTruncatedGB hΓ d C⟩ :
            Σ n, Finset (MvPolynomial (Fin n) ℚ)))
          (encInstance Γ) encBasisOut
          (fun C ↦ C_d * (C.numVars + 1) ^ (k₀ * (d + 1)))
          (fun C ↦ C_d * (C.numVars + 1) ^ (k₀ * (d + 1)))) ∧
      ComputableInPolyTime
        (fun C : Instance Γ ↦ (⟨C.numVars, minorityTruncatedGB hΓ d C⟩ :
          Σ n, Finset (MvPolynomial (Fin n) ℚ)))
        (encInstance Γ) encBasisOut ∧
      ∀ C : Instance Γ,
        IsTruncatedReducedGroebnerBasis _root_.MonomialOrder.degLex d
          (minorityTruncatedGB hΓ d C : Set (MvPolynomial (Fin C.numVars) ℚ))
          C.combinatorialIdeal := by
  let templates := minorityRawTemplates hΓ
  obtain ⟨hn_le_enc, AΓ, BΓ, henc_le_n⟩ := length_encInstance_poly_numVars Γ
  -- All 7 stage building blocks have `d`-independent exponents!
  let encPrep := encPair encUnary (encOption (encList encBVRow))
  let prepRREF : Instance Γ → ℕ × Option (List BVRow) := fun C ↦
    let ri := instanceToRaw Γ C
    match gf2RREFPivots ri.1 (compileMinorityEqs templates ri) with
    | none => (ri.1, none)
    | some ps => (ri.1, some (pivotsToVarExpr ri.1 ps))
  obtain ⟨dP, hprep_O⟩ := polyTime_to_inO (polytime_prepRREF templates)
  let encPar := encPair encUnary (encList encBVRow)
  obtain ⟨dGP, hgetPar_O⟩ := polyTime_to_inO
    ((ComputableInPolyTime.fst encUnary (encOption (encList encBVRow))).prod
      ((ComputableInPolyTime.snd encUnary (encOption (encList encBVRow))).optionGetDWithInput
        (ComputableInPolyTime.const (encOut := encList encBVRow) [])))
  obtain ⟨dIS, hisSome_O⟩ := polyTime_to_inO
    (ComputableInPolyTime.snd encUnary (encOption (encList encBVRow))).optionIsSome
  let encML := encPair encUnary (encPair (encList encRawMonom) (encList encRawMonom))
  obtain ⟨dIM, hinitM_O⟩ := polyTime_to_inO
    ((polytime_instanceToRaw Γ).fst'.prod
      (ComputableInPolyTime.const
        (encOut := encPair (encList encRawMonom) (encList encRawMonom)) ([[]], [])))
  let monStep : (ℕ × (List RawMonom × List RawMonom)) → Bool →
      (ℕ × (List RawMonom × List RawMonom)) :=
    fun s _ ↦
      let nxt := nextMonomLevel s.1 s.2.1
      (s.1, (nxt, s.2.2 ++ nxt))
  obtain ⟨dM, hmonStep_O⟩ := polyTime_to_inO polytime_monStep
  let encTerm := encPair encBool encBits
  let encTerms := encList encTerm
  let encQT := encPair encRawMonom encTerms
  obtain ⟨dS, hsubOne_O⟩ := inO_attachSubseq
  let encASt := encPair encUnary encAlg1State
  obtain ⟨dIA, hinitA_O⟩ := polyTime_to_inO (polytime_initAlg1State Γ)
  obtain ⟨dA, halgStep_O⟩ := polyTime_to_inO polytime_alg1StepFast
  let finalize : (ℕ × Option (List BVRow)) × Alg1State → ℕ × List RawPoly := fun p ↦
    match p.1.2 with
    | none => (p.1.1, [[([], 1)]])
    | some _ => (p.1.1, canonRawBasis p.2.1)
  obtain ⟨dF, hfin_O⟩ := polyTime_to_inO polytime_finalizeAlg1
  -- Single `d`-independent exponent multiplier `k₀`!
  let k₀ : ℕ :=
    2 * (BΓ * (dP + dIM + dIA + 2) + 2 * (dGP + dIS + dS) + dM + dA + dF + 6)
  refine ⟨k₀, fun d ↦ ?_⟩
  let P : ℕ → Instance Γ → ℕ := fun e C ↦ (C.numVars + 1) ^ e
  have hP_pos : ∀ e C, 1 ≤ P e C := fun e C ↦ Nat.one_le_pow e _ (Nat.succ_pos _)
  have hP_mono : ∀ {e₁ e₂} (_ : e₁ ≤ e₂) (C : Instance Γ), P e₁ C ≤ P e₂ C :=
    fun h C ↦ Nat.pow_le_pow_right (Nat.succ_pos _) h
  have hP_mul : ∀ e₁ e₂ C, P e₁ C * P e₂ C = P (e₁ + e₂) C :=
    fun e₁ e₂ C ↦ (pow_add (C.numVars + 1) e₁ e₂).symm
  have hP_pow : ∀ e m C, (P e C) ^ m = P (e * m) C :=
    fun e m C ↦ (pow_mul (C.numVars + 1) e m).symm
  have henc_P : ∀ C, (encInstance Γ C).length + 1 ≤ (AΓ + 1) * P BΓ C := fun C ↦ by
    have h1 : (encInstance Γ C).length ≤ AΓ * P BΓ C := henc_le_n C
    have h2 := hP_pos BΓ C
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow_enc : ∀ (e : ℕ) (C : Instance Γ),
      ((encInstance Γ C).length + 1) ^ e ≤ (AΓ + 1) ^ e * P (BΓ * e) C := fun e C ↦ by
    calc ((encInstance Γ C).length + 1) ^ e
        ≤ ((AΓ + 1) * P BΓ C) ^ e := Nat.pow_le_pow_left (henc_P C) e
      _ = (AΓ + 1) ^ e * P (BΓ * e) C := by rw [Nat.mul_pow, hP_pow]
  -- Encoded-length bound on `prepRREF C` and its unpacked parameter: `≤ 32 * P 2 C`.
  have hve_bound : ∀ C,
      ((prepRREF C).2.getD []).length ≤ C.numVars ∧
        ∀ e ∈ (prepRREF C).2.getD [], e.1.length = C.numVars := fun C ↦ by
    dsimp only [prepRREF]
    have hri1 : (instanceToRaw Γ C).1 = C.numVars := rfl
    cases heq : gf2RREFPivots (instanceToRaw Γ C).1
        (compileMinorityEqs templates (instanceToRaw Γ C)) with
    | none => simp
    | some ps =>
      rw [hri1] at heq
      obtain ⟨heqs_len, _⟩ := compileMinorityEqs_spec hΓ C
      obtain ⟨hpiv, _, _⟩ := (gf2RREFPivots_spec C.numVars _ heqs_len).2 ps heq
      obtain ⟨hl, hr, _⟩ := pivotsToVarExpr_spec hpiv
      exact ⟨by simp [hri1, hl], fun e he ↦ (hr e (by simpa [hri1] using he)).1⟩
  have hve_enc_le : ∀ (n : ℕ) (ve : List BVRow),
      ve.length ≤ n → (∀ e ∈ ve, e.1.length = n) →
      (encList encBVRow ve).length ≤ 10 * (n + 1) ^ 2 := fun n ve hvl hvr ↦ by
    have hb := length_encList_le encBVRow ve (b := 2 * n + 2) fun e he ↦ by
      rw [length_encPair]
      simp only [encBits_apply, hvr e he, encBool_apply, List.length_singleton]; omega
    calc (encList encBVRow ve).length
        ≤ ve.length * (2 * (2 * n + 2) + 1) := hb
      _ ≤ (n + 1) * (10 * (n + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 10 * (n + 1) ^ 2 := by ring
  have hprep_len : ∀ C, (encPrep (prepRREF C)).length + 1 ≤ 32 * P 2 C := fun C ↦ by
    have ⟨hvl, hvr⟩ := hve_bound C
    have hn_p2 : C.numVars ≤ P 2 C :=
      (Nat.le_succ _).trans (by simpa [P] using hP_mono (by omega : 1 ≤ 2) C)
    have h1_p2 := hP_pos 2 C
    dsimp only [prepRREF] at hvl hvr ⊢
    have hri1 : (instanceToRaw Γ C).1 = C.numVars := rfl
    generalize hgf : gf2RREFPivots (instanceToRaw Γ C).1
        (compileMinorityEqs templates (instanceToRaw Γ C)) = res at hvl hvr ⊢
    cases res with
    | none =>
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate, hri1, encOption_none, List.length_nil]
      omega
    | some ps =>
      simp only [Option.getD_some, hri1] at hvl hvr
      have hvb : (encList encBVRow (pivotsToVarExpr C.numVars ps)).length ≤ 10 * P 2 C :=
        hve_enc_le C.numVars _ hvl hvr
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate, hri1, encOption_some, List.length_cons]
      omega
  have hpar_len : ∀ C, (encPar (C.numVars, (prepRREF C).2.getD [])).length ≤ 32 * P 2 C :=
    fun C ↦ by
      obtain ⟨hvl, hvr⟩ := hve_bound C
      have hvb : (encList encBVRow ((prepRREF C).2.getD [])).length ≤ 10 * P 2 C :=
        hve_enc_le C.numVars _ hvl hvr
      have hn_p2 : C.numVars ≤ P 2 C :=
        (Nat.le_succ _).trans (by simpa [P] using hP_mono (by omega : 1 ≤ 2) C)
      have h1_p2 := hP_pos 2 C
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate]
      omega
  -- Bound helper for `prepRREF`, `par`, `isSome`:
  let EP : ℕ := BΓ * dP + 2 * (dGP + dIS) + 2
  have hprep_B : ComputableInO prepRREF (encInstance Γ) encPrep (P EP) (P EP) :=
    hprep_O.mono ((AΓ + 1) ^ dP)
      (fun C ↦ (hpow_enc dP C).trans (Nat.mul_le_mul_left _
        ((hP_mono (by dsimp [EP]; omega) C).trans (Nat.le_succ _))))
      (fun C ↦ (hpow_enc dP C).trans (Nat.mul_le_mul_left _
        ((hP_mono (by dsimp [EP]; omega) C).trans (Nat.le_succ _))))
  have hpar_B : ComputableInO (fun C ↦ (C.numVars, (prepRREF C).2.getD []))
      (encInstance Γ) encPar (P EP) (P EP) := by
    refine ((hgetPar_O.comp hprep_B).mono (32 ^ dGP + 1) (fun C ↦ ?_) (fun C ↦ ?_)).of_enc_eq
      fun C ↦ congrArg encPar (by
        have : ∀ o : Option (List (ℕ × BVRow)),
            (C.numVars, (match o with
              | none => (C.numVars, none)
              | some ps => (C.numVars, some (pivotsToVarExpr C.numVars ps))).2.getD []) =
            ((match o with
              | none => (C.numVars, none)
              | some ps => (C.numVars, some (pivotsToVarExpr C.numVars ps))).1,
             (match o with
              | none => (C.numVars, none)
              | some ps => (C.numVars, some (pivotsToVarExpr C.numVars ps))).2.getD []) :=
          fun o ↦ by cases o <;> rfl
        exact this _)
    all_goals
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have h1 : ((encPrep (prepRREF C)).length + 1) ^ dGP ≤ 32 ^ dGP * P EP C :=
        (Nat.pow_le_pow_left (hprep_len C) dGP).trans (by
          rw [Nat.mul_pow, hP_pow]
          exact Nat.mul_le_mul_left _ (hP_mono (by dsimp [EP]; omega) C))
      dsimp only [encPrep] at h1
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hisSome_B : ComputableInO (fun C ↦ (prepRREF C).2.isSome)
      (encInstance Γ) encBool (P EP) (P EP) := by
    refine (hisSome_O.comp hprep_B).mono (32 ^ dIS + 1) (fun C ↦ ?_) (fun C ↦ ?_)
    all_goals
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have h1 : ((encPrep (prepRREF C)).length + 1) ^ dIS ≤ 32 ^ dIS * P EP C :=
        (Nat.pow_le_pow_left (hprep_len C) dIS).trans (by
          rw [Nat.mul_pow, hP_pow]
          exact Nat.mul_le_mul_left _ (hP_mono (by dsimp [EP]; omega) C))
      dsimp only [encPrep] at h1
      rw [Nat.add_mul, Nat.one_mul]; omega
  -- Stage A: `enumMonomsPosUpTo C.numVars d` in exponent `EM := BΓ * (dIM + 1) + (dM + 2) * (d +
  -- 1)`.
  let KM : ℕ := 16 * (d + 2) * (4 * d + 6) + 16
  have henum_enc : ∀ n k, k ≤ d →
      (encList encRawMonom (enumMonomsDeg n k)).length ≤ (4 * d + 6) * (n + 1) ^ (d + 1) ∧
      (encList encRawMonom (enumMonomsPosUpTo n k)).length ≤
        (d + 1) * (4 * d + 6) * (n + 1) ^ (d + 1) := fun n k hkd ↦ by
    obtain ⟨hmem1, _, hlen1⟩ := enumMonomsDeg_spec n k
    obtain ⟨hmem2, _, hlen2⟩ := enumMonomsPosUpTo_spec n k
    have hb1 := length_encList_le encRawMonom (enumMonomsDeg n k) (b := d * (2 * n + 1))
      fun m hm ↦ (length_encRawMonom_le ((hmem1 m).1 hm).1).trans
        (Nat.mul_le_mul_right _ (((hmem1 m).1 hm).2.trans_le hkd))
    have hb2 := length_encList_le encRawMonom (enumMonomsPosUpTo n k) (b := d * (2 * n + 1))
      fun m hm ↦ (length_encRawMonom_le ((hmem2 m).1 hm).1).trans
        (Nat.mul_le_mul_right _ (((hmem2 m).1 hm).2.2.trans hkd))
    have hp1 : n ^ k ≤ (n + 1) ^ d :=
      (Nat.pow_le_pow_left (Nat.le_succ n) k).trans (Nat.pow_le_pow_right (Nat.succ_pos n) hkd)
    have hp2 : k * (n + 1) ^ k ≤ (d + 1) * (n + 1) ^ d :=
      Nat.mul_le_mul (hkd.trans (Nat.le_succ d)) (Nat.pow_le_pow_right (Nat.succ_pos n) hkd)
    have hf : 2 * (d * (2 * n + 1)) + 1 ≤ (4 * d + 6) * (n + 1) := by nlinarith
    exact ⟨(hb1.trans (Nat.mul_le_mul (hlen1.trans hp1) hf)).trans_eq (by rw [pow_succ]; ring),
      (hb2.trans (Nat.mul_le_mul (hlen2.trans hp2) hf)).trans_eq (by rw [pow_succ]; ring)⟩
  have hmon_iter : ∀ n i,
      (List.replicate i true).foldl monStep (n, ([[]], [])) =
        (n, (enumMonomsDeg n i, enumMonomsPosUpTo n i)) := by
    intro n i; induction i with
    | zero => simp [enumMonomsDeg_zero, enumMonomsPosUpTo_zero]
    | succ i ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp [monStep, enumMonomsDeg_succ, enumMonomsPosUpTo_succ]
  have hstM : ∀ C, ∀ i ≤ d,
      (encML (((List.replicate d true).take i).foldl monStep (C.numVars, ([[]], [])))).length ≤
        KM * P (d + 1) C := fun C i hi ↦ by
    rw [List.take_replicate, Nat.min_eq_left hi, hmon_iter]
    obtain ⟨hb1, hb2⟩ := henum_enc C.numVars i hi
    change _ ≤ (4 * d + 6) * P (d + 1) C at hb1
    change _ ≤ (d + 1) * (4 * d + 6) * P (d + 1) C at hb2
    have hn1 : C.numVars ≤ P (d + 1) C :=
      (Nat.le_succ _).trans (by simpa [P] using hP_mono (by omega : 1 ≤ d + 1) C)
    have h1 := hP_pos (d + 1) C
    rw [length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate]
    have hkm : 2 + 2 * (4 * d + 6) + (d + 1) * (4 * d + 6) + 2 ≤ KM := by
      dsimp only [KM]; nlinarith
    calc _ ≤ 2 * P (d + 1) C + 2 * ((4 * d + 6) * P (d + 1) C) +
            (d + 1) * (4 * d + 6) * P (d + 1) C + 2 * P (d + 1) C := by omega
      _ = (2 + 2 * (4 * d + 6) + (d + 1) * (4 * d + 6) + 2) * P (d + 1) C := by ring
      _ ≤ KM * P (d + 1) C := Nat.mul_le_mul_right _ hkm
  have hargM : ∀ C i (hi : i < (List.replicate d true).length),
      ((encPair encML encBool (((List.replicate d true).take i).foldl monStep
        (C.numVars, ([[]], [])), (List.replicate d true)[i])).length + 1) ^ dM ≤
        (4 * KM) ^ dM * P (dM * (d + 1)) C := fun C i hi ↦ by
    have hi' : i < d := by simpa using hi
    have hs := hstM C i hi'.le
    have h1 := hP_pos (d + 1) C
    have hkm2 : 2 ≤ KM := by dsimp only [KM]; omega
    have hkp : 2 ≤ KM * P (d + 1) C :=
      (Nat.mul_le_mul hkm2 h1).trans_eq' (Nat.mul_one 2).symm
    have hle : (encPair encML encBool (((List.replicate d true).take i).foldl monStep
        (C.numVars, ([[]], [])), (List.replicate d true)[i])).length + 1 ≤
        4 * KM * P (d + 1) C := by
      rw [length_encPair, Nat.mul_assoc]
      simp only [encBool_apply, List.length_singleton]; omega
    exact (Nat.pow_le_pow_left hle dM).trans_eq (by rw [Nat.mul_pow, hP_pow, mul_comm (d + 1)])
  let EM : ℕ := BΓ * (dIM + 1) + (dM + 1) * (d + 1)
  have hBΓ_EM : BΓ ≤ EM := by dsimp only [EM]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hdIM_EM : BΓ * dIM ≤ EM := by dsimp only [EM]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hdM_EM : dM * (d + 1) ≤ EM := by dsimp only [EM]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hd1_EM : d + 1 ≤ EM := by dsimp only [EM]; rw [Nat.add_mul, Nat.one_mul]; omega
  have hmonoms_B : ComputableInO (fun C : Instance Γ ↦ enumMonomsPosUpTo C.numVars d)
      (encInstance Γ) (encList encRawMonom) (P EM) (P EM) := by
    have hf := ComputableInO.foldl (encA := encBool) (encL := encBits) (encB := encML)
      (ComputableInO.const (List.replicate d true)) hinitM_O hmonStep_O
      (R := fun C ↦ (4 * KM) ^ dM * P (dM * (d + 1)) C)
      (Q := fun C ↦ (4 * KM) ^ dM * P (dM * (d + 1)) C)
      (B := fun C ↦ KM * P (d + 1) C)
      hargM hargM (fun C i hi ↦ hstM C i (by simpa using hi))
    refine (hf.snd'.snd'.mono
      ((AΓ + 1) + (AΓ + 1) ^ dIM + (d + 1) * ((4 * KM) ^ dM + KM + d + 1))
      (fun C ↦ ?_) (fun C ↦ ?_)).of_enc_eq fun C ↦
        congrArg (encList encRawMonom) (by rw [hmon_iter]; rfl)
    all_goals
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have he1 : (encInstance Γ C).length ≤ (AΓ + 1) * P EM C :=
        ((Nat.le_succ _).trans (henc_P C)).trans
          (Nat.mul_le_mul_left _ (hP_mono hBΓ_EM C))
      have he2 : ((encInstance Γ C).length + 1) ^ dIM ≤ (AΓ + 1) ^ dIM * P EM C :=
        (hpow_enc dIM C).trans (Nat.mul_le_mul_left _ (hP_mono hdIM_EM C))
      have he3 := Nat.mul_le_mul_left ((4 * KM) ^ dM) (hP_mono hdM_EM C)
      have he4 := Nat.mul_le_mul_left KM (hP_mono hd1_EM C)
      have he5 := Nat.mul_le_mul_left d (hP_pos EM C)
      have hinner : (4 * KM) ^ dM * P (dM * (d + 1)) C + KM * P (d + 1) C + d ≤
          ((4 * KM) ^ dM + KM + d + 1) * P EM C := by
        simp only [Nat.add_mul, Nat.one_mul]; omega
      have hmul : (d + 1) * ((4 * KM) ^ dM * P (dM * (d + 1)) C + KM * P (d + 1) C + d) ≤
          (d + 1) * ((4 * KM) ^ dM + KM + d + 1) * P EM C := by
        simpa [mul_assoc] using Nat.mul_le_mul_left (d + 1) hinner
      have hsub : (4 * KM) ^ dM * P (dM * (d + 1)) C + KM * P (d + 1) C + d ≤
          (d + 1) * ((4 * KM) ^ dM + KM + d + 1) * P EM C :=
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)).trans hmul
      have hbl : (encBits (List.replicate d true)).length = d := by
        simp [encBits_apply]
      have hrl : (List.replicate d true).length = d := List.length_replicate
      rw [hbl]
      try rw [hrl]
      refine le_trans ?_
        (le_of_eq (by ring : (AΓ + 1) * P EM C + (AΓ + 1) ^ dIM * P EM C +
          (d + 1) * ((4 * KM) ^ dM + KM + d + 1) * P EM C =
          ((AΓ + 1) + (AΓ + 1) ^ dIM + (d + 1) * ((4 * KM) ^ dM + KM + d + 1)) * P EM C))
      linarith
  -- Stage B: conditionally build `qtsFn C = (enumMonomsPosUpTo n d).map (q ↦ (q, subseqTerms))`!
  let qtsFn : Instance Γ → List (RawMonom × List (Bool × List Bool)) := fun C ↦
    if (prepRREF C).2.isSome then
      (enumMonomsPosUpTo C.numVars d).map fun q ↦ (q,
        subseqTerms C.numVars ((prepRREF C).2.getD []) q)
    else []
  let KQT : ℕ := 8 * d + 2 ^ d * 16 + 16
  have hqt_elem_len : ∀ C q, q ∈ enumMonomsPosUpTo C.numVars d →
      (encQT (q, subseqTerms C.numVars ((prepRREF C).2.getD []) q)).length ≤ KQT * P 1 C :=
    fun C q hq ↦ by
      obtain ⟨hq_wf, _, hq_le⟩ := ((enumMonomsPosUpTo_spec C.numVars d).1 q).1 hq
      have hqm : (encRawMonom q).length ≤ d * (2 * C.numVars + 1) :=
        (length_encRawMonom_le hq_wf).trans (Nat.mul_le_mul_right _ hq_le)
      obtain ⟨hsl, hsw⟩ := subseqTerms_len_and_width C.numVars ((prepRREF C).2.getD []) q
      have h2le : 2 ^ q.length ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hq_le
      have hst := length_encList_le encTerm _ (b := C.numVars + 3) fun r hr ↦ by
        have := hsw r hr
        simp only [encTerm, length_encPair, encBool_apply, List.length_singleton, encBits_apply]
        omega
      rw [hsl] at hst
      simp only [encQT, length_encPair, KQT, P]
      nlinarith
  have hqts_list_len : ∀ C,
      (encList encQT ((enumMonomsPosUpTo C.numVars d).map
        fun q ↦ (q, subseqTerms C.numVars ((prepRREF C).2.getD []) q))).length ≤
        (d + 1) * (2 * KQT + 1) * P (d + 1) C := fun C ↦ by
    have hml := (enumMonomsPosUpTo_spec C.numVars d).2.2
    have hb := length_encList_le encQT _ (b := KQT * P 1 C) fun qt hqt ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hqt
      exact hqt_elem_len C q hq
    rw [List.length_map] at hb
    have hfac : 2 * (KQT * P 1 C) + 1 ≤ (2 * KQT + 1) * P 1 C := by
      have := hP_pos 1 C; nlinarith
    calc _ ≤ (d * P d C) * ((2 * KQT + 1) * P 1 C) := hb.trans (Nat.mul_le_mul hml hfac)
      _ ≤ ((d + 1) * P d C) * ((2 * KQT + 1) * P 1 C) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ d))
      _ = (d + 1) * (2 * KQT + 1) * (P d C * P 1 C) := by ring
      _ = (d + 1) * (2 * KQT + 1) * P (d + 1) C := by rw [hP_mul]
  let EQ : ℕ := EP + EM + 2 * dS + 2 * d + 2
  have hBΓ_EQ : BΓ ≤ EQ := hBΓ_EM.trans (by dsimp only [EQ]; omega)
  have hqts_B : ComputableInO qtsFn (encInstance Γ) (encList encQT) (P EQ) (P EQ) := by
    have hmap := ComputableInO.mapWith hsubOne_O hpar_B hmonoms_B
    let KS1 : ℕ := 16 * (2 ^ d + 1) * (64 + 4 * d + 4)
    have hlmax : ∀ C,
        listMax (fun q ↦ attachSubseqBound ((C.numVars, (prepRREF C).2.getD []), q) ^ dS)
          (enumMonomsPosUpTo C.numVars d) ≤ KS1 ^ dS * P (2 * dS) C := fun C ↦
      listMax_le fun q hq ↦ by
        obtain ⟨hq_wf, _, hq_le⟩ := ((enumMonomsPosUpTo_spec C.numVars d).1 q).1 hq
        have hqm : (encRawMonom q).length ≤ d * (2 * C.numVars + 1) :=
          (length_encRawMonom_le hq_wf).trans (Nat.mul_le_mul_right _ hq_le)
        have h2le : 2 ^ q.length ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hq_le
        have hpl := hpar_len C
        have hp12 : P 1 C ≤ P 2 C := hP_mono (by omega) C
        have h1 : 1 ≤ P 2 C := hP_pos 2 C
        have hqm2 : (encRawMonom q).length ≤ 2 * d * P 2 C := by
          have hp1 : 2 * C.numVars + 1 ≤ 2 * P 1 C := by dsimp only [P]; rw [pow_one]; omega
          calc (encRawMonom q).length ≤ d * (2 * C.numVars + 1) := hqm
            _ ≤ d * (2 * P 2 C) := Nat.mul_le_mul_left d (hp1.trans (Nat.mul_le_mul_left 2 hp12))
            _ = 2 * d * P 2 C := by ring
        have hbase : 16 * (2 ^ q.length + 1) *
            ((encPair encPar encRawMonom ((C.numVars, (prepRREF C).2.getD []), q)).length + 1) ≤
            KS1 * P 2 C := by
          rw [length_encPair]
          have hpair : 2 * (encPar (C.numVars, (prepRREF C).2.getD [])).length + 1 +
              (encRawMonom q).length + 1 ≤ (64 + 4 * d + 4) * P 2 C := by linarith
          calc 16 * (2 ^ q.length + 1) * _
              ≤ 16 * (2 ^ d + 1) * ((64 + 4 * d + 4) * P 2 C) :=
                Nat.mul_le_mul (by omega) hpair
            _ = KS1 * P 2 C := by dsimp [KS1]; ring
        exact (Nat.pow_le_pow_left hbase dS).trans_eq (by rw [Nat.mul_pow, hP_pow])
    have hite := hisSome_B.ite hmap
      (ComputableInO.const ([] : List (RawMonom × List (Bool × List Bool))))
    let KQSum : ℕ := 32 + (d + 1) * (4 * d + 6) + (d + 1) * (2 * KQT + 1) + KS1 ^ dS
    let KQAll : ℕ := 5 + AΓ + (d + 1) * (KQSum + 1)
    refine hite.mono KQAll (fun C ↦ ?_) (fun C ↦ ?_)
    · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have henc : (encInstance Γ C).length ≤ (AΓ + 1) * P EQ C :=
        ((Nat.le_succ _).trans (henc_P C)).trans
          (Nat.mul_le_mul_left _ (hP_mono hBΓ_EQ C))
      have hEP : P EP C ≤ P EQ C := hP_mono (by dsimp only [EQ]; omega) C
      have hEM : P EM C ≤ P EQ C := hP_mono (by dsimp only [EQ]; omega) C
      have h1EQ : 1 ≤ P EQ C := hP_pos EQ C
      have hA : (encInstance Γ C).length + P EP C + P EM C + 2 ≤ (5 + AΓ) * P EQ C := by
        rw [Nat.add_mul, Nat.one_mul] at henc
        rw [Nat.add_mul]; omega
      split_ifs
      · have hml : (enumMonomsPosUpTo C.numVars d).length + 1 ≤ (d + 1) * P d C := by
          have h1 : (enumMonomsPosUpTo C.numVars d).length ≤ d * P d C :=
            (enumMonomsPosUpTo_spec C.numVars d).2.2
          have h2 := hP_pos d C; rw [Nat.add_mul, Nat.one_mul]; omega
        have hp2 := Nat.mul_le_mul_left 32 (hP_mono (by omega : 2 ≤ 2 * dS + d + 2) C)
        have hpd1a := Nat.mul_le_mul_left ((d + 1) * (4 * d + 6))
          (hP_mono (by omega : d + 1 ≤ 2 * dS + d + 2) C)
        have hpd1b := Nat.mul_le_mul_left ((d + 1) * (2 * KQT + 1))
          (hP_mono (by omega : d + 1 ≤ 2 * dS + d + 2) C)
        have hp2s := Nat.mul_le_mul_left (KS1 ^ dS)
          (hP_mono (by omega : 2 * dS ≤ 2 * dS + d + 2) C)
        have hpl := hpar_len C
        have hml_enc : (encList encRawMonom (enumMonomsPosUpTo C.numVars d)).length ≤
            (d + 1) * (4 * d + 6) * P (d + 1) C := (henum_enc C.numVars d le_rfl).2
        have hql_enc := hqts_list_len C
        have hlm := hlmax C
        have hsum : (encPar (C.numVars, (prepRREF C).2.getD [])).length +
            (encList encRawMonom (enumMonomsPosUpTo C.numVars d)).length +
            (encList encQT ((enumMonomsPosUpTo C.numVars d).map fun q ↦
              (q, subseqTerms C.numVars ((prepRREF C).2.getD []) q))).length +
            listMax (fun q ↦ attachSubseqBound ((C.numVars, (prepRREF C).2.getD []), q) ^ dS)
              (enumMonomsPosUpTo C.numVars d) ≤
            KQSum * P (2 * dS + d + 2) C := by
          dsimp only [KQSum]; simp only [Nat.add_mul]; linarith
        have hprod_le : P d C * P (2 * dS + d + 2) C ≤ P EQ C := by
          rw [hP_mul]; exact hP_mono (by dsimp only [EQ]; omega) C
        have hmul : ((enumMonomsPosUpTo C.numVars d).length + 1) *
            ((encPar (C.numVars, (prepRREF C).2.getD [])).length +
              (encList encRawMonom (enumMonomsPosUpTo C.numVars d)).length +
              (encList encQT ((enumMonomsPosUpTo C.numVars d).map fun q ↦
                (q, subseqTerms C.numVars ((prepRREF C).2.getD []) q))).length +
              listMax (fun q ↦ attachSubseqBound ((C.numVars, (prepRREF C).2.getD []), q) ^ dS)
                (enumMonomsPosUpTo C.numVars d)) ≤
            (d + 1) * (KQSum + 1) * P EQ C :=
          (Nat.mul_le_mul hml hsum).trans (by
            calc ((d + 1) * P d C) * (KQSum * P (2 * dS + d + 2) C)
                = (d + 1) * KQSum * (P d C * P (2 * dS + d + 2) C) := by ring
              _ ≤ (d + 1) * KQSum * P EQ C := Nat.mul_le_mul_left _ hprod_le
              _ ≤ (d + 1) * (KQSum + 1) * P EQ C :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
        dsimp only [KQAll]; rw [Nat.add_mul]; linarith
      · dsimp only [KQAll]; rw [Nat.add_mul]
        exact le_trans (by omega) (hA.trans (Nat.le_add_right _ _))
    · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      have henc : (encInstance Γ C).length ≤ (AΓ + 1) * P EQ C :=
        ((Nat.le_succ _).trans (henc_P C)).trans
          (Nat.mul_le_mul_left _ (hP_mono hBΓ_EQ C))
      have hEP : P EP C ≤ P EQ C := hP_mono (by dsimp only [EQ]; omega) C
      have hEM : P EM C ≤ P EQ C := hP_mono (by dsimp only [EQ]; omega) C
      have h1EQ : 1 ≤ P EQ C := hP_pos EQ C
      have hA : (encInstance Γ C).length + P EP C + P EM C + 2 ≤ (5 + AΓ) * P EQ C := by
        rw [Nat.add_mul, Nat.one_mul] at henc
        rw [Nat.add_mul]; omega
      split_ifs
      · have hp2 := Nat.mul_le_mul_left 32 (hP_mono (by dsimp only [EQ]; omega : 2 ≤ EQ) C)
        have hpd1a := Nat.mul_le_mul_left ((d + 1) * (4 * d + 6))
          (hP_mono (by dsimp only [EQ]; omega : d + 1 ≤ EQ) C)
        have hpd1b := Nat.mul_le_mul_left ((d + 1) * (2 * KQT + 1))
          (hP_mono (by dsimp only [EQ]; omega : d + 1 ≤ EQ) C)
        have hp2s := Nat.mul_le_mul_left (KS1 ^ dS)
          (hP_mono (by dsimp only [EQ]; omega : 2 * dS ≤ EQ) C)
        have hpl := hpar_len C
        have hml_enc : (encList encRawMonom (enumMonomsPosUpTo C.numVars d)).length ≤
            (d + 1) * (4 * d + 6) * P (d + 1) C := (henum_enc C.numVars d le_rfl).2
        have hql_enc := hqts_list_len C
        have hlm := hlmax C
        have hsum : (encPar (C.numVars, (prepRREF C).2.getD [])).length +
            (encList encRawMonom (enumMonomsPosUpTo C.numVars d)).length +
            (encList encQT ((enumMonomsPosUpTo C.numVars d).map fun q ↦
              (q, subseqTerms C.numVars ((prepRREF C).2.getD []) q))).length +
            listMax (fun q ↦ attachSubseqBound ((C.numVars, (prepRREF C).2.getD []), q) ^ dS)
              (enumMonomsPosUpTo C.numVars d) ≤
            (d + 1) * (KQSum + 1) * P EQ C :=
          le_trans (by dsimp only [KQSum]; simp only [Nat.add_mul]; linarith)
            (Nat.mul_le_mul_right _
              ((Nat.le_succ KQSum).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))))
        dsimp only [KQAll]; rw [Nat.add_mul]; linarith
      · dsimp only [KQAll]; rw [Nat.add_mul]
        exact le_trans (by omega) (hA.trans (Nat.le_add_right _ _))
  -- Stage C: fold `alg1StepFast` over `qtsFn C`!
  let algStepPair : (ℕ × Alg1State) → (RawMonom × List (Bool × List Bool)) → (ℕ × Alg1State) :=
    fun s qt ↦ (s.1, alg1StepFast s.1 s.2 qt)
  let initAFn : Instance Γ → ℕ × Alg1State :=
    fun C ↦ (C.numVars, ([], [(zeroBits C.numVars, [([], 1)])]))
  let KA : ℕ := alg1KA d
  have hfold_alg_eq : ∀ (C : Instance Γ) {ps : List (ℕ × BVRow)}
      (_ : gf2RREFPivots C.numVars
        (compileMinorityEqs templates (instanceToRaw Γ C)) = some ps),
      let n := C.numVars
      let ve := pivotsToVarExpr n ps
      let monoms := enumMonomsPosUpTo n d
      ∀ i ≤ monoms.length,
        ((monoms.map fun q ↦ (q, subseqTerms n ve q)).take i).foldl algStepPair (initAFn C) =
          (n, runAlg1OnMonoms n ve (monoms.take i)) := by
    intro C ps heq n ve monoms i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt : i < monoms.length := Nat.lt_of_succ_le hi
      rw [← List.map_take, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.map_append, List.foldl_append, List.map_take, ih hlt.le, List.map_singleton,
        List.foldl_cons, List.foldl_nil]
      obtain ⟨B, _, hdl, _, _, hdict, _, _, _, _, _, _⟩ :=
        runAlg1_prefix_invariant C heq d (monoms.take i) (List.take_prefix i monoms)
      have hd_int : ∀ kv ∈ (runAlg1OnMonoms n ve (monoms.take i)).2,
          RawPoly.WF n kv.2 ∧ ∀ t ∈ kv.2, t.2.den = 1 := fun kv hkv ↦ by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hkv
        have hsp := hdict idx (hdl ▸ hidx)
        have hsp_get : alg1DictAt C.numVars ps (monoms.take i) idx =
            (runAlg1OnMonoms n ve (monoms.take i)).2[idx] := by
          change (runAlg1OnMonoms n ve (monoms.take i)).2.getD idx ([], []) =
            (runAlg1OnMonoms n ve (monoms.take i)).2[idx]
          simp [List.getD_eq_getElem?_getD, hidx]
        rw [hsp_get] at hsp
        exact ⟨hsp.2.2.2.1, fun t ht ↦ (hsp.2.2.2.2.2.2.1 t ht).2.2.1⟩
      dsimp only [algStepPair]
      rw [alg1StepFast_eq_alg1Step hd_int]
      congr 1
      simp only [runAlg1OnMonoms_append_singleton]
  have hqts_eq : ∀ C : Instance Γ, qtsFn C =
      match gf2RREFPivots C.numVars (compileMinorityEqs templates (instanceToRaw Γ C)) with
      | none => []
      | some ps => (enumMonomsPosUpTo C.numVars d).map fun q ↦
          (q, subseqTerms C.numVars (pivotsToVarExpr C.numVars ps) q) := fun C ↦ by
    have hri : (instanceToRaw Γ C).1 = C.numVars := rfl
    dsimp only [qtsFn, prepRREF]
    simp only [hri]
    cases gf2RREFPivots C.numVars (compileMinorityEqs templates (instanceToRaw Γ C)) <;> rfl
  have hstA : ∀ C, ∀ i ≤ (qtsFn C).length,
      (encASt (((qtsFn C).take i).foldl algStepPair (initAFn C))).length ≤ KA * P (d + 1) C := by
    intro C i hi
    set n := C.numVars
    have hn_le : n ≤ P (d + 1) C :=
      (Nat.le_succ n).trans (by simpa [P] using hP_mono (by omega : 1 ≤ d + 1) C)
    have h1_le : 1 ≤ P (d + 1) C := hP_pos (d + 1) C
    rw [hqts_eq C] at hi ⊢
    cases heq : gf2RREFPivots n (compileMinorityEqs templates (instanceToRaw Γ C)) with
    | none =>
      rw [heq] at hi
      simp only [List.length_nil, Nat.le_zero] at hi
      subst hi
      have hp1_len : (encRawPoly ([([], 1)] : RawPoly)).length ≤ 20 := by
        have := length_encRawPoly_of_bounds (n := n) (M := 1) (d := 0) (A := 1) (B := 1)
          (p := [([], 1)]) (by simp) (fun t ht ↦ by
            rw [List.mem_singleton.1 ht]; exact ⟨RawMonom.wf_nil n, by simp, by simp, by simp⟩)
        have hs1 : (1 : ℕ).size = 1 := by decide
        rw [hs1] at this; omega
      simp only [List.take_nil, List.foldl_nil, initAFn]
      rw [length_encPair, length_encPair, encList_cons, List.length_append, length_frame,
        length_encPair]
      simp only [encUnary_apply, List.length_replicate, encList_nil, List.length_nil,
        encBits_apply, zeroBits_eq_replicate]
      calc _ ≤ 64 * P (d + 1) C := by omega
        _ ≤ KA * P (d + 1) C := Nat.mul_le_mul_right _ (by dsimp only [KA, alg1KA]; omega)
    | some ps =>
      rw [heq] at hi
      simp only [List.length_map] at hi
      rw [hfold_alg_eq C heq i hi]
      exact runAlg1_state_enc_le C heq d i
  have hargA : ∀ C i (hi : i < (qtsFn C).length),
      ((encPair encASt encQT (((qtsFn C).take i).foldl algStepPair (initAFn C),
        (qtsFn C)[i])).length + 1) ^ dA ≤
        (2 * KA + KQT + 4) ^ dA * P (dA * (d + 1)) C := fun C i hi ↦ by
    have hs := hstA C i hi.le
    have hqt_le : (encQT (qtsFn C)[i]).length ≤ KQT * P (d + 1) C := by
      set qti := (qtsFn C)[i]
      have hmem : qti ∈ qtsFn C := List.getElem_mem hi
      dsimp only [qtsFn] at hmem
      split_ifs at hmem with h
      · obtain ⟨q, hq, hqeq⟩ := List.mem_map.1 hmem
        rw [← hqeq]
        exact (hqt_elem_len C q hq).trans
          (Nat.mul_le_mul_left KQT (hP_mono (by omega : 1 ≤ d + 1) C))
      · cases hmem
    have h1 := hP_pos (d + 1) C
    have hbase : (encPair encASt encQT (((qtsFn C).take i).foldl algStepPair (initAFn C),
        (qtsFn C)[i])).length + 1 ≤ (2 * KA + KQT + 4) * P (d + 1) C := by
      rw [length_encPair]; linarith
    exact (Nat.pow_le_pow_left hbase dA).trans_eq (by rw [Nat.mul_pow, hP_pow, mul_comm (d + 1)])
  let algFn : Instance Γ → ℕ × Alg1State := fun C ↦ (qtsFn C).foldl algStepPair (initAFn C)
  let EA : ℕ := EQ + BΓ * dIA + d + (dA + 1) * (d + 1)
  have halg_B : ComputableInO algFn (encInstance Γ) encASt (P EA) (P EA) := by
    have hf := ComputableInO.foldl (encA := encQT) (encL := encList encQT) (encB := encASt)
      hqts_B hinitA_O halgStep_O
      (R := fun C ↦ (2 * KA + KQT + 4) ^ dA * P (dA * (d + 1)) C)
      (Q := fun C ↦ (2 * KA + KQT + 4) ^ dA * P (dA * (d + 1)) C)
      (B := fun C ↦ KA * P (d + 1) C)
      hargA hargA hstA
    have hql_le : ∀ C, (qtsFn C).length + 1 ≤ (d + 1) * P d C ∧
        (encList encQT (qtsFn C)).length ≤ (d + 1) * (2 * KQT + 1) * P (d + 1) C := fun C ↦ by
      dsimp only [qtsFn]
      split_ifs
      · refine ⟨?_, hqts_list_len C⟩
        rw [List.length_map]
        have h1 : (enumMonomsPosUpTo C.numVars d).length ≤ d * P d C :=
          (enumMonomsPosUpTo_spec C.numVars d).2.2
        have h2 := hP_pos d C; rw [Nat.add_mul, Nat.one_mul]; omega
      · exact ⟨by have := hP_pos d C; simp only [List.length_nil]; nlinarith, by simp⟩
    let KASum : ℕ := (2 * KA + KQT + 4) ^ dA + KA + (d + 1) * (2 * KQT + 1)
    let KAAll : ℕ := 2 + (AΓ + 1) ^ dIA + (d + 1) * (KASum + 1)
    refine hf.mono KAAll (fun C ↦ ?_) (fun C ↦ ?_)
    · obtain ⟨hql1, hql2⟩ := hql_le C
      have hEQ : P EQ C ≤ P EA C := hP_mono (by dsimp only [EA]; omega) C
      have hIA : ((encInstance Γ C).length + 1) ^ dIA ≤ (AΓ + 1) ^ dIA * P EA C :=
        (hpow_enc dIA C).trans (Nat.mul_le_mul_left _ (hP_mono (by dsimp only [EA]; omega) C))
      have hd1_le : d + 1 ≤ (dA + 1) * (d + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hdA_le : dA * (d + 1) ≤ (dA + 1) * (d + 1) := by rw [Nat.add_mul]; omega
      have hd1a := Nat.mul_le_mul_left KA (hP_mono hd1_le C)
      have hd1b := Nat.mul_le_mul_left ((d + 1) * (2 * KQT + 1)) (hP_mono hd1_le C)
      have hdA := Nat.mul_le_mul_left ((2 * KA + KQT + 4) ^ dA) (hP_mono hdA_le C)
      have hsum : (2 * KA + KQT + 4) ^ dA * P (dA * (d + 1)) C + KA * P (d + 1) C +
          (encList encQT (qtsFn C)).length ≤ KASum * P ((dA + 1) * (d + 1)) C := by
        dsimp only [KASum]; linarith
      have hpr : P d C * P ((dA + 1) * (d + 1)) C ≤ P EA C := by
        rw [hP_mul]; exact hP_mono (by dsimp only [EA]; omega) C
      have hmul : ((qtsFn C).length + 1) *
          ((2 * KA + KQT + 4) ^ dA * P (dA * (d + 1)) C + KA * P (d + 1) C +
            (encList encQT (qtsFn C)).length) ≤
          (d + 1) * (KASum + 1) * P EA C :=
        (Nat.mul_le_mul hql1 hsum).trans (by
          calc ((d + 1) * P d C) * (KASum * P ((dA + 1) * (d + 1)) C)
              = (d + 1) * KASum * (P d C * P ((dA + 1) * (d + 1)) C) := by ring
            _ ≤ (d + 1) * KASum * P EA C := Nat.mul_le_mul_left _ hpr
            _ ≤ (d + 1) * (KASum + 1) * P EA C :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      dsimp only [KAAll]; rw [Nat.add_mul, Nat.add_mul]; linarith
    · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      obtain ⟨_, hql2⟩ := hql_le C
      have hEQ : P EQ C ≤ P EA C := hP_mono (by dsimp only [EA]; omega) C
      have hIA : ((encInstance Γ C).length + 1) ^ dIA ≤ (AΓ + 1) ^ dIA * P EA C :=
        (hpow_enc dIA C).trans (Nat.mul_le_mul_left _ (hP_mono (by dsimp only [EA]; omega) C))
      have hd1_le : d + 1 ≤ EA := by dsimp only [EA]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hdA_le : dA * (d + 1) ≤ EA := by dsimp only [EA]; rw [Nat.add_mul]; omega
      have hd1a := Nat.mul_le_mul_left KA (hP_mono hd1_le C)
      have hd1b := Nat.mul_le_mul_left ((d + 1) * (2 * KQT + 1)) (hP_mono hd1_le C)
      have hdA := Nat.mul_le_mul_left ((2 * KA + KQT + 4) ^ dA) (hP_mono hdA_le C)
      have hsum : (2 * KA + KQT + 4) ^ dA * P (dA * (d + 1)) C + KA * P (d + 1) C +
          (encList encQT (qtsFn C)).length ≤ KASum * P EA C := by
        dsimp only [KASum]; rw [Nat.add_mul, Nat.add_mul]; omega
      have hsub : KASum * P EA C ≤ (d + 1) * (KASum + 1) * P EA C :=
        Nat.mul_le_mul_right _
          ((Nat.le_succ KASum).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d)))
      dsimp only [KAAll]; rw [Nat.add_mul, Nat.add_mul]; omega
  -- Stage D: compose with `finalize` and match `encBasisOut ⟨C.numVars, minorityTruncatedGB⟩`!
  let EF : ℕ := k₀ * (d + 1)
  have hEF_ge : EP + EA ≤ EF ∧ dF * (d + 2) ≤ EF := by
    refine ⟨?_, ?_⟩
    · have hbase : 2 * (BΓ * (dP + dIM + dIA + 2)) + 4 * (dGP + dIS + dS) + dM + dA + 8 ≤ k₀ := by
        dsimp only [k₀]; omega
      calc EP + EA
          ≤ (2 * (BΓ * (dP + dIM + dIA + 2)) + 4 * (dGP + dIS + dS) + dM + dA + 8) * (d + 1) := by
            dsimp only [EA, EQ, EM, EP]; ring_nf; omega
        _ ≤ k₀ * (d + 1) := Nat.mul_le_mul_right (d + 1) hbase
    · have hk2 : 2 * dF ≤ k₀ := by dsimp only [k₀]; omega
      calc dF * (d + 2) ≤ (2 * dF) * (d + 1) := by ring_nf; omega
        _ ≤ k₀ * (d + 1) := Nat.mul_le_mul_right (d + 1) hk2
  have hfinal_O : ComputableInO
      (fun C : Instance Γ ↦ (⟨C.numVars, minorityTruncatedGB hΓ d C⟩ :
        Σ n, Finset (MvPolynomial (Fin n) ℚ)))
      (encInstance Γ) encBasisOut (P EF) (P EF) := by
    have hcomp := hfin_O.comp (hprep_B.prod halg_B.snd')
    have hfin_bound : ∀ C,
        P EP C + P EA C +
          ((encPair encPrep encAlg1State (prepRREF C, (algFn C).2)).length + 1) ^ dF ≤
        (2 + (64 + KA + 4) ^ dF) * (P EF C + 1) := fun C ↦ by
      have h1 : P EP C ≤ P EF C := hP_mono (by omega) C
      have h2 : P EA C ≤ P EF C := hP_mono (by omega) C
      have hpl := hprep_len C
      have hal : (encAlg1State (algFn C).2).length ≤ KA * P (d + 1) C := by
        have hs := hstA C (qtsFn C).length le_rfl
        rw [List.take_length] at hs
        exact (length_le_encPair_right encUnary encAlg1State (algFn C)).trans hs
      have hp2 := Nat.mul_le_mul_left 32 (hP_mono (by omega : 2 ≤ d + 2) C)
      have hpd1 := Nat.mul_le_mul_left KA (hP_mono (by omega : d + 1 ≤ d + 2) C)
      have h1' := hP_pos (d + 2) C
      have hpair : (encPair encPrep encAlg1State (prepRREF C, (algFn C).2)).length + 1 ≤
          (64 + KA + 4) * P (d + 2) C := by
        rw [length_encPair, Nat.add_mul, Nat.add_mul]; dsimp only; omega
      have hfin_le : ((encPair encPrep encAlg1State (prepRREF C, (algFn C).2)).length + 1) ^ dF ≤
          (64 + KA + 4) ^ dF * P EF C :=
        (Nat.pow_le_pow_left hpair dF).trans (by
          rw [Nat.mul_pow, hP_pow, mul_comm (d + 2)]
          exact Nat.mul_le_mul_left _ (hP_mono hEF_ge.2 C))
      refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.le_succ _))
      rw [Nat.add_mul]; omega
    refine (hcomp.mono (2 + (64 + KA + 4) ^ dF) hfin_bound hfin_bound).of_enc_eq fun C ↦ ?_
    change encBasisOut ⟨C.numVars, minorityTruncatedGB hΓ d C⟩ =
      encPair encUnary (encList encRawPoly) (finalize (prepRREF C, (algFn C).2))
    set n := C.numVars
    dsimp only [algFn]
    rw [hqts_eq C]
    dsimp only [finalize, prepRREF]
    rw [minorityTruncatedGB_eq_toFinset, minorityRawGB_eq_fromMonoms,
      minorityRawGBFromMonoms_eq_match]
    have hri : (instanceToRaw Γ C).1 = n := rfl
    simp only [hri]
    change encBasisOut ⟨n, _⟩ = _
    cases heq : gf2RREFPivots n (compileMinorityEqs templates (instanceToRaw Γ C)) with
    | none =>
      simp only [encBasisOut_apply, encSigma_apply, encPair_apply]
      congr 1
      have hwf1 : ∀ g ∈ ([[([], 1)]] : List RawPoly), RawPoly.WF n g := fun g hg ↦ by
        rw [List.mem_singleton.1 hg]
        exact ⟨fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact ⟨RawMonom.wf_nil n,
          one_ne_zero⟩, List.pairwise_singleton _ _⟩
      rw [encPolyBasis_of_wf hwf1]
      rfl
    | some ps =>
      simp only [encBasisOut_apply, encSigma_apply, encPair_apply]
      have hlen_map : ((enumMonomsPosUpTo n d).map fun q ↦
          (q, subseqTerms n (pivotsToVarExpr n ps) q)).length =
          (enumMonomsPosUpTo n d).length := List.length_map _
      have hfeq := hfold_alg_eq C heq (enumMonomsPosUpTo n d).length le_rfl
      rw [← hlen_map, List.take_length, hlen_map, List.take_length] at hfeq
      rw [hfeq]
      dsimp only
      congr 1
      set G2 := (runAlg1OnMonoms n (pivotsToVarExpr n ps) (enumMonomsPosUpTo n d)).1
      obtain ⟨_, _, _, _, _, _, _, hG2, _, _, _, _⟩ :=
        runAlg1_prefix_invariant C heq d _ (List.prefix_refl _)
      have hG2_wf : ∀ g ∈ G2, RawPoly.WF n g := fun g hg ↦ (hG2 g hg).1.wf
      have hset_eq : ((canonRawBasis G2).map (rawToMvPoly n)).toFinset =
          (G2.map (rawToMvPoly n)).toFinset := by
        ext p
        simp only [List.mem_toFinset, List.mem_map, mem_canonRawBasis_iff]
      rw [hset_eq, encPolyBasis_of_wf hG2_wf]
  obtain ⟨c_d, hts, _⟩ := hfinal_O
  have hts' : ComputableInTimeAndSpace
      (fun C : Instance Γ ↦ (⟨C.numVars, minorityTruncatedGB hΓ d C⟩ :
        Σ n, Finset (MvPolynomial (Fin n) ℚ)))
      (encInstance Γ) encBasisOut
      (fun C ↦ (2 * c_d) * (C.numVars + 1) ^ EF)
      (fun C ↦ (2 * c_d) * (C.numVars + 1) ^ EF) :=
    hts.mono (fun C ↦ by have := hP_pos EF C; dsimp [P] at this ⊢; nlinarith)
      (fun C ↦ by have := hP_pos EF C; dsimp [P] at this ⊢; nlinarith)
  have hpt : ComputableInPolyTime
      (fun C : Instance Γ ↦ (⟨C.numVars, minorityTruncatedGB hΓ d C⟩ :
        Σ n, Finset (MvPolynomial (Fin n) ℚ)))
      (encInstance Γ) encBasisOut :=
    ⟨fun L ↦ (2 * c_d) * (L + 1) ^ EF, fun L ↦ (2 * c_d) * (L + 1) ^ EF,
      by fun_prop, by fun_prop,
      hts'.mono
        (fun C ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (hn_le_enc C) 1) EF))
        (fun C ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (hn_le_enc C) 1) EF))⟩
  exact ⟨⟨2 * c_d, hts'⟩, hpt,
    minorityTruncatedGB_isTruncatedReducedGroebnerBasis hΓ d⟩

/-- **Theorem 3.7** (`thm:correctness_algorithm`, `main.tex:797–800`):
For every Boolean minority-closed language `Γ` and every fixed `d : ℕ`, the conversion algorithm
(Algorithm 1, `minorityTruncatedGB hΓ d`) terminates, outputs the unique `d`-truncated reduced
monic `degLex` Gröbner basis of `I_C`, and is computable in polynomial time (`n^{O(d)}`) on a
deterministic multi-tape Turing machine. -/
theorem thm_correctness_algorithm {Γ : Language booleanDomain} (hΓ : Γ.IsMinorityClosed)
    (d : ℕ) :
    (∀ C : Instance Γ,
      IsTruncatedReducedGroebnerBasis _root_.MonomialOrder.degLex d
        (minorityTruncatedGB hΓ d C : Set (MvPolynomial (Fin C.numVars) ℚ))
        C.combinatorialIdeal) ∧
    ComputableInPolyTime
      (fun C : Instance Γ ↦ (⟨C.numVars, minorityTruncatedGB hΓ d C⟩ :
        Σ n, Finset (MvPolynomial (Fin n) ℚ)))
      (encInstance Γ) encBasisOut := by
  obtain ⟨_, hd⟩ := thm_MainTheorem hΓ
  exact ⟨(hd d).2.2, (hd d).2.1⟩

end MinorityGBMainTheorems

end Papers.arxiv_2410_22102
