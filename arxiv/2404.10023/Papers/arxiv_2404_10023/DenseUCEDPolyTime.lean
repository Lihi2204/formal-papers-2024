module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.DenseUCEDComb
public import Papers.arxiv_2404_10023.UCEDFPTMain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Primitives for the Dense `UCED` Solver (`arXiv:2404.10023`, §5.4)

This module defines the executable state machine (`denseInit`, `denseSteps`, `denseTest`,
`denseStep`, `denseDecider`), rational density checker (`isEverywhereDenseRatBool`), and proves
multi-tape Turing machine polynomial-time computability (`ComputableInPolyTime`) for every
primitive and single transition step of the subexponential dense `UCED` solver.
-/

public section

namespace Papers.arxiv_2404_10023

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity SimpleGraph

/-! ### Section 1: Executable Definitions & Helper Identities -/

/-- Executable check that `G` is everywhere-`(p / q)`-dense:
for every vertex `v ∈ (normalizeGraph G).vertices`, `p * n ≤ q * deg(v)`. -/
@[expose] def isEverywhereDenseRatBool (p q : ℕ) (G : Graph) : Bool :=
  let G₀ := normalizeGraph G
  let n := G₀.vertices.length
  G₀.vertices.all fun v => decide (p * n ≤ q * degreeNat G₀ v)

/-- Graph isomorphisms preserve everywhere-`α`-density. -/
theorem isEverywhereAlphaDense_of_iso {V W : Type*} [Fintype V]
    [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {α : ℝ}
    (e : G ≃g H) (hG : IsEverywhereAlphaDense G α) :
    IsEverywhereAlphaDense H α := by
  intro w
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv.symm
  have hdeg : H.degree w = G.degree (e.symm w) := by
    have h1 := SimpleGraph.Iso.degree_eq e (e.symm w)
    rw [e.apply_symm_apply] at h1
    exact h1
  rw [hcard, hdeg]
  exact hG (e.symm w)

theorem isEverywhereDenseRatBool_eq_true_iff {p q : ℕ} (hq : 0 < q) (G : Graph) :
    isEverywhereDenseRatBool p q G = true ↔ IsEverywhereAlphaDense G.induced ((p : ℝ) / q) := by
  let G₀ := normalizeGraph G
  have hiso : G₀.induced ≃g G.induced := normalizeGraphIso G
  have hiff_iso : IsEverywhereAlphaDense G₀.induced ((p : ℝ) / q) ↔
      IsEverywhereAlphaDense G.induced ((p : ℝ) / q) :=
    ⟨isEverywhereAlphaDense_of_iso hiso, isEverywhereAlphaDense_of_iso hiso.symm⟩
  rw [← hiff_iso]
  have hnd : G₀.vertices.Nodup := by rw [normalizeGraph_vertices]; exact List.nodup_range
  have hcard : Fintype.card {v // v ∈ G₀.vertices} = G₀.vertices.length :=
    card_vertices_eq_length hnd
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  unfold isEverywhereDenseRatBool
  dsimp only
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h v
    have hnat : p * G₀.vertices.length ≤ q * G₀.induced.degree v := by
      have hv := h v.1 v.2
      rwa [degreeNat_eq_degree G₀ v] at hv
    have hreal : (p : ℝ) * (G₀.vertices.length : ℝ) ≤ (q : ℝ) * (G₀.induced.degree v : ℝ) := by
      exact_mod_cast hnat
    rw [hcard, div_mul_eq_mul_div, div_le_iff₀ hqpos]
    linarith
  · intro h v hv
    let vv : {w // w ∈ G₀.vertices} := ⟨v, hv⟩
    have hreal := h vv
    rw [hcard, div_mul_eq_mul_div, div_le_iff₀ hqpos] at hreal
    have hnat : p * G₀.vertices.length ≤ q * G₀.induced.degree vv := by
      exact_mod_cast (show (p : ℝ) * (G₀.vertices.length : ℝ) ≤
        (q : ℝ) * (G₀.induced.degree vv : ℝ) by linarith)
    rwa [degreeNat_eq_degree G₀ vv]

/-- Unary-friendly `Nat.sqrt k + 1`: number of `r ∈ {0, ..., k}` with `r * r ≤ k`. -/
@[expose] def sqrtPlusOne (k : ℕ) : ℕ :=
  ((List.range (k + 1)).filter fun r => decide (r * r ≤ k)).length

theorem sqrtPlusOne_eq (k : ℕ) : sqrtPlusOne k = Nat.sqrt k + 1 := by
  unfold sqrtPlusOne
  have hnd : ((List.range (k + 1)).filter fun r => decide (r * r ≤ k)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : ((List.range (k + 1)).filter fun r => decide (r * r ≤ k)).toFinset =
      Finset.range (Nat.sqrt k + 1) := by
    ext r
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range]
    constructor
    · intro ⟨_, hr2⟩
      have := Nat.le_sqrt.mpr hr2
      omega
    · intro hr
      have hrle : r ≤ Nat.sqrt k := by omega
      have hsq : Nat.sqrt k ≤ k := Nat.sqrt_le_self k
      exact ⟨by omega, Nat.le_sqrt.mp hrle⟩
  rw [heq, Finset.card_range]

/-- Clamp a binary natural `val` to unary bounded by `bound`: equals `min bound val`. -/
@[expose] def clampUnary (bound val : ℕ) : ℕ :=
  ((List.range bound).filter fun i => decide (i < val)).length

theorem clampUnary_eq_min (bound val : ℕ) : clampUnary bound val = min bound val := by
  unfold clampUnary
  have hnd : ((List.range bound).filter fun i => decide (i < val)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : ((List.range bound).filter fun i => decide (i < val)).toFinset =
      Finset.range (min bound val) := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range, lt_min_iff]
  rw [heq, Finset.card_range]

/-- State of the deterministic subexponential dense `UCED` solver:
`(((G₀, kU), (s, block)), (t, found))`. -/
abbrev DenseState := (((Graph × ℕ) × (ℕ × ℕ)) × (ℕ × Bool))

/-- Encoding for `DenseState`: `G₀` (`encGraph`), `kU` (`encUnary`), `s` (`encUnary`),
`block` (`encNat`), `t` (`encNat`), `found` (`encBool`). -/
@[expose] def encDenseState : DenseState ↪ List Bool :=
  encPair
    (encPair (encPair encGraph encUnary) (encPair encUnary encNat))
    (encPair encNat encBool)

/-- Initial state for the `q`-parameterized dense `UCED` solver. -/
@[expose] def denseInit (q : ℕ) (x : Graph × ℕ) : DenseState :=
  let G₀ := normalizeGraph x.1
  if edgeCountNat G₀ ≤ x.2 then
    (((G₀, 0), (1, 1)), (0, true))
  else
    let kU := clampedBudget G₀ x.2
    let s := sqrtPlusOne kU
    (((G₀, kU), (s, (2 * q) ^ (2 * s))), (0, false))

/-- Total iteration budget for the `q`-parameterized dense `UCED` solver. -/
@[expose] def denseSteps (q : ℕ) (x : Graph × ℕ) : ℕ :=
  let G₀ := normalizeGraph x.1
  let n := G₀.vertices.length
  if edgeCountNat G₀ ≤ x.2 then 0
  else
    let kU := clampedBudget G₀ x.2
    let s := sqrtPlusOne kU
    if n < 7 * q * s then
      if n == 0 then 1 else n ^ n
    else
      n * (2 * q) ^ (2 * s)

/-- Single candidate-evaluation step of the `q`-parameterized dense `UCED` solver. -/
@[expose] def denseTest (q : ℕ) (st : DenseState) : Bool :=
  let G₀ := st.1.1.1
  let kU := st.1.1.2
  let s := st.1.2.1
  let block := st.1.2.2
  let t := st.2.1
  let n := G₀.vertices.length
  if n < 7 * q * s then
    checkColoringList G₀ kU (decodeDigits n n t)
  else
    let c := clampUnary n (t / block + 1)
    let idx := t % block
    checkLargeCandidate G₀ kU c s idx

/-- One transition step of the `q`-parameterized dense `UCED` solver. -/
@[expose] def denseStep (q : ℕ) (st : DenseState) : DenseState :=
  if st.2.2 = true then st
  else (st.1, (st.2.1 + 1, denseTest q st))

/-- Deterministic `q`-parameterized dense `UCED` decider. -/
@[expose] def denseDecider (q : ℕ) (x : Graph × ℕ) : Bool :=
  ((denseStep q)^[denseSteps q x] (denseInit q x)).2.2

theorem encDenseState_def :
    encDenseState =
      encPair
        (encPair (encPair encGraph encUnary) (encPair encUnary encNat))
        (encPair encNat encBool) := rfl

theorem denseInit_def (q : ℕ) (x : Graph × ℕ) :
    denseInit q x =
      (let G₀ := normalizeGraph x.1
       if edgeCountNat G₀ ≤ x.2 then
         (((G₀, 0), (1, 1)), (0, true))
       else
         let kU := clampedBudget G₀ x.2
         let s := sqrtPlusOne kU
         (((G₀, kU), (s, (2 * q) ^ (2 * s))), (0, false))) := rfl

theorem denseSteps_def (q : ℕ) (x : Graph × ℕ) :
    denseSteps q x =
      (let G₀ := normalizeGraph x.1
       let n := G₀.vertices.length
       if edgeCountNat G₀ ≤ x.2 then 0
       else
         let kU := clampedBudget G₀ x.2
         let s := sqrtPlusOne kU
         if n < 7 * q * s then
           if n == 0 then 1 else n ^ n
         else
           n * (2 * q) ^ (2 * s)) := rfl

theorem denseTest_def (q : ℕ) (st : DenseState) :
    denseTest q st =
      (let G₀ := st.1.1.1
       let kU := st.1.1.2
       let s := st.1.2.1
       let block := st.1.2.2
       let t := st.2.1
       let n := G₀.vertices.length
       if n < 7 * q * s then
         checkColoringList G₀ kU (decodeDigits n n t)
       else
         let c := clampUnary n (t / block + 1)
         let idx := t % block
         checkLargeCandidate G₀ kU c s idx) := rfl

theorem denseStep_def (q : ℕ) (st : DenseState) :
    denseStep q st =
      (if st.2.2 = true then st
       else (st.1, (st.2.1 + 1, denseTest q st))) := rfl

theorem denseDecider_def (q : ℕ) (x : Graph × ℕ) :
    denseDecider q x = ((denseStep q)^[denseSteps q x] (denseInit q x)).2.2 := rfl

/-! ### Section 2: Polynomial-Time Proofs for All Primitives and One Step -/

private theorem cpt_unary_dvd {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x => decide (f x ∣ g x)) enc encBool :=
  (ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_mod' hg hf) (const 0)).of_enc_eq
    fun x => congrArg encBool <| by
      by_cases h : f x ∣ g x
      · simp [h, Nat.dvd_iff_mod_eq_zero.mp h]
      · have hne : g x % f x ≠ 0 := fun hm => h (Nat.dvd_iff_mod_eq_zero.mpr hm)
        simp [h, hne]

theorem computableInPolyTime_isEverywhereDenseRatBool (p q : ℕ) :
    ComputableInPolyTime (fun x : Graph × ℕ => isEverywhereDenseRatBool p q x.1)
      encGraphParam encBool := by
  have hG₀ : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph :=
    computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hV : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices)
      encGraphParam (encList encNat) :=
    (by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG₀
  have hpred : ComputableInPolyTime
      (fun r : (Graph × ℕ) × ℕ =>
        decide (p * (normalizeGraph r.1.1).vertices.length ≤
          q * degreeNat (normalizeGraph r.1.1) r.2))
      (encPair encGraphParam encNat) encBool := by
    have hG₀' := hG₀.comp (fst encGraphParam encNat)
    have hn' : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ =>
        (normalizeGraph r.1.1).vertices.length)
        (encPair encGraphParam encNat) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp (hV.comp (fst encGraphParam encNat))
    have hdeg' : ComputableInPolyTime (fun r : (Graph × ℕ) × ℕ =>
        degreeNat (normalizeGraph r.1.1) r.2)
        (encPair encGraphParam encNat) encUnary :=
      computableInPolyTime_degreeNat.comp (hG₀'.prod (snd encGraphParam encNat))
    exact ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.unary_mul' (const p) hn')
      (ComputableInPolyTime.unary_mul' (const q) hdeg')
  exact (ComputableInPolyTime.allWithInput hV hpred).of_enc_eq fun x => congrArg encBool rfl

private theorem cpt_sqrtPlusOne :
    ComputableInPolyTime sqrtPlusOne encUnary encUnary := by
  unfold sqrtPlusOne
  have hr : ComputableInPolyTime (fun k : ℕ => List.range (k + 1)) encUnary (encList encUnary) := by
    have hk1 : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary :=
      ComputableInPolyTime.unary_add' id' (const 1)
    polytime
  have hpred : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 * p.2 ≤ p.1))
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.unary_mul' (snd encUnary encUnary) (snd encUnary encUnary))
      (fst encUnary encUnary)
  exact (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hr hpred)

private theorem cpt_clampUnary :
    ComputableInPolyTime (fun p : ℕ × ℕ => clampUnary p.1 p.2)
      (encPair encUnary encNat) encUnary := by
  unfold clampUnary
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1)
      (encPair encUnary encNat) (encList encUnary) := by
    have hb : ComputableInPolyTime (fun p : ℕ × ℕ => p.1)
        (encPair encUnary encNat) encUnary := fst encUnary encNat
    polytime
  have hlt : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 < q.2))
      (encPair encNat encNat) encBool := by polytime
  have hpred : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => decide (q.2 < q.1.2))
      (encPair (encPair encUnary encNat) encUnary) encBool :=
    hlt.comp ((unary_to_binary.comp (snd (encPair encUnary encNat) encUnary)).prod
      ((snd encUnary encNat).comp (fst (encPair encUnary encNat) encUnary)))
  exact (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hr hpred)

private theorem cpt_clampedBudget_dense :
    ComputableInPolyTime (fun x : Graph × ℕ => clampedBudget (normalizeGraph x.1) x.2)
      encGraphParam encUnary := by
  have hG₀ : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph :=
    computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hm : ComputableInPolyTime (fun x : Graph × ℕ => edgeCountNat (normalizeGraph x.1))
      encGraphParam encUnary :=
    computableInPolyTime_edgeCountNat.comp hG₀
  have hrange : ComputableInPolyTime
      (fun x : Graph × ℕ => List.range (edgeCountNat (normalizeGraph x.1)))
      encGraphParam (encList encUnary) := by polytime
  have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (encPair encNat encNat) encBool := by polytime
  have hpred : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => decide (p.2 < p.1.2))
      (encPair encGraphParam encUnary) encBool :=
    hlt.comp ((unary_to_binary.comp (snd encGraphParam encUnary)).prod
      ((snd encGraph encNat).comp (fst encGraphParam encUnary)))
  exact (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hrange hpred)

theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  exact Nat.size_le_size h

private theorem cpt_decodeDigits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decodeDigits p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encUnary) encNat) (encList encNat) := by
  let eIn := encPair (encPair encNat encUnary) encNat
  let eSt := encPair encNat (encPair encNat (encList encNat))
  let stepFn : ℕ × (ℕ × List ℕ) → ℕ × (ℕ × List ℕ) :=
    fun s => (s.1, decodeDigitsStep s.1 s.2)
  have hstep : ComputableInPolyTime stepFn eSt eSt := by
    have hb : ComputableInPolyTime (fun s : ℕ × (ℕ × List ℕ) => s.1) eSt encNat :=
      fst encNat (encPair encNat (encList encNat))
    have hq : ComputableInPolyTime (fun s : ℕ × (ℕ × List ℕ) => s.2.1) eSt encNat :=
      (fst encNat (encList encNat)).comp (snd encNat (encPair encNat (encList encNat)))
    have hacc : ComputableInPolyTime (fun s : ℕ × (ℕ × List ℕ) => s.2.2) eSt (encList encNat) :=
      (snd encNat (encList encNat)).comp (snd encNat (encPair encNat (encList encNat)))
    have hdiv := ComputableInPolyTime.binary_div' hq hb
    have hmod := ComputableInPolyTime.binary_mod' hq hb
    have hcons := (ComputableInPolyTime.cons encNat).comp (hmod.prod hacc)
    exact hb.prod (hdiv.prod hcons)
  have hlen : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (snd encNat encUnary).comp (fst (encPair encNat encUnary) encNat)
  have hinit : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, (p.2, ([] : List ℕ))))
      eIn eSt :=
    ((fst encNat encUnary).comp (fst (encPair encNat encUnary) encNat)).prod
      ((snd (encPair encNat encUnary) encNat).prod (const ([] : List ℕ)))
  have hpoly : PolyBounded (fun p : (ℕ × ℕ) × ℕ => (eIn p).length)
      (fun p : (ℕ × ℕ) × ℕ => 32 * ((eIn p).length + 2) * ((eIn p).length + 2)) :=
    ((PolyBounded.const 32).mul (PolyBounded.self.add (PolyBounded.const 2))).mul
      (PolyBounded.self.add (PolyBounded.const 2))
  have hiter : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => stepFn^[p.1.2] (p.1.1, (p.2, ([] : List ℕ)))) eIn eSt :=
    (ComputableInPolyTime.iterate_spec hlen hinit hstep
      (fun p t st =>
        st.1 = p.1.1 ∧ st.2.1 ≤ p.2 ∧ st.2.2.length = t ∧ ∀ d ∈ st.2.2, d ≤ p.2)
      (fun p => ⟨rfl, le_rfl, rfl, fun _ h => absurd h List.not_mem_nil⟩)
      (fun p t st _ ⟨hb, hq, htl, hds⟩ => by
        refine ⟨hb, le_trans (Nat.div_le_self _ _) hq,
          by simp [stepFn, decodeDigitsStep_def, htl], ?_⟩
        intro d hd
        simp only [stepFn, decodeDigitsStep_def, List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact le_trans (Nat.mod_le _ _) hq
        · exact hds d hd')
      hpoly
      (fun p t st htp ⟨hb, hq, htl, hds⟩ => by
        have hlen_in : (eIn p).length = 2 * (encPair encNat encUnary p.1).length +
            1 + (encNat p.2).length := by
          simp only [eIn, length_encPair]
        have hlen_p1 : (encPair encNat encUnary p.1).length =
            2 * (encNat p.1.1).length + 1 + p.1.2 := by
          simp only [length_encPair]
          rw [show (encUnary p.1.2).length = p.1.2 from List.length_replicate]
        have hb_len : (encNat st.1).length ≤ (eIn p).length := by rw [hb]; omega
        have hidx_len : (encNat p.2).length ≤ (eIn p).length := by omega
        have hq_len : (encNat st.2.1).length ≤ (eIn p).length :=
          le_trans (length_encNat_le_of_le hq) hidx_len
        have ht_le : t ≤ (eIn p).length := by omega
        have hlist_len : (encList encNat st.2.2).length ≤
            (eIn p).length * (2 * (eIn p).length + 1) := by
          have h1 := length_encList_le encNat st.2.2 (b := (eIn p).length)
            fun d hd => le_trans (length_encNat_le_of_le (hds d hd)) hidx_len
          rw [htl] at h1
          exact le_trans h1 (Nat.mul_le_mul_right _ ht_le)
        simp only [eSt, length_encPair]
        nlinarith)).1
  have hstep_eq : ∀ (b len idx : ℕ),
      (stepFn^[len] (b, (idx, []))).2.2 = decodeDigits b len idx := by
    intro b len idx
    have haux : ∀ (m : ℕ) (q : ℕ) (acc : List ℕ),
        stepFn^[m] (b, (q, acc)) = (b, (decodeDigitsStep b)^[m] (q, acc)) := by
      intro m
      induction m with
      | zero => intro q acc; rfl
      | succ m ih =>
        intro q acc
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    rw [haux]
    rfl
  exact ((snd encNat (encList encNat)).comp
    ((snd encNat (encPair encNat (encList encNat))).comp hiter)).of_enc_eq fun p =>
      congrArg (encList encNat) (hstep_eq p.1.1 p.1.2 p.2).symm

private theorem cpt_checkColoringList :
    ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => checkColoringList p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) encBool := by
  let eIn := encPair (encPair encGraph encUnary) (encList encNat)
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.1.1) eIn encGraph :=
    (fst encGraph encUnary).comp (fst (encPair encGraph encUnary) (encList encNat))
  have hk : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.1.2) eIn encUnary :=
    (snd encGraph encUnary).comp (fst (encPair encGraph encUnary) (encList encNat))
  have hcols : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.2) eIn (encList encNat) :=
    snd (encPair encGraph encUnary) (encList encNat)
  have hV : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.1.1.vertices)
      eIn (encList encNat) :=
    (by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG
  have hn : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.1.1.vertices.length)
      eIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hrange : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      List.range p.1.1.vertices.length) eIn (encList encUnary) := by polytime
  have hc0 : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ => p.2.getD 0 0) eIn encNat :=
    ComputableInPolyTime.listGetDWithInput hcols (const (encOut := encUnary) 0) 0
  have hc : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      ((List.range p.1.1.vertices.length).filter fun i => p.2.getD i 0 == p.2.getD 0 0).length)
      eIn encUnary := by
    refine (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput hrange ?_)
    have hp := fst eIn encUnary
    have hi := snd eIn encUnary
    exact ComputableInPolyTime.beq
      (ComputableInPolyTime.listGetDWithInput (hcols.comp hp) hi 0)
      (hc0.comp hp)
  have hclen :=
    ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp hcols) hn
  have hc1 := ComputableInPolyTime.unary_le' (const 1) hc
  have hcdvd := cpt_unary_dvd hc hn
  have hsizes : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      (List.range p.1.1.vertices.length).all fun i =>
        ((List.range p.1.1.vertices.length).filter fun j =>
          p.2.getD j 0 == p.2.getD i 0).length ==
        ((List.range p.1.1.vertices.length).filter fun j =>
          p.2.getD j 0 == p.2.getD 0 0).length) eIn encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hp := fst eIn encUnary
    have hi := snd eIn encUnary
    have hcnt : ComputableInPolyTime (fun q : ((Graph × ℕ) × List ℕ) × ℕ =>
        ((List.range q.1.1.1.vertices.length).filter fun j =>
          q.1.2.getD j 0 == q.1.2.getD q.2 0).length) (encPair eIn encUnary) encUnary := by
      refine (ComputableInPolyTime.length_list encUnary).comp
        (ComputableInPolyTime.filterWithInput (hrange.comp hp) ?_)
      have hq := fst (encPair eIn encUnary) encUnary
      have hj := snd (encPair eIn encUnary) encUnary
      exact ComputableInPolyTime.beq
        (ComputableInPolyTime.listGetDWithInput (hcols.comp (hp.comp hq)) hj 0)
        (ComputableInPolyTime.listGetDWithInput (hcols.comp (hp.comp hq)) (hi.comp hq) 0)
    exact ComputableInPolyTime.unary_beq hcnt (hc.comp hp)
  have hadj : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      (List.range p.1.1.vertices.length).all fun i =>
        (List.range p.1.1.vertices.length).all fun j =>
          (i == j) || (p.2.getD i 0 != p.2.getD j 0) || p.1.1.adjBool i j) eIn encBool := by
    refine ComputableInPolyTime.allWithInput hrange ?_
    refine ComputableInPolyTime.allWithInput (hrange.comp (fst eIn encUnary)) ?_
    have hq := fst (encPair eIn encUnary) encUnary
    have hp := (fst eIn encUnary).comp hq
    have hi := (snd eIn encUnary).comp hq
    have hj := snd (encPair eIn encUnary) encUnary
    have hci := ComputableInPolyTime.listGetDWithInput (hcols.comp hp) hi 0
    have hcj := ComputableInPolyTime.listGetDWithInput (hcols.comp hp) hj 0
    exact bool_or.comp
      ((bool_or.comp
        ((ComputableInPolyTime.unary_beq hi hj).prod (ComputableInPolyTime.bne hci hcj))).prod
        (Graph.computableInPolyTime_adjBool_comp (hG.comp hp)
          (unary_to_binary.comp hi) (unary_to_binary.comp hj)))
  have hcost : ComputableInPolyTime (fun p : (Graph × ℕ) × List ℕ =>
      let n := p.1.1.vertices.length
      let c := ((List.range n).filter fun i => p.2.getD i 0 == p.2.getD 0 0).length
      decide (edgeCountNat p.1.1 - (n / c) * (c * (c - 1) / 2) ≤ p.1.2)) eIn encBool := by
    have hm := computableInPolyTime_edgeCountNat.comp hG
    have hnc := ComputableInPolyTime.unary_div' hn hc
    have hcc := ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_mul' hc (ComputableInPolyTime.unary_sub' hc (const 1)))
      (const 2)
    have hprod := ComputableInPolyTime.unary_mul' hnc hcc
    exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.unary_sub' hm hprod) hk
  have hbody :=
    bool_and.comp
      ((bool_and.comp
        ((bool_and.comp
          ((bool_and.comp
            ((bool_and.comp (hclen.prod hc1)).prod hcdvd)).prod hsizes)).prod hadj)).prod hcost)
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hn (const 0))
    (const true) hbody).of_enc_eq fun p => congrArg encBool rfl

private theorem cpt_denseLowVerts :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => denseLowVerts p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := by
  let eIn := encPair (encPair encGraph encUnary) encUnary
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1) eIn encGraph :=
    (fst encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary)
  have hc : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (snd encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary)
  have hs : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.2) eIn encUnary :=
    snd (encPair encGraph encUnary) encUnary
  have hV : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.vertices) eIn (encList encNat) :=
    (by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG
  refine ComputableInPolyTime.filterWithInput hV ?_
  have hp := fst eIn encNat
  have hv := snd eIn encNat
  exact ComputableInPolyTime.unary_lt'
    (computableInPolyTime_degreeNat.comp ((hG.comp hp).prod hv))
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_sub' (hc.comp hp) (const 1)) (hs.comp hp))

private theorem cpt_denseHighVerts :
    ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => denseHighVerts p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := by
  let eIn := encPair (encPair encGraph encUnary) encUnary
  have hG : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1) eIn encGraph :=
    (fst encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary)
  have hc : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (snd encGraph encUnary).comp (fst (encPair encGraph encUnary) encUnary)
  have hs : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.2) eIn encUnary :=
    snd (encPair encGraph encUnary) encUnary
  have hV : ComputableInPolyTime (fun p : (Graph × ℕ) × ℕ => p.1.1.vertices) eIn (encList encNat) :=
    (by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG
  refine ComputableInPolyTime.filterWithInput hV ?_
  have hp := fst eIn encNat
  have hv := snd eIn encNat
  exact ComputableInPolyTime.unary_le'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_sub' (hc.comp hp) (const 1)) (hs.comp hp))
    (computableInPolyTime_degreeNat.comp ((hG.comp hp).prod hv))

private theorem cpt_denseSameClique :
    ComputableInPolyTime
      (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        denseSameClique p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encNat) encNat)
      encBool := by
  let eIn := encPair (encPair (encPair (encPair encGraph (encList encNat)) encUnary) encNat) encNat
  have hG : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1)
      eIn encGraph := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hW : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
      eIn (encList encNat) := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hs : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
      eIn encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hu : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
      eIn encNat := (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => p.2)
      eIn encNat := snd _ _
  have hcnt : ComputableInPolyTime (fun p : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
      (p.1.1.1.2.filter fun w => p.1.1.1.1.adjBool p.1.2 w && p.1.1.1.1.adjBool p.2 w).length)
      eIn encUnary := by
    refine (ComputableInPolyTime.length_list encNat).comp
      (ComputableInPolyTime.filterWithInput hW ?_)
    have hp := fst eIn encNat
    have hw := snd eIn encNat
    exact bool_and.comp
      ((Graph.computableInPolyTime_adjBool_comp (hG.comp hp) (hu.comp hp) hw).prod
       (Graph.computableInPolyTime_adjBool_comp (hG.comp hp) (hv.comp hp) hw))
  exact bool_or.comp
    ((ComputableInPolyTime.beq hu hv).prod
     (ComputableInPolyTime.unary_le' (ComputableInPolyTime.unary_mul' (const 2) hs) hcnt))

private theorem cpt_denseReps :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => denseReps p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) := by
  let eIn := encPair (encPair encGraph (encList encNat)) encUnary
  have hW : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => p.1.2) eIn (encList encNat) :=
    (snd encGraph (encList encNat)).comp (fst (encPair encGraph (encList encNat)) encUnary)
  refine ComputableInPolyTime.filterWithInput hW ?_
  refine ComputableInPolyTime.allWithInput (hW.comp (fst eIn encNat)) ?_
  have hle : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.1 ≤ q.2))
      (encPair encNat encNat) encBool := by polytime
  have hq := fst (encPair eIn encNat) encNat
  have hp := (fst eIn encNat).comp hq
  have hu := (snd eIn encNat).comp hq
  have hw := snd (encPair eIn encNat) encNat
  exact bool_or.comp
    ((bool_not.comp (cpt_denseSameClique.comp ((hp.prod hu).prod hw))).prod
     (hle.comp (hu.prod hw)))

private theorem cpt_buildLargeColoring :
    ComputableInPolyTime
      (fun p : ((Graph × ℕ) × ℕ) × ℕ => buildLargeColoring p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encUnary) encUnary) encNat) (encList encNat) := by
  let eIn := encPair (encPair (encPair encGraph encUnary) encUnary) encNat
  have hG : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.1.1.1) eIn encGraph :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hc : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.1.1.2) eIn encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hs : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.1.2) eIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hidx : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.2) eIn encNat :=
    snd _ _
  have hV : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.1.1.1.vertices)
      eIn (encList encNat) :=
    (by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG
  have hn : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ => p.1.1.1.vertices.length)
      eIn encUnary := (ComputableInPolyTime.length_list encNat).comp hV
  have hd : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ =>
      p.1.1.1.vertices.length / p.1.1.2) eIn encUnary :=
    ComputableInPolyTime.unary_div' hn hc
  have hW : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ =>
      denseLowVerts p.1.1.1 p.1.1.2 p.1.2) eIn (encList encNat) :=
    cpt_denseLowVerts.comp (fst (encPair (encPair encGraph encUnary) encUnary) encNat)
  have hL : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ =>
      denseHighVerts p.1.1.1 p.1.1.2 p.1.2) eIn (encList encNat) :=
    cpt_denseHighVerts.comp (fst (encPair (encPair encGraph encUnary) encUnary) encNat)
  have hreps : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ =>
      denseReps p.1.1.1 (denseLowVerts p.1.1.1 p.1.1.2 p.1.2) p.1.2) eIn (encList encNat) :=
    cpt_denseReps.comp ((hG.prod hW).prod hs)
  have hgDig : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ =>
      decodeDigits (p.1.1.1.vertices.length / p.1.1.2)
        (denseHighVerts p.1.1.1 p.1.1.2 p.1.2).length p.2) eIn (encList encNat) :=
    cpt_decodeDigits.comp
      (((unary_to_binary.comp hd).prod ((ComputableInPolyTime.length_list encNat).comp hL)).prod
        hidx)
  have hrange : ComputableInPolyTime (fun p : ((Graph × ℕ) × ℕ) × ℕ =>
      List.range p.1.1.1.vertices.length) eIn (encList encUnary) := by polytime
  have hmap : ComputableInPolyTime
      (fun p : ((Graph × ℕ) × ℕ) × ℕ =>
        (List.range p.1.1.1.vertices.length).map fun v =>
          if decide (degreeNat p.1.1.1 v < p.1.1.2 - 1 + p.1.2) = true then
            listIndexOf (denseReps p.1.1.1 (denseLowVerts p.1.1.1 p.1.1.2 p.1.2) p.1.2)
              (fun r => denseSameClique p.1.1.1 (denseLowVerts p.1.1.1 p.1.1.2 p.1.2) p.1.2 r v)
          else
            (decodeDigits (p.1.1.1.vertices.length / p.1.1.2)
              (denseHighVerts p.1.1.1 p.1.1.2 p.1.2).length p.2).getD
              (listIndexOf (denseHighVerts p.1.1.1 p.1.1.2 p.1.2) (fun u => u == v)) 0)
      eIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrange ?_
    have hp := fst eIn encUnary
    have hvU := snd eIn encUnary
    have hvB := unary_to_binary.comp hvU
    have hcond := ComputableInPolyTime.unary_lt'
      (computableInPolyTime_degreeNat.comp ((hG.comp hp).prod hvB))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_sub' (hc.comp hp) (const 1)) (hs.comp hp))
    have hrangePT : ComputableInPolyTime List.range encUnary (encList encUnary) := by polytime
    have hrReps : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        List.range (denseReps q.1.1.1.1 (denseLowVerts q.1.1.1.1 q.1.1.1.2 q.1.1.2) q.1.1.2).length)
        (encPair eIn encUnary) (encList encUnary) :=
      hrangePT.comp ((ComputableInPolyTime.length_list encNat).comp (hreps.comp hp))
    have hidxReps : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        listIndexOf (denseReps q.1.1.1.1 (denseLowVerts q.1.1.1.1 q.1.1.1.2 q.1.1.2) q.1.1.2)
          (fun r => denseSameClique q.1.1.1.1
            (denseLowVerts q.1.1.1.1 q.1.1.1.2 q.1.1.2) q.1.1.2 r q.2))
        (encPair eIn encUnary) encUnary := by
      refine (ComputableInPolyTime.headD (encA := encUnary) 0).comp
        (ComputableInPolyTime.filterWithInput hrReps ?_)
      have hq := fst (encPair eIn encUnary) encUnary
      have hi := snd (encPair eIn encUnary) encUnary
      have hri := ComputableInPolyTime.listGetDWithInput (hreps.comp (hp.comp hq)) hi 0
      exact cpt_denseSameClique.comp
        ((((((hG.comp (hp.comp hq)).prod (hW.comp (hp.comp hq))).prod
          (hs.comp (hp.comp hq))).prod hri).prod (hvB.comp hq)))
    have hrL : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        List.range (denseHighVerts q.1.1.1.1 q.1.1.1.2 q.1.1.2).length)
        (encPair eIn encUnary) (encList encUnary) :=
      hrangePT.comp ((ComputableInPolyTime.length_list encNat).comp (hL.comp hp))
    have hidxL : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        listIndexOf (denseHighVerts q.1.1.1.1 q.1.1.1.2 q.1.1.2) (fun u => u == q.2))
        (encPair eIn encUnary) encUnary := by
      refine (ComputableInPolyTime.headD (encA := encUnary) 0).comp
        (ComputableInPolyTime.filterWithInput hrL ?_)
      have hq := fst (encPair eIn encUnary) encUnary
      have hi := snd (encPair eIn encUnary) encUnary
      have hLi := ComputableInPolyTime.listGetDWithInput (hL.comp (hp.comp hq)) hi 0
      exact ComputableInPolyTime.beq hLi (hvB.comp hq)
    have hthen := unary_to_binary.comp hidxReps
    have helse := ComputableInPolyTime.listGetDWithInput (hgDig.comp hp) hidxL 0
    exact ComputableInPolyTime.ite hcond hthen helse
  exact hmap.of_enc_eq fun p => congrArg (encList encNat) <| by
    simp_rw [buildLargeColoring_def]
    refine List.map_congr_left fun v _ => ?_
    by_cases h : degreeNat p.1.1.1 v < p.1.1.2 - 1 + p.1.2
    · simp [h]
    · simp [h]

private theorem cpt_checkLargeCandidate :
    ComputableInPolyTime
      (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        checkLargeCandidate p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encNat)
      encBool := by
  let eIn := encPair (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encNat
  have hG : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1)
      eIn encGraph := (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hk : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2)
      eIn encUnary := (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hc : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2)
      eIn encUnary := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hs : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.2)
      eIn encUnary := (snd _ _).comp (fst _ _)
  have hidx : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => p.2)
      eIn encNat := snd _ _
  have hn : ComputableInPolyTime (fun p : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.vertices.length)
      eIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG)
  have hcols := cpt_buildLargeColoring.comp (((hG.prod hc).prod hs).prod hidx)
  have hchk := cpt_checkColoringList.comp ((hG.prod hk).prod hcols)
  exact bool_and.comp
    ((bool_and.comp ((ComputableInPolyTime.unary_le' (const 1) hc).prod (cpt_unary_dvd hc hn))).prod
     hchk)

theorem computableInPolyTime_denseTest (q : ℕ) :
    ComputableInPolyTime (denseTest q) encDenseState encBool := by
  have hG : ComputableInPolyTime (fun st : DenseState => st.1.1.1) encDenseState encGraph :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hk : ComputableInPolyTime (fun st : DenseState => st.1.1.2) encDenseState encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hs : ComputableInPolyTime (fun st : DenseState => st.1.2.1) encDenseState encUnary :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hblk : ComputableInPolyTime (fun st : DenseState => st.1.2.2) encDenseState encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have ht : ComputableInPolyTime (fun st : DenseState => st.2.1) encDenseState encNat :=
    (fst _ _).comp (snd _ _)
  have hn : ComputableInPolyTime (fun st : DenseState => st.1.1.1.vertices.length)
      encDenseState encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG)
  have hcond := ComputableInPolyTime.unary_lt' hn
    (ComputableInPolyTime.unary_mul' (const (7 * q)) hs)
  have hsmall := cpt_checkColoringList.comp
    ((hG.prod hk).prod (cpt_decodeDigits.comp (((unary_to_binary.comp hn).prod hn).prod ht)))
  have hc := cpt_clampUnary.comp
    (hn.prod (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_div' ht hblk) (const 1)))
  have hidx := ComputableInPolyTime.binary_mod' ht hblk
  have hlarge := cpt_checkLargeCandidate.comp ((((hG.prod hk).prod hc).prod hs).prod hidx)
  exact (ComputableInPolyTime.ite hcond hsmall hlarge).of_enc_eq fun st => congrArg encBool <| by
    unfold denseTest
    by_cases h : st.1.1.1.vertices.length < 7 * q * st.1.2.1
    · simp [h]
    · simp [h]

theorem computableInPolyTime_denseStep (q : ℕ) :
    ComputableInPolyTime (denseStep q) encDenseState encDenseState := by
  have hcfg : ComputableInPolyTime (fun st : DenseState => st.1) encDenseState
      (encPair (encPair encGraph encUnary) (encPair encUnary encNat)) := fst _ _
  have ht : ComputableInPolyTime (fun st : DenseState => st.2.1) encDenseState encNat :=
    (fst _ _).comp (snd _ _)
  have hfound : ComputableInPolyTime (fun st : DenseState => st.2.2) encDenseState encBool :=
    (snd _ _).comp (snd _ _)
  have hnext := hcfg.prod
    ((ComputableInPolyTime.binary_add' ht (const 1)).prod (computableInPolyTime_denseTest q))
  exact (ComputableInPolyTime.ite hfound id' hnext).of_enc_eq fun st =>
    congrArg encDenseState rfl

theorem computableInPolyTime_denseInit (q : ℕ) :
    ComputableInPolyTime (denseInit q) encGraphParam encDenseState := by
  have hG₀ : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph :=
    computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hm : ComputableInPolyTime (fun x : Graph × ℕ => edgeCountNat (normalizeGraph x.1))
      encGraphParam encUnary := computableInPolyTime_edgeCountNat.comp hG₀
  have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encNat encNat) encBool := by polytime
  have hcond := hle.comp ((unary_to_binary.comp hm).prod (snd encGraph encNat))
  have hthen : ComputableInPolyTime
      (fun x : Graph × ℕ => (((normalizeGraph x.1, 0), (1, 1)), (0, true)))
      encGraphParam encDenseState :=
    ((hG₀.prod (const (encOut := encUnary) 0)).prod
      ((const (encOut := encUnary) 1).prod (const (encOut := encNat) 1))).prod
      ((const (encOut := encNat) 0).prod (const (encOut := encBool) true))
  have hkU := cpt_clampedBudget_dense
  have hs := cpt_sqrtPlusOne.comp hkU
  have hblk := ComputableInPolyTime.binary_pow' (const (2 * q))
    (ComputableInPolyTime.unary_mul' (const 2) hs)
  have helse : ComputableInPolyTime
      (fun x : Graph × ℕ =>
        let G₀ := normalizeGraph x.1
        let kU := clampedBudget G₀ x.2
        let s := sqrtPlusOne kU
        (((G₀, kU), (s, (2 * q) ^ (2 * s))), (0, false)))
      encGraphParam encDenseState :=
    ((hG₀.prod hkU).prod (hs.prod hblk)).prod
      ((const (encOut := encNat) 0).prod (const (encOut := encBool) false))
  exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun x =>
    congrArg encDenseState <| by
      unfold denseInit
      dsimp only [Function.comp_apply]
      by_cases h : edgeCountNat (normalizeGraph x.1) ≤ x.2
      · simp [h]
      · simp [h]

theorem computableInPolyTime_denseSteps (q : ℕ) :
    ComputableInPolyTime (denseSteps q) encGraphParam encNat := by
  have hG₀ : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph :=
    computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hm : ComputableInPolyTime (fun x : Graph × ℕ => edgeCountNat (normalizeGraph x.1))
      encGraphParam encUnary := computableInPolyTime_edgeCountNat.comp hG₀
  have hn : ComputableInPolyTime (fun x : Graph × ℕ => (normalizeGraph x.1).vertices.length)
      encGraphParam encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      ((by fun_prop : ComputableInPolyTime Graph.vertices encGraph (encList encNat)).comp hG₀)
  have hle : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encPair encNat encNat) encBool := by polytime
  have hcond := hle.comp ((unary_to_binary.comp hm).prod (snd encGraph encNat))
  have hkU := cpt_clampedBudget_dense
  have hs := cpt_sqrtPlusOne.comp hkU
  have hsmallCond := ComputableInPolyTime.unary_lt' hn
    (ComputableInPolyTime.unary_mul' (const (7 * q)) hs)
  have hnn := ComputableInPolyTime.binary_pow' (unary_to_binary.comp hn) hn
  have hsmallBranch := ComputableInPolyTime.ite
    (ComputableInPolyTime.unary_beq hn (const 0)) (const 1) hnn
  have hblk := ComputableInPolyTime.binary_pow' (const (2 * q))
    (ComputableInPolyTime.unary_mul' (const 2) hs)
  have hlargeBranch := ComputableInPolyTime.binary_mul' (unary_to_binary.comp hn) hblk
  have helse := ComputableInPolyTime.ite hsmallCond hsmallBranch hlargeBranch
  exact (ComputableInPolyTime.ite hcond (const 0) helse).of_enc_eq fun x =>
    congrArg encNat <| by
      unfold denseSteps
      dsimp only [Function.comp_apply]
      by_cases h1 : edgeCountNat (normalizeGraph x.1) ≤ x.2
      · simp [h1]
      · have h1' : ¬ (decide (edgeCountNat (normalizeGraph x.1) ≤ x.2) = true) := by simp [h1]
        rw [ite_eq_right h1, ite_eq_right h1']
        by_cases h2 : (normalizeGraph x.1).vertices.length <
            7 * q * sqrtPlusOne (clampedBudget (normalizeGraph x.1) x.2)
        · have h2' : decide ((normalizeGraph x.1).vertices.length <
              7 * q * sqrtPlusOne (clampedBudget (normalizeGraph x.1) x.2)) = true := by simp [h2]
          rw [ite_eq_left h2, ite_eq_left h2']
        · have h2' : ¬ (decide ((normalizeGraph x.1).vertices.length <
              7 * q * sqrtPlusOne (clampedBudget (normalizeGraph x.1) x.2)) = true) := by simp [h2]
          rw [ite_eq_right h2, ite_eq_right h2']

end Papers.arxiv_2404_10023
