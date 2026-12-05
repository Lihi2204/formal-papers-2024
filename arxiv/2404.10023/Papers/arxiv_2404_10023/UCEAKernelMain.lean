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

public import Papers.arxiv_2404_10023.UCEAKernel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates and Theorem `\ref{kernel-UCEA}` (`arXiv:2404.10023`, §5.2)
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-Time Certificates and Theorem `\ref{kernel-UCEA}` -/

@[fun_prop]
theorem computableInPolyTime_uceaDecideLe1 :
    ComputableInPolyTime uceaDecideLe1 encGraph encBool := by
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hany : ComputableInPolyTime
      (fun G : Graph =>
        G.distinctVertices.any fun u =>
          G.distinctVertices.any fun v =>
            decide (u ≠ v) && !G.adjBool u v && isUniformClusterBool (graphAddEdge G u v))
      encGraph encBool := by
    refine ComputableInPolyTime.anyWithInput hvs ?_
    refine ComputableInPolyTime.anyWithInput (hvs.comp (fst _ _)) ?_
    have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1)
        (encPair (encPair encGraph encNat) encNat) encGraph := by fun_prop
    have hu : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
        (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
    have hv : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
        (encPair (encPair encGraph encNat) encNat) encNat := by fun_prop
    have hne : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 ≠ q.2))
        (encPair (encPair encGraph encNat) encNat) encBool := by polytime
    have hnadj := bool_not.comp (Graph.computableInPolyTime_adjBool_comp hG hu hv)
    have hadd : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => graphAddEdge q.1.1 q.1.2 q.2)
        (encPair (encPair encGraph encNat) encNat) encGraph := by
      have hV : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.vertices)
          (encPair (encPair encGraph encNat) encNat) (encList encNat) := by fun_prop
      have hE : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1.edges)
          (encPair (encPair encGraph encNat) encNat) (encList (encPair encNat encNat)) := by
        fun_prop
      exact encGraph_mk_polyTime hV (ComputableInPolyTime.cons' (hu.prod hv) hE)
    have hucl := computableInPolyTime_isUniformClusterBool.comp hadd
    exact bool_and.comp ((bool_and.comp (hne.prod hnadj)).prod hucl)
  exact bool_or.comp (computableInPolyTime_isUniformClusterBool.prod hany)

@[fun_prop]
theorem computableInPolyTime_closeComponents :
    ComputableInPolyTime closeComponents encGraph encGraph := by
  have hV : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hn : ComputableInPolyTime (fun G : Graph => G.vertices.length) encGraph encUnary :=
    (ComputableInPolyTime.length (enc := encNat)).comp hV
  have hrange : ComputableInPolyTime (fun G : Graph => List.range G.vertices.length)
      encGraph (encList encNat) := by
    have hr := ComputableInPolyTime.range.comp hn
    have hc : ComputableInPolyTime (List.map (id : ℕ → ℕ))
        (encList encUnary) (encList encNat) :=
      ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary
    exact (hc.comp hr).of_enc_eq fun G => by simp
  have hinner : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range p.1.vertices.length).filter fun j =>
          decide (p.2 < j) && (reachableList p.1 p.2).contains j).map fun j => (p.2, j))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
    have hlist := hrange.comp (fst encGraph encNat)
    have hfilt : ComputableInPolyTime
        (fun p : Graph × ℕ =>
          (List.range p.1.vertices.length).filter fun j =>
            decide (p.2 < j) && (reachableList p.1 p.2).contains j)
        (encPair encGraph encNat) (encList encNat) := by
      refine ComputableInPolyTime.filterWithInput hlist ?_
      have hlt : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => decide (q.1.2 < q.2))
          (encPair (encPair encGraph encNat) encNat) encBool := by polytime
      have hreach : ComputableInPolyTime
          (fun q : (Graph × ℕ) × ℕ => (reachableList q.1.1 q.1.2).contains q.2)
          (encPair (encPair encGraph encNat) encNat) encBool := by
        polytime
      exact bool_and.comp (hlt.prod hreach)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    fun_prop
  have hes : ComputableInPolyTime
      (fun G : Graph =>
        (List.range G.vertices.length).flatMap fun i =>
          ((List.range G.vertices.length).filter fun j =>
            decide (i < j) && (reachableList G i).contains j).map fun j => (i, j))
      encGraph (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hrange hinner
  exact encGraph_mk_polyTime hV hes

private def uceaPost (r : ℕ × (Graph × ℕ)) : Graph × ℕ :=
  let d := r.1
  let Gcl := r.2.1
  let k₁ := r.2.2
  if Gcl.vertices.any fun v =>
      decide (d < degreeNat Gcl v) || decide (degreeNat Gcl v + k₁ < d) then
    (graphP3, 0)
  else if decide (2 * k₁ < nonDegCount Gcl d) then
    (graphP3, 0)
  else if decide (k₁ < d) then
    if Gcl.vertices.any fun v => decide (degreeNat Gcl v < d) then (graphP3, 0)
    else (graphK2, 0)
  else
    let reps := Gcl.vertices.filter fun u =>
      decide (degreeNat Gcl u = d) && (neighborsList Gcl u).all fun v => decide (u < v)
    let xcnt := (2 * k₁) / (d + 1) + 1
    let keptReps := reps.take xcnt
    let keptVerts := Gcl.vertices.filter fun v =>
      decide (degreeNat Gcl v ≠ d) ||
        keptReps.any fun r => decide (v = r) || Gcl.adjBool r v
    (inducedSubgraphList Gcl keptVerts, k₁)

private theorem computableInPolyTime_uceaPost :
    ComputableInPolyTime uceaPost
      (encPair encUnary (encPair encGraph encNat)) encGraphParam := by
  let encR := encPair encUnary (encPair encGraph encNat)
  have hdr : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ) => r.1) encR encUnary := fst _ _
  have hdr_b : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ) => r.1) encR encNat :=
    ComputableInPolyTime.unary_to_binary.comp hdr
  have hGcl : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ) => r.2.1) encR encGraph :=
    (fst _ _).comp (snd _ _)
  have hk1r : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ) => r.2.2) encR encNat :=
    (snd _ _).comp (snd _ _)
  have hVcl : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ) => r.2.1.vertices)
      encR (encList encNat) := by fun_prop
  have hc1 : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ) =>
        r.2.1.vertices.any fun v =>
          decide (r.1 < degreeNat r.2.1 v) || decide (degreeNat r.2.1 v + r.2.2 < r.1))
      encR encBool := by
    refine ComputableInPolyTime.anyWithInput hVcl ?_
    have hdv_b := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_degreeNat.comp ((hGcl.comp (fst encR encNat)).prod (snd encR encNat)))
    have hd_b := hdr_b.comp (fst encR encNat)
    have hdk := ComputableInPolyTime.binary_add.comp (hdv_b.prod (hk1r.comp (fst encR encNat)))
    have hlt1 := ComputableInPolyTime.binary_lt' hd_b hdv_b
    have hlt2 := ComputableInPolyTime.binary_lt' hdk hd_b
    exact bool_or.comp (hlt1.prod hlt2)
  have h2k1 : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ) => 2 * r.2.2) encR encNat :=
    (ComputableInPolyTime.binary_add.comp (hk1r.prod hk1r)).of_enc_eq fun r => by
      dsimp only [Function.comp_apply]; congr 1; omega
  have hc2 : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ) => decide (2 * r.2.2 < nonDegCount r.2.1 r.1)) encR encBool := by
    have hnd := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_nonDegCount.comp (hGcl.prod hdr))
    exact ComputableInPolyTime.binary_lt' h2k1 hnd
  have hc3 : ComputableInPolyTime (fun r : ℕ × (Graph × ℕ) => decide (r.2.2 < r.1))
      encR encBool :=
    ComputableInPolyTime.binary_lt' hk1r hdr_b
  have heea5 : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ) => r.2.1.vertices.any fun v => decide (degreeNat r.2.1 v < r.1))
      encR encBool := by
    refine ComputableInPolyTime.anyWithInput hVcl ?_
    have hdv_b := ComputableInPolyTime.unary_to_binary.comp
      (computableInPolyTime_degreeNat.comp ((hGcl.comp (fst encR encNat)).prod (snd encR encNat)))
    exact ComputableInPolyTime.binary_lt' hdv_b (hdr_b.comp (fst encR encNat))
  have hreps : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ) =>
        r.2.1.vertices.filter fun u =>
          decide (degreeNat r.2.1 u = r.1) &&
            (neighborsList r.2.1 u).all fun v => decide (u < v))
      encR (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hVcl ?_
    have hdu := computableInPolyTime_degreeNat.comp
      ((hGcl.comp (fst encR encNat)).prod (snd encR encNat))
    have heq : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ)) × ℕ => decide (degreeNat s.1.2.1 s.2 = s.1.1))
        (encPair encR encNat) encBool :=
      (ComputableInPolyTime.unary_beq hdu (hdr.comp (fst encR encNat))).of_enc_eq fun s => by
        apply congrArg encBool; rw [Bool.eq_iff_iff]; simp
    have hnb := computableInPolyTime_neighborsList.comp
      ((hGcl.comp (fst encR encNat)).prod (snd encR encNat))
    have hall : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ)) × ℕ =>
          (neighborsList s.1.2.1 s.2).all fun v => decide (s.2 < v))
        (encPair encR encNat) encBool := by
      refine allWithInput hnb ?_
      polytime
    exact bool_and.comp (heq.prod hall)
  have hxcnt_b : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ) => (2 * r.2.2) / (r.1 + 1) + 1) encR encNat := by
    have hd1_b := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_succ.comp hdr)
    exact ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.binary_div.comp (h2k1.prod hd1_b)).prod (const 1))
  have htake_cnt : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ) =>
        min ((2 * r.2.2) / (r.1 + 1) + 1)
          (r.2.1.vertices.filter fun u =>
            decide (degreeNat r.2.1 u = r.1) &&
              (neighborsList r.2.1 u).all fun v => decide (u < v)).length)
      encR encUnary :=
    (ComputableInPolyTime.binary_min_unary'
      ((ComputableInPolyTime.length (enc := encNat)).comp hreps) hxcnt_b).of_enc_eq fun r => by
      congr 1; exact Nat.min_comm _ _
  have hkeptReps : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ) =>
        (r.2.1.vertices.filter fun u =>
          decide (degreeNat r.2.1 u = r.1) &&
            (neighborsList r.2.1 u).all fun v => decide (u < v)).take
          ((2 * r.2.2) / (r.1 + 1) + 1))
      encR (encList encNat) := by
    refine (ComputableInPolyTime.listTakeWithInput hreps htake_cnt).of_enc_eq fun r => ?_
    congr 1
    set l := r.2.1.vertices.filter fun u =>
      decide (degreeNat r.2.1 u = r.1) && (neighborsList r.2.1 u).all fun v => decide (u < v)
    set m := (2 * r.2.2) / (r.1 + 1) + 1
    by_cases h : m ≤ l.length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (Nat.le_of_not_ge h), List.take_length,
        List.take_of_length_le (Nat.le_of_not_ge h)]
  have hkeptVerts : ComputableInPolyTime
      (fun r : ℕ × (Graph × ℕ) =>
        let reps := r.2.1.vertices.filter fun u =>
          decide (degreeNat r.2.1 u = r.1) &&
            (neighborsList r.2.1 u).all fun v => decide (u < v)
        let keptReps := reps.take ((2 * r.2.2) / (r.1 + 1) + 1)
        r.2.1.vertices.filter fun v =>
          decide (degreeNat r.2.1 v ≠ r.1) ||
            keptReps.any fun rep => decide (v = rep) || r.2.1.adjBool rep v)
      encR (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hVcl ?_
    have hdv := computableInPolyTime_degreeNat.comp
      ((hGcl.comp (fst encR encNat)).prod (snd encR encNat))
    have hne : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ)) × ℕ => decide (degreeNat s.1.2.1 s.2 ≠ s.1.1))
        (encPair encR encNat) encBool :=
      (bool_not.comp (ComputableInPolyTime.unary_beq hdv (hdr.comp (fst encR encNat)))).of_enc_eq
        fun s => by apply congrArg encBool; rw [Bool.eq_iff_iff]; simp
    have hany : ComputableInPolyTime
        (fun s : (ℕ × (Graph × ℕ)) × ℕ =>
          ((s.1.2.1.vertices.filter fun u =>
            decide (degreeNat s.1.2.1 u = s.1.1) &&
              (neighborsList s.1.2.1 u).all fun v => decide (u < v)).take
            ((2 * s.1.2.2) / (s.1.1 + 1) + 1)).any fun rep =>
            decide (s.2 = rep) || s.1.2.1.adjBool rep s.2)
        (encPair encR encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput (hkeptReps.comp (fst _ _)) ?_
      have heq : ComputableInPolyTime
          (fun t : ((ℕ × (Graph × ℕ)) × ℕ) × ℕ => decide (t.1.2 = t.2))
          (encPair (encPair encR encNat) encNat) encBool := by polytime
      have hadj := Graph.computableInPolyTime_adjBool_comp
        (hGcl.comp ((fst _ _).comp (fst _ _))) (snd _ _) ((snd _ _).comp (fst _ _))
      exact bool_or.comp (heq.prod hadj)
    exact bool_or.comp (hne.prod hany)
  have hout := (computableInPolyTime_inducedSubgraphList.comp (hGcl.prod hkeptVerts)).prod hk1r
  exact (hc1.ite (const (graphP3, 0))
    (hc2.ite (const (graphP3, 0))
      (hc3.ite (heea5.ite (const (graphP3, 0)) (const (graphK2, 0))) hout))).of_enc_eq fun r => by
    unfold uceaPost; rfl

private def uceaSomeMv (q : (Graph × ℕ) × ℕ) : Graph × ℕ :=
  let G₀ := normalizeGraph q.1.1
  let k := q.1.2
  let d := degreeNat G₀ q.2
  let Gcl := closeComponents G₀
  let w := Gcl.edges.length - G₀.edges.length
  if decide (k < w) then (graphP3, 0)
  else uceaPost (d, (Gcl, k - w))

private theorem computableInPolyTime_uceaSomeMv :
    ComputableInPolyTime uceaSomeMv (encPair encGraphParam encNat) encGraphParam := by
  let encQ := encPair encGraphParam encNat
  have hGe : ComputableInPolyTime Graph.edges encGraph (encList (encPair encNat encNat)) := by
    fun_prop
  have hG0q :=
    computableInPolyTime_normalizeGraph.comp
      ((fst encGraph encNat).comp (fst encGraphParam encNat))
  have hkq := (snd encGraph encNat).comp (fst encGraphParam encNat)
  have hdq := computableInPolyTime_degreeNat.comp (hG0q.prod (snd encGraphParam encNat))
  have hGclq := computableInPolyTime_closeComponents.comp hG0q
  have hlenE0 := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp (hGe.comp hG0q))
  have hlenEcl := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encPair encNat encNat)).comp (hGe.comp hGclq))
  have hwq := ComputableInPolyTime.binary_sub' hlenEcl hlenE0
  have hkwq := ComputableInPolyTime.binary_lt' hkq hwq
  have hk1q := ComputableInPolyTime.binary_sub' hkq hwq
  have hpostq := computableInPolyTime_uceaPost.comp (hdq.prod (hGclq.prod hk1q))
  have hP3q : ComputableInPolyTime (fun _ : (Graph × ℕ) × ℕ => (graphP3, 0))
      encQ encGraphParam := const (graphP3, 0)
  refine (hkwq.ite hP3q hpostq).of_enc_eq fun q => ?_
  apply congrArg encGraphParam
  dsimp only [Function.comp_apply, uceaSomeMv]

theorem computableInPolyTime_uceaKernelRaw :
    ComputableInPolyTime uceaKernelRaw encGraphParam encGraphParam := by
  have hGv : ComputableInPolyTime Graph.vertices encGraph (encList encNat) := by fun_prop
  have hG0 : ComputableInPolyTime (fun x : Graph × ℕ => normalizeGraph x.1)
      encGraphParam encGraph := computableInPolyTime_normalizeGraph.comp (fst encGraph encNat)
  have hk : ComputableInPolyTime (fun x : Graph × ℕ => x.2) encGraphParam encNat :=
    snd encGraph encNat
  have hV0 := hGv.comp hG0
  have hn_b := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length (enc := encNat)).comp hV0)
  have hk0 : ComputableInPolyTime (fun x : Graph × ℕ => x.2 == 0) encGraphParam encBool := by
    polytime
  have hk1 : ComputableInPolyTime (fun x : Graph × ℕ => x.2 == 1) encGraphParam encBool := by
    polytime
  have hK0 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphK0, 0))
      encGraphParam encGraphParam := const (graphK0, 0)
  have hK2 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphK2, 0))
      encGraphParam encGraphParam := const (graphK2, 0)
  have hP3 : ComputableInPolyTime (fun _ : Graph × ℕ => (graphP3, 0))
      encGraphParam encGraphParam := const (graphP3, 0)
  have hb0 := (computableInPolyTime_isUniformClusterBool.comp hG0).ite hK0 hP3
  have hb1 := (computableInPolyTime_uceaDecideLe1.comp hG0).ite hK2 hP3
  have h4k : ComputableInPolyTime (fun x : Graph × ℕ => 4 * x.2) encGraphParam encNat := by
    polytime
  have hnle := ComputableInPolyTime.binary_le' hn_b h4k
  have hmv := computableInPolyTime_findMajorityVertex.comp (hG0.prod hk)
  have hmatch_mv := ComputableInPolyTime.optionElimWithInput
    (body := fun x v => uceaSomeMv (x, v)) hmv hP3 computableInPolyTime_uceaSomeMv
  have hG0k := hG0.prod hk
  have hraw := hk0.ite hb0 (hk1.ite hb1 (hnle.ite hG0k hmatch_mv))
  refine hraw.of_enc_eq fun x => ?_
  apply congrArg encGraphParam
  dsimp only [Function.comp_apply]
  rw [uceaKernelRaw_def]
  dsimp only
  by_cases h0 : (x.2 == 0) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (x.2 == 1) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : decide ((normalizeGraph x.1).vertices.length ≤ 4 * x.2) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        cases findMajorityVertex (normalizeGraph x.1) x.2 with
        | none => rfl
        | some v₀ =>
          dsimp only [Option.elim, uceaSomeMv, uceaPost]

/-- **Theorem `\ref{kernel-UCEA}`**: Uniform Cluster Edge Addition (`UCEA`) parameterized by
solution size `k` admits a polynomial-time kernelization returning an equivalent instance with at
most `5k` vertices (for every `k ≥ 1`) and parameter `k' ≤ k`, together with a polynomial-size
`IsKernelization` certificate. -/
theorem ucea_linear_vertex_kernel :
    IsKernelization encGraphParam Prod.snd UCEA uceaKernel
      (fun k => 32 * (5 * k + 4) ^ 3 + k + 2) ∧
    (∀ x, (uceaKernel x).2 ≤ x.2) ∧
    (∀ x, 1 ≤ x.2 → (uceaKernel x).1.distinctVertices.length ≤ 5 * x.2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hk := isKernelization_of_vertex_kernel (A := UCEA) (K := uceaKernelRaw)
      (vbound := fun k => 5 * k + 3)
      UCEA_iso_invariant computableInPolyTime_uceaKernelRaw
      (fun x => (uceaKernelRaw_spec x).1)
      (fun x => (uceaKernelRaw_spec x).2.1)
      (fun x => (uceaKernelRaw_spec x).2.2.2)
    have hfn : (fun k => 32 * (5 * k + 3 + 1) ^ 3 + k + 2) =
        (fun k => 32 * (5 * k + 4) ^ 3 + k + 2) := by
      ext k; ring
    rw [hfn] at hk
    exact hk
  · intro x; exact (uceaKernelRaw_spec x).2.1
  · intro x hx
    change (normalizeGraph (uceaKernelRaw x).1).distinctVertices.length ≤ 5 * x.2
    rw [normalizeGraph_distinctVertices_length]
    exact (uceaKernelRaw_spec x).2.2.1 hx

/-- Corollary: `UCEA` parameterized by solution size admits a polynomial kernel
(`Cslib.Complexity.HasPolyKernel`). -/
theorem ucea_hasPolyKernel : HasPolyKernel encGraphParam Prod.snd UCEA := by
  refine ⟨uceaKernel, fun k => 32 * (5 * k + 4) ^ 3 + k + 2, ?_, ucea_linear_vertex_kernel.1⟩
  refine ⟨4, Filter.eventually_atTop.mpr ⟨7000, fun k hk => ?_⟩⟩
  have h1 : 5 * k + 4 ≤ 6 * k := by omega
  have h2 : (5 * k + 4) ^ 3 ≤ (6 * k) ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : (6 * k) ^ 3 = 216 * k ^ 3 := by ring
  have h4 : k + 2 ≤ 8 * k ^ 3 := by nlinarith
  have h5 : k ^ 4 = k * k ^ 3 := by ring
  nlinarith

end Papers.arxiv_2404_10023
