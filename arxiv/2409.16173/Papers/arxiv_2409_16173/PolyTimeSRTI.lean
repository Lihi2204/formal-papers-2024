module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.MaxSRTI
public import Papers.arxiv_2409_16173.PolyTimeTan
public import Papers.arxiv_2409_16173.PolyTimeTanSound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End Polynomial-Time Meta-Algorithms for Theorems 1–2 (`Max-γ-fSRTI` & `Max-fSRTI`)

Implements and certifies genuine `Turing.MultiTapeTM.ComputableInPolyTime` executable algorithms
together with full semantic correctness wired to Theorems 1 and 2 of Gergely Csáji, *Extending
Stable and Popular Matching Algorithms from Bipartite to Arbitrary Instances* (`arXiv:2409.16173`):

- **Theorem 1 (`Max-γ-fSRTI`, `thm:maxsrti`)**: `GammaEnc`, `algMaxGammaSRTI`,
  `algMaxGammaSRTI_polyTime`, and `algMaxGammaSRTI_sound` (`3/2`-approximation to maximum size
  `γ`-stable fractional-matching).
- **Theorem 2 (`Max-fSRTI`, `thm:maxsrtisimple`)**: `WeakEnc`, `algMaxSRTI`, `algMaxSRTI_polyTime`,
  and `algMaxSRTI_sound` (simpler 3-copy `3/2`-approximation to maximum size weakly stable
  fractional-matching).
- Also exports shared integer-key bounding and flatMap indexing helpers reused by
  `PolyTimePopular.lean` and `PolyTime.lean`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics Turing.MultiTapeTM

/-! ### Shared Mixed-Radix Arithmetic, List Indexing, and Polytime Helpers -/

section SharedHelpers

private lemma getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Strict lexicographic comparison for mixed-radix integer keys `a * R + b` with `0 ≤ b < R`. -/
theorem mixedRadix_lt_iff {R a₁ a₂ b₁ b₂ : ℤ}
    (hb₁ : 0 ≤ b₁) (hb₁' : b₁ < R) (hb₂ : 0 ≤ b₂) (hb₂' : b₂ < R) :
    a₁ * R + b₁ < a₂ * R + b₂ ↔ a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂) := by
  constructor
  · intro h
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨rfl, by linarith⟩
    · exfalso
      have h1 : a₂ + 1 ≤ a₁ := by omega
      have hR : 0 < R := by omega
      nlinarith
  · rintro (hlt | ⟨rfl, hb⟩)
    · have h1 : a₁ + 1 ≤ a₂ := by omega
      have hR : 0 < R := by omega
      nlinarith
    · linarith

/-- Equality characterization for mixed-radix integer keys `a * R + b` with `0 ≤ b < R`. -/
theorem mixedRadix_eq_iff {R a₁ a₂ b₁ b₂ : ℤ}
    (hb₁ : 0 ≤ b₁) (hb₁' : b₁ < R) (hb₂ : 0 ≤ b₂) (hb₂' : b₂ < R) :
    a₁ * R + b₁ = a₂ * R + b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exfalso
      have h1 := (mixedRadix_lt_iff hb₁ hb₁' hb₂ hb₂').mpr (Or.inl hlt)
      omega
    · exact ⟨rfl, by omega⟩
    · exfalso
      have h1 := (mixedRadix_lt_iff hb₂ hb₂' hb₁ hb₁').mpr (Or.inl hgt)
      omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- Integer absolute value returning `ℤ` for polynomial-time bounding. -/
@[expose] def intAbsZ (z : ℤ) : ℤ :=
  if decide (z < 0) then -z else z

private lemma intAbsZ_nonneg (z : ℤ) : 0 ≤ intAbsZ z := by
  unfold intAbsZ; split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq] at h; omega

private lemma abs_le_intAbsZ (z : ℤ) : -intAbsZ z ≤ z ∧ z ≤ intAbsZ z := by
  unfold intAbsZ; split_ifs with h
  · simp only [decide_eq_true_eq] at h; omega
  · simp only [decide_eq_true_eq] at h; omega

private lemma list_sum_nonneg {l : List ℤ} (hnn : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    simp only [List.sum_cons]
    linarith [hnn c (List.mem_cons_self ..), ih (fun x hx => hnn x (List.mem_cons_of_mem _ hx))]

private lemma list_le_sum_of_mem {l : List ℤ} (hnn : ∀ x ∈ l, 0 ≤ x) {a : ℤ} (ha : a ∈ l) :
    a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.sum_cons]
    have hb : 0 ≤ b := hnn b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, 0 ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    have hsum_nn : 0 ≤ bs.sum := list_sum_nonneg hbs
    rcases List.mem_cons.mp ha with rfl | hmem
    · linarith
    · linarith [ih hbs hmem]

/-- Length of `l.flatMap f` when every fiber `f a` has fixed length `k`. -/
theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    ring

/-- Element lookup in `l.flatMap f` when every fiber `f a` has fixed length `k > 0`. -/
theorem getElem_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : 0 < k) (hf : ∀ a ∈ l, (f a).length = k) (idx : ℕ)
    (hidx : idx < (l.flatMap f).length)
    (hdiv : idx / k < l.length := by
      have hlen := length_flatMap_const l f k hf
      rw [hlen] at hidx
      exact Nat.div_lt_of_lt_mul hidx) :
    (l.flatMap f)[idx]'hidx =
      (f (l[idx / k]'hdiv))[idx % k]'(by
        rw [hf _ (List.getElem_mem hdiv)]; exact Nat.mod_lt _ hk) := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a t ih =>
    have hfa : (f a).length = k := hf a (List.mem_cons_self ..)
    have hft : ∀ x ∈ t, (f x).length = k := fun x hx => hf x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons] at hidx ⊢
    by_cases hlt : idx < k
    · have hdiv0 : idx / k = 0 := Nat.div_eq_of_lt hlt
      have hmod0 : idx % k = idx := Nat.mod_eq_of_lt hlt
      rw [List.getElem_append_left (by omega)]
      simp only [hdiv0, hmod0, List.getElem_cons_zero]
    · rw [List.getElem_append_right (by omega)]
      have hge : k ≤ idx := Nat.le_of_not_lt hlt
      have hdivS : idx / k = (idx - k) / k + 1 := Nat.div_eq_sub_div hk hge
      have hmodS : idx % k = (idx - k) % k := Nat.mod_eq_sub_mod hge
      have hidx' : idx - k < (t.flatMap f).length := by
        rw [List.length_append, hfa] at hidx; omega
      have hdiv' : (idx - k) / k < t.length := by
        have hlen := length_flatMap_const t f k hft
        rw [hlen] at hidx'
        exact Nat.div_lt_of_lt_mul hidx'
      trans (t.flatMap f)[idx - k]'hidx'
      · congr 1; omega
      · rw [ih hft (idx - k) hidx' hdiv']
        simp only [hdivS, hmodS, List.getElem_cons_succ]

private theorem pt_fst {γ α β : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f eI (encPair eA eB)) :
    ComputableInPolyTime (fun x => (f x).1) eI eA :=
  (ComputableInPolyTime.fst eA eB).comp hf

private theorem pt_snd {γ α β : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {eB : β ↪ List Bool} {f : γ → α × β}
    (hf : ComputableInPolyTime f eI (encPair eA eB)) :
    ComputableInPolyTime (fun x => (f x).2) eI eB :=
  (ComputableInPolyTime.snd eA eB).comp hf

private theorem pt_range {γ : Type} {eI : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) :
    ComputableInPolyTime (fun x => List.range (f x)) eI (encList encUnary) :=
  ComputableInPolyTime.range.comp hf

private theorem pt_len {γ α : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {f : γ → List α} (hf : ComputableInPolyTime f eI (encList eA)) :
    ComputableInPolyTime (fun x => (f x).length) eI encUnary :=
  (ComputableInPolyTime.length (enc := eA)).comp hf

private theorem pt_ite {γ β : Type} {eI : γ ↪ List Bool} {eB : β ↪ List Bool}
    {c : γ → Bool} {t f : γ → β}
    (hc : ComputableInPolyTime c eI encBool)
    (ht : ComputableInPolyTime t eI eB)
    (hf : ComputableInPolyTime f eI eB) :
    ComputableInPolyTime (fun x => if c x then t x else f x) eI eB :=
  ComputableInPolyTime.ite (encC := encBool) hc ht hf

private theorem pt_getD {γ α : Type} {eI : γ ↪ List Bool} {eA : α ↪ List Bool}
    {l : γ → List α} {idx : γ → ℕ} (d : α)
    (hl : ComputableInPolyTime l eI (encList eA))
    (hi : ComputableInPolyTime idx eI encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) d) eI eA :=
  ComputableInPolyTime.listGetDWithInput hl hi d

private theorem pt_intAdd {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => f x + g x) eI encIntBin :=
  ComputableInPolyTime.intBin_add.comp (hf.prod hg)

private theorem pt_intSub {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => f x - g x) eI encIntBin :=
  ComputableInPolyTime.intBin_sub.comp (hf.prod hg)

private theorem pt_intMul {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) (hg : ComputableInPolyTime g eI encIntBin) :
    ComputableInPolyTime (fun x => f x * g x) eI encIntBin :=
  ComputableInPolyTime.intBin_mul.comp (hf.prod hg)

private theorem pt_intAbs {γ : Type} {eI : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableInPolyTime f eI encIntBin) :
    ComputableInPolyTime (fun x => intAbsZ (f x)) eI encIntBin :=
  pt_ite (ComputableInPolyTime.intBin_isNeg.comp hf)
    (ComputableInPolyTime.intBin_neg.comp hf) hf

private theorem pt_unaryAdd {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) (hg : ComputableInPolyTime g eI encUnary) :
    ComputableInPolyTime (fun x => f x + g x) eI encUnary :=
  ComputableInPolyTime.unary_add.comp (hf.prod hg)

private theorem pt_unaryMul {γ : Type} {eI : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) (hg : ComputableInPolyTime g eI encUnary) :
    ComputableInPolyTime (fun x => f x * g x) eI encUnary :=
  ComputableInPolyTime.unary_mul.comp (hf.prod hg)

private theorem pt_natCast {γ : Type} {eI : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f eI encUnary) :
    ComputableInPolyTime (fun x => (f x : ℤ)) eI encIntBin :=
  ComputableInPolyTime.intBin_natCast_unary.comp hf

/-- Strict upper bound `M ≥ 1` on the absolute value of every endpoint preference in `es`. -/
@[expose] def edgePrefBound (es : List EncEdge) : ℤ :=
  1 + (es.map fun e => intAbsZ e.2.1 + intAbsZ e.2.2).sum

/-- Polynomial-time certificate for `edgePrefBound`. -/
theorem edgePrefBound_polyTime :
    ComputableInPolyTime edgePrefBound (encList encStrictEdge) encIntBin := by
  have hIdE : ComputableInPolyTime (fun e : EncEdge => e) encStrictEdge encStrictEdge := .id'
  have hP := pt_snd hIdE
  have hElem : ComputableInPolyTime (fun e : EncEdge => intAbsZ e.2.1 + intAbsZ e.2.2)
      encStrictEdge encIntBin :=
    pt_intAdd (pt_intAbs (pt_fst hP)) (pt_intAbs (pt_snd hP))
  exact pt_intAdd (.const 1)
    (ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.map hElem))

/-- Strict bounds satisfied by `edgePrefBound` on every edge of `es`. -/
theorem edgePrefBound_bounds (es : List EncEdge) (i : Fin es.length) :
    1 ≤ edgePrefBound es ∧
    -edgePrefBound es < (es[i]).2.1 ∧ (es[i]).2.1 < edgePrefBound es ∧
    -edgePrefBound es < (es[i]).2.2 ∧ (es[i]).2.2 < edgePrefBound es := by
  set f : EncEdge → ℤ := fun e => intAbsZ e.2.1 + intAbsZ e.2.2
  have hnn : ∀ x ∈ es.map f, 0 ≤ x := by
    intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    linarith [intAbsZ_nonneg y.2.1, intAbsZ_nonneg y.2.2]
  have hle : f es[i] ≤ (es.map f).sum :=
    list_le_sum_of_mem hnn (List.mem_map_of_mem (List.getElem_mem i.isLt))
  have h1 := abs_le_intAbsZ (es[i]).2.1
  have h2 := abs_le_intAbsZ (es[i]).2.2
  unfold edgePrefBound; dsimp only [f] at hle
  refine ⟨by linarith, by omega, by omega, by omega, by omega⟩

end SharedHelpers

/-! ### Algorithm 1: `Max-γ-fSRTI` (Theorem 1, `thm:maxsrti`) -/

section AlgMaxGammaSRTI

/-- Encoded `Max-γ-fSRTI` edge `((u, v), ((p_u, p_v), ((γ_u, γ_v), (δ_u, δ_v))))` with unary
vertex indices and binary integer preference and threshold valuations. -/
abbrev GammaEdge := (ℕ × ℕ) × ((ℤ × ℤ) × ((ℤ × ℤ) × (ℤ × ℤ)))

/-- Encoded `Max-γ-fSRTI` instance `(n, edges)` on vertex set `Fin n` and edge set
`Fin edges.length`. -/
abbrev GammaEnc := ℕ × List GammaEdge

/-- Bit-string encoding for a `Max-γ-fSRTI` edge. -/
@[expose] def encGammaEdge : GammaEdge ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair (encPair encIntBin encIntBin)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)))

/-- Bit-string encoding for a `Max-γ-fSRTI` instance. -/
@[expose] def encGammaEnc : GammaEnc ↪ List Bool :=
  encPair encUnary (encList encGammaEdge)

/-- Fallback `GammaEdge` for totalized `List.getD` lookups. -/
@[expose] def defaultGammaEdge : GammaEdge := ((0, 0), ((0, 0), ((0, 0), (0, 0))))

/-- Validity predicate for an encoded `Max-γ-fSRTI` instance: loopless multigraph on `Fin n`,
nonnegative integer preferences, and strictly separated positive thresholds `0 < γ < δ` at both
endpoints of every edge. -/
structure GammaEnc.Valid (inst : GammaEnc) : Prop where
  /-- Both endpoints of every edge lie in `Fin inst.1`. -/
  endpoints_lt : ∀ i : Fin inst.2.length, (inst.2[i]).1.1 < inst.1 ∧ (inst.2[i]).1.2 < inst.1
  /-- Every edge links two distinct vertices. -/
  loopless : ∀ i : Fin inst.2.length, (inst.2[i]).1.1 ≠ (inst.2[i]).1.2
  /-- Nonnegative endpoint preferences. -/
  pref_nonneg : ∀ i : Fin inst.2.length, 0 ≤ (inst.2[i]).2.1.1 ∧ 0 ≤ (inst.2[i]).2.1.2
  /-- Positive lower blocking thresholds `γ > 0`. -/
  gamma_pos : ∀ i : Fin inst.2.length, 0 < (inst.2[i]).2.2.1.1 ∧ 0 < (inst.2[i]).2.2.1.2
  /-- Strict threshold separation `γ < δ`. -/
  gamma_lt_delta : ∀ i : Fin inst.2.length,
    (inst.2[i]).2.2.1.1 < (inst.2[i]).2.2.2.1 ∧ (inst.2[i]).2.2.1.2 < (inst.2[i]).2.2.2.2

/-- Decoded `GammaRoommatesInstance` associated with a valid `GammaEnc`. -/
def GammaEnc.toInstance (inst : GammaEnc) (hv : inst.Valid) :
    GammaRoommatesInstance (Fin inst.1) (Fin inst.2.length) where
  graph := {
    ends := fun i =>
      s(⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩, ⟨(inst.2[i]).1.2, (hv.endpoints_lt i).2⟩)
  }
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro i
    simp only [Sym2.mk_isDiag_iff, Fin.ext_iff]
    exact hv.loopless i
  pref := fun w i =>
    if (inst.2[i]).1.1 == w.val then ((inst.2[i]).2.1.1 : ℝ)
    else if (inst.2[i]).1.2 == w.val then ((inst.2[i]).2.1.2 : ℝ) else 0
  pref_nonneg := fun w i _ => by
    have hnn := hv.pref_nonneg i
    split_ifs
    · exact_mod_cast hnn.1
    · exact_mod_cast hnn.2
    · exact le_refl 0
  prefEmpty := fun _ => 0
  prefEmpty_nonpos := fun _ => le_refl 0
  gamma := fun w i =>
    if (inst.2[i]).1.1 == w.val then ((inst.2[i]).2.2.1.1 : ℝ)
    else ((inst.2[i]).2.2.1.2 : ℝ)
  delta := fun w i =>
    if (inst.2[i]).1.1 == w.val then ((inst.2[i]).2.2.2.1 : ℝ)
    else ((inst.2[i]).2.2.2.2 : ℝ)
  gamma_pos := fun w i _ => by
    have hp := hv.gamma_pos i
    split_ifs <;> exact_mod_cast (by first | exact hp.1 | exact hp.2)
  gamma_lt_delta := fun w i _ => by
    have hgd := hv.gamma_lt_delta i
    split_ifs <;> exact_mod_cast (by first | exact hgd.1 | exact hgd.2)

/-- Strict upper bound `M ≥ 1` on the absolute value of every preference and threshold entry in a
`GammaEnc` edge list. -/
@[expose] def gammaBound (es : List GammaEdge) : ℤ :=
  1 + (es.map fun e =>
    intAbsZ e.2.1.1 + intAbsZ e.2.1.2 + intAbsZ e.2.2.1.1 + intAbsZ e.2.2.1.2 +
      intAbsZ e.2.2.2.1 + intAbsZ e.2.2.2.2).sum

/-- Strict integer preference key encoding the lexicographic `(tier, adjVal, role, edgeIdx)` order
of `gammaCopyInstance` at a single endpoint (`main.tex:347-349`). -/
@[expose] def gammaEndpointKey (M : ℤ) (m i r : ℕ) (p γ δ : ℤ) : ℤ :=
  let tier : ℤ := if r == 3 then 0 else 1
  let adj : ℤ := if r == 1 then p - γ else if r == 2 then p - δ else p
  ((tier * (2 * M) + (adj + M)) * 4 + (r : ℤ)) * ((m : ℤ) + 1) + (i : ℤ) + 1

/-- Constructs the `k`-th parallel copy (`k ∈ {0, 1, 2, 3}`) of edge `i` for `Max-γ-fSRTI`. -/
@[expose] def gammaCopyEdge (M : ℤ) (m i k : ℕ) (e : GammaEdge) : EncEdge :=
  let ku := gammaEndpointKey M m i k e.2.1.1 e.2.2.1.1 e.2.2.2.1
  let kv := gammaEndpointKey M m i (3 - k) e.2.1.2 e.2.2.1.2 e.2.2.2.2
  (e.1, (ku, kv))

/-- Executable reduction from a `Max-γ-fSRTI` instance to its 4-copy strict roommates instance. -/
@[expose] def gammaCopyEnc (inst : GammaEnc) : StrictEnc :=
  let m := inst.2.length
  let M := gammaBound inst.2
  (inst.1, ((List.range m).map fun i => (i, inst.2.getD i defaultGammaEdge)).flatMap fun ie =>
    [0, 1, 2, 3].map fun k => gammaCopyEdge M m ie.1 k ie.2)

/-- Projects doubled 4-copy half-matching weights back to the `m` original edges. -/
@[expose] def proj4 (m : ℕ) (w : List ℕ) : List ℕ :=
  (List.range m).map fun i =>
    w.getD (4 * i) 0 + w.getD (4 * i + 1) 0 + w.getD (4 * i + 2) 0 + w.getD (4 * i + 3) 0

/-- **Executable polynomial-time algorithm for `Max-γ-fSRTI` (Theorem 1, `thm:maxsrti`)**:
constructs the 4-copy strict roommates instance, runs Tan's algorithm `tanList`, and projects the
resulting doubled half-matching back to the original edges. -/
@[expose] def algMaxGammaSRTI (inst : GammaEnc) : List ℕ :=
  proj4 inst.2.length (tanList (gammaCopyEnc inst))

private theorem gammaBound_polyTime :
    ComputableInPolyTime gammaBound (encList encGammaEdge) encIntBin := by
  let encE := encGammaEdge
  have hIdE : ComputableInPolyTime (fun e : GammaEdge => e) encE encE := .id'
  have he2 := pt_snd hIdE
  have hp := pt_fst he2
  have hgd := pt_snd he2
  have hg := pt_fst hgd
  have hd := pt_snd hgd
  have hElem : ComputableInPolyTime
      (fun e : GammaEdge =>
        intAbsZ e.2.1.1 + intAbsZ e.2.1.2 + intAbsZ e.2.2.1.1 + intAbsZ e.2.2.1.2 +
          intAbsZ e.2.2.2.1 + intAbsZ e.2.2.2.2)
      encE encIntBin :=
    pt_intAdd (pt_intAdd (pt_intAdd (pt_intAdd
      (pt_intAdd (pt_intAbs (pt_fst hp)) (pt_intAbs (pt_snd hp)))
      (pt_intAbs (pt_fst hg))) (pt_intAbs (pt_snd hg)))
      (pt_intAbs (pt_fst hd))) (pt_intAbs (pt_snd hd))
  have hSum : ComputableInPolyTime
      (fun es : List GammaEdge =>
        (es.map fun e =>
          intAbsZ e.2.1.1 + intAbsZ e.2.1.2 + intAbsZ e.2.2.1.1 + intAbsZ e.2.2.1.2 +
            intAbsZ e.2.2.2.1 + intAbsZ e.2.2.2.2).sum)
      (encList encE) encIntBin :=
    ComputableInPolyTime.intBin_sum.comp (ComputableInPolyTime.map hElem)
  exact pt_intAdd (.const 1) hSum

private theorem gammaKeyOf {γ : Type} {eI : γ ↪ List Bool} (r : ℕ)
    {M : γ → ℤ} {m i : γ → ℕ} {p g d : γ → ℤ}
    (hM : ComputableInPolyTime M eI encIntBin)
    (hm : ComputableInPolyTime m eI encUnary)
    (hi : ComputableInPolyTime i eI encUnary)
    (hp : ComputableInPolyTime p eI encIntBin)
    (hg : ComputableInPolyTime g eI encIntBin)
    (hd : ComputableInPolyTime d eI encIntBin) :
    ComputableInPolyTime (fun x => gammaEndpointKey (M x) (m x) (i x) r (p x) (g x) (d x))
      eI encIntBin := by
  unfold gammaEndpointKey
  have hadj : ComputableInPolyTime
      (fun x => if r == 1 then p x - g x else if r == 2 then p x - d x else p x)
      eI encIntBin := by
    cases hr1 : (r == 1)
    · cases hr2 : (r == 2) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hp
      · exact pt_intSub hp hd
    · simp only [↓reduceIte]; exact pt_intSub hp hg
  have htier : ComputableInPolyTime (fun _ : γ => (if r == 3 then (0 : ℤ) else 1))
      eI encIntBin := .const _
  exact pt_intAdd
    (pt_intAdd
      (pt_intMul
        (pt_intAdd
          (pt_intMul
            (pt_intAdd (pt_intMul htier (pt_intMul (.const 2) hM)) (pt_intAdd hadj hM))
            (.const 4))
          (.const (r : ℤ)))
        (pt_intAdd (pt_natCast hm) (.const 1)))
      (pt_natCast hi))
    (.const 1)

private theorem gammaCopyEdge_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun q : (ℤ × ℕ) × (ℕ × GammaEdge) => gammaCopyEdge q.1.1 q.1.2 q.2.1 k q.2.2)
      (encPair (encPair encIntBin encUnary) (encPair encUnary encGammaEdge)) encStrictEdge := by
  let encQ := encPair (encPair encIntBin encUnary) (encPair encUnary encGammaEdge)
  have hId : ComputableInPolyTime (fun q : (ℤ × ℕ) × (ℕ × GammaEdge) => q) encQ encQ := .id'
  have hM := pt_fst (pt_fst hId)
  have hm := pt_snd (pt_fst hId)
  have hI := pt_fst (pt_snd hId)
  have hE := pt_snd (pt_snd hId)
  have hP := pt_fst (pt_snd hE)
  have hG := pt_fst (pt_snd (pt_snd hE))
  have hD := pt_snd (pt_snd (pt_snd hE))
  have hku := gammaKeyOf k hM hm hI (pt_fst hP) (pt_fst hG) (pt_fst hD)
  have hkv := gammaKeyOf (3 - k) hM hm hI (pt_snd hP) (pt_snd hG) (pt_snd hD)
  exact ((pt_fst hE).prod (hku.prod hkv)).of_enc_eq fun _ => rfl

private theorem gammaCopyQuad_polyTime :
    ComputableInPolyTime
      (fun q : (ℤ × ℕ) × (ℕ × GammaEdge) =>
        [0, 1, 2, 3].map fun k => gammaCopyEdge q.1.1 q.1.2 q.2.1 k q.2.2)
      (encPair (encPair encIntBin encUnary) (encPair encUnary encGammaEdge))
      (encList encStrictEdge) :=
  ComputableInPolyTime.mapConst [0, 1, 2, 3] fun k _ => gammaCopyEdge_polyTime k

private theorem gammaCopyEnc_polyTime :
    ComputableInPolyTime gammaCopyEnc encGammaEnc encStrictEnc := by
  let encI := encGammaEnc
  have hId : ComputableInPolyTime (fun inst : GammaEnc => inst) encI encI := .id'
  have hN := pt_fst hId
  have hEs := pt_snd hId
  have hMlen := pt_len hEs
  have hM := gammaBound_polyTime.comp hEs
  let encIN := encPair encI encUnary
  have hIdQ : ComputableInPolyTime (fun q : GammaEnc × ℕ => q) encIN encIN := .id'
  have hPairBody :=
    (pt_snd hIdQ).prod (pt_getD defaultGammaEdge (pt_snd (pt_fst hIdQ)) (pt_snd hIdQ))
  have hPairs : ComputableInPolyTime
      (fun inst : GammaEnc =>
        (List.range inst.2.length).map fun i => (i, inst.2.getD i defaultGammaEdge))
      encI (encList (encPair encUnary encGammaEdge)) :=
    (ComputableInPolyTime.mapWithInput (pt_range hMlen) hPairBody).of_enc_eq fun _ => rfl
  have hEdges := ComputableInPolyTime.flatMapWith
    (encP := encPair encIntBin encUnary) (encA := encPair encUnary encGammaEdge)
    (encB := encStrictEdge) gammaCopyQuad_polyTime (hM.prod hMlen) hPairs
  exact (hN.prod hEdges).of_enc_eq fun _ => rfl

private theorem proj4_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => proj4 p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  let encP := encPair encUnary (encList encUnary)
  let encPN := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : ℕ × List ℕ => p) encP encP := .id'
  have hIdQ : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q) encPN encPN := .id'
  have hW := pt_snd (pt_fst hIdQ)
  have h4I := pt_unaryMul (.const 4) (pt_snd hIdQ)
  have hBody := pt_unaryAdd
    (pt_unaryAdd
      (pt_unaryAdd (pt_getD 0 hW h4I) (pt_getD 0 hW (pt_unaryAdd h4I (.const 1))))
      (pt_getD 0 hW (pt_unaryAdd h4I (.const 2))))
    (pt_getD 0 hW (pt_unaryAdd h4I (.const 3)))
  exact (ComputableInPolyTime.mapWithInput (pt_range (pt_fst hIdP)) hBody).of_enc_eq fun _ => rfl

/-- **Polynomial-time certificate for `algMaxGammaSRTI` (Theorem 1)**. -/
theorem algMaxGammaSRTI_polyTime :
    ComputableInPolyTime algMaxGammaSRTI encGammaEnc (encList encUnary) := by
  have hId : ComputableInPolyTime (fun inst : GammaEnc => inst) encGammaEnc encGammaEnc := .id'
  have hMlen := pt_len (pt_snd hId)
  have hTan := tanList_polyTime.comp gammaCopyEnc_polyTime
  exact (proj4_polyTime.comp (hMlen.prod hTan)).of_enc_eq fun _ => rfl

private lemma gammaBound_bounds (inst : GammaEnc) (hv : inst.Valid) (i : Fin inst.2.length) :
    let e := inst.2[i]
    let M := gammaBound inst.2
    1 ≤ M ∧
    -M < e.2.1.1 ∧ e.2.1.1 < M ∧
    -M < e.2.1.2 ∧ e.2.1.2 < M ∧
    -M < e.2.1.1 - e.2.2.1.1 ∧ e.2.1.1 - e.2.2.1.1 < M ∧
    -M < e.2.1.2 - e.2.2.1.2 ∧ e.2.1.2 - e.2.2.1.2 < M ∧
    -M < e.2.1.1 - e.2.2.2.1 ∧ e.2.1.1 - e.2.2.2.1 < M ∧
    -M < e.2.1.2 - e.2.2.2.2 ∧ e.2.1.2 - e.2.2.2.2 < M := by
  dsimp only
  set e := inst.2[i]
  set f : GammaEdge → ℤ := fun x =>
    intAbsZ x.2.1.1 + intAbsZ x.2.1.2 + intAbsZ x.2.2.1.1 + intAbsZ x.2.2.1.2 +
      intAbsZ x.2.2.2.1 + intAbsZ x.2.2.2.2
  have hnn : ∀ x ∈ inst.2.map f, 0 ≤ x := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    have h1 := intAbsZ_nonneg y.2.1.1; have h2 := intAbsZ_nonneg y.2.1.2
    have h3 := intAbsZ_nonneg y.2.2.1.1; have h4 := intAbsZ_nonneg y.2.2.1.2
    have h5 := intAbsZ_nonneg y.2.2.2.1; have h6 := intAbsZ_nonneg y.2.2.2.2
    dsimp only [f]; linarith
  have hle : f e ≤ (inst.2.map f).sum :=
    list_le_sum_of_mem hnn (List.mem_map_of_mem (List.getElem_mem i.isLt))
  have h1 := abs_le_intAbsZ e.2.1.1; have h2 := abs_le_intAbsZ e.2.1.2
  have h3 := abs_le_intAbsZ e.2.2.1.1; have h4 := abs_le_intAbsZ e.2.2.1.2
  have h5 := abs_le_intAbsZ e.2.2.2.1; have h6 := abs_le_intAbsZ e.2.2.2.2
  have hp := hv.pref_nonneg i; have hg := hv.gamma_pos i; have hgd := hv.gamma_lt_delta i
  unfold gammaBound
  change 1 ≤ 1 + (inst.2.map f).sum ∧ _
  dsimp only [f] at hle
  refine ⟨by linarith, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma gammaEndpointKey_pos {M : ℤ} {m i r : ℕ} {p γ δ : ℤ}
    (hM : 0 < M) (h1 : -M < p) (h2 : -M < p - γ) (h3 : -M < p - δ) :
    0 < gammaEndpointKey M m i r p γ δ := by
  unfold gammaEndpointKey
  have h2M : 0 < 2 * M := by omega
  have htier : (0 : ℤ) ≤ if r == 3 then 0 else 1 := by split_ifs <;> norm_num
  have hadj : 0 ≤ (if r == 1 then p - γ else if r == 2 then p - δ else p) + M := by
    split_ifs <;> omega
  have hinner : 0 ≤ ((if r == 3 then (0 : ℤ) else 1) * (2 * M) +
      ((if r == 1 then p - γ else if r == 2 then p - δ else p) + M)) * 4 + (r : ℤ) := by
    have hmul : 0 ≤ (if r == 3 then (0 : ℤ) else 1) * (2 * M) := mul_nonneg htier (le_of_lt h2M)
    linarith [Nat.cast_nonneg (α := ℤ) r]
  have hm1 : (0 : ℤ) ≤ (m : ℤ) + 1 := by positivity
  nlinarith [Nat.cast_nonneg (α := ℤ) i]

private lemma gammaEndpointKey_lt_iff {M : ℤ} {m i₁ i₂ r₁ r₂ : ℕ} {p₁ γ₁ δ₁ p₂ γ₂ δ₂ : ℤ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m) (hr₁ : r₁ < 4) (hr₂ : r₂ < 4)
    (ha₁ : -M < (if r₁ == 1 then p₁ - γ₁ else if r₁ == 2 then p₁ - δ₁ else p₁) ∧
           (if r₁ == 1 then p₁ - γ₁ else if r₁ == 2 then p₁ - δ₁ else p₁) < M)
    (ha₂ : -M < (if r₂ == 1 then p₂ - γ₂ else if r₂ == 2 then p₂ - δ₂ else p₂) ∧
           (if r₂ == 1 then p₂ - γ₂ else if r₂ == 2 then p₂ - δ₂ else p₂) < M) :
    let t₁ : ℤ := if r₁ == 3 then 0 else 1
    let t₂ : ℤ := if r₂ == 3 then 0 else 1
    let a₁ : ℤ := if r₁ == 1 then p₁ - γ₁ else if r₁ == 2 then p₁ - δ₁ else p₁
    let a₂ : ℤ := if r₂ == 1 then p₂ - γ₂ else if r₂ == 2 then p₂ - δ₂ else p₂
    gammaEndpointKey M m i₁ r₁ p₁ γ₁ δ₁ < gammaEndpointKey M m i₂ r₂ p₂ γ₂ δ₂ ↔
      t₁ < t₂ ∨ (t₁ = t₂ ∧ (a₁ < a₂ ∨ (a₁ = a₂ ∧ (r₁ < r₂ ∨ (r₁ = r₂ ∧ i₁ < i₂))))) := by
  dsimp only [gammaEndpointKey]
  set t₁ : ℤ := if r₁ == 3 then 0 else 1
  set t₂ : ℤ := if r₂ == 3 then 0 else 1
  set a₁ : ℤ := if r₁ == 1 then p₁ - γ₁ else if r₁ == 2 then p₁ - δ₁ else p₁
  set a₂ : ℤ := if r₂ == 1 then p₂ - γ₂ else if r₂ == 2 then p₂ - δ₂ else p₂
  have hstep0 :
      ((t₁ * (2 * M) + (a₁ + M)) * 4 + (r₁ : ℤ)) * ((m : ℤ) + 1) + (i₁ : ℤ) + 1 <
      ((t₂ * (2 * M) + (a₂ + M)) * 4 + (r₂ : ℤ)) * ((m : ℤ) + 1) + (i₂ : ℤ) + 1 ↔
      ((t₁ * (2 * M) + (a₁ + M)) * 4 + (r₁ : ℤ)) * ((m : ℤ) + 1) + (i₁ : ℤ) <
      ((t₂ * (2 * M) + (a₂ + M)) * 4 + (r₂ : ℤ)) * ((m : ℤ) + 1) + (i₂ : ℤ) := by omega
  rw [hstep0,
    mixedRadix_lt_iff (R := (m : ℤ) + 1) (by omega) (by omega) (by omega) (by omega),
    mixedRadix_lt_iff (R := 4) (by omega) (by omega) (by omega) (by omega),
    mixedRadix_eq_iff (R := 4) (by omega) (by omega) (by omega) (by omega),
    mixedRadix_lt_iff (R := 2 * M) (by omega) (by omega) (by omega) (by omega),
    mixedRadix_eq_iff (R := 2 * M) (by omega) (by omega) (by omega) (by omega)]
  constructor
  · rintro (h | ⟨⟨⟨ht, ha⟩, hr⟩, hi⟩)
    · rcases h with h1 | ⟨⟨ht, ha⟩, hr⟩
      · rcases h1 with ht | ⟨ht, ha⟩
        · exact Or.inl ht
        · exact Or.inr ⟨ht, Or.inl (by omega)⟩
      · exact Or.inr ⟨ht, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
    · exact Or.inr ⟨ht, Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩⟩
  · rintro (ht | ⟨ht, ha | ⟨ha, hr | ⟨hr, hi⟩⟩⟩)
    · exact Or.inl (Or.inl (Or.inl ht))
    · exact Or.inl (Or.inl (Or.inr ⟨ht, by omega⟩))
    · exact Or.inl (Or.inr ⟨⟨ht, by omega⟩, by omega⟩)
    · exact Or.inr ⟨⟨⟨ht, by omega⟩, by omega⟩, by omega⟩

private lemma gammaCopyEnc_length (inst : GammaEnc) :
    (gammaCopyEnc inst).2.length = 4 * inst.2.length := by
  unfold gammaCopyEnc
  rw [length_flatMap_const _ _ 4 (fun _ _ => by simp), List.length_map, List.length_range]

private lemma gammaCopyEnc_getElem (inst : GammaEnc) (idx : Fin (gammaCopyEnc inst).2.length) :
    (gammaCopyEnc inst).2[idx] =
      gammaCopyEdge (gammaBound inst.2) inst.2.length (idx.val / 4) (idx.val % 4)
        (inst.2[idx.val / 4]'(by
          have := idx.isLt; have := gammaCopyEnc_length inst; omega)) := by
  have hidx' : idx.val < 4 * inst.2.length := by
    have := idx.isLt; have := gammaCopyEnc_length inst; omega
  have hdiv : idx.val / 4 < inst.2.length := by omega
  have hmod : idx.val % 4 < 4 := Nat.mod_lt _ (by omega)
  have hlt : idx.val < (((List.range inst.2.length).map fun i =>
      (i, inst.2.getD i defaultGammaEdge)).flatMap fun ie =>
      [0, 1, 2, 3].map fun k =>
        gammaCopyEdge (gammaBound inst.2) inst.2.length ie.1 k ie.2).length := idx.isLt
  trans (((List.range inst.2.length).map fun i =>
      (i, inst.2.getD i defaultGammaEdge)).flatMap fun ie =>
      [0, 1, 2, 3].map fun k =>
        gammaCopyEdge (gammaBound inst.2) inst.2.length ie.1 k ie.2)[idx.val]'hlt
  · rfl
  · rw [getElem_flatMap_const _ _ 4 (by omega) (fun _ _ => by simp) idx.val hlt (by simp [hdiv])]
    simp only [List.getElem_map, List.getElem_range, getD_of_lt _ _ hdiv]
    have h4 : ([0, 1, 2, 3] : List ℕ)[idx.val % 4]'(by simpa using hmod) = idx.val % 4 := by
      have : idx.val % 4 = 0 ∨ idx.val % 4 = 1 ∨ idx.val % 4 = 2 ∨ idx.val % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    rw [h4]

private lemma gammaCopyEnc_valid (inst : GammaEnc) (hv : inst.Valid) :
    (gammaCopyEnc inst).Valid := by
  refine ⟨fun idx => ?_, fun idx => ?_, fun idx => ?_, fun w idx₁ idx₂ _ _ hne => ?_⟩
  · rw [gammaCopyEnc_getElem inst idx]
    have hdiv : idx.val / 4 < inst.2.length := by
      have := idx.isLt; have := gammaCopyEnc_length inst; omega
    exact hv.endpoints_lt ⟨idx.val / 4, hdiv⟩
  · rw [gammaCopyEnc_getElem inst idx]
    have hdiv : idx.val / 4 < inst.2.length := by
      have := idx.isLt; have := gammaCopyEnc_length inst; omega
    exact hv.loopless ⟨idx.val / 4, hdiv⟩
  · rw [gammaCopyEnc_getElem inst idx]
    have hdiv : idx.val / 4 < inst.2.length := by
      have := idx.isLt; have := gammaCopyEnc_length inst; omega
    obtain ⟨hM, hp1L, _, hp2L, _, hg1L, _, hg2L, _, hd1L, _, hd2L, _⟩ :=
      gammaBound_bounds inst hv ⟨idx.val / 4, hdiv⟩
    exact ⟨gammaEndpointKey_pos (by omega) hp1L hg1L hd1L,
      gammaEndpointKey_pos (by omega) hp2L hg2L hd2L⟩
  · have hlen := gammaCopyEnc_length inst
    have hd₁ : idx₁.val / 4 < inst.2.length := by have := idx₁.isLt; omega
    have hd₂ : idx₂.val / 4 < inst.2.length := by have := idx₂.isLt; omega
    have hm₁ : idx₁.val % 4 < 4 := Nat.mod_lt _ (by omega)
    have hm₂ : idx₂.val % 4 < 4 := Nat.mod_lt _ (by omega)
    obtain ⟨_, hp1L₁, hp1U₁, hp2L₁, hp2U₁, hg1L₁, hg1U₁, hg2L₁, hg2U₁,
      hd1L₁, hd1U₁, hd2L₁, hd2U₁⟩ := gammaBound_bounds inst hv ⟨idx₁.val / 4, hd₁⟩
    obtain ⟨_, hp1L₂, hp1U₂, hp2L₂, hp2U₂, hg1L₂, hg1U₂, hg2L₂, hg2U₂,
      hd1L₂, hd1U₂, hd2L₂, hd2U₂⟩ := gammaBound_bounds inst hv ⟨idx₂.val / 4, hd₂⟩
    rw [gammaCopyEnc_getElem inst idx₁, gammaCopyEnc_getElem inst idx₂]
    simp only [edgePref_eq]; unfold gammaCopyEdge; dsimp only
    have hlt_or : ∀ (r₁ r₂ : ℕ) (p₁ γ₁ δ₁ p₂ γ₂ δ₂ : ℤ),
        r₁ < 4 → r₂ < 4 →
        (-gammaBound inst.2 < p₁ ∧ p₁ < gammaBound inst.2) →
        (-gammaBound inst.2 < p₁ - γ₁ ∧ p₁ - γ₁ < gammaBound inst.2) →
        (-gammaBound inst.2 < p₁ - δ₁ ∧ p₁ - δ₁ < gammaBound inst.2) →
        (-gammaBound inst.2 < p₂ ∧ p₂ < gammaBound inst.2) →
        (-gammaBound inst.2 < p₂ - γ₂ ∧ p₂ - γ₂ < gammaBound inst.2) →
        (-gammaBound inst.2 < p₂ - δ₂ ∧ p₂ - δ₂ < gammaBound inst.2) →
        (idx₁.val / 4 = idx₂.val / 4 → r₁ ≠ r₂) →
        gammaEndpointKey (gammaBound inst.2) inst.2.length (idx₁.val / 4) r₁ p₁ γ₁ δ₁ ≠
          gammaEndpointKey (gammaBound inst.2) inst.2.length (idx₂.val / 4) r₂ p₂ γ₂ δ₂ := by
      intro r₁ r₂ p₁ γ₁ δ₁ p₂ γ₂ δ₂ hr₁ hr₂ hp1 hg1 hd1 hp2 hg2 hd2 hdiff heq
      have hna₁ : -gammaBound inst.2 <
          (if r₁ == 1 then p₁ - γ₁ else if r₁ == 2 then p₁ - δ₁ else p₁) ∧
          (if r₁ == 1 then p₁ - γ₁ else if r₁ == 2 then p₁ - δ₁ else p₁) < gammaBound inst.2 := by
        split_ifs <;> assumption
      have hna₂ : -gammaBound inst.2 <
          (if r₂ == 1 then p₂ - γ₂ else if r₂ == 2 then p₂ - δ₂ else p₂) ∧
          (if r₂ == 1 then p₂ - γ₂ else if r₂ == 2 then p₂ - δ₂ else p₂) < gammaBound inst.2 := by
        split_ifs <;> assumption
      have h1 := (gammaEndpointKey_lt_iff hd₁ hd₂ hr₁ hr₂ hna₁ hna₂).not.mp (by omega)
      have h2 := (gammaEndpointKey_lt_iff hd₂ hd₁ hr₂ hr₁ hna₂ hna₁).not.mp (by omega)
      push Not at h1 h2
      rcases lt_trichotomy (if r₁ == 3 then (0 : ℤ) else 1) (if r₂ == 3 then 0 else 1)
        with ht | ht | ht
      · have := h1.1; omega
      · rcases lt_trichotomy (if r₁ == 1 then p₁ - γ₁ else if r₁ == 2 then p₁ - δ₁ else p₁)
          (if r₂ == 1 then p₂ - γ₂ else if r₂ == 2 then p₂ - δ₂ else p₂) with ha | ha | ha
        · have := (h1.2 ht).1; omega
        · rcases lt_trichotomy r₁ r₂ with hr | hr | hr
          · have := ((h1.2 ht).2 ha).1; omega
          · rcases lt_trichotomy (idx₁.val / 4) (idx₂.val / 4) with hi | hi | hi
            · have := ((h1.2 ht).2 ha).2 hr; omega
            · exact hdiff hi hr
            · have := ((h2.2 ht.symm).2 ha.symm).2 hr.symm; omega
          · have := ((h2.2 ht.symm).2 ha.symm).1; omega
        · have := (h2.2 ht.symm).1; omega
      · have := h2.1; omega
    split_ifs with h1 h2 h2
    · exact hlt_or _ _ _ _ _ _ _ _ hm₁ hm₂ ⟨hp1L₁, hp1U₁⟩ ⟨hg1L₁, hg1U₁⟩ ⟨hd1L₁, hd1U₁⟩
        ⟨hp1L₂, hp1U₂⟩ ⟨hg1L₂, hg1U₂⟩ ⟨hd1L₂, hd1U₂⟩ (fun hd hm => hne (Fin.ext (by omega)))
    · exact hlt_or _ _ _ _ _ _ _ _ hm₁ (by omega) ⟨hp1L₁, hp1U₁⟩ ⟨hg1L₁, hg1U₁⟩ ⟨hd1L₁, hd1U₁⟩
        ⟨hp2L₂, hp2U₂⟩ ⟨hg2L₂, hg2U₂⟩ ⟨hd2L₂, hd2U₂⟩
        (fun hd _ => by simp only [beq_iff_eq] at h1 h2; exact h2 (by simpa [hd] using h1))
    · exact hlt_or _ _ _ _ _ _ _ _ (by omega) hm₂ ⟨hp2L₁, hp2U₁⟩ ⟨hg2L₁, hg2U₁⟩ ⟨hd2L₁, hd2U₁⟩
        ⟨hp1L₂, hp1U₂⟩ ⟨hg1L₂, hg1U₂⟩ ⟨hd1L₂, hd1U₂⟩
        (fun hd _ => by simp only [beq_iff_eq] at h1 h2; exact h1 (by simpa [← hd] using h2))
    · exact hlt_or _ _ _ _ _ _ _ _ (by omega) (by omega) ⟨hp2L₁, hp2U₁⟩ ⟨hg2L₁, hg2U₁⟩
        ⟨hd2L₁, hd2U₁⟩ ⟨hp2L₂, hp2U₂⟩ ⟨hg2L₂, hg2U₂⟩ ⟨hd2L₂, hd2U₂⟩
        (fun hd hm => hne (Fin.ext (by omega)))

/-- **Semantic soundness of `algMaxGammaSRTI` (Theorem 1, `thm:maxsrti`, `main.tex:370-372`)**:
for every valid encoded `Max-γ-fSRTI` instance `inst`, decoding `algMaxGammaSRTI inst` yields a
`γ`-stable half-matching achieving a `3/2`-approximation to the maximum size of any `γ`-stable
fractional-matching. -/
theorem algMaxGammaSRTI_sound (inst : GammaEnc) (hv : inst.Valid) :
    let I := inst.toInstance hv
    let M := decodeHalfMatching inst.2.length (algMaxGammaSRTI inst)
    IsHalfMatching I.graph M ∧
    I.IsGammaStable M ∧
    ∀ N : Fin inst.2.length → ℝ, I.IsGammaStable N →
      matchingSize N ≤ (3 / 2 : ℝ) * matchingSize M := by
  let I := inst.toInstance hv
  let GEnc := gammaCopyEnc inst
  have hGv : GEnc.Valid := gammaCopyEnc_valid inst hv
  let I₁ : StrictRoommatesInstance (Fin inst.1) (Fin GEnc.2.length) := GEnc.toInstance hGv
  let orient : Fin inst.2.length → Fin inst.1 := fun i => ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩
  have horient : ∀ i, I.graph.Inc i (orient i) := fun i => by
    rw [Multigraph.inc_iff]; exact Sym2.mem_mk_left _ _
  have heIdx : Function.Injective (Fin.val : Fin inst.2.length → ℕ) := fun _ _ h => Fin.ext h
  let I₂ := gammaCopyInstance I orient heIdx
  have hlen : GEnc.2.length = 4 * inst.2.length := gammaCopyEnc_length inst
  let eIso : Fin GEnc.2.length ≃ Fin inst.2.length × Fin 4 :=
    { toFun := fun idx => (⟨idx.val / 4, by have := idx.isLt; omega⟩,
        ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩)
      invFun := fun c => ⟨4 * c.1.val + c.2.val, by have := c.1.isLt; have := c.2.isLt; omega⟩
      left_inv := fun idx => Fin.ext (by dsimp only; omega)
      right_inv := fun c => Prod.ext (Fin.ext (by dsimp only; have := c.2.isLt; omega))
        (Fin.ext (by dsimp only; have := c.2.isLt; omega)) }
  have hlink : ∀ (idx : Fin GEnc.2.length) (u v : Fin inst.1),
      I₁.graph.IsLink idx u v ↔ I₂.graph.IsLink (eIso idx) u v := by
    intro idx u v
    rw [gammaCopyInstance_isLink, Multigraph.isLink_iff, Multigraph.isLink_iff]
    have hget := gammaCopyEnc_getElem inst idx
    have hd : idx.val / 4 < inst.2.length := by have := idx.isLt; omega
    have hu : (GEnc.2[idx]).1.1 = (inst.2[idx.val / 4]'hd).1.1 := by rw [hget]; rfl
    have hv' : (GEnc.2[idx]).1.2 = (inst.2[idx.val / 4]'hd).1.2 := by rw [hget]; rfl
    have hl1 := GEnc.toInstance_isLink hGv idx
    rw [Multigraph.isLink_iff] at hl1
    change I₁.graph.ends idx = s(u, v) ↔
      s(⟨(inst.2[idx.val / 4]'hd).1.1, _⟩, ⟨(inst.2[idx.val / 4]'hd).1.2, _⟩) = s(u, v)
    change (GEnc.toInstance hGv).graph.ends idx = s(u, v) ↔ _
    rw [hl1]
    simp only [hu, hv']
    exact Iff.rfl
  have hord : ∀ (w : Fin inst.1) (idx₁ idx₂ : Fin GEnc.2.length),
      I₁.graph.Inc idx₁ w → I₁.graph.Inc idx₂ w →
      (I₁.pref w idx₁ < I₁.pref w idx₂ ↔ I₂.pref w (eIso idx₁) < I₂.pref w (eIso idx₂)) := by
    intro w idx₁ idx₂ hi₁ hi₂
    have hinc₁ : edgeInc GEnc.2[idx₁] w.val = true := (GEnc.toInstance_inc_iff hGv idx₁ w).mp hi₁
    have hinc₂ : edgeInc GEnc.2[idx₂] w.val = true := (GEnc.toInstance_inc_iff hGv idx₂ w).mp hi₂
    have hd₁ : idx₁.val / 4 < inst.2.length := by have := idx₁.isLt; omega
    have hd₂ : idx₂.val / 4 < inst.2.length := by have := idx₂.isLt; omega
    have hpref₁ : I₁.pref w idx₁ = (edgePref GEnc.2[idx₁] w.val : ℝ) :=
      GEnc.toInstance_pref_of_inc hGv hinc₁
    have hpref₂ : I₁.pref w idx₂ = (edgePref GEnc.2[idx₂] w.val : ℝ) :=
      GEnc.toInstance_pref_of_inc hGv hinc₂
    rw [hpref₁, hpref₂, Int.cast_lt, gammaCopyInstance_pref_lt_iff]
    have hcomp : ∀ (idx : Fin GEnc.2.length) (hd : idx.val / 4 < inst.2.length)
        (hinc : edgeInc GEnc.2[idx] w.val = true),
        let i : Fin inst.2.length := ⟨idx.val / 4, hd⟩
        let e := inst.2[idx.val / 4]'hd
        let r : ℕ := (gammaRole orient w i ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩).val
        let p : ℤ := if e.1.1 == w.val then e.2.1.1 else e.2.1.2
        let γ : ℤ := if e.1.1 == w.val then e.2.2.1.1 else e.2.2.1.2
        let δ : ℤ := if e.1.1 == w.val then e.2.2.2.1 else e.2.2.2.2
        edgePref GEnc.2[idx] w.val =
          gammaEndpointKey (gammaBound inst.2) inst.2.length i.val r p γ δ ∧
        (gammaTier orient w (eIso idx) : ℤ) = (if r == 3 then 0 else 1) ∧
        gammaVal I orient w (eIso idx) =
          ((if r == 1 then p - γ else if r == 2 then p - δ else p : ℤ) : ℝ) ∧
        -gammaBound inst.2 < (if r == 1 then p - γ else if r == 2 then p - δ else p) ∧
        (if r == 1 then p - γ else if r == 2 then p - δ else p) < gammaBound inst.2 := by
      intro idx hd hinc
      have hget := gammaCopyEnc_getElem inst idx
      have hinc' : (inst.2[idx.val / 4]'hd).1.1 == w.val ∨
          (inst.2[idx.val / 4]'hd).1.2 == w.val := by
        rw [hget] at hinc
        simpa [edgeInc_eq, gammaCopyEdge, Bool.or_eq_true] using hinc
      obtain ⟨_, hp1L, hp1U, hp2L, hp2U, hg1L, hg1U, hg2L, hg2U, hd1L, hd1U, hd2L, hd2U⟩ :=
        gammaBound_bounds inst hv ⟨idx.val / 4, hd⟩
      have hrole_eq : (gammaRole orient w ⟨idx.val / 4, hd⟩
          ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩).val =
          if (inst.2[idx.val / 4]'hd).1.1 == w.val then idx.val % 4 else 3 - idx.val % 4 := by
        by_cases hw : w = orient ⟨idx.val / 4, hd⟩
        · have hbeq : ((inst.2[idx.val / 4]'hd).1.1 == w.val) = true := by
            simp only [beq_iff_eq]; exact (congrArg Fin.val hw).symm
          rw [gammaRole_of_eq orient hw, hbeq]; simp
        · have hbeq : ((inst.2[idx.val / 4]'hd).1.1 == w.val) = false := by
            simp only [beq_eq_false_iff_ne]; intro heq; exact hw (Fin.ext heq.symm)
          rw [gammaRole_of_ne orient hw, hbeq]; simp
      have htier_eq : (gammaTier orient w (eIso idx) : ℤ) =
          if (gammaRole orient w ⟨idx.val / 4, hd⟩
            ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩).val == 3 then 0 else 1 := by
        rw [gammaTier_eq_ite]
        change ((if (gammaRole orient w ⟨idx.val / 4, hd⟩
            ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩).val = 3 then 0 else 1 : ℕ) : ℤ) = _
        simp only [beq_iff_eq]; split_ifs <;> rfl
      have hval_eq : gammaVal I orient w (eIso idx) =
          ((if (gammaRole orient w ⟨idx.val / 4, hd⟩
                ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩).val == 1 then
              (if (inst.2[idx.val / 4]'hd).1.1 == w.val then (inst.2[idx.val / 4]'hd).2.1.1
                else (inst.2[idx.val / 4]'hd).2.1.2) -
              (if (inst.2[idx.val / 4]'hd).1.1 == w.val then (inst.2[idx.val / 4]'hd).2.2.1.1
                else (inst.2[idx.val / 4]'hd).2.2.1.2)
            else if (gammaRole orient w ⟨idx.val / 4, hd⟩
                ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩).val == 2 then
              (if (inst.2[idx.val / 4]'hd).1.1 == w.val then (inst.2[idx.val / 4]'hd).2.1.1
                else (inst.2[idx.val / 4]'hd).2.1.2) -
              (if (inst.2[idx.val / 4]'hd).1.1 == w.val then (inst.2[idx.val / 4]'hd).2.2.2.1
                else (inst.2[idx.val / 4]'hd).2.2.2.2)
            else
              (if (inst.2[idx.val / 4]'hd).1.1 == w.val then (inst.2[idx.val / 4]'hd).2.1.1
                else (inst.2[idx.val / 4]'hd).2.1.2) : ℤ) : ℝ) := by
        rw [gammaVal_eq_ite]
        have hIp : I.pref w ⟨idx.val / 4, hd⟩ =
            ((if (inst.2[idx.val / 4]'hd).1.1 == w.val then (inst.2[idx.val / 4]'hd).2.1.1
              else (inst.2[idx.val / 4]'hd).2.1.2 : ℤ) : ℝ) := by
          change (if (inst.2[idx.val / 4]'hd).1.1 == w.val then ((inst.2[idx.val / 4]'hd).2.1.1 : ℝ)
            else if (inst.2[idx.val / 4]'hd).1.2 == w.val then ((inst.2[idx.val / 4]'hd).2.1.2 : ℝ)
            else 0) = _
          rcases hinc' with h1 | h2
          · simp only [h1, ↓reduceIte]
          · by_cases h1 : (inst.2[idx.val / 4]'hd).1.1 == w.val
            · simp only [h1, ↓reduceIte]
            · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        have hIg : I.gamma w ⟨idx.val / 4, hd⟩ =
            ((if (inst.2[idx.val / 4]'hd).1.1 == w.val then (inst.2[idx.val / 4]'hd).2.2.1.1
              else (inst.2[idx.val / 4]'hd).2.2.1.2 : ℤ) : ℝ) := by
          change (if (inst.2[idx.val / 4]'hd).1.1 == w.val then
            ((inst.2[idx.val / 4]'hd).2.2.1.1 : ℝ) else ((inst.2[idx.val / 4]'hd).2.2.1.2 : ℝ)) = _
          split_ifs <;> rfl
        have hId : I.delta w ⟨idx.val / 4, hd⟩ =
            ((if (inst.2[idx.val / 4]'hd).1.1 == w.val then (inst.2[idx.val / 4]'hd).2.2.2.1
              else (inst.2[idx.val / 4]'hd).2.2.2.2 : ℤ) : ℝ) := by
          change (if (inst.2[idx.val / 4]'hd).1.1 == w.val then
            ((inst.2[idx.val / 4]'hd).2.2.2.1 : ℝ) else ((inst.2[idx.val / 4]'hd).2.2.2.2 : ℝ)) = _
          split_ifs <;> rfl
        change (if (gammaRole orient w ⟨idx.val / 4, hd⟩
              ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩).val = 1 then
            I.pref w ⟨idx.val / 4, hd⟩ - I.gamma w ⟨idx.val / 4, hd⟩
          else if (gammaRole orient w ⟨idx.val / 4, hd⟩
              ⟨idx.val % 4, Nat.mod_lt _ (by omega)⟩).val = 2 then
            I.pref w ⟨idx.val / 4, hd⟩ - I.delta w ⟨idx.val / 4, hd⟩
          else I.pref w ⟨idx.val / 4, hd⟩) = _
        rw [hIp, hIg, hId]
        simp only [beq_iff_eq]
        split_ifs <;> simp [Int.cast_sub]
      refine ⟨?_, htier_eq, hval_eq, ?_, ?_⟩
      · rw [hget, hrole_eq, edgePref_eq]; unfold gammaCopyEdge; dsimp only
        by_cases hw : ((inst.2[idx.val / 4]'hd).1.1 == w.val) = true
        · simp [hw]
        · simp [hw]
      · by_cases hw : ((inst.2[idx.val / 4]'hd).1.1 == w.val) = true
        · simp only [hw, ↓reduceIte]; split_ifs <;> assumption
        · simp only [hw]; split_ifs <;> assumption
      · by_cases hw : ((inst.2[idx.val / 4]'hd).1.1 == w.val) = true
        · simp only [hw, ↓reduceIte]; split_ifs <;> assumption
        · simp only [hw]; split_ifs <;> assumption
    obtain ⟨he1, ht1, hv1, hlo1, hhi1⟩ := hcomp idx₁ hd₁ hinc₁
    obtain ⟨he2, ht2, hv2, hlo2, hhi2⟩ := hcomp idx₂ hd₂ hinc₂
    have hkey := gammaEndpointKey_lt_iff hd₁ hd₂
      (gammaRole orient w ⟨idx₁.val / 4, hd₁⟩ ⟨idx₁.val % 4, Nat.mod_lt _ (by omega)⟩).isLt
      (gammaRole orient w ⟨idx₂.val / 4, hd₂⟩ ⟨idx₂.val % 4, Nat.mod_lt _ (by omega)⟩).isLt
      ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩
    dsimp only at hkey
    rw [he1, he2, hkey]
    rw [gammaCopyLt_iff]
    rw [← ht1, ← ht2, hv1, hv2]
    simp only [Nat.cast_lt, Nat.cast_inj, Int.cast_lt, Int.cast_inj]
    rfl
  obtain ⟨hM₁_half, hM₁_stab⟩ := tanList_sound GEnc hGv
  obtain ⟨hM₂_half, hM₂_stab⟩ :=
    StrictRoommatesInstance.isWeaklyStable_of_orderIso (I₁ := I₁) eIso hlink hord hM₁_half hM₁_stab
  have hproj : decodeHalfMatching inst.2.length (algMaxGammaSRTI inst) =
      metaProjection Prod.fst (fun c => decodeHalfMatching GEnc.2.length (tanList GEnc)
        (eIso.symm c)) := by
    funext i
    rw [decodeHalfMatching_eq, metaProjection_eq]
    unfold algMaxGammaSRTI proj4
    rw [getD_of_lt _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    have hsum : ∑ c ∈ Finset.univ.filter (fun c : Fin inst.2.length × Fin 4 => c.1 = i),
        decodeHalfMatching GEnc.2.length (tanList GEnc) (eIso.symm c) =
        ∑ k : Fin 4, decodeHalfMatching GEnc.2.length (tanList GEnc) (eIso.symm (i, k)) :=
      (Finset.sum_bij (fun k _ => (i, k))
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).2)
        (fun c hc => ⟨c.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hc).2.symm rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum, Fin.sum_univ_four]
    simp only [decodeHalfMatching_eq, eIso, Equiv.coe_fn_symm_mk,
      show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
      show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl,
      Nat.add_zero, GEnc]
    push_cast
    ring
  rw [hproj]
  exact thm_maxsrti_of_stable I horient heIdx hM₂_half hM₂_stab

end AlgMaxGammaSRTI

/-! ### Algorithm 2: `Max-fSRTI` (Theorem 2, `thm:maxsrtisimple`) -/

section AlgMaxSRTI

/-- Encoded `Max-fSRTI` instance `(n, edges)` allowing preference ties (`0 ≤ p_u, p_v`). -/
abbrev WeakEnc := ℕ × List EncEdge

/-- Bit-string encoding for a `Max-fSRTI` instance. -/
abbrev encWeakEnc : WeakEnc ↪ List Bool := encStrictEnc

/-- Validity predicate for an encoded `Max-fSRTI` instance: loopless multigraph on `Fin n` with
nonnegative integer endpoint preferences (ties allowed). -/
structure WeakEnc.Valid (inst : WeakEnc) : Prop where
  /-- Both endpoints of every edge lie in `Fin inst.1`. -/
  endpoints_lt : ∀ i : Fin inst.2.length, (inst.2[i]).1.1 < inst.1 ∧ (inst.2[i]).1.2 < inst.1
  /-- Every edge links two distinct vertices. -/
  loopless : ∀ i : Fin inst.2.length, (inst.2[i]).1.1 ≠ (inst.2[i]).1.2
  /-- Nonnegative endpoint preferences. -/
  pref_nonneg : ∀ i : Fin inst.2.length, 0 ≤ (inst.2[i]).2.1 ∧ 0 ≤ (inst.2[i]).2.2

/-- Decoded `RoommatesInstance` associated with a valid `WeakEnc`. -/
def WeakEnc.toInstance (inst : WeakEnc) (hv : inst.Valid) :
    RoommatesInstance (Fin inst.1) (Fin inst.2.length) where
  graph := {
    ends := fun i =>
      s(⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩, ⟨(inst.2[i]).1.2, (hv.endpoints_lt i).2⟩)
  }
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro i
    simp only [Sym2.mk_isDiag_iff, Fin.ext_iff]
    exact hv.loopless i
  pref := fun w i =>
    if (inst.2[i]).1.1 == w.val then ((inst.2[i]).2.1 : ℝ)
    else if (inst.2[i]).1.2 == w.val then ((inst.2[i]).2.2 : ℝ) else 0
  pref_nonneg := fun w i _ => by
    have hnn := hv.pref_nonneg i
    split_ifs
    · exact_mod_cast hnn.1
    · exact_mod_cast hnn.2
    · exact le_refl 0
  prefEmpty := fun _ => 0
  prefEmpty_nonpos := fun _ => le_refl 0

/-- Strict integer preference key encoding the lexicographic `(tier, p, 2 - r, edgeIdx)` order
of `weakCopyInstance` at a single endpoint (`main.tex:410-412`). -/
@[expose] def weakEndpointKey (M : ℤ) (m i r : ℕ) (p : ℤ) : ℤ :=
  let tier : ℤ := if r == 2 then 0 else 1
  let rScore : ℤ := ((2 - r : ℕ) : ℤ)
  ((tier * M + p) * 3 + rScore) * ((m : ℤ) + 1) + (i : ℤ) + 1

/-- Constructs the `k`-th parallel copy (`k ∈ {0, 1, 2}`) of edge `i` for `Max-fSRTI`. -/
@[expose] def weakCopyEdge (M : ℤ) (m i k : ℕ) (e : EncEdge) : EncEdge :=
  (e.1, (weakEndpointKey M m i k e.2.1, weakEndpointKey M m i (2 - k) e.2.2))

/-- Executable reduction from a `Max-fSRTI` instance to its 3-copy strict roommates instance. -/
@[expose] def weakCopyEnc (inst : WeakEnc) : StrictEnc :=
  let m := inst.2.length
  let M := edgePrefBound inst.2
  (inst.1, ((List.range m).map fun i => (i, inst.2.getD i defaultEncEdge)).flatMap fun ie =>
    [0, 1, 2].map fun k => weakCopyEdge M m ie.1 k ie.2)

/-- Projects doubled 3-copy half-matching weights back to the `m` original edges. -/
@[expose] def proj3 (m : ℕ) (w : List ℕ) : List ℕ :=
  (List.range m).map fun i =>
    w.getD (3 * i) 0 + w.getD (3 * i + 1) 0 + w.getD (3 * i + 2) 0

/-- **Executable polynomial-time algorithm for `Max-fSRTI` (Theorem 2, `thm:maxsrtisimple`)**:
constructs the simpler 3-copy strict roommates instance, runs Tan's algorithm `tanList`, and
projects the resulting doubled half-matching back to the original edges. -/
@[expose] def algMaxSRTI (inst : WeakEnc) : List ℕ :=
  proj3 inst.2.length (tanList (weakCopyEnc inst))

private theorem weakKeyOf {γ : Type} {eI : γ ↪ List Bool} (r : ℕ)
    {M : γ → ℤ} {m i : γ → ℕ} {p : γ → ℤ}
    (hM : ComputableInPolyTime M eI encIntBin)
    (hm : ComputableInPolyTime m eI encUnary)
    (hi : ComputableInPolyTime i eI encUnary)
    (hp : ComputableInPolyTime p eI encIntBin) :
    ComputableInPolyTime (fun x => weakEndpointKey (M x) (m x) (i x) r (p x)) eI encIntBin := by
  unfold weakEndpointKey
  exact pt_intAdd
    (pt_intAdd
      (pt_intMul
        (pt_intAdd
          (pt_intMul
            (pt_intAdd (pt_intMul (.const (if r == 2 then (0 : ℤ) else 1)) hM) hp)
            (.const 3))
          (.const ((2 - r : ℕ) : ℤ)))
        (pt_intAdd (pt_natCast hm) (.const 1)))
      (pt_natCast hi))
    (.const 1)

private theorem weakCopyEdge_polyTime (k : ℕ) :
    ComputableInPolyTime
      (fun q : (ℤ × ℕ) × (ℕ × EncEdge) => weakCopyEdge q.1.1 q.1.2 q.2.1 k q.2.2)
      (encPair (encPair encIntBin encUnary) (encPair encUnary encStrictEdge)) encStrictEdge := by
  let encQ := encPair (encPair encIntBin encUnary) (encPair encUnary encStrictEdge)
  have hId : ComputableInPolyTime (fun q : (ℤ × ℕ) × (ℕ × EncEdge) => q) encQ encQ := .id'
  have hM := pt_fst (pt_fst hId)
  have hm := pt_snd (pt_fst hId)
  have hI := pt_fst (pt_snd hId)
  have hE := pt_snd (pt_snd hId)
  have hP := pt_snd hE
  exact ((pt_fst hE).prod ((weakKeyOf k hM hm hI (pt_fst hP)).prod
    (weakKeyOf (2 - k) hM hm hI (pt_snd hP)))).of_enc_eq fun _ => rfl

private theorem weakCopyTriple_polyTime :
    ComputableInPolyTime
      (fun q : (ℤ × ℕ) × (ℕ × EncEdge) =>
        [0, 1, 2].map fun k => weakCopyEdge q.1.1 q.1.2 q.2.1 k q.2.2)
      (encPair (encPair encIntBin encUnary) (encPair encUnary encStrictEdge))
      (encList encStrictEdge) :=
  ComputableInPolyTime.mapConst [0, 1, 2] fun k _ => weakCopyEdge_polyTime k

private theorem weakCopyEnc_polyTime :
    ComputableInPolyTime weakCopyEnc encWeakEnc encStrictEnc := by
  let encI := encWeakEnc
  have hId : ComputableInPolyTime (fun inst : WeakEnc => inst) encI encI := .id'
  have hEs := pt_snd hId
  have hMlen := pt_len hEs
  have hM := edgePrefBound_polyTime.comp hEs
  let encIN := encPair encI encUnary
  have hIdQ : ComputableInPolyTime (fun q : WeakEnc × ℕ => q) encIN encIN := .id'
  have hPairs : ComputableInPolyTime
      (fun inst : WeakEnc =>
        (List.range inst.2.length).map fun i => (i, inst.2.getD i defaultEncEdge))
      encI (encList (encPair encUnary encStrictEdge)) :=
    (ComputableInPolyTime.mapWithInput (pt_range hMlen)
      ((pt_snd hIdQ).prod (pt_getD defaultEncEdge (pt_snd (pt_fst hIdQ)) (pt_snd hIdQ)))).of_enc_eq
      fun _ => rfl
  have hEdges := ComputableInPolyTime.flatMapWith
    (encP := encPair encIntBin encUnary) (encA := encPair encUnary encStrictEdge)
    (encB := encStrictEdge) weakCopyTriple_polyTime (hM.prod hMlen) hPairs
  exact ((pt_fst hId).prod hEdges).of_enc_eq fun _ => rfl

private theorem proj3_polyTime :
    ComputableInPolyTime (fun p : ℕ × List ℕ => proj3 p.1 p.2)
      (encPair encUnary (encList encUnary)) (encList encUnary) := by
  let encP := encPair encUnary (encList encUnary)
  let encPN := encPair encP encUnary
  have hIdP : ComputableInPolyTime (fun p : ℕ × List ℕ => p) encP encP := .id'
  have hIdQ : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => q) encPN encPN := .id'
  have hW := pt_snd (pt_fst hIdQ)
  have h3I := pt_unaryMul (.const 3) (pt_snd hIdQ)
  have hBody := pt_unaryAdd
    (pt_unaryAdd (pt_getD 0 hW h3I) (pt_getD 0 hW (pt_unaryAdd h3I (.const 1))))
    (pt_getD 0 hW (pt_unaryAdd h3I (.const 2)))
  exact (ComputableInPolyTime.mapWithInput (pt_range (pt_fst hIdP)) hBody).of_enc_eq fun _ => rfl

/-- **Polynomial-time certificate for `algMaxSRTI` (Theorem 2)**. -/
theorem algMaxSRTI_polyTime :
    ComputableInPolyTime algMaxSRTI encWeakEnc (encList encUnary) := by
  have hId : ComputableInPolyTime (fun inst : WeakEnc => inst) encWeakEnc encWeakEnc := .id'
  exact (proj3_polyTime.comp
    ((pt_len (pt_snd hId)).prod (tanList_polyTime.comp weakCopyEnc_polyTime))).of_enc_eq
      fun _ => rfl

private lemma weakEndpointKey_pos {M : ℤ} {m i r : ℕ} {p : ℤ} (hM : 0 ≤ M) (hp : 0 ≤ p) :
    0 < weakEndpointKey M m i r p := by
  unfold weakEndpointKey
  have ht : (0 : ℤ) ≤ if r == 2 then 0 else 1 := by split_ifs <;> norm_num
  have h1 : 0 ≤ (if r == 2 then (0 : ℤ) else 1) * M + p := by
    linarith [mul_nonneg ht hM]
  have h2 : 0 ≤ ((if r == 2 then (0 : ℤ) else 1) * M + p) * 3 + ((2 - r : ℕ) : ℤ) := by
    linarith [Nat.cast_nonneg (α := ℤ) (2 - r)]
  have hm : (0 : ℤ) ≤ (m : ℤ) + 1 := by positivity
  nlinarith [Nat.cast_nonneg (α := ℤ) i]

private lemma weakEndpointKey_lt_iff {M : ℤ} {m i₁ i₂ r₁ r₂ : ℕ} {p₁ p₂ : ℤ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m) (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (hp₁ : 0 ≤ p₁ ∧ p₁ < M) (hp₂ : 0 ≤ p₂ ∧ p₂ < M) :
    let t₁ : ℤ := if r₁ == 2 then 0 else 1
    let t₂ : ℤ := if r₂ == 2 then 0 else 1
    weakEndpointKey M m i₁ r₁ p₁ < weakEndpointKey M m i₂ r₂ p₂ ↔
      t₁ < t₂ ∨ (t₁ = t₂ ∧ (p₁ < p₂ ∨ (p₁ = p₂ ∧ (2 - r₁ < 2 - r₂ ∨
        (2 - r₁ = 2 - r₂ ∧ i₁ < i₂))))) := by
  dsimp only [weakEndpointKey]
  set t₁ : ℤ := if r₁ == 2 then 0 else 1
  set t₂ : ℤ := if r₂ == 2 then 0 else 1
  have h0 :
      ((t₁ * M + p₁) * 3 + ((2 - r₁ : ℕ) : ℤ)) * ((m : ℤ) + 1) + (i₁ : ℤ) + 1 <
      ((t₂ * M + p₂) * 3 + ((2 - r₂ : ℕ) : ℤ)) * ((m : ℤ) + 1) + (i₂ : ℤ) + 1 ↔
      ((t₁ * M + p₁) * 3 + ((2 - r₁ : ℕ) : ℤ)) * ((m : ℤ) + 1) + (i₁ : ℤ) <
      ((t₂ * M + p₂) * 3 + ((2 - r₂ : ℕ) : ℤ)) * ((m : ℤ) + 1) + (i₂ : ℤ) := by omega
  rw [h0,
    mixedRadix_lt_iff (R := (m : ℤ) + 1) (by omega) (by omega) (by omega) (by omega),
    mixedRadix_lt_iff (R := 3) (by omega) (by omega) (by omega) (by omega),
    mixedRadix_eq_iff (R := 3) (by omega) (by omega) (by omega) (by omega),
    mixedRadix_lt_iff (R := M) hp₁.1 hp₁.2 hp₂.1 hp₂.2,
    mixedRadix_eq_iff (R := M) hp₁.1 hp₁.2 hp₂.1 hp₂.2]
  constructor
  · rintro (h | ⟨⟨⟨ht, hp⟩, hr⟩, hi⟩)
    · rcases h with h1 | ⟨⟨ht, hp⟩, hr⟩
      · rcases h1 with ht | ⟨ht, hp⟩
        · exact Or.inl ht
        · exact Or.inr ⟨ht, Or.inl hp⟩
      · exact Or.inr ⟨ht, Or.inr ⟨hp, Or.inl (by omega)⟩⟩
    · exact Or.inr ⟨ht, Or.inr ⟨hp, Or.inr ⟨by omega, by omega⟩⟩⟩
  · rintro (ht | ⟨ht, hp | ⟨hp, hr | ⟨hr, hi⟩⟩⟩)
    · exact Or.inl (Or.inl (Or.inl ht))
    · exact Or.inl (Or.inl (Or.inr ⟨ht, hp⟩))
    · exact Or.inl (Or.inr ⟨⟨ht, hp⟩, by omega⟩)
    · exact Or.inr ⟨⟨⟨ht, hp⟩, by omega⟩, by omega⟩

private lemma weakCopyEnc_length (inst : WeakEnc) :
    (weakCopyEnc inst).2.length = 3 * inst.2.length := by
  unfold weakCopyEnc
  rw [length_flatMap_const _ _ 3 (fun _ _ => by simp), List.length_map, List.length_range]

private lemma weakCopyEnc_getElem (inst : WeakEnc) (idx : Fin (weakCopyEnc inst).2.length) :
    (weakCopyEnc inst).2[idx] =
      weakCopyEdge (edgePrefBound inst.2) inst.2.length (idx.val / 3) (idx.val % 3)
        (inst.2[idx.val / 3]'(by
          have := idx.isLt; have := weakCopyEnc_length inst; omega)) := by
  have hidx' : idx.val < 3 * inst.2.length := by
    have := idx.isLt; have := weakCopyEnc_length inst; omega
  have hdiv : idx.val / 3 < inst.2.length := by omega
  have hmod : idx.val % 3 < 3 := Nat.mod_lt _ (by omega)
  have hlt : idx.val < (((List.range inst.2.length).map fun i =>
      (i, inst.2.getD i defaultEncEdge)).flatMap fun ie =>
      [0, 1, 2].map fun k =>
        weakCopyEdge (edgePrefBound inst.2) inst.2.length ie.1 k ie.2).length := idx.isLt
  trans (((List.range inst.2.length).map fun i =>
      (i, inst.2.getD i defaultEncEdge)).flatMap fun ie =>
      [0, 1, 2].map fun k =>
        weakCopyEdge (edgePrefBound inst.2) inst.2.length ie.1 k ie.2)[idx.val]'hlt
  · rfl
  · rw [getElem_flatMap_const _ _ 3 (by omega) (fun _ _ => by simp) idx.val hlt (by simp [hdiv])]
    simp only [List.getElem_map, List.getElem_range, getD_of_lt _ _ hdiv]
    have h3 : ([0, 1, 2] : List ℕ)[idx.val % 3]'(by simpa using hmod) = idx.val % 3 := by
      have : idx.val % 3 = 0 ∨ idx.val % 3 = 1 ∨ idx.val % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [h]
    rw [h3]

private lemma weakCopyEnc_valid (inst : WeakEnc) (hv : inst.Valid) :
    (weakCopyEnc inst).Valid := by
  refine ⟨fun idx => ?_, fun idx => ?_, fun idx => ?_, fun w idx₁ idx₂ _ _ hne => ?_⟩
  · rw [weakCopyEnc_getElem inst idx]
    have hd : idx.val / 3 < inst.2.length := by
      have := idx.isLt; have := weakCopyEnc_length inst; omega
    exact hv.endpoints_lt ⟨idx.val / 3, hd⟩
  · rw [weakCopyEnc_getElem inst idx]
    have hd : idx.val / 3 < inst.2.length := by
      have := idx.isLt; have := weakCopyEnc_length inst; omega
    exact hv.loopless ⟨idx.val / 3, hd⟩
  · rw [weakCopyEnc_getElem inst idx]
    have hd : idx.val / 3 < inst.2.length := by
      have := idx.isLt; have := weakCopyEnc_length inst; omega
    have hb := edgePrefBound_bounds inst.2 ⟨idx.val / 3, hd⟩
    have hnn := hv.pref_nonneg ⟨idx.val / 3, hd⟩
    exact ⟨weakEndpointKey_pos (by omega) hnn.1, weakEndpointKey_pos (by omega) hnn.2⟩
  · have hlen := weakCopyEnc_length inst
    have hd₁ : idx₁.val / 3 < inst.2.length := by have := idx₁.isLt; omega
    have hd₂ : idx₂.val / 3 < inst.2.length := by have := idx₂.isLt; omega
    have hm₁ : idx₁.val % 3 < 3 := Nat.mod_lt _ (by omega)
    have hm₂ : idx₂.val % 3 < 3 := Nat.mod_lt _ (by omega)
    have hb₁ := edgePrefBound_bounds inst.2 ⟨idx₁.val / 3, hd₁⟩
    have hb₂ := edgePrefBound_bounds inst.2 ⟨idx₂.val / 3, hd₂⟩
    have hn₁ := hv.pref_nonneg ⟨idx₁.val / 3, hd₁⟩
    have hn₂ := hv.pref_nonneg ⟨idx₂.val / 3, hd₂⟩
    rw [weakCopyEnc_getElem inst idx₁, weakCopyEnc_getElem inst idx₂]
    simp only [edgePref_eq]; unfold weakCopyEdge; dsimp only
    have hne_key : ∀ (r₁ r₂ : ℕ) (p₁ p₂ : ℤ),
        r₁ < 3 → r₂ < 3 →
        (0 ≤ p₁ ∧ p₁ < edgePrefBound inst.2) → (0 ≤ p₂ ∧ p₂ < edgePrefBound inst.2) →
        (idx₁.val / 3 = idx₂.val / 3 → r₁ ≠ r₂) →
        weakEndpointKey (edgePrefBound inst.2) inst.2.length (idx₁.val / 3) r₁ p₁ ≠
          weakEndpointKey (edgePrefBound inst.2) inst.2.length (idx₂.val / 3) r₂ p₂ := by
      intro r₁ r₂ p₁ p₂ hr₁ hr₂ hp₁ hp₂ hdiff heq
      have h1 := (weakEndpointKey_lt_iff hd₁ hd₂ hr₁ hr₂ hp₁ hp₂).not.mp (by omega)
      have h2 := (weakEndpointKey_lt_iff hd₂ hd₁ hr₂ hr₁ hp₂ hp₁).not.mp (by omega)
      push Not at h1 h2
      rcases lt_trichotomy (if r₁ == 2 then (0 : ℤ) else 1) (if r₂ == 2 then 0 else 1)
        with ht | ht | ht
      · have := h1.1; omega
      · rcases lt_trichotomy p₁ p₂ with hp | hp | hp
        · have := (h1.2 ht).1; omega
        · rcases lt_trichotomy (2 - r₁) (2 - r₂) with hr | hr | hr
          · have := ((h1.2 ht).2 hp).1; omega
          · rcases lt_trichotomy (idx₁.val / 3) (idx₂.val / 3) with hi | hi | hi
            · have := ((h1.2 ht).2 hp).2 hr; omega
            · exact hdiff hi (by omega)
            · have := ((h2.2 ht.symm).2 hp.symm).2 hr.symm; omega
          · have := ((h2.2 ht.symm).2 hp.symm).1; omega
        · have := (h2.2 ht.symm).1; omega
      · have := h2.1; omega
    split_ifs with h1 h2 h2
    · exact hne_key _ _ _ _ hm₁ hm₂ ⟨hn₁.1, hb₁.2.2.1⟩ ⟨hn₂.1, hb₂.2.2.1⟩
        (fun hd hr => hne (Fin.ext (by omega)))
    · exact hne_key _ _ _ _ hm₁ (by omega) ⟨hn₁.1, hb₁.2.2.1⟩ ⟨hn₂.2, hb₂.2.2.2.2⟩
        (fun hd _ => by simp only [beq_iff_eq] at h1 h2; exact h2 (by simpa [hd] using h1))
    · exact hne_key _ _ _ _ (by omega) hm₂ ⟨hn₁.2, hb₁.2.2.2.2⟩ ⟨hn₂.1, hb₂.2.2.1⟩
        (fun hd _ => by simp only [beq_iff_eq] at h1 h2; exact h1 (by simpa [← hd] using h2))
    · exact hne_key _ _ _ _ (by omega) (by omega) ⟨hn₁.2, hb₁.2.2.2.2⟩ ⟨hn₂.2, hb₂.2.2.2.2⟩
        (fun hd hr => hne (Fin.ext (by omega)))

/-- **Semantic soundness of `algMaxSRTI` (Theorem 2, `thm:maxsrtisimple`, `main.tex:414-416`)**:
for every valid encoded `Max-fSRTI` instance `inst`, decoding `algMaxSRTI inst` yields a weakly
stable half-matching achieving a `3/2`-approximation to the maximum size of any weakly stable
fractional-matching. -/
theorem algMaxSRTI_sound (inst : WeakEnc) (hv : inst.Valid) :
    let I := inst.toInstance hv
    let M := decodeHalfMatching inst.2.length (algMaxSRTI inst)
    IsHalfMatching I.graph M ∧
    I.IsWeaklyStable M ∧
    ∀ N : Fin inst.2.length → ℝ, I.IsWeaklyStable N →
      matchingSize N ≤ (3 / 2 : ℝ) * matchingSize M := by
  let I := inst.toInstance hv
  let WEnc := weakCopyEnc inst
  have hWv : WEnc.Valid := weakCopyEnc_valid inst hv
  let I₁ : StrictRoommatesInstance (Fin inst.1) (Fin WEnc.2.length) := WEnc.toInstance hWv
  let orient : Fin inst.2.length → Fin inst.1 := fun i => ⟨(inst.2[i]).1.1, (hv.endpoints_lt i).1⟩
  have horient : ∀ i, I.graph.Inc i (orient i) := fun i => by
    rw [Multigraph.inc_iff]; exact Sym2.mem_mk_left _ _
  have heIdx : Function.Injective (Fin.val : Fin inst.2.length → ℕ) := fun _ _ h => Fin.ext h
  let I₂ := weakCopyInstance I orient heIdx
  have hlen : WEnc.2.length = 3 * inst.2.length := weakCopyEnc_length inst
  let eIso : Fin WEnc.2.length ≃ Fin inst.2.length × Fin 3 :=
    { toFun := fun idx => (⟨idx.val / 3, by have := idx.isLt; omega⟩,
        ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩)
      invFun := fun c => ⟨3 * c.1.val + c.2.val, by have := c.1.isLt; have := c.2.isLt; omega⟩
      left_inv := fun idx => Fin.ext (by dsimp only; omega)
      right_inv := fun c => Prod.ext (Fin.ext (by dsimp only; have := c.2.isLt; omega))
        (Fin.ext (by dsimp only; have := c.2.isLt; omega)) }
  have hlink : ∀ (idx : Fin WEnc.2.length) (u v : Fin inst.1),
      I₁.graph.IsLink idx u v ↔ I₂.graph.IsLink (eIso idx) u v := by
    intro idx u v
    rw [weakCopyInstance_isLink, Multigraph.isLink_iff, Multigraph.isLink_iff]
    have hget := weakCopyEnc_getElem inst idx
    have hd : idx.val / 3 < inst.2.length := by have := idx.isLt; omega
    have hu : (WEnc.2[idx]).1.1 = (inst.2[idx.val / 3]'hd).1.1 := by rw [hget]; rfl
    have hv' : (WEnc.2[idx]).1.2 = (inst.2[idx.val / 3]'hd).1.2 := by rw [hget]; rfl
    have hl1 := WEnc.toInstance_isLink hWv idx
    rw [Multigraph.isLink_iff] at hl1
    change (WEnc.toInstance hWv).graph.ends idx = s(u, v) ↔
      s(⟨(inst.2[idx.val / 3]'hd).1.1, _⟩, ⟨(inst.2[idx.val / 3]'hd).1.2, _⟩) = s(u, v)
    rw [hl1]
    simp only [hu, hv']
    exact Iff.rfl
  have hord : ∀ (w : Fin inst.1) (idx₁ idx₂ : Fin WEnc.2.length),
      I₁.graph.Inc idx₁ w → I₁.graph.Inc idx₂ w →
      (I₁.pref w idx₁ < I₁.pref w idx₂ ↔ I₂.pref w (eIso idx₁) < I₂.pref w (eIso idx₂)) := by
    intro w idx₁ idx₂ hi₁ hi₂
    have hinc₁ : edgeInc WEnc.2[idx₁] w.val = true := (WEnc.toInstance_inc_iff hWv idx₁ w).mp hi₁
    have hinc₂ : edgeInc WEnc.2[idx₂] w.val = true := (WEnc.toInstance_inc_iff hWv idx₂ w).mp hi₂
    have hd₁ : idx₁.val / 3 < inst.2.length := by have := idx₁.isLt; omega
    have hd₂ : idx₂.val / 3 < inst.2.length := by have := idx₂.isLt; omega
    have hpref₁ : I₁.pref w idx₁ = (edgePref WEnc.2[idx₁] w.val : ℝ) :=
      WEnc.toInstance_pref_of_inc hWv hinc₁
    have hpref₂ : I₁.pref w idx₂ = (edgePref WEnc.2[idx₂] w.val : ℝ) :=
      WEnc.toInstance_pref_of_inc hWv hinc₂
    rw [hpref₁, hpref₂, Int.cast_lt, weakCopyInstance_pref_lt_iff]
    have hcomp : ∀ (idx : Fin WEnc.2.length) (hd : idx.val / 3 < inst.2.length)
        (hinc : edgeInc WEnc.2[idx] w.val = true),
        let i : Fin inst.2.length := ⟨idx.val / 3, hd⟩
        let e := inst.2[idx.val / 3]'hd
        let r : ℕ := (weakRole orient w i ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩).val
        let p : ℤ := if e.1.1 == w.val then e.2.1 else e.2.2
        edgePref WEnc.2[idx] w.val =
          weakEndpointKey (edgePrefBound inst.2) inst.2.length i.val r p ∧
        (weakTier orient w (eIso idx) : ℤ) = (if r == 2 then 0 else 1) ∧
        I.pref w (eIso idx).1 = (p : ℝ) ∧
        weakRoleScore orient w (eIso idx) = 2 - r ∧
        0 ≤ p ∧ p < edgePrefBound inst.2 := by
      intro idx hd hinc
      have hget := weakCopyEnc_getElem inst idx
      have hinc' : (inst.2[idx.val / 3]'hd).1.1 == w.val ∨
          (inst.2[idx.val / 3]'hd).1.2 == w.val := by
        rw [hget] at hinc
        simpa [edgeInc_eq, weakCopyEdge, Bool.or_eq_true] using hinc
      have hb := edgePrefBound_bounds inst.2 ⟨idx.val / 3, hd⟩
      have hnn := hv.pref_nonneg ⟨idx.val / 3, hd⟩
      have hrole_eq : (weakRole orient w ⟨idx.val / 3, hd⟩
          ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩).val =
          if (inst.2[idx.val / 3]'hd).1.1 == w.val then idx.val % 3 else 2 - idx.val % 3 := by
        by_cases hw : w = orient ⟨idx.val / 3, hd⟩
        · have hbeq : ((inst.2[idx.val / 3]'hd).1.1 == w.val) = true := by
            simp only [beq_iff_eq]; exact (congrArg Fin.val hw).symm
          rw [weakRole_of_eq orient hw, hbeq]; simp
        · have hbeq : ((inst.2[idx.val / 3]'hd).1.1 == w.val) = false := by
            simp only [beq_eq_false_iff_ne]; intro heq; exact hw (Fin.ext heq.symm)
          rw [weakRole_of_ne orient hw, hbeq]; simp
      refine ⟨?_, ?_, ?_, weakRoleScore_eq_sub orient w (eIso idx), ?_, ?_⟩
      · rw [hget, hrole_eq, edgePref_eq]; unfold weakCopyEdge; dsimp only
        by_cases hw : ((inst.2[idx.val / 3]'hd).1.1 == w.val) = true
        · simp [hw]
        · simp [hw]
      · rw [weakTier_eq_ite]
        change ((if (weakRole orient w ⟨idx.val / 3, hd⟩
            ⟨idx.val % 3, Nat.mod_lt _ (by omega)⟩).val = 2 then 0 else 1 : ℕ) : ℤ) = _
        simp only [beq_iff_eq]; split_ifs <;> rfl
      · change (if (inst.2[idx.val / 3]'hd).1.1 == w.val then ((inst.2[idx.val / 3]'hd).2.1 : ℝ)
          else if (inst.2[idx.val / 3]'hd).1.2 == w.val then ((inst.2[idx.val / 3]'hd).2.2 : ℝ)
          else 0) = _
        rcases hinc' with h1 | h2
        · simp only [h1, ↓reduceIte]
        · by_cases h1 : (inst.2[idx.val / 3]'hd).1.1 == w.val
          · simp only [h1, ↓reduceIte]
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      · split_ifs <;> [exact hnn.1; exact hnn.2]
      · split_ifs <;> [exact hb.2.2.1; exact hb.2.2.2.2]
    obtain ⟨he1, ht1, hp1, hr1, hlo1, hhi1⟩ := hcomp idx₁ hd₁ hinc₁
    obtain ⟨he2, ht2, hp2, hr2, hlo2, hhi2⟩ := hcomp idx₂ hd₂ hinc₂
    have hkey := weakEndpointKey_lt_iff hd₁ hd₂
      (weakRole orient w ⟨idx₁.val / 3, hd₁⟩ ⟨idx₁.val % 3, Nat.mod_lt _ (by omega)⟩).isLt
      (weakRole orient w ⟨idx₂.val / 3, hd₂⟩ ⟨idx₂.val % 3, Nat.mod_lt _ (by omega)⟩).isLt
      ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩
    dsimp only at hkey
    rw [he1, he2, hkey]
    rw [weakCopyLt_iff]
    rw [← ht1, ← ht2, hp1, hp2, ← hr1, ← hr2]
    simp only [Nat.cast_lt, Nat.cast_inj, Int.cast_lt, Int.cast_inj]
    rfl
  obtain ⟨hM₁_half, hM₁_stab⟩ := tanList_sound WEnc hWv
  obtain ⟨hM₂_half, hM₂_stab⟩ :=
    StrictRoommatesInstance.isWeaklyStable_of_orderIso (I₁ := I₁) eIso hlink hord hM₁_half hM₁_stab
  have hproj : decodeHalfMatching inst.2.length (algMaxSRTI inst) =
      metaProjection Prod.fst (fun c => decodeHalfMatching WEnc.2.length (tanList WEnc)
        (eIso.symm c)) := by
    funext i
    rw [decodeHalfMatching_eq, metaProjection_eq]
    unfold algMaxSRTI proj3
    rw [getD_of_lt _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
    have hsum : ∑ c ∈ Finset.univ.filter (fun c : Fin inst.2.length × Fin 3 => c.1 = i),
        decodeHalfMatching WEnc.2.length (tanList WEnc) (eIso.symm c) =
        ∑ k : Fin 3, decodeHalfMatching WEnc.2.length (tanList WEnc) (eIso.symm (i, k)) :=
      (Finset.sum_bij (fun k _ => (i, k))
        (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).2)
        (fun c hc => ⟨c.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hc).2.symm rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum, Fin.sum_univ_three]
    simp only [decodeHalfMatching_eq, eIso, Equiv.coe_fn_symm_mk,
      show (0 : Fin 3).val = 0 from rfl, show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl, Nat.add_zero, WEnc]
    push_cast
    ring
  rw [hproj]
  exact thm_maxsrtisimple_of_stable I horient heIdx hM₂_half hM₂_stab

end AlgMaxSRTI

end Papers.arxiv_2409_16173
