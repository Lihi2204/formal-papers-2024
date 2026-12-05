module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.EdgeZeta
public import PaperLib.Combinatorics.Graph.PrimeCycle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2406_17505.Circuits
public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import Papers.arxiv_2406_17505.PrimeCircuits
public import TauCeti.Combinatorics.Graph.Serre.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.List.Rotate
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Papers.arxiv_2406_17505.KestenMcKaySpectral
import Papers.arxiv_2406_17505.SpecialFunctionExpansions
import Papers.arxiv_2406_17505.StieltjesTransforms
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Ihara Zeta Function and the Ihara–Bass Determinant Formula

This module formalizes the Ihara zeta function and the Ihara–Bass determinant theorem
(`Theorem 6.1`) from Section 6.5 of Gong, Li, and Liu (*Discrete trace formulas and
holomorphic functional calculus for the adjacency matrix of regular graphs*, `arXiv:2406.17505v3`)
under standard Lean axioms:

- `primeCircuitClassEquivPrimeCycle` and `length_primeCircuitClassEquivPrimeCycle`:
  length-preserving bijection between `PrimeCircuitClass Γ` and canonical
  `TauCeti.SerreGraph.PrimeCycle`.
- `iharaZeta`, `iharaZeta_def`, and `iharaZeta_eq_tprod_primeCircuitClass`: Euler product
  $\zeta_\Gamma(t) = \prod_{P \in \mathfrak{P}(\Gamma)} (1 - t^{\ell_P})^{-1}$, reusing
  canonical `TauCeti.SerreGraph.iharaZeta`.
- `multipliable_iharaZeta` and `multipliable_iharaZeta_primeCircuitClass`: convergence on the
  disk $\|t\| < q^{-1}$.
- `inv_iharaZeta_eq_exp_neg_tsum`: exponential circuit-count series
  $(\zeta_\Gamma(t))^{-1} = \exp\bigl(-\sum_{r=1}^{\infty} \frac{c_r(\Gamma)}{r} t^r\bigr)$.
- `inv_iharaZeta_eq` and `inv_iharaZeta_eq_pow_of_even`: the Ihara–Bass formula
  $(\zeta_\Gamma(t))^{-1} = (1 - t^2)^{(q - 1)|V|/2} \det(I - t A + q t^2 I)$.
- `iharaBass_printed_missing_q_false`: counterexample on $K_4$ ($q = 2$, $t = 1/4$) showing the
  printed formula omitting $q$ in $I - t A + t^2 I$ fails.
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter Polynomial Set TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators Matrix

/-! ### Ihara Zeta Function and Ihara–Bass Determinant Formula (Section 6.5) -/

section IharaBassTheorem

private noncomputable def walkOfCircuit {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) :
    Γ.RootedClosedWalk where
  len := r
  len_pos := γ.length_pos
  darts i := (circuitDarts γ)[i.1]'(by rw [length_circuitDarts]; exact i.2)
  contiguous i := by
    have hcl := isCircuitList_circuitDarts γ
    have hlen : (circuitDarts γ).length = r := length_circuitDarts γ
    have hi_lt : i.1 < r := i.2
    by_cases hi : i.1 + 1 < r
    · have hidx :
          (⟨(i.1 + 1) % r, Nat.mod_lt _ γ.length_pos⟩ : Fin r) = ⟨i.1 + 1, hi⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      have heq := (List.isChain_iff_getElem.mp hcl.1.2.1 i.1 (hlen.symm ▸ hi)).1
      exact heq.trans
        (congrArg (fun j : Fin r => Γ.src ((circuitDarts γ)[j.1]'(hlen.symm ▸ j.2))) hidx.symm)
    · have hi_last : i.1 = (circuitDarts γ).length - 1 := by omega
      have hidx : (⟨(i.1 + 1) % r, Nat.mod_lt _ γ.length_pos⟩ : Fin r) = ⟨0, γ.length_pos⟩ :=
        Fin.ext (by dsimp only; rw [show i.1 + 1 = r by omega, Nat.mod_self])
      have hne : circuitDarts γ ≠ [] :=
        List.ne_nil_of_length_pos (hlen.symm ▸ γ.length_pos)
      have hhd : (circuitDarts γ)[0]'(hlen.symm ▸ γ.length_pos) ∈ (circuitDarts γ).head? := by
        rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq,
          List.head_eq_getElem_zero hne]
      have hlst : (circuitDarts γ)[i.1]'(hlen.symm ▸ hi_lt) ∈ (circuitDarts γ).getLast? := by
        rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq,
          List.getLast_eq_getElem hne]
        congr 1
        exact hi_last.symm
      exact (hcl.1.2.2 _ hhd _ hlst).trans
        (congrArg (fun j : Fin r => Γ.src ((circuitDarts γ)[j.1]'(hlen.symm ▸ j.2))) hidx.symm)

private lemma isReduced_walkOfCircuit {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) :
    (walkOfCircuit γ).IsReducedClosedWalk := by
  rw [isReducedClosedWalk_iff]
  intro i
  have hcl := isCircuitList_circuitDarts γ
  have hlen : (circuitDarts γ).length = r := length_circuitDarts γ
  have hi_lt : i.1 < r := i.2
  have hnxt : (walkOfCircuit γ).nextIdx i =
      ⟨(i.1 + 1) % r, Nat.mod_lt _ γ.length_pos⟩ :=
    Fin.ext (RootedClosedWalk.val_nextIdx _ i)
  rw [hnxt]
  dsimp only [walkOfCircuit]
  by_cases hi : i.1 + 1 < r
  · have hidx :
        (⟨(i.1 + 1) % r, Nat.mod_lt _ γ.length_pos⟩ : Fin r) = ⟨i.1 + 1, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    have hne_chain := (List.isChain_iff_getElem.mp hcl.1.2.1 i.1 (hlen.symm ▸ hi)).2
    have hcast :
        (circuitDarts γ)[(⟨(i.1 + 1) % r, Nat.mod_lt _ γ.length_pos⟩ : Fin r).1]'
          (hlen.symm ▸ Nat.mod_lt _ γ.length_pos) =
        (circuitDarts γ)[i.1 + 1]'(hlen.symm ▸ hi) :=
      congrArg (fun j : Fin r => (circuitDarts γ)[j.1]'(hlen.symm ▸ j.2)) hidx
    exact fun hbad => hne_chain (hcast.symm.trans hbad)
  · have hi_last : i.1 = (circuitDarts γ).length - 1 := by omega
    have hidx : (⟨(i.1 + 1) % r, Nat.mod_lt _ γ.length_pos⟩ : Fin r) = ⟨0, γ.length_pos⟩ :=
      Fin.ext (by dsimp only; rw [show i.1 + 1 = r by omega, Nat.mod_self])
    have hne : circuitDarts γ ≠ [] :=
      List.ne_nil_of_length_pos (hlen.symm ▸ γ.length_pos)
    have hhd : (circuitDarts γ)[0]'(hlen.symm ▸ γ.length_pos) ∈ (circuitDarts γ).head? := by
      rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq,
        List.head_eq_getElem_zero hne]
    have hlst : (circuitDarts γ)[i.1]'(hlen.symm ▸ hi_lt) ∈ (circuitDarts γ).getLast? := by
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq,
        List.getLast_eq_getElem hne]
      congr 1
      exact hi_last.symm
    have hcast :
        (circuitDarts γ)[(⟨(i.1 + 1) % r, Nat.mod_lt _ γ.length_pos⟩ : Fin r).1]'
          (hlen.symm ▸ Nat.mod_lt _ γ.length_pos) =
        (circuitDarts γ)[0]'(hlen.symm ▸ γ.length_pos) :=
      congrArg (fun j : Fin r => (circuitDarts γ)[j.1]'(hlen.symm ▸ j.2)) hidx
    exact fun hbad => hcl.2 _ hhd _ hlst (hcast.symm.trans hbad)

private lemma isCircuitList_ofFn {Γ : SerreGraph} (C : Γ.RootedClosedWalk)
    (hC : C.IsReducedClosedWalk) : IsCircuitList Γ (List.ofFn C.darts) := by
  have hred := (isReducedClosedWalk_iff C).mp hC
  have hne : List.ofFn C.darts ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_ofFn]; exact C.len_pos)
  refine ⟨⟨hne, List.isChain_iff_getElem.mpr fun i hi => ?_, fun e he f hf => ?_⟩,
    fun e he f hf => ?_⟩
  · have hi' : i + 1 < C.len := by simpa using hi
    simp only [List.getElem_ofFn]
    have hnxt : C.nextIdx ⟨i, by omega⟩ = ⟨i + 1, hi'⟩ :=
      Fin.ext ((RootedClosedWalk.val_nextIdx C _).trans (Nat.mod_eq_of_lt hi'))
    have hcont := C.contiguous ⟨i, by omega⟩
    have hred_i := hred ⟨i, by omega⟩
    rw [hnxt] at hred_i
    have hcont' : Γ.tgt (C.darts ⟨i, by omega⟩) = Γ.src (C.darts ⟨i + 1, hi'⟩) :=
      hcont.trans (congrArg (fun j : Fin C.len => Γ.src (C.darts j))
        (Fin.ext (Nat.mod_eq_of_lt hi')))
    exact ⟨hcont', hred_i⟩
  · rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq,
      List.head_eq_getElem_zero hne, List.getElem_ofFn] at he
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq,
      List.getLast_eq_getElem hne, List.getElem_ofFn] at hf
    subst he hf
    have hlast_idx :
        (⟨(List.ofFn C.darts).length - 1,
          by rw [List.length_ofFn]; exact Nat.sub_lt C.len_pos Nat.one_pos⟩ : Fin C.len) =
        ⟨C.len - 1, Nat.sub_lt C.len_pos Nat.one_pos⟩ :=
      Fin.ext (by dsimp only; rw [List.length_ofFn])
    have hcont := C.contiguous ⟨C.len - 1, Nat.sub_lt C.len_pos Nat.one_pos⟩
    have hidx0 : (⟨((C.len - 1) + 1) % C.len, Nat.mod_lt _ C.len_pos⟩ : Fin C.len) =
        ⟨0, C.len_pos⟩ :=
      Fin.ext (by dsimp only; rw [Nat.sub_add_cancel C.len_pos, Nat.mod_self])
    rw [hlast_idx]
    exact hcont.trans (congrArg (fun j : Fin C.len => Γ.src (C.darts j)) hidx0)
  · rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq,
      List.head_eq_getElem_zero hne, List.getElem_ofFn] at he
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq,
      List.getLast_eq_getElem hne, List.getElem_ofFn] at hf
    subst he hf
    have hlast_idx :
        (⟨(List.ofFn C.darts).length - 1,
          by rw [List.length_ofFn]; exact Nat.sub_lt C.len_pos Nat.one_pos⟩ : Fin C.len) =
        ⟨C.len - 1, Nat.sub_lt C.len_pos Nat.one_pos⟩ :=
      Fin.ext (by dsimp only; rw [List.length_ofFn])
    have hnxt : C.nextIdx ⟨C.len - 1, Nat.sub_lt C.len_pos Nat.one_pos⟩ = ⟨0, C.len_pos⟩ :=
      Fin.ext ((RootedClosedWalk.val_nextIdx C _).trans
        (by dsimp only; rw [Nat.sub_add_cancel C.len_pos, Nat.mod_self]))
    have hred_last := hred ⟨C.len - 1, Nat.sub_lt C.len_pos Nat.one_pos⟩
    rw [hnxt] at hred_last
    rw [hlast_idx]
    exact hred_last

private noncomputable def circuitOfWalk {Γ : SerreGraph} (C : Γ.RootedClosedWalk)
    (hC : C.IsReducedClosedWalk) : Circuit Γ C.len :=
  circuitOfDarts (List.ofFn C.darts) List.length_ofFn (isCircuitList_ofFn C hC)

private lemma circuitDarts_circuitOfWalk {Γ : SerreGraph} (C : Γ.RootedClosedWalk)
    (hC : C.IsReducedClosedWalk) :
    circuitDarts (circuitOfWalk C hC) = List.ofFn C.darts :=
  circuitDarts_circuitOfDarts _ _ _

private lemma ofFn_walkOfCircuit_darts {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) :
    List.ofFn (walkOfCircuit γ).darts = circuitDarts γ := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ => ?_
  · rw [List.length_ofFn, length_circuitDarts]; rfl
  · rw [List.getElem_ofFn]; rfl

private lemma circuitOfWalk_walkOfCircuit {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r) :
    circuitOfWalk (walkOfCircuit γ) (isReduced_walkOfCircuit γ) = γ := by
  apply Circuit.ext_darts
  rw [circuitDarts_circuitOfWalk, ofFn_walkOfCircuit_darts]
  rfl

private lemma walkOfCircuit_circuitOfWalk {Γ : SerreGraph} (C : Γ.RootedClosedWalk)
    (hC : C.IsReducedClosedWalk) :
    walkOfCircuit (circuitOfWalk C hC) = C := by
  refine RootedClosedWalk.ext_of_len_eq rfl fun k hk₁ hk₂ => ?_
  dsimp only [walkOfCircuit]
  simp only [circuitDarts_circuitOfWalk, List.getElem_ofFn]

private lemma getElem_flatten_replicate {α : Type*} (L : List α) {k j : ℕ}
    (hj : j < k * L.length) :
    (List.flatten (List.replicate k L))[j]'(by simpa using hj) =
      L[j % L.length]'(Nat.mod_lt j (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj)) := by
  induction k generalizing j with
  | zero => simp at hj
  | succ k ih =>
    have hL_pos : 0 < L.length := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : j < L.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · have hge : L.length ≤ j := Nat.le_of_not_lt hlt
      have hj' : j - L.length < k * L.length := by
        rw [Nat.succ_mul, add_comm] at hj
        omega
      rw [List.getElem_append_right hge, ih hj']
      congr 1
      rw [Nat.mod_eq_sub_mod hge]

private lemma walkOfCircuit_circuitPow {Γ : SerreGraph} {r : ℕ} (γ : Circuit Γ r)
    (k : ℕ) (hk : 1 ≤ k) :
    walkOfCircuit (circuitPow γ k hk) = (walkOfCircuit γ).repeatWalk k hk := by
  refine RootedClosedWalk.ext_of_len_eq
    (RootedClosedWalk.len_repeatWalk (walkOfCircuit γ) k hk).symm fun j hj₁ hj₂ => ?_
  rw [RootedClosedWalk.darts_repeatWalk]
  dsimp only [walkOfCircuit]
  simp_rw [circuitDarts_circuitPow]
  rw [getElem_flatten_replicate (circuitDarts γ)
    (by dsimp [walkOfCircuit] at hj₁; simpa [length_circuitDarts] using hj₁)]
  congr 1
  rw [length_circuitDarts]

private lemma walkOfCircuit_circuitCast {Γ : SerreGraph} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (γ : Circuit Γ r₁) : walkOfCircuit (circuitCast h γ) = walkOfCircuit γ := by
  subst h; rfl

private lemma isPrimitive_walkOfCircuit {Γ : SerreGraph} {r : ℕ} {γ : Circuit Γ r}
    (hγ : IsPrimeCircuit γ) : (walkOfCircuit γ).IsPrimitiveClosedWalk := by
  refine (isPrimitiveClosedWalk_iff _).mpr ⟨isReduced_walkOfCircuit γ, fun B c hc hrep => ?_⟩
  have hB_red : B.IsReducedClosedWalk := by
    rw [← isReducedClosedWalk_repeatWalk_iff B (by omega : 0 < c), ← hrep]
    exact isReduced_walkOfCircuit γ
  have hdr : c * B.len = r := by
    have hlen := congrArg RootedClosedWalk.len hrep
    rw [RootedClosedWalk.len_repeatWalk] at hlen
    exact hlen.symm
  have hpow : circuitCast hdr (circuitPow (circuitOfWalk B hB_red) c (by omega)) = γ := by
    apply Circuit.ext_darts
    rw [← ofFn_walkOfCircuit_darts (circuitCast hdr _), ← ofFn_walkOfCircuit_darts γ]
    have hwalk :
        walkOfCircuit (circuitCast hdr (circuitPow (circuitOfWalk B hB_red) c (by omega))) =
          walkOfCircuit γ := by
      rw [walkOfCircuit_circuitCast, walkOfCircuit_circuitPow, walkOfCircuit_circuitOfWalk, hrep]
    rw [hwalk]
  have hc1 := hγ B.len (circuitOfWalk B hB_red) c (by omega) hdr hpow
  omega

private lemma isPrime_circuitOfWalk {Γ : SerreGraph} {C : Γ.RootedClosedWalk}
    (hC : C.IsPrimitiveClosedWalk) :
    IsPrimeCircuit (circuitOfWalk C ((isPrimitiveClosedWalk_iff C).mp hC).1) := by
  have ⟨hC_red, hC_prim⟩ := (isPrimitiveClosedWalk_iff C).mp hC
  intro d γ₀ k hk hdr hpow
  by_contra hk1
  have hk2 : 2 ≤ k := by omega
  have hwalk : walkOfCircuit (circuitOfWalk C hC_red) =
      (walkOfCircuit γ₀).repeatWalk k (by omega) := by
    rw [← walkOfCircuit_circuitPow γ₀ k hk, ← walkOfCircuit_circuitCast hdr, hpow]
  rw [walkOfCircuit_circuitOfWalk] at hwalk
  exact hC_prim (walkOfCircuit γ₀) k hk2 hwalk

private noncomputable def classOfPrimitiveWalk {Γ : SerreGraph} (C : Γ.PrimitiveClosedWalk) :
    PrimeCircuitClass Γ :=
  Quotient.mk (circuitSetoid Γ)
    ⟨C.1.len, circuitOfWalk C.1 ((isPrimitiveClosedWalk_iff C.1).mp C.2).1,
      isPrime_circuitOfWalk C.2⟩

private lemma classOfPrimitiveWalk_eq_of_mk_eq {Γ : SerreGraph}
    {C₁ C₂ : Γ.PrimitiveClosedWalk} (h : PrimeCycle.mk C₁ = PrimeCycle.mk C₂) :
    classOfPrimitiveWalk C₁ = classOfPrimitiveWalk C₂ := by
  obtain ⟨m, hm⟩ := (PrimeCycle.mk_eq_mk_iff C₁ C₂).mp h
  refine Quotient.sound ⟨m, ?_⟩
  have hlen : C₁.1.len = C₂.1.len := by
    have := congrArg RootedClosedWalk.len hm
    rwa [RootedClosedWalk.len_rotate] at this
  refine List.ext_getElem ?_ fun k hk₁ hk₂ => ?_
  · dsimp only
    rw [List.length_rotate, circuitDarts_circuitOfWalk, circuitDarts_circuitOfWalk,
      List.length_ofFn, List.length_ofFn, hlen]
  · rw [List.getElem_rotate]
    have hlen2 :
        (circuitDarts (circuitOfWalk C₂.1 ((isPrimitiveClosedWalk_iff C₂.1).mp C₂.2).1)).length =
          C₂.1.len := by
      rw [length_circuitDarts]
    have hk2' : k < C₂.1.len := hlen2 ▸ hk₂
    have hk1' : k < C₁.1.len := hlen.symm ▸ hk2'
    dsimp only
    simp only [circuitDarts_circuitOfWalk, List.getElem_ofFn]
    have hd' : C₂.1.darts ⟨k, hk2'⟩ = (C₁.1.rotate m).darts ⟨k,
        (RootedClosedWalk.len_rotate C₁.1 m).symm ▸ hk1'⟩ := by
      have hm_darts : ∀ (W₁ W₂ : Γ.RootedClosedWalk) (heq : W₁ = W₂)
          (j₁ : Fin W₁.len) (j₂ : Fin W₂.len) (hj : j₁.1 = j₂.1),
          W₁.darts j₁ = W₂.darts j₂ := by
        rintro W₁ _ rfl ⟨a, ha⟩ ⟨b, hb⟩ h; subst h; rfl
      exact hm_darts C₂.1 (C₁.1.rotate m) hm.symm ⟨k, hk2'⟩
        ⟨k, (RootedClosedWalk.len_rotate C₁.1 m).symm ▸ hk1'⟩ rfl
    rw [hd', RootedClosedWalk.darts_rotate]
    congr 1
    refine Fin.ext ?_
    dsimp only
    rw [List.length_ofFn]

private noncomputable def primeCycleOfPrimeCircuit {Γ : SerreGraph} (γ : PrimeCircuit Γ) :
    Γ.PrimeCycle :=
  PrimeCycle.mk ⟨walkOfCircuit γ.circuit, isPrimitive_walkOfCircuit γ.isPrime⟩

private lemma primeCycleOfPrimeCircuit_eq_of_equiv {Γ : SerreGraph} {γ₁ γ₂ : PrimeCircuit Γ}
    (h : (circuitSetoid Γ).r γ₁ γ₂) :
    primeCycleOfPrimeCircuit γ₁ = primeCycleOfPrimeCircuit γ₂ := by
  rcases h with ⟨m, hm⟩
  refine (PrimeCycle.mk_eq_mk_iff _ _).mpr ⟨m, ?_⟩
  have hlen : γ₁.len = γ₂.len := by
    have := congrArg List.length hm
    simpa using this
  refine RootedClosedWalk.ext_of_len_eq
    ((RootedClosedWalk.len_rotate (walkOfCircuit γ₁.circuit) m).trans hlen)
    fun k hk₁ hk₂ => ?_
  rw [RootedClosedWalk.darts_rotate]
  dsimp only [walkOfCircuit]
  have hk₁' : k < (circuitDarts γ₁.circuit).length := by
    rw [length_circuitDarts]
    have hrot := RootedClosedWalk.len_rotate (walkOfCircuit γ₁.circuit) m
    change k < ((walkOfCircuit γ₁.circuit).rotate m).len at hk₁
    rw [hrot] at hk₁
    exact hk₁
  have hk₂' : k < (circuitDarts γ₂.circuit).length := by
    rw [length_circuitDarts]; exact hk₂
  have hm' : ((circuitDarts γ₁.circuit).rotate m)[k]'(by
      rw [List.length_rotate]; exact hk₁') =
      (circuitDarts γ₂.circuit)[k]'hk₂' := by
    simp_rw [hm]
  rw [← hm', List.getElem_rotate]
  congr 1
  rw [length_circuitDarts]

/-- Equivalence between cyclic equivalence classes of prime circuits `PrimeCircuitClass Γ` and
canonical prime cycles `Γ.PrimeCycle` (`PaperLib.Combinatorics.Graph.PrimeCycle`). -/
noncomputable def primeCircuitClassEquivPrimeCycle (Γ : SerreGraph) :
    PrimeCircuitClass Γ ≃ Γ.PrimeCycle where
  toFun := Quotient.lift primeCycleOfPrimeCircuit
    (fun _ _ h => primeCycleOfPrimeCircuit_eq_of_equiv h)
  invFun P := classOfPrimitiveWalk (Classical.choose (PrimeCycle.mk_surjective P))
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h γ =>
      dsimp only
      let C₀ : Γ.PrimitiveClosedWalk :=
        ⟨walkOfCircuit γ.circuit, isPrimitive_walkOfCircuit γ.isPrime⟩
      have hspec : PrimeCycle.mk (Classical.choose (PrimeCycle.mk_surjective (PrimeCycle.mk C₀))) =
          PrimeCycle.mk C₀ :=
        Classical.choose_spec (PrimeCycle.mk_surjective (PrimeCycle.mk C₀))
      change classOfPrimitiveWalk
        (Classical.choose (PrimeCycle.mk_surjective (primeCycleOfPrimeCircuit γ))) =
        Quotient.mk (circuitSetoid Γ) γ
      change classOfPrimitiveWalk
        (Classical.choose (PrimeCycle.mk_surjective (PrimeCycle.mk C₀))) =
        Quotient.mk (circuitSetoid Γ) γ
      rw [classOfPrimitiveWalk_eq_of_mk_eq hspec]
      refine Quotient.sound ⟨0, ?_⟩
      simp only [List.rotate_zero]
      exact congrArg circuitDarts (circuitOfWalk_walkOfCircuit γ.circuit)
  right_inv P := by
    let C := Classical.choose (PrimeCycle.mk_surjective P)
    have hP : PrimeCycle.mk C = P := Classical.choose_spec (PrimeCycle.mk_surjective P)
    dsimp only [classOfPrimitiveWalk]
    change primeCycleOfPrimeCircuit
      ⟨C.1.len, circuitOfWalk C.1 ((isPrimitiveClosedWalk_iff C.1).mp C.2).1,
        isPrime_circuitOfWalk C.2⟩ = P
    dsimp only [primeCycleOfPrimeCircuit]
    rw [← hP, PrimeCycle.mk_eq_mk_iff]
    exact ⟨0, by rw [RootedClosedWalk.rotate_zero]; exact walkOfCircuit_circuitOfWalk C.1 _⟩

/-- `primeCircuitClassEquivPrimeCycle` preserves cycle lengths. -/
theorem length_primeCircuitClassEquivPrimeCycle (Γ : SerreGraph) (c : PrimeCircuitClass Γ) :
    (primeCircuitClassEquivPrimeCycle Γ c).length = classLength c := by
  induction c using Quotient.inductionOn with
  | h γ =>
    dsimp [primeCircuitClassEquivPrimeCycle, primeCycleOfPrimeCircuit]
    rw [PrimeCycle.length_mk]
    rfl

/-- The Ihara zeta function
$\zeta_\Gamma(t) = \prod_{P \in \mathfrak{P}(\Gamma)} (1 - t^{\ell_P})^{-1}$
(`Section 6.5`, `main.tex:1154`), reusing the canonical `TauCeti.SerreGraph.iharaZeta`. -/
noncomputable abbrev iharaZeta (Γ : SerreGraph) (t : ℂ) : ℂ :=
  Γ.iharaZeta t

/-- Definitional unfolding of `iharaZeta`. -/
theorem iharaZeta_def (Γ : SerreGraph) (t : ℂ) :
    iharaZeta Γ t = ∏' P : Γ.PrimeCycle, (1 - t ^ P.length)⁻¹ :=
  Γ.iharaZeta_def t

/-- Euler product of `iharaZeta` indexed by cyclic equivalence classes `PrimeCircuitClass Γ`. -/
theorem iharaZeta_eq_tprod_primeCircuitClass (Γ : SerreGraph) (t : ℂ) :
    iharaZeta Γ t = ∏' c : PrimeCircuitClass Γ, (1 - t ^ classLength c)⁻¹ := by
  rw [iharaZeta_def, ← (primeCircuitClassEquivPrimeCycle Γ).tprod_eq]
  refine tprod_congr fun c => ?_
  rw [length_primeCircuitClassEquivPrimeCycle]

private lemma one_le_classLength {Γ : SerreGraph} (c : PrimeCircuitClass Γ) :
    1 ≤ classLength c := by
  induction c using Quotient.inductionOn with
  | h γ => exact γ.circuit.length_pos

private lemma circuitDarts_circuitCast {Γ : SerreGraph} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (γ : Circuit Γ r₁) : circuitDarts (circuitCast h γ) = circuitDarts γ := by
  subst h; rfl

private lemma finite_primeCircuitClass_dvd {Γ : SerreGraph} [Finite Γ.V]
    (hΓ : IsLocallyFinite Γ) {r : ℕ} (hr : 1 ≤ r) :
    Finite {c : PrimeCircuitClass Γ // classLength c ∣ r} := by
  have : Finite (Circuit Γ r) := finite_circuit hΓ r
  let inj : {c : PrimeCircuitClass Γ // classLength c ∣ r} → Circuit Γ r := fun c =>
    have hlen : c.1.out.len = classLength c.1 :=
      (classLength_mk c.1.out).symm.trans (congrArg classLength (Quotient.out_eq c.1))
    circuitCast (Nat.div_mul_cancel c.2)
      (circuitPow (circuitCast hlen c.1.out.circuit) (r / classLength c.1)
        (Nat.div_pos (Nat.le_of_dvd hr c.2) (one_le_classLength c.1)))
  refine Finite.of_injective inj fun c₁ c₂ h => ?_
  have h1 : c₁.1.out.len = classLength c₁.1 :=
    (classLength_mk c₁.1.out).symm.trans (congrArg classLength (Quotient.out_eq c₁.1))
  have h2 : c₂.1.out.len = classLength c₂.1 :=
    (classLength_mk c₂.1.out).symm.trans (congrArg classLength (Quotient.out_eq c₂.1))
  have hd : circuitDarts (inj c₁) = circuitDarts (inj c₂) := congrArg circuitDarts h
  dsimp [inj] at hd
  simp only [circuitDarts_circuitCast, circuitDarts_circuitPow] at hd
  let σ₁ : Circuit Γ r := circuitCast (Nat.div_mul_cancel c₁.2)
    (circuitPow (circuitCast h1 c₁.1.out.circuit) (r / classLength c₁.1)
      (Nat.div_pos (Nat.le_of_dvd hr c₁.2) (one_le_classLength c₁.1)))
  let p₁ : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} × {k : ℕ // 1 ≤ k ∧ k * d = r} :=
    ⟨classLength c₁.1, ⟨circuitCast h1 c₁.1.out.circuit, by
      have isP := c₁.1.out.isPrime
      generalize hc : c₁.1.out = x at h1 isP ⊢
      rcases x with ⟨l, circ, _⟩; dsimp only at h1; subst h1; exact isP⟩,
      ⟨r / classLength c₁.1, Nat.div_pos (Nat.le_of_dvd hr c₁.2) (one_le_classLength c₁.1),
        Nat.div_mul_cancel c₁.2⟩⟩
  let p₂ : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} × {k : ℕ // 1 ≤ k ∧ k * d = r} :=
    ⟨classLength c₂.1, ⟨circuitCast h2 c₂.1.out.circuit, by
      have isP := c₂.1.out.isPrime
      generalize hc : c₂.1.out = x at h2 isP ⊢
      rcases x with ⟨l, circ, _⟩; dsimp only at h2; subst h2; exact isP⟩,
      ⟨r / classLength c₂.1, Nat.div_pos (Nat.le_of_dvd hr c₂.2) (one_le_classLength c₂.1),
        Nat.div_mul_cancel c₂.2⟩⟩
  have hu := (existsUnique_primeCircuit_pow σ₁).unique (y₁ := p₁) (y₂ := p₂)
    (by dsimp [p₁, σ₁]; simp only [circuitDarts_circuitCast, circuitDarts_circuitPow])
    (by dsimp [p₂, σ₁]; simp only [circuitDarts_circuitCast, circuitDarts_circuitPow, hd])
  have hlen_eq : classLength c₁.1 = classLength c₂.1 := congrArg Sigma.fst hu
  have hcirc_darts : circuitDarts c₁.1.out.circuit = circuitDarts c₂.1.out.circuit := by
    have hsigma_darts :
        ∀ {q₁ q₂ : Σ d : ℕ, {γ : Circuit Γ d // IsPrimeCircuit γ} × {k : ℕ // 1 ≤ k ∧ k * d = r}},
          q₁ = q₂ → circuitDarts q₁.2.1.1 = circuitDarts q₂.2.1.1 := by
      intro q₁ q₂ hqeq; subst hqeq; rfl
    have h1' : circuitDarts (circuitCast h1 c₁.1.out.circuit) =
        circuitDarts (circuitCast h2 c₂.1.out.circuit) := hsigma_darts hu
    rw [circuitDarts_circuitCast, circuitDarts_circuitCast] at h1'
    exact h1'
  apply Subtype.ext
  rw [← Quotient.out_eq c₁.1, ← Quotient.out_eq c₂.1]
  exact Quotient.sound ⟨0, by simp [hcirc_darts]⟩

private lemma ihara_log_series_summary {Γ : SerreGraph} [Finite Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    HasSum (fun c : PrimeCircuitClass Γ ↦ -Complex.log (1 - t ^ classLength c))
      (∑' r : ℕ, ((circuitCount Γ (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ)) * t ^ (r + 1)) := by
  classical
  have := Fintype.ofFinite Γ.V
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqt_lt : (q : ℝ) * ‖t‖ < 1 := by
    calc (q : ℝ) * ‖t‖ < (q : ℝ) * (q : ℝ)⁻¹ := mul_lt_mul_of_pos_left ht hq_pos
      _ = 1 := mul_inv_cancel₀ hq_pos.ne'
  have ht_lt1 : ‖t‖ < 1 := lt_of_lt_of_le ht (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq))
  let term : PrimeCircuitClass Γ × ℕ → ℂ := fun p =>
    t ^ ((p.2 + 1) * classLength p.1) / ((p.2 + 1 : ℕ) : ℂ)
  let fiber : ℕ → Type _ := fun r =>
    {p : PrimeCircuitClass Γ × ℕ // (p.2 + 1) * classLength p.1 = r + 1}
  let hfib_equiv : ∀ r : ℕ, fiber r ≃ {c : PrimeCircuitClass Γ // classLength c ∣ r + 1} :=
    fun r =>
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2 + 1, by linarith [p.2]⟩⟩
      invFun := fun c =>
        ⟨(c.1, (r + 1) / classLength c.1 - 1), by
          have hpos : 1 ≤ (r + 1) / classLength c.1 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) c.2) (one_le_classLength c.1)
          rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel c.2]⟩
      left_inv := fun ⟨⟨c, k⟩, hck⟩ => by
        apply Subtype.ext; ext
        · rfl
        · dsimp only
          have hdiv : (r + 1) / classLength c = k + 1 := by
            rw [← hck, Nat.mul_div_cancel _ (one_le_classLength c)]
          omega
      right_inv := fun _ => Subtype.ext rfl }
  have hfib_fin : ∀ r : ℕ, Finite (fiber r) := fun r =>
    (Equiv.finite_iff (hfib_equiv r)).mpr
      (finite_primeCircuitClass_dvd hReg.isLocallyFinite (by omega))
  have hfib_card : ∀ r : ℕ, Nat.card (fiber r) ≤ circuitCount Γ (r + 1) := by
    intro r
    have := finite_primeCircuitClass_dvd hReg.isLocallyFinite (by omega : 1 ≤ r + 1)
    have := Fintype.ofFinite {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}
    rw [Nat.card_congr (hfib_equiv r), Nat.card_eq_fintype_card,
      circuitCount_eq_sum_primeCircuitClass (by omega : 1 ≤ r + 1), Fintype.card_eq_sum_ones]
    exact Finset.sum_le_sum fun (c : {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}) _ =>
      one_le_classLength c.1
  have hsigma_summ : Summable (fun s : Σ r : ℕ, fiber r ↦ ‖term s.2.1‖) := by
    have hgeom : Summable (fun r : ℕ ↦
        (Fintype.card Γ.V : ℝ) * (((q : ℝ) + 1) / (q : ℝ)) * ((q : ℝ) * ‖t‖) ^ (r + 1)) :=
      ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by positivity) hqt_lt)).mul_left _
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr
      ⟨fun r => by have := hfib_fin r; exact Summable.of_finite, ?_⟩
    refine hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun r => ?_
    have := hfib_fin r; have := Fintype.ofFinite (fiber r)
    rw [tsum_fintype]
    have hterm_le : ∀ p : fiber r, ‖term p.1‖ ≤ ‖t‖ ^ (r + 1) := by
      intro p; dsimp [term]; rw [norm_div, norm_pow, Complex.norm_natCast, p.2]
      exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ p.1.2 + 1))
    have hcc := (circuitCount_le_closedNbwCount hReg.isLocallyFinite (r + 1)).trans
      (closedNbwCount_le hReg (r + 1))
    simp only [Nat.add_sub_cancel] at hcc
    calc ∑ p : fiber r, ‖term p.1‖
        ≤ ∑ _p : fiber r, ‖t‖ ^ (r + 1) := Finset.sum_le_sum fun p _ => hterm_le p
      _ = (Nat.card (fiber r) : ℝ) * ‖t‖ ^ (r + 1) := by
          simp [Finset.sum_const, ← Nat.card_eq_fintype_card]
      _ ≤ (circuitCount Γ (r + 1) : ℝ) * ‖t‖ ^ (r + 1) := by gcongr; exact_mod_cast hfib_card r
      _ ≤ ((Fintype.card Γ.V * ((q + 1) * q ^ r) : ℕ) : ℝ) * ‖t‖ ^ (r + 1) := by gcongr
      _ = (Fintype.card Γ.V : ℝ) * (((q : ℝ) + 1) / (q : ℝ)) * ((q : ℝ) * ‖t‖) ^ (r + 1) := by
          push_cast; rw [pow_succ', mul_pow]; field_simp [hq_pos.ne']; ring
  let esig : (Σ r : ℕ, fiber r) ≃ PrimeCircuitClass Γ × ℕ :=
    { toFun := fun s => s.2.1
      invFun := fun p =>
        have hpos : 1 ≤ (p.2 + 1) * classLength p.1 :=
          Nat.mul_pos (by omega) (one_le_classLength p.1)
        ⟨(p.2 + 1) * classLength p.1 - 1, ⟨p, (Nat.sub_add_cancel hpos).symm⟩⟩
      left_inv := fun ⟨r, ⟨p, hp⟩⟩ => by
        have hpos : 1 ≤ (p.2 + 1) * classLength p.1 :=
          Nat.mul_pos (by omega) (one_le_classLength p.1)
        have hr_eq : r = (p.2 + 1) * classLength p.1 - 1 := by omega
        subst hr_eq; rfl
      right_inv := fun _ => rfl }
  have hprod_summ : Summable term :=
    ((esig.summable_iff (f := fun p ↦ ‖term p‖)).mp hsigma_summ).of_norm
  have hway1 : HasSum (fun c : PrimeCircuitClass Γ ↦ -Complex.log (1 - t ^ classLength c))
      (∑' p : PrimeCircuitClass Γ × ℕ, term p) := by
    refine hprod_summ.hasSum.prod_fiberwise fun c => ?_
    have htc_lt : ‖t ^ classLength c‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ht_lt1 (by have := one_le_classLength c; omega)
    have hlog := Complex.hasSum_taylorSeries_neg_log' htc_lt
    have heq : (fun k : ℕ ↦ term (c, k)) =
        fun k : ℕ ↦ (t ^ classLength c) ^ (k + 1) / (k + 1) := by
      ext k; dsimp [term]; rw [← pow_mul, mul_comm (k + 1)]; push_cast; rfl
    rwa [heq]
  have hway2 : HasSum
      (fun r : ℕ ↦ ((circuitCount Γ (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ)) * t ^ (r + 1))
      (∑' p : PrimeCircuitClass Γ × ℕ, term p) := by
    refine (esig.hasSum_iff.mpr hprod_summ.hasSum).sigma fun r => ?_
    have := hfib_fin r; have := Fintype.ofFinite (fiber r)
    have := finite_primeCircuitClass_dvd hReg.isLocallyFinite (by omega : 1 ≤ r + 1)
    have := Fintype.ofFinite {c : PrimeCircuitClass Γ // classLength c ∣ r + 1}
    have hsum_r : (∑ p : fiber r, term p.1) =
        ((circuitCount Γ (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ)) * t ^ (r + 1) := by
      rw [← Equiv.sum_comp (hfib_equiv r).symm,
        circuitCount_eq_sum_primeCircuitClass (by omega : 1 ≤ r + 1),
        Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [hfib_equiv, term]
      have hpos : 1 ≤ (r + 1) / classLength c.1 :=
        Nat.div_pos (Nat.le_of_dvd (by omega) c.2) (one_le_classLength c.1)
      rw [Nat.sub_add_cancel hpos, Nat.div_mul_cancel c.2]
      have hcl_ne : (classLength c.1 : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := one_le_classLength c.1; omega)
      have hdiv_cast : (((r + 1) / classLength c.1 : ℕ) : ℂ) =
          ((r + 1 : ℕ) : ℂ) / (classLength c.1 : ℂ) := by
        rw [eq_div_iff hcl_ne]; exact_mod_cast Nat.div_mul_cancel c.2
      rw [hdiv_cast, div_div_eq_mul_div, mul_comm]; ring
    rw [← hsum_r]
    exact hasSum_fintype _
  rwa [hway2.tsum_eq]

private lemma hasProd_exp_ihara_factors {Γ : SerreGraph} [Finite Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    HasProd (fun c : PrimeCircuitClass Γ ↦ (1 - t ^ classLength c)⁻¹)
      ((Complex.exp
        (-∑' r : ℕ, ((circuitCount Γ (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ)) * t ^ (r + 1)))⁻¹) := by
  have ht_lt1 : ‖t‖ < 1 := lt_of_lt_of_le ht (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq))
  have hexp := (ihara_log_series_summary hReg hq ht).neg.cexp
  have hcongr : (Complex.exp ∘ fun c : PrimeCircuitClass Γ ↦
      - -Complex.log (1 - t ^ classLength c)) =
      fun c : PrimeCircuitClass Γ ↦ 1 - t ^ classLength c := by
    ext c; simp only [Function.comp_apply, neg_neg]
    have hne : 1 - t ^ classLength c ≠ 0 := by
      intro h0
      have h1 : t ^ classLength c = 1 := (sub_eq_zero.mp h0).symm
      have hn : ‖t‖ ^ classLength c = 1 := by simpa [norm_pow] using congrArg norm h1
      have hlt : ‖t‖ ^ classLength c < 1 :=
        pow_lt_one₀ (norm_nonneg _) ht_lt1 (by have := one_le_classLength c; omega)
      linarith
    exact Complex.exp_log hne
  rw [hcongr] at hexp
  exact hexp.inv₀ (Complex.exp_ne_zero _)

/-- Convergence (`Multipliable`) of the Ihara zeta Euler product over `PrimeCircuitClass Γ`
on `‖t‖ < q⁻¹`. -/
theorem multipliable_iharaZeta_primeCircuitClass {Γ : SerreGraph} [Finite Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    Multipliable (fun c : PrimeCircuitClass Γ ↦ (1 - t ^ classLength c)⁻¹) :=
  (hasProd_exp_ihara_factors hReg hq ht).multipliable

/-- Convergence (`Multipliable`) of the Ihara zeta Euler product
$\zeta_\Gamma(t) = \prod_{P \in \mathfrak{P}(\Gamma)} (1 - t^{\ell_P})^{-1}$ on `‖t‖ < q⁻¹`. -/
theorem multipliable_iharaZeta {Γ : SerreGraph} [Finite Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    Multipliable (fun P : Γ.PrimeCycle ↦ (1 - t ^ P.length)⁻¹) := by
  refine ((primeCircuitClassEquivPrimeCycle Γ).multipliable_iff
    (f := fun P : Γ.PrimeCycle ↦ (1 - t ^ P.length)⁻¹)).mp ?_
  simpa [Function.comp_def, length_primeCircuitClassEquivPrimeCycle] using
    multipliable_iharaZeta_primeCircuitClass hReg hq ht

/-- Exponential circuit expansion of the reciprocal Ihara zeta function:
$$(\zeta_\Gamma(t))^{-1} = \exp\left(-\sum_{r=1}^{\infty} \frac{c_r(\Gamma)}{r} t^r\right).$$ -/
theorem inv_iharaZeta_eq_exp_neg_tsum {Γ : SerreGraph} [Finite Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    (iharaZeta Γ t)⁻¹ =
      Complex.exp (-∑' r : ℕ,
        ((circuitCount Γ (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ)) * t ^ (r + 1)) := by
  rw [iharaZeta_eq_tprod_primeCircuitClass, (hasProd_exp_ihara_factors hReg hq ht).tprod_eq,
    inv_inv]

private lemma exists_joukowsky_preimage_of_abs_le {q : ℕ} (hq : 1 ≤ q) {x : ℝ}
    (hx : |x| ≤ (q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∃ w : ℂ, w ≠ 0 ∧ w + w⁻¹ = (x : ℂ) ∧ (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ min ‖w‖ ‖w‖⁻¹ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hq_half_ge1 : 1 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hq_ge1 (by norm_num)
  have hprod : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hq_nhalf_le1 : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by nlinarith
  by_cases hx2 : |x| ≤ 2
  · have h4 : 0 ≤ 4 - x ^ 2 := by nlinarith [abs_le.mp hx2]
    let w : ℂ := ((x / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.I
    have hw_sq : Complex.normSq w = 1 := by
      dsimp [w]; rw [Complex.normSq_add_mul_I, div_pow, div_pow, Real.sq_sqrt h4]; ring
    have hw_norm : ‖w‖ = 1 := by rw [Complex.norm_def, hw_sq, Real.sqrt_one]
    have hw_inv : w⁻¹ =
        ((x / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.I := by
      apply inv_eq_of_mul_eq_one_right; dsimp [w]
      calc (((x / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.I) *
            (((x / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.I)
          = (((x / 2 : ℝ) ^ 2 + (Real.sqrt (4 - x ^ 2) / 2) ^ 2 : ℝ) : ℂ) := by
              push_cast
              linear_combination -(((Real.sqrt (4 - x ^ 2) : ℂ) ^ 2) / 4) * Complex.I_sq
        _ = 1 := by
              norm_cast; rw [div_pow, div_pow, Real.sq_sqrt h4]; ring
    refine ⟨w, norm_ne_zero_iff.mp (hw_norm ▸ one_ne_zero), ?_, ?_⟩
    · dsimp [w] at hw_inv ⊢; rw [hw_inv]; push_cast; ring
    · rw [hw_norm, inv_one, min_self]; exact hq_nhalf_le1
  · push Not at hx2
    have h4 : 0 < x ^ 2 - 4 := by nlinarith [sq_abs x]
    have hdiff_sq : (x ^ 2 - 4) ≤
        ((q : ℝ) ^ (1 / 2 : ℝ) - (q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      have hx_sq : x ^ 2 ≤ ((q : ℝ) ^ (1 / 2 : ℝ) + (q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      nlinarith [hprod]
    have hsqrt_le : Real.sqrt (x ^ 2 - 4) ≤
        (q : ℝ) ^ (1 / 2 : ℝ) - (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.sqrt_sq (sub_nonneg.mpr (hq_nhalf_le1.trans hq_half_ge1))]
      exact Real.sqrt_le_sqrt hdiff_sq
    let sgn : ℝ := if 0 ≤ x then 1 else -1
    have hsgn0 : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_x : sgn * |x| = x := by
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (not_le.mp h)]; ring
    let u : ℝ := (|x| + Real.sqrt (x ^ 2 - 4)) / 2
    have hu_ge1 : 1 ≤ u := by dsimp [u]; linarith [Real.sqrt_nonneg (x ^ 2 - 4)]
    have hu_le : u ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by dsimp [u]; linarith
    let w : ℂ := ((sgn * u : ℝ) : ℂ)
    have hw_norm : ‖w‖ = u := by
      dsimp [w]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
        abs_of_nonneg (by linarith)]
    refine ⟨w, norm_ne_zero_iff.mp (by rw [hw_norm]; linarith), ?_, ?_⟩
    · dsimp [w]; rw [← Complex.ofReal_inv, ← Complex.ofReal_add]; congr 1
      have hden : sgn * u ≠ 0 := mul_ne_zero hsgn0 (by linarith)
      dsimp [u] at hden ⊢
      have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
      have hsum_pos : |x| + Real.sqrt (x ^ 2 - 4) ≠ 0 := by
        linarith [Real.sqrt_nonneg (x ^ 2 - 4)]
      field_simp [hsgn0, hsum_pos]
      calc sgn ^ 2 * (|x| + Real.sqrt (x ^ 2 - 4)) ^ 2 + 2 ^ 2
          = 1 * (|x| ^ 2 + Real.sqrt (x ^ 2 - 4) ^ 2 + 2 * |x| * Real.sqrt (x ^ 2 - 4)) + 4 := by
            rw [hsgn_sq]; ring
        _ = 2 * |x| ^ 2 + 2 * |x| * Real.sqrt (x ^ 2 - 4) := by
            rw [Real.sq_sqrt h4.le, habs_sq]; ring
        _ = x * (|x| + Real.sqrt (x ^ 2 - 4)) * 2 * sgn := by
            have h1 : x * sgn = |x| := by
              calc x * sgn = (sgn * |x|) * sgn := by rw [hsgn_x]
                _ = sgn ^ 2 * |x| := by ring
                _ = |x| := by rw [hsgn_sq, one_mul]
            linear_combination 2 * (|x| + Real.sqrt (x ^ 2 - 4)) * h1.symm
        _ = sgn * x * (|x| + Real.sqrt (x ^ 2 - 4)) * 2 := by ring
    · rw [hw_norm, min_eq_right ((inv_le_one_of_one_le₀ hu_ge1).trans hu_ge1)]
      calc (q : ℝ) ^ (-(1 / 2 : ℝ)) = ((q : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
            rw [Real.rpow_neg hq_pos.le]
        _ ≤ u⁻¹ := inv_anti₀ (by linarith) hu_le

private lemma det_ihara_quadratic_eq_prod {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V]
    {q : ℕ} (hq : 1 ≤ q) (t : ℂ) :
    Matrix.det ((1 : Matrix Γ.V Γ.V ℂ) - t • Matrix.of (adjMatrix Γ) + ((q : ℂ) * t ^ 2) • 1) =
      ∏ i : Γ.V, (1 - ((isHermitian_scaledAdjMatrix Γ (q : ℝ)).eigenvalues i : ℂ) *
        (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * t +
        (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 * t ^ 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_half_mul : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hq_half_sq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
  let hA := isHermitian_scaledAdjMatrix Γ (q : ℝ)
  let U : Matrix Γ.V Γ.V ℂ := hA.eigenvectorUnitary
  let Ustar : Matrix Γ.V Γ.V ℂ := star U
  have hUstarU : Ustar * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : Ustar * scaledAdjMatrix Γ (q : ℝ) * U =
      Matrix.diagonal fun i : Γ.V => (hA.eigenvalues i : ℂ) := by
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply, mul_assoc, Function.comp_def] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hadj_eq : Matrix.of (adjMatrix Γ) =
      (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • scaledAdjMatrix Γ (q : ℝ) := by
    ext u v
    rw [Matrix.smul_apply, scaledAdjMatrix_def]
    simp only [Matrix.of_apply, smul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_mul, hq_half_mul, Complex.ofReal_one, one_mul]
  let s : ℂ := (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * t
  have hs_sq : s ^ 2 = (q : ℂ) * t ^ 2 := by
    dsimp [s]; rw [mul_pow, ← Complex.ofReal_pow, hq_half_sq, Complex.ofReal_natCast]
  have hconj :
      Ustar * ((1 : Matrix Γ.V Γ.V ℂ) - t • Matrix.of (adjMatrix Γ) +
        ((q : ℂ) * t ^ 2) • 1) * U =
      Matrix.diagonal fun i : Γ.V => (1 - (hA.eigenvalues i : ℂ) * s + s ^ 2) := by
    rw [hadj_eq, ← hs_sq, smul_smul, mul_comm t]
    change Ustar * (1 - s • scaledAdjMatrix Γ (q : ℝ) + s ^ 2 • 1) * U = _
    rw [mul_add, mul_sub, add_mul, sub_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUstarU, hdiag]
    ext i j; by_cases hij : i = j <;> simp [hij, mul_comm s]
  have hdet_unit : Matrix.det Ustar * Matrix.det U = 1 := by
    rw [← Matrix.det_mul, hUstarU, Matrix.det_one]
  have hdet_eq : Matrix.det ((1 : Matrix Γ.V Γ.V ℂ) - t • Matrix.of (adjMatrix Γ) +
      ((q : ℂ) * t ^ 2) • 1) =
      Matrix.det (Matrix.diagonal fun i : Γ.V => (1 - (hA.eigenvalues i : ℂ) * s + s ^ 2)) := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_unit, one_mul]
  rw [hdet_eq, Matrix.det_diagonal]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp [s]; ring

private lemma summable_circuitCount_div_mul_pow {Γ : SerreGraph} [Finite Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    Summable (fun r : ℕ ↦ ((circuitCount Γ (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ)) * t ^ (r + 1)) := by
  have := Fintype.ofFinite Γ.V
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqt_lt : (q : ℝ) * ‖t‖ < 1 := by
    calc (q : ℝ) * ‖t‖ < (q : ℝ) * (q : ℝ)⁻¹ := mul_lt_mul_of_pos_left ht hq_pos
      _ = 1 := mul_inv_cancel₀ hq_pos.ne'
  have hgeom : Summable (fun r : ℕ ↦
      (Fintype.card Γ.V : ℝ) * (((q : ℝ) + 1) / (q : ℝ)) * ((q : ℝ) * ‖t‖) ^ (r + 1)) :=
    ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by positivity) hqt_lt)).mul_left _
  refine hgeom.of_norm_bounded fun r => ?_
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
  have hcc := (circuitCount_le_closedNbwCount hReg.isLocallyFinite (r + 1)).trans
    (closedNbwCount_le hReg (r + 1))
  simp only [Nat.add_sub_cancel] at hcc
  calc ((circuitCount Γ (r + 1) : ℝ) / ((r + 1 : ℕ) : ℝ)) * ‖t‖ ^ (r + 1)
      ≤ (circuitCount Γ (r + 1) : ℝ) * ‖t‖ ^ (r + 1) := by
          gcongr; exact div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ r + 1))
    _ ≤ ((Fintype.card Γ.V * ((q + 1) * q ^ r) : ℕ) : ℝ) * ‖t‖ ^ (r + 1) := by gcongr
    _ = (Fintype.card Γ.V : ℝ) * (((q : ℝ) + 1) / (q : ℝ)) * ((q : ℝ) * ‖t‖) ^ (r + 1) := by
          push_cast; rw [pow_succ', mul_pow]; field_simp [hq_pos.ne']; ring

private lemma hasSum_kestenMcKay_vietaLucas_log {q : ℕ} (hq : 1 ≤ q) (N : ℕ) {t : ℂ}
    (ht1 : ‖t‖ < 1) :
    HasSum (fun r : ℕ ↦
        -(N : ℂ) *
          (((∫ x : ℝ, (Polynomial.vietaLucas ℝ (r + 1)).eval x
            ∂kestenMcKayMeasure (q : ℝ)) : ℝ) : ℂ) *
          (((((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * t) ^ (r + 1) / ((r : ℂ) + 1)))
      (-(((q : ℂ) - 1) * (N : ℂ) / 2) * Complex.log (1 - t ^ 2)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht2_lt1 : ‖t ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht1 two_ne_zero
  have hlog2 := (Complex.hasSum_taylorSeries_neg_log' ht2_lt1).mul_left
    (((q : ℂ) - 1) * (N : ℂ) / 2)
  rw [mul_neg, ← neg_mul] at hlog2
  have hidx : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun a b h => by dsimp at h; omega
  refine (hidx.hasSum_iff fun r hr => ?_).mp ?_
  · rw [integral_vietaLucas_kestenMcKayMeasure hq (r + 1)]
    have hnot_even : ¬ Even (r + 1) := by
      rintro ⟨m, hm⟩; exact hr ⟨m - 1, by dsimp; omega⟩
    simp [hnot_even]
  · refine hlog2.congr_fun fun m => ?_
    dsimp only [Function.comp_apply]
    rw [integral_vietaLucas_kestenMcKayMeasure hq (2 * m + 1 + 1)]
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hev]
    have hq_rpow :
        (((q : ℝ) ^ (-(((2 * m + 1 + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) = ((q : ℂ)⁻¹) ^ (m + 1) := by
      have heq_r : (q : ℝ) ^ (-(((2 * m + 1 + 1 : ℕ) : ℝ) / 2)) = ((q : ℝ)⁻¹) ^ (m + 1) := by
        rw [show -(((2 * m + 1 + 1 : ℕ) : ℝ) / 2) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hq_pos.le, Real.rpow_natCast, inv_pow]
      rw [heq_r]; push_cast; rfl
    have hs_pow : ((((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * t) ^ (2 * m + 1 + 1) =
        (q : ℂ) ^ (m + 1) * (t ^ 2) ^ (m + 1) := by
      have hq_half_sq : (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, mul_pow, pow_mul, hq_half_sq, pow_mul]
    have hq_cancel : ((q : ℂ)⁻¹) ^ (m + 1) * (q : ℂ) ^ (m + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hq_ne, one_pow]
    have hden_eq : (((2 * m + 1 : ℕ) : ℂ) + 1) = 2 * ((m : ℂ) + 1) := by push_cast; ring
    have hm_ne : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    rw [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one, hq_rpow, hs_pow, hden_eq,
      show ((q : ℂ) - 1) * (N : ℂ) / 2 * ((t ^ 2) ^ (m + 1) / ((m : ℂ) + 1)) =
        (((q : ℂ) - 1) * (N : ℂ) * (t ^ 2) ^ (m + 1)) / (2 * ((m : ℂ) + 1)) by
          field_simp [hm_ne],
      show -(N : ℂ) * -(((q : ℂ) - 1) * ((q : ℂ)⁻¹) ^ (m + 1)) *
          ((q : ℂ) ^ (m + 1) * (t ^ 2) ^ (m + 1) / (2 * ((m : ℂ) + 1))) =
        (((q : ℂ) - 1) * (N : ℂ) * (((q : ℂ)⁻¹) ^ (m + 1) * (q : ℂ) ^ (m + 1)) *
          (t ^ 2) ^ (m + 1)) / (2 * ((m : ℂ) + 1)) by
          field_simp [hm_ne],
      hq_cancel, mul_one]

/-- **Theorem 6.1 (`Ihara-Bass`)**: on a finite nonempty `(q + 1)`-regular Serre graph
(`1 ≤ q`), for all `t ∈ ℂ` with `‖t‖ < q⁻¹`,
$$(\zeta_\Gamma(t))^{-1} = (1 - t^2)^{(q - 1)|V|/2} \det(I - t A + q t^2 I).$$ -/
theorem inv_iharaZeta_eq {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V]
    {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    (iharaZeta Γ t)⁻¹ =
      (1 - t ^ 2) ^ (((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2) *
        Matrix.det ((1 : Matrix Γ.V Γ.V ℂ) - t • Matrix.of (adjMatrix Γ) +
          ((q : ℂ) * t ^ 2) • 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_lt1 : ‖t‖ < 1 := lt_of_lt_of_le ht (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq))
  have h1t2_ne : 1 - t ^ 2 ≠ 0 := by
    intro h0
    have h1 : t ^ 2 = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖t‖ ^ 2 = 1 := by simpa [norm_pow] using congrArg norm h1
    nlinarith [norm_nonneg t]
  let s : ℂ := (((q : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * t
  have hs_norm : ‖s‖ < (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [s]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
    calc (q : ℝ) ^ (1 / 2 : ℝ) * ‖t‖ < (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ)⁻¹ :=
          mul_lt_mul_of_pos_left ht (Real.rpow_pos_of_pos hq_pos _)
      _ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hq_pos]; norm_num
  let hA := isHermitian_scaledAdjMatrix Γ (q : ℝ)
  have heig_log : ∀ i : Γ.V,
      HasSum (fun r : ℕ ↦
        -((Polynomial.vietaLucas ℂ (r + 1)).eval ((hA.eigenvalues i : ℝ) : ℂ) /
          ((r : ℂ) + 1)) * s ^ (r + 1))
        (Complex.log (1 - (hA.eigenvalues i : ℂ) * s + s ^ 2)) := by
    intro i
    obtain ⟨w, hw0, hw_eq, hw_min⟩ :=
      exists_joukowsky_preimage_of_abs_le hq
        (abs_eigenvalue_scaledAdjMatrix_le_stieltjes hReg hq i)
    have hsum := hasSum_neg_eval_vietaLucas_succ_div_mul_pow_log hw0 (hs_norm.trans_le hw_min)
    rwa [hw_eq] at hsum
  have hsum_eig := hasSum_sum fun (i : Γ.V) (_ : i ∈ Finset.univ) => heig_log i
  have htotal := (hasSum_kestenMcKay_vietaLucas_log hq (Fintype.card Γ.V) ht_lt1).add
    (summable_circuitCount_div_mul_pow hReg hq ht).hasSum.neg
  have hterm_eq : ∀ r : ℕ,
      (∑ i : Γ.V, -((Polynomial.vietaLucas ℂ (r + 1)).eval ((hA.eigenvalues i : ℝ) : ℂ) /
        ((r : ℂ) + 1)) * s ^ (r + 1)) =
      (-(Fintype.card Γ.V : ℂ) *
        (((∫ x : ℝ, (Polynomial.vietaLucas ℝ (r + 1)).eval x
          ∂kestenMcKayMeasure (q : ℝ)) : ℝ) : ℂ) *
        (s ^ (r + 1) / ((r : ℂ) + 1))) +
      (-(((circuitCount Γ (r + 1) : ℂ) / ((r + 1 : ℕ) : ℂ)) * t ^ (r + 1))) := by
    intro r
    have hmom := congrArg Complex.ofReal (integral_vietaLucas_graphSpectralMeasure hReg hq (r + 1))
    rw [integral_graphSpectralMeasure (q : ℝ)] at hmom
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_div] at hmom
    have hcard_ne : (Fintype.card Γ.V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hsum_eig_r :
        (∑ i : Γ.V,
          (Polynomial.vietaLucas ℂ (r + 1)).eval ((hA.eigenvalues i : ℝ) : ℂ)) =
        (Fintype.card Γ.V : ℂ) *
          (((∫ x : ℝ, (Polynomial.vietaLucas ℝ (r + 1)).eval x
            ∂kestenMcKayMeasure (q : ℝ)) : ℝ) : ℂ) +
          (((q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) * (circuitCount Γ (r + 1) : ℂ) := by
      have hev_cast : ∀ i : Γ.V,
          (((Polynomial.vietaLucas ℝ (r + 1)).eval (hA.eigenvalues i) : ℝ) : ℂ) =
          (Polynomial.vietaLucas ℂ (r + 1)).eval ((hA.eigenvalues i : ℝ) : ℂ) := fun i =>
        Polynomial.ofReal_eval_vietaLucas (hA.eigenvalues i) (r + 1)
      simp_rw [hev_cast] at hmom; field_simp [hcard_ne] at hmom ⊢; linear_combination hmom
    have hq_s_cancel :
        (((q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) * s ^ (r + 1) = t ^ (r + 1) := by
      have h1 : (q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (r + 1) =
          1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos]
        have hexp0 : -(((r + 1 : ℕ) : ℝ) / 2) + (1 / 2 : ℝ) * ((r + 1 : ℕ) : ℝ) = 0 := by ring
        rw [hexp0, Real.rpow_zero]
      have h1c := congrArg Complex.ofReal h1
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one] at h1c
      dsimp [s]; rw [mul_pow]; linear_combination t ^ (r + 1) * h1c
    rw [← Finset.sum_mul]; simp_rw [← neg_div]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, hsum_eig_r, neg_add, add_div, add_mul]
    congr 1
    · ring
    · rw [neg_div, neg_mul, div_mul_eq_mul_div,
        mul_comm ((((q : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)),
        mul_assoc (circuitCount Γ (r + 1) : ℂ), hq_s_cancel]
      push_cast; ring
  have hexp_both := congrArg Complex.exp
    ((hsum_eig.congr_fun fun r => (hterm_eq r).symm).unique htotal)
  rw [Complex.exp_sum, Complex.exp_add] at hexp_both
  have hprod_eq :
      (∏ i : Γ.V, Complex.exp (Complex.log (1 - (hA.eigenvalues i : ℂ) * s + s ^ 2))) =
      Matrix.det ((1 : Matrix Γ.V Γ.V ℂ) - t • Matrix.of (adjMatrix Γ) +
        ((q : ℂ) * t ^ 2) • 1) := by
    rw [det_ihara_quadratic_eq_prod hq t]
    refine Finset.prod_congr rfl fun i _ => ?_
    obtain ⟨w, hw0, hw_eq, hw_min⟩ :=
      exists_joukowsky_preimage_of_abs_le hq
        (abs_eigenvalue_scaledAdjMatrix_le_stieltjes hReg hq i)
    have hne : 1 - (hA.eigenvalues i : ℂ) * s + s ^ 2 ≠ 0 := by
      rw [← hw_eq]
      exact Polynomial.one_sub_add_inv_mul_add_sq_ne_zero hw0 (hs_norm.trans_le hw_min)
    rw [Complex.exp_log hne]; dsimp [s]; ring
  have hcpow_neg :
      Complex.exp (-(((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2) * Complex.log (1 - t ^ 2)) =
      ((1 - t ^ 2) ^ (((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2))⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero h1t2_ne, ← Complex.exp_neg]; congr 1; ring
  rw [hprod_eq, hcpow_neg, ← inv_iharaZeta_eq_exp_neg_tsum hReg hq ht] at hexp_both
  have hcpow_ne : (1 - t ^ 2) ^ (((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1t2_ne)
  calc (iharaZeta Γ t)⁻¹
      = (1 - t ^ 2) ^ (((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2) *
          (((1 - t ^ 2) ^ (((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2))⁻¹ *
            (iharaZeta Γ t)⁻¹) := by
          rw [← mul_assoc, mul_inv_cancel₀ hcpow_ne, one_mul]
    _ = (1 - t ^ 2) ^ (((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2) *
          Matrix.det ((1 : Matrix Γ.V Γ.V ℂ) - t • Matrix.of (adjMatrix Γ) +
            ((q : ℂ) * t ^ 2) • 1) := by rw [← hexp_both]

/-- **Theorem 6.1 (`Ihara-Bass`, integer-exponent form)** when `2 ∣ (q - 1) * |V|`. -/
theorem inv_iharaZeta_eq_pow_of_even {Γ : SerreGraph} [Fintype Γ.V] [DecidableEq Γ.V] [Nonempty Γ.V]
    {q : ℕ} (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q)
    (heven : 2 ∣ (q - 1) * Fintype.card Γ.V) {t : ℂ} (ht : ‖t‖ < (q : ℝ)⁻¹) :
    (iharaZeta Γ t)⁻¹ =
      (1 - t ^ 2) ^ (((q - 1) * Fintype.card Γ.V) / 2) *
        Matrix.det ((1 : Matrix Γ.V Γ.V ℂ) - t • Matrix.of (adjMatrix Γ) +
          ((q : ℂ) * t ^ 2) • 1) := by
  rw [inv_iharaZeta_eq hReg hq ht]; congr 1
  have hcast : (((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2) =
      ((((q - 1) * Fintype.card Γ.V) / 2 : ℕ) : ℂ) := by
    have hdiv_c := congrArg (Nat.cast : ℕ → ℂ) (Nat.div_mul_cancel heven)
    push_cast [hq] at hdiv_c
    rw [← hdiv_c]; ring
  rw [hcast, Complex.cpow_natCast]

end IharaBassTheorem

/-! ### Section 6.5 Printed-Formula Discrepancy: Missing `q` Factor in Ihara–Bass -/

section IharaBassDiscrepancy

private lemma adjMatrix_complete4 (u v : Fin 4) :
    adjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph u v = if u = v then 0 else 1 := by
  let u' : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V := u
  let v' : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V := v
  have h1 : adjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph u v =
      (nbwCount (⊤ : SimpleGraph (Fin 4)).toSerreGraph 1 u' v' : ℂ) := rfl
  rw [h1, nbwCount_one]
  by_cases huv : u = v
  · subst huv
    have hemp : {e : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E |
        (⊤ : SimpleGraph (Fin 4)).toSerreGraph.src e = u' ∧
        (⊤ : SimpleGraph (Fin 4)).toSerreGraph.tgt e = u'} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1e h2e
      have hadj : (⊤ : SimpleGraph (Fin 4)).Adj e.fst e.snd := e.adj
      rw [SimpleGraph.top_adj] at hadj
      exact hadj (h1e.trans h2e.symm)
    rw [hemp, Set.ncard_empty, Nat.cast_zero]
    exact (ite_eq_left_iff.mpr fun h => absurd rfl h).symm
  · let e₀ : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E :=
      (⟨(u, v), (SimpleGraph.top_adj u v).mpr huv⟩ : (⊤ : SimpleGraph (Fin 4)).Dart)
    have hsgl : {e : (⊤ : SimpleGraph (Fin 4)).toSerreGraph.E |
        (⊤ : SimpleGraph (Fin 4)).toSerreGraph.src e = u' ∧
        (⊤ : SimpleGraph (Fin 4)).toSerreGraph.tgt e = v'} = {e₀} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1e, h2e⟩
        exact SimpleGraph.Dart.ext (e : (⊤ : SimpleGraph (Fin 4)).Dart) e₀ (Prod.ext h1e h2e)
      · rintro rfl; exact ⟨rfl, rfl⟩
    rw [hsgl, Set.ncard_singleton, Nat.cast_one]
    exact (ite_eq_right_iff.mpr fun h => absurd h huv).symm

/-- Counterexample showing the printed Theorem 6.1 (`Ihara-Bass`) formula
$(1 - t^2)^{(q-1)|V|/2} \det(I - t A + t^2 I)$ (missing the `q` factor in `q t^2 I`) in
`arXiv:2406.17505v3` fails on $K_4$ (`q = 2`, `t = 1 / 4`). -/
theorem iharaBass_printed_missing_q_false :
    ∃ (Γ : SerreGraph.{0, 0}) (_ : Fintype Γ.V) (_ : DecidableEq Γ.V) (_ : Nonempty Γ.V)
      (q : ℕ) (_hReg : IsRegular Γ (q + 1)) (_ : 1 ≤ q) (t : ℂ),
      ‖t‖ < (q : ℝ)⁻¹ ∧
      (iharaZeta Γ t)⁻¹ ≠
        (1 - t ^ 2) ^ (((q : ℂ) - 1) * (Fintype.card Γ.V : ℂ) / 2) *
          Matrix.det ((1 : Matrix Γ.V Γ.V ℂ) - t • Matrix.of (adjMatrix Γ) + t ^ 2 • 1) := by
  have hdeg3 : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (2 + 1) := fun v => by
    fin_cases v <;> decide
  have hReg : IsRegular (⊤ : SimpleGraph (Fin 4)).toSerreGraph (2 + 1) :=
    SimpleGraph.isRegular_toSerreGraph hdeg3
  let instF : Fintype (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V := inferInstanceAs (Fintype (Fin 4))
  let instD : DecidableEq (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V :=
    inferInstanceAs (DecidableEq (Fin 4))
  let instN : Nonempty (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V :=
    inferInstanceAs (Nonempty (Fin 4))
  refine ⟨(⊤ : SimpleGraph (Fin 4)).toSerreGraph, instF, instD, instN, 2, hReg,
    by omega, (1 / 4 : ℂ), by norm_num, ?_⟩
  have htrue := @inv_iharaZeta_eq (⊤ : SimpleGraph (Fin 4)).toSerreGraph
    instF instD instN 2 hReg (by omega) (1 / 4 : ℂ) (by norm_num)
  rw [htrue]
  have hfac_ne : (1 - (1 / 4 : ℂ) ^ 2) ^
      (((2 : ℂ) - 1) * (@Fintype.card _ instF : ℂ) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  let A4 : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun u v : Fin 4 => adjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph u v
  have hdet_true :
      Matrix.det ((1 : Matrix (Fin 4) (Fin 4) ℂ) - (1 / 4 : ℂ) • A4 +
        ((2 : ℂ) * (1 / 4 : ℂ) ^ 2) • 1) = (3993 / 4096 : ℂ) := by
    rw [Matrix.det_fin_four]
    simp only [A4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, adjMatrix_complete4]
    norm_num
  have hdet_printed :
      Matrix.det ((1 : Matrix (Fin 4) (Fin 4) ℂ) - (1 / 4 : ℂ) • A4 +
        (1 / 4 : ℂ) ^ 2 • 1) = (46305 / 65536 : ℂ) := by
    rw [Matrix.det_fin_four]
    simp only [A4, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, adjMatrix_complete4]
    norm_num
  intro hbad
  have hdet_eq := mul_left_cancel₀ hfac_ne hbad
  have hdet_lhs :
      @Matrix.det (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V instD instF ℂ _
        ((1 : Matrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V
            (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V ℂ) -
          (1 / 4 : ℂ) • Matrix.of (adjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph) +
          ((2 : ℂ) * (1 / 4 : ℂ) ^ 2) • 1) = (3993 / 4096 : ℂ) := hdet_true
  have hdet_rhs :
      @Matrix.det (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V instD instF ℂ _
        ((1 : Matrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V
            (⊤ : SimpleGraph (Fin 4)).toSerreGraph.V ℂ) -
          (1 / 4 : ℂ) • Matrix.of (adjMatrix (⊤ : SimpleGraph (Fin 4)).toSerreGraph) +
          (1 / 4 : ℂ) ^ 2 • 1) = (46305 / 65536 : ℂ) := hdet_printed
  rw [show ((2 : ℂ) * (1 / 4 : ℂ) ^ 2) = (((2 : ℕ) : ℂ) * (1 / 4 : ℂ) ^ 2) by norm_num] at hdet_lhs
  rw [hdet_lhs, hdet_rhs] at hdet_eq
  norm_num at hdet_eq

end IharaBassDiscrepancy

end Papers.arxiv_2406_17505
