/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.InfiniteEulerian.Characterization
public import Papers.arxiv_2409_03113.SeparationMultiMagic
public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic

import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.Primrec.Code
import Mathlib.Computability.PartrecCode
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One

/-!
# Multigraph Separation, Decidability, and Two-Ended Eulerian Complexity

Formalizes the multigraph extensions of Theorem 3.5, Corollary 3.6, and the $\Delta_2^0$ upper
bound of Theorem 5.5 (`\label{thm:hardness-e_2-2fin}`, `L2016–2022`) from
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`,
`main.tex`, Section 5 Remark `L744–L746` and Section 5.2
`L2011–2022`) on `NatMultiGraph` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `magicCompMultiCode_eq`: uniform soundness of `magicCompMultiCode` computing `M.comp E` given
  `(c, W, k, E)` with `W ∈ M.sepmax` and `k = M.ends`.
* `computable_comp_multi_of_finite_ends`, `computablePred_sep_multi_of_finite_ends`,
  `computablePred_sepmax_multi_of_finite_ends`: decidability of `M.comp`, `M.sep`, and
  `M.sepmax` on any connected highly computable multigraph with finitely many ends.
* `exists_computableIn_jump_mem_sep_multi`: uniform $\emptyset'$-computable witness selection in
  `(F e).sep` for uniformly highly computable connected multigraphs.
* `isDelta_two_twoWayEulerian_of_ends_eq_two`: $\Delta_2^0$ (`IsDelta ∅ 2`) upper bound for the
  two-way infinite Eulerian trail problem on connected two-ended uniformly highly computable
  multigraphs.

## Source correspondence

* `main.tex`:
  - Section 3.1 (Theorem 3.5 `\label{thm:magic_function}`, Corollary 3.6
    `\label{cor:sep-is-decidable-on-graphs-with-finitely-many-ends}`, `L317–358`) via Section 5
    Remark (`L744–L746`): `magicCompMultiCode_eq`, `computable_comp_multi_of_finite_ends`,
    `computablePred_sep_multi_of_finite_ends`, `computablePred_sepmax_multi_of_finite_ends`.
  - Section 5.2 (Theorem 5.5 `\label{thm:hardness-e_2-2fin}`, `L2011–2022`):
    `exists_computableIn_jump_mem_sep_multi`, `isDelta_two_twoWayEulerian_of_ends_eq_two`.

## Formalization Notes

None.
-/

public section

open Encodable Denumerable Set
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Decidability of `comp`, `sep`, and `sepmax` for Finite-Ended Multigraphs -/

section DecidabilityMulti

private lemma rfindOpt_eq_some_of_magic {α : Type*} {f : ℕ → Option α} {a : α}
    (hex : ∃ s b, f s = some b) (hsound : ∀ s b, f s = some b → b = a) :
    Nat.rfindOpt f = Part.some a := by
  have hd : (Nat.rfindOpt f).Dom := let ⟨s, b, hb⟩ := hex; Nat.rfindOpt_dom.mpr ⟨s, b, hb⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hd); rw [← Part.some_get hd, hsound s' _ hs']

/-- Uniform soundness of `magicCompMultiCode` on every connected realized multigraph with
finitely many ends and a maximally separating witness `W ∈ M.sepmax`. -/
theorem magicCompMultiCode_eq {c : NatMultiGraphCode} {M : NatMultiGraph}
    (hc : RealizesMultiCode c M) (hconn : M.toGraph.Connected) {W : MultiFinset}
    (hW : (W : Set MultiEdge) ∈ M.sepmax) {k : ℕ} (hk : (k : ℕ∞) = M.ends)
    (E : MultiFinset) :
    magicCompMultiCode (c, W, k, E) = Part.some (M.comp (E : Set MultiEdge)) :=
  magicCompMultiCode_def _ ▸
    rfindOpt_eq_some_of_magic (tryMagicCompMulti_exists hc hconn hW hk E)
      (tryMagicCompMulti_sound hc hconn hW hk E)

/-- **Theorem 3.5 (multigraphs)**: On any connected highly computable multigraph `M` with
finitely many ends, `E ↦ M.comp E` is computable. -/
theorem computable_comp_multi_of_finite_ends {M : NatMultiGraph}
    (hM : IsHighlyComputableMulti M) (hconn : M.toGraph.Connected) (hends : M.ends < ⊤) :
    Computable (fun E : MultiFinset ↦ M.comp (E : Set MultiEdge)) := by
  classical
  obtain ⟨c, hc⟩ := hM.exists_realizesMultiCode
  obtain ⟨W_set, hW_set⟩ := exists_mem_sepmax_multi_of_ends_lt_top hconn hends
  have hW_fin : W_set.Finite := (Graph.mem_sepmaxSet_iff.mp (M.sepmax_def ▸ hW_set)).2.1
  let W : MultiFinset := hW_fin.toFinset
  have hW : (W : Set MultiEdge) ∈ M.sepmax := by
    simpa [W, Set.Finite.coe_toFinset] using hW_set
  let k : ℕ := M.ends.toNat
  have hk : (k : ℕ∞) = M.ends := ENat.natCast_toNat hends.ne
  have hp : Partrec (fun E : MultiFinset ↦ magicCompMultiCode (c, W, k, E)) :=
    partrec_magicCompMultiCode.comp ((Computable.const c).pair
      ((Computable.const W).pair ((Computable.const k).pair Computable.id)))
  exact hp.of_eq fun E ↦ magicCompMultiCode_eq hc hconn hW hk E

private lemma computable_subset_edgeSet_multi_bool {M : NatMultiGraph}
    (hM : IsHighlyComputableMulti M) :
    ∃ b : MultiFinset → Bool, Computable b ∧
      ∀ E : MultiFinset, b E = true ↔ (E : Set MultiEdge) ⊆ E(M.toGraph) := by
  have he1 : Computable (fun e : MultiEdge ↦ (sym2NatEquiv e.1).1) :=
    Computable.fst.comp (primrec_sym2NatEquiv.to_comp.comp Computable.fst)
  have he2 : Computable (fun e : MultiEdge ↦ (sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2) :=
    Primrec.nat_add.to_comp.comp he1
      (Computable.snd.comp (primrec_sym2NatEquiv.to_comp.comp Computable.fst))
  have hM_mult : Computable (fun p : ℕ × ℕ ↦ M.mult p.1 p.2) :=
    ((isHighlyComputableMulti_def M).mp hM).2.1
  let heB : MultiEdge → Bool := fun e ↦
    decide (e.2 < M.mult (sym2NatEquiv e.1).1 ((sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2))
  have he : Computable heB :=
    (Primrec.nat_lt.comp Primrec.fst Primrec.snd).decide.to_comp.comp
      (Computable.snd.pair (hM_mult.comp (he1.pair he2)))
  let step : List MultiEdge → ℕ × Bool → Bool := fun l p ↦
    p.2 && (l[p.1]?.map heB).getD true
  have hstep : Computable₂ step := (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
    (Computable.option_getD (Computable.option_map (Computable.list_getElem?.comp
      Computable.fst (Computable.fst.comp Computable.snd)) (he.comp Computable.snd).to₂)
      (Computable.const true))).to₂
  let bList : List MultiEdge → Bool :=
    fun l ↦ Nat.rec true (fun idx acc ↦ step l (idx, acc)) l.length
  have hbList : Computable bList :=
    Computable.nat_rec Computable.list_length (Computable.const true) hstep
  have hbList_eq : ∀ (l : List MultiEdge) (n : ℕ),
      Nat.rec true (fun idx acc ↦ step l (idx, acc)) n =
        decide (∀ idx < n, ∀ e, l[idx]? = some e →
          e.2 < M.mult (sym2NatEquiv e.1).1 ((sym2NatEquiv e.1).1 + (sym2NatEquiv e.1).2)) := by
    intro l n; induction n with
    | zero => simp
    | succ n ih =>
      dsimp only; rw [ih]; simp only [step]
      cases hget : l[n]? with
      | none =>
        simp only [Option.map_none, Option.getD_none, Bool.and_true, decide_eq_decide]
        refine ⟨fun h idx hlt e he' ↦ ?_, fun h idx hlt e he' ↦ h idx (Nat.lt_succ_of_lt hlt) e he'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · exact h idx hlt' e he'
        · rw [hget] at he'; cases he'
      | some e =>
        simp only [Option.map_some, Option.getD_some, Bool.and_eq_decide, decide_eq_decide, heB,
          decide_eq_true_eq]
        refine ⟨fun ⟨h1, h2⟩ idx hlt e' he' ↦ ?_, fun h ↦ ⟨fun idx hlt e' he' ↦
          h idx (Nat.lt_succ_of_lt hlt) e' he', h n (Nat.lt_succ_self n) e hget⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · exact h1 idx hlt' e' he'
        · rw [hget, Option.some.injEq] at he'; exact he' ▸ h2
  refine ⟨fun E ↦ bList (finsetToList E), hbList.comp computable_finsetToList, fun E ↦ ?_⟩
  simp only [bList, hbList_eq, decide_eq_true_eq, Set.subset_def, Finset.mem_coe]
  refine ⟨fun h e heE ↦ ?_, fun h idx _ e hget ↦ ?_⟩
  · obtain ⟨idx, hget⟩ := List.mem_iff_getElem?.mp (mem_finsetToList.mpr heE)
    have hlt := (List.getElem?_eq_some_iff.mp hget).1
    have hlt' := h idx hlt e hget
    rwa [← Prod.eta e, ← sym2NatEquiv_eta e.1, M.mem_edgeSet_toGraph]
  · have heM := h e (mem_finsetToList.mp (List.mem_iff_getElem?.mpr ⟨idx, hget⟩))
    rwa [← Prod.eta e, ← sym2NatEquiv_eta e.1, M.mem_edgeSet_toGraph] at heM

private lemma computablePred_of_bool_and {α : Type*} [Primcodable α] {p q : α → Prop}
    {b₁ b₂ : α → Bool} (hb₁ : Computable b₁) (hb₂ : Computable b₂)
    (hp : ∀ x, b₁ x = true ↔ p x) (hq : ∀ x, b₂ x = true ↔ q x) :
    ComputablePred (fun x ↦ p x ∧ q x) :=
  ComputablePred.computable_iff.mpr ⟨fun x ↦ b₁ x && b₂ x,
    Primrec.and.to_comp.comp hb₁ hb₂, funext fun x ↦ propext (by simp [hp, hq])⟩

/-- **Corollary 3.6 (`sep`, multigraphs)**: On any connected highly computable multigraph `M` with
finitely many ends, `M.sep` is decidable on finite multiedge sets. -/
theorem computablePred_sep_multi_of_finite_ends {M : NatMultiGraph}
    (hM : IsHighlyComputableMulti M) (hconn : M.toGraph.Connected) (hends : M.ends < ⊤) :
    ComputablePred (fun E : MultiFinset ↦ (E : Set MultiEdge) ∈ M.sep) := by
  have hcomp := computable_comp_multi_of_finite_ends hM hconn hends
  obtain ⟨b₁, hb₁, hp₁⟩ := computable_subset_edgeSet_multi_bool hM
  have hb₂ : Computable (fun E : MultiFinset ↦ decide (2 ≤ M.comp (E : Set MultiEdge))) :=
    (Primrec.nat_le.comp Primrec.fst Primrec.snd).decide.to_comp.comp
      ((Computable.const 2).pair hcomp)
  refine (computablePred_of_bool_and hb₁ hb₂ hp₁ fun _ ↦ decide_eq_true_iff).of_eq fun E ↦ ?_
  rw [NatMultiGraph.sep_def, Graph.mem_sepSet_iff, ← hconn.cast_compCountNat_eq E.finite_toSet,
    ← M.comp_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, E.finite_toSet, by exact_mod_cast h2⟩,
    fun ⟨h1, _, h2⟩ ↦ ⟨h1, by exact_mod_cast h2⟩⟩

/-- **Corollary 3.6 (`sepmax`, multigraphs)**: On any connected highly computable multigraph `M`
with finitely many ends, `M.sepmax` is decidable on finite multiedge sets. -/
theorem computablePred_sepmax_multi_of_finite_ends {M : NatMultiGraph}
    (hM : IsHighlyComputableMulti M) (hconn : M.toGraph.Connected) (hends : M.ends < ⊤) :
    ComputablePred (fun E : MultiFinset ↦ (E : Set MultiEdge) ∈ M.sepmax) := by
  have hcomp := computable_comp_multi_of_finite_ends hM hconn hends
  obtain ⟨b₁, hb₁, hp₁⟩ := computable_subset_edgeSet_multi_bool hM
  have hb₂ : Computable (fun E : MultiFinset ↦ decide (M.comp (E : Set MultiEdge) =
      M.ends.toNat)) :=
    (Primrec.eq.comp Primrec.fst Primrec.snd).decide.to_comp.comp
      (hcomp.pair (Computable.const M.ends.toNat))
  refine (computablePred_of_bool_and hb₁ hb₂ hp₁ fun _ ↦ decide_eq_true_iff).of_eq fun E ↦ ?_
  rw [NatMultiGraph.sepmax_def, Graph.mem_sepmaxSet_iff,
    ← hconn.cast_compCountNat_eq E.finite_toSet,
    ← M.comp_def, ← M.ends_def, ← ENat.natCast_toNat hends.ne]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, E.finite_toSet, by exact_mod_cast h2⟩,
    fun ⟨h1, _, h2⟩ ↦ ⟨h1, by exact_mod_cast h2⟩⟩

end DecidabilityMulti

/-! ### 2. Two-Ended Eulerian Trail Upper Bound -/

section TwoWayEulerianUpperBound

/-- Uniform $\emptyset'$-computable selection of a separating finite multiedge set
`g e ∈ (F e).sep` for any uniformly highly computable sequence of connected multigraphs
with non-empty separation sets. -/
theorem exists_computableIn_jump_mem_sep_multi {F : ℕ → NatMultiGraph}
    (hF : IsUniformlyHighlyComputableMulti F)
    (hconn : ∀ e, (F e).toGraph.Connected) (hsep : ∀ e, (F e).sep.Nonempty) :
    ∃ g : ℕ → MultiFinset,
      ComputableIn {(∅ : Set ℕ).jump.oracle} g ∧ ∀ e, (g e : Set MultiEdge) ∈ (F e).sep := by
  classical
  obtain ⟨code, hcode, hreal⟩ := hF.exists_computable_multiCode
  have hΔ₂ : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 sepMultiUniformPred :=
    isPi_empty_one_sepMultiUniform.delta_succ
  obtain ⟨dec, hdec_comp, hdec_iff⟩ := TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.mp
    (PaperLib.ArithmeticalHierarchy.isDelta_two_iff_isSigma_zero_jump.mp hΔ₂)
  let c : ℕ × ℕ → Bool := fun p ↦ dec (code p.1, Denumerable.ofNat MultiFinset p.2)
  have hc : ComputableIn {(∅ : Set ℕ).jump.oracle} c :=
    hdec_comp.comp ((hcode.computableIn.comp ComputableIn.fst).pair
      ((Computable.ofNat MultiFinset).computableIn.comp ComputableIn.snd))
  have hex : ∀ e, ∃ n, c (e, n) = true := fun e ↦ by
    obtain ⟨S, hS⟩ := hsep e
    have hSfin : S.Finite := (Graph.mem_sepSet_iff.mp ((F e).sep_def ▸ hS)).2.1
    refine ⟨@encode MultiFinset Denumerable.toEncodable hSfin.toFinset, (hdec_iff _).mpr
      ((sepMultiUniformPred_iff_mem_sep (hreal e) (hconn e) _).mpr ?_)⟩
    dsimp only; rw [Denumerable.ofNat_encode, Set.Finite.coe_toFinset]; exact hS
  have hnot : ComputableIn {(∅ : Set ℕ).jump.oracle} (fun p : ℕ × ℕ ↦ !c p) :=
    Primrec.not.computableIn.comp hc
  let findIdx : ℕ → ℕ := fun e ↦ Nat.find (hex e)
  have hfind : ComputableIn {(∅ : Set ℕ).jump.oracle} findIdx := by
    refine (Nat.RecursiveIn.rfind hnot).of_eq fun e ↦ ?_
    simp only [decode_prod_val, decode_nat, Nat.unpair_pair, Option.map_some, Option.bind_some,
      Part.map_some, Part.map_eq_map, Part.coe_some, Part.bind_some, encode_nat]
    have hrfind : (Nat.rfind fun y ↦ Part.some (decide (encode (!c (e, y)) = 0))) =
        Nat.rfind fun y ↦ Part.some (c (e, y)) := by
      congr 1; funext y; cases c (e, y) <;> rfl
    rw [hrfind, Part.eq_some_iff]
    refine Nat.mem_rfind.2 ⟨?_, fun {y} hy ↦ ?_⟩
    · simp [findIdx, Nat.find_spec (hex e)]
    · simp [Bool.eq_false_iff.2 (Nat.find_min (hex e) hy)]
  refine ⟨fun e ↦ Denumerable.ofNat MultiFinset (findIdx e),
    (Computable.ofNat MultiFinset).computableIn.comp hfind, fun e ↦ ?_⟩
  exact (sepMultiUniformPred_iff_mem_sep (hreal e) (hconn e) _).mp
    ((hdec_iff _).mp (Nat.find_spec (hex e)))

private def haltSearchChk (q : (NatMultiGraphCode × ℕ) × ℕ) : Bool :=
  let E := Denumerable.ofNat MultiFinset q.2.unpair.1
  let s := q.2.unpair.2.unpair.1
  let b := q.2.unpair.2.unpair.2.unpair.1
  let fuel := q.2.unpair.2.unpair.2.unpair.2.unpair.1
  let eL := Denumerable.ofNat (List MultiEdge) q.2.unpair.2.unpair.2.unpair.2.unpair.2
  decide (tryFilterEdgesM (q.1.1, fuel) E = some eL) &&
    edgeListIsEvenBoolM eL &&
    decide (tryMagicCompMulti (q.1.1, Denumerable.ofNat MultiFinset q.1.2, 2, E) s = some b) &&
    decide (2 ≤ b)

private lemma primrec_haltSearchChk : Primrec haltSearchChk := by
  have hc : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦ q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hW : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦ Denumerable.ofNat MultiFinset q.1.2) :=
    (Primrec.ofNat MultiFinset).comp (Primrec.snd.comp Primrec.fst)
  have hE : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦
      Denumerable.ofNat MultiFinset q.2.unpair.1) :=
    (Primrec.ofNat MultiFinset).comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hs : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦ q.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  have hb : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦ q.2.unpair.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))))
  have hfuel : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦
      q.2.unpair.2.unpair.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))))))
  have heL : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦
      Denumerable.ofNat (List MultiEdge) q.2.unpair.2.unpair.2.unpair.2.unpair.2) :=
    (Primrec.ofNat (List MultiEdge)).comp (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
        (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))))))
  have h1 : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦
      decide (tryFilterEdgesM (q.1.1, q.2.unpair.2.unpair.2.unpair.2.unpair.1)
        (Denumerable.ofNat MultiFinset q.2.unpair.1) =
        some (Denumerable.ofNat (List MultiEdge)
          q.2.unpair.2.unpair.2.unpair.2.unpair.2))) :=
    (Primrec.eq.comp (primrec₂_tryFilterEdgesM.comp (hc.pair hfuel) hE)
      (Primrec.option_some.comp heL)).decide
  have h2 : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦
      edgeListIsEvenBoolM (Denumerable.ofNat (List MultiEdge)
        q.2.unpair.2.unpair.2.unpair.2.unpair.2)) :=
    primrec_edgeListIsEvenBoolM.comp heL
  have h3 : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦
      decide (tryMagicCompMulti (q.1.1, Denumerable.ofNat MultiFinset q.1.2, 2,
        Denumerable.ofNat MultiFinset q.2.unpair.1) q.2.unpair.2.unpair.1 =
        some q.2.unpair.2.unpair.2.unpair.1)) :=
    (Primrec.eq.comp (primrec₂_tryMagicCompMulti.comp
      (hc.pair (hW.pair ((Primrec.const 2).pair hE))) hs)
      (Primrec.option_some.comp hb)).decide
  have h4 : Primrec (fun q : (NatMultiGraphCode × ℕ) × ℕ ↦
      decide (2 ≤ q.2.unpair.2.unpair.2.unpair.1)) :=
    (Primrec.nat_le.comp (Primrec.const 2) hb).decide
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

/-- **Theorem 5.5 (`\label{thm:hardness-e_2-2fin}`, upper bound)**: For any uniformly highly
computable sequence `(F e)` of connected two-ended multigraphs with countable edge sets, the
property that `(F e).toGraph` admits a two-way infinite Eulerian trail is $\Delta_2^0$
(`IsDelta ∅ 2`). -/
theorem isDelta_two_twoWayEulerian_of_ends_eq_two {F : ℕ → NatMultiGraph}
    (hF : IsUniformlyHighlyComputableMulti F)
    (hconn : ∀ e, (F e).toGraph.Connected)
    (hcount : ∀ e, E((F e).toGraph).Countable)
    (hends : ∀ e, (F e).ends = 2) :
    TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2
      (fun e ↦ (F e).toGraph.HasTwoWayEulerianTrail) := by
  classical
  obtain ⟨code, hcode, hreal⟩ := hF.exists_computable_multiCode
  have hEvenΔ₂ : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 (fun e ↦ (F e).toGraph.IsEven) :=
    ((isPi_empty_one_evenDegreeMultiUniform.delta_succ).preimage hcode.computableIn).of_eq fun e ↦
      evenDegreeMultiUniformPred_iff (hreal e)
  have hends_lt : ∀ e, (F e).ends < ⊤ := fun e ↦ hends e ▸ (by decide : (2 : ℕ∞) < ⊤)
  have hsep : ∀ e, (F e).sep.Nonempty := fun e ↦ by
    rw [← sepmax_multi_eq_sep_of_ends_eq_two (hends e)]
    exact exists_mem_sepmax_multi_of_ends_lt_top (hconn e) (hends_lt e)
  obtain ⟨W, hW_comp, hW_sep⟩ := exists_computableIn_jump_mem_sep_multi hF hconn hsep
  have hW_sepmax : ∀ e, (W e : Set MultiEdge) ∈ (F e).sepmax := fun e ↦ by
    rw [sepmax_multi_eq_sep_of_ends_eq_two (hends e)]; exact hW_sep e
  let HaltSearch : ℕ × ℕ → Prop := fun p ↦
    ∃ (E : MultiFinset) (s b fuel : ℕ) (eL : List MultiEdge),
      tryFilterEdgesM (code p.1, fuel) E = some eL ∧
      edgeListIsEvenBoolM eL = true ∧
      tryMagicCompMulti (code p.1, Denumerable.ofNat MultiFinset p.2, 2, E) s = some b ∧
      2 ≤ b
  have hHaltSigma1 : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 1 HaltSearch := by
    let chk : (ℕ × ℕ) × ℕ → Bool := fun q ↦ haltSearchChk ((code q.1.1, q.1.2), q.2)
    have hchk : Computable chk :=
      primrec_haltSearchChk.to_comp.comp
        (((hcode.comp (Computable.fst.comp Computable.fst)).pair
          (Computable.snd.comp Computable.fst)).pair Computable.snd)
    refine TauCeti.ArithmeticalHierarchy.isSigma_one_iff.mpr ⟨chk, hchk.computableIn, fun p ↦ ?_⟩
    simp only [HaltSearch, chk, haltSearchChk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
    refine ⟨fun ⟨E, s, b, fuel, eL, h1, h2, h3, h4⟩ ↦
      ⟨Nat.pair (@encode MultiFinset Denumerable.toEncodable E)
        (Nat.pair s (Nat.pair b (Nat.pair fuel (encode eL)))), ?_⟩,
      fun ⟨y, h1, h2, h3, h4⟩ ↦ ⟨_, _, _, _, _, h1, h2, h3, h4⟩⟩
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨hred, hred_comp, hred_iff⟩ :=
    PaperLib.ArithmeticalHierarchy.isSigma_one_iff_manyOneReducible_jump.mp hHaltSigma1
  let SubCond : ℕ → Prop := fun e ↦ ∀ S ⊆ E((F e).toGraph), S.Finite →
    ((F e).toGraph.edgeInduce S).IsEven → ¬ (2 ≤ (F e).comp S)
  have hSub_iff : ∀ e, SubCond e ↔
      hred (e, @encode MultiFinset Denumerable.toEncodable (W e)) ∉ (∅ : Set ℕ).jump := by
    intro e
    have hr := hred_iff (e, @encode MultiFinset Denumerable.toEncodable (W e))
    dsimp only at hr
    rw [← hr]
    simp only [HaltSearch, Denumerable.ofNat_encode]
    refine ⟨fun h ⟨E, s, b, fuel, eL, hfilt, heven, hmagic, hb2⟩ ↦ ?_,
      fun hnot S hSsub hSfin hSeven hcomp2 ↦ hnot ?_⟩
    · have hb_eq := tryMagicCompMulti_sound (hreal e) (hconn e) (hW_sepmax e)
        (hends e).symm E s b hmagic
      have hSeven' := (edgeListIsEvenBoolM_eq_true Set.inter_subset_right
        (tryFilterEdgesM_eq_some (hreal e) hfilt)).mp heven
      have hcomp_inter : (F e).comp ((E : Set MultiEdge) ∩ E((F e).toGraph)) =
          (F e).comp (E : Set MultiEdge) := by
        rw [NatMultiGraph.comp_def, Graph.compCountNat_def, Graph.infCompCount_inter_edgeSet,
          ← Graph.compCountNat_def, ← NatMultiGraph.comp_def]
      exact h ((E : Set MultiEdge) ∩ E((F e).toGraph)) Set.inter_subset_right
        (E.finite_toSet.subset Set.inter_subset_left) hSeven'
        (by rw [hcomp_inter, ← hb_eq]; exact hb2)
    · let E := hSfin.toFinset
      have hE_coe : (E : Set MultiEdge) = S := Set.Finite.coe_toFinset hSfin
      obtain ⟨s, b, hmagic⟩ :=
        tryMagicCompMulti_exists (hreal e) (hconn e) (hW_sepmax e) (hends e).symm E
      have hb_eq := tryMagicCompMulti_sound (hreal e) (hconn e) (hW_sepmax e)
        (hends e).symm E s b hmagic
      obtain ⟨_, fuel, hcr, _, hEB⟩ := exists_codeReadyM_covering (hreal e) ∅ Set.finite_empty E
      obtain ⟨eL, hfilt⟩ := tryFilterEdgesM_ready hcr hEB
      have heL_iff : ∀ x, x ∈ eL ↔ x ∈ S := fun x ↦ by
        rw [tryFilterEdgesM_eq_some (hreal e) hfilt, hE_coe, Set.inter_eq_left.mpr hSsub]
      refine ⟨E, s, b, fuel, eL, hfilt,
        (edgeListIsEvenBoolM_eq_true hSsub heL_iff).mpr hSeven, hmagic, ?_⟩
      rwa [hb_eq, hE_coe]
  have hSubΔ₂ : TauCeti.ArithmeticalHierarchy.IsDelta ∅ 2 SubCond := by
    have hind : ComputableIn {(∅ : Set ℕ).jump.oracle}
        ((∅ : Set ℕ).jump.indicator (1 : ℕ → ℕ)) :=
      (∅ : Set ℕ).jump.computableIn_indicator
    have hencW : ComputableIn {(∅ : Set ℕ).jump.oracle}
        (fun e : ℕ ↦ @encode MultiFinset Denumerable.toEncodable (W e)) :=
      (@Primrec.encode MultiFinset (Primcodable.ofDenumerable MultiFinset)).computableIn.comp
        hW_comp
    have hq : ComputableIn {(∅ : Set ℕ).jump.oracle}
        (fun e : ℕ ↦ (∅ : Set ℕ).jump.indicator (1 : ℕ → ℕ)
          (hred (e, @encode MultiFinset Denumerable.toEncodable (W e)))) :=
      hind.comp (hred_comp.computableIn.comp (ComputableIn.id.pair hencW))
    refine PaperLib.ArithmeticalHierarchy.isDelta_two_iff_isSigma_zero_jump.mpr
      (TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.mpr
        ⟨fun e ↦ !((∅ : Set ℕ).jump.indicator (1 : ℕ → ℕ)
            (hred (e, @encode MultiFinset Denumerable.toEncodable (W e))) == 1),
         Primrec.not.computableIn.comp
           ((Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp hq),
         fun e ↦ ?_⟩)
    rw [hSub_iff e]
    by_cases hm : hred (e, @encode MultiFinset Denumerable.toEncodable (W e)) ∈
        (∅ : Set ℕ).jump <;> simp [hm]
  refine (hEvenΔ₂.and hSubΔ₂).of_eq fun e ↦ ?_
  have hloc : ∀ v ∈ V((F e).toGraph), ((F e).toGraph.incidenceSet v).Finite :=
    fun v hv ↦ ((isUniformlyHighlyComputableMulti_def F).mp hF).2.2.2 e v hv
  rw [Graph.hasTwoWayEulerianTrail_iff_of_locallyFinite (hconn e) hloc,
    ← NatMultiGraph.ends_def, hends e]
  have hEinf : E((F e).toGraph).Infinite := fun hfin ↦ by
    have h0 : (F e).ends = 0 := (F e).ends_def ▸ Graph.edgeEndCount_eq_zero_of_finite_edgeSet hfin
    rw [hends e] at h0; exact absurd h0 (by decide)
  refine ⟨fun ⟨heven, hsub⟩ ↦ ⟨hcount e, heven, .inr rfl, fun S hSsub hSfin hSeven ↦ ?_⟩,
    fun ⟨_, heven, _, hcomp1⟩ ↦ ⟨heven, fun S hSsub hSfin hSeven hle2 ↦ ?_⟩⟩
  · have h1 : 1 ≤ (F e).comp S :=
      (NatMultiGraph.comp_def (F e) S) ▸ (hconn e).one_le_compCountNat hEinf hSfin
    have hnot2 := hsub S hSsub hSfin hSeven
    rw [← (hconn e).cast_compCountNat_eq hSfin, ← NatMultiGraph.comp_def]
    exact_mod_cast (by omega : (F e).comp S = 1)
  · have h1 := hcomp1 S hSsub hSfin hSeven
    rw [← (hconn e).cast_compCountNat_eq hSfin, ← NatMultiGraph.comp_def] at h1
    have h1' : (F e).comp S = 1 := Nat.cast_injective h1
    omega

end TwoWayEulerianUpperBound

end Papers.arxiv_2409_03113
