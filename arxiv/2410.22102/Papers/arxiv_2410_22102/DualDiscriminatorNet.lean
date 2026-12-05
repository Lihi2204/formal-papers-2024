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

public import Papers.arxiv_2410_22102.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual Discriminator: Executable Path-Consistency Stabilization

This module implements polynomial-time `(2, 3)`-consistency (path-consistency) stabilization
(`stabilizePC`) on arbitrary finite-domain constraint networks `RawNet`, proves its exactness for
constraint languages closed under the dual discriminator polymorphism (`stabilizePC_exact`), and
certifies deterministic multi-tape Turing machine polynomial-time computability
(`polytime_stabilizePC`).

## Main definitions

* `Papers.arxiv_2410_22102.RawNet`, `Papers.arxiv_2410_22102.encRawNet`: bit-matrix encoding of
  binary constraint networks over a `|D|`-element domain.
* `Papers.arxiv_2410_22102.stabilizePC`: fixed-point `(2, 3)`-consistency solver.

## Main results

* `Papers.arxiv_2410_22102.stabilizePC_exact`: for dual-discriminator-closed languages, path
  consistency computes all exact pairwise solution projections.
* `Papers.arxiv_2410_22102.polytime_stabilizePC`: `stabilizePC` runs in polynomial time on a
  multi-tape Turing machine.
-/

public section

namespace Papers.arxiv_2410_22102

open MvPolynomial Turing.MultiTapeTM PaperLib PaperLib.Polymorphism PaperLib.MonomialOrder

/-! ### Canonical domain enumeration and executable Boolean binary-constraint networks -/

section PathConsistency

/-- Canonical list enumerating a finite domain `D : Finset ℚ` (`length = D.card`, `Nodup`). -/
noncomputable def domList (D : Finset ℚ) : List ℚ :=
  canonSortByEnc encRat D.toList

/-- Basic properties of `domList D`: nodup, exact membership `a ∈ D`, and `length = D.card`. -/
theorem domList_spec (D : Finset ℚ) :
    (domList D).Nodup ∧ (∀ a, a ∈ domList D ↔ a ∈ D) ∧ (domList D).length = D.card := by
  obtain ⟨hpw, hmem⟩ := canonSortByEnc_spec encRat D.toList
  have hnd : (domList D).Nodup :=
    hpw.imp fun h heq ↦ by rw [heq, bitsLt_irrefl] at h; cases h
  have hm : ∀ a, a ∈ domList D ↔ a ∈ D := fun a ↦ (hmem a).trans Finset.mem_toList
  have htf : (domList D).toFinset = D := by ext a; simp [hm]
  have hlen : (domList D).length = D.card :=
    (List.toFinset_card_of_nodup hnd).symm.trans (congrArg Finset.card htf)
  exact ⟨hnd, hm, hlen⟩

/-- Map a domain element `x : D` to its canonical index `< D.card` in `domList D`. -/
noncomputable def domToIdx {D : Finset ℚ} (x : D) : Fin D.card :=
  let idx := (domList D).idxOf (x : ℚ)
  have hmem : (x : ℚ) ∈ domList D := ((domList_spec D).2.1 x.1).2 x.2
  ⟨idx, (domList_spec D).2.2 ▸ List.idxOf_lt_length_of_mem hmem⟩

/-- Map a canonical index `a : Fin D.card` back to the domain element `(domList D)[a] : D`. -/
noncomputable def idxToDom {D : Finset ℚ} (a : Fin D.card) : D :=
  have hlt : a.1 < (domList D).length := (domList_spec D).2.2.symm ▸ a.2
  ⟨(domList D)[a.1], ((domList_spec D).2.1 _).1 (List.getElem_mem hlt)⟩

/-- Canonical equivalence `D ≃ Fin D.card` induced by `domList D`. -/
@[expose]
noncomputable def domEquivFin (D : Finset ℚ) : D ≃ Fin D.card where
  toFun := domToIdx
  invFun := idxToDom
  left_inv x := by
    apply Subtype.ext
    simp [domToIdx, idxToDom, List.getElem_idxOf]
  right_inv a := by
    apply Fin.ext
    dsimp only [domToIdx, idxToDom]
    exact List.Nodup.idxOf_getElem (domList_spec D).1 a.1 _

/-- Left inverse `idxToDom (domToIdx x) = x`. -/
@[simp]
theorem idxToDom_domToIdx {D : Finset ℚ} (x : D) : idxToDom (domToIdx x) = x :=
  (domEquivFin D).left_inv x

/-- Right inverse `domToIdx (idxToDom a) = a`. -/
@[simp]
theorem domToIdx_idxToDom {D : Finset ℚ} (a : Fin D.card) : domToIdx (idxToDom (D := D) a) = a :=
  (domEquivFin D).right_inv a

/-- Value lookup `(domList D).getD a 0 = (idxToDom ⟨a, ha⟩ : ℚ)` for `a < D.card`. -/
theorem domList_getD_eq {D : Finset ℚ} {a : ℕ} (ha : a < D.card) :
    (domList D).getD a 0 = (idxToDom (D := D) ⟨a, ha⟩ : ℚ) := by
  have ha' : a < (domList D).length := (domList_spec D).2.2.symm ▸ ha
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha', idxToDom]

/-- Raw binary constraint network on `n` variables over an `m`-element domain: a flat list of
`n * n` Boolean lists of length `m * m`, storing `V_{p,q}[a, b]` at index `(p * n + q, a * m +
  b)`. -/
abbrev RawNet : Type := List (List Bool)

/-- Canonical binary encoding of `RawNet`. -/
abbrev encRawNet : RawNet ↪ List Bool := encList encBits

/-- Read the `(a, b)` entry of the `(p, q)` binary relation matrix from `net : RawNet`. -/
@[expose]
def netEntry (n m : ℕ) (net : RawNet) (p q a b : ℕ) : Bool :=
  (net.getD (p * n + q) []).getD (a * m + b) false

/-- Read the `a`-th entry of the unary domain `S_p` (`V_{p,p}[a, a]`) from `net : RawNet`. -/
@[expose]
def netDomEntry (n m : ℕ) (net : RawNet) (p a : ℕ) : Bool :=
  netEntry n m net p p a a

/-- Diagonal characterization of `netDomEntry`. -/
theorem netDomEntry_eq_netEntry (n m : ℕ) (net : RawNet) (p a : ℕ) :
    netDomEntry n m net p a = netEntry n m net p p a a := rfl

/-- List of active domain indices `{a < m | a ∈ S_p}` in strictly ascending order. -/
@[expose]
def netDomIndices (n m : ℕ) (net : RawNet) (p : ℕ) : List ℕ :=
  (List.range m).filter fun a ↦ netDomEntry n m net p a

/-- Filter characterization of `netDomIndices`. -/
theorem netDomIndices_eq_filter (n m : ℕ) (net : RawNet) (p : ℕ) :
    netDomIndices n m net p = (List.range m).filter fun a ↦ netDomEntry n m net p a := rfl

/-- List of active domain pairs `{(a, b) ∈ {0..m-1}² | (a, b) ∈ V_{p,q}}`. -/
@[expose]
def netPairIndices (n m : ℕ) (net : RawNet) (p q : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun a ↦
    ((List.range m).filter fun b ↦ netEntry n m net p q a b).map fun b ↦ (a, b)

/-- Build a well-formed `RawNet` of shape `(n * n) × (m * m)` from an entry predicate. -/
@[expose]
def mkRawNet (n m : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) : RawNet :=
  (List.range n).flatMap fun p ↦
    (List.range n).map fun q ↦
      (List.range m).flatMap fun a ↦
        (List.range m).map fun b ↦ f p q a b

/-- Precompiled binary projection table of a constraint language `Γ`: for each relation `R` in
`langList Γ`, a Boolean recording whether `R.tuples` is empty together with the list of
`((i, j), projMat)` for all `i, j < R.arity`, where `projMat` is an `m * m` Boolean list recording
whether `(a, b) ∈ π_{i,j}(R)`. -/
abbrev LangProjTable : Type := List (Bool × List ((ℕ × ℕ) × List Bool))

/-- Precompile the exact binary projections of every relation in `Γ : Language D`. -/
@[expose]
noncomputable def langProjTable {D : Finset ℚ} (Γ : Language D) : LangProjTable :=
  let m := D.card
  (langList Γ).map fun R ↦
    (decide (R.tuples = ∅),
      (List.range R.arity).flatMap fun i ↦
        (List.range R.arity).map fun j ↦
          ((i, j),
            (List.range m).flatMap fun a ↦
              (List.range m).map fun b ↦
                if hi : i < R.arity then
                  if hj : j < R.arity then
                    if ha : a < m then
                      if hb : b < m then
                        decide (∃ t ∈ R.tuples,
                          t ⟨i, hi⟩ = idxToDom ⟨a, ha⟩ ∧ t ⟨j, hj⟩ = idxToDom ⟨b, hb⟩)
                      else false
                    else false
                  else false
                else false))

/-- True iff some constraint in `ri` references an empty relation (`R.tuples = ∅`). -/
@[expose]
def rawHasEmptyRel (tbl : LangProjTable) (ri : RawInstance) : Bool :=
  ri.2.any fun c ↦ (tbl.getD c.1 (false, [])).1

/-- Initial binary network with `V_{p,p} = Δ_D` and `V_{p,q} = D × D` for `p ≠ q`. -/
@[expose]
def topRawNet (n m : ℕ) : RawNet :=
  mkRawNet n m fun p q a b ↦ if p = q then decide (a = b) else true

/-- Intersect a binary network with all pairwise projections of a single raw constraint. -/
@[expose]
def applyConstraintNet (n : ℕ) (tbl : LangProjTable) (net : RawNet) (c : RawConstraint) :
    RawNet :=
  let relProjs := (tbl.getD c.1 (false, [])).2
  let scope := c.2
  relProjs.foldl
    (fun cur entry ↦
      let p := scope.getD entry.1.1 n
      let q := scope.getD entry.1.2 n
      let mat := entry.2
      if p < n ∧ q < n then
        let idx := p * n + q
        let old := cur.getD idx []
        cur.set idx (List.zipWith and old mat)
      else cur)
    net

/-- Build the initial binary projection network of a raw `CSP(Γ)` instance. -/
@[expose]
def initRawNet (m : ℕ) (tbl : LangProjTable) (ri : RawInstance) : RawNet :=
  if rawHasEmptyRel tbl ri then
    mkRawNet ri.1 m fun _ _ _ _ ↦ false
  else
    ri.2.foldl (applyConstraintNet ri.1 tbl) (topRawNet ri.1 m)

/-- One path-consistency sweep: intersect every `V_{p,q}` with `V_{q,p}ᵀ`, `S_p × S_q`, and every
triangle composition `V_{p,r} ∘ V_{r,q}` (`r < n`). -/
@[expose]
def pcSweep (n m : ℕ) (net : RawNet) : RawNet :=
  mkRawNet n m fun p q a b ↦
    netEntry n m net p q a b &&
    netEntry n m net q p b a &&
    netDomEntry n m net p a &&
    netDomEntry n m net q b &&
    (List.range n).all fun r ↦
      (List.range m).any fun c ↦ netEntry n m net p r a c && netEntry n m net r q c b

/-- Stabilize path consistency in `m² n²` monotone sweeps (guaranteed to reach a fixed point). -/
@[expose]
def stabilizePC (m : ℕ) (tbl : LangProjTable) (ri : RawInstance) : RawNet :=
  let n := ri.1
  let init := initRawNet m tbl ri
  (List.range (m * m * n * n)).foldl (fun net _ ↦ pcSweep n m net) init

/-- True iff some variable `p < n` has empty unary domain `S_p = ∅` in `net`. -/
@[expose]
def netHasEmptyDom (n m : ℕ) (net : RawNet) : Bool :=
  (List.range n).any fun p ↦ (netDomIndices n m net p).isEmpty

/-! ### Shape and semantic soundness of `mkRawNet`, `initRawNet`, `pcSweep`, and `stabilizePC` -/

/-- Shape predicate for `RawNet`: length `n * n`, each matrix of length `m * m`. -/
@[expose]
def RawNet.WF (n m : ℕ) (net : RawNet) : Prop :=
  net.length = n * n ∧ ∀ row ∈ net, row.length = m * m

private theorem flatMap_range_index {α : Type} (n : ℕ) (g : ℕ → ℕ → α) :
    let L := (List.range n).flatMap fun p ↦ (List.range n).map fun q ↦ g p q
    L.length = n * n ∧
      ∀ p q, p < n → q < n → ∀ d, L.getD (p * n + q) d = g p q := by
  have haux : ∀ k, k ≤ n →
      let Lk := (List.range k).flatMap fun p ↦ (List.range n).map fun q ↦ g p q
      Lk.length = k * n ∧
        ∀ p q, p < k → q < n → ∀ d, Lk.getD (p * n + q) d = g p q := by
    intro k; induction k with
    | zero => exact fun _ ↦ ⟨by simp, fun _ _ hp ↦ absurd hp (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨hlen, hget⟩ := ih (Nat.le_of_succ_le hk)
      set Lk := (List.range k).flatMap fun p ↦ (List.range n).map fun q ↦ g p q
      have hsplit : ((List.range (k + 1)).flatMap fun p ↦ (List.range n).map fun q ↦ g p q) =
          Lk ++ (List.range n).map (g k) := by
        simp [Lk, List.range_succ]
      refine ⟨by rw [hsplit, List.length_append, hlen, List.length_map, List.length_range]; ring,
        fun p q hp hq d ↦ ?_⟩
      rw [hsplit]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hp) with hpk | hpeq
      · have hidx : p * n + q < Lk.length := by
          rw [hlen]
          have : (p + 1) * n ≤ k * n := Nat.mul_le_mul_right n hpk
          nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
          ← List.getD_eq_getElem?_getD]
        exact hget p q hpk hq d
      · rw [hpeq]
        have hge : Lk.length ≤ k * n + q := by rw [hlen]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
        have hsub : k * n + q - Lk.length = q := by rw [hlen]; omega
        rw [hsub, List.getElem?_map, List.getElem?_range hq]
        rfl
  exact haux n le_rfl

/-- Shape and exact entry lookup for `mkRawNet n m f`. -/
theorem mkRawNet_spec (n m : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) :
    RawNet.WF n m (mkRawNet n m f) ∧
      ∀ p q a b, p < n → q < n → a < m → b < m →
        netEntry n m (mkRawNet n m f) p q a b = f p q a b := by
  obtain ⟨hl1, hg1⟩ := flatMap_range_index n fun p q ↦
    (List.range m).flatMap fun a ↦ (List.range m).map fun b ↦ f p q a b
  refine ⟨⟨hl1, fun row hrow ↦ ?_⟩, fun p q a b hp hq ha hb ↦ ?_⟩
  · simp only [mkRawNet, List.mem_flatMap, List.mem_map] at hrow
    obtain ⟨p, _, q, _, rfl⟩ := hrow
    exact (flatMap_range_index m (f p q)).1
  · dsimp only [netEntry, mkRawNet]
    rw [hg1 p q hp hq []]
    exact (flatMap_range_index m (f p q)).2 a b ha hb false

/-- Interpret the `(p, q)` binary matrix of `net : RawNet` as a `Set (D × D)`. -/
@[expose]
noncomputable def netRel {D : Finset ℚ} (n : ℕ) (net : RawNet) (p q : Fin n) : Set (D × D) :=
  {pr | netEntry n D.card net p.1 q.1 (domToIdx pr.1).1 (domToIdx pr.2).1 = true}

/-- Membership in `netRel n net p q`. -/
theorem mem_netRel_iff {D : Finset ℚ} {n : ℕ} {net : RawNet} {p q : Fin n} {pr : D × D} :
    pr ∈ netRel (D := D) n net p q ↔
      netEntry n D.card net p.1 q.1 (domToIdx pr.1).1 (domToIdx pr.2).1 = true := Iff.rfl

/-- Interpret the `p`-th unary domain of `net : RawNet` as a `Set D`. -/
@[expose]
noncomputable def netDom {D : Finset ℚ} (n : ℕ) (net : RawNet) (p : Fin n) : Set D :=
  {x | netDomEntry n D.card net p.1 (domToIdx x).1 = true}

/-- Membership in `netDom n net p`. -/
theorem mem_netDom_iff_entry {D : Finset ℚ} {n : ℕ} {net : RawNet} {p : Fin n} {x : D} :
    x ∈ netDom (D := D) n net p ↔ netDomEntry n D.card net p.1 (domToIdx x).1 = true := Iff.rfl

private theorem netEntry_applyConstraintNet {n m : ℕ} {tbl : LangProjTable}
    (htbl : ∀ rp ∈ tbl, ∀ e ∈ rp.2, e.2.length = m * m)
    {net : RawNet} (hnet : RawNet.WF n m net) (c : RawConstraint) :
    RawNet.WF n m (applyConstraintNet n tbl net c) ∧
      ∀ p q a b, p < n → q < n → a < m → b < m →
        netEntry n m (applyConstraintNet n tbl net c) p q a b =
          (netEntry n m net p q a b &&
            (tbl.getD c.1 (false, [])).2.all fun e ↦
              if c.2.getD e.1.1 n = p ∧ c.2.getD e.1.2 n = q then
                e.2.getD (a * m + b) false
              else true) := by
  have hrp : ∀ e ∈ (tbl.getD c.1 (false, [])).2, e.2.length = m * m := by
    by_cases h : c.1 < tbl.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact htbl _ (List.getElem_mem h)
    · have hn : tbl[c.1]? = none := List.getElem?_eq_none (not_lt.1 h)
      simp [List.getD_eq_getElem?_getD, hn]
  dsimp only [applyConstraintNet]
  generalize (tbl.getD c.1 (false, [])).2 = entries at hrp ⊢
  induction entries using List.reverseRecOn with
  | nil => exact ⟨hnet, fun _ _ _ _ _ _ _ _ ↦ by simp⟩
  | append_singleton es e ih =>
    obtain ⟨hwf, hent⟩ := ih fun x hx ↦ hrp x (List.mem_append_left _ hx)
    have hel : e.2.length = m * m := hrp e (by simp)
    set cur := es.foldl (fun cur entry ↦
      let p := c.2.getD entry.1.1 n
      let q := c.2.getD entry.1.2 n
      if p < n ∧ q < n then
        let idx := p * n + q
        cur.set idx (List.zipWith and (cur.getD idx []) entry.2)
      else cur) net
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set p₀ := c.2.getD e.1.1 n
    set q₀ := c.2.getD e.1.2 n
    by_cases hlt : p₀ < n ∧ q₀ < n
    · rw [ite_eq_left hlt]
      have hidx : p₀ * n + q₀ < n * n := by
        have : (p₀ + 1) * n ≤ n * n := Nat.mul_le_mul_right n hlt.1
        nlinarith
      have hidx' : p₀ * n + q₀ < cur.length := hwf.1 ▸ hidx
      have hold_len : (cur.getD (p₀ * n + q₀) []).length = m * m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
        exact hwf.2 _ (List.getElem_mem hidx')
      have hzw_len : (List.zipWith and (cur.getD (p₀ * n + q₀) []) e.2).length = m * m := by
        rw [List.length_zipWith, hold_len, hel, Nat.min_self]
      refine ⟨⟨by rw [List.length_set, hwf.1], fun row hrow ↦ ?_⟩,
        fun p q a b hp hq ha hb ↦ ?_⟩
      · rcases List.mem_or_eq_of_mem_set hrow with h1 | rfl
        · exact hwf.2 row h1
        · exact hzw_len
      · simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        rw [← Bool.and_assoc, ← hent p q a b hp hq ha hb]
        have hab : a * m + b < m * m := by
          have : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m ha
          nlinarith
        change netEntry n m
            (cur.set (p₀ * n + q₀) (List.zipWith and (cur.getD (p₀ * n + q₀) []) e.2))
            p q a b = _
        by_cases hpq : p₀ = p ∧ q₀ = q
        · rw [ite_eq_left hpq, ← hpq.1, ← hpq.2]
          have hrow_len : cur[p₀ * n + q₀].length = m * m := hwf.2 _ (List.getElem_mem hidx')
          have hcur_get : cur.getD (p₀ * n + q₀) [] = cur[p₀ * n + q₀] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
          simp only [netEntry, hcur_get]
          rw [List.getD_eq_getElem?_getD (l := cur.set _ _), List.getElem?_set_self hidx',
            Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
            List.getElem?_eq_getElem (hrow_len ▸ hab), List.getElem?_eq_getElem (hel ▸ hab),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hrow_len ▸ hab),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hel ▸ hab)]
          rfl
        · rw [ite_eq_right hpq, Bool.and_true]
          have hne_idx : p₀ * n + q₀ ≠ p * n + q := fun heq ↦ hpq (by
            have hn0 : 0 < n := by omega
            have h1 : p₀ = p := by
              have hd : (p₀ * n + q₀) / n = (p * n + q) / n := congrArg (· / n) heq
              rw [Nat.add_comm (p₀ * n), Nat.add_mul_div_right _ _ hn0,
                Nat.add_comm (p * n), Nat.add_mul_div_right _ _ hn0,
                Nat.div_eq_of_lt hlt.2, Nat.div_eq_of_lt hq, zero_add, zero_add] at hd
              exact hd
            subst h1
            exact ⟨rfl, by omega⟩)
          simp only [netEntry, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne_idx]
    · rw [ite_eq_right hlt]
      refine ⟨hwf, fun p q a b hp hq ha hb ↦ ?_⟩
      have hne : ¬ (p₀ = p ∧ q₀ = q) := fun ⟨h1, h2⟩ ↦ hlt ⟨h1 ▸ hp, h2 ▸ hq⟩
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      rw [ite_eq_right hne, Bool.and_true, hent p q a b hp hq ha hb]

/-- Every matrix entry stored in `langProjTable Γ` has exact length `D.card * D.card`. -/
theorem langProjTable_wf {D : Finset ℚ} (Γ : Language D) :
    ∀ rp ∈ langProjTable Γ, ∀ e ∈ rp.2, e.2.length = D.card * D.card := by
  intro rp hrp e he
  simp only [langProjTable, List.mem_map] at hrp
  obtain ⟨R, _, rfl⟩ := hrp
  simp only [List.mem_flatMap, List.mem_map] at he
  obtain ⟨i, _, j, _, rfl⟩ := he
  exact (flatMap_range_index D.card _).1

/-- `rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = true` iff some constraint in `C` has
an empty tuple set `c.rel.tuples = ∅`. -/
theorem rawHasEmptyRel_iff {D : Finset ℚ} {Γ : Language D} (C : Instance Γ) :
    rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = true ↔
      ∃ c ∈ C.constraints, c.rel.tuples = ∅ := by
  have hrel_idx : ∀ R ∈ Γ, ∃ hlt : relIndex Γ R < (langList Γ).length,
      (langList Γ)[relIndex Γ R]'hlt = R := fun R hR ↦ by
    have hlt : relIndex Γ R < (langList Γ).length :=
      List.idxOf_lt_length_of_mem (Finset.mem_toList.2 hR)
    exact ⟨hlt, List.getElem_idxOf hlt⟩
  simp only [rawHasEmptyRel, List.any_eq_true, mem_instanceToRaw_constraints Γ C]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, htrue⟩
    obtain ⟨hlt, hget⟩ := hrel_idx c.rel c.rel_mem
    simp only [constraintToRaw_eq_pair, langProjTable, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
      decide_eq_true_eq] at htrue
    exact ⟨c, hc, hget ▸ htrue⟩
  · rintro ⟨c, hc, hemp⟩
    obtain ⟨hlt, hget⟩ := hrel_idx c.rel c.rel_mem
    refine ⟨constraintToRaw Γ c, ⟨c, hc, rfl⟩, ?_⟩
    simp only [constraintToRaw_eq_pair, langProjTable, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
      hget, hemp, decide_true]

/-- If `rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = true`, then `C.solutions = ∅`. -/
theorem solutions_eq_empty_of_rawHasEmptyRel {D : Finset ℚ} {Γ : Language D} {C : Instance Γ}
    (h : rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = true) :
    C.solutions = ∅ := by
  obtain ⟨c, hc, hemp⟩ := (rawHasEmptyRel_iff C).1 h
  rw [Finset.eq_empty_iff_forall_notMem]
  intro φ hφ
  have hsat := (Instance.mem_solutions_iff.1 hφ) c hc
  change φ ∘ c.scope ∈ c.rel.tuples at hsat
  simp [hemp] at hsat

/-- Soundness and Baker–Pixley equivalence of `initRawNet` on `instanceToRaw Γ C`. -/
private theorem initRawNet_spec {D : Finset ℚ} {Γ : Language D}
    (hΓ : Γ.IsDualDiscriminatorClosed) (C : Instance Γ)
    (hno_emp : rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = false) :
    let n := C.numVars
    let m := D.card
    let net := initRawNet m (langProjTable Γ) (instanceToRaw Γ C)
    RawNet.WF n m net ∧
    (∀ p q : Fin n, IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D)
      (netRel (D := D) n net p q)) ∧
    (∀ p : Fin n, ∀ x y : D, (x, y) ∈ netRel (D := D) n net p p → x = y) ∧
    (∀ p q : Fin n, netRel (D := D) n net q p = Prod.swap ⁻¹' netRel (D := D) n net p q) ∧
    (∀ φ : Fin n → D, φ ∈ C.solutions ↔
      ∀ p q : Fin n, (φ p, φ q) ∈ netRel (D := D) n net p q) := by
  set n := C.numVars
  set m := D.card
  set tbl := langProjTable Γ
  have htbl_wf := langProjTable_wf Γ
  have hmaj : IsMajorityOp (dualDiscriminator : (Fin 3 → D) → D) :=
    isDualDiscriminatorOp_dualDiscriminator.isMajorityOp
  have hall_ne : ∀ c ∈ C.constraints, c.rel.tuples.Nonempty := fun c hc ↦ by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := (rawHasEmptyRel_iff C).2 ⟨c, hc, hemp⟩
    rw [hno_emp] at this; cases this
  -- Lookup lemma for `tbl` on a valid constraint `c ∈ C.constraints`:
  have hproj_entry : ∀ (R : Relation D) (hR : R ∈ Γ) (scope : Fin R.arity → Fin n)
      (p q : Fin n) (x y : D),
      ((tbl.getD (relIndex Γ R) (false, [])).2.all fun e ↦
        if (List.ofFn fun i ↦ (scope i).1).getD e.1.1 n = p.1 ∧
            (List.ofFn fun i ↦ (scope i).1).getD e.1.2 n = q.1 then
          e.2.getD ((domToIdx x).1 * m + (domToIdx y).1) false
        else true) = true ↔
      ∀ i j : Fin R.arity, scope i = p → scope j = q →
        ∃ t ∈ R.tuples, t i = x ∧ t j = y := by
    intro R hR scope p q x y
    have hlt_idx : relIndex Γ R < (langList Γ).length :=
      List.idxOf_lt_length_of_mem (Finset.mem_toList.2 hR)
    have hget_idx : (langList Γ)[relIndex Γ R]'hlt_idx = R := List.getElem_idxOf hlt_idx
    have hget_tbl : (tbl.getD (relIndex Γ R) (false, [])).2 =
        (List.range R.arity).flatMap fun i ↦ (List.range R.arity).map fun j ↦
          ((i, j), (List.range m).flatMap fun a ↦ (List.range m).map fun b ↦
            if hi : i < R.arity then if hj : j < R.arity then
              if ha : a < m then if hb : b < m then
                decide (∃ t ∈ R.tuples,
                  t ⟨i, hi⟩ = idxToDom ⟨a, ha⟩ ∧ t ⟨j, hj⟩ = idxToDom ⟨b, hb⟩)
              else false else false else false else false) := by
      simp only [tbl, m, langProjTable, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt_idx, Option.map_some, Option.getD_some, hget_idx]
    rw [hget_tbl, List.all_eq_true]
    let matFn : ℕ → ℕ → List Bool := fun i j ↦
      (List.range m).flatMap fun a ↦ (List.range m).map fun b ↦
        if hi : i < R.arity then if hj : j < R.arity then
          if ha : a < m then if hb : b < m then
            decide (∃ t ∈ R.tuples,
              t ⟨i, hi⟩ = idxToDom ⟨a, ha⟩ ∧ t ⟨j, hj⟩ = idxToDom ⟨b, hb⟩)
          else false else false else false else false
    have hmat : ∀ (i j : ℕ) (hi : i < R.arity) (hj : j < R.arity),
        ((matFn i j).getD ((domToIdx x).1 * m + (domToIdx y).1) false = true) ↔
        ∃ t ∈ R.tuples, t ⟨i, hi⟩ = x ∧ t ⟨j, hj⟩ = y := fun i j hi hj ↦ by
      have ⟨hxm, hym⟩ : (domToIdx x).1 < m ∧ (domToIdx y).1 < m := ⟨(domToIdx x).2, (domToIdx y).2⟩
      dsimp only [matFn]
      rw [(flatMap_range_index m _).2 (domToIdx x).1 (domToIdx y).1 hxm hym false,
        dite_eq_left hi, dite_eq_left hj, dite_eq_left hxm, dite_eq_left hym, decide_eq_true_eq]
      change (∃ t ∈ R.tuples, t ⟨i, hi⟩ = idxToDom (domToIdx x) ∧
        t ⟨j, hj⟩ = idxToDom (domToIdx y)) ↔ _
      rw [idxToDom_domToIdx, idxToDom_domToIdx]
    constructor
    · intro hall i j hi hj
      have hmem : ((i.1, j.1), matFn i.1 j.1) ∈
          (List.range R.arity).flatMap fun a ↦ (List.range R.arity).map fun b ↦
            ((a, b), matFn a b) :=
        List.mem_flatMap.2 ⟨i.1, List.mem_range.2 i.2,
          List.mem_map.2 ⟨j.1, List.mem_range.2 j.2, rfl⟩⟩
      have hsp := hall _ hmem
      have hsc_i : (List.ofFn fun r ↦ (scope r).1).getD i.1 n = p.1 := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hsc_j : (List.ofFn fun r ↦ (scope r).1).getD j.1 n = q.1 := by
        simp [List.getD_eq_getElem?_getD, hj]
      simp only [hsc_i, hsc_j, and_self, ↓reduceIte] at hsp
      exact (hmat i.1 j.1 i.2 j.2).1 hsp
    · intro h e he
      simp only [List.mem_flatMap, List.mem_range, List.mem_map] at he
      obtain ⟨i, hi, j, hj, rfl⟩ := he
      change (if (List.ofFn fun r ↦ (scope r).1).getD i n = p.1 ∧
          (List.ofFn fun r ↦ (scope r).1).getD j n = q.1 then
          (matFn i j).getD ((domToIdx x).1 * m + (domToIdx y).1) false else true) = true
      by_cases hsc : (List.ofFn fun r ↦ (scope r).1).getD i n = p.1 ∧
          (List.ofFn fun r ↦ (scope r).1).getD j n = q.1
      · rw [ite_eq_left hsc]
        have hsi : scope ⟨i, hi⟩ = p := Fin.ext (by
          simpa [List.getD_eq_getElem?_getD, hi] using hsc.1)
        have hsj : scope ⟨j, hj⟩ = q := Fin.ext (by
          simpa [List.getD_eq_getElem?_getD, hj] using hsc.2)
        exact (hmat i j hi hj).2 (h ⟨i, hi⟩ ⟨j, hj⟩ hsi hsj)
      · rw [ite_eq_right hsc]
  -- Induction over the constraint list `cs`:
  have htop := mkRawNet_spec n m fun p q a b ↦ if p = q then decide (a = b) else true
  have hfold : ∀ (cs : List (Constraint Γ n)),
      let rawCs := cs.map (constraintToRaw Γ)
      let net := rawCs.foldl (applyConstraintNet n tbl) (topRawNet n m)
      RawNet.WF n m net ∧
      (∀ p q : Fin n, ∀ x y : D, (x, y) ∈ netRel (D := D) n net p q ↔
        (p = q → x = y) ∧
        ∀ c ∈ cs, ∀ i j : Fin c.rel.arity, c.scope i = p → c.scope j = q →
          ∃ t ∈ c.rel.tuples, t i = x ∧ t j = y) := by
    intro cs; induction cs using List.reverseRecOn with
    | nil =>
      refine ⟨htop.1, fun p q x y ↦ ?_⟩
      change netEntry n m (topRawNet n m) p.1 q.1 (domToIdx x).1 (domToIdx y).1 = true ↔ _
      rw [topRawNet, htop.2 p.1 q.1 (domToIdx x).1 (domToIdx y).1 p.2 q.2
        (domToIdx x).2 (domToIdx y).2]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, decide_eq_true_eq, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_true, forall_const]
        exact ⟨fun h ↦ (domEquivFin D).injective (Fin.ext h), fun h ↦ by rw [h]⟩
      · have hne : p.1 ≠ q.1 := fun h ↦ hpq (Fin.ext h)
        simp [hpq, hne]
    | append_singleton cs c ih =>
      obtain ⟨hwf, hmem⟩ := ih
      obtain ⟨hwf', hent'⟩ := netEntry_applyConstraintNet (m := m) htbl_wf hwf (constraintToRaw Γ c)
      refine ⟨by simpa [List.map_append] using hwf', fun p q x y ↦ ?_⟩
      simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil, netRel, Set.mem_ofPred_eq]
      rw [hent' p.1 q.1 (domToIdx x).1 (domToIdx y).1 p.2 q.2 (domToIdx x).2 (domToIdx y).2,
        Bool.and_eq_true]
      change ((x, y) ∈ netRel (D := D) n _ p q ∧ _) ↔ _
      rw [hmem p q x y]
      have hc_raw : constraintToRaw Γ c = (relIndex Γ c.rel, List.ofFn fun i ↦ (c.scope i).1) := by
        simp [constraintToRaw_eq_pair, List.ofFn_eq_map]
      rw [hc_raw, hproj_entry c.rel c.rel_mem c.scope p q x y]
      refine ⟨fun ⟨⟨hd, hcs⟩, hc⟩ ↦ ⟨hd, fun c' hc' ↦ ?_⟩,
        fun ⟨hd, hall⟩ ↦ ⟨⟨hd, fun c' hc' ↦ hall c' (List.mem_append_left _ hc')⟩,
          hall c (by simp)⟩⟩
      rcases List.mem_append.1 hc' with h1 | h2
      · exact hcs c' h1
      · exact (List.mem_singleton.1 h2) ▸ hc
  have hraw_cs : ∃ cs : List (Constraint Γ n),
      (∀ c, c ∈ cs ↔ c ∈ C.constraints) ∧
      (instanceToRaw Γ C).2 = cs.map (constraintToRaw Γ) :=
    ⟨finsetToCanonList (encConstraint Γ n) C.constraints,
      (finsetToCanonList_spec (encConstraint Γ n) C.constraints).2,
      rfl⟩
  obtain ⟨cs, hcs_mem, hraw_eq⟩ := hraw_cs
  obtain ⟨hwf, hrel⟩ := hfold cs
  dsimp only [initRawNet]
  rw [show rawHasEmptyRel tbl (instanceToRaw Γ C) = false from hno_emp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hraw_eq]
  have hri1 : (instanceToRaw Γ C).1 = n := rfl
  rw [hri1]
  have hrel' : ∀ p q : Fin n, ∀ x y : D,
      (x, y) ∈ netRel (D := D) n ((cs.map (constraintToRaw Γ)).foldl (applyConstraintNet n tbl)
        (topRawNet n m)) p q ↔
      (p = q → x = y) ∧
      ∀ c ∈ C.constraints, ∀ i j : Fin c.rel.arity, c.scope i = p → c.scope j = q →
        ∃ t ∈ c.rel.tuples, t i = x ∧ t j = y := fun p q x y ↦ by
    rw [hrel p q x y]
    exact and_congr_right fun _ ↦
      ⟨fun h c hc ↦ h c ((hcs_mem c).2 hc), fun h c hc ↦ h c ((hcs_mem c).1 hc)⟩
  have hpoly_rel : ∀ p q : Fin n,
      IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D)
        (netRel (D := D) n ((cs.map (constraintToRaw Γ)).foldl (applyConstraintNet n tbl)
          (topRawNet n m)) p q) := fun p q u v w hu hv hw ↦ by
    rw [hrel']
    refine ⟨fun hpq ↦ ?_, fun c hc i j hi hj ↦ ?_⟩
    · have h0 := ((hrel' p q u.1 u.2).1 hu).1 hpq
      have h1 := ((hrel' p q v.1 v.2).1 hv).1 hpq
      have h2 := ((hrel' p q w.1 w.2).1 hw).1 hpq
      congr 1; funext r; fin_cases r <;> simp [h0, h1, h2]
    · have hR_poly : Cslib.Logic.IsPolymorphism (dualDiscriminator : (Fin 3 → D) → D)
          (c.rel.tuples : Set (Fin c.rel.arity → D)) :=
        ((Language.isDualDiscriminatorClosed_iff Γ).1 hΓ) c.rel c.rel_mem
      obtain ⟨t0, ht0, h0i, h0j⟩ := ((hrel' p q u.1 u.2).1 hu).2 c hc i j hi hj
      obtain ⟨t1, ht1, h1i, h1j⟩ := ((hrel' p q v.1 v.2).1 hv).2 c hc i j hi hj
      obtain ⟨t2, ht2, h2i, h2j⟩ := ((hrel' p q w.1 w.2).1 hw).2 c hc i j hi hj
      refine ⟨fun k ↦ dualDiscriminator (fun r ↦ ![t0, t1, t2] r k),
        hR_poly ![t0, t1, t2] (fun r ↦ by fin_cases r; exacts [ht0, ht1, ht2]),
        congrArg dualDiscriminator (by funext r; fin_cases r <;> simp [h0i, h1i, h2i]),
        congrArg dualDiscriminator (by funext r; fin_cases r <;> simp [h0j, h1j, h2j])⟩
  refine ⟨hwf, hpoly_rel, fun p x y hxy ↦ ((hrel' p p x y).1 hxy).1 rfl,
    fun p q ↦ ?_, fun φ ↦ ?_⟩
  · ext ⟨x, y⟩
    change (x, y) ∈ netRel (D := D) n _ q p ↔ (y, x) ∈ netRel (D := D) n _ p q
    rw [hrel', hrel']
    constructor
    · rintro ⟨hd, hc⟩
      exact ⟨fun h ↦ (hd h.symm).symm, fun c hcm i j hi hj ↦ by
        obtain ⟨t, ht, h1, h2⟩ := hc c hcm j i hj hi
        exact ⟨t, ht, h2, h1⟩⟩
    · rintro ⟨hd, hc⟩
      exact ⟨fun h ↦ (hd h.symm).symm, fun c hcm i j hi hj ↦ by
        obtain ⟨t, ht, h1, h2⟩ := hc c hcm j i hj hi
        exact ⟨t, ht, h2, h1⟩⟩
  · rw [Instance.mem_solutions_iff]
    constructor
    · intro hsol p q
      rw [hrel']
      exact ⟨fun h ↦ by rw [h], fun c hc i j hi hj ↦
        ⟨φ ∘ c.scope, hsol c hc, congrArg φ hi, congrArg φ hj⟩⟩
    · intro hall c hc
      have hR_poly : Cslib.Logic.IsPolymorphism (dualDiscriminator : (Fin 3 → D) → D)
          (c.rel.tuples : Set (Fin c.rel.arity → D)) :=
        ((Language.isDualDiscriminatorClosed_iff Γ).1 hΓ) c.rel c.rel_mem
      have hne : (c.rel.tuples : Set (Fin c.rel.arity → D)).Nonempty := by
        obtain ⟨t, ht⟩ := hall_ne c hc; exact ⟨t, ht⟩
      change (φ ∘ c.scope) ∈ (c.rel.tuples : Set (Fin c.rel.arity → D))
      rw [hmaj.mem_iff_pairwise_proj hR_poly]
      refine ⟨hne, fun i j ↦ ?_⟩
      exact ((hrel' (c.scope i) (c.scope j) (φ (c.scope i)) (φ (c.scope j))).1
        (hall (c.scope i) (c.scope j))).2 c hc i j rfl rfl

private abbrev relComp {α : Type*} (R₁ R₂ : Set (α × α)) : Set (α × α) :=
  {p | ∃ b, (p.1, b) ∈ R₁ ∧ (b, p.2) ∈ R₂}

/-- Invariants preserved by a single path-consistency sweep `pcSweep`. -/
private theorem pcSweep_preserves {D : Finset ℚ} (n : ℕ) {net : RawNet}
    (_hwf : RawNet.WF n D.card net)
    (hpoly : ∀ p q : Fin n, IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D)
      (netRel n net p q))
    (hdiag : ∀ p : Fin n, ∀ x y : D, (x, y) ∈ netRel n net p p → x = y)
    (hswap : ∀ p q : Fin n, netRel (D := D) n net q p =
      Prod.swap ⁻¹' netRel (D := D) n net p q)
    {Sol : Set (Fin n → D)}
    (hsol : ∀ φ : Fin n → D, φ ∈ Sol ↔ ∀ p q : Fin n, (φ p, φ q) ∈ netRel (D := D) n net p q) :
    let net' := pcSweep n D.card net
    RawNet.WF n D.card net' ∧
    (∀ p q a b, p < n → q < n → a < D.card → b < D.card →
      netEntry n D.card net' p q a b = true → netEntry n D.card net p q a b = true) ∧
    (∀ p q : Fin n, IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D)
      (netRel (D := D) n net' p q)) ∧
    (∀ p : Fin n, ∀ x y : D, (x, y) ∈ netRel (D := D) n net' p p → x = y) ∧
    (∀ p q : Fin n, netRel (D := D) n net' q p =
      Prod.swap ⁻¹' netRel (D := D) n net' p q) ∧
    (∀ φ : Fin n → D, φ ∈ Sol ↔ ∀ p q : Fin n, (φ p, φ q) ∈ netRel (D := D) n net' p q) := by
  set m := D.card
  obtain ⟨hwf', hent'⟩ := mkRawNet_spec n m fun p q a b ↦
    netEntry n m net p q a b && netEntry n m net q p b a &&
    netDomEntry n m net p a && netDomEntry n m net q b &&
    (List.range n).all fun r ↦
      (List.range m).any fun c ↦ netEntry n m net p r a c && netEntry n m net r q c b
  have hrel' : ∀ p q : Fin n,
      netRel (D := D) n (pcSweep n m net) p q =
        netRel (D := D) n net p q ∩ (Prod.swap ⁻¹' netRel (D := D) n net q p) ∩
        ({pr | (pr.1, pr.1) ∈ netRel (D := D) n net p p} ∩
         {pr | (pr.2, pr.2) ∈ netRel (D := D) n net q q}) ∩
        ⋂ r : Fin n, relComp (netRel (D := D) n net p r) (netRel (D := D) n net r q) := by
    intro p q; ext ⟨x, y⟩
    have hxy_eq : ((x, y) ∈ netRel (D := D) n (pcSweep n m net) p q) =
        (netEntry n m (pcSweep n m net) p.1 q.1 (domToIdx x).1 (domToIdx y).1 = true) := rfl
    rw [hxy_eq, pcSweep,
      hent' p.1 q.1 (domToIdx x).1 (domToIdx y).1 p.2 q.2 (domToIdx x).2 (domToIdx y).2]
    simp only [netRel, Set.mem_ofPred_eq, Bool.and_eq_true, netDomEntry, List.all_eq_true,
      List.mem_range, List.any_eq_true, Set.mem_inter_iff, Set.mem_preimage, Prod.swap,
      Set.mem_iInter, relComp, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨fun hall r ↦ ?_, fun hall r hr ↦ ?_⟩
    · obtain ⟨c, hc, h1, h2⟩ := hall r.1 r.2
      have hri : domToIdx (idxToDom ⟨c, hc⟩) = ⟨c, hc⟩ := (domEquivFin D).right_inv ⟨c, hc⟩
      exact ⟨idxToDom ⟨c, hc⟩, by rw [hri]; exact h1, by rw [hri]; exact h2⟩
    · obtain ⟨z, h1, h2⟩ := hall ⟨r, hr⟩
      exact ⟨(domToIdx z).1, (domToIdx z).2, h1, h2⟩
  have hsub : ∀ p q : Fin n, netRel n (pcSweep n m net) p q ⊆ netRel n net p q :=
    fun p q pr hpr ↦ by rw [hrel'] at hpr; exact hpr.1.1.1
  have hdom_poly : ∀ (p : Fin n) (x y z : D),
      (x, x) ∈ netRel n net p p → (y, y) ∈ netRel n net p p → (z, z) ∈ netRel n net p p →
      (dualDiscriminator ![x, y, z], dualDiscriminator ![x, y, z]) ∈ netRel n net p p :=
    fun p x y z hx hy hz ↦ hpoly p p (x, x) (y, y) (z, z) hx hy hz
  refine ⟨hwf', fun p q a b hp hq ha hb h ↦ by
      rw [pcSweep, hent' p q a b hp hq ha hb] at h
      simp only [Bool.and_eq_true] at h; exact h.1.1.1.1,
    fun p q ↦ ?_,
    fun p x y hxy ↦ hdiag p x y (hsub p p hxy),
    fun p q ↦ ?_,
    fun φ ↦ ?_⟩
  · rw [hrel']
    refine IsBinaryPolymorphism.inter
      (IsBinaryPolymorphism.inter
        (IsBinaryPolymorphism.inter (hpoly p q)
          (fun u v w hu hv hw ↦ hpoly q p u.swap v.swap w.swap hu hv hw))
        (fun u v w hu hv hw ↦ ⟨hdom_poly p u.1 v.1 w.1 hu.1 hv.1 hw.1,
          hdom_poly q u.2 v.2 w.2 hu.2 hv.2 hw.2⟩))
      (fun u v w hu hv hw ↦ Set.mem_iInter.2 fun r ↦
        ((hpoly p r).relComp (hpoly r q)) u v w
          (Set.mem_iInter.1 hu r) (Set.mem_iInter.1 hv r) (Set.mem_iInter.1 hw r))
  · ext ⟨x, y⟩
    change (x, y) ∈ netRel (D := D) n (pcSweep n m net) q p ↔
      (y, x) ∈ netRel (D := D) n (pcSweep n m net) p q
    rw [hrel' q p, hrel' p q]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Prod.swap, Set.mem_ofPred_eq,
      Set.mem_iInter, relComp]
    refine ⟨fun ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ ↦ ⟨⟨⟨h2, h1⟩, h4, h3⟩, fun r ↦ ?_⟩,
      fun ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ ↦ ⟨⟨⟨h2, h1⟩, h4, h3⟩, fun r ↦ ?_⟩⟩
    · obtain ⟨z, hz1, hz2⟩ := h5 r
      rw [hswap p r] at hz2; rw [hswap r q] at hz1
      exact ⟨z, hz2, hz1⟩
    · obtain ⟨z, hz1, hz2⟩ := h5 r
      rw [hswap q r] at hz2; rw [hswap r p] at hz1
      exact ⟨z, hz2, hz1⟩
  · rw [hsol]
    refine ⟨fun hall p q ↦ ?_, fun hall p q ↦ hsub p q (hall p q)⟩
    rw [hrel']
    exact ⟨⟨⟨hall p q, hall q p⟩, hall p p, hall q q⟩,
      Set.mem_iInter.2 fun r ↦ ⟨φ r, hall p r, hall r q⟩⟩

/-- Total count of `true` entries in a `RawNet` (potential function bounded by `m² n²`). -/
private def netTrueCount (net : RawNet) : ℕ :=
  (net.map fun row ↦ row.count true).sum

private theorem pcSweep_fixed_of_iter {n m : ℕ} :
    ∀ (k : ℕ) (net : RawNet), RawNet.WF n m net →
      (∀ p q a b, p < n → q < n → a < m → b < m →
        netEntry n m (pcSweep n m net) p q a b = true → netEntry n m net p q a b = true) →
      netTrueCount net ≤ k →
      let fin := (List.range k).foldl (fun cur _ ↦ pcSweep n m cur) net
      pcSweep n m fin = fin := by
  have hmono_all : ∀ cur : RawNet, RawNet.WF n m cur →
      RawNet.WF n m (pcSweep n m cur) ∧
      (∀ p q a b, p < n → q < n → a < m → b < m →
        netEntry n m (pcSweep n m cur) p q a b = true → netEntry n m cur p q a b = true) ∧
      (pcSweep n m cur ≠ cur → netTrueCount (pcSweep n m cur) < netTrueCount cur) := by
    intro cur hwf
    obtain ⟨hwf', hent'⟩ := mkRawNet_spec n m fun p q a b ↦
      netEntry n m cur p q a b && netEntry n m cur q p b a &&
      netDomEntry n m cur p a && netDomEntry n m cur q b &&
      (List.range n).all fun r ↦
        (List.range m).any fun c ↦ netEntry n m cur p r a c && netEntry n m cur r q c b
    have hsub : ∀ i < n * n, ∀ j < m * m,
        ((pcSweep n m cur).getD i []).getD j false = true →
          (cur.getD i []).getD j false = true := by
      intro i hi j hj h
      have hn0 : 0 < n := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hi
      have hm0 : 0 < m := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hj
      have hp : i / n < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hq : i % n < n := Nat.mod_lt i hn0
      have ha : j / m < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hb : j % m < m := Nat.mod_lt j hm0
      have hi_eq : (i / n) * n + i % n = i := by rw [mul_comm, Nat.div_add_mod]
      have hj_eq : (j / m) * m + j % m = j := by rw [mul_comm, Nat.div_add_mod]
      have hent := hent' (i / n) (i % n) (j / m) (j % m) hp hq ha hb
      change netEntry n m (pcSweep n m cur) (i / n) (i % n) (j / m) (j % m) = _ at hent
      simp only [netEntry, hi_eq, hj_eq] at hent
      rw [hent] at h
      simp only [Bool.and_eq_true] at h; exact h.1.1.1.1
    have hrow_count : ∀ r₁ r₂ : List Bool, r₁.length = r₂.length →
        (∀ j < r₁.length, r₁.getD j false = true → r₂.getD j false = true) →
        r₁.count true ≤ r₂.count true ∧ (r₁ ≠ r₂ → r₁.count true < r₂.count true) := by
      intro r₁; induction r₁ with
      | nil => intro r₂ hl _; cases r₂ <;> simp at hl ⊢
      | cons b₁ s₁ ih =>
        intro r₂ hl himp
        cases r₂ with
        | nil => simp at hl
        | cons b₂ s₂ =>
          have h0 : b₁ = true → b₂ = true := himp 0 (by simp)
          obtain ⟨hle, hlt⟩ := ih s₂ (by simpa using hl) fun j hj ↦
            himp (j + 1) (Nat.succ_lt_succ hj)
          cases b₁ <;> cases b₂
          · exact ⟨by simpa using hle, fun hne ↦ by
              simpa using hlt fun hs ↦ hne (congrArg _ hs)⟩
          · exact ⟨by simp at hle ⊢; omega, fun _ ↦ by simp at hle ⊢; omega⟩
          · exact absurd (h0 rfl) (by decide)
          · exact ⟨by simp at hle ⊢; omega,
              fun hne ↦ by
                have hlt' := hlt fun hs ↦ hne (congrArg _ hs)
                simp at hlt' ⊢; omega⟩
    have hmat_count : ∀ M₁ M₂ : RawNet, M₁.length = M₂.length →
        (∀ i < M₁.length, (M₁.getD i []).length = m * m ∧ (M₂.getD i []).length = m * m ∧
          ∀ j < m * m, (M₁.getD i []).getD j false = true →
            (M₂.getD i []).getD j false = true) →
        netTrueCount M₁ ≤ netTrueCount M₂ ∧ (M₁ ≠ M₂ → netTrueCount M₁ < netTrueCount M₂) := by
      intro M₁; induction M₁ with
      | nil => intro M₂ hl _; cases M₂ <;> simp [netTrueCount] at hl ⊢
      | cons r₁ s₁ ih =>
        intro M₂ hl himp
        cases M₂ with
        | nil => simp at hl
        | cons r₂ s₂ =>
          obtain ⟨hl1, hl2, hj0⟩ := himp 0 (by simp)
          simp only [List.getD_cons_zero] at hl1 hl2 hj0
          obtain ⟨hr_le, hr_lt⟩ := hrow_count r₁ r₂ (hl1.trans hl2.symm) (hl1.symm ▸ hj0)
          obtain ⟨hs_le, hs_lt⟩ := ih s₂ (by simpa using hl) fun i hi ↦
            himp (i + 1) (Nat.succ_lt_succ hi)
          refine ⟨by simp only [netTrueCount, List.map_cons, List.sum_cons] at hs_le ⊢; omega,
            fun hne ↦ ?_⟩
          by_cases hr : r₁ = r₂
          · have := hs_lt fun hs ↦ hne (by rw [hr, hs])
            simp only [netTrueCount, List.map_cons, List.sum_cons] at this ⊢; omega
          · have := hr_lt hr
            simp only [netTrueCount, List.map_cons, List.sum_cons] at hs_le ⊢; omega
    refine ⟨hwf', fun p q a b hp hq ha hb h ↦ by
        rw [pcSweep, hent' p q a b hp hq ha hb] at h
        simp only [Bool.and_eq_true] at h; exact h.1.1.1.1,
      fun hne ↦ (hmat_count (pcSweep n m cur) cur (hwf'.1.trans hwf.1.symm) fun i hi ↦ ?_).2 hne⟩
    have hi' : i < n * n := hwf'.1 ▸ hi
    have hi2 : i < cur.length := hwf.1.symm ▸ hi'
    refine ⟨?_, ?_, hsub i hi'⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hwf'.2 _ (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      exact hwf.2 _ (List.getElem_mem hi2)
  have hiter_eq : ∀ r (cur : RawNet),
      (List.range r).foldl (fun s _ ↦ pcSweep n m s) cur = (pcSweep n m)^[r] cur := by
    intro r; induction r with
    | zero => intro cur; simp
    | succ r ih =>
      intro cur
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
  intro k net hwf hmon_unused hcnt
  dsimp only
  rw [hiter_eq]
  clear hmon_unused
  induction k generalizing net with
  | zero =>
    have h0 : netTrueCount net = 0 := Nat.eq_zero_of_le_zero hcnt
    by_contra hne
    have := (hmono_all net hwf).2.2 hne
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases heq : pcSweep n m net = net
    · have hfix : ∀ r, (pcSweep n m)^[r] net = net := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply', ihr, heq]
      rw [heq, hfix k, heq]
    · obtain ⟨hwf', _, hlt⟩ := hmono_all net hwf
      exact ih (pcSweep n m net) hwf' (Nat.le_of_lt_succ (lt_of_lt_of_le (hlt heq) hcnt))

private theorem netTrueCount_le_of_wf {n m : ℕ} {net : RawNet} (hwf : RawNet.WF n m net) :
    netTrueCount net ≤ m * m * n * n := by
  have hsum : ∀ M : RawNet, (∀ row ∈ M, row.length = m * m) →
      netTrueCount M ≤ M.length * (m * m) := by
    intro M; induction M with
    | nil => intro _; simp [netTrueCount]
    | cons r rs ih =>
      intro hM
      have hr : r.count true ≤ m * m :=
        List.count_le_length.trans_eq (hM r List.mem_cons_self)
      have hrs := ih fun s hs ↦ hM s (List.mem_cons_of_mem r hs)
      simp only [netTrueCount, List.map_cons, List.sum_cons, List.length_cons] at hrs ⊢
      nlinarith
  calc netTrueCount net ≤ (n * n) * (m * m) := hwf.1 ▸ hsum net hwf.2
    _ = m * m * n * n := by ring

/-- **Exact soundness and completeness of `stabilizePC`**:
for every finite domain `D : Finset ℚ`, dual-discriminator-closed language `Γ : Language D`, and
instance `C : Instance Γ`, `net := stabilizePC D.card (langProjTable Γ) (instanceToRaw Γ C)`
satisfies:
1. If `netHasEmptyDom C.numVars D.card net = true`, then `C.solutions = ∅`.
2. If `netHasEmptyDom C.numVars D.card net = false`, then `C.solutions.Nonempty`, every
   `netDom n net p` equals the exact unary projection `{φ p | φ ∈ C.solutions}` (nonempty),
   every `netRel n net p q` equals the exact binary projection `{(φ p, φ q) | φ ∈ C.solutions}`
   and is preserved by `dualDiscriminator` (hence is a permutation, complete, or two-fan), and
   `φ ∈ C.solutions ↔ ∀ p q, (φ p, φ q) ∈ netRel n net p q`. -/
theorem stabilizePC_exact {D : Finset ℚ} {Γ : Language D} (hΓ : Γ.IsDualDiscriminatorClosed)
    (C : Instance Γ) (hno0 : 1 ≤ C.numVars ∨
      rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) = false := by omega) :
    let n := C.numVars
    let m := D.card
    let net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
    RawNet.WF n m net ∧
    (netHasEmptyDom n m net = true → C.solutions = ∅) ∧
    (netHasEmptyDom n m net = false →
      C.solutions.Nonempty ∧
      IsPathConsistentNetwork (netRel (D := D) n net) ∧
      (∀ p : Fin n, (netDom (D := D) n net p).Nonempty ∧
        netDom (D := D) n net p = {x | ∃ φ ∈ C.solutions, φ p = x}) ∧
      (∀ p q : Fin n,
        IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D) (netRel (D := D) n net p q) ∧
        netRel (D := D) n net p q = {pr | ∃ φ ∈ C.solutions, φ p = pr.1 ∧ φ q = pr.2}) ∧
      (∀ φ : Fin n → D, φ ∈ C.solutions ↔
        ∀ p q : Fin n, (φ p, φ q) ∈ netRel (D := D) n net p q)) := by
  set n := C.numVars
  set m := D.card
  have hinit_all :
      let init := initRawNet m (langProjTable Γ) (instanceToRaw Γ C)
      RawNet.WF n m init ∧
      (∀ p q : Fin n, IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D)
        (netRel (D := D) n init p q)) ∧
      (∀ p : Fin n, ∀ x y : D, (x, y) ∈ netRel (D := D) n init p p → x = y) ∧
      (∀ p q : Fin n, netRel (D := D) n init q p = Prod.swap ⁻¹' netRel (D := D) n init p q) ∧
      (∀ φ : Fin n → D, φ ∈ C.solutions ↔
        ∀ p q : Fin n, (φ p, φ q) ∈ netRel (D := D) n init p q) := by
    cases her : rawHasEmptyRel (langProjTable Γ) (instanceToRaw Γ C) with
    | false => exact initRawNet_spec hΓ C her
    | true =>
      have hn1 : 1 ≤ n := hno0.resolve_right (by simp [her])
      have hsol_emp : C.solutions = ∅ := solutions_eq_empty_of_rawHasEmptyRel her
      obtain ⟨hwf_f, hent_f⟩ := mkRawNet_spec n m fun _ _ _ _ ↦ false
      have hinit_eq : initRawNet m (langProjTable Γ) (instanceToRaw Γ C) =
          mkRawNet n m fun _ _ _ _ ↦ false := by
        simp [initRawNet, her, show (instanceToRaw Γ C).1 = n from rfl]
      have hrel_emp : ∀ p q : Fin n,
          netRel (D := D) n (mkRawNet n m fun _ _ _ _ ↦ false) p q = ∅ := fun p q ↦ by
        ext ⟨x, y⟩
        change netEntry n m (mkRawNet n m fun _ _ _ _ ↦ false)
            p.1 q.1 (domToIdx x).1 (domToIdx y).1 = true ↔ False
        rw [hent_f p.1 q.1 (domToIdx x).1 (domToIdx y).1 p.2 q.2 (domToIdx x).2 (domToIdx y).2]
        simp
      dsimp only
      rw [hinit_eq]
      refine ⟨hwf_f,
        fun p q _ _ _ hu _ _ ↦ False.elim (by rw [hrel_emp] at hu; exact hu),
        fun p x y hxy ↦ False.elim (by rw [hrel_emp] at hxy; exact hxy),
        fun p q ↦ by rw [hrel_emp, hrel_emp]; rfl,
        fun φ ↦ ?_⟩
      refine ⟨fun h ↦ absurd h (by simp [hsol_emp]), fun hall ↦ ?_⟩
      have h0 := hall ⟨0, hn1⟩ ⟨0, hn1⟩
      rw [hrel_emp] at h0; cases h0
  obtain ⟨hwf0, hpoly0, hdiag0, hswap0, hsol0⟩ := hinit_all
  set init := initRawNet m (langProjTable Γ) (instanceToRaw Γ C)
  have hinv : ∀ ls : List ℕ,
      let cur := ls.foldl (fun s _ ↦ pcSweep n m s) init
      RawNet.WF n m cur ∧
      (∀ p q : Fin n, IsBinaryPolymorphism (dualDiscriminator : (Fin 3 → D) → D)
        (netRel (D := D) n cur p q)) ∧
      (∀ p : Fin n, ∀ x y : D, (x, y) ∈ netRel (D := D) n cur p p → x = y) ∧
      (∀ p q : Fin n, netRel (D := D) n cur q p = Prod.swap ⁻¹' netRel (D := D) n cur p q) ∧
      (∀ φ : Fin n → D, φ ∈ C.solutions ↔
        ∀ p q : Fin n, (φ p, φ q) ∈ netRel (D := D) n cur p q) := by
    intro ls; induction ls using List.reverseRecOn with
    | nil => exact ⟨hwf0, hpoly0, hdiag0, hswap0, hsol0⟩
    | append_singleton rs _ ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨h1', _, h2', h3', h4', h5'⟩ := pcSweep_preserves n h1 h2 h3 h4 h5
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨h1', h2', h3', h4', h5'⟩
  set net := stabilizePC m (langProjTable Γ) (instanceToRaw Γ C)
  obtain ⟨hwf, hpoly, hdiag, hswap, hsol⟩ := hinv (List.range (m * m * n * n))
  have hnet_eq : (List.range (m * m * n * n)).foldl (fun s _ ↦ pcSweep n m s) init = net := rfl
  rw [hnet_eq] at hwf hpoly hdiag hswap hsol
  have hfix : pcSweep n m net = net :=
    pcSweep_fixed_of_iter (m * m * n * n) init hwf0
      (pcSweep_preserves n hwf0 hpoly0 hdiag0 hswap0 hsol0).2.1
      (netTrueCount_le_of_wf hwf0)
  have hpc_step : ∀ p q : Fin n, ∀ x y : D, (x, y) ∈ netRel n net p q →
      x ∈ netDom n net p ∧ y ∈ netDom n net q ∧
      ∀ r : Fin n, ∃ z ∈ netDom n net r,
        (x, z) ∈ netRel n net p r ∧ (z, y) ∈ netRel n net r q := by
    intro p q x y hxy
    have hxy' : (x, y) ∈ netRel n (pcSweep n m net) p q := by rwa [hfix]
    change netEntry n m (pcSweep n m net) p.1 q.1 (domToIdx x).1 (domToIdx y).1 = true at hxy'
    rw [pcSweep, (mkRawNet_spec n m _).2 p.1 q.1 (domToIdx x).1 (domToIdx y).1 p.2 q.2
      (domToIdx x).2 (domToIdx y).2] at hxy'
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hxy'
    obtain ⟨⟨⟨⟨_, _⟩, hxp⟩, hyq⟩, htri⟩ := hxy'
    refine ⟨hxp, hyq, fun r ↦ ?_⟩
    obtain ⟨c, hc, h1, h2⟩ := htri r.1 r.2
    let z : D := idxToDom ⟨c, hc⟩
    have hz_eq : domToIdx z = ⟨c, hc⟩ := (domEquivFin D).right_inv ⟨c, hc⟩
    have hxz : (x, z) ∈ netRel n net p r := by
      change netEntry n m net p.1 r.1 (domToIdx x).1 (domToIdx z).1 = true
      rwa [hz_eq]
    have hzy : (z, y) ∈ netRel n net r q := by
      change netEntry n m net r.1 q.1 (domToIdx z).1 (domToIdx y).1 = true
      rwa [hz_eq]
    have hzr : z ∈ netDom n net r := by
      have hxz' : (x, z) ∈ netRel n (pcSweep n m net) p r := by rwa [hfix]
      change netEntry n m (pcSweep n m net) p.1 r.1 (domToIdx x).1 (domToIdx z).1 = true at hxz'
      rw [pcSweep, (mkRawNet_spec n m _).2 p.1 r.1 (domToIdx x).1 (domToIdx z).1 p.2 r.2
        (domToIdx x).2 (domToIdx z).2] at hxz'
      simp only [Bool.and_eq_true] at hxz'
      exact hxz'.1.2
    exact ⟨z, hzr, hxz, hzy⟩
  refine ⟨hwf, fun hemp ↦ ?_, fun hnemp ↦ ?_⟩
  · simp only [netHasEmptyDom, List.any_eq_true, List.mem_range, List.isEmpty_iff] at hemp
    obtain ⟨p, hp, hnil⟩ := hemp
    refine Finset.eq_empty_of_forall_notMem fun φ hφ ↦ ?_
    have hpp := (hsol φ).1 hφ ⟨p, hp⟩ ⟨p, hp⟩
    have hmem : (domToIdx (φ ⟨p, hp⟩)).1 ∈ netDomIndices n m net p :=
      List.mem_filter.2 ⟨List.mem_range.2 (domToIdx (φ ⟨p, hp⟩)).2, hpp⟩
    rw [hnil] at hmem; cases hmem
  · have hdom_ne : ∀ p : Fin n, (netDom n net p).Nonempty := fun p ↦ by
      have hne : (netDomIndices n m net p).isEmpty = false := by
        cases he : (netDomIndices n m net p).isEmpty
        · rfl
        · have : netHasEmptyDom n m net = true :=
            List.any_eq_true.2 ⟨p.1, List.mem_range.2 p.2, he⟩
          rw [this] at hnemp; cases hnemp
      cases hl : netDomIndices n m net p with
      | nil => simp [hl] at hne
      | cons a as =>
        have ham := List.mem_filter.1 (hl ▸ List.mem_cons_self (a := a) (l := as))
        have ha : a < m := List.mem_range.1 ham.1
        refine ⟨idxToDom ⟨a, ha⟩, ?_⟩
        change netDomEntry n m net p.1 ((domEquivFin D) ((domEquivFin D).symm ⟨a, ha⟩)).1 = true
        rw [(domEquivFin D).apply_symm_apply]
        exact ham.2
    have hpc : IsPathConsistentNetwork (netRel (D := D) n net) :=
      { diag := hdiag
        symm := fun p q x y h ↦ by rw [hswap]; exact h
        fst_diag := fun p q x y h ↦ (hpc_step p q x y h).1
        comp := fun p r q x y h ↦ by
          obtain ⟨z, _, h1, h2⟩ := (hpc_step p q x y h).2.2 r
          exact ⟨z, h1, h2⟩ }
    have hmaj : IsMajorityOp (dualDiscriminator : (Fin 3 → D) → D) :=
      isDualDiscriminatorOp_dualDiscriminator.isMajorityOp
    have hext := fun p q x y (hxy : (x, y) ∈ netRel n net p q) ↦
      hmaj.exists_solution_extending_pair hpc hpoly hxy
    have hsol_ne : C.solutions.Nonempty := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · refine ⟨fun i ↦ absurd i.2 (by omega), (hsol _).2 fun i ↦ absurd i.2 (by omega)⟩
      · let p0 : Fin n := ⟨0, hn_pos⟩
        obtain ⟨x0, hx0⟩ := hdom_ne p0
        obtain ⟨φ, _, _, hφ_all⟩ := hext p0 p0 x0 x0 hx0
        exact ⟨φ, (hsol φ).2 hφ_all⟩
    refine ⟨hsol_ne, hpc, fun p ↦ ⟨hdom_ne p, Set.ext fun x ↦ ?_⟩,
      fun p q ↦ ⟨hpoly p q, Set.ext fun ⟨x, y⟩ ↦ ?_⟩, hsol⟩
    · refine ⟨fun hx ↦ ?_, fun ⟨φ, hφ, heq⟩ ↦ ?_⟩
      · obtain ⟨φ, hφp, _, hφ_all⟩ := hext p p x x hx
        exact ⟨φ, (hsol φ).2 hφ_all, hφp⟩
      · have hp' := (hsol φ).1 hφ p p
        rwa [heq] at hp'
    · refine ⟨fun hxy ↦ ?_, fun ⟨φ, hφ, h1, h2⟩ ↦ ?_⟩
      · obtain ⟨φ, h1, h2, hφ_all⟩ := hext p q x y hxy
        exact ⟨φ, (hsol φ).2 hφ_all, h1, h2⟩
      · have hpq := (hsol φ).1 hφ p q
        rwa [h1, h2] at hpq

/-! ### Polynomial-time computability of `stabilizePC` -/

private theorem polytime_mkRawNet (m : ℕ) {α : Type} {encA : α ↪ List Bool}
    {f : α → ℕ → ℕ → ℕ → ℕ → Bool} {nFn : α → ℕ}
    (hn : ComputableInPolyTime nFn encA encUnary)
    (hf : ComputableInPolyTime (fun r : ((α × ℕ) × ℕ) × (ℕ × ℕ) ↦
      f r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.2.2)
      (encPair (encPair (encPair encA encUnary) encUnary) (encPair encUnary encUnary))
      encBool) :
    ComputableInPolyTime (fun x ↦ mkRawNet (nFn x) m (f x)) encA encRawNet := by
  let pairsM : List (ℕ × ℕ) :=
    (List.range m).flatMap fun a ↦ (List.range m).map fun b ↦ (a, b)
  have hflatM : ∀ (g : ℕ → ℕ → Bool),
      ((List.range m).flatMap fun a ↦ (List.range m).map fun b ↦ g a b) =
        pairsM.map fun pr ↦ g pr.1 pr.2 := fun g ↦ by
    simp [pairsM, List.map_flatMap, List.map_map, Function.comp_def]
  let encPQ := encPair (encPair encA encUnary) encUnary
  have htoBits : ComputableInPolyTime (fun l : List Bool ↦ l) (encList encBool) encBits :=
    (bits_encList_polyTime encBool).2
  have hcell : ComputableInPolyTime (fun pq : (α × ℕ) × ℕ ↦
      pairsM.map fun pr ↦ f pq.1.1 pq.1.2 pq.2 pr.1 pr.2) encPQ encBits :=
    htoBits.comp
      (ComputableInPolyTime.mapWith hf ComputableInPolyTime.id'
        (ComputableInPolyTime.const pairsM))
  have hrow : ComputableInPolyTime (fun xp : α × ℕ ↦
      (List.range (nFn xp.1)).map fun q ↦
        pairsM.map fun pr ↦ f xp.1 xp.2 q pr.1 pr.2)
      (encPair encA encUnary) encRawNet :=
    ComputableInPolyTime.mapWith hcell ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst _ _)))
  have hall := (ComputableInPolyTime.flatten encBits).comp
    (ComputableInPolyTime.mapWith hrow ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hn))
  exact hall.of_enc_eq fun x ↦ congrArg encRawNet (by
    simp only [mkRawNet, hflatM, Function.comp_apply, List.flatMap_def])

/-- Polynomial-time computability of bitwise `List.zipWith and`. -/
private theorem polytime_zipWith_and :
    ComputableInPolyTime (fun p : List Bool × List Bool ↦ List.zipWith and p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hl1 := (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.fst encBits encBits)
  have hl2 := (bits_encList_polyTime encBool).1.comp (ComputableInPolyTime.snd encBits encBits)
  have hzip := (ComputableInPolyTime.zip encBool encBool).comp (hl1.prod hl2)
  have hand : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have hzw_eq : ∀ (a b : List Bool),
      List.zipWith and a b = (a.zip b).map fun p ↦ p.1 && p.2 := by
    intro a; induction a with
    | nil => intro b; simp
    | cons x xs ih => intro b; cases b <;> simp [ih]
  have hmap : ComputableInPolyTime (fun p : List Bool × List Bool ↦ List.zipWith and p.1 p.2)
      (encPair encBits encBits) (encList encBool) :=
    (ComputableInPolyTime.mapWith (hand.comp (ComputableInPolyTime.snd (encPair encBits encBits)
        (encPair encBool encBool)))
      ComputableInPolyTime.id' hzip).of_enc_eq fun ⟨a, b⟩ ↦
        congrArg (encList encBool) (hzw_eq a b)
  exact (bits_encList_polyTime encBool).2.comp hmap

/-- Polynomial-time computability of `netEntry`. -/
theorem polytime_netEntry (m : ℕ) :
    let encQ := encPair (encPair encUnary encRawNet)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    ComputableInPolyTime (fun r : (ℕ × RawNet) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      netEntry r.1.1 m r.1.2 r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2) encQ encBool := by
  intro encQ
  have h1 := ComputableInPolyTime.fst (encPair encUnary encRawNet)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have h2 := ComputableInPolyTime.snd (encPair encUnary encRawNet)
    (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
  have hn := h1.fst'; have hnet := h1.snd'
  have hp := h2.fst'.fst'; have hq := h2.fst'.snd'
  have ha := h2.snd'.fst'; have hb := h2.snd'.snd'
  have hidx1 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hp hn) hq
  have hidx2 := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' ha (ComputableInPolyTime.const m)) hb
  have hrow : ComputableInPolyTime _ encQ encBits :=
    (ComputableInPolyTime.listGetD (encA := encBits) []).comp (hnet.prod hidx1)
  exact (ComputableInPolyTime.listGetD false).comp
    (((bits_encList_polyTime encBool).1.comp hrow).prod hidx2)

/-- Polynomial-time computability of `pcSweep`. -/
theorem polytime_pcSweep (m : ℕ) :
    ComputableInPolyTime (fun x : ℕ × RawNet ↦ (x.1, pcSweep x.1 m x.2))
      (encPair encUnary encRawNet) (encPair encUnary encRawNet) := by
  let encX := encPair encUnary encRawNet
  let encR := encPair (encPair (encPair encX encUnary) encUnary) (encPair encUnary encUnary)
  have hr1 := ComputableInPolyTime.fst (encPair (encPair encX encUnary) encUnary)
    (encPair encUnary encUnary)
  have hr2 := ComputableInPolyTime.snd (encPair (encPair encX encUnary) encUnary)
    (encPair encUnary encUnary)
  have hx := hr1.fst'.fst'; have hp := hr1.fst'.snd'; have hq := hr1.snd'
  have ha := hr2.fst'; have hb := hr2.snd'
  have he := polytime_netEntry m
  have h_pqab := he.comp (hx.prod ((hp.prod hq).prod (ha.prod hb)))
  have h_qpba := he.comp (hx.prod ((hq.prod hp).prod (hb.prod ha)))
  have h_ppaa := he.comp (hx.prod ((hp.prod hp).prod (ha.prod ha)))
  have h_qqbb := he.comp (hx.prod ((hq.prod hq).prod (hb.prod hb)))
  have hrc1 := ComputableInPolyTime.fst (encPair encR encUnary) encUnary
  have hc_v := ComputableInPolyTime.snd (encPair encR encUnary) encUnary
  have hrr := hrc1.fst'; have hr_v := hrc1.snd'
  have hx' := hx.comp hrr; have hp' := hp.comp hrr; have hq' := hq.comp hrr
  have ha' := ha.comp hrr; have hb' := hb.comp hrr
  have hband : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have htri_c := hband.comp
    ((he.comp (hx'.prod ((hp'.prod hr_v).prod (ha'.prod hc_v)))).prod
      (he.comp (hx'.prod ((hr_v.prod hq').prod (hc_v.prod hb')))))
  have htri_r := ComputableInPolyTime.anyWith htri_c ComputableInPolyTime.id'
    (ComputableInPolyTime.const (List.range m))
  have htri := ComputableInPolyTime.allWith htri_r ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp (hx.fst'))
  have hbody := hband.comp
    ((hband.comp
      ((hband.comp
        ((hband.comp (h_pqab.prod h_qpba)).prod h_ppaa)).prod h_qqbb)).prod
      htri)
  exact (ComputableInPolyTime.fst _ _).prod
    (polytime_mkRawNet m (ComputableInPolyTime.fst encUnary encRawNet) hbody)

/-- Polynomial-time computability of `rawHasEmptyRel tbl`. -/
theorem polytime_rawHasEmptyRel (tbl : LangProjTable) :
    ComputableInPolyTime (rawHasEmptyRel tbl) encRawInstance encBool := by
  let encTblE := encPair encBool (encList (encPair (encPair encUnary encUnary) encBits))
  have hcs := ComputableInPolyTime.snd encUnary (encList encRawConstraint)
  have hc := ComputableInPolyTime.snd encRawInstance encRawConstraint
  have hflag := ((ComputableInPolyTime.listGetD (encA := encTblE) (false, [])).comp
    ((ComputableInPolyTime.const (encOut := encList encTblE) tbl).prod hc.fst')).fst'
  exact ComputableInPolyTime.anyWith hflag ComputableInPolyTime.id' hcs

/-- Polynomial-time computability of `List.set` on `encList encBits`. -/
private theorem polytime_rawNetSet :
    ComputableInPolyTime (fun q : RawNet × (ℕ × List Bool) ↦ q.1.set q.2.1 q.2.2)
      (encPair encRawNet (encPair encUnary encBits)) encRawNet := by
  let encInS := encPair encRawNet (encPair encUnary encBits)
  have hnet := ComputableInPolyTime.fst encRawNet (encPair encUnary encBits)
  have hpr := ComputableInPolyTime.snd encRawNet (encPair encUnary encBits)
  have hzi := (ComputableInPolyTime.zipIdx encBits).comp hnet
  have heq := (ComputableInPolyTime.snd encInS (encPair encBits encUnary)).snd'.decide_eq'
    ((ComputableInPolyTime.fst encInS (encPair encBits encUnary)).snd'.fst')
  have hpick := ComputableInPolyTime.ite heq
    ((ComputableInPolyTime.fst encInS (encPair encBits encUnary)).snd'.snd')
    ((ComputableInPolyTime.snd encInS (encPair encBits encUnary)).fst')
  refine (ComputableInPolyTime.mapWith hpick ComputableInPolyTime.id' hzi).of_enc_eq
    fun ⟨net, idx, v⟩ ↦ congrArg encRawNet ?_
  have haux : ∀ (ls : RawNet) (k : ℕ),
      ((ls.zipIdx k).map fun p ↦ if p.2 = idx then v else p.1) =
        if k ≤ idx then ls.set (idx - k) v else ls := by
    intro ls; induction ls with
    | nil => intro k; simp
    | cons r rs ih =>
      intro k
      simp only [List.zipIdx_cons, List.map_cons, ih (k + 1)]
      by_cases hk : k = idx
      · subst hk; simp
      · by_cases hle : k ≤ idx
        · have hlt : k < idx := lt_of_le_of_ne hle hk
          have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
          simp [hk, hle, Nat.succ_le_of_lt hlt, hsub]
        · have hle' : ¬ k + 1 ≤ idx := by omega
          simp [hk, hle, hle']
  have h0 := haux net 0
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h0
  simpa using h0.symm

private def applyInnerStep (s : (ℕ × List ℕ) × RawNet) (e : (ℕ × ℕ) × List Bool) :
    (ℕ × List ℕ) × RawNet :=
  let n := s.1.1; let scope := s.1.2; let cur := s.2
  let p := scope.getD e.1.1 n; let qv := scope.getD e.1.2 n
  (s.1, if p < n ∧ qv < n then
    let idx := p * n + qv
    cur.set idx (List.zipWith and (cur.getD idx []) e.2)
  else cur)

private theorem polytime_applyInnerStep :
    ComputableInPolyTime (fun q : ((ℕ × List ℕ) × RawNet) × ((ℕ × ℕ) × List Bool) ↦
      applyInnerStep q.1 q.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encRawNet)
        (encPair (encPair encUnary encUnary) encBits))
      (encPair (encPair encUnary (encList encUnary)) encRawNet) := by
  let encE := encPair (encPair encUnary encUnary) encBits
  let encSt1 := encPair (encPair encUnary (encList encUnary)) encRawNet
  have hband : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  have h1 := ComputableInPolyTime.fst encSt1 encE
  have he := ComputableInPolyTime.snd encSt1 encE
  have hns := h1.fst'; have hn' := hns.fst'; have hsc := hns.snd'; have hcur := h1.snd'
  have hgetSc : ∀ (f : ((ℕ × List ℕ) × RawNet) × ((ℕ × ℕ) × List Bool) → ℕ),
      ComputableInPolyTime f (encPair encSt1 encE) encUnary →
      ComputableInPolyTime (fun q ↦ q.1.1.2.getD (f q) q.1.1.1)
        (encPair encSt1 encE) encUnary := fun f hf ↦
    (ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_lt' hf
        ((ComputableInPolyTime.length_list encUnary).comp hsc))
      ((ComputableInPolyTime.listGetD 0).comp (hsc.prod hf)) hn').of_enc_eq fun q ↦
        congrArg encUnary (by
          dsimp only [Function.comp_apply]
          by_cases h : f q < q.1.1.2.length <;> simp [h, List.getD_eq_getElem?_getD])
  have hp := hgetSc _ he.fst'.fst'
  have hqv := hgetSc _ he.fst'.snd'
  have hcond := hband.comp
    ((ComputableInPolyTime.unary_lt' hp hn').prod (ComputableInPolyTime.unary_lt' hqv hn'))
  have hidx := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hp hn') hqv
  have hold := (ComputableInPolyTime.listGetD (encA := encBits) []).comp (hcur.prod hidx)
  have hzw := polytime_zipWith_and.comp (hold.prod he.snd')
  have hset := polytime_rawNetSet.comp (hcur.prod (hidx.prod hzw))
  refine (hns.prod (ComputableInPolyTime.ite hcond hset hcur)).of_enc_eq
    fun ⟨⟨⟨n, sc⟩, cur⟩, e⟩ ↦ congrArg encSt1 ?_
  dsimp only [applyInnerStep, Function.comp_apply]
  by_cases h : sc.getD e.1.1 n < n ∧ sc.getD e.1.2 n < n
  · have hb : (decide (sc.getD e.1.1 n < n) && decide (sc.getD e.1.2 n < n)) = true :=
      Bool.and_eq_true_iff.2 ⟨decide_eq_true h.1, decide_eq_true h.2⟩
    rw [ite_eq_left h, ite_eq_left hb]
  · have hb : ¬ (decide (sc.getD e.1.1 n < n) && decide (sc.getD e.1.2 n < n)) = true :=
      fun ht ↦ h ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 ht).1,
        of_decide_eq_true (Bool.and_eq_true_iff.1 ht).2⟩
    rw [ite_eq_right h, ite_eq_right hb]

private theorem polytime_applyConstraintNet (tbl : LangProjTable) :
    ComputableInPolyTime
      (fun q : (ℕ × RawNet) × RawConstraint ↦
        (q.1.1, applyConstraintNet q.1.1 tbl q.1.2 q.2))
      (encPair (encPair encUnary encRawNet) encRawConstraint)
      (encPair encUnary encRawNet) := by
  let encE := encPair (encPair encUnary encUnary) encBits
  let encTblE := encPair encBool (encList encE)
  let encSt1 := encPair (encPair encUnary (encList encUnary)) encRawNet
  let encInA := encPair (encPair encUnary encRawNet) encRawConstraint
  have hlen_set_le : ∀ (cur : RawNet) (idx : ℕ) (v : List Bool) (hlt : idx < cur.length),
      v.length ≤ (cur[idx]'hlt).length →
      (encRawNet (cur.set idx v)).length ≤ (encRawNet cur).length := by
    intro cur; induction cur with
    | nil => intro _ _ h; simp at h
    | cons r rs ih =>
      intro idx v hlt hv
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hv
        simp only [List.set_cons_zero, encRawNet, encList_cons, List.length_append,
          length_frame, encBits_apply]; omega
      | succ k =>
        have hk : k < rs.length := Nat.lt_of_succ_lt_succ hlt
        have hih := ih k v hk (by simpa using hv)
        simp only [List.set_cons_succ, encRawNet, encList_cons, List.length_append] at hih ⊢
        omega
  have hpush : ∀ (n : ℕ) (sc : List ℕ) (es : List ((ℕ × ℕ) × List Bool)) (cur : RawNet),
      es.foldl applyInnerStep ((n, sc), cur) =
        ((n, sc), es.foldl (fun s e ↦
          let p := sc.getD e.1.1 n; let qv := sc.getD e.1.2 n
          if p < n ∧ qv < n then
            let idx := p * n + qv
            s.set idx (List.zipWith and (s.getD idx []) e.2) else s) cur) := by
    intro n sc es; induction es with
    | nil => intro _; rfl
    | cons e es ih => intro cur; simp [List.foldl_cons, applyInnerStep, ih]
  have ha1 := ComputableInPolyTime.fst (encPair encUnary encRawNet) encRawConstraint
  have hc := ComputableInPolyTime.snd (encPair encUnary encRawNet) encRawConstraint
  have hrp : ComputableInPolyTime
      (fun q : (ℕ × RawNet) × RawConstraint ↦ (tbl.getD q.2.1 (false, [])).2)
      encInA (encList encE) :=
    (((ComputableInPolyTime.listGetD (encA := encTblE) (false, [])).comp
      ((ComputableInPolyTime.const (encOut := encList encTblE) tbl).prod hc.fst')).snd').of_enc_eq
      fun _ ↦ rfl
  have hinit : ComputableInPolyTime
      (fun q : (ℕ × RawNet) × RawConstraint ↦ ((q.1.1, q.2.2), q.1.2))
      encInA encSt1 :=
    ((ha1.fst'.prod hc.snd').prod ha1.snd').of_enc_eq fun _ ↦ rfl
  have hf := ComputableInPolyTime.foldl_of_bounded_growth hrp hinit polytime_applyInnerStep
    (growth := 0) (fun st e ↦ by
      rcases st with ⟨⟨ns, sc⟩, cur⟩
      dsimp only [applyInnerStep]
      have hcur_le : (encRawNet (if sc.getD e.1.1 ns < ns ∧ sc.getD e.1.2 ns < ns then
          cur.set (sc.getD e.1.1 ns * ns + sc.getD e.1.2 ns)
            (List.zipWith and (cur.getD (sc.getD e.1.1 ns * ns + sc.getD e.1.2 ns) []) e.2)
          else cur)).length ≤ (encRawNet cur).length := by
        split_ifs with h
        · by_cases hi : sc.getD e.1.1 ns * ns + sc.getD e.1.2 ns < cur.length
          · refine hlen_set_le cur _ _ hi ?_
            have hgd : cur.getD (sc.getD e.1.1 ns * ns + sc.getD e.1.2 ns) [] =
                cur[sc.getD e.1.1 ns * ns + sc.getD e.1.2 ns]'hi := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
            rw [hgd, List.length_zipWith]
            exact Nat.min_le_left _ _
          · rw [List.set_eq_of_length_le (not_lt.1 hi)]
        · exact le_rfl
      simp only [encSt1, length_encPair]
      omega)
  refine (ha1.fst'.prod hf.snd').of_enc_eq fun ⟨⟨n, net⟩, c⟩ ↦
    congrArg (encPair encUnary encRawNet) ?_
  dsimp only [Function.comp_apply, applyConstraintNet]
  rw [hpush]

/-- Polynomial-time computability of `stabilizePC m tbl`. -/
theorem polytime_stabilizePC (m : ℕ) {tbl : LangProjTable}
    (htbl : ∀ rp ∈ tbl, ∀ e ∈ rp.2, e.2.length = m * m) :
    ComputableInPolyTime (stabilizePC m tbl) encRawInstance encRawNet := by
  have hn := ComputableInPolyTime.fst encUnary (encList encRawConstraint)
  have hcs := ComputableInPolyTime.snd encUnary (encList encRawConstraint)
  have hlen_wf : ∀ n (net : RawNet), RawNet.WF n m net →
      (encRawNet net).length ≤ (n * n) * (2 * (m * m) + 1) := fun n net hwf ↦
    hwf.1 ▸ length_encList_le encBits net (b := m * m) fun r hr ↦ by
      simp [encBits_apply, hwf.2 r hr]
  have htop : ComputableInPolyTime (fun ri : RawInstance ↦ topRawNet ri.1 m)
      encRawInstance encRawNet := by
    have hr1 := ComputableInPolyTime.fst (encPair (encPair encRawInstance encUnary) encUnary)
      (encPair encUnary encUnary)
    have hr2 := ComputableInPolyTime.snd (encPair (encPair encRawInstance encUnary) encUnary)
      (encPair encUnary encUnary)
    have hpq := hr1.fst'.snd'.decide_eq' hr1.snd'
    have hab := hr2.fst'.decide_eq' hr2.snd'
    have hbody_top : ComputableInPolyTime
        (fun r : ((RawInstance × ℕ) × ℕ) × (ℕ × ℕ) ↦
          if r.1.1.2 = r.1.2 then decide (r.2.1 = r.2.2) else true)
        (encPair (encPair (encPair encRawInstance encUnary) encUnary) (encPair encUnary encUnary))
        encBool :=
      (ComputableInPolyTime.ite hpq hab (ComputableInPolyTime.const true)).of_enc_eq fun r ↦
        congrArg encBool (by by_cases h : r.1.1.2 = r.1.2 <;> simp [h])
    exact polytime_mkRawNet m hn hbody_top
  have hbot : ComputableInPolyTime
      (fun ri : RawInstance ↦ mkRawNet ri.1 m fun _ _ _ _ ↦ false)
      encRawInstance encRawNet :=
    polytime_mkRawNet m hn (ComputableInPolyTime.const false)
  have happly := polytime_applyConstraintNet tbl
  let Bnet : RawInstance → ℕ := fun ri ↦
    2 * ri.1 + (ri.1 * ri.1) * (2 * (m * m) + 1) + 16
  have hBnet_pb : PolyBounded (fun ri : RawInstance ↦ (encRawInstance ri).length) Bnet := by
    have hL := (ComputableInPolyTime.id' (encIn := encRawInstance)).polyBounded_length
    have hn_pb : PolyBounded (fun ri : RawInstance ↦ (encRawInstance ri).length) Prod.fst :=
      hL.mono fun ri ↦ by simpa using length_le_encPair_left encUnary (encList encRawConstraint) ri
    exact (((PolyBounded.const 2).mul hn_pb).add
      ((hn_pb.mul hn_pb).mul (.const (2 * (m * m) + 1)))).add (.const 16)
  have hinit_fold : ComputableInPolyTime
      (fun ri : RawInstance ↦ (ri.1, ri.2.foldl (applyConstraintNet ri.1 tbl) (topRawNet ri.1 m)))
      encRawInstance (encPair encUnary encRawNet) := by
    have hf := ComputableInPolyTime.foldl'
      (hcs : ComputableInPolyTime Prod.snd encRawInstance (encList encRawConstraint))
      (hn.prod htop : ComputableInPolyTime (fun ri ↦ (ri.1, topRawNet ri.1 m))
        encRawInstance (encPair encUnary encRawNet))
      (step := fun (q : ℕ × RawNet) (c : RawConstraint) ↦ (q.1, applyConstraintNet q.1 tbl q.2 c))
      happly (B := Bnet) hBnet_pb
      (fun ri i _ ↦ by
        have hwf_i : ∀ cs : List RawConstraint,
            (cs.foldl (fun (q : ℕ × RawNet) c ↦ (q.1, applyConstraintNet q.1 tbl q.2 c))
              (ri.1, topRawNet ri.1 m)) =
            (ri.1, cs.foldl (applyConstraintNet ri.1 tbl) (topRawNet ri.1 m)) ∧
            RawNet.WF ri.1 m (cs.foldl (applyConstraintNet ri.1 tbl) (topRawNet ri.1 m)) := by
          intro cs; induction cs using List.reverseRecOn with
          | nil => exact ⟨rfl, (mkRawNet_spec ri.1 m _).1⟩
          | append_singleton rs c ih =>
            exact ⟨by simp [List.foldl_append, ih.1],
              by simpa [List.foldl_append] using
                (netEntry_applyConstraintNet (m := m) htbl ih.2 c).1⟩
        obtain ⟨heq, hwf⟩ := hwf_i (ri.2.take i)
        rw [heq]; have hl := hlen_wf ri.1 _ hwf
        simp only [length_encPair, encUnary_apply, List.length_replicate, Bnet]; omega)
    refine hf.of_enc_eq fun ri ↦ congrArg (encPair encUnary encRawNet) ?_
    have hpush : ∀ (cs : List RawConstraint) (cur : RawNet),
        cs.foldl (fun (q : ℕ × RawNet) c ↦ (q.1, applyConstraintNet q.1 tbl q.2 c))
          (ri.1, cur) = (ri.1, cs.foldl (applyConstraintNet ri.1 tbl) cur) := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons c cs ih => intro cur; simp [ih]
    rw [hpush]
  have hinit_poly : ComputableInPolyTime (fun ri : RawInstance ↦ (ri.1, initRawNet m tbl ri))
      encRawInstance (encPair encUnary encRawNet) :=
    (ComputableInPolyTime.ite (polytime_rawHasEmptyRel tbl) (hn.prod hbot) hinit_fold).of_enc_eq
      fun ri ↦ congrArg (encPair encUnary encRawNet)
        (by dsimp [initRawNet]; cases rawHasEmptyRel tbl ri <;> rfl)
  have hcnt := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const (m * m)) (ComputableInPolyTime.unary_mul' hn hn))
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × RawNet) × ℕ ↦ (p.1.1, pcSweep p.1.1 m p.1.2))
      (encPair (encPair encUnary encRawNet) encUnary) (encPair encUnary encRawNet) :=
    ((polytime_pcSweep m).comp (.fst (encPair encUnary encRawNet) encUnary)).of_enc_eq fun _ ↦ rfl
  have hfold := ComputableInPolyTime.foldl' hcnt hinit_poly
    (step := fun (q : ℕ × RawNet) (_ : ℕ) ↦ (q.1, pcSweep q.1 m q.2))
    hstep (B := Bnet) hBnet_pb
    (fun ri i _ ↦ by
      have hwf_init : RawNet.WF ri.1 m (initRawNet m tbl ri) := by
        dsimp [initRawNet]; split_ifs
        · exact (mkRawNet_spec ri.1 m _).1
        · induction ri.2 using List.reverseRecOn with
          | nil => exact (mkRawNet_spec ri.1 m _).1
          | append_singleton rs c ih =>
            simpa [List.foldl_append] using (netEntry_applyConstraintNet (m := m) htbl ih c).1
      have hwf_i : ∀ ls : List ℕ,
          ls.foldl (fun (q : ℕ × RawNet) (_ : ℕ) ↦ (q.1, pcSweep q.1 m q.2))
            (ri.1, initRawNet m tbl ri) =
          (ri.1, ls.foldl (fun s _ ↦ pcSweep ri.1 m s) (initRawNet m tbl ri)) ∧
          RawNet.WF ri.1 m (ls.foldl (fun s _ ↦ pcSweep ri.1 m s) (initRawNet m tbl ri)) := by
        intro ls; induction ls using List.reverseRecOn with
        | nil => exact ⟨rfl, hwf_init⟩
        | append_singleton rs _ ih =>
          exact ⟨by simp [List.foldl_append, ih.1],
            by simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, pcSweep]
               exact (mkRawNet_spec ri.1 m _).1⟩
      obtain ⟨heq, hwf⟩ := hwf_i ((List.range (m * m * (ri.1 * ri.1))).take i)
      change (encPair encUnary encRawNet
        (((List.range (m * m * (ri.1 * ri.1))).take i).foldl
          (fun (q : ℕ × RawNet) (_ : ℕ) ↦ (q.1, pcSweep q.1 m q.2))
          (ri.1, initRawNet m tbl ri))).length ≤ Bnet ri
      rw [heq]; have hl := hlen_wf ri.1 _ hwf
      simp only [length_encPair, encUnary_apply, List.length_replicate, Bnet]; omega)
  refine hfold.snd'.of_enc_eq fun ri ↦ congrArg encRawNet ?_
  have hmul : m * m * (ri.1 * ri.1) = m * m * ri.1 * ri.1 := by ring
  have hpush : ∀ (ls : List ℕ) (cur : RawNet),
      (ls.foldl (fun (q : ℕ × RawNet) (_ : ℕ) ↦ (q.1, pcSweep q.1 m q.2)) (ri.1, cur)).2 =
        ls.foldl (fun s _ ↦ pcSweep ri.1 m s) cur := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons _ ls ih => intro cur; simp [ih]
  dsimp only [stabilizePC, Function.comp_apply]; rw [hmul, ← hpush]

end PathConsistency

end Papers.arxiv_2410_22102
