module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saman Bazargani, Therese Biedl, Prosenjit
   Bose, Anil Maheshwari, Babak Miraftab, "The basis number of 1-planar graphs",
   arXiv:2412.18595, https://arxiv.org/abs/2412.18595. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18595/README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.SymplecticGeneral
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2412_18595.OptimalWitnesses
public import Papers.arxiv_2412_18595.PlanarOperations
public import Papers.arxiv_2412_18595.Subdivision
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subdivided Tutte $8$-Cage (`b ≥ 4`) and $2$-Connected Counterexample

Concrete constructions for `arXiv:2412.18595v1` (*The basis number of 1-planar graphs*, Sections 3
and 4.4) under standard Lean axioms (`OptimalWitnesses` supplies $K_6$ and $K_8 - M$):

* `four_le_basisNumber_symplecticLeviGraph_zmod2`, `tutteFin30Iso`: Tutte $8$-cage `4 ≤ basisNumber`
  on `BlockIncidence.symplecticLeviGraph (ZMod 2)` and `tutteFin30Graph : SimpleGraph (Fin 30)`.
* **Proposition 4.21 (`ml1p.tex` `\label{prop:sub_tutte_b_4}`, L1954–1992)**: `subdividedTutteGraph`
  subdivides $4$ edges via `basisNumber_subdivideEdge`, proving `maxDegree = 3`, `4 ≤ basisNumber`,
  and straight-line `IsOnePlanar` (`exists_subdividedTutte_onePlanar_basisNumber_ge_four`).
* **Corollary 3.4 counterexample (`ml1p.tex` L615–621)**:
  `exists_two_connected_counterexample_replaceSimpleEdge` iterates $C_4$ replacements preserving
  `IsVertexConnected 2` while reducing `basisNumber` below $\max(b(G), 2)$.
-/

public section

namespace Papers.arxiv_2412_18595

open Function SimpleGraph Topology
open scoped Graph LinearAlgebra.Projectivization Sym2 unitInterval

/-! ### 1. Tutte $8$-Cage Lower Bound and Explicit `Fin 30` Model -/

section TutteEightCage

/-- The canonical `30`-vertex Tutte `8`-cage `BlockIncidence.symplecticLeviGraph (ZMod 2)` has
`4 ≤ basisNumber`. -/
theorem four_le_basisNumber_symplecticLeviGraph_zmod2 :
    4 ≤ basisNumber (BlockIncidence.symplecticLeviGraph (ZMod 2)) := by
  classical
  have hreg : (BlockIncidence.symplecticLeviGraph (ZMod 2)).IsRegularOfDegree 3 := by
    simpa [ZMod.card 2] using BlockIncidence.isRegularOfDegree_symplecticLeviGraph (ZMod 2)
  exact four_le_basisNumber_of_isRegularOfDegree_three_of_eight_le_egirth hreg
    (BlockIncidence.eight_le_egirth_symplecticLeviGraph (ZMod 2))

private def tutteVec (i : Fin 15) (k : Fin 4) : ZMod 2 :=
  if (((i.1 + 1) >>> (3 - k.1)) &&& 1) == 1 then 1 else 0

private lemma tutteVec_ne_zero (i : Fin 15) : tutteVec i ≠ 0 := fun h ↦ by
  have hex : ∀ j : Fin 15, tutteVec j 0 ≠ 0 ∨ tutteVec j 1 ≠ 0 ∨
      tutteVec j 2 ≠ 0 ∨ tutteVec j 3 ≠ 0 := by decide
  rcases hex i with hk | hk | hk | hk <;> exact hk (congrFun h _)

private lemma tutteVec_injective : Injective tutteVec := by
  have hinj : ∀ i j : Fin 15,
      tutteVec i 0 = tutteVec j 0 → tutteVec i 1 = tutteVec j 1 →
      tutteVec i 2 = tutteVec j 2 → tutteVec i 3 = tutteVec j 3 → i = j := by decide
  exact fun i j h ↦ hinj i j (congrFun h 0) (congrFun h 1) (congrFun h 2) (congrFun h 3)

private noncomputable def tuttePoint (i : Fin 15) : ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
  Projectivization.mk (ZMod 2) (tutteVec i) (tutteVec_ne_zero i)

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_units_val_eq_one (u : (ZMod 2)ˣ) : (u : ZMod 2) = 1 :=
  (zmod2_eq_zero_or_one (u : ZMod 2)).resolve_left u.ne_zero

private lemma tuttePoint_injective : Injective tuttePoint := by
  intro i j h
  rw [tuttePoint, tuttePoint, Projectivization.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have hu1 := zmod2_units_val_eq_one u
  apply tutteVec_injective
  ext k
  have hk := congrFun hu k
  simpa [Units.smul_def, hu1] using hk.symm

private noncomputable def tuttePointEquiv : Fin 15 ≃ ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
  Equiv.ofBijective tuttePoint ((Fintype.bijective_iff_injective_and_card tuttePoint).mpr
    ⟨tuttePoint_injective, by
      rw [Fintype.card_fin, BlockIncidence.card_projectivization_fin4, ZMod.card 2]; norm_num⟩)

private def tutteLineGen (j : Fin 15) : Fin 15 × Fin 15 :=
  match j.1 with
  | 0 => (0, 1) | 1 => (0, 3) | 2 => (0, 5) | 3 => (1, 7) | 4 => (1, 8)
  | 5 => (2, 11) | 6 => (2, 12) | 7 => (3, 7) | 8 => (3, 8) | 9 => (4, 9)
  | 10 => (4, 10) | 11 => (5, 7) | 12 => (5, 8) | 13 => (6, 9) | _ => (6, 10)

private lemma tutteLineGen_ne (j : Fin 15) : (tutteLineGen j).1 ≠ (tutteLineGen j).2 := by
  revert j; decide

private lemma tutteLineGen_isotropic (j : Fin 15) :
    BlockIncidence.symplecticForm4 (ZMod 2)
      (tutteVec (tutteLineGen j).1) (tutteVec (tutteLineGen j).2) = 0 := by
  rw [BlockIncidence.symplecticForm4_apply]
  revert j; decide

private noncomputable def tutteLine (j : Fin 15) : BlockIncidence.SymplecticLine (ZMod 2) :=
  let a := (tutteLineGen j).1
  let b := (tutteLineGen j).2
  ⟨Submodule.span (ZMod 2) ({tutteVec a, tutteVec b} : Set (Fin 4 → ZMod 2)), by
    have hli : LinearIndependent (ZMod 2) ![tutteVec a, tutteVec b] := by
      rw [LinearIndependent.pair_iff]
      intro c d hcd
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one d with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · simp only [zero_smul, one_smul, zero_add] at hcd; exact (tutteVec_ne_zero b hcd).elim
      · simp only [zero_smul, one_smul, add_zero] at hcd; exact (tutteVec_ne_zero a hcd).elim
      · refine (tutteLineGen_ne j (tutteVec_injective ?_)).elim
        ext k
        have hk := congrFun hcd k
        simp only [one_smul, Pi.add_apply, Pi.zero_apply] at hk
        exact CharTwo.add_eq_zero.mp hk
    have hspan : Submodule.span (ZMod 2) ({tutteVec a, tutteVec b} : Set (Fin 4 → ZMod 2)) =
        Submodule.span (ZMod 2) (Set.range ![tutteVec a, tutteVec b]) := by
      congr 1; ext x; simp [or_comm]
    refine ⟨?_, ?_⟩
    · rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
    · intro x hx y hy
      rw [Submodule.mem_span_pair] at hx hy
      rcases hx with ⟨c₁, d₁, rfl⟩
      rcases hy with ⟨c₂, d₂, rfl⟩
      have hab : BlockIncidence.symplecticForm4 (ZMod 2) (tutteVec a) (tutteVec b) = 0 :=
        tutteLineGen_isotropic j
      have hba : BlockIncidence.symplecticForm4 (ZMod 2) (tutteVec b) (tutteVec a) = 0 := by
        rw [BlockIncidence.symplecticForm4_skew, hab, neg_zero]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        BlockIncidence.symplecticForm4_self, hab, hba, mul_zero, add_zero]⟩

private def tutteIncBool (p l : Fin 15) : Bool :=
  let a := (tutteLineGen l).1
  let b := (tutteLineGen l).2
  (p == a) || (p == b) || ((p.1 + 1) == ((a.1 + 1) ^^^ (b.1 + 1)))

private lemma tutteIncBool_iff_span (p l : Fin 15) :
    tutteIncBool p l = true ↔
      (p = (tutteLineGen l).1 ∨ p = (tutteLineGen l).2 ∨
        tutteVec (tutteLineGen l).1 + tutteVec (tutteLineGen l).2 = tutteVec p) := by
  have hxor : ∀ p l : Fin 15,
      ((p.1 + 1) == (((tutteLineGen l).1.1 + 1) ^^^ ((tutteLineGen l).2.1 + 1))) = true ↔
        (tutteVec (tutteLineGen l).1 0 + tutteVec (tutteLineGen l).2 0 = tutteVec p 0 ∧
         tutteVec (tutteLineGen l).1 1 + tutteVec (tutteLineGen l).2 1 = tutteVec p 1 ∧
         tutteVec (tutteLineGen l).1 2 + tutteVec (tutteLineGen l).2 2 = tutteVec p 2 ∧
         tutteVec (tutteLineGen l).1 3 + tutteVec (tutteLineGen l).2 3 = tutteVec p 3) := by
    decide
  simp only [tutteIncBool, Bool.or_eq_true, beq_iff_eq, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  rw [← beq_iff_eq]
  refine (hxor p l).trans ?_
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    ext k; fin_cases k <;> [exact h0; exact h1; exact h2; exact h3]
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩

private lemma tutteVec_mem_tutteLine_iff (p l : Fin 15) :
    tutteVec p ∈ (tutteLine l).1 ↔ tutteIncBool p l = true := by
  rw [tutteIncBool_iff_span, tutteLine, Submodule.mem_span_pair]
  let a := (tutteLineGen l).1
  let b := (tutteLineGen l).2
  change (∃ c d : ZMod 2, c • tutteVec a + d • tutteVec b = tutteVec p) ↔
    p = a ∨ p = b ∨ tutteVec a + tutteVec b = tutteVec p
  constructor
  · rintro ⟨c, d, hcd⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one d with rfl | rfl
    · simp only [zero_smul, zero_add] at hcd
      exact (tutteVec_ne_zero p hcd.symm).elim
    · simp only [zero_smul, one_smul, zero_add] at hcd
      exact Or.inr (Or.inl (tutteVec_injective hcd.symm))
    · simp only [one_smul, zero_smul, add_zero] at hcd
      exact Or.inl (tutteVec_injective hcd.symm)
    · simp only [one_smul] at hcd
      exact Or.inr (Or.inr hcd)
  · rintro (rfl | rfl | hsum)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simpa using hsum⟩

private lemma tutteLine_injective : Injective tutteLine := by
  have hsep : ∀ l₁ l₂ : Fin 15, (∀ p : Fin 15, tutteIncBool p l₁ = tutteIncBool p l₂) →
      l₁ = l₂ := by decide
  intro l₁ l₂ h
  refine hsep l₁ l₂ fun p ↦ Bool.eq_iff_iff.mpr ?_
  rw [← tutteVec_mem_tutteLine_iff, ← tutteVec_mem_tutteLine_iff, h]

private noncomputable def tutteLineEquiv : Fin 15 ≃ BlockIncidence.SymplecticLine (ZMod 2) :=
  Equiv.ofBijective tutteLine ((Fintype.bijective_iff_injective_and_card tutteLine).mpr
    ⟨tutteLine_injective, by
      rw [Fintype.card_fin, BlockIncidence.card_symplecticLine, ZMod.card 2]; norm_num⟩)

/-- Decidable adjacency function on `Fin 30` for the Tutte $8$-cage (`0..14` points, `15..29`
lines). -/
@[expose] def tutteFin30Adj (i j : Fin 30) : Bool :=
  let lineGen : List (ℕ × ℕ) := [(0, 1), (0, 3), (0, 5), (1, 7), (1, 8), (2, 11), (2, 12),
    (3, 7), (3, 8), (4, 9), (4, 10), (5, 7), (5, 8), (6, 9), (6, 10)]
  let inc : ℕ → ℕ → Bool := fun p l ↦
    let ab := lineGen.getD l (0, 0)
    (p == ab.1) || (p == ab.2) || ((p + 1) == ((ab.1 + 1) ^^^ (ab.2 + 1)))
  if i.1 < 15 then (if 15 ≤ j.1 then inc i.1 (j.1 - 15) else false)
  else (if j.1 < 15 then inc j.1 (i.1 - 15) else false)

private lemma tutteFin30Adj_eq_incBool (p l : Fin 15) :
    tutteFin30Adj ⟨p.1, by omega⟩ ⟨l.1 + 15, by omega⟩ = tutteIncBool p l := by
  revert p l; decide

private lemma tutteFin30Adj_symm (i j : Fin 30) :
    tutteFin30Adj i j = tutteFin30Adj j i := by
  revert i j; decide

private lemma tutteFin30Adj_irrefl (i : Fin 30) : tutteFin30Adj i i = false := by
  revert i; decide

/-- Explicit computable `Fin 30` model of the Tutte $8$-cage (`0..14` points, `15..29` lines). -/
def tutteFin30Graph : SimpleGraph (Fin 30) where
  Adj i j := tutteFin30Adj i j = true
  symm := ⟨fun i j h ↦ by rwa [tutteFin30Adj_symm j i]⟩
  loopless := ⟨fun i h ↦ Bool.false_ne_true ((tutteFin30Adj_irrefl i).symm.trans h)⟩

/-- Computable `DecidableRel` instance for `tutteFin30Graph.Adj`. -/
instance instDecidableRelTutteFin30GraphAdj : DecidableRel tutteFin30Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (tutteFin30Adj i j = true))

private lemma tutteFin30Graph_adj_iff (i j : Fin 30) :
    tutteFin30Graph.Adj i j ↔ tutteFin30Adj i j = true := Iff.rfl

private noncomputable def tutteFin30VertEquiv :
    Fin 30 ≃ ℙ (ZMod 2) (Fin 4 → ZMod 2) ⊕ BlockIncidence.SymplecticLine (ZMod 2) where
  toFun i :=
    if h : i.1 < 15 then Sum.inl (tuttePointEquiv ⟨i.1, h⟩)
    else Sum.inr (tutteLineEquiv ⟨i.1 - 15, by omega⟩)
  invFun
    | .inl p => ⟨(tuttePointEquiv.symm p).1, by have := (tuttePointEquiv.symm p).2; omega⟩
    | .inr U => ⟨(tutteLineEquiv.symm U).1 + 15, by have := (tutteLineEquiv.symm U).2; omega⟩
  left_inv i := by
    by_cases h : i.1 < 15
    · simp [h]
    · ext
      simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      omega
  right_inv
    | .inl p => by
      have hp := (tuttePointEquiv.symm p).2
      simp [hp]
    | .inr U => by
      have hU : ¬ ((tutteLineEquiv.symm U).1 + 15 < 15) := by omega
      simp [hU]

/-- Explicit graph isomorphism identifying `tutteFin30Graph` on `Fin 30` with the canonical Tutte
$8$-cage `BlockIncidence.symplecticLeviGraph (ZMod 2)`. -/
noncomputable def tutteFin30Iso :
    tutteFin30Graph ≃g BlockIncidence.symplecticLeviGraph (ZMod 2) where
  toEquiv := tutteFin30VertEquiv
  map_rel_iff' := fun {i j} ↦ by
    dsimp only [tutteFin30VertEquiv, Equiv.coe_fn_mk]
    rw [tutteFin30Graph_adj_iff]
    by_cases hi : i.1 < 15 <;> by_cases hj : j.1 < 15
    · simp only [hi, hj, ↓reduceDIte]
      have hL : ¬ (BlockIncidence.symplecticLeviGraph (ZMod 2)).Adj
          (Sum.inl (tuttePointEquiv ⟨i.1, hi⟩)) (Sum.inl (tuttePointEquiv ⟨j.1, hj⟩)) :=
        BlockIncidence.not_symplecticLeviGraph_adj_inl_inl
      have hR : tutteFin30Adj i j = false := by
        unfold tutteFin30Adj
        have hj' : ¬ 15 ≤ j.1 := by omega
        simp [hi, hj']
      simp [hL, hR]
    · have hj_eq : (⟨j.1 - 15 + 15, by omega⟩ : Fin 30) = j :=
        Fin.ext (Nat.sub_add_cancel (by omega))
      have hi_eq : (⟨i.1, by omega⟩ : Fin 30) = i := rfl
      have hadj : tutteFin30Adj i j = tutteIncBool ⟨i.1, hi⟩ ⟨j.1 - 15, by omega⟩ := by
        have h := tutteFin30Adj_eq_incBool ⟨i.1, hi⟩ ⟨j.1 - 15, by omega⟩
        rwa [hj_eq, hi_eq] at h
      simp only [hi, hj, ↓reduceDIte, BlockIncidence.symplecticLeviGraph_adj_inl_inr, hadj]
      change tuttePoint ⟨i.1, hi⟩ ∈
          BlockIncidence.symplecticWBlocks (ZMod 2) (tutteLine ⟨j.1 - 15, _⟩) ↔ _
      rw [tuttePoint, BlockIncidence.mk_mem_symplecticWBlocks_iff (tutteVec_ne_zero _),
        tutteVec_mem_tutteLine_iff]
    · have hi_eq : (⟨i.1 - 15 + 15, by omega⟩ : Fin 30) = i :=
        Fin.ext (Nat.sub_add_cancel (by omega))
      have hj_eq : (⟨j.1, by omega⟩ : Fin 30) = j := rfl
      have hadj : tutteFin30Adj i j = tutteIncBool ⟨j.1, hj⟩ ⟨i.1 - 15, by omega⟩ := by
        rw [tutteFin30Adj_symm]
        have h := tutteFin30Adj_eq_incBool ⟨j.1, hj⟩ ⟨i.1 - 15, by omega⟩
        rwa [hi_eq, hj_eq] at h
      simp only [hi, hj, ↓reduceDIte, BlockIncidence.symplecticLeviGraph_adj_inr_inl, hadj]
      change tuttePoint ⟨j.1, hj⟩ ∈
          BlockIncidence.symplecticWBlocks (ZMod 2) (tutteLine ⟨i.1 - 15, _⟩) ↔ _
      rw [tuttePoint, BlockIncidence.mk_mem_symplecticWBlocks_iff (tutteVec_ne_zero _),
        tutteVec_mem_tutteLine_iff]
    · simp only [hi, hj, ↓reduceDIte]
      have hL : ¬ (BlockIncidence.symplecticLeviGraph (ZMod 2)).Adj
          (Sum.inr (tutteLineEquiv ⟨i.1 - 15, by omega⟩))
          (Sum.inr (tutteLineEquiv ⟨j.1 - 15, by omega⟩)) :=
        BlockIncidence.not_symplecticLeviGraph_adj_inr_inr
      have hR : tutteFin30Adj i j = false := by
        unfold tutteFin30Adj
        simp [hi, hj]
      simp [hL, hR]

/-- `4 ≤ basisNumber tutteFin30Graph` transferred from `symplecticLeviGraph (ZMod 2)`. -/
theorem four_le_basisNumber_tutteFin30Graph : 4 ≤ basisNumber tutteFin30Graph := by
  rw [basisNumber_congr tutteFin30Iso]
  exact four_le_basisNumber_symplecticLeviGraph_zmod2

end TutteEightCage

/-! ### 2. Proposition 4.21: $4$-Edge Subdivided Tutte $8$-Cage (`34` Vertices, `b ≥ 4`) -/

section SubdividedTutte

private def finSuccSumEquiv (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit where
  toFun k := if h : k.1 < n then Sum.inl ⟨k.1, h⟩ else Sum.inr ()
  invFun
    | .inl i => ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    | .inr () => ⟨n, Nat.lt_succ_self n⟩
  left_inv k := by
    by_cases h : k.1 < n
    · simp [h]
    · have hk : k.1 = n := by omega
      ext; simp [hk]
  right_inv
    | .inl i => by simp [i.2]
    | .inr () => by simp

private abbrev subdivideFinEdge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    SimpleGraph (Fin (n + 1)) :=
  (G.subdivideEdge s(u, v)).comap (finSuccSumEquiv n)

private instance instDecidableRelSubdivideFinEdge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u v : Fin n) : DecidableRel (subdivideFinEdge G u v).Adj := by
  intro x y
  change Decidable ((G.subdivideEdge s(u, v)).Adj (finSuccSumEquiv n x) (finSuccSumEquiv n y))
  cases finSuccSumEquiv n x with
  | inl a =>
    cases finSuccSumEquiv n y with
    | inl b =>
      exact decidable_of_iff (G.Adj a b ∧ s(a, b) ≠ s(u, v))
        (G.subdivideEdge_adj_inl_inl s(u, v) a b).symm
    | inr u₀ =>
      cases u₀
      exact decidable_of_iff (a = u ∨ a = v)
        ((G.subdivideEdge_adj_inl_inr s(u, v) a ()).trans Sym2.mem_iff).symm
  | inr u₀ =>
    cases u₀
    cases finSuccSumEquiv n y with
    | inl b =>
      exact decidable_of_iff (b = u ∨ b = v)
        ((G.subdivideEdge_adj_inr_inl s(u, v) () b).trans Sym2.mem_iff).symm
    | inr u₁ => cases u₁; exact isFalse (G.subdivideEdge_adj_inr_inr s(u, v) () ())

private def subdivideFinEdgeIso {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    subdivideFinEdge G u v ≃g G.subdivideEdge s(u, v) where
  toEquiv := finSuccSumEquiv n
  map_rel_iff' := Iff.rfl

private lemma basisNumber_subdivideFinEdge {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (huv : G.Adj u v) : basisNumber (subdivideFinEdge G u v) = basisNumber G := by
  rw [basisNumber_congr (subdivideFinEdgeIso G u v), basisNumber_subdivideEdge huv]

private abbrev tutteSub31 : SimpleGraph (Fin 31) := subdivideFinEdge tutteFin30Graph 3 16
private abbrev tutteSub32 : SimpleGraph (Fin 32) := subdivideFinEdge tutteSub31 4 24
private abbrev tutteSub33 : SimpleGraph (Fin 33) := subdivideFinEdge tutteSub32 5 26

/-- Decidable adjacency function on `Fin 34` for `subdividedTutteGraph`. -/
@[expose] def tutteSub34Adj (i j : Fin 34) : Bool :=
  let nbrs : List (List ℕ) :=
    [[15, 16, 17], [15, 18, 19], [15, 20, 21], [22, 23, 30], [16, 25, 31],
     [17, 27, 32], [17, 28, 29], [18, 22, 26], [23, 27, 33], [18, 24, 28],
     [19, 25, 29], [20, 22, 29], [21, 23, 28], [21, 25, 26], [20, 24, 27],
     [0, 1, 2], [0, 4, 30], [0, 5, 6], [1, 7, 9], [1, 10, 33],
     [2, 11, 14], [2, 12, 13], [3, 7, 11], [3, 8, 12], [9, 14, 31],
     [4, 10, 13], [7, 13, 32], [5, 8, 14], [6, 9, 12], [6, 10, 11],
     [3, 16], [4, 24], [5, 26], [8, 19]]
  j.1 ∈ nbrs.getD i.1 []

private lemma tutteSub34Adj_symm (i j : Fin 34) :
    tutteSub34Adj i j = tutteSub34Adj j i := by
  revert i j; decide

private lemma tutteSub34Adj_irrefl (i : Fin 34) : tutteSub34Adj i i = false := by
  revert i; decide

/-- The $34$-vertex simple graph obtained from the Tutte $8$-cage (`tutteFin30Graph`) by
subdividing the $4$ edges `{3, 16}`, `{4, 24}`, `{5, 26}`, and `{8, 19}` once each. -/
def subdividedTutteGraph : SimpleGraph (Fin 34) where
  Adj i j := tutteSub34Adj i j = true
  symm := ⟨fun i j h ↦ by rwa [tutteSub34Adj_symm j i]⟩
  loopless := ⟨fun i h ↦ Bool.false_ne_true ((tutteSub34Adj_irrefl i).symm.trans h)⟩

/-- Computable `DecidableRel` instance for `subdividedTutteGraph.Adj`. -/
instance instDecidableRelSubdividedTutteGraphAdj : DecidableRel subdividedTutteGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (tutteSub34Adj i j = true))

private lemma subdividedTutteGraph_adj_iff (i j : Fin 34) :
    subdividedTutteGraph.Adj i j ↔ tutteSub34Adj i j = true := Iff.rfl

private def subdividedTutteGraphIso :
    subdividedTutteGraph ≃g subdivideFinEdge tutteSub33 8 19 where
  toEquiv := Equiv.refl (Fin 34)
  map_rel_iff' := fun {i j} ↦ by
    change (subdivideFinEdge tutteSub33 8 19).Adj i j ↔ tutteSub34Adj i j = true
    revert i j; decide

/-- Subdividing the $4$ doubly-crossed edges of the Tutte $8$-cage preserves its basis number:
`basisNumber subdividedTutteGraph = basisNumber (BlockIncidence.symplecticLeviGraph (ZMod 2))`. -/
theorem basisNumber_subdividedTutteGraph :
    basisNumber subdividedTutteGraph =
      basisNumber (BlockIncidence.symplecticLeviGraph (ZMod 2)) := by
  have h1 : tutteFin30Graph.Adj 3 16 := by decide
  have h2 : tutteSub31.Adj 4 24 := by decide
  have h3 : tutteSub32.Adj 5 26 := by decide
  have h4 : tutteSub33.Adj 8 19 := by decide
  rw [basisNumber_congr subdividedTutteGraphIso, basisNumber_subdivideFinEdge h4,
    basisNumber_subdivideFinEdge h3, basisNumber_subdivideFinEdge h2,
    basisNumber_subdivideFinEdge h1, basisNumber_congr tutteFin30Iso]

/-- Lower bound `4 ≤ basisNumber subdividedTutteGraph` on the $4$-edge subdivided Tutte $8$-cage. -/
theorem four_le_basisNumber_subdividedTutteGraph : 4 ≤ basisNumber subdividedTutteGraph := by
  rw [basisNumber_subdividedTutteGraph]
  exact four_le_basisNumber_symplecticLeviGraph_zmod2

/-- `subdividedTutteGraph` has maximum degree $3$ (`30` cubic vertices and $4$ degree-$2$
subdivision vertices). -/
theorem maxDegree_subdividedTutteGraph : subdividedTutteGraph.maxDegree = 3 := by
  have hdeg_eq : ∀ v : Fin 34, subdividedTutteGraph.degree v =
      (Finset.univ.filter fun j : Fin 34 ↦ tutteSub34Adj v j = true).card := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext j; simp [SimpleGraph.mem_neighborFinset, subdividedTutteGraph_adj_iff]
  have hle_deg : ∀ v : Fin 34,
      (Finset.univ.filter fun j : Fin 34 ↦ tutteSub34Adj v j = true).card ≤ 3 := by decide
  have hdeg0 :
      (Finset.univ.filter fun j : Fin 34 ↦ tutteSub34Adj 0 j = true).card = 3 := by decide
  obtain ⟨v, hv⟩ := subdividedTutteGraph.exists_maximal_degree_vertex
  have hle : subdividedTutteGraph.maxDegree ≤ 3 := by rw [hv, hdeg_eq]; exact hle_deg v
  have hge : 3 ≤ subdividedTutteGraph.maxDegree := by
    have h0 := subdividedTutteGraph.degree_le_maxDegree 0
    rwa [hdeg_eq, hdeg0] at h0
  omega

private def tutteSub34Coords (i : Fin 34) : ℤ × ℤ :=
  ([(-4600, 6000), (-5200, -5800), (-1600, 200), (4800, -4800), (4600, -3000),
    (-600, 3800), (-3400, 5800), (-2600, -4000), (5000, 2600), (200, -2800),
    (-5800, -6000), (-3000, -2400), (1200, -2000), (-2800, -4600), (-1400, 4600),
    (-2800, 3000), (6000, 5200), (5800, 5200), (-2400, -2000), (5600, -5800),
    (-1600, 800), (400, -3600), (-3600, -5600), (2600, -3800), (800, -600),
    (5400, -5600), (2000, -4000), (200, 3400), (-1400, 1800), (-5000, 400),
    (5073, -2488), (2050, -1398), (1154, -1482), (5205, -350)] : List (ℤ × ℤ)).getD i.1 (0, 0)

private lemma valid_tutteSub34Coords :
    validOnePlaneIntCoords 34 tutteSub34Adj tutteSub34Coords = true := by decide

/-- `subdividedTutteGraph` admits an explicit straight-line `IsOnePlaneDrawing`. -/
theorem exists_straightLine_isOnePlaneDrawing_subdividedTutteGraph :
    ∃ ν : Fin 34 → ℂ,
      IsOnePlaneDrawing subdividedTutteGraph ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
  ⟨fun i ↦ intPoint (tutteSub34Coords i),
    isOnePlaneDrawing_segment_of_equiv_fin (Equiv.refl (Fin 34)) tutteSub34Adj tutteSub34Coords
      (fun u v huv ↦ ⟨(subdividedTutteGraph_adj_iff u v).mp huv,
        (subdividedTutteGraph_adj_iff v u).mp huv.symm⟩)
      valid_tutteSub34Coords⟩

/-- `subdividedTutteGraph` is $1$-planar. -/
theorem isOnePlanar_subdividedTutteGraph : IsOnePlanar subdividedTutteGraph := by
  obtain ⟨ν, hD⟩ := exists_straightLine_isOnePlaneDrawing_subdividedTutteGraph
  exact hD.isOnePlanar

/-- Existence of a $34$-vertex $1$-planar simple graph of maximum degree $3$ (a $4$-edge
subdivision of the Tutte $8$-cage) with `4 ≤ basisNumber G`. -/
theorem exists_subdividedTutte_onePlanar_basisNumber_ge_four :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = 34 ∧ G.maxDegree = 3 ∧ IsOnePlanar G ∧ 4 ≤ basisNumber G :=
  ⟨Fin 34, inferInstance, inferInstance, subdividedTutteGraph, inferInstance,
    Fintype.card_fin 34, maxDegree_subdividedTutteGraph, isOnePlanar_subdividedTutteGraph,
    four_le_basisNumber_subdividedTutteGraph⟩

/-- `Nat.card` version of `exists_subdividedTutte_onePlanar_basisNumber_ge_four`. -/
theorem exists_subdividedTutte_natCard_onePlanar_basisNumber_ge_four :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Nat.card W = 34 ∧ G.maxDegree = 3 ∧ IsOnePlanar G ∧ 4 ≤ basisNumber G :=
  ⟨Fin 34, inferInstance, inferInstance, subdividedTutteGraph, inferInstance,
    Nat.card_fin 34, maxDegree_subdividedTutteGraph, isOnePlanar_subdividedTutteGraph,
    four_le_basisNumber_subdividedTutteGraph⟩

end SubdividedTutte

/-! ### 3. $2$-Connected Counterexample to Universal Equality in Corollary 3.4 -/

section TwoConnectedCounterexample

private def tutteHamOrder (i : Fin 30) : Fin 30 :=
  ([0, 15, 1, 18, 7, 22, 3, 16, 4, 25, 10, 19, 8, 23, 12,
    28, 9, 24, 14, 27, 5, 26, 13, 21, 2, 20, 11, 29, 6, 17] : List (Fin 30)).getD i.1 0

private def tutteHamInv (v : Fin 30) : Fin 30 :=
  ([0, 2, 24, 6, 8, 20, 28, 4, 12, 16, 10, 26, 14, 22, 18,
    1, 7, 29, 3, 11, 25, 23, 5, 13, 17, 9, 21, 19, 15, 27] : List (Fin 30)).getD v.1 0

private lemma tutteHam_left_inv (i : Fin 30) : tutteHamInv (tutteHamOrder i) = i := by
  revert i; decide

private lemma tutteHam_right_inv (v : Fin 30) : tutteHamOrder (tutteHamInv v) = v := by
  revert v; decide

private lemma tutteHam_step_adj (i : Fin 30) :
    tutteFin30Graph.Adj (tutteHamOrder i)
      (tutteHamOrder ⟨(i.1 + 1) % 30, Nat.mod_lt _ (by omega)⟩) := by
  revert i; decide

private lemma reachable_along_ham {s : Set (Fin 30)} :
    ∀ (d : ℕ) (a : ℕ) (ha : ∀ t ≤ d, tutteHamOrder ⟨(a + t) % 30, Nat.mod_lt _ (by omega)⟩ ∉ s),
      (tutteFin30Graph.induce sᶜ).Reachable
        ⟨tutteHamOrder ⟨a % 30, Nat.mod_lt _ (by omega)⟩, by simpa using ha 0 (Nat.zero_le d)⟩
        ⟨tutteHamOrder ⟨(a + d) % 30, Nat.mod_lt _ (by omega)⟩, ha d le_rfl⟩
  | 0, a, ha => by simp
  | d + 1, a, ha => by
    have hprev := reachable_along_ham d a (fun t ht ↦ ha t (Nat.le_succ_of_le ht))
    let idx₁ : Fin 30 := ⟨(a + d) % 30, Nat.mod_lt _ (by omega)⟩
    let idx₂ : Fin 30 := ⟨(idx₁.1 + 1) % 30, Nat.mod_lt _ (by omega)⟩
    have hmod : (idx₁.1 + 1) % 30 = (a + (d + 1)) % 30 := by
      dsimp [idx₁]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hidx₂ : idx₂ = ⟨(a + (d + 1)) % 30, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
    have hadj_step : tutteFin30Graph.Adj (tutteHamOrder idx₁)
        (tutteHamOrder ⟨(a + (d + 1)) % 30, Nat.mod_lt _ (by omega)⟩) := by
      have h0 := tutteHam_step_adj idx₁
      exact hidx₂ ▸ h0
    have hadj : (tutteFin30Graph.induce sᶜ).Adj
        ⟨tutteHamOrder idx₁, ha d (Nat.le_succ d)⟩
        ⟨tutteHamOrder ⟨(a + (d + 1)) % 30, Nat.mod_lt _ (by omega)⟩, ha (d + 1) le_rfl⟩ :=
      hadj_step
    exact hprev.trans hadj.reachable

/-- `tutteFin30Graph` is $2$-vertex-connected. -/
theorem isVertexConnected_two_tutteFin30Graph : tutteFin30Graph.IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by norm_num [ENat.card_eq_coe_fintype_card], fun {s} hs ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
  let iu := tutteHamInv u
  let iv := tutteHamInv v
  have hiu_mod : (⟨iu.1 % 30, Nat.mod_lt _ (by omega)⟩ : Fin 30) = iu :=
    Fin.ext (Nat.mod_eq_of_lt iu.2)
  have hiv_mod : (⟨iv.1 % 30, Nat.mod_lt _ (by omega)⟩ : Fin 30) = iv :=
    Fin.ext (Nat.mod_eq_of_lt iv.2)
  have hu_eq : tutteHamOrder ⟨iu.1 % 30, Nat.mod_lt _ (by omega)⟩ = u := by
    rw [hiu_mod]; exact tutteHam_right_inv u
  let d₁ : ℕ := (iv.1 + 30 - iu.1) % 30
  let d₂ : ℕ := (iu.1 + 30 - iv.1) % 30
  have hd₁_end : (⟨(iu.1 + d₁) % 30, Nat.mod_lt _ (by omega)⟩ : Fin 30) = iv :=
    Fin.ext (by dsimp [d₁]; omega)
  have hd₂_end : (⟨(iv.1 + d₂) % 30, Nat.mod_lt _ (by omega)⟩ : Fin 30) = iu :=
    Fin.ext (by dsimp [d₂]; omega)
  by_cases h1 : ∀ t ≤ d₁, tutteHamOrder ⟨(iu.1 + t) % 30, Nat.mod_lt _ (by omega)⟩ ∉ s
  · have hr := reachable_along_ham d₁ iu.1 h1
    have hend : tutteHamOrder ⟨(iu.1 + d₁) % 30, Nat.mod_lt _ (by omega)⟩ = v := by
      rw [hd₁_end]; exact tutteHam_right_inv v
    convert hr using 1
    · exact Subtype.ext hu_eq.symm
    · exact Subtype.ext hend.symm
  · push Not at h1
    obtain ⟨t₁, ht₁_le, ht₁_mem⟩ := h1
    have ht₁_pos : 0 < t₁ := by
      by_contra h0; obtain rfl : t₁ = 0 := by omega
      rw [Nat.add_zero, hiu_mod, tutteHam_right_inv] at ht₁_mem
      exact hu ht₁_mem
    have ht₁_lt : t₁ < d₁ := by
      by_contra hge; obtain rfl : t₁ = d₁ := by omega
      rw [hd₁_end, tutteHam_right_inv] at ht₁_mem
      exact hv ht₁_mem
    have h2 : ∀ t ≤ d₂, tutteHamOrder ⟨(iv.1 + t) % 30, Nat.mod_lt _ (by omega)⟩ ∉ s := by
      intro t ht hmem
      have hsame : tutteHamOrder ⟨(iv.1 + t) % 30, Nat.mod_lt _ (by omega)⟩ =
          tutteHamOrder ⟨(iu.1 + t₁) % 30, Nat.mod_lt _ (by omega)⟩ := hsub hmem ht₁_mem
      have hidx := congrArg Fin.val (congrArg tutteHamInv hsame)
      rw [tutteHam_left_inv, tutteHam_left_inv] at hidx
      dsimp [d₁, d₂] at *; omega
    have hr := (reachable_along_ham d₂ iv.1 h2).symm
    have hstart : tutteHamOrder ⟨(iv.1 + d₂) % 30, Nat.mod_lt _ (by omega)⟩ = u := by
      rw [hd₂_end]; exact tutteHam_right_inv u
    have hfin : tutteHamOrder ⟨iv.1 % 30, Nat.mod_lt _ (by omega)⟩ = v := by
      rw [hiv_mod]; exact tutteHam_right_inv v
    convert hr using 1
    · exact Subtype.ext hstart.symm
    · exact Subtype.ext hfin.symm

/-- The canonical Tutte $8$-cage `BlockIncidence.symplecticLeviGraph (ZMod 2)` is
$2$-vertex-connected. -/
theorem isVertexConnected_two_symplecticLeviGraph_zmod2 :
    (BlockIncidence.symplecticLeviGraph (ZMod 2)).IsVertexConnected 2 :=
  (tutteFin30Iso.isVertexConnected_iff).mpr isVertexConnected_two_tutteFin30Graph

/-- The $4$-cycle `SimpleGraph.cycleGraph 4` is $2$-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph4 : (SimpleGraph.cycleGraph 4).IsVertexConnected 2 := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by norm_num [ENat.card_eq_coe_fintype_card], fun {s} hs ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
  rcases eq_or_ne u v with rfl | huv
  · exact .rfl
  · by_cases h_adj : (SimpleGraph.cycleGraph 4).Adj u v
    · exact SimpleGraph.Adj.reachable h_adj
    · let m₁ : Fin 4 := u + 1; let m₂ : Fin 4 := u + 3
      have hm_ne : m₁ ≠ m₂ := (by decide : ∀ a : Fin 4, a + 1 ≠ a + 3) u
      have hadj₁ : (SimpleGraph.cycleGraph 4).Adj u m₁ ∧ (SimpleGraph.cycleGraph 4).Adj m₁ v :=
        (by decide : ∀ a b : Fin 4, a ≠ b → ¬ (SimpleGraph.cycleGraph 4).Adj a b →
          (SimpleGraph.cycleGraph 4).Adj a (a + 1) ∧ (SimpleGraph.cycleGraph 4).Adj (a + 1) b)
          u v huv h_adj
      have hadj₂ : (SimpleGraph.cycleGraph 4).Adj u m₂ ∧ (SimpleGraph.cycleGraph 4).Adj m₂ v :=
        (by decide : ∀ a b : Fin 4, a ≠ b → ¬ (SimpleGraph.cycleGraph 4).Adj a b →
          (SimpleGraph.cycleGraph 4).Adj a (a + 3) ∧ (SimpleGraph.cycleGraph 4).Adj (a + 3) b)
          u v huv h_adj
      by_cases hm₁s : m₁ ∈ s
      · have hm₂s : m₂ ∉ s := fun hm₂ ↦ hm_ne (hsub hm₁s hm₂)
        exact (SimpleGraph.Adj.reachable (G := (SimpleGraph.cycleGraph 4).induce sᶜ)
          (u := ⟨u, hu⟩) (v := ⟨m₂, hm₂s⟩) hadj₂.1).trans (SimpleGraph.Adj.reachable hadj₂.2)
      · exact (SimpleGraph.Adj.reachable (G := (SimpleGraph.cycleGraph 4).induce sᶜ)
          (u := ⟨u, hu⟩) (v := ⟨m₁, hm₁s⟩) hadj₁.1).trans (SimpleGraph.Adj.reachable hadj₁.2)

private lemma replaceSimpleEdge_cycleGraph4_inr_adj {V : Type*} (G : SimpleGraph V)
    (u v : V) (z : {w : Fin 4 // w ≠ 0 ∧ w ≠ 2}) (x : V) :
    (replaceSimpleEdge G u v (SimpleGraph.cycleGraph 4) 0 2).Adj (Sum.inr z) (Sum.inl x) ↔
      x = u ∨ x = v := by
  have hz_cases : z.1 = 1 ∨ z.1 = 3 := by
    rcases z with ⟨w, hw0, hw2⟩
    fin_cases w <;> [exact (hw0 rfl).elim; exact Or.inl rfl; exact (hw2 rfl).elim; exact Or.inr rfl]
  constructor
  · rintro ⟨_, ⟨a, b, ha, _, _, _⟩ | ⟨a, b, ha, hb, hab⟩⟩
    · exact (Sum.inl_ne_inr ha.symm).elim
    · have ha_eq : a = z.1 := by
        by_cases ha0 : a = 0
        · rw [ha0, replaceEmbedRight_left] at ha; exact (Sum.inl_ne_inr ha).elim
        · by_cases ha2 : a = 2
          · rw [ha2, replaceEmbedRight_right u v (by decide)] at ha
            exact (Sum.inl_ne_inr ha).elim
          · rw [replaceEmbedRight_of_ne u v ha0 ha2] at ha
            exact congrArg Subtype.val (Sum.inr.inj ha)
      have hb02 : b = 0 ∨ b = 2 := by
        subst ha_eq
        rcases hz_cases with hz1 | hz3
        · exact (by decide : ∀ q : Fin 4, (SimpleGraph.cycleGraph 4).Adj 1 q → q = 0 ∨ q = 2)
            b (hz1 ▸ hab)
        · exact (by decide : ∀ q : Fin 4, (SimpleGraph.cycleGraph 4).Adj 3 q → q = 0 ∨ q = 2)
            b (hz3 ▸ hab)
      rcases hb02 with rfl | rfl
      · rw [replaceEmbedRight_left] at hb
        exact Or.inl (Sum.inl.inj hb).symm
      · rw [replaceEmbedRight_right u v (by decide)] at hb
        exact Or.inr (Sum.inl.inj hb).symm
  · rintro (hx | hx)
    · refine ⟨Sum.inr_ne_inl, Or.inr ⟨z.1, 0, replaceEmbedRight_of_ne u v z.2.1 z.2.2,
        by rw [hx, replaceEmbedRight_left], ?_⟩⟩
      rcases hz_cases with hz1 | hz3 <;> [rw [hz1]; rw [hz3]] <;> decide
    · refine ⟨Sum.inr_ne_inl, Or.inr ⟨z.1, 2, replaceEmbedRight_of_ne u v z.2.1 z.2.2,
        by rw [hx, replaceEmbedRight_right u v (by decide)], ?_⟩⟩
      rcases hz_cases with hz1 | hz3 <;> [rw [hz1]; rw [hz3]] <;> decide

private lemma isVertexConnected_two_replaceSimpleEdge_cycleGraph4 {V : Type*} {G : SimpleGraph V}
    {u v : V} (hconn : G.IsVertexConnected 2) (huv : G.Adj u v) :
    (replaceSimpleEdge G u v (SimpleGraph.cycleGraph 4) 0 2).IsVertexConnected 2 := by
  let M := replaceSimpleEdge G u v (SimpleGraph.cycleGraph 4) 0 2
  rw [SimpleGraph.isVertexConnected_iff] at hconn ⊢
  obtain ⟨hcardV, hpreV⟩ := hconn
  have hcardM : (2 : ℕ∞) + 1 ≤ ENat.card (V ⊕ {w : Fin 4 // w ≠ 0 ∧ w ≠ 2}) :=
    hcardV.trans (ENat.card_le_card_of_injective Sum.inl_injective)
  refine ⟨hcardM, fun {s} hs x y ↦ ?_⟩
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
  let s₀ : Set V := Sum.inl ⁻¹' s
  have hs₀ : s₀.encard < 2 := by
    have hinj : Set.InjOn (Sum.inl : V → V ⊕ {w : Fin 4 // w ≠ 0 ∧ w ≠ 2}) s₀ :=
      fun _ _ _ _ h ↦ Sum.inl.inj h
    have hcard_eq : s₀.encard = (Sum.inl '' s₀).encard := (Set.InjOn.encard_image hinj).symm
    have himg : (Sum.inl : V → V ⊕ {w : Fin 4 // w ≠ 0 ∧ w ≠ 2}) '' s₀ ⊆ s :=
      Set.image_preimage_subset _ _
    exact (hcard_eq ▸ Set.encard_mono himg).trans_lt hs
  let z₁ : {w : Fin 4 // w ≠ 0 ∧ w ≠ 2} := ⟨1, by decide⟩
  let z₃ : {w : Fin 4 // w ≠ 0 ∧ w ≠ 2} := ⟨3, by decide⟩
  have hz_ne : (Sum.inr z₁ : V ⊕ _) ≠ Sum.inr z₃ := fun h ↦ by
    have := congrArg Subtype.val (Sum.inr.inj h); dsimp [z₁, z₃] at this; omega
  have hlift_edge : ∀ {a b : V}, G.Adj a b → (ha : Sum.inl a ∉ s) → (hb : Sum.inl b ∉ s) →
      (M.induce sᶜ).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl b, hb⟩ := by
    intro a b hab ha hb
    by_cases heq : s(a, b) = s(u, v)
    · have hex_z : ∃ z : {w : Fin 4 // w ≠ 0 ∧ w ≠ 2}, (Sum.inr z : V ⊕ _) ∉ s := by
        by_cases hz1 : (Sum.inr z₁ : V ⊕ _) ∈ s
        · exact ⟨z₃, fun hz3 ↦ hz_ne (hsub hz1 hz3)⟩
        · exact ⟨z₁, hz1⟩
      obtain ⟨z, hz⟩ := hex_z
      have ha_z : M.Adj (Sum.inl a) (Sum.inr z) := by
        rw [SimpleGraph.adj_comm, replaceSimpleEdge_cycleGraph4_inr_adj G u v z a]
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact Or.inl rfl; exact Or.inr rfl]
      have hb_z : M.Adj (Sum.inr z) (Sum.inl b) := by
        rw [replaceSimpleEdge_cycleGraph4_inr_adj G u v z b]
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact Or.inr rfl; exact Or.inl rfl]
      exact (SimpleGraph.Adj.reachable (G := M.induce sᶜ) (u := ⟨Sum.inl a, ha⟩)
        (v := ⟨Sum.inr z, hz⟩) ha_z).trans (SimpleGraph.Adj.reachable hb_z)
    · have hadjM : M.Adj (Sum.inl a) (Sum.inl b) :=
        ⟨fun h ↦ hab.ne (Sum.inl.inj h), Or.inl ⟨a, b, rfl, rfl, heq, hab⟩⟩
      exact SimpleGraph.Adj.reachable (G := M.induce sᶜ) hadjM
  have hlift_inl : ∀ (a b : V) (ha : Sum.inl a ∉ s) (hb : Sum.inl b ∉ s),
      (M.induce sᶜ).Reachable ⟨Sum.inl a, ha⟩ ⟨Sum.inl b, hb⟩ := by
    intro a b ha hb
    obtain ⟨w⟩ := hpreV hs₀ ⟨a, ha⟩ ⟨b, hb⟩
    have hwalk : ∀ {p q : ↥s₀ᶜ} (wk : (G.induce s₀ᶜ).Walk p q),
        (M.induce sᶜ).Reachable ⟨Sum.inl p.1, p.2⟩ ⟨Sum.inl q.1, q.2⟩ := by
      intro p q wk
      induction wk with
      | nil => exact .rfl
      | @cons p' q' _ hpq _ ih => exact (hlift_edge hpq p'.2 q'.2).trans ih
    exact hwalk w
  have hto_inl : ∀ w : ↥sᶜ, ∃ (a : V) (ha : Sum.inl a ∉ s),
      (M.induce sᶜ).Reachable w ⟨Sum.inl a, ha⟩ := by
    rintro ⟨a | z, hw⟩
    · exact ⟨a, hw, .rfl⟩
    · by_cases hu_s : (Sum.inl u : V ⊕ _) ∈ s
      · have hv_s : (Sum.inl v : V ⊕ _) ∉ s := fun hv' ↦
          huv.ne (Sum.inl.inj (hsub hu_s hv'))
        have hadj : M.Adj (Sum.inr z) (Sum.inl v) :=
          (replaceSimpleEdge_cycleGraph4_inr_adj G u v z v).mpr (Or.inr rfl)
        exact ⟨v, hv_s, SimpleGraph.Adj.reachable (G := M.induce sᶜ) hadj⟩
      · have hadj : M.Adj (Sum.inr z) (Sum.inl u) :=
          (replaceSimpleEdge_cycleGraph4_inr_adj G u v z u).mpr (Or.inl rfl)
        exact ⟨u, hu_s, SimpleGraph.Adj.reachable (G := M.induce sᶜ) hadj⟩
  obtain ⟨ax, hax, hrx⟩ := hto_inl x
  obtain ⟨ay, hay, hry⟩ := hto_inl y
  exact (hrx.trans (hlift_inl ax ay hax hay)).trans hry.symm

private def partialC4 {V : Type*} [Fintype V] (M : SimpleGraph V)
    [DecidableRel M.Adj] (done : Finset M.edgeFinset) : SimpleGraph (V ⊕ (↥done × Bool)) where
  Adj
    | .inl a, .inl b =>
        M.Adj a b ∧ ∀ h : s(a, b) ∈ M.edgeFinset, (⟨s(a, b), h⟩ : M.edgeFinset) ∉ done
    | .inl a, .inr (e, _) => a ∈ e.1.1
    | .inr (e, _), .inl b => b ∈ e.1.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | ⟨e, _⟩) (b | ⟨e', _⟩) h
    · refine ⟨h.1.symm, fun hba hmem ↦ ?_⟩
      have hab : s(a, b) ∈ M.edgeFinset := by rwa [Sym2.eq_swap]
      have hconv : (⟨s(a, b), hab⟩ : M.edgeFinset) = ⟨s(b, a), hba⟩ := Subtype.ext Sym2.eq_swap
      exact h.2 hab (hconv ▸ hmem)
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | ⟨e, _⟩) h
    · exact h.1.ne rfl
    · exact h⟩

private def allEdgesC4 {V : Type*} [Fintype V] (M : SimpleGraph V)
    [DecidableRel M.Adj] : SimpleGraph (V ⊕ (M.edgeFinset × Bool)) where
  Adj
    | .inl _, .inl _ => False
    | .inl a, .inr (e, _) => a ∈ e.1
    | .inr (e, _), .inl b => b ∈ e.1
    | .inr _, .inr _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

private def partialC4EmptyIso {V : Type*} [Fintype V] (M : SimpleGraph V)
    [DecidableRel M.Adj] : partialC4 M ∅ ≃g M where
  toEquiv :=
    { toFun
        | .inl a => a
        | .inr (e, _) => (Finset.notMem_empty e.1 e.2).elim
      invFun := Sum.inl
      left_inv
        | .inl _ => rfl
        | .inr (e, _) => (Finset.notMem_empty e.1 e.2).elim
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with a | ⟨e, _⟩
    · rcases y with b | ⟨e', _⟩
      · simp [partialC4]
      · exact (Finset.notMem_empty e'.1 e'.2).elim
    · exact (Finset.notMem_empty e.1 e.2).elim

private def partialC4UnivIso {V : Type*} [Fintype V] (M : SimpleGraph V)
    [DecidableRel M.Adj] : partialC4 M Finset.univ ≃g allEdgesC4 M where
  toEquiv :=
    { toFun
        | .inl a => Sum.inl a
        | .inr (e, b) => Sum.inr (e.1, b)
      invFun
        | .inl a => Sum.inl a
        | .inr (e, b) => Sum.inr (⟨e, Finset.mem_univ e⟩, b)
      left_inv := by rintro (a | ⟨⟨e, _⟩, b⟩) <;> rfl
      right_inv := by rintro (a | ⟨e, b⟩) <;> rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with a | ⟨e, b⟩ <;> rcases y with c | ⟨e', b'⟩
    · simp only [Equiv.coe_fn_mk, allEdgesC4, partialC4, Finset.mem_univ, not_true_eq_false,
        false_iff, not_and]
      intro hM
      exact fun h ↦ h (M.mem_edgeFinset.mpr hM)
    · rfl
    · rfl
    · rfl

private def partialC4InsertIso {V : Type*} [Fintype V] [DecidableEq V] (M : SimpleGraph V)
    [DecidableRel M.Adj] {done : Finset M.edgeFinset} {e₀ : M.edgeFinset} (he₀ : e₀ ∉ done)
    {u v : V} (huv_eq : e₀.1 = s(u, v)) :
    partialC4 M (insert e₀ done) ≃g
      replaceSimpleEdge (partialC4 M done) (Sum.inl u) (Sum.inl v)
        (SimpleGraph.cycleGraph 4) 0 2 := by
  let z₁ : {w : Fin 4 // w ≠ 0 ∧ w ≠ 2} := ⟨1, by decide⟩
  let z₃ : {w : Fin 4 // w ≠ 0 ∧ w ≠ 2} := ⟨3, by decide⟩
  let eqv : (V ⊕ (↥(insert e₀ done) × Bool)) ≃
      ((V ⊕ (↥done × Bool)) ⊕ {w : Fin 4 // w ≠ 0 ∧ w ≠ 2}) :=
    { toFun
        | .inl a => Sum.inl (Sum.inl a)
        | .inr (⟨e, he⟩, b) =>
            if h : e = e₀ then Sum.inr (if b then z₃ else z₁)
            else Sum.inl (Sum.inr (⟨e, (Finset.mem_insert.mp he).resolve_left h⟩, b))
      invFun
        | .inl (.inl a) => Sum.inl a
        | .inl (.inr (⟨e, he⟩, b)) => Sum.inr (⟨e, Finset.mem_insert_of_mem he⟩, b)
        | .inr z => Sum.inr (⟨e₀, Finset.mem_insert_self e₀ done⟩, decide (z.1 = 3))
      left_inv := by
        rintro (a | ⟨⟨e, he⟩, b⟩)
        · rfl
        · by_cases h : e = e₀
          · subst h; cases b <;> simp [z₁, z₃]
          · simp [h]
      right_inv := by
        rintro ((a | ⟨⟨e, he⟩, b⟩) | ⟨w, hw0, hw2⟩)
        · rfl
        · have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ he)
          simp [hne]
        · fin_cases w
          · exact (hw0 rfl).elim
          · simp [z₁, z₃]
          · exact (hw2 rfl).elim
          · simp [z₁, z₃] }
  have h_inl : ∀ {r : Fin 4} {y : V ⊕ (↥done × Bool)},
      replaceEmbedRight (Sum.inl u) (Sum.inl v) 0 2 r = Sum.inl y → r = 0 ∨ r = 2 := by
    intro r _ hr
    fin_cases r <;> first | exact Or.inl rfl | exact Or.inr rfl |
      (rw [replaceEmbedRight_of_ne _ _ (by decide) (by decide)] at hr
       exact (Sum.inl_ne_inr hr.symm).elim)
  have h_not_inr : ∀ {r : Fin 4} {y : ↥done × Bool},
      replaceEmbedRight (Sum.inl u) (Sum.inl v) 0 2 r ≠ Sum.inl (Sum.inr y) := fun {r y} hr ↦ by
    rcases h_inl hr with rfl | rfl
    · rw [replaceEmbedRight_left] at hr; exact Sum.inl_ne_inr (Sum.inl.inj hr)
    · rw [replaceEmbedRight_right _ _ (by decide)] at hr; exact Sum.inl_ne_inr (Sum.inl.inj hr)
  refine { toEquiv := eqv, map_rel_iff' := fun {x y} ↦ ?_ }
  rcases x with a | ⟨⟨e, he⟩, b⟩ <;> rcases y with c | ⟨⟨e', he'⟩, b'⟩
  · simp only [eqv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨_, ⟨x₁, y₁, hx₁, hy₁, hne_uv, hadj⟩ | ⟨p, q, hp, hq, hpq⟩⟩
      · cases hx₁; cases hy₁
        obtain ⟨hac, hnot⟩ := (show (partialC4 M done).Adj (Sum.inl a) (Sum.inl c) from hadj)
        refine ⟨hac, fun hac_mem hins ↦ ?_⟩
        rcases Finset.mem_insert.mp hins with hEq | hmem
        · apply hne_uv
          have hs : s(a, c) = s(u, v) := (congrArg Subtype.val hEq).trans huv_eq
          exact congrArg (Sym2.map Sum.inl) hs
        · exact hnot hac_mem hmem
      · exfalso
        rcases h_inl hp with rfl | rfl <;> rcases h_inl hq with rfl | rfl <;>
          first | exact hpq.ne rfl | exact absurd hpq (by decide)
    · rintro ⟨hac, hnot_ins⟩
      have hne_uv : s(a, c) ≠ s(u, v) := fun hs ↦
        hnot_ins (M.mem_edgeFinset.mpr hac) ((Subtype.ext (hs.trans huv_eq.symm) :
          (⟨s(a, c), M.mem_edgeFinset.mpr hac⟩ : M.edgeFinset) = e₀) ▸
            Finset.mem_insert_self e₀ done)
      refine ⟨fun h ↦ hac.ne (Sum.inl.inj (Sum.inl.inj h)),
        Or.inl ⟨Sum.inl a, Sum.inl c, rfl, rfl,
          fun hEq ↦ hne_uv (Sym2.map.injective (Sum.inl_injective (β := ↥done × Bool)) hEq),
          hac, fun h hmem ↦ hnot_ins h (Finset.mem_insert_of_mem hmem)⟩⟩
  · by_cases h' : e' = e₀
    · subst h'
      simp only [eqv, Equiv.coe_fn_mk, ↓reduceDIte]
      rw [SimpleGraph.adj_comm,
        replaceSimpleEdge_cycleGraph4_inr_adj (partialC4 M done)
          (Sum.inl u) (Sum.inl v) _ (Sum.inl a)]
      change (Sum.inl a = Sum.inl u ∨ Sum.inl a = Sum.inl v) ↔ a ∈ e'.1
      rw [huv_eq, Sym2.mem_iff, Sum.inl.injEq, Sum.inl.injEq]
    · simp only [eqv, Equiv.coe_fn_mk, h', ↓reduceDIte]
      constructor
      · rintro ⟨_, ⟨x₁, y₁, hx₁, hy₁, _, hadj⟩ | ⟨_, q, _, hq, _⟩⟩
        · cases hx₁; cases hy₁; exact hadj
        · exact (h_not_inr hq).elim
      · intro hmem
        refine ⟨Sum.inl_injective.ne Sum.inl_ne_inr, Or.inl ⟨Sum.inl a,
          Sum.inr (⟨e', (Finset.mem_insert.mp he').resolve_left h'⟩, b'), rfl, rfl,
          fun hEq ↦ ?_, hmem⟩⟩
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact Sum.inr_ne_inl h2
  · by_cases h : e = e₀
    · subst h
      simp only [eqv, Equiv.coe_fn_mk, ↓reduceDIte]
      rw [replaceSimpleEdge_cycleGraph4_inr_adj (partialC4 M done)
        (Sum.inl u) (Sum.inl v) _ (Sum.inl c)]
      change (Sum.inl c = Sum.inl u ∨ Sum.inl c = Sum.inl v) ↔ c ∈ e.1
      rw [huv_eq, Sym2.mem_iff, Sum.inl.injEq, Sum.inl.injEq]
    · simp only [eqv, Equiv.coe_fn_mk, h, ↓reduceDIte]
      constructor
      · rintro ⟨_, ⟨x₁, y₁, hx₁, hy₁, _, hadj⟩ | ⟨p, _, hp, _, _⟩⟩
        · cases hx₁; cases hy₁; exact hadj
        · exact (h_not_inr hp).elim
      · intro hmem
        refine ⟨Sum.inl_injective.ne Sum.inr_ne_inl, Or.inl
          ⟨Sum.inr (⟨e, (Finset.mem_insert.mp he).resolve_left h⟩, b), Sum.inl c, rfl, rfl,
            fun hEq ↦ ?_, hmem⟩⟩
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inr_ne_inl h1
  · change _ ↔ False
    rw [iff_false]
    rintro ⟨_, ⟨x₁, y₁, hx₁, hy₁, _, hadj⟩ | ⟨p, q, hp, hq, hpq⟩⟩
    · by_cases h : e = e₀
      · simp only [eqv, Equiv.coe_fn_mk, h, ↓reduceDIte] at hx₁; exact Sum.inr_ne_inl hx₁
      · by_cases h' : e' = e₀
        · simp only [eqv, Equiv.coe_fn_mk, h', ↓reduceDIte] at hy₁; exact Sum.inr_ne_inl hy₁
        · simp only [eqv, Equiv.coe_fn_mk, h, h', ↓reduceDIte, Sum.inl.injEq] at hx₁ hy₁
          subst hx₁; subst hy₁; exact hadj
    · have hp_inr : ∀ {r : Fin 4} {er : M.edgeFinset} {her : er ∈ insert e₀ done} {br : Bool},
          replaceEmbedRight (Sum.inl u : V ⊕ (↥done × Bool)) (Sum.inl v) 0 2 r =
            eqv (Sum.inr (⟨er, her⟩, br)) → r = 1 ∨ r = 3 := by
        intro r er _ _ hr
        by_cases hr0 : r = 0
        · rw [hr0, replaceEmbedRight_left] at hr
          by_cases heq : er = e₀ <;>
            simp only [eqv, Equiv.coe_fn_mk, heq, ↓reduceDIte, Sum.inl.injEq] at hr <;>
            exact (Sum.inl_ne_inr hr).elim
        · by_cases hr2 : r = 2
          · rw [hr2, replaceEmbedRight_right _ _ (by decide)] at hr
            by_cases heq : er = e₀ <;>
              simp only [eqv, Equiv.coe_fn_mk, heq, ↓reduceDIte, Sum.inl.injEq] at hr <;>
              exact (Sum.inl_ne_inr hr).elim
          · fin_cases r <;> first | exact (hr0 rfl).elim | exact Or.inl rfl |
              exact (hr2 rfl).elim | exact Or.inr rfl
      rcases hp_inr hp with rfl | rfl <;> rcases hp_inr hq with rfl | rfl <;> revert hpq <;> decide

private instance instDecidableRelAllEdgesC4 {V : Type*} [Fintype V] [DecidableEq V]
    (_M : SimpleGraph V) [DecidableRel _M.Adj] : DecidableRel (allEdgesC4 _M).Adj := by
  rintro (a | ⟨e, _⟩) (b | ⟨e', _⟩)
  · exact isFalse not_false
  · exact inferInstanceAs (Decidable (a ∈ e'.1))
  · exact inferInstanceAs (Decidable (b ∈ e.1))
  · exact isFalse not_false

private lemma allEdgesC4_edge_form {V : Type*} [Fintype V] [DecidableEq V] {M : SimpleGraph V}
    [DecidableRel M.Adj] (d : (allEdgesC4 M).edgeFinset) :
    ∃ (v : V) (e : M.edgeFinset) (b : Bool),
      v ∈ e.1 ∧ d.1 = s(Sum.inl v, Sum.inr (e, b)) := by
  rcases d with ⟨d₀, hd₀⟩
  have hadj := (allEdgesC4 M).mem_edgeFinset.mp hd₀
  induction d₀ using Sym2.ind with | _ x y =>
  rcases x with v | ⟨e, b⟩ <;> rcases y with w | ⟨e', b'⟩
  · exact False.elim hadj
  · exact ⟨v, e', b', hadj, rfl⟩
  · exact ⟨w, e, b, hadj, Sym2.eq_swap⟩
  · exact False.elim hadj

private lemma allEdgesC4_incident_inr_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : SimpleGraph V} [DecidableRel M.Adj] (e : M.edgeFinset) (b : Bool) {u v : V}
    (huv : e.1 = s(u, v)) :
    let d₁ : (allEdgesC4 M).edgeFinset :=
      ⟨s(Sum.inl u, Sum.inr (e, b)),
        (allEdgesC4 M).mem_edgeFinset.mpr (by change u ∈ e.1; rw [huv]; exact Sym2.mem_mk_left u v)⟩
    let d₂ : (allEdgesC4 M).edgeFinset :=
      ⟨s(Sum.inl v, Sum.inr (e, b)),
        (allEdgesC4 M).mem_edgeFinset.mpr
          (by change v ∈ e.1; rw [huv]; exact Sym2.mem_mk_right u v)⟩
    d₁ ≠ d₂ ∧ (Finset.univ.filter fun d : (allEdgesC4 M).edgeFinset ↦
      (Sum.inr (e, b) : V ⊕ _) ∈ d.1) = {d₁, d₂} := by
  intro d₁ d₂
  have hu_ne_v : u ≠ v := by have hm := M.mem_edgeFinset.mp e.2; rw [huv] at hm; exact hm.ne
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hu_ne_v (Sum.inl.inj h1)
    · exact Sum.inl_ne_inr h1
  · ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    obtain ⟨w, e', b', hw, hdeq⟩ := allEdgesC4_edge_form d
    constructor
    · intro hmem
      rw [hdeq, Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · exact (Sum.inr_ne_inl h1).elim
      · rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨rfl, rfl⟩
        rw [huv, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact Or.inl (Subtype.ext hdeq)
        · exact Or.inr (Subtype.ext hdeq)
    · rintro (rfl | rfl) <;> exact Sym2.mem_mk_right _ _

private lemma allEdgesC4_incident_inl_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : SimpleGraph V} [DecidableRel M.Adj] (v : V) :
    (Finset.univ.filter fun d : (allEdgesC4 M).edgeFinset ↦ (Sum.inl v : V ⊕ _) ∈ d.1) =
      Finset.image (fun p : (Finset.univ.filter fun e : M.edgeFinset ↦ v ∈ e.1) × Bool ↦
        ⟨s(Sum.inl v, Sum.inr (p.1.1, p.2)),
          (allEdgesC4 M).mem_edgeFinset.mpr (Finset.mem_filter.mp p.1.2).2⟩) Finset.univ := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  obtain ⟨w, e, b, hw, hdeq⟩ := allEdgesC4_edge_form d
  constructor
  · intro hmem
    rw [hdeq, Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · cases Sum.inl.inj h1
      exact ⟨(⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩, b), Subtype.ext hdeq.symm⟩
    · exact (Sum.inl_ne_inr h2).elim
  · rintro ⟨⟨⟨_, _⟩, _⟩, rfl⟩
    exact Sym2.mem_mk_left _ _

private lemma sum_allEdgesC4_incident_inl {V : Type*} [Fintype V] [DecidableEq V]
    {M : SimpleGraph V} [DecidableRel M.Adj] (v : V)
    (f : (allEdgesC4 M).edgeFinset → ZMod 2) (g : M.edgeFinset → Bool → ZMod 2)
    (hfg : ∀ (e : M.edgeFinset) (b : Bool) (hv : v ∈ e.1),
      f ⟨s(Sum.inl v, Sum.inr (e, b)), (allEdgesC4 M).mem_edgeFinset.mpr hv⟩ = g e b) :
    (allEdgesC4 M).modTwoBoundary f (Sum.inl v) =
      ∑ e ∈ Finset.univ.filter (fun e : M.edgeFinset ↦ v ∈ e.1), (g e false + g e true) := by
  rw [SimpleGraph.modTwoBoundary_apply, ← Finset.sum_filter, allEdgesC4_incident_inl_eq v,
    Finset.sum_image]
  · rw [Fintype.sum_prod_type]
    have hsub : (∑ x ∈ (Finset.univ.filter fun e : M.edgeFinset ↦ v ∈ e.1).attach,
        ∑ y : Bool, f ⟨s(Sum.inl v, Sum.inr (x.1, y)),
          (allEdgesC4 M).mem_edgeFinset.mpr (Finset.mem_filter.mp x.2).2⟩) =
        ∑ x ∈ (Finset.univ.filter fun e : M.edgeFinset ↦ v ∈ e.1).attach,
          (g x.1 false + g x.1 true) :=
      Finset.sum_congr rfl fun e _ ↦ by
        rw [Fintype.sum_bool, add_comm, hfg e.1 false (Finset.mem_filter.mp e.2).2,
          hfg e.1 true (Finset.mem_filter.mp e.2).2]
    exact hsub.trans (Finset.sum_attach (Finset.univ.filter fun e : M.edgeFinset ↦ v ∈ e.1)
      (fun e ↦ g e false + g e true))
  · intro p₁ _ p₂ _ hEq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hEq) with ⟨_, h2⟩ | ⟨h1, _⟩
    · rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨he, hb⟩
      exact Prod.ext (Subtype.ext he) hb
    · exact (Sum.inl_ne_inr h1).elim

private lemma basisNumber_allEdgesC4_le {V : Type*} [Fintype V]
    (M : SimpleGraph V) [DecidableRel M.Adj] :
    basisNumber (allEdgesC4 M) ≤ 1 + (basisNumber M + 1) / 2 := by
  classical
  obtain ⟨B, hB⟩ := exists_isKBasis_basisNumber M
  let k := basisNumber M
  let Be : M.edgeFinset → Finset M.cycleSpace := fun e ↦ B.filter fun c ↦ c.1 e ≠ 0
  have hBe_le : ∀ e : M.edgeFinset, (Be e).card ≤ k := fun e ↦ hB.2 e
  let enumBe : ∀ e : M.edgeFinset, Fin (Be e).card ≃ ↥(Be e) :=
    fun e ↦ (Fintype.equivFinOfCardEq (by simp)).symm
  let useFalse : M.edgeFinset → M.cycleSpace → Bool := fun e c ↦
    if hc : c ∈ Be e then decide (((enumBe e).symm ⟨c, hc⟩).1 < (Be e).card / 2) else false
  let edgePair : (allEdgesC4 M).edgeFinset → M.edgeFinset × Bool := fun d ↦
    let h := allEdgesC4_edge_form d
    (h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  have hedgePair_eq : ∀ (v : V) (e : M.edgeFinset) (b : Bool) (hv : v ∈ e.1),
      edgePair ⟨s(Sum.inl v, Sum.inr (e, b)), (allEdgesC4 M).mem_edgeFinset.mpr hv⟩ = (e, b) := by
    intro v e b hv
    let d : (allEdgesC4 M).edgeFinset := ⟨s(Sum.inl v, Sum.inr (e, b)),
      (allEdgesC4 M).mem_edgeFinset.mpr hv⟩
    have hspec := (allEdgesC4_edge_form d).choose_spec.choose_spec.choose_spec
    rcases Sym2.eq_iff.mp hspec.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact (Sum.inr.inj h2).symm
    · exact (Sum.inl_ne_inr h1).elim
  let c4 : M.edgeFinset → (allEdgesC4 M).cycleSpace := fun e ↦
    ⟨fun d ↦ if (edgePair d).1 = e then 1 else 0, by
      rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
      ext x; rw [Pi.zero_apply]
      rcases x with v | ⟨e', b'⟩
      · rw [sum_allEdgesC4_incident_inl v _ (fun e₁ _ ↦ if e₁ = e then (1 : ZMod 2) else 0)
            (fun e₁ b hv₁ ↦ by rw [hedgePair_eq v e₁ b hv₁])]
        exact Finset.sum_eq_zero fun e₁ _ ↦ by
          by_cases hEq : e₁ = e <;> simp [hEq, CharTwo.add_self_eq_zero]
      · rcases e' with ⟨s₀, hs₀⟩
        induction s₀ using Sym2.ind with | _ u w =>
        obtain ⟨hne_d, hfilt⟩ := allEdgesC4_incident_inr_eq ⟨s(u, w), hs₀⟩ b' rfl
        have hu' := hedgePair_eq u ⟨s(u, w), hs₀⟩ b' (Sym2.mem_mk_left u w)
        have hw' := hedgePair_eq w ⟨s(u, w), hs₀⟩ b' (Sym2.mem_mk_right u w)
        rw [SimpleGraph.modTwoBoundary_apply, ← Finset.sum_filter, hfilt, Finset.sum_pair hne_d,
          hu', hw']
        by_cases hEq : (⟨s(u, w), hs₀⟩ : M.edgeFinset) = e <;>
          simp [hEq, CharTwo.add_self_eq_zero]⟩
  let liftCycle : M.cycleSpace → (allEdgesC4 M).cycleSpace := fun c ↦
    ⟨fun d ↦
      let eb := edgePair d
      if c.1 eb.1 ≠ 0 ∧ (eb.2 == !(useFalse eb.1 c)) = true then 1 else 0, by
      rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
      ext x; rw [Pi.zero_apply]
      rcases x with v | ⟨e', b'⟩
      · rw [sum_allEdgesC4_incident_inl v _ (fun e₁ b ↦
              if c.1 e₁ ≠ 0 ∧ (b == !(useFalse e₁ c)) = true then (1 : ZMod 2) else 0)
            (fun e₁ b hv₁ ↦ by dsimp only; rw [hedgePair_eq v e₁ b hv₁])]
        have hsum_eq :
            (∑ e₁ ∈ Finset.univ.filter (fun e : M.edgeFinset ↦ v ∈ e.1),
              ((if c.1 e₁ ≠ 0 ∧ (false == !(useFalse e₁ c)) = true then (1 : ZMod 2) else 0) +
               (if c.1 e₁ ≠ 0 ∧ (true == !(useFalse e₁ c)) = true then (1 : ZMod 2) else 0))) =
              M.modTwoBoundary c.1 v := by
          rw [SimpleGraph.modTwoBoundary_apply, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
          by_cases hc0 : c.1 e₁ = 0
          · simp [hc0]
          · have hc1 : c.1 e₁ = 1 := by
              revert hc0; generalize c.1 e₁ = z; intro hz
              fin_cases z <;> [exact (hz rfl).elim; rfl]
            cases useFalse e₁ c <;> simp [hc1]
        rw [hsum_eq, (SimpleGraph.mem_cycleSpace_iff_modTwoBoundary c.1).mp c.2, Pi.zero_apply]
      · rcases e' with ⟨s₀, hs₀⟩
        induction s₀ using Sym2.ind with | _ u w =>
        obtain ⟨hne_d, hfilt⟩ := allEdgesC4_incident_inr_eq ⟨s(u, w), hs₀⟩ b' rfl
        have hu' := hedgePair_eq u ⟨s(u, w), hs₀⟩ b' (Sym2.mem_mk_left u w)
        have hw' := hedgePair_eq w ⟨s(u, w), hs₀⟩ b' (Sym2.mem_mk_right u w)
        rw [SimpleGraph.modTwoBoundary_apply, ← Finset.sum_filter, hfilt, Finset.sum_pair hne_d]
        dsimp only
        rw [hu', hw', CharTwo.add_self_eq_zero]⟩
  let S_c4 : Finset (allEdgesC4 M).cycleSpace := Finset.univ.image c4
  let S_lift : Finset (allEdgesC4 M).cycleSpace := B.image liftCycle
  let S : Finset (allEdgesC4 M).cycleSpace := S_c4 ∪ S_lift
  have hspan : Submodule.span (ZMod 2) (S : Set (allEdgesC4 M).cycleSpace) = ⊤ := by
    have hconst : ∀ (y : (allEdgesC4 M).cycleSpace) (e : M.edgeFinset) (b : Bool) {u w : V}
        (hu : u ∈ e.1) (hw : w ∈ e.1),
        y.1 ⟨s(Sum.inl u, Sum.inr (e, b)), (allEdgesC4 M).mem_edgeFinset.mpr hu⟩ =
          y.1 ⟨s(Sum.inl w, Sum.inr (e, b)), (allEdgesC4 M).mem_edgeFinset.mpr hw⟩ := by
      intro y e b u w hu hw
      by_cases huw : u = w
      · subst huw; rfl
      · rcases e with ⟨s₀, hs₀⟩
        induction s₀ using Sym2.ind with | _ x₁ x₂ =>
        have hxy_eq : s(x₁, x₂) = s(u, w) := by
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
            first | exact (huw rfl).elim | rfl | exact Sym2.eq_swap
        obtain ⟨hne_d, hfilt⟩ := allEdgesC4_incident_inr_eq ⟨s(x₁, x₂), hs₀⟩ b hxy_eq
        have hbnd := congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary y.1).mp y.2)
          (Sum.inr (⟨s(x₁, x₂), hs₀⟩, b))
        rw [SimpleGraph.modTwoBoundary_apply, Pi.zero_apply, ← Finset.sum_filter, hfilt,
          Finset.sum_pair hne_d] at hbnd
        exact CharTwo.add_eq_zero.mp hbnd
    rw [eq_top_iff]
    intro d _
    let pickV : ∀ e : M.edgeFinset, {v : V // v ∈ e.1} := fun e ↦
      ⟨(show ∃ v, v ∈ e.1 from by
          rcases e with ⟨s₀, _⟩
          induction s₀ using Sym2.ind with | _ u _ => exact ⟨u, Sym2.mem_mk_left _ _⟩).choose,
        (show ∃ v, v ∈ e.1 from by
          rcases e with ⟨s₀, _⟩
          induction s₀ using Sym2.ind with | _ u _ => exact ⟨u, Sym2.mem_mk_left _ _⟩).choose_spec⟩
    let valAt : (allEdgesC4 M).cycleSpace → M.edgeFinset → Bool → ZMod 2 := fun x e b ↦
      x.1 ⟨s(Sum.inl (pickV e).1, Sum.inr (e, b)),
        (allEdgesC4 M).mem_edgeFinset.mpr (pickV e).2⟩
    let projM : M.edgeFinset → ZMod 2 := fun e ↦ valAt d e false + valAt d e true
    have hproj_mem : projM ∈ M.cycleSpace := by
      rw [SimpleGraph.mem_cycleSpace_iff_modTwoBoundary]
      ext v
      have hbnd := congrFun ((SimpleGraph.mem_cycleSpace_iff_modTwoBoundary d.1).mp d.2) (Sum.inl v)
      rw [Pi.zero_apply, sum_allEdgesC4_incident_inl v d.1 (fun e b ↦ valAt d e b)
          (fun e b hv ↦ hconst d e b hv (pickV e).2)] at hbnd
      rw [SimpleGraph.modTwoBoundary_apply, ← Finset.sum_filter, hbnd, Pi.zero_apply]
    have hproj_span : (⟨projM, hproj_mem⟩ : M.cycleSpace) ∈
        Submodule.span (ZMod 2) (B : Set M.cycleSpace) := by
      rw [hB.1.2]; trivial
    rw [Finsupp.mem_span_iff_linearCombination] at hproj_span
    obtain ⟨coeff, hcoeff⟩ := hproj_span
    let lifted := ∑ c ∈ coeff.support, coeff c • liftCycle c.1
    have hlifted_mem : lifted ∈ Submodule.span (ZMod 2) (S : Set (allEdgesC4 M).cycleSpace) :=
      Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩))))
    let rem : (allEdgesC4 M).cycleSpace := d + lifted
    have hrem_const := hconst rem
    have hlift_proj : ∀ (c : M.cycleSpace) (e : M.edgeFinset),
        valAt (liftCycle c) e false + valAt (liftCycle c) e true = c.1 e := by
      intro c e
      have hf := hedgePair_eq (pickV e).1 e false (pickV e).2
      have ht := hedgePair_eq (pickV e).1 e true (pickV e).2
      dsimp only [valAt, liftCycle]
      rw [hf, ht]
      by_cases hc0 : c.1 e = 0
      · simp [hc0]
      · have hc1 : c.1 e = 1 := by
          revert hc0; generalize c.1 e = z; intro hz
          fin_cases z <;> [exact (hz rfl).elim; rfl]
        cases useFalse e c <;> simp [hc1]
    have hrem_pair : ∀ e : M.edgeFinset, valAt rem e false = valAt rem e true := by
      intro e
      have hsum_zero : valAt rem e false + valAt rem e true = 0 := by
        have h1 : valAt rem e false = valAt d e false +
            ∑ c ∈ coeff.support, coeff c * valAt (liftCycle c.1) e false := by
          simp [valAt, rem, lifted, Finset.sum_apply]
        have h2 : valAt rem e true = valAt d e true +
            ∑ c ∈ coeff.support, coeff c * valAt (liftCycle c.1) e true := by
          simp [valAt, rem, lifted, Finset.sum_apply]
        rw [h1, h2]
        have hl_sum : (∑ c ∈ coeff.support, coeff c * valAt (liftCycle c.1) e false) +
            (∑ c ∈ coeff.support, coeff c * valAt (liftCycle c.1) e true) = projM e := by
          rw [← Finset.sum_add_distrib]
          have hcongr : (∑ c ∈ coeff.support,
              (coeff c * valAt (liftCycle c.1) e false +
                coeff c * valAt (liftCycle c.1) e true)) =
              ∑ c ∈ coeff.support, coeff c * c.1.1 e :=
            Finset.sum_congr rfl fun c _ ↦ by rw [← mul_add, hlift_proj]
          rw [hcongr]
          have hlin := congrFun (congrArg Subtype.val hcoeff) e
          change ((Finsupp.linearCombination (ZMod 2) ((↑) : B → M.cycleSpace) coeff).1 e) =
              projM e at hlin
          rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Finset.sum_apply]
            at hlin
          simpa using hlin
        calc (valAt d e false + ∑ c ∈ coeff.support, coeff c * valAt (liftCycle c.1) e false) +
              (valAt d e true + ∑ c ∈ coeff.support, coeff c * valAt (liftCycle c.1) e true)
            = projM e + ((∑ c ∈ coeff.support, coeff c * valAt (liftCycle c.1) e false) +
                (∑ c ∈ coeff.support, coeff c * valAt (liftCycle c.1) e true)) := by ring
          _ = projM e + projM e := by rw [hl_sum]
          _ = 0 := CharTwo.add_self_eq_zero _
      exact CharTwo.add_eq_zero.mp hsum_zero
    have hrem_eq : rem = ∑ e : M.edgeFinset, valAt rem e false • c4 e := by
      ext d₀
      obtain ⟨v, e₀, b₀, hv, hd₀_eq⟩ := allEdgesC4_edge_form d₀
      have hd₀_sub : d₀ = ⟨s(Sum.inl v, Sum.inr (e₀, b₀)), (allEdgesC4 M).mem_edgeFinset.mpr hv⟩ :=
        Subtype.ext hd₀_eq
      rw [hd₀_sub]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, c4, hedgePair_eq v e₀ b₀ hv, mul_ite, mul_one, mul_zero]
      have hsum_single : (∑ x : M.edgeFinset, if e₀ = x then valAt rem x false else 0) =
          valAt rem e₀ false := by
        rw [Finset.sum_eq_single e₀ (fun x _ hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
      rw [hsum_single, hrem_const e₀ b₀ hv (pickV e₀).2]
      cases b₀
      · rfl
      · exact (hrem_pair e₀).symm
    have hrem_mem : rem ∈ Submodule.span (ZMod 2) (S : Set (allEdgesC4 M).cycleSpace) := by
      rw [hrem_eq]
      exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩))))
    have hd_eq : d = rem + lifted := by
      ext d₀
      simp [rem, add_assoc, CharTwo.add_self_eq_zero]
    rw [hd_eq]
    exact add_mem hrem_mem hlifted_mem
  -- Charge bound on S
  have hch : ∀ d : (allEdgesC4 M).edgeFinset, edgeCharge S d ≤ 1 + (k + 1) / 2 := by
    intro d
    obtain ⟨v, e, b, hv, hd_eq⟩ := allEdgesC4_edge_form d
    have hd_sub : d = ⟨s(Sum.inl v, Sum.inr (e, b)), (allEdgesC4 M).mem_edgeFinset.mpr hv⟩ :=
      Subtype.ext hd_eq
    rw [hd_sub]
    let d' : (allEdgesC4 M).edgeFinset :=
      ⟨s(Sum.inl v, Sum.inr (e, b)), (allEdgesC4 M).mem_edgeFinset.mpr hv⟩
    have hunion : edgeCharge S d' ≤ edgeCharge S_c4 d' + edgeCharge S_lift d' := by
      simp only [edgeCharge_def, S, Finset.filter_union]
      exact Finset.card_union_le _ _
    have hc4_le : edgeCharge S_c4 d' ≤ 1 := by
      rw [edgeCharge_def]
      have hsub : S_c4.filter (fun x ↦ x.1 d' ≠ 0) ⊆ {c4 e} := by
        intro x hx
        obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
        obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hxS
        simp only [c4, d', hedgePair_eq v e b hv, ne_eq, ite_eq_right_iff, one_ne_zero,
          imp_false, Decidable.not_not] at hne
        exact Finset.mem_singleton.mpr (congrArg c4 hne.symm)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hlift_le : edgeCharge S_lift d' ≤ (k + 1) / 2 := by
      rw [edgeCharge_def]
      let goodIdx : Finset (Fin (Be e).card) :=
        Finset.univ.filter fun i : Fin (Be e).card ↦
          if b then ¬ i.1 < (Be e).card / 2 else i.1 < (Be e).card / 2
      have hsub : S_lift.filter (fun x ↦ x.1 d' ≠ 0) ⊆
          goodIdx.image (fun i ↦ liftCycle (enumBe e i).1) := by
        intro x hx
        obtain ⟨hxS, hne⟩ := Finset.mem_filter.mp hx
        obtain ⟨c, hcB, rfl⟩ := Finset.mem_image.mp hxS
        simp only [liftCycle, d', hedgePair_eq v e b hv, ne_eq, ite_eq_right_iff, one_ne_zero,
          imp_false, Decidable.not_not] at hne
        have hcBe : c ∈ Be e := Finset.mem_filter.mpr ⟨hcB, hne.1⟩
        let idx := (enumBe e).symm ⟨c, hcBe⟩
        refine Finset.mem_image.mpr ⟨idx,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [idx]⟩
        have huf : useFalse e c = decide (idx.1 < (Be e).card / 2) := by
          simp only [useFalse, hcBe, ↓reduceDIte, idx]
        have hb_eq := hne.2
        rw [huf] at hb_eq
        cases hb : b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hb, Bool.false_beq, Bool.not_not, decide_eq_true_eq] at hb_eq
          exact hb_eq
        · simp only [↓reduceIte]
          simp only [hb, Bool.true_beq, Bool.not_eq_true', decide_eq_false_iff_not] at hb_eq
          exact hb_eq
      have hgood_card : goodIdx.card ≤ (k + 1) / 2 := by
        have hcard_le := hBe_le e
        cases b
        · have himg : goodIdx.image Fin.val ⊆ Finset.range ((Be e).card / 2) := by
            intro m hm
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_range.mpr (by simpa [goodIdx] using (Finset.mem_filter.mp hi).2)
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          calc (goodIdx.image Fin.val).card
              ≤ (Finset.range ((Be e).card / 2)).card := Finset.card_le_card himg
            _ = (Be e).card / 2 := Finset.card_range _
            _ ≤ (k + 1) / 2 := by omega
        · have hge_of : ∀ i ∈ goodIdx, (Be e).card / 2 ≤ i.1 := fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2
            simp only [↓reduceIte, not_lt] at this
            exact this
          have himg : goodIdx.image (fun i : Fin (Be e).card ↦ i.1 - (Be e).card / 2) ⊆
              Finset.range ((Be e).card - (Be e).card / 2) := by
            intro m hm
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
            have := hge_of i hi
            rw [Finset.mem_range]
            omega
          have hinj : Set.InjOn (fun i : Fin (Be e).card ↦ i.1 - (Be e).card / 2)
              (goodIdx : Set (Fin (Be e).card)) := by
            intro i₁ hi₁ i₂ hi₂ hEq
            dsimp only at hEq
            have := hge_of i₁ hi₁
            have := hge_of i₂ hi₂
            exact Fin.ext (by omega)
          rw [← Finset.card_image_of_injOn hinj]
          calc (goodIdx.image _).card
              ≤ (Finset.range ((Be e).card - (Be e).card / 2)).card := Finset.card_le_card himg
            _ = (Be e).card - (Be e).card / 2 := Finset.card_range _
            _ ≤ (k + 1) / 2 := by omega
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hgood_card)
    exact (hunion.trans (Nat.add_le_add hc4_le hlift_le))
  obtain ⟨BM, _, hBM⟩ := exists_isKBasis_subset hspan hch
  exact basisNumber_le_iff_exists_isKBasis.mpr ⟨BM, hBM⟩

private lemma partialC4_round_no_drop
    (h_no_drop : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (u v : V),
      G.IsVertexConnected 2 → G.Adj u v → 4 ≤ basisNumber G →
      4 ≤ basisNumber (replaceSimpleEdge G u v (SimpleGraph.cycleGraph 4) 0 2))
    {V : Type} [Fintype V] (M : SimpleGraph V) [DecidableRel M.Adj]
    (hconn : M.IsVertexConnected 2) (hb4 : 4 ≤ basisNumber M) :
    (allEdgesC4 M).IsVertexConnected 2 ∧ 4 ≤ basisNumber (allEdgesC4 M) := by
  classical
  have hind : ∀ (done : Finset M.edgeFinset),
      (partialC4 M done).IsVertexConnected 2 ∧ 4 ≤ basisNumber (partialC4 M done) := by
    intro done
    induction done using Finset.induction_on with
    | empty =>
      have hiso := partialC4EmptyIso M
      exact ⟨hiso.symm.isVertexConnected_iff.mpr hconn,
        by rwa [basisNumber_congr hiso]⟩
    | @insert e₀ s he₀ ih =>
      rcases e₀ with ⟨s₀, hs₀⟩
      induction s₀ using Sym2.ind with | _ u v =>
      have huv_M : M.Adj u v := M.mem_edgeFinset.mp hs₀
      have hadj_s : (partialC4 M s).Adj (Sum.inl u) (Sum.inl v) :=
        ⟨huv_M, fun h hmem ↦ he₀ (by convert hmem)⟩
      let hiso := partialC4InsertIso M he₀ (u := u) (v := v) rfl
      have hconn_next :
          (replaceSimpleEdge (partialC4 M s) (Sum.inl u) (Sum.inl v)
            (SimpleGraph.cycleGraph 4) 0 2).IsVertexConnected 2 :=
        isVertexConnected_two_replaceSimpleEdge_cycleGraph4 ih.1 hadj_s
      have hb_next :
          4 ≤ basisNumber (replaceSimpleEdge (partialC4 M s) (Sum.inl u) (Sum.inl v)
            (SimpleGraph.cycleGraph 4) 0 2) :=
        h_no_drop _ (partialC4 M s) (Sum.inl u) (Sum.inl v) ih.1 hadj_s ih.2
      exact ⟨hiso.symm.isVertexConnected_iff.mpr hconn_next,
        by rw [basisNumber_congr hiso]; exact hb_next⟩
  have huniv := hind Finset.univ
  have hiso := partialC4UnivIso M
  exact ⟨hiso.isVertexConnected_iff.mpr huniv.1,
    by rw [← basisNumber_congr hiso]; exact huniv.2⟩

private lemma exists_outerFace_cycleGraph4 :
    ∃ (ν : Fin 4 → ℂ)
        (γ : ∀ ⦃a b : Fin 4⦄, (SimpleGraph.cycleGraph 4).Adj a b → _root_.Path (ν a) (ν b))
        (C : List (Fin 4))
        (hOut : ChenYuPlanar.IsOuterCycleDrawing (SimpleGraph.cycleGraph 4) ν γ C),
      (0 : Fin 4) ∈ C ∧ (2 : Fin 4) ∈ C ∧
      ν 0 ∈ frontier (SimpleGraph.faceSet ((SimpleGraph.cycleGraph 4).planarDrawingSet ν γ)
        (outerFace hOut.drawing)) ∧
      ν 2 ∈ frontier (SimpleGraph.faceSet ((SimpleGraph.cycleGraph 4).planarDrawingSet ν γ)
        (outerFace hOut.drawing)) := by
  classical
  let H := SimpleGraph.cycleGraph 4
  have h2H : H.IsVertexConnected 2 := isVertexConnected_two_cycleGraph4
  have hconnH : H.Connected := h2H.connected (by decide)
  have hedgeH : H.edgeFinset.card = 4 := by decide
  have hcycH : H.cyclomaticNumber = 1 := by
    have h1 := hconnH.cyclomaticNumber_add_card_verts
    rw [hedgeH, Fintype.card_fin] at h1; omega
  obtain ⟨B, hB⟩ := exists_isKBasis_basisNumber H
  have hcard1 : B.card = 1 := hB.1.card_eq.trans hcycH
  have hbH : basisNumber H ≤ 2 :=
    basisNumber_le_iff_exists_isKBasis.mpr ⟨B, hB.1, fun e ↦
      (Finset.card_filter_le B _).trans (by omega)⟩
  obtain ⟨ν, γ, hD⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp
    ((isTopologicallyPlanar_iff_basisNumber_le_two H).mpr hbH)
  obtain ⟨C, hOut⟩ := ChenYuPlanar.exists_isOuterCycleDrawing h2H hD
  have hallC : ∀ x : Fin 4, x ∈ C := fun x ↦ by
    by_contra hx
    have hlen_le : C.length ≤ 3 := by
      have hnd := (List.nodup_cons.mpr ⟨hx, hOut.cycle.1⟩).length_le_card
      rw [List.length_cons, Fintype.card_fin] at hnd; omega
    obtain ⟨u, p, _, hpl⟩ := hOut.cycle.exists_isCycle
    rw [Nat.le_antisymm hlen_le hOut.cycle.2.1] at hpl
    rcases p with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩ <;> simp at hpl
    exact (by decide : ∀ {a b c : Fin 4}, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)) ⟨ha, hb, hc⟩
  have hfr : frontier (SimpleGraph.faceSet (H.planarDrawingSet ν γ) (outerFace hOut.drawing)) =
      ChenYuPlanar.cycleCurve ν γ C := by
    rw [(edgeCharge_facialBasis_of_isOuterCycleDrawing hOut).1,
      hOut.isJordanCurve.frontier_jordanOutside]
  exact ⟨ν, γ, C, hOut, hallC 0, hallC 2,
    hfr ▸ (ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hOut.drawing hOut.cycle).mpr
      (hallC 0),
    hfr ▸ (ChenYuPlanar.IsPlanarDrawing.mem_cycleCurve_vertex_iff hOut.drawing hOut.cycle).mpr
      (hallC 2)⟩

/-- `2`-Connected counterexample showing that universal equality fails under `2`-connected planar
replacement: there exists a finite `2`-vertex-connected simple graph `G` (`4 ≤ basisNumber G`,
`G.Adj u v`) such that replacing `s(u, v)` by `SimpleGraph.cycleGraph 4` at opposite outer-face
terminals `0 ≠ 2` strictly decreases the basis number below `max (basisNumber G) 2`. -/
theorem exists_two_connected_counterexample_replaceSimpleEdge :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (u v : V),
      G.IsVertexConnected 2 ∧ G.Adj u v ∧ 4 ≤ basisNumber G ∧
      (SimpleGraph.cycleGraph 4).IsVertexConnected 2 ∧
      (∃ (ν : Fin 4 → ℂ)
          (γ : ∀ ⦃a b : Fin 4⦄, (SimpleGraph.cycleGraph 4).Adj a b → _root_.Path (ν a) (ν b))
          (C : List (Fin 4))
          (hOut : ChenYuPlanar.IsOuterCycleDrawing (SimpleGraph.cycleGraph 4) ν γ C),
        (0 : Fin 4) ∈ C ∧ (2 : Fin 4) ∈ C ∧
        ν 0 ∈ frontier (SimpleGraph.faceSet ((SimpleGraph.cycleGraph 4).planarDrawingSet ν γ)
          (outerFace hOut.drawing)) ∧
        ν 2 ∈ frontier (SimpleGraph.faceSet ((SimpleGraph.cycleGraph 4).planarDrawingSet ν γ)
          (outerFace hOut.drawing))) ∧
      basisNumber (replaceSimpleEdge G u v (SimpleGraph.cycleGraph 4) 0 2) <
        max (basisNumber G) 2 := by
  classical
  by_contra h_none
  have h_no_drop : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (u v : V),
      G.IsVertexConnected 2 → G.Adj u v → 4 ≤ basisNumber G →
      4 ≤ basisNumber (replaceSimpleEdge G u v (SimpleGraph.cycleGraph 4) 0 2) := by
    intro V _ _ G _ u v hconn huv hb4
    by_contra hlt
    exact h_none ⟨V, inferInstance, inferInstance, G, inferInstance, u, v, hconn, huv, hb4,
      isVertexConnected_two_cycleGraph4, exists_outerFace_cycleGraph4, by omega⟩
  have hstep : ∀ {k : ℕ},
      (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (M : SimpleGraph V) (_ : DecidableRel M.Adj),
        M.IsVertexConnected 2 ∧ 4 ≤ basisNumber M ∧ basisNumber M ≤ k) →
      ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
        (M' : SimpleGraph W) (_ : DecidableRel M'.Adj),
        M'.IsVertexConnected 2 ∧ 4 ≤ basisNumber M' ∧ basisNumber M' ≤ 1 + (k + 1) / 2 := by
    rintro k ⟨V, _, _, M, _, hconn, hb4, _⟩
    obtain ⟨hconn', hb4'⟩ := partialC4_round_no_drop h_no_drop M hconn hb4
    exact ⟨V ⊕ (M.edgeFinset × Bool), inferInstance, inferInstance, allEdgesC4 M, inferInstance,
      hconn', hb4', (basisNumber_allEdgesC4_le M).trans (by omega)⟩
  have h0 : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (M : SimpleGraph V) (_ : DecidableRel M.Adj),
      M.IsVertexConnected 2 ∧ 4 ≤ basisNumber M ∧ basisNumber M ≤ 45 := by
    refine ⟨Fin 30, inferInstance, inferInstance, tutteFin30Graph, inferInstance,
      isVertexConnected_two_tutteFin30Graph, four_le_basisNumber_tutteFin30Graph, ?_⟩
    obtain ⟨B, hB⟩ := exists_isKBasis_basisNumber tutteFin30Graph
    have hcard_edges : tutteFin30Graph.edgeFinset.card = 45 := by
      rw [tutteFin30Iso.card_edgeFinset_eq, BlockIncidence.card_edgeFinset_symplecticLeviGraph,
        ZMod.card 2]; norm_num
    have hB_card : B.card ≤ 45 := by
      rw [hB.1.card_eq]
      have hcyc := tutteFin30Graph.cyclomaticNumber_add_card_verts
      have hcc : Nat.card tutteFin30Graph.ConnectedComponent = 1 :=
        SimpleGraph.card_connectedComponent_eq_one_iff.mpr
          (isVertexConnected_two_tutteFin30Graph.connected (by decide))
      rw [Fintype.card_fin] at hcyc; omega
    exact (basisNumber_le_iff_exists_isKBasis.mpr ⟨B, hB.1,
      fun _ ↦ Finset.card_filter_le B _⟩).trans hB_card
  obtain ⟨_, _, _, _, _, _, hb4_6, hble_6⟩ := hstep (hstep (hstep (hstep (hstep (hstep h0)))))
  omega

end TwoConnectedCounterexample

end Papers.arxiv_2412_18595
