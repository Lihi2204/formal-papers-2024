module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06087.EdgeRemoval
public import Papers.arxiv_2404_06087.RefutationHelpers

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutation of Theorem `thm:algo_limit` (Fixed Signs)

This module constructs the parameter-independent `2`-local isomorphism-invariant algorithm
`regularityGatedAllPlus` and proves `refute_thm_algo_limit_fixed_signs`: under fixed signs
`J_e = +1`, `regularityGatedAllPlus` satisfies fraction `1` on every `D`-regular hypergraph
(`1 ≤ D`), whereas on `G^q_{ER}(n, p)` its expected satisfied fraction is at most `1/2 + 8 / √λ`.
-/

open Finset TauCeti Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2404_06087

public section

/-! ### Helper: `PMF.pi` marginals, independence, and permutation equivariance -/

/-- Exact marginal of `PMF.pi ν` on a subset `L ⊆ Fin n`. -/
private lemma pi_map_restrictSpin {n : ℕ} (ν : Fin n → PMF Bool) (L : Finset (Fin n)) :
    (pi ν).map (restrictSpin L) = pi (fun v : {u : Fin n // u ∈ L} ↦ ν v.1) := by
  classical
  ext y
  rw [PMF.map_apply, pi_apply]
  let eSplit : SpinString n ≃ ({u : Fin n // u ∈ L} → Bool) × ({u : Fin n // u ∉ L} → Bool) :=
    { toFun := fun z ↦ (restrictSpin L z, fun u ↦ z u.1)
      invFun := fun fg u ↦ if hu : u ∈ L then fg.1 ⟨u, hu⟩ else fg.2 ⟨u, hu⟩
      left_inv := fun z ↦ by ext u; by_cases hu : u ∈ L <;> simp [restrictSpin_apply, hu]
      right_inv := fun ⟨f, g⟩ ↦ by
        ext ⟨u, hu⟩ <;> simp [restrictSpin_apply, hu] }
  rw [tsum_fintype, Fintype.sum_equiv eSplit _ (fun fg ↦
    if y = fg.1 then (∏ v : {u : Fin n // u ∈ L}, ν v.1 (fg.1 v)) *
      (∏ w : {u : Fin n // u ∉ L}, ν w.1 (fg.2 w)) else 0) (fun z ↦ by
      simp only [eSplit, Equiv.coe_fn_mk]
      split_ifs with h
      · rw [pi_apply, ← Finset.prod_mul_prod_compl L]
        congr 1
        · rw [← Finset.prod_coe_sort L]; rfl
        · rw [← Finset.prod_coe_sort Lᶜ]
          refine Finset.prod_bij (fun a _ ↦ ⟨a.1, Finset.mem_compl.mp a.2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun u : {u : Fin n // u ∉ L} ↦ u.1) h))
            (fun b _ ↦ ⟨⟨b.1, Finset.mem_compl.mpr b.2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
      · rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp only [↓reduceIte, ← Finset.mul_sum]
    have hsum1 : ∑ g : {u : Fin n // u ∉ L} → Bool,
        ∏ w : {u : Fin n // u ∉ L}, ν w.1 (g w) = 1 := by
      rw [← Fintype.prod_sum (fun (w : {u : Fin n // u ∉ L}) (b : Bool) ↦ ν w.1 b)]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      have h1 := PMF.tsum_coe (ν w.1)
      rwa [tsum_fintype] at h1
    rw [hsum1, mul_one]
  · intro f _ hf
    simp [Ne.symm hf]
  · intro h; exact absurd (Finset.mem_univ y) h

/-- Exact independence of one coordinate `v` from any disjoint coordinate set `T` under `PMF.pi`. -/
private lemma pi_coord_indep {n : ℕ} (ν : Fin n → PMF Bool) (v : Fin n)
    (P : Fin n → Prop) (hv : ¬ P v) (b : Bool) (y : {u : Fin n // P u} → Bool) :
    (pi ν).map (fun z ↦ (z v, fun u : {u : Fin n // P u} ↦ z u.1)) (b, y) =
      (pi ν).map (fun z ↦ z v) b *
        (pi ν).map (fun z (u : {u : Fin n // P u}) ↦ z u.1) y := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter P
  have hvS : v ∉ S := by simp [S, hv]
  let L : Finset (Fin n) := insert v S
  have hmapL := pi_map_restrictSpin ν L
  -- Compute all three marginals directly via `pi_map_restrictSpin`
  have h1 : (pi ν).map (fun z ↦ z v) b = ν v b := by
    have h := congrFun (congrArg DFunLike.coe (pi_map_restrictSpin ν {v})) (fun _ ↦ b)
    rw [PMF.map_apply, pi_apply] at h
    have hprod : ∏ u : {u : Fin n // u ∈ ({v} : Finset (Fin n))}, ν u.1 b = ν v b := by
      have huniv : (Finset.univ : Finset {u : Fin n // u ∈ ({v} : Finset (Fin n))}) =
          {⟨v, Finset.mem_singleton_self v⟩} := by
        ext ⟨u, hu⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hu
      rw [huniv, Finset.prod_singleton]
    rw [hprod] at h
    rw [← h, PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    have hiff : b = z v ↔ (fun _ : {u : Fin n // u ∈ ({v} : Finset (Fin n))} ↦ b) =
        restrictSpin {v} z := by
      constructor
      · intro hb; ext ⟨u, hu⟩; simp [restrictSpin_apply, Finset.mem_singleton.mp hu, hb]
      · intro hf; exact congrFun hf ⟨v, Finset.mem_singleton_self v⟩
    by_cases hb : b = z v
    · have hb' := hiff.mp hb
      simp only [hb', ↓reduceIte]
      simp only [hb, ↓reduceIte]
    · have hb' : ¬ ((fun _ : {u : Fin n // u ∈ ({v} : Finset (Fin n))} ↦ b) =
          restrictSpin {v} z) := fun hc ↦ hb (hiff.mpr hc)
      simp [hb, hb']
  have h2 : (pi ν).map (fun z (u : {u : Fin n // P u}) ↦ z u.1) y =
      ∏ u : {u : Fin n // u ∈ S}, ν u.1 (y ⟨u.1, (Finset.mem_filter.mp u.2).2⟩) := by
    let yS : {u : Fin n // u ∈ S} → Bool := fun u ↦ y ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
    have h := congrFun (congrArg DFunLike.coe (pi_map_restrictSpin ν S)) yS
    rw [PMF.map_apply, pi_apply] at h
    rw [← h, PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    have hiff : y = (fun u : {u : Fin n // P u} ↦ z u.1) ↔ yS = restrictSpin S z := by
      constructor
      · intro hy; ext ⟨u, hu⟩; simpa [yS, restrictSpin_apply] using congrFun hy ⟨u,
        (Finset.mem_filter.mp hu).2⟩
      · intro hy; ext ⟨u, hu⟩; simpa [yS, restrictSpin_apply] using congrFun hy ⟨u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    by_cases hy : y = (fun u : {u : Fin n // P u} ↦ z u.1)
    · have hy' := hiff.mp hy
      simp only [hy, hy', ↓reduceIte]
    · have hy' : ¬ (yS = restrictSpin S z) := fun hc ↦ hy (hiff.mpr hc)
      simp [hy, hy']
  have h12 : (pi ν).map (fun z ↦ (z v, fun u : {u : Fin n // P u} ↦ z u.1)) (b, y) =
      ν v b * ∏ u : {u : Fin n // u ∈ S}, ν u.1 (y ⟨u.1, (Finset.mem_filter.mp u.2).2⟩) := by
    let yL : {u : Fin n // u ∈ L} → Bool := fun u ↦
      if hu : u.1 = v then b else y ⟨u.1,
        (Finset.mem_filter.mp ((Finset.mem_insert.mp u.2).resolve_left hu)).2⟩
    have h := congrFun (congrArg DFunLike.coe hmapL) yL
    rw [PMF.map_apply, pi_apply] at h
    have hprodL : ∏ u : {u : Fin n // u ∈ L}, ν u.1 (yL u) =
        ν v b * ∏ u : {u : Fin n // u ∈ S}, ν u.1 (y ⟨u.1, (Finset.mem_filter.mp u.2).2⟩) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨v, Finset.mem_insert_self v S⟩)]
      congr 1
      · simp [yL]
      · refine Finset.prod_bij (fun a ha ↦ ⟨a.1, (Finset.mem_insert.mp a.2).resolve_left
            (fun h ↦ Finset.ne_of_mem_erase ha (Subtype.ext h))⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun u _ ↦ ⟨⟨u.1, Finset.mem_insert_of_mem u.2⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ hvS (Subtype.mk.inj h ▸ u.2), Finset.mem_univ _⟩,
            rfl⟩)
          (fun a ha ↦ by
            have hne : a.1 ≠ v := fun h ↦ Finset.ne_of_mem_erase ha (Subtype.ext h)
            simp [yL, hne])
    rw [hprodL] at h
    rw [← h, PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    have hiff : (b, y) = (z v, fun u : {u : Fin n // P u} ↦ z u.1) ↔ yL = restrictSpin L z := by
      rw [Prod.ext_iff]
      constructor
      · rintro ⟨hb, hy⟩
        ext ⟨u, hu⟩
        by_cases huv : u = v
        · subst huv; simp only [yL, restrictSpin_apply, ↓reduceDIte]; exact hb
        · simp only [yL, restrictSpin_apply, huv, ↓reduceDIte]
          exact congrFun hy ⟨u,
            (Finset.mem_filter.mp ((Finset.mem_insert.mp hu).resolve_left huv)).2⟩
      · intro hy
        refine ⟨?_, ?_⟩
        · simpa [yL, restrictSpin_apply] using congrFun hy ⟨v, Finset.mem_insert_self v S⟩
        · ext ⟨u, hu⟩
          have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
          have huL : u ∈ L :=
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
          simpa [yL, restrictSpin_apply, huv] using congrFun hy ⟨u, huL⟩
    by_cases hby : (b, y) = (z v, fun u : {u : Fin n // P u} ↦ z u.1)
    · have hby' := hiff.mp hby
      simp only [hby, hby', ↓reduceIte]
    · have hby' : ¬ (yL = restrictSpin L z) := fun hc ↦ hby (hiff.mpr hc)
      simp [hby, hby']
  rw [h12, h1, h2]

/-- Permutation equivariance of `PMF.pi`. -/
private lemma pi_map_permuteSpin {n : ℕ} (σ : Equiv.Perm (Fin n)) (ν : Fin n → PMF Bool) :
    (pi ν).map (permuteSpin σ) = pi (fun v : Fin n ↦ ν (σ.symm v)) := by
  ext z
  rw [PMF.map_apply, pi_apply, tsum_fintype]
  have huniq : ∀ w : SpinString n, z = permuteSpin σ w ↔ w = permuteSpin σ.symm z := by
    intro w
    constructor
    · intro h; ext v; simpa [permuteSpin_apply] using (congrFun h (σ v)).symm
    · intro h; ext v; simpa [permuteSpin_apply] using (congrFun h (σ.symm v)).symm
  rw [Finset.sum_eq_single (permuteSpin σ.symm z)]
  · have hself : z = permuteSpin σ (permuteSpin σ.symm z) := (huniq _).mpr rfl
    split_ifs
    rw [pi_apply]
    refine Equiv.prod_comp σ.symm (fun v ↦ ν v (permuteSpin σ.symm z v)) |>.symm.trans ?_
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp [permuteSpin_apply]
  · intro w _ hw
    have hne : ¬ (z = permuteSpin σ w) := fun h ↦ hw ((huniq w).mp h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Algorithm 1: `regularityGatedAllPlus` and Fixed-Sign Refutation -/

/-- Parameter-independent `2`-local isomorphism-invariant algorithm for fixed-sign Max-`q`-XORSAT:
vertex `v` outputs `true` (`+1`) deterministically if `passesRegGate G.graph v`, and an independent
uniform `Bool` otherwise. -/
noncomputable def regularityGatedAllPlus {n q : ℕ} (G : SignedHypergraph n q) :
    PMF (SpinString n) := by
  classical
  exact pi fun v : Fin n ↦
    if passesRegGate G.graph v then PMF.pure true else uniformOfFintype Bool

/-- `regularityGatedAllPlus` is a `2`-local algorithm (`IsPLocal 2`). -/
theorem regularityGatedAllPlus_isPLocal {n q : ℕ} :
    IsPLocal 2 (regularityGatedAllPlus (n := n) (q := q)) where
  local_dist_det := by
    intro G L
    classical
    unfold regularityGatedAllPlus
    rw [pi_map_restrictSpin, pi_map_restrictSpin]
    congr 1
    funext ⟨v, hv⟩
    simp only [passesRegGate_ballSubgraph_iff G hv]
  local_indep := by
    intro G v b y
    classical
    unfold regularityGatedAllPlus
    exact pi_coord_indep _ v (fun u ↦ u ∉ pBallVerts G.graph v (2 * 2))
      (fun h ↦ h (self_mem_pBallVerts G.graph v (2 * 2))) b y

/-- `regularityGatedAllPlus` is vertex-relabeling (isomorphism) invariant. -/
theorem regularityGatedAllPlus_isIsoInvariant {n q : ℕ} :
    IsIsoInvariant (regularityGatedAllPlus (n := n) (q := q)) := by
  rw [isIsoInvariant_iff]
  intro σ G
  classical
  unfold regularityGatedAllPlus
  rw [pi_map_permuteSpin]
  congr 1
  funext v
  simp only [SignedHypergraph.permute_graph, passesRegGate_permuteHypergraph_iff]

/-- Helper: attach fixed `+1` (`true`) signs to every edge of a hypergraph `H`. -/
def allPlusSigned {n q : ℕ} (H : UniformHypergraph q (Fin n)) : SignedHypergraph n q where
  graph := H
  weights := fun e ↦ by classical exact decide (e ∈ H.edges)
  weights_off_edges := by classical intro e he; simp [he]

/-- On any `D`-regular hypergraph (`D ≥ 1`), `regularityGatedAllPlus` outputs the all-`+1` spin
string with probability `1` and satisfies every `+1`-signed clause (`maxQXorsatCost = |E(H)|`). -/
theorem regularityGatedAllPlus_regular_exact {n q D : ℕ} (H : UniformHypergraph q (Fin n))
    (hreg : IsDRegular H D) (hD : 1 ≤ D) :
    ∑ z : SpinString n,
      (regularityGatedAllPlus (allPlusSigned H) z).toReal *
        maxQXorsatCost H (allPlusSigned H).weights z = (H.edges.card : ℝ) := by
  classical
  have hpi : regularityGatedAllPlus (allPlusSigned H) = PMF.pure (fun _ : Fin n ↦ true) := by
    ext z
    simp only [regularityGatedAllPlus, allPlusSigned, pi_apply, PMF.pure_apply]
    have hall : ∀ v : Fin n, passesRegGate H v := passesRegGate_of_isDRegular hreg hD
    simp only [hall, ↓reduceIte, PMF.pure_apply]
    by_cases hz : z = fun _ ↦ true
    · subst hz; simp
    · simp only [hz, ↓reduceIte]
      have hex : ∃ v : Fin n, z v ≠ true := by
        by_contra h; push Not at h; exact hz (funext h)
      obtain ⟨v, hv⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
  rw [hpi, Finset.sum_eq_single (fun _ : Fin n ↦ true)]
  · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, maxQXorsatCost_eq_sum]
    calc ∑ e ∈ H.edges, (1 + spinSign ((allPlusSigned H).weights e) *
            clauseParity e (fun _ ↦ true)) / 2
        = ∑ _e ∈ H.edges, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hw : (allPlusSigned H).weights e = true := by simp [allPlusSigned, he]
          have hp : clauseParity e (fun _ ↦ true) = 1 := by simp [clauseParity_eq_prod]
          rw [hw, hp]; norm_num
      _ = (H.edges.card : ℝ) := by simp
  · intro z _ hz; simp [PMF.pure_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pointwise expectation of `clauseParity e z` under `PMF.pi ν` vanishes whenever some `v ∈ e`
has uniform `Bool` marginal. -/
private lemma pi_expect_clauseParity_eq_zero {n : ℕ} (ν : Fin n → PMF Bool) (e : Finset (Fin n))
    {v : Fin n} (hv : v ∈ e) (huni : ν v = uniformOfFintype Bool) :
    ∑ z : SpinString n, ((pi ν) z).toReal * clauseParity e z = 0 := by
  classical
  let flip : SpinString n ≃ SpinString n :=
    { toFun := fun z ↦ Function.update z v (!z v)
      invFun := fun z ↦ Function.update z v (!z v)
      left_inv := fun z ↦ by ext u; by_cases huv : u = v <;> simp [Function.update, huv]
      right_inv := fun z ↦ by ext u; by_cases huv : u = v <;> simp [Function.update, huv] }
  have hwt : ∀ z : SpinString n, (pi ν) (flip z) = (pi ν) z := by
    intro z
    simp only [pi_apply]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp [flip, Function.update, huni, uniformOfFintype_apply]
    · simp [flip, Function.update, huv]
  have hpar : ∀ z : SpinString n, clauseParity e (flip z) = - clauseParity e z := by
    intro z
    simp only [clauseParity_eq_prod]
    rw [← Finset.mul_prod_erase e _ hv, ← Finset.mul_prod_erase e _ hv]
    have hrest : ∏ u ∈ e.erase v, spinSign (flip z u) = ∏ u ∈ e.erase v, spinSign (z u) :=
      Finset.prod_congr rfl fun u hu ↦ by simp [flip, Function.update, (Finset.mem_erase.mp hu).1]
    have hnot : spinSign (flip z v) = - spinSign (z v) := by
      simp only [flip, Equiv.coe_fn_mk, Function.update_self]
      cases z v <;> simp
    rw [hrest, hnot]; ring
  have hsum : ∑ z : SpinString n, ((pi ν) z).toReal * clauseParity e z =
      ∑ z : SpinString n, ((pi ν) (flip z)).toReal * clauseParity e (flip z) :=
    (Fintype.sum_equiv flip _ _ fun _ ↦ rfl).symm
  have hneg : ∑ z : SpinString n, ((pi ν) (flip z)).toReal * clauseParity e (flip z) =
      - ∑ z : SpinString n, ((pi ν) z).toReal * clauseParity e z := by
    simp_rw [hwt, hpar, mul_neg, Finset.sum_neg_distrib]
  linarith

/-- Expected vertex degree in `G^q_{ER}(n, p)` equals `(n - 1).choose (q - 1) * p`. -/
theorem er_expect_vertexDegree {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    (p : ℝ≥0) (hp : p ≤ 1) (v : Fin n) :
    ∑ x : QEdge n q → Bool,
      (pi (fun _ : QEdge n q ↦ bernoulliPMF p hp) x).toReal *
        (vertexDegree (indicatorToHypergraph x) v : ℝ) =
      ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) := by
  classical
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)
  have hdeg : ∀ x : QEdge n q → Bool,
      (vertexDegree (indicatorToHypergraph x) v : ℝ) =
        ∑ e ∈ Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1),
          if x e = true then (1 : ℝ) else 0 := by
    intro x
    rw [vertexDegree_eq_card_filter]
    have hcard :
        ((indicatorToHypergraph x).edges.filter (v ∈ ·)).card =
          ((Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).filter (fun e ↦ x e =
            true)).card := by
      refine Finset.card_bij
        (fun e he ↦ ⟨e, (indicatorToHypergraph x).edge_card e (Finset.mem_filter.mp he).1⟩)
        (fun e he ↦ ?_) (fun _ _ _ _ h ↦ congrArg (fun z : QEdge n q ↦ z.1) h) (fun e he ↦ ?_)
      · rcases Finset.mem_filter.mp he with ⟨heE, hv⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
          (mem_indicatorToHypergraph_iff x ⟨e, (indicatorToHypergraph x).edge_card e heE⟩).mp heE⟩
      · rcases Finset.mem_filter.mp he with ⟨heV, hx⟩
        exact ⟨e.1, Finset.mem_filter.mpr ⟨(mem_indicatorToHypergraph_iff x e).mpr hx,
          (Finset.mem_filter.mp heV).2⟩, rfl⟩
    rw [hcard, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  simp_rw [hdeg, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsingle : ∀ e : QEdge n q,
      ∑ x : QEdge n q → Bool, (μ x).toReal * (if x e = true then (1 : ℝ) else 0) = (p : ℝ) := by
    intro e
    let eSplit : (QEdge n q → Bool) ≃ Bool × ({f : QEdge n q // f ≠ e} → Bool) :=
      { toFun := fun x ↦ (x e, fun f ↦ x f.1)
        invFun := fun bg f ↦ if hf : f = e then bg.1 else bg.2 ⟨f, hf⟩
        left_inv := fun x ↦ by funext f; by_cases hf : f = e <;> simp [hf]
        right_inv := fun ⟨b, g⟩ ↦ by
          refine Prod.ext (by simp) ?_
          funext ⟨f, hf⟩; simp [hf] }
    rw [Fintype.sum_equiv eSplit _ (fun bg ↦
      ((bernoulliPMF p hp bg.1).toReal *
        ∏ f : {f : QEdge n q // f ≠ e}, (bernoulliPMF p hp (bg.2 f)).toReal) *
        (if bg.1 = true then (1 : ℝ) else 0)) (fun x ↦ by
      simp only [eSplit, Equiv.coe_fn_mk, μ, pi_apply, ENNReal.toReal_prod]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
      congr 1
      refine Finset.prod_bij (fun f hf ↦ ⟨f, Finset.ne_of_mem_erase hf⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun f _ ↦ ⟨f.1, Finset.mem_erase.mpr ⟨f.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl))]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, Finset.sum_const_zero, add_zero,
      bernoulliPMF_true, ENNReal.coe_toReal, ← Finset.mul_sum]
    have hsum1 : ∑ g : {f : QEdge n q // f ≠ e} → Bool,
        ∏ f : {f : QEdge n q // f ≠ e}, (bernoulliPMF p hp (g f)).toReal = 1 := by
      rw [← Fintype.prod_sum
        (fun (_ : {f : QEdge n q // f ≠ e}) (b : Bool) ↦ (bernoulliPMF p hp b).toReal)]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [Fintype.sum_bool, bernoulliPMF_true, bernoulliPMF_false, ENNReal.coe_toReal,
        ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]
      ring
    rw [hsum1, mul_one]
  calc ∑ e ∈ Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1),
        ∑ x : QEdge n q → Bool, (μ x).toReal * (if x e = true then (1 : ℝ) else 0)
      = ∑ _e ∈ Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1), (p : ℝ) :=
        Finset.sum_congr rfl fun e _ ↦ hsingle e
    _ = ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_qEdges_containing hq hqn v]

/-- Expected number of edges in `G^q_{ER}(n, p)` equals
`(n : ℝ) * ((n - 1).choose (q - 1) * p) / q`. -/
theorem er_expect_edges_card {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n)
    (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ x : QEdge n q → Bool,
      (pi (fun _ : QEdge n q ↦ bernoulliPMF p hp) x).toReal *
        ((indicatorToHypergraph x).edges.card : ℝ) =
      (n : ℝ) * (((n - 1).choose (q - 1) : ℝ) * (p : ℝ)) / (q : ℝ) := by
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [eq_div_iff hq_pos.ne']
  have hhs : ∀ x : QEdge n q → Bool,
      ((indicatorToHypergraph x).edges.card : ℝ) * (q : ℝ) =
        ∑ v : Fin n, (vertexDegree (indicatorToHypergraph x) v : ℝ) := fun x ↦ by
    have h := sum_vertexDegree_eq_q_mul_edges (indicatorToHypergraph x)
    have hR : ∑ v : Fin n, (vertexDegree (indicatorToHypergraph x) v : ℝ) =
        (q : ℝ) * ((indicatorToHypergraph x).edges.card : ℝ) := by exact_mod_cast h
    linarith
  calc (∑ x, (μ x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) * (q : ℝ)
      = ∑ x, (μ x).toReal * (((indicatorToHypergraph x).edges.card : ℝ) * (q : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ x, ∑ v : Fin n, (μ x).toReal * (vertexDegree (indicatorToHypergraph x) v : ℝ) := by
        refine Finset.sum_congr rfl fun x _ ↦ by rw [hhs x, Finset.mul_sum]
    _ = ∑ v : Fin n, ∑ x, (μ x).toReal * (vertexDegree (indicatorToHypergraph x) v : ℝ) :=
        Finset.sum_comm
    _ = ∑ _v : Fin n, ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) :=
        Finset.sum_congr rfl fun v _ ↦ er_expect_vertexDegree hq hqn p hp v
    _ = (n : ℝ) * (((n - 1).choose (q - 1) : ℝ) * (p : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Case-2 Refutation 1 of Theorem `thm:algo_limit` (`main.tex:329-332, 92-94`) — Fixed Signs**:
`regularityGatedAllPlus` is a single parameter-independent `2`-local isomorphism-invariant
algorithm (`IsPLocal 2 ∧ IsIsoInvariant`) that:
1. Satisfies fraction `1` (`E[maxQXorsatCost] = |E(H)|`) on **every** `D`-regular `q`-uniform
   hypergraph (`D ≥ 1`) with `+1` signs; yet
2. On `G^q_{ER}(n, p)` with `2 ≤ q`, `2 * q ≤ n`, `0 < p ≤ 1/2`, and mean degree
   `λ = (n - 1).choose (q - 1) * p`, achieves expected satisfied cost at most
   `E[|E(H)|] * (1 / 2 + 8 / √λ)`. -/
theorem refute_thm_algo_limit_fixed_signs {n q : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n)
    (p : ℝ≥0) (hp0 : 0 < p) (hp_half : (p : ℝ) ≤ 1 / 2) :
    let lam : ℝ := ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)
    let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p (by exact_mod_cast (by linarith : (p : ℝ) ≤ 1)))
    IsPLocal 2 (regularityGatedAllPlus (n := n) (q := q)) ∧
    IsIsoInvariant (regularityGatedAllPlus (n := n) (q := q)) ∧
    (∀ (D : ℕ) (H : UniformHypergraph q (Fin n)), 1 ≤ D → IsDRegular H D →
      ∑ z : SpinString n,
        (regularityGatedAllPlus (allPlusSigned H) z).toReal *
          maxQXorsatCost H (allPlusSigned H).weights z = (H.edges.card : ℝ)) ∧
    (∑ x : QEdge n q → Bool, (μ x).toReal *
      ∑ z : SpinString n,
        (regularityGatedAllPlus (allPlusSigned (indicatorToHypergraph x)) z).toReal *
          maxQXorsatCost (indicatorToHypergraph x)
            (allPlusSigned (indicatorToHypergraph x)).weights z ≤
      (∑ x : QEdge n q → Bool, (μ x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) *
        (1 / 2 + 8 / Real.sqrt lam)) := by
  classical
  have hp1 : p < 1 := by exact_mod_cast (by linarith : (p : ℝ) < 1)
  refine ⟨regularityGatedAllPlus_isPLocal, regularityGatedAllPlus_isIsoInvariant,
    fun D H hD hreg ↦ regularityGatedAllPlus_regular_exact H hreg hD, ?_⟩
  let lam : ℝ := ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)
  let μ := pi (fun _ : QEdge n q ↦ bernoulliPMF p hp1.le)
  -- Pointwise bound on `E_z[maxQXorsatCost H (+1) z]` for any `H`
  have hpt : ∀ H : UniformHypergraph q (Fin n),
      ∑ z : SpinString n,
        (regularityGatedAllPlus (allPlusSigned H) z).toReal *
          maxQXorsatCost H (allPlusSigned H).weights z ≤
      (H.edges.card : ℝ) / 2 +
        (1 / (2 * (q : ℝ))) *
          ∑ v : Fin n, (vertexDegree H v : ℝ) * (if passesRegGate H v then (1 : ℝ) else 0) := by
    intro H
    let ν : Fin n → PMF Bool := fun v ↦
      if passesRegGate H v then PMF.pure true else uniformOfFintype Bool
    have hA : regularityGatedAllPlus (allPlusSigned H) = pi ν := rfl
    have hsum1 : ∑ z : SpinString n, ((pi ν) z).toReal = 1 := by
      have h := PMF.tsum_coe (pi ν)
      rw [tsum_fintype] at h
      rw [← ENNReal.toReal_sum (fun z _ ↦ PMF.apply_ne_top _ _), h, ENNReal.toReal_one]
    rw [hA]
    have hswap :
        ∑ z : SpinString n, ((pi ν) z).toReal * maxQXorsatCost H (allPlusSigned H).weights z =
          ∑ e ∈ H.edges,
            ∑ z : SpinString n, ((pi ν) z).toReal * ((1 + clauseParity e z) / 2) := by
      simp_rw [maxQXorsatCost_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      have hw : (allPlusSigned H).weights e = true := by simp [allPlusSigned, he]
      rw [hw, spinSign_true, one_mul]
    rw [hswap]
    have hedge : ∀ e ∈ H.edges,
        ∑ z : SpinString n, ((pi ν) z).toReal * ((1 + clauseParity e z) / 2) ≤
          1 / 2 + (1 / (2 * (q : ℝ))) *
            ∑ v ∈ e, if passesRegGate H v then (1 : ℝ) else 0 := by
      intro e he
      by_cases hall : ∀ v ∈ e, passesRegGate H v
      · have hle1 : ∑ z : SpinString n, ((pi ν) z).toReal * ((1 + clauseParity e z) / 2) ≤ 1 := by
          calc ∑ z : SpinString n, ((pi ν) z).toReal * ((1 + clauseParity e z) / 2)
              ≤ ∑ z : SpinString n, ((pi ν) z).toReal * 1 := by
                refine Finset.sum_le_sum fun z _ ↦
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                have habs := abs_clauseParity e z
                linarith [(abs_le.mp habs.le).2]
            _ = 1 := by simpa using hsum1
        have hsum_e : ∑ v ∈ e, (if passesRegGate H v then (1 : ℝ) else 0) = (q : ℝ) := by
          calc ∑ v ∈ e, (if passesRegGate H v then (1 : ℝ) else 0)
              = ∑ _v ∈ e, (1 : ℝ) := Finset.sum_congr rfl fun v hv ↦ by simp [hall v hv]
            _ = (q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, H.edge_card e he]
        have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hsum_e]
        have heq1 : 1 / 2 + 1 / (2 * (q : ℝ)) * (q : ℝ) = 1 := by field_simp [hqne]; ring
        linarith
      · push Not at hall
        obtain ⟨v, hve, hnot⟩ := hall
        have huni : ν v = uniformOfFintype Bool := by simp [ν, hnot]
        have hpar0 := pi_expect_clauseParity_eq_zero ν e hve huni
        have hhalf : ∑ z : SpinString n, ((pi ν) z).toReal * ((1 + clauseParity e z) / 2) =
          1 / 2 := by
          calc ∑ z : SpinString n, ((pi ν) z).toReal * ((1 + clauseParity e z) / 2)
              = (1 / 2) * (∑ z : SpinString n, ((pi ν) z).toReal) +
                  (1 / 2) * (∑ z : SpinString n, ((pi ν) z).toReal * clauseParity e z) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ ↦ by ring
            _ = 1 / 2 := by rw [hsum1, hpar0]; ring
        rw [hhalf]
        have hnn : 0 ≤ (1 / (2 * (q : ℝ))) * ∑ v ∈ e, if passesRegGate H v then (1 : ℝ) else 0 := by
          refine mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        linarith
    calc ∑ e ∈ H.edges, ∑ z : SpinString n, ((pi ν) z).toReal * ((1 + clauseParity e z) / 2)
        ≤ ∑ e ∈ H.edges, (1 / 2 + (1 / (2 * (q : ℝ))) *
            ∑ v ∈ e, if passesRegGate H v then (1 : ℝ) else 0) := Finset.sum_le_sum hedge
      _ = (H.edges.card : ℝ) / 2 + (1 / (2 * (q : ℝ))) *
            ∑ e ∈ H.edges, ∑ v ∈ e, if passesRegGate H v then (1 : ℝ) else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ = (H.edges.card : ℝ) / 2 + (1 / (2 * (q : ℝ))) *
            ∑ v : Fin n, (vertexDegree H v : ℝ) * (if passesRegGate H v then (1 : ℝ) else 0) := by
          congr 2
          have hdouble :
              ∑ e ∈ H.edges, ∑ v ∈ e, (if passesRegGate H v then (1 : ℝ) else 0) =
                ∑ e ∈ H.edges, ∑ v : Fin n,
                  if v ∈ e then (if passesRegGate H v then (1 : ℝ) else 0) else 0 := by
            refine Finset.sum_congr rfl fun e _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
          rw [hdouble, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, vertexDegree_eq_card_filter]
  -- Bound the anti-concentration factor `8 / √((n - 2).choose (q - 1) * p * (1 - p)) ≤ 16 / √lam`
  have hlam_pos : 0 < lam := by
    have hch : 0 < (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
    have hp' : (0 : ℝ) < (p : ℝ) := NNReal.coe_pos.mpr hp0
    have hchR : (0 : ℝ) < ((n - 1).choose (q - 1) : ℝ) := Nat.cast_pos.mpr hch
    positivity
  have hfactor :
      8 / Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ≤
        16 / Real.sqrt lam := by
    have hch2 : lam / 4 ≤ ((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
      have h1 : ((n - 1).choose (q - 1) : ℝ) ≤ 2 * ((n - 2).choose (q - 1) : ℝ) := by
        exact_mod_cast choose_pred_le_two_mul hq hn
      have hp' : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
      have hlam_eq : lam = ((n - 1).choose (q - 1) : ℝ) * (p : ℝ) := rfl
      have h1p : lam ≤ 2 * (((n - 2).choose (q - 1) : ℝ) * (p : ℝ)) := by
        rw [hlam_eq]; nlinarith
      nlinarith
    have hsq : Real.sqrt lam / 2 ≤
        Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
      have h1 : Real.sqrt (lam / 4) ≤
          Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
        Real.sqrt_le_sqrt hch2
      rwa [Real.sqrt_div hlam_pos.le, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    have hsq_pos : 0 < Real.sqrt lam / 2 := div_pos (Real.sqrt_pos.mpr hlam_pos) (by norm_num)
    calc 8 / Real.sqrt (((n - 2).choose (q - 1) : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
        ≤ 8 / (Real.sqrt lam / 2) := div_le_div_of_nonneg_left (by norm_num) hsq_pos hsq
      _ = 16 / Real.sqrt lam := by ring
  -- Take expectation over `x ∼ μ`
  have hEedges := er_expect_edges_card (n := n) (q := q) (by omega) (by omega) p hp1.le
  calc ∑ x, (μ x).toReal * ∑ z,
        (regularityGatedAllPlus (allPlusSigned (indicatorToHypergraph x)) z).toReal *
          maxQXorsatCost (indicatorToHypergraph x)
            (allPlusSigned (indicatorToHypergraph x)).weights z
      ≤ ∑ x, (μ x).toReal * (((indicatorToHypergraph x).edges.card : ℝ) / 2 +
          (1 / (2 * (q : ℝ))) * ∑ v : Fin n, (vertexDegree (indicatorToHypergraph x) v : ℝ) *
            (if passesRegGate (indicatorToHypergraph x) v then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt _) ENNReal.toReal_nonneg
    _ = (∑ x, (μ x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) / 2 +
          (1 / (2 * (q : ℝ))) * ∑ v : Fin n, ∑ x,
            (μ x).toReal * ((vertexDegree (indicatorToHypergraph x) v : ℝ) *
              (if passesRegGate (indicatorToHypergraph x) v then (1 : ℝ) else 0)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ by ring
        · simp_rw [← mul_assoc, mul_comm _ (1 / (2 * (q : ℝ))), mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ ≤ (∑ x, (μ x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) / 2 +
          (1 / (2 * (q : ℝ))) * ∑ _v : Fin n, (16 / Real.sqrt lam) * lam := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ ?_)
          (show (0 : ℝ) ≤ 1 / (2 * (q : ℝ)) by positivity))
        have h1 := er_expect_weight_mul_passesRegGate_le hq (by omega) p hp0 hp1 v
          (fun d ↦ (d : ℝ)) (fun d ↦ Nat.cast_nonneg d)
        dsimp only at h1
        have hdeg := er_expect_vertexDegree (n := n) (q := q) (by omega) (by omega) p hp1.le v
        rw [hdeg] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hfactor hlam_pos.le)
    _ = (∑ x, (μ x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) *
          (1 / 2 + 8 / Real.sqrt lam) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hEq : ∑ x, (μ x).toReal * ((indicatorToHypergraph x).edges.card : ℝ) =
            (n : ℝ) * lam / (q : ℝ) := hEedges
        rw [hEq]; ring

/-- Complete `q`-uniform hypergraph on `Fin n` (all `q`-element subsets). -/
def completeUniformHypergraph (n q : ℕ) : UniformHypergraph q (Fin n) where
  edges := Finset.univ.filter (fun e : Finset (Fin n) ↦ e.card = q)
  edge_card := fun _ he ↦ (Finset.mem_filter.mp he).2

/-- `completeUniformHypergraph n q` is `((n - 1).choose (q - 1))`-regular for `1 ≤ q ≤ n`. -/
theorem isDRegular_completeUniformHypergraph {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) :
    IsDRegular (completeUniformHypergraph n q) ((n - 1).choose (q - 1)) := by
  rw [isDRegular_iff]
  intro v
  rw [vertexDegree_eq_card_filter]
  have hbij :
      ((completeUniformHypergraph n q).edges.filter (v ∈ ·)).card =
        (Finset.univ.filter (fun e : QEdge n q ↦ v ∈ e.1)).card := by
    refine Finset.card_bij
      (fun e he ↦ ⟨e, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ ⟨e.1, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, (Finset.mem_filter.mp he).2⟩, rfl⟩)
  rw [hbij, card_qEdges_containing hq hqn v]

/-- `completeUniformHypergraph n q` has `n.choose q` hyperedges. -/
theorem completeUniformHypergraph_edges_card (n q : ℕ) :
    (completeUniformHypergraph n q).edges.card = n.choose q := by
  have hbij : (completeUniformHypergraph n q).edges.card =
    (Finset.univ : Finset (QEdge n q)).card :=
    Finset.card_bij (fun e he ↦ ⟨e, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e _ ↦ ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
  rw [hbij, Finset.card_univ, card_qEdge]

/-- **Literal negation of fixed-sign local-algorithm transfer (`thm:algo_limit`,
`main.tex:329-332`)**: for every `q ≥ 2`, `n ≥ 2 * q`, `0 < p ≤ 1/2`, and any sub-optimal
fraction `η < 1`, it is false that every `2`-local isomorphism-invariant algorithm `A` achieving
expected Max-`q`-XORSAT fraction at most `1/2 + 8 / √λ` on `G^q_{ER}(n, p)` also achieves expected
fraction at most `η` on every `D`-regular `q`-uniform hypergraph (`1 ≤ D`). -/
theorem not_thm_algo_limit_fixed_signs {n q : ℕ} (hq : 2 ≤ q) (hn : 2 * q ≤ n)
    (p : ℝ≥0) (hp0 : 0 < p) (hp_half : (p : ℝ) ≤ 1 / 2) {η : ℝ} (hη : η < 1) :
    let lam : ℝ := ((n - 1).choose (q - 1) : ℝ) * (p : ℝ)
    let μ := pi (fun _ : QEdge n q ↦
      bernoulliPMF p (by exact_mod_cast (by linarith : (p : ℝ) ≤ 1)))
    ¬ (∀ (A : SignedHypergraph n q → PMF (SpinString n)),
        IsPLocal 2 A → IsIsoInvariant A →
        (∑ x : QEdge n q → Bool, (μ x).toReal *
          ∑ z : SpinString n,
            (A (allPlusSigned (indicatorToHypergraph x)) z).toReal *
              maxQXorsatCost (indicatorToHypergraph x)
                (allPlusSigned (indicatorToHypergraph x)).weights z ≤
          (∑ x : QEdge n q → Bool, (μ x).toReal * ((indicatorToHypergraph x).edges.card : ℝ)) *
            (1 / 2 + 8 / Real.sqrt lam)) →
        ∀ (D : ℕ) (H : UniformHypergraph q (Fin n)), 1 ≤ D → IsDRegular H D →
          ∑ z : SpinString n,
            (A (allPlusSigned H) z).toReal * maxQXorsatCost H (allPlusSigned H).weights z ≤
              η * (H.edges.card : ℝ)) := by
  intro lam μ htrans
  obtain ⟨hloc, hiso, hreg_exact, her⟩ := refute_thm_algo_limit_fixed_signs hq hn p hp0 hp_half
  have hD : 1 ≤ (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
  have hreg := isDRegular_completeUniformHypergraph (n := n) (q := q) (by omega) (by omega)
  have hle := htrans regularityGatedAllPlus hloc hiso her
    ((n - 1).choose (q - 1)) (completeUniformHypergraph n q) hD hreg
  rw [hreg_exact _ _ hD hreg] at hle
  have hcard_pos : (0 : ℝ) < ((completeUniformHypergraph n q).edges.card : ℝ) := by
    rw [completeUniformHypergraph_edges_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  nlinarith
end

end Papers.arxiv_2404_06087
