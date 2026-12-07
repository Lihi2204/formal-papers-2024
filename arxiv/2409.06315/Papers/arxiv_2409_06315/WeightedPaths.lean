module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Montserrat Casals‐Ruiz, Ilya Kazachkov,
   Mallika Roy, "Presentation of kernels of rational characters of right‐angled Artin groups",
   arXiv:2409.06315v1, https://arxiv.org/abs/2409.06315, DOI: https://doi.org/10.1112/blms.70090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2409_06315.ReidemeisterSchreier

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Weighted Path Generation for Rational Characters of RAAGs

Building on the Reidemeister--Schreier generators from
`Papers.arxiv_2409_06315.ReidemeisterSchreier`, this module formalizes weight least common
multiples, weighted edges and walks in the living subgraph `livingGraph Γ φ`, explicit telescoping
products, subgroup closure membership lemmas, and concrete `[Nontrivial]` witnesses under standard
Lean axioms.

## Main declarations

* `lcmWeight`, `edgeLcm`, `walkLcm`, `rMax`: least common multiples of vertex weights globally,
  along edges, and along walks, together with the maximum Bézout exponent magnitude.
* `weightedEdge`, `weightedWalk`, `weightedEdge_swap`, `weightedEdge_neg`, `weightedEdge_zpow`,
  `weightedEdge_mem_ker`, `weightedWalk_append`, `weightedWalk_reverse`,
  `weightedWalk_eq_weightedEdge`: weighted edges and walks in `Γ.RightAngledArtinGroup`.
* `prod_rsGen_range_shift`, `weightedEdge_edgeLcm_eq_prod`, `weightedEdge_edgeLcm_mem_closure`,
  `closure_weightedEdge_edgeLcm_le`, `weightedEdge_mem_closure`, `weightedWalk_mem_closure`:
  telescoping products of Reidemeister--Schreier generators and subgroup closure membership.
* `k2TwoThreeChar`, `witness_k2_two_three`, `witness_living_and_signFlip`: concrete `[Nontrivial]`
  witnesses on `K₂`.

## Source correspondence

Anchors refer to `main.tex` (lines 585--644):

* Notation (lines 585--601, 643): `lcmWeight`, `edgeLcm`, `walkLcm`, `rMax`, `weightedEdge`,
  `weightedWalk`, `weightedEdge_swap`, `weightedWalk_reverse`, `weightedEdge_zpow`.
* Lemma 3.8 (lines 604--614): `weightedEdge_edgeLcm_eq_prod`, `weightedEdge_edgeLcm_mem_closure`,
  `closure_weightedEdge_edgeLcm_le`.
* Observation 3.9 (lines 627--631): `weightedEdge_mem_closure`.
* Lemma 3.10 (lines 635--637): `weightedWalk_mem_closure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06315

open TauCeti SimpleGraph SimpleGraph.RightAngledArtinGroup

/-! ### Weight LCMs, weighted edges and walks, and edge/path generation lemmas -/

section WeightedPaths
variable {V : Type*}

/-- Least common multiple `N` of all nonzero vertex weights `{n v | n v ≠ 0}`. -/
def lcmWeight [Fintype V] (n : V → ℕ) : ℕ := (Finset.univ.filter fun v ↦ n v ≠ 0).lcm n
theorem lcmWeight_def [Fintype V] (n : V → ℕ) :
    lcmWeight n = (Finset.univ.filter fun v ↦ n v ≠ 0).lcm n := by rw [lcmWeight]

/-- `lcmWeight n` is always strictly positive. -/
theorem lcmWeight_pos [Fintype V] (n : V → ℕ) : 0 < lcmWeight n := by
  rw [Nat.pos_iff_ne_zero, lcmWeight_def, Finset.lcm_ne_zero_iff]
  exact fun v hv ↦ (Finset.mem_filter.mp hv).2

/-- Every nonzero weight `n v` divides `lcmWeight n`. -/
theorem dvd_lcmWeight [Fintype V] {n : V → ℕ} {v : V} (hv : n v ≠ 0) : n v ∣ lcmWeight n :=
  Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

/-- Every nonzero weight `n v` is at most `lcmWeight n`. -/
theorem le_lcmWeight [Fintype V] {n : V → ℕ} {v : V} (hv : n v ≠ 0) : n v ≤ lcmWeight n :=
  Nat.le_of_dvd (lcmWeight_pos n) (dvd_lcmWeight hv)

/-- Least common multiple `N_{u, v} = lcm (n u) (n v)`. -/
def edgeLcm (n : V → ℕ) (u v : V) : ℕ := Nat.lcm (n u) (n v)
theorem edgeLcm_def (n : V → ℕ) (u v : V) : edgeLcm n u v = Nat.lcm (n u) (n v) := by rw [edgeLcm]

/-- `edgeLcm` is symmetric in its vertex arguments. -/
theorem edgeLcm_comm (n : V → ℕ) (u v : V) : edgeLcm n u v = edgeLcm n v u := Nat.lcm_comm _ _

/-- Left weight divides `edgeLcm`. -/
theorem left_dvd_edgeLcm (n : V → ℕ) (u v : V) : n u ∣ edgeLcm n u v := Nat.dvd_lcm_left _ _

/-- Right weight divides `edgeLcm`. -/
theorem right_dvd_edgeLcm (n : V → ℕ) (u v : V) : n v ∣ edgeLcm n u v := Nat.dvd_lcm_right _ _

/-- `edgeLcm n u v` is positive when both `n u` and `n v` are nonzero. -/
theorem edgeLcm_pos {n : V → ℕ} {u v : V} (hu : n u ≠ 0) (hv : n v ≠ 0) : 0 < edgeLcm n u v :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero hu hv)

/-- `edgeLcm n u v` divides `lcmWeight n` whenever `n u` and `n v` are nonzero. -/
theorem edgeLcm_dvd_lcmWeight [Fintype V] {n : V → ℕ} {u v : V} (hu : n u ≠ 0) (hv : n v ≠ 0) :
    edgeLcm n u v ∣ lcmWeight n := Nat.lcm_dvd (dvd_lcmWeight hu) (dvd_lcmWeight hv)

private lemma natWeight_ne_zero_of_mem_livingVerts {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) {v : V} (hv : v ∈ livingVerts Γ φ) : n v ≠ 0 := by
  have h := mem_livingVerts_iff_vertexWeight_ne_zero.mp hv
  rw [← hn v] at h; exact Int.natCast_ne_zero.mp h

/-- Least common multiple `N(p)` of the weights `n v` along a walk `p` in `livingGraph Γ φ`. -/
def walkLcm {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ)
    {u v : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u v) : ℕ :=
  p.support.foldr (fun x acc ↦ Nat.lcm (n x.1) acc) 1
theorem walkLcm_def {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    (n : V → ℕ) {u v : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u v) :
    walkLcm n p = p.support.foldr (fun x acc ↦ Nat.lcm (n x.1) acc) 1 := by rw [walkLcm]
@[simp, grind =] theorem walkLcm_nil {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) (u : livingVerts Γ φ) :
    walkLcm n (SimpleGraph.Walk.nil (G := livingGraph Γ φ) (u := u)) = n u.1 := by simp [walkLcm]
@[simp, grind =] theorem walkLcm_cons {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {u v w : livingVerts Γ φ}
    (h : (livingGraph Γ φ).Adj u v) (p : (livingGraph Γ φ).Walk v w) :
    walkLcm n (SimpleGraph.Walk.cons h p) = Nat.lcm (n u.1) (walkLcm n p) := by
  rw [walkLcm_def, walkLcm_def]; rfl

private lemma foldr_lcm_dvd_iff {α : Type*} (f : α → ℕ) (l : List α) (k : ℕ) :
    l.foldr (fun x acc ↦ Nat.lcm (f x) acc) 1 ∣ k ↔ ∀ x ∈ l, f x ∣ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp, Nat.lcm_dvd_iff, ih]

/-- For every vertex `x` in `p.support`, `n x.1` divides `walkLcm n p`. -/
theorem dvd_walkLcm_of_mem_support {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {u v : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u v) {x : livingVerts Γ φ} (hx : x ∈ p.support) :
    n x.1 ∣ walkLcm n p :=
  (foldr_lcm_dvd_iff (fun y : livingVerts Γ φ ↦ n y.1) p.support (walkLcm n p)).mp dvd_rfl x hx

/-- `walkLcm` of a concatenated walk is the lcm of the two subwalk lcms. -/
theorem walkLcm_append {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    (n : V → ℕ) {u v w : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u v)
    (q : (livingGraph Γ φ).Walk v w) :
    walkLcm n (p.append q) = Nat.lcm (walkLcm n p) (walkLcm n q) := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.nil_append, walkLcm_nil]
    exact (Nat.lcm_eq_right (dvd_walkLcm_of_mem_support n q q.start_mem_support)).symm
  | cons h p ih =>
    rw [SimpleGraph.Walk.cons_append, walkLcm_cons, walkLcm_cons, ih, Nat.lcm_assoc]

/-- Reversing a walk preserves `walkLcm`. -/
theorem walkLcm_reverse {Γ : SimpleGraph V} {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ}
    (n : V → ℕ) {u v : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u v) :
    walkLcm n p.reverse = walkLcm n p := by
  apply Nat.dvd_antisymm <;> (rw [walkLcm_def, foldr_lcm_dvd_iff]; intro x hx)
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact dvd_walkLcm_of_mem_support n p hx
  · apply dvd_walkLcm_of_mem_support n p.reverse
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]

/-- `edgeLcm` of the first step divides `walkLcm` of a cons walk. -/
theorem edgeLcm_dvd_walkLcm_cons {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {u v w : livingVerts Γ φ}
    (h : (livingGraph Γ φ).Adj u v) (p : (livingGraph Γ φ).Walk v w) :
    edgeLcm n u.1 v.1 ∣ walkLcm n (SimpleGraph.Walk.cons h p) := by
  rw [edgeLcm_def, walkLcm_cons]
  exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
    ((dvd_walkLcm_of_mem_support n p p.start_mem_support).trans (Nat.dvd_lcm_right _ _))

/-- `walkLcm` of the tail divides `walkLcm` of a cons walk. -/
theorem walkLcm_dvd_walkLcm_cons {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) {u v w : livingVerts Γ φ}
    (h : (livingGraph Γ φ).Adj u v) (p : (livingGraph Γ φ).Walk v w) :
    walkLcm n p ∣ walkLcm n (SimpleGraph.Walk.cons h p) := Nat.dvd_lcm_right _ _

/-- `walkLcm n p` divides `lcmWeight n` whenever `n` agrees with `vertexWeight Γ φ`. -/
theorem walkLcm_dvd_lcmWeight [Fintype V] {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (hn : ∀ v, (n v : ℤ) = vertexWeight Γ φ v) {u v : livingVerts Γ φ}
    (p : (livingGraph Γ φ).Walk u v) : walkLcm n p ∣ lcmWeight n := by
  rw [walkLcm_def, foldr_lcm_dvd_iff]
  exact fun x _ ↦ dvd_lcmWeight (natWeight_ne_zero_of_mem_livingVerts hn x.2)

/-- Maximum absolute value `r = max {|r_0|, ..., |r_{ℓ - 1}|}` of a Bézout exponent tuple. -/
def rMax {ℓ : ℕ} (r : Fin ℓ → ℤ) : ℕ := Finset.univ.sup fun i ↦ (r i).natAbs
theorem rMax_def {ℓ : ℕ} (r : Fin ℓ → ℤ) :
    rMax r = Finset.univ.sup fun i ↦ (r i).natAbs := by rw [rMax]

/-- Every exponent absolute value is bounded by `rMax r`. -/
theorem natAbs_le_rMax {ℓ : ℕ} (r : Fin ℓ → ℤ) (i : Fin ℓ) : (r i).natAbs ≤ rMax r :=
  Finset.le_sup (f := fun j ↦ (r j).natAbs) (Finset.mem_univ i)

/-- `rMax r` is positive when `0 < ℓ` and all `r i` are nonzero. -/
theorem rMax_pos {ℓ : ℕ} {r : Fin ℓ → ℤ} (hℓ : 0 < ℓ) (hr : ∀ i, r i ≠ 0) : 0 < rMax r :=
  lt_of_lt_of_le (Int.natAbs_pos.mpr (hr ⟨0, hℓ⟩)) (natAbs_le_rMax r ⟨0, hℓ⟩)

/-- Weighted edge element `e_{u, v}^m = a_u^(m / n_u) * a_v^(-(m / n_v))`. -/
noncomputable def weightedEdge (Γ : SimpleGraph V) (n : V → ℕ) (u v : V) (m : ℤ) :
    Γ.RightAngledArtinGroup :=
  Γ.raagGen u ^ (m / (n u : ℤ)) * (Γ.raagGen v) ^ (-(m / (n v : ℤ)))
theorem weightedEdge_def (Γ : SimpleGraph V) (n : V → ℕ) (u v : V) (m : ℤ) :
    weightedEdge Γ n u v m =
      Γ.raagGen u ^ (m / (n u : ℤ)) * (Γ.raagGen v) ^ (-(m / (n v : ℤ))) := by rw [weightedEdge]
@[simp, grind =] theorem weightedEdge_zero (Γ : SimpleGraph V) (n : V → ℕ) (u v : V) :
    weightedEdge Γ n u v 0 = 1 := by simp [weightedEdge]
@[simp, grind =] theorem weightedEdge_self (Γ : SimpleGraph V) (n : V → ℕ) (u : V) (m : ℤ) :
    weightedEdge Γ n u u m = 1 := by simp [weightedEdge]

/-- Swapping the endpoints of a weighted edge inverts it: `e_{u, v}^m = (e_{v, u}^m)⁻¹`. -/
theorem weightedEdge_swap (Γ : SimpleGraph V) (n : V → ℕ) (u v : V) (m : ℤ) :
    (weightedEdge Γ n v u m)⁻¹ = weightedEdge Γ n u v m := by simp [weightedEdge]

/-- For adjacent vertices with `(n u : ℤ) ∣ m` and `(n v : ℤ) ∣ m`, `e_{u, v}^{-m} = e_{v, u}^m`.
-/
theorem weightedEdge_neg {Γ : SimpleGraph V} {n : V → ℕ} {u v : V} (hadj : Γ.Adj u v) {m : ℤ}
    (hdu : (n u : ℤ) ∣ m) (hdv : (n v : ℤ) ∣ m) :
    weightedEdge Γ n u v (-m) = weightedEdge Γ n v u m := by
  rw [weightedEdge_def, weightedEdge_def, Int.neg_ediv_of_dvd hdu,
    Int.neg_ediv_of_dvd hdv, neg_neg]
  exact ((Γ.commute_raagGen_of_adj hadj).zpow_zpow _ _).eq

/-- Scaling the weight of a weighted edge on adjacent living vertices by `t : ℤ` raises it to the
`t`-th power. -/
theorem weightedEdge_zpow {Γ : SimpleGraph V} {n : V → ℕ} {u v : V} (hadj : Γ.Adj u v)
    (hu : 0 < n u) (hv : 0 < n v) {m : ℤ} (hm : (edgeLcm n u v : ℤ) ∣ m) (t : ℤ) :
    weightedEdge Γ n u v (t * m) = (weightedEdge Γ n u v m) ^ t := by
  rcases (Int.ofNat_dvd.mpr (left_dvd_edgeLcm n u v)).trans hm with ⟨qu, hqu⟩
  rcases (Int.ofNat_dvd.mpr (right_dvd_edgeLcm n u v)).trans hm with ⟨qv, hqv⟩
  have hnu : (n u : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hu.ne'
  have hnv : (n v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hv.ne'
  have hdiv : ∀ (w : ℤ) (hw : w ≠ 0) (q : ℤ),
      m = w * q → m / w = q ∧ (t * m) / w = q * t := fun w hw q hmq ↦ by
    refine ⟨by rw [hmq, Int.mul_ediv_cancel_left q hw], ?_⟩
    rw [hmq, show t * (w * q) = w * (q * t) by ring, Int.mul_ediv_cancel_left _ hw]
  obtain ⟨hu1, hu2⟩ := hdiv (n u : ℤ) hnu qu hqu
  obtain ⟨hv1, hv2⟩ := hdiv (n v : ℤ) hnv qv hqv
  rw [weightedEdge_def, weightedEdge_def, hu1, hu2, hv1, hv2, ← neg_mul, zpow_mul, zpow_mul]
  exact (((Γ.commute_raagGen_of_adj hadj).zpow_zpow qu (-qv)).mul_zpow t).symm

/-- Every weighted edge with weight divisible by `edgeLcm n u v` lies in `φ.ker`. -/
theorem weightedEdge_mem_ker {Γ : SimpleGraph V}
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} {n : V → ℕ}
    (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) {u v : V}
    (hu : 0 < n u) (hv : 0 < n v) {m : ℤ} (hm : (edgeLcm n u v : ℤ) ∣ m) :
    weightedEdge Γ n u v m ∈ φ.ker := by
  rcases (Int.ofNat_dvd.mpr (left_dvd_edgeLcm n u v)).trans hm with ⟨qu, hqu⟩
  rcases (Int.ofNat_dvd.mpr (right_dvd_edgeLcm n u v)).trans hm with ⟨qv, hqv⟩
  have hdiv_u : m / (n u : ℤ) = qu := by
    rw [hqu, Int.mul_ediv_cancel_left qu (Int.natCast_ne_zero.mpr hu.ne')]
  have hdiv_v : m / (n v : ℤ) = qv := by
    rw [hqv, Int.mul_ediv_cancel_left qv (Int.natCast_ne_zero.mpr hv.ne')]
  rw [MonoidHom.mem_ker, weightedEdge_def, hdiv_u, hdiv_v, map_mul, map_zpow, map_zpow,
    ← ofAdd_vertexWeight, ← ofAdd_vertexWeight, ← hn u, ← hn v, ← ofAdd_zsmul, ← ofAdd_zsmul,
    ← ofAdd_add, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id]
  have hzero : qu * (n u : ℤ) + -qv * (n v : ℤ) = 0 := by
    have heq : (n u : ℤ) * qu = (n v : ℤ) * qv := hqu.symm.trans hqv; linarith
  rw [hzero]; rfl

/-- Weighted walk element `p^m` obtained by multiplying weighted edges along a walk `p`. -/
noncomputable def weightedWalk (Γ : SimpleGraph V)
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ) :
    ∀ {u v : livingVerts Γ φ}, (livingGraph Γ φ).Walk u v → ℤ → Γ.RightAngledArtinGroup
  | _, _, .nil, _ => 1
  | u, _, .cons (v := w) _ p, m => weightedEdge Γ n u.1 w.1 m * weightedWalk Γ n p m
@[simp, grind =] theorem weightedWalk_nil (Γ : SimpleGraph V)
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ)
    (u : livingVerts Γ φ) (m : ℤ) :
    weightedWalk Γ n (SimpleGraph.Walk.nil (G := livingGraph Γ φ) (u := u)) m = 1 := by
  rw [weightedWalk]
@[simp, grind =] theorem weightedWalk_cons (Γ : SimpleGraph V)
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ)
    {u v w : livingVerts Γ φ} (h : (livingGraph Γ φ).Adj u v)
    (p : (livingGraph Γ φ).Walk v w) (m : ℤ) :
    weightedWalk Γ n (SimpleGraph.Walk.cons h p) m =
      weightedEdge Γ n u.1 v.1 m * weightedWalk Γ n p m := by rw [weightedWalk]

/-- `weightedWalk` is multiplicative under walk concatenation. -/
theorem weightedWalk_append (Γ : SimpleGraph V)
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ)
    {u v w : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u v)
    (q : (livingGraph Γ φ).Walk v w) (m : ℤ) :
    weightedWalk Γ n (p.append q) m = weightedWalk Γ n p m * weightedWalk Γ n q m := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.cons_append, weightedWalk_cons, weightedWalk_cons, ih, mul_assoc]

/-- Reversing a walk inverts its weighted walk element: `(p.reverse)^m = (p^m)⁻¹`. -/
theorem weightedWalk_reverse (Γ : SimpleGraph V)
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ)
    {u v : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u v) (m : ℤ) :
    weightedWalk Γ n p.reverse m = (weightedWalk Γ n p m)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, weightedWalk_append, weightedWalk_cons,
      weightedWalk_cons, weightedWalk_nil, mul_one, ih, ← weightedEdge_swap Γ n, mul_inv_rev]

/-- Along any walk from `u` to `v`, `weightedWalk` telescopes to `weightedEdge Γ n u.1 v.1 m`. -/
theorem weightedWalk_eq_weightedEdge (Γ : SimpleGraph V)
    {φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ} (n : V → ℕ)
    {u v : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u v) (m : ℤ) :
    weightedWalk Γ n p m = weightedEdge Γ n u.1 v.1 m := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [weightedWalk_cons, ih, weightedEdge_def, weightedEdge_def, weightedEdge_def]; group

/-- Shifted telescoping product of consecutive Reidemeister--Schreier generators along `v`. -/
theorem prod_rsGen_range_shift (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (n : V → ℤ) (x : ℤ) (v : V) (k : ℕ) :
    ((List.range k).map fun t : ℕ ↦ rsGen Γ a r n (x + (t : ℤ) * n v, v)).prod =
      transversalElem Γ a r x * Γ.raagGen v ^ k *
        (transversalElem Γ a r (x + (k : ℤ) * n v))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, rsGen_def]
    have hidx : x + (k : ℤ) * n v + n v = x + ((k + 1 : ℕ) : ℤ) * n v := by push_cast; ring
    rw [hidx, pow_succ]; group

/-- Explicit telescoping product formula for LCM-weighted edges: for vertices `u, v` with positive
weights, `e_{u, v}^{N_{u, v}}` factors as
`x_{0, u} ⋯ x_{N_{u, v} - n_u, u} x_{N_{u, v} - n_v, v}⁻¹ ⋯ x_{0, v}⁻¹`. -/
theorem weightedEdge_edgeLcm_eq_prod (Γ : SimpleGraph V) {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ)
    (n : V → ℕ) {u v : V} (hu : 0 < n u) (hv : 0 < n v) :
    weightedEdge Γ n u v (edgeLcm n u v) =
      ((List.range (edgeLcm n u v / n u)).map
          fun t : ℕ ↦ rsGen Γ a r (fun w ↦ (n w : ℤ)) ((t : ℤ) * (n u : ℤ), u)).prod *
        ((List.range (edgeLcm n u v / n v)).reverse.map
          fun t : ℕ ↦ (rsGen Γ a r (fun w ↦ (n w : ℤ)) ((t : ℤ) * (n v : ℤ), v))⁻¹).prod := by
  let Nuv : ℕ := edgeLcm n u v; let ku : ℕ := Nuv / n u; let kv : ℕ := Nuv / n v
  have hku : ku * n u = Nuv := Nat.div_mul_cancel (left_dvd_edgeLcm n u v)
  have hkv : kv * n v = Nuv := Nat.div_mul_cancel (right_dvd_edgeLcm n u v)
  have hPu : ((List.range ku).map
        fun t : ℕ ↦ rsGen Γ a r (fun w ↦ (n w : ℤ)) ((t : ℤ) * (n u : ℤ), u)).prod =
      Γ.raagGen u ^ ku * (transversalElem Γ a r (Nuv : ℤ))⁻¹ := by
    simpa [show (ku : ℤ) * (n u : ℤ) = (Nuv : ℤ) from by exact_mod_cast hku] using
      prod_rsGen_range_shift Γ a r (fun w ↦ (n w : ℤ)) 0 u ku
  have hPv : ((List.range kv).map
        fun t : ℕ ↦ rsGen Γ a r (fun w ↦ (n w : ℤ)) ((t : ℤ) * (n v : ℤ), v)).prod =
      Γ.raagGen v ^ kv * (transversalElem Γ a r (Nuv : ℤ))⁻¹ := by
    simpa [show (kv : ℤ) * (n v : ℤ) = (Nuv : ℤ) from by exact_mod_cast hkv] using
      prod_rsGen_range_shift Γ a r (fun w ↦ (n w : ℤ)) 0 v kv
  have hPv_inv : ((List.range kv).reverse.map
        fun t : ℕ ↦ (rsGen Γ a r (fun w ↦ (n w : ℤ)) ((t : ℤ) * (n v : ℤ), v))⁻¹).prod =
      transversalElem Γ a r (Nuv : ℤ) * (Γ.raagGen v ^ kv)⁻¹ := by
    have hrev : ((List.range kv).reverse.map
          fun t : ℕ ↦ (rsGen Γ a r (fun w ↦ (n w : ℤ)) ((t : ℤ) * (n v : ℤ), v))⁻¹).prod =
        (((List.range kv).map
          fun t : ℕ ↦ rsGen Γ a r (fun w ↦ (n w : ℤ)) ((t : ℤ) * (n v : ℤ), v)).prod)⁻¹ := by
      rw [List.prod_inv_reverse, ← List.map_reverse, ← List.map_reverse, List.map_map]; rfl
    rw [hrev, hPv, mul_inv_rev, inv_inv]
  have hdiv_u : (Nuv : ℤ) / (n u : ℤ) = (ku : ℤ) := by
    rw [← hku]; push_cast; exact Int.mul_ediv_cancel (ku : ℤ) (Int.natCast_ne_zero.mpr hu.ne')
  have hdiv_v : (Nuv : ℤ) / (n v : ℤ) = (kv : ℤ) := by
    rw [← hkv]; push_cast; exact Int.mul_ediv_cancel (kv : ℤ) (Int.natCast_ne_zero.mpr hv.ne')
  rw [hPu, hPv_inv, weightedEdge_def]
  change Γ.raagGen u ^ ((Nuv : ℤ) / (n u : ℤ)) * (Γ.raagGen v) ^ (-((Nuv : ℤ) / (n v : ℤ))) = _
  rw [hdiv_u, hdiv_v, zpow_natCast, zpow_neg, zpow_natCast]; group

section ClosureLemmas
variable [Fintype V] (Γ : SimpleGraph V) (φ : Γ.RightAngledArtinGroup →* Multiplicative ℤ)
  {ℓ : ℕ} (a : Fin ℓ → V) (r : Fin ℓ → ℤ) (n : V → ℕ)

/-- For living vertices `u, v ∈ livingVerts Γ φ`, the LCM-weighted edge `e_{u, v}^{N_{u, v}}`
lies in the subgroup generated by living `x_{m, i}` with `0 ≤ m < lcmWeight n`. -/
theorem weightedEdge_edgeLcm_mem_closure (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w)
    {u v : V} (hu : u ∈ livingVerts Γ φ) (hv : v ∈ livingVerts Γ φ) :
    weightedEdge Γ n u v (edgeLcm n u v) ∈
      Subgroup.closure (rsGen Γ a r (fun w ↦ (n w : ℤ)) ''
        {p : ℤ × V | 0 ≤ p.1 ∧ p.1 < (lcmWeight n : ℤ) ∧ p.2 ∈ livingVerts Γ φ}) := by
  have hu_ne := natWeight_ne_zero_of_mem_livingVerts hn hu
  have hv_ne := natWeight_ne_zero_of_mem_livingVerts hn hv
  have hu_pos : 0 < n u := Nat.pos_of_ne_zero hu_ne
  have hv_pos : 0 < n v := Nat.pos_of_ne_zero hv_ne
  have hNuv_le : edgeLcm n u v ≤ lcmWeight n :=
    Nat.le_of_dvd (lcmWeight_pos n) (edgeLcm_dvd_lcmWeight hu_ne hv_ne)
  have hstep_lt : ∀ (w : V) (hw : 0 < n w) (hw' : n w ∣ edgeLcm n u v) (t : ℕ),
      t ∈ List.range (edgeLcm n u v / n w) → (t : ℤ) * (n w : ℤ) < (lcmWeight n : ℤ) := by
    intro w hw hw' t ht; rw [List.mem_range] at ht
    have hlt : t * n w < lcmWeight n := lt_of_lt_of_le (by
      calc t * n w < (edgeLcm n u v / n w) * n w := Nat.mul_lt_mul_of_pos_right ht hw
        _ = edgeLcm n u v := Nat.div_mul_cancel hw') hNuv_le
    exact_mod_cast hlt
  rw [weightedEdge_edgeLcm_eq_prod Γ a r n hu_pos hv_pos]
  refine Subgroup.mul_mem _ (Subgroup.list_prod_mem _ fun g hg ↦ ?_)
    (Subgroup.list_prod_mem _ fun g hg ↦ ?_)
  · rcases List.mem_map.mp hg with ⟨t, ht, rfl⟩
    exact Subgroup.subset_closure ⟨((t : ℤ) * (n u : ℤ), u),
      ⟨by positivity, hstep_lt u hu_pos (left_dvd_edgeLcm n u v) t ht, hu⟩, rfl⟩
  · rcases List.mem_map.mp hg with ⟨t, ht, rfl⟩
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨((t : ℤ) * (n v : ℤ), v),
      ⟨by positivity, hstep_lt v hv_pos (right_dvd_edgeLcm n u v) t (List.mem_reverse.mp ht), hv⟩,
      rfl⟩)

/-- The subgroup generated by all `e_{u, v}^{N_{u, v}}` along edges of `Γ_L` is contained in the
subgroup generated by living `x_{m, i}` with `0 ≤ m < lcmWeight n`. -/
theorem closure_weightedEdge_edgeLcm_le (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w) :
    Subgroup.closure {g | ∃ u v : V, u ∈ livingVerts Γ φ ∧ v ∈ livingVerts Γ φ ∧ Γ.Adj u v ∧
        g = weightedEdge Γ n u v (edgeLcm n u v)} ≤
      Subgroup.closure (rsGen Γ a r (fun w ↦ (n w : ℤ)) ''
        {p : ℤ × V | 0 ≤ p.1 ∧ p.1 < (lcmWeight n : ℤ) ∧ p.2 ∈ livingVerts Γ φ}) := by
  rw [Subgroup.closure_le]; rintro g ⟨u, v, hu, hv, -, rfl⟩
  exact weightedEdge_edgeLcm_mem_closure Γ φ a r n hn hu hv

/-- For any edge `(u, v)` in `Γ_L` and `(edgeLcm n u v : ℤ) ∣ m`, `weightedEdge Γ n u v m` lies in
the subgroup generated by living `x_{k, i}` with `0 ≤ k < lcmWeight n`. -/
theorem weightedEdge_mem_closure (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w)
    {u v : V} (hu : u ∈ livingVerts Γ φ) (hv : v ∈ livingVerts Γ φ) (hadj : Γ.Adj u v)
    {m : ℤ} (hm : (edgeLcm n u v : ℤ) ∣ m) :
    weightedEdge Γ n u v m ∈
      Subgroup.closure (rsGen Γ a r (fun w ↦ (n w : ℤ)) ''
        {p : ℤ × V | 0 ≤ p.1 ∧ p.1 < (lcmWeight n : ℤ) ∧ p.2 ∈ livingVerts Γ φ}) := by
  have hu_pos : 0 < n u := Nat.pos_of_ne_zero (natWeight_ne_zero_of_mem_livingVerts hn hu)
  have hv_pos : 0 < n v := Nat.pos_of_ne_zero (natWeight_ne_zero_of_mem_livingVerts hn hv)
  rcases hm with ⟨t, rfl⟩; rw [mul_comm, weightedEdge_zpow hadj hu_pos hv_pos dvd_rfl t]
  exact Subgroup.zpow_mem _ (weightedEdge_edgeLcm_mem_closure Γ φ a r n hn hu hv) t

/-- For any walk `p` in `livingGraph Γ φ` and `(walkLcm n p : ℤ) ∣ m`, `weightedWalk Γ n p m` lies
in the subgroup generated by living `x_{k, i}` with `0 ≤ k < lcmWeight n`. -/
theorem weightedWalk_mem_closure (hn : ∀ w, (n w : ℤ) = vertexWeight Γ φ w)
    {u v : livingVerts Γ φ} (p : (livingGraph Γ φ).Walk u v) {m : ℤ}
    (hm : (walkLcm n p : ℤ) ∣ m) :
    weightedWalk Γ n p m ∈
      Subgroup.closure (rsGen Γ a r (fun w ↦ (n w : ℤ)) ''
        {q : ℤ × V | 0 ≤ q.1 ∧ q.1 < (lcmWeight n : ℤ) ∧ q.2 ∈ livingVerts Γ φ}) := by
  induction p with
  | nil => rw [weightedWalk_nil]; exact Subgroup.one_mem _
  | @cons x y z h p ih =>
    rw [weightedWalk_cons]
    exact Subgroup.mul_mem _
      (weightedEdge_mem_closure Γ φ a r n hn x.2 y.2 (livingGraph_adj.mp h)
        ((Int.ofNat_dvd.mpr (edgeLcm_dvd_walkLcm_cons n h p)).trans hm))
      (ih ((Int.ofNat_dvd.mpr (walkLcm_dvd_walkLcm_cons n h p)).trans hm))

end ClosureLemmas
end WeightedPaths

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Rational character on `A(K₂)` (`K₂ = ⊤ : SimpleGraph (Fin 2)`) with weights `(2, 3)`. -/
noncomputable def k2TwoThreeChar :
    (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup →* Multiplicative ℤ :=
  (⊤ : SimpleGraph (Fin 2)).raagLift (fun i ↦ Multiplicative.ofAdd ((![2, 3] i : ℕ) : ℤ))
    (fun _ ↦ Commute.all _ _)

/-- Concrete `[Nontrivial]` witness on `K₂` with weights `n = (2, 3)` and Bézout coefficients
`r = (-1, 1)`. -/
theorem witness_k2_two_three :
    lcmWeight (![2, 3] : Fin 2 → ℕ) = 6 ∧ edgeLcm (![2, 3] : Fin 2 → ℕ) 0 1 = 6 ∧
      rMax (![-1, 1] : Fin 2 → ℤ) = 1 ∧
      weightedEdge (⊤ : SimpleGraph (Fin 2)) (![2, 3] : Fin 2 → ℕ) 0 1 6 ≠ 1 ∧
      Nontrivial k2TwoThreeChar.ker ∧
      Nontrivial (PresentedGroup (rsRelators (⊤ : SimpleGraph (Fin 2)) (id : Fin 2 → Fin 2)
        (![-1, 1] : Fin 2 → ℤ) (fun i ↦ ((![2, 3] i : ℕ) : ℤ)))) ∧
      weightedEdge (⊤ : SimpleGraph (Fin 2)) (![2, 3] : Fin 2 → ℕ) 0 1 6 ∈
        Subgroup.closure (rsGen (⊤ : SimpleGraph (Fin 2)) (id : Fin 2 → Fin 2)
            (![-1, 1] : Fin 2 → ℤ) (fun i ↦ ((![2, 3] i : ℕ) : ℤ)) ''
          {p : ℤ × Fin 2 | 0 ≤ p.1 ∧ p.1 < (lcmWeight (![2, 3] : Fin 2 → ℕ) : ℤ) ∧
            p.2 ∈ livingVerts (⊤ : SimpleGraph (Fin 2)) k2TwoThreeChar}) := by
  have hn : ∀ i : Fin 2, ((![2, 3] i : ℕ) : ℤ) =
      vertexWeight (⊤ : SimpleGraph (Fin 2)) k2TwoThreeChar i := fun i ↦ by
    rw [vertexWeight_def, k2TwoThreeChar,
      SimpleGraph.raagLift_raagGen _ _ (fun _ ↦ Commute.all _ _), toAdd_ofAdd]
  have hbez : ∑ i : Fin 2, (![-1, 1] : Fin 2 → ℤ) i * ((![2, 3] i : ℕ) : ℤ) = 1 := by decide
  have h0 : (0 : Fin 2) ∈ livingVerts (⊤ : SimpleGraph (Fin 2)) k2TwoThreeChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero, ← hn 0]; decide
  have h1 : (1 : Fin 2) ∈ livingVerts (⊤ : SimpleGraph (Fin 2)) k2TwoThreeChar := by
    rw [mem_livingVerts_iff_vertexWeight_ne_zero, ← hn 1]; decide
  have hedge : edgeLcm (![2, 3] : Fin 2 → ℕ) 0 1 = 6 := by decide
  have hne : weightedEdge (⊤ : SimpleGraph (Fin 2)) (![2, 3] : Fin 2 → ℕ) 0 1 6 ≠ 1 := fun h ↦ by
    have hmap :=
      congrArg (fun g ↦ (Multiplicative.toAdd ((⊤ : SimpleGraph (Fin 2)).toFinsuppInt g)) 0) h
    simp [weightedEdge_def] at hmap
  have hdvd : (edgeLcm (![2, 3] : Fin 2 → ℕ) 0 1 : ℤ) ∣ (6 : ℤ) := by rw [hedge]; norm_num
  have hker : weightedEdge (⊤ : SimpleGraph (Fin 2)) (![2, 3] : Fin 2 → ℕ) 0 1 6 ∈
      k2TwoThreeChar.ker := weightedEdge_mem_ker hn (by decide) (by decide) hdvd
  have hnt_ker : Nontrivial k2TwoThreeChar.ker :=
    ⟨⟨⟨weightedEdge (⊤ : SimpleGraph (Fin 2)) (![2, 3] : Fin 2 → ℕ) 0 1 6, hker⟩, 1,
      fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  let e := reidemeisterSchreierEquiv (⊤ : SimpleGraph (Fin 2)) k2TwoThreeChar
    (id : Fin 2 → Fin 2) (![-1, 1] : Fin 2 → ℤ) (fun i ↦ ((![2, 3] i : ℕ) : ℤ)) hn hbez
  exact ⟨by decide, hedge, by decide, hne, hnt_ker, e.symm.injective.nontrivial,
    weightedEdge_mem_closure (⊤ : SimpleGraph (Fin 2)) k2TwoThreeChar
      (id : Fin 2 → Fin 2) (![-1, 1] : Fin 2 → ℤ) (![2, 3] : Fin 2 → ℕ) hn h0 h1 (by decide) hdvd⟩

/-- Concrete witness of living vs. dead vertices on `K₂` (`Fin 2`) and of `signFlipEquiv`. -/
theorem witness_living_and_signFlip :
    let φ₁ : (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup →* Multiplicative ℤ :=
      (⊤ : SimpleGraph (Fin 2)).raagLift (fun i ↦ Multiplicative.ofAdd ((![1, 0] : Fin 2 → ℤ) i))
        (fun _ ↦ Commute.all _ _)
    let φ₂ : (⊤ : SimpleGraph (Fin 2)).RightAngledArtinGroup →* Multiplicative ℤ :=
      (⊤ : SimpleGraph (Fin 2)).raagLift (fun i ↦ Multiplicative.ofAdd ((![-2, 3] : Fin 2 → ℤ) i))
        (fun _ ↦ Commute.all _ _)
    (0 : Fin 2) ∈ livingVerts (⊤ : SimpleGraph (Fin 2)) φ₁ ∧
      (1 : Fin 2) ∉ livingVerts (⊤ : SimpleGraph (Fin 2)) φ₁ ∧
      vertexWeight (⊤ : SimpleGraph (Fin 2))
        (φ₂.comp (signFlipEquiv (⊤ : SimpleGraph (Fin 2)) φ₂).toMonoidHom) 0 = 2 ∧
      vertexWeight (⊤ : SimpleGraph (Fin 2))
        (φ₂.comp (signFlipEquiv (⊤ : SimpleGraph (Fin 2)) φ₂).toMonoidHom) 1 = 3 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [vertexWeight_def]

end Witnesses

end Papers.arxiv_2409_06315
