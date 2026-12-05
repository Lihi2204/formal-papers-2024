module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anita Lande and Anil Khairnar,
   "Generalized zero-divisor graph of *-rings", arXiv:2403.10161 (2024-03-15),
   https://arxiv.org/abs/2403.10161. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.RingTheory.Nilpotent.Basic
public import Papers.arxiv_2403_10161.Defs

/-!
# Generalized Zero-Divisor Graphs: Basic Properties, Neighborhoods, and Concrete Examples

This module formalizes basic Rickart $*$-ring instances and Section 2 structural results from
Anita Lande and Anil Khairnar, *Generalized zero-divisor graph of $*$-rings*
(`Generalized_zero_divisor_graph_of_star_rings.tex`,
`arXiv:2403.10161`), strictly inside `namespace Papers.arxiv_2403_10161`:

1. **Rickart and generalized Rickart witnesses**: division rings, direct products,
   `ZMod 2 × ZMod 2`, and `ZMod 4` (with `not_isRickartStar_zmod_four`).
2. **Subgraph inclusion and reduced coincidence**: $\Gamma^*(R) \le \Gamma'(R)$ (Remark,
   `line 111`) and equality/isomorphism for reduced $*$-rings (Theorem, `lines 114–119`).
3. **Neighborhood inclusions/equalities and power/projection adjacency**: sharp repaired
   neighborhood relations (`lines 140–159`) and `\label{lem5.2}` (`lines 160–177`).
4. **Nilpotent universality and connectedness**: `\label{thm2.4}` (`lines 182–187`) and
   `\label{cor 2.8}` (`lines 188–193`).
5. **Concrete separating examples**: $\mathbb{Z}_8$ (`lines 75–110`), $M_2(\mathbb{Z}_2)$ vs
   Redmond's graph (`lines 121–138`), and $\mathbb{Z}_3 \times \mathbb{Z}_3$ with swap involution
   (`lines 196–218`).

## Main declarations

* `Papers.arxiv_2403_10161.IsRickartStar.ofDivisionRing`,
  `Papers.arxiv_2403_10161.isGeneralizedRickartStar_zmod_four`,
  `Papers.arxiv_2403_10161.not_isRickartStar_zmod_four`.
* `Papers.arxiv_2403_10161.starZeroDivisorGraph_le_genZeroDivisorGraph`,
  `Papers.arxiv_2403_10161.starZeroDivisorGraph_eq_genZeroDivisorGraph_of_isReduced`.
* `Papers.arxiv_2403_10161.neighborSet_genZeroDivisorGraph_sdiff_subset`,
  `Papers.arxiv_2403_10161.neighborSet_genZeroDivisorGraph_sdiff_eq_of_posPow_eq_self`.
* `Papers.arxiv_2403_10161.genZeroDivisorGraph_adj_posPow`,
  `Papers.arxiv_2403_10161.genZeroDivisorGraph_adj_projection_iff`,
  `Papers.arxiv_2403_10161.genZeroDivisorGraph_adj_projection_projection_iff`.
* `Papers.arxiv_2403_10161.IsNilpotent.isUniversal_genZeroDivisorGraph`,
  `Papers.arxiv_2403_10161.connected_genZeroDivisorGraph_of_exists_isNilpotent`.
* `Papers.arxiv_2403_10161.isEmpty_genZeroDivisorGraph_iso_starZeroDivisorGraph_zmod_eight`,
  `Papers.arxiv_2403_10161.isEmpty_redmond_iso_genZeroDivisorGraph_mat_two_zmod_two`,
  `Papers.arxiv_2403_10161.not_connected_genZeroDivisorGraph_swapProd_zmod_three`.

## Source correspondence

* Section 1 (`lines 55–59`): `IsRickartStar.ofDivisionRing`, `IsRickartStar.prod`,
  `isRickartStar_zmod_two_prod`, `isGeneralizedRickartStar_zmod_four`,
  `not_isRickartStar_zmod_four`.
* Example (`lines 75–110`, Fig. 2):
  `isEmpty_genZeroDivisorGraph_iso_starZeroDivisorGraph_zmod_eight`,
  `isEmpty_genZeroDivisorGraph_iso_zeroDivisorGraph_zmod_eight`.
* Remark (`line 111`): `starZeroDivisorGraph_le_genZeroDivisorGraph`.
* Theorem (`lines 114–119`):
  `starZeroDivisorGraph_eq_genZeroDivisorGraph_of_isReduced`,
  `starZeroDivisorGraphIsoGenZeroDivisorGraphOfIsReduced`.
* Example (`lines 121–138`):
  `isEmpty_redmond_iso_genZeroDivisorGraph_mat_two_zmod_two`.
* Neighborhood lemma (`lines 140–159`, repaired):
  `neighborSet_genZeroDivisorGraph_sdiff_subset`,
  `neighborSet_genZeroDivisorGraph_posPow_sdiff_subset`,
  `neighborSet_genZeroDivisorGraph_eq_compl_singleton_of_posPow_eq_zero`,
  `neighborSet_genZeroDivisorGraph_sdiff_eq_of_posPow_eq_self`.
* `\label{lem5.2}` (`lines 160–177`): `star_mem_nonZeroTwoSidedZeroDivisors_iff`,
  `genZeroDivisorGraph_adj_posPow`, `genZeroDivisorGraph_adj_pow`,
  `genZeroDivisorGraph_adj_projection_iff`,
  `genZeroDivisorGraph_adj_projection_projection_iff`.
* `\label{thm2.4}` (`lines 182–187`): `isUniversal_genZeroDivisorGraph_of_posPow_eq_zero`,
  `IsNilpotent.isUniversal_genZeroDivisorGraph`.
* `\label{cor 2.8}` (`lines 188–193`): `connected_genZeroDivisorGraph_of_exists_posPow_eq_zero`,
  `connected_genZeroDivisorGraph_of_exists_isNilpotent`.
* Example (`lines 196–218`, Fig. 9):
  `not_connected_genZeroDivisorGraph_swapProd_zmod_three`.

## Formalization Notes

1. The neighborhood lemma (`lines 140–159`) omits self-exclusion, zero-power exclusions for
   nilpotent elements, and `m ≥ 2` plus non-adjacency of `x` and `x^k` for potent elements.
2. Lemma `\label{lem5.2}(2)` (`line 164`) states adjacency for arbitrary integers `i, j` without
   requiring positive integers with `x^i ≠ 0`, `y^j ≠ 0`, and `x^i ≠ y^j`.
-/

public section

namespace Papers.arxiv_2403_10161

open SimpleGraph

/-! ### 1. Rickart and Generalized Rickart $*$-Ring Witnesses -/

section RickartWitnesses

/-- Every division $*$-ring is a Rickart $*$-ring (`r_D(0) = 1 · D` and `r_D(x) = 0 · D` for
`x ≠ 0`). -/
instance IsRickartStar.ofDivisionRing {D : Type*} [DivisionRing D] [StarRing D] :
    IsRickartStar D where
  exists_isStarProjection_rightAnnihilator x := by
    by_cases hx : x = 0
    · subst hx
      refine ⟨1, IsStarProjection.one D, Set.ext fun r ↦ ?_⟩
      simp
    · refine ⟨0, IsStarProjection.zero D, Set.ext fun r ↦ ?_⟩
      simp [hx, eq_comm]

/-- A product of two Rickart $*$-rings is a Rickart $*$-ring under componentwise involution. -/
instance IsRickartStar.prod {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]
    [IsRickartStar R] [IsRickartStar S] : IsRickartStar (R × S) where
  exists_isStarProjection_rightAnnihilator x := by
    obtain ⟨e₁, he₁, h₁⟩ := IsRickartStar.exists_isStarProjection_rightAnnihilator x.1
    obtain ⟨e₂, he₂, h₂⟩ := IsRickartStar.exists_isStarProjection_rightAnnihilator x.2
    refine ⟨(e₁, e₂), ⟨Prod.ext he₁.1.eq he₂.1.eq, Prod.ext he₁.2.star_eq he₂.2.star_eq⟩,
      Set.ext fun r ↦ ?_⟩
    simp only [SetLike.mem_coe, Ring.mem_rightAnnihilator, Set.mem_singleton_iff, Prod.ext_iff,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero, Set.mem_range, Prod.exists]
    constructor
    · intro hr
      obtain ⟨hr₁, hr₂⟩ := hr x ⟨rfl, rfl⟩
      have h1' : r.1 ∈ Set.range (fun a : R ↦ e₁ * a) := by
        rw [← h₁, SetLike.mem_coe, Ring.mem_rightAnnihilator]
        intro s hs
        rw [Set.mem_singleton_iff] at hs
        rw [hs]; exact hr₁
      have h2' : r.2 ∈ Set.range (fun b : S ↦ e₂ * b) := by
        rw [← h₂, SetLike.mem_coe, Ring.mem_rightAnnihilator]
        intro s hs
        rw [Set.mem_singleton_iff] at hs
        rw [hs]; exact hr₂
      obtain ⟨a, ha⟩ := h1'
      obtain ⟨b, hb⟩ := h2'
      exact ⟨a, b, ha, hb⟩
    · rintro ⟨a, b, ha, hb⟩ s hs
      obtain ⟨hs₁, hs₂⟩ := hs
      have h1' : r.1 ∈ (Ring.rightAnnihilator ({x.1} : Set R) : Set R) := by
        rw [h₁]; exact ⟨a, ha⟩
      have h2' : r.2 ∈ (Ring.rightAnnihilator ({x.2} : Set S) : Set S) := by
        rw [h₂]; exact ⟨b, hb⟩
      simp only [SetLike.mem_coe, Ring.mem_rightAnnihilator] at h1' h2'
      exact ⟨hs₁ ▸ h1' x.1 rfl, hs₂ ▸ h2' x.2 rfl⟩

section ZModRickartWitnesses

open scoped Papers.arxiv_2403_10161.ZModStar

/-- `ZMod 2 × ZMod 2` with componentwise trivial involution is a Rickart $*$-ring. -/
theorem isRickartStar_zmod_two_prod : IsRickartStar (ZMod 2 × ZMod 2) :=
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  inferInstance

/-- `ZMod 4` with the trivial involution is a generalized Rickart $*$-ring (`r(2^2) = 1 · ZMod 4`).
-/
theorem isGeneralizedRickartStar_zmod_four : IsGeneralizedRickartStar (ZMod 4) where
  exists_pow_isStarProjection_rightAnnihilator x := by
    have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by revert x; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · refine ⟨1, 1, IsStarProjection.one (ZMod 4), Set.ext fun r ↦ ?_⟩
      simp
    · refine ⟨1, 0, IsStarProjection.zero (ZMod 4), Set.ext fun r ↦ ?_⟩
      simp
    · refine ⟨2, 1, IsStarProjection.one (ZMod 4), Set.ext fun r ↦ ?_⟩
      change r ∈ (Ring.rightAnnihilator ({(2 : ZMod 4) ^ 2} : Set (ZMod 4)) : Set (ZMod 4)) ↔
        r ∈ Set.range (fun t ↦ (1 : ZMod 4) * t)
      rw [show (2 : ZMod 4) ^ 2 = 0 by decide]
      simp
    · refine ⟨1, 0, IsStarProjection.zero (ZMod 4), Set.ext fun r ↦ ?_⟩
      change r ∈ (Ring.rightAnnihilator ({(3 : ZMod 4) ^ 1} : Set (ZMod 4)) : Set (ZMod 4)) ↔
        r ∈ Set.range (fun t ↦ (0 : ZMod 4) * t)
      simp only [pow_one, SetLike.mem_coe, Ring.mem_rightAnnihilator, Set.mem_singleton_iff,
        forall_eq, Set.mem_range, zero_mul, exists_const]
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 :=
        (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) r
      rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- `ZMod 4` with the trivial involution is not a Rickart $*$-ring (`r(2) = {0, 2}` is not
generated by a projection). -/
theorem not_isRickartStar_zmod_four : ¬ IsRickartStar (ZMod 4) := by
  intro h
  obtain ⟨e, he, hrange⟩ := h.exists_isStarProjection_rightAnnihilator (2 : ZMod 4)
  have h2mem : (2 : ZMod 4) ∈ (Ring.rightAnnihilator ({(2 : ZMod 4)} : Set (ZMod 4)) :
      Set (ZMod 4)) := by
    rw [SetLike.mem_coe, Ring.mem_rightAnnihilator]
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    rw [hs]; decide
  rw [hrange] at h2mem
  obtain ⟨r, hr⟩ := h2mem
  have he_sq : e * e = e := he.1.eq
  have he_cases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 :=
    (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) e
  have he1 : e = 1 := by
    rcases he_cases with rfl | rfl | rfl | rfl
    · simp only [zero_mul] at hr
      exact absurd hr (by decide)
    · rfl
    · exact absurd he_sq (by decide)
    · exact absurd he_sq (by decide)
  have h1mem : (1 : ZMod 4) ∈ Set.range (fun t : ZMod 4 ↦ e * t) :=
    ⟨1, show e * 1 = 1 by rw [he1, mul_one]⟩
  rw [← hrange, SetLike.mem_coe, Ring.mem_rightAnnihilator] at h1mem
  have h20 : (2 : ZMod 4) = 0 := by simpa using h1mem 2 rfl
  exact absurd h20 (by decide)

end ZModRickartWitnesses

end RickartWitnesses

/-! ### 2. Subgraph Inclusion and Reduced Coincidence -/

private lemma pnat_eq_one_or_add_one (k : ℕ+) : k = 1 ∨ ∃ m : ℕ+, k = m + 1 := by
  rcases eq_or_ne k 1 with rfl | hk
  · exact Or.inl rfl
  · refine Or.inr ⟨⟨k.val - 1, ?_⟩, Subtype.ext ?_⟩
    · have hk1 : 1 < k.val := lt_of_le_of_ne k.pos fun h ↦ hk (Subtype.ext h.symm)
      omega
    · change k.val = (k.val - 1) + 1
      have := k.pos
      omega

section SubgraphAndReduced

variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- $\Gamma^*(R)$ is a spanning subgraph of $\Gamma'(R)$. -/
theorem starZeroDivisorGraph_le_genZeroDivisorGraph :
    starZeroDivisorGraph R ≤ genZeroDivisorGraph R := by
  intro x y hxy
  rw [starZeroDivisorGraph_adj] at hxy
  rw [genZeroDivisorGraph_adj]
  exact ⟨hxy.1, 1, Or.inl (by simpa using hxy.2)⟩

omit [StarRing R] in
private lemma mul_eq_zero_comm_of_sq_eq_zero {a b : R}
    (hred : ∀ z : R, z * z = 0 → z = 0) (hab : a * b = 0) : b * a = 0 :=
  hred (b * a) (by calc (b * a) * (b * a) = b * (a * b) * a := by simp only [mul_assoc]
    _ = 0 := by rw [hab, mul_zero, zero_mul])

omit [StarRing R] in
private lemma eq_zero_of_posPow_mul_eq_zero_of_sq_eq_zero
    (hred : ∀ z : R, z * z = 0 → z = 0) :
    ∀ (n : ℕ+) {a b : R}, posPow a n * b = 0 → a * b = 0 := by
  intro n
  induction n using PNat.recOn with
  | one => intro a b h; simpa using h
  | succ k ih =>
    intro a b h
    rcases pnat_eq_one_or_add_one k with rfl | ⟨m, rfl⟩
    · rw [show (1 + 1 : ℕ+) = (2 : ℕ+) from rfl] at h
      have h2 : posPow a (1 + 1) * b = 0 := h
      rw [posPow_succ, posPow_one] at h2
      have h1 : (a * b) * a = 0 :=
        mul_eq_zero_comm_of_sq_eq_zero hred (by simpa [mul_assoc] using h2)
      exact hred (a * b) (by calc (a * b) * (a * b) = ((a * b) * a) * b := by simp only [mul_assoc]
        _ = 0 := by rw [h1, zero_mul])
    · have hleft : (posPow a (m + 1) * b) * a = 0 :=
        mul_eq_zero_comm_of_sq_eq_zero hred
          (by rw [← mul_assoc, ← posPow_succ']; exact h)
      have hmid : posPow a (m + 1) * b = 0 := hred (posPow a (m + 1) * b) (by
        calc (posPow a (m + 1) * b) * (posPow a (m + 1) * b)
            = (posPow a (m + 1) * b) * ((a * posPow a m) * b) := by
                rw [posPow_succ']
          _ = ((posPow a (m + 1) * b) * a) * (posPow a m * b) := by
                simp only [mul_assoc]
          _ = 0 := by rw [hleft, zero_mul])
      exact ih hmid

/-- If a non-unital $*$-ring `R` has no nonzero square-zero elements, then
$\Gamma^*(R) = \Gamma'(R)$. -/
theorem starZeroDivisorGraph_eq_genZeroDivisorGraph_of_forall_mul_self_eq_zero
    (hred : ∀ z : R, z * z = 0 → z = 0) :
    starZeroDivisorGraph R = genZeroDivisorGraph R := by
  refine le_antisymm starZeroDivisorGraph_le_genZeroDivisorGraph fun x y hxy ↦ ?_
  rw [genZeroDivisorGraph_adj] at hxy
  rw [starZeroDivisorGraph_adj]
  refine ⟨hxy.1, ?_⟩
  obtain ⟨n, hn | hn⟩ := hxy.2
  · exact eq_zero_of_posPow_mul_eq_zero_of_sq_eq_zero hred n hn
  · have hyx : y.1 * star x.1 = 0 := eq_zero_of_posPow_mul_eq_zero_of_sq_eq_zero hred n hn
    simpa [star_mul] using congrArg star hyx

/-- If `S` is a reduced unital $*$-ring, then $\Gamma^*(S) = \Gamma'(S)$. -/
theorem starZeroDivisorGraph_eq_genZeroDivisorGraph_of_isReduced
    {S : Type*} [Ring S] [StarRing S] [IsReduced S] :
    starZeroDivisorGraph S = genZeroDivisorGraph S :=
  starZeroDivisorGraph_eq_genZeroDivisorGraph_of_forall_mul_self_eq_zero
    fun z hz ↦ IsReduced.eq_zero z ⟨2, by simpa [sq] using hz⟩

/-- Graph isomorphism $\Gamma^*(S) \simeq_g \Gamma'(S)$ for a reduced unital $*$-ring `S`. -/
@[expose] def starZeroDivisorGraphIsoGenZeroDivisorGraphOfIsReduced
    {S : Type*} [Ring S] [StarRing S] [IsReduced S] :
    starZeroDivisorGraph S ≃g genZeroDivisorGraph S where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro _ _
    rw [starZeroDivisorGraph_eq_genZeroDivisorGraph_of_isReduced]
    rfl

@[simp]
theorem starZeroDivisorGraphIsoGenZeroDivisorGraphOfIsReduced_apply
    {S : Type*} [Ring S] [StarRing S] [IsReduced S] (x : nonZeroTwoSidedZeroDivisors S) :
    starZeroDivisorGraphIsoGenZeroDivisorGraphOfIsReduced x = x :=
  rfl

@[simp]
theorem starZeroDivisorGraphIsoGenZeroDivisorGraphOfIsReduced_symm_apply
    {S : Type*} [Ring S] [StarRing S] [IsReduced S] (x : nonZeroTwoSidedZeroDivisors S) :
    starZeroDivisorGraphIsoGenZeroDivisorGraphOfIsReduced.symm x = x :=
  rfl

end SubgraphAndReduced

/-! ### 3. Nilpotent Universality, Neighborhoods, and Power/Projection Adjacency -/

section NilpotentAndNeighborhoods

variable {R : Type*} [NonUnitalRing R] [StarRing R]

/-- Any nonzero element `x ∈ Z^*(R)` with `posPow x.1 n = 0` is universal in $\Gamma'(R)$
(adjacent to all other vertices). -/
theorem isUniversal_genZeroDivisorGraph_of_posPow_eq_zero
    {x : nonZeroTwoSidedZeroDivisors R} {n : ℕ+} (hxn : posPow x.1 n = 0) :
    (genZeroDivisorGraph R).IsUniversal x := by
  intro y hxy
  rw [genZeroDivisorGraph_adj]
  exact ⟨hxy, n, Or.inl (by rw [hxn, zero_mul])⟩

/-- Any nonzero nilpotent element in a unital $*$-ring `S` is adjacent to all other vertices in
$\Gamma'(S)$. -/
theorem IsNilpotent.isUniversal_genZeroDivisorGraph {S : Type*} [Ring S] [StarRing S]
    {x : nonZeroTwoSidedZeroDivisors S} (hx : IsNilpotent x.1) :
    (genZeroDivisorGraph S).IsUniversal x := by
  obtain ⟨n, hn⟩ := hx
  rcases n with _ | n
  · rw [pow_zero] at hn
    have : Subsingleton S := subsingleton_of_zero_eq_one hn.symm
    exact absurd (Subsingleton.elim x.1 0) x.2.1
  · refine isUniversal_genZeroDivisorGraph_of_posPow_eq_zero (n := ⟨n + 1, Nat.succ_pos n⟩) ?_
    rw [posPow_eq_pow x.1 ⟨n + 1, Nat.succ_pos n⟩]
    exact hn

/-- If `R` contains a nonzero element `x` with `posPow x n = 0`, then $\Gamma'(R)$ is
connected and has extended diameter at most `2`. -/
theorem connected_genZeroDivisorGraph_of_exists_posPow_eq_zero
    (h : ∃ x : R, x ≠ 0 ∧ ∃ n : ℕ+, posPow x n = 0) :
    (genZeroDivisorGraph R).Connected ∧ (genZeroDivisorGraph R).ediam ≤ 2 := by
  obtain ⟨x, hx0, n, hxn⟩ := h
  let vx : nonZeroTwoSidedZeroDivisors R :=
    ⟨x, mem_nonZeroTwoSidedZeroDivisors_of_posPow_eq_zero hx0 hxn⟩
  have huniv : (genZeroDivisorGraph R).IsUniversal vx :=
    isUniversal_genZeroDivisorGraph_of_posPow_eq_zero hxn
  have hecc : (genZeroDivisorGraph R).eccent vx ≤ 1 :=
    (eccent_le_one_iff vx).mpr fun _ hv ↦ huniv hv
  refine ⟨Connected.of_isUniversal huniv,
    le_trans ((genZeroDivisorGraph R).ediam_le_two_mul_eccent vx) ?_⟩
  calc 2 * (genZeroDivisorGraph R).eccent vx ≤ 2 * 1 := by gcongr
    _ = 2 := mul_one 2

/-- If a unital $*$-ring `S` contains a nonzero nilpotent element, then $\Gamma'(S)$ is connected
and has extended diameter at most `2`. -/
theorem connected_genZeroDivisorGraph_of_exists_isNilpotent {S : Type*} [Ring S] [StarRing S]
    (h : ∃ x : S, x ≠ 0 ∧ IsNilpotent x) :
    (genZeroDivisorGraph S).Connected ∧ (genZeroDivisorGraph S).ediam ≤ 2 := by
  obtain ⟨x, hx0, n, hn⟩ := h
  rcases n with _ | n
  · rw [pow_zero] at hn
    have : Subsingleton S := subsingleton_of_zero_eq_one hn.symm
    exact absurd (Subsingleton.elim x 0) hx0
  · refine connected_genZeroDivisorGraph_of_exists_posPow_eq_zero
      ⟨x, hx0, ⟨n + 1, Nat.succ_pos n⟩, ?_⟩
    rw [posPow_eq_pow x ⟨n + 1, Nat.succ_pos n⟩]
    exact hn

/-- For `x ∈ Z^*(R)` and `k : ℕ+` with `posPow x.1 k ≠ 0`, every neighbor of `x` in
$\Gamma'(R)$ other than `x^k` is a neighbor of `x^k`. -/
theorem neighborSet_genZeroDivisorGraph_sdiff_subset
    (x : nonZeroTwoSidedZeroDivisors R) {k : ℕ+} (hk : posPow x.1 k ≠ 0) :
    let xk : nonZeroTwoSidedZeroDivisors R :=
      ⟨posPow x.1 k, posPow_mem_nonZeroTwoSidedZeroDivisors x.2 hk⟩
    (genZeroDivisorGraph R).neighborSet x \ {xk} ⊆ (genZeroDivisorGraph R).neighborSet xk := by
  intro xk y ⟨hyN, hyne⟩
  rw [mem_neighborSet, genZeroDivisorGraph_adj] at hyN ⊢
  refine ⟨fun heq ↦ hyne (by simpa [xk] using heq.symm), ?_⟩
  obtain ⟨n, hn | hn⟩ := hyN.2
  · refine ⟨n, Or.inl ?_⟩
    rw [posPow_mul]
    rcases pnat_eq_one_or_add_one k with rfl | ⟨m, rfl⟩
    · simpa using hn
    · have hmul : (m + 1) * n = m * n + n := (add_mul m 1 n).trans (by rw [one_mul])
      rw [hmul, posPow_add, mul_assoc, hn, mul_zero]
  · refine ⟨n, Or.inr ?_⟩
    rw [star_posPow]
    rcases pnat_eq_one_or_add_one k with rfl | ⟨m, rfl⟩
    · simpa using hn
    · rw [posPow_succ', ← mul_assoc, hn, zero_mul]

/-- For `x ∈ Z^*(R)` and `k : ℕ+` with `posPow x.1 (k + 1) ≠ 0`, every neighbor of `x^k` in
$\Gamma'(R)$ other than `x^{k+1}` is a neighbor of `x^{k+1}`. -/
theorem neighborSet_genZeroDivisorGraph_posPow_sdiff_subset
    (x : nonZeroTwoSidedZeroDivisors R) {k : ℕ+}
    (hk1 : posPow x.1 (k + 1) ≠ 0) :
    have hk : posPow x.1 k ≠ 0 := fun h0 ↦
      hk1 (by rw [posPow_succ, h0, zero_mul])
    let xk : nonZeroTwoSidedZeroDivisors R :=
      ⟨posPow x.1 k, posPow_mem_nonZeroTwoSidedZeroDivisors x.2 hk⟩
    let xk1 : nonZeroTwoSidedZeroDivisors R :=
      ⟨posPow x.1 (k + 1), posPow_mem_nonZeroTwoSidedZeroDivisors x.2 hk1⟩
    (genZeroDivisorGraph R).neighborSet xk \ {xk1} ⊆
      (genZeroDivisorGraph R).neighborSet xk1 := by
  intro hk xk xk1 y ⟨hyN, hyne⟩
  rw [mem_neighborSet, genZeroDivisorGraph_adj] at hyN ⊢
  refine ⟨fun heq ↦ hyne (by simpa [xk1] using heq.symm), ?_⟩
  obtain ⟨i, hi | hi⟩ := hyN.2
  · refine ⟨i, Or.inl ?_⟩
    rw [posPow_mul]
    have hsplit : (k + 1) * i = i + k * i := by rw [add_mul, one_mul, add_comm]
    rw [hsplit, posPow_add, mul_assoc, ← posPow_mul]
    have hi' : posPow (posPow x.1 k) i * star y.1 = 0 := hi
    rw [hi', mul_zero]
  · refine ⟨i, Or.inr ?_⟩
    have hi' : posPow y.1 i * star (posPow x.1 k) = 0 := hi
    calc posPow y.1 i * star xk1.1
        = posPow y.1 i * star (x.1 * posPow x.1 k) := by
            change posPow y.1 i * star (posPow x.1 (k + 1)) = _
            rw [posPow_succ']
      _ = (posPow y.1 i * star (posPow x.1 k)) * star x.1 := by
            rw [star_mul, ← mul_assoc]
      _ = 0 := by rw [hi', zero_mul]

/-- If `x ∈ Z^*(R)` has `posPow x.1 s = 0`, then `N(x) = {x}ᶜ` in $\Gamma'(R)$, and for any
`k : ℕ+` with `posPow x.1 k ≠ 0`, `N(x^k) = {x^k}ᶜ`. -/
theorem neighborSet_genZeroDivisorGraph_eq_compl_singleton_of_posPow_eq_zero
    (x : nonZeroTwoSidedZeroDivisors R) {s : ℕ+} (hxs : posPow x.1 s = 0) :
    (genZeroDivisorGraph R).neighborSet x = {x}ᶜ ∧
      ∀ {k : ℕ+} (hk : posPow x.1 k ≠ 0),
        (genZeroDivisorGraph R).neighborSet
          ⟨posPow x.1 k, posPow_mem_nonZeroTwoSidedZeroDivisors x.2 hk⟩ =
          ({⟨posPow x.1 k, posPow_mem_nonZeroTwoSidedZeroDivisors x.2 hk⟩} :
            Set (nonZeroTwoSidedZeroDivisors R))ᶜ := by
  refine ⟨neighborSet_eq_compl_singleton.mpr
    (isUniversal_genZeroDivisorGraph_of_posPow_eq_zero hxs), fun {k} hk ↦ ?_⟩
  refine neighborSet_eq_compl_singleton.mpr
    (isUniversal_genZeroDivisorGraph_of_posPow_eq_zero (n := s) ?_)
  change posPow (posPow x.1 k) s = 0
  rw [posPow_mul, mul_comm, ← posPow_mul, hxs, zero_posPow]

/-- If `x ∈ Z^*(R)` satisfies `posPow x.1 m = x.1` for some `m ≥ 2`, then
`posPow x.1 k ≠ 0` for all `k : ℕ+` and `N(x) \ {x^k} = N(x^k) \ {x}` in $\Gamma'(R)$. -/
theorem neighborSet_genZeroDivisorGraph_sdiff_eq_of_posPow_eq_self
    (x : nonZeroTwoSidedZeroDivisors R) {m : ℕ+} (hm : 2 ≤ m)
    (hxm : posPow x.1 m = x.1) :
    (∀ k : ℕ+, posPow x.1 k ≠ 0) ∧
      ∀ (k : ℕ+) (hk : posPow x.1 k ≠ 0),
        let xk : nonZeroTwoSidedZeroDivisors R :=
          ⟨posPow x.1 k, posPow_mem_nonZeroTwoSidedZeroDivisors x.2 hk⟩
        (genZeroDivisorGraph R).neighborSet x \ {xk} =
          (genZeroDivisorGraph R).neighborSet xk \ {x} := by
  have hm_val : 2 ≤ m.val := hm
  have hm1 : 1 ≤ m.val - 1 := by omega
  let step : ℕ+ := ⟨m.val - 1, hm1⟩
  have hm_eq : (1 : ℕ+) + step = m := Subtype.ext (by change 1 + (m.val - 1) = m.val; omega)
  have hpow_cyc : ∀ r : ℕ+, posPow x.1 (1 + r * step) = x.1 := by
    intro r
    induction r using PNat.recOn with
    | one => rw [one_mul, hm_eq, hxm]
    | succ r ihr =>
      calc posPow x.1 (1 + (r + 1) * step)
          = posPow x.1 ((1 + r * step) + step) := by
              rw [add_mul, one_mul, add_assoc]
        _ = posPow x.1 (1 + r * step) * posPow x.1 step :=
              posPow_add x.1 (1 + r * step) step
        _ = x.1 * posPow x.1 step := by rw [ihr]
        _ = posPow x.1 1 * posPow x.1 step := by rw [posPow_one]
        _ = posPow x.1 (1 + step) := (posPow_add x.1 1 step).symm
        _ = x.1 := by rw [hm_eq, hxm]
  have hpow_ne : ∀ k : ℕ+, posPow x.1 k ≠ 0 := by
    intro k hk0
    have hlt : k < 1 + k * step := by
      change k.val < 1 + k.val * step.val
      have hs : 1 ≤ step.val := step.pos
      nlinarith [k.pos]
    let rem : ℕ+ := ⟨(1 + k * step).val - k.val, Nat.sub_pos_of_lt hlt⟩
    have hadd : k + rem = 1 + k * step := Subtype.ext (by
      change k.val + ((1 + k * step).val - k.val) = (1 + k * step).val
      have hlt' : k.val < (1 + k * step).val := hlt
      omega)
    have h0 : posPow x.1 (1 + k * step) = 0 := by
      rw [← hadd, posPow_add, hk0, zero_mul]
    rw [hpow_cyc k] at h0
    exact x.2.1 h0
  refine ⟨hpow_ne, fun k hk ↦ ?_⟩
  let xk : nonZeroTwoSidedZeroDivisors R :=
    ⟨posPow x.1 k, posPow_mem_nonZeroTwoSidedZeroDivisors x.2 hk⟩
  let target : ℕ+ := 1 + k * step
  have htarget : posPow x.1 target = x.1 := hpow_cyc k
  have hk_lt_target : k < target := by
    change k.val < 1 + k.val * step.val
    have hs : 1 ≤ step.val := step.pos
    nlinarith [k.pos]
  let diff : ℕ+ := ⟨target.val - k.val, Nat.sub_pos_of_lt hk_lt_target⟩
  have hk_add : k + diff = target := Subtype.ext (by
    change k.val + (target.val - k.val) = target.val
    have hlt' : k.val < target.val := hk_lt_target
    omega)
  refine Set.Subset.antisymm ?_ ?_
  · intro y ⟨hyN, hyne⟩
    refine ⟨neighborSet_genZeroDivisorGraph_sdiff_subset x hk ⟨hyN, hyne⟩, ?_⟩
    rintro rfl
    rw [mem_neighborSet, genZeroDivisorGraph_adj] at hyN
    exact hyN.1 rfl
  · intro y ⟨hyN, hyne⟩
    rw [mem_neighborSet, genZeroDivisorGraph_adj] at hyN
    refine ⟨?_, fun heq ↦ hyN.1 heq.symm⟩
    rw [mem_neighborSet, genZeroDivisorGraph_adj]
    refine ⟨fun hxy ↦ hyne hxy.symm, ?_⟩
    obtain ⟨n, hn | hn⟩ := hyN.2
    · refine ⟨n, Or.inl ?_⟩
      have hmul : target * n = (diff * n) + k * n := by
        rw [← hk_add, add_mul, add_comm]
      have hn' : posPow (posPow x.1 k) n * star y.1 = 0 := hn
      calc posPow x.1 n * star y.1
          = posPow (posPow x.1 target) n * star y.1 := by rw [htarget]
        _ = posPow x.1 (target * n) * star y.1 := by rw [posPow_mul]
        _ = posPow x.1 (diff * n + k * n) * star y.1 := by rw [hmul]
        _ = (posPow x.1 (diff * n) * posPow x.1 (k * n)) * star y.1 := by
              rw [posPow_add]
        _ = posPow x.1 (diff * n) * (posPow (posPow x.1 k) n * star y.1) := by
              rw [posPow_mul, mul_assoc]
        _ = 0 := by rw [hn', mul_zero]
    · refine ⟨n, Or.inr ?_⟩
      have hn' : posPow y.1 n * star (posPow x.1 k) = 0 := hn
      calc posPow y.1 n * star x.1
          = posPow y.1 n * star (posPow x.1 target) := by rw [htarget]
        _ = posPow y.1 n * star (posPow x.1 (diff + k)) := by rw [← hk_add, add_comm]
        _ = posPow y.1 n * (star (posPow x.1 k) * star (posPow x.1 diff)) := by
              rw [posPow_add, star_mul]
        _ = (posPow y.1 n * star (posPow x.1 k)) * star (posPow x.1 diff) := by
              rw [mul_assoc]
        _ = 0 := by rw [hn', zero_mul]

/-- If `x` and `y` are adjacent in $\Gamma'(R)$ and `i, j : ℕ+` satisfy
`posPow x.1 i ≠ 0`, `posPow y.1 j ≠ 0`, and `posPow x.1 i ≠ posPow y.1 j`,
then `x^i` and `y^j` are adjacent in $\Gamma'(R)$. -/
theorem genZeroDivisorGraph_adj_posPow
    {x y : nonZeroTwoSidedZeroDivisors R} (hxy : (genZeroDivisorGraph R).Adj x y)
    {i j : ℕ+} (hi : posPow x.1 i ≠ 0) (hj : posPow y.1 j ≠ 0)
    (hne : posPow x.1 i ≠ posPow y.1 j) :
    (genZeroDivisorGraph R).Adj
      ⟨posPow x.1 i, posPow_mem_nonZeroTwoSidedZeroDivisors x.2 hi⟩
      ⟨posPow y.1 j, posPow_mem_nonZeroTwoSidedZeroDivisors y.2 hj⟩ := by
  rw [genZeroDivisorGraph_adj] at hxy ⊢
  refine ⟨fun h ↦ hne (congrArg Subtype.val h), ?_⟩
  obtain ⟨n, hn | hn⟩ := hxy.2
  · refine ⟨n, Or.inl ?_⟩
    have h1 : posPow (posPow x.1 i) n * star y.1 = 0 := by
      rw [posPow_mul]
      rcases pnat_eq_one_or_add_one i with rfl | ⟨m, rfl⟩
      · simpa using hn
      · have hmul : (m + 1) * n = m * n + n := (add_mul m 1 n).trans (by rw [one_mul])
        rw [hmul, posPow_add, mul_assoc, hn, mul_zero]
    rcases pnat_eq_one_or_add_one j with rfl | ⟨m, rfl⟩
    · simpa using h1
    · change posPow (posPow x.1 i) n * star (posPow y.1 (m + 1)) = 0
      rw [posPow_succ, star_mul, ← mul_assoc, h1, zero_mul]
  · refine ⟨n, Or.inr ?_⟩
    have h1 : posPow (posPow y.1 j) n * star x.1 = 0 := by
      rw [posPow_mul]
      rcases pnat_eq_one_or_add_one j with rfl | ⟨m, rfl⟩
      · simpa using hn
      · have hmul : (m + 1) * n = m * n + n := (add_mul m 1 n).trans (by rw [one_mul])
        rw [hmul, posPow_add, mul_assoc, hn, mul_zero]
    rcases pnat_eq_one_or_add_one i with rfl | ⟨m, rfl⟩
    · simpa using h1
    · change posPow (posPow y.1 j) n * star (posPow x.1 (m + 1)) = 0
      rw [posPow_succ, star_mul, ← mul_assoc, h1, zero_mul]

/-- If `x` and `y` are adjacent in $\Gamma'(S)$ for a unital $*$-ring `S` and `1 ≤ i`, `1 ≤ j`
satisfy `x.1 ^ i ≠ 0`, `y.1 ^ j ≠ 0`, and `x.1 ^ i ≠ y.1 ^ j`, then `x^i` and `y^j` are adjacent
in $\Gamma'(S)$. -/
theorem genZeroDivisorGraph_adj_pow {S : Type*} [Ring S] [StarRing S]
    {x y : nonZeroTwoSidedZeroDivisors S} (hxy : (genZeroDivisorGraph S).Adj x y)
    {i j : ℕ} (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hi0 : x.1 ^ i ≠ 0) (hj0 : y.1 ^ j ≠ 0)
    (hne : x.1 ^ i ≠ y.1 ^ j) :
    (genZeroDivisorGraph S).Adj
      ⟨x.1 ^ i, posPow_eq_pow x.1 ⟨i, hi1⟩ ▸
        posPow_mem_nonZeroTwoSidedZeroDivisors x.2
          (by rw [posPow_eq_pow x.1 ⟨i, hi1⟩]; exact hi0)⟩
      ⟨y.1 ^ j, posPow_eq_pow y.1 ⟨j, hj1⟩ ▸
        posPow_mem_nonZeroTwoSidedZeroDivisors y.2
          (by rw [posPow_eq_pow y.1 ⟨j, hj1⟩]; exact hj0)⟩ := by
  rw [genZeroDivisorGraph_adj_iff_pow] at hxy ⊢
  refine ⟨fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩
  obtain ⟨n, hn1, hn | hn⟩ := hxy.2
  · refine ⟨n, hn1, Or.inl ?_⟩
    dsimp
    obtain ⟨mi, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    obtain ⟨mj, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [← pow_mul, add_mul, one_mul, pow_add, pow_succ, star_mul, mul_assoc,
      ← mul_assoc (x.1 ^ n), hn, zero_mul, mul_zero]
  · refine ⟨n, hn1, Or.inr ?_⟩
    dsimp
    obtain ⟨mi, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    obtain ⟨mj, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [← pow_mul, add_mul, one_mul, pow_add, pow_succ, star_mul, mul_assoc,
      ← mul_assoc (y.1 ^ n), hn, zero_mul, mul_zero]

/-- In a unital $*$-ring `S`, a projection `e ∈ Z^*(S)` and `x ∈ Z^*(S)` are adjacent in
$\Gamma'(S)$ iff `x^n ∈ S(1 - e)` for some `n ≥ 1`. -/
theorem genZeroDivisorGraph_adj_projection_iff {S : Type*} [Ring S] [StarRing S]
    {e x : nonZeroTwoSidedZeroDivisors S} (he : IsStarProjection e.1) :
    (genZeroDivisorGraph S).Adj e x ↔
      ∃ n : ℕ, 1 ≤ n ∧ x.1 ^ n ∈ Set.range (fun r : S ↦ r * (1 - e.1)) := by
  rw [genZeroDivisorGraph_adj_iff_pow]
  constructor
  · rintro ⟨_, n, hn1, hex | hxe⟩
    · have hex' : e.1 * star x.1 = 0 := by rwa [he.pow_eq (by omega)] at hex
      have hxe' : x.1 * e.1 = 0 := by
        have hst := congrArg star hex'
        simpa [star_mul, he.isSelfAdjoint.star_eq] using hst
      exact ⟨1, le_rfl, x.1, by simp [mul_sub, hxe']⟩
    · rw [he.isSelfAdjoint.star_eq] at hxe
      exact ⟨n, hn1, x.1 ^ n, by simp [mul_sub, hxe]⟩
  · rintro ⟨n, hn1, r, hr⟩
    have hxe : x.1 ^ n * e.1 = 0 := by
      rw [← hr, mul_assoc, he.one_sub_mul_self, mul_zero]
    have hne : e ≠ x := by
      intro heq
      rw [← heq, he.pow_eq (by omega), he.isIdempotentElem.eq] at hxe
      exact e.2.1 hxe
    exact ⟨hne, n, hn1, Or.inr (by rwa [he.isSelfAdjoint.star_eq])⟩

/-- Two projections `e, f ∈ Z^*(R)` in a non-unital $*$-ring `R` are adjacent in $\Gamma'(R)$
iff `e * f = 0 ∧ f * e = 0`. -/
theorem genZeroDivisorGraph_adj_projection_projection_iff
    {e f : nonZeroTwoSidedZeroDivisors R}
    (he : IsStarProjection e.1) (hf : IsStarProjection f.1) :
    (genZeroDivisorGraph R).Adj e f ↔ e.1 * f.1 = 0 ∧ f.1 * e.1 = 0 := by
  have he_pow : ∀ n : ℕ+, posPow e.1 n = e.1 := fun n ↦ by
    induction n using PNat.recOn with
    | one => rfl
    | succ k hk => rw [posPow_succ, hk, he.isIdempotentElem.eq]
  have hf_pow : ∀ n : ℕ+, posPow f.1 n = f.1 := fun n ↦ by
    induction n using PNat.recOn with
    | one => rfl
    | succ k hk => rw [posPow_succ, hk, hf.isIdempotentElem.eq]
  rw [genZeroDivisorGraph_adj]
  constructor
  · rintro ⟨_, n, h | h⟩
    · rw [he_pow, hf.isSelfAdjoint.star_eq] at h
      exact ⟨h, by simpa [star_mul, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq]
        using congrArg star h⟩
    · rw [hf_pow, he.isSelfAdjoint.star_eq] at h
      exact ⟨by simpa [star_mul, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq]
        using congrArg star h, h⟩
  · rintro ⟨hef, hfe⟩
    have hne : e ≠ f := by
      intro h
      rw [← h, he.isIdempotentElem.eq] at hef
      exact e.2.1 hef
    exact ⟨hne, 1, Or.inl (by simpa [hf.isSelfAdjoint.star_eq] using hef)⟩

end NilpotentAndNeighborhoods

/-! ### 4. Concrete Separating Examples -/

section Examples

section ZModExamples

open scoped Papers.arxiv_2403_10161.ZModStar

/-- In $\mathbb{Z}_8$ with identity involution, $\Gamma^*(\mathbb{Z}_8)$ is not isomorphic to
$\Gamma'(\mathbb{Z}_8)$ (`2` and `6` are non-adjacent in $\Gamma^*$, while $\Gamma'$ is `K_3`). -/
theorem isEmpty_genZeroDivisorGraph_iso_starZeroDivisorGraph_zmod_eight :
    IsEmpty (starZeroDivisorGraph (ZMod 8) ≃g genZeroDivisorGraph (ZMod 8)) := by
  refine ⟨fun e ↦ ?_⟩
  have h2mem : (2 : ZMod 8) ∈ nonZeroTwoSidedZeroDivisors (ZMod 8) :=
    ⟨by decide, 4, by decide, Or.inl (by decide)⟩
  have h6mem : (6 : ZMod 8) ∈ nonZeroTwoSidedZeroDivisors (ZMod 8) :=
    ⟨by decide, 4, by decide, Or.inl (by decide)⟩
  let v2 : nonZeroTwoSidedZeroDivisors (ZMod 8) := ⟨2, h2mem⟩
  let v6 : nonZeroTwoSidedZeroDivisors (ZMod 8) := ⟨6, h6mem⟩
  have hall_adj : ∀ x y : nonZeroTwoSidedZeroDivisors (ZMod 8),
      x ≠ y → (genZeroDivisorGraph (ZMod 8)).Adj x y := by
    intro x y hxy
    have hnil : IsNilpotent x.1 := by
      rcases x with ⟨w, hw⟩
      have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 :=
        (by decide : ∀ z : ZMod 8, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨
          z = 7) w
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hw.1
      · exfalso; exact not_isUnit_of_mem_twoSidedZeroDivisors hw.2 isUnit_one
      · exact ⟨3, show (2 : ZMod 8) ^ 3 = 0 by decide⟩
      · exfalso
        exact not_isUnit_of_mem_twoSidedZeroDivisors hw.2 ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
      · exact ⟨2, show (4 : ZMod 8) ^ 2 = 0 by decide⟩
      · exfalso
        exact not_isUnit_of_mem_twoSidedZeroDivisors hw.2 ⟨⟨5, 5, by decide, by decide⟩, rfl⟩
      · exact ⟨3, show (6 : ZMod 8) ^ 3 = 0 by decide⟩
      · exfalso
        exact not_isUnit_of_mem_twoSidedZeroDivisors hw.2 ⟨⟨7, 7, by decide, by decide⟩, rfl⟩
    exact IsNilpotent.isUniversal_genZeroDivisorGraph hnil hxy
  have hne26 : v2 ≠ v6 := fun h ↦
    absurd (congrArg Subtype.val h) (show (2 : ZMod 8) ≠ 6 by decide)
  have hnab : ¬ (starZeroDivisorGraph (ZMod 8)).Adj v2 v6 := by
    intro hadj
    rw [starZeroDivisorGraph_adj] at hadj
    have h26 : (2 : ZMod 8) * (6 : ZMod 8) = 0 := by simpa [star_trivial] using hadj.2
    exact absurd h26 (by decide)
  have he_adj : (genZeroDivisorGraph (ZMod 8)).Adj (e v2) (e v6) :=
    hall_adj (e v2) (e v6) (fun h ↦ hne26 (e.injective h))
  exact hnab ((e.map_rel_iff).mp he_adj)

/-- In $\mathbb{Z}_8$ with identity involution, $\Gamma(\mathbb{Z}_8)$ is not isomorphic to
$\Gamma'(\mathbb{Z}_8)$. -/
theorem isEmpty_genZeroDivisorGraph_iso_zeroDivisorGraph_zmod_eight :
    IsEmpty (SimpleGraph.zeroDivisorGraph (ZMod 8) ≃g genZeroDivisorGraph (ZMod 8)) := by
  refine ⟨fun e ↦ ?_⟩
  exact isEmpty_genZeroDivisorGraph_iso_starZeroDivisorGraph_zmod_eight.false
    (starZeroDivisorGraphIsoZeroDivisorGraph.trans e)

/-- In $M_2(\mathbb{Z}_2)$ with transpose involution, Redmond's zero-divisor graph
$\overline{\Gamma(M_2(\mathbb{Z}_2))}$ is not isomorphic to $\Gamma'(M_2(\mathbb{Z}_2))$
(`E_{12}` is universal in $\Gamma'$, whereas $\overline{\Gamma}$ has no universal vertex). -/
theorem isEmpty_redmond_iso_genZeroDivisorGraph_mat_two_zmod_two :
    IsEmpty
      (redmondZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2)) ≃g
        genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  refine ⟨fun e ↦ ?_⟩
  let E12 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  have hE12_sq : E12 ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12, sq, Matrix.mul_apply]
  have hE12_ne : E12 ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [E12] at h01
  have hE12_mem : E12 ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    isNilpotent_mem_nonZeroTwoSidedZeroDivisors hE12_ne ⟨2, hE12_sq⟩
  let vE12 : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) := ⟨E12, hE12_mem⟩
  have huniv : (genZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).IsUniversal vE12 :=
    IsNilpotent.isUniversal_genZeroDivisorGraph ⟨2, hE12_sq⟩
  let u := e.symm vE12
  have hu_univ :
      (redmondZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).IsUniversal u := by
    intro w huw
    have hne : vE12 ≠ e w := fun h ↦ huw (by rw [← e.symm_apply_apply w, ← h])
    have hadj : (genZeroDivisorGraph _).Adj vE12 (e w) := huniv hne
    rw [show vE12 = e u from (e.apply_symm_apply vE12).symm, e.map_rel_iff] at hadj
    exact hadj
  have hne0 : ∃ i₀ j₀ : Fin 2, u.1 i₀ j₀ ≠ 0 := by
    by_contra! h0
    apply u.2.1
    ext i j; exact h0 i j
  obtain ⟨i₀, j₀, hij0⟩ := hne0
  have hnot_univ : ∃ w : nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      w ≠ u ∧ ¬ (redmondZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj u w := by
    by_cases hsingle : u.1 = Matrix.single i₀ i₀ 1
    · let k : Fin 2 := 1 - i₀
      have hki : k ≠ i₀ := by fin_cases i₀ <;> simp [k]
      let B : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.single i₀ i₀ 1 + Matrix.single i₀ k 1
      have hB_mem : B ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
        refine ⟨fun h ↦ ?_, Matrix.single k k 1, fun h ↦ ?_, Or.inr ?_⟩
        · have h0 := congrFun (congrFun h i₀) i₀
          fin_cases i₀ <;> simp [B, k] at h0
        · have h0 := congrFun (congrFun h k) k; simp at h0
        · ext i j
          fin_cases i₀ <;> fin_cases i <;> fin_cases j <;>
            simp [B, k, Matrix.mul_apply, Matrix.single_apply]
      refine ⟨⟨B, hB_mem⟩, fun h ↦ ?_, fun hadj ↦ ?_⟩
      · have hk_eq := congrFun (congrFun (congrArg Subtype.val h) i₀) k
        fin_cases i₀ <;> simp [B, hsingle, k] at hk_eq
      · rw [redmondZeroDivisorGraph_adj] at hadj
        rcases hadj.2 with hAB | hBA
        · have hk_eq := congrFun (congrFun hAB i₀) k
          fin_cases i₀ <;> simp [hsingle, B, k, Matrix.mul_apply] at hk_eq
        · have hi_eq := congrFun (congrFun hBA i₀) i₀
          fin_cases i₀ <;> simp [hsingle, B, k, Matrix.mul_apply] at hi_eq
    · by_cases hij : i₀ = j₀
      · subst hij
        let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single i₀ i₀ 1
        let k : Fin 2 := 1 - i₀
        have hki : k ≠ i₀ := by fin_cases i₀ <;> simp [k]
        have hB_mem : B ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
          refine ⟨fun h ↦ ?_, Matrix.single k k 1, fun h ↦ ?_, Or.inl ?_⟩
          · have h0 := congrFun (congrFun h i₀) i₀; simp [B] at h0
          · have h0 := congrFun (congrFun h k) k; simp at h0
          · simp [B, hki.symm]
        refine ⟨⟨B, hB_mem⟩, fun h ↦ hsingle (congrArg Subtype.val h).symm, fun hadj ↦ ?_⟩
        rw [redmondZeroDivisorGraph_adj] at hadj
        rcases hadj.2 with hAB | hBA
        · have h0 := congrFun (congrFun hAB i₀) i₀
          fin_cases i₀ <;>
            exact hij0 (by simpa [B, Matrix.mul_apply] using h0)
        · have h0 := congrFun (congrFun hBA i₀) i₀
          fin_cases i₀ <;>
            exact hij0 (by simpa [B, Matrix.mul_apply] using h0)
      · let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single j₀ i₀ 1
        have hB_mem : B ∈ nonZeroTwoSidedZeroDivisors (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
          refine ⟨fun h ↦ ?_, Matrix.single j₀ i₀ 1, fun h ↦ ?_, Or.inl ?_⟩
          · have h0 := congrFun (congrFun h j₀) i₀; simp [B] at h0
          · have h0 := congrFun (congrFun h j₀) i₀; simp at h0
          · simp [B, hij]
        refine ⟨⟨B, hB_mem⟩, fun h ↦ ?_, fun hadj ↦ ?_⟩
        · have h0 := congrFun (congrFun (congrArg Subtype.val h) i₀) j₀
          simp [B, hij] at h0
          exact hij0 h0.symm
        · rw [redmondZeroDivisorGraph_adj] at hadj
          rcases hadj.2 with hAB | hBA
          · have h0 := congrFun (congrFun hAB i₀) i₀
            fin_cases i₀ <;> fin_cases j₀ <;>
              (try exact absurd rfl hij) <;>
              exact hij0 (by simpa [B, Matrix.mul_apply] using h0)
          · have h0 := congrFun (congrFun hBA j₀) j₀
            fin_cases i₀ <;> fin_cases j₀ <;>
              (try exact absurd rfl hij) <;>
              exact hij0 (by simpa [B, Matrix.mul_apply] using h0)
  obtain ⟨w, hwu, hnot⟩ := hnot_univ
  exact hnot (hu_univ hwu.symm)

end ZModExamples

/-- For $R = \mathbb{Z}_3 \times \mathbb{Z}_3$ with swap involution $(x,y)^* = (y,x)$,
$\Gamma'(R)$ is disconnected (`(1, 0)` and `(0, 1)` lie in distinct components). -/
theorem not_connected_genZeroDivisorGraph_swapProd_zmod_three :
    ¬ (genZeroDivisorGraph (SwapProd (ZMod 3))).Connected := by
  intro hc
  let x : SwapProd (ZMod 3) := ⟨(1, 0)⟩
  let y : SwapProd (ZMod 3) := ⟨(0, 1)⟩
  have hx : x ∈ nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 3)) := by
    rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
    exact ⟨Or.inl (by decide), 0, 1, Or.inr (by decide), by simp [x], by simp [x]⟩
  have hy : y ∈ nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 3)) := by
    rw [SwapProd.mem_nonZeroTwoSidedZeroDivisors_iff]
    exact ⟨Or.inr (by decide), 1, 0, Or.inl (by decide), by simp [y], by simp [y]⟩
  obtain ⟨w⟩ := hc ⟨x, hx⟩ ⟨y, hy⟩
  have hclopen : ∀ v : nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 3)),
      v.1.snd = 0 → ∀ u, (genZeroDivisorGraph (SwapProd (ZMod 3))).Adj v u → u.1.snd = 0 := by
    intro v hv u huv
    rw [genZeroDivisorGraph_adj] at huv
    obtain ⟨n, h | h⟩ := huv.2
    · have h1 : (posPow v.1 n * star u.1).fst = 0 := congrArg SwapProd.fst h
      have h2 : (posPow v.1 n * star u.1).snd = 0 := congrArg SwapProd.snd h
      rw [posPow_eq_pow, SwapProd.fst_mul, SwapProd.fst_pow, SwapProd.fst_star] at h1
      rw [posPow_eq_pow, SwapProd.snd_mul, SwapProd.snd_pow, SwapProd.snd_star, hv] at h2
      have hv1 : v.1.fst ≠ 0 := fun hf ↦ v.2.1 (SwapProd.ext_coords hf hv)
      have hv_pow : v.1.fst ^ (n : ℕ) ≠ 0 := pow_ne_zero _ hv1
      exact mul_eq_zero.mp h1 |>.resolve_left hv_pow
    · have h1 : (posPow u.1 n * star v.1).fst = 0 := congrArg SwapProd.fst h
      have h2 : (posPow u.1 n * star v.1).snd = 0 := congrArg SwapProd.snd h
      rw [posPow_eq_pow, SwapProd.fst_mul, SwapProd.fst_pow, SwapProd.fst_star, hv, mul_zero] at h1
      rw [posPow_eq_pow, SwapProd.snd_mul, SwapProd.snd_pow, SwapProd.snd_star] at h2
      have hv1 : v.1.fst ≠ 0 := fun hf ↦ v.2.1 (SwapProd.ext_coords hf hv)
      have hu2 : u.1.snd ^ (n : ℕ) = 0 := mul_eq_zero.mp h2 |>.resolve_right hv1
      exact eq_zero_of_pow_eq_zero hu2
  have hwalk : ∀ {a b : nonZeroTwoSidedZeroDivisors (SwapProd (ZMod 3))},
      (genZeroDivisorGraph (SwapProd (ZMod 3))).Walk a b → a.1.snd = 0 → b.1.snd = 0 := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclopen _ ha _ hadj)
  have hy0 : y.snd = 0 := hwalk w rfl
  exact absurd hy0 (by decide)

end Examples

end Papers.arxiv_2403_10161
