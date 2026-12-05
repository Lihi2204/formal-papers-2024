module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01039.ConeDuality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directional Capacities, Edge Faces, and Extreme-Point Adjacency (Theorem `th:adjac`)

This module formalizes directional capacity attainment, edge-face geometry along Hasse arcs, and
Theorem `th:adjac` (Ando–Fujishige [af4]) of Section 2.2 in Yasuko Matsui, Takeshi Naitoh, and
Ping Zhan, *"A first efficient algorithm for enumerating all the extreme points of a bisubmodular
polyhedron"* (`arXiv:2405.01039`):

## Main results

* `dirCapacity_isGreatest`, `arcCapacity_pos_of_mem_vertexSignedPoset`: attainment and positivity
  of directional capacities along arcs of `G(x)`.
* `step_along_vertexHasse`: stepping from a vertex `x` along any Hasse arc `a ∈ ℋ(x)` by
  `c(x, a)` reaches an adjacent vertex `x' = x + c(x, a) • a` with edge face
  `F_a = segment ℝ x x'`, `ℱ(x) ∩ ℱ(x') = {A ∈ ℱ(x) | ⟨a, χ_A⟩ = 0}`, `-a ∈ ℋ(x')`, and
  `G̃'(x, a) = G̃'(x', -a)`.
* `opposing_pair_augmentGraph_iff`: `±a` is the unique opposing pair in `G̃'(x, a)`.
* `adjacentVertices_iff`, `adjacentVertices_iff_raw` (Theorem `th:adjac`): two distinct vertices
  `x, x'` of `P_*(f)` are adjacent iff there exist `a ∈ ℋ(x)` and `a' ∈ ℋ(x')` with `a' = -a`
  and `G̃'(x, a) = G̃'(x', a')`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

private lemma sum_neg_of_nonpos_of_exists_neg' {ι : Type*} {s : Finset ι} {g : ι → ℝ}
    (hle : ∀ i ∈ s, g i ≤ 0) (hex : ∃ i ∈ s, g i < 0) : ∑ i ∈ s, g i < 0 := by
  have hlt : ∑ i ∈ s, g i < ∑ _i ∈ s, (0 : ℝ) :=
    Finset.sum_lt_sum (fun i hi => hle i hi) hex
  simpa using hlt

section AdjacencyTheorem

variable {N : Type*}

/-- Directional capacity `dirCapacity f x v` attains its maximum whenever `x ∈ P_*(f)` and
`v ≠ 0`. -/
theorem dirCapacity_isGreatest {f : SignedSubset N → ℝ} {x v : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) (hv : v ≠ 0) :
    IsGreatest {α : ℝ | 0 ≤ α ∧ x + α • v ∈ bisubmodularPolyhedron f} (dirCapacity f x v) := by
  let S : Set ℝ := {α : ℝ | 0 ≤ α ∧ x + α • v ∈ bisubmodularPolyhedron f}
  have hSne : S.Nonempty := ⟨0, le_refl 0, by simpa using hx⟩
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {α : ℝ | 0 ≤ α} := isClosed_Ici
    have h2 : IsClosed {α : ℝ | x + α • v ∈ bisubmodularPolyhedron f} :=
      (isClosed_bisubmodularPolyhedron f).preimage (by fun_prop)
    exact h1.inter h2
  have hSbdd : BddAbove S := by
    obtain ⟨k, hk⟩ : ∃ k : N, v k ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    let M : ℝ := (|x k| + |f (SignedSubset.singlePos k)| + |f (SignedSubset.singleNeg k)|) / |v k|
    refine ⟨M, fun α hα => ?_⟩
    have ⟨hl, hu⟩ := coord_bounds_of_mem_bisubmodularPolyhedron hα.2 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl hu
    have habs : |x k + α * v k| ≤
        |f (SignedSubset.singlePos k)| + |f (SignedSubset.singleNeg k)| := by
      rw [abs_le]
      exact ⟨by linarith [le_abs_self (f (SignedSubset.singleNeg k)),
          abs_nonneg (f (SignedSubset.singlePos k))],
        by linarith [le_abs_self (f (SignedSubset.singlePos k)),
          abs_nonneg (f (SignedSubset.singleNeg k))]⟩
    have hαv : α * |v k| ≤ |x k| + |f (SignedSubset.singlePos k)| +
        |f (SignedSubset.singleNeg k)| := by
      have htri : |α * v k| ≤ |x k + α * v k| + |x k| := by
        have := abs_sub (x k + α * v k) (x k)
        simpa [add_sub_cancel_left] using this
      rw [abs_mul, abs_of_nonneg hα.1] at htri
      linarith
    exact (le_div_iff₀ (abs_pos.2 hk)).2 hαv
  rw [dirCapacity_eq_sSup]
  exact ⟨hSclosed.csSup_mem hSne hSbdd, fun α hα => le_csSup hSbdd hα⟩

variable [Fintype N] [DecidableEq N]

/-- `arcCapacity f x a > 0` for every arc `a` in `vertexSignedPoset f x`. -/
theorem arcCapacity_pos_of_mem_vertexSignedPoset {f : SignedSubset N → ℝ} {x : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) {a : N → ℤ} (ha : a ∈ (vertexSignedPoset f x).arcs) :
    0 < arcCapacity f x a := by
  have hvalid := (vertexSignedPoset f x).valid a ha
  have hgt := dirCapacity_isGreatest hx (arcReal_ne_zero hvalid.ne_zero)
  rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron] at hx
  obtain ⟨t, ht0, hslack⟩ :=
    TauCeti.exists_pos_forall_add_smul_mem_polyhedron hx (arcReal a)
  have hmem : x + t • arcReal a ∈ bisubmodularPolyhedron f := by
    rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron]
    refine hslack t (abs_of_pos ht0).le fun A hA => ?_
    rw [TauCeti.mem_activeSet, negEvalSignedDual_apply, neg_inj] at hA
    rw [negEvalSignedDual_apply, evalSigned_arcReal]
    have hle : dotInt a A.charVec ≤ 0 :=
      (mem_vertexSignedPoset_iff.1 ha).2 A (mem_tightFamily_iff.2 hA)
    have hleR : (dotInt a A.charVec : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  have htle : t ≤ dirCapacity f x (arcReal a) := hgt.2 ⟨ht0.le, hmem⟩
  rw [arcCapacity_eq_dirCapacity]
  have hfun : (fun k => (a k : ℝ)) = arcReal a := funext fun k => (arcReal_apply a k).symm
  rw [hfun]; linarith

/-- For any `x ∈ P_*(f)` and `y ∈ P_*(f)`, `y - x ∈ arcCone (vertexSignedPoset f x)`. -/
theorem sub_mem_arcCone_vertexSignedPoset {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x y : N → ℝ} (hx : x ∈ bisubmodularPolyhedron f) (hy : y ∈ bisubmodularPolyhedron f) :
    y - x ∈ arcCone (vertexSignedPoset f x) := by
  rw [mem_arcCone_iff_forall_ideals, ideals_vertexSignedPoset_eq_tightFamily hf hx]
  intro A hA
  rw [evalSigned_sub, mem_tightFamily_iff.1 hA]
  linarith [mem_bisubmodularPolyhedron_iff.1 hy A]

/-- Stepping from a vertex `x` along a Hasse arc `a ∈ ℋ(x)` by `c = arcCapacity f x a` yields an
adjacent vertex `x' = x + c • arcReal a` with edge face `F_a = segment ℝ x x'`,
`ℱ(x) ∩ ℱ(x') = {A ∈ ℱ(x) | ⟨a, χ_A⟩ = 0}`, `-a ∈ ℋ(x')`, and `G̃'(x, a) = G̃'(x', -a)`. -/
theorem step_along_vertexHasse {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {a : N → ℤ} (ha : a ∈ (vertexHasse f x).arcs) :
    let ha_b : IsBidirectedBoundary a := (vertexHasse f x).valid a ha
    let c : ℝ := arcCapacity f x a
    let x' : N → ℝ := x + c • arcReal a
    0 < c ∧
    x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) ∧
    AdjacentVertices f x x' ∧
    bisubmodularPolyhedron f ∩
      {z | {A ∈ tightFamily f x | dotInt a A.charVec = 0} ⊆ tightFamily f z} = segment ℝ x x' ∧
    tightFamily f x ∩ tightFamily f x' = {A ∈ tightFamily f x | dotInt a A.charVec = 0} ∧
    -a ∈ (vertexHasse f x').arcs ∧
    (augmentGraph f x a ha_b).transitiveClosure =
      (augmentGraph f x' (-a) ha_b.neg).transitiveClosure := by
  intro ha_b c x'
  have hxP : x ∈ bisubmodularPolyhedron f := hx.1
  have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  have haG : a ∈ (vertexSignedPoset f x).arcs := by
    rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
      (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive] at ha
    exact ha.1
  have hc_pos : 0 < c := arcCapacity_pos_of_mem_vertexSignedPoset hxP haG
  have hc_eq : c = dirCapacity f x (arcReal a) := by
    have hfun : (fun k => (a k : ℝ)) = arcReal a := funext fun k => (arcReal_apply a k).symm
    change arcCapacity f x a = dirCapacity f x (arcReal a)
    rw [arcCapacity_eq_dirCapacity, hfun]
  have hgt := dirCapacity_isGreatest hxP (arcReal_ne_zero ha_b.ne_zero)
  have hx'P : x' ∈ bisubmodularPolyhedron f := by
    change x + c • arcReal a ∈ bisubmodularPolyhedron f
    rw [hc_eq]; exact hgt.1.2
  have hne : x ≠ x' := by
    intro h
    have h0 : c • arcReal a = 0 := by
      have := congrArg (· - x) h
      simpa [x'] using this.symm
    rcases smul_eq_zero.1 h0 with hc0 | ha0
    · linarith
    · exact arcReal_ne_zero ha_b.ne_zero ha0
  obtain ⟨y, hya, hyv⟩ := exists_separating_functional_of_mem_hasseDiagram hG
    (vertexHasse_eq_hasseDiagram f x ▸ ha)
  have hsep := eq_or_neg_of_mem_tc_addNegArc_dot_zero ha_b hya hyv
  let Fa : Set (SignedSubset N) := {A ∈ tightFamily f x | dotInt a A.charVec = 0}
  have hIdeals_aug : (augmentGraph f x a ha_b).ideals = Fa := by
    ext A
    rw [augmentGraph_eq_addNegArc, BidirectedGraph.mem_ideals_iff]
    constructor
    · intro hA
      have hAx : A ∈ tightFamily f x := by
        rw [← ideals_vertexSignedPoset_eq_tightFamily hf hxP, BidirectedGraph.mem_ideals_iff]
        exact fun v hv => hA v ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr hv))
      have h1 : dotInt a A.charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 haG).2 A hAx
      have h2 : dotInt (-a) A.charVec ≤ 0 :=
        hA (-a) ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl))
      rw [dotInt_neg_left] at h2
      exact ⟨hAx, by omega⟩
    · rintro ⟨hAx, hdot0⟩ v hv
      rcases (BidirectedGraph.mem_addNegArc_iff ha_b).1 hv with rfl | hvG
      · rw [dotInt_neg_left, hdot0]; omega
      · exact (mem_vertexSignedPoset_iff.1 hvG).2 A hAx
  have hFace_eq : bisubmodularPolyhedron f ∩ {z | Fa ⊆ tightFamily f z} = segment ℝ x x' := by
    ext z
    constructor
    · rintro ⟨hzP, hzFa⟩
      have hsub_cone : z - x ∈ arcCone (vertexSignedPoset f x) :=
        sub_mem_arcCone_vertexSignedPoset hf hxP hzP
      obtain ⟨d, hd_nn, hd_eq⟩ := mem_arcCone_iff.1 hsub_cone
      have hy_aug : ∀ v ∈ (augmentGraph f x a ha_b).arcs, ∑ k : N, (v k : ℝ) * y k ≤ 0 := by
        intro v hv
        rw [augmentGraph_eq_addNegArc] at hv
        exact hsep.1 v (((vertexSignedPoset f x).addNegArc a ha_b).subset_transitiveClosure hv)
      obtain ⟨e, he_nn, he_id, hy_eq⟩ := level_set_decomposition (augmentGraph f x a ha_b) hy_aug
      have hdot_zx : ∑ k : N, (z - x) k * y k = 0 := by
        rw [hy_eq]
        have hrew : ∑ k : N, (z - x) k * (∑ A : SignedSubset N, e A • arcReal A.charVec) k =
            ∑ A : SignedSubset N, e A * evalSigned (z - x) A := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply]
          calc ∑ k : N, (z - x) k * ∑ A : SignedSubset N, e A * (A.charVec k : ℝ)
              = ∑ k : N, ∑ A : SignedSubset N, e A * ((A.charVec k : ℝ) * (z - x) k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by ring
            _ = ∑ A : SignedSubset N, ∑ k : N, e A * ((A.charVec k : ℝ) * (z - x) k) :=
                Finset.sum_comm
            _ = ∑ A : SignedSubset N, e A * evalSigned (z - x) A := by
                refine Finset.sum_congr rfl fun A _ => ?_
                rw [← Finset.mul_sum, evalSigned_eq_sum_charVec]
        rw [hrew]
        refine Finset.sum_eq_zero fun A _ => ?_
        by_cases he0 : e A = 0
        · simp [he0]
        · have hAFa : A ∈ Fa := hIdeals_aug ▸ he_id A he0
          rw [evalSigned_sub, mem_tightFamily_iff.1 (hzFa hAFa), mem_tightFamily_iff.1 hAFa.1,
            sub_self, mul_zero]
      have hdot_d : ∑ v : (vertexSignedPoset f x).arcFinset,
          d v * ∑ k : N, (v.1 k : ℝ) * y k = 0 := by
        rw [← hdot_zx, hd_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply]
        calc ∑ v : (vertexSignedPoset f x).arcFinset, d v * ∑ k : N, (v.1 k : ℝ) * y k
            = ∑ v : (vertexSignedPoset f x).arcFinset,
                ∑ k : N, d v * ((v.1 k : ℝ) * y k) := by
              refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
          _ = ∑ k : N, ∑ v : (vertexSignedPoset f x).arcFinset,
                d v * ((v.1 k : ℝ) * y k) := Finset.sum_comm
          _ = ∑ k : N, (∑ v : (vertexSignedPoset f x).arcFinset, d v * (v.1 k : ℝ)) * y k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
      have hd_zero : ∀ v : (vertexSignedPoset f x).arcFinset, v.1 ≠ a → d v = 0 := by
        intro v hvne
        by_contra hdne
        have hdpos : 0 < d v := lt_of_le_of_ne (hd_nn v) (Ne.symm hdne)
        have hlt : d v * ∑ k : N, (v.1 k : ℝ) * y k < 0 :=
          mul_neg_of_pos_of_neg hdpos (hyv v.1 (BidirectedGraph.mem_arcFinset_iff.1 v.2) hvne)
        have hle_all : ∀ u : (vertexSignedPoset f x).arcFinset,
            d u * ∑ k : N, (u.1 k : ℝ) * y k ≤ 0 := fun u => by
          by_cases hua : u.1 = a
          · rw [hua, hya, mul_zero]
          · exact mul_nonpos_of_nonneg_of_nonpos (hd_nn u)
              (hyv u.1 (BidirectedGraph.mem_arcFinset_iff.1 u.2) hua).le
        linarith [sum_neg_of_nonpos_of_exists_neg' (fun u _ => hle_all u)
          ⟨v, Finset.mem_univ v, hlt⟩]
      let aG : (vertexSignedPoset f x).arcFinset := ⟨a, BidirectedGraph.mem_arcFinset_iff.2 haG⟩
      have hzx : z - x = d aG • arcReal a := by
        rw [hd_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ aG)]
        have hrest : ∑ v ∈ Finset.univ.erase aG, d v • arcReal v.1 = 0 :=
          Finset.sum_eq_zero fun v hv => by
            have hne' : v.1 ≠ a := fun h => (Finset.ne_of_mem_erase hv) (Subtype.ext h)
            simp [hd_zero v hne']
        rw [hrest, add_zero]
      have hz_eq : z = x + d aG • arcReal a := by rw [← hzx, add_sub_cancel]
      have hd_le : d aG ≤ c := by rw [hc_eq]; exact hgt.2 ⟨hd_nn aG, hz_eq ▸ hzP⟩
      let s : ℝ := d aG / c
      refine ⟨1 - s, s, sub_nonneg.2 ((div_le_one hc_pos).2 hd_le),
        div_nonneg (hd_nn aG) hc_pos.le, sub_add_cancel 1 s, ?_⟩
      funext k
      simp only [hz_eq, x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, s]
      field_simp [ne_of_gt hc_pos]
      ring
    · rintro ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
      refine ⟨convex_bisubmodularPolyhedron f hxP hx'P ht₁ ht₂ hsum, fun A hAFa => ?_⟩
      rw [mem_tightFamily_iff]
      have hx'A : evalSigned x' A = f A := by
        rw [show x' = x + c • arcReal a from rfl, evalSigned_add, evalSigned_smul,
          mem_tightFamily_iff.1 hAFa.1, evalSigned_arcReal, hAFa.2]
        simp
      rw [evalSigned_add, evalSigned_smul, evalSigned_smul, mem_tightFamily_iff.1 hAFa.1, hx'A]
      calc t₁ * f A + t₂ * f A = (t₁ + t₂) * f A := (add_mul _ _ _).symm
        _ = f A := by rw [hsum, one_mul]
  have hSeg_ext : IsExtreme ℝ (bisubmodularPolyhedron f) (segment ℝ x x') := by
    rw [← hFace_eq, bisubmodularPolyhedron_eq_tauCeti_polyhedron]
    have hset : {z : N → ℝ | Fa ⊆ tightFamily f z} =
        {z : N → ℝ | Fa ⊆ TauCeti.activeSet negEvalSignedDual (fun A => -f A) z} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.subset_def, mem_tightFamily_iff,
        TauCeti.mem_activeSet, negEvalSignedDual_apply, neg_inj]
    rw [hset]
    exact TauCeti.isExtreme_polyhedron_inter_setOf_subset_activeSet Fa
  have hx'_ext : x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) := by
    rw [mem_extremePoints]
    refine ⟨hx'P, fun y₁ hy₁ y₂ hy₂ hx'open => ?_⟩
    have hmem_seg : x' ∈ segment ℝ x x' := right_mem_segment ℝ x x'
    have hy₁s : y₁ ∈ segment ℝ x x' := hSeg_ext.2 hy₁ hy₂ hmem_seg hx'open
    have hy₂s : y₂ ∈ segment ℝ x x' :=
      hSeg_ext.right_mem_of_mem_openSegment hy₁ hy₂ hmem_seg hx'open
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ := hy₁s
    obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ := hy₂s
    obtain ⟨u, v, hu, hv, huv, hcomb⟩ := hx'open
    have hcoord : u * b₁ + v * b₂ = 1 := by
      have hlin : (u * b₁ + v * b₂ - 1) • (c • arcReal a) = 0 := by
        funext k
        have hk := congrFun hcomb k
        simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
        have h1 : u * a₁ + v * a₂ + (u * b₁ + v * b₂) = 1 := by
          have := congrArg (u * ·) hab₁; have := congrArg (v * ·) hab₂; linarith
        calc (u * b₁ + v * b₂ - 1) * (c * arcReal a k)
            = (u * (a₁ * x k + b₁ * (x k + c * arcReal a k)) +
                v * (a₂ * x k + b₂ * (x k + c * arcReal a k)) - (x k + c * arcReal a k)) -
              (u * a₁ + v * a₂ + (u * b₁ + v * b₂) - 1) * x k := by ring
          _ = 0 := by rw [hk, h1]; ring
      rcases smul_eq_zero.1 hlin with h0 | hca0
      · linarith
      · rcases smul_eq_zero.1 hca0 with hc0 | ha0
        · linarith
        · exact absurd ha0 (arcReal_ne_zero ha_b.ne_zero)
    have hb₁_le : b₁ ≤ 1 := by linarith
    have hb₂_le : b₂ ≤ 1 := by linarith
    have hb₁_eq : b₁ = 1 := by nlinarith
    have hb₂_eq : b₂ = 1 := by nlinarith
    have ha₁_eq : a₁ = 0 := by linarith
    have ha₂_eq : a₂ = 0 := by linarith
    simp [ha₁_eq, hb₁_eq, ha₂_eq, hb₂_eq]
  have hadj : AdjacentVertices f x x' := adjacentVertices_iff_parts.2 ⟨hx, hx'_ext, hne, hSeg_ext⟩
  have hinter : tightFamily f x ∩ tightFamily f x' = Fa := by
    ext A
    constructor
    · rintro ⟨hAx, hAx'⟩
      refine ⟨hAx, ?_⟩
      have heq := mem_tightFamily_iff.1 hAx'
      rw [show x' = x + c • arcReal a from rfl, evalSigned_add, evalSigned_smul,
        mem_tightFamily_iff.1 hAx, evalSigned_arcReal] at heq
      have h0 : c * (dotInt a A.charVec : ℝ) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with hc0 | hd0
      · linarith
      · exact_mod_cast hd0
    · intro hAFa
      have hx'_mem : x' ∈ bisubmodularPolyhedron f ∩ {z | Fa ⊆ tightFamily f z} :=
        hFace_eq ▸ right_mem_segment ℝ x x'
      exact ⟨hAFa.1, hx'_mem.2 hAFa⟩
  have hnegaG' : -a ∈ (vertexSignedPoset f x').arcs := by
    rw [mem_vertexSignedPoset_iff]
    refine ⟨ha_b.neg, fun A hAx' => ?_⟩
    have hle := mem_bisubmodularPolyhedron_iff.1 hxP A
    have heq := mem_tightFamily_iff.1 hAx'
    rw [show x' = x + c • arcReal a from rfl, evalSigned_add, evalSigned_smul,
      evalSigned_arcReal] at heq
    have hpos : 0 ≤ (dotInt a A.charVec : ℝ) := by nlinarith
    have hposZ : 0 ≤ dotInt a A.charVec := by exact_mod_cast hpos
    rw [dotInt_neg_left]; omega
  have hIdeals_aug' : (augmentGraph f x' (-a) ha_b.neg).ideals = Fa := by
    ext A
    rw [augmentGraph_eq_addNegArc, BidirectedGraph.mem_ideals_iff]
    constructor
    · intro hA
      have hAx' : A ∈ tightFamily f x' := by
        rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx'P, BidirectedGraph.mem_ideals_iff]
        exact fun v hv => hA v ((BidirectedGraph.mem_addNegArc_iff ha_b.neg).2 (Or.inr hv))
      have h1 : dotInt (-a) A.charVec ≤ 0 := (mem_vertexSignedPoset_iff.1 hnegaG').2 A hAx'
      have h2 : dotInt (-(-a)) A.charVec ≤ 0 :=
        hA (-(-a)) ((BidirectedGraph.mem_addNegArc_iff ha_b.neg).2 (Or.inl rfl))
      rw [neg_neg] at h2
      rw [dotInt_neg_left] at h1
      have hdot0 : dotInt a A.charVec = 0 := by omega
      have hAx : A ∈ tightFamily f x := by
        rw [mem_tightFamily_iff]
        have heq := mem_tightFamily_iff.1 hAx'
        rw [show x' = x + c • arcReal a from rfl, evalSigned_add, evalSigned_smul,
          evalSigned_arcReal, hdot0] at heq
        simpa using heq
      exact ⟨hAx, hdot0⟩
    · rintro ⟨hAx, hdot0⟩ v hv
      rcases (BidirectedGraph.mem_addNegArc_iff ha_b.neg).1 hv with rfl | hvG'
      · rw [neg_neg, hdot0]
      · have hAx' : A ∈ tightFamily f x' := by
          have hmem : A ∈ tightFamily f x ∩ tightFamily f x' := hinter.symm ▸ ⟨hAx, hdot0⟩
          exact hmem.2
        exact (mem_vertexSignedPoset_iff.1 hvG').2 A hAx'
  have htc_eq : (augmentGraph f x a ha_b).transitiveClosure =
      (augmentGraph f x' (-a) ha_b.neg).transitiveClosure := by
    apply transitive_eq_of_ideals_eq
      (augmentGraph f x a ha_b).isTransitive_transitiveClosure
      (augmentGraph f x' (-a) ha_b.neg).isTransitive_transitiveClosure
    rw [ideals_transitiveClosure, ideals_transitiveClosure, hIdeals_aug, hIdeals_aug']
  have hG' : (vertexSignedPoset f x').IsSignedPoset := isSignedPoset_vertexSignedPoset hx'_ext
  have hnegaH' : -a ∈ (vertexHasse f x').arcs := by
    rw [vertexHasse_eq_hasseDiagram, hasseDiagram_eq_extremeRays hG',
      BidirectedGraph.mem_extremeRays_iff]
    refine ⟨hnegaG', fun hcone => ?_⟩
    obtain ⟨d, hd_nn, hd_eq⟩ := mem_arcCone_iff.1 hcone
    have hdot_neg : ∑ k : N, ((-a) k : ℝ) * y k = 0 := by
      have : ∑ k : N, ((-a) k : ℝ) * y k = -(∑ k : N, (a k : ℝ) * y k) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by simp
      rw [this, hya, neg_zero]
    have hdot_expand : ∑ v : ((vertexSignedPoset f x').eraseArc (-a)).arcFinset,
        d v * ∑ k : N, (v.1 k : ℝ) * y k = 0 := by
      rw [← hdot_neg]
      have hrew : ∑ k : N, ((-a) k : ℝ) * y k = ∑ k : N, (arcReal (-a)) k * y k :=
        Finset.sum_congr rfl fun k _ => by rw [arcReal_apply]
      rw [hrew, hd_eq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, arcReal_apply]
      calc ∑ v : ((vertexSignedPoset f x').eraseArc (-a)).arcFinset,
              d v * ∑ k : N, (v.1 k : ℝ) * y k
          = ∑ v : ((vertexSignedPoset f x').eraseArc (-a)).arcFinset,
              ∑ k : N, d v * ((v.1 k : ℝ) * y k) := by
            refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
        _ = ∑ k : N, ∑ v : ((vertexSignedPoset f x').eraseArc (-a)).arcFinset,
              d v * ((v.1 k : ℝ) * y k) := Finset.sum_comm
        _ = ∑ k : N, (∑ v : ((vertexSignedPoset f x').eraseArc (-a)).arcFinset,
              d v * (v.1 k : ℝ)) * y k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
    have hlt_all : ∀ v : ((vertexSignedPoset f x').eraseArc (-a)).arcFinset,
        ∑ k : N, (v.1 k : ℝ) * y k < 0 := by
      intro v
      have hv_mem := BidirectedGraph.mem_eraseArc_iff.1 (BidirectedGraph.mem_arcFinset_iff.1 v.2)
      have hv_tc : v.1 ∈ ((vertexSignedPoset f x).addNegArc a ha_b).transitiveClosure.arcs := by
        rw [← augmentGraph_eq_addNegArc, htc_eq, augmentGraph_eq_addNegArc]
        exact ((vertexSignedPoset f x').addNegArc (-a) ha_b.neg).subset_transitiveClosure
          ((BidirectedGraph.mem_addNegArc_iff ha_b.neg).2 (Or.inr hv_mem.1))
      have hle := hsep.1 v.1 hv_tc
      refine lt_of_le_of_ne hle fun h0 => ?_
      rcases hsep.2 v.1 hv_tc h0 with hva | hvna
      · exact BidirectedGraph.noOpposingArcs_iff.1 hG'.noOpposingArcs (-a) hnegaG'
          (by simpa [hva] using hv_mem.1)
      · exact hv_mem.2 hvna
    have hex_d : ∃ v : ((vertexSignedPoset f x').eraseArc (-a)).arcFinset, 0 < d v := by
      by_contra hall
      push Not at hall
      have h0 : arcReal (-a) = 0 := by
        rw [hd_eq]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hd0 : d v = 0 := le_antisymm (hall v) (hd_nn v)
        simp [hd0]
      exact arcReal_ne_zero ha_b.neg.ne_zero h0
    obtain ⟨v₀, hv₀⟩ := hex_d
    have hneg_sum := sum_neg_of_nonpos_of_exists_neg'
      (fun v _ => mul_nonpos_of_nonneg_of_nonpos (hd_nn v) (hlt_all v).le)
      ⟨v₀, Finset.mem_univ v₀, mul_neg_of_pos_of_neg hv₀ (hlt_all v₀)⟩
    linarith
  exact ⟨hc_pos, hx'_ext, hadj, hFace_eq, hinter, hnegaH', htc_eq⟩

/-- **Unique opposing pair in `G̃'(x, a)`**: for a vertex `x` and Hasse arc `a ∈ ℋ(x)`, the only
arcs `u` with both `u` and `-u` in `G̃'(x, a)` are `a` and `-a`. -/
theorem opposing_pair_augmentGraph_iff {f : SignedSubset N → ℝ}
    {x : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {a : N → ℤ} (ha : a ∈ (vertexHasse f x).arcs) (u : N → ℤ) :
    let ha_b : IsBidirectedBoundary a := (vertexHasse f x).valid a ha
    (u ∈ (augmentGraph f x a ha_b).transitiveClosure.arcs ∧
      -u ∈ (augmentGraph f x a ha_b).transitiveClosure.arcs) ↔
      u = a ∨ u = -a := by
  intro ha_b
  have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
  have haG : a ∈ (vertexSignedPoset f x).arcs := by
    rw [vertexHasse_eq_hasseDiagram, BidirectedGraph.mem_hasseDiagram_iff,
      (vertexSignedPoset f x).transitiveClosure_eq_self hG.isTransitive] at ha
    exact ha.1
  rw [augmentGraph_eq_addNegArc]
  constructor
  · rintro ⟨hu, hnu⟩
    obtain ⟨y, hya, hyv⟩ := exists_separating_functional_of_mem_hasseDiagram hG
      (vertexHasse_eq_hasseDiagram f x ▸ ha)
    have hsep := eq_or_neg_of_mem_tc_addNegArc_dot_zero ha_b hya hyv
    have h1 := hsep.1 u hu
    have h2 := hsep.1 (-u) hnu
    have hneg : ∑ k : N, ((-u) k : ℝ) * y k = -(∑ k : N, (u k : ℝ) * y k) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by simp
    rw [hneg] at h2
    exact hsep.2 u hu (by linarith)
  · rintro (hu | hu)
    · rw [hu]
      exact ⟨((vertexSignedPoset f x).addNegArc a ha_b).subset_transitiveClosure
          ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr haG)),
        ((vertexSignedPoset f x).addNegArc a ha_b).subset_transitiveClosure
          ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl))⟩
    · rw [hu, neg_neg]
      exact ⟨((vertexSignedPoset f x).addNegArc a ha_b).subset_transitiveClosure
          ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inl rfl)),
        ((vertexSignedPoset f x).addNegArc a ha_b).subset_transitiveClosure
          ((BidirectedGraph.mem_addNegArc_iff ha_b).2 (Or.inr haG))⟩

/-- If `x` and `x'` are distinct vertices with `a ∈ ℋ(x)` and `G̃'(x, a) = G̃'(x', -a)`, then
`x' = x + arcCapacity f x a • arcReal a`. -/
theorem adjacent_eq_add_arcCapacity {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x x' : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hx' : x' ∈ extremePoints ℝ (bisubmodularPolyhedron f)) (hne : x ≠ x')
    {a : N → ℤ} (ha : a ∈ (vertexHasse f x).arcs)
    (htc : (augmentGraph f x a ((vertexHasse f x).valid a ha)).transitiveClosure =
      (augmentGraph f x' (-a) ((vertexHasse f x).valid a ha).neg).transitiveClosure) :
    x' = x + arcCapacity f x a • arcReal a := by
  have hstep := step_along_vertexHasse hf hx ha
  set x'' : N → ℝ := x + arcCapacity f x a • arcReal a
  have hx'Fa : {A ∈ tightFamily f x | dotInt a A.charVec = 0} ⊆ tightFamily f x' := by
    intro A hAFa
    have hAid :
        A ∈ (augmentGraph f x a ((vertexHasse f x).valid a ha)).transitiveClosure.ideals := by
      rw [ideals_transitiveClosure, augmentGraph_eq_addNegArc, BidirectedGraph.mem_ideals_iff]
      intro v hv
      rcases (BidirectedGraph.mem_addNegArc_iff _).1 hv with rfl | hvG
      · rw [dotInt_neg_left, hAFa.2]; omega
      · exact (mem_vertexSignedPoset_iff.1 hvG).2 A hAFa.1
    rw [htc, ideals_transitiveClosure, augmentGraph_eq_addNegArc,
      BidirectedGraph.mem_ideals_iff] at hAid
    rw [← ideals_vertexSignedPoset_eq_tightFamily hf hx'.1, BidirectedGraph.mem_ideals_iff]
    exact fun v hv => hAid v ((BidirectedGraph.mem_addNegArc_iff _).2 (Or.inr hv))
  have hx'_seg : x' ∈ segment ℝ x x'' := hstep.2.2.2.1 ▸ ⟨hx'.1, hx'Fa⟩
  obtain ⟨t₁, t₂, ht₁, ht₂, hsum, hx'_eq⟩ := hx'_seg
  by_cases ht₁0 : t₁ = 0
  · have ht₂1 : t₂ = 1 := by linarith
    rw [← hx'_eq, ht₁0, ht₂1, zero_smul, one_smul, zero_add]
  · by_cases ht₂0 : t₂ = 0
    · have ht₁1 : t₁ = 1 := by linarith
      exact absurd (by rw [← hx'_eq, ht₁1, ht₂0, one_smul, zero_smul, add_zero]) hne
    · have hopen : x' ∈ openSegment ℝ x x'' :=
        ⟨t₁, t₂, lt_of_le_of_ne ht₁ (Ne.symm ht₁0), lt_of_le_of_ne ht₂ (Ne.symm ht₂0), hsum, hx'_eq⟩
      exact absurd (hx'.2 hx.1 hstep.2.1.1 hopen) hne

/-- **Theorem `th:adjac` (Ando–Fujishige [af4], Section 2.2)**:
Two distinct vertices `x` and `x'` of `P_*(f)` are adjacent if and only if there exist arcs
`a ∈ ℋ(x)` and `a' ∈ ℋ(x')` with `a' = -a` such that `G̃'(x, a) = G̃'(x', a')`. -/
theorem adjacentVertices_iff {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x x' : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hx' : x' ∈ extremePoints ℝ (bisubmodularPolyhedron f)) (hne : x ≠ x') :
    AdjacentVertices f x x' ↔
      ∃ (a : N → ℤ) (ha : a ∈ (vertexHasse f x).arcs) (a' : N → ℤ)
        (ha' : a' ∈ (vertexHasse f x').arcs), a' = -a ∧
        (augmentGraph f x a ((vertexHasse f x).valid a ha)).transitiveClosure =
          (augmentGraph f x' a' ((vertexHasse f x').valid a' ha')).transitiveClosure := by
  constructor
  · intro hadj
    have hSeg_ext : IsExtreme ℝ (bisubmodularPolyhedron f) (segment ℝ x x') :=
      (adjacentVertices_iff_parts.1 hadj).2.2.2
    have hG : (vertexSignedPoset f x).IsSignedPoset := isSignedPoset_vertexSignedPoset hx
    have hsub : x' - x ∈ arcCone (vertexHasse f x) := by
      rw [vertexHasse_eq_hasseDiagram, arcCone_hasseDiagram_eq hG]
      exact sub_mem_arcCone_vertexSignedPoset hf hx.1 hx'.1
    obtain ⟨d, hd_nn, hd_eq⟩ := mem_arcCone_iff.1 hsub
    have hex_a : ∃ a₀ : (vertexHasse f x).arcFinset, 0 < d a₀ := by
      by_contra hall
      push Not at hall
      have h0 : x' - x = 0 := by
        rw [hd_eq]
        refine Finset.sum_eq_zero fun v _ => ?_
        have hd0 : d v = 0 := le_antisymm (hall v) (hd_nn v)
        simp [hd0]
      exact hne (sub_eq_zero.1 h0).symm
    obtain ⟨a₀, ha₀_pos⟩ := hex_a
    have ha : a₀.1 ∈ (vertexHasse f x).arcs := BidirectedGraph.mem_arcFinset_iff.1 a₀.2
    have ha_b : IsBidirectedBoundary a₀.1 := (vertexHasse f x).valid a₀.1 ha
    let r : N → ℝ := ∑ v ∈ Finset.univ.erase a₀, d v • arcReal v.1
    have hsplit : x' - x = d a₀ • arcReal a₀.1 + r := by
      rw [hd_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    have ha_cone : d a₀ • arcReal a₀.1 ∈ arcCone (vertexSignedPoset f x) :=
      arcCone_smul_mem ha₀_pos.le (arcCone_hasseDiagram_eq hG ▸
        (vertexHasse_eq_hasseDiagram f x ▸ mem_arcCone_of_mem_arcs ha))
    have hr_cone : r ∈ arcCone (vertexSignedPoset f x) := by
      suffices ∀ S : Finset (vertexHasse f x).arcFinset,
          (∑ v ∈ S, d v • arcReal v.1) ∈ arcCone (vertexSignedPoset f x) from
        this (Finset.univ.erase a₀)
      intro S
      induction S using Finset.induction with
      | empty => simpa using zero_mem_arcCone (vertexSignedPoset f x)
      | insert b T hbT ih =>
        rw [Finset.sum_insert hbT]
        have hb_cone : arcReal b.1 ∈ arcCone (vertexSignedPoset f x) :=
          arcCone_hasseDiagram_eq hG ▸ (vertexHasse_eq_hasseDiagram f x ▸
            mem_arcCone_of_mem_arcs (BidirectedGraph.mem_arcFinset_iff.1 b.2))
        exact arcCone_add_mem (arcCone_smul_mem (hd_nn b) hb_cone) ih
    have hstep_pos : ∀ w : N → ℝ, w ∈ arcCone (vertexSignedPoset f x) →
        ∃ t > 0, ∀ s : ℝ, 0 ≤ s → s ≤ t → x + s • w ∈ bisubmodularPolyhedron f := by
      intro w hw
      have hxP := hx.1
      rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron] at hxP
      obtain ⟨t, ht0, hslack⟩ := TauCeti.exists_pos_forall_add_smul_mem_polyhedron hxP w
      refine ⟨t, ht0, fun s hs0 hst => ?_⟩
      rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron]
      refine hslack s (by rw [abs_of_nonneg hs0]; exact hst) fun A hA => ?_
      rw [TauCeti.mem_activeSet, negEvalSignedDual_apply, neg_inj] at hA
      rw [negEvalSignedDual_apply]
      have hle := mem_arcCone_iff_forall_ideals.1 hw A
        ((ideals_vertexSignedPoset_eq_tightFamily hf hx.1).symm ▸ mem_tightFamily_iff.2 hA)
      nlinarith
    obtain ⟨t₁, ht₁, hp₁⟩ := hstep_pos (d a₀ • arcReal a₀.1) ha_cone
    obtain ⟨t₂, ht₂, hp₂⟩ := hstep_pos r hr_cone
    let ε : ℝ := min (min t₁ t₂) 1
    have hε_pos : 0 < ε := lt_min (lt_min ht₁ ht₂) zero_lt_one
    have hε_t₁ : ε ≤ t₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hε_t₂ : ε ≤ t₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hε_1 : ε ≤ 1 := min_le_right _ _
    let p₁ : N → ℝ := x + ε • (d a₀ • arcReal a₀.1)
    let p₂ : N → ℝ := x + ε • r
    have hp₁P : p₁ ∈ bisubmodularPolyhedron f := hp₁ ε hε_pos.le hε_t₁
    have hp₂P : p₂ ∈ bisubmodularPolyhedron f := hp₂ ε hε_pos.le hε_t₂
    let m : N → ℝ := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
    have hm_open : m ∈ openSegment ℝ p₁ p₂ :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_seg : m ∈ segment ℝ x x' := by
      refine ⟨1 - ε / 2, ε / 2, by linarith, by linarith, by ring, ?_⟩
      funext k
      have hk := congrFun hsplit k
      simp only [m, p₁, p₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      nlinarith
    have hp₁_seg : p₁ ∈ segment ℝ x x' := hSeg_ext.2 hp₁P hp₂P hm_seg hm_open
    obtain ⟨s₁, s₂, hs₁, hs₂, hssum, hp₁_eq⟩ := hp₁_seg
    have hs₂_pos : 0 < s₂ := by
      by_contra hle0
      have hs₂0 : s₂ = 0 := le_antisymm (not_lt.1 hle0) hs₂
      have hs₁1 : s₁ = 1 := by linarith
      have hx_eq : x = p₁ := by simpa [hs₁1, hs₂0] using hp₁_eq
      have h0 : ε • (d a₀ • arcReal a₀.1) = 0 := by
        have := congrArg (· - x) hx_eq; simpa [p₁] using this.symm
      rw [smul_smul] at h0
      rcases smul_eq_zero.1 h0 with hmul | ha0
      · nlinarith
      · exact arcReal_ne_zero ha_b.ne_zero ha0
    have hx'_ray : x' = x + ((ε * d a₀) / s₂) • arcReal a₀.1 := by
      funext k
      have hk := congrFun hp₁_eq k
      simp only [p₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      have hs₁_eq : s₁ = 1 - s₂ := by linarith
      rw [hs₁_eq] at hk
      field_simp [ne_of_gt hs₂_pos]
      linarith
    have hgt := dirCapacity_isGreatest hx.1 (arcReal_ne_zero ha_b.ne_zero)
    have ht_pos : 0 < (ε * d a₀) / s₂ := div_pos (mul_pos hε_pos ha₀_pos) hs₂_pos
    have hc_eq : arcCapacity f x a₀.1 = dirCapacity f x (arcReal a₀.1) := by
      have hfun : (fun k => (a₀.1 k : ℝ)) = arcReal a₀.1 :=
        funext fun k => (arcReal_apply a₀.1 k).symm
      rw [arcCapacity_eq_dirCapacity, hfun]
    have ht_le : (ε * d a₀) / s₂ ≤ arcCapacity f x a₀.1 := by
      rw [hc_eq]; exact hgt.2 ⟨ht_pos.le, hx'_ray ▸ hx'.1⟩
    have ht_eq : (ε * d a₀) / s₂ = arcCapacity f x a₀.1 := by
      refine le_antisymm ht_le ?_
      by_contra hlt
      push Not at hlt
      set c := arcCapacity f x a₀.1
      set t := (ε * d a₀) / s₂
      have hc_pos : 0 < c := lt_trans ht_pos hlt
      have hx''P : x + c • arcReal a₀.1 ∈ bisubmodularPolyhedron f := by
        rw [hc_eq]; exact hgt.1.2
      have hopen' : x' ∈ openSegment ℝ x (x + c • arcReal a₀.1) := by
        refine ⟨1 - t / c, t / c, sub_pos.2 ((div_lt_one hc_pos).2 hlt),
          div_pos ht_pos hc_pos, sub_add_cancel 1 (t / c), ?_⟩
        funext k
        simp only [hx'_ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hc_pos]
        ring
      exact hne (hx'.2 hx.1 hx''P hopen')
    have hx'_eq : x' = x + arcCapacity f x a₀.1 • arcReal a₀.1 := ht_eq ▸ hx'_ray
    have hstep := step_along_vertexHasse hf hx ha
    refine ⟨a₀.1, ha, -a₀.1, hx'_eq ▸ hstep.2.2.2.2.2.1, rfl, ?_⟩
    simpa [hx'_eq] using hstep.2.2.2.2.2.2
  · rintro ⟨a, ha, a', ha', rfl, htc⟩
    have hx'_eq := adjacent_eq_add_arcCapacity hf hx hx' hne ha htc
    exact hx'_eq ▸ (step_along_vertexHasse hf hx ha).2.2.1

/-- **Theorem `th:adjac` (raw graph form)**: identical characterization using `vertexGraphRaw`
(whose transitive closure equals `vertexSignedPoset`). -/
theorem adjacentVertices_iff_raw {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f)
    {x x' : N → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    (hx' : x' ∈ extremePoints ℝ (bisubmodularPolyhedron f)) (hne : x ≠ x') :
    AdjacentVertices f x x' ↔
      ∃ (a : N → ℤ) (ha : a ∈ (vertexHasse f x).arcs) (a' : N → ℤ)
        (ha' : a' ∈ (vertexHasse f x').arcs), a' = -a ∧
        ((vertexGraphRaw f x).addNegArc a ((vertexHasse f x).valid a ha)).transitiveClosure =
          ((vertexGraphRaw f x').addNegArc a'
            ((vertexHasse f x').valid a' ha')).transitiveClosure := by
  have hraw_tc : ∀ (z : N → ℝ) (_hz : z ∈ bisubmodularPolyhedron f)
      (a : N → ℤ) (ha : IsBidirectedBoundary a),
      ((vertexGraphRaw f z).addNegArc a ha).transitiveClosure =
        (augmentGraph f z a ha).transitiveClosure := by
    intro z hz a ha
    rw [augmentGraph_eq_addNegArc]
    apply BidirectedGraph.ext
    refine Subset.antisymm ?_ ?_
    · refine ((vertexGraphRaw f z).addNegArc a ha).transitiveClosure_subset ?_
        ((vertexSignedPoset f z).addNegArc a ha).isTransitive_transitiveClosure
      intro v hv
      rcases (BidirectedGraph.mem_addNegArc_iff ha).1 hv with rfl | hvraw
      · exact ((vertexSignedPoset f z).addNegArc a ha).subset_transitiveClosure
          ((BidirectedGraph.mem_addNegArc_iff ha).2 (Or.inl rfl))
      · have hvG : v ∈ (vertexSignedPoset f z).arcs :=
          transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hz ▸
            (vertexGraphRaw f z).subset_transitiveClosure hvraw
        exact ((vertexSignedPoset f z).addNegArc a ha).subset_transitiveClosure
          ((BidirectedGraph.mem_addNegArc_iff ha).2 (Or.inr hvG))
    · refine ((vertexSignedPoset f z).addNegArc a ha).transitiveClosure_subset ?_
        ((vertexGraphRaw f z).addNegArc a ha).isTransitive_transitiveClosure
      intro v hv
      rcases (BidirectedGraph.mem_addNegArc_iff ha).1 hv with rfl | hvG
      · exact ((vertexGraphRaw f z).addNegArc a ha).subset_transitiveClosure
          ((BidirectedGraph.mem_addNegArc_iff ha).2 (Or.inl rfl))
      · rw [← transitiveClosure_vertexGraphRaw_eq_vertexSignedPoset hf.isBisubmodular hz] at hvG
        exact BidirectedGraph.transitiveClosure_mono
          (fun u hu => (BidirectedGraph.mem_addNegArc_iff ha).2 (Or.inr hu)) hvG
  rw [adjacentVertices_iff hf hx hx' hne]
  constructor
  · rintro ⟨a, ha, a', ha', rfl, htc⟩
    refine ⟨a, ha, -a, ha', rfl, ?_⟩
    rw [hraw_tc x hx.1 a _, hraw_tc x' hx'.1 (-a) _, htc]
  · rintro ⟨a, ha, a', ha', rfl, htc⟩
    refine ⟨a, ha, -a, ha', rfl, ?_⟩
    rw [← hraw_tc x hx.1 a _, ← hraw_tc x' hx'.1 (-a) _, htc]

end AdjacencyTheorem

end Papers.arxiv_2405_01039
