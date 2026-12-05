module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.UniformRootUI
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Giant-Restricted Out-Degree Observable and Arc-Density Bounds

This module defines the local out-degree observable `giantOutDegSpace` (counting out-neighbors of
the root whose own out-component is infinite) together with its finite-radius ball-local
approximations `giantOutDegApproxSpace k`, proving:

1. **Evaluation, monotonicity, and ball-locality**:
   `giantOutDegSpace_toRootedDigraphSpace`, `giantOutDegApproxSpace_toRootedDigraphSpace`,
   `giantOutDegApproxSpace_eq_of_ballClass_eq`, `tendsto_giantOutDegApproxSpace`, and
   `measurable_giantOutDegSpace`.
2. **Finite internal-arc sandwiches and dominated convergence**:
   `induce_maxSCCFinset_arcCount_le`, `sum_giantOutDegApprox_le_induce_add`,
   `giantOutDegApprox_sum_le_arc_add`, `outDeg_trunc_diff_tendsto`,
   `giantOutDegApprox_integral_tendsto`, `giantOutDegApprox_trunc_integral_sub_le`, and
   `giantOutDegApprox_sub_min_le`.

## Main declarations

- `Papers.«arxiv-2403.02137».giantOutDegSpace`,
  `Papers.«arxiv-2403.02137».giantOutDegApproxSpace`,
  `Papers.«arxiv-2403.02137».giantOutDegApproxSpace_eq_of_ballClass_eq`,
  `Papers.«arxiv-2403.02137».induce_maxSCCFinset_arcCount_le`,
  `Papers.«arxiv-2403.02137».giantOutDegApprox_sum_le_arc_add`,
  `Papers.«arxiv-2403.02137».giantOutDegApprox_integral_tendsto`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `thm: given degree vertices in giant` (lines 375-378, 755-784): deterministic and limit
    machinery for the exact internal arc density `|E(\mathscr{C}_{\max})| / n`.
-/

public section

namespace Papers.arxiv_2403_02137

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section GiantOutDeg

theorem sum_subset_deg_le {V : Type*} [Fintype V] (S : Finset V) (d : V → ℕ) (M : ℕ) :
    ∑ w ∈ S, (d w : ℝ) ≤ (M : ℝ) * (S.card : ℝ) +
      ∑ v : V, if (M : ℝ) < (d v : ℝ) then (d v : ℝ) else 0 := by
  have h1 : ∑ w ∈ S, (d w : ℝ) ≤
      ∑ w ∈ S, ((M : ℝ) + if (M : ℝ) < (d w : ℝ) then (d w : ℝ) else 0) :=
    Finset.sum_le_sum fun w _ ↦ by split_ifs with hlt <;> [linarith; linarith [not_lt.mp hlt]]
  have h2 : ∑ w ∈ S, (if (M : ℝ) < (d w : ℝ) then (d w : ℝ) else 0) ≤
      ∑ v : V, (if (M : ℝ) < (d v : ℝ) then (d v : ℝ) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ ↦ by split_ifs <;> positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm] at h1; linarith

private lemma pointedIso_outCompENatCard_eq' {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) :
    outCompENatCard D₁ v₁ = outCompENatCard D₂ v₂ := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have him : e '' outCompSet D₁ v₁ = outCompSet D₂ v₂ := by
    ext y; simp only [Set.mem_image, mem_outCompSet_iff]
    exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ by rwa [e.edist_root_left],
      fun hy ↦ ⟨e.symm y, by rwa [e.symm.edist_root_left], e.apply_symm_apply y⟩⟩
  rw [outCompENatCard_def, outCompENatCard_def, ← him, e.injective.encard_image]

private lemma ncard_adj_outComp_eq_of_pointedIso {V₁ V₂ : Type*} {D₁ : Digraph V₁} {v₁ : V₁}
    {D₂ : Digraph V₂} {v₂ : V₂} (h : IsPointedDigraphIso D₁ v₁ D₂ v₂) (P : ℕ∞ → Prop) :
    ({w : V₁ | D₁.Adj v₁ w ∧ P (outCompENatCard D₁ w)}).ncard =
    ({w : V₂ | D₂.Adj v₂ w ∧ P (outCompENatCard D₂ w)}).ncard := by
  obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  have him : e '' {w : V₁ | D₁.Adj v₁ w ∧ P (outCompENatCard D₁ w)} =
      {w : V₂ | D₂.Adj v₂ w ∧ P (outCompENatCard D₂ w)} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨hw, hp⟩, rfl⟩
      have hew := pointedIso_outCompENatCard_eq'
        (isPointedDigraphIso_iff.mpr ⟨⟨e.toIso, rfl⟩⟩ : IsPointedDigraphIso D₁ w D₂ (e w))
      exact ⟨by simpa [e.map_root] using e.map_adj_iff.mpr hw, hew ▸ hp⟩
    · rintro ⟨hy, hp⟩
      have hew := pointedIso_outCompENatCard_eq'
        (isPointedDigraphIso_iff.mpr ⟨⟨e.symm.toIso, rfl⟩⟩ :
          IsPointedDigraphIso D₂ y D₁ (e.symm y))
      exact ⟨e.symm y, ⟨by simpa [e.symm.map_root] using e.symm.map_adj_iff.mpr hy, hew ▸ hp⟩,
        e.apply_symm_apply y⟩
  rw [← him, Set.ncard_image_of_injective _ e.injective]

/-- Out-degree of the root restricted to neighbors with infinite out-component (`|\mathscr{C}_w^+|
= \infty`) on `RootedDigraphSpace`, giving the exact internal arc density of `\mathscr{C}_{\max}`.
-/
noncomputable def giantOutDegSpace : RootedDigraphSpace → ℕ :=
  Quotient.lift
    (fun g ↦ ({w : g.V | g.digraph.Adj g.root w ∧ outCompENatCard g.digraph w = ⊤}).ncard)
    fun _ _ h ↦ ncard_adj_outComp_eq_of_pointedIso h (· = ⊤)

/-- `k`-truncated approximation to `giantOutDegSpace`: number of out-neighbors `w` of the root
whose out-component has extended cardinality `≥ k`. -/
noncomputable def giantOutDegApproxSpace (k : ℕ) : RootedDigraphSpace → ℕ :=
  Quotient.lift
    (fun g ↦ ({w : g.V | g.digraph.Adj g.root w ∧ (k : ℕ∞) ≤ outCompENatCard g.digraph w}).ncard)
    fun _ _ h ↦ ncard_adj_outComp_eq_of_pointedIso h ((k : ℕ∞) ≤ ·)

private lemma outCompENatCard_fbReachDigraph_of_adj {V : Type*} (D : Digraph V) {u w : V}
    (hw : D.Adj u w) :
    outCompENatCard (fbReachDigraph D u)
      ⟨w, mem_fbReachSet_iff.mpr (.inr ((D.edist_le_of_adj hw).trans_lt (ENat.natCast_lt_top 1)))⟩ =
      outCompENatCard D w := by
  let w' : fbReachSet D u :=
    ⟨w, mem_fbReachSet_iff.mpr (.inr ((D.edist_le_of_adj hw).trans_lt (ENat.natCast_lt_top 1)))⟩
  have him : (Subtype.val '' outCompSet (fbReachDigraph D u) w') = outCompSet D w := by
    ext z; simp only [Set.mem_image, mem_outCompSet_iff_reflTransGen, Subtype.exists,
      exists_and_right, exists_eq_right]
    refine ⟨fun ⟨hz_mem, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hlift : ∀ z' : fbReachSet D u,
          Relation.ReflTransGen (fbReachDigraph D u).Adj w' z' →
          Relation.ReflTransGen D.Adj w z'.1 := by
        intro z' h
        induction h with
        | refl => exact .refl
        | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)
      exact hlift ⟨z, hz_mem⟩ hz
    · obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hz
      have hsupp : ∀ y ∈ p.vertices, y ∈ fbReachSet D u := fun y hy ↦
        mem_fbReachSet_iff.mpr (.inr (Digraph.edist_ne_top_iff_reflTransGen.mpr
          (.head hw (arrowWalk_mem_vertices_reflTransGen p hy).1) |>.lt_top))
      exact ⟨hsupp z (end_mem_arrowWalk_vertices p),
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨liftArrowWalkInduce p hsupp⟩⟩
  rw [outCompENatCard_def, outCompENatCard_def, ← him, Subtype.val_injective.encard_image]

private lemma giantOutDeg_toRootedDigraphSpace_aux {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) (P : ℕ∞ → Prop) :
    Quotient.lift
      (fun g ↦ ({w : g.V | g.digraph.Adj g.root w ∧ P (outCompENatCard g.digraph w)}).ncard)
      (fun _ _ h ↦ ncard_adj_outComp_eq_of_pointedIso h P) (toRootedDigraphSpace D v hfin) =
      ({w : V | D.Adj v w ∧ P (outCompENatCard D w)}).ncard := by
  refine (quotientLift_toRootedDigraphSpace
    (fun g : RootedCountableDigraph ↦
      ({w : g.V | g.digraph.Adj g.root w ∧ P (outCompENatCard g.digraph w)}).ncard)
    (fun _ _ h ↦ ncard_adj_outComp_eq_of_pointedIso h P) D v hfin).trans ?_
  rw [ncard_adj_outComp_eq_of_pointedIso (iso_toRootedCountableDigraph (fbReachDigraph D v)
    (fbReachRoot D v) hfin.fbReach (isFBConnected_fbReachDigraph D v)).symm P]
  have him : (Subtype.val '' {w : fbReachSet D v |
      (fbReachDigraph D v).Adj (fbReachRoot D v) w ∧ P (outCompENatCard (fbReachDigraph D v) w)}) =
      {w : V | D.Adj v w ∧ P (outCompENatCard D w)} := by
    ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, Digraph.induce_adj, fbReachRoot_coe,
      Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨_, hadj, hp⟩ ↦ ⟨hadj, by rwa [outCompENatCard_fbReachDigraph_of_adj D hadj] at hp⟩,
      fun ⟨hadj, hp⟩ ↦ ⟨mem_fbReachSet_iff.mpr (.inr ((D.edist_le_of_adj hadj).trans_lt
        (ENat.natCast_lt_top 1))), hadj, by rwa [outCompENatCard_fbReachDigraph_of_adj D hadj]⟩⟩
  rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]

@[simp] theorem giantOutDegSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) :
    giantOutDegSpace (toRootedDigraphSpace D v hfin) =
      ({w : V | D.Adj v w ∧ outCompENatCard D w = ⊤}).ncard :=
  giantOutDeg_toRootedDigraphSpace_aux D v hfin (· = ⊤)

@[simp] theorem giantOutDegApproxSpace_toRootedDigraphSpace {V : Type*} (D : Digraph V) (v : V)
    (hfin : IsBallFinite D v) (k : ℕ) :
    giantOutDegApproxSpace k (toRootedDigraphSpace D v hfin) =
      ({w : V | D.Adj v w ∧ (k : ℕ∞) ≤ outCompENatCard D w}).ncard :=
  giantOutDeg_toRootedDigraphSpace_aux D v hfin ((k : ℕ∞) ≤ ·)

theorem giantOutDegSpace_le_giantOutDegApproxSpace (k : ℕ) (x : RootedDigraphSpace) :
    giantOutDegSpace x ≤ giantOutDegApproxSpace k x := by
  obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  rw [giantOutDegSpace_toRootedDigraphSpace, giantOutDegApproxSpace_toRootedDigraphSpace]
  exact Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2 ▸ le_top⟩)
    ((g.root_ballFinite.finite 2).subset fun _ h ↦ outNeighborSet_subset_fbBallSet_two _ _ h.1)

theorem antitone_giantOutDegApproxSpace (x : RootedDigraphSpace) :
    Antitone (fun k ↦ giantOutDegApproxSpace k x) := fun _ _ hjk ↦ by
  obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  simp only [giantOutDegApproxSpace_toRootedDigraphSpace]
  exact Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, (Nat.cast_le.mpr hjk).trans h.2⟩)
    ((g.root_ballFinite.finite 2).subset fun _ h ↦ outNeighborSet_subset_fbBallSet_two _ _ h.1)

theorem giantOutDegApproxSpace_le_outDegreeSpace (k : ℕ) (x : RootedDigraphSpace) :
    giantOutDegApproxSpace k x ≤ outDegreeSpace x := by
  obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  rw [giantOutDegApproxSpace_toRootedDigraphSpace, outDegreeSpace_toRootedDigraphSpace]
  exact Set.ncard_le_ncard (fun _ h ↦ h.1)
    ((g.root_ballFinite.finite 2).subset (outNeighborSet_subset_fbBallSet_two _ _))

theorem giantOutDegApproxSpace_finToRootedDigraphSpace {V : Type*} [Fintype V]
    (D : Digraph V) (u : V) (k : ℕ) :
    giantOutDegApproxSpace k (finToRootedDigraphSpace D u) = by
      classical exact #{w : V | D.Adj u w ∧ k ≤ outCompCard D w} := by
  classical
  rw [finToRootedDigraphSpace_def, giantOutDegApproxSpace_toRootedDigraphSpace,
    ← Set.ncard_coe_finset]
  congr 1; ext w; simp [← natCast_outCompCard_eq_outCompENatCard]

private lemma outBallSet_fbBallDigraph_adj_encard_eq {V : Type*} {D : Digraph V} {v w : V}
    (hw : D.Adj v w) (k : ℕ) :
    (outBallSet (fbBallDigraph D v (k + 2))
      ⟨w, fbBallSet_mono D v (by omega) (outNeighborSet_subset_fbBallSet_two D v hw)⟩ k).encard =
      (outBallSet D w k).encard := by
  let w' : fbBallSet D v (k + 2) :=
    ⟨w, fbBallSet_mono D v (by omega) (outNeighborSet_subset_fbBallSet_two D v hw)⟩
  have him : (Subtype.val '' outBallSet (fbBallDigraph D v (k + 2)) w' k) = outBallSet D w k := by
    ext z; simp only [Set.mem_image, mem_outBallSet_iff, Subtype.exists, exists_and_right,
      exists_eq_right]
    refine ⟨fun ⟨hmem, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
    · have hhom : D.edist w z ≤ (fbBallDigraph D v (k + 2)).edist w' ⟨z, hmem⟩ := by
        simpa using Digraph.Hom.edist_le
          ({ toFun := Subtype.val, map_rel' := fun h ↦ Digraph.induce_adj.mp h } :
            (fbBallDigraph D v (k + 2)).Hom D) w' ⟨z, hmem⟩
      exact hhom.trans_lt hz
    · obtain ⟨p, hp⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top hz.ne_top
      have hp_lt : p.length < k := Nat.cast_lt.mp (hp.symm ▸ hz)
      have hsupp : ∀ y ∈ p.vertices, y ∈ fbBallSet D v (k + 2) := fun y hy ↦ by
        rw [mem_fbBallSet_iff]; refine min_lt_of_right_lt ?_
        have htri := (D.edist_triangle v w y).trans
          (add_le_add (D.edist_le_of_adj hw) (arrowWalk_edist_start_le_length p hy))
        rw [← Nat.cast_one, ← Nat.cast_add] at htri
        exact htri.trans_lt (Nat.cast_lt.mpr (by omega))
      have hle := (fbBallDigraph D v (k + 2)).edist_le_length (liftArrowWalkInduce p hsupp)
      rw [length_liftArrowWalkInduce, hp] at hle
      exact ⟨hsupp z (end_mem_arrowWalk_vertices p), hle.trans_lt hz⟩
  rw [← him, Subtype.val_injective.encard_image]

private lemma ncard_adj_outComp_eq_fbBall {V : Type*} {D : Digraph V} {v : V} (k : ℕ) :
    ({w : V | D.Adj v w ∧ (k : ℕ∞) ≤ outCompENatCard D w}).ncard =
      ({w' : fbBallSet D v (k + 2) |
        (fbBallDigraph D v (k + 2)).Adj (fbBallRoot D v (by omega)) w' ∧
        (k : ℕ∞) ≤ (outBallSet (fbBallDigraph D v (k + 2)) w' k).encard}).ncard := by
  have him : (Subtype.val '' {w' : fbBallSet D v (k + 2) |
      (fbBallDigraph D v (k + 2)).Adj (fbBallRoot D v (by omega)) w' ∧
      (k : ℕ∞) ≤ (outBallSet (fbBallDigraph D v (k + 2)) w' k).encard}) =
      {w : V | D.Adj v w ∧ (k : ℕ∞) ≤ outCompENatCard D w} := by
    ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, Digraph.induce_adj, fbBallRoot_coe,
      Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨_, hadj, hle⟩ ↦ ⟨hadj, by
        rwa [outBallSet_fbBallDigraph_adj_encard_eq hadj k,
          ← outCompENatCard_ge_iff_outBallSet_encard_ge] at hle⟩,
      fun ⟨hadj, hle⟩ ↦ ⟨fbBallSet_mono _ _ (by omega)
        (outNeighborSet_subset_fbBallSet_two _ _ hadj), hadj, by
        rwa [outBallSet_fbBallDigraph_adj_encard_eq hadj k,
          ← outCompENatCard_ge_iff_outBallSet_encard_ge]⟩⟩
  rw [← him, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem giantOutDegApproxSpace_eq_of_ballClass_eq (k : ℕ) {x y : RootedDigraphSpace}
    (h : ballClass (k + 2) (by omega) x = ballClass (k + 2) (by omega) y) :
    giantOutDegApproxSpace k x = giantOutDegApproxSpace k y := by
  obtain ⟨g₁, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨g₂, rfl⟩ := exists_toRootedDigraphSpace y
  rw [ballClass_eq_iff_fbBall_iso] at h; obtain ⟨e⟩ := isPointedDigraphIso_iff.mp h
  rw [giantOutDegApproxSpace_toRootedDigraphSpace, giantOutDegApproxSpace_toRootedDigraphSpace,
    ncard_adj_outComp_eq_fbBall k, ncard_adj_outComp_eq_fbBall k]
  let B₁ := fbBallDigraph g₁.digraph g₁.root (k + 2)
  let B₂ := fbBallDigraph g₂.digraph g₂.root (k + 2)
  have he_out : ∀ w', (outBallSet B₂ (e w') k).encard = (outBallSet B₁ w' k).encard := fun w' ↦ by
    have him_out : e '' outBallSet B₁ w' k = outBallSet B₂ (e w') k := by
      ext z; simp only [Set.mem_image, mem_outBallSet_iff]
      exact ⟨fun ⟨a, ha, hz⟩ ↦ hz ▸ by rwa [e.edist_eq],
        fun hz ↦ ⟨e.symm z, by rwa [← e.edist_eq, e.apply_symm_apply], e.apply_symm_apply z⟩⟩
    rw [← him_out, e.injective.encard_image]
  have him : (e '' {w' | B₁.Adj (fbBallRoot g₁.digraph g₁.root (by omega)) w' ∧
        (k : ℕ∞) ≤ (outBallSet B₁ w' k).encard}) =
      {w' | B₂.Adj (fbBallRoot g₂.digraph g₂.root (by omega)) w' ∧
        (k : ℕ∞) ≤ (outBallSet B₂ w' k).encard} := by
    ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]; dsimp only [B₁, B₂] at *
    refine ⟨fun ⟨w', ⟨hadj, hle⟩, hy⟩ ↦ hy ▸
        ⟨by simpa [e.map_root] using e.map_adj_iff.mpr hadj, (he_out w').symm ▸ hle⟩,
      fun ⟨hadj, hle⟩ ↦ ⟨e.symm y,
        ⟨by simpa [e.symm.map_root] using e.symm.map_adj_iff.mpr hadj,
          by simpa [← he_out (e.symm y), e.apply_symm_apply] using hle⟩,
        e.apply_symm_apply y⟩⟩
  rw [← him, Set.ncard_image_of_injective _ e.injective]

theorem tendsto_giantOutDegApproxSpace (x : RootedDigraphSpace) :
    Tendsto (fun k : ℕ ↦ (giantOutDegApproxSpace k x : ℝ)) atTop (𝓝 (giantOutDegSpace x : ℝ)) := by
  obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  classical
  have hfin : (g.digraph.outNeighborSet g.root).Finite :=
    (g.root_ballFinite.finite 2).subset (outNeighborSet_subset_fbBallSet_two _ _)
  let Ffin := hfin.toFinset.filter fun w ↦ outCompENatCard g.digraph w ≠ ⊤
  refine tendsto_atTop_of_eventually_const
    (i₀ := (Ffin.sup fun w ↦ (outCompENatCard g.digraph w).toNat) + 1) fun k hk ↦ ?_
  rw [giantOutDegApproxSpace_toRootedDigraphSpace, giantOutDegSpace_toRootedDigraphSpace]
  congr 2; ext w; simp only [Set.mem_ofPred_eq, and_congr_right_iff]; intro hw
  by_cases htop : outCompENatCard g.digraph w = ⊤
  · simp [htop]
  · have hmem : w ∈ Ffin := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hw, htop⟩
    have hle_sup := Finset.le_sup (f := fun w ↦ (outCompENatCard g.digraph w).toNat) hmem
    have hlt : outCompENatCard g.digraph w < (k : ℕ∞) := by
      rw [← ENat.natCast_toNat htop, Nat.cast_lt]; omega
    simp [htop, not_le.mpr hlt]

theorem measurable_giantOutDegSpace :
    Measurable (fun x : RootedDigraphSpace ↦ (giantOutDegSpace x : ℝ)) :=
  measurable_of_tendsto_metrizable (f := fun k x ↦ (giantOutDegApproxSpace k x : ℝ))
    (fun k ↦ (continuous_natSpace_of_ballClass (r := k + 2) (by omega) _ fun _ _ hxy ↦
      giantOutDegApproxSpace_eq_of_ballClass_eq k hxy).measurable)
    (tendsto_pi_nhds.mpr tendsto_giantOutDegApproxSpace)

private lemma arcCount_induce_eq_card {V : Type*} (D : Digraph V) (S : Finset V) :
    (D.induce (S : Set V)).arcCount =
      by classical exact #((S ×ˢ S).filter fun p ↦ D.Adj p.1 p.2) := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1))
    (fun p hp ↦ by simpa [Digraph.induce_adj] using (Finset.mem_filter.mp hp).2)
    (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
    (fun ⟨u, w⟩ hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hadj⟩
      rcases Finset.mem_product.mp hp_prod with ⟨hu, hw⟩
      exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), by simpa [Digraph.induce_adj] using hadj, rfl⟩)

private lemma sum_giantOutDegApprox_eq_card {V : Type*} [Fintype V] (D : Digraph V)
    (S : Finset V) (k : ℕ) :
    ∑ u ∈ S, giantOutDegApproxSpace k (finToRootedDigraphSpace D u) = by
      classical exact #((S ×ˢ Finset.univ).filter fun p ↦ D.Adj p.1 p.2 ∧ k ≤ outCompCard D p.2)
    := by
  classical simp_rw [giantOutDegApproxSpace_finToRootedDigraphSpace, Finset.card_filter,
    Finset.sum_product]

theorem induce_maxSCCFinset_arcCount_le {V : Type*} [Fintype V] (D : Digraph V) {k : ℕ}
    (hk : k ≤ maxSCCSize D) :
    (D.induce (maxSCCFinset D : Set V)).arcCount ≤
      ∑ u ∈ maxSCCFinset D, giantOutDegApproxSpace k (finToRootedDigraphSpace D u) := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [Digraph.arcCount_eq_card_filter, Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)]
    simp
  · rw [arcCount_induce_eq_card, sum_giantOutDegApprox_eq_card]
    refine Finset.card_le_card fun ⟨u, w⟩ hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    exact ⟨hp.1.1, hp.2, (subset_largeInOut_of_isMaxSCCFinset (isMaxSCCFinset_maxSCCFinset D)
      hk hp.1.2).2⟩

theorem sum_giantOutDegApprox_le_induce_add {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {k : ℕ} (hk : k ≤ maxSCCSize D) :
    ∑ u ∈ maxSCCFinset D, giantOutDegApproxSpace k (finToRootedDigraphSpace D u) ≤
      (D.induce (maxSCCFinset D : Set V)).arcCount +
        ∑ w ∈ (Finset.univ.filter fun w : V ↦ k ≤ inCompCard D w ∧ k ≤ outCompCard D w) \
          maxSCCFinset D, D.inDegree w := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Finset.eq_empty_of_isEmpty (maxSCCFinset D)]
  · let Z : Finset V := Finset.univ.filter fun w : V ↦ k ≤ inCompCard D w ∧ k ≤ outCompCard D w
    let S : Finset V := maxSCCFinset D
    have hSmax := @isMaxSCCFinset_maxSCCFinset V _ hNE D
    have hsub : ((S ×ˢ Finset.univ).filter fun p ↦ D.Adj p.1 p.2 ∧ k ≤ outCompCard D p.2) ⊆
        ((S ×ˢ S).filter fun p ↦ D.Adj p.1 p.2) ∪
          ((S ×ˢ (Z \ S)).filter fun p ↦ D.Adj p.1 p.2) := by
      rintro ⟨u, w⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_sdiff] at hp ⊢
      by_cases hwS : w ∈ S
      · exact .inl ⟨⟨hp.1, hwS⟩, hp.2.1⟩
      · refine .inr ⟨⟨hp.1, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (subset_largeInOut_of_isMaxSCCFinset hSmax hk hp.1).1.trans ?_, hp.2.2⟩, hwS⟩⟩, hp.2.1⟩
        rw [inCompCard_def, inCompCard_def]
        exact Set.ncard_le_ncard (fun z hz ↦ by
          rw [mem_inCompSet_iff] at hz ⊢
          exact lt_of_le_of_lt (D.edist_triangle z u w) (WithTop.add_lt_top.mpr
            ⟨hz, (D.edist_le_of_adj hp.2.1).trans_lt (ENat.natCast_lt_top 1)⟩)) (Set.toFinite _)
    have hrest : #((S ×ˢ (Z \ S)).filter fun p ↦ D.Adj p.1 p.2) ≤ ∑ w ∈ Z \ S, D.inDegree w := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [← Finset.card_filter, Digraph.inDegree_eq_card_filter]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
    rw [sum_giantOutDegApprox_eq_card, arcCount_induce_eq_card]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (add_le_add le_rfl hrest))

private lemma sub_min_mono_real {a b M : ℕ} (hab : a ≤ b) :
    (a : ℝ) - ((min a M : ℕ) : ℝ) ≤ (b : ℝ) - ((min b M : ℕ) : ℝ) := by
  have h1 : ((a - min a M : ℕ) : ℝ) ≤ ((b - min b M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  rwa [Nat.cast_sub (min_le_left _ _), Nat.cast_sub (min_le_left _ _)] at h1

theorem outDeg_trunc_diff_tendsto (μ : Measure RootedDigraphSpace)
    (hIntOut : Integrable (fun x ↦ (outDegreeSpace x : ℝ)) μ) :
    Tendsto (fun M : ℕ ↦
      ∫ x, ((outDegreeSpace x : ℝ) - ((min (outDegreeSpace x) M : ℕ) : ℝ)) ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence
    (F := fun M x ↦ (outDegreeSpace x : ℝ) - ((min (outDegreeSpace x) M : ℕ) : ℝ))
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ (outDegreeSpace x : ℝ))
    (fun M ↦ (measurable_outDegreeSpace.sub (continuous_natSpace_of_ballClass (r := 2) (by omega)
      (fun x ↦ min (outDegreeSpace x) M) fun _ _ h ↦ by
        simp [outDegreeSpace_eq_of_ballClass_eq le_rfl h]).measurable).aestronglyMeasurable)
    hIntOut
    (fun M ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left _ _)))]
      linarith [show (0 : ℝ) ≤ ((min (outDegreeSpace x) M : ℕ) : ℝ) from Nat.cast_nonneg _])
    (Eventually.of_forall fun x ↦ tendsto_atTop_of_eventually_const (i₀ := outDegreeSpace x)
      fun M hM ↦ by simp [Nat.min_eq_left hM])

theorem giantOutDegApprox_integral_tendsto (μ : Measure RootedDigraphSpace)
    (hIntOut : Integrable (fun x ↦ (outDegreeSpace x : ℝ)) μ) :
    Tendsto (fun k : ℕ ↦ ∫ x in infInOutSet, (giantOutDegApproxSpace k x : ℝ) ∂μ)
      atTop (𝓝 (∫ x in infInOutSet, (giantOutDegSpace x : ℝ) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ (outDegreeSpace x : ℝ))
    (fun k ↦ (continuous_natSpace_of_ballClass (r := k + 2) (by omega)
      (giantOutDegApproxSpace k) fun _ _ h ↦
        giantOutDegApproxSpace_eq_of_ballClass_eq k h).measurable.aestronglyMeasurable.restrict)
    hIntOut.integrableOn
    (fun k ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast giantOutDegApproxSpace_le_outDegreeSpace k x)
    (Eventually.of_forall tendsto_giantOutDegApproxSpace)

theorem giantOutDegApprox_trunc_integral_sub_le (μ : Measure RootedDigraphSpace)
    [IsFiniteMeasure μ] (hIntOut : Integrable (fun x ↦ (outDegreeSpace x : ℝ)) μ) (k M : ℕ) :
    |∫ x in infInOutSet, ((min (giantOutDegApproxSpace k x) M : ℕ) : ℝ) ∂μ -
      ∫ x in infInOutSet, (giantOutDegApproxSpace k x : ℝ) ∂μ| ≤
      ∫ x, ((outDegreeSpace x : ℝ) - ((min (outDegreeSpace x) M : ℕ) : ℝ)) ∂μ := by
  have hInt_k : Integrable (fun x ↦ (giantOutDegApproxSpace k x : ℝ)) (μ.restrict infInOutSet) :=
    hIntOut.integrableOn.mono' ((continuous_natSpace_of_ballClass (r := k + 2) (by omega) _
      fun _ _ h ↦ giantOutDegApproxSpace_eq_of_ballClass_eq k
        h).measurable.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast giantOutDegApproxSpace_le_outDegreeSpace k x)
  have hInt_kM : Integrable (fun x ↦ ((min (giantOutDegApproxSpace k x) M : ℕ) : ℝ))
      (μ.restrict infInOutSet) :=
    integrable_min_natSpace (by omega) _ (giantOutDegApproxSpace k)
      (fun _ _ h ↦ giantOutDegApproxSpace_eq_of_ballClass_eq k h) M
  have hInt_outM := integrable_min_natSpace (by omega) μ outDegreeSpace
    (fun _ _ h ↦ outDegreeSpace_eq_of_ballClass_eq le_rfl h) M
  rw [abs_sub_comm, ← integral_sub hInt_k hInt_kM, abs_of_nonneg
    (integral_nonneg fun x ↦ sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left _ _)))]
  exact (integral_mono (hInt_k.sub hInt_kM) (hIntOut.sub hInt_outM).integrableOn fun x ↦
    sub_min_mono_real (giantOutDegApproxSpace_le_outDegreeSpace k x)).trans
    (setIntegral_le_integral (hIntOut.sub hInt_outM)
      (Eventually.of_forall fun x ↦ sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left _ _))))

theorem giantOutDegApprox_sub_min_le {n : ℕ} (D : Digraph (Fin n)) (k M : ℕ) :
    0 ≤ (n : ℝ)⁻¹ * ∑ u ∈ maxSCCFinset D,
        (giantOutDegApproxSpace k (finToRootedDigraphSpace D u) : ℝ) -
      (n : ℝ)⁻¹ * ∑ u ∈ maxSCCFinset D,
        ((min (giantOutDegApproxSpace k (finToRootedDigraphSpace D u)) M : ℕ) : ℝ) ∧
    (n : ℝ)⁻¹ * ∑ u ∈ maxSCCFinset D,
        (giantOutDegApproxSpace k (finToRootedDigraphSpace D u) : ℝ) -
      (n : ℝ)⁻¹ * ∑ u ∈ maxSCCFinset D,
        ((min (giantOutDegApproxSpace k (finToRootedDigraphSpace D u)) M : ℕ) : ℝ) ≤
      (n : ℝ)⁻¹ * ∑ u : Fin n,
        if (M : ℝ) < (D.outDegree u : ℝ) then (D.outDegree u : ℝ) else 0 := by
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun u _ ↦ sub_nonneg.mpr (Nat.cast_le.mpr (min_le_left _ _))),
    mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))⟩
  calc ∑ u ∈ maxSCCFinset D, ((giantOutDegApproxSpace k (finToRootedDigraphSpace D u) : ℝ) -
          ((min (giantOutDegApproxSpace k (finToRootedDigraphSpace D u)) M : ℕ) : ℝ))
      ≤ ∑ u ∈ maxSCCFinset D, ((D.outDegree u : ℝ) - ((min (D.outDegree u) M : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun u _ ↦ sub_min_mono_real (by
          simpa [outDegreeSpace_finToRootedDigraphSpace] using
            giantOutDegApproxSpace_le_outDegreeSpace k (finToRootedDigraphSpace D u))
    _ ≤ ∑ u ∈ maxSCCFinset D,
          if (M : ℝ) < (D.outDegree u : ℝ) then (D.outDegree u : ℝ) else 0 :=
        Finset.sum_le_sum fun u _ ↦ by
          split_ifs with hlt
          · linarith [show (0 : ℝ) ≤ ((min (D.outDegree u) M : ℕ) : ℝ) from Nat.cast_nonneg _]
          · push Not at hlt; simp [Nat.min_eq_left (by exact_mod_cast hlt : D.outDegree u ≤ M)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
        split_ifs <;> positivity

theorem giantOutDegApprox_sum_le_arc_add {n : ℕ} (D : Digraph (Fin n)) {k : ℕ}
    (hk : k ≤ maxSCCSize D) (M : ℕ) :
    (n : ℝ)⁻¹ * ∑ u ∈ maxSCCFinset D,
        (giantOutDegApproxSpace k (finToRootedDigraphSpace D u) : ℝ) ≤
      ((D.induce (maxSCCFinset D : Set (Fin n))).arcCount : ℝ) / (n : ℝ) +
      (M : ℝ) * ((largeInOutCount D k : ℝ) / (n : ℝ) - (maxSCCSize D : ℝ) / (n : ℝ)) +
      (n : ℝ)⁻¹ * ∑ w : Fin n,
        if (M : ℝ) < (D.inDegree w : ℝ) then (D.inDegree w : ℝ) else 0 := by
  classical
  let Z := Finset.univ.filter fun w : Fin n ↦ k ≤ inCompCard D w ∧ k ≤ outCompCard D w
  have hS_sub : maxSCCFinset D ⊆ Z := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · intro v; exact Fin.elim0 v
    · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      intro v hv; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      exact subset_largeInOut_of_isMaxSCCFinset (isMaxSCCFinset_maxSCCFinset D) hk hv
  have hZ_card : (Z.card : ℝ) = (largeInOutCount D k : ℝ) := by
    rw [largeInOutCount_eq_sum_ite, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
  have hZ_diff : ((Z \ maxSCCFinset D).card : ℝ) =
      (largeInOutCount D k : ℝ) - (maxSCCSize D : ℝ) := by
    rw [Finset.card_sdiff_of_subset hS_sub, Nat.cast_sub (Finset.card_le_card hS_sub),
      card_maxSCCFinset, hZ_card]
  have hin_le := (sum_subset_deg_le (Z \ maxSCCFinset D) D.inDegree M).trans_eq (by rw [hZ_diff])
  have hnat_r : ∑ u ∈ maxSCCFinset D,
      (giantOutDegApproxSpace k (finToRootedDigraphSpace D u) : ℝ) ≤
      ((D.induce (maxSCCFinset D : Set (Fin n))).arcCount : ℝ) +
        ∑ w ∈ Z \ maxSCCFinset D, (D.inDegree w : ℝ) := by
    exact_mod_cast sum_giantOutDegApprox_le_induce_add D hk
  have hmul := mul_le_mul_of_nonneg_left (hnat_r.trans (add_le_add le_rfl hin_le))
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  simp only [div_eq_inv_mul] at hmul ⊢; exact hmul.trans_eq (by ring)

end GiantOutDeg

end Papers.arxiv_2403_02137
