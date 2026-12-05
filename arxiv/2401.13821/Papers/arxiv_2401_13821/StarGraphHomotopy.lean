module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Wawrykow, "Homology generators and
   relations for the ordered configuration space of a star graph", arXiv:2401.13821,
   https://arxiv.org/abs/2401.13821, DOI: https://doi.org/10.1090/btran/241. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13821.StarGraphRetractMap

import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Strong Deformation Homotopy `F_n(Γ_k) ≃ |K_n(Γ_k)|` and Topological Corollaries

This module builds the explicit $S_n$-equivariant strong deformation homotopy
`starConfigDeformHomotopy` from `id` to `starConfigEmbed k n ∘ starConfigRetract k n` fixing
`Set.range (starConfigEmbed k n)` pointwise, yielding the homotopy equivalence
`starConfigHomotopyEquiv : F_n(Γ_k) ≃ₕ |K_n(Γ_k)|` and its main topological consequences:

1. **Path-connectedness**: `starConfig_pathConnectedSpace` for `k ≥ 3` and all `n : ℕ`.
2. **Vanishing of higher homology**: `starConfig_singularHomology_isZero_of_two_le` for all
   `k, n : ℕ` and `i ≥ 2`.
3. **Ghrist's fundamental group and first homology**:
   for `k ≥ 3` and all `n : ℕ`, `π₁(F_n(Γ_k), x) ≃* FreeGroup (Fin (starConfigBettiOne k n))`,
   `H₁(F_n(Γ_k); ℤ) ≃ₗ[ℤ] (Fin (starConfigBettiOne k n) → ℤ)`, and
   `Module.finrank ℤ H₁(F_n(Γ_k); ℤ) = starConfigBettiOne k n`.

## Main declarations

- `StarGraphConfig.starConfigDeformHomotopy`, `StarGraphConfig.starConfigDeformHomotopy_embed`,
  `StarGraphConfig.starConfigDeformHomotopy_smul`, `StarGraphConfig.starConfigHomotopyEquiv`:
  $S_n$-equivariant strong deformation retraction and homotopy equivalence
  $F_n(\Gamma_k) \simeq_h |K_n(\Gamma_k)|$.
- `StarGraphConfig.starConfig_pathConnectedSpace`: path-connectedness of $F_n(\Gamma_k)$ for
  $k \ge 3$.
- `StarGraphConfig.starConfig_singularHomology_isZero_of_two_le`: vanishing of
  $H_i(F_n(\Gamma_k); R)$ for $i \ge 2$.
- `StarGraphConfig.starConfig_fundamentalGroup_mulEquiv_freeGroup`,
  `StarGraphConfig.starConfig_singularHomologyOne_linearEquiv`,
  `StarGraphConfig.starConfig_finrank_singularHomologyOne`: Ghrist's free fundamental group
  and integral first homology calculation for $F_n(\Gamma_k)$.

## Source correspondence

References are to `RepStabStarGraphspostsubmissionfixes.tex`:

- `\label{cube complex for configuration space}`:
  `StarGraphConfig.starConfigDeformHomotopy`, `StarGraphConfig.starConfigDeformHomotopy_embed`,
  `StarGraphConfig.starConfigDeformHomotopy_smul`, `StarGraphConfig.starConfigHomotopyEquiv`
- `\label{only homology in degree 0,1}`:
  `StarGraphConfig.starConfig_singularHomology_isZero_of_two_le`
- `\label{pi1 of conf}`: `StarGraphConfig.starConfig_fundamentalGroup_mulEquiv_freeGroup`,
  `StarGraphConfig.starConfig_singularHomologyOne_linearEquiv`,
  `StarGraphConfig.starConfig_finrank_singularHomologyOne`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13821

open AbstractSimplicialComplex CategoryTheory Limits Set Topology
open PaperLib.Topology
open scoped ContinuousMap unitInterval

namespace StarGraphConfig

/-! ### 1. Strong deformation homotopy `H : I × F_n(Γ_k) → F_n(Γ_k)` -/

section DeformationHomotopy

/-- Helper: strict radial order on `configVertex x` matches `idxOf` order. -/
private lemma idxOf_lt_of_starRadius_lt {k n : ℕ}
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)} {p q : Fin n} {j : Fin k}
    (hp : p ∈ (configVertex x).rays j) (hq : q ∈ (configVertex x).rays j)
    (hlt : starRadius (x p) < starRadius (x q)) :
    ((configVertex x).rays j).idxOf p < ((configVertex x).rays j).idxOf q := by
  by_contra hge; push Not at hge
  have hpw := pairwise_lt_configRayList x j
  rw [← configVertex_rays] at hpw
  have hi1 := List.idxOf_lt_length_of_mem hp
  have hi2 := List.idxOf_lt_length_of_mem hq
  rcases lt_or_eq_of_le hge with hgt | heq
  · have hlt' := List.pairwise_iff_getElem.mp hpw _ _ hi2 hi1 hgt
    rw [List.getElem_idxOf hi2, List.getElem_idxOf hi1] at hlt'; linarith
  · have hpq : p = q := by
      have h1 : ((configVertex x).rays j)[((configVertex x).rays j).idxOf p]'hi1 = p :=
        List.getElem_idxOf hi1
      have h2 : ((configVertex x).rays j)[((configVertex x).rays j).idxOf q]'hi2 = q :=
        List.getElem_idxOf hi2
      rw [← h1, ← h2]
      exact congrArg (fun i : ℕ ↦ ((configVertex x).rays j)[i]?.getD p) heq.symm |> fun h ↦ by
        simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using h
    subst hpq; exact lt_irrefl _ hlt

/-- Target configuration `ι(r(x))` preserves the exact ray membership and strict radial ordering
of `x` (and center occupancy). -/
private lemma retract_embed_same_ray_order {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    (∀ p : Fin n, x p = starCenter k ↔
      starConfigEmbed k n (starConfigRetract k n x) p = starCenter k) ∧
    (∀ (p : Fin n) (j : Fin k), 0 < (x p).1 (some j) ↔
      0 < (starConfigEmbed k n (starConfigRetract k n x) p).1 (some j)) ∧
    (∀ (p q : Fin n) (j : Fin k), 0 < (x p).1 (some j) → 0 < (x q).1 (some j) →
      starRadius (x p) < starRadius (x q) →
      starRadius (starConfigEmbed k n (starConfigRetract k n x) p) <
        starRadius (starConfigEmbed k n (starConfigRetract k n x) q)) := by
  let y := starConfigRetract k n x
  let x' := starConfigEmbed k n y
  by_cases h0 : n = 0
  · subst h0; exact ⟨fun p ↦ Fin.elim0 p, fun p ↦ Fin.elim0 p, fun p ↦ Fin.elim0 p⟩
  · by_cases h1 : n = 1
    · subst h1
      have hx'eq : starConfigEmbed k 1 (starConfigRetract k 1 x) = x := by
        refine OrderedConfigurationSpace.ext fun p ↦ Subtype.ext <| Finsupp.ext fun u ↦ ?_
        have hp0 : p = 0 := Subsingleton.elim p 0
        subst hp0
        let u0 : StarConfigVertex k 1 :=
          ⟨some 0, fun _ ↦ [],
            by simp [List.flatMap_eq_nil_iff.mpr fun (_ : Fin k) _ ↦ rfl],
            fun q ↦ by simp [Subsingleton.elim q 0]⟩
        have hclass : ∀ w : StarConfigVertex k 1,
            w = u0 ∨ ∃ j : Fin k, w = u0.pushCenter 0 rfl j := fun w ↦ by
          cases hc : w.center with
          | some q =>
            left
            refine StarConfigVertex.ext (by rw [hc, Subsingleton.elim q 0]) (funext fun j ↦ ?_)
            cases hr : w.rays j with
            | nil => rfl
            | cons a _ =>
              exact (w.notMem_rays_of_center hc j (by rw [hr, Subsingleton.elim a q]; simp)).elim
          | none =>
            obtain ⟨j, hj, _⟩ := w.existsUnique_ray_of_ne_center (p := 0) (by simp [hc])
            right; refine ⟨j, StarConfigVertex.ext hc (funext fun l ↦ ?_)⟩
            rw [StarConfigVertex.pushCenter_rays]
            by_cases hlj : l = j
            · subst hlj
              cases hr : w.rays l with
              | nil => rw [hr] at hj; simp at hj
              | cons a tl =>
                have ha : a = 0 := Subsingleton.elim a 0
                have htl : tl = [] := by
                  cases tl with
                  | nil => rfl
                  | cons b _ =>
                    have hnd := w.nodup_rays l; rw [hr, List.nodup_cons] at hnd
                    exact (hnd.1 (by simp [Subsingleton.elim b a])).elim
                simp [u0, ha, htl]
            · simp only [ite_eq_right_iff.mpr fun h ↦ (hlj h).elim, u0]
              cases hr : w.rays l with
              | nil => rfl
              | cons a _ =>
                have ha : a = 0 := Subsingleton.elim a 0
                subst ha
                exact (w.disjoint_rays hlj (a := 0) (by rw [hr]; simp) hj).elim
        rw [starConfigEmbed_coord]
        cases u with
        | none =>
          rw [Finset.sum_eq_single u0]
          · rw [starConfigRetract_val_one, vertexParticleCoord_center rfl]; simp [u0]
          · intro w _ hne
            rcases hclass w with rfl | ⟨j, rfl⟩
            · exact (hne rfl).elim
            · have hj : (0 : Fin 1) ∈ (u0.pushCenter 0 rfl j).rays j := by simp
              rw [vertexParticleCoord_ray_none hj]; simp
          · intro h; exact (h (Finset.mem_univ u0)).elim
        | some j =>
          rw [Finset.sum_eq_single (u0.pushCenter 0 rfl j)]
          · have hj : (0 : Fin 1) ∈ (u0.pushCenter 0 rfl j).rays j := by simp
            rw [starConfigRetract_val_one, vertexParticleCoord_ray_some hj]
            simp only [StarConfigVertex.pushCenter_center, reduceCtorEq, ↓reduceIte,
              StarConfigVertex.pushCenter_rays, raySlotRadius_one, mul_one]
            rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj, u0])
              (fun h ↦ (h (Finset.mem_univ j)).elim)]
            simp [u0]
          · intro w _ hne
            rcases hclass w with rfl | ⟨l, rfl⟩
            · rw [vertexParticleCoord_center rfl]; simp
            · have hlj : l ≠ j := fun h ↦ hne (by subst h; rfl)
              have hl : (0 : Fin 1) ∈ (u0.pushCenter 0 rfl l).rays l := by simp
              rw [vertexParticleCoord_ray_some hl]; simp [hlj.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hx'eq]
      exact ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun _ _ _ _ _ h ↦ h⟩
    · have hn2 : 2 ≤ n := by omega
      have hcoord_y : ∀ w, y.1 w = retractWeightGeTwo hn2 x w := starConfigRetract_val_ge_two hn2 x
      by_cases hs1 : retractParam hn2 x = 1
      · have hy : ∀ w, y.1 w = if w = configVertex x then 1 else 0 := fun w ↦ by
          rw [hcoord_y, retractWeightGeTwo_of_eq_one hn2 hs1]
        have hx' : ∀ p a, (x' p).1 a = vertexParticleCoord (configVertex x) p a := fun p a ↦ by
          rw [starConfigEmbed_coord,
            Finset.sum_eq_single (configVertex x) (fun w _ hne ↦ by simp [hy w, hne])
              (fun h ↦ (h (Finset.mem_univ _)).elim), hy]
          simp
        have hnc : ∀ p : Fin n, x p ≠ starCenter k := fun p hp ↦ by
          have := (retractParam_eq_zero_iff hn2 x).mpr ⟨p, hp⟩; linarith
        refine ⟨fun p ↦ ?_, fun p j ↦ ?_, fun p q j hp hq hlt ↦ ?_⟩
        · constructor
          · intro hp; exact (hnc p hp).elim
          · intro hp'
            obtain ⟨j, hj, _⟩ := existsUnique_ray_of_ne_center (hnc p)
            have hpm : p ∈ (configVertex x).rays j := (mem_configVertex_rays_iff x j p).mpr hj
            have h := congrArg (fun z : StarGraphSpace k ↦ z.1 (some j)) hp'
            rw [hx', vertexParticleCoord_ray_some hpm, starCenter_val_some] at h
            simp only [↓reduceIte] at h
            linarith [raySlotRadius_ge_two_thirds (m := ((configVertex x).rays j).length)
              (a := ((configVertex x).rays j).idxOf p) h1]
        · obtain ⟨jp, hjp, _⟩ := existsUnique_ray_of_ne_center (hnc p)
          have hpm : p ∈ (configVertex x).rays jp := (mem_configVertex_rays_iff x jp p).mpr hjp
          rw [hx', vertexParticleCoord_ray_some hpm]
          by_cases hjj : j = jp
          · subst hjj; simp only [↓reduceIte, hjp, true_iff]
            linarith [raySlotRadius_ge_two_thirds (m := ((configVertex x).rays j).length)
              (a := ((configVertex x).rays j).idxOf p) h1]
          · simp only [ite_eq_right_iff.mpr fun h ↦ (hjj h).elim, lt_irrefl, iff_false]
            rw [starGraph_coord_eq_zero_of_ne hjj hjp]; exact lt_irrefl 0
        · have hpm : p ∈ (configVertex x).rays j := (mem_configVertex_rays_iff x j p).mpr hp
          have hqm : q ∈ (configVertex x).rays j := (mem_configVertex_rays_iff x j q).mpr hq
          have hlen : 0 < ((configVertex x).rays j).length := List.length_pos_of_mem hpm
          have hidx := idxOf_lt_of_starRadius_lt hpm hqm hlt
          rw [starRadius_def, starRadius_def, hx', hx',
            vertexParticleCoord_ray_none hpm, vertexParticleCoord_ray_none hqm]
          linarith [raySlotRadius_strictMono h1 hlen hidx]
      · by_cases hs0 : retractParam hn2 x = 0
        · have hy : ∀ w, y.1 w = if w = configVertex x then 1 else 0 := fun w ↦ by
            rw [hcoord_y, retractWeightGeTwo_of_eq_zero hn2 hs0]
          have hx' : ∀ p a, (x' p).1 a = vertexParticleCoord (configVertex x) p a := fun p a ↦ by
            rw [starConfigEmbed_coord,
              Finset.sum_eq_single (configVertex x) (fun w _ hne ↦ by simp [hy w, hne])
                (fun h ↦ (h (Finset.mem_univ _)).elim), hy]
            simp
          refine ⟨fun p ↦ ?_, fun p j ↦ ?_, fun p q j hp hq hlt ↦ ?_⟩
          · constructor
            · intro hp
              have hc : (configVertex x).center = some p := (configVertex_center_iff x p).mpr hp
              apply Subtype.ext; ext a; rw [hx', vertexParticleCoord_center hc]; cases a <;> simp
            · intro hp'
              by_contra hnc
              obtain ⟨j, hj, _⟩ := existsUnique_ray_of_ne_center hnc
              have hpm : p ∈ (configVertex x).rays j := (mem_configVertex_rays_iff x j p).mpr hj
              have h := congrArg (fun z : StarGraphSpace k ↦ z.1 (some j)) hp'
              rw [hx', vertexParticleCoord_ray_some hpm, starCenter_val_some] at h
              simp only [↓reduceIte] at h
              linarith [raySlotRadius_ge_two_thirds (m := ((configVertex x).rays j).length)
                (a := ((configVertex x).rays j).idxOf p) h1]
          · by_cases hpc : x p = starCenter k
            · have hc : (configVertex x).center = some p := (configVertex_center_iff x p).mpr hpc
              rw [hpc, starCenter_val_some, hx', vertexParticleCoord_center hc]
            · obtain ⟨jp, hjp, _⟩ := existsUnique_ray_of_ne_center hpc
              have hpm : p ∈ (configVertex x).rays jp := (mem_configVertex_rays_iff x jp p).mpr hjp
              rw [hx', vertexParticleCoord_ray_some hpm]
              by_cases hjj : j = jp
              · subst hjj; simp only [↓reduceIte, hjp, true_iff]
                linarith [raySlotRadius_ge_two_thirds (m := ((configVertex x).rays j).length)
                  (a := ((configVertex x).rays j).idxOf p) h1]
              · simp only [ite_eq_right_iff.mpr fun h ↦ (hjj h).elim, lt_irrefl, iff_false]
                rw [starGraph_coord_eq_zero_of_ne hjj hjp]; exact lt_irrefl 0
          · have hpm : p ∈ (configVertex x).rays j := (mem_configVertex_rays_iff x j p).mpr hp
            have hqm : q ∈ (configVertex x).rays j := (mem_configVertex_rays_iff x j q).mpr hq
            have hlen : 0 < ((configVertex x).rays j).length := List.length_pos_of_mem hpm
            have hidx := idxOf_lt_of_starRadius_lt hpm hqm hlt
            rw [starRadius_def, starRadius_def, hx', hx',
              vertexParticleCoord_ray_none hpm, vertexParticleCoord_ray_none hqm]
            linarith [raySlotRadius_strictMono h1 hlen hidx]
        · have hpos : 0 < retractParam hn2 x :=
            lt_of_le_of_ne (retractParam_nonneg hn2 x) (Ne.symm hs0)
          have hlt : retractParam hn2 x < 1 :=
            lt_of_le_of_ne (retractParam_le_one hn2 x) hs1
          obtain ⟨p₀, j₀, rest₀, hv, hj, hp₀⟩ := existsUnique_popVertex hn2 hpos hlt
          let v := configVertex x
          let u := v.popRay hv j₀ p₀ rest₀ hj
          have huv : u ≠ v := fun h ↦ by
            have hc := congrArg StarConfigVertex.center h; simp [u, v, hv] at hc
          have hy : ∀ w, y.1 w =
              if w = u then 1 - retractParam hn2 x
              else if w = v then retractParam hn2 x else 0 := fun w ↦ by
            rw [hcoord_y]; exact retractWeightGeTwo_edge hn2 hpos hlt hp₀ hv hj w
          have hx' : ∀ p a, (x' p).1 a =
              (1 - retractParam hn2 x) * vertexParticleCoord u p a +
                retractParam hn2 x * vertexParticleCoord v p a := fun p a ↦ by
            rw [starConfigEmbed_coord,
              ← Finset.sum_subset (s₁ := {u, v}) (Finset.subset_univ _) fun w _ hw ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
                rw [hy, ite_eq_right_iff.mpr fun h ↦ (hw.1 h).elim,
                  ite_eq_right_iff.mpr fun h ↦ (hw.2 h).elim, zero_mul],
              Finset.sum_pair huv, hy u, hy v]
            simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ (huv.symm h).elim]
          have hnc : ∀ p : Fin n, x p ≠ starCenter k := (configVertex_center_none_iff x).mp hv
          have hr_p₀ : starRadius (x' p₀) = retractParam hn2 x * (2 / 3 : ℝ) := by
            have hjv : p₀ ∈ v.rays j₀ := by rw [hj]; simp
            have hidx0 : (v.rays j₀).idxOf p₀ = 0 := by rw [hj]; simp
            rw [starRadius_def, hx', vertexParticleCoord_center (StarConfigVertex.popRay_center ..),
              vertexParticleCoord_ray_none hjv, hidx0, raySlotRadius_zero h1]; linarith
          have hr_other : ∀ q ≠ p₀, (2 / 3 : ℝ) ≤ starRadius (x' q) := fun q hq ↦ by
            obtain ⟨jq, hjq, _⟩ := existsUnique_ray_of_ne_center (hnc q)
            have hqv : q ∈ v.rays jq := (mem_configVertex_rays_iff x jq q).mpr hjq
            have hqu : q ∈ u.rays jq := by
              rw [StarConfigVertex.popRay_rays]; split_ifs with hjj
              · subst hjj; rw [hj] at hqv; exact (List.mem_cons.mp hqv).resolve_left hq
              · exact hqv
            rw [starRadius_def, hx', vertexParticleCoord_ray_none hqu,
              vertexParticleCoord_ray_none hqv]
            have h1' := raySlotRadius_ge_two_thirds (m := (u.rays jq).length)
              (a := (u.rays jq).idxOf q) h1
            have h2' := raySlotRadius_ge_two_thirds (m := (v.rays jq).length)
              (a := (v.rays jq).idxOf q) h1
            nlinarith
          refine ⟨fun p ↦ ?_, fun p j ↦ ?_, fun p q j hp hq hltpq ↦ ?_⟩
          · constructor
            · intro hp; exact (hnc p hp).elim
            · intro hp'
              have hr0 : starRadius (x' p) = 0 := by rw [hp', starRadius_starCenter]
              by_cases hpp : p = p₀
              · subst hpp; linarith
              · linarith [hr_other p hpp]
          · by_cases hpp : p = p₀
            · subst hpp
              have hjv : p ∈ v.rays j₀ := by rw [hj]; simp
              have hidx0 : (v.rays j₀).idxOf p = 0 := by rw [hj]; simp
              have hjp₀ : 0 < (x p).1 (some j₀) := (mem_configVertex_rays_iff x j₀ p).mp hjv
              rw [hx', vertexParticleCoord_center (StarConfigVertex.popRay_center ..),
                vertexParticleCoord_ray_some hjv, hidx0, raySlotRadius_zero h1]
              by_cases hjj : j = j₀
              · subst hjj; simp only [mul_zero, zero_add, ↓reduceIte, hjp₀, true_iff]; nlinarith
              · simp only [mul_zero, zero_add, ite_eq_right_iff.mpr fun h ↦ (hjj h).elim,
                  lt_irrefl, iff_false]
                rw [starGraph_coord_eq_zero_of_ne hjj hjp₀]; exact lt_irrefl 0
            · obtain ⟨jp, hjp, _⟩ := existsUnique_ray_of_ne_center (hnc p)
              have hpv : p ∈ v.rays jp := (mem_configVertex_rays_iff x jp p).mpr hjp
              have hpu : p ∈ u.rays jp := by
                rw [StarConfigVertex.popRay_rays]; split_ifs with hjj
                · subst hjj; rw [hj] at hpv; exact (List.mem_cons.mp hpv).resolve_left hpp
                · exact hpv
              rw [hx', vertexParticleCoord_ray_some hpu, vertexParticleCoord_ray_some hpv]
              by_cases hjj : j = jp
              · subst hjj; simp only [↓reduceIte, hjp, true_iff]
                have h1' := raySlotRadius_ge_two_thirds (m := (u.rays j).length)
                  (a := (u.rays j).idxOf p) h1
                have h2' := raySlotRadius_ge_two_thirds (m := (v.rays j).length)
                  (a := (v.rays j).idxOf p) h1
                nlinarith
              · simp only [ite_eq_right_iff.mpr fun h ↦ (hjj h).elim, mul_zero, add_zero,
                  lt_irrefl, iff_false]
                rw [starGraph_coord_eq_zero_of_ne hjj hjp]; exact lt_irrefl 0
          · by_cases hpp : p = p₀
            · subst hpp
              have hne : q ≠ p := fun h ↦ by subst h; exact lt_irrefl _ hltpq
              linarith [hr_other q hne]
            · by_cases hqp : q = p₀
              · subst hqp
                have hle := minRadius_le (by omega) x p
                linarith
              · have hpv : p ∈ v.rays j := (mem_configVertex_rays_iff x j p).mpr hp
                have hqv : q ∈ v.rays j := (mem_configVertex_rays_iff x j q).mpr hq
                have hpu : p ∈ u.rays j := by
                  rw [StarConfigVertex.popRay_rays]; split_ifs with hjj
                  · subst hjj; rw [hj] at hpv; exact (List.mem_cons.mp hpv).resolve_left hpp
                  · exact hpv
                have hqu : q ∈ u.rays j := by
                  rw [StarConfigVertex.popRay_rays]; split_ifs with hjj
                  · subst hjj; rw [hj] at hqv; exact (List.mem_cons.mp hqv).resolve_left hqp
                  · exact hqv
                have hlen_u : 0 < (u.rays j).length := List.length_pos_of_mem hpu
                have hlen_v : 0 < (v.rays j).length := List.length_pos_of_mem hpv
                have hidx_v := idxOf_lt_of_starRadius_lt hpv hqv hltpq
                have hidx_u : (u.rays j).idxOf p < (u.rays j).idxOf q := by
                  rw [StarConfigVertex.popRay_rays]
                  split_ifs with hjj
                  · subst hjj
                    rw [hj, List.idxOf_cons_ne _ (Ne.symm hpp),
                      List.idxOf_cons_ne _ (Ne.symm hqp)] at hidx_v
                    omega
                  · exact hidx_v
                have hru := raySlotRadius_strictMono h1 hlen_u hidx_u
                have hrv := raySlotRadius_strictMono h1 hlen_v hidx_v
                rw [starRadius_def, starRadius_def, hx', hx',
                  vertexParticleCoord_ray_none hpu, vertexParticleCoord_ray_none hpv,
                  vertexParticleCoord_ray_none hqu, vertexParticleCoord_ray_none hqv]
                nlinarith

/-- Convex combination of two strictly positive numbers with `t ∈ [0, 1]` is strictly positive. -/
private lemma convex_pos_of_pos {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - t) * a + t * b := by
  by_cases h : t = 0
  · subst h; simpa using ha
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) ha.le
    have h2 : 0 < t * b := mul_pos htpos hb
    linarith

/-- Convex combination of two strict inequalities with `t ∈ [0, 1]` is strict. -/
private lemma convex_lt_of_lt {t a b c d : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h1 : a < b) (h2 : c < d) : (1 - t) * a + t * c < (1 - t) * b + t * d := by
  have hpos := convex_pos_of_pos ht0 ht1 (sub_pos.mpr h1) (sub_pos.mpr h2)
  linarith

/-- Straight-line barycentric interpolation on `StarGraphSpace k` between `x p` and
`starConfigEmbed k n (starConfigRetract k n x) p`. -/
private def deformParticle {k n : ℕ} (t : I)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (p : Fin n) : StarGraphSpace k :=
  let y := starConfigEmbed k n (starConfigRetract k n x)
  let z : Option (Fin k) → ℝ := fun u ↦ (1 - (t : ℝ)) * (x p).1 u + (t : ℝ) * (y p).1 u
  mkStarGraphPoint z
    (fun u ↦ add_nonneg (mul_nonneg (by linarith [t.2.2]) (starGraph_coord_nonneg (x p) u))
      (mul_nonneg t.2.1 (starGraph_coord_nonneg (y p) u)))
    (by
      have h1 := starGraph_sum_coords (x p)
      have h2 := starGraph_sum_coords (y p)
      have hsplit : ∑ j : Fin k, z (some j) =
          (1 - (t : ℝ)) * (∑ j : Fin k, (x p).1 (some j)) +
          (t : ℝ) * (∑ j : Fin k, (y p).1 (some j)) := by
        simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsplit]; dsimp only [z]; linear_combination (1 - (t : ℝ)) * h1 + (t : ℝ) * h2)
    (by
      have hne : (Finsupp.equivFunOnFinite.symm z).support.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hz0 : ∀ a, z a = 0 := fun a ↦ by
          have := Finsupp.notMem_support_iff.mp (by rw [hempty]; simp : a ∉ _)
          simpa [Finsupp.equivFunOnFinite_symm_apply_apply] using this
        have h1 := starGraph_sum_coords (x p); have h2 := starGraph_sum_coords (y p)
        have hsum : z none + ∑ j : Fin k, z (some j) = 1 := by
          have hsplit : ∑ j : Fin k, z (some j) =
              (1 - (t : ℝ)) * (∑ j : Fin k, (x p).1 (some j)) +
              (t : ℝ) * (∑ j : Fin k, (y p).1 (some j)) := by
            simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsplit]; dsimp only [z]; linear_combination (1 - (t : ℝ)) * h1 + (t : ℝ) * h2
        simp [hz0] at hsum
      have hsame := retract_embed_same_ray_order x
      by_cases hpc : x p = starCenter k
      · have hpc' : y p = starCenter k := (hsame.1 p).mp hpc
        have hsub : (Finsupp.equivFunOnFinite.symm z).support ⊆ {none} := fun a ha ↦ by
          simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
            Finset.mem_singleton] at ha ⊢
          cases a with
          | none => rfl
          | some j => exact (ha (by simp [z, hpc, hpc'])).elim
        rw [SimpleGraph.mem_toSimplicialComplex_iff]
        refine ⟨hne, (Finset.card_le_card hsub).trans (by simp), fun a ha b hb hab ↦ ?_⟩
        exact (hab ((Finset.mem_singleton.mp (hsub ha)).trans
          (Finset.mem_singleton.mp (hsub hb)).symm)).elim
      · obtain ⟨j, hj, _⟩ := existsUnique_ray_of_ne_center hpc
        have hj' : 0 < (y p).1 (some j) := (hsame.2.1 p j).mp hj
        refine subset_pair_mem_starComplex j hne fun a ha ↦ ?_
        simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply] at ha
        cases a with
        | none => simp
        | some l =>
          simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
            reduceCtorEq, false_or]
          by_contra hlj
          exact ha (by simp [z, starGraph_coord_eq_zero_of_ne hlj hj,
            starGraph_coord_eq_zero_of_ne hlj hj']) )

private lemma deformParticle_val {k n : ℕ} (t : I)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (p : Fin n) (u : Option (Fin k)) :
    (deformParticle t x p).1 u =
      (1 - (t : ℝ)) * (x p).1 u +
        (t : ℝ) * (starConfigEmbed k n (starConfigRetract k n x) p).1 u := by
  unfold deformParticle
  exact mkStarGraphPoint_val _ _ _ _ u

private lemma deformParticle_injective {k n : ℕ} (t : I)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    Function.Injective (deformParticle t x) := by
  intro p q hpq
  by_contra hne
  let y := starConfigEmbed k n (starConfigRetract k n x)
  have hsame := retract_embed_same_ray_order x
  have hcoord : ∀ a, (1 - (t : ℝ)) * (x p).1 a + (t : ℝ) * (y p).1 a =
      (1 - (t : ℝ)) * (x q).1 a + (t : ℝ) * (y q).1 a := fun a ↦ by
    have := congrArg (fun z : StarGraphSpace k ↦ z.1 a) hpq
    simpa only [deformParticle_val] using this
  have hrad : (1 - (t : ℝ)) * starRadius (x p) + (t : ℝ) * starRadius (y p) =
      (1 - (t : ℝ)) * starRadius (x q) + (t : ℝ) * starRadius (y q) := by
    have := hcoord none
    rw [starRadius_def, starRadius_def, starRadius_def, starRadius_def]; linarith
  by_cases hpc : x p = starCenter k
  · have hqc : x q ≠ starCenter k := fun h ↦ hne (x.injective (hpc.trans h.symm))
    have hpc' : y p = starCenter k := (hsame.1 p).mp hpc
    have hqc' : y q ≠ starCenter k := mt (hsame.1 q).mpr hqc
    have hrq : 0 < starRadius (x q) :=
      lt_of_le_of_ne (starRadius_nonneg _) (Ne.symm (mt starRadius_eq_zero_iff.mp hqc))
    have hrq' : 0 < starRadius (y q) :=
      lt_of_le_of_ne (starRadius_nonneg _) (Ne.symm (mt starRadius_eq_zero_iff.mp hqc'))
    have hpos := convex_pos_of_pos t.2.1 t.2.2 hrq hrq'
    rw [hpc, hpc', starRadius_starCenter] at hrad; linarith
  · by_cases hqc : x q = starCenter k
    · have hpc' : y p ≠ starCenter k := mt (hsame.1 p).mpr hpc
      have hqc' : y q = starCenter k := (hsame.1 q).mp hqc
      have hrp : 0 < starRadius (x p) :=
        lt_of_le_of_ne (starRadius_nonneg _) (Ne.symm (mt starRadius_eq_zero_iff.mp hpc))
      have hrp' : 0 < starRadius (y p) :=
        lt_of_le_of_ne (starRadius_nonneg _) (Ne.symm (mt starRadius_eq_zero_iff.mp hpc'))
      have hpos := convex_pos_of_pos t.2.1 t.2.2 hrp hrp'
      rw [hqc, hqc', starRadius_starCenter] at hrad; linarith
    · obtain ⟨jp, hjp, _⟩ := existsUnique_ray_of_ne_center hpc
      obtain ⟨jq, hjq, _⟩ := existsUnique_ray_of_ne_center hqc
      have hjp' : 0 < (y p).1 (some jp) := (hsame.2.1 p jp).mp hjp
      have hjq' : 0 < (y q).1 (some jq) := (hsame.2.1 q jq).mp hjq
      by_cases hjeq : jp = jq
      · subst hjeq
        have hrne : starRadius (x p) ≠ starRadius (x q) := fun heq ↦
          hne (x.injective (by
            rw [eq_starPoint_of_coord_pos hjp, eq_starPoint_of_coord_pos hjq]
            congr 1; exact Subtype.ext heq))
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · exact (convex_lt_of_lt t.2.1 t.2.2 hlt (hsame.2.2 p q jp hjp hjq hlt)).ne hrad
        · exact (convex_lt_of_lt t.2.1 t.2.2 hgt
            (hsame.2.2 q p jp hjq hjp hgt)).ne hrad.symm
      · have hc := hcoord (some jp)
        rw [starGraph_coord_eq_zero_of_ne hjeq hjq, starGraph_coord_eq_zero_of_ne hjeq hjq'] at hc
        have hpos := convex_pos_of_pos t.2.1 t.2.2 hjp hjp'
        linarith

/-- Explicit `S_n`-equivariant strong deformation homotopy
`H : I × F_n(Γ_k) → F_n(Γ_k)` from `id` to `starConfigEmbed k n ∘ starConfigRetract k n` fixing
`Set.range (starConfigEmbed k n)` pointwise at all times. -/
def starConfigDeformHomotopy (k n : ℕ) :
    (ContinuousMap.id (OrderedConfigurationSpace (StarGraphSpace k) (Fin n))).HomotopyRel
      ((starConfigEmbed k n).comp (starConfigRetract k n))
      (Set.range (starConfigEmbed k n)) where
  toFun tx := ⟨deformParticle tx.1 tx.2, deformParticle_injective tx.1 tx.2⟩
  continuous_toFun := OrderedConfigurationSpace.continuous_iff.mpr fun p ↦
    continuous_realization_iff.mpr fun u ↦ by
      have hcoord : (fun tx : I × OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ↦
          ((⟨deformParticle tx.1 tx.2, deformParticle_injective tx.1 tx.2⟩ :
            OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) p).1 u) =
          fun tx ↦ (1 - (tx.1 : ℝ)) * (tx.2 p).1 u +
            (tx.1 : ℝ) * (starConfigEmbed k n (starConfigRetract k n tx.2) p).1 u :=
        funext fun tx ↦ deformParticle_val tx.1 tx.2 p u
      rw [hcoord]
      have hc_t : Continuous (fun tx : I × OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ↦
          (tx.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
      have hc_x : Continuous (fun tx : I × OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ↦
          (tx.2 p).1 u) :=
        ((continuous_apply u).comp
          (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
          ((OrderedConfigurationSpace.continuous_eval p).comp continuous_snd)
      have hc_y : Continuous (fun tx : I × OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ↦
          (starConfigEmbed k n (starConfigRetract k n tx.2) p).1 u) :=
        ((continuous_apply u).comp
          (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
          ((OrderedConfigurationSpace.continuous_eval p).comp
            (((starConfigEmbed k n).comp (starConfigRetract k n)).continuous.comp continuous_snd))
      exact ((continuous_const.sub hc_t).mul hc_x).add (hc_t.mul hc_y)
  map_zero_left x := OrderedConfigurationSpace.ext fun p ↦ Subtype.ext <| Finsupp.ext fun u ↦ by
    change (deformParticle 0 x p).1 u = (x p).1 u
    rw [deformParticle_val]; simp
  map_one_left x := OrderedConfigurationSpace.ext fun p ↦ Subtype.ext <| Finsupp.ext fun u ↦ by
    change (deformParticle 1 x p).1 u = (starConfigEmbed k n (starConfigRetract k n x) p).1 u
    rw [deformParticle_val]; simp
  prop' t x hx := by
    obtain ⟨y, rfl⟩ := hx
    refine OrderedConfigurationSpace.ext fun p ↦ Subtype.ext <| Finsupp.ext fun u ↦ ?_
    change (deformParticle t (starConfigEmbed k n y) p).1 u = (starConfigEmbed k n y p).1 u
    rw [deformParticle_val, starConfigRetract_embed]; ring

/-- The deformation homotopy fixes every point in the image of `starConfigEmbed k n` pointwise. -/
theorem starConfigDeformHomotopy_embed (k n : ℕ) (t : I) (y : StarConfigComplexSpace k n) :
    starConfigDeformHomotopy k n (t, starConfigEmbed k n y) = starConfigEmbed k n y :=
  (starConfigDeformHomotopy k n).eq_fst t ⟨y, rfl⟩

/-- `starConfigDeformHomotopy` is `S_n`-equivariant at every time `t ∈ [0, 1]`. -/
theorem starConfigDeformHomotopy_smul (k n : ℕ) (t : I) (g : Equiv.Perm (Fin n))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    starConfigDeformHomotopy k n (t, g • x) = g • starConfigDeformHomotopy k n (t, x) := by
  refine OrderedConfigurationSpace.ext fun p ↦ Subtype.ext <| Finsupp.ext fun u ↦ ?_
  rw [OrderedConfigurationSpace.perm_smul_apply]
  change (deformParticle t (g • x) p).1 u = (deformParticle t x (g⁻¹ p)).1 u
  rw [deformParticle_val, deformParticle_val, starConfigRetract_smul, starConfigEmbed_smul,
    OrderedConfigurationSpace.perm_smul_apply, OrderedConfigurationSpace.perm_smul_apply]

/-- Explicit homotopy equivalence `F_n(Γ_k) ≃ₕ |K_n(Γ_k)|` between the ordered configuration
space of `n` particles in `Γ_k` and Lütgehetmann's `1`-dimensional cube complex. -/
def starConfigHomotopyEquiv (k n : ℕ) :
    OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ≃ₕ StarConfigComplexSpace k n where
  toFun := starConfigRetract k n
  invFun := starConfigEmbed k n
  left_inv := ⟨(starConfigDeformHomotopy k n).toHomotopy.symm⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _ |> fun h ↦ h.cast
    (ContinuousMap.ext (starConfigRetract_embed k n)).symm rfl⟩

end DeformationHomotopy

/-! ### 2. Corollaries: path-connectedness, vanishing of higher homology, and Ghrist's theorem -/

section Corollaries

/-- For `k ≥ 3` and every `n : ℕ`, the ordered configuration space `F_n(Γ_k)` is path-connected. -/
theorem starConfig_pathConnectedSpace {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    PathConnectedSpace (OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) := by
  have : PathConnectedSpace (StarConfigComplexSpace k n) :=
    (starConfigGraph_connected hk n).pathConnectedSpace_realization
  exact (starConfigHomotopyEquiv k n).symm.pathConnectedSpace

/-- For every `k, n : ℕ`, every `i ≥ 2`, and every coefficient object `R` in an abelian category
with exact coproducts (`AB4OfSize`), the `i`-th singular homology `H_i(F_n(Γ_k); R)` vanishes. -/
theorem starConfig_singularHomology_isZero_of_two_le (k n : ℕ) {i : ℕ} (hi : 2 ≤ i)
    {A : Type*} [Category A] [HasCoproducts.{0} A] [Abelian A] [AB4OfSize.{0} A] (R : A) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor.{0} A i).obj R).obj
      (TopCat.of (OrderedConfigurationSpace (StarGraphSpace k) (Fin n)))) := by
  have hzero : IsZero (((AlgebraicTopology.singularHomologyFunctor.{0} A i).obj R).obj
      (TopCat.of (StarConfigComplexSpace k n))) :=
    AbstractSimplicialComplex.isZero_singularHomology_of_dim_le_one
      (starConfigGraph k n).toSimplicialComplex
      (fun _ hs ↦ SimpleGraph.card_le_two_of_mem_toSimplicialComplex hs) R hi
  exact hzero.of_iso ((starConfigHomotopyEquiv k n).singularHomologyIso R i)

/-- Ghrist's fundamental group formula: for `k ≥ 3`, every `n : ℕ`, and any basepoint
`x ∈ F_n(Γ_k)`, the fundamental group `π₁(F_n(Γ_k), x)` is isomorphic to the free group on
`Q = starConfigBettiOne k n` generators, where
`Q = 1 + (nk - 2n - k + 1) * (n + k - 2)! / (k - 1)!` for `n ≥ 1` (and `0` for `n = 0`). -/
theorem starConfig_fundamentalGroup_mulEquiv_freeGroup {k : ℕ} (hk : 3 ≤ k) (n : ℕ)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    Nonempty (FundamentalGroup (OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) x ≃*
      FreeGroup (Fin (starConfigBettiOne k n))) := by
  have : PathConnectedSpace (OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :=
    starConfig_pathConnectedSpace hk n
  have hG := starConfigGraph_connected hk n
  obtain ⟨e1⟩ := (starConfigHomotopyEquiv k n).nonempty_fundamentalGroupMulEquiv x
    (starConfigRetract k n x)
  obtain ⟨e2⟩ :=
    hG.nonempty_fundamentalGroup_realization_mulEquiv_freeGroup (starConfigRetract k n x)
  exact ⟨(e1.trans e2).trans
    (FreeGroup.freeGroupCongr (finCongr (starConfigGraph_bettiOne_eq hk n)))⟩

/-- First integral homology of `F_n(Γ_k)`: for `k ≥ 3` and every `n : ℕ`, `H₁(F_n(Γ_k); ℤ)`
is `ℤ`-linearly isomorphic to `Fin (starConfigBettiOne k n) → ℤ`. -/
theorem starConfig_singularHomologyOne_linearEquiv {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    Nonempty (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (OrderedConfigurationSpace (StarGraphSpace k) (Fin n))) ≃ₗ[ℤ]
      (Fin (starConfigBettiOne k n) → ℤ)) := by
  have hG := starConfigGraph_connected hk n
  obtain ⟨e1⟩ := hG.nonempty_singularHomologyOne_realization_linearEquiv
  have e0 := ((starConfigHomotopyEquiv k n).singularHomologyIso (ModuleCat.of ℤ ℤ) 1).toLinearEquiv
  exact ⟨(e0.trans e1).trans (LinearEquiv.funCongrLeft ℤ ℤ
    (finCongr (starConfigGraph_bettiOne_eq hk n)).symm)⟩

/-- First Betti number of `F_n(Γ_k)`: for `k ≥ 3` and every `n : ℕ`,
`Module.finrank ℤ H₁(F_n(Γ_k); ℤ) = starConfigBettiOne k n`. -/
theorem starConfig_finrank_singularHomologyOne {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    Module.finrank ℤ
      (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (OrderedConfigurationSpace (StarGraphSpace k) (Fin n)))) =
      starConfigBettiOne k n := by
  obtain ⟨e⟩ := starConfig_singularHomologyOne_linearEquiv hk n
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

end Corollaries

end StarGraphConfig

end Papers.arxiv_2401_13821
