/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty, Arijit Ghosh, Soumi
   Nandi, "A geometric proof of the infinite $(p, q)$-theorem for hyperplane piercing",
   arXiv:2402.10012, https://arxiv.org/abs/2402.10012, DOI:
   https://doi.org/10.1556/012.2026.04357. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10012.Defs

import Papers.arxiv_2402_10012.BoundedAndUnbounded
import Papers.arxiv_2402_10012.Convergence

/-!
# Main Infinite $(p, q)$-Theorems, Intended-Domain Witnesses, and Source Erratum

Main infinite $(\aleph_0, d+1)$-theorems for piercing families of compact connected sets in
`ℝ^d` (`d ≥ 1`) by hyperplanes, together with concrete non-vacuity witnesses on
`EuclideanSpace ℝ (Fin 2)` and the compiling counterexample for the vector-centering erratum in
the literal tangent-disk definition.

## Main declarations

- **Monochromatic $(\aleph_0, d+1)$-theorem**: `hyperplane_pq`.
- **Colorful $(\aleph_0, d+1)$-theorem**: `hyperplane_pq_colorful`,
  `hyperplane_pq_colorful_distinct`.
- **Intended-domain non-vacuity and geometric benchmarks**:
  `unitDiskAt`, `unitDiskAt_isCompact_isConnected`, `unitDiskAt_hyperplane_pq_witness`,
  `unitDiskAt_hyperplane_pq_colorful_witness`, `all_singletons_no_finite_hyperplane_transversal`.
- **Source erratum witnesses**:
  `coneDiskLiteral_eq_empty_witness`, `regionRLiteral_eq_empty_witness`,
  `regionQLiteral_eq_empty_witness`, `regionQ_unbounded_witness`.

## Source correspondence

- `our_results.tex` (`\label{thm:hyperplane}`, lines 3–6):
  `hyperplane_pq`.
- `our_results.tex` (`\label{thm:hyperplane_colorful}`, lines
  10–13): `hyperplane_pq_colorful`, `hyperplane_pq_colorful_distinct`.
- `definitions.tex` (lines 20–25):
  `coneDiskLiteral_eq_empty_witness`, `regionRLiteral_eq_empty_witness`,
  `regionQLiteral_eq_empty_witness`, `regionQ_unbounded_witness`.

## Formalization Notes

See `README.md#formalization-notes` regarding `definitions.tex` lines 20–25 (`coneDiskLiteral`,
`regionRLiteral`, `regionQLiteral`).
-/

public section

namespace Papers.arxiv_2402_10012

open EuclideanGeometry
open scoped InnerProductSpace

section MainTheorems

/-- **Main monochromatic infinite $(p, q)$-theorem for hyperplane piercing**: for `d ≥ 1`, let `ℱ`
be a family of compact connected sets in `ℝ^d`. If `ℱ` satisfies the `(ℵ₀, d + 1)`-property with
respect to hyperplanes — every infinite subfamily of `ℱ` contains `d + 1` distinct sets pierced
by a common hyperplane — then `ℱ` admits a finite hyperplane transversal. -/
theorem hyperplane_pq {d : ℕ} (hd : 0 < d) {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ B ∈ ℱ, IsCompact B ∧ IsConnected B)
    (hpq : Set.HasAlephZeroProperty (d + 1) ℱ (hyperplanes (EuclideanSpace ℝ (Fin d)))) :
    HasFiniteHyperplaneTransversal ℱ := by
  by_contra hnot
  have hℱ : IsHyperplaneCollection ℱ := isHyperplaneCollection_iff.mpr hnot
  have hseq : ∃ B : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, B n ∈ ℱ) ∧ IsKIndependentSeq (d - 1) B := by
    obtain ⟨p, v, hv, hR | hQ⟩ := convergence_line hd hcomp hℱ
    · obtain ⟨B, hB_mem, _, hB_ind⟩ := infinite_pq_hyperplane_bdd hd hcomp p v hv hR
      exact ⟨B, hB_mem, hB_ind⟩
    · exact infinite_pq_hyperplane_unbdd hd hcomp p v hv hQ
  obtain ⟨B, hB_mem, hB_ind⟩ := hseq
  have hd_fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hd_fr_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hd_fr.symm ▸ hd
  have hB_ne : ∀ n, (B n).Nonempty := fun n ↦ (hcomp (B n) (hB_mem n)).2.nonempty
  have hB_ind_fr : IsKIndependentSeq (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) B :=
    hd_fr.symm ▸ hB_ind
  have hinf : (Set.range B).Infinite :=
    IsKIndependentSeq.infinite_range_of_nonempty hd_fr_pos hB_ind_fr hB_ne
  have hsub : Set.range B ⊆ ℱ := by
    rintro _ ⟨n, rfl⟩
    exact hB_mem n
  obtain ⟨T, hT_card, hT_sub, S, hS_mem, hT_pierce⟩ :=
    (Set.hasAlephZeroProperty_iff.mp hpq) (Set.range B) hsub hinf
  obtain ⟨H, hH, rfl⟩ := mem_hyperplanes_iff.mp hS_mem
  have hH_flat : H.IsKFlat (d - 1) := by
    have hH' := (AffineSubspace.isAffineHyperplane_iff_isKFlat_pred hd_fr_pos).mp hH
    rwa [hd_fr] at hH'
  have hcard_eq : d + 1 = (d - 1) + 2 := by omega
  exact (isKIndependent_iff.mp (IsKIndependentSeq.isKIndependent_range hB_ind)) T
    (hT_card.trans hcard_eq) hT_sub H hH_flat hT_pierce

/-- **Main colorful infinite $(p, q)$-theorem for hyperplane piercing**: for `d ≥ 1`, let
`ℱ : ℕ → Set (Set ℝ^d)` be a sequence of families of compact connected sets such that every
rainbow sequence `B n ∈ ℱ (m n)` along a strictly increasing index sequence `StrictMono m`
contains `d + 1` terms pierced by a single hyperplane. Then there exist a threshold `N` and a
finite collection `𝒮` of hyperplanes forming a hyperplane transversal of `ℱ n` for every
`n ≥ N`. -/
theorem hyperplane_pq_colorful {d : ℕ} (hd : 0 < d)
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (hpq : ∀ (m : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono m → (∀ n, B n ∈ ℱ (m n)) →
        ∃ I : Finset ℕ, I.card = d + 1 ∧
          ∃ H : Set (EuclideanSpace ℝ (Fin d)),
            H ∈ hyperplanes (EuclideanSpace ℝ (Fin d)) ∧ ∀ i ∈ I, (B i ∩ H).Nonempty) :
    ∃ N : ℕ, ∃ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))),
      𝒮.Finite ∧ ∀ n ≥ N, IsHyperplaneTransversal (ℱ n) 𝒮 := by
  rw [← not_isTailHyperplaneCollection_iff]
  intro hℱ
  have hseq : ∃ (m : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono m ∧ (∀ n, B n ∈ ℱ (m n)) ∧ IsKIndependentSeq (d - 1) B := by
    obtain ⟨p, v, hv, hR | hQ⟩ := tail_convergence_line hd hcomp hℱ
    · obtain ⟨m, B, hm, hB_mem, _, hB_ind⟩ :=
        tail_infinite_pq_hyperplane_bdd hd hcomp p v hv hR
      exact ⟨m, B, hm, hB_mem, hB_ind⟩
    · exact tail_infinite_pq_hyperplane_unbdd hd hcomp p v hv hQ
  obtain ⟨m, B, hm, hB_mem, hB_ind⟩ := hseq
  obtain ⟨I, hI_card, S, hS_mem, hI_pierce⟩ := hpq m B hm hB_mem
  obtain ⟨H, hH, rfl⟩ := mem_hyperplanes_iff.mp hS_mem
  have hd_fr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hd_fr_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hd_fr.symm ▸ hd
  have hB_ind_fr : IsKIndependentSeq (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) B :=
    hd_fr.symm ▸ hB_ind
  exact (isKIndependentSeq_iff_hyperplane hd_fr_pos).mp hB_ind_fr I
    (hI_card.trans (congrArg (· + 1) hd_fr.symm)) H hH hI_pierce

/-- **Colorful infinite $(p, q)$-theorem (distinct-sets formulation)**: for `d ≥ 1`, if every
rainbow sequence `B n ∈ ℱ (m n)` along `StrictMono m` contains a `Finset` of `d + 1` distinct
sets in `Set.range B` pierced by a hyperplane, then there exist `N` and a finite hyperplane
collection piercing every `ℱ n` (`n ≥ N`). -/
theorem hyperplane_pq_colorful_distinct {d : ℕ} (hd : 0 < d)
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (hpq : ∀ (m : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono m → (∀ n, B n ∈ ℱ (m n)) →
        ∃ T : Finset (Set (EuclideanSpace ℝ (Fin d))),
          T.card = d + 1 ∧ (T : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ Set.range B ∧
          ∃ H ∈ hyperplanes (EuclideanSpace ℝ (Fin d)), ∀ S ∈ T, (S ∩ H).Nonempty) :
    ∃ N : ℕ, ∃ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))),
      𝒮.Finite ∧ ∀ n ≥ N, IsHyperplaneTransversal (ℱ n) 𝒮 := by
  classical
  refine hyperplane_pq_colorful hd hcomp fun m B hm hB_mem ↦ ?_
  obtain ⟨T, hT_card, hT_sub, H, hH_mem, hT_pierce⟩ := hpq m B hm hB_mem
  let pick : T → ℕ := fun S ↦ (hT_sub S.2).choose
  have hpick_eq : ∀ S : T, B (pick S) = S.1 := fun S ↦ (hT_sub S.2).choose_spec
  have hpick_inj : Function.Injective pick := fun S₁ S₂ h ↦
    Subtype.ext (by rw [← hpick_eq S₁, ← hpick_eq S₂, h])
  refine ⟨Finset.univ.image pick, ?_, H, hH_mem, fun i hi ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe, hT_card]
  · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hi
    rw [hpick_eq S]
    exact hT_pierce S.1 S.2

end MainTheorems

section Witnesses

/-- Closed unit disk centered at `((n : ℝ), 0)` in `ℝ²`. -/
noncomputable def unitDiskAt (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1

/-- Each `unitDiskAt n` is compact and connected in `ℝ²`. -/
lemma unitDiskAt_isCompact_isConnected (n : ℕ) :
    IsCompact (unitDiskAt n) ∧ IsConnected (unitDiskAt n) := by
  refine ⟨isCompact_closedBall _ _, ?_⟩
  exact (convex_closedBall _ _).isConnected (Metric.nonempty_closedBall.mpr zero_le_one)

/-- Non-vacuity witness for `hyperplane_pq` on an infinite non-singleton family of compact connected
sets in `ℝ²` (`unitDiskAt n`, all pierced by the horizontal axis `x₁ = 0`). -/
theorem unitDiskAt_hyperplane_pq_witness :
    let ℱ : Set (Set (EuclideanSpace ℝ (Fin 2))) := Set.range unitDiskAt
    (∀ B ∈ ℱ, IsCompact B ∧ IsConnected B) ∧
    Set.HasAlephZeroProperty 3 ℱ (hyperplanes (EuclideanSpace ℝ (Fin 2))) ∧
    HasFiniteHyperplaneTransversal ℱ := by
  classical
  dsimp
  have hcomp : ∀ B ∈ Set.range unitDiskAt, IsCompact B ∧ IsConnected B := by
    rintro _ ⟨n, rfl⟩
    exact unitDiskAt_isCompact_isConnected n
  have he1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1
  let H₀ := AffineSubspace.hyperplaneOfNormal (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0
  have hH₀_mem :
      (H₀ : Set (EuclideanSpace ℝ (Fin 2))) ∈ hyperplanes (EuclideanSpace ℝ (Fin 2)) :=
    mem_hyperplanes_iff.mpr
      ⟨H₀, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal he1 0, rfl⟩
  have hpierce_all : ∀ n : ℕ, (unitDiskAt n ∩ (H₀ : Set _)).Nonempty := fun n ↦ by
    let p := n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    refine ⟨p, Metric.mem_closedBall_self zero_le_one, ?_⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal he1]
    simp [p, EuclideanSpace.inner_single_left]
  have hpq : Set.HasAlephZeroProperty 3 (Set.range unitDiskAt)
      (hyperplanes (EuclideanSpace ℝ (Fin 2))) := by
    rw [Set.hasAlephZeroProperty_iff]
    intro ℱ' hℱ'_sub hℱ'_inf
    obtain ⟨T, hT_sub, hT_card⟩ := hℱ'_inf.exists_subset_card_eq 3
    refine ⟨T, hT_card, hT_sub, (H₀ : Set _), hH₀_mem, fun B hBT ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hℱ'_sub (hT_sub hBT)
    exact hpierce_all n
  exact ⟨hcomp, hpq, hyperplane_pq (d := 2) Nat.two_pos hcomp hpq⟩

/-- Non-vacuity witness for `hyperplane_pq_colorful` on a sequence of infinite non-degenerate
families `ℱ n = {unitDiskAt k | k ≥ n}` in `ℝ²`. -/
theorem unitDiskAt_hyperplane_pq_colorful_witness :
    let ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin 2))) := fun n ↦
      {B | ∃ k ≥ n, B = unitDiskAt k}
    (∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B) ∧
    (∀ (m : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
      StrictMono m → (∀ n, B n ∈ ℱ (m n)) →
        ∃ I : Finset ℕ, I.card = 3 ∧
          ∃ H ∈ hyperplanes (EuclideanSpace ℝ (Fin 2)), ∀ i ∈ I, (B i ∩ H).Nonempty) ∧
    (∃ N : ℕ, ∃ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin 2))),
      𝒮.Finite ∧ ∀ n ≥ N, IsHyperplaneTransversal (ℱ n) 𝒮) := by
  dsimp
  have hcomp : ∀ n, ∀ B ∈ {B | ∃ k ≥ n, B = unitDiskAt k}, IsCompact B ∧ IsConnected B := by
    rintro n B ⟨k, _, rfl⟩
    exact unitDiskAt_isCompact_isConnected k
  have he1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1
  let H₀ := AffineSubspace.hyperplaneOfNormal (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0
  have hH₀_mem :
      (H₀ : Set (EuclideanSpace ℝ (Fin 2))) ∈ hyperplanes (EuclideanSpace ℝ (Fin 2)) :=
    mem_hyperplanes_iff.mpr
      ⟨H₀, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal he1 0, rfl⟩
  have hpierce_all : ∀ n : ℕ, (unitDiskAt n ∩ (H₀ : Set _)).Nonempty := fun n ↦ by
    let p := n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    refine ⟨p, Metric.mem_closedBall_self zero_le_one, ?_⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal he1]
    simp [p, EuclideanSpace.inner_single_left]
  have hpq : ∀ (m : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin 2))),
      StrictMono m → (∀ n, B n ∈ {B | ∃ k ≥ m n, B = unitDiskAt k}) →
        ∃ I : Finset ℕ, I.card = 3 ∧
          ∃ H ∈ hyperplanes (EuclideanSpace ℝ (Fin 2)), ∀ i ∈ I, (B i ∩ H).Nonempty := by
    intro m B _ hB
    refine ⟨{0, 1, 2}, by decide, (H₀ : Set _), hH₀_mem, fun i _ ↦ ?_⟩
    obtain ⟨k, _, hk⟩ := hB i
    rw [hk]
    exact hpierce_all k
  exact ⟨hcomp, hpq, hyperplane_pq_colorful (d := 2) Nat.two_pos hcomp hpq⟩

/-- Negative benchmark on `ℝ²`: the family of all singletons `{{p} | p ∈ ℝ²}` is a hyperplane
collection of compact connected sets, so no finite hyperplane transversal exists. -/
theorem all_singletons_no_finite_hyperplane_transversal :
    ¬ HasFiniteHyperplaneTransversal
      ({S : Set (EuclideanSpace ℝ (Fin 2)) | ∃ p : EuclideanSpace ℝ (Fin 2), S = {p}}) :=
  isHyperplaneCollection_iff.mp isHyperplaneCollection_all_singletons_r2

end Witnesses

section ErratumWitnesses

/-- Compiling counterexample for the literal tangent-disk formula (`coneDiskLiteral`): taking
`p = (5, 0)` and unit vector `v = (1, 0)` in `ℝ²`, the hyperplane `h` through `p + v = (6, 0)`
perpendicular to `v` has first coordinate `6`, whereas any point within distance `1 / n ≤ 1` of
`v = (1, 0)` has first coordinate at most `2`. Hence `coneDiskLiteral p v n` is empty for every
`n ≥ 1`. -/
theorem coneDiskLiteral_eq_empty_witness {n : ℕ} (hn : 0 < n) :
    let p : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    coneDiskLiteral p v n = ∅ := by
  intro p v
  ext x
  simp only [mem_coneDiskLiteral_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx_hyp, hx_ball⟩
  have hx0 : x 0 = 6 := by
    have hinner : ⟪v, x - (p + v)⟫_ℝ = 0 := hx_hyp
    have hcoord : ⟪v, x - (p + v)⟫_ℝ = x 0 - (p 0 + v 0) := by
      simp [v, EuclideanSpace.inner_single_left]
    have hp0 : p 0 = 5 := by simp [p]
    have hv0 : v 0 = 1 := by simp [v]
    linarith
  have hle : |x 0 - 1| ≤ ‖x - v‖ := by
    have h1 := PiLp.norm_apply_le (x - v) 0
    simpa [v, Real.norm_eq_abs, PiLp.sub_apply] using h1
  have h1n : (1 : ℝ) / (n : ℝ) ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_one_of_le₀ hn1 (by positivity)
  rw [hx0] at hle
  norm_num at hle
  linarith

/-- Compiling counterexample showing literal `regionRLiteral p v n = ∅` for `p = (5, 0)`,
`v = (1, 0)` in `ℝ²`, and any `n ≥ 1`. -/
theorem regionRLiteral_eq_empty_witness {n : ℕ} (hn : 0 < n) :
    let p : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    regionRLiteral p v n = ∅ := by
  intro p v
  have hU : coneDiskLiteral p v n = ∅ := coneDiskLiteral_eq_empty_witness hn
  ext x
  simp only [mem_regionRLiteral_iff, mem_unboundedCone_iff, mem_posCone_iff, hU,
    Set.mem_empty_iff_false, false_and, exists_const, and_false]

/-- Compiling counterexample showing literal `regionQLiteral p v n = ∅` for `p = (5, 0)`,
`v = (1, 0)` in `ℝ²`, and any `n ≥ 1` (contrasting with the intended exterior cone `regionQ p v n`,
which contains `p + ((n : ℝ) + 1) • v`). -/
theorem regionQLiteral_eq_empty_witness {n : ℕ} (hn : 0 < n) :
    let p : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    regionQLiteral p v n = ∅ := by
  intro p v
  have hU : coneDiskLiteral p v n = ∅ := coneDiskLiteral_eq_empty_witness hn
  ext x
  simp only [mem_regionQLiteral_iff, mem_unboundedCone_iff, mem_posCone_iff, hU,
    Set.mem_empty_iff_false, false_and, exists_const, and_false]

/-- Intended `regionQ p v n` at `p = (5, 0)`, `v = (1, 0)` in `ℝ²` is nonempty (indeed
contains `p + ((n : ℝ) + 1) • v`) for every `n : ℕ`. -/
theorem regionQ_unbounded_witness (n : ℕ) :
    let p : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    p + ((n : ℝ) + 1) • v ∈ regionQ p v n := by
  intro p v
  rw [mem_regionQ_iff]
  refine ⟨raySet_subset_unboundedCone_coneDisk p v n ?_, ?_⟩
  · rw [mem_raySet_iff]
    exact ⟨(n : ℝ) + 1, by positivity, rfl⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), show ‖v‖ = 1 by simp [v], mul_one]
    linarith

end ErratumWitnesses

end Papers.arxiv_2402_10012
