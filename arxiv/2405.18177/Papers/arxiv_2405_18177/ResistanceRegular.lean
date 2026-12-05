module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.Defs
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2405_18177.Defs
public import Papers.arxiv_2405_18177.LaplacianSpectrum

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Resistance-Regular Graphs: Criteria and Spectral Characterization

Formalizes the walk-regularity, distance-regularity, bounded-spectrum, cocktail-party, and
spectral eigenbasis criteria from Section 3 (*Resistance regular graphs*) of Haritha T and
Chithra A, "On the resistance regular graphs" (`arXiv:2405.18177`). Concrete finite figure
examples (`Figures 1, 7.11, 7.1`) live in `ResistanceRegularExamples`.

## Main declarations

- **Walk-regularity, distance-regularity, and bounded-spectrum criteria**:
  `IsWalkRegular.isResRegular`, `isWalkRegular_of_isRegularOfDegree_card_adjSpectrum_le_four`,
  `isResRegular_of_isRegularOfDegree_card_adjSpectrum_le_four`,
  `IsDistanceRegularGraph.isWalkRegular`, `IsDistanceRegularGraph.isResRegular`,
  `IsDistanceRegular.isWalkRegular`, `IsDistanceRegular.isResRegular`.
- **Cocktail party graphs**: `hermitianPseudoInverse_lapMatrix_cocktailPartyGraph`,
  `isResRegularOf_cocktailPartyGraph`, `isResRegular_cocktailPartyGraph`.
- **Spectral eigenbasis characterization**: `isResRegular_iff_neighbor_sum_eq`.

## Source correspondence

- `resreg.tex:226-229`: `IsWalkRegular.isResRegular`,
  `isWalkRegular_of_isRegularOfDegree_card_adjSpectrum_le_four`,
  `isResRegular_of_isRegularOfDegree_card_adjSpectrum_le_four`.
- `resreg.tex:231`: `IsDistanceRegularGraph.isWalkRegular`, `IsDistanceRegularGraph.isResRegular`,
  `IsDistanceRegular.isWalkRegular`, `IsDistanceRegular.isResRegular`.
- `resreg.tex:318-342`: `hermitianPseudoInverse_lapMatrix_cocktailPartyGraph`,
  `isResRegularOf_cocktailPartyGraph`, `isResRegular_cocktailPartyGraph`.
- `resreg.tex:344-362`: `isResRegular_iff_neighbor_sum_eq`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped Kronecker Matrix

section WalkRegularAndSpectrum

private lemma spectralProj_degree_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    ((G.adjMatrix ℝ).charpoly).roots.count (d : ℝ) = 1 ∧
      G.spectralProj (d : ℝ) = (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  have : Nonempty V := hG.nonempty
  have hirr : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
  let ones : V → ℝ := Function.const V 1
  have hones_pos : ∀ i : V, 0 < ones i := fun _ ↦ one_pos
  have hones_ne : ones ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, by simp [ones]⟩
  have heig : G.adjMatrix ℝ *ᵥ ones = (d : ℝ) • ones := by
    ext i
    rw [G.adjMatrix_mulVec_const_apply_of_regular hreg, Pi.smul_apply, smul_eq_mul]
    simp [ones]
  have hcount : ((G.adjMatrix ℝ).charpoly).roots.count (d : ℝ) = 1 := by
    rw [Polynomial.count_roots]
    exact hirr.rootMultiplicity_charpoly_eq_one hones_pos heig
  refine ⟨hcount, ?_⟩
  have hdot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by simp [dotProduct, ones]
  ext u v
  rw [G.spectralProj_apply_of_count_roots_eq_one hcount hones_ne heig u v, hdot, Matrix.smul_apply,
    allOnesMatrix_apply, smul_eq_mul, mul_one]
  simp [ones, div_eq_inv_mul]

/-- Every connected walk-regular graph is resistance regular (`resreg.tex:226`). -/
theorem IsWalkRegular.isResRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hw : G.IsWalkRegular) : IsResRegular G := by
  have : Nonempty V := hG.nonempty
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact (isResRegular_iff_all_eq G).mpr fun i j ↦ by rw [Subsingleton.elim i j]
  · obtain ⟨d, hreg⟩ := hw.exists_isRegularOfDegree
    obtain ⟨hcount, hEd⟩ := spectralProj_degree_of_connected hG hreg
    let S := ((G.adjMatrix ℝ).charpoly).roots.toFinset
    have hd_mem : (d : ℝ) ∈ S := by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount]
      exact zero_lt_one
    have hdeg : G.degMatrix ℝ = (d : ℝ) • (1 : Matrix V V ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [SimpleGraph.degMatrix, hreg i]
      · simp [SimpleGraph.degMatrix, hij]
    have hL_eq :
        G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V =
          ∑ θ ∈ S, (if θ = (d : ℝ) then (1 : ℝ) else (d : ℝ) - θ) • G.spectralProj θ := by
      have h1 : (d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ =
          ∑ θ ∈ S, ((d : ℝ) - θ) • G.spectralProj θ := by
        calc (d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
            = (d : ℝ) • ∑ θ ∈ S, G.spectralProj θ - ∑ θ ∈ S, θ • G.spectralProj θ := by
                rw [G.sum_spectralProj_eq_one, G.sum_smul_spectralProj_eq_adjMatrix]
          _ = ∑ θ ∈ S, ((d : ℝ) • G.spectralProj θ - θ • G.spectralProj θ) := by
                rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          _ = ∑ θ ∈ S, ((d : ℝ) - θ) • G.spectralProj θ :=
                Finset.sum_congr rfl fun θ _ ↦ (sub_smul (d : ℝ) θ (G.spectralProj θ)).symm
      rw [SimpleGraph.lapMatrix, hdeg, h1, ← hEd]
      rw [← Finset.add_sum_erase S (fun θ ↦ ((d : ℝ) - θ) • G.spectralProj θ) hd_mem]
      rw [← Finset.add_sum_erase S
        (fun θ ↦ (if θ = (d : ℝ) then (1 : ℝ) else (d : ℝ) - θ) • G.spectralProj θ) hd_mem]
      simp only [↓reduceIte, sub_self, zero_smul, zero_add, one_smul]
      rw [add_comm _ (G.spectralProj (d : ℝ))]
      congr 1
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      simp [Finset.ne_of_mem_erase hθ]
    let Y : Matrix V V ℝ :=
      ∑ θ ∈ S, (if θ = (d : ℝ) then (1 : ℝ) else ((d : ℝ) - θ)⁻¹) • G.spectralProj θ
    have hmul : (G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) * Y = 1 := by
      rw [hL_eq, Finset.sum_mul]
      have hrow : ∀ θ ∈ S,
          ((if θ = (d : ℝ) then (1 : ℝ) else (d : ℝ) - θ) • G.spectralProj θ) * Y =
            G.spectralProj θ := by
        intro θ hθ
        simp only [Y, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          G.spectralProj_mul_spectralProj]
        have hif : ∀ μ : ℝ,
            ((if μ = (d : ℝ) then (1 : ℝ) else ((d : ℝ) - μ)⁻¹) *
              (if θ = (d : ℝ) then (1 : ℝ) else (d : ℝ) - θ)) •
                (if θ = μ then G.spectralProj θ else 0) =
              if μ = θ then ((if θ = (d : ℝ) then (1 : ℝ) else ((d : ℝ) - θ)⁻¹) *
                (if θ = (d : ℝ) then (1 : ℝ) else (d : ℝ) - θ)) • G.spectralProj θ
              else 0 := fun μ ↦ by
          by_cases hμ : μ = θ
          · subst hμ; simp
          · simp [hμ, Ne.symm hμ]
        rw [Finset.sum_congr rfl fun μ _ ↦ hif μ]
        simp only [Finset.sum_ite_eq', hθ, ↓reduceIte]
        by_cases hθd : θ = (d : ℝ)
        · simp [hθd]
        · have hne : (d : ℝ) - θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθd)
          simp [hθd, inv_mul_cancel₀ hne]
      rw [Finset.sum_congr rfl hrow]
      exact G.sum_spectralProj_eq_one
    have hX_eq : shiftedLaplacianInv G = Y := by
      rw [shiftedLaplacianInv_def]
      exact Matrix.inv_eq_right_inv hmul
    refine (isResRegular_iff_shiftedLaplacianInv_diag_eq hG).mpr fun u v ↦ ?_
    rw [hX_eq]
    simp only [Y, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun θ _ ↦ by
      rw [(G.isWalkRegular_iff_spectralProj_diag_eq.mp hw) θ u v]

/-- Any connected regular graph with at most four distinct adjacency eigenvalues is walk-regular
(`resreg.tex:226`). -/
theorem isWalkRegular_of_isRegularOfDegree_card_adjSpectrum_le_four {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r)
    (hcard : ((G.adjMatrix ℝ).charpoly).roots.toFinset.card ≤ 4) : G.IsWalkRegular := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact isWalkRegular_of_subsingleton G
  · obtain ⟨hcount, hEd⟩ := spectralProj_degree_of_connected hG hreg
    let S := ((G.adjMatrix ℝ).charpoly).roots.toFinset
    have hr_mem : (r : ℝ) ∈ S := by
      rw [Multiset.mem_toFinset, ← Multiset.count_pos, hcount]
      exact zero_lt_one
    let T := S.erase (r : ℝ)
    have hT_card : T.card ≤ 3 := by
      have hScard : S.card ≤ 4 := hcard
      have hcer : T.card = S.card - 1 := Finset.card_erase_of_mem hr_mem
      omega
    rw [G.isWalkRegular_iff_spectralProj_diag_eq]
    intro θ u v
    by_cases hθS : θ ∈ S
    · by_cases hθr : θ = (r : ℝ)
      · subst hθr; simp [hEd]
      · have hθT : θ ∈ T := Finset.mem_erase.mpr ⟨hθr, hθS⟩
        let e : Fin T.card ≃ T := (Finset.equivFin T).symm
        let f : Fin T.card → ℝ := fun j ↦ (e j : ℝ)
        let w : Fin T.card → ℝ := fun j ↦ G.spectralProj (f j) u u - G.spectralProj (f j) v v
        have hf_inj : Function.Injective f := Subtype.coe_injective.comp e.injective
        have hpow_diag : ∀ m : Fin T.card,
            ((G.adjMatrix ℝ) ^ (m : ℕ)) u u = ((G.adjMatrix ℝ) ^ (m : ℕ)) v v := fun m ↦ by
          have hm : (m : ℕ) = 0 ∨ (m : ℕ) = 1 ∨ (m : ℕ) = 2 := by
            have := m.isLt; omega
          rcases hm with hm0 | hm1 | hm2
          · rw [hm0, pow_zero, Matrix.one_apply_eq, Matrix.one_apply_eq]
          · rw [hm1, pow_one]
            simp [SimpleGraph.adjMatrix_apply]
          · rw [hm2, sq, G.adjMatrix_mul_self_apply_self, G.adjMatrix_mul_self_apply_self,
              hreg u, hreg v]
        have hsum : ∀ m : Fin T.card, (∑ j : Fin T.card, w j * f j ^ (m : ℕ)) = 0 := by
          intro m
          have hT_eq : (∑ j : Fin T.card, w j * f j ^ (m : ℕ)) =
              ∑ μ ∈ T, (G.spectralProj μ u u - G.spectralProj μ v v) * μ ^ (m : ℕ) := by
            rw [← Finset.sum_coe_sort T
              (fun μ ↦ (G.spectralProj μ u u - G.spectralProj μ v v) * μ ^ (m : ℕ))]
            dsimp only [w, f]
            exact Equiv.sum_comp e (fun t : T ↦
              (G.spectralProj t.1 u u - G.spectralProj t.1 v v) * (t.1 : ℝ) ^ (m : ℕ))
          have hS_eq : (∑ μ ∈ T, (G.spectralProj μ u u - G.spectralProj μ v v) * μ ^ (m : ℕ)) =
              ∑ μ ∈ S, (G.spectralProj μ u u - G.spectralProj μ v v) * μ ^ (m : ℕ) := by
            dsimp only [T]
            rw [← Finset.add_sum_erase S
              (fun μ ↦ (G.spectralProj μ u u - G.spectralProj μ v v) * μ ^ (m : ℕ)) hr_mem]
            simp [hEd]
          have hS_pow :
              (∑ μ ∈ S, (G.spectralProj μ u u - G.spectralProj μ v v) * μ ^ (m : ℕ)) =
                ((G.adjMatrix ℝ) ^ (m : ℕ)) u u - ((G.adjMatrix ℝ) ^ (m : ℕ)) v v := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, mul_comm _ (_ ^ (m : ℕ))]
            have hu := congrArg (fun M : Matrix V V ℝ ↦ M u u)
              (G.sum_pow_smul_spectralProj_eq_adjMatrix_pow (m : ℕ))
            have hv := congrArg (fun M : Matrix V V ℝ ↦ M v v)
              (G.sum_pow_smul_spectralProj_eq_adjMatrix_pow (m : ℕ))
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hu hv
            rw [hu, hv]
          rw [hT_eq, hS_eq, hS_pow, hpow_diag m, sub_self]
        have hw0 : w = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hsum
        have hj0 := congrFun hw0 (e.symm ⟨θ, hθT⟩)
        simp only [Pi.zero_apply, w, f, Equiv.apply_symm_apply] at hj0
        exact sub_eq_zero.mp hj0
    · rw [G.spectralProj_eq_zero_of_notMem hθS, Matrix.zero_apply, Matrix.zero_apply]

/-- **Proposition (`resreg.tex:227-229`)**: any connected regular graph with at most four distinct
adjacency eigenvalues is resistance regular. -/
theorem isResRegular_of_isRegularOfDegree_card_adjSpectrum_le_four {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r)
    (hcard : ((G.adjMatrix ℝ).charpoly).roots.toFinset.card ≤ 4) : IsResRegular G :=
  IsWalkRegular.isResRegular hG
    (isWalkRegular_of_isRegularOfDegree_card_adjSpectrum_le_four hG hreg hcard)

private lemma isWalkRegular_of_connected_neighborSphereCount_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (hconst : ∀ j d : ℕ, ∃ p : ℕ, ∀ x y : V, G.dist x y = d →
      G.neighborSphereCount y x j = p) :
    G.IsWalkRegular := by
  classical
  have : Nonempty V := hconn.nonempty
  have hed_ne : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  let c : ℕ → ℕ → ℕ := fun j d ↦ (hconst j d).choose
  have hc : ∀ j d : ℕ, ∀ x y : V, G.dist x y = d → G.neighborSphereCount y x j = c j d :=
    fun j d x y hxy ↦ (hconst j d).choose_spec x y hxy
  let f : ℕ → ℕ → ℝ := Nat.rec (fun d ↦ if d = 0 then 1 else 0)
    (fun _ rec d ↦ ∑ j ∈ Finset.range (G.diam + 1), (c j d : ℝ) * rec j)
  have hf_pow : ∀ (ℓ : ℕ) (u v : V), ((G.adjMatrix ℝ) ^ ℓ) u v = f ℓ (G.dist u v) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro u v
      simp only [pow_zero, Matrix.one_apply, f]
      by_cases huv : u = v
      · subst huv; simp
      · have hdist : G.dist u v ≠ 0 := fun h ↦ huv (hconn.dist_eq_zero_iff.mp h)
        simp [huv, hdist]
    | succ ℓ ih =>
      intro u v
      rw [pow_succ', Matrix.mul_apply]
      have hterm : ∀ w : V, G.adjMatrix ℝ u w * ((G.adjMatrix ℝ) ^ ℓ) w v =
          if w ∈ G.neighborFinset u then f ℓ (G.dist v w) else 0 := fun w ↦ by
        simp only [SimpleGraph.adjMatrix_apply, mem_neighborFinset]
        by_cases hadj : G.Adj u w
        · simp [hadj, ih w v, dist_comm]
        · simp [hadj]
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hmaps : ∀ w ∈ G.neighborFinset u, G.dist v w ∈ Finset.range (G.diam + 1) :=
        fun w _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (SimpleGraph.dist_le_diam hed_ne))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun w ↦ f ℓ (G.dist v w))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfib : (G.neighborFinset u).filter (fun w ↦ G.dist v w = j) =
          G.neighborSphereFinset v u j := by
        ext w
        simp [mem_neighborFinset, hconn.mem_neighborSphereFinset_iff]
      have hcongr : ∑ w ∈ (G.neighborFinset u).filter (fun w ↦ G.dist v w = j), f ℓ (G.dist v w) =
          ∑ _w ∈ G.neighborSphereFinset v u j, f ℓ j := by
        rw [hfib]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [(hconn.mem_neighborSphereFinset_iff.mp hw).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        ← G.neighborSphereCount_eq_card_neighborSphereFinset v u j,
        hc j (G.dist u v) u v rfl]
  rw [G.isWalkRegular_iff_adjMatrix_real_pow_diag_eq]
  intro ℓ u v
  rw [hf_pow ℓ u u, hf_pow ℓ v v, SimpleGraph.dist_self, SimpleGraph.dist_self]

/-- **Distance-regular implies walk-regular (`resreg.tex:231`)**: every distance-regular graph
in the sense of `SimpleGraph.IsDistanceRegularGraph` is walk-regular. -/
theorem IsDistanceRegularGraph.isWalkRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegularGraph) : G.IsWalkRegular := by
  classical
  refine isWalkRegular_of_connected_neighborSphereCount_eq hG.connected fun j d ↦ ?_
  obtain ⟨p, hp⟩ := hG.exists_card_inter_distSphereFinset_eq 1 j d
  refine ⟨p, fun x y hxy ↦ ?_⟩
  have hed : G.edist x y = d := by rw [← (hG.connected x y).coe_dist_eq_edist, hxy]
  have heq : G.neighborSet x ∩ G.distSphere y j =
      ((G.distSphereFinset x 1 ∩ G.distSphereFinset y j : Finset V) : Set V) := by
    ext w
    simp [mem_distSphereFinset, mem_distSphere, edist_eq_one_iff_adj]
  rw [neighborSphereCount_def, heq, Set.ncard_coe_finset]
  exact hp x y hed

/-- **Distance-regular implies resistance regular (`resreg.tex:231`)**: every distance-regular
graph in the sense of `SimpleGraph.IsDistanceRegularGraph` is resistance regular. -/
theorem IsDistanceRegularGraph.isResRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegularGraph) : IsResRegular G :=
  IsWalkRegular.isResRegular hG.connected (IsDistanceRegularGraph.isWalkRegular hG)

/-- **Distance-regular implies walk-regular (`resreg.tex:231`)**: every distance-regular graph
`G.IsDistanceRegular k ρ arr` is walk-regular. -/
theorem IsDistanceRegular.isWalkRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) :
    G.IsWalkRegular := by
  classical
  refine isWalkRegular_of_connected_neighborSphereCount_eq hG.connected fun j d ↦ ?_
  refine ⟨if j = d + 1 then arr.bVal d else if j = d then arr.aVal k d
    else if 1 ≤ d ∧ j = d - 1 then arr.cVal d else 0, fun x y hxy ↦ ?_⟩
  have hyx : G.dist y x = d := by rw [dist_comm, hxy]
  by_cases h1 : j = d + 1
  · subst h1; simpa using hG.bVal_spec hyx
  · by_cases h2 : j = d
    · subst h2; simp [hG.aVal_spec hyx]
    · by_cases h3 : 1 ≤ d ∧ j = d - 1
      · rcases h3 with ⟨hd, rfl⟩
        have hne1 : d - 1 ≠ d + 1 := by omega
        have hne2 : d - 1 ≠ d := by omega
        simp [hne1, hne2, hd, hG.cVal_spec hd hyx]
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [G.neighborSphereCount_eq_card_neighborSphereFinset, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [hG.connected.mem_neighborSphereFinset_iff] at hw
        rcases hw.1.diff_dist_adj (u := y) with heq | heq | heq
        · rw [hw.2, hyx] at heq; exact h2 heq
        · rw [hw.2, hyx] at heq; exact h1 heq
        · rw [hw.2, hyx] at heq; exact h3 ⟨by omega, heq⟩

/-- **Distance-regular implies resistance regular (`resreg.tex:231`)**: every distance-regular
graph `G.IsDistanceRegular k ρ arr` is resistance regular. -/
theorem IsDistanceRegular.isResRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr) :
    IsResRegular G :=
  IsWalkRegular.isResRegular hG.connected (IsDistanceRegular.isWalkRegular hG)

end WalkRegularAndSpectrum

section CocktailPartyGraph

/-- Explicit Moore–Penrose pseudoinverse of `(cocktailPartyGraph p).lapMatrix ℝ` for `2 ≤ p`
(`resreg.tex:318-340`). -/
theorem hermitianPseudoInverse_lapMatrix_cocktailPartyGraph {p : ℕ} (hp : 2 ≤ p) :
    ((cocktailPartyGraph p).lapMatrix ℝ).hermitianPseudoInverse =
      -(4 * (p : ℝ) * ((p : ℝ) - 1))⁻¹ •
          ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ allOnesMatrix Bool) +
        (2 * (p : ℝ) - 2)⁻¹ • (1 : Matrix (Fin p × Bool) (Fin p × Bool) ℝ) -
        (4 * (p : ℝ) ^ 2)⁻¹ • allOnesMatrix (Fin p × Bool) := by
  let L := (cocktailPartyGraph p).lapMatrix ℝ
  let B : Matrix (Fin p × Bool) (Fin p × Bool) ℝ :=
    (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ allOnesMatrix Bool
  let J : Matrix (Fin p × Bool) (Fin p × Bool) ℝ := allOnesMatrix (Fin p × Bool)
  let q : ℝ := p
  have hq2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq_ne : q ≠ 0 := by change (p : ℝ) ≠ 0; linarith
  have hq1_ne : q - 1 ≠ 0 := by change (p : ℝ) - 1 ≠ 0; linarith
  have hL : L = (2 * (q - 1)) • (1 : Matrix (Fin p × Bool) (Fin p × Bool) ℝ) + B - J := by
    ext u v
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    simp only [L, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, degree_cocktailPartyGraph,
      cocktailPartyGraph_adj, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      B, Matrix.kronecker_apply, allOnesMatrix_apply, J, smul_eq_mul, mul_one]
    have hdeg_cast : ((2 * (p - 1) : ℕ) : ℝ) = 2 * (q - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_ofNat, Nat.cast_one]
    by_cases huv : (i, a) = (j, b)
    · obtain ⟨rfl, rfl⟩ := huv
      simp [hdeg_cast]
    · by_cases hij : i = j
      · simp [hij, hdeg_cast]
      · simp [huv, hij]
  have hJ_kron : J = allOnesMatrix (Fin p) ⊗ₖ allOnesMatrix Bool := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [J]
  have hBB : B * B = (2 : ℝ) • B := by
    change ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ allOnesMatrix Bool) *
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ allOnesMatrix Bool) =
      (2 : ℝ) • ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ allOnesMatrix Bool)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, allOnesMatrix_mul_allOnesMatrix,
      Fintype.card_bool, Nat.cast_ofNat, Matrix.kronecker_smul]
  have hBJ : B * J = (2 : ℝ) • J := by
    rw [hJ_kron]
    change ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ allOnesMatrix Bool) *
        (allOnesMatrix (Fin p) ⊗ₖ allOnesMatrix Bool) =
      (2 : ℝ) • (allOnesMatrix (Fin p) ⊗ₖ allOnesMatrix Bool)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, allOnesMatrix_mul_allOnesMatrix,
      Fintype.card_bool, Nat.cast_ofNat, Matrix.kronecker_smul]
  have hJB : J * B = (2 : ℝ) • J := by
    rw [hJ_kron]
    change (allOnesMatrix (Fin p) ⊗ₖ allOnesMatrix Bool) *
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ allOnesMatrix Bool) =
      (2 : ℝ) • (allOnesMatrix (Fin p) ⊗ₖ allOnesMatrix Bool)
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, allOnesMatrix_mul_allOnesMatrix,
      Fintype.card_bool, Nat.cast_ofNat, Matrix.kronecker_smul]
  have hJJ : J * J = (2 * q) • J := by
    change allOnesMatrix (Fin p × Bool) * allOnesMatrix (Fin p × Bool) =
      (2 * q) • allOnesMatrix (Fin p × Bool)
    rw [allOnesMatrix_mul_allOnesMatrix, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_ofNat, mul_comm q 2]
  let a : ℝ := -(4 * q * (q - 1))⁻¹
  let b : ℝ := (2 * q - 2)⁻¹
  let c : ℝ := -(4 * q ^ 2)⁻¹
  let X : Matrix (Fin p × Bool) (Fin p × Bool) ℝ := a • B + b • 1 + c • J
  have hX_def :
      X = -(4 * (p : ℝ) * ((p : ℝ) - 1))⁻¹ • B +
          (2 * (p : ℝ) - 2)⁻¹ • (1 : Matrix (Fin p × Bool) (Fin p × Bool) ℝ) -
          (4 * (p : ℝ) ^ 2)⁻¹ • J := by
    simp [X, a, b, c, q, sub_eq_add_neg]
  have hLX : L * X = 1 - (2 * q)⁻¹ • J := by
    rw [hL]
    have hexp :
        ((2 * (q - 1)) • (1 : Matrix (Fin p × Bool) (Fin p × Bool) ℝ) + B - J) *
            (a • B + b • 1 + c • J) =
          (2 * (q - 1) * b) • (1 : Matrix (Fin p × Bool) (Fin p × Bool) ℝ) +
            (2 * (q - 1) * a + b + 2 * a) • B +
            (2 * (q - 1) * c + 2 * c - b - 2 * a - 2 * q * c) • J := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hBB, hBJ, hJB, hJJ]
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hc1 : 2 * (q - 1) * b = 1 := by
      dsimp [b]; field_simp [hq1_ne]
    have hcB : 2 * (q - 1) * a + b + 2 * a = 0 := by
      dsimp [a, b]; field_simp [hq_ne, hq1_ne]; ring
    have hcJ : 2 * (q - 1) * c + 2 * c - b - 2 * a - 2 * q * c = -(2 * q)⁻¹ := by
      dsimp [a, b, c]; field_simp [hq_ne, hq1_ne]; ring
    rw [hexp, hc1, hcB, hcJ, one_smul, zero_smul, add_zero, sub_eq_add_neg, neg_smul]
  have hB_herm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      isHermitian_allOnesMatrix.eq]
  have hX_herm : X.IsHermitian :=
    ((hB_herm.smul (star_trivial a)).add
      (Matrix.isHermitian_one.smul (star_trivial b))).add
      (isHermitian_allOnesMatrix.smul (star_trivial c))
  have hL_herm : L.IsHermitian := (cocktailPartyGraph p).isHermitian_lapMatrix ℝ
  have hJ_herm : J.IsHermitian := isHermitian_allOnesMatrix
  have h1J_herm : (1 - (2 * q)⁻¹ • J).IsHermitian :=
    Matrix.isHermitian_one.sub (hJ_herm.smul (star_trivial (2 * q)⁻¹))
  have hXL : X * L = 1 - (2 * q)⁻¹ • J := by
    calc X * L = Xᴴ * Lᴴ := by rw [hX_herm.eq, hL_herm.eq]
      _ = (L * X)ᴴ := (Matrix.conjTranspose_mul L X).symm
      _ = (1 - (2 * q)⁻¹ • J)ᴴ := by rw [hLX]
      _ = 1 - (2 * q)⁻¹ • J := h1J_herm.eq
  have hJL : J * L = 0 := by
    have h0 := ((cocktailPartyGraph p).resistorNetwork 1).allOnes_mul_laplacianMatrix
    rwa [resistorNetwork_one_laplacianMatrix] at h0
  have hXJ : X * J = 0 := by
    have hexp : (a • B + b • (1 : Matrix (Fin p × Bool) (Fin p × Bool) ℝ) + c • J) * J =
        (2 * a + b + 2 * q * c) • J := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hBJ, hJJ, smul_smul]
      ext u v
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hcoeff : 2 * a + b + 2 * q * c = 0 := by
      dsimp [a, b, c]; field_simp [hq_ne, hq1_ne]; ring
    rw [show X = a • B + b • 1 + c • J from rfl, hexp, hcoeff, zero_smul]
  have h₁ : L * X * L = L := by
    rw [hLX, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJL, smul_zero, sub_zero]
  have h₂ : X * L * X = X := by
    rw [Matrix.mul_assoc, hLX, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hXJ, smul_zero,
      sub_zero]
  have h₃ : (L * X).IsHermitian := by rw [hLX]; exact h1J_herm
  have h₄ : (X * L).IsHermitian := by rw [hXL]; exact h1J_herm
  rw [← hX_def]
  exact (Matrix.eq_hermitianPseudoInverse_of_penrose hL_herm h₁ h₂ h₃ h₄).symm

/-- For `2 ≤ p`, `cocktailPartyGraph p` is `((2p^2 - 2p + 1) / (p(p - 1)))`-resistance regular
(`resreg.tex:318-342`). -/
theorem isResRegularOf_cocktailPartyGraph {p : ℕ} (hp : 2 ≤ p) :
    IsResRegularOf (cocktailPartyGraph p)
      ((2 * (p : ℝ) ^ 2 - 2 * p + 1) / (p * (p - 1))) := by
  have hconn := connected_cocktailPartyGraph hp
  have hq2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hdiag : ∀ u : Fin p × Bool,
      ((cocktailPartyGraph p).lapMatrix ℝ).hermitianPseudoInverse u u =
        (2 * (p : ℝ) ^ 2 - 2 * p + 1) / (4 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) := fun u ↦ by
    rw [hermitianPseudoInverse_lapMatrix_cocktailPartyGraph hp]
    rcases u with ⟨i, b⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, ↓reduceIte, allOnesMatrix_apply, mul_one, smul_eq_mul]
    field_simp [hp_ne, hp1_ne]
    ring
  rw [isResRegularOf_iff]
  intro i
  rw [resDegree_eq_card_mul_pinv_diag_add_trace hconn i, Matrix.trace]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul]
  field_simp [hp_ne, hp1_ne]
  ring

/-- **Proposition (`resreg.tex:318-320`)**: for `2 ≤ p`, the cocktail party graph
`cocktailPartyGraph p` is resistance regular. -/
theorem isResRegular_cocktailPartyGraph {p : ℕ} (hp : 2 ≤ p) :
    IsResRegular (cocktailPartyGraph p) := by
  rw [isResRegular_def]
  exact ⟨_, isResRegularOf_cocktailPartyGraph hp⟩

end CocktailPartyGraph

section SpectralCriterion

/-- **Theorem (`resreg.tex:344-362`)**: a connected nontrivial graph `G` with Laplacian eigenbasis
`B` is resistance regular if and only if
`(deg_G i)⁻¹ * (∑ v ∈ N(i), ∑ k < |V| - 1, γ_k⁻¹ s_{k,i} s_{k,v} + 1 - |V|⁻¹)` is constant
across all vertices `i`. -/
theorem isResRegular_iff_neighbor_sum_eq {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (B : OrderedLaplacianEigenbasis G) :
    IsResRegular G ↔
      ∀ i j : V,
        (G.degree i : ℝ)⁻¹ *
            ((∑ v ∈ G.neighborFinset i, ∑ k : Fin (Fintype.card V - 1),
              (B.γ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩)⁻¹ *
                B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ i *
                B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ v) +
              1 - (Fintype.card V : ℝ)⁻¹) =
          (G.degree j : ℝ)⁻¹ *
            ((∑ v ∈ G.neighborFinset j, ∑ k : Fin (Fintype.card V - 1),
              (B.γ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩)⁻¹ *
                B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ j *
                B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ v) +
              1 - (Fintype.card V : ℝ)⁻¹) := by
  have hdiag : ∀ i : V,
      (G.lapMatrix ℝ).hermitianPseudoInverse i i = (G.degree i : ℝ)⁻¹ *
        ((∑ v ∈ G.neighborFinset i, ∑ k : Fin (Fintype.card V - 1),
          (B.γ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩)⁻¹ *
            B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ i *
            B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ v) +
          1 - (Fintype.card V : ℝ)⁻¹) := by
    intro i
    have hmul := congrFun (congrFun (lapMatrix_mul_hermitianPseudoInverse hG) i) i
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      allOnesMatrix_apply, smul_eq_mul, mul_one] at hmul
    have hsymm : ∀ v : V,
        (G.lapMatrix ℝ).hermitianPseudoInverse v i =
          (G.lapMatrix ℝ).hermitianPseudoInverse i v := fun v ↦ by
      simpa using (Matrix.isHermitian_hermitianPseudoInverse (G.lapMatrix ℝ)).apply i v
    have hterm : ∀ v : V, G.lapMatrix ℝ i v * (G.lapMatrix ℝ).hermitianPseudoInverse v i =
        (if i = v then (G.degree i : ℝ) * (G.lapMatrix ℝ).hermitianPseudoInverse i v else 0) -
          (if G.Adj i v then (G.lapMatrix ℝ).hermitianPseudoInverse i v else 0) := fun v ↦ by
      rw [hsymm v, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
        Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
      by_cases hiv : i = v
      · subst hiv; simp
      · by_cases hadj : G.Adj i v <;> simp [hiv, hadj]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ] at hmul
    simp only [↓reduceIte, ← Finset.sum_filter] at hmul
    have hnf : Finset.univ.filter (fun v ↦ G.Adj i v) = G.neighborFinset i := by
      ext v; simp [mem_neighborFinset]
    rw [hnf] at hmul
    have hdeg_pos : 0 < G.degree i := hG.preconnected.degree_pos_of_nontrivial i
    have hdeg_ne : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg_pos.ne'
    have hmul' : (G.degree i : ℝ) * (G.lapMatrix ℝ).hermitianPseudoInverse i i =
        (∑ v ∈ G.neighborFinset i, (G.lapMatrix ℝ).hermitianPseudoInverse i v) +
          1 - (Fintype.card V : ℝ)⁻¹ := by
      linarith
    have hdiv := congrArg ((G.degree i : ℝ)⁻¹ * ·) hmul'
    rw [← mul_assoc, inv_mul_cancel₀ hdeg_ne, one_mul] at hdiv
    rw [hdiv]
    congr 2
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact hermitianPseudoInverse_lapMatrix_entry_eq_sum hG B i v
  rw [isResRegular_iff_pinv_diag_eq hG]
  simp_rw [hdiag]

end SpectralCriterion

end Papers.arxiv_2405_18177
