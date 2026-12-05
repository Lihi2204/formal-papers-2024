module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahagn Aslanyan, "Complex solutions of
   polynomial equations on the unit circle", arXiv:2409.12867, https://arxiv.org/abs/2409.12867v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12867.Defs

import Papers.arxiv_2409_12867.InvolutionOddDegree
import PaperLib.AlgebraicGeometry.Variety.AnalyticBranches
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Theorem 1.3 Sharpness, Literal Proposition 1.5, and Examples (`arXiv:2409.12867`)

This module formalizes:
1. **Literal and Zariski-closure corollaries for Proposition 1.5**
   (`proposition_1_5_part1_zariskiClosure`, `proposition_1_5_part2_literal_star`,
   `proposition_1_5_part2_literal_conj_inv`).
2. **Theorem 1.3 discrepancy counterexample** (`thm_1_3_unrepaired_counterexample`,
   `tori.tex:233-240`), demonstrating that if `U ∩ 𝕊₁^d ≠ ∅` is omitted from the equivalence in
   Theorem 1.3, the backward direction fails even for a nonempty `*`-invariant open domain
   `U = U* ⊆ (ℂˣ)^d` and an algebraic holomorphic map `F : U → ℂ^{n-d}` satisfying the functional
   equation everywhere on `U`.
3. **Section 1 introductory examples and bidirectional Fact 1.1 / 4-conjunct Fact 1.2**
   (`example_1_binomial_curve`, `example_1_line_z_add_w_eq_two`,
   `example_1_surface_xy_add_z_eq_two`, `fact_iharaSerreTate_reverse`, `fact_iharaSerreTate_iff`,
   `fact_maninMumford_zeroLocus`).
4. **Sections 2.2–2.5 examples and projection-fiber wrappers**
   (`zariskiDenseIn_univ_of_infinite_finOne`, `exists_dominantProj_of_complexDim`,
   `exists_zariskiClosed_fiber_ncard_eq_projDegree`, `example_2_5_parabola`,
   `example_2_10_parabola_monodromy`, `example_2_7_cubic_curve`).

All theorems in this module (including `fact_iharaSerreTate_iff` and
`fact_maninMumford_zeroLocus` via `MultiplicativeTorus.laurent_maninMumford`) use only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_12867

open PaperLib AlgebraicGeometry Filter Metric Set Topology

/-! ### 1. Literal Proposition 1.5 Corollaries and Theorem 1.3 Discrepancy Counterexample -/

section SharpnessAndLiteralCorollaries

private lemma isOpen_zariskiCompl_euclidean' {d : ℕ} {W : Set (Fin d → ℂ)}
    (hW : @IsClosed (Fin d → ℂ) (affineZariskiTopology ℂ (Fin d)) W) :
    IsOpen Wᶜ := by
  obtain ⟨I, rfl⟩ := isClosed_affineZariski_iff.1 hW
  have heq : MvPolynomial.zeroLocus ℂ I =
      ⋂ p ∈ I, {z : Fin d → ℂ | MvPolynomial.eval z p = 0} := by
    ext z
    simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_def]
  rw [heq, isOpen_compl_iff]
  exact isClosed_biInter fun p _ ↦ isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

/-- Zariski-closure form of Proposition 1.5 (Part 1): if `V ∩ 𝕊₁^n` is Zariski dense in an
algebraic variety `V ⊆ ℂ^n`, then `zariskiClosure (V*) = V` and
`zariskiClosure (V̄) = zariskiClosure (V⁻¹) = V̄`. -/
theorem proposition_1_5_part1_zariskiClosure {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV : IsAlgebraicVariety V) (hd : ZariskiDenseIn (V ∩ unitTorus n) V) :
    MvPolynomial.zariskiClosure ℂ (starSet V) = V ∧
      MvPolynomial.zariskiClosure ℂ (conjSet V) = MvPolynomial.zariskiClosure ℂ (invSet V) := by
  obtain ⟨hstar_eq, hconj_inv⟩ := proposition_1_5_part1 hV hd
  have hV_cl : MvPolynomial.zariskiClosure ℂ V = V :=
    isClosed_affineZariski_iff_zariskiClosure.1 (isAlgebraicVariety_def V ▸ hV)
  have hut_star : V ∩ unitTorus n ⊆ starSet V := by
    rw [hstar_eq]
    exact Set.inter_subset_inter_right V (unitTorus_subset_nonzeroTorus n)
  have hcl_star : MvPolynomial.zariskiClosure ℂ (starSet V) = V := by
    refine subset_antisymm ?_
      ((zariskiDenseIn_def (V ∩ unitTorus n) V ▸ hd).2.trans
        ((MvPolynomial.zariskiClosure ℂ).monotone hut_star))
    calc MvPolynomial.zariskiClosure ℂ (starSet V)
        = MvPolynomial.zariskiClosure ℂ (V ∩ nonzeroTorus n) := by rw [hstar_eq]
      _ ⊆ MvPolynomial.zariskiClosure ℂ V :=
          (MvPolynomial.zariskiClosure ℂ).monotone Set.inter_subset_left
      _ = V := hV_cl
  have hconj_cl : ∀ S : Set (Fin n → ℂ),
      MvPolynomial.zariskiClosure ℂ (conjSet S) = conjSet (MvPolynomial.zariskiClosure ℂ S) := by
    intro S
    ext z
    simp only [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff,
      MvPolynomial.mem_vanishingIdeal_iff, mem_conjSet_iff, MvPolynomial.aeval_eq_eval]
    constructor
    · intro hz p hp
      have hcp : ∀ w, conjTuple w ∈ S → MvPolynomial.eval w (conjMvPoly p) = 0 := fun w hw ↦ by
        rw [eval_conjMvPoly, hp (conjTuple w) hw, map_zero]
      have h0 := hz (conjMvPoly p) hcp
      rw [eval_conjMvPoly] at h0
      exact (map_eq_zero (starRingEnd ℂ)).1 h0
    · intro hz p hp
      have hcp : ∀ x ∈ S, MvPolynomial.eval x (conjMvPoly p) = 0 := fun x hx ↦ by
        rw [eval_conjMvPoly, hp (conjTuple x) (by rwa [conjTuple_conjTuple]), map_zero]
      have h0 := hz (conjMvPoly p) hcp
      rw [eval_conjMvPoly, conjTuple_conjTuple] at h0
      exact (map_eq_zero (starRingEnd ℂ)).1 h0
  refine ⟨hcl_star, ?_⟩
  rw [← hconj_inv, hconj_cl, hconj_cl]
  have hcl_nzt : MvPolynomial.zariskiClosure ℂ (V ∩ nonzeroTorus n) = V := by
    rw [← hstar_eq]
    exact hcl_star
  rw [hV_cl, hcl_nzt]

/-- Literal `V = V*` form of Proposition 1.5 (Part 2, `tori.tex:267-271`): since `starSet V ⊆
(ℂˣ)^n`, the literal equality `starSet V = V` automatically forces `V ⊆ (ℂˣ)^n` and hence
`(V ∩ (ℂˣ)^n).Nonempty` by irreducibility (`V ≠ ∅`). -/
theorem proposition_1_5_part2_literal_star {n d : ℕ} {V : Set (Fin n → ℂ)} {κ : Fin d → Fin n}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞)) (hdom : IsDominantProj V κ)
    (hstar_lit : starSet V = V) (hodd : Odd (projDegree V κ)) :
    ZariskiDenseIn (V ∩ unitTorus n) V := by
  have hsub : V ⊆ nonzeroTorus n := fun z hz ↦ (mem_starSet_iff.1 (hstar_lit.symm ▸ hz)).1
  have hinter : V ∩ nonzeroTorus n = V := Set.inter_eq_self_of_subset_left hsub
  refine proposition_1_5_part2 hV_closed hV_irr hV_dim hdom (hstar_lit.trans hinter.symm) ?_ hodd
  rw [hinter]
  exact @IsIrreducible.nonempty _ (affineZariskiTopology ℂ (Fin n)) _
    (isIrreducibleVariety_def V ▸ hV_irr)

/-- Literal `V̄ = V⁻¹` form of Proposition 1.5 (Part 2, `tori.tex:267-271`): `conjSet V = invSet V`
forces `V ⊆ (ℂˣ)^n` and implies `ZariskiDenseIn (V ∩ 𝕊₁^n) V` under odd projection degree. -/
theorem proposition_1_5_part2_literal_conj_inv {n d : ℕ} {V : Set (Fin n → ℂ)} {κ : Fin d → Fin n}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞)) (hdom : IsDominantProj V κ)
    (hconj_lit : conjSet V = invSet V) (hodd : Odd (projDegree V κ)) :
    ZariskiDenseIn (V ∩ unitTorus n) V := by
  have hsub : V ⊆ nonzeroTorus n := fun z hz ↦ by
    have hc : conjTuple z ∈ invSet V := hconj_lit ▸ (mem_conjSet_iff.2 (by simpa using hz))
    exact conjTuple_mem_nonzeroTorus_iff.1 (mem_invSet_iff.1 hc).1
  have hinter : V ∩ nonzeroTorus n = V := Set.inter_eq_self_of_subset_left hsub
  have hstar : starSet V = V ∩ nonzeroTorus n :=
    (conjSet_eq_invSet_iff_starSet_eq V).1 (by rw [hinter]; exact hconj_lit)
  refine proposition_1_5_part2 hV_closed hV_irr hV_dim hdom hstar ?_ hodd
  rw [hinter]
  exact @IsIrreducible.nonempty _ (affineZariskiTopology ℂ (Fin n)) _
    (isIrreducibleVariety_def V ▸ hV_irr)

/-- Discrepancy counterexample for Theorem 1.3 (`tori.tex:233-240, 418-425`): if `U ∩ 𝕊₁^d ≠ ∅` is
omitted from the backward direction of the equivalence in Theorem 1.3 (placed only in the post-hoc
"Moreover" sentence), there exist an irreducible curve `V ⊆ ℂ²` of dimension `d = 1` with dominant
first-coordinate projection, a nonempty `*`-invariant open set `U = U* ⊆ ℂˣ` (`U ∩ U* = U` and
`Ū ∩ U⁻¹ = Ū` both nonempty), and an algebraic holomorphic map `F : U → ℂ` whose graph lies in `V`
and satisfies `F(z) · F̄(z*) = 1` on `U ∩ U*` (equivalently `F̄(z) · F(z⁻¹) = 1` on `Ū ∩ U⁻¹`), yet
`V ∩ 𝕊₁² = ∅` and `V ∩ 𝕊₁²` is not Zariski dense in `V`. -/
theorem thm_1_3_unrepaired_counterexample :
    ∃ (V : Set (Fin 2 → ℂ)) (U : Set (Fin 1 → ℂ)) (F : (Fin 1 → ℂ) → (Fin (2 - 1) → ℂ)),
      IsAlgebraicVariety V ∧ IsIrreducibleVariety V ∧
      complexDim V = (1 : WithBot ℕ∞) ∧
      IsDominantProj V (Fin.castLE (by omega : 1 ≤ 2)) ∧
      IsOpen U ∧ U.Nonempty ∧ U ⊆ nonzeroTorus 1 ∧
      starSet U = U ∧ (U ∩ starSet U).Nonempty ∧ (conjSet U ∩ invSet U).Nonempty ∧
      AnalyticOnNhd ℂ F U ∧ IsAlgebraicMap F U ∧
      (∀ z ∈ U,
        (fun j : Fin 2 ↦
          (Fin.append z (F z)) (j.cast (Nat.add_sub_of_le (by omega : 1 ≤ 2)).symm)) ∈ V) ∧
      (∀ z ∈ U ∩ starSet U, ∀ l : Fin (2 - 1),
        F z l * starRingEnd ℂ (F (starTuple z) l) = 1) ∧
      (∀ z ∈ conjSet U ∩ invSet U, ∀ l : Fin (2 - 1),
        conjFn (fun w ↦ F w l) z * F (invTuple z) l = 1) ∧
      V ∩ unitTorus 2 = ∅ ∧ ¬ ZariskiDenseIn (V ∩ unitTorus 2) V := by
  classical
  let V : Set (Fin 2 → ℂ) := {z | z 0 * z 1 ^ 2 - (z 0 ^ 2 + 5 * z 0 + 1) * z 1 + z 0 = 0}
  obtain ⟨hV_cl, hV_irr, hV_dim, hdom0, hdeg0, hstarV, _, _, hut_emp, hnot_zd⟩ :=
    even_deg_star_invariant_empty_unitTorus_witness
  have hcast_eq : (Fin.castLE (by omega : 1 ≤ 2)) = (![0] : Fin 1 → Fin 2) := by
    ext i; fin_cases i; rfl
  have hdom : IsDominantProj V (Fin.castLE (by omega : 1 ≤ 2)) := hcast_eq.symm ▸ hdom0
  have hdeg : projDegree V (Fin.castLE (by omega : 1 ≤ 2)) = 2 := hcast_eq.symm ▸ hdeg0
  obtain ⟨W, hW_cl, hW_dim, hbr⟩ :=
    fact_algMaps_first (by omega : 1 ≤ 2) hV_cl hV_irr hV_dim hdom
  have hW_ne_univ : W ≠ Set.univ := by
    intro hu
    have hdu : complexDim (Set.univ : Set (Fin 1 → ℂ)) = 1 := by
      let _ : TopologicalSpace (Fin 1 → ℂ) := affineZariskiTopology ℂ (Fin 1)
      rw [complexDim_def, (Homeomorph.Set.univ (Fin 1 → ℂ)).isHomeomorph.topologicalKrullDim_eq,
        topologicalKrullDim_affineZariski_eq]
      simp
    rw [hu, hdu] at hW_dim
    exact lt_irrefl _ hW_dim
  let c₃ : Fin 1 → ℂ := fun _ ↦ 3
  have hex_c₀ : ∃ c₀ ∈ Metric.ball c₃ (1 / 2), c₀ ∉ W := by
    by_contra hall
    push Not at hall
    have hint : (interior W).Nonempty :=
      ⟨c₃, mem_interior.2 ⟨Metric.ball c₃ (1 / 2), hall, Metric.isOpen_ball,
        Metric.mem_ball_self (by norm_num)⟩⟩
    have hcl_u := MvPolynomial.zariskiClosure_eq_univ_of_nonempty_interior (k := ℂ) hint
    rw [isClosed_affineZariski_iff_zariskiClosure.1 hW_cl] at hcl_u
    exact hW_ne_univ hcl_u
  obtain ⟨c₀, hc₀_ball, hc₀_notW⟩ := hex_c₀
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.1 (isOpen_zariskiCompl_euclidean' hW_cl) c₀ hc₀_notW
  let r : ℝ := min r₀ (1 / 2)
  have hr_pos : 0 < r := lt_min hr₀_pos (by norm_num)
  let B : Set (Fin 1 → ℂ) := Metric.ball c₀ r
  have hB_norm : ∀ z ∈ B, 2 < ‖z 0‖ := fun z hz ↦ by
    have hd1 : ‖z 0 - c₀ 0‖ < 1 / 2 := by
      have hlt : dist z c₀ < r := Metric.mem_ball.1 hz
      have h0 : dist (z 0) (c₀ 0) < r := (dist_pi_lt_iff hr_pos).1 hlt 0
      rw [dist_eq_norm] at h0
      exact h0.trans_le (min_le_right _ _)
    have hd2 : ‖c₀ 0 - 3‖ < 1 / 2 := by
      have hlt : dist c₀ c₃ < 1 / 2 := Metric.mem_ball.1 hc₀_ball
      have h0 : dist (c₀ 0) (c₃ 0) < 1 / 2 :=
        (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).1 hlt 0
      simpa [c₃, dist_eq_norm] using h0
    have htri1 : ‖(3 : ℂ)‖ ≤ ‖z 0 - (z 0 - c₀ 0)‖ + ‖c₀ 0 - 3‖ := by
      have h3 : (3 : ℂ) = z 0 - (z 0 - c₀ 0) - (c₀ 0 - 3) := by ring
      conv_lhs => rw [h3]
      exact norm_sub_le _ _
    have htri2 : ‖z 0 - (z 0 - c₀ 0)‖ ≤ ‖z 0‖ + ‖z 0 - c₀ 0‖ := norm_sub_le _ _
    have h3_norm : ‖(3 : ℂ)‖ = 3 := by norm_num
    linarith
  have hB_nzt : B ⊆ nonzeroTorus 1 := fun z hz ↦
    mem_nonzeroTorus_iff.2 fun i ↦ by
      fin_cases i
      change z 0 ≠ 0
      exact norm_ne_zero_iff.1 (by linarith [hB_norm z hz])
  have hB_disj_star : Disjoint B (starSet B) := Set.disjoint_left.2 fun z hzB hzS ↦ by
    obtain ⟨_, hstB⟩ := mem_starSet_iff.1 hzS
    have hgt := hB_norm (starTuple z) hstB
    rw [starTuple_apply, norm_inv, Complex.norm_conj] at hgt
    have hz_gt := hB_norm z hzB
    have hz_pos : 0 < ‖z 0‖ := by linarith
    have h1 : 2 * ‖z 0‖ < ‖z 0‖⁻¹ * ‖z 0‖ := mul_lt_mul_of_pos_right hgt hz_pos
    rw [inv_mul_cancel₀ hz_pos.ne'] at h1
    linarith
  have hB_sc : SimplyConnectedSpace B :=
    ((convex_ball c₀ r).isSimplyConnected ⟨c₀, Metric.mem_ball_self hr_pos⟩).simplyConnectedSpace
  have hB_disjW : Disjoint B W :=
    Set.disjoint_left.2 fun z hzB hzW ↦ hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hzB) hzW
  obtain ⟨F_br, hF_alg, -, hF_fib⟩ := hbr B Metric.isOpen_ball hB_sc hB_disjW
  let k₀ : Fin (projDegree V (Fin.castLE (by omega : 1 ≤ 2))) := ⟨0, by omega⟩
  let f₀ : (Fin 1 → ℂ) → (Fin (2 - 1) → ℂ) := F_br k₀
  have hf₀_an : ∀ l : Fin (2 - 1), AnalyticOnNhd ℂ (fun w ↦ f₀ w l) B := fun l ↦
    (isAlgebraicHolomorphic_def (fun w ↦ F_br k₀ w l) B ▸
      (isAlgebraicMap_def (F_br k₀) B ▸ hF_alg k₀) l).1
  have hf₀_V : ∀ z ∈ B,
      (fun j : Fin 2 ↦
        (Fin.append z (f₀ z)) (j.cast (Nat.add_sub_of_le (by omega : 1 ≤ 2)).symm)) ∈ V :=
    fun z hzB ↦ (hF_fib z hzB (f₀ z)).2 ⟨k₀, rfl⟩
  have hf₀_nz : ∀ z ∈ B, ∀ l : Fin (2 - 1), f₀ z l ≠ 0 := fun z hzB l ↦ by
    have hl0 : l = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hl0
    intro h0
    have hv := hf₀_V z hzB
    change (Fin.append z (f₀ z) 0) * (Fin.append z (f₀ z) 1) ^ 2 -
      ((Fin.append z (f₀ z) 0) ^ 2 + 5 * (Fin.append z (f₀ z) 0) + 1) *
        (Fin.append z (f₀ z) 1) + (Fin.append z (f₀ z) 0) = 0 at hv
    have ha0 : Fin.append z (f₀ z) 0 = z 0 := Fin.append_left z (f₀ z) 0
    have ha1 : Fin.append z (f₀ z) 1 = f₀ z ⟨0, by omega⟩ :=
      Fin.append_right z (f₀ z) ⟨0, by omega⟩
    rw [ha0, ha1, h0] at hv
    have hz0 : z 0 = 0 := by linear_combination hv
    have hgt := hB_norm z hzB
    rw [hz0, norm_zero] at hgt
    linarith
  let U : Set (Fin 1 → ℂ) := B ∪ starSet B
  let G : (Fin 1 → ℂ) → (Fin (2 - 1) → ℂ) :=
    fun z l ↦ if z ∈ B then f₀ z l else (conjFn (fun u ↦ f₀ u l) (invTuple z))⁻¹
  have hU_open : IsOpen U := Metric.isOpen_ball.union (isOpen_starSet Metric.isOpen_ball)
  have hU_nzt : U ⊆ nonzeroTorus 1 :=
    Set.union_subset hB_nzt fun _ hz ↦ (mem_starSet_iff.1 hz).1
  have hU_star : starSet U = U := by
    ext z
    rw [mem_starSet_iff]
    constructor
    · rintro ⟨hz0, hst | hstS⟩
      · exact Or.inr (mem_starSet_iff.2 ⟨hz0, hst⟩)
      · obtain ⟨_, hst2⟩ := mem_starSet_iff.1 hstS
        rw [starTuple_starTuple] at hst2
        exact Or.inl hst2
    · rintro (hzB | hzS)
      · refine ⟨hB_nzt hzB,
          Or.inr (mem_starSet_iff.2 ⟨starTuple_mem_nonzeroTorus_iff.2 (hB_nzt hzB),
            by rwa [starTuple_starTuple]⟩)⟩
      · obtain ⟨hz0, hstB⟩ := mem_starSet_iff.1 hzS
        exact ⟨hz0, Or.inl hstB⟩
  have hG_an_coord : ∀ l : Fin (2 - 1), AnalyticOnNhd ℂ (fun z ↦ G z l) U := fun l z hzU ↦ by
    rcases hzU with hzB | hzS
    · have hev : (fun w ↦ G w l) =ᶠ[𝓝 z] fun w ↦ f₀ w l :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzB) fun w hw ↦ ite_eq_left hw
      exact ((hf₀_an l) z hzB).congr hev.symm
    · have hopenS : IsOpen (starSet B) := isOpen_starSet Metric.isOpen_ball
      have hev : (fun w ↦ G w l) =ᶠ[𝓝 z] fun w ↦ (conjFn (fun u ↦ f₀ u l) (invTuple w))⁻¹ :=
        Filter.eventually_of_mem (hopenS.mem_nhds hzS) fun w hw ↦
          ite_eq_right (Set.disjoint_right.1 hB_disj_star hw)
      obtain ⟨hz0, hstB⟩ := mem_starSet_iff.1 hzS
      have hinv_mem : invTuple z ∈ conjSet B := by
        rw [mem_conjSet_iff, ← starTuple_eq_conjTuple_invTuple]
        exact hstB
      have hconj_an := (analyticOnNhd_conjFn (hf₀_an l)) (invTuple z) hinv_mem
      have hcomp_an := hconj_an.comp (analyticOnNhd_invTuple 1 z hz0)
      have hnz : conjFn (fun u ↦ f₀ u l) (invTuple z) ≠ 0 := by
        rw [conjFn_apply, ← starTuple_eq_conjTuple_invTuple]
        exact (map_ne_zero (starRingEnd ℂ)).2 (hf₀_nz (starTuple z) hstB l)
      exact (hcomp_an.inv hnz).congr hev.symm
  have hG_an : AnalyticOnNhd ℂ G U := AnalyticOnNhd.pi hG_an_coord
  have hG_graph : ∀ z ∈ U,
      (fun j : Fin 2 ↦
        (Fin.append z (G z)) (j.cast (Nat.add_sub_of_le (by omega : 1 ≤ 2)).symm)) ∈ V := by
    intro z hzU
    rcases hzU with hzB | hzS
    · have hGz : G z = f₀ z := funext fun l ↦ ite_eq_left hzB
      rw [hGz]
      exact hf₀_V z hzB
    · obtain ⟨_, hstB⟩ := mem_starSet_iff.1 hzS
      have hGz : G z = fun l ↦ (starRingEnd ℂ (f₀ (starTuple z) l))⁻¹ := funext fun l ↦ by
        dsimp only [G]
        rw [ite_eq_right (Set.disjoint_right.1 hB_disj_star hzS), conjFn_apply,
          ← starTuple_eq_conjTuple_invTuple]
      let u := starTuple z
      let pt_u : Fin 2 → ℂ := fun j ↦
        (Fin.append u (f₀ u)) (j.cast (Nat.add_sub_of_le (by omega : 1 ≤ 2)).symm)
      have hpt_u_V : pt_u ∈ V := hf₀_V u hstB
      have hpt_u_nzt : pt_u ∈ nonzeroTorus 2 := by
        rw [mem_nonzeroTorus_iff]
        intro j; fin_cases j
        · exact mem_nonzeroTorus_iff.1 (hB_nzt hstB) 0
        · exact hf₀_nz u hstB ⟨0, by omega⟩
      have hst_mem : starTuple pt_u ∈ V := (hstarV ▸ mem_starSet_iff.2
        ⟨starTuple_mem_nonzeroTorus_iff.2 hpt_u_nzt, by rwa [starTuple_starTuple]⟩).1
      have hpt_eq : (fun j : Fin 2 ↦
          (Fin.append z (G z)) (j.cast (Nat.add_sub_of_le (by omega : 1 ≤ 2)).symm)) =
          starTuple pt_u := by
        ext j; fin_cases j
        · rw [Fin.zero_eta, starTuple_apply]
          have ha0 : Fin.append z (G z) 0 = z 0 := Fin.append_left z (G z) 0
          have hu0 : pt_u 0 = u 0 := Fin.append_left u (f₀ u) 0
          have hzz : z = starTuple u := (starTuple_starTuple z).symm
          change Fin.append z (G z) 0 = (starRingEnd ℂ (pt_u 0))⁻¹
          rw [ha0, hu0, hzz, starTuple_apply]
        · rw [Fin.mk_one, starTuple_apply]
          have ha1 : Fin.append z (G z) 1 = G z ⟨0, by omega⟩ :=
            Fin.append_right z (G z) ⟨0, by omega⟩
          have hu1 : pt_u 1 = f₀ u ⟨0, by omega⟩ :=
            Fin.append_right u (f₀ u) ⟨0, by omega⟩
          change Fin.append z (G z) 1 = (starRingEnd ℂ (pt_u 1))⁻¹
          rw [ha1, hu1, hGz]
      rwa [hpt_eq]
  have hG_alg : IsAlgebraicMap G U := by
    rw [isAlgebraicMap_def]
    intro l
    have hl0 : l = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hl0
    rw [isAlgebraicHolomorphic_def]
    refine ⟨hG_an_coord ⟨0, by omega⟩,
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
        (MvPolynomial.X 0 ^ 2 + 5 * MvPolynomial.X 0 + 1) * MvPolynomial.X 1 + MvPolynomial.X 0,
      ?_, fun z hzU ↦ ?_⟩
    · intro h0
      have hc := congrArg (MvPolynomial.eval (![(1 : ℂ), 1])) h0
      norm_num at hc
    · have hv := hG_graph z hzU
      change (Fin.append z (G z) 0) * (Fin.append z (G z) 1) ^ 2 -
        ((Fin.append z (G z) 0) ^ 2 + 5 * (Fin.append z (G z) 0) + 1) *
          (Fin.append z (G z) 1) + (Fin.append z (G z) 0) = 0 at hv
      have hsnoc : Fin.snoc z (G z ⟨0, by omega⟩) = Fin.append z (G z) := by
        ext j; fin_cases j <;> rfl
      rw [hsnoc]
      simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, MvPolynomial.eval_X]
        using hv
  have hG_feq : ∀ z ∈ U ∩ starSet U, ∀ l : Fin (2 - 1),
      G z l * starRingEnd ℂ (G (starTuple z) l) = 1 := fun z ⟨hzU, _⟩ l ↦ by
    rcases hzU with hzB | hzS
    · have hstS : starTuple z ∈ starSet B :=
        mem_starSet_iff.2 ⟨starTuple_mem_nonzeroTorus_iff.2 (hB_nzt hzB),
          by rwa [starTuple_starTuple]⟩
      have hGz : G z l = f₀ z l := ite_eq_left hzB
      have hGst : G (starTuple z) l = (starRingEnd ℂ (f₀ z l))⁻¹ := by
        dsimp only [G]
        rw [ite_eq_right (Set.disjoint_right.1 hB_disj_star hstS), conjFn_apply,
          ← starTuple_eq_conjTuple_invTuple, starTuple_starTuple]
      rw [hGz, hGst, map_inv₀, starRingEnd_self_apply]
      exact mul_inv_cancel₀ (hf₀_nz z hzB l)
    · obtain ⟨_, hstB⟩ := mem_starSet_iff.1 hzS
      have hGz : G z l = (starRingEnd ℂ (f₀ (starTuple z) l))⁻¹ := by
        dsimp only [G]
        rw [ite_eq_right (Set.disjoint_right.1 hB_disj_star hzS), conjFn_apply,
          ← starTuple_eq_conjTuple_invTuple]
      have hGst : G (starTuple z) l = f₀ (starTuple z) l := ite_eq_left hstB
      rw [hGz, hGst]
      exact inv_mul_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 (hf₀_nz (starTuple z) hstB l))
  have hc₀U : c₀ ∈ U := Or.inl (Metric.mem_ball_self hr_pos)
  refine ⟨V, U, G, hV_cl, hV_irr, hV_dim, hdom, hU_open, ⟨c₀, hc₀U⟩, hU_nzt, hU_star,
    ⟨c₀, hc₀U, hU_star.symm ▸ hc₀U⟩, ?_, hG_an, hG_alg, hG_graph, hG_feq, ?_, hut_emp, hnot_zd⟩
  · refine ⟨conjTuple c₀, mem_conjSet_iff.2 (by simpa using hc₀U), ?_⟩
    rw [mem_invSet_iff, ← starTuple_eq_invTuple_conjTuple]
    exact ⟨conjTuple_mem_nonzeroTorus_iff.2 (hU_nzt hc₀U),
      (mem_starSet_iff.1 (hU_star.symm ▸ hc₀U)).2⟩
  · intro z ⟨hz_conj, hz_inv⟩ l
    rw [mem_conjSet_iff] at hz_conj
    rw [mem_invSet_iff] at hz_inv
    have hst : starTuple (conjTuple z) = invTuple z := by
      rw [starTuple_eq_invTuple_conjTuple, conjTuple_conjTuple]
    have hmem : conjTuple z ∈ U ∩ starSet U :=
      ⟨hz_conj, mem_starSet_iff.2 ⟨hU_nzt hz_conj, hst ▸ hz_inv.2⟩⟩
    have hl := hG_feq (conjTuple z) hmem l
    rw [hst] at hl
    have h1 := congrArg (starRingEnd ℂ) hl
    rw [map_mul, starRingEnd_self_apply, map_one] at h1
    rwa [conjFn_apply]

end SharpnessAndLiteralCorollaries

/-! ### 2. Section 1 Examples and Bidirectional Fact 1.1 / 4-Conjunct Fact 1.2 -/

section SectionOneExamples

/-- Section 1 example (`tori.tex:190-191`): the binomial equation `z^2 w = 1` has infinitely many
solutions in roots of unity `μ_∞²` and in `𝕊₁²`, and its unit-torus locus is Zariski dense in
`V = {(z, w) ∈ ℂ² | z^2 w = 1}`. -/
theorem example_1_binomial_curve :
    let V : Set (Fin 2 → ℂ) := {p | p 0 ^ 2 * p 1 = 1}
    {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V}.Infinite ∧
      (V ∩ unitTorus 2).Infinite ∧ ZariskiDenseIn (V ∩ unitTorus 2) V := by
  intro V
  let γ : ℂ → (Fin 2 → ℂ) := fun ζ ↦ ![ζ, (ζ ^ 2)⁻¹]
  have hγ_inj : Function.Injective γ := fun z₁ z₂ h ↦ congrFun h 0
  have hγ_tors : γ '' {ζ : ℂ | MultiplicativeTorus.IsRootOfUnity ζ} ⊆
      {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V} := by
    rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · exact hζ
      · exact (hζ.zpow 2).inv
    · change ζ ^ 2 * (ζ ^ 2)⁻¹ = 1
      exact mul_inv_cancel₀ (pow_ne_zero 2 hζ.ne_zero)
  have htors_inf :
      {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V}.Infinite :=
    (MultiplicativeTorus.infinite_isRootOfUnity.image (hγ_inj.injOn)).mono hγ_tors
  have htors_sub_ut :
      {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V} ⊆
        V ∩ unitTorus 2 := by
    rintro p ⟨hp_rt, hpV⟩
    exact ⟨hpV, mem_unitTorus_iff.2 fun k ↦ mem_unitCircle_iff.2 (hp_rt k).norm_eq_one⟩
  refine ⟨htors_inf, htors_inf.mono htors_sub_ut, ?_⟩
  rw [zariskiDenseIn_iff]
  refine ⟨Set.inter_subset_left, fun g hg x hxV ↦ ?_⟩
  let M : ℕ := g.totalDegree
  let Q : Polynomial ℂ :=
    ∑ m ∈ g.support, Polynomial.C (g.coeff m) * Polynomial.X ^ (m 0 + 2 * (M - m 1))
  have hQ_eval : ∀ z : ℂ, z ≠ 0 →
      Q.eval z = z ^ (2 * M) * MvPolynomial.eval ![z, (z ^ 2)⁻¹] g := fun z hz0 ↦ by
    have hQ_sum : Q.eval z = ∑ m ∈ g.support,
        (Polynomial.C (g.coeff m) * Polynomial.X ^ (m 0 + 2 * (M - m 1))).eval z := by
      dsimp only [Q]
      rw [← Polynomial.coe_evalRingHom, map_sum]
    rw [hQ_sum, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : m 1 ≤ M := by
      have h1 : m 1 ≤ m.sum fun _ k ↦ k :=
        if hi : (1 : Fin 2) ∈ m.support then
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        else by simp [Finsupp.notMem_support_iff.1 hi]
      exact le_trans h1 (Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ k ↦ k) hm)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hpow : z ^ (m 0 + 2 * (M - m 1)) = z ^ (2 * M) * (z ^ m 0 * ((z ^ 2)⁻¹) ^ m 1) := by
      have hsub : z ^ (2 * (M - m 1)) = z ^ (2 * M) * ((z ^ 2)⁻¹) ^ m 1 := by
        rw [inv_pow, ← pow_mul, Nat.mul_sub_left_distrib,
          pow_sub₀ z hz0 (Nat.mul_le_mul_left 2 hm1)]
      rw [pow_add, hsub]
      ring
    rw [hpow]
    ring
  have hQ_roots : unitCircle ⊆ {z : ℂ | Q.IsRoot z} := fun z hz ↦ by
    have hz0 := ne_zero_of_mem_unitCircle hz
    change Q.eval z = 0
    rw [hQ_eval z hz0]
    have hmem : ![z, (z ^ 2)⁻¹] ∈ V ∩ unitTorus 2 := by
      refine ⟨mul_inv_cancel₀ (pow_ne_zero 2 hz0), mem_unitTorus_iff.2 fun k ↦ ?_⟩
      fin_cases k
      · exact hz
      · exact inv_mem_unitCircle (mem_unitCircle_iff.2 (by simp [mem_unitCircle_iff.1 hz]))
    rw [hg _ hmem, mul_zero]
  have hQ0 : Q = 0 :=
    Q.eq_zero_of_infinite_isRoot (infinite_unitCircle.mono hQ_roots)
  have hx_eq : x 0 ^ 2 * x 1 = 1 := hxV
  have hx0_ne : x 0 ≠ 0 := fun h0 ↦ by rw [h0] at hx_eq; norm_num at hx_eq
  have hx1_eq : x 1 = (x 0 ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hx_eq
  have hx_vec : x = ![x 0, (x 0 ^ 2)⁻¹] := by
    ext k; fin_cases k <;> simp [hx1_eq]
  have hQx0 : Q.eval (x 0) = 0 := by simp [hQ0]
  rw [hQ_eval (x 0) hx0_ne, ← hx_vec] at hQx0
  exact (mul_eq_zero.1 hQx0).resolve_left (pow_ne_zero _ hx0_ne)

private lemma eq_one_and_one_of_add_eq_two {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hsum : z + w = 2) : z = 1 ∧ w = 1 := by
  have hre_sum : z.re + w.re = 2 := by
    have h := congrArg Complex.re hsum
    simpa using h
  have hz_le : z.re ≤ 1 := hz ▸ Complex.re_le_norm z
  have hw_le : w.re ≤ 1 := hw ▸ Complex.re_le_norm w
  have hz_re : z.re = 1 := by linarith
  have hw_re : w.re = 1 := by linarith
  have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
    exact h
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [hw, one_pow, Complex.normSq_apply, ← sq, ← sq] at h
    exact h
  have hz_im : z.im = 0 := sq_eq_zero_iff.1 (by nlinarith)
  have hw_im : w.im = 0 := sq_eq_zero_iff.1 (by nlinarith)
  exact ⟨Complex.ext (by simp [hz_re]) (by simp [hz_im]),
    Complex.ext (by simp [hw_re]) (by simp [hw_im])⟩

/-- Section 1 example (`tori.tex:191-194`): `z + w = 2` has the unique solution `(1, 1)` on `𝕊₁²`
(and in roots of unity `μ_∞²`), which is not Zariski dense in `{z + w = 2}`. -/
theorem example_1_line_z_add_w_eq_two :
    let V : Set (Fin 2 → ℂ) := {p | p 0 + p 1 = 2}
    V ∩ unitTorus 2 = {![1, 1]} ∧
      {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V} = {![1, 1]} ∧
      ¬ ZariskiDenseIn (V ∩ unitTorus 2) V := by
  intro V
  have hut : V ∩ unitTorus 2 = {![1, 1]} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpV, hpT⟩
      obtain ⟨h0, h1⟩ := eq_one_and_one_of_add_eq_two
        (mem_unitCircle_iff.1 ((mem_unitTorus_iff.1 hpT) 0))
        (mem_unitCircle_iff.1 ((mem_unitTorus_iff.1 hpT) 1)) hpV
      ext k; fin_cases k <;> assumption
    · rintro rfl
      exact ⟨by norm_num [V], mem_unitTorus_iff.2 fun k ↦ by
        fin_cases k <;> exact one_mem_unitCircle⟩
  have htors :
      {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V} = {![1, 1]} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hprt, hpV⟩
      have hp_ut : p ∈ V ∩ unitTorus 2 :=
        ⟨hpV, mem_unitTorus_iff.2 fun k ↦ mem_unitCircle_iff.2 (hprt k).norm_eq_one⟩
      rwa [hut, Set.mem_singleton_iff] at hp_ut
    · rintro rfl
      exact ⟨fun k ↦ by fin_cases k <;> exact MultiplicativeTorus.isRootOfUnity_one,
        by norm_num [V]⟩
  refine ⟨hut, htors, fun hzd ↦ ?_⟩
  have hvan := (zariskiDenseIn_iff.1 hzd).2 (MvPolynomial.X 0 - 1)
    (fun p hp ↦ by rw [hut, Set.mem_singleton_iff] at hp; subst hp; simp)
    ![2, 0] (by norm_num [V])
  norm_num at hvan

/-- Section 1 example (`tori.tex:203-205`): on `𝕊₁³`, `x y + z = 2` reduces to `x y = 1 ∧ z = 1`,
yielding infinitely many solutions in `μ_∞³` and in `𝕊₁³` that are nevertheless not Zariski dense
in `V = {(x, y, z) ∈ ℂ³ | x y + z = 2}` (contained in `{z = 1}`). -/
theorem example_1_surface_xy_add_z_eq_two :
    let V : Set (Fin 3 → ℂ) := {p | p 0 * p 1 + p 2 = 2}
    (∀ p ∈ unitTorus 3, p ∈ V ↔ p 0 * p 1 = 1 ∧ p 2 = 1) ∧
      {p : Fin 3 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V}.Infinite ∧
      (V ∩ unitTorus 3).Infinite ∧ ¬ ZariskiDenseIn (V ∩ unitTorus 3) V := by
  intro V
  have hiff : ∀ p ∈ unitTorus 3, p ∈ V ↔ p 0 * p 1 = 1 ∧ p 2 = 1 := fun p hpT ↦ by
    have hp := mem_unitTorus_iff.1 hpT
    constructor
    · intro hpV
      exact eq_one_and_one_of_add_eq_two
        (mem_unitCircle_iff.1 (mul_mem_unitCircle (hp 0) (hp 1)))
        (mem_unitCircle_iff.1 (hp 2)) hpV
    · rintro ⟨h01, h2⟩
      change p 0 * p 1 + p 2 = 2
      rw [h01, h2]
      norm_num
  let γ : ℂ → (Fin 3 → ℂ) := fun ζ ↦ ![ζ, ζ⁻¹, 1]
  have hγ_inj : Function.Injective γ := fun z₁ z₂ h ↦ congrFun h 0
  have hγ_tors : γ '' {ζ : ℂ | MultiplicativeTorus.IsRootOfUnity ζ} ⊆
      {p : Fin 3 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V} := by
    rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨fun k ↦ ?_, ?_⟩
    · fin_cases k
      · exact hζ
      · exact hζ.inv
      · exact MultiplicativeTorus.isRootOfUnity_one
    · change ζ * ζ⁻¹ + 1 = 2
      rw [mul_inv_cancel₀ hζ.ne_zero]
      norm_num
  have htors_inf :
      {p : Fin 3 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V}.Infinite :=
    (MultiplicativeTorus.infinite_isRootOfUnity.image hγ_inj.injOn).mono hγ_tors
  have htors_sub :
      {p : Fin 3 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧ p ∈ V} ⊆
        V ∩ unitTorus 3 :=
    fun p ⟨hprt, hpV⟩ ↦ ⟨hpV, mem_unitTorus_iff.2 fun k ↦ mem_unitCircle_iff.2 (hprt k).norm_eq_one⟩
  refine ⟨hiff, htors_inf, htors_inf.mono htors_sub, fun hzd ↦ ?_⟩
  have hvan := (zariskiDenseIn_iff.1 hzd).2 (MvPolynomial.X 2 - 1)
    (fun p ⟨hpV, hpT⟩ ↦ by
      have hp2 := ((hiff p hpT).1 hpV).2
      simp [hp2])
    ![2, 1, 0] (by norm_num [V])
  norm_num at hvan

private lemma exists_isRootOfUnity_zpow_eq {ζ : ℂ} (hζ : MultiplicativeTorus.IsRootOfUnity ζ)
    {k : ℤ} (hk : k ≠ 0) :
    ∃ ω : ℂ, MultiplicativeTorus.IsRootOfUnity ω ∧ ω ^ k = ζ := by
  have ⟨N, hN_pos, hζN⟩ := hζ
  let ω : ℂ := Complex.exp (((Complex.arg ζ / (k : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω_pow : ω ^ k = ζ := by
    dsimp [ω]
    rw [← Complex.exp_int_mul]
    have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
    push_cast
    rw [← mul_assoc, div_eq_mul_inv, mul_comm (ζ.arg : ℂ) (k : ℂ)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hk0, one_mul]
    have hnorm1 : ‖ζ‖ = 1 := hζ.norm_eq_one
    have hid := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hnorm1, Complex.ofReal_one, one_mul] at hid
    exact hid
  refine ⟨ω, ⟨N * k.natAbs, Nat.mul_pos hN_pos (Int.natAbs_pos.2 hk), ?_⟩, hω_pow⟩
  rw [mul_comm N k.natAbs, pow_mul]
  by_cases hk0 : 0 ≤ k
  · have hkn : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
    have h1 : ω ^ k.natAbs = ζ := by rw [← zpow_natCast, hkn, hω_pow]
    rw [h1, hζN]
  · have hkn : (k.natAbs : ℤ) = -k := by omega
    have h1 : ω ^ k.natAbs = ζ⁻¹ := by rw [← zpow_natCast, hkn, zpow_neg, hω_pow]
    rw [h1, inv_pow, hζN, inv_one]

/-- Converse direction of Fact 1.1 (`tori.tex:200-202`, proved under standard Lean axioms): any
nonzero scalar multiple of a nontrivial root-of-unity binomial `clearedBinomial ![m, n] ζ` has
infinitely many root-of-unity zeros in `μ_∞²`. -/
theorem fact_iharaSerreTate_reverse {f : MvPolynomial (Fin 2) ℂ} {m n : ℤ} {ζ : ℂ} {c : ℂˣ}
    (hζ : MultiplicativeTorus.IsRootOfUnity ζ) (hmn : m ≠ 0 ∨ n ≠ 0)
    (hf : f = (c : ℂ) • MultiplicativeTorus.clearedBinomial ![m, n] ζ) :
    {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧
      MvPolynomial.eval p f = 0}.Infinite := by
  by_cases hn0 : n = 0
  · have hm0 : m ≠ 0 := hmn.resolve_right (not_not.2 hn0)
    obtain ⟨ω₀, hω₀, hω₀_pow⟩ := exists_isRootOfUnity_zpow_eq hζ hm0
    let g : ℂ → (Fin 2 → ℂ) := fun η ↦ ![ω₀, η]
    have hg_inj : Function.Injective g := fun _ _ h ↦ congrFun h 1
    refine (MultiplicativeTorus.infinite_isRootOfUnity.image hg_inj.injOn).mono ?_
    rintro _ ⟨η, hη, rfl⟩
    have hrt : ∀ k : Fin 2, MultiplicativeTorus.IsRootOfUnity (![ω₀, η] k) := fun k ↦ by
      fin_cases k <;> assumption
    refine ⟨hrt, ?_⟩
    rw [hf, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      mul_eq_zero]
    refine Or.inr ((MultiplicativeTorus.eval_clearedBinomial_eq_zero_iff
      (fun k ↦ (hrt k).ne_zero) ![m, n] ζ).2 ?_)
    simp [MultiplicativeTorus.laurentEval_def, Fin.prod_univ_two, hn0, hω₀_pow]
  · obtain ⟨ω₁, hω₁, hω₁_pow⟩ := exists_isRootOfUnity_zpow_eq hζ hn0
    let g : ℂ → (Fin 2 → ℂ) := fun η ↦ ![η ^ n, ω₁ * η⁻¹ ^ m]
    let R_set : Set ℂ := {η : ℂ | MultiplicativeTorus.IsRootOfUnity η}
    have hg_mem : Set.MapsTo g R_set
        {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧
          MvPolynomial.eval p f = 0} := by
      intro η hη
      have hrt : ∀ k : Fin 2, MultiplicativeTorus.IsRootOfUnity (g η k) := fun k ↦ by
        fin_cases k
        · exact hη.zpow n
        · exact hω₁.mul (hη.inv.zpow m)
      refine ⟨hrt, ?_⟩
      rw [hf, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
        mul_eq_zero]
      refine Or.inr ((MultiplicativeTorus.eval_clearedBinomial_eq_zero_iff
        (fun k ↦ (hrt k).ne_zero) ![m, n] ζ).2 ?_)
      dsimp only [g]
      simp only [MultiplicativeTorus.laurentEval_def, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [mul_zpow, ← zpow_mul, ← zpow_mul]
      have hcancel : η ^ (n * m) * (η⁻¹) ^ (m * n) = 1 := by
        rw [inv_zpow, ← zpow_neg, ← zpow_add₀ hη.ne_zero, show n * m + -(m * n) = 0 by ring,
          zpow_zero]
      calc η ^ (n * m) * (ω₁ ^ n * (η⁻¹) ^ (m * n))
          = ω₁ ^ n * (η ^ (n * m) * (η⁻¹) ^ (m * n)) := by ring
        _ = ζ := by rw [hcancel, mul_one, hω₁_pow]
    by_contra hnot_inf
    rw [Set.not_infinite] at hnot_inf
    have himg_fin : (g '' R_set).Finite := hnot_inf.subset hg_mem.image_subset
    have hfib_fin : ∀ y ∈ g '' R_set, (R_set ∩ g ⁻¹' {y}).Finite := by
      rintro _ ⟨η₀, _, rfl⟩
      let k_abs : ℕ := n.natAbs
      have hk_pos : 0 < k_abs := Int.natAbs_pos.2 hn0
      let u₀ : ℂ := if 0 ≤ n then η₀ ^ n else (η₀ ^ n)⁻¹
      let P : Polynomial ℂ := Polynomial.X ^ k_abs - Polynomial.C u₀
      have hP_ne : P ≠ 0 := fun h0 ↦ by
        have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff k_abs) h0
        have hC : (Polynomial.C u₀).coeff k_abs = 0 :=
          by rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h ↦ absurd h hk_pos.ne']
        simp [P, hC] at hc
      refine (Polynomial.finite_setOfPred_isRoot hP_ne).subset ?_
      rintro η ⟨_, heq⟩
      have h0 : η ^ n = η₀ ^ n := congrFun heq 0
      change P.eval η = 0
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]
      by_cases hnn : 0 ≤ n
      · have hn_eq : (k_abs : ℤ) = n := Int.natAbs_of_nonneg hnn
        rw [← zpow_natCast, hn_eq, h0]
        exact (ite_eq_left hnn).symm
      · have hn_eq : (k_abs : ℤ) = -n := by dsimp [k_abs]; omega
        rw [← zpow_natCast, hn_eq, zpow_neg, h0]
        exact (ite_eq_right hnn).symm
    have hcov : R_set ⊆ ⋃ y ∈ g '' R_set, R_set ∩ g ⁻¹' {y} :=
      fun η hη ↦ Set.mem_iUnion₂.2 ⟨g η, ⟨η, hη, rfl⟩, ⟨hη, rfl⟩⟩
    exact MultiplicativeTorus.infinite_isRootOfUnity ((himg_fin.biUnion hfib_fin).subset hcov)

/-- Bidirectional Fact 1.1 (`tori.tex:200-202`, `fact: Ihare-Serre-Tate`): an irreducible bivariate
polynomial `f ∈ ℂ[z, w]` has infinitely many root-of-unity zeros iff `f` is a nonzero scalar
multiple of `clearedBinomial ![m, n] ζ` for some root of unity `ζ` and `(m, n) ≠ (0, 0)`. -/
theorem fact_iharaSerreTate_iff {f : MvPolynomial (Fin 2) ℂ} (hf_irred : Irreducible f) :
    {p : Fin 2 → ℂ | (∀ k, MultiplicativeTorus.IsRootOfUnity (p k)) ∧
        MvPolynomial.eval p f = 0}.Infinite ↔
      ∃ (m n : ℤ) (ζ : ℂ) (c : ℂˣ),
        MultiplicativeTorus.IsRootOfUnity ζ ∧
          (m ≠ 0 ∨ n ≠ 0) ∧
          f = (c : ℂ) • MultiplicativeTorus.clearedBinomial ![m, n] ζ :=
  ⟨fact_iharaSerreTate hf_irred,
    fun ⟨_, _, _, _, hζ, hmn, hf⟩ ↦ fact_iharaSerreTate_reverse hζ hmn hf⟩

/-- Full 4-conjunct Fact 1.2 (`tori.tex:210-212`, `fact: Manin-Mumford`), including the explicit
defining-ideal equality `V = zeroLocus (span {clearedBinomial (a i) (ζ i)})`. -/
theorem fact_maninMumford_zeroLocus {n : ℕ} {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irred : IsIrreducibleVariety V)
    (hV_dense : ZariskiDenseIn (V ∩ {z | ∀ k, MultiplicativeTorus.IsRootOfUnity (z k)}) V) :
    ∃ (r : ℕ) (a : Fin r → (Fin n → ℤ)) (ζ : Fin r → ℂ),
      (∀ i, MultiplicativeTorus.IsRootOfUnity (ζ i)) ∧
        V ∩ nonzeroTorus n = MultiplicativeTorus.torusCoset (Fin n) a ζ ∧
        V = MvPolynomial.zariskiClosure ℂ (MultiplicativeTorus.torusCoset (Fin n) a ζ) ∧
        V = MvPolynomial.zeroLocus ℂ
          (Ideal.span (Set.range fun i ↦ MultiplicativeTorus.clearedBinomial (a i) (ζ i))) :=
by
  have hnzt : nonzeroTorus n = {z : Fin n → ℂ | ∀ k, z k ≠ 0} := by
    ext z; exact mem_nonzeroTorus_iff
  rw [hnzt]
  exact MultiplicativeTorus.laurent_maninMumford
    (isAlgebraicVariety_def V ▸ hV_closed)
    (isIrreducibleVariety_def V ▸ hV_irred)
    (zariskiDenseIn_def _ V ▸ hV_dense).2

end SectionOneExamples

/-! ### 3. Sections 2.2–2.5 Examples and Generic Fiber Wrappers -/

section SectionTwoExamples

/-- Section 2.2 example (`tori.tex:314`): any infinite subset `S ⊆ ℂ^1` is Zariski dense in
`ℂ^1`. -/
theorem zariskiDenseIn_univ_of_infinite_finOne {S : Set (Fin 1 → ℂ)} (hS : S.Infinite) :
    ZariskiDenseIn S Set.univ := by
  rw [zariskiDenseIn_iff]
  refine ⟨Set.subset_univ _, fun p hp x _ ↦ ?_⟩
  let S₀ : Set ℂ := (fun z : Fin 1 → ℂ ↦ z 0) '' S
  have hS₀_inf : S₀.Infinite := hS.image fun z₁ _ z₂ _ h0 ↦ funext fun i ↦ by fin_cases i; exact h0
  have hp0 : p = 0 := eval_eq_zero_of_pi_infinite (fun _ : Fin 1 ↦ hS₀_inf) p fun z hz ↦ by
    obtain ⟨w, hwS, hw0⟩ := hz 0 (Set.mem_univ 0)
    have hzw : z = w := funext fun i ↦ by fin_cases i; exact hw0.symm
    rw [hzw]
    exact hp w hwS
  simp [hp0]

/-- Section 2.4 (`tori.tex:365`): every irreducible algebraic variety `V ⊆ ℂ^n` of complex
dimension `d : ℕ` admits an injective dominant `d`-coordinate projection `κ : Fin d ↪ Fin n`. -/
theorem exists_dominantProj_of_complexDim {n d : ℕ} {V : Set (Fin n → ℂ)}
    (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞)) :
    ∃ κ : Fin d ↪ Fin n, IsDominantProj V κ := by
  obtain ⟨κ, hκ_inj, hdom⟩ := exists_injective_zariskiClosure_image_proj_eq_univ
    (isAlgebraicVariety_def V ▸ hV_closed) (isIrreducibleVariety_def V ▸ hV_irr)
    (complexDim_def V ▸ hV_dim)
  exact ⟨⟨κ, hκ_inj⟩, by simpa [isDominantProj_def, coordProj_def] using hdom⟩

/-- Section 2.4 (`tori.tex:367`): for a dominant `d`-coordinate projection `κ` on an irreducible
variety `V ⊆ ℂ^n` of complex dimension `d`, outside a proper algebraic subvariety `W ⊆ ℂ^d` of
complex dimension `< d`, every fiber `{x ∈ V | coordProj κ x = w}` is finite of exact cardinality
`projDegree V κ`. -/
theorem exists_zariskiClosed_fiber_ncard_eq_projDegree {n d : ℕ} {V : Set (Fin n → ℂ)}
    {κ : Fin d → Fin n} (hV_closed : IsAlgebraicVariety V) (hV_irr : IsIrreducibleVariety V)
    (hV_dim : complexDim V = (d : WithBot ℕ∞)) (hdom : IsDominantProj V κ) :
    ∃ W : Set (Fin d → ℂ),
      IsAlgebraicVariety W ∧ complexDim W < (d : WithBot ℕ∞) ∧
      ∀ w ∈ Wᶜ, {x ∈ V | coordProj κ x = w}.Finite ∧
        {x ∈ V | coordProj κ x = w}.ncard = projDegree V κ := by
  obtain ⟨W, hW_cl, hW_dim, hfib⟩ := exists_zariskiClosed_card_fiber_eq_affineProjDegree
    (isAlgebraicVariety_def V ▸ hV_closed) (isIrreducibleVariety_def V ▸ hV_irr)
    (complexDim_def V ▸ hV_dim) (by simpa [isDominantProj_def, coordProj_def] using hdom)
  refine ⟨W, isAlgebraicVariety_def W ▸ hW_cl, complexDim_def W ▸ hW_dim, fun w hw ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hfib w hw
  have heq : {x ∈ V | coordProj κ x = w} = {x ∈ V | (fun i ↦ x (κ i)) = w} := by
    ext x; simp [coordProj_def]
  rw [heq, projDegree_def, ← Nat.card_coe_set_eq]
  exact ⟨hfin, hcard⟩

private lemma exists_mem_compl_not_mem_finite {W F : Set (Fin 1 → ℂ)}
    (hW_cl : IsAlgebraicVariety W) (hW_dim : complexDim W < 1) (hF : F.Finite) :
    ∃ u ∈ Wᶜ, u ∉ F := by
  have hW_ne_univ : W ≠ Set.univ := by
    intro hu
    have hdu : complexDim (Set.univ : Set (Fin 1 → ℂ)) = 1 := by
      let _ : TopologicalSpace (Fin 1 → ℂ) := affineZariskiTopology ℂ (Fin 1)
      rw [complexDim_def, (Homeomorph.Set.univ (Fin 1 → ℂ)).isHomeomorph.topologicalKrullDim_eq,
        topologicalKrullDim_affineZariski_eq]
      simp
    rw [hu, hdu] at hW_dim
    exact lt_irrefl _ hW_dim
  obtain ⟨z₀, hz₀⟩ := Set.nonempty_compl.2 hW_ne_univ
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.1 (isOpen_zariskiCompl_euclidean' (isAlgebraicVariety_def W ▸ hW_cl)) z₀ hz₀
  have hball_inf : (Metric.ball z₀ r).Infinite := by
    let γ : ℝ → (Fin 1 → ℂ) := fun t _ ↦ z₀ 0 + (t : ℂ)
    have hγ_inj : Set.InjOn γ (Set.Ioo 0 r) := fun t₁ _ t₂ _ heq ↦
      Complex.ofReal_injective (add_left_cancel (congrFun heq 0))
    refine ((Set.Ioo_infinite hr_pos).image hγ_inj).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro i; fin_cases i
    dsimp [γ]
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  obtain ⟨u, huB, huF⟩ := (hball_inf.sdiff hF).nonempty
  exact ⟨u, hr_sub huB, huF⟩

private lemma two_roots_sq_eq {z : ℂ} (hz : z ≠ 0) :
    {w : ℂ | w ^ 2 = z}.Finite ∧ {w : ℂ | w ^ 2 = z}.ncard = 2 := by
  let w₀ : ℂ := Complex.exp (Complex.log z / 2)
  have hw₀_sq : w₀ ^ 2 = z := by
    dsimp [w₀]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]
  have hw₀_ne : w₀ ≠ -w₀ := fun heq ↦ by
    have h2 : (2 : ℂ) * w₀ = 0 := by linear_combination heq
    exact Complex.exp_ne_zero _ ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hset : {w : ℂ | w ^ 2 = z} = {w₀, -w₀} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← hw₀_sq, sq_eq_sq_iff_eq_or_eq_neg]
  rw [hset]
  exact ⟨(Set.finite_singleton (-w₀)).insert w₀, Set.ncard_pair hw₀_ne⟩

private lemma three_roots_cube_eq {u : ℂ} (hu : u ≠ 0) :
    {z : ℂ | z ^ 3 = u}.Finite ∧ {z : ℂ | z ^ 3 = u}.ncard = 3 := by
  let z₀ : ℂ := Complex.exp (Complex.log u / 3)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hz₀_cb : z₀ ^ 3 = u := by
    dsimp [z₀]
    rw [← Complex.exp_nat_mul]
    have h3 : ((3 : ℕ) : ℂ) * (Complex.log u / 3) = Complex.log u := by push_cast; ring
    rw [h3, Complex.exp_log hu]
  have hz₀_ne : z₀ ≠ 0 := Complex.exp_ne_zero _
  have hω_cb : ω ^ 3 = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have h3 : ((3 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [h3, Complex.exp_two_pi_mul_I]
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    have him : ω.im = 0 := by rw [h1, Complex.one_im]
    have hre_arg : 2 * ↑Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have him2 : ω.im = Real.sin (2 * Real.pi / 3) := by
      dsimp [ω]; rw [hre_arg, Complex.exp_ofReal_mul_I_im]
    have hsin_pos : 0 < Real.sin (2 * Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h2
    have h1 : ω = 1 := by
      calc ω = ω ^ 3 * (ω ^ 2)⁻¹ := by
            rw [pow_succ ω 2, mul_comm (ω ^ 2) ω, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero 2 (Complex.exp_ne_zero _)), mul_one]
        _ = 1 * 1⁻¹ := by rw [hω_cb, h2]
        _ = 1 := by norm_num
    exact hω_ne1 h1
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 hω_ne1)
    calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      _ = 0 := by rw [hω_cb, sub_self]
      _ = (ω - 1) * 0 := (mul_zero _).symm
  have hset : {z : ℂ | z ^ 3 = u} = {z₀, z₀ * ω, z₀ * ω ^ 2} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hfac : (z - z₀) * (z - z₀ * ω) * (z - z₀ * ω ^ 2) = 0 := by
        linear_combination hz - hz₀_cb - z₀ * z ^ 2 * hω_sum +
          z₀ ^ 2 * z * hω_sum + z₀ ^ 2 * z * hω_cb - z₀ ^ 3 * hω_cb
      rcases mul_eq_zero.1 hfac with h12 | h3
      · rcases mul_eq_zero.1 h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.1 h1)
        · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
      · exact Or.inr (Or.inr (sub_eq_zero.1 h3))
    · rintro (rfl | rfl | rfl)
      · exact hz₀_cb
      · rw [mul_pow, hz₀_cb, hω_cb, mul_one]
      · rw [mul_pow, hz₀_cb, ← pow_mul, mul_comm 2 3, pow_mul, hω_cb, one_pow, mul_one]
  rw [hset]
  have hne01 : z₀ ≠ z₀ * ω := fun h ↦ hω_ne1 (mul_left_cancel₀ hz₀_ne (by simpa using h.symm))
  have hne02 : z₀ ≠ z₀ * ω ^ 2 := fun h ↦ hω2_ne1 (mul_left_cancel₀ hz₀_ne (by simpa using h.symm))
  have hne12 : z₀ * ω ≠ z₀ * ω ^ 2 := fun h ↦ by
    have hω_ne0 : ω ≠ 0 := fun h0 ↦ by rw [h0] at hω_cb; norm_num at hω_cb
    have h1 : ω = ω ^ 2 := mul_left_cancel₀ hz₀_ne h
    have h2 : ω * 1 = ω * ω := by linear_combination h1
    exact hω_ne1 (mul_left_cancel₀ hω_ne0 h2).symm
  refine ⟨((Set.finite_singleton _).insert _).insert _, ?_⟩
  rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02]), Set.ncard_pair hne12]

private lemma isIrreducible_subtype_of_subset' {X : Type*} [TopologicalSpace X]
    {V L : Set X} (hLV : L ⊆ V) (hL : IsIrreducible L) :
    IsIrreducible (Subtype.val ⁻¹' L : Set {x // x ∈ V}) := by
  rcases hL with ⟨⟨x₀, hx₀⟩, hpre⟩
  refine ⟨⟨⟨x₀, hLV hx₀⟩, hx₀⟩,
    fun U₁ U₂ hU₁ hU₂ ⟨a₁, ha₁L, ha₁U⟩ ⟨a₂, ha₂L, ha₂U⟩ ↦ ?_⟩
  obtain ⟨O₁, hO₁, rfl⟩ := isOpen_induced_iff.1 hU₁
  obtain ⟨O₂, hO₂, rfl⟩ := isOpen_induced_iff.1 hU₂
  obtain ⟨x, hxL, hxO₁, hxO₂⟩ :=
    hpre O₁ O₂ hO₁ hO₂ ⟨a₁.1, ha₁L, ha₁U⟩ ⟨a₂.1, ha₂L, ha₂U⟩
  exact ⟨⟨x, hLV hxL⟩, hxL, hxO₁, hxO₂⟩

private noncomputable def bivariateEquiv' :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
      Fin 2 → Polynomial (Polynomial ℂ)))
    (Polynomial.eval₂AlgHom
      (Polynomial.aeval (MvPolynomial.X 0) : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
      (MvPolynomial.X 1) fun _ ↦ Commute.all _ _)
    (by
      apply Polynomial.algHom_ext'
      · apply Polynomial.algHom_ext; simp
      · change MvPolynomial.aeval _ (Polynomial.eval₂
          ((Polynomial.aeval (MvPolynomial.X 0) : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) :
            Polynomial ℂ →+* MvPolynomial (Fin 2) ℂ)
          (MvPolynomial.X 1) (Polynomial.X : Polynomial (Polynomial ℂ))) = Polynomial.X
        simp [Polynomial.eval₂_X])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

private lemma bivariateEquiv'_X_zero :
    bivariateEquiv' (MvPolynomial.X 0) = Polynomial.C Polynomial.X := by
  change MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
    Fin 2 → Polynomial (Polynomial ℂ)) (MvPolynomial.X 0) = _
  simp

private lemma bivariateEquiv'_X_one :
    bivariateEquiv' (MvPolynomial.X 1) = Polynomial.X := by
  change MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
    Fin 2 → Polynomial (Polynomial ℂ)) (MvPolynomial.X 1) = _
  simp

/-- Examples 2.5 and 2.10 (`tori.tex:371-383, 406-409`): for the complex parabola
`V = {(z, w) ∈ ℂ² | w^2 = z}`, `V` is an irreducible curve of complex dimension `1`, `pr_z` is
dominant of degree `2` (fiber size `2` for `z ≠ 0` and `1` at `z = 0`), `pr_w` is dominant of
degree `1` (fiber size `1` everywhere), and on the slit plane `{z | z 0 ∈ Complex.slitPlane}` the
two algebraic holomorphic branches `± exp(log(z 0) / 2)` parametrize `pr_z⁻¹(z)`. -/
theorem example_2_5_parabola :
    let V : Set (Fin 2 → ℂ) := {p | p 1 ^ 2 = p 0}
    let U_slit : Set (Fin 1 → ℂ) := {z | z 0 ∈ Complex.slitPlane}
    let bPos : (Fin 1 → ℂ) → ℂ := fun z ↦ Complex.exp (Complex.log (z 0) / 2)
    let bNeg : (Fin 1 → ℂ) → ℂ := fun z ↦ -Complex.exp (Complex.log (z 0) / 2)
    IsAlgebraicVariety V ∧ IsIrreducibleVariety V ∧ complexDim V = 1 ∧
      IsDominantProj V ![0] ∧ projDegree V ![0] = 2 ∧
      (∀ z : ℂ, {p ∈ V | p 0 = z}.ncard = if z = 0 then 1 else 2) ∧
      IsDominantProj V ![1] ∧ projDegree V ![1] = 1 ∧
      (∀ w : ℂ, {p ∈ V | p 1 = w}.ncard = 1) ∧
      IsOpen U_slit ∧ IsAlgebraicHolomorphic bPos U_slit ∧ IsAlgebraicHolomorphic bNeg U_slit ∧
      (∀ z ∈ U_slit, bPos z ≠ bNeg z ∧ {w : ℂ | ![z 0, w] ∈ V} = {bPos z, bNeg z}) := by
  intro V U_slit bPos bNeg
  let q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0
  have hV_zl : V = MvPolynomial.zeroLocus ℂ (Ideal.span {q}) := by
    ext p
    simp only [V, q, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton,
      MvPolynomial.aeval_eq_eval]
    exact ⟨fun hp r ⟨s, hs⟩ ↦ by rw [hs, map_mul, map_sub, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_X, hp, sub_self, zero_mul],
      fun hp ↦ sub_eq_zero.1 (by simpa [q] using hp q ⟨1, (mul_one q).symm⟩)⟩
  have hV_cl : IsAlgebraicVariety V := by
    rw [isAlgebraicVariety_def, hV_zl]; exact isClosed_affineZariski_zeroLocus _
  let param : (Fin 1 → ℂ) → (Fin 2 → ℂ) := fun t ↦ ![(t 0) ^ 2, t 0]
  have hV_range : V = Set.range param := by
    ext p
    simp only [V, param, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hp ↦ ⟨fun _ ↦ p 1, by ext i; fin_cases i <;> simp [hp]⟩,
      fun ⟨t, ht⟩ ↦ by subst ht; simp⟩
  have hV_irr : IsIrreducibleVariety V := by
    let _ : TopologicalSpace (Fin 1 → ℂ) := affineZariskiTopology ℂ (Fin 1)
    let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
    rw [isIrreducibleVariety_def, hV_range, ← Set.image_univ]
    have htop1 : ((⊤ : Submodule ℂ (Fin 1 → ℂ)) : Set (Fin 1 → ℂ)) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ trivial
    have huniv_irr : IsIrreducible (Set.univ : Set (Fin 1 → ℂ)) :=
      htop1 ▸ isIrreducible_affineZariski_submodule (⊤ : Submodule ℂ (Fin 1 → ℂ))
    let polyMap : Fin 2 → MvPolynomial (Fin 1) ℂ := ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0]
    have hparam_eq : param = fun t j ↦ MvPolynomial.aeval t (polyMap j) := by
      ext t j; fin_cases j <;> simp [param, polyMap]
    rw [hparam_eq]
    exact isIrreducible_affineZariski_image_poly polyMap huniv_irr
  have hdom0 : IsDominantProj V ![0] := by
    rw [isDominantProj_def]
    have hsurj : coordProj (![0] : Fin 1 → Fin 2) '' V = Set.univ := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      let w := Complex.exp (Complex.log (z 0) / 2)
      by_cases hz0 : z 0 = 0
      · exact ⟨![0, 0], by simp [V], funext fun i ↦ by fin_cases i; simp [coordProj_apply, hz0]⟩
      · refine ⟨![z 0, w], ?_, funext fun i ↦ by fin_cases i; simp [coordProj_apply]⟩
        change w ^ 2 = z 0
        dsimp [w]
        rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz0]
    rw [hsurj, MvPolynomial.zariskiClosure_apply, MvPolynomial.vanishingIdeal_univ,
      MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  have hdom1 : IsDominantProj V ![1] := by
    rw [isDominantProj_def]
    have hsurj : coordProj (![1] : Fin 1 → Fin 2) '' V = Set.univ := by
      ext w
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact ⟨![(w 0) ^ 2, w 0], by simp [V], funext fun i ↦ by fin_cases i; simp [coordProj_apply]⟩
    rw [hsurj, MvPolynomial.zariskiClosure_apply, MvPolynomial.vanishingIdeal_univ,
      MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  have hV_dim : complexDim V = 1 := by
    have hle1 : complexDim V ≤ 1 := by
      let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
      rw [complexDim_def, hV_range]
      let polyMap : Fin 2 → MvPolynomial (Fin 1) ℂ := ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0]
      have hparam_eq : Set.range param =
          (fun t j ↦ MvPolynomial.aeval t (polyMap j)) '' (Set.univ : Set (Fin 1 → ℂ)) := by
        rw [Set.image_univ]; ext p; simp only [Set.mem_range]; refine exists_congr fun t ↦ ?_
        constructor <;> (intro h; subst h; ext j; fin_cases j <;> simp [param, polyMap])
      rw [hparam_eq]
      have htop1' : ((⊤ : Submodule ℂ (Fin 1 → ℂ)) : Set (Fin 1 → ℂ)) = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ trivial
      have huniv_irr : @IsIrreducible (Fin 1 → ℂ) (affineZariskiTopology ℂ (Fin 1)) Set.univ :=
        htop1' ▸ isIrreducible_affineZariski_submodule (⊤ : Submodule ℂ (Fin 1 → ℂ))
      simpa using topologicalKrullDim_image_poly_le huniv_irr polyMap
    let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
    have _ : T1Space (Fin 2 → ℂ) := t1Space_affineZariski
    let p₀ : {x // x ∈ V} := ⟨![0, 0], by simp [V]⟩
    let p₁ : {x // x ∈ V} := ⟨![1, 1], by simp [V]⟩
    let C₀ : TopologicalSpace.IrreducibleCloseds {x // x ∈ V} :=
      ⟨{p₀}, isIrreducible_singleton, isClosed_singleton⟩
    have huniv_subV : (Subtype.val ⁻¹' V : Set {x // x ∈ V}) = Set.univ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
    let C₁ : TopologicalSpace.IrreducibleCloseds {x // x ∈ V} :=
      ⟨Set.univ, huniv_subV ▸ isIrreducible_subtype_of_subset' Subset.rfl
        (isIrreducibleVariety_def V ▸ hV_irr), isClosed_univ⟩
    have hlt_C : C₀ < C₁ := lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ by
      have hp1 : p₁ ∈ (C₀ : Set {x // x ∈ V}) := heq.symm ▸ Set.mem_univ p₁
      have h01 := congrArg (fun u : {x // x ∈ V} ↦ u.1 0) (Set.mem_singleton_iff.1 hp1)
      norm_num [p₀, p₁] at h01
    have hge1 : (1 : WithBot ℕ∞) ≤ complexDim V := by
      rw [complexDim_def, topologicalKrullDim]
      exact Order.le_krullDim_iff.2 ⟨⟨1, ![C₀, C₁], fun i ↦ by fin_cases i; exact hlt_C⟩, rfl⟩
    exact le_antisymm hle1 hge1
  have hfib0 : ∀ z : ℂ, {p ∈ V | p 0 = z}.ncard = if z = 0 then 1 else 2 := fun z ↦ by
    have himg : {p ∈ V | p 0 = z} = (fun w : ℂ ↦ ![z, w]) '' {w : ℂ | w ^ 2 = z} := by
      ext p; simp only [V, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨hp1, hp0⟩ ↦ ⟨p 1, hp0 ▸ hp1, by ext i; fin_cases i <;> simp [hp0]⟩,
        fun ⟨w, hw, hp⟩ ↦ by subst hp; exact ⟨hw, rfl⟩⟩
    rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrFun h 1)]
    by_cases hz : z = 0
    · subst hz
      have h0 : {w : ℂ | w ^ 2 = 0} = {0} := by ext w; simp
      rw [ite_eq_left rfl, h0, Set.ncard_singleton]
    · rw [ite_eq_right hz, (two_roots_sq_eq hz).2]
  have hfib1 : ∀ w : ℂ, {p ∈ V | p 1 = w}.ncard = 1 := fun w ↦ by
    have heq : {p ∈ V | p 1 = w} = {![w ^ 2, w]} := by
      ext p; simp only [V, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨hp1, hp2⟩ ↦ by ext i; fin_cases i <;> simp [← hp1, hp2],
        fun hp ↦ by subst hp; simp⟩
    rw [heq, Set.ncard_singleton]
  have hdeg0 : projDegree V ![0] = 2 := by
    obtain ⟨W, hW_cl, hW_dim, hW_fib⟩ :=
      exists_zariskiClosed_fiber_ncard_eq_projDegree hV_cl hV_irr hV_dim hdom0
    obtain ⟨u, huW, hu0⟩ :=
      exists_mem_compl_not_mem_finite hW_cl hW_dim (Set.finite_singleton (fun _ : Fin 1 ↦ (0 : ℂ)))
    have hu_ne0 : u 0 ≠ 0 := fun h0 ↦ hu0 (funext fun i ↦ by fin_cases i; exact h0)
    have hcard := (hW_fib u huW).2
    have hset : {x ∈ V | coordProj ![0] x = u} = {p ∈ V | p 0 = u 0} := by
      ext p; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ by simpa [coordProj_apply] using congrFun h 0,
        fun h ↦ funext fun i ↦ by fin_cases i; simpa [coordProj_apply] using h⟩
    rw [hset, hfib0 (u 0), ite_eq_right hu_ne0] at hcard
    exact hcard.symm
  have hdeg1 : projDegree V ![1] = 1 := by
    obtain ⟨W, hW_cl, hW_dim, hW_fib⟩ :=
      exists_zariskiClosed_fiber_ncard_eq_projDegree hV_cl hV_irr hV_dim hdom1
    obtain ⟨u, huW, _⟩ := exists_mem_compl_not_mem_finite hW_cl hW_dim Set.finite_empty
    have hcard := (hW_fib u huW).2
    have hset : {x ∈ V | coordProj ![1] x = u} = {p ∈ V | p 1 = u 0} := by
      ext p; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ by simpa [coordProj_apply] using congrFun h 0,
        fun h ↦ funext fun i ↦ by fin_cases i; simpa [coordProj_apply] using h⟩
    rw [hset, hfib1 (u 0)] at hcard
    exact hcard.symm
  have hU_open : IsOpen U_slit := Complex.isOpen_slitPlane.preimage (continuous_apply 0)
  have hbPos_an : AnalyticOnNhd ℂ bPos U_slit := fun z hz ↦ by
    have hpr : AnalyticAt ℂ (fun w : Fin 1 → ℂ ↦ w 0) z :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).analyticAt z
    exact AnalyticAt.cexp ((hpr.clog hz).div analyticAt_const two_ne_zero)
  have hbPos_sq : ∀ z ∈ U_slit, (bPos z) ^ 2 = z 0 := fun z hz ↦ by
    dsimp [bPos]
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  have hq_ne0 : q ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPolynomial.eval (![(1 : ℂ), 0])) h0
    norm_num [q] at hc
  have hbPos_alg : IsAlgebraicHolomorphic bPos U_slit := by
    rw [isAlgebraicHolomorphic_def]
    refine ⟨hbPos_an, q, hq_ne0, fun z hz ↦ ?_⟩
    have hsnoc : Fin.snoc z (bPos z) = ![z 0, bPos z] := by ext j; fin_cases j <;> rfl
    rw [hsnoc]
    simp [q, hbPos_sq z hz]
  have hbNeg_alg : IsAlgebraicHolomorphic bNeg U_slit := by
    rw [isAlgebraicHolomorphic_def]
    refine ⟨hbPos_an.neg, q, hq_ne0, fun z hz ↦ ?_⟩
    have hsnoc : Fin.snoc z (bNeg z) = ![z 0, bNeg z] := by ext j; fin_cases j <;> rfl
    rw [hsnoc]
    simp [q, bNeg, bPos, hbPos_sq z hz]
  refine ⟨hV_cl, hV_irr, hV_dim, hdom0, hdeg0, hfib0, hdom1, hdeg1, hfib1,
    hU_open, hbPos_alg, hbNeg_alg, fun z hz ↦ ⟨?_, ?_⟩⟩
  · intro heq
    have h2 : (2 : ℂ) * bPos z = 0 := by dsimp [bNeg] at heq; linear_combination heq
    exact Complex.exp_ne_zero _ ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
  · ext w
    simp only [V, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, bNeg]
    conv_lhs => rw [← hbPos_sq z hz]
    exact sq_eq_sq_iff_eq_or_eq_neg

/-- Example 2.10 (`tori.tex:406-409`): on the punctured plane `ℂˣ = nonzeroTorus 1` (which is open
and unramified for `pr_z` on `{w^2 = z}`, but not simply connected), there exists no continuous
square-root branch `f : (Fin 1 → ℂ) → ℂ` satisfying `(f z)^2 = z 0` on `nonzeroTorus 1`. -/
theorem example_2_10_parabola_monodromy :
    ¬ ∃ f : (Fin 1 → ℂ) → ℂ,
      ContinuousOn f (nonzeroTorus 1) ∧ ∀ z ∈ nonzeroTorus 1, (f z) ^ 2 = z 0 := by
  rintro ⟨f, hf_cont, hf_sq⟩
  refine not_exists_continuous_sq_eq_puncturedPlane ⟨fun u ↦ f (fun _ ↦ u.1), ?_, ?_⟩
  · have hmap : Set.MapsTo (fun u : {z : ℂ // z ≠ 0} ↦ (fun _ : Fin 1 ↦ u.1))
        Set.univ (nonzeroTorus 1) :=
      fun u _ ↦ mem_nonzeroTorus_iff.2 fun _ ↦ u.2
    have hpi : Continuous (fun u : {z : ℂ // z ≠ 0} ↦ (fun _ : Fin 1 ↦ u.1)) :=
      continuous_pi fun _ ↦ continuous_subtype_val
    exact hf_cont.comp_continuous hpi fun u ↦ hmap (Set.mem_univ u)
  · intro u
    exact hf_sq (fun _ ↦ u.1) (mem_nonzeroTorus_iff.2 fun _ ↦ u.2)

/-- Example 2.7 (`tori.tex:391-394`): for the cubic curve `C = {(z, w) ∈ ℂ² | w^2 = z^3 - 1}`,
`C` is an irreducible algebraic curve of complex dimension `1`, `pr_z` is dominant of degree `2`
with exceptional set `{z ∈ ℂ | z^3 = 1}` of cardinality `3` (where fiber cardinality is `1`, vs
`2` outside), and `pr_w` is dominant of degree `3` with exceptional set `{i, -i}` of cardinality
`2` (where fiber cardinality is `1`, vs `3` outside). -/
theorem example_2_7_cubic_curve :
    let C : Set (Fin 2 → ℂ) := {p | p 1 ^ 2 = p 0 ^ 3 - 1}
    IsAlgebraicVariety C ∧ IsIrreducibleVariety C ∧ complexDim C = 1 ∧
      IsDominantProj C ![0] ∧ projDegree C ![0] = 2 ∧
      {z : ℂ | z ^ 3 = 1}.ncard = 3 ∧
      (∀ z : ℂ, {p ∈ C | p 0 = z}.ncard = if z ^ 3 = 1 then 1 else 2) ∧
      IsDominantProj C ![1] ∧ projDegree C ![1] = 3 ∧
      ({Complex.I, -Complex.I} : Set ℂ).ncard = 2 ∧
      (∀ w : ℂ, {p ∈ C | p 1 = w}.ncard = if w = Complex.I ∨ w = -Complex.I then 1 else 3) := by
  intro C
  let q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 - 1)
  have hq_ne0 : q ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPolynomial.eval (![(0 : ℂ), 0])) h0
    norm_num [q] at hc
  have hC_zl : C = MvPolynomial.zeroLocus ℂ (Ideal.span {q}) := by
    ext p
    simp only [C, q, Set.mem_ofPred_eq, MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton,
      MvPolynomial.aeval_eq_eval]
    exact ⟨fun hp r ⟨s, hs⟩ ↦ by
        rw [hs, map_mul, map_sub, map_sub, map_pow, map_pow, map_one, MvPolynomial.eval_X,
          MvPolynomial.eval_X, hp, sub_self, zero_mul],
      fun hp ↦ sub_eq_zero.1 (by simpa [q] using hp q ⟨1, (mul_one q).symm⟩)⟩
  have hC_cl : IsAlgebraicVariety C := by
    rw [isAlgebraicVariety_def, hC_zl]; exact isClosed_affineZariski_zeroLocus _
  have hbi_q : bivariateEquiv' q = Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - 1) := by
    simp only [q, map_sub, map_pow, map_one, bivariateEquiv'_X_one, bivariateEquiv'_X_zero]
  have hP_monic : (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - 1 : Polynomial ℂ)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have hbi_irr : Irreducible (bivariateEquiv' q) := by
    rw [hbi_q]
    let Q := (Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3 - 1 : Polynomial ℂ))
    have hQ_deg : Q.natDegree = 2 :=
      Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (Polynomial.X ^ 3 - 1 : Polynomial ℂ))
    have hQ_nu : ¬ IsUnit Q := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    refine ⟨hQ_nu, fun U V hUV ↦ ?_⟩
    have hQ_ne : Q ≠ 0 := hP_monic.ne_zero
    have hU0 : U ≠ 0 := fun h0 ↦ hQ_ne (by dsimp only [Q]; rw [hUV, h0, zero_mul])
    have hV0 : V ≠ 0 := fun h0 ↦ hQ_ne (by dsimp only [Q]; rw [hUV, h0, mul_zero])
    have hsum := Polynomial.natDegree_mul hU0 hV0
    rw [← hUV, hQ_deg] at hsum
    have hlead : U.leadingCoeff * V.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hUV]; exact hP_monic.leadingCoeff
    rcases (by omega : U.natDegree = 0 ∨ V.natDegree = 0 ∨ (U.natDegree = 1 ∧ V.natDegree = 1)) with
      hdU | hdV | ⟨hdU1, hdV1⟩
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdU]
      have hl0 : U.coeff 0 * V.leadingCoeff = 1 := by
        rwa [Polynomial.leadingCoeff, hdU] at hlead
      have hu : IsUnit (U.coeff 0) :=
        ⟨⟨U.coeff 0, V.leadingCoeff, hl0, by rw [mul_comm, hl0]⟩, rfl⟩
      exact hu.map Polynomial.C
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdV]
      have hl0 : U.leadingCoeff * V.coeff 0 = 1 := by
        simpa only [Polynomial.leadingCoeff, hdV] using hlead
      have hv : IsUnit (V.coeff 0) :=
        ⟨⟨V.coeff 0, U.leadingCoeff, by rw [mul_comm, hl0], hl0⟩, rfl⟩
      exact hv.map Polynomial.C
    · exfalso
      have hU_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (p := U) hdU1.le
      have hV_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (p := V) hdV1.le
      have hprod : Q = Polynomial.C (U.coeff 1 * V.coeff 1) * Polynomial.X ^ 2 +
          Polynomial.C (U.coeff 1 * V.coeff 0 + U.coeff 0 * V.coeff 1) * Polynomial.X +
          Polynomial.C (U.coeff 0 * V.coeff 0) := by
        calc Q = U * V := hUV
          _ = (Polynomial.C (U.coeff 1) * Polynomial.X + Polynomial.C (U.coeff 0)) *
                (Polynomial.C (V.coeff 1) * Polynomial.X + Polynomial.C (V.coeff 0)) := by
              rw [← hU_eq, ← hV_eq]
          _ = _ := by simp only [map_mul, map_add]; ring
      have hc2 : U.coeff 1 * V.coeff 1 = 1 := by
        have h := congrArg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 2) hprod
        dsimp only [Q] at h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
        simpa using h.symm
      have hc1 : U.coeff 1 * V.coeff 0 + U.coeff 0 * V.coeff 1 = 0 := by
        have h := congrArg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 1) hprod
        dsimp only [Q] at h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
        simpa using h.symm
      have hc0 : U.coeff 0 * V.coeff 0 = -(Polynomial.X ^ 3 - 1) := by
        have h := congrArg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 0) hprod
        dsimp only [Q] at h
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at h
        simpa using h.symm
      have hsq : (U.coeff 1 * V.coeff 0) ^ 2 = Polynomial.X ^ 3 - 1 := by
        calc (U.coeff 1 * V.coeff 0) ^ 2
            = -(U.coeff 1 * V.coeff 1) * (U.coeff 0 * V.coeff 0) +
                (U.coeff 1 * V.coeff 0) * (U.coeff 1 * V.coeff 0 + U.coeff 0 * V.coeff 1) := by
              ring
          _ = Polynomial.X ^ 3 - 1 := by rw [hc2, hc0, hc1]; ring
      obtain ⟨f, hf_def⟩ : ∃ f : Polynomial ℂ, f = U.coeff 1 * V.coeff 0 := ⟨_, rfl⟩
      rw [← hf_def] at hsq
      have hf1 : f.eval 1 = 0 := sq_eq_zero_iff.1 (by
        have h := congrArg (Polynomial.eval (1 : ℂ)) hsq
        simpa [Polynomial.eval_pow] using h)
      have hdf := congrArg (fun g : Polynomial ℂ ↦ (Polynomial.derivative g).eval 1) hsq
      have hdf_lhs : (Polynomial.derivative (f ^ 2)).eval 1 = 0 := by
        rw [sq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_mul, hf1, zero_mul, mul_zero, add_zero]
      have hdf_rhs : (Polynomial.derivative (Polynomial.X ^ 3 - 1 : Polynomial ℂ)).eval 1 = 3 := by
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
          sub_zero]
        norm_num
      rw [hdf_lhs, hdf_rhs] at hdf
      norm_num at hdf
  have hq_prime : Prime q :=
    (MulEquiv.prime_iff bivariateEquiv'.toMulEquiv).1
      (UniqueFactorizationMonoid.irreducible_iff_prime.1 hbi_irr)
  have hI_prime : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq_ne0).2 hq_prime
  have hC_irr : IsIrreducibleVariety C := by
    rw [isIrreducibleVariety_def, hC_zl]
    exact isIrreducible_affineZariski_of_zeroLocus_isPrime hI_prime
      (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _)
  have hC_dim : complexDim C = 1 := by
    have hlt2 : complexDim C < (2 : WithBot ℕ∞) := by
      rw [complexDim_def, hC_zl]
      exact topologicalKrullDim_zeroLocus_singleton_lt hq_ne0
    let _ : TopologicalSpace (Fin 2 → ℂ) := affineZariskiTopology ℂ (Fin 2)
    have _ : T1Space (Fin 2 → ℂ) := t1Space_affineZariski
    let p₀ : {x // x ∈ C} := ⟨![1, 0], by norm_num [C]⟩
    let p₁ : {x // x ∈ C} := ⟨![0, Complex.I], by simp [C]⟩
    let D₀ : TopologicalSpace.IrreducibleCloseds {x // x ∈ C} :=
      ⟨{p₀}, isIrreducible_singleton, isClosed_singleton⟩
    have huniv_subC : (Subtype.val ⁻¹' C : Set {x // x ∈ C}) = Set.univ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
    let D₁ : TopologicalSpace.IrreducibleCloseds {x // x ∈ C} :=
      ⟨Set.univ, huniv_subC ▸ isIrreducible_subtype_of_subset' Subset.rfl
        (isIrreducibleVariety_def C ▸ hC_irr), isClosed_univ⟩
    have hlt_D : D₀ < D₁ := lt_of_le_of_ne (Set.subset_univ _) fun heq ↦ by
      have hp1 : p₁ ∈ (D₀ : Set {x // x ∈ C}) := heq.symm ▸ Set.mem_univ p₁
      have h01 := congrArg (fun u : {x // x ∈ C} ↦ u.1 0) (Set.mem_singleton_iff.1 hp1)
      norm_num [p₀, p₁] at h01
    have hge1 : (1 : WithBot ℕ∞) ≤ complexDim C := by
      rw [complexDim_def, topologicalKrullDim]
      exact Order.le_krullDim_iff.2 ⟨⟨1, ![D₀, D₁], fun i ↦ by fin_cases i; exact hlt_D⟩, rfl⟩
    obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 (fun hb : complexDim C = ⊥ ↦ by
      rw [hb] at hge1; exact not_le_of_gt (WithBot.bot_lt_coe (1 : ℕ∞)) hge1)
    rw [← ha] at hlt2 hge1 ⊢
    have hatop : a ≠ ⊤ := fun ht ↦ by
      rw [ht] at hlt2; exact not_lt_of_ge (le_top : (2 : ℕ∞) ≤ ⊤) (WithBot.coe_lt_coe.1 hlt2)
    obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hatop
    have hm1 : 1 ≤ m := ENat.natCast_le_natCast.1 (WithBot.coe_le_coe.1 hge1)
    have hm2 : m < 2 := ENat.natCast_lt_natCast.1 (WithBot.coe_lt_coe.1 hlt2)
    have hm_eq : m = 1 := by omega
    subst hm_eq; rfl
  have hdom0 : IsDominantProj C ![0] := by
    rw [isDominantProj_def]
    have hsurj : coordProj (![0] : Fin 1 → Fin 2) '' C = Set.univ := by
      ext z; simp only [Set.mem_image, Set.mem_univ, iff_true]
      by_cases hz : z 0 ^ 3 - 1 = 0
      · exact ⟨![z 0, 0], by simp [C, hz], funext fun i ↦ by fin_cases i; simp [coordProj_apply]⟩
      · let w := Complex.exp (Complex.log (z 0 ^ 3 - 1) / 2)
        refine ⟨![z 0, w], ?_, funext fun i ↦ by fin_cases i; simp [coordProj_apply]⟩
        change w ^ 2 = z 0 ^ 3 - 1
        dsimp [w]; rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]
    rw [hsurj, MvPolynomial.zariskiClosure_apply, MvPolynomial.vanishingIdeal_univ,
      MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  have hdom1 : IsDominantProj C ![1] := by
    rw [isDominantProj_def]
    have hsurj : coordProj (![1] : Fin 1 → Fin 2) '' C = Set.univ := by
      ext w; simp only [Set.mem_image, Set.mem_univ, iff_true]
      by_cases hw : w 0 ^ 2 + 1 = 0
      · refine ⟨![0, w 0], ?_, funext fun i ↦ by fin_cases i; simp [coordProj_apply]⟩
        change w 0 ^ 2 = (0 : ℂ) ^ 3 - 1; linear_combination hw
      · let z := Complex.exp (Complex.log (w 0 ^ 2 + 1) / 3)
        refine ⟨![z, w 0], ?_, funext fun i ↦ by fin_cases i; simp [coordProj_apply]⟩
        change w 0 ^ 2 = z ^ 3 - 1
        have hz3 : z ^ 3 = w 0 ^ 2 + 1 := by
          dsimp [z]; rw [← Complex.exp_nat_mul]
          have h3 : ((3 : ℕ) : ℂ) * (Complex.log (w 0 ^ 2 + 1) / 3) =
              Complex.log (w 0 ^ 2 + 1) := by push_cast; ring
          rw [h3, Complex.exp_log hw]
        linear_combination -hz3
    rw [hsurj, MvPolynomial.zariskiClosure_apply, MvPolynomial.vanishingIdeal_univ,
      MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  have hfib0 : ∀ z : ℂ, {p ∈ C | p 0 = z}.ncard = if z ^ 3 = 1 then 1 else 2 := fun z ↦ by
    have himg : {p ∈ C | p 0 = z} = (fun w : ℂ ↦ ![z, w]) '' {w : ℂ | w ^ 2 = z ^ 3 - 1} := by
      ext p; simp only [C, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨hp1, hp0⟩ ↦ ⟨p 1, hp0 ▸ hp1, by ext i; fin_cases i <;> simp [hp0]⟩,
        fun ⟨w, hw, hp⟩ ↦ by subst hp; exact ⟨hw, rfl⟩⟩
    rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrFun h 1)]
    by_cases hz : z ^ 3 = 1
    · have h0 : {w : ℂ | w ^ 2 = z ^ 3 - 1} = {0} := by
        ext w; simp [hz]
      rw [ite_eq_left hz, h0, Set.ncard_singleton]
    · rw [ite_eq_right hz, (two_roots_sq_eq (sub_ne_zero.2 hz)).2]
  have hfib1 : ∀ w : ℂ, {p ∈ C | p 1 = w}.ncard =
      if w = Complex.I ∨ w = -Complex.I then 1 else 3 := fun w ↦ by
    have himg : {p ∈ C | p 1 = w} = (fun z : ℂ ↦ ![z, w]) '' {z : ℂ | z ^ 3 = w ^ 2 + 1} := by
      ext p; simp only [C, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun ⟨hp1, hp2⟩ ↦ ⟨p 0, by linear_combination -hp1 + congrArg (· ^ 2) hp2,
          by ext i; fin_cases i <;> simp [hp2]⟩,
        fun ⟨z, hz, hp⟩ ↦ by
          subst hp
          refine ⟨?_, rfl⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -hz⟩
    rw [himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrFun h 0)]
    have hw_iff : w ^ 2 + 1 = 0 ↔ w = Complex.I ∨ w = -Complex.I := by
      rw [show w ^ 2 + 1 = w ^ 2 - Complex.I ^ 2 by simp [Complex.I_sq], sub_eq_zero,
        sq_eq_sq_iff_eq_or_eq_neg]
    by_cases hw : w = Complex.I ∨ w = -Complex.I
    · have hw0 : w ^ 2 + 1 = 0 := hw_iff.2 hw
      have h0 : {z : ℂ | z ^ 3 = w ^ 2 + 1} = {0} := by
        ext z; simp [hw0]
      rw [ite_eq_left hw, h0, Set.ncard_singleton]
    · rw [ite_eq_right hw, (three_roots_cube_eq (mt hw_iff.1 hw)).2]
  have hdeg0 : projDegree C ![0] = 2 := by
    obtain ⟨W, hW_cl, hW_dim, hW_fib⟩ :=
      exists_zariskiClosed_fiber_ncard_eq_projDegree hC_cl hC_irr hC_dim hdom0
    have hfin_br : {u : Fin 1 → ℂ | (u 0) ^ 3 = 1}.Finite := by
      have himg : {u : Fin 1 → ℂ | (u 0) ^ 3 = 1} =
          (fun z : ℂ ↦ fun _ : Fin 1 ↦ z) '' {z : ℂ | z ^ 3 = 1} := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_image]
        exact ⟨fun h ↦ ⟨u 0, h, funext fun i ↦ by fin_cases i; rfl⟩,
          fun ⟨z, hz, hu⟩ ↦ by subst hu; exact hz⟩
      rw [himg]
      exact (three_roots_cube_eq one_ne_zero).1.image _
    obtain ⟨u, huW, hu_br⟩ := exists_mem_compl_not_mem_finite hW_cl hW_dim hfin_br
    have hcard := (hW_fib u huW).2
    have hset : {x ∈ C | coordProj ![0] x = u} = {p ∈ C | p 0 = u 0} := by
      ext p; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ by simpa [coordProj_apply] using congrFun h 0,
        fun h ↦ funext fun i ↦ by fin_cases i; simpa [coordProj_apply] using h⟩
    have hu_ne1 : u 0 ^ 3 ≠ 1 := hu_br
    rw [hset, hfib0 (u 0), ite_eq_right hu_ne1] at hcard
    exact hcard.symm
  have hdeg1 : projDegree C ![1] = 3 := by
    obtain ⟨W, hW_cl, hW_dim, hW_fib⟩ :=
      exists_zariskiClosed_fiber_ncard_eq_projDegree hC_cl hC_irr hC_dim hdom1
    obtain ⟨u, huW, hu_br⟩ := exists_mem_compl_not_mem_finite hW_cl hW_dim
      ((Set.finite_singleton (fun _ : Fin 1 ↦ -Complex.I)).insert (fun _ : Fin 1 ↦ Complex.I))
    have hu_notI : ¬ (u 0 = Complex.I ∨ u 0 = -Complex.I) := by
      rintro (h1 | h1)
      · exact hu_br (Or.inl (funext fun i ↦ by fin_cases i; exact h1))
      · exact hu_br (Or.inr (funext fun i ↦ by fin_cases i; exact h1))
    have hcard := (hW_fib u huW).2
    have hset : {x ∈ C | coordProj ![1] x = u} = {p ∈ C | p 1 = u 0} := by
      ext p; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
      exact ⟨fun h ↦ by simpa [coordProj_apply] using congrFun h 0,
        fun h ↦ funext fun i ↦ by fin_cases i; simpa [coordProj_apply] using h⟩
    rw [hset, hfib1 (u 0), ite_eq_right hu_notI] at hcard
    exact hcard.symm
  have hI_pair : ({Complex.I, -Complex.I} : Set ℂ).ncard = 2 := by
    refine Set.ncard_pair fun heq ↦ ?_
    have him := congrArg Complex.im heq
    norm_num at him
  exact ⟨hC_cl, hC_irr, hC_dim, hdom0, hdeg0, (three_roots_cube_eq one_ne_zero).2, hfib0,
    hdom1, hdeg1, hI_pair, hfib1⟩

end SectionTwoExamples

end Papers.arxiv_2409_12867

end
