module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Aljoscha Hübner, Olof Rubin,
   "Computing Chebyshev polynomials using the complex Remez algorithm", arXiv:2405.05067 (v1),
   https://arxiv.org/abs/2405.05067, DOI: https://doi.org/10.1080/10586458.2025.2514710.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05067.Defs
public import Papers.arxiv_2405_05067.LemniscatesAndWidom

import PaperLib.Analysis.Complex.LogarithmicCapacity.WidomFactor
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Boundary Reduction, Norm-to-Coeff Convergence, and Critical Lemniscates (`arXiv:2405.05067v1`)

Formalizes boundary reduction, coefficient convergence, critical-value computations, and general
non-monic lemniscate Chebyshev polynomials from Hübner and Rubin,
*Computing Chebyshev polynomials using the complex Remez algorithm* (`arXiv:2405.05067v1`),
under standard Lean axioms:

1. **Boundary reduction via the Maximum Modulus Principle (`§3`, line 283)**:
   `complexWeightedSupNorm_frontier_eq`, `chebyshevNorm_frontier_eq`, `chebyshevPoly_frontier_eq`.
2. **Norm-to-coefficient convergence (`§4.2`, line 781)**:
   `tendsto_polyCoeffSupNorm_of_tendsto_supNorm`.
3. **Critical values of lemniscate polynomials (`§3.3`, `§4.3.4`, lines 841–846) and general
   non-monic lemniscate Chebyshev polynomials (`§4.3.4`, line 853)**:
   `criticalValues_bernoulliPoly`, `criticalValues_criticalLemniscateBPoly`,
   `criticalValues_criticalLemniscateAPoly`, `chebyshevPoly_nonmonic_sublevelLemniscate_mul`,
   and `chebyshevPoly_nonmonic_levelLemniscate_mul`.
-/

public section

namespace Papers.arxiv_2405_05067

open Bornology Filter Metric Set Topology
open scoped Polynomial Real

/-! ### 1. Boundary Reduction via the Maximum Modulus Principle (§3, line 283) -/

section BoundaryReduction

private lemma nonempty_frontier_of_isCompact_nonempty {E : Set ℂ} (hE : IsCompact E)
    (hne : E.Nonempty) : (frontier E).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
  let w : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
  have hw_not : w ∉ E := fun hw ↦ by
    have h1 := hR hw
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg
      (by positivity)] at h1
    linarith [le_max_left R 0]
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • z + t • w
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ γ t ∈ E}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, hz]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_mem_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, zero_le_one⟩, by simp [γ, hz]⟩,
      csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hE.isClosed.preimage hγ_cont)
  have ht₀_in_S : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt_one : t₀ < 1 := lt_of_le_of_ne ht₀_mem_Icc.2 fun h1 ↦ by
    have hγ1 : γ 1 ∈ E := h1 ▸ ht₀_in_S.2
    simp only [γ, sub_self, zero_smul, zero_add, one_smul] at hγ1
    exact hw_not hγ1
  have hlim_out : Tendsto (fun k : ℕ ↦ γ (min 1 (t₀ + 1 / ((k : ℝ) + 1)))) atTop (𝓝 (γ t₀)) := by
    have ht_lim : Tendsto (fun k : ℕ ↦ min 1 (t₀ + 1 / ((k : ℝ) + 1))) atTop (𝓝 t₀) := by
      have hadd : Tendsto (fun k : ℕ ↦ t₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t₀ + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      have hmin : Tendsto (fun k : ℕ ↦ min 1 (t₀ + 1 / ((k : ℝ) + 1))) atTop
          (𝓝 (min 1 (t₀ + 0))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).min hadd
      convert hmin using 2
      rw [add_zero, min_eq_right ht₀_mem_Icc.2]
    exact (hγ_cont.continuousAt.tendsto).comp ht_lim
  have hmem_compl : γ t₀ ∈ closure Eᶜ := by
    refine mem_closure_of_tendsto hlim_out (Eventually.of_forall fun k ↦ ?_)
    intro hmem
    have hlt : t₀ < min 1 (t₀ + 1 / ((k : ℝ) + 1)) :=
      lt_min ht₀_lt_one (lt_add_of_pos_right t₀ (by positivity))
    have hge : 0 ≤ min 1 (t₀ + 1 / ((k : ℝ) + 1)) :=
      le_min zero_le_one (by linarith [ht₀_mem_Icc.1,
        show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    have hin : min 1 (t₀ + 1 / ((k : ℝ) + 1)) ∈ S := ⟨⟨hge, min_le_left _ _⟩, hmem⟩
    exact absurd (le_csSup hS_bdd hin) hlt.not_ge
  have hnot_int : γ t₀ ∉ interior E := by
    intro hint
    have hdisj := mem_closure_iff_nhds.mp hmem_compl (interior E)
      (isOpen_interior.mem_nhds hint)
    obtain ⟨w, hw1, hw2⟩ := hdisj
    exact hw2 (interior_subset hw1)
  exact ⟨γ t₀, subset_closure ht₀_in_S.2, hnot_int⟩

/-- For any compact `E : Set ℂ` and polynomial `P : ℂ[X]`, the uniform norm of `P` on `E` equals
its uniform norm on `frontier E`. -/
theorem complexWeightedSupNorm_frontier_eq {E : Set ℂ} (hE : IsCompact E) (P : ℂ[X]) :
    Polynomial.complexWeightedSupNorm (fun _ ↦ 1) (frontier E) P =
      Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E P := by
  rw [Complex.complexWeightedSupNorm_one_eq_sSup, Complex.complexWeightedSupNorm_one_eq_sSup]
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hfront_sub : frontier E ⊆ E := hE.isClosed.frontier_subset
    have hE_bdd : BddAbove ((fun z ↦ ‖P.eval z‖) '' E) :=
      hE.bddAbove_image P.continuous.norm.continuousOn
    have hfront_ne : (frontier E).Nonempty := nonempty_frontier_of_isCompact_nonempty hE hne
    have hfront_bdd : BddAbove ((fun z ↦ ‖P.eval z‖) '' frontier E) :=
      hE_bdd.mono (Set.image_mono hfront_sub)
    refine le_antisymm ?_ ?_
    · exact csSup_le (hfront_ne.image _) fun y ⟨z, hz, hy⟩ ↦
        hy ▸ le_csSup hE_bdd ⟨z, hfront_sub hz, rfl⟩
    · refine csSup_le (hne.image _) fun y ⟨z, hz, hy⟩ ↦ ?_
      rw [← hy]
      by_cases hzf : z ∈ frontier E
      · exact le_csSup hfront_bdd ⟨z, hzf, rfl⟩
      · have hz_int : z ∈ interior E := by
          rw [frontier_eq_closure_inter_closure, hE.isClosed.closure_eq] at hzf
          by_contra hni
          exact hzf ⟨hz, by simpa [closure_compl] using hni⟩
        have hint_bdd : IsBounded (interior E) := hE.isBounded.subset interior_subset
        have hdiff : DiffContOnCl ℂ (fun w ↦ P.eval w) (interior E) :=
          ⟨P.differentiable.differentiableOn, P.continuous.continuousOn⟩
        have hfront_int : ∀ w ∈ frontier (interior E),
            ‖P.eval w‖ ≤ sSup ((fun u ↦ ‖P.eval u‖) '' frontier E) := fun w hw ↦
          le_csSup hfront_bdd ⟨w, frontier_interior_subset hw, rfl⟩
        exact Complex.norm_le_of_forall_mem_frontier_norm_le hint_bdd hdiff hfront_int
          (subset_closure hz_int)

/-- For any compact `E : Set ℂ` and degree `n : ℕ`,
`chebyshevNorm (frontier E) n = chebyshevNorm E n`. -/
theorem chebyshevNorm_frontier_eq {E : Set ℂ} (hE : IsCompact E) (n : ℕ) :
    chebyshevNorm (frontier E) n = chebyshevNorm E n := by
  rw [chebyshevNorm_def, chebyshevNorm_def]
  refine le_antisymm ?_ ?_
  · refine Polynomial.le_complexWeightedChebyshevNorm fun P hP hdeg ↦ ?_
    rw [← complexWeightedSupNorm_frontier_eq hE P]
    exact Polynomial.complexWeightedChebyshevNorm_le hP hdeg
  · refine Polynomial.le_complexWeightedChebyshevNorm fun P hP hdeg ↦ ?_
    rw [complexWeightedSupNorm_frontier_eq hE P]
    exact Polynomial.complexWeightedChebyshevNorm_le hP hdeg

/-- **§3 (line 283)**: for any compact `E : Set ℂ` whose boundary `frontier E` contains at least `n`
distinct points, `chebyshevPoly E n = chebyshevPoly (frontier E) n`. -/
theorem chebyshevPoly_frontier_eq {E : Set ℂ} (hE : IsCompact E) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ frontier E) :
    chebyshevPoly E n = chebyshevPoly (frontier E) n := by
  let w : ℂ → ℝ := fun _ ↦ 1
  have hw_E : ContinuousOn w E := continuousOn_const
  have hfront_comp : IsCompact (frontier E) :=
    hE.of_isClosed_subset isClosed_frontier hE.isClosed.frontier_subset
  have hw_F : ContinuousOn w (frontier E) := continuousOn_const
  let P := Polynomial.complexWeightedChebyshev w E n
  have hP : Polynomial.IsComplexWeightedChebyshev w E n P :=
    Polynomial.isComplexWeightedChebyshev_complexWeightedChebyshev hE hw_E n
  have hPF : Polynomial.IsComplexWeightedChebyshev w (frontier E) n P := by
    refine Polynomial.isComplexWeightedChebyshev_iff.mpr ⟨hP.1, hP.2.1, ?_⟩
    rw [complexWeightedSupNorm_frontier_eq hE P, hP.2.2]
    exact (chebyshevNorm_frontier_eq hE n).symm
  have hF := Polynomial.isComplexWeightedChebyshev_complexWeightedChebyshev hfront_comp hw_F n
  obtain ⟨z, hz_inj, hz_mem⟩ := hsupp
  rw [chebyshevPoly_def, chebyshevPoly_def]
  exact Polynomial.eq_of_isComplexWeightedChebyshev hfront_comp hw_F
    ⟨z, hz_inj, fun j ↦ ⟨hz_mem j, show (1 : ℝ) ≠ 0 from one_ne_zero⟩⟩ hPF hF

end BoundaryReduction

/-! ### 2. Norm-to-Coefficient Convergence (§4.2, line 781) -/

section NormToCoeffConvergence

/-- **§4.2 (line 781)**: on a compact set `E ⊆ ℂ` containing at least `n` distinct points, if a
sequence of monic polynomials `P k` of degree `n` satisfies `‖P k‖_E → ‖T_n^E‖_E`, then
`polyCoeffSupNorm (P k - T_n^E) → 0`. -/
theorem tendsto_polyCoeffSupNorm_of_tendsto_supNorm {E : Set ℂ} (hE : IsCompact E) (n : ℕ)
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E)
    (P : ℕ → ℂ[X]) (hP_mon : ∀ k, (P k).Monic) (hP_deg : ∀ k, (P k).natDegree = n)
    (htend : Tendsto
      (fun k ↦ Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P k)) atTop
      (𝓝 (chebyshevNorm E n))) :
    Tendsto (fun k ↦ polyCoeffSupNorm (P k - chebyshevPoly E n)) atTop (𝓝 0) := by
  let T := chebyshevPoly E n
  have hT_cheb : Polynomial.IsComplexWeightedChebyshev (fun _ ↦ 1) E n T :=
    Polynomial.isComplexWeightedChebyshev_complexWeightedChebyshev hE continuousOn_const n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ k, P k - T = 0 := fun k ↦ by
      rw [Polynomial.eq_one_of_monic_natDegree_zero (hP_mon k) (hP_deg k),
        Polynomial.eq_one_of_monic_natDegree_zero hT_cheb.1 hT_cheb.2.1, sub_self]
    have hfun : (fun k ↦ polyCoeffSupNorm (P k - chebyshevPoly E 0)) = fun _ ↦ 0 := by
      ext k
      change polyCoeffSupNorm (P k - T) = 0
      rw [hzero k]
      simp [polyCoeffSupNorm_def]
    rw [hfun]
    exact tendsto_const_nhds
  · obtain ⟨z, hz_inj, hz_mem⟩ := hsupp
    let evL : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun c j ↦ ∑ i : Fin n, c i * z j ^ (i : ℕ)
        map_add' := fun c d ↦ by
          ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ by
          ext j
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply, mul_assoc] }
    have hev_inj : Function.Injective evL := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      let Q : ℂ[X] := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      have hQ_deg : Q.natDegree < n := by
        rcases eq_or_ne Q 0 with h0 | hne
        · rw [h0, Polynomial.natDegree_zero]; exact hn
        · refine (Polynomial.natDegree_lt_iff_degree_lt hne).mpr ?_
          refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
          have hlt : Finset.univ.sup
              (fun b : Fin n ↦ (Polynomial.C (c b) * Polynomial.X ^ (b : ℕ)).degree) <
              (n : WithBot ℕ) :=
            (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦
              (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr i.isLt)
          exact hlt
      have hQ_roots : ∀ j : Fin n, Q.eval (z j) = 0 := fun j ↦ by
        have hj := congrFun hc j
        have hev : Q.eval (z j) = ∑ i : Fin n, c i * z j ^ (i : ℕ) := by
          dsimp [Q]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp
        exact hev.trans hj
      have hQ0 : Q = 0 := Polynomial.eq_zero_of_natDegree_lt_of_roots hQ_deg hz_inj hQ_roots
      ext i
      have hi := congrArg (fun R : ℂ[X] ↦ R.coeff (i : ℕ)) hQ0
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro b _ hb
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    let evE : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofInjectiveEndo evL hev_inj
    let evCLM : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) := evE.toContinuousLinearEquiv
    let C : ℝ := ‖(evCLM.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))‖
    have hC_nn : 0 ≤ C := norm_nonneg _
    have hC_bound : ∀ x : Fin n → ℂ, ‖evCLM.symm x‖ ≤ C * ‖x‖ := fun x ↦
      (evCLM.symm : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).le_opNorm x
    have hdiff_deg : ∀ k, (P k - T).natDegree < n := fun k ↦ by
      rcases eq_or_ne (P k - T) 0 with h0 | hne
      · rw [h0, Polynomial.natDegree_zero]; exact hn
      · refine (Polynomial.natDegree_lt_iff_degree_lt hne).mpr ?_
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [Polynomial.coeff_sub]
        rcases eq_or_lt_of_le hm with rfl | hlt
        · rw [← hP_deg k, (hP_mon k).coeff_natDegree, hP_deg k, ← hT_cheb.2.1,
            hT_cheb.1.coeff_natDegree, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hP_deg k).symm ▸ hlt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hT_cheb.2.1.symm ▸ hlt), sub_self]
    let cSeq : ℕ → (Fin n → ℂ) := fun k i ↦ (P k - T).coeff (i : ℕ)
    have hc_bdd : ∃ B : ℝ, ∀ k, ‖cSeq k‖ ≤ B := by
      have hT_le : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E T = chebyshevNorm E n :=
        hT_cheb.2.2
      obtain ⟨B₀, hB₀⟩ := htend.bddAbove_range
      refine ⟨C * (B₀ + chebyshevNorm E n), fun k ↦ ?_⟩
      have hsup_diff : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P k - T) ≤
          B₀ + chebyshevNorm E n := by
        refine Polynomial.complexWeightedSupNorm_le (add_nonneg
          ((Polynomial.complexWeightedSupNorm_nonneg _ _ (P k)).trans (hB₀ ⟨k, rfl⟩))
          (Polynomial.complexWeightedChebyshevNorm_nonneg _ _ _)) fun w hw ↦ ?_
        rw [abs_one, one_mul, Polynomial.eval_sub]
        have h1 : ‖(P k).eval w‖ ≤ B₀ := by
          have hw1 := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
            (fun _ ↦ (1 : ℝ)) E hE continuousOn_const (P k) w hw
          simpa using hw1.trans (hB₀ ⟨k, rfl⟩)
        have h2 : ‖T.eval w‖ ≤ chebyshevNorm E n := by
          have hw2 := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
            (fun _ ↦ (1 : ℝ)) E hE continuousOn_const T w hw
          simpa [hT_le] using hw2
        exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      have hc_norm : ‖cSeq k‖ ≤ C * Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P k - T) := by
        have h1 : ‖evCLM.symm (evCLM (cSeq k))‖ ≤ C * ‖evCLM (cSeq k)‖ :=
          hC_bound (evCLM (cSeq k))
        have hc_eq : evCLM (cSeq k) = fun j ↦ (P k - T).eval (z j) := by
          ext j
          change (∑ i : Fin n, (P k - T).coeff (i : ℕ) * z j ^ (i : ℕ)) = (P k - T).eval (z j)
          symm
          rw [Polynomial.eval_eq_sum_range' (hdiff_deg k), ← Fin.sum_univ_eq_sum_range]
        have hev_norm : ‖fun j ↦ (P k - T).eval (z j)‖ ≤
            Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P k - T) := by
          rw [pi_norm_le_iff_of_nonneg (Polynomial.complexWeightedSupNorm_nonneg _ _ _)]
          intro j
          have hle := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
            (fun _ ↦ (1 : ℝ)) E hE continuousOn_const (P k - T) (z j) (hz_mem j)
          simpa using hle
        rw [evCLM.symm_apply_apply, hc_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hev_norm hC_nn)
      exact hc_norm.trans (mul_le_mul_of_nonneg_left hsup_diff hC_nn)
    obtain ⟨B, hB⟩ := hc_bdd
    have hc_tend : Tendsto cSeq atTop (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      have hcomp : IsCompact (Metric.closedBall (0 : Fin n → ℂ) B) := isCompact_closedBall 0 B
      have hmem : ∀ k, cSeq (ns k) ∈ Metric.closedBall (0 : Fin n → ℂ) B := fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hB (ns k)
      obtain ⟨cLim, _, φ, hφ, hcLim⟩ := hcomp.tendsto_subseq hmem
      refine ⟨φ, ?_⟩
      suffices cLim = 0 by rwa [this] at hcLim
      let Qlim : ℂ[X] := T + ∑ i : Fin n, Polynomial.C (cLim i) * Polynomial.X ^ (i : ℕ)
      have hQ_sub : Qlim - T = ∑ i : Fin n, Polynomial.C (cLim i) * Polynomial.X ^ (i : ℕ) := by
        simp [Qlim]
      have hdiff_lt_fn : ∀ f : Fin n → ℂ,
          (∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)).natDegree < n := by
        intro f
        rcases eq_or_ne (∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)) 0 with h0 | hne
        · rw [h0, Polynomial.natDegree_zero]; exact hn
        · refine (Polynomial.natDegree_lt_iff_degree_lt hne).mpr ?_
          refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
          have hlt : Finset.univ.sup
              (fun b : Fin n ↦ (Polynomial.C (f b) * Polynomial.X ^ (b : ℕ)).degree) <
              (n : WithBot ℕ) :=
            (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦
              (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr i.isLt)
          exact hlt
      have hQ_deg : Qlim.natDegree = n := by
        have hdiff_lt : (Qlim - T).natDegree < n := hQ_sub ▸ hdiff_lt_fn cLim
        rw [show Qlim = T + (Qlim - T) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt (hT_cheb.2.1.symm ▸ hdiff_lt),
          hT_cheb.2.1]
      have hQ_mon : Qlim.Monic := by
        have hdiff_deg_lt : (Qlim - T).degree < T.degree := by
          rcases eq_or_ne (Qlim - T) 0 with h0 | hne
          · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hT_cheb.1.ne_zero,
              hT_cheb.2.1]
            exact WithBot.bot_lt_coe n
          · rw [Polynomial.degree_eq_natDegree hne,
              Polynomial.degree_eq_natDegree hT_cheb.1.ne_zero, hT_cheb.2.1]
            exact Nat.cast_lt.mpr (hQ_sub ▸ hdiff_lt_fn cLim)
        rw [show Qlim = T + (Qlim - T) by ring]
        exact hT_cheb.1.add_of_left hdiff_deg_lt
      have hsup_tend : Tendsto (fun m ↦
          Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P (ns (φ m)))) atTop
          (𝓝 (Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E Qlim)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hE_bound : ∃ R : ℝ, 0 < R ∧ ∀ w ∈ E, ∑ i : Fin n, ‖w‖ ^ (i : ℕ) ≤ R := by
          obtain ⟨R₀, hR₀⟩ := hE.isBounded.subset_closedBall 0
          refine ⟨max 1 (∑ i : Fin n, (max R₀ 0) ^ (i : ℕ)), by positivity, fun w hw ↦ ?_⟩
          refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_max_right _ _)
          have hw' : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hw
          exact pow_le_pow_left₀ (norm_nonneg w) (hw'.trans (le_max_left R₀ 0)) _
        obtain ⟨R, hR_pos, hR_sum⟩ := hE_bound
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hcLim ((ε / 2) / R) (div_pos (half_pos hε) hR_pos)
        refine ⟨M, fun m hm ↦ ?_⟩
        rw [Real.dist_eq]
        have hdiff_eval : ∀ w ∈ E,
            ‖(P (ns (φ m))).eval w - Qlim.eval w‖ < ε / 2 := fun w hw ↦ by
          have hsub_eval : (P (ns (φ m))).eval w - Qlim.eval w =
              ∑ i : Fin n, (cSeq (ns (φ m)) i - cLim i) * w ^ (i : ℕ) := by
            have hpoly : P (ns (φ m)) - Qlim =
                ∑ i : Fin n,
                  Polynomial.C (cSeq (ns (φ m)) i - cLim i) * Polynomial.X ^ (i : ℕ) := by
              rw [show P (ns (φ m)) - Qlim = (P (ns (φ m)) - T) - (Qlim - T) by ring, hQ_sub]
              ext k
              rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
              simp only [Polynomial.coeff_C_mul_X_pow]
              by_cases hk : k < n
              · let idx : Fin n := ⟨k, hk⟩
                have hs1 : (∑ i : Fin n, if k = (i : ℕ) then cLim i else 0) = cLim idx := by
                  rw [Finset.sum_eq_single idx]
                  · simp [idx]
                  · intro b _ hb
                    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb
                  · exact fun h ↦ absurd (Finset.mem_univ idx) h
                have hs2 :
                    (∑ i : Fin n,
                      if k = (i : ℕ) then cSeq (ns (φ m)) i - cLim i else 0) =
                      cSeq (ns (φ m)) idx - cLim idx := by
                  rw [Finset.sum_eq_single idx]
                  · simp [idx]
                  · intro b _ hb
                    exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb
                  · exact fun h ↦ absurd (Finset.mem_univ idx) h
                rw [hs1, hs2]
              · have hzero : (P (ns (φ m)) - T).coeff k = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt
                    (lt_of_lt_of_le (hdiff_deg (ns (φ m))) (le_of_not_gt hk))
                have hne : ∀ i : Fin n, k ≠ (i : ℕ) := fun i h ↦ hk (h ▸ i.isLt)
                rw [Polynomial.coeff_sub] at hzero
                simp [hzero, hne]
            rw [← Polynomial.eval_sub, hpoly, ← Polynomial.coe_evalRingHom, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by simp
          rw [hsub_eval]
          have hnorm_c : ‖cSeq (ns (φ m)) - cLim‖ < (ε / 2) / R := by
            simpa [dist_eq_norm] using hM m hm
          calc ‖∑ i : Fin n, (cSeq (ns (φ m)) i - cLim i) * w ^ (i : ℕ)‖
              ≤ ∑ i : Fin n, ‖cSeq (ns (φ m)) i - cLim i‖ * ‖w‖ ^ (i : ℕ) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                rw [norm_mul, norm_pow]
            _ ≤ ∑ i : Fin n, ‖cSeq (ns (φ m)) - cLim‖ * ‖w‖ ^ (i : ℕ) := by
                refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact norm_le_pi_norm (cSeq (ns (φ m)) - cLim) i
            _ = ‖cSeq (ns (φ m)) - cLim‖ * ∑ i : Fin n, ‖w‖ ^ (i : ℕ) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ‖cSeq (ns (φ m)) - cLim‖ * R :=
                mul_le_mul_of_nonneg_left (hR_sum w hw) (norm_nonneg _)
            _ < ((ε / 2) / R) * R := mul_lt_mul_of_pos_right hnorm_c hR_pos
            _ = ε / 2 := div_mul_cancel₀ (ε / 2) hR_pos.ne'
        have h1 : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P (ns (φ m))) ≤
            Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E Qlim + ε / 2 := by
          refine Polynomial.complexWeightedSupNorm_le
            (add_nonneg (Polynomial.complexWeightedSupNorm_nonneg _ _ _) (half_pos hε).le)
            fun w hw ↦ ?_
          have hQ_le : ‖Qlim.eval w‖ ≤
              Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E Qlim := by
            have h := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
              (fun _ ↦ (1 : ℝ)) E hE continuousOn_const Qlim w hw
            simpa using h
          have hP_sub : ‖(P (ns (φ m))).eval w‖ ≤
              ‖Qlim.eval w‖ + ‖(P (ns (φ m))).eval w - Qlim.eval w‖ := by
            simpa using norm_add_le (Qlim.eval w) ((P (ns (φ m))).eval w - Qlim.eval w)
          rw [abs_one, one_mul]
          linarith [hdiff_eval w hw]
        have h2 : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E Qlim ≤
            Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P (ns (φ m))) + ε / 2 := by
          refine Polynomial.complexWeightedSupNorm_le
            (add_nonneg (Polynomial.complexWeightedSupNorm_nonneg _ _ _) (half_pos hε).le)
            fun w hw ↦ ?_
          have hP_le : ‖(P (ns (φ m))).eval w‖ ≤
              Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P (ns (φ m))) := by
            have h := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
              (fun _ ↦ (1 : ℝ)) E hE continuousOn_const (P (ns (φ m))) w hw
            simpa using h
          have hQ_sub : ‖Qlim.eval w‖ ≤
              ‖(P (ns (φ m))).eval w‖ + ‖(P (ns (φ m))).eval w - Qlim.eval w‖ := by
            simpa [norm_sub_rev] using
              norm_add_le ((P (ns (φ m))).eval w) (Qlim.eval w - (P (ns (φ m))).eval w)
          rw [abs_one, one_mul]
          linarith [hdiff_eval w hw]
        exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have hsup_eq : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E Qlim = chebyshevNorm E n :=
        tendsto_nhds_unique hsup_tend (htend.comp (hns.comp hφ.tendsto_atTop))
      have hQ_cheb : Polynomial.IsComplexWeightedChebyshev (fun _ ↦ 1) E n Qlim :=
        Polynomial.isComplexWeightedChebyshev_iff.mpr ⟨hQ_mon, hQ_deg, hsup_eq⟩
      have hQT : Qlim = T := Polynomial.eq_of_isComplexWeightedChebyshev hE continuousOn_const
        ⟨z, hz_inj, fun j ↦ ⟨hz_mem j, one_ne_zero⟩⟩ hQ_cheb hT_cheb
      ext i
      have hcoeff0 : (Qlim - T).coeff (i : ℕ) = 0 := by rw [hQT, sub_self, Polynomial.coeff_zero]
      rw [hQ_sub, Polynomial.finsetSum_coeff] at hcoeff0
      rw [Finset.sum_eq_single i] at hcoeff0
      · simpa using hcoeff0
      · intro b _ hb
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    have hnorm_tend : Tendsto (fun k ↦ ‖cSeq k‖) atTop (𝓝 0) := by
      simpa using hc_tend.norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_tend ?_ ?_
    · intro k
      change 0 ≤ polyCoeffSupNorm (P k - T)
      rw [polyCoeffSupNorm_def]
      exact le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖(P k - T).coeff i‖)
        (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    · intro k
      change polyCoeffSupNorm (P k - T) ≤ ‖cSeq k‖
      rw [polyCoeffSupNorm_def]
      refine Finset.sup'_le _ _ fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      by_cases hi_lt : i < n
      · exact norm_le_pi_norm (cSeq k) ⟨i, hi_lt⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_lt_of_le (hdiff_deg k) (le_of_not_gt hi_lt)), norm_zero]
        exact norm_nonneg _

end NormToCoeffConvergence

/-! ### 3. Critical Values and General Non-Monic Lemniscates (§3.3, §4.3.4, lines 841–853) -/

section CriticalValuesAndGeneralLemniscates

/-- **§4.3.4 (line 842)**: `z^2 - 1` has `0` as its unique critical point, with critical value `-1`
and critical modulus `1`. -/
theorem criticalValues_bernoulliPoly :
    let P : ℂ[X] := Polynomial.X ^ 2 - 1
    (∀ z : ℂ, P.derivative.eval z = 0 ↔ z = 0) ∧ P.eval 0 = -1 ∧ ‖P.eval 0‖ = 1 := by
  intro P
  have hderiv : P.derivative = Polynomial.C (2 : ℂ) * Polynomial.X := by
    simp only [P, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero]
    norm_num
  refine ⟨fun z ↦ ?_, by simp [P], by simp [P]⟩
  rw [hderiv]
  simp

/-- **§4.3.4 (line 843)**: `Q(z) = z^4 - z^2` has critical points `{0, ± 1 / √2}`, with critical
values `Q(0) = 0` and `Q(± 1 / √2) = -1 / 4`, whose moduli attain maximum `criticalRadiusB = 1 / 4`.
Note: the paper's prose at line 843 states the critical values as `1/4 and 0` (omitting the minus
sign on `-1/4`, while using the correct modulus `r_4 = 1/4` for the critical lemniscate). -/
theorem criticalValues_criticalLemniscateBPoly :
    let Q : ℂ[X] := Polynomial.X ^ 4 - Polynomial.X ^ 2
    (∀ z : ℂ, Q.derivative.eval z = 0 ↔
      z = 0 ∨ z = ((1 / Real.sqrt 2 : ℝ) : ℂ) ∨ z = -((1 / Real.sqrt 2 : ℝ) : ℂ)) ∧
      Q.eval 0 = 0 ∧
      Q.eval ((1 / Real.sqrt 2 : ℝ) : ℂ) = -(1 / 4 : ℂ) ∧
      Q.eval (-((1 / Real.sqrt 2 : ℝ) : ℂ)) = -(1 / 4 : ℂ) ∧
      ‖(-(1 / 4 : ℂ))‖ = criticalRadiusB := by
  intro Q
  have hderiv : Q.derivative =
      Polynomial.C (4 : ℂ) * Polynomial.X ^ 3 - Polynomial.C (2 : ℂ) * Polynomial.X := by
    simp only [Q, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
    norm_num
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hinv_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    push_cast
    rw [one_div, inv_pow, hs2, one_div]
  refine ⟨fun z ↦ ?_, by simp [Q], ?_, ?_, ?_⟩
  · rw [hderiv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hfac : (4 : ℂ) * z ^ 3 - 2 * z = 2 * z * (2 * z ^ 2 - 1) := by ring
    rw [hfac, mul_eq_zero, mul_eq_zero]
    constructor
    · rintro ((h0 | h0) | hsq)
      · exact absurd h0 two_ne_zero
      · exact Or.inl h0
      · have hz2 : z ^ 2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 := by
          rw [hinv_sq]
          linear_combination hsq / 2
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | rfl)
      · left; right; rfl
      · right; rw [hinv_sq]; norm_num
      · right; rw [neg_sq, hinv_sq]; norm_num
  · simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 by ring,
      hinv_sq]
    norm_num
  · simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [show (-((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 4 = (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 by ring,
      neg_sq, hinv_sq]
    norm_num
  · rw [criticalRadiusB_def, norm_neg]
    norm_num

/-- **§4.3.4 (line 845)**: `P(z) = z^3 + z + 1` has critical points `± I / √3` and critical values
`1 ± (2 / (3 √3)) * I`, each of modulus `criticalRadiusA = √(31 / 27)`. -/
theorem criticalValues_criticalLemniscateAPoly :
    let P : ℂ[X] := Polynomial.X ^ 3 + Polynomial.X + 1
    let cPos : ℂ := Complex.I / (Real.sqrt 3 : ℂ)
    let cNeg : ℂ := -cPos
    (∀ z : ℂ, P.derivative.eval z = 0 ↔ z = cPos ∨ z = cNeg) ∧
      P.eval cPos = 1 + ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I ∧
      P.eval cNeg = 1 - ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I ∧
      ‖P.eval cPos‖ = criticalRadiusA ∧
      ‖P.eval cNeg‖ = criticalRadiusA := by
  intro P cPos cNeg
  have hderiv : P.derivative = Polynomial.C (3 : ℂ) * Polynomial.X ^ 2 + 1 := by
    simp only [P, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero]
    norm_num
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hs3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hc_sq : cPos ^ 2 = -(1 / 3 : ℂ) := by
    dsimp [cPos]
    rw [div_pow, Complex.I_sq, hs3]
    ring
  have hev_pos : P.eval cPos = 1 + ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [show cPos ^ 3 = cPos ^ 2 * cPos by ring, hc_sq]
    dsimp [cPos]
    push_cast
    field_simp [hs3_ne]
    ring
  have hev_neg : P.eval cNeg = 1 - ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      cNeg]
    rw [show (-cPos) ^ 3 = -(cPos ^ 2 * cPos) by ring, hc_sq]
    dsimp [cPos]
    push_cast
    field_simp [hs3_ne]
    ring
  have hnorm_pos :
      ‖(1 : ℂ) + ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I‖ = criticalRadiusA := by
    have hns : Complex.normSq ((1 : ℂ) + ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I) =
        31 / 27 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.one_im, Complex.mul_im, zero_add]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq_term : (1 : ℝ) + 2 / (3 * Real.sqrt 3) * (2 / (3 * Real.sqrt 3)) =
          1 + 4 / (9 * Real.sqrt 3 ^ 2) := by ring
      rw [hsq_term, hsq3]
      norm_num
    have h := Complex.normSq_eq_norm_sq ((1 : ℂ) + ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I)
    rw [hns] at h
    rw [criticalRadiusA_def]
    exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (norm_nonneg _)).mpr h).symm
  have hnorm_neg :
      ‖(1 : ℂ) - ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I‖ = criticalRadiusA := by
    have hst : (1 : ℂ) - ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I =
        star ((1 : ℂ) + ((2 / (3 * Real.sqrt 3) : ℝ) : ℂ) * Complex.I) := by
      simp only [Complex.star_def, map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hst, norm_star, hnorm_pos]
  refine ⟨fun z ↦ ?_, hev_pos, hev_neg, hev_pos ▸ hnorm_pos, hev_neg ▸ hnorm_neg⟩
  rw [hderiv]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  constructor
  · intro hz
    have hz2 : z ^ 2 = cPos ^ 2 := by rw [hc_sq]; linear_combination hz / 3
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hz2
  · rintro (rfl | rfl)
    · rw [hc_sq]; ring
    · rw [show cNeg = -cPos by rfl, neg_sq, hc_sq]; ring

/-- **§4.3.4 (line 853, sublevel form)**: for any polynomial `P : ℂ[X]` of degree `m ≥ 1` with
leading coefficient `a = P.leadingCoeff` and `r > 0`, the degree-`n * m` Chebyshev polynomial on
`{z : ℂ | ‖P.eval z‖ ≤ r}` is `C (a⁻¹ ^ n) * P ^ n`. -/
theorem chebyshevPoly_nonmonic_sublevelLemniscate_mul {P : ℂ[X]} (hm : 1 ≤ P.natDegree)
    {r : ℝ} (hr : 0 < r) (n : ℕ) (hinf : (polySublevelLemniscate P r).Infinite) :
    chebyshevPoly (polySublevelLemniscate P r) (n * P.natDegree) =
      Polynomial.C (P.leadingCoeff⁻¹ ^ n) * P ^ n := by
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hm
  have ha_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let Q : ℂ[X] := Polynomial.C P.leadingCoeff⁻¹ * P
  have hQ_mon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ ha_ne]
  have hQ_deg : Q.natDegree = P.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero ha_ne)
  have hset : polySublevelLemniscate P r = polySublevelLemniscate Q (r / ‖P.leadingCoeff‖) := by
    ext z
    simp only [polySublevelLemniscate_def, Set.mem_ofPred_eq, Q, Polynomial.eval_mul,
      Polynomial.eval_C, norm_mul, norm_inv]
    rw [inv_mul_eq_div, div_le_div_iff_of_pos_right (norm_pos_iff.mpr ha_ne)]
  have hQ_res := chebyshevPoly_polySublevelLemniscate_mul hQ_mon (hQ_deg ▸ hm)
    (div_pos hr (norm_pos_iff.mpr ha_ne)) n (hset ▸ hinf)
  rw [hQ_deg] at hQ_res
  rw [← hset] at hQ_res
  rw [hQ_res]
  simp only [Q, mul_pow, ← map_pow]

/-- **§4.3.4 (line 853, level-curve form)**: for any polynomial `P : ℂ[X]` of degree `m ≥ 1` with
leading coefficient `a = P.leadingCoeff` and `r > 0`, if `{z : ℂ | ‖P.eval z‖ = r}` is infinite,
then its degree-`n * m` Chebyshev polynomial is `C (a⁻¹ ^ n) * P ^ n`. -/
theorem chebyshevPoly_nonmonic_levelLemniscate_mul {P : ℂ[X]} (hm : 1 ≤ P.natDegree)
    {r : ℝ} (hr : 0 < r) (n : ℕ) (hinf : ({z : ℂ | ‖P.eval z‖ = r}).Infinite) :
    chebyshevPoly {z : ℂ | ‖P.eval z‖ = r} (n * P.natDegree) =
      Polynomial.C (P.leadingCoeff⁻¹ ^ n) * P ^ n := by
  let E : Set ℂ := polySublevelLemniscate P r
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hm
  have ha_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let Q : ℂ[X] := Polynomial.C P.leadingCoeff⁻¹ * P
  have hQ_mon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ ha_ne]
  have hQ_deg : Q.natDegree = P.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero ha_ne)
  have hE_eq : E = {z : ℂ | ‖Q.eval z‖ ≤ r / ‖P.leadingCoeff‖} := by
    ext z
    simp only [E, polySublevelLemniscate_def, Set.mem_ofPred_eq, Q, Polynomial.eval_mul,
      Polynomial.eval_C, norm_mul, norm_inv]
    rw [inv_mul_eq_div, div_le_div_iff_of_pos_right (norm_pos_iff.mpr ha_ne)]
  have hE_comp : IsCompact E := by
    let δ : ℝ := (r / ‖P.leadingCoeff‖) ^ ((Q.natDegree : ℝ)⁻¹)
    have hQ_pos : 0 < Q.natDegree := hQ_deg ▸ hm
    have hm_ne : (Q.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hδ_pow : δ ^ Q.natDegree = r / ‖P.leadingCoeff‖ := by
      dsimp [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hr (norm_pos_iff.mpr ha_ne)).le,
        inv_mul_cancel₀ hm_ne, Real.rpow_one]
    have hE_eq' : E = {z : ℂ | ‖Q.eval z‖ ≤ δ ^ Q.natDegree} := by
      rw [hE_eq, hδ_pow]
    exact hE_eq' ▸ Complex.isCompact_lemniscate hQ_mon (hQ_deg ▸ hm) δ
  let L : Set ℂ := {z : ℂ | ‖P.eval z‖ = r}
  have hL_comp : IsCompact L :=
    hE_comp.of_isClosed_subset (isClosed_eq P.continuous.norm continuous_const)
      fun z (hz : ‖P.eval z‖ = r) ↦ by simp [E, polySublevelLemniscate_def, hz]
  have hsup_eq : ∀ R : ℂ[X], Polynomial.complexWeightedSupNorm (fun _ ↦ 1) L R =
      Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E R := by
    intro R
    rw [Complex.complexWeightedSupNorm_one_eq_sSup, Complex.complexWeightedSupNorm_one_eq_sSup]
    have hL_ne : L.Nonempty := hinf.nonempty
    have hE_ne : E.Nonempty := hL_ne.mono fun z hz ↦ by
      simp only [E, polySublevelLemniscate_def, Set.mem_ofPred_eq]
      exact le_of_eq hz
    have hE_bdd : BddAbove ((fun z ↦ ‖R.eval z‖) '' E) :=
      hE_comp.bddAbove_image R.continuous.norm.continuousOn
    have hL_sub : L ⊆ E := fun z hz ↦ le_of_eq hz
    have hL_bdd : BddAbove ((fun z ↦ ‖R.eval z‖) '' L) := hE_bdd.mono (Set.image_mono hL_sub)
    refine le_antisymm (csSup_le (hL_ne.image _) fun y ⟨z, hz, hy⟩ ↦
      hy ▸ le_csSup hE_bdd ⟨z, hL_sub hz, rfl⟩) ?_
    refine csSup_le (hE_ne.image _) fun y ⟨z, hz, hy⟩ ↦ ?_
    rw [← hy]
    by_cases hzr : ‖P.eval z‖ = r
    · exact le_csSup hL_bdd ⟨z, hzr, rfl⟩
    · have hz_lt : ‖P.eval z‖ < r := lt_of_le_of_ne hz hzr
      let U : Set ℂ := {w : ℂ | ‖P.eval w‖ < r}
      have hU_open : IsOpen U := isOpen_lt P.continuous.norm continuous_const
      have hU_bdd : IsBounded U :=
        hE_comp.isBounded.subset fun w (hw : ‖P.eval w‖ < r) ↦ le_of_lt hw
      have hcl_sub : closure U ⊆ E :=
        closure_minimal (fun w (hw : ‖P.eval w‖ < r) ↦ le_of_lt hw) hE_comp.isClosed
      have hfront : ∀ w ∈ frontier U, ‖R.eval w‖ ≤ sSup ((fun u ↦ ‖R.eval u‖) '' L) := by
        intro w hw
        have hw_le : ‖P.eval w‖ ≤ r := hcl_sub hw.1
        rw [hU_open.frontier_eq] at hw
        have hw_ge : r ≤ ‖P.eval w‖ := le_of_not_gt hw.2
        exact le_csSup hL_bdd ⟨w, le_antisymm hw_le hw_ge, rfl⟩
      have hdiff : DiffContOnCl ℂ (fun w ↦ R.eval w) U :=
        ⟨R.differentiable.differentiableOn, R.continuous.continuousOn⟩
      exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff hfront
        (subset_closure hz_lt)
  have hE_inf : E.Infinite := hinf.mono fun z hz ↦ le_of_eq hz
  let T := chebyshevPoly E (n * P.natDegree)
  have hT_eq : T = Polynomial.C (P.leadingCoeff⁻¹ ^ n) * P ^ n :=
    chebyshevPoly_nonmonic_sublevelLemniscate_mul hm hr n hE_inf
  have hT_cheb : Polynomial.IsComplexWeightedChebyshev (fun _ ↦ 1) E (n * P.natDegree) T :=
    Polynomial.isComplexWeightedChebyshev_complexWeightedChebyshev hE_comp continuousOn_const _
  have hnorm_eq : chebyshevNorm L (n * P.natDegree) = chebyshevNorm E (n * P.natDegree) := by
    rw [chebyshevNorm_def, chebyshevNorm_def]
    refine le_antisymm ?_ ?_
    · refine Polynomial.le_complexWeightedChebyshevNorm fun R hR hdeg ↦ ?_
      rw [← hsup_eq R]
      exact Polynomial.complexWeightedChebyshevNorm_le hR hdeg
    · refine Polynomial.le_complexWeightedChebyshevNorm fun R hR hdeg ↦ ?_
      rw [hsup_eq R]
      exact Polynomial.complexWeightedChebyshevNorm_le hR hdeg
  have hTL : Polynomial.IsComplexWeightedChebyshev (fun _ ↦ 1) L (n * P.natDegree) T := by
    refine Polynomial.isComplexWeightedChebyshev_iff.mpr ⟨hT_cheb.1, hT_cheb.2.1, ?_⟩
    rw [hsup_eq T, hT_cheb.2.2]
    exact hnorm_eq.symm
  have hL_cheb : Polynomial.IsComplexWeightedChebyshev (fun _ ↦ 1) L (n * P.natDegree)
      (Polynomial.complexWeightedChebyshev (fun _ ↦ 1) L (n * P.natDegree)) :=
    Polynomial.isComplexWeightedChebyshev_complexWeightedChebyshev hL_comp continuousOn_const
      (n * P.natDegree)
  let f := hinf.natEmbedding
  have hsupp : ∃ z : Fin (n * P.natDegree) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ L ∧ (1 : ℝ) ≠ 0 :=
    ⟨fun j ↦ (f j.1 : ℂ), fun _ _ h ↦ Fin.ext (f.injective (Subtype.ext h)),
      fun j ↦ ⟨(f j.1).2, one_ne_zero⟩⟩
  change chebyshevPoly L (n * P.natDegree) = Polynomial.C (P.leadingCoeff⁻¹ ^ n) * P ^ n
  rw [← hT_eq, chebyshevPoly_def]
  exact (Polynomial.eq_of_isComplexWeightedChebyshev hL_comp continuousOn_const
    hsupp hTL hL_cheb).symm

end CriticalValuesAndGeneralLemniscates

end Papers.arxiv_2405_05067
