module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.RefinedWidthCore

/-!
# Refined Width Lipschitz Bounds for Polytopes and Convex Bodies

Formalizes Proposition 12 (`nongen`), Corollary 13 (`global`), and Proposition 14 (`bodies`) of
Subsection 4.1 (`main.tex`, lines 537–674) of Mushkarov, Nikolov,
and Thomas (*Lipschitzness of the width and diameter functions of convex bodies in $\mathbb{R}^n$*,
`arXiv:2406.12537`):

* **Proposition 12**: for a convex polytope $K$, $\tilde{M}_K = \hat{M}_K$ and
  $w_K'(u) = p_K(u) \le \hat{M}_K$ for every $u \in S^{n-1}$.
* **Corollary 13**: for a convex polytope $K$,
  $\sup_{u \ne \pm v \in S^{n-1}} \Delta w_K(u, v) = \tilde{M}_K = \hat{M}_K \le M_K$.
* **Proposition 14**: for any convex body $K$ with nonempty interior,
  $\sup_{u \ne \pm v \in S^{n-1}} \Delta w_K(u, v) \le \hat{M}_K$ and $w_K'(u) \le p_K(u)$.

## Main declarations

* `Papers.arxiv_2406_12537.regWidthLipConst_eq_refinedWidthLipConst`,
  `Papers.arxiv_2406_12537.widthUpperDeriv_eq_localWidthLip`: Proposition 12.
* `Papers.arxiv_2406_12537.sSup_deltaWidth_eq_regWidthLipConst`: Corollary 13.
* `Papers.arxiv_2406_12537.abs_dirWidth_sub_le_mul_projSphereDist_refined`,
  `Papers.arxiv_2406_12537.deltaWidth_le_refinedWidthLipConst`,
  `Papers.arxiv_2406_12537.widthUpperDeriv_le_localWidthLip`: Proposition 14.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 4.1, lines 537–674):
  - Proposition 12 (`\label{nongen}`, lines 537–617):
    `regWidthLipConst_eq_refinedWidthLipConst`, `widthUpperDeriv_eq_localWidthLip`.
  - Corollary 13 (`\label{global}`, lines 620–627): `sSup_deltaWidth_eq_regWidthLipConst`.
  - Proposition 14 (`\label{bodies}`, lines 629–674):
    `abs_dirWidth_sub_le_mul_projSphereDist_refined`, `deltaWidth_le_refinedWidthLipConst`,
    `widthUpperDeriv_le_localWidthLip`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

section WidthRefinementBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 12, Part (1)** (`arXiv:2406.12537`, Section 4.1, Proposition 12): for a convex
polytope $K$, $\tilde{M}_K = \hat{M}_K$. -/
theorem regWidthLipConst_eq_refinedWidthLipConst [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E)) :
    regWidthLipConst K = refinedWidthLipConst K := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hbdd_sph : BddAbove (localWidthLip K '' sphere (0 : E) 1) :=
    ⟨widthLipConst K, by rintro _ ⟨v, hv, rfl⟩; exact localWidthLip_le_widthLipConst K hv⟩
  have hreg_sub : polytopeWidthRegSet K ⊆ sphere (0 : E) 1 :=
    fun _ hu ↦ (mem_polytopeWidthRegSet_iff.mp hu).1
  have hreg_ne : (polytopeWidthRegSet K).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hs_ne
    obtain ⟨u', hu', _⟩ := exists_mem_sphere_sdiff_edges_close hP hu₀ zero_lt_one
    exact ⟨u', sphere_sdiff_iUnion_edges_subset_polytopeWidthRegSet hP hu'⟩
  refine le_antisymm ?_ ?_
  · rw [regWidthLipConst_def, refinedWidthLipConst_def]
    exact csSup_le_csSup hbdd_sph (hreg_ne.image _) (image_mono hreg_sub)
  · rw [refinedWidthLipConst_def]
    refine csSup_le (hs_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨u_seq, hu_reg, _, hp_lim⟩ :=
      exists_seq_mem_polytopeWidthRegSet_tendsto_localWidthLip hP hu
    have hbdd_reg : BddAbove (localWidthLip K '' polytopeWidthRegSet K) :=
      hbdd_sph.mono (image_mono hreg_sub)
    refine le_of_tendsto hp_lim (Eventually.of_forall fun k ↦ ?_)
    rw [regWidthLipConst_def]
    exact le_csSup hbdd_reg ⟨u_seq k, hu_reg k, rfl⟩

/-- **Proposition 12, Part (2)** (`arXiv:2406.12537`, Section 4.1, Proposition 12): for a convex
polytope $K$ and every unit direction $u \in S^{n-1}$, $w_K'(u) = p_K(u) \le \hat{M}_K$. -/
theorem widthUpperDeriv_eq_localWidthLip [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    widthUpperDeriv K u = localWidthLip K u ∧ localWidthLip K u ≤ refinedWidthLipConst K := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hbdd_sph : BddAbove (localWidthLip K '' sphere (0 : E) 1) :=
    ⟨widthLipConst K, by rintro _ ⟨v, hv, rfl⟩; exact localWidthLip_le_widthLipConst K hv⟩
  have hle_ref : localWidthLip K u ≤ refinedWidthLipConst K := by
    rw [refinedWidthLipConst_def]; exact le_csSup hbdd_sph ⟨u, hu, rfl⟩
  refine ⟨?_, hle_ref⟩
  rcases Nat.lt_trichotomy (Module.finrank ℝ E) 1 with h0 | h1 | h2
  · have := Module.finrank_pos (R := ℝ) (M := E)
    omega
  · have hfilt_bot : nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) = ⊥ := by
      have hemp : Metric.sphereOffAntipodalPairs E = ∅ := by
        ext ⟨w₁, w₂⟩
        simp only [Metric.mem_sphereOffAntipodalPairs, mem_empty_iff_false, iff_false, not_and]
        intro hw₁ hw₂ hne hneg
        let b := Module.finBasisOfFinrankEq ℝ E h1
        have hw₁_eq : w₁ = (b.equivFun w₁ 0) • b 0 := by
          conv_lhs => rw [← b.sum_equivFun w₁]; rw [Fin.sum_univ_one]
        have hw₂_eq : w₂ = (b.equivFun w₂ 0) • b 0 := by
          conv_lhs => rw [← b.sum_equivFun w₂]; rw [Fin.sum_univ_one]
        have hb_norm : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
        have ha1 : |b.equivFun w₁ 0| * ‖b 0‖ = 1 := by
          have := mem_sphere_zero_iff_norm.mp hw₁
          rw [hw₁_eq, norm_smul, Real.norm_eq_abs] at this; exact this
        have ha2 : |b.equivFun w₂ 0| * ‖b 0‖ = 1 := by
          have := mem_sphere_zero_iff_norm.mp hw₂
          rw [hw₂_eq, norm_smul, Real.norm_eq_abs] at this; exact this
        have habs_eq : |b.equivFun w₁ 0| = |b.equivFun w₂ 0| :=
          mul_right_cancel₀ hb_norm (ha1.trans ha2.symm)
        rcases abs_eq_abs.mp habs_eq with hpos | hneg_a
        · exact hne (by rw [hw₁_eq, hw₂_eq, hpos])
        · exact hneg (by rw [hw₁_eq, hw₂_eq, hneg_a, neg_smul])
      rw [hemp, nhdsWithin_empty]
    obtain ⟨A_m, hA_supp, B_m, hB_supp, hAB_eq⟩ :=
      exists_mem_supportFaceSet_norm_sub_eq_supportSlabDiam K u
    have hA_val : inner ℝ A_m u = K.innerSupportFun u :=
      ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K u A_m).mp hA_supp).2
    have hB_val : inner ℝ B_m (-u) = K.innerSupportFun (-u) :=
      ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-u) B_m).mp hB_supp).2
    have hw_eq : dirWidth K u = inner ℝ (A_m - B_m) u := by
      rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hA_val, ← hB_val, inner_neg_right]
      ring
    let b := Module.finBasisOfFinrankEq ℝ E h1
    have hu_eq_b : u = (b.equivFun u 0) • b 0 := by
      conv_lhs => rw [← b.sum_equivFun u]; rw [Fin.sum_univ_one]
    have hd_eq_b : A_m - B_m = (b.equivFun (A_m - B_m) 0) • b 0 := by
      conv_lhs => rw [← b.sum_equivFun (A_m - B_m)]; rw [Fin.sum_univ_one]
    have hu0_ne : b.equivFun u 0 ≠ 0 := fun h0 ↦ by
      rw [hu_eq_b, h0, zero_smul, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    have hnorm_eq : ‖A_m - B_m‖ ^ 2 = dirWidth K u ^ 2 := by
      rw [hu_eq_b, norm_smul, Real.norm_eq_abs] at hu_norm
      conv_lhs => rw [hd_eq_b, norm_smul, Real.norm_eq_abs]
      conv_rhs => rw [hw_eq, hu_eq_b, hd_eq_b, real_inner_smul_left, real_inner_smul_right]
      have hb0_sq : inner ℝ (b 0) (b 0) = ‖b 0‖ ^ 2 := real_inner_self_eq_norm_sq (b 0)
      rw [hb0_sq]
      calc (|b.equivFun (A_m - B_m) 0| * ‖b 0‖) ^ 2
          = (|b.equivFun (A_m - B_m) 0| * ‖b 0‖) ^ 2 * 1 ^ 2 := by ring
        _ = (|b.equivFun (A_m - B_m) 0| * ‖b 0‖) ^ 2 * (|b.equivFun u 0| * ‖b 0‖) ^ 2 := by
              rw [hu_norm]
        _ = (b.equivFun (A_m - B_m) 0 * (b.equivFun u 0 * ‖b 0‖ ^ 2)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
    have hp0 : localWidthLip K u = 0 := by
      rw [localWidthLip_def, ← hAB_eq, hnorm_eq, sub_self, Real.sqrt_zero]
    simp only [widthUpperDeriv_def, hfilt_bot, Filter.limsup_eq, Filter.eventually_bot,
      Set.ofPred_true, Real.sInf_univ, hp0]
  · have hneBot : (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E)).NeBot :=
      Metric.nhdsWithin_sphereOffAntipodalPairs_neBot h2 hu
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·)
        (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))
        (fun p : E × E ↦ deltaWidth K p.1 p.2) :=
      Filter.isCoboundedUnder_le_of_le _ fun p ↦ by
        rw [deltaWidth_def]; exact div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _)
    have hbdd : Filter.IsBoundedUnder (· ≤ ·)
        (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))
        (fun p : E × E ↦ deltaWidth K p.1 p.2) := by
      obtain ⟨δ, hδ, hlip⟩ := exists_local_dirWidth_lip_of_isPolytope hP hu zero_lt_one
      refine Filter.isBoundedUnder_of_eventually_le (a := localWidthLip K u + 1) ?_
      have hball : Metric.ball (u, u) δ ∈ nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (u, u) hδ)
      filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
      obtain ⟨hp1, hp2, hne, hneg⟩ := Metric.mem_sphereOffAntipodalPairs.mp hp
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
      have hd_pos : 0 < Metric.projSphereDist p.1 p.2 :=
        (Metric.projSphereDist_pos_iff hp1 hp2).mpr ⟨hne, hneg⟩
      rw [deltaWidth_def, div_le_iff₀ hd_pos]
      exact hlip p.1 hp1 p.2 hp2 (max_lt_iff.mp hdist).1 (max_lt_iff.mp hdist).2
    have hupper : widthUpperDeriv K u ≤ localWidthLip K u := by
      rw [widthUpperDeriv_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hlip⟩ := exists_local_dirWidth_lip_of_isPolytope hP hu hε
      have hev : ∀ᶠ p : E × E in nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E),
          deltaWidth K p.1 p.2 ≤ localWidthLip K u + ε := by
        have hball : Metric.ball (u, u) δ ∈ nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (u, u) hδ)
        filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
        obtain ⟨hp1, hp2, hne, hneg⟩ := Metric.mem_sphereOffAntipodalPairs.mp hp
        rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
        have hd_pos : 0 < Metric.projSphereDist p.1 p.2 :=
          (Metric.projSphereDist_pos_iff hp1 hp2).mpr ⟨hne, hneg⟩
        rw [deltaWidth_def, div_le_iff₀ hd_pos]
        exact hlip p.1 hp1 p.2 hp2 (max_lt_iff.mp hdist).1 (max_lt_iff.mp hdist).2
      exact Filter.limsup_le_of_le hcobdd hev
    have hlower : localWidthLip K u ≤ widthUpperDeriv K u := by
      obtain ⟨u_seq, hu_reg, hu_tend, hp_lim⟩ :=
        exists_seq_mem_polytopeWidthRegSet_tendsto_localWidthLip hP hu
      rw [widthUpperDeriv_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hfreq_u : ∃ᶠ p : E × E in nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E),
          localWidthLip K u - ε < deltaWidth K p.1 p.2 := by
        rw [Filter.frequently_iff]
        intro U hU
        obtain ⟨δ, hδ, hball_u⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hU)
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_tend (δ / 2) (half_pos hδ)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hp_lim (ε / 2) (half_pos hε)
        obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 / ε)
        let k : ℕ := max N₁ (max N₂ N₃)
        have hk_u : dist (u_seq k) u < δ / 2 := hN₁ k (le_max_left _ _)
        have hk_p : |localWidthLip K (u_seq k) - localWidthLip K u| < ε / 2 := by
          simpa [Real.dist_eq] using hN₂ k ((le_max_left N₂ N₃).trans (le_max_right _ _))
        have hk_eps : (1 : ℝ) / ((k : ℝ) + 1) < ε / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 2 < (k : ℝ) * ε :=
            (div_lt_iff₀ hε).mp (hN₃.trans_le (Nat.cast_le.mpr
              ((le_max_right N₂ N₃).trans (le_max_right _ _))))
          nlinarith
        obtain ⟨_, hu_pos_sub, hu_neg_sub⟩ := mem_polytopeWidthRegSet_iff.mp (hu_reg k)
        obtain ⟨A, hA_mem⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (u_seq k)
        obtain ⟨B, hB_mem⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-(u_seq k))
        have hA : Convex.supportFaceSet (K : Set E) (u_seq k) = {A} :=
          Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hu_pos_sub x hx A hA_mem))
            (singleton_subset_iff.mpr hA_mem)
        have hB : Convex.supportFaceSet (K : Set E) (-(u_seq k)) = {B} :=
          Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hu_neg_sub x hx B hB_mem))
            (singleton_subset_iff.mpr hB_mem)
        have hw_eq := (widthUpperDeriv_eq_of_mem_polytopeWidthRegSet hP (hu_reg k) hA hB).1
        rw [← localWidthLip_eq_of_singleton K hA hB] at hw_eq
        have hneBot_k := Metric.nhdsWithin_sphereOffAntipodalPairs_neBot h2
          (mem_polytopeWidthRegSet_iff.mp (hu_reg k)).1
        have hcobdd_k : Filter.IsCoboundedUnder (· ≤ ·)
            (nhdsWithin (u_seq k, u_seq k) (Metric.sphereOffAntipodalPairs E))
            (fun p : E × E ↦ deltaWidth K p.1 p.2) :=
          Filter.isCoboundedUnder_le_of_le _ fun p ↦ by
            rw [deltaWidth_def]; exact div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _)
        have hfreq_k : ∃ᶠ p : E × E in
            nhdsWithin (u_seq k, u_seq k) (Metric.sphereOffAntipodalPairs E),
            localWidthLip K (u_seq k) - (1 : ℝ) / ((k : ℝ) + 1) < deltaWidth K p.1 p.2 := by
          apply Filter.frequently_lt_of_lt_limsup hcobdd_k
          rw [← widthUpperDeriv_def, hw_eq]
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        have hself_k : ∀ᶠ p : E × E in
            nhdsWithin (u_seq k, u_seq k) (Metric.sphereOffAntipodalPairs E),
            p ∈ Metric.sphereOffAntipodalPairs E := self_mem_nhdsWithin
        have hball_k : Metric.ball (u_seq k, u_seq k) (δ / 2) ∈
            nhdsWithin (u_seq k, u_seq k) (Metric.sphereOffAntipodalPairs E) :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (half_pos hδ))
        obtain ⟨p, hp_gt, hp_mem, hp_b⟩ :=
          (hfreq_k.and_eventually (hself_k.and hball_k)).exists
        have hp_ball_u : p ∈ Metric.ball (u, u) δ := by
          rw [Metric.mem_ball]
          have hpair_u : dist (u_seq k, u_seq k) (u, u) < δ / 2 := by
            rw [Prod.dist_eq]; exact max_lt hk_u hk_u
          linarith [dist_triangle p (u_seq k, u_seq k) (u, u)]
        refine ⟨p, hball_u hp_ball_u hp_mem, ?_⟩
        linarith [(abs_lt.mp hk_p).1]
      have hle := Filter.le_limsup_of_frequently_le (hfreq_u.mono fun _ h ↦ h.le) hbdd
      linarith
    exact le_antisymm hupper hlower
/-- **Corollary 13** (`arXiv:2406.12537`, Section 4.1, Corollary 13): for a convex polytope $K$,
$$\sup_{u \ne \pm v \in S^{n-1}} \Delta w_K(u, v) = \tilde{M}_K = \hat{M}_K \le M_K.$$ -/
theorem sSup_deltaWidth_eq_regWidthLipConst [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E)) :
    sSup {r : ℝ | ∃ u ∈ sphere (0 : E) 1, ∃ v ∈ sphere (0 : E) 1,
      u ≠ v ∧ u ≠ -v ∧ r = deltaWidth K u v} = regWidthLipConst K := by
  let S : Set ℝ := {r : ℝ | ∃ u ∈ sphere (0 : E) 1, ∃ v ∈ sphere (0 : E) 1,
    u ≠ v ∧ u ≠ -v ∧ r = deltaWidth K u v}
  have hpoly_glob : ∀ u ∈ sphere (0 : E) 1, ∀ v ∈ sphere (0 : E) 1,
      |dirWidth K u - dirWidth K v| ≤ refinedWidthLipConst K * Metric.projSphereDist u v := by
    intro u hu v hv
    refine Metric.abs_sub_le_mul_projSphereDist_of_even_of_local_bound
      (continuous_dirWidth K).continuousOn (fun w _ ↦ dirWidth_neg K w)
      (refinedWidthLipConst_nonneg K) ?_ hu hv
    intro w hw ε hε
    obtain ⟨δ, hδ, hlip⟩ := exists_local_dirWidth_lip_of_isPolytope hP hw hε
    refine ⟨δ, hδ, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
    refine (hlip w' hw' w'' hw'' dw' dw'').trans ?_
    have hle := (widthUpperDeriv_eq_localWidthLip hP hw).2
    exact mul_le_mul_of_nonneg_right (by linarith) (Metric.projSphereDist_nonneg _ _)
  rcases Nat.lt_trichotomy (Module.finrank ℝ E) 1 with h0 | h1 | h2
  · have := Module.finrank_pos (R := ℝ) (M := E)
    omega
  · have hS_empty : S = ∅ := by
      ext r
      simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro u hu v hv hne hneg _
      let b := Module.finBasisOfFinrankEq ℝ E h1
      have hu_eq : u = (b.equivFun u 0) • b 0 := by
        conv_lhs => rw [← b.sum_equivFun u]; rw [Fin.sum_univ_one]
      have hv_eq : v = (b.equivFun v 0) • b 0 := by
        conv_lhs => rw [← b.sum_equivFun v]; rw [Fin.sum_univ_one]
      have hb_norm : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
      have ha1 : |b.equivFun u 0| * ‖b 0‖ = 1 := by
        have := mem_sphere_zero_iff_norm.mp hu
        rw [hu_eq, norm_smul, Real.norm_eq_abs] at this; exact this
      have ha2 : |b.equivFun v 0| * ‖b 0‖ = 1 := by
        have := mem_sphere_zero_iff_norm.mp hv
        rw [hv_eq, norm_smul, Real.norm_eq_abs] at this; exact this
      rcases abs_eq_abs.mp (mul_right_cancel₀ hb_norm (ha1.trans ha2.symm)) with hpos | hneg_a
      · exact hne (by rw [hu_eq, hv_eq, hpos])
      · exact hneg (by rw [hu_eq, hv_eq, hneg_a, neg_smul])
    have hreg_zero : regWidthLipConst K = 0 := by
      rw [regWidthLipConst_eq_refinedWidthLipConst hP, refinedWidthLipConst_def]
      have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
      refine le_antisymm ?_ ?_
      · refine csSup_le (hs_ne.image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        have h1 := (widthUpperDeriv_eq_localWidthLip hP hw).1
        rw [widthUpperDeriv_def] at h1
        have hemp : Metric.sphereOffAntipodalPairs E = ∅ := by
          ext ⟨w₁, w₂⟩
          simp only [Metric.mem_sphereOffAntipodalPairs, mem_empty_iff_false, iff_false, not_and]
          intro hw₁ hw₂ hne' hneg'
          exact (Set.ext_iff.mp hS_empty (deltaWidth K w₁ w₂)).mp
            ⟨w₁, hw₁, w₂, hw₂, hne', hneg', rfl⟩
        simp only [hemp, nhdsWithin_empty, Filter.limsup_eq, Filter.eventually_bot,
          Set.ofPred_true, Real.sInf_univ] at h1
        linarith
      · obtain ⟨w₀, hw₀⟩ := hs_ne
        have hbdd : BddAbove (localWidthLip K '' sphere (0 : E) 1) :=
          ⟨widthLipConst K, by rintro _ ⟨v, hv, rfl⟩; exact localWidthLip_le_widthLipConst K hv⟩
        exact (localWidthLip_nonneg K w₀).trans (le_csSup hbdd ⟨w₀, hw₀, rfl⟩)
    dsimp only [S] at hS_empty
    rw [hS_empty, Real.sSup_empty, hreg_zero]
  · have hS_ne : S.Nonempty := by
      obtain ⟨u₀, hu₀⟩ :=
        NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ)) |>.mpr zero_le_one
      have hneBot := Metric.nhdsWithin_sphereOffAntipodalPairs_neBot h2 hu₀
      obtain ⟨p, hp⟩ := Filter.Frequently.exists
        (Filter.Eventually.frequently (self_mem_nhdsWithin :
          ∀ᶠ p in nhdsWithin (u₀, u₀) (Metric.sphereOffAntipodalPairs E),
            p ∈ Metric.sphereOffAntipodalPairs E))
      obtain ⟨hp1, hp2, hne, hneg⟩ := Metric.mem_sphereOffAntipodalPairs.mp hp
      exact ⟨deltaWidth K p.1 p.2, p.1, hp1, p.2, hp2, hne, hneg, rfl⟩
    have hS_bdd : BddAbove S := by
      refine ⟨refinedWidthLipConst K, ?_⟩
      rintro _ ⟨u, hu, v, hv, hne, hneg, rfl⟩
      rw [deltaWidth_def, div_le_iff₀ ((Metric.projSphereDist_pos_iff hu hv).mpr ⟨hne, hneg⟩)]
      exact hpoly_glob u hu v hv
    refine le_antisymm ?_ ?_
    · rw [regWidthLipConst_eq_refinedWidthLipConst hP]
      exact csSup_le hS_ne fun _ ⟨u, hu, v, hv, hne, hneg, hr⟩ ↦ by
        rw [hr, deltaWidth_def, div_le_iff₀ ((Metric.projSphereDist_pos_iff hu hv).mpr ⟨hne, hneg⟩)]
        exact hpoly_glob u hu v hv
    · rw [regWidthLipConst_def]
      have hreg_ne : (polytopeWidthRegSet K).Nonempty := by
        obtain ⟨u₀, hu₀⟩ :=
          NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ)) |>.mpr zero_le_one
        obtain ⟨u', hu', _⟩ := exists_mem_sphere_sdiff_edges_close hP hu₀ zero_lt_one
        exact ⟨u', sphere_sdiff_iUnion_edges_subset_polytopeWidthRegSet hP hu'⟩
      refine csSup_le (hreg_ne.image _) ?_
      rintro _ ⟨u, hu_reg, rfl⟩
      have hu_sph : u ∈ sphere (0 : E) 1 := (mem_polytopeWidthRegSet_iff.mp hu_reg).1
      rw [← (widthUpperDeriv_eq_localWidthLip hP hu_sph).1, widthUpperDeriv_def]
      have hneBot := Metric.nhdsWithin_sphereOffAntipodalPairs_neBot h2 hu_sph
      have hcobdd_u : Filter.IsCoboundedUnder (· ≤ ·)
          (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))
          (fun p : E × E ↦ deltaWidth K p.1 p.2) :=
        Filter.isCoboundedUnder_le_of_le _ fun p ↦ by
          rw [deltaWidth_def]; exact div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _)
      have hev_le : ∀ᶠ p : E × E in nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E),
          deltaWidth K p.1 p.2 ≤ sSup S := by
        filter_upwards [self_mem_nhdsWithin] with p hp
        obtain ⟨hp1, hp2, hne, hneg⟩ := Metric.mem_sphereOffAntipodalPairs.mp hp
        exact le_csSup hS_bdd ⟨p.1, hp1, p.2, hp2, hne, hneg, rfl⟩
      exact Filter.limsup_le_of_le hcobdd_u hev_le

private lemma exists_local_dirWidth_lip_of_nonempty_interior [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u₀ : E} (hu₀ : u₀ ∈ sphere (0 : E) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w' ∈ sphere (0 : E) 1, ∀ w'' ∈ sphere (0 : E) 1,
      ‖w' - u₀‖ < δ → ‖w'' - u₀‖ < δ →
        |dirWidth K w' - dirWidth K w''| ≤
          (localWidthLip K u₀ + ε) * Metric.projSphereDist w' w'' := by
  obtain ⟨K_seq, hP_seq, hsub_seq, hanti_seq, hiInter_seq⟩ :=
    exists_antitone_polytope_iInter_eq hK
  have husc := upperSemicontinuousOn_localWidthLip K u₀ hu₀
    (localWidthLip K u₀ + ε / 2) (by linarith)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp husc)
  let N : Set E := Metric.closedBall u₀ (δ₀ / 2) ∩ sphere (0 : E) 1
  have hN_cpt : IsCompact N :=
    (ProperSpace.isCompact_closedBall u₀ (δ₀ / 2)).inter_right isClosed_sphere
  have hN_sub : ∀ w ∈ N, localWidthLip K w < localWidthLip K u₀ + ε / 2 := fun w hw ↦
    hball₀ ((Metric.mem_closedBall.mp hw.1).trans_lt (half_lt_self hδ₀)) hw.2
  have hex_J : ∃ J : ℕ, ∀ j ≥ J, ∀ w ∈ N, localWidthLip (K_seq j) w ≤ localWidthLip K u₀ + ε := by
    by_contra hno
    push Not at hno
    choose j_of hj_ge w_of hw_N hw_gt using hno
    let idx : ℕ → ℕ := Nat.rec (j_of 0) fun _ prev ↦ j_of (prev + 1)
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hj_ge (idx k + 1))
    let w_seq : ℕ → E := fun k ↦ w_of (idx k + 1)
    have hw_seq_N : ∀ k, w_seq k ∈ N := fun k ↦ hw_N (idx k + 1)
    obtain ⟨w_star, hw_star_N, ψ, hψ_mono, hw_sub⟩ := hN_cpt.tendsto_subseq hw_seq_N
    let σ : ℕ → ℕ := fun m ↦ idx (ψ m + 1)
    have hσ_mono : StrictMono σ := hidx_mono.comp (fun _ _ h ↦ Nat.add_lt_add_right (hψ_mono h) 1)
    have hK_anti : Antitone (fun j ↦ (K_seq j : Set E)) := antitone_nat_of_succ_le hanti_seq
    have hsub_σ : ∀ m, (K : Set E) ⊆ K_seq (σ (m + 1)) := fun m ↦ by
      have hpos : 1 ≤ σ (m + 1) :=
        Nat.succ_le_of_lt ((Nat.zero_le (σ 0)).trans_lt (hσ_mono (Nat.zero_lt_succ m)))
      rw [← Nat.sub_add_cancel hpos]
      exact hsub_seq (σ (m + 1) - 1)
    have hanti_σ : ∀ m, (K_seq (σ (m + 1)) : Set E) ⊆ K_seq (σ m) := fun m ↦
      hK_anti (hσ_mono (Nat.lt_succ_self m)).le
    have hiInter_σ : (⋂ m, (K_seq (σ m) : Set E)) = (K : Set E) := by
      rw [← hiInter_seq]
      refine Subset.antisymm (fun x hx ↦ mem_iInter.mpr fun j ↦ ?_)
        (fun x hx ↦ mem_iInter.mpr fun m ↦ mem_iInter.mp hx (σ m))
      exact hK_anti (hσ_mono.id_le j) (mem_iInter.mp hx j)
    have hbdd_σ : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun m ↦ localWidthLip (K_seq (σ m)) (w_seq (ψ m))) := by
      refine Filter.isBoundedUnder_of_eventually_le (a := maxDiam (K_seq 0))
        (Eventually.of_forall fun m ↦ ?_)
      calc localWidthLip (K_seq (σ m)) (w_seq (ψ m))
          ≤ widthLipConst (K_seq (σ m)) :=
              localWidthLip_le_widthLipConst _ (hw_seq_N (ψ m)).2
        _ ≤ maxDiam (K_seq (σ m)) := by
              rw [widthLipConst_def]
              refine Real.sqrt_le_iff.mpr ⟨maxDiam_nonneg _, ?_⟩
              nlinarith [sq_nonneg (thickness (K_seq (σ m)))]
        _ ≤ maxDiam (K_seq 0) := by
              rw [maxDiam_def, maxDiam_def]
              exact Metric.diam_mono (hK_anti (Nat.zero_le _)) (K_seq 0).isBounded
    have hge_lim : localWidthLip K u₀ + ε ≤
        Filter.limsup (fun m ↦ localWidthLip (K_seq (σ m)) (w_seq (ψ m))) atTop :=
      Filter.le_limsup_of_frequently_le
        (Eventually.of_forall fun m ↦ (hw_gt (idx (ψ m) + 1)).le).frequently hbdd_σ
    have hle_lim : Filter.limsup (fun m ↦ localWidthLip (K_seq (σ m)) (w_seq (ψ m))) atTop ≤
        localWidthLip K w_star :=
      limsup_localWidthLip_le_of_antitone_iInter hsub_σ hanti_σ hiInter_σ
        (fun m ↦ (hw_seq_N (ψ m)).2) hw_sub
    linarith [hN_sub w_star hw_star_N]
  obtain ⟨J, hJ⟩ := hex_J
  let C_pi : ℝ := Real.pi / (2 * Real.sqrt 2) + 1
  have hC_pos : 0 < C_pi := by positivity
  let δ : ℝ := min (δ₀ / (8 * C_pi)) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨δ, hδ, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  have hw'_norm : ‖w'‖ = 1 := mem_sphere_zero_iff_norm.mp hw'
  have hw''_norm : ‖w''‖ = 1 := mem_sphere_zero_iff_norm.mp hw''
  have hdiff_lt : ‖w' - w''‖ < 1 / 2 := by
    calc ‖w' - w''‖ = ‖(w' - u₀) - (w'' - u₀)‖ := by abel_nf
      _ ≤ ‖w' - u₀‖ + ‖w'' - u₀‖ := norm_sub_le _ _
      _ < δ + δ := add_lt_add dw' dw''
      _ ≤ 1 / 4 + 1 / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
      _ = 1 / 2 := by norm_num
  have hinner_nn : 0 ≤ inner ℝ w' w'' := by
    have hsq : ‖w' - w''‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w' - w'')]
    rw [norm_sub_sq_real, hw'_norm, hw''_norm] at hsq
    linarith
  let ua : sphere (0 : E) 1 := ⟨w', hw'⟩
  let vb : sphere (0 : E) 1 := ⟨w'', hw''⟩
  have hneg : ua ≠ -vb := by
    intro h
    have h1 := (Metric.inner_unitSphere_eq_neg_one_iff ua vb).2 h
    linarith
  have hpdist_lt : Metric.projSphereDist w' w'' < δ₀ / 4 := by
    have h1 := Metric.projSphereDist_le_pi_div_two_sqrt_two_mul_norm_sub hw' hw''
    have hpi : Real.pi / (2 * Real.sqrt 2) ≤ C_pi := by dsimp [C_pi]; linarith
    have hnorm_lt : ‖w' - w''‖ < δ₀ / (4 * C_pi) := by
      calc ‖w' - w''‖ = ‖(w' - u₀) - (w'' - u₀)‖ := by abel_nf
        _ ≤ ‖w' - u₀‖ + ‖w'' - u₀‖ := norm_sub_le _ _
        _ < δ + δ := add_lt_add dw' dw''
        _ ≤ δ₀ / (8 * C_pi) + δ₀ / (8 * C_pi) := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = δ₀ / (4 * C_pi) := by ring_nf
    calc Metric.projSphereDist w' w''
        ≤ (Real.pi / (2 * Real.sqrt 2)) * ‖w' - w''‖ := h1
      _ ≤ C_pi * ‖w' - w''‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
      _ < C_pi * (δ₀ / (4 * C_pi)) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
      _ = δ₀ / 4 := by field_simp [hC_pos.ne']
  have hslerp_in_N : ∀ t ∈ Icc (0 : ℝ) 1, (Metric.slerp ua vb t : E) ∈ N := by
    intro t ht
    refine ⟨Metric.mem_closedBall.mpr ?_, (Metric.slerp ua vb t).2⟩
    have hinner_st : 0 ≤ inner ℝ (Metric.slerp ua vb t : E) w' := by
      have h1 := Metric.inner_slerp_left hneg t
      have hθ0 : 0 ≤ Real.arccos (inner ℝ w' w'') := Real.arccos_nonneg _
      have hθ_pi2 : Real.arccos (inner ℝ w' w'') ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.2 hinner_nn
      have hle_pi2 : t * Real.arccos (inner ℝ w' w'') ≤ Real.pi / 2 :=
        (mul_le_of_le_one_left hθ0 ht.2).trans hθ_pi2
      have hge_0 : 0 ≤ t * Real.arccos (inner ℝ (ua : E) (vb : E)) :=
        mul_nonneg ht.1 (Real.arccos_nonneg _)
      change 0 ≤ inner ℝ (Metric.slerp ua vb t : E) (ua : E)
      rw [h1]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle_pi2⟩
    have hnorm_st : ‖(Metric.slerp ua vb t : E) - w'‖ ≤
        Metric.projSphereDist (Metric.slerp ua vb t : E) w' :=
      Metric.norm_sub_le_projSphereDist_of_inner_nonneg (Metric.slerp ua vb t).2 hw' hinner_st
    have hpdist_st : Metric.projSphereDist (Metric.slerp ua vb t : E) w' ≤
        Metric.projSphereDist w' w'' := by
      have h0 : (ua : E) = (Metric.slerp ua vb 0 : E) := by simp
      change Metric.projSphereDist (Metric.slerp ua vb t : E) (ua : E) ≤ _
      rw [h0, Metric.projSphereDist_slerp hinner_nn ht ⟨le_rfl, zero_le_one⟩, sub_zero,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (Metric.projSphereDist_nonneg _ _) ht.2
    rw [dist_eq_norm]
    calc ‖(Metric.slerp ua vb t : E) - u₀‖
        = ‖((Metric.slerp ua vb t : E) - w') + (w' - u₀)‖ := by abel_nf
      _ ≤ ‖(Metric.slerp ua vb t : E) - w'‖ + ‖w' - u₀‖ := norm_add_le _ _
      _ ≤ δ₀ / 4 + δ₀ / 8 := add_le_add (hnorm_st.trans (hpdist_st.trans hpdist_lt.le))
          ((dw'.le.trans (min_le_left _ _)).trans (by
            have hC1 : 1 ≤ C_pi := by
              dsimp [C_pi]
              linarith [div_nonneg Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
            exact div_le_div_of_nonneg_left hδ₀.le (by positivity) (by linarith)))
      _ ≤ δ₀ / 2 := by linarith
  have hpoly_step : ∀ j ≥ J, |dirWidth (K_seq j) w' - dirWidth (K_seq j) w''| ≤
      (localWidthLip K u₀ + ε) * Metric.projSphereDist w' w'' := by
    intro j hj
    have hfin_edges : {F : Set E | Convex.IsEdge (K_seq j : Set E) F}.Finite :=
      (hP_seq j).finite_faces.subset fun _ h ↦ h.1
    let EdgeIdx := {F : Set E // Convex.IsEdge (K_seq j : Set E) F}
    have : Finite EdgeIdx := hfin_edges.to_subtype
    let M : EdgeIdx → Submodule ℝ E := fun F ↦ (vectorSpan ℝ F.1)ᗮ
    let H : Set E := ⋃ F : EdgeIdx, (M F : Set E)
    have hreg_pair : ∀ {a b : E} (ha_reg : a ∈ sphere (0 : E) 1 \ H)
        (hb_sph : b ∈ sphere (0 : E) 1) (haN : a ∈ N) (hbN : b ∈ N)
        (hab_nn : 0 ≤ inner ℝ a b)
        (hslerp_N : ∀ t ∈ Icc (0 : ℝ) 1,
          (Metric.slerp ⟨a, ha_reg.1⟩ ⟨b, hb_sph⟩ t : E) ∈ N),
        |dirWidth (K_seq j) a - dirWidth (K_seq j) b| ≤
          (localWidthLip K u₀ + ε) * Metric.projSphereDist a b := by
      intro a b ha_reg hb_sph _ _ hab_nn hslerp_N
      let ua' : sphere (0 : E) 1 := ⟨a, ha_reg.1⟩
      let vb' : sphere (0 : E) 1 := ⟨b, hb_sph⟩
      have hneg' : ua' ≠ -vb' := by
        intro h
        have h1 := (Metric.inner_unitSphere_eq_neg_one_iff ua' vb').2 h
        linarith
      let F_exc : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp ua' vb' t : E) ∈ H}
      have hF_fin : F_exc.Finite := by
        have heq : F_exc = ⋃ F : EdgeIdx,
            {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp ua' vb' t : E) ∈ M F} := by
          ext t; simp [F_exc, H]
        rw [heq]
        refine Set.finite_iUnion fun F ↦ finite_slerp_mem_submodule_rc hab_nn fun haM ↦ ha_reg.2 ?_
        exact mem_iUnion.mpr ⟨F, haM⟩
      have himg : ((fun t : ℝ ↦ (Metric.slerp ua' vb' t : E)) '' Icc 0 1) ⊆ sphere (0 : E) 1 := by
        rintro _ ⟨t, _, rfl⟩; exact (Metric.slerp ua' vb' t).2
      refine Metric.abs_sub_le_mul_projSphereDist_of_slerp_local_bound (u := ua') (v := vb') hab_nn
        ((continuous_dirWidth (K_seq j)).continuousOn.mono himg) hF_fin
        (by linarith [localWidthLip_nonneg K u₀]) ?_
      intro t ht η hη
      have ht_notH : (Metric.slerp ua' vb' t : E) ∉ H := fun htH ↦ ht.2 ⟨ht.1, htH⟩
      have ht_reg : (Metric.slerp ua' vb' t : E) ∈ polytopeWidthRegSet (K_seq j) :=
        sphere_sdiff_iUnion_edges_subset_polytopeWidthRegSet (hP_seq j)
          ⟨(Metric.slerp ua' vb' t).2, ht_notH⟩
      have ht_le : localWidthLip (K_seq j) (Metric.slerp ua' vb' t : E) ≤ localWidthLip K u₀ + ε :=
        hJ j hj _ (hslerp_N t ht.1)
      obtain ⟨_, hw_pos_sub, hw_neg_sub⟩ := mem_polytopeWidthRegSet_iff.mp ht_reg
      obtain ⟨A, hA_mem⟩ :=
        Convex.supportFaceSet_nonempty (K_seq j).isCompact (K_seq j).nonempty
          (Metric.slerp ua' vb' t : E)
      obtain ⟨B, hB_mem⟩ :=
        Convex.supportFaceSet_nonempty (K_seq j).isCompact (K_seq j).nonempty
          (-(Metric.slerp ua' vb' t : E))
      have hA : Convex.supportFaceSet (K_seq j : Set E) (Metric.slerp ua' vb' t : E) = {A} :=
        Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hw_pos_sub x hx A hA_mem))
          (singleton_subset_iff.mpr hA_mem)
      have hB : Convex.supportFaceSet (K_seq j : Set E) (-(Metric.slerp ua' vb' t : E)) = {B} :=
        Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hw_neg_sub x hx B hB_mem))
          (singleton_subset_iff.mpr hB_mem)
      let w_t : E := (Metric.slerp ua' vb' t : E)
      have hw_t_norm : ‖w_t‖ = 1 := mem_sphere_zero_iff_norm.mp (Metric.slerp ua' vb' t).2
      have hA_supp : inner ℝ A w_t = (K_seq j).innerSupportFun w_t :=
        ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun (K_seq j) w_t A).mp hA_mem).2
      have hB_supp : inner ℝ B (-w_t) = (K_seq j).innerSupportFun (-w_t) :=
        ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun (K_seq j) (-w_t) B).mp
          hB_mem).2
      have hw_eq : dirWidth (K_seq j) w_t = inner ℝ (A - B) w_t := by
        rw [dirWidth_def, (K_seq j).innerWidth_def, inner_sub_left, hA_supp, ← hB_supp,
          inner_neg_right]
        ring
      let c_t : ℝ := dirWidth (K_seq j) w_t
      let z_t : E := (A - B) - c_t • w_t
      have hzu_t : inner ℝ z_t w_t = 0 := by
        dsimp [z_t, c_t]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hw_t_norm, hw_eq]; ring
      have hdecomp_t : z_t + c_t • w_t = A - B := sub_add_cancel (A - B) (c_t • w_t)
      have hpyth_t : ‖A - B‖ ^ 2 = ‖z_t‖ ^ 2 + dirWidth (K_seq j) w_t ^ 2 := by
        have horth : inner ℝ z_t (c_t • w_t) = 0 := by rw [real_inner_smul_right, hzu_t, mul_zero]
        rw [← hdecomp_t, norm_add_sq_real, horth, norm_smul,
          Real.norm_of_nonneg (dirWidth_nonneg (K_seq j) w_t), hw_t_norm, mul_one]
        ring
      have hz_eq_t : ‖z_t‖ = localWidthLip (K_seq j) w_t := by
        rw [localWidthLip_eq_of_singleton (K_seq j) hA hB, hpyth_t, add_sub_cancel_right,
          Real.sqrt_sq (norm_nonneg z_t)]
      have hevA := eventually_supportFaceSet_eq_singleton_rc (hP_seq j) hA
      have hevB : ∀ᶠ y in nhds w_t, Convex.supportFaceSet (K_seq j : Set E) (-y) = {B} :=
        continuous_neg.continuousAt.eventually
          (eventually_supportFaceSet_eq_singleton_rc (hP_seq j) hB)
      have hw_near : ∀ᶠ y in nhds w_t, dirWidth (K_seq j) y = inner ℝ (A - B) y := by
        filter_upwards [hevA, hevB] with y hyA hyB
        have hAy : inner ℝ A y = (K_seq j).innerSupportFun y :=
          ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun (K_seq j) y A).mp
            (hyA ▸ mem_singleton A)).2
        have hBy : inner ℝ B (-y) = (K_seq j).innerSupportFun (-y) :=
          ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun (K_seq j) (-y) B).mp
            (hyB ▸ mem_singleton B)).2
        rw [dirWidth_def, (K_seq j).innerWidth_def, inner_sub_left, hAy, ← hBy, inner_neg_right]
        ring
      have hev_p1 : ∀ᶠ p : E × E in nhds (w_t, w_t),
          dirWidth (K_seq j) p.1 = inner ℝ (A - B) p.1 :=
        (continuous_fst.continuousAt (x := (w_t, w_t))).tendsto.eventually hw_near
      have hev_p2 : ∀ᶠ p : E × E in nhds (w_t, w_t),
          dirWidth (K_seq j) p.2 = inner ℝ (A - B) p.2 :=
        (continuous_snd.continuousAt (x := (w_t, w_t))).tendsto.eventually hw_near
      have hdiff_t : ∀ᶠ p : E × E in nhdsWithin (w_t, w_t) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
          |dirWidth (K_seq j) p.1 - dirWidth (K_seq j) p.2| ≤
            (1 : ℝ) * 1 * |inner ℝ (z_t + c_t • w_t) (p.1 - p.2)| := by
        filter_upwards [nhdsWithin_le_nhds (hev_p1.and hev_p2)] with p hp
        rw [hp.1, hp.2, hdecomp_t, ← inner_sub_right, one_mul, one_mul]
      obtain ⟨δ_t, hδ_t, hlip_t⟩ := local_projSphereDist_bound_of_ortho_decomp
        continuousWithinAt_const (fun _ _ ↦ zero_le_one) hdiff_t η hη
      obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.continuousAt_iff.mp
        (Metric.continuousAt_coe_slerp hneg' t) δ_t hδ_t
      refine ⟨δ_s, hδ_s, fun t' ht' t'' ht'' d1 d2 ↦ ?_⟩
      have hw1 : ‖(Metric.slerp ua' vb' t' : E) - w_t‖ < δ_t := by
        have hd1 : dist (ua', vb', t') (ua', vb', t) < δ_s := by
          simpa [Prod.dist_eq, Real.dist_eq] using d1
        simpa [dist_eq_norm, w_t] using hball_s hd1
      have hw2 : ‖(Metric.slerp ua' vb' t'' : E) - w_t‖ < δ_t := by
        have hd2 : dist (ua', vb', t'') (ua', vb', t) < δ_s := by
          simpa [Prod.dist_eq, Real.dist_eq] using d2
        simpa [dist_eq_norm, w_t] using hball_s hd2
      refine (hlip_t (Metric.slerp ua' vb' t' : E) (Metric.slerp ua' vb' t').2
        (Metric.slerp ua' vb' t'' : E) (Metric.slerp ua' vb' t'').2 hw1 hw2).trans ?_
      rw [one_pow, one_mul, hz_eq_t]
      exact mul_le_mul_of_nonneg_right (by linarith) (Metric.projSphereDist_nonneg _ _)
    have hex_a : ∀ k : ℕ, ∃ a ∈ sphere (0 : E) 1 \ H,
        ‖a - w'‖ < min (δ - ‖w' - u₀‖) ((1 : ℝ) / (k + 1)) := fun k ↦
      exists_mem_sphere_sdiff_edges_close (hP_seq j) hw'
        (lt_min (sub_pos.mpr dw') (by positivity))
    choose a ha_reg ha_dist using hex_a
    have ha_tend : Tendsto a atTop (nhds w') := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N_η, hN_η⟩ := exists_nat_gt (1 / η)
      refine ⟨N_η, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      refine (ha_dist k).trans_le ((min_le_right _ _).trans ?_)
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).mp (hN_η.trans_le (Nat.cast_le.mpr hk))
      linarith
    have ha_near : ∀ k, ‖a k - u₀‖ < δ := fun k ↦ by
      calc ‖a k - u₀‖ = ‖(a k - w') + (w' - u₀)‖ := by abel_nf
        _ ≤ ‖a k - w'‖ + ‖w' - u₀‖ := norm_add_le _ _
        _ < (δ - ‖w' - u₀‖) + ‖w' - u₀‖ :=
            add_lt_add_left ((ha_dist k).trans_le (min_le_left _ _)) _
        _ = δ := sub_add_cancel _ _
    have hlhs : Tendsto (fun k ↦ |dirWidth (K_seq j) (a k) - dirWidth (K_seq j) w''|) atTop
        (nhds |dirWidth (K_seq j) w' - dirWidth (K_seq j) w''|) :=
      ((((continuous_dirWidth (K_seq j)).continuousAt (x := w')).tendsto.comp ha_tend).sub
        tendsto_const_nhds).abs
    have hrhs : Tendsto
        (fun k ↦ (localWidthLip K u₀ + ε) * Metric.projSphereDist (a k) w'') atTop
        (nhds ((localWidthLip K u₀ + ε) * Metric.projSphereDist w' w'')) := by
      refine tendsto_const_nhds.mul ?_
      have hpair : Tendsto (fun k ↦ (a k, w'')) atTop (nhds (w', w'')) := by
        rw [nhds_prod_eq]; exact ha_tend.prodMk tendsto_const_nhds
      exact (Metric.continuous_projSphereDist.continuousAt (x := (w', w''))).tendsto.comp hpair
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
    have hC1 : 1 ≤ C_pi := by
      dsimp [C_pi]
      linarith [div_nonneg Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
    have hδ_le_8 : δ ≤ δ₀ / 8 :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_left hδ₀.le (by positivity) (by linarith))
    have ha_k_N : a k ∈ N :=
      ⟨Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (ha_near k).le.trans (hδ_le_8.trans (by linarith))),
       (ha_reg k).1⟩
    have hw''_N : w'' ∈ N :=
      ⟨Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact dw''.le.trans (hδ_le_8.trans (by linarith))), hw''⟩
    have hak_w''_nn : 0 ≤ inner ℝ (a k) w'' := by
      have hdiff_ak : ‖a k - w''‖ < 1 / 2 := by
        calc ‖a k - w''‖ = ‖(a k - u₀) - (w'' - u₀)‖ := by abel_nf
          _ ≤ ‖a k - u₀‖ + ‖w'' - u₀‖ := norm_sub_le _ _
          _ < δ + δ := add_lt_add (ha_near k) dw''
          _ ≤ 1 / 4 + 1 / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
          _ = 1 / 2 := by norm_num
      have hsq : ‖a k - w''‖ ^ 2 < 1 := by nlinarith [norm_nonneg (a k - w'')]
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (ha_reg k).1, hw''_norm] at hsq
      linarith
    have hpdist_ak : Metric.projSphereDist (a k) w'' < δ₀ / 4 := by
      have h1 := Metric.projSphereDist_le_pi_div_two_sqrt_two_mul_norm_sub (ha_reg k).1 hw''
      have hpi : Real.pi / (2 * Real.sqrt 2) ≤ C_pi := by dsimp [C_pi]; linarith
      have hnorm_lt : ‖a k - w''‖ < δ₀ / (4 * C_pi) := by
        calc ‖a k - w''‖ = ‖(a k - u₀) - (w'' - u₀)‖ := by abel_nf
          _ ≤ ‖a k - u₀‖ + ‖w'' - u₀‖ := norm_sub_le _ _
          _ < δ + δ := add_lt_add (ha_near k) dw''
          _ ≤ δ₀ / (8 * C_pi) + δ₀ / (8 * C_pi) := add_le_add (min_le_left _ _) (min_le_left _ _)
          _ = δ₀ / (4 * C_pi) := by ring_nf
      calc Metric.projSphereDist (a k) w''
          ≤ (Real.pi / (2 * Real.sqrt 2)) * ‖a k - w''‖ := h1
        _ ≤ C_pi * ‖a k - w''‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
        _ < C_pi * (δ₀ / (4 * C_pi)) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
        _ = δ₀ / 4 := by field_simp [hC_pos.ne']
    refine hreg_pair (ha_reg k) hw'' ha_k_N hw''_N hak_w''_nn fun t ht ↦ ?_
    refine ⟨Metric.mem_closedBall.mpr ?_, (Metric.slerp _ _ t).2⟩
    let ua_k : sphere (0 : E) 1 := ⟨a k, (ha_reg k).1⟩
    have hneg_k : ua_k ≠ -vb := by
      intro h
      have h1 := (Metric.inner_unitSphere_eq_neg_one_iff ua_k vb).2 h
      linarith
    have hinner_st : 0 ≤ inner ℝ (Metric.slerp ua_k vb t : E) (a k) := by
      have h1 := Metric.inner_slerp_left hneg_k t
      have hθ0 : 0 ≤ Real.arccos (inner ℝ (a k) w'') := Real.arccos_nonneg _
      have hθ_pi2 : Real.arccos (inner ℝ (a k) w'') ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.2 hak_w''_nn
      have hle_pi2 : t * Real.arccos (inner ℝ (a k) w'') ≤ Real.pi / 2 :=
        (mul_le_of_le_one_left hθ0 ht.2).trans hθ_pi2
      have hge_0 : 0 ≤ t * Real.arccos (inner ℝ (ua_k : E) (vb : E)) :=
        mul_nonneg ht.1 (Real.arccos_nonneg _)
      change 0 ≤ inner ℝ (Metric.slerp ua_k vb t : E) (ua_k : E)
      rw [h1]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle_pi2⟩
    have hnorm_st : ‖(Metric.slerp ua_k vb t : E) - a k‖ ≤
        Metric.projSphereDist (Metric.slerp ua_k vb t : E) (a k) :=
      Metric.norm_sub_le_projSphereDist_of_inner_nonneg (Metric.slerp ua_k vb t).2 (ha_reg k).1
        hinner_st
    have hpdist_st : Metric.projSphereDist (Metric.slerp ua_k vb t : E) (a k) ≤
        Metric.projSphereDist (a k) w'' := by
      have h0 : (ua_k : E) = (Metric.slerp ua_k vb 0 : E) := by simp
      change Metric.projSphereDist (Metric.slerp ua_k vb t : E) (ua_k : E) ≤ _
      rw [h0, Metric.projSphereDist_slerp hak_w''_nn ht ⟨le_rfl, zero_le_one⟩, sub_zero,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (Metric.projSphereDist_nonneg _ _) ht.2
    rw [dist_eq_norm]
    calc ‖(Metric.slerp ua_k vb t : E) - u₀‖
        = ‖((Metric.slerp ua_k vb t : E) - a k) + (a k - u₀)‖ := by abel_nf
      _ ≤ ‖(Metric.slerp ua_k vb t : E) - a k‖ + ‖a k - u₀‖ := norm_add_le _ _
      _ ≤ δ₀ / 4 + δ₀ / 8 := add_le_add (hnorm_st.trans (hpdist_st.trans hpdist_ak.le))
          ((ha_near k).le.trans hδ_le_8)
      _ ≤ δ₀ / 2 := by linarith
  have hlhs_w : Tendsto (fun j ↦ |dirWidth (K_seq j) w' - dirWidth (K_seq j) w''|) atTop
      (nhds |dirWidth K w' - dirWidth K w''|) :=
    ((tendsto_dirWidth_of_antitone_iInter hsub_seq hanti_seq hiInter_seq w').sub
      (tendsto_dirWidth_of_antitone_iInter hsub_seq hanti_seq hiInter_seq w'')).abs
  exact le_of_tendsto hlhs_w
    (Eventually.mono (eventually_ge_atTop J) fun j hj ↦ hpoly_step j hj)

/-- **Proposition 14, Part (1)** (`arXiv:2406.12537`, Section 4.1, Proposition 14): for any convex
body $K$ with nonempty interior and all $u, v \in S^{n-1}$,
$$|w_K(u) - w_K(v)| \le \hat{M}_K\,\rho(u, v).$$ -/
theorem abs_dirWidth_sub_le_mul_projSphereDist_refined [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    |dirWidth K u - dirWidth K v| ≤ refinedWidthLipConst K * Metric.projSphereDist u v := by
  refine Metric.abs_sub_le_mul_projSphereDist_of_even_of_local_bound
    (continuous_dirWidth K).continuousOn (fun w _ ↦ dirWidth_neg K w)
    (refinedWidthLipConst_nonneg K) ?_ hu hv
  intro u₀ hu₀ ε hε
  obtain ⟨δ, hδ, hlip⟩ := exists_local_dirWidth_lip_of_nonempty_interior hK hu₀ hε
  have hbdd_sph : BddAbove (localWidthLip K '' sphere (0 : E) 1) :=
    ⟨widthLipConst K, by rintro _ ⟨w, hw, rfl⟩; exact localWidthLip_le_widthLipConst K hw⟩
  have hle_hat : localWidthLip K u₀ ≤ refinedWidthLipConst K := by
    rw [refinedWidthLipConst_def]; exact le_csSup hbdd_sph ⟨u₀, hu₀, rfl⟩
  refine ⟨δ, hδ, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  exact (hlip w' hw' w'' hw'' dw' dw'').trans
    (mul_le_mul_of_nonneg_right (by linarith) (Metric.projSphereDist_nonneg _ _))

/-- **Proposition 14, Part (1) (quotient form)** (`arXiv:2406.12537`, Section 4.1, Proposition 14):
for any convex body $K$ with nonempty interior and all $u, v \in S^{n-1}$ with $u \ne \pm v$,
$$\Delta w_K(u, v) \le \hat{M}_K.$$ -/
theorem deltaWidth_le_refinedWidthLipConst [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1)
    (hne : u ≠ v) (hneg : u ≠ -v) :
    deltaWidth K u v ≤ refinedWidthLipConst K := by
  rw [deltaWidth_def, div_le_iff₀ ((Metric.projSphereDist_pos_iff hu hv).mpr ⟨hne, hneg⟩)]
  exact abs_dirWidth_sub_le_mul_projSphereDist_refined hK hu hv

/-- **Proposition 14, Part (2)** (`arXiv:2406.12537`, Section 4.1, Proposition 14): for any convex
body $K$ with nonempty interior and every $u \in S^{n-1}$, $w_K'(u) \le p_K(u)$. -/
theorem widthUpperDeriv_le_localWidthLip [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    widthUpperDeriv K u ≤ localWidthLip K u := by
  by_cases h2 : 2 ≤ Module.finrank ℝ E
  · have hneBot := Metric.nhdsWithin_sphereOffAntipodalPairs_neBot h2 hu
    rw [widthUpperDeriv_def]
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·)
        (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))
        (fun p : E × E ↦ deltaWidth K p.1 p.2) :=
      Filter.isCoboundedUnder_le_of_le _ fun p ↦ by
        rw [deltaWidth_def]; exact div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hlip⟩ := exists_local_dirWidth_lip_of_nonempty_interior hK hu hε
    have hev : ∀ᶠ p : E × E in nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E),
        deltaWidth K p.1 p.2 ≤ localWidthLip K u + ε := by
      have hball : Metric.ball (u, u) δ ∈ nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (u, u) hδ)
      filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
      obtain ⟨hp1, hp2, hne, hneg⟩ := Metric.mem_sphereOffAntipodalPairs.mp hp
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
      have hd_pos : 0 < Metric.projSphereDist p.1 p.2 :=
        (Metric.projSphereDist_pos_iff hp1 hp2).mpr ⟨hne, hneg⟩
      rw [deltaWidth_def, div_le_iff₀ hd_pos]
      exact hlip p.1 hp1 p.2 hp2 (max_lt_iff.mp hdist).1 (max_lt_iff.mp hdist).2
    exact Filter.limsup_le_of_le hcobdd hev
  · have hfr1 : Module.finrank ℝ E = 1 := by
      have := Module.finrank_pos (R := ℝ) (M := E)
      omega
    have hemp : Metric.sphereOffAntipodalPairs E = ∅ := by
      ext ⟨w₁, w₂⟩
      simp only [Metric.mem_sphereOffAntipodalPairs, mem_empty_iff_false, iff_false, not_and]
      intro hw₁ hw₂ hne hneg
      let b := Module.finBasisOfFinrankEq ℝ E hfr1
      have hb_norm : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
      have hw₁_eq : w₁ = b.equivFun w₁ 0 • b 0 := by
        conv_lhs => rw [← b.sum_equivFun w₁]
        rw [Fin.sum_univ_one]
      have hw₂_eq : w₂ = b.equivFun w₂ 0 • b 0 := by
        conv_lhs => rw [← b.sum_equivFun w₂]
        rw [Fin.sum_univ_one]
      have ha1 : |b.equivFun w₁ 0| * ‖b 0‖ = 1 := by
        have := mem_sphere_zero_iff_norm.mp hw₁
        rw [hw₁_eq, norm_smul, Real.norm_eq_abs] at this; exact this
      have ha2 : |b.equivFun w₂ 0| * ‖b 0‖ = 1 := by
        have := mem_sphere_zero_iff_norm.mp hw₂
        rw [hw₂_eq, norm_smul, Real.norm_eq_abs] at this; exact this
      rcases abs_eq_abs.mp (mul_right_cancel₀ hb_norm (ha1.trans ha2.symm)) with hpos | hneg_a
      · exact hne (by rw [hw₁_eq, hw₂_eq, hpos])
      · exact hneg (by rw [hw₁_eq, hw₂_eq, hneg_a, neg_smul])
    simp only [widthUpperDeriv_def, hemp, nhdsWithin_empty, Filter.limsup_eq, Filter.eventually_bot,
      Set.ofPred_true, Real.sInf_univ]
    exact localWidthLip_nonneg K u

end WidthRefinementBounds

end Papers.arxiv_2406_12537
