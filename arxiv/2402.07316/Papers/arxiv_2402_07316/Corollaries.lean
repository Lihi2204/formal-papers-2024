module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.TwoScaleLemma12
public import Papers.arxiv_2402_07316.ThreeVortexStability
public import Papers.arxiv_2402_07316.FiniteTimeStability
public import Papers.arxiv_2402_07316.SlowGrowth

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max

/-!
# Section 7 Global Self-Similar Spiraling Cluster Stability

Formalization of Section 7 Corollary 16 (`\label{corr:spiral}`, `pointvorticesedited.tex`
L611–613) from `arXiv:2402.07316` (*Bounds on Growth and Impossibility of Collapse for Point
Vortex Systems*) under standard Lean axioms:

* **General three-cluster global stability (`corollary16_of_partition`)**: replacing each vortex
  `i ∈ Fin 3` of a self-similarly expanding three-vortex solution `(m, z)` by a cluster `S i`
  satisfying `SubsetOrderMassCondition (κ i) m_full (S i)` with `slowGrowthKappa (S i).card ≤ κ i`
  yields global forward existence on `[0, ∞)`, sub-diffusive intra-cluster growth
  `‖y t k₁ - y t k₂‖ ≤ (1 + t) ^ a` (`a < 1 / 2`) for all `t ≥ 0` and `t ^ a'` (`a' < 1 / 2`)
  for all sufficiently large `t ≥ T₁`, and `c * √(1 + t)` inter-cluster separation.
* **Order & simple mass specializations**: `corollary16_orderMass` (`OrderMassCondition`) and
  `corollary16_simpleMass` (`SimpleMassCondition`, Condition 10).
* **Mixed-sign concrete instantiation (`exists_corollary16_witness`)** on the explicit
  three-vortex self-similarly expanding system `(selfSimilarMasses, selfSimilarExpandSol)` with a
  mixed-sign 4-vortex cluster.
* **Initial-time remark (`not_diam_le_rpow_at_zero`)**: shows that the literal `t ^ a` bound in
  `\label{corr:spiral}` fails at `t = 0` (`(0 : ℝ) ^ a = 0`) whenever any cluster contains two
  distinct vortices, justifying `(1 + t) ^ a` globally and `t ^ a'` for `t ≥ T₁`.

## Source correspondence

Compiled source `pointvorticesedited.tex` (`arXiv:2402.07316`):
* Section 7, Corollary 16 (`\label{corr:spiral}`, L611–613): `corollary16_of_partition`,
  `corollary16_orderMass`, `corollary16_simpleMass`, `exists_corollary16_witness`.

## Formalization notes

* The statement of Corollary 16 (`pointvorticesedited.tex` L611–613) writes "at all times $t$,
  we will have three clusters, each of diameter at most $t^a$ for some $a < 1/2$ and with the
  distance between clusters being at least $c\sqrt{t}$". At $t = 0$ with $a > 0$, $0^a = 0$,
  which cannot upper-bound nonzero diameters (`not_diam_le_rpow_at_zero`); the formalization
  proves `(1 + t) ^ a` (and `c * √(1 + t)`) for all `t ≥ 0` and `t ^ a'` (with `a < a' < 1/2`,
  and `c * √t`) for all `t ≥ T₁ ≥ 1`, alongside explicit collision-free initial positions.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Real Set
open scoped Topology

/-! ### Singleton Cluster Partition and Scaling Helpers -/

section Helpers

private lemma isSubclusterPartition_singleton_finset {M : ℕ} (S : Finset (Fin M)) :
    IsSubclusterPartition S (fun r : Fin S.card ↦ ({(S.equivFin.symm r).1} : Finset (Fin M))) := by
  refine isSubclusterPartition_iff.mpr ⟨fun _ ↦ Finset.singleton_nonempty _, fun i j hij ↦
    Finset.disjoint_singleton.mpr fun h ↦ hij (S.equivFin.symm.injective (Subtype.ext h)), ?_⟩
  ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (S.equivFin.symm r).2, fun hp ↦ ⟨S.equivFin ⟨p, hp⟩, by simp⟩⟩

private lemma simpleMassCondition_smul_pos {n h : ℕ} {κ c : ℝ} {m : Fin n → ℝ}
    (hc : 0 < c) (hm : SimpleMassCondition κ h m) :
    SimpleMassCondition κ h (fun i ↦ c * m i) := by
  rcases simpleMassCondition_iff.mp hm with ⟨hn, hneg, hpos, hgap⟩
  refine simpleMassCondition_iff.mpr ⟨hn, fun i hi ↦ mul_neg_of_pos_of_neg hc (hneg i hi),
    fun j hj ↦ mul_pos hc (hpos j hj), fun i j hi hj ↦ ?_⟩
  rw [abs_mul, abs_of_pos hc, ← mul_assoc, mul_comm κ c, mul_assoc]
  exact mul_lt_mul_of_pos_left (hgap i j hi hj) hc

private lemma exists_min_dist_config {M : ℕ} {y₀ : Fin M → ℂ} (hy₀ : y₀ ∈ vortexConfigSpace (Fin M))
    {p₀ q₀ : Fin M} (hpq : p₀ ≠ q₀) :
    ∃ d_min > (0 : ℝ), ∀ p q : Fin M, p ≠ q → d_min ≤ ‖y₀ p - y₀ q‖ := by
  let Pairs := Finset.univ.filter fun p : Fin M × Fin M ↦ p.1 ≠ p.2
  have hne : Pairs.Nonempty := ⟨(p₀, q₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image Pairs (fun p ↦ ‖y₀ p.1 - y₀ p.2‖) hne
  have hm_pos : 0 < ‖y₀ m.1 - y₀ m.2‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (mem_vortexConfigSpace_iff.mp hy₀ (Finset.mem_filter.mp hm_mem).2))
  exact ⟨‖y₀ m.1 - y₀ m.2‖, hm_pos, fun p q hpq' ↦
    hm_min (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq'⟩)⟩

end Helpers

/-! ### Corollary 16: Global Stability of Perturbed Self-Similar Expanding Systems -/

section CorollarySixteen

/-- **Corollary 16 (`\label{corr:spiral}`, general partition form)**: replacing each vortex of a
self-similarly expanding three-vortex solution `(m, z)` by a cluster `S i` of mass `m i`
satisfying `SubsetOrderMassCondition (κ i) m_full (S i)` (`slowGrowthKappa (S i).card ≤ κ i`)
yields a global forward solution on `[0, ∞)` with intra-cluster growth `≤ (1 + t) ^ a` (`a < 1/2`)
and late-time growth `≤ t ^ a'` (`a' < 1/2`), together with `c √(1 + t)` inter-cluster
separation. -/
theorem corollary16_of_partition {M : ℕ} {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    (hz : IsSelfSimilarExpandingThreeVortex m z) {m_full : Fin M → ℝ}
    {S : Fin 3 → Finset (Fin M)} (hS_ne : ∀ i : Fin 3, (S i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hcover : Finset.biUnion Finset.univ S = Finset.univ)
    (hmS : ∀ i : Fin 3, subsetMass m_full (S i) = m i)
    {κ : Fin 3 → ℝ} (hκ : ∀ i : Fin 3, slowGrowthKappa (S i).card ≤ κ i)
    (hm : ∀ i : Fin 3, SubsetOrderMassCondition (κ i) m_full (S i)) :
    ∃ (a a' c δ₀ : ℝ), 0 < a ∧ a < 1 / 2 ∧ a < a' ∧ a' < 1 / 2 ∧ 0 < c ∧ 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ y₀ : Fin M → ℂ, y₀ ∈ vortexConfigSpace (Fin M) →
          (∀ i : Fin 3, ∀ k ∈ S i, ‖y₀ k - z 0 i‖ ≤ δ) →
          ∃ y : ℝ → Fin M → ℂ,
            y 0 = y₀ ∧
            IsPointVortexSolOn m_full (Ici 0) y ∧
            (∀ t ≥ (0 : ℝ),
              (∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i, ‖y t k₁ - y t k₂‖ ≤ (1 + t) ^ a) ∧
              (∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ S i, ∀ k₂ ∈ S j,
                c * Real.sqrt (1 + t) ≤ ‖y t k₁ - y t k₂‖)) ∧
            ∃ T₁ ≥ (1 : ℝ), ∀ t ≥ T₁,
              (∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i, ‖y t k₁ - y t k₂‖ ≤ t ^ a') ∧
              (∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ S i, ∀ k₂ ∈ S j,
                c * Real.sqrt t ≤ ‖y t k₁ - y t k₂‖) := by
  let α : ℝ := max (slowGrowthAlpha (S 0).card (S 0).card)
    (max (slowGrowthAlpha (S 1).card (S 1).card) (slowGrowthAlpha (S 2).card (S 2).card))
  have hα_ge : ∀ i : Fin 3, slowGrowthAlpha (S i).card (S i).card ≤ α := fun i ↦ by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have h2α : 2 ≤ α := (two_le_slowGrowthAlpha (S 0).card (S 0).card).trans (hα_ge 0)
  let a : ℝ := 1 / 2 - 1 / (4 * α)
  let a' : ℝ := (a + 1 / 2) / 2
  let ε : ℝ := 1 / (8 * α)
  have ha0 : 0 < a := by
    have : 1 / (4 * α) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    dsimp [a]; linarith
  have ha12 : a < 1 / 2 := by dsimp [a]; linarith [show (0 : ℝ) < 1 / (4 * α) by positivity]
  have haa' : a < a' := by dsimp [a']; linarith
  have ha'12 : a' < 1 / 2 := by dsimp [a']; linarith
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have ha_le_eps : a ≤ 1 / 2 - ε := by
    have : ε ≤ 1 / (4 * α) := by dsimp [ε]; gcongr; norm_num
    dsimp [a]; linarith
  have hα_mul : α * (1 / 2 - a) = 1 / 4 := by
    dsimp [a]; have : α ≠ 0 := by linarith
    field_simp; ring
  have hm_ne : ∀ k : Fin M, m_full k ≠ 0 := fun k ↦ by
    obtain ⟨i, _, hk⟩ := Finset.mem_biUnion.mp (hcover.symm ▸ Finset.mem_univ k)
    have hκ_i := (cast_lt_slowGrowthKappa (S i).card).trans_le (hκ i)
    simpa [subsetMass_apply] using (hm i).subsetMass_ne_zero hκ_i
      (Finset.singleton_subset_iff.mpr hk) (Finset.singleton_nonempty k)
  obtain ⟨δ_stb, c_exp, C_upper, hδ_stb, hc_exp, _, hexp_bd⟩ :=
    three_cluster_expansion_bound hz hS_ne hdisj hcover hmS ha0 ha12
  let c_out : ℝ := c_exp / 2; have hc_out : 0 < c_out := half_pos hc_exp
  let K_drv : ℝ := twoScaleOuterDerivConst m_full / (c_out ^ 4 * (1 - 2 * a))
  have hK_drv : 0 < K_drv := div_pos (twoScaleOuterDerivConst_pos m_full)
    (mul_pos (pow_pos hc_out 4) (by linarith))
  let C_cl : ℝ := twoScaleClusterConst m_full; have hC_cl : 0 < C_cl := twoScaleClusterConst_pos _
  let δ₁ : ℝ := min (min δ_stb 1) (min (c_out / (2 * C_cl)) (Real.sqrt K_drv⁻¹))
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min hδ_stb zero_lt_one)
    (lt_min (div_pos hc_out (by positivity)) (Real.sqrt_pos.mpr (inv_pos.mpr hK_drv)))
  have hδ₁_stb : δ₁ ≤ δ_stb := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₁_one : δ₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₁_c : 2 * C_cl * δ₁ ≤ c_out := by
    have h1 := (min_le_right (min δ_stb 1) _).trans
      (min_le_left (c_out / (2 * C_cl)) (Real.sqrt K_drv⁻¹))
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hδ₁_E : twoScaleOuterDerivConst m_full * δ₁ ^ 2 / (c_out ^ 4 * (1 - 2 * a)) ≤ 1 := by
    have h1 := pow_le_pow_left₀ hδ₁_pos.le
      ((min_le_right (min δ_stb 1) _).trans
        (min_le_right (c_out / (2 * C_cl)) (Real.sqrt K_drv⁻¹))) 2
    rw [Real.sq_sqrt (inv_nonneg.mpr hK_drv.le)] at h1
    have h2 : K_drv * δ₁ ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left h1 hK_drv.le).trans_eq (mul_inv_cancel₀ hK_drv.ne')
    simpa only [K_drv, div_mul_eq_mul_div] using h2
  let M_L : ℝ := max 2 (max (twoScaleLemma12Threshold m_full ε) (C_cl ^ 2))
  have hML_ge2 : 2 ≤ M_L := le_max_left _ _
  have hML_th : twoScaleLemma12Threshold m_full ε ≤ M_L :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hML_C2 : C_cl ^ 2 ≤ M_L := (le_max_right _ _).trans (le_max_right _ _)
  have hML_gt1 : 1 < M_L := by linarith
  let m₀ : ℝ := Real.log M_L; have hm₀_pos : 0 < m₀ := Real.log_pos hML_gt1
  let d₁ : ℝ := max 0 (-Real.log δ₁)
  have hd₁_ge : -Real.log δ₁ ≤ d₁ := le_max_right _ _
  let δ_cap : ℝ := min (δ₁ / 4) (Real.exp (-(α * (m₀ / 2 + d₁) + 1)) / 2)
  have hδ_cap : 0 < δ_cap := lt_min (by positivity) (by positivity)
  refine ⟨a, a', c_out, δ_cap, ha0, ha12, haa', ha'12, hc_out, hδ_cap, ?_⟩
  intro δ hδ_pos hδ_le y₀ hy₀_conf hy₀_close
  have hδ_δ₁ : 2 * δ ≤ δ₁ / 2 := by linarith [hδ_le.trans (min_le_left _ _)]
  have hδ_exp : 2 * δ ≤ Real.exp (-(α * (m₀ / 2 + d₁) + 1)) := by
    linarith [hδ_le.trans (min_le_right _ _)]
  have hy₀_stb : ∀ i : Fin 3, ∀ k ∈ S i, ‖y₀ k - z 0 i‖ ≤ δ_stb := fun i k hk ↦
    (hy₀_close i k hk).trans (by linarith)
  have htwoScale_sep_on : ∀ {T_cap T : ℝ} {y : ℝ → Fin M → ℂ} {i : Fin 3} (h2S : 2 ≤ (S i).card)
      (hT_cap : 0 ≤ T_cap) (hy0 : y 0 = y₀) (hy_sol : IsPointVortexSolOn m_full (Icc 0 T_cap) y)
      (hT_ge : M_L * (1 + T_cap) ≤ T)
      (h_in : ∀ t ∈ Icc 0 T_cap, ∀ j : Fin 3, ∀ p ∈ S j, ∀ q ∈ S j,
        ‖y t p - y t q‖ ≤ δ₁ * (1 + t) ^ a)
      {d_min : ℝ} (hd_min : 0 < d_min)
      (hsep_min : ∀ t ∈ Icc 0 T_cap, ∀ p q : Fin M, p ≠ q → d_min ≤ ‖y t p - y t q‖)
      (hd_min_le : d_min ≤ 1),
      (∀ t ∈ Icc 0 T_cap, ∀ p ∈ S i, ∀ q ∈ S i, ‖y t p - y t q‖ < T ^ (1 / 2 - ε)) ∧
      ∀ t ∈ Icc 0 T_cap, IsTwoScaleSeparatedAt m_full T C_cl δ₁ c_out a 0 1 t (y t) (S i) (S i)
        (fun r : Fin (S i).card ↦ ({((S i).equivFin.symm r).1} : Finset (Fin M)))
        (fun _ ↦ d_min) 1 := by
    intro T_cap T y i h2S hT_cap hy0 hy_sol hT_ge h_in d_min hd_min hsep_min hd_min_le
    have hexp_all := hexp_bd hT_cap hy_sol (fun j k hk ↦ hy0.symm ▸ hy₀_stb j k hk)
      fun t ht j p hp q hq ↦ (h_in t ht j p hp q hq).trans
        (mul_le_mul_of_nonneg_right hδ₁_stb (Real.rpow_nonneg (by linarith [ht.1]) _))
    have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_ge
    have hsqrtT_ge_C : C_cl ≤ Real.sqrt T := by
      have hC_sq : C_cl ^ 2 ≤ T := hML_C2.trans ((le_mul_of_one_le_right (by positivity)
        (by linarith)).trans hT_ge)
      exact (Real.sqrt_sq hC_cl.le).symm ▸ Real.sqrt_le_sqrt hC_sq
    refine ⟨fun t ht p hp q hq ↦ ?_, fun t ht ↦ ?_⟩
    · have h1t : 1 ≤ 1 + t := by linarith [ht.1]
      have h1Tcap : 1 ≤ 1 + T_cap := by linarith
      have hTcap_lt : 1 + T_cap < T :=
        (lt_mul_of_one_lt_left (by linarith) hML_gt1).trans_le hT_ge
      calc ‖y t p - y t q‖ ≤ δ₁ * (1 + t) ^ a := h_in t ht i p hp q hq
        _ ≤ 1 * (1 + t) ^ a := mul_le_mul_of_nonneg_right hδ₁_one (by positivity)
        _ = (1 + t) ^ a := one_mul _
        _ ≤ (1 + T_cap) ^ a := Real.rpow_le_rpow (by positivity) (by linarith [ht.2]) ha0.le
        _ ≤ (1 + T_cap) ^ (1 / 2 - ε) := Real.rpow_le_rpow_of_exponent_le h1Tcap ha_le_eps
        _ < T ^ (1 / 2 - ε) := Real.rpow_lt_rpow (by positivity) hTcap_lt (by linarith)
    · have h1t : 0 ≤ 0 + 1 * t := by linarith [ht.1]
      have heq1 : 1 + 0 + 1 * t = 1 + t := by ring
      have hiso_Si : IsIsolatedClusterAt (y t) (S i) (δ₁ * (1 + t) ^ a)
          (c_out * Real.sqrt (1 + t)) :=
        isIsolatedClusterAt_iff.mpr
          ⟨isClusterAt_iff.mpr ⟨hS_ne i, fun p hp q hq ↦ h_in t ht i p hp q hq⟩,
            fun p hp q hq ↦ by
              obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp (hcover.symm ▸ Finset.mem_univ q)
              have hij : i ≠ j := by rintro rfl; exact hq hqj
              exact (hexp_all t ht).2 i j hij p hp q hqj⟩
      refine isTwoScaleSeparatedAt_iff.mpr
        ⟨hc_out, hδ₁_pos.le, ha0.le, ha12, .inl rfl, h1t, hδ₁_c, hδ₁_E,
          heq1.symm ▸ hiso_Si, fun r ↦ ?_, .inl rfl⟩
      refine ⟨hd_min, ?_, (isClusterAt_singleton (y t) _).mono (by positivity), fun p hp q hq ↦ ?_⟩
      · calc C_cl * (d_min ^ 2 / Real.sqrt T) = (C_cl / Real.sqrt T) * d_min * d_min := by ring
          _ ≤ 1 * 1 * d_min := mul_le_mul (mul_le_mul ((div_le_one (Real.sqrt_pos.mpr hT_pos)).mpr
              hsqrtT_ge_C) hd_min_le hd_min.le zero_le_one) le_rfl hd_min.le (by positivity)
          _ = d_min := by ring
      · have hp_eq : p = ((S i).equivFin.symm r).1 := Finset.mem_singleton.mp hp
        have hne_pq : p ≠ q := by
          rintro rfl
          exact (Finset.mem_sdiff.mp hq).2 (hp_eq ▸ Finset.mem_singleton_self _)
        exact hsep_min t ht p q hne_pq
  have h_intra_on_Icc : ∀ {T_cap : ℝ} {y : ℝ → Fin M → ℂ}, 0 ≤ T_cap → y 0 = y₀ →
      IsPointVortexSolOn m_full (Icc 0 T_cap) y →
      ∀ t ∈ Icc 0 T_cap, ∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i,
        ‖y t k₁ - y t k₂‖ ≤ δ₁ * (1 + t) ^ a := by
    intro T_cap y hT_cap hy0 hy_sol
    by_contra hno; push Not at hno
    obtain ⟨t_bad, ht_bad, i_bad, k_bad1, hk_bad1, k_bad2, hk_bad2, hgt_bad⟩ := hno
    let Bad (t : ℝ) : Prop :=
      ∃ i : Fin 3, ∃ k₁ ∈ S i, ∃ k₂ ∈ S i, δ₁ * (1 + t) ^ a ≤ ‖y t k₁ - y t k₂‖
    let F : Set ℝ := {t ∈ Icc 0 T_cap | Bad t}
    have hcont_pow : ContinuousOn (fun t : ℝ ↦ δ₁ * (1 + t) ^ a) (Icc 0 T_cap) :=
      continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun x hx ↦ Or.inl (by linarith [hx.1] : 1 + x ≠ 0))
    have hcont_dist (k₁ k₂ : Fin M) :
        ContinuousOn (fun t ↦ ‖y t k₁ - y t k₂‖) (Icc 0 T_cap) :=
      ((hy_sol.continuousOn k₁).sub (hy_sol.continuousOn k₂)).norm
    have hF_closed : IsClosed F := by
      have hFeq : F = ⋃ (i : Fin 3) (k₁ : Fin M) (k₂ : Fin M) (_ : k₁ ∈ S i ∧ k₂ ∈ S i),
          {t ∈ Icc 0 T_cap | (0 : ℝ) ≤ ‖y t k₁ - y t k₂‖ - δ₁ * (1 + t) ^ a} := by
        ext t; simp only [F, Bad, mem_sep_iff, mem_iUnion, exists_prop, sub_nonneg]
        exact ⟨fun ⟨ht, i, k₁, hk₁, k₂, hk₂, hle⟩ ↦ ⟨i, k₁, k₂, ⟨hk₁, hk₂⟩, ht, hle⟩,
          fun ⟨i, k₁, k₂, ⟨hk₁, hk₂⟩, ht, hle⟩ ↦ ⟨ht, i, k₁, hk₁, k₂, hk₂, hle⟩⟩
      rw [hFeq]
      refine isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun k₁ ↦
        isClosed_iUnion_of_finite fun k₂ ↦ isClosed_iUnion_of_finite fun _ ↦ ?_
      exact ((hcont_dist k₁ k₂).sub hcont_pow).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Ici
    have hF_ne : F.Nonempty := ⟨t_bad, ht_bad, i_bad, k_bad1, hk_bad1, k_bad2, hk_bad2, hgt_bad.le⟩
    have hF_bdd : BddBelow F := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t_star : ℝ := sInf F
    have ht_star_mem : t_star ∈ F := hF_closed.csInf_mem hF_ne hF_bdd
    have ht_star_Icc : t_star ∈ Icc 0 T_cap := ht_star_mem.1
    have h0_small : ∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i, ‖y 0 k₁ - y 0 k₂‖ ≤ 2 * δ :=
      fun i k₁ hk₁ k₂ hk₂ ↦ by
        rw [hy0]
        calc ‖y₀ k₁ - y₀ k₂‖ = ‖(y₀ k₁ - z 0 i) - (y₀ k₂ - z 0 i)‖ := by ring_nf
          _ ≤ ‖y₀ k₁ - z 0 i‖ + ‖y₀ k₂ - z 0 i‖ := norm_sub_le _ _
          _ ≤ δ + δ := add_le_add (hy₀_close i k₁ hk₁) (hy₀_close i k₂ hk₂)
          _ = 2 * δ := by ring
    have ht_star_pos : 0 < t_star := by
      refine lt_of_le_of_ne ht_star_Icc.1 fun h0 ↦ ?_
      obtain ⟨i, k₁, hk₁, k₂, hk₂, hge⟩ := ht_star_mem.2
      rw [← h0, add_zero, Real.one_rpow, mul_one] at hge
      linarith [h0_small i k₁ hk₁ k₂ hk₂, hδ_δ₁, hδ₁_pos]
    have hbefore : ∀ t ∈ Ico 0 t_star, ∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i,
        ‖y t k₁ - y t k₂‖ < δ₁ * (1 + t) ^ a := fun t ht i k₁ hk₁ k₂ hk₂ ↦ by
      by_contra hnot; push Not at hnot
      exact (csInf_le hF_bdd ⟨⟨ht.1, ht.2.le.trans ht_star_Icc.2⟩,
        i, k₁, hk₁, k₂, hk₂, hnot⟩).not_gt ht.2
    have hIcc_star : Icc 0 t_star ⊆ Icc 0 T_cap := Icc_subset_Icc_right ht_star_Icc.2
    have hIco_star : Ico 0 t_star ⊆ Icc 0 T_cap := Ico_subset_Icc_self.trans hIcc_star
    have hne_bot : (𝓝[Ico 0 t_star] t_star).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht_star_pos.ne]
      exact ⟨ht_star_pos.le, le_rfl⟩
    have h_le_star : ∀ t ∈ Icc 0 t_star, ∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i,
        ‖y t k₁ - y t k₂‖ ≤ δ₁ * (1 + t) ^ a := fun t ht i k₁ hk₁ k₂ hk₂ ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact le_of_tendsto
          ((((hcont_dist k₁ k₂).continuousWithinAt ht_star_Icc).mono hIco_star).tendsto.sub
            (((hcont_pow.continuousWithinAt ht_star_Icc).mono hIco_star).tendsto))
          (eventually_mem_nhdsWithin.mono fun s hs ↦
            sub_nonpos.mpr (hbefore s hs i k₁ hk₁ k₂ hk₂).le) |> sub_nonpos.mp
      · exact (hbefore t ⟨ht.1, hlt⟩ i k₁ hk₁ k₂ hk₂).le
    obtain ⟨i₀, k₁, hk₁, k₂, hk₂, hge_star⟩ := ht_star_mem.2
    have heq_star : ‖y t_star k₁ - y t_star k₂‖ = δ₁ * (1 + t_star) ^ a :=
      le_antisymm (h_le_star t_star ⟨ht_star_pos.le, le_rfl⟩ i₀ k₁ hk₁ k₂ hk₂) hge_star
    have hk₁₂ : k₁ ≠ k₂ := by
      rintro rfl; rw [sub_self, norm_zero] at heq_star
      have hpos : 0 < δ₁ * (1 + t_star) ^ a := by positivity
      linarith
    have h2S : 2 ≤ (S i₀).card := Finset.one_lt_card.mpr ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩
    have hy_star : IsPointVortexSolOn m_full (Icc 0 t_star) y := hy_sol.mono hIcc_star
    obtain ⟨d_min, hd_min, hsep_min⟩ := exists_min_dist_on_Icc ht_star_pos.le
      hy_star.continuousOn fun t ht ↦ hy_star.pairwise_ne ht
    have hd_min_le : d_min ≤ 1 := by
      have h1 := hsep_min 0 ⟨le_rfl, ht_star_pos.le⟩ k₁ k₂ hk₁₂
      have h2 := h0_small i₀ k₁ hk₁ k₂ hk₂
      linarith [hδ_δ₁, hδ₁_one]
    let T := M_L * (1 + t_star)
    have hT_ge_th : twoScaleLemma12Threshold m_full ε ≤ T := by
      calc twoScaleLemma12Threshold m_full ε ≤ M_L := hML_th
        _ ≤ M_L * (1 + t_star) := le_mul_of_one_le_right (by positivity) (by linarith)
    have hT_gt1 : 1 < T := (one_lt_twoScaleLemma12Threshold m_full ε).trans_le hT_ge_th
    have hlogT : 0 < Real.log T := Real.log_pos hT_gt1
    have hlen : t_star - 0 ≤ T := by
      calc t_star - 0 ≤ 1 + t_star := by linarith
        _ ≤ 2 * (1 + t_star) := by linarith
        _ ≤ M_L * (1 + t_star) := mul_le_mul_of_nonneg_right hML_ge2 (by linarith)
    obtain ⟨hdist_lt, hsep_ts⟩ := htwoScale_sep_on h2S ht_star_pos.le hy0 hy_star le_rfl
      h_le_star hd_min hsep_min hd_min_le
    let r₁ : Fin (S i₀).card := (S i₀).equivFin ⟨k₁, hk₁⟩
    let r₂ : Fin (S i₀).card := (S i₀).equivFin ⟨k₂, hk₂⟩
    have hr₁₂ : r₁ ≠ r₂ := fun h ↦ hk₁₂ (congrArg Subtype.val ((S i₀).equivFin.injective h))
    have hratio := lemma12_twoScale_of_le (hκ i₀) (hm i₀) Subset.rfl hε_pos hT_ge_th h2S
      (isSubclusterPartition_singleton_finset (S i₀)) ht_star_pos.le hlen hy_star hdist_lt hsep_ts
      ⟨le_rfl, ht_star_pos.le⟩ ⟨ht_star_pos.le, le_rfl⟩ hr₁₂
    have hsub1 : ({((S i₀).equivFin.symm r₁).1} : Finset (Fin M)) = {k₁} := by simp [r₁]
    have hsub2 : ({((S i₀).equivFin.symm r₂).1} : Finset (Fin M)) = {k₂} := by simp [r₂]
    rw [hsub1, hsub2, shiftedLogDist_singleton hm_ne, shiftedLogDist_singleton hm_ne] at hratio
    let u := Real.log (1 + t_star); have hu_nn : 0 ≤ u := Real.log_nonneg (by linarith)
    have hlogT_eq : Real.log T = m₀ + u :=
      Real.log_mul (by positivity) (by linarith)
    let p0 := 1 / 2 - Real.log ‖y 0 k₁ - y 0 k₂‖ / Real.log T
    let pstar := 1 / 2 - Real.log ‖y t_star k₁ - y t_star k₂‖ / Real.log T
    have hpstar_pos : 0 < pstar := by
      have hlt_pow := hdist_lt t_star ⟨ht_star_pos.le, le_rfl⟩ k₁ hk₁ k₂ hk₂
      have hd_pos : 0 < ‖y t_star k₁ - y t_star k₂‖ := by rw [heq_star]; positivity
      have hlog_lt := Real.log_lt_log hd_pos hlt_pow
      rw [Real.log_rpow (zero_lt_one.trans hT_gt1)] at hlog_lt
      have hdiv := (div_lt_iff₀ hlogT).mpr (by linarith :
        Real.log ‖y t_star k₁ - y t_star k₂‖ < (1 / 2 - ε) * Real.log T)
      dsimp [pstar]; linarith
    have hp0_lt : p0 < α * pstar :=
      ((div_lt_iff₀ hpstar_pos).mp hratio).trans_le
        (mul_le_mul_of_nonneg_right (hα_ge i₀) hpstar_pos.le)
    have h_lhs : m₀ / 2 + u / 2 + (α * (m₀ / 2 + d₁) + 1) ≤ Real.log T * p0 := by
      have h0_pos : 0 < ‖y 0 k₁ - y 0 k₂‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hy_star.pairwise_ne ⟨le_rfl, ht_star_pos.le⟩ hk₁₂))
      have hlog0 : Real.log ‖y 0 k₁ - y 0 k₂‖ ≤ -(α * (m₀ / 2 + d₁) + 1) := by
        calc Real.log ‖y 0 k₁ - y 0 k₂‖ ≤ Real.log (2 * δ) :=
              Real.log_le_log h0_pos (h0_small i₀ k₁ hk₁ k₂ hk₂)
          _ ≤ Real.log (Real.exp (-(α * (m₀ / 2 + d₁) + 1))) :=
              Real.log_le_log (by positivity) hδ_exp
          _ = -(α * (m₀ / 2 + d₁) + 1) := Real.log_exp _
      have heq : Real.log T * p0 = (m₀ + u) / 2 - Real.log ‖y 0 k₁ - y 0 k₂‖ := by
        dsimp [p0]; rw [hlogT_eq]; have := hlogT.ne'; rw [← hlogT_eq]; field_simp
      linarith
    have h_rhs : Real.log T * (α * pstar) ≤ α * (m₀ / 2 + d₁) + u / 4 := by
      have heq : Real.log T * pstar = m₀ / 2 + (1 / 2 - a) * u + (-Real.log δ₁) := by
        have hlog_star : Real.log ‖y t_star k₁ - y t_star k₂‖ = Real.log δ₁ + a * u := by
          rw [heq_star, Real.log_mul hδ₁_pos.ne' (by positivity), Real.log_rpow (by linarith)]
        dsimp [pstar]; rw [hlogT_eq]; have := hlogT.ne'
        rw [← hlogT_eq, mul_sub, mul_div_cancel₀ _ this, hlog_star, hlogT_eq]; ring
      have hle_p : Real.log T * pstar ≤ m₀ / 2 + d₁ + (1 / 2 - a) * u := by linarith
      calc Real.log T * (α * pstar) = α * (Real.log T * pstar) := by ring
        _ ≤ α * (m₀ / 2 + d₁ + (1 / 2 - a) * u) := mul_le_mul_of_nonneg_left hle_p (by linarith)
        _ = α * (m₀ / 2 + d₁) + (α * (1 / 2 - a)) * u := by ring
        _ = α * (m₀ / 2 + d₁) + u / 4 := by rw [hα_mul]; ring
    exact not_lt_of_ge (by linarith : Real.log T * (α * pstar) ≤ Real.log T * p0)
      (mul_lt_mul_of_pos_left hp0_lt hlogT)
  have hglobal : ∃ y : ℝ → Fin M → ℂ, y 0 = y₀ ∧ IsPointVortexSolOn m_full (Ici 0) y := by
    rcases exists_global_or_maximal_collision m_full hy₀_conf with
      ⟨y, hy0, hy, _⟩ | ⟨T_max, hT_max, y, _, hy0, hy_ico, _, _, hcoll⟩
    · exact ⟨y, hy0, hy⟩
    · exfalso
      have h_intra_ico : ∀ t ∈ Ico 0 T_max, ∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i,
          ‖y t k₁ - y t k₂‖ ≤ δ₁ * (1 + t) ^ a := fun t ht ↦
        h_intra_on_Icc ht.1 hy0 (hy_ico.mono (Icc_subset_Ico_right ht.2)) t ⟨ht.1, le_rfl⟩
      let T_fix : ℝ := M_L * (1 + T_max)
      have hT_fix_ge_th : twoScaleLemma12Threshold m_full ε ≤ T_fix := by
        calc twoScaleLemma12Threshold m_full ε ≤ M_L := hML_th
          _ ≤ M_L * (1 + T_max) := le_mul_of_one_le_right (by positivity) (by linarith)
      have hT_fix_gt1 : 1 < T_fix :=
        (one_lt_twoScaleLemma12Threshold m_full ε).trans_le hT_fix_ge_th
      have hlogT_fix : 0 < Real.log T_fix := Real.log_pos hT_fix_gt1
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      obtain ⟨p₀, hp₀⟩ := hS_ne 0; obtain ⟨q₀, hq₀⟩ := hS_ne 1
      have hpq₀ : p₀ ≠ q₀ := fun h ↦ Finset.disjoint_left.mp (hdisj h01) hp₀ (h ▸ hq₀)
      obtain ⟨d₀_min, hd₀_min, hsep₀⟩ := exists_min_dist_config hy₀_conf hpq₀
      let P₀ : ℝ := max 1 (1 / 2 - Real.log d₀_min / Real.log T_fix)
      have hP₀_ge1 : 1 ≤ P₀ := le_max_left _ _
      let δ_coll : ℝ := min c_out (T_fix ^ (1 / 2 - α * P₀))
      have hδ_coll : 0 < δ_coll := lt_min hc_out (Real.rpow_pos_of_pos (by positivity) _)
      obtain ⟨t, ht_ico, p, q, hpq, hlt_coll⟩ := hcoll δ_coll hδ_coll 0 hT_max
      have ht_nn : 0 ≤ t := ht_ico.1
      have hy_t : IsPointVortexSolOn m_full (Icc 0 t) y :=
        hy_ico.mono (Icc_subset_Ico_right ht_ico.2)
      have h_in_t : ∀ s ∈ Icc 0 t, ∀ j : Fin 3, ∀ a₁ ∈ S j, ∀ a₂ ∈ S j,
          ‖y s a₁ - y s a₂‖ ≤ δ₁ * (1 + s) ^ a := fun s hs ↦
        h_intra_ico s ⟨hs.1, hs.2.trans_lt ht_ico.2⟩
      obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.mp (hcover.symm ▸ Finset.mem_univ p)
      obtain ⟨j, _, hq⟩ := Finset.mem_biUnion.mp (hcover.symm ▸ Finset.mem_univ q)
      by_cases hij : i = j
      · subst hij
        have h2S : 2 ≤ (S i).card := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
        obtain ⟨d_min, hd_min, hsep_min⟩ := exists_min_dist_on_Icc ht_nn hy_t.continuousOn
          fun s hs ↦ hy_t.pairwise_ne hs
        have hd_min_le : d_min ≤ 1 := by
          have h1 := hsep_min 0 ⟨le_rfl, ht_nn⟩ p q hpq
          have h2 : ‖y 0 p - y 0 q‖ ≤ 2 * δ := by
            rw [hy0]
            calc ‖y₀ p - y₀ q‖ = ‖(y₀ p - z 0 i) - (y₀ q - z 0 i)‖ := by ring_nf
              _ ≤ ‖y₀ p - z 0 i‖ + ‖y₀ q - z 0 i‖ := norm_sub_le _ _
              _ ≤ δ + δ := add_le_add (hy₀_close i p hp) (hy₀_close i q hq)
              _ = 2 * δ := by ring
          linarith [hδ_δ₁, hδ₁_one]
        have hT_fix_t : M_L * (1 + t) ≤ T_fix :=
          mul_le_mul_of_nonneg_left (by linarith [ht_ico.2]) (by positivity)
        have hlen_t : t - 0 ≤ T_fix := by
          calc t - 0 ≤ 1 + T_max := by linarith [ht_ico.2]
            _ ≤ 2 * (1 + T_max) := by linarith
            _ ≤ M_L * (1 + T_max) := mul_le_mul_of_nonneg_right hML_ge2 (by linarith)
        obtain ⟨hdist_lt, hsep_ts⟩ := htwoScale_sep_on h2S ht_nn hy0 hy_t hT_fix_t h_in_t
          hd_min hsep_min hd_min_le
        let sub := fun r : Fin (S i).card ↦ ({((S i).equivFin.symm r).1} : Finset (Fin M))
        let rp : Fin (S i).card := (S i).equivFin ⟨p, hp⟩
        let rq : Fin (S i).card := (S i).equivFin ⟨q, hq⟩
        have hrpq : rp ≠ rq := fun h ↦ hpq (congrArg Subtype.val ((S i).equivFin.injective h))
        have hratio := lemma12_twoScale_of_le (hκ i) (hm i) Subset.rfl hε_pos hT_fix_ge_th h2S
          (isSubclusterPartition_singleton_finset (S i)) ht_nn hlen_t hy_t hdist_lt hsep_ts
          ⟨ht_nn, le_rfl⟩ ⟨le_rfl, ht_nn⟩ hrpq
        have hsubp : ({((S i).equivFin.symm rp).1} : Finset (Fin M)) = {p} := by simp [rp]
        have hsubq : ({((S i).equivFin.symm rq).1} : Finset (Fin M)) = {q} := by simp [rq]
        rw [hsubp, hsubq, shiftedLogDist_singleton hm_ne, shiftedLogDist_singleton hm_ne] at hratio
        have hp0_pos : 0 < 1 / 2 - Real.log ‖y 0 p - y 0 q‖ / Real.log T_fix := by
          have hlt0 := hdist_lt 0 ⟨le_rfl, ht_nn⟩ p hp q hq
          have hd0 : 0 < ‖y 0 p - y 0 q‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (hy_t.pairwise_ne ⟨le_rfl, ht_nn⟩ hpq))
          have hlog0 := Real.log_lt_log hd0 hlt0
          rw [Real.log_rpow (zero_lt_one.trans hT_fix_gt1)] at hlog0
          have hdiv0 := (div_lt_iff₀ hlogT_fix).mpr (by linarith :
            Real.log ‖y 0 p - y 0 q‖ < (1 / 2 - ε) * Real.log T_fix)
          linarith
        have hp0_le_P₀ : 1 / 2 - Real.log ‖y 0 p - y 0 q‖ / Real.log T_fix ≤ P₀ := by
          have hlog_le : Real.log d₀_min ≤ Real.log ‖y 0 p - y 0 q‖ :=
            Real.log_le_log hd₀_min (hy0.symm ▸ hsep₀ p q hpq)
          have hdiv_le : Real.log d₀_min / Real.log T_fix ≤
              Real.log ‖y 0 p - y 0 q‖ / Real.log T_fix :=
            div_le_div_of_nonneg_right hlog_le hlogT_fix.le
          exact le_trans (by linarith) (le_max_right _ _)
        have hpt_lt : 1 / 2 - Real.log ‖y t p - y t q‖ / Real.log T_fix < α * P₀ := by
          have h1 := (div_lt_iff₀ hp0_pos).mp hratio
          have h2 := mul_le_mul (hα_ge i) hp0_le_P₀ hp0_pos.le (by linarith)
          linarith
        have hdt_pos : 0 < ‖y t p - y t q‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hy_t.pairwise_ne ⟨ht_nn, le_rfl⟩ hpq))
        have hlogt_gt : (1 / 2 - α * P₀) * Real.log T_fix < Real.log ‖y t p - y t q‖ :=
          (lt_div_iff₀ hlogT_fix).mp (by linarith)
        rw [← Real.log_rpow (zero_lt_one.trans hT_fix_gt1)] at hlogt_gt
        have hge_pow : T_fix ^ (1 / 2 - α * P₀) ≤ ‖y t p - y t q‖ := le_of_lt
          ((Real.log_lt_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hT_fix_gt1) _)
            hdt_pos).mp hlogt_gt)
        exact not_lt_of_ge ((min_le_right c_out _).trans hge_pow) hlt_coll
      · have hexp_t := hexp_bd ht_nn hy_t (fun i k hk ↦ hy0.symm ▸ hy₀_stb i k hk)
          (fun s hs j p hp q hq ↦ (h_in_t s hs j p hp q hq).trans
            (mul_le_mul_of_nonneg_right hδ₁_stb (Real.rpow_nonneg (by linarith [hs.1]) _)))
          t ⟨ht_nn, le_rfl⟩
        have hsep_ij := (hexp_t.2 i j hij p hp q hq)
        have hsqrt1 : 1 ≤ Real.sqrt (1 + t) := Real.one_le_sqrt.mpr (by linarith)
        exact not_lt_of_ge ((min_le_left _ _).trans ((le_mul_of_one_le_right hc_out.le
          hsqrt1).trans hsep_ij)) hlt_coll
  obtain ⟨y, hy0, hy_sol⟩ := hglobal
  have h_all : ∀ t ≥ (0 : ℝ),
      (∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i, ‖y t k₁ - y t k₂‖ ≤ (1 + t) ^ a) ∧
      (∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ S i, ∀ k₂ ∈ S j,
        c_out * Real.sqrt (1 + t) ≤ ‖y t k₁ - y t k₂‖) := by
    intro t ht
    have hy_t : IsPointVortexSolOn m_full (Icc 0 t) y := hy_sol.mono Icc_subset_Ici_self
    have h_in : ∀ s ∈ Icc 0 t, ∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i,
        ‖y s k₁ - y s k₂‖ ≤ δ₁ * (1 + s) ^ a := h_intra_on_Icc ht hy0 hy_t
    have hexp_t := hexp_bd ht hy_t (fun i k hk ↦ hy0.symm ▸ hy₀_stb i k hk)
      (fun s hs i k₁ hk₁ k₂ hk₂ ↦ (h_in s hs i k₁ hk₁ k₂ hk₂).trans
        (mul_le_mul_of_nonneg_right hδ₁_stb (Real.rpow_nonneg (by linarith [hs.1]) _)))
      t ⟨ht, le_rfl⟩
    refine ⟨fun i k₁ hk₁ k₂ hk₂ ↦ (h_in t ⟨ht, le_rfl⟩ i k₁ hk₁ k₂ hk₂).trans
      ((mul_le_mul_of_nonneg_right hδ₁_one (by positivity)).trans_eq (one_mul _)),
      fun i j hij k₁ hk₁ k₂ hk₂ ↦ hexp_t.2 i j hij k₁ hk₁ k₂ hk₂⟩
  let T₁ : ℝ := max 1 (2 ^ (a / (a' - a)))
  refine ⟨y, hy0, hy_sol, h_all, T₁, le_max_left _ _, fun t ht ↦ ⟨fun i k₁ hk₁ k₂ hk₂ ↦ ?_,
      fun i j hij k₁ hk₁ k₂ hk₂ ↦ ?_⟩⟩
  · have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht_pow_ge : 2 ^ a ≤ t ^ (a' - a) := by
      have hbase := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans ht)
        (by linarith : 0 ≤ a' - a)
      rwa [← Real.rpow_mul zero_le_two, div_mul_cancel₀ _ (by linarith)] at hbase
    calc ‖y t k₁ - y t k₂‖ ≤ (1 + t) ^ a := (h_all t (by linarith)).1 i k₁ hk₁ k₂ hk₂
      _ ≤ (2 * t) ^ a := Real.rpow_le_rpow (by linarith) (by linarith) ha0.le
      _ = 2 ^ a * t ^ a := Real.mul_rpow zero_le_two (by linarith)
      _ ≤ t ^ (a' - a) * t ^ a := mul_le_mul_of_nonneg_right ht_pow_ge (by positivity)
      _ = t ^ a' := by rw [← Real.rpow_add (by linarith)]; congr 1; ring
  · have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hc_out.le).trans
      ((h_all t (by linarith)).2 i j hij k₁ hk₁ k₂ hk₂)

/-- **Corollary 16 (`\label{corr:spiral}`, `OrderMassCondition` form)**: cluster swarms under
Condition 14 (`OrderMassCondition (κ i) (m_sub i)` with `slowGrowthKappa (n i) ≤ κ i`). -/
theorem corollary16_orderMass {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    (hz : IsSelfSimilarExpandingThreeVortex m z) {n : Fin 3 → ℕ} (hn : ∀ i : Fin 3, 0 < n i)
    {κ : Fin 3 → ℝ} (hκ : ∀ i : Fin 3, slowGrowthKappa (n i) ≤ κ i)
    {m_sub : ∀ i : Fin 3, Fin (n i) → ℝ} (hm_sum : ∀ i : Fin 3, ∑ k : Fin (n i), m_sub i k = m i)
    (hm_sub : ∀ i : Fin 3, OrderMassCondition (κ i) (m_sub i)) :
    ∃ (a a' c δ₀ : ℝ), 0 < a ∧ a < 1 / 2 ∧ a < a' ∧ a' < 1 / 2 ∧ 0 < c ∧ 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ y₀ : Fin (∑ i : Fin 3, n i) → ℂ, y₀ ∈ vortexConfigSpace (Fin (∑ i : Fin 3, n i)) →
          (∀ i : Fin 3, ∀ k ∈ swarmClusterFinset n i, ‖y₀ k - z 0 i‖ ≤ δ) →
          ∃ y : ℝ → Fin (∑ i : Fin 3, n i) → ℂ,
            y 0 = y₀ ∧
            IsPointVortexSolOn (swarmMass m_sub) (Ici 0) y ∧
            (∀ t ≥ (0 : ℝ),
              (∀ i : Fin 3, ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n i,
                ‖y t k₁ - y t k₂‖ ≤ (1 + t) ^ a) ∧
              (∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n j,
                c * Real.sqrt (1 + t) ≤ ‖y t k₁ - y t k₂‖)) ∧
            ∃ T₁ ≥ (1 : ℝ), ∀ t ≥ T₁,
              (∀ i : Fin 3, ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n i,
                ‖y t k₁ - y t k₂‖ ≤ t ^ a') ∧
              (∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n j,
                c * Real.sqrt t ≤ ‖y t k₁ - y t k₂‖) :=
  corollary16_of_partition hz (fun i ↦ swarmClusterFinset_nonempty (hn i))
    (fun _ _ hij ↦ swarmClusterFinset_disjoint n hij) (swarmClusterFinset_biUnion n)
    (fun i ↦ (subsetMass_swarm m_sub i).trans (hm_sum i))
    (fun i ↦ (card_swarmClusterFinset n i).symm ▸ hκ i)
    (fun i ↦ subsetOrderMassCondition_swarm (hm_sub i))

/-- **Corollary 16 (`\label{corr:spiral}`, Condition 10 / `SimpleMassCondition` form)**:
cluster swarms under `SimpleMassCondition (κ i) (h i) (m_sub i)` with
`slowGrowthKappa (n i) ≤ κ i`. -/
theorem corollary16_simpleMass {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    (hz : IsSelfSimilarExpandingThreeVortex m z) {n h : Fin 3 → ℕ} (hn : ∀ i : Fin 3, 0 < n i)
    {κ : Fin 3 → ℝ} (hκ : ∀ i : Fin 3, slowGrowthKappa (n i) ≤ κ i)
    {m_sub : ∀ i : Fin 3, Fin (n i) → ℝ} (hm_sum : ∀ i : Fin 3, ∑ k : Fin (n i), m_sub i k = m i)
    (hm_sub : ∀ i : Fin 3, SimpleMassCondition (κ i) (h i) (m_sub i)) :
    ∃ (a a' c δ₀ : ℝ), 0 < a ∧ a < 1 / 2 ∧ a < a' ∧ a' < 1 / 2 ∧ 0 < c ∧ 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        ∀ y₀ : Fin (∑ i : Fin 3, n i) → ℂ, y₀ ∈ vortexConfigSpace (Fin (∑ i : Fin 3, n i)) →
          (∀ i : Fin 3, ∀ k ∈ swarmClusterFinset n i, ‖y₀ k - z 0 i‖ ≤ δ) →
          ∃ y : ℝ → Fin (∑ i : Fin 3, n i) → ℂ,
            y 0 = y₀ ∧
            IsPointVortexSolOn (swarmMass m_sub) (Ici 0) y ∧
            (∀ t ≥ (0 : ℝ),
              (∀ i : Fin 3, ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n i,
                ‖y t k₁ - y t k₂‖ ≤ (1 + t) ^ a) ∧
              (∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n j,
                c * Real.sqrt (1 + t) ≤ ‖y t k₁ - y t k₂‖)) ∧
            ∃ T₁ ≥ (1 : ℝ), ∀ t ≥ T₁,
              (∀ i : Fin 3, ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n i,
                ‖y t k₁ - y t k₂‖ ≤ t ^ a') ∧
              (∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n j,
                c * Real.sqrt t ≤ ‖y t k₁ - y t k₂‖) :=
  corollary16_orderMass hz hn hκ hm_sum fun i ↦ simpleMassCondition_to_orderMassCondition (hm_sub i)

/-- **Joint intended-domain witness for Corollary 16**: replaces the first vortex of the explicit
self-similarly expanding three-vortex solution `(selfSimilarMasses, selfSimilarExpandSol)` by a
mixed-sign 4-vortex `SimpleMassCondition` cluster and constructs an actual collision-free initial
configuration yielding a global forward 6-vortex solution with `(1 + t) ^ a` intra-cluster growth
and `c √(1 + t)` inter-cluster expansion. -/
theorem exists_corollary16_witness :
    ∃ (n h : Fin 3 → ℕ) (m_sub : ∀ i : Fin 3, Fin (n i) → ℝ)
      (y : ℝ → Fin (∑ i : Fin 3, n i) → ℂ) (a c : ℝ),
      0 < a ∧ a < 1 / 2 ∧ 0 < c ∧ (∀ i, 0 < n i) ∧
      (∀ i, ∑ k : Fin (n i), m_sub i k = selfSimilarMasses i) ∧
      (∀ i, SimpleMassCondition (slowGrowthKappa (n i)) (h i) (m_sub i)) ∧
      (∃ i : Fin 3, ∃ k₁ k₂ : Fin (n i), m_sub i k₁ < 0 ∧ 0 < m_sub i k₂) ∧
      IsPointVortexSolOn (swarmMass m_sub) (Ici 0) y ∧
      ∀ t ≥ (0 : ℝ),
        (∀ i : Fin 3, ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n i,
          ‖y t k₁ - y t k₂‖ ≤ (1 + t) ^ a) ∧
        (∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ swarmClusterFinset n i, ∀ k₂ ∈ swarmClusterFinset n j,
          c * Real.sqrt (1 + t) ≤ ‖y t k₁ - y t k₂‖) := by
  let κ₄ : ℝ := slowGrowthKappa 4
  have hκ₄_pos : 0 < κ₄ := (Nat.cast_nonneg 4).trans_lt (cast_lt_slowGrowthKappa 4)
  let m₀_raw : Fin 4 → ℝ := ![-1, -1, κ₄ + 1, κ₄ + 1]
  have hm₀_raw_simp : SimpleMassCondition κ₄ 2 m₀_raw := by
    refine simpleMassCondition_iff.mpr ⟨by omega, fun i hi ↦ ?_, fun j hj ↦ ?_, fun i j hi hj ↦ ?_⟩
    · fin_cases i <;> simp_all [m₀_raw]
    · fin_cases j <;> simp_all [m₀_raw] <;> linarith
    · fin_cases i <;> fin_cases j <;> simp_all [m₀_raw]
  let m₀ : Fin 4 → ℝ := fun j ↦ (2 * κ₄)⁻¹ * m₀_raw j
  have hm₀_simp : SimpleMassCondition κ₄ 2 m₀ :=
    simpleMassCondition_smul_pos (by positivity) hm₀_raw_simp
  let n : Fin 3 → ℕ := ![4, 1, 1]
  let h : Fin 3 → ℕ := ![2, 0, 1]
  let m_sub : ∀ i : Fin 3, Fin (n i) → ℝ
    | ⟨0, _⟩ => m₀
    | ⟨1, _⟩ => fun _ ↦ 1
    | ⟨2, _⟩ => fun _ ↦ -(1 / 2)
  have hn_pos : ∀ i : Fin 3, 0 < n i := fun i ↦ by fin_cases i <;> norm_num [n]
  have hm_sum : ∀ i : Fin 3, ∑ k : Fin (n i), m_sub i k = selfSimilarMasses i := by
    intro i
    fin_cases i
    · have hs : ∑ k : Fin 4, m₀_raw k = 2 * κ₄ := by
        simp only [Fin.sum_univ_four, m₀_raw, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring
      change ∑ k : Fin 4, (2 * κ₄)⁻¹ * m₀_raw k = selfSimilarMasses 0
      rw [← Finset.mul_sum, hs, inv_mul_cancel₀ (by positivity), selfSimilarMasses_apply_zero]
    · change ∑ _ : Fin 1, (1 : ℝ) = selfSimilarMasses 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
        selfSimilarMasses_apply_one]
    · change ∑ _ : Fin 1, -(1 / 2 : ℝ) = selfSimilarMasses 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
        selfSimilarMasses_apply_two]
  have hm_simp : ∀ i : Fin 3, SimpleMassCondition (slowGrowthKappa (n i)) (h i) (m_sub i) := by
    intro i
    fin_cases i
    · exact hm₀_simp
    · change SimpleMassCondition (slowGrowthKappa 1) 0 (fun _ : Fin 1 ↦ (1 : ℝ))
      refine simpleMassCondition_iff.mpr ⟨by omega, fun _ hk ↦ ?_, fun _ _ ↦ zero_lt_one,
        fun _ _ hk _ ↦ ?_⟩ <;> omega
    · change SimpleMassCondition (slowGrowthKappa 1) 1 (fun _ : Fin 1 ↦ -(1 / 2 : ℝ))
      refine simpleMassCondition_iff.mpr ⟨by omega, fun _ _ ↦ by norm_num, fun j hj ↦ ?_,
        fun _ j _ hj ↦ ?_⟩ <;> exact absurd hj (by have := j.isLt; omega)
  obtain ⟨a, a', c, δ₀, ha0, ha12, _, _, hc, hδ₀, hcor⟩ :=
    corollary16_simpleMass isSelfSimilarExpandingThreeVortex_example hn_pos (fun _ ↦ le_rfl)
      hm_sum hm_simp
  let d01 := ‖selfSimilarConfig 0 - selfSimilarConfig 1‖
  let d02 := ‖selfSimilarConfig 0 - selfSimilarConfig 2‖
  let d12 := ‖selfSimilarConfig 1 - selfSimilarConfig 2‖
  let d_conf := min d01 (min d02 d12)
  have hd_conf : 0 < d_conf := lt_min
    (norm_pos_iff.mpr (sub_ne_zero.mpr (pairwise_ne_selfSimilarConfig (by decide))))
    (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr (pairwise_ne_selfSimilarConfig (by decide))))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (pairwise_ne_selfSimilarConfig (by decide)))))
  let ε_init : ℝ := min (δ₀ / 4) (d_conf / 8)
  have hε_init : 0 < ε_init := lt_min (by positivity) (by positivity)
  let δ_use : ℝ := 3 * ε_init
  have hδ_use_pos : 0 < δ_use := by positivity
  have hδ_use_le : δ_use ≤ δ₀ := by linarith [min_le_left (δ₀ / 4) (d_conf / 8)]
  have hle_three : ∀ p : Σ i : Fin 3, Fin (n i), p.2.val ≤ 3 := by
    rintro ⟨⟨i, hi'⟩, ⟨j, hj'⟩⟩
    dsimp only
    interval_cases i
    · change j < 4 at hj'; omega
    · change j < 1 at hj'; omega
    · change j < 1 at hj'; omega
  let y₀ : Fin (∑ i : Fin 3, n i) → ℂ := fun k ↦
    let p := (swarmIndexEquiv n).symm k
    selfSimilarConfig p.1 + (((p.2.val : ℝ) * ε_init : ℝ) : ℂ)
  have hy₀_conf : y₀ ∈ vortexConfigSpace (Fin (∑ i : Fin 3, n i)) := by
    rw [mem_vortexConfigSpace_iff]
    intro k₁ k₂ hne
    let p₁ := (swarmIndexEquiv n).symm k₁; let p₂ := (swarmIndexEquiv n).symm k₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hne ((swarmIndexEquiv n).symm.injective h)
    by_cases hi : p₁.1 = p₂.1
    · have hjne : p₁.2.val ≠ p₂.2.val := fun hval ↦ hpne (by
        rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩; dsimp at hi hval; subst hi
        exact congrArg (Sigma.mk i₁) (Fin.ext hval))
      have hself : selfSimilarConfig p₁.1 = selfSimilarConfig p₂.1 :=
        congrArg selfSimilarConfig hi
      have hdiff : y₀ k₁ - y₀ k₂ = ((((p₁.2.val : ℝ) - p₂.2.val) * ε_init : ℝ) : ℂ) := by
        dsimp [y₀, p₁, p₂]; rw [hself]; push_cast; ring
      intro heq; rw [sub_eq_zero.mpr heq] at hdiff
      have hre := Complex.ofReal_eq_zero.mp hdiff.symm
      rcases mul_eq_zero.mp hre with hsub | hε0
      · exact hjne (by exact_mod_cast sub_eq_zero.mp hsub)
      · exact hε_init.ne' hε0
    · have hb1 : ‖y₀ k₁ - selfSimilarConfig p₁.1‖ ≤ 3 * ε_init := by
        dsimp [y₀, p₁]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg
          (by positivity)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_three p₁) hε_init.le
      have hb2 : ‖y₀ k₂ - selfSimilarConfig p₂.1‖ ≤ 3 * ε_init := by
        dsimp [y₀, p₂]; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg
          (by positivity)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_three p₂) hε_init.le
      have hdc : d_conf ≤ ‖selfSimilarConfig p₁.1 - selfSimilarConfig p₂.1‖ := by
        rcases p₁ with ⟨i₁, _⟩; rcases p₂ with ⟨i₂, _⟩
        dsimp only at hi ⊢
        match i₁, i₂ with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hi
        | ⟨0, _⟩, ⟨1, _⟩ => exact min_le_left _ _
        | ⟨1, _⟩, ⟨0, _⟩ => rw [norm_sub_rev]; exact min_le_left _ _
        | ⟨0, _⟩, ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨2, _⟩, ⟨0, _⟩ => rw [norm_sub_rev]; exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨1, _⟩, ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
        | ⟨2, _⟩, ⟨1, _⟩ => rw [norm_sub_rev]; exact (min_le_right _ _).trans (min_le_right _ _)
      have htri : ‖selfSimilarConfig p₁.1 - selfSimilarConfig p₂.1‖ ≤
          ‖y₀ k₁ - selfSimilarConfig p₁.1‖ + ‖y₀ k₁ - y₀ k₂‖ +
            ‖y₀ k₂ - selfSimilarConfig p₂.1‖ := by
        have h1 : ‖selfSimilarConfig p₁.1 - y₀ k₂‖ ≤
            ‖y₀ k₁ - selfSimilarConfig p₁.1‖ + ‖y₀ k₁ - y₀ k₂‖ := by
          rw [norm_sub_rev (y₀ k₁)]
          simpa only [sub_add_sub_cancel] using
            norm_add_le (selfSimilarConfig p₁.1 - y₀ k₁) (y₀ k₁ - y₀ k₂)
        have h2 := norm_add_le (selfSimilarConfig p₁.1 - y₀ k₂) (y₀ k₂ - selfSimilarConfig p₂.1)
        rw [sub_add_sub_cancel] at h2
        linarith
      have hε_d : 3 * ε_init ≤ 3 * d_conf / 8 := by linarith [min_le_right (δ₀ / 4) (d_conf / 8)]
      intro heq; rw [heq] at hb1 htri; rw [sub_self, norm_zero] at htri; linarith
  have hy₀_close : ∀ i : Fin 3, ∀ k ∈ swarmClusterFinset n i,
      ‖y₀ k - selfSimilarExpandSol 0 i‖ ≤ δ_use := fun i k hk ↦ by
    rw [selfSimilarExpandSol_zero]
    have hi : ((swarmIndexEquiv n).symm k).1 = i := mem_swarmClusterFinset_iff.mp hk
    have hself : selfSimilarConfig ((swarmIndexEquiv n).symm k).1 = selfSimilarConfig i :=
      congrArg selfSimilarConfig hi
    dsimp [y₀]; rw [hself, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg
      (by positivity)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_three _) hε_init.le
  obtain ⟨y, _, hy_sol, hy_all, _⟩ := hcor hδ_use_pos hδ_use_le y₀ hy₀_conf hy₀_close
  refine ⟨n, h, m_sub, y, a, c, ha0, ha12, hc, hn_pos, hm_sum, hm_simp,
    ⟨0, ⟨0, by decide⟩, ⟨2, by decide⟩, ?_, ?_⟩, hy_sol, hy_all⟩
  · change (2 * κ₄)⁻¹ * (-1 : ℝ) < 0; rw [mul_neg, mul_one, neg_lt_zero]; positivity
  · change 0 < (2 * κ₄)⁻¹ * (κ₄ + 1); positivity

/-- **Exact-boundary clarification for Corollary 16**: the literal `t ^ a` diameter bound written
in `corr:spiral` fails at `t = 0` (`(0 : ℝ) ^ a = 0`) whenever any cluster contains two distinct
vortices (`2 ≤ (S i).card`) of a collision-free initial configuration `y₀`. -/
theorem not_diam_le_rpow_at_zero {M : ℕ} {a : ℝ} (ha : 0 < a) {S : Finset (Fin M)}
    (h2S : 2 ≤ S.card) {y : ℝ → Fin M → ℂ} {y₀ : Fin M → ℂ} (hy0 : y 0 = y₀)
    (hy₀ : y₀ ∈ vortexConfigSpace (Fin M)) :
    ∃ k₁ ∈ S, ∃ k₂ ∈ S, ¬ ‖y 0 k₁ - y 0 k₂‖ ≤ (0 : ℝ) ^ a := by
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp h2S
  refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
  rw [hy0, Real.zero_rpow ha.ne', not_le]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (mem_vortexConfigSpace_iff.mp hy₀ hne))

end CorollarySixteen

end Papers.arxiv_2402_07316

end
