module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "An isometric extensor of
   metrics", arXiv:2407.03030, https://arxiv.org/abs/2407.03030. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03030.Stage3JMap

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Topological Embedding $\mathbf{J}$, Metric Extension on $\mathfrak{C}$, and Completeness

This module establishes the continuity, topological embedding property, and closedness of the
map $\mathbf{J} \colon X \to \mathrm{L}\$\mathrm{W}_1(A)$, defines the pulled-back compatible
metric extension operator $J^{\mathfrak{C}} \colon \mathfrak{C} \to \mathrm{Met}(X)$ on each
finite-distance class $\mathfrak{C} \in \mathrm{Met}(A) / {\sim}$, and proves that
$J^{\mathfrak{C}}$ is an isometric embedding preserving boundedness and (when $X$ carries a complete
ambient metric $w$ extending $m \in \mathfrak{C}$) completeness.

## Main declarations

- `Papers.arxiv_2407_03030.continuous_jMap`,
  `Papers.arxiv_2407_03030.exists_pos_forall_dist_le_of_lldwCompatibleMetric_lt`,
  `Papers.arxiv_2407_03030.isEmbedding_jMap`.
- `Papers.arxiv_2407_03030.dyadicSeqEDist_jMap_lt_top`,
  `Papers.arxiv_2407_03030.lldwCompatibleMetric_restrict_toTopologicalSpace_eq`,
  `Papers.arxiv_2407_03030.extClassMetric`, `Papers.arxiv_2407_03030.extClassMetric_restrict`,
  `Papers.arxiv_2407_03030.edist_extClassMetric`,
  `Papers.arxiv_2407_03030.isometry_extClassMetric`,
  `Papers.arxiv_2407_03030.isBounded_extClassMetric`.
- `Papers.arxiv_2407_03030.isComplete_extClassMetric`,
  `Papers.arxiv_2407_03030.isComplete_range_jMap`,
  `Papers.arxiv_2407_03030.isClosedEmbedding_jMap`,
  `Papers.arxiv_2407_03030.isClosedMap_jMap`.

## Source correspondence

- Source preprint: Yoshito Ishiki, *An isometric extensor of metrics*, `arXiv:2407.03030v4`.
- Section 4 (`extmet.tex` lines 4947–5986):
  - Lemma 4.6: `continuous_jMap`.
  - Proposition 4.7: `isEmbedding_jMap`.
  - Lemma 4.8: `dyadicSeqEDist_jMap_lt_top`,
    `lldwCompatibleMetric_restrict_toTopologicalSpace_eq`, `extClassMetric`,
    `extClassMetric_restrict`, `edist_extClassMetric`, `isBounded_extClassMetric`.
  - Proposition 4.9: `isComplete_extClassMetric`,
    `isComplete_range_jMap`, `isClosedEmbedding_jMap`, `isClosedMap_jMap`.

## Formalization Notes

- In the proof of Proposition 4.7 in `arXiv:2407.03030v4`, Case 1 writes
  condition `(a2)` $2^{-N+1} < w(z, A)$ for $z \in V_\eta$ before establishing continuity of
  $\mathbf{J}^{-1}$, and Case 2 writes $2^N \eta < 1$ and $\eta < \varepsilon / 2$ rather than
  accounting for the dyadic weight $2^{-(N+1)}$ at coordinate $s = N$. Here Case 1 uses the
  single-point cutoff form `exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one` (requiring only
  $\xi_N(p) = 1$), and Case 2 chooses $\eta > 0$ with $2^{N+1} \eta < \min(1, \varepsilon / 2)$.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.TopologicalSpace Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_03030

universe u

section ContinuityAndHelpers

private lemma dyadicSeqDist_le_of_range_and_tail {Z : Type*} [TopologicalSpace Z]
    {ℭ : CompatibleMetric.FiniteDistClass Z} {d : CompatibleMetric Z} (hd : d ∈ ℭ)
    (f g : DyadicSeqSpace Z ℭ) (N : ℕ) {A₀ B₀ : ℝ} (hA₀ : 0 ≤ A₀) (_hB₀ : 0 ≤ B₀)
    (hlow : ∀ s ≤ N, d (f s) (g s) ≤ A₀)
    (htail : ∀ s, N < s → d (f s) (g s) ≤ B₀) :
    dyadicSeqDist d f g ≤ A₀ + B₀ / 2 ^ (N + 1) := by
  have hs := summable_dyadicSeqDist_term hd f g
  rw [dyadicSeqDist_eq_tsum hd f g, ← hs.sum_add_tsum_nat_add (N + 1)]
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) / 2 ^ k) 1 := hasSum_geometric_two' 1
  have hterm_eq : ∀ k : ℕ, (1 : ℝ) / 2 ^ (k + 1) = (1 / 2 : ℝ) / 2 ^ k := fun k ↦ by
    rw [div_div, ← pow_succ']
  have hlow_le : ∑ s ∈ Finset.range (N + 1), d (f s) (g s) / 2 ^ (s + 1) ≤ A₀ := by
    calc
      ∑ s ∈ Finset.range (N + 1), d (f s) (g s) / 2 ^ (s + 1)
          ≤ ∑ s ∈ Finset.range (N + 1), A₀ * ((1 / 2 : ℝ) / 2 ^ s) := by
            refine Finset.sum_le_sum fun s hsN ↦ ?_
            rw [← hterm_eq s, mul_one_div]
            exact div_le_div_of_nonneg_right
              (hlow s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hsN))) (by positivity)
      _ = A₀ * ∑ s ∈ Finset.range (N + 1), (1 / 2 : ℝ) / 2 ^ s := (Finset.mul_sum _ _ _).symm
      _ ≤ A₀ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hA₀
            have hle : ∑ s ∈ Finset.range (N + 1), (1 / 2 : ℝ) / 2 ^ s ≤
                ∑' s : ℕ, (1 / 2 : ℝ) / 2 ^ s :=
              hgeom.summable.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ by positivity
            exact hle.trans_eq hgeom.tsum_eq
      _ = A₀ := mul_one A₀
  have htail_hasSum :
      HasSum (fun k : ℕ ↦ (B₀ / 2 ^ (N + 1)) * ((1 / 2 : ℝ) / 2 ^ k)) (B₀ / 2 ^ (N + 1)) := by
    simpa only [mul_one] using hgeom.mul_left (B₀ / 2 ^ (N + 1))
  have htail_le :
      (∑' k : ℕ, d (f (k + (N + 1))) (g (k + (N + 1))) / 2 ^ (k + (N + 1) + 1)) ≤
        B₀ / 2 ^ (N + 1) := by
    rw [← htail_hasSum.tsum_eq]
    refine (hs.comp_injective (add_left_injective (N + 1))).tsum_le_tsum (fun k ↦ ?_)
      htail_hasSum.summable
    have hk : N < k + (N + 1) := by omega
    have hpow : (2 : ℝ) ^ (k + (N + 1) + 1) = (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (k + 1) := by
      rw [show k + (N + 1) + 1 = (N + 1) + (k + 1) by omega, pow_add]
    calc
      d (f (k + (N + 1))) (g (k + (N + 1))) / 2 ^ (k + (N + 1) + 1)
          ≤ B₀ / 2 ^ (k + (N + 1) + 1) :=
            div_le_div_of_nonneg_right (htail _ hk) (by positivity)
      _ = (B₀ / 2 ^ (N + 1)) * ((1 / 2 : ℝ) / 2 ^ k) := by
            rw [hpow, ← hterm_eq k]; ring
  linarith

private lemma dist_aPt_le_two_mul_distToSet {X : Type u} [TopologicalSpace X] {A : Set X} {k : ℕ}
    {w : CompatibleMetric X} (D : WDCollection X A k w) {z : X} {P : D.cover} (hzP : z ∈ P.1) :
    w z (D.aPt P) ≤ 2 * distToSet w z A := by
  have hdy_nn : 0 ≤ distToSet w (D.yPt P) A := distToSet_nonneg w _ _
  have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_add_left 1 k)
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (k + 1) := by positivity
  have hball : w (D.yPt P) z ≤ distToSet w (D.yPt P) A / 4 :=
    (D.subset_ball P z hzP).le.trans (div_le_div_of_nonneg_left hdy_nn (by norm_num) hpow)
  have hdiff : distToSet w (D.yPt P) A - distToSet w z A ≤ w (D.yPt P) z :=
    (le_abs_self _).trans (abs_distToSet_sub_le w (D.yPt P) z A)
  have hya : w (D.yPt P) (D.aPt P) ≤ 5 / 4 * distToSet w (D.yPt P) A := by
    have hfrac : ((4 : ℝ) ^ (k + 1) + 1) / (4 : ℝ) ^ (k + 1) ≤ 5 / 4 := by
      rw [div_le_div_iff₀ hpow_pos (by norm_num)]
      linarith
    exact (D.dist_yPt_aPt_le P).trans (mul_le_mul_of_nonneg_right hfrac hdy_nn)
  have htri : w z (D.aPt P) ≤ w (D.yPt P) z + w (D.yPt P) (D.aPt P) := by
    rw [w.dist_comm (D.yPt P) z]
    exact w.dist_triangle z (D.yPt P) (D.aPt P)
  linarith

private lemma four_zpow_neg_sub_one_le {N : ℕ} :
    16 * (4 : ℝ) ^ (-(N : ℤ) - 1) ≤ 4 * (1 / 2 : ℝ) ^ N := by
  rw [show -(N : ℤ) - 1 = -((N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    pow_succ]
  have heq : (16 : ℝ) * ((4 : ℝ) ^ N * 4)⁻¹ = 4 / (4 : ℝ) ^ N := by field_simp; ring
  rw [heq, one_div, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) N)

end ContinuityAndHelpers

section ContinuityAndEmbedding

variable {X : Type u} [TopologicalSpace X] {A : Set X}
  {ℭ : CompatibleMetric.FiniteDistClass ↥A} {m : CompatibleMetric ↥A}
  {w : CompatibleMetric X}

/-- Continuity of `jMap : X → lldwSpace D ℭ` when `A` is a nonempty closed subset of `X`. -/
theorem continuous_jMap (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O)) :
    Continuous (jMap hAne hm hw_ext D σ hσ_range hσ_supp) := by
  let _ : MetricSpace X := w.toMetricSpace
  let _ : MetricSpace (lldwSpace D ℭ) := (lldwCompatibleMetric D hm).toMetricSpace
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let b : ↥A := ⟨hAne.some, hAne.some_mem⟩
  let B₀ : ℝ := 8 * w p b.1 + 5
  have hB₀_pos : 0 < B₀ := by linarith [w.dist_nonneg p b.1]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hB₀_pos)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have htail_lt : B₀ / 2 ^ (N + 1) < ε / 2 := by
    have hpow : B₀ / 2 ^ (N + 1) ≤ B₀ * (1 / 2 : ℝ) ^ N := by
      have hle : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ N)
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hB₀_pos.le (by positivity) hle
    exact hpow.trans_lt ((lt_div_iff₀' hB₀_pos).mp hN)
  have hterm_cont (s : ℕ) :
      Continuous (fun z : X ↦
        dwCompatibleMetric D hm (jMapTerm D σ hσ_supp ℭ z s) (jMapTerm D σ hσ_supp ℭ p s)) := by
    let _ : MetricSpace (WassersteinSpace1 ↥A ℭ × wdSupSpace D) :=
      (dwCompatibleMetric D hm).toMetricSpace
    have hJt : Continuous (fun z : X ↦ jMapTerm D σ hσ_supp ℭ z s) :=
      (continuous_hlMap hA hm hw_ext D s).prodMk (continuous_hrMap D σ hσ_supp s)
    exact hJt.dist continuous_const
  have hlow_ev : ∀ᶠ z in 𝓝 p, ∀ s ∈ Finset.range (N + 1),
      dwCompatibleMetric D hm (jMapTerm D σ hσ_supp ℭ z s) (jMapTerm D σ hσ_supp ℭ p s) <
        ε / 3 := by
    refine (Finset.range (N + 1)).eventually_all.mpr fun s _ ↦ ?_
    refine (isOpen_lt (hterm_cont s) continuous_const).mem_nhds ?_
    change dwCompatibleMetric D hm (jMapTerm D σ hσ_supp ℭ p s) (jMapTerm D σ hσ_supp ℭ p s) <
      ε / 3
    rw [(dwCompatibleMetric D hm).dist_self']
    positivity
  have hball_ev : ∀ᶠ z in 𝓝 p, w z p < 1 := Metric.ball_mem_nhds p one_pos
  refine (hlow_ev.and hball_ev).mono fun z ⟨hz_low, hz_ball⟩ ↦ ?_
  change lldwCompatibleMetric D hm (jMap hAne hm hw_ext D σ hσ_range hσ_supp z)
    (jMap hAne hm hw_ext D σ hσ_range hσ_supp p) < ε
  rw [lldwCompatibleMetric_apply]
  have hle := dyadicSeqDist_le_of_range_and_tail (dwCompatibleMetric_mem D hm)
    (jMap hAne hm hw_ext D σ hσ_range hσ_supp z)
    (jMap hAne hm hw_ext D σ hσ_range hσ_supp p) N
    (by positivity : 0 ≤ ε / 3) hB₀_pos.le
    (fun s hsN ↦ (hz_low s (Finset.mem_range.mpr (Nat.lt_succ_of_le hsN))).le)
    (fun s _ ↦ by
      rw [jMap_apply, jMap_apply, dwCompatibleMetric_apply, jMapTerm_fst, jMapTerm_fst,
        jMapTerm_snd, jMapTerm_snd]
      have htri := wasserstein1Dist_triangle hm (hlMap D ℭ z s)
        (wasserstein1Emb ↥A ℭ b) (hlMap D ℭ p s)
      rw [wasserstein1Dist_comm hm (wasserstein1Emb ↥A ℭ b) (hlMap D ℭ p s)] at htri
      have h1 := wasserstein1Dist_hlMap_emb_le hm hw_ext D z b s
      have h2 := wasserstein1Dist_hlMap_emb_le hm hw_ext D p b s
      have h3 := dist_hrMap_le_one D σ hσ_range hσ_supp z p s
      have hwzb : w z b.1 ≤ 1 + w p b.1 := by linarith [w.dist_triangle z p b.1]
      dsimp [B₀]
      linarith)
  linarith

/-- For every `d ∈ ℭ` and `x, y : X`, the extended dyadic distance between `jMap ... x` and
`jMap ... y` under `dwCompatibleMetric D hd` is finite. -/
theorem dyadicSeqEDist_jMap_lt_top (hAne : A.Nonempty) (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) (x y : X) :
    dyadicSeqEDist (dwCompatibleMetric D hd)
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp x)
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp y) < ⊤ := by
  rw [← measurableMapEDist_dyadicSeqEquiv]
  exact measurableMapEDist_lt_top dyadicProbMeasure (dwCompatibleMetric_mem D hd) _ _

/-- For every `d, e ∈ ℭ`, `lldwCompatibleMetric D hd` and `lldwCompatibleMetric D he` induce the
exact same subspace topology on `Set.range jMap`. -/
theorem lldwCompatibleMetric_restrict_toTopologicalSpace_eq (hAne : A.Nonempty) (hm : m ∈ ℭ)
    (hw_ext : w.restrict A = m) (D : ∀ s : ℕ, WDCollection X A s w)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    {d e : CompatibleMetric ↥A} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    let J := jMap hAne hm hw_ext D σ hσ_range hσ_supp
    (((lldwCompatibleMetric D hd).restrict (Set.range J)).toMetricSpace.toUniformSpace
        ).toTopologicalSpace =
      (((lldwCompatibleMetric D he).restrict (Set.range J)).toMetricSpace.toUniformSpace
        ).toTopologicalSpace := by
  intro J
  rw [CompatibleMetric.toMetricSpace_toTopologicalSpace,
    CompatibleMetric.toMetricSpace_toTopologicalSpace]

/-- Reverse metric-ball control for `jMap`: when every `D s` is strong, for every `p : X` and
`ε > 0`, there exists `η > 0` such that `lldwCompatibleMetric D hm (jMap ... p) (jMap ... z) < η`
implies `w z p ≤ ε`. -/
theorem exists_pos_forall_dist_le_of_lldwCompatibleMetric_lt (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    (p : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z : X,
      lldwCompatibleMetric D hm
        (jMap hAne hm hw_ext D σ hσ_range hσ_supp p)
        (jMap hAne hm hw_ext D σ hσ_range hσ_supp z) < η → w z p ≤ ε := by
  by_cases hp : p ∈ A
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (ε / 2) / 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hN_le : 4 * (2 : ℝ) ^ (-(N : ℤ)) ≤ ε / 2 := by
      have heq : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2 : ℝ) ^ N := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [heq]
      linarith [(lt_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mp hN]
    let η : ℝ := min 1 (ε / 2) / (2 * (2 : ℝ) ^ (N + 1))
    have hη_pos : 0 < η := div_pos (lt_min one_pos (half_pos hε)) (by positivity)
    have h2Nη : (2 : ℝ) ^ (N + 1) * η = min 1 (ε / 2) / 2 := by dsimp [η]; field_simp
    have h2Nη_lt1 : (2 : ℝ) ^ (N + 1) * η < 1 := by rw [h2Nη]; linarith [min_le_left 1 (ε / 2)]
    have h2Nη_ltε : (2 : ℝ) ^ (N + 1) * η < ε / 2 := by
      rw [h2Nη]; linarith [min_le_right 1 (ε / 2), half_pos hε]
    refine ⟨η, hη_pos, fun z hz ↦ ?_⟩
    rw [(lldwCompatibleMetric D hm).dist_comm] at hz
    by_cases hzA : z ∈ A
    · have hiso := lldwCompatibleMetric_jMap_coe hAne hm hw_ext D σ hσ_range hσ_supp hm
        ⟨z, hzA⟩ ⟨p, hp⟩
      have hm_eq : m ⟨z, hzA⟩ ⟨p, hp⟩ = w z p := by
        rw [← hw_ext, CompatibleMetric.restrict_apply]
      have hwzp_eq : w z p = lldwCompatibleMetric D hm
          (jMap hAne hm hw_ext D σ hσ_range hσ_supp z)
          (jMap hAne hm hw_ext D σ hσ_range hσ_supp p) :=
        hm_eq.symm.trans hiso.symm
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := one_le_pow₀ (by norm_num)
      have hη_lt : η < ε / 2 := by nlinarith [hη_pos]
      linarith [hwzp_eq]
    · have hterm := dist_term_le_two_pow_mul_dyadicSeqDist (dwCompatibleMetric_mem D hm)
        (jMap hAne hm hw_ext D σ hσ_range hσ_supp z)
        (jMap hAne hm hw_ext D σ hσ_range hσ_supp p) N
      rw [← lldwCompatibleMetric_apply, jMap_apply, jMap_apply, dwCompatibleMetric_apply,
        jMapTerm_fst, jMapTerm_fst, jMapTerm_snd, jMapTerm_snd,
        hrMap_eq_zero_of_mem_A D σ hσ_supp hp N] at hterm
      have hlt_prod : (2 : ℝ) ^ (N + 1) *
          lldwCompatibleMetric D hm (jMap hAne hm hw_ext D σ hσ_range hσ_supp z)
            (jMap hAne hm hw_ext D σ hσ_range hσ_supp p) < (2 : ℝ) ^ (N + 1) * η :=
        mul_lt_mul_of_pos_left hz (by positivity)
      have hhr_lt : dist (hrMap D σ hσ_supp z N) 0 < 1 := by
        linarith [wasserstein1Dist_nonneg hm (hlMap D ℭ z N) (hlMap D ℭ p N)]
      have hhl_lt : wasserstein1Dist hm (hlMap D ℭ z N) (hlMap D ℭ p N) < ε / 2 := by
        linarith [dist_nonneg (x := hrMap D σ hσ_supp z N) (y := (0 : wdSupSpace D))]
      have hdistA : distToSet w z A ≤ 2 * (2 : ℝ) ^ (-(N : ℤ)) := by
        have h := distToSet_le_of_dist_hrMap_zero_lt_one D σ hσ_supp hσ_one hhr_lt
        have hpow : (2 : ℝ) ^ (-(N : ℤ) + 1) = 2 * (2 : ℝ) ^ (-(N : ℤ)) := by
          rw [zpow_add₀ (by norm_num)]; norm_num; ring
        linarith
      have _ : T1Space ↥A := (t2Space_of_finiteDistClass ℭ).t1Space
      let F : Finset (D N).cover := ((D N).finite_support_at z).toFinset
      have hsum1 : ∑ O ∈ F, (D N).partFun O z = 1 :=
        (D N).sum_partFun_eq_one_of_notMem hzA fun _ hO ↦ (Set.Finite.mem_toFinset _).mpr hO
      have hF_ne : F.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        simp [hem] at hsum1
      obtain ⟨P, hPF, hP_min⟩ :=
        Finset.exists_min_image F (fun O ↦ w ((D N).aPt O) p) hF_ne
      have hwP_le : w ((D N).aPt P) p ≤ wasserstein1Dist hm (hlMap D ℭ z N) (hlMap D ℭ p N) := by
        rw [hlMap_of_notMem D ℭ hzA N, hlMap_of_mem D ℭ hp N, wasserstein1Dist_convexComb_dirac]
        calc
          w ((D N).aPt P) p = (∑ O ∈ F, (D N).partFun O z) * w ((D N).aPt P) p := by
            rw [hsum1, one_mul]
          _ = ∑ O ∈ F, (D N).partFun O z * w ((D N).aPt P) p := Finset.sum_mul _ _ _
          _ ≤ ∑ O ∈ F, (D N).partFun O z * m ⟨(D N).aPt O, (D N).aPt_mem O⟩ ⟨p, hp⟩ := by
            refine Finset.sum_le_sum fun O hOF ↦ ?_
            have hm_O : m ⟨(D N).aPt O, (D N).aPt_mem O⟩ ⟨p, hp⟩ = w ((D N).aPt O) p := by
              rw [← hw_ext, CompatibleMetric.restrict_apply]
            rw [hm_O]
            exact mul_le_mul_of_nonneg_left (hP_min O hOF) ((D N).partFun_nonneg O z)
      have hzP : z ∈ P.1 :=
        (D N).support_partFun_subset P
          ((Set.Finite.mem_toFinset ((D N).finite_support_at z)).mp hPF)
      have hzaPt : w z ((D N).aPt P) ≤ 4 * (2 : ℝ) ^ (-(N : ℤ)) := by
        linarith [dist_aPt_le_two_mul_distToSet (D N) hzP]
      have htri := w.dist_triangle z ((D N).aPt P) p
      linarith
  · have hd_pos : 0 < distToSet w p A := distToSet_pos_of_isClosed_notMem w hA hAne hp
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
      (lt_min (half_pos hd_pos) (div_pos hε (by positivity : 0 < 4 * distToSet w p A)))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hN1 : (2 : ℝ) ^ (-(N : ℤ) + 1) ≤ distToSet w p A := by
      have heq : (2 : ℝ) ^ (-(N : ℤ) + 1) = 2 * (1 / 2 : ℝ) ^ N := by
        rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div, inv_pow]
        norm_num; ring
      rw [heq]; linarith [hN.trans_le (min_le_left _ _)]
    have hN2 : 16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * distToSet w p A ≤ ε := by
      have hlt : 4 * distToSet w p A * (1 / 2 : ℝ) ^ N < ε := by
        have h := hN.trans_le (min_le_right _ _)
        have hpos : 0 < 4 * distToSet w p A := by positivity
        linarith [(lt_div_iff₀' hpos).mp h]
      calc
        16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * distToSet w p A
            ≤ (4 * (1 / 2 : ℝ) ^ N) * distToSet w p A :=
              mul_le_mul_of_nonneg_right four_zpow_neg_sub_one_le hd_pos.le
        _ = 4 * distToSet w p A * (1 / 2 : ℝ) ^ N := by ring
        _ ≤ ε := hlt.le
    have hξp : cutoffXi w A N p = 1 := cutoffXi_eq_one_of_le w A N hN1
    let η : ℝ := 1 / (2 * (2 : ℝ) ^ (N + 1))
    have hη_pos : 0 < η := by positivity
    refine ⟨η, hη_pos, fun z hz ↦ ?_⟩
    rw [(lldwCompatibleMetric D hm).dist_comm] at hz
    have hterm := dist_term_le_two_pow_mul_dyadicSeqDist (dwCompatibleMetric_mem D hm)
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp z)
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp p) N
    rw [← lldwCompatibleMetric_apply, jMap_apply, jMap_apply, dwCompatibleMetric_apply,
      jMapTerm_fst, jMapTerm_fst, jMapTerm_snd, jMapTerm_snd] at hterm
    have hlt_prod : (2 : ℝ) ^ (N + 1) *
        lldwCompatibleMetric D hm (jMap hAne hm hw_ext D σ hσ_range hσ_supp z)
          (jMap hAne hm hw_ext D σ hσ_range hσ_supp p) < 1 / 2 := by
      have h := mul_lt_mul_of_pos_left hz (by positivity : (0 : ℝ) < 2 ^ (N + 1))
      have heq : (2 : ℝ) ^ (N + 1) * η = 1 / 2 := by dsimp [η]; field_simp
      linarith
    have hhr_lt : dist (hrMap D σ hσ_supp z N) (hrMap D σ hσ_supp p N) < 1 := by
      linarith [wasserstein1Dist_nonneg hm (hlMap D ℭ z N) (hlMap D ℭ p N)]
    obtain ⟨_, _, _, _, _, _, hdist_le⟩ :=
      exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one D (hstrong N) σ hσ_range hσ_supp hσ_one
        hξp hhr_lt
    exact hdist_le.trans hN2

/-- When every `D s` is strong, `jMap : X → lldwSpace D ℭ` is a topological embedding. -/
theorem isEmbedding_jMap (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1) :
    Topology.IsEmbedding (jMap hAne hm hw_ext D σ hσ_range hσ_supp) := by
  let J := jMap hAne hm hw_ext D σ hσ_range hσ_supp
  have hcont : Continuous J := continuous_jMap hA hAne hm hw_ext D σ hσ_range hσ_supp
  have hinj : Function.Injective J := fun z p hEq ↦ by
    by_contra hne
    have hw_pos : 0 < w z p := (w.dist_pos' (x := z) (y := p)).mpr hne
    obtain ⟨η, hη, hrev⟩ := exists_pos_forall_dist_le_of_lldwCompatibleMetric_lt
      hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one p (half_pos hw_pos)
    have h0 : lldwCompatibleMetric D hm (J p) (J z) < η := by
      rw [hEq, (lldwCompatibleMetric D hm).dist_self']; exact hη
    linarith [hrev z h0]
  refine ⟨Topology.isInducing_iff_nhds.mpr fun p ↦ le_antisymm hcont.continuousAt.le_comap ?_, hinj⟩
  intro U hU
  let _ : MetricSpace X := w.toMetricSpace
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨η, hη, hrev⟩ := exists_pos_forall_dist_le_of_lldwCompatibleMetric_lt
    hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one p (half_pos hε)
  have hV_open : IsOpen {y : lldwSpace D ℭ | lldwCompatibleMetric D hm (J p) y < η} := by
    let _ : MetricSpace (lldwSpace D ℭ) := (lldwCompatibleMetric D hm).toMetricSpace
    convert Metric.isOpen_ball (x := J p) (ε := η) using 1
    ext y
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, CompatibleMetric.toMetricSpace_dist,
      CompatibleMetric.dist_comm']
  have hV_nhds : {y : lldwSpace D ℭ | lldwCompatibleMetric D hm (J p) y < η} ∈ 𝓝 (J p) :=
    hV_open.mem_nhds (by rw [Set.mem_ofPred_eq, (lldwCompatibleMetric D hm).dist_self']; exact hη)
  refine Filter.mem_comap.mpr ⟨_, hV_nhds, fun z hz ↦ ?_⟩
  exact hball (Metric.mem_ball.mpr (lt_of_le_of_lt (hrev z hz) (half_lt_self hε)))

/-- Extended compatible metric `J^ℭ(d) ∈ CompatibleMetric X` on `X` obtained by pulling back
`lldwCompatibleMetric D hd` along the topological embedding `jMap`. -/
noncomputable def extClassMetric (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) : CompatibleMetric X :=
  PaperLib.Topology.IsEmbedding.comapCompatibleMetric
    (isEmbedding_jMap hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one)
    (lldwCompatibleMetric D hd)

/-- Definitional unfolding of `extClassMetric`. -/
lemma extClassMetric_def (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) :
    extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd =
      PaperLib.Topology.IsEmbedding.comapCompatibleMetric
        (isEmbedding_jMap hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one)
        (lldwCompatibleMetric D hd) :=
  rfl

/-- Pointwise evaluation of `extClassMetric`. -/
@[simp, grind =]
lemma extClassMetric_apply (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) (x y : X) :
    extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd x y =
      lldwCompatibleMetric D hd
        (jMap hAne hm hw_ext D σ hσ_range hσ_supp x)
        (jMap hAne hm hw_ext D σ hσ_range hσ_supp y) :=
  rfl

/-- Restricting `extClassMetric ... hd` to `A` recovers `d`. -/
@[simp]
theorem extClassMetric_restrict (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) :
    (extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd).restrict A = d := by
  ext x y
  rw [CompatibleMetric.restrict_apply, extClassMetric_apply, lldwCompatibleMetric_jMap_coe]

/-- Supremum extended distance preservation on `ℭ`:
`edist (extClassMetric ... hd) (extClassMetric ... he) = edist d e`. -/
theorem edist_extClassMetric (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d e : CompatibleMetric ↥A} (hd : d ∈ ℭ) (he : e ∈ ℭ) :
    edist (extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd)
      (extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one he) = edist d e := by
  refine le_antisymm ?_ ?_
  · rw [← edist_lldwCompatibleMetric D hd he]
    simp only [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def,
      extClassMetric_apply]
    exact iSup_le fun p ↦ le_iSup
      (fun q : lldwSpace D ℭ × lldwSpace D ℭ ↦
        ENNReal.ofReal |lldwCompatibleMetric D hd q.1 q.2 - lldwCompatibleMetric D he q.1 q.2|)
      (jMap hAne hm hw_ext D σ hσ_range hσ_supp p.1,
        jMap hAne hm hw_ext D σ hσ_range hσ_supp p.2)
  · simp only [CompatibleMetric.edist_eq_supEDist, CompatibleMetric.supEDist_def]
    refine iSup_le fun q ↦ ?_
    refine le_iSup_of_le (q.1.1, q.2.1) (le_of_eq ?_)
    rw [extClassMetric_apply, extClassMetric_apply,
      lldwCompatibleMetric_jMap_coe, lldwCompatibleMetric_jMap_coe]

/-- The class extension operator `d ↦ extClassMetric ... d.2` on `ℭ` is an isometry. -/
theorem isometry_extClassMetric (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1) :
    Isometry (fun d : ℭ ↦
      extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one d.2) :=
  fun d e ↦ edist_extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one d.2 e.2

/-- Boundedness preservation: if `d ∈ ℭ` is bounded on `↥A`, then `extClassMetric ... hd` is
bounded on `X`. -/
theorem isBounded_extClassMetric (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) (hbd : d.IsBounded Set.univ) :
    (extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd).IsBounded
      Set.univ := by
  obtain ⟨C, hC⟩ := (d.isBounded_iff Set.univ).mp hbd
  rw [(extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd).isBounded_iff]
  refine ⟨C + 1, fun x _ y _ ↦ ?_⟩
  rw [extClassMetric_apply]
  exact lldwCompatibleMetric_jMap_le_of_forall_le hAne hm hw_ext D σ hσ_range hσ_supp hd
    (fun a b ↦ hC a trivial b trivial) x y

end ContinuityAndEmbedding

/-! ### 5. Completeness of Extended Metrics and Closedness of $\mathbf{J}$ -/

section SubseqHelpers

private lemma exists_strictMono_forall_mem {α : Type*} {P : α → Prop} {u : ℕ → α}
    (h : ∀ M : ℕ, ∃ i ≥ M, P (u i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, P (u (φ k)) := by
  let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (h 0).choose fun _ prev ↦ (h (prev + 1)).choose
  have hlt : ∀ k : ℕ, φ k < φ (k + 1) := fun k ↦ (h (φ k + 1)).choose_spec.1
  have hP : ∀ k : ℕ, P (u (φ k)) := fun k ↦ by
    cases k with
    | zero => exact (h 0).choose_spec.2
    | succ k => exact (h (φ k + 1)).choose_spec.2
  exact ⟨φ, strictMono_nat_of_lt_succ hlt, hP⟩

private lemma exists_strictMono_tendsto_zero_of_ciInf_eq_zero {g : ℕ → ℝ}
    (hpos : ∀ i : ℕ, 0 < g i) (hinf : (⨅ i : ℕ, g i) = 0) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k ↦ g (ψ k)) atTop (𝓝 0) := by
  have hex : ∀ (M : ℕ) {δ : ℝ}, 0 < δ → ∃ i ≥ M, g i < δ := fun M {δ} hδ ↦ by
    by_contra! hge
    by_cases hM0 : M = 0
    · subst hM0
      have hle : δ ≤ ⨅ i : ℕ, g i := le_ciInf fun i ↦ hge i (Nat.zero_le i)
      linarith
    · have hne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hM0)⟩
      let δ₀ : ℝ := min δ ((Finset.range M).inf' hne g)
      have hδ₀_pos : 0 < δ₀ :=
        lt_min hδ ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hpos i)
      have hle : δ₀ ≤ ⨅ i : ℕ, g i := le_ciInf fun i ↦ by
        by_cases hi : i < M
        · exact (min_le_right _ _).trans (Finset.inf'_le g (Finset.mem_range.mpr hi))
        · exact (min_le_left _ _).trans (hge i (Nat.le_of_not_lt hi))
      linarith
  let ψ : ℕ → ℕ := fun k ↦
    Nat.recOn k (hex 0 one_pos).choose fun n prev ↦
      (hex (prev + 1) (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℝ) + 1))).choose
  have hlt : ∀ k : ℕ, ψ k < ψ (k + 1) := fun k ↦
    (hex (ψ k + 1) (by positivity : (0 : ℝ) < 1 / ((k + 1 : ℝ) + 1))).choose_spec.1
  have hbd : ∀ k : ℕ, g (ψ k) ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
    cases k with
    | zero =>
      simpa [ψ] using (hex 0 one_pos).choose_spec.2.le
    | succ n =>
      have hs := (hex (ψ n + 1) (by positivity : (0 : ℝ) < 1 / ((n + 1 : ℝ) + 1))).choose_spec.2.le
      simpa [ψ, Nat.cast_add, Nat.cast_one] using hs
  refine ⟨ψ, strictMono_nat_of_lt_succ hlt, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (hpos (ψ k)).le) hbd

end SubseqHelpers

section CompletenessAndClosedMap

variable {X : Type u} [TopologicalSpace X] {A : Set X}
  {ℭ : CompatibleMetric.FiniteDistClass ↥A} {m : CompatibleMetric ↥A}
  {w : CompatibleMetric X}

private lemma exists_subseq_tendsto_of_cauchy_jMap (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m) (hw_comp : w.IsComplete)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) (hd_comp : d.IsComplete)
    {u : ℕ → X}
    (hu : ∀ ε > 0, ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
      lldwCompatibleMetric D hd
        (jMap hAne hm hw_ext D σ hσ_range hσ_supp (u i))
        (jMap hAne hm hw_ext D σ hσ_range hσ_supp (u j)) < ε) :
    ∃ (φ : ℕ → ℕ) (p : X), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 p) := by
  let J := jMap hAne hm hw_ext D σ hσ_range hσ_supp
  by_cases hev : ∃ i₀ : ℕ, ∀ i ≥ i₀, u i ∉ A
  · obtain ⟨i₀, hi₀⟩ := hev
    let _ : MetricSpace X := w.toMetricSpace
    have _ : CompleteSpace X := hw_comp
    let v : ℕ → X := fun i ↦ u (i + i₀)
    have hv_notA : ∀ i : ℕ, v i ∉ A := fun i ↦ hi₀ (i + i₀) (Nat.le_add_left i₀ i)
    have hv_cauchy : ∀ ε > 0, ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
        lldwCompatibleMetric D hd (J (v i)) (J (v j)) < ε := fun ε hε ↦ by
      obtain ⟨K, hK⟩ := hu ε hε
      exact ⟨K, fun i hi j hj ↦ hK (i + i₀) (by omega) (j + i₀) (by omega)⟩
    have hhr_ev : ∀ n : ℕ, ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K,
        dist (hrMap D σ hσ_supp (v i) n) (hrMap D σ hσ_supp (v j) n) < 1 := fun n ↦ by
      let η : ℝ := 1 / (2 * (2 : ℝ) ^ (n + 1))
      obtain ⟨K, hK⟩ := hv_cauchy η (by positivity)
      refine ⟨K, fun i hi j hj ↦ ?_⟩
      have hterm := dist_term_le_two_pow_mul_dyadicSeqDist (dwCompatibleMetric_mem D hd)
        (J (v i)) (J (v j)) n
      rw [← lldwCompatibleMetric_apply, jMap_apply, jMap_apply, dwCompatibleMetric_apply,
        jMapTerm_fst, jMapTerm_fst, jMapTerm_snd, jMapTerm_snd] at hterm
      have hlt : (2 : ℝ) ^ (n + 1) * lldwCompatibleMetric D hd (J (v i)) (J (v j)) < 1 / 2 := by
        have h := mul_lt_mul_of_pos_left (hK i hi j hj) (by positivity : (0 : ℝ) < 2 ^ (n + 1))
        have heq : (2 : ℝ) ^ (n + 1) * η = 1 / 2 := by dsimp [η]; field_simp
        linarith
      linarith [wasserstein1Dist_nonneg hd (hlMap D ℭ (v i) n) (hlMap D ℭ (v j) n)]
    let r : ℝ := ⨅ i : ℕ, distToSet w (v i) A
    have hbdd : BddBelow (Set.range fun i : ℕ ↦ distToSet w (v i) A) :=
      ⟨0, by rintro _ ⟨i, rfl⟩; exact distToSet_nonneg w (v i) A⟩
    have hr_nn : 0 ≤ r := le_ciInf fun i ↦ distToSet_nonneg w (v i) A
    rcases lt_or_eq_of_le hr_nn with hr_pos | hr_zero
    · obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (half_pos hr_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      have hn₀_le : (2 : ℝ) ^ (-(n₀ : ℤ) + 1) ≤ r := by
        have heq : (2 : ℝ) ^ (-(n₀ : ℤ) + 1) = 2 * (1 / 2 : ℝ) ^ n₀ := by
          rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div, inv_pow]
          norm_num; ring
        rw [heq]; linarith
      obtain ⟨K₀, hK₀⟩ := hhr_ev n₀
      let C : ℝ := 5 * distToSet w (v K₀) A +
        (∑ j ∈ Finset.range K₀, distToSet w (v j) A) + 1
      have hC_pos : 0 < C := by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₀, distToSet w (v j) A :=
          Finset.sum_nonneg fun j _ ↦ distToSet_nonneg w (v j) A
        linarith [distToSet_nonneg w (v K₀) A]
      have hv_dist_le_C : ∀ i : ℕ, distToSet w (v i) A ≤ C := fun i ↦ by
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₀, distToSet w (v j) A :=
          Finset.sum_nonneg fun j _ ↦ distToSet_nonneg w (v j) A
        by_cases hi : K₀ ≤ i
        · have hξK₀ : cutoffXi w A n₀ (v K₀) = 1 :=
            cutoffXi_eq_one_of_le w A n₀ (hn₀_le.trans (ciInf_le hbdd K₀))
          obtain ⟨_, _, _, _, _, _, hw_le⟩ :=
            exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one D (hstrong n₀) σ hσ_range hσ_supp
              hσ_one hξK₀ (hK₀ i hi K₀ le_rfl)
          have h16_le : 16 * (4 : ℝ) ^ (-(n₀ : ℤ) - 1) ≤ 4 := by
            have h1 : (1 / 2 : ℝ) ^ n₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith [four_zpow_neg_sub_one_le (N := n₀)]
          have hw_le4 : w (v i) (v K₀) ≤ 4 * distToSet w (v K₀) A :=
            hw_le.trans (mul_le_mul_of_nonneg_right h16_le (distToSet_nonneg w (v K₀) A))
          have hdiff : distToSet w (v i) A - distToSet w (v K₀) A ≤ w (v i) (v K₀) :=
            (le_abs_self _).trans (abs_distToSet_sub_le w (v i) (v K₀) A)
          dsimp [C]; linarith
        · have hmem : i ∈ Finset.range K₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hi)
          have hle_sum : distToSet w (v i) A ≤ ∑ j ∈ Finset.range K₀, distToSet w (v j) A :=
            Finset.single_le_sum (fun j _ ↦ distToSet_nonneg w (v j) A) hmem
          dsimp [C]; linarith [distToSet_nonneg w (v K₀) A]
      have hv_w_cauchy : CauchySeq v := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
          (lt_min (half_pos hr_pos) (div_pos hε (by positivity : 0 < 4 * C)))
          (by norm_num : (1 / 2 : ℝ) < 1)
        have hN_r : (2 : ℝ) ^ (-(N : ℤ) + 1) ≤ r := by
          have heq : (2 : ℝ) ^ (-(N : ℤ) + 1) = 2 * (1 / 2 : ℝ) ^ N := by
            rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div, inv_pow]
            norm_num; ring
          rw [heq]; linarith [hN.trans_le (min_le_left _ _)]
        have hN_ε : 16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * C < ε := by
          have hlt : 4 * C * (1 / 2 : ℝ) ^ N < ε :=
            (lt_div_iff₀' (by positivity : 0 < 4 * C)).mp (hN.trans_le (min_le_right _ _))
          calc
            16 * (4 : ℝ) ^ (-(N : ℤ) - 1) * C ≤ (4 * (1 / 2 : ℝ) ^ N) * C :=
              mul_le_mul_of_nonneg_right four_zpow_neg_sub_one_le hC_pos.le
            _ = 4 * C * (1 / 2 : ℝ) ^ N := by ring
            _ < ε := hlt
        obtain ⟨K, hK⟩ := hhr_ev N
        refine ⟨K, fun i hi j hj ↦ ?_⟩
        have hξj : cutoffXi w A N (v j) = 1 :=
          cutoffXi_eq_one_of_le w A N (hN_r.trans (ciInf_le hbdd j))
        obtain ⟨_, _, _, _, _, _, hw_le⟩ :=
          exists_mem_cover_and_dist_le_of_dist_hrMap_lt_one D (hstrong N) σ hσ_range hσ_supp
            hσ_one hξj (hK i hi j hj)
        exact (hw_le.trans (mul_le_mul_of_nonneg_left (hv_dist_le_C j) (by positivity))).trans_lt
          hN_ε
      obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hv_w_cauchy
      exact ⟨fun k ↦ k + i₀, p, fun a b hab ↦ Nat.add_lt_add_right hab i₀, hp⟩
    · obtain ⟨ψ, hψ_mono, hψ_lim⟩ := exists_strictMono_tendsto_zero_of_ciInf_eq_zero
        (fun i ↦ distToSet_pos_of_isClosed_notMem w hA hAne (hv_notA i)) hr_zero.symm
      obtain ⟨θ, hθ_d⟩ : ∃ θ : WassersteinSpace1 ↥A ℭ,
          Tendsto (fun k ↦ wasserstein1Dist hd (hlMap D ℭ (v (ψ k)) 0) θ) atTop (𝓝 0) := by
        let _ : MetricSpace (WassersteinSpace1 ↥A ℭ) :=
          (wasserstein1CompatibleMetric hd).toMetricSpace
        have _ : CompleteSpace (WassersteinSpace1 ↥A ℭ) :=
          isComplete_wasserstein1CompatibleMetric hd hd_comp
        have hhl_cauchy : CauchySeq (fun k ↦ hlMap D ℭ (v (ψ k)) 0) := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨K, hK⟩ := hv_cauchy (ε / 2) (half_pos hε)
          refine ⟨K, fun k hk l hl ↦ ?_⟩
          have hterm := dist_term_le_two_pow_mul_dyadicSeqDist (dwCompatibleMetric_mem D hd)
            (J (v (ψ k))) (J (v (ψ l))) 0
          rw [← lldwCompatibleMetric_apply, jMap_apply, jMap_apply, dwCompatibleMetric_apply,
            jMapTerm_fst, jMapTerm_fst, jMapTerm_snd, jMapTerm_snd, pow_one] at hterm
          have hlt := hK (ψ k) (hk.trans (hψ_mono.id_le k)) (ψ l) (hl.trans (hψ_mono.id_le l))
          change wasserstein1Dist hd (hlMap D ℭ (v (ψ k)) 0) (hlMap D ℭ (v (ψ l)) 0) < ε
          linarith [dist_nonneg (x := hrMap D σ hσ_supp (v (ψ k)) 0)
            (y := hrMap D σ hσ_supp (v (ψ l)) 0)]
        obtain ⟨θ, hθ⟩ := cauchySeq_tendsto_of_complete hhl_cauchy
        exact ⟨θ, tendsto_iff_dist_tendsto_zero.mp hθ⟩
      have hθ : Tendsto (fun k ↦ hlMap D ℭ (v (ψ k)) 0) atTop (𝓝 θ) :=
        (tendsto_wasserstein1Space_iff hd).mpr hθ_d
      have hθ_m : Tendsto (fun k ↦ wasserstein1Dist hm (hlMap D ℭ (v (ψ k)) 0) θ) atTop (𝓝 0) :=
        (tendsto_wasserstein1Space_iff hm).mp hθ
      choose b hb_mem hwb_le using fun k : ℕ ↦
        exists_mem_dist_le_mul_distToSet w (by norm_num : (1 : ℝ) < 2) hA hAne (hv_notA (ψ k))
      have hwb_lim : Tendsto (fun k ↦ w (v (ψ k)) (b k)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hψ_lim.const_mul 2) (fun k ↦ w.dist_nonneg _ _) hwb_le
      have hb_cauchy : CauchySeq b := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hwb_lim (ε / 16) (by positivity)
        obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hθ_m (ε / 4) (by positivity)
        refine ⟨max K₁ K₂, fun k hk l hl ↦ ?_⟩
        have hk₁ : w (v (ψ k)) (b k) < ε / 16 := by
          have := hK₁ k ((le_max_left K₁ K₂).trans hk)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (w.dist_nonneg _ _)] at this
          exact this
        have hl₁ : w (v (ψ l)) (b l) < ε / 16 := by
          have := hK₁ l ((le_max_left K₁ K₂).trans hl)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (w.dist_nonneg _ _)] at this
          exact this
        have hk₂ : wasserstein1Dist hm (hlMap D ℭ (v (ψ k)) 0) θ < ε / 4 := by
          have := hK₂ k ((le_max_right K₁ K₂).trans hk)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (wasserstein1Dist_nonneg hm _ _)] at this
          exact this
        have hl₂ : wasserstein1Dist hm (hlMap D ℭ (v (ψ l)) 0) θ < ε / 4 := by
          have := hK₂ l ((le_max_right K₁ K₂).trans hl)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (wasserstein1Dist_nonneg hm _ _)] at this
          exact this
        have hbk : wasserstein1Dist hm (wasserstein1Emb ↥A ℭ ⟨b k, hb_mem k⟩)
            (hlMap D ℭ (v (ψ k)) 0) ≤ 4 * w (v (ψ k)) (b k) := by
          rw [wasserstein1Dist_comm]
          exact wasserstein1Dist_hlMap_emb_le hm hw_ext D (v (ψ k)) ⟨b k, hb_mem k⟩ 0
        have hbl : wasserstein1Dist hm (hlMap D ℭ (v (ψ l)) 0)
            (wasserstein1Emb ↥A ℭ ⟨b l, hb_mem l⟩) ≤ 4 * w (v (ψ l)) (b l) :=
          wasserstein1Dist_hlMap_emb_le hm hw_ext D (v (ψ l)) ⟨b l, hb_mem l⟩ 0
        have heq : w (b k) (b l) = wasserstein1Dist hm
            (wasserstein1Emb ↥A ℭ ⟨b k, hb_mem k⟩) (wasserstein1Emb ↥A ℭ ⟨b l, hb_mem l⟩) := by
          rw [wasserstein1Dist_emb_eq, ← hw_ext, CompatibleMetric.restrict_apply]
        have htri1 := wasserstein1Dist_triangle hm
          (wasserstein1Emb ↥A ℭ ⟨b k, hb_mem k⟩) (hlMap D ℭ (v (ψ k)) 0) θ
        have htri2 := wasserstein1Dist_triangle hm
          (wasserstein1Emb ↥A ℭ ⟨b k, hb_mem k⟩) θ (hlMap D ℭ (v (ψ l)) 0)
        have htri3 := wasserstein1Dist_triangle hm
          (wasserstein1Emb ↥A ℭ ⟨b k, hb_mem k⟩) (hlMap D ℭ (v (ψ l)) 0)
          (wasserstein1Emb ↥A ℭ ⟨b l, hb_mem l⟩)
        rw [wasserstein1Dist_comm hm θ (hlMap D ℭ (v (ψ l)) 0)] at htri2
        change w (b k) (b l) < ε
        linarith
      obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hb_cauchy
      have hvp : Tendsto (fun k ↦ v (ψ k)) atTop (𝓝 p) := by
        rw [tendsto_iff_dist_tendsto_zero] at hp ⊢
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hwb_lim.add hp) (fun k ↦ w.dist_nonneg _ _) fun k ↦ ?_
        exact w.dist_triangle (v (ψ k)) (b k) p
      exact ⟨fun k ↦ ψ k + i₀, p, fun x y hxy ↦ Nat.add_lt_add_right (hψ_mono hxy) i₀, hvp⟩
  · push Not at hev
    obtain ⟨φ, hφ_mono, hφA⟩ := exists_strictMono_forall_mem hev
    let _ : MetricSpace ↥A := d.toMetricSpace
    have _ : CompleteSpace ↥A := hd_comp
    let a : ℕ → ↥A := fun k ↦ ⟨u (φ k), hφA k⟩
    have ha_cauchy : CauchySeq a := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := hu ε hε
      refine ⟨K, fun k hk l hl ↦ ?_⟩
      change d (a k) (a l) < ε
      rw [← lldwCompatibleMetric_jMap_coe hAne hm hw_ext D σ hσ_range hσ_supp hd (a k) (a l)]
      exact hK (φ k) (hk.trans (hφ_mono.id_le k)) (φ l) (hl.trans (hφ_mono.id_le l))
    obtain ⟨a_lim, ha_lim⟩ := cauchySeq_tendsto_of_complete ha_cauchy
    exact ⟨φ, a_lim.1, hφ_mono, continuous_subtype_val.continuousAt.tendsto.comp ha_lim⟩

/-- When `w` is a complete compatible metric on `X` extending `m ∈ ℭ`, for every complete metric
`d ∈ ℭ`, the extended metric `extClassMetric ... hd` is complete on `X`. -/
theorem isComplete_extClassMetric (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m) (hw_comp : w.IsComplete)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) (hd_comp : d.IsComplete) :
    (extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd).IsComplete := by
  let eX := extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd
  rw [CompatibleMetric.isComplete_iff]
  let _ : MetricSpace X := eX.toMetricSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : ∀ ε > 0, ∃ K : ℕ, ∀ i ≥ K, ∀ j ≥ K, eX (u i) (u j) < ε := fun ε hε ↦ by
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨K, fun i hi j hj ↦ hK i hi j hj⟩
  obtain ⟨φ, p, hφ, hp⟩ := exists_subseq_tendsto_of_cauchy_jMap
    hA hAne hm hw_ext hw_comp D hstrong σ hσ_range hσ_supp hσ_one hd hd_comp hu'
  exact ⟨p, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop hp⟩

/-- When `w` is a complete compatible metric on `X` extending `m ∈ ℭ`, for every complete metric
`d ∈ ℭ`, `Set.range jMap` is a complete subset of `(lldwSpace D ℭ, lldwCompatibleMetric D hd)`. -/
theorem isComplete_range_jMap (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m) (hw_comp : w.IsComplete)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1)
    {d : CompatibleMetric ↥A} (hd : d ∈ ℭ) (hd_comp : d.IsComplete) :
    @IsComplete (lldwSpace D ℭ) (lldwCompatibleMetric D hd).toMetricSpace.toUniformSpace
      (Set.range (jMap hAne hm hw_ext D σ hσ_range hσ_supp)) := by
  let eX := extClassMetric hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one hd
  let _ : MetricSpace X := eX.toMetricSpace
  have _ : CompleteSpace X :=
    isComplete_extClassMetric hA hAne hm hw_ext hw_comp D hstrong σ hσ_range hσ_supp hσ_one
      hd hd_comp
  let _ : MetricSpace (lldwSpace D ℭ) := (lldwCompatibleMetric D hd).toMetricSpace
  have hiso : Isometry (jMap hAne hm hw_ext D σ hσ_range hσ_supp) :=
    Isometry.of_dist_eq fun x y ↦ rfl
  exact (completeSpace_iff_isComplete_range hiso.isUniformInducing).mp inferInstance

/-- When `w` is a complete compatible metric on `X` extending `m ∈ ℭ` and `A` is closed, `jMap` is
a closed topological embedding into `lldwSpace D ℭ`. -/
theorem isClosedEmbedding_jMap (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m) (hw_comp : w.IsComplete)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1) :
    Topology.IsClosedEmbedding (jMap hAne hm hw_ext D σ hσ_range hσ_supp) := by
  have hm_comp : m.IsComplete := by
    rw [← hw_ext]
    exact PaperLib.Topology.IsClosedEmbedding.comapCompatibleMetric_isComplete
      hA.isClosedEmbedding_subtypeVal hw_comp
  let _ : MetricSpace (lldwSpace D ℭ) := (lldwCompatibleMetric D hm).toMetricSpace
  have hcomp_range := isComplete_range_jMap hA hAne hm hw_ext hw_comp D hstrong σ
    hσ_range hσ_supp hσ_one hm hm_comp
  exact ⟨isEmbedding_jMap hA hAne hm hw_ext D hstrong σ hσ_range hσ_supp hσ_one,
    hcomp_range.isClosed⟩

/-- When `w` is a complete compatible metric on `X` extending `m ∈ ℭ` and `A` is closed, `jMap` is
a closed map into `lldwSpace D ℭ`. -/
theorem isClosedMap_jMap (hA : IsClosed A) (hAne : A.Nonempty)
    (hm : m ∈ ℭ) (hw_ext : w.restrict A = m) (hw_comp : w.IsComplete)
    (D : ∀ s : ℕ, WDCollection X A s w) (hstrong : ∀ s, (D s).IsStrong)
    (σ : ∀ s : ℕ, (D s).cover → C(X, ℝ))
    (hσ_range : ∀ s O x, σ s O x ∈ Set.Icc (0 : ℝ) 1)
    (hσ_supp : ∀ s O, Function.support (σ s O) = Function.support ((D s).partFun O))
    (hσ_one : ∀ s, ∀ x ∈ Aᶜ, ∃ O : (D s).cover, σ s O x = 1) :
    IsClosedMap (jMap hAne hm hw_ext D σ hσ_range hσ_supp) :=
  (isClosedEmbedding_jMap hA hAne hm hw_ext hw_comp D hstrong σ hσ_range hσ_supp hσ_one).isClosedMap

end CompletenessAndClosedMap

end Papers.arxiv_2407_03030
