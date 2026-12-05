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

public import Papers.arxiv_2402_07316.Clusters
public import Papers.arxiv_2402_07316.ThreeVortexShape

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Three-Cluster $\sqrt{1 + t}$ Expansion Stability Bootstrap

Three-cluster parallel-axis virial decomposition, inter-cluster energy comparison, cluster-center
velocity error bounds, and quantitative $\sqrt{1 + t}$ continuity bootstrap for Section 7
(`corr:spiral`) of `arXiv:2402.07316`:

* **Parallel-axis virial decomposition**: `virialQuantity_sub_clusterCenter_eq` expressing
  $\tilde{I}(m_{\mathrm{full}}, y) - \tilde{I}(m, X)$ exactly with zero cross terms.
* **Three-cluster expansion bootstrap**: `three_cluster_expansion_bound`, propagating
  sub-diffusive cluster diameter bounds $\|y_k(t) - y_{k'}(t)\| \le \delta_0 (1 + t)^a$
  ($0 < a < 1/2$) via `exists_expansionRate_stability` to lower/upper $\sqrt{1 + t}$ bounds on
  inter-cluster center distances and pointwise vortex separations.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Metric Real Set
open scoped InnerProductSpace Topology

/-! ### Three-Cluster $\sqrt{1 + t}$ Expansion Bootstrap -/

section ThreeClusterBootstrap

private lemma sum_cluster_norm_sq_sub {ι : Type*} (m : ι → ℝ) (y : ι → ℂ) (S : Finset ι)
    (hmS : subsetMass m S ≠ 0) :
    (∑ k ∈ S, m k * ‖y k‖ ^ 2) - subsetMass m S * ‖clusterCenter m y S‖ ^ 2 =
      ∑ k ∈ S, m k * ‖y k - clusterCenter m y S‖ ^ 2 := by
  let xS := clusterCenter m y S
  have hexp (k) (_ : k ∈ S) : m k * ‖y k‖ ^ 2 =
      m k * ‖xS‖ ^ 2 + 2 * ⟪xS, m k • (y k - xS)⟫_ℝ + m k * ‖y k - xS‖ ^ 2 := by
    conv_lhs => rw [show y k = xS + (y k - xS) by abel]
    rw [norm_add_sq_real, real_inner_smul_right]; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← subsetMass_apply, ← Finset.mul_sum, ← inner_sum, sum_sub_clusterCenter_eq_zero hmS y,
    inner_zero_right, mul_zero, add_zero]; ring

private lemma sdiff_cluster_eq_biUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Fin 3 → Finset ι} (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hcover : Finset.biUnion Finset.univ S = Finset.univ) (i : Fin 3) :
    Finset.univ \ S i = (Finset.univ.erase i).biUnion S := by
  ext k; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_erase]
  refine ⟨fun hk ↦ ?_, fun ⟨j, ⟨hji, _⟩, hkj⟩ hki ↦ Finset.disjoint_left.mp (hdisj hji) hkj hki⟩
  rcases Finset.mem_biUnion.mp (hcover.symm ▸ Finset.mem_univ k) with ⟨j, _, hkj⟩
  exact ⟨j, ⟨fun hji ↦ hk (hji ▸ hkj), trivial⟩, hkj⟩

/-- **Parallel-axis virial decomposition**: $\tilde{I}(m_{\mathrm{full}}, y) - \tilde{I}(m, X) =
(\sum_{i=0}^2 m_i) \sum_{i=0}^2 \sum_{k \in S_i} m_{\mathrm{full}}(k) \|y_k - X_i\|^2$. -/
theorem virialQuantity_sub_clusterCenter_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : Fin 3 → ℝ} {m_full : ι → ℝ} {S : Fin 3 → Finset ι}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hcover : Finset.biUnion Finset.univ S = Finset.univ)
    (hmS : ∀ i : Fin 3, subsetMass m_full (S i) = m i) (hm : ∀ i : Fin 3, m i ≠ 0) (y : ι → ℂ) :
    virialQuantity m_full y - virialQuantity m (fun i ↦ clusterCenter m_full y (S i)) =
      (∑ i : Fin 3, m i) *
        ∑ i : Fin 3, ∑ k ∈ S i, m_full k * ‖y k - clusterCenter m_full y (S i)‖ ^ 2 := by
  let X : Fin 3 → ℂ := fun i ↦ clusterCenter m_full y (S i)
  have hdu : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S :=
    fun _ _ _ _ hij ↦ hdisj hij
  have hsum_m : (∑ k : ι, m_full k) = ∑ i : Fin 3, m i := by
    rw [← hcover, Finset.sum_biUnion hdu]
    exact Finset.sum_congr rfl fun i _ ↦ (subsetMass_apply m_full (S i)).symm.trans (hmS i)
  have himp : linearImpulse m_full y = linearImpulse m X := by
    rw [linearImpulse_apply, ← hcover, Finset.sum_biUnion hdu, linearImpulse_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [X]; rw [clusterCenter_apply, hmS i, smul_smul, mul_inv_cancel₀ (hm i), one_smul]
  have hsec : secondMoment m_full y - secondMoment m X =
      ∑ i : Fin 3, ∑ k ∈ S i, m_full k * ‖y k - X i‖ ^ 2 := by
    rw [secondMoment_apply, ← hcover, Finset.sum_biUnion hdu, secondMoment_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← hmS i]; exact sum_cluster_norm_sq_sub m_full y (S i) (hmS i ▸ hm i)
  rw [virialQuantity_eq_totalMass_mul_secondMoment_sub,
    virialQuantity_eq_totalMass_mul_secondMoment_sub, hsum_m, himp, ← hsec]; ring

private lemma abs_log_norm_sub_le_two_mul_div {u v : ℂ} (hv : 0 < ‖v‖) (huv : ‖u - v‖ ≤ ‖v‖ / 2) :
    |Real.log ‖u‖ - Real.log ‖v‖| ≤ 2 * ‖u - v‖ / ‖v‖ := by
  have hdiff := abs_le.mp (abs_norm_sub_norm_le u v)
  have hu_lo : ‖v‖ / 2 ≤ ‖u‖ := by linarith [hdiff.1]
  have hu_pos : 0 < ‖u‖ := (half_pos hv).trans_le hu_lo
  rw [← Real.log_div hu_pos.ne' hv.ne', abs_le]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hv hu_pos)
  rw [← inv_div ‖u‖ ‖v‖, Real.log_inv, inv_div] at h2
  have hb1 : ‖v‖ / ‖u‖ - 1 ≤ 2 * ‖u - v‖ / ‖v‖ := by
    rw [show ‖v‖ / ‖u‖ - 1 = (‖v‖ - ‖u‖) / ‖u‖ by field_simp, div_eq_mul_inv]
    refine (mul_le_mul (by linarith [hdiff.1] : ‖v‖ - ‖u‖ ≤ ‖u - v‖)
      (inv_anti₀ (half_pos hv) hu_lo) (inv_nonneg.mpr hu_pos.le) (norm_nonneg _)).trans_eq ?_
    have := hv.ne'; field_simp
  have hb2 : ‖u‖ / ‖v‖ - 1 ≤ 2 * ‖u - v‖ / ‖v‖ := by
    rw [show ‖u‖ / ‖v‖ - 1 = (‖u‖ - ‖v‖) / ‖v‖ by field_simp]
    exact div_le_div_of_nonneg_right (by linarith [hdiff.2, norm_nonneg (u - v)]) hv.le
  exact ⟨by linarith, by linarith⟩

private lemma interClusterEnergy_sub_macroEnergy_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : Fin 3 → ℝ} {m_full : ι → ℝ} {S : Fin 3 → Finset ι}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hcover : Finset.biUnion Finset.univ S = Finset.univ)
    (hmS : ∀ i : Fin 3, subsetMass m_full (S i) = m i) {y : ι → ℂ} {r D : ℝ} (hD : 0 < D)
    (hr : 0 ≤ r) (hrD : 4 * r ≤ D)
    (hdev : ∀ i : Fin 3, ∀ k ∈ S i, ‖y k - clusterCenter m_full y (S i)‖ ≤ r)
    (hsep : ∀ i j : Fin 3, i ≠ j →
      D ≤ ‖clusterCenter m_full y (S i) - clusterCenter m_full y (S j)‖) :
    |(vortexEnergy m_full y - ∑ i : Fin 3, clusterEnergy m_full y (S i)) -
        vortexEnergy m (fun i ↦ clusterCenter m_full y (S i))| ≤
      4 * (∑ k : ι, |m_full k|) ^ 2 * (r / D) := by
  let X : Fin 3 → ℂ := fun i ↦ clusterCenter m_full y (S i); let M : ℝ := ∑ k : ι, |m_full k|
  have hdu : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S :=
    fun _ _ _ _ hij ↦ hdisj hij
  have hde (i : Fin 3) : (↑(Finset.univ.erase i) : Set (Fin 3)).PairwiseDisjoint S :=
    fun _ _ _ _ hab ↦ hdisj hab
  have hsum_all (g : ι → ι → ℝ) : (∑ p : ι, ∑ q : ι, g p q) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ p ∈ S i, ∑ q ∈ S j, g p q := by
    rw [show (∑ p : ι, ∑ q : ι, g p q) = ∑ p : ι, ∑ j : Fin 3, ∑ q ∈ S j, g p q from
      Finset.sum_congr rfl fun p _ ↦ by rw [← hcover, Finset.sum_biUnion hdu],
      ← hcover, Finset.sum_biUnion hdu]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  let φ (p q : ι) : ℝ := m_full p * m_full q * Real.log ‖y p - y q‖
  let ψ (i j : Fin 3) (p q : ι) : ℝ := m_full p * m_full q *
    ((Real.log ‖X i - y q‖ - Real.log ‖X i - X j‖) -
      (1 / 2 : ℝ) * (Real.log ‖y p - y q‖ - Real.log ‖X i - X j‖))
  have hve_split : vortexEnergy m_full y =
      (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ p ∈ S i, ∑ q ∈ S i, φ p q) +
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ p ∈ S i, ∑ q ∈ S j, φ p q := by
    have hsplit (i : Fin 3) : (∑ j : Fin 3, ∑ p ∈ S i, ∑ q ∈ S j, φ p q) =
        (∑ p ∈ S i, ∑ q ∈ S i, φ p q) +
        ∑ j ∈ Finset.univ.erase i, ∑ p ∈ S i, ∑ q ∈ S j, φ p q :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ ∑ p ∈ S i, ∑ q ∈ S j, φ p q)
        (Finset.mem_univ i)).symm
    rw [vortexEnergy_apply, hsum_all φ]; simp_rw [hsplit, Finset.sum_add_distrib, mul_add]
  have hce_sum : (∑ i : Fin 3, clusterEnergy m_full y (S i)) =
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ p ∈ S i, ∑ q ∈ S j,
        m_full p * m_full q * (Real.log ‖y p - y q‖ - Real.log ‖X i - y q‖)) +
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ p ∈ S i, ∑ q ∈ S i, φ p q := by
    simp_rw [clusterEnergy_eq, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ.erase i)]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sdiff_cluster_eq_biUnion hdisj hcover i, Finset.sum_biUnion (hde i)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [mul_comm (m_full q) (m_full p), norm_sub_rev (y q)]
  have hmacro_eq : vortexEnergy m X = (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      ∑ p ∈ S i, ∑ q ∈ S j, m_full p * m_full q * Real.log ‖X i - X j‖ := by
    rw [vortexEnergy_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, norm_zero,
      Real.log_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hmS i, ← hmS j, subsetMass_apply, subsetMass_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  rw [show (vortexEnergy m_full y - ∑ i : Fin 3, clusterEnergy m_full y (S i)) -
      vortexEnergy m X =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ p ∈ S i, ∑ q ∈ S j, ψ i j p q by
    rw [hve_split, hce_sum, hmacro_eq,
      show ∀ A B C E : ℝ, ((1 / 2 : ℝ) * A + (1 / 2 : ℝ) * B - (C + (1 / 2 : ℝ) * A)) -
        (1 / 2 : ℝ) * E = ((1 / 2 : ℝ) * B - C) - (1 / 2 : ℝ) * E from fun _ _ _ _ ↦ by ring]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [φ, ψ]; ring]
  have hterm (i j) (hj : j ∈ Finset.univ.erase i) (p) (hp : p ∈ S i) (q) (hq : q ∈ S j) :
      |ψ i j p q| ≤ |m_full p| * |m_full q| * (4 * r / D) := by
    have hXdist := hsep i j (Finset.mem_erase.mp hj).1.symm; have hXpos := hD.trans_le hXdist
    have hd1 : ‖(X i - y q) - (X i - X j)‖ ≤ r := by
      rw [show (X i - y q) - (X i - X j) = -(y q - X j) by ring, norm_neg]; exact hdev j q hq
    have hd2 : ‖(y p - y q) - (X i - X j)‖ ≤ 2 * r := by
      rw [show (y p - y q) - (X i - X j) = (y p - X i) - (y q - X j) by ring]
      linarith [norm_sub_le (y p - X i) (y q - X j), hdev i p hp, hdev j q hq]
    have hlog1 : |Real.log ‖X i - y q‖ - Real.log ‖X i - X j‖| ≤ 2 * r / D :=
      (abs_log_norm_sub_le_two_mul_div (u := X i - y q) hXpos (by linarith)).trans
        (div_le_div₀ (by positivity) (by linarith) hD hXdist)
    have hlog2 : |Real.log ‖y p - y q‖ - Real.log ‖X i - X j‖| ≤ 4 * r / D :=
      (abs_log_norm_sub_le_two_mul_div (u := y p - y q) hXpos (by linarith)).trans
        (div_le_div₀ (by positivity) (by linarith) hD hXdist)
    dsimp only [ψ]; rw [abs_mul, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have habs := abs_sub (Real.log ‖X i - y q‖ - Real.log ‖X i - X j‖)
      ((1 / 2 : ℝ) * (Real.log ‖y p - y q‖ - Real.log ‖X i - X j‖))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at habs
    linarith [habs, hlog1, hlog2, show 2 * r / D + (1 / 2 : ℝ) * (4 * r / D) = 4 * r / D by ring]
  have hsum_abs_le : (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
      ∑ p ∈ S i, ∑ q ∈ S j, |m_full p| * |m_full q|) ≤ M ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset i Finset.univ)
      (f := fun j ↦ ∑ p ∈ S i, ∑ q ∈ S j, |m_full p| * |m_full q|) fun _ _ _ ↦
      by positivity).trans_eq ?_
    rw [← hsum_all (fun p q ↦ |m_full p| * |m_full q|)]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl
  refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun p hp ↦
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun q hq ↦
          hterm i j hj p hp q hq).trans ?_
  simp_rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hsum_abs_le (by positivity)).trans_eq (by ring)

private lemma norm_sum_vortexKernel_sub_clusterCenter_le {ι : Type*} {m : ι → ℝ} {y : ι → ℂ}
    {S : Finset ι} (hmS : subsetMass m S ≠ 0) {w : ℂ} {r D : ℝ} (hD : 0 < D) (hrD : 4 * r ≤ D)
    (hdev : ∀ q ∈ S, ‖y q - clusterCenter m y S‖ ≤ r) (hdist : D ≤ ‖w - clusterCenter m y S‖) :
    ‖∑ q ∈ S, m q • (vortexKernel (w - y q) - vortexKernel (w - clusterCenter m y S))‖ ≤
      (∑ q ∈ S, |m q|) * (16 * r ^ 2 / D ^ 3) := by
  let xS := clusterCenter m y S
  have hlin0 : (∑ q ∈ S, m q • fderiv ℝ vortexKernel (w - xS) (xS - y q)) = 0 := by
    rw [Finset.sum_congr rfl (fun q _ ↦ (map_smul (fderiv ℝ vortexKernel (w - xS))
      (m q) (xS - y q)).symm), ← map_sum (fderiv ℝ vortexKernel _),
      sum_clusterCenter_sub_eq_zero hmS y, map_zero]
  rw [show (∑ q ∈ S, m q • (vortexKernel (w - y q) - vortexKernel (w - xS))) =
      ∑ q ∈ S, m q • (vortexKernel ((w - xS) + (xS - y q)) - vortexKernel (w - xS) -
        fderiv ℝ vortexKernel (w - xS) (xS - y q)) by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hlin0, sub_zero]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun q _ ↦
      by rw [show (w - xS) + (xS - y q) = w - y q by ring]) rfl]
  refine (norm_sum_le _ _).trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun q hq ↦ ?_
  have hd1 : D / 2 ≤ ‖w - y q‖ := by
    linarith [show ‖w - xS‖ ≤ ‖w - y q‖ + ‖y q - xS‖ by
      simpa [sub_add_sub_cancel] using norm_add_le (w - y q) (y q - xS), hdev q hq]
  have hne1 : w - xS ≠ 0 := norm_pos_iff.mp (hD.trans_le hdist)
  have hne2 : (w - xS) + (xS - y q) ≠ 0 := by
    rw [show (w - xS) + (xS - y q) = w - y q by ring]
    exact norm_pos_iff.mp ((half_pos hD).trans_le hd1)
  rw [norm_smul, Real.norm_eq_abs, norm_vortexKernel_taylor_sub hne1 hne2,
    show (w - xS) + (xS - y q) = w - y q by ring]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hnum : ‖xS - y q‖ ^ 2 ≤ r ^ 2 :=
    norm_sub_rev xS (y q) ▸ pow_le_pow_left₀ (norm_nonneg _) (hdev q hq) 2
  have hden : D ^ 3 / 16 ≤ ‖w - xS‖ ^ 2 * ‖w - y q‖ :=
    (by nlinarith [pow_pos hD 3] : D ^ 3 / 16 ≤ D ^ 2 * (D / 2)).trans
      (mul_le_mul (pow_le_pow_left₀ hD.le hdist 2) hd1 (by positivity) (by positivity))
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)

private lemma norm_clusterCenter_vel_sub_macroVel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : Fin 3 → ℝ} {m_full : ι → ℝ} {S : Fin 3 → Finset ι}
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hcover : Finset.biUnion Finset.univ S = Finset.univ)
    (hmS : ∀ i : Fin 3, subsetMass m_full (S i) = m i) (hm : ∀ i : Fin 3, m i ≠ 0)
    {y : ι → ℂ} {a_cl D K_cc : ℝ} (ha_nn : 0 ≤ a_cl) (hD : 0 < D) (hK_cc : 0 < K_cc)
    (hrD : 4 * (K_cc * a_cl) ≤ D) (i : Fin 3)
    (hK_ge : (∑ k ∈ S i, |m_full k|) / |subsetMass m_full (S i)| ≤ K_cc)
    (hiso : IsIsolatedClusterAt y (S i) a_cl (D / 2))
    (hdev : ∀ j : Fin 3, ∀ k ∈ S j, ‖y k - clusterCenter m_full y (S j)‖ ≤ K_cc * a_cl)
    (hsep : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      D ≤ ‖clusterCenter m_full y (S j₁) - clusterCenter m_full y (S j₂)‖) :
    ‖((m i)⁻¹ • ∑ p ∈ S i, m_full p • vortexVelocity m_full y p) -
        vortexVelocity m (fun j ↦ clusterCenter m_full y (S j)) i‖ ≤
      (80 * (∑ k : ι, |m_full k|) ^ 2 * K_cc ^ 2 / |m i|) * (a_cl ^ 2 / D ^ 3) := by
  let X : Fin 3 → ℂ := fun j ↦ clusterCenter m_full y (S j); let M : ℝ := ∑ k : ι, |m_full k|
  let M₁ := ∑ k ∈ S i, |m_full k|; let M₂ := ∑ q ∈ Finset.univ \ S i, |m_full q|
  have hmi_abs : 0 < |m i| := abs_pos.mpr (hm i)
  have hde : (↑(Finset.univ.erase i) : Set (Fin 3)).PairwiseDisjoint S :=
    fun _ _ _ _ hab ↦ hdisj hab
  rw [show ((m i)⁻¹ • ∑ p ∈ S i, m_full p • vortexVelocity m_full y p) - vortexVelocity m X i =
      velAdjCenter m_full y (S i) + (replacedVelCenter m_full y (S i) - vortexVelocity m X i) by
    rw [velAdjCenter_apply, hmS i]; abel]
  have hM1 : M₁ ≤ M := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ abs_nonneg _
  have hM2 : M₂ ≤ M := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ abs_nonneg _
  have hpart1 : ‖velAdjCenter m_full y (S i)‖ ≤
      (64 * M ^ 2 * K_cc ^ 2 / |m i|) * (a_cl ^ 2 / D ^ 3) := by
    have hb1 := norm_velAdjCenter_le hiso (half_pos hD) (hmS i ▸ hm i)
      (by have := mul_le_mul_of_nonneg_right hK_ge ha_nn; linarith)
    have hcoeff : 8 * M₁ ^ 3 * M₂ / |subsetMass m_full (S i)| ^ 3 ≤
        8 * M ^ 2 * K_cc ^ 2 / |m i| := by
      have hrat2 : (M₁ / |subsetMass m_full (S i)|) ^ 2 ≤ K_cc ^ 2 :=
        pow_le_pow_left₀ (by positivity) hK_ge 2
      have hprod : M₁ * M₂ ≤ M ^ 2 :=
        sq M ▸ mul_le_mul hM1 hM2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
      rw [show 8 * M₁ ^ 3 * M₂ / |subsetMass m_full (S i)| ^ 3 =
        8 * (M₁ * M₂) * (M₁ / |subsetMass m_full (S i)|) ^ 2 / |m i| by
          rw [hmS i, div_pow]; field_simp]
      gcongr
    exact (hb1.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))).trans_eq
      (by have := hD.ne'; field_simp; ring)
  have hpart2 : ‖replacedVelCenter m_full y (S i) - vortexVelocity m X i‖ ≤
      (16 * M ^ 2 * K_cc ^ 2 / |m i|) * (a_cl ^ 2 / D ^ 3) := by
    rw [show replacedVelCenter m_full y (S i) - vortexVelocity m X i =
        ∑ j ∈ Finset.univ.erase i,
          ∑ q ∈ S j, m_full q • (vortexKernel (X i - y q) - vortexKernel (X i - X j)) by
      rw [replacedVelCenter_apply, sdiff_cluster_eq_biUnion hdisj hcover i,
        Finset.sum_biUnion hde, vortexVelocity_apply,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, vortexKernel_zero,
        smul_zero, zero_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hmS j, subsetMass_apply, Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm]
    have hsum_er_le : (∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j, |m_full q|) ≤ M := by
      rw [← Finset.sum_biUnion hde]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _
    have hM_le : M ≤ M ^ 2 / |m i| := (le_div_iff₀ hmi_abs).mpr <| by
      have h1 : |m i| ≤ M :=
        (by rw [← hmS i, subsetMass_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans hM1)
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith only [h1, hM_nn]
    have hb2 : ‖∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j,
          m_full q • (vortexKernel (X i - y q) - vortexKernel (X i - X j))‖ ≤
        (∑ j ∈ Finset.univ.erase i, ∑ q ∈ S j, |m_full q|) *
          (16 * (K_cc * a_cl) ^ 2 / D ^ 3) := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j hj ↦
        norm_sum_vortexKernel_sub_clusterCenter_le (hmS j ▸ hm j) hD hrD (fun q hq ↦ hdev j q hq)
          (hsep i j (Finset.mem_erase.mp hj).1.symm)
    exact (hb2.trans (mul_le_mul_of_nonneg_right (hsum_er_le.trans hM_le)
      (by positivity))).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add hpart1 hpart2)).trans_eq (by ring)

private lemma abs_sub_le_of_deriv_le_rpow {f : ℝ → ℝ} {T t K a : ℝ} (ha : a < 1 / 2)
    (hK : 0 ≤ K) (ht : t ∈ Icc 0 T) (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_deriv : ∀ s ∈ Icc 0 T, ∃ f', HasDerivWithinAt f f' (Icc 0 T) s ∧
      |f'| ≤ K * (1 + s) ^ (2 * a - 2)) :
    |f t - f 0| ≤ K / (1 - 2 * a) := by
  classical
  have h12a : 0 < 1 - 2 * a := by linarith
  let Φ : ℝ → ℝ := fun s ↦ -(K / (1 - 2 * a)) * (1 + s) ^ (2 * a - 1)
  let g : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc 0 T then (hf_deriv s hs).choose else 0
  have hg_spec (s) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt f (g s) (Icc 0 T) s ∧ |g s| ≤ K * (1 + s) ^ (2 * a - 2) := by
    simpa only [show g s = (hf_deriv s hs).choose from dite_eq_left hs] using
      (hf_deriv s hs).choose_spec
  have hΦ_deriv (s) (hs : s ∈ Icc 0 T) : HasDerivAt Φ (K * (1 + s) ^ (2 * a - 2)) s := by
    refine ((Real.hasDerivAt_rpow_const (p := 2 * a - 1)
      (Or.inl (by linarith [hs.1] : 1 + s ≠ 0))).comp s
      ((hasDerivAt_id' s).const_add 1) |>.const_mul (-(K / (1 - 2 * a)))).congr_deriv ?_
    rw [show 2 * a - 1 - 1 = 2 * a - 2 by ring, mul_one]; have := h12a.ne'; field_simp; ring
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := fun s hs ↦
    (hΦ_deriv s hs).continuousAt.continuousWithinAt
  have hplus := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hΦ_cont.sub hf_cont)
    (fun s hs ↦ ((hΦ_deriv s (interior_subset hs)).hasDerivWithinAt).fun_sub
      ((hg_spec s (interior_subset hs)).1.mono interior_subset))
    (fun s hs ↦ by linarith [(abs_le.mp (hg_spec s (interior_subset hs)).2).2])
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hminus := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) (hΦ_cont.add hf_cont)
    (fun s hs ↦ ((hΦ_deriv s (interior_subset hs)).hasDerivWithinAt).fun_add
      ((hg_spec s (interior_subset hs)).1.mono interior_subset))
    (fun s hs ↦ by linarith [(abs_le.mp (hg_spec s (interior_subset hs)).2).1])
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [Pi.sub_apply, Pi.add_apply] at hplus hminus
  have hΦ_diff : Φ t - Φ 0 ≤ K / (1 - 2 * a) := by
    dsimp only [Φ]; simp only [add_zero, Real.one_rpow, mul_one]
    nlinarith [Real.rpow_nonneg (by linarith [ht.1] : 0 ≤ 1 + t) (2 * a - 1),
      div_nonneg hK h12a.le]
  rw [abs_le]; constructor <;> linarith only [hplus, hminus, hΦ_diff]

private lemma exists_init_macro_perturbation {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    (hz : IsSelfSimilarExpandingThreeVortex m z) {ε η c01 : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hc01 : 0 < c01) :
    ∃ δ_init > (0 : ℝ), ∀ W : Fin 3 → ℂ, (∀ i, ‖W i - z 0 i‖ ≤ δ_init) →
      (Pairwise fun i j ↦ W i ≠ W j) ∧
      dist (threeVortexSideRatios W) (threeVortexSideRatios (z 0)) < ε / 2 ∧
      0 < signedTriangleArea (W 0) (W 1) (W 2) * signedTriangleArea (z 0 0) (z 0 1) (z 0 2) ∧
      (3 / 4 : ℝ) * ‖z 0 0 - z 0 1‖ ≤ ‖W 0 - W 1‖ ∧ ‖W 0 - W 1‖ ≤ (5 / 4 : ℝ) * ‖z 0 0 - z 0 1‖ ∧
      |virialQuantity m W| ≤ (η / 8) * (c01 / 2) ^ 2 ∧
      |vortexEnergy m W - vortexEnergy m (z 0)| ≤ η / 4 := by
  have hpos (i j : Fin 3) (hij : i ≠ j) : 0 < ‖z 0 i - z 0 j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne_zero hij))
  have hs01 := hpos 0 1 (by decide)
  have hcn (i j : Fin 3) : Continuous fun W : Fin 3 → ℂ ↦ ‖W i - W j‖ :=
    ((continuous_apply i).sub (continuous_apply j)).norm
  have hcr : ContinuousAt threeVortexSideRatios (z 0) := by
    rw [show threeVortexSideRatios = fun W : Fin 3 → ℂ ↦
        (‖W 0 - W 2‖ / ‖W 0 - W 1‖, ‖W 1 - W 2‖ / ‖W 0 - W 1‖) from
      funext threeVortexSideRatios_def]
    exact ((hcn 0 2).continuousAt.div (hcn 0 1).continuousAt hs01.ne').prodMk
      ((hcn 1 2).continuousAt.div (hcn 0 1).continuousAt hs01.ne')
  have hca : Continuous fun W : Fin 3 → ℂ ↦
      signedTriangleArea (W 0) (W 1) (W 2) * signedTriangleArea (z 0 0) (z 0 1) (z 0 2) := by
    simp only [signedTriangleArea_apply, Complex.sub_re, Complex.sub_im]; fun_prop
  have hcv : Continuous (virialQuantity m) := by
    change Continuous fun W ↦ virialQuantity m W; simp only [virialQuantity_apply]; fun_prop
  have hce : ContinuousAt (vortexEnergy m) (z 0) := by
    rw [show vortexEnergy m = fun W ↦ m 0 * m 1 * Real.log ‖W 0 - W 1‖ +
        m 0 * m 2 * Real.log ‖W 0 - W 2‖ + m 1 * m 2 * Real.log ‖W 1 - W 2‖ by
      ext W; rw [vortexEnergy_fin_eq, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, Fin.lt_def]; norm_num]
    exact ((continuousAt_const.mul ((hcn 0 1).continuousAt.log hs01.ne')).add
      (continuousAt_const.mul ((hcn 0 2).continuousAt.log (hpos 0 2 (by decide)).ne'))).add
      (continuousAt_const.mul ((hcn 1 2).continuousAt.log (hpos 1 2 (by decide)).ne'))
  have hA0_pos : 0 < signedTriangleArea (z 0 0) (z 0 1) (z 0 2) ^ 2 :=
    sq_pos_of_ne_zero hz.signedTriangleArea_zero_ne_zero
  obtain ⟨d1, _, h1⟩ := Metric.continuousAt_iff.mp hcr (ε / 2) (half_pos hε)
  obtain ⟨d2, _, h2⟩ := Metric.continuousAt_iff.mp (hca.continuousAt (x := z 0))
    (signedTriangleArea (z 0 0) (z 0 1) (z 0 2) ^ 2 / 2) (half_pos hA0_pos)
  obtain ⟨d3, _, h3⟩ := Metric.continuousAt_iff.mp (hcv.continuousAt (x := z 0))
    ((η / 8) * (c01 / 2) ^ 2) (by positivity)
  obtain ⟨d4, _, h4⟩ := Metric.continuousAt_iff.mp hce (η / 4) (by positivity)
  let d_min := min ‖z 0 0 - z 0 1‖ (min ‖z 0 0 - z 0 2‖ ‖z 0 1 - z 0 2‖)
  let δi := min (min d1 d2) (min (min d3 d4) (d_min / 8)) / 2
  have hδi : 0 < δi := by
    have : 0 < d_min := lt_min hs01 (lt_min (hpos 0 2 (by decide)) (hpos 1 2 (by decide)))
    positivity
  refine ⟨δi, hδi, fun W hW ↦ ?_⟩
  have hdist : dist W (z 0) ≤ δi :=
    (dist_pi_le_iff hδi.le).mpr fun i ↦ by rw [dist_eq_norm]; exact hW i
  have h2δ : 2 * δi = min (min d1 d2) (min (min d3 d4) (d_min / 8)) := by dsimp [δi]; ring
  have hle_dm : 2 * δi ≤ d_min / 8 := h2δ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hpair : Pairwise fun i j ↦ W i ≠ W j := fun i j hij heq ↦ by
    have hd_ij : d_min ≤ ‖z 0 i - z 0 j‖ := by
      match i, j with
      | 0, 1 => exact min_le_left _ _
      | 0, 2 => exact (min_le_right _ _).trans (min_le_left _ _)
      | 1, 2 => exact (min_le_right _ _).trans (min_le_right _ _)
      | 1, 0 => rw [norm_sub_rev]; exact min_le_left _ _
      | 2, 0 => rw [norm_sub_rev]; exact (min_le_right _ _).trans (min_le_left _ _)
      | 2, 1 => rw [norm_sub_rev]; exact (min_le_right _ _).trans (min_le_right _ _)
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
    rw [show z 0 i - z 0 j = (W j - z 0 j) - (W i - z 0 i) by rw [heq]; ring] at hd_ij
    linarith [norm_sub_le (W j - z 0 j) (W i - z 0 i), hW i, hW j, hle_dm]
  have hd_le01 : 2 * δi ≤ ‖z 0 0 - z 0 1‖ / 8 :=
    hle_dm.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hs01_le := abs_le.mp <| (abs_norm_sub_norm_le _ _).trans <|
    (show ‖(W 0 - W 1) - (z 0 0 - z 0 1)‖ = ‖(W 0 - z 0 0) - (W 1 - z 0 1)‖ by ring_nf).symm ▸
      (norm_sub_le _ _).trans ((add_le_add (hW 0) (hW 1)).trans_eq (two_mul δi).symm)
  have hlt {d : ℝ} (hd : 2 * δi ≤ d) : dist W (z 0) < d := by linarith
  have h2' := h2 (hlt ((h2δ.trans_le (min_le_left _ _)).trans (min_le_right _ _)))
  have h3' := h3 (hlt ((h2δ.trans_le (min_le_right _ _)).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have h4' := h4 (hlt ((h2δ.trans_le (min_le_right _ _)).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  rw [Real.dist_eq, hz.virialQuantity_zero_eq_zero, sub_zero] at h3'; rw [Real.dist_eq] at h4'
  rw [Real.dist_eq, show signedTriangleArea (z 0 0) (z 0 1) (z 0 2) *
    signedTriangleArea (z 0 0) (z 0 1) (z 0 2) =
      signedTriangleArea (z 0 0) (z 0 1) (z 0 2) ^ 2 by ring] at h2'
  exact ⟨hpair, h1 (hlt ((h2δ.trans_le (min_le_left _ _)).trans (min_le_left _ _))),
    by linarith [(abs_lt.mp h2').1, hA0_pos], by linarith [hs01_le.1, hd_le01],
    by linarith [hs01_le.2, hd_le01], h3'.le, h4'.le⟩

private lemma pairwise_norm_bounds_of_sideRatios {W z₀ : Fin 3 → ℂ} {ε a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hε : ε ≤ min (threeVortexSideRatios z₀).1 (threeVortexSideRatios z₀).2 / 2)
    (h01_lo : a ≤ ‖W 0 - W 1‖) (h01_hi : ‖W 0 - W 1‖ ≤ b)
    (hrat : dist (threeVortexSideRatios W) (threeVortexSideRatios z₀) < ε) :
    ∀ i j : Fin 3, i ≠ j →
      min 1 (min (threeVortexSideRatios z₀).1 (threeVortexSideRatios z₀).2 / 2) * a ≤ ‖W i - W j‖
      ∧ ‖W i - W j‖ ≤
        max 1 (max (threeVortexSideRatios z₀).1 (threeVortexSideRatios z₀).2 + ε) * b := by
  let u₀ := (threeVortexSideRatios z₀).1; let v₀ := (threeVortexSideRatios z₀).2
  let lo := min u₀ v₀ / 2; let hi := max u₀ v₀ + ε
  have hlo_nn : 0 ≤ lo := by
    dsimp [lo, u₀, v₀]; simp only [threeVortexSideRatios_fst, threeVortexSideRatios_snd]
    positivity
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hrat
  have h01_pos : 0 < ‖W 0 - W 1‖ := ha.trans_le h01_lo
  have hu_ab := abs_lt.mp hrat.1; have hv_ab := abs_lt.mp hrat.2
  rw [threeVortexSideRatios_fst] at hu_ab; rw [threeVortexSideRatios_snd] at hv_ab
  have hbd_ratio {x : ℝ} (hx_nn : 0 ≤ x) (hlo : lo ≤ x / ‖W 0 - W 1‖)
      (hhi : x / ‖W 0 - W 1‖ ≤ hi) : min 1 lo * a ≤ x ∧ x ≤ max 1 hi * b :=
    ⟨(mul_le_mul_of_nonneg_right (min_le_right 1 lo) ha.le).trans
      ((mul_le_mul_of_nonneg_left h01_lo hlo_nn).trans ((le_div_iff₀ h01_pos).mp hlo)),
      ((div_le_iff₀ h01_pos).mp hhi).trans
        ((mul_le_mul_of_nonneg_left h01_hi (le_trans (div_nonneg hx_nn h01_pos.le) hhi)).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 hi) hb.le))⟩
  have hpair (p q : Fin 3) (hpq : p < q) :
      min 1 lo * a ≤ ‖W p - W q‖ ∧ ‖W p - W q‖ ≤ max 1 hi * b := by
    match p, q with
    | 0, 1 => exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le).trans
        (by simpa using h01_lo), h01_hi.trans (le_mul_of_one_le_left hb.le (le_max_left _ _))⟩
    | 0, 2 =>
      have h1 : lo ≤ u₀ / 2 := div_le_div_of_nonneg_right (min_le_left u₀ v₀) (by norm_num)
      have h2 : ε ≤ u₀ / 2 :=
        hε.trans (div_le_div_of_nonneg_right (min_le_left u₀ v₀) (by norm_num))
      exact hbd_ratio (norm_nonneg _)
        (by linarith only [h1, h2, hu_ab.1]) (by linarith only [le_max_left u₀ v₀, hu_ab.2])
    | 1, 2 =>
      have h1 : lo ≤ v₀ / 2 := div_le_div_of_nonneg_right (min_le_right u₀ v₀) (by norm_num)
      have h2 : ε ≤ v₀ / 2 :=
        hε.trans (div_le_div_of_nonneg_right (min_le_right u₀ v₀) (by norm_num))
      exact hbd_ratio (norm_nonneg _)
        (by linarith only [h1, h2, hv_ab.1]) (by linarith only [le_max_right u₀ v₀, hv_ab.2])
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => exact absurd hpq (by decide)
  intro i j hij; rcases lt_or_gt_of_ne hij with h | h
  · exact hpair i j h
  · rw [norm_sub_rev]; exact hpair j i h

private lemma continuity_bootstrap_Icc {T : ℝ} {g : ℝ → ℝ} (hcont : ContinuousOn g (Icc 0 T))
    (h0 : 0 < g 0) (hstep : ∀ τ ∈ Icc 0 T, (∀ s ∈ Icc 0 τ, 0 ≤ g s) → 0 < g τ) :
    ∀ t ∈ Icc 0 T, 0 ≤ g t := by
  let Bad : Set ℝ := Icc 0 T ∩ g ⁻¹' Iic 0
  have hBad_closed : IsClosed Bad := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀, hk₀⟩ := hnot
  have hBad_bdd : BddBelow Bad := ⟨0, fun s hs ↦ hs.1.1⟩; let τ := sInf Bad
  have hτ_mem : τ ∈ Bad := hBad_closed.csInf_mem ⟨t₀, ht₀, hk₀.le⟩ hBad_bdd
  have hgood_lt (s) (hs : s ∈ Ico 0 τ) : 0 ≤ g s := by
    by_contra hlt
    exact not_lt_of_ge (csInf_le hBad_bdd ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩,
      (not_le.mp hlt).le⟩) hs.2
  have hgood_τ : ∀ s ∈ Icc 0 τ, 0 ≤ g s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rcases eq_or_lt_of_le hτ_mem.1.1 with hτ0 | hτ_pos
      · exact hτ0 ▸ h0.le
      · exact (((hcont.preimage_isClosed_of_isClosed isClosed_Icc
          (isClosed_Ici (a := (0 : ℝ)))).closure_subset_iff.mpr fun u (hu : u ∈ Ico 0 τ) ↦
          ⟨⟨hu.1, hu.2.le.trans hτ_mem.1.2⟩, hgood_lt u hu⟩)
          (by rw [closure_Ico hτ_pos.ne]; exact ⟨hτ_mem.1.1, le_rfl⟩)).2
    · exact hgood_lt s ⟨hs.1, hlt⟩
  linarith [hstep τ hτ_mem.1 hgood_τ, show g τ ≤ 0 from hτ_mem.2]

private lemma isIsolatedClusterAt_of_center_sep {M : ℕ} {S : Fin 3 → Finset (Fin M)}
    (hS_ne : ∀ i : Fin 3, (S i).Nonempty) (hcover : Finset.biUnion Finset.univ S = Finset.univ)
    {y : Fin M → ℂ} {X : Fin 3 → ℂ} {a_cl c_b : ℝ}
    (hdiam : ∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i, ‖y k₁ - y k₂‖ ≤ a_cl)
    (hdev : ∀ p : Fin 3, ∀ k ∈ S p, ‖y k - X p‖ ≤ c_b / 4)
    (hsep : ∀ i j : Fin 3, i ≠ j → c_b ≤ ‖X i - X j‖) (i : Fin 3) :
    IsIsolatedClusterAt y (S i) a_cl (c_b / 2) := by
  refine isIsolatedClusterAt_iff.mpr
    ⟨isClusterAt_iff.mpr ⟨hS_ne i, fun k₁ hk₁ k₂ hk₂ ↦ hdiam i k₁ hk₁ k₂ hk₂⟩,
      fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  rcases Finset.mem_biUnion.mp (hcover.symm ▸ Finset.mem_univ k₂) with ⟨j, _, hk₂j⟩
  have h1 := norm_add_le (X i - y k₁) (y k₁ - y k₂)
  have h2 := norm_add_le ((X i - y k₁) + (y k₁ - y k₂)) (y k₂ - X j)
  rw [show (X i - y k₁) + (y k₁ - y k₂) + (y k₂ - X j) = X i - X j by ring] at h2
  rw [norm_sub_rev (X i) (y k₁)] at h1
  linarith [hsep i j (fun h ↦ hk₂ (h ▸ hk₂j)), hdev i k₁ hk₁, hdev j k₂ hk₂j]

private lemma rpow_le_sqrt_of_lt_half {a s : ℝ} (ha : a < 1 / 2) (hs : 0 ≤ s) :
    (1 + s) ^ a ≤ Real.sqrt (1 + s) := by
  rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) ha.le

/-- **Three-Cluster $\sqrt{1 + t}$ Expansion Bound**: for any sub-diffusive `0 < a < 1 / 2` and
three-cluster partition `S` with `subsetMass m_full (S i) = m i` of a self-similarly expanding
three-vortex solution `(m, z)`, yields `δ₀, c, C_upper > 0` bounding `‖X_i(t) - X_j(t)‖` within
`[c √(1+t), C_upper √(1+t)]` and cross-cluster separations `‖y t k₁ - y t k₂‖ ≥ (c/2) √(1+t)`. -/
theorem three_cluster_expansion_bound {M : ℕ} {m : Fin 3 → ℝ} {z : ℝ → Fin 3 → ℂ}
    (hz : IsSelfSimilarExpandingThreeVortex m z) {m_full : Fin M → ℝ}
    {S : Fin 3 → Finset (Fin M)} (hS_ne : ∀ i : Fin 3, (S i).Nonempty)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hcover : Finset.biUnion Finset.univ S = Finset.univ)
    (hmS : ∀ i : Fin 3, subsetMass m_full (S i) = m i) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    ∃ δ₀ c C_upper : ℝ, 0 < δ₀ ∧ 0 < c ∧ 0 < C_upper ∧
      ∀ {T : ℝ} {y : ℝ → Fin M → ℂ},
        0 ≤ T → IsPointVortexSolOn m_full (Icc 0 T) y →
        (∀ i : Fin 3, ∀ k ∈ S i, ‖y 0 k - z 0 i‖ ≤ δ₀) →
        (∀ t ∈ Icc 0 T, ∀ i : Fin 3, ∀ k₁ ∈ S i, ∀ k₂ ∈ S i,
          ‖y t k₁ - y t k₂‖ ≤ δ₀ * (1 + t) ^ a) →
        ∀ t ∈ Icc 0 T,
          (∀ i j : Fin 3, i ≠ j →
            c * Real.sqrt (1 + t) ≤
              ‖clusterCenter m_full (y t) (S i) - clusterCenter m_full (y t) (S j)‖ ∧
            ‖clusterCenter m_full (y t) (S i) - clusterCenter m_full (y t) (S j)‖ ≤
              C_upper * Real.sqrt (1 + t)) ∧
          ∀ i j : Fin 3, i ≠ j → ∀ k₁ ∈ S i, ∀ k₂ ∈ S j,
            (c / 2) * Real.sqrt (1 + t) ≤ ‖y t k₁ - y t k₂‖ := by
  obtain ⟨ε, η, hε_pos, hη_pos, hε_half, hstab⟩ := exists_expansionRate_stability hz
  let s01 := ‖z 0 0 - z 0 1‖; let γ₀ := threeVortexExpansionRate m (z 0)
  let u₀ := (threeVortexSideRatios (z 0)).1; let v₀ := (threeVortexSideRatios (z 0)).2
  have hs01_pos : 0 < s01 := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne_zero (by decide)))
  have hγ₀_pos : 0 < γ₀ := hz.expansionRate_pos
  have huv_pos : 0 < min u₀ v₀ := by
    dsimp only [u₀, v₀]; rw [threeVortexSideRatios_fst, threeVortexSideRatios_snd]
    exact lt_min
      (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne_zero (by decide)))) hs01_pos)
      (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.pairwise_ne_zero (by decide)))) hs01_pos)
  let c01 := Real.sqrt (min (s01 ^ 2 / 4) (γ₀ / 2))
  let C01 := Real.sqrt (max (4 * s01 ^ 2) (2 * γ₀))
  have hc01_pos : 0 < c01 := Real.sqrt_pos.mpr (lt_min (by positivity) (half_pos hγ₀_pos))
  have hC01_pos : 0 < C01 := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_left _ _))
  let c := min 1 (min u₀ v₀ / 2) * c01; let C_upper := max 1 (max u₀ v₀ + ε) * C01
  have hc_pos : 0 < c := mul_pos (lt_min zero_lt_one (half_pos huv_pos)) hc01_pos
  have hC_upper_pos : 0 < C_upper :=
    mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hC01_pos
  let c_boot := c / 2; let C_boot := 2 * C_upper; have hc_boot_pos : 0 < c_boot := half_pos hc_pos
  let M_abs : ℝ := ∑ k : Fin M, |m_full k|
  have hM_abs_pos : 0 < M_abs := (abs_pos.mpr (hz.mass_ne_zero 0)).trans_le <| by
    rw [← hmS 0, subsetMass_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _)
  let μ_min : ℝ := min |m 0| (min |m 1| |m 2|)
  have hμ_min_pos : 0 < μ_min := lt_min (abs_pos.mpr (hz.mass_ne_zero 0))
    (lt_min (abs_pos.mpr (hz.mass_ne_zero 1)) (abs_pos.mpr (hz.mass_ne_zero 2)))
  have hμ_le (i : Fin 3) : μ_min ≤ |m i| := by
    fin_cases i; exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  let K_cc := M_abs / μ_min; have hK_cc_pos : 0 < K_cc := div_pos hM_abs_pos hμ_min_pos
  have hK_cc_ge (i : Fin 3) : (∑ k ∈ S i, |m_full k|) / |subsetMass m_full (S i)| ≤ K_cc := by
    rw [hmS i]; exact div_le_div₀ hM_abs_pos.le (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _) hμ_min_pos (hμ_le i)
  have hL10 : ∀ i : Fin 3, ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      ∀ {J : Set ℝ} {y : ℝ → Fin M → ℂ} {t a_cl b_cl : ℝ},
        t ∈ J → IsPointVortexSolOn m_full J y → 0 ≤ a_cl → 0 < b_cl → p.1 * a_cl ≤ b_cl →
        IsIsolatedClusterAt (y t) (S i) a_cl b_cl →
        ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m_full (y s) (S i)) E' J t ∧
          |E'| ≤ p.2 * a_cl ^ 2 / b_cl ^ 4 := fun i ↦ by
    obtain ⟨C₀, C₁, hC₀, hC₁, hbd⟩ := clusterEnergy_deriv_bound m_full (hmS i ▸ hz.mass_ne_zero i)
    exact ⟨(C₀, C₁), hC₀, hC₁, hbd⟩
  choose pL10 hpL10_1 hpL10_2 hpL10_bd using hL10
  let C₀_max := max (pL10 0).1 (max (pL10 1).1 (pL10 2).1)
  let C₁_sum := (pL10 0).2 + (pL10 1).2 + (pL10 2).2
  have hC₀_max_pos : 0 < C₀_max := lt_of_lt_of_le (hpL10_1 0) (le_max_left _ _)
  have hpL10_1_le (i : Fin 3) : (pL10 i).1 ≤ C₀_max := by
    fin_cases i; exacts [le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)]
  obtain ⟨δ_init, hδ_init_pos, hδ_init⟩ :=
    exists_init_macro_perturbation hz hε_pos hη_pos hc01_pos
  let A_vir := (|∑ i : Fin 3, m i| + 1) * M_abs * K_cc ^ 2
  let A_eng := 8 * M_abs ^ 2 * K_cc / c_boot + 16 * C₁_sum / (c_boot ^ 4 * (1 - 2 * a))
  let A_vel := 320 * M_abs ^ 2 * K_cc ^ 2 * C_boot / (μ_min * c_boot ^ 3)
  have h12a : 0 < 1 - 2 * a := by linarith
  have hC₁_sum_pos : 0 < C₁_sum := by linarith [hpL10_2 0, hpL10_2 1, hpL10_2 2]
  have hA_vir_pos : 0 < A_vir := by dsimp [A_vir]; positivity
  have hA_eng_pos : 0 < A_eng := by dsimp [A_eng]; positivity
  have hA_vel_pos : 0 < A_vel := by dsimp [A_vel]; positivity
  let δ₀ := min (min (δ_init / (K_cc + 1)) (c_boot / (4 * (K_cc + C₀_max + 1))))
    (min (min (Real.sqrt ((η / 8) * (c01 / 2) ^ 2 / A_vir)) (η / (8 * A_eng)))
      (min 1 (Real.sqrt (γ₀ / (8 * A_vel)))))
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))
      (lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))))
  have hδ₀_le : δ₀ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₀_init : K_cc * δ₀ ≤ δ_init :=
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hK_cc_pos.le).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  have hδ₀_sep : 4 * (K_cc + C₀_max + 1) * δ₀ ≤ c_boot :=
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have h4Kδ : 4 * K_cc * δ₀ ≤ c_boot :=
    (mul_le_mul_of_nonneg_right (by linarith [hC₀_max_pos]) hδ₀_pos.le).trans hδ₀_sep
  have hp_c2 (i : Fin 3) : (pL10 i).1 * δ₀ ≤ c_boot / 2 := by
    have : 4 * (pL10 i).1 * δ₀ ≤ 4 * (K_cc + C₀_max + 1) * δ₀ := by
      gcongr; linarith [hpL10_1_le i, hK_cc_pos]
    linarith
  have hδ₀_vir : A_vir * δ₀ ^ 2 ≤ (η / 8) * (c01 / 2) ^ 2 :=
    (le_div_iff₀' hA_vir_pos).mp <| (pow_le_pow_left₀ hδ₀_pos.le ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _))) 2).trans_eq (Real.sq_sqrt (by positivity))
  have hδ₀_eng : A_eng * δ₀ ≤ η / 8 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _))) hA_eng_pos.le).trans_eq (by field_simp)
  have hδ₀_vel : A_vel * δ₀ ^ 2 ≤ γ₀ / 8 :=
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hδ₀_pos.le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) 2).trans_eq
        (Real.sq_sqrt (by positivity))) hA_vel_pos.le).trans_eq (by field_simp)
  have hdu : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S :=
    fun _ _ _ _ hij ↦ hdisj hij
  refine ⟨δ₀, c, C_upper, hδ₀_pos, hc_pos, hC_upper_pos, fun {T y} hT hy hinit_y hdiam ↦ ?_⟩
  let X : ℝ → Fin 3 → ℂ := fun t i ↦ clusterCenter m_full (y t) (S i)
  have hX_deriv (i : Fin 3) (J : Set ℝ) (hJ : J ⊆ Icc 0 T) (s) (hs : s ∈ J) :
      HasDerivWithinAt (fun t ↦ X t i)
        ((m i)⁻¹ • ∑ k ∈ S i, m_full k • vortexVelocity m_full (y s) k) J s := by
    simp only [X, clusterCenter_apply, hmS i]
    exact ((HasDerivWithinAt.fun_sum fun k _ ↦
      (hy.hasDerivWithinAt (hJ hs) k).const_smul (m_full k)).const_smul (m i)⁻¹).mono hJ
  have hX_cont (i : Fin 3) : ContinuousOn (fun t ↦ X t i) (Icc 0 T) := fun s hs ↦
    (hX_deriv i (Icc 0 T) Subset.rfl s hs).continuousWithinAt
  have hX_dev (t) (ht : t ∈ Icc 0 T) (i : Fin 3) (k) (hk : k ∈ S i) :
      ‖y t k - X t i‖ ≤ K_cc * (δ₀ * (1 + t) ^ a) :=
    (norm_sub_clusterCenter_le (isClusterAt_iff.mpr ⟨hS_ne i, fun k₁ hk₁ k₂ hk₂ ↦
      hdiam t ht i k₁ hk₁ k₂ hk₂⟩) (hmS i ▸ hz.mass_ne_zero i) hk).trans
      (mul_le_mul_of_nonneg_right (hK_cc_ge i)
        (mul_nonneg hδ₀_pos.le (Real.rpow_nonneg (by linarith [ht.1]) a)))
  have hX0_close (i : Fin 3) : ‖X 0 i - z 0 i‖ ≤ δ_init := by
    have hdiff : X 0 i - z 0 i = (m i)⁻¹ • ∑ k ∈ S i, m_full k • (y 0 k - z 0 i) := by
      simp only [X, clusterCenter_apply, hmS i, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul]
      rw [← subsetMass_apply, hmS i, smul_smul, inv_mul_cancel₀ (hz.mass_ne_zero i), one_smul]
    have hsum : ‖∑ k ∈ S i, m_full k • (y 0 k - z 0 i)‖ ≤ ∑ k ∈ S i, |m_full k| * δ₀ :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k hk ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hinit_y i k hk) (abs_nonneg _)
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
    refine ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_).trans hδ₀_init
    rw [← Finset.sum_mul, ← mul_assoc, ← div_eq_inv_mul, ← hmS i]
    exact mul_le_mul_of_nonneg_right (hK_cc_ge i) hδ₀_pos.le
  obtain ⟨_, hX0_rat, hX0_sign, hX0_s01_lo, hX0_s01_hi, hX0_vir, hX0_eng⟩ :=
    hδ_init (X 0) hX0_close
  have hX0_rat_lt : dist (threeVortexSideRatios (X 0)) (threeVortexSideRatios (z 0)) < ε :=
    lt_of_lt_of_le hX0_rat (half_le_self hε_pos.le)
  have hcore : ∀ τ ∈ Icc 0 T,
      (∀ t ∈ Icc 0 τ, (c01 / 2) * Real.sqrt (1 + t) ≤ ‖X t 0 - X t 1‖ ∧
        ‖X t 0 - X t 1‖ ≤ (2 * C01) * Real.sqrt (1 + t) ∧ ∀ i j : Fin 3, i ≠ j →
          c_boot * Real.sqrt (1 + t) ≤ ‖X t i - X t j‖ ∧
          ‖X t i - X t j‖ ≤ C_boot * Real.sqrt (1 + t)) →
      ∀ t ∈ Icc 0 τ, c01 * Real.sqrt (1 + t) ≤ ‖X t 0 - X t 1‖ ∧
        ‖X t 0 - X t 1‖ ≤ C01 * Real.sqrt (1 + t) ∧ ∀ i j : Fin 3, i ≠ j →
          c * Real.sqrt (1 + t) ≤ ‖X t i - X t j‖ ∧
          ‖X t i - X t j‖ ≤ C_upper * Real.sqrt (1 + t) := by
    intro τ hτ hboot; have hsub_τ : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
    have hrD_le (s : ℝ) (hs : 0 ≤ s) :
        4 * (K_cc * (δ₀ * (1 + s) ^ a)) ≤ c_boot * Real.sqrt (1 + s) := by
      have h1 : 4 * (K_cc * (δ₀ * (1 + s) ^ a)) = (4 * K_cc * δ₀) * (1 + s) ^ a := by ring
      rw [h1]; exact (mul_le_mul_of_nonneg_left (rpow_le_sqrt_of_lt_half ha1 hs)
        (by positivity)).trans (mul_le_mul_of_nonneg_right h4Kδ (Real.sqrt_nonneg _))
    have hX_pair_τ (t) (ht : t ∈ Icc 0 τ) : Pairwise fun i j ↦ X t i ≠ X t j := fun i j hij h ↦ by
      have hpos : 0 < c_boot * Real.sqrt (1 + t) :=
        mul_pos hc_boot_pos (Real.sqrt_pos.mpr (by linarith [ht.1]))
      have hle : c_boot * Real.sqrt (1 + t) ≤ ‖X t i - X t j‖ := ((hboot t ht).2.2 i j hij).1
      rw [h, sub_self, norm_zero] at hle; linarith
    have hiso_τ (s) (hs : s ∈ Icc 0 τ) (i : Fin 3) :
        IsIsolatedClusterAt (y s) (S i) (δ₀ * (1 + s) ^ a) ((c_boot * Real.sqrt (1 + s)) / 2) :=
      isIsolatedClusterAt_of_center_sep hS_ne hcover
        (fun j k₁ hk₁ k₂ hk₂ ↦ hdiam s (hsub_τ hs) j k₁ hk₁ k₂ hk₂)
        (fun p k hk ↦ (hX_dev s (hsub_τ hs) p k hk).trans <| by
          have := hrD_le s hs.1; linarith only [this])
        (fun p q hpq ↦ ((hboot s hs).2.2 p q hpq).1) i
    have hclose_τ (t) (ht : t ∈ Icc 0 τ) :
        |virialQuantity m (X t) / ‖X t 0 - X t 1‖ ^ 2| +
          |vortexEnergy m (X t) - vortexEnergy m (z 0)| < η := by
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have hvir_t : |virialQuantity m (X t) / ‖X t 0 - X t 1‖ ^ 2| < η / 2 := by
        have hpa_le (s) (hs : s ∈ Icc 0 τ) :
            |virialQuantity m_full (y s) - virialQuantity m (X s)| ≤
              A_vir * δ₀ ^ 2 * (1 + s) := by
          rw [virialQuantity_sub_clusterCenter_eq hdisj hcover hmS hz.mass_ne_zero (y s), abs_mul]
          have hsum_bd : |∑ i : Fin 3, ∑ k ∈ S i, m_full k * ‖y s k - X s i‖ ^ 2| ≤
              M_abs * (K_cc * (δ₀ * Real.sqrt (1 + s))) ^ 2 := by
            refine ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
              Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
                (f := fun i ↦ ∑ k ∈ S i, |m_full k * ‖y s k - X s i‖ ^ 2|)
                (g := fun i ↦ ∑ k ∈ S i, |m_full k| * (K_cc * (δ₀ * Real.sqrt (1 + s))) ^ 2)
                fun i _ ↦ Finset.sum_le_sum fun k hk ↦ by
                  rw [abs_mul, abs_sq]
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                    ((hX_dev s (hsub_τ hs) i k hk).trans (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (rpow_le_sqrt_of_lt_half ha1 hs.1) hδ₀_pos.le)
                      hK_cc_pos.le)) 2) (abs_nonneg _)).trans_eq ?_
            simp_rw [← Finset.sum_mul, ← Finset.sum_biUnion hdu, hcover]; rfl
          refine (mul_le_mul (by linarith only [] : |∑ i : Fin 3, m i| ≤ |∑ i : Fin 3, m i| + 1)
            hsum_bd (abs_nonneg _) (by positivity)).trans_eq ?_
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hs.1])]; dsimp [A_vir]; ring
        have hdiff_bd : |virialQuantity m (X t) - virialQuantity m (X 0)| ≤
            2 * (A_vir * δ₀ ^ 2 * (1 + t)) := by
          have h0p := hpa_le 0 ⟨le_rfl, hτ.1⟩; simp only [add_zero, mul_one] at h0p
          have hbd_0 := le_mul_of_one_le_right (mul_nonneg hA_vir_pos.le (sq_nonneg δ₀))
            (by linarith [ht.1] : 1 ≤ 1 + t)
          have htri2 := abs_add_le (virialQuantity m_full (y 0) - virialQuantity m (X 0))
            (-(virialQuantity m_full (y t) - virialQuantity m (X t))); rw [abs_neg] at htri2
          rw [show virialQuantity m (X t) - virialQuantity m (X 0) =
            (virialQuantity m_full (y 0) - virialQuantity m (X 0)) +
              (-(virialQuantity m_full (y t) - virialQuantity m (X t))) by
            linarith only [hy.virialQuantity_eq (convex_Icc 0 T) (hsub_τ ht) ⟨le_rfl, hT⟩]]
          linarith only [htri2, h0p, hpa_le t ht, hbd_0]
        have hX0_s : |virialQuantity m (X 0)| ≤ (η / 8) * (c01 / 2) ^ 2 * (1 + t) :=
          hX0_vir.trans (le_mul_of_one_le_right
            (mul_nonneg (div_nonneg hη_pos.le (by norm_num)) (sq_nonneg _)) (by linarith [ht.1]))
        have hvir_num : |virialQuantity m (X t)| ≤ (3 * η / 8) * ((c01 / 2) ^ 2 * (1 + t)) := by
          linarith only [abs_sub_abs_le_abs_sub (virialQuantity m (X t)) (virialQuantity m (X 0)),
            hdiff_bd, hX0_s, mul_le_mul_of_nonneg_right hδ₀_vir h1t.le]
        have hden_ge : (c01 / 2) ^ 2 * (1 + t) ≤ ‖X t 0 - X t 1‖ ^ 2 := by
          have h1 := pow_le_pow_left₀ (mul_nonneg (half_pos hc01_pos).le (Real.sqrt_nonneg _))
            (hboot t ht).1 2
          rwa [mul_pow, Real.sq_sqrt h1t.le] at h1
        have hden_pos : 0 < (c01 / 2) ^ 2 * (1 + t) :=
          mul_pos (sq_pos_of_pos (half_pos hc01_pos)) h1t
        rw [abs_div, abs_sq]
        have hdiv := div_le_div₀ (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hη_pos.le)
          (by norm_num)) hden_pos.le) hvir_num hden_pos hden_ge
        rw [mul_div_assoc, div_self hden_pos.ne', mul_one] at hdiv; linarith only [hdiv, hη_pos]
      have heng_t : |vortexEnergy m (X t) - vortexEnergy m (z 0)| < η / 2 := by
        have hce_drift (i : Fin 3) :
            |clusterEnergy m_full (y t) (S i) - clusterEnergy m_full (y 0) (S i)| ≤
              (16 * (pL10 i).2 / (c_boot ^ 4 * (1 - 2 * a))) * δ₀ ^ 2 := by
          have hderiv_i (s) (hs : s ∈ Icc 0 τ) : ∃ E',
              HasDerivWithinAt (fun u ↦ clusterEnergy m_full (y u) (S i)) E' (Icc 0 τ) s ∧
              |E'| ≤ (16 * (pL10 i).2 * δ₀ ^ 2 / c_boot ^ 4) * (1 + s) ^ (2 * a - 2) := by
            have h1s : 0 < 1 + s := by linarith [hs.1]
            have hsep_i : (pL10 i).1 * (δ₀ * (1 + s) ^ a) ≤ (c_boot * Real.sqrt (1 + s)) / 2 := by
              have h1 := mul_le_mul_of_nonneg_left (rpow_le_sqrt_of_lt_half ha1 hs.1)
                (mul_nonneg (hpL10_1 i).le hδ₀_pos.le)
              have h2 := mul_le_mul_of_nonneg_right (hp_c2 i) (Real.sqrt_nonneg (1 + s))
              linarith only [h1, h2, show (pL10 i).1 * (δ₀ * (1 + s) ^ a) =
                ((pL10 i).1 * δ₀) * (1 + s) ^ a by ring]
            obtain ⟨E', hEd, hEb⟩ := hpL10_bd i hs (hy.mono hsub_τ)
              (mul_nonneg hδ₀_pos.le (Real.rpow_nonneg h1s.le a))
              (div_pos (mul_pos hc_boot_pos (Real.sqrt_pos.mpr h1s)) (by norm_num)) hsep_i
              (hiso_τ s hs i)
            refine ⟨E', hEd, hEb.trans_eq ?_⟩
            have hsq_s : Real.sqrt (1 + s) ^ 4 = (1 + s) ^ (2 : ℝ) := by
              rw [show Real.sqrt (1 + s) ^ 4 = (Real.sqrt (1 + s) ^ 2) ^ 2 by ring,
                Real.sq_sqrt h1s.le, Real.rpow_two]
            rw [show (δ₀ * (1 + s) ^ a) ^ 2 = δ₀ ^ 2 * (1 + s) ^ (2 * a) by
                rw [mul_pow, ← Real.rpow_two ((1 + s) ^ a), ← Real.rpow_mul h1s.le]
                congr 2; ring,
              show ((c_boot * Real.sqrt (1 + s)) / 2) ^ 4 = (c_boot ^ 4 / 16) * (1 + s) ^ (2 : ℝ)
                by rw [div_pow, mul_pow, hsq_s]; ring, Real.rpow_sub h1s]
            have := pow_ne_zero 4 hc_boot_pos.ne'; have := (Real.rpow_pos_of_pos h1s 2).ne'
            field_simp
          have hK_nn : 0 ≤ 16 * (pL10 i).2 * δ₀ ^ 2 / c_boot ^ 4 :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hpL10_2 i).le) (sq_nonneg _))
              (pow_nonneg hc_boot_pos.le 4)
          have hbd := abs_sub_le_of_deriv_le_rpow ha1 hK_nn ht
            (fun s hs ↦ (hderiv_i s hs).choose_spec.1.continuousWithinAt) hderiv_i
          have := h12a.ne'; have := pow_ne_zero 4 hc_boot_pos.ne'
          exact hbd.trans_eq (by field_simp)
        have happrox (s) (hs : s ∈ Icc 0 τ) :
            |(vortexEnergy m_full (y s) - ∑ i : Fin 3, clusterEnergy m_full (y s) (S i)) -
                vortexEnergy m (X s)| ≤ (4 * M_abs ^ 2 * K_cc / c_boot) * δ₀ := by
          have hD_pos : 0 < c_boot * Real.sqrt (1 + s) :=
            mul_pos hc_boot_pos (Real.sqrt_pos.mpr (by linarith [hs.1]))
          have hbd := interClusterEnergy_sub_macroEnergy_le hdisj hcover hmS hD_pos
            (mul_nonneg hK_cc_pos.le (mul_nonneg hδ₀_pos.le (Real.rpow_nonneg (by linarith [hs.1])
              a))) (hrD_le s hs.1) (fun i k hk ↦ hX_dev s (hsub_τ hs) i k hk)
            (fun i j hij ↦ ((hboot s hs).2.2 i j hij).1)
          have hrat : (K_cc * (δ₀ * (1 + s) ^ a)) / (c_boot * Real.sqrt (1 + s)) ≤
              (K_cc / c_boot) * δ₀ := by
            rw [div_le_iff₀ hD_pos,
              show K_cc * (δ₀ * (1 + s) ^ a) = (K_cc * δ₀) * (1 + s) ^ a by ring]
            exact (mul_le_mul_of_nonneg_left (rpow_le_sqrt_of_lt_half ha1 hs.1)
              (mul_nonneg hK_cc_pos.le hδ₀_pos.le)).trans_eq
              (by have := hc_boot_pos.ne'; field_simp)
          exact (hbd.trans (mul_le_mul_of_nonneg_left hrat (by positivity))).trans_eq (by ring)
        have hdrift_sum :
            |∑ i : Fin 3, (clusterEnergy m_full (y t) (S i) - clusterEnergy m_full (y 0) (S i))| ≤
              (16 * C₁_sum / (c_boot ^ 4 * (1 - 2 * a))) * δ₀ := by
          have hsq_le : δ₀ ^ 2 ≤ δ₀ := by nlinarith only [hδ₀_pos, hδ₀_le]
          refine (Finset.abs_sum_le_sum_abs _ _).trans <| ((Finset.sum_le_sum fun i _ ↦
            hce_drift i).trans_eq ?_).trans (mul_le_mul_of_nonneg_left hsq_le (div_nonneg
            (mul_nonneg (by norm_num) hC₁_sum_pos.le) (mul_nonneg (pow_nonneg hc_boot_pos.le 4)
              h12a.le)))
          simp only [Fin.sum_univ_three, C₁_sum]; ring
        have hdiff_Xt : |vortexEnergy m (X t) - vortexEnergy m (X 0)| ≤ A_eng * δ₀ := by
          let p_t := (vortexEnergy m_full (y t) - ∑ i : Fin 3, clusterEnergy m_full (y t) (S i)) -
            vortexEnergy m (X t)
          let p_0 := (vortexEnergy m_full (y 0) - ∑ i : Fin 3, clusterEnergy m_full (y 0) (S i)) -
            vortexEnergy m (X 0)
          let p_d :=
            ∑ i : Fin 3, (clusterEnergy m_full (y t) (S i) - clusterEnergy m_full (y 0) (S i))
          have hcons := hy.vortexEnergy_eq (convex_Icc 0 T) (hsub_τ ht) ⟨le_rfl, hT⟩
          rw [show vortexEnergy m (X t) - vortexEnergy m (X 0) = (-p_t + p_0) - p_d by
            dsimp only [p_t, p_0, p_d]; rw [Finset.sum_sub_distrib]; linarith only [hcons]]
          have h1 := abs_sub (-p_t + p_0) p_d; have h2 := abs_add_le (-p_t) p_0
          rw [abs_neg] at h2
          linarith only [h1, h2, happrox 0 ⟨le_rfl, hτ.1⟩, happrox t ht, hdrift_sum,
            show A_eng * δ₀ = (4 * M_abs ^ 2 * K_cc / c_boot) * δ₀ +
              (4 * M_abs ^ 2 * K_cc / c_boot) * δ₀ +
              (16 * C₁_sum / (c_boot ^ 4 * (1 - 2 * a))) * δ₀ by dsimp [A_eng]; ring]
        have htri3 := abs_add_le (vortexEnergy m (X t) - vortexEnergy m (X 0))
          (vortexEnergy m (X 0) - vortexEnergy m (z 0))
        rw [sub_add_sub_cancel] at htri3
        linarith only [htri3, hdiff_Xt, hX0_eng, hδ₀_eng, hη_pos]
      exact (add_lt_add hvir_t heng_t).trans_eq (add_halves η)
    have hshape_τ :=
      hstab hτ.1 (fun i ↦ (hX_cont i).mono hsub_τ) hX_pair_τ hX0_rat_lt hX0_sign hclose_τ
    have hode_τ : ∀ t ∈ Icc 0 τ,
        ‖X 0 0 - X 0 1‖ ^ 2 + (γ₀ / 2) * t ≤ ‖X t 0 - X t 1‖ ^ 2 ∧
        ‖X t 0 - X t 1‖ ^ 2 ≤ ‖X 0 0 - X 0 1‖ ^ 2 + (2 * γ₀) * t := by
      let u_err : ℝ → Fin 3 → ℂ := fun t i ↦
        ((m i)⁻¹ • ∑ k ∈ S i, m_full k • vortexVelocity m_full (y t) k) - vortexVelocity m (X t) i
      let d01 : ℝ → ℝ := fun s ↦
        threeVortexExpansionRate m (X s) + 2 * ⟪X s 0 - X s 1, u_err s 0 - u_err s 1⟫_ℝ
      have hd01_spec (s) (hs : s ∈ Icc 0 τ) :
          HasDerivWithinAt (fun u ↦ ‖X u 0 - X u 1‖ ^ 2) (d01 s) (Icc 0 τ) s ∧
          γ₀ / 2 ≤ d01 s ∧ d01 s ≤ 2 * γ₀ := by
        have h1s : 0 < 1 + s := by linarith only [hs.1]
        have hsqrt_pos : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr h1s
        have herr_i (i : Fin 3) : ‖u_err s i‖ ≤
            (80 * M_abs ^ 2 * K_cc ^ 2 / (μ_min * c_boot ^ 3)) *
              (δ₀ ^ 2 * (1 + s) ^ (2 * a) / Real.sqrt (1 + s) ^ 3) := by
          have hbd := norm_clusterCenter_vel_sub_macroVel_le hdisj hcover hmS hz.mass_ne_zero
            (mul_nonneg hδ₀_pos.le (Real.rpow_nonneg h1s.le a)) (mul_pos hc_boot_pos hsqrt_pos)
            hK_cc_pos (hrD_le s hs.1) i (hK_cc_ge i) (hiso_τ s hs i)
            (fun j k hk ↦ hX_dev s (hsub_τ hs) j k hk)
            (fun j₁ j₂ hj ↦ ((hboot s hs).2.2 j₁ j₂ hj).1)
          have hnum : (δ₀ * (1 + s) ^ a) ^ 2 = δ₀ ^ 2 * (1 + s) ^ (2 * a) := by
            rw [mul_pow, ← Real.rpow_two ((1 + s) ^ a), ← Real.rpow_mul h1s.le]; congr 2; ring
          have hinv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 80 * M_abs ^ 2 * K_cc ^ 2)
            hμ_min_pos (hμ_le i)
          refine hbd.trans ?_; rw [hnum, mul_pow]
          have hfac : 0 ≤ (δ₀ ^ 2 * (1 + s) ^ (2 * a)) / (c_boot ^ 3 * Real.sqrt (1 + s) ^ 3) :=
            div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1s.le _))
              (mul_nonneg (pow_nonneg hc_boot_pos.le 3) (pow_nonneg hsqrt_pos.le 3))
          exact (mul_le_mul_of_nonneg_right hinv hfac).trans_eq (by ring)
        have hinner_bd : |2 * ⟪X s 0 - X s 1, u_err s 0 - u_err s 1⟫_ℝ| ≤ γ₀ / 8 := by
          have hu_le2 := ((norm_sub_le (u_err s 0) (u_err s 1)).trans
            (add_le_add (herr_i 0) (herr_i 1))).trans_eq
            (show (80 * M_abs ^ 2 * K_cc ^ 2 / (μ_min * c_boot ^ 3)) * _ + _ =
              (160 * M_abs ^ 2 * K_cc ^ 2 / (μ_min * c_boot ^ 3)) *
                (δ₀ ^ 2 * (1 + s) ^ (2 * a) / Real.sqrt (1 + s) ^ 3) by ring)
          have hsq_s : Real.sqrt (1 + s) ^ 3 = Real.sqrt (1 + s) * (1 + s) := by
            rw [show Real.sqrt (1 + s) ^ 3 = Real.sqrt (1 + s) * Real.sqrt (1 + s) ^ 2 by ring,
              Real.sq_sqrt h1s.le]
          have hC_boot_nn : 0 ≤ C_boot := mul_nonneg (by norm_num) hC_upper_pos.le
          have hc_vel : 0 ≤ A_vel * δ₀ ^ 2 := mul_nonneg hA_vel_pos.le (sq_nonneg _)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |⟪X s 0 - X s 1, u_err s 0 - u_err s 1⟫_ℝ|
              ≤ 2 * (‖X s 0 - X s 1‖ * ‖u_err s 0 - u_err s 1‖) :=
                mul_le_mul_of_nonneg_left
                  (abs_real_inner_le_norm (X s 0 - X s 1) (u_err s 0 - u_err s 1)) (by norm_num)
            _ ≤ 2 * ((C_boot * Real.sqrt (1 + s)) *
                  ((160 * M_abs ^ 2 * K_cc ^ 2 / (μ_min * c_boot ^ 3)) *
                    (δ₀ ^ 2 * (1 + s) ^ (2 * a) / (Real.sqrt (1 + s) * (1 + s))))) := by
                have hX01 := ((hboot s hs).2.2 0 1 (by decide)).2; rw [← hsq_s]; gcongr
            _ = A_vel * δ₀ ^ 2 * ((1 + s) ^ (2 * a) / (1 + s)) := by
                have := hsqrt_pos.ne'; dsimp [A_vel]; field_simp; ring
            _ ≤ A_vel * δ₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one h1s).mpr
                ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hs.1] : 1 ≤ 1 + s)
                  (by linarith only [ha1])).trans_eq (Real.rpow_one _))) hc_vel
            _ ≤ γ₀ / 8 := by simpa only [mul_one] using hδ₀_vel
        have hre := abs_le.mp hinner_bd
        have hrate_lo : (3 / 4 : ℝ) * γ₀ ≤ threeVortexExpansionRate m (X s) := (hshape_τ s hs).2.1
        have hrate_hi : threeVortexExpansionRate m (X s) ≤ (5 / 4 : ℝ) * γ₀ := (hshape_τ s hs).2.2
        refine ⟨hasDerivWithinAt_threeVortex_norm_sub_sq_perturbed (hX_pair_τ s hs (by decide))
          (hX_pair_τ s hs (by decide))
          ((hX_deriv 0 (Icc 0 τ) hsub_τ s hs).congr_deriv (by dsimp [u_err]; abel))
          ((hX_deriv 1 (Icc 0 τ) hsub_τ s hs).congr_deriv (by dsimp [u_err]; abel)), ?_, ?_⟩ <;>
          dsimp only [d01] <;>
          linarith only [hrate_lo, hrate_hi, hre.1, hre.2, hγ₀_pos]
      have hcont_s01 : ContinuousOn (fun u ↦ ‖X u 0 - X u 1‖ ^ 2) (Icc 0 τ) :=
        (((hX_cont 0).mono hsub_τ).sub ((hX_cont 1).mono hsub_τ)).norm.pow 2
      have hlin_deriv (k s : ℝ) :
          HasDerivWithinAt (fun u : ℝ ↦ k * u) k (interior (Icc 0 τ)) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul k).hasDerivWithinAt
      have hmono_lo := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
        (hcont_s01.sub (continuousOn_const.mul continuousOn_id))
        (fun s hs ↦ ((hd01_spec s (interior_subset hs)).1.mono interior_subset).fun_sub
          (hlin_deriv (γ₀ / 2) s))
        (fun s hs ↦ by
          have hge := (hd01_spec s (interior_subset hs)).2.1
          change 0 ≤ d01 s - γ₀ / 2; linarith only [hge]) ⟨le_rfl, hτ.1⟩
      have hmono_hi := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
        ((continuousOn_const.mul continuousOn_id).sub hcont_s01)
        (fun s hs ↦ (hlin_deriv (2 * γ₀) s).fun_sub
          ((hd01_spec s (interior_subset hs)).1.mono interior_subset))
        (fun s hs ↦ by
          have hle := (hd01_spec s (interior_subset hs)).2.2
          change 0 ≤ 2 * γ₀ - d01 s; linarith only [hle]) ⟨le_rfl, hτ.1⟩
      intro t ht; have hlo := hmono_lo ht ht.1; have hhi := hmono_hi ht ht.1
      dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hlo hhi
      exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
    intro t ht; obtain ⟨hlo_t, hhi_t⟩ := hode_τ t ht
    have h01_lo : c01 * Real.sqrt (1 + t) ≤ ‖X t 0 - X t 1‖ := by
      have hX0_sq : s01 ^ 2 / 4 ≤ ‖X 0 0 - X 0 1‖ ^ 2 := by nlinarith only [hs01_pos, hX0_s01_lo]
      have hsq : c01 ^ 2 * (1 + t) ≤ ‖X t 0 - X t 1‖ ^ 2 := by
        rw [mul_add, mul_one]
        exact (add_le_add ((Real.sq_sqrt (le_min (by positivity) (half_pos hγ₀_pos).le)).le.trans
          ((min_le_left _ _).trans hX0_sq)) (mul_le_mul_of_nonneg_right
          ((Real.sq_sqrt (le_min (by positivity) (half_pos hγ₀_pos).le)).le.trans
            (min_le_right _ _)) ht.1)).trans hlo_t
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_mul (sq_nonneg c01), Real.sqrt_sq hc01_pos.le,
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have h01_hi : ‖X t 0 - X t 1‖ ≤ C01 * Real.sqrt (1 + t) := by
      have hX0_sq : ‖X 0 0 - X 0 1‖ ^ 2 ≤ 4 * s01 ^ 2 := by
        nlinarith only [hs01_pos, hX0_s01_hi, norm_nonneg (X 0 0 - X 0 1)]
      have hsq : ‖X t 0 - X t 1‖ ^ 2 ≤ C01 ^ 2 * (1 + t) := by
        rw [mul_add, mul_one]
        exact hhi_t.trans (add_le_add (hX0_sq.trans ((le_max_left _ _).trans
          (Real.sq_sqrt (le_trans (by positivity) (le_max_left _ _))).ge))
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
            (Real.sq_sqrt (le_trans (by positivity) (le_max_left _ _))).ge) ht.1))
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_mul (sq_nonneg C01), Real.sqrt_sq hC01_pos.le,
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hpair := pairwise_norm_bounds_of_sideRatios
      (mul_pos hc01_pos (Real.sqrt_pos.mpr (by linarith only [ht.1])))
      (mul_pos hC01_pos (Real.sqrt_pos.mpr (by linarith only [ht.1])))
      hε_half h01_lo h01_hi (hshape_τ t ht).1
    refine ⟨h01_lo, h01_hi, fun i j hij ↦ ?_⟩
    have hp := hpair i j hij; rw [← mul_assoc, ← mul_assoc] at hp; exact hp
  let g_pair (i j : Fin 3) (t : ℝ) : ℝ := min (‖X t i - X t j‖ - c_boot * Real.sqrt (1 + t))
    (C_boot * Real.sqrt (1 + t) - ‖X t i - X t j‖)
  let g_boot (t : ℝ) : ℝ := min (min (‖X t 0 - X t 1‖ - (c01 / 2) * Real.sqrt (1 + t))
      ((2 * C01) * Real.sqrt (1 + t) - ‖X t 0 - X t 1‖))
    (min (g_pair 0 1 t) (min (g_pair 0 2 t) (g_pair 1 2 t)))
  have hsqrt_cont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (1 + t)) (Icc 0 T) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add continuousOn_id)
  have h0_strong : c01 ≤ ‖X 0 0 - X 0 1‖ ∧ ‖X 0 0 - X 0 1‖ ≤ C01 ∧
      ∀ i j : Fin 3, i ≠ j → c ≤ ‖X 0 i - X 0 j‖ ∧ ‖X 0 i - X 0 j‖ ≤ C_upper := by
    have hc01_le_half : c01 ≤ s01 / 2 := (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq
      (by rw [show s01 ^ 2 / 4 = (s01 / 2) ^ 2 by ring, Real.sqrt_sq (half_pos hs01_pos).le])
    have hC01_ge_two : 2 * s01 ≤ C01 := (Real.sqrt_le_sqrt (le_max_left _ _)).trans_eq'
      (by rw [show 4 * s01 ^ 2 = (2 * s01) ^ 2 by ring, Real.sqrt_sq (by positivity)])
    have h01_lo : c01 ≤ ‖X 0 0 - X 0 1‖ := by linarith only [hc01_le_half, hX0_s01_lo, hs01_pos]
    have h01_hi : ‖X 0 0 - X 0 1‖ ≤ C01 := by linarith only [hC01_ge_two, hX0_s01_hi, hs01_pos]
    exact ⟨h01_lo, h01_hi,
      pairwise_norm_bounds_of_sideRatios hc01_pos hC01_pos hε_half h01_lo h01_hi hX0_rat_lt⟩
  have hdecode (s : ℝ) (hg : 0 ≤ g_boot s) : (c01 / 2) * Real.sqrt (1 + s) ≤ ‖X s 0 - X s 1‖ ∧
      ‖X s 0 - X s 1‖ ≤ (2 * C01) * Real.sqrt (1 + s) ∧ ∀ i j : Fin 3, i ≠ j →
        c_boot * Real.sqrt (1 + s) ≤ ‖X s i - X s j‖ ∧
        ‖X s i - X s j‖ ≤ C_boot * Real.sqrt (1 + s) := by
    have hg_l := le_trans hg (min_le_left _ _); have hg_r := le_trans hg (min_le_right _ _)
    refine ⟨by linarith only [le_trans hg_l (min_le_left _ _)],
      by linarith only [le_trans hg_l (min_le_right _ _)], fun i j hij ↦ ?_⟩
    have hg01 := hg_r.trans (min_le_left _ _)
    have hg02 := hg_r.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hg12 := hg_r.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsymm (p q : Fin 3) : g_pair p q s = g_pair q p s := by
      dsimp only [g_pair]; rw [norm_sub_rev (X s p)]
    have hp : 0 ≤ g_pair i j s := match i, j with
      | 0, 1 => hg01 | 0, 2 => hg02 | 1, 2 => hg12
      | 1, 0 => hg01.trans_eq (hsymm 1 0).symm | 2, 0 => hg02.trans_eq (hsymm 2 0).symm
      | 2, 1 => hg12.trans_eq (hsymm 2 1).symm | 0, 0 | 1, 1 | 2, 2 => absurd rfl hij
    rw [le_min_iff] at hp; exact ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  have hencode (s : ℝ) (hs : 0 ≤ s)
      (hst : c01 * Real.sqrt (1 + s) ≤ ‖X s 0 - X s 1‖ ∧ ‖X s 0 - X s 1‖ ≤ C01 * Real.sqrt (1 + s)
        ∧ ∀ i j : Fin 3, i ≠ j → c * Real.sqrt (1 + s) ≤ ‖X s i - X s j‖ ∧
          ‖X s i - X s j‖ ≤ C_upper * Real.sqrt (1 + s)) : 0 < g_boot s := by
    have hsq : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr (by linarith only [hs])
    have hc_b := mul_lt_mul_of_pos_right (half_lt_self hc_pos) hsq
    have hC_b := mul_lt_mul_of_pos_right (lt_two_mul_self hC_upper_pos) hsq
    have hgp (i j : Fin 3) (hij : i ≠ j) : 0 < g_pair i j s :=
      lt_min (hc_b.trans_le (hst.2.2 i j hij).1 |> sub_pos.mpr)
        ((hst.2.2 i j hij).2.trans_lt hC_b |> sub_pos.mpr)
    exact lt_min (lt_min
        (sub_pos.mpr ((mul_lt_mul_of_pos_right (half_lt_self hc01_pos) hsq).trans_le hst.1))
        (sub_pos.mpr (hst.2.1.trans_lt (mul_lt_mul_of_pos_right (lt_two_mul_self hC01_pos) hsq))))
      (lt_min (hgp 0 1 (by decide)) (lt_min (hgp 0 2 (by decide)) (hgp 1 2 (by decide))))
  have hg_cont : ContinuousOn g_boot (Icc 0 T) :=
    ((((hX_cont 0).sub (hX_cont 1)).norm.sub (continuousOn_const.mul hsqrt_cont)).inf
      ((continuousOn_const.mul hsqrt_cont).sub ((hX_cont 0).sub (hX_cont 1)).norm)).inf
      (by have hgp_c (i j : Fin 3) : ContinuousOn (g_pair i j) (Icc 0 T) :=
            (((hX_cont i).sub (hX_cont j)).norm.sub (continuousOn_const.mul hsqrt_cont)).inf
              ((continuousOn_const.mul hsqrt_cont).sub ((hX_cont i).sub (hX_cont j)).norm)
          exact (hgp_c 0 1).inf ((hgp_c 0 2).inf (hgp_c 1 2)))
  have hboot_all : ∀ t ∈ Icc 0 T, 0 ≤ g_boot t := continuity_bootstrap_Icc hg_cont
    (hencode 0 le_rfl (by simpa [add_zero, Real.sqrt_one, mul_one] using h0_strong))
    (fun τ hτ hgood ↦ hencode τ hτ.1
      (hcore τ hτ (fun s hs ↦ hdecode s (hgood s hs)) τ ⟨hτ.1, le_rfl⟩))
  have hstrong_T := hcore T ⟨hT, le_rfl⟩ (fun s hs ↦ hdecode s (hboot_all s hs))
  intro t ht; refine ⟨(hstrong_T t ht).2.2, fun i j hij k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  have hdev_q (p : Fin 3) (k) (hk : k ∈ S p) : ‖y t k - X t p‖ ≤ (c / 4) * Real.sqrt (1 + t) :=
    (hX_dev t ht p k hk).trans <| by
      rw [← mul_assoc]
      have hk_le : K_cc * δ₀ ≤ c / 4 := by
        linarith only [h4Kδ, hc_pos, show c_boot = c / 2 from rfl]
      exact (mul_le_mul_of_nonneg_left (rpow_le_sqrt_of_lt_half ha1 ht.1)
        (mul_nonneg hK_cc_pos.le hδ₀_pos.le)).trans
        (mul_le_mul_of_nonneg_right hk_le (Real.sqrt_nonneg _))
  have htri : ‖X t i - X t j‖ ≤ ‖y t k₁ - X t i‖ + ‖y t k₁ - y t k₂‖ + ‖y t k₂ - X t j‖ := by
    have h1 := norm_add_le ((X t i - y t k₁) + (y t k₁ - y t k₂)) (y t k₂ - X t j)
    have h2 := norm_add_le (X t i - y t k₁) (y t k₁ - y t k₂)
    rw [show (X t i - y t k₁) + (y t k₁ - y t k₂) + (y t k₂ - X t j) = X t i - X t j by ring]
      at h1
    rw [norm_sub_rev (X t i)] at h2; linarith only [h1, h2]
  linarith only [((hstrong_T t ht).2.2 i j hij).1, hdev_q i k₁ hk₁, hdev_q j k₂ hk₂, htri]

end ThreeClusterBootstrap

end Papers.arxiv_2402_07316

end
