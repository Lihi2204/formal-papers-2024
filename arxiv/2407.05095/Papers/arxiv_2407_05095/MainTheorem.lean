module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Weighted cone-volume
   measures of pseudo-cones", arXiv:2407.05095v1, https://arxiv.org/abs/2407.05095v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05095.Realization
public import Papers.arxiv_2407_05095.LocalWeakConvergence
public import Papers.arxiv_2407_05095.NecessaryGrowth

public import Mathlib.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Characterization of Weighted Cone-Volume Measures of $C$-Pseudo-Cones

Formalization of the main existence and characterization theorem (Theorem 2 / `\label{T1.2}`) and
supporting geometric estimates (Lemmas 9 and 10 / `\label{L5.2}` and `\label{L5.3}`) of Rolf
Schneider, *Weighted cone-volume measures of pseudo-cones* (`arXiv:2407.05095`):

- **Lemma 9** (`weightedConeVolumeMeasure_lt_of_pseudoConeDist_eq_one`, `\label{L5.2}`): for
  $K \in ps(C)$ with $b(K) = 1$ and $\omega \in \mathcal{B}(\Omega_{C^\circ})$ with
  $\Delta(\omega) \ge \tau > 0$, there is a uniform constant $c > 0$ depending only on
  $C, \Theta, \tau$ such that $V_K^\Theta(\omega) < c$.
- **Lemma 10** (`nuPreimage_subset_closedBall_div_sin`, `\label{L5.3}`): for any $K \in ps(C)$ and
  $\omega \subseteq \Omega_{C^\circ}$,
  $\nu_K^{-1}(\omega) \subseteq (b(K) / \sin\Delta(\omega)) B^n$.
- **Theorem 2** (`exists_isCPseudoCone_weightedConeVolumeMeasure_eq_iff`, `\label{T1.2}`): a Borel
  measure $\varphi$ on $\Omega_{C^\circ}$ is the $\Theta$-weighted cone-volume measure $V_K^\Theta$
  of some $C$-pseudo-cone $K \in ps(C)$ if and only if $\varphi$ is finite.
- **Concrete non-vacuity and errata witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  see `Papers.«arxiv-2407.05095».Witnesses`.

## Source correspondence

`main.tex` (Sections `\label{sec1}` and `\label{sec5}`):
- `\label{L5.2}`: `weightedConeVolumeMeasure_lt_of_pseudoConeDist_eq_one`.
- `\label{L5.3}`: `nuPreimage_subset_closedBall_div_sin`.
- `\eqref{5.1}`: uniform bounds $c_1 \le b(K_j) \le c_2$ in
  `exists_isCPseudoCone_weightedConeVolumeMeasure_eq_iff`.
- `\label{T1.2}`: `exists_isCPseudoCone_weightedConeVolumeMeasure_eq_iff`.

## Formalization notes

In Lemma 7 (`\label{L3.7}`, `main.tex` lines 389–409), the Portmanteau boundary-nullity condition
$V_{K_0}^\Theta(\partial\omega) = 0$ is tacitly omitted (`README.md#formalization-notes`). In
Section 5, choosing each
exhaustion level $\tilde{r}_i$ so that $(\varphi + V_K^\Theta)(L_{\tilde{r}_i}) = 0$ ensures
$V_K^\Theta(\partial\tilde{\omega}_i) = 0$ so that Lemma 7 applies cleanly.
-/

@[expose] public section
noncomputable section

open Convex Filter MeasureTheory Metric Module Set Topology TauCeti
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2407_05095

section MainTheorem

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ}
    (hc : 0 < c) (hx : x ∈ interior (C : Set E)) : c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Finiteness and explicit upper bound for the $\Theta$-weighted Hausdorff integral over a
bounded cone sector $(C \cap \overline{B}(0, R)) \setminus \{0\}$. -/
private lemma lintegral_cone_closedBall_lt_top (hn1 : 1 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hC_ne : ∃ p ∈ C, p ≠ 0)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in ((C : Set E) ∩ Metric.closedBall (0 : E) R) \ {0},
      ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] < ⊤ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
  obtain ⟨m, M, hm, hmM, hbounds⟩ := hΘ.exists_norm_rpow_bounds hC_ne
  have hM_pos : 0 < M := lt_of_lt_of_le hm hmM
  have hq_nonneg : 0 ≤ q := by
    have h1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn1
    linarith [hΘ.finrank_sub_one_lt]
  have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
  let A : ℕ → Set E := fun k ↦
    {y ∈ (C : Set E) | R * (2 : ℝ) ^ (-(k + 1 : ℝ)) < ‖y‖ ∧ ‖y‖ ≤ R * (2 : ℝ) ^ (-(k : ℝ))}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    C.isClosed.measurableSet.inter
      ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet)
  have hcover : ((C : Set E) ∩ Metric.closedBall (0 : E) R) \ {0} ⊆ ⋃ k : ℕ, A k := by
    rintro y ⟨⟨hyC, hyR⟩, hy0⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hyR
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hratio_pos : 0 < ‖y‖ / R := div_pos hy_pos hR
    have hratio_le : ‖y‖ / R ≤ 1 := (div_le_one hR).mpr hyR
    have hlim : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hex : ∃ k : ℕ, ((1 / 2 : ℝ)) ^ k < ‖y‖ / R := by
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hratio_pos))
      exact ⟨k, hk k le_rfl⟩
    classical
    let k₀ : ℕ := Nat.find hex
    have hk₀_lt : ((1 / 2 : ℝ)) ^ k₀ < ‖y‖ / R := Nat.find_spec hex
    cases hk₀ : k₀ with
    | zero =>
      rw [hk₀, pow_zero] at hk₀_lt
      linarith
    | succ k =>
      have hk_ge : ‖y‖ / R ≤ ((1 / 2 : ℝ)) ^ k := by
        by_contra hlt
        push Not at hlt
        have hmin := Nat.find_min' hex hlt
        omega
      refine Set.mem_iUnion.mpr ⟨k, hyC, ?_, ?_⟩
      · have hk1_lt : ((1 / 2 : ℝ)) ^ (k + 1) < ‖y‖ / R := hk₀ ▸ hk₀_lt
        have h1 : R * ((1 / 2 : ℝ)) ^ (k + 1) < ‖y‖ := by
          simpa [mul_comm] using (lt_div_iff₀ hR).mp hk1_lt
        have hpow : ((1 / 2 : ℝ)) ^ (k + 1) = (2 : ℝ) ^ (-(k + 1 : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_neg (by norm_num)]
          push_cast; ring_nf
        rwa [hpow] at h1
      · have h2 : ‖y‖ ≤ R * ((1 / 2 : ℝ)) ^ k := (div_le_iff₀' hR).mp hk_ge
        have hpow : ((1 / 2 : ℝ)) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg (by norm_num)]
        rwa [hpow] at h2
  set B₁ : ℝ≥0∞ := μHE[Module.finrank ℝ E] (Metric.closedBall (0 : E) 1)
  have hB₁_lt : B₁ < ⊤ := measure_closedBall_lt_top
  set C₀ : ℝ≥0∞ :=
    ENNReal.ofReal (M * R ^ ((Module.finrank ℝ E : ℝ) - q) * (2 : ℝ) ^ q) * B₁
  have hC₀_lt : C₀ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₁_lt
  set r_geom : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) - q)))
  have hr_geom_lt : r_geom < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hnq_pos)
  have hterm : ∀ k : ℕ,
      ∫⁻ y in A k, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] ≤ C₀ * r_geom ^ k := by
    intro k
    set rk : ℝ := R * (2 : ℝ) ^ (-(k : ℝ))
    set rk1 : ℝ := R * (2 : ℝ) ^ (-(k + 1 : ℝ))
    have hrk_pos : 0 < rk := mul_pos hR (Real.rpow_pos_of_pos (by norm_num) _)
    have hrk1_pos : 0 < rk1 := mul_pos hR (Real.rpow_pos_of_pos (by norm_num) _)
    have hsub_ball : A k ⊆ Metric.closedBall (0 : E) rk := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hy.2.2
    have hpt : ∀ y ∈ A k,
        ENNReal.ofReal (Θ y) ≤ ENNReal.ofReal (M * rk1 ^ (-q)) := by
      intro y hy
      have hy0 : y ≠ 0 := fun h0 ↦ by
        have hpos : 0 < ‖y‖ := lt_trans hrk1_pos hy.2.1
        simp [h0] at hpos
      refine ENNReal.ofReal_le_ofReal ((hbounds y ⟨hy.1, hy0⟩).2.trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
      exact Real.rpow_le_rpow_of_nonpos hrk1_pos hy.2.1.le (neg_nonpos.mpr hq_nonneg)
    have hball_meas : μHE[Module.finrank ℝ E] (Metric.closedBall (0 : E) rk) =
        ENNReal.ofReal (rk ^ Module.finrank ℝ E) * B₁ := by
      have hsmul : rk • Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) rk := by
        ext z
        simp only [Set.mem_smul_set, Metric.mem_closedBall, dist_zero_right]
        refine ⟨?_, fun hz ↦ ⟨rk⁻¹ • z, ?_, smul_inv_smul₀ hrk_pos.ne' z⟩⟩
        · rintro ⟨w, hw, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg hrk_pos.le]
          simpa using mul_le_mul_of_nonneg_left hw hrk_pos.le
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrk_pos.le)]
          exact (inv_mul_le_iff₀ hrk_pos).mpr (by simpa using hz)
      rw [← hsmul, Measure.addHaar_smul μHE[Module.finrank ℝ E] rk (Metric.closedBall (0 : E) 1),
        abs_of_pos (pow_pos hrk_pos _)]
    calc ∫⁻ y in A k, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E]
        ≤ ∫⁻ _ in A k, ENNReal.ofReal (M * rk1 ^ (-q)) ∂μHE[Module.finrank ℝ E] :=
          setLIntegral_mono' (hA_meas k) hpt
      _ = ENNReal.ofReal (M * rk1 ^ (-q)) * μHE[Module.finrank ℝ E] (A k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (M * rk1 ^ (-q)) *
            μHE[Module.finrank ℝ E] (Metric.closedBall (0 : E) rk) :=
          mul_le_mul_right (measure_mono hsub_ball) _
      _ = ENNReal.ofReal (M * rk1 ^ (-q) * rk ^ Module.finrank ℝ E) * B₁ := by
          rw [hball_meas, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hM_pos.le (Real.rpow_nonneg hrk1_pos.le _))]
      _ = C₀ * r_geom ^ k := by
          have hreal : M * rk1 ^ (-q) * rk ^ Module.finrank ℝ E =
              (M * R ^ ((Module.finrank ℝ E : ℝ) - q) * (2 : ℝ) ^ q) *
                ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) - q))) ^ k := by
            dsimp [rk, rk1]
            rw [Real.mul_rpow hR.le (Real.rpow_nonneg (by norm_num) _),
              mul_pow, ← Real.rpow_natCast R (Module.finrank ℝ E),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ))) (Module.finrank ℝ E),
              ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) - q))) k,
              ← Real.rpow_mul (by norm_num)]
            have hR_split : R ^ ((Module.finrank ℝ E : ℝ) - q) =
                R ^ (-q) * R ^ (Module.finrank ℝ E : ℝ) := by
              rw [← Real.rpow_add hR]; congr 1; ring
            have h2_split : (2 : ℝ) ^ (-(k + 1 : ℝ) * -q) *
                (2 : ℝ) ^ (-(k : ℝ) * (Module.finrank ℝ E : ℝ)) =
                (2 : ℝ) ^ q * (2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) - q) * (k : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; ring
            calc M * (R ^ (-q) * (2 : ℝ) ^ (-(k + 1 : ℝ) * -q)) *
                  (R ^ (Module.finrank ℝ E : ℝ) * (2 : ℝ) ^ (-(k : ℝ) * (Module.finrank ℝ E : ℝ)))
                = M * (R ^ (-q) * R ^ (Module.finrank ℝ E : ℝ)) *
                    ((2 : ℝ) ^ (-(k + 1 : ℝ) * -q) *
                      (2 : ℝ) ^ (-(k : ℝ) * (Module.finrank ℝ E : ℝ))) := by ring
              _ = M * R ^ ((Module.finrank ℝ E : ℝ) - q) *
                    ((2 : ℝ) ^ q * (2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) - q) * (k : ℝ))) := by
                  rw [← hR_split, h2_split]
              _ = (M * R ^ ((Module.finrank ℝ E : ℝ) - q) * (2 : ℝ) ^ q) *
                    (2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) - q) * (k : ℝ)) := by ring
          rw [hreal, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
          dsimp [C₀, r_geom]; ring
  calc ∫⁻ y in ((C : Set E) ∩ Metric.closedBall (0 : E) R) \ {0},
        ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E]
      ≤ ∫⁻ y in ⋃ k : ℕ, A k, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] :=
        lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, C₀ * r_geom ^ k := tsum_le_tsum hterm
    _ = C₀ * ∑' k : ℕ, r_geom ^ k := ENNReal.tsum_mul_left
    _ < ⊤ := by
        rw [ENNReal.tsum_geometric]
        exact ENNReal.mul_lt_top hC₀_lt
          (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_geom_lt))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Lemma 10 (`\label{L5.3}`)**: for every $C$-pseudo-cone $K \in ps(C)$ and every subset
$\omega \subseteq \Omega_{C^\circ}$ with $\Delta(\omega) > 0$, the inverse spherical image
$\nu_K^{-1}(\omega)$ is contained in the closed ball of radius $b(K) / \sin \Delta(\omega)$
centered at the origin. -/
theorem nuPreimage_subset_closedBall_div_sin
    (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {K : Set E} (hK : IsCPseudoCone C K)
    {ω : Set (omegaDualCone C)}
    (hω_pos : 0 < sphericalBoundaryDist C (coeDualSet C ω)) :
    nuPreimage C K (coeDualSet C ω) ⊆
      Metric.closedBall (0 : E)
        (pseudoConeDist K / Real.sin (sphericalBoundaryDist C (coeDualSet C ω))) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨hx_sm, _, ⟨u, huω, rfl⟩, hnu⟩ := (mem_nuPreimage).mp hx
  have hxK : x ∈ K := hK.isClosed.frontier_subset hx_sm.1.1.1
  have hxC : x ∈ (C : Set E) := hK.subset hxK
  have hx0 : x ≠ 0 := fun h0 ↦ hK.zero_notMem (h0 ▸ hxK)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hω_ne : (coeDualSet C ω).Nonempty := ⟨u.1, ⟨u, huω, rfl⟩⟩
  have hΔ_lt : sphericalBoundaryDist C (coeDualSet C ω) < Real.pi / 2 :=
    sphericalBoundaryDist_lt_half_pi hn hsal hint hω_ne (coeDualSet_subset_omegaDualCone C ω)
  have hsin_pos : 0 < Real.sin (sphericalBoundaryDist C (coeDualSet C ω)) :=
    Real.sin_pos_of_pos_of_lt_pi hω_pos (by linarith [Real.pi_pos])
  obtain ⟨z, hzK, hznorm⟩ := hK.isPseudoCone.exists_norm_eq_pseudoConeDist
  have hzx : ⟪z, u.1.1⟫ ≤ ⟪x, u.1.1⟫ := by
    have h1 := hnu.2.2 z hzK
    rw [inner_sub_left] at h1
    linarith
  have hneg_xu : -⟪x, u.1.1⟫ ≤ pseudoConeDist K := by
    calc -⟪x, u.1.1⟫ ≤ -⟪z, u.1.1⟫ := neg_le_neg hzx
      _ ≤ |⟪z, u.1.1⟫| := neg_le_abs _
      _ ≤ ‖z‖ * ‖u.1.1‖ := abs_real_inner_le_norm z u.1.1
      _ = pseudoConeDist K := by rw [hznorm.1, norm_eq_of_mem_sphere u.1, mul_one]
  let w : E := ‖x‖⁻¹ • x
  have hwC : w ∈ (C : Set E) := C.smul_mem hxC (inv_nonneg.mpr hx_pos.le)
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have hsin_le : Real.sin (sphericalBoundaryDist C (coeDualSet C ω)) ≤ -⟪w, u.1.1⟫ :=
    sin_sphericalBoundaryDist_le_neg_inner (coeDualSet_subset_omegaDualCone C ω)
      ⟨u, huω, rfl⟩ hwC hw_norm
  have hwu : -⟪w, u.1.1⟫ ≤ ‖x‖⁻¹ * pseudoConeDist K := by
    dsimp [w]; rw [real_inner_smul_left, ← mul_neg]
    exact mul_le_mul_of_nonneg_left hneg_xu (inv_nonneg.mpr hx_pos.le)
  have hmul : Real.sin (sphericalBoundaryDist C (coeDualSet C ω)) * ‖x‖ ≤ pseudoConeDist K := by
    have h1 := (le_inv_mul_iff₀ hx_pos).mp (hsin_le.trans hwu)
    simpa [mul_comm] using h1
  exact (le_div_iff₀' hsin_pos).mpr hmul

/-- **Lemma 9 (`\label{L5.2}`)**: let $\tau > 0$. Then there exists a constant $c > 0$, depending
only on $C, \Theta, \tau$, such that for every Borel set $\omega \in \mathcal{B}(\Omega_{C^\circ})$
with $\Delta(\omega) \ge \tau$ and every $K \in ps(C)$ with $b(K) = 1$, $V_K^\Theta(\omega) < c$. -/
theorem weightedConeVolumeMeasure_lt_of_pseudoConeDist_eq_one
    (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    {τ : ℝ} (hτ_pos : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ω : Set (omegaDualCone C)}, MeasurableSet ω →
      τ ≤ sphericalBoundaryDist C (coeDualSet C ω) →
      ∀ {K : Set E}, IsCPseudoCone C K → pseudoConeDist K = 1 →
        weightedConeVolumeMeasure C K Θ ω < ENNReal.ofReal c := by
  have hn1 : 1 ≤ Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
  obtain ⟨v_ax, hv_ax_norm, hv_ax_int, _⟩ :=
    exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  have hC_ne : ∃ p ∈ C, p ≠ 0 :=
    ⟨v_ax, interior_subset hv_ax_int, fun h0 ↦ by simp [h0] at hv_ax_norm⟩
  set τ₀ : ℝ := min τ (Real.pi / 4)
  have hτ₀_pos : 0 < τ₀ := lt_min hτ_pos (by positivity)
  have hτ₀_lt : τ₀ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hsin₀_pos : 0 < Real.sin τ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hτ₀_pos (by linarith [Real.pi_pos])
  set R : ℝ := 1 / Real.sin τ₀
  have hR_pos : 0 < R := one_div_pos.mpr hsin₀_pos
  have hint_lt : ∫⁻ y in ((C : Set E) ∩ Metric.closedBall (0 : E) R) \ {0},
      ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] < ⊤ :=
    lintegral_cone_closedBall_lt_top hn1 hC_ne hΘ hR_pos
  set I_val : ℝ := (∫⁻ y in ((C : Set E) ∩ Metric.closedBall (0 : E) R) \ {0},
    ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E]).toReal
  refine ⟨I_val + 1, by positivity, fun {ω} hω_meas hτ_le {K} hK hbK ↦ ?_⟩
  rcases ω.eq_empty_or_nonempty with rfl | hω_ne
  · simp [ENNReal.ofReal_pos.mpr (by positivity : 0 < I_val + 1)]
  have hω_sub_ne : (coeDualSet C ω).Nonempty := hω_ne.image _
  have hΔ_le : sphericalBoundaryDist C (coeDualSet C ω) ≤ Real.pi / 2 :=
    (sphericalBoundaryDist_lt_half_pi hn hsal hint hω_sub_ne
      (coeDualSet_subset_omegaDualCone C ω)).le
  have hsin_le : Real.sin τ₀ ≤ Real.sin (sphericalBoundaryDist C (coeDualSet C ω)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      ((neg_nonpos_of_nonneg (by positivity)).trans hτ₀_pos.le)
      hΔ_le
      ((min_le_left _ _).trans hτ_le)
  have hdiv_le : pseudoConeDist K / Real.sin (sphericalBoundaryDist C (coeDualSet C ω)) ≤ R := by
    rw [hbK]
    exact one_div_le_one_div_of_le hsin₀_pos hsin_le
  have hnu_sub : nuPreimage C K (coeDualSet C ω) ⊆ Metric.closedBall (0 : E) R :=
    (nuPreimage_subset_closedBall_div_sin hn hsal hint hK (lt_of_lt_of_le hτ_pos hτ_le)).trans
      (Metric.closedBall_subset_closedBall hdiv_le)
  have hstar_sub : coneStarSet C K (coeDualSet C ω) \ {(0 : E)} ⊆
      ((C : Set E) ∩ Metric.closedBall (0 : E) R) \ {0} := by
    rintro y ⟨hy_star, hy0⟩
    obtain ⟨x, hx_nu, a, b, ha0, hb0, hab, hcomb⟩ := mem_coneStarSet.mp hy_star
    simp only [smul_zero, zero_add] at hcomb
    have hb1 : b ≤ 1 := by linarith
    have hxK : x ∈ K := hK.isClosed.frontier_subset hx_nu.1.1.1.1
    refine ⟨⟨?_, ?_⟩, hy0⟩
    · rw [← hcomb]
      exact C.smul_mem (hK.subset hxK) hb0
    · have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hnu_sub hx_nu
      rw [← hcomb, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hb0]
      calc b * ‖x‖ ≤ 1 * R := mul_le_mul hb1 hxR (norm_nonneg x) zero_le_one
        _ = R := one_mul R
  have hae_diff0 : coneStarSet C K (coeDualSet C ω) =ᵐ[μHE[Module.finrank ℝ E]]
      coneStarSet C K (coeDualSet C ω) \ {(0 : E)} := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun _ hx ↦ by_contra fun h0 ↦ hx.2 ⟨hx.1, h0⟩)
      (measure_singleton (0 : E)), by simp⟩
  rw [weightedConeVolumeMeasure_apply hn1 hint hK Θ hω_meas, setLIntegral_congr hae_diff0]
  calc ∫⁻ y in coneStarSet C K (coeDualSet C ω) \ {(0 : E)},
        ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E]
      ≤ ∫⁻ y in ((C : Set E) ∩ Metric.closedBall (0 : E) R) \ {0},
          ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] :=
        lintegral_mono_set hstar_sub
    _ = ENNReal.ofReal I_val := (ENNReal.ofReal_toReal hint_lt.ne).symm
    _ < ENNReal.ofReal (I_val + 1) :=
        ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)

/-- Abstract scaling identity for `c₂⁻¹ • S` when `S ⊆ C \ {0}` and `Θ` is homogeneous of
degree `-q`. -/
private lemma lintegral_smul_cone_subset_eq
    (hn1 : 1 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E}
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    {S : Set E} (hnull_S : NullMeasurableSet S μHE[Module.finrank ℝ E])
    (hS_cone : S ⊆ (C : Set E) \ {0})
    {c₂ : ℝ} (hc₂_pos : 0 < c₂) :
    ∫⁻ y in c₂⁻¹ • S, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] =
      ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ) - q))) *
        ∫⁻ z in S, ENNReal.ofReal (Θ z) ∂μHE[Module.finrank ℝ E] := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
  have hc₂_inv_pos : 0 < c₂⁻¹ := inv_pos.mpr hc₂_pos
  have hsmul_meas : MeasurableEmbedding (fun y : E ↦ c₂⁻¹ • y) :=
    (Homeomorph.smulOfNeZero c₂⁻¹ hc₂_inv_pos.ne').toMeasurableEquiv.measurableEmbedding
  have hmap : Measure.map (fun y : E ↦ c₂⁻¹ • y) μHE[Module.finrank ℝ E] =
      ENNReal.ofReal (c₂ ^ Module.finrank ℝ E) • μHE[Module.finrank ℝ E] := by
    ext A hA
    rw [hsmul_meas.map_apply, smul_apply, smul_eq_mul]
    have hpre : (fun y : E ↦ c₂⁻¹ • y) ⁻¹' A = c₂ • A := by
      ext z; simp only [Set.mem_preimage, Set.mem_smul_set]
      exact ⟨fun hz ↦ ⟨c₂⁻¹ • z, hz, smul_inv_smul₀ hc₂_pos.ne' z⟩,
        fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz, inv_smul_smul₀ hc₂_pos.ne']; exact hw⟩
    rw [hpre, Measure.addHaar_smul μHE[Module.finrank ℝ E] c₂ A,
      abs_of_pos (pow_pos hc₂_pos _)]
  have hpre_S : (fun y : E ↦ c₂⁻¹ • y) ⁻¹' (c₂⁻¹ • S) = S := by
    ext z; simp only [Set.mem_preimage, Set.mem_smul_set]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by
        have := smul_right_injective E hc₂_inv_pos.ne' hwz; rwa [← this],
      fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hqmp : MeasureTheory.QuasiMeasurePreserving (fun z : E ↦ c₂ • z)
      μHE[Module.finrank ℝ E] μHE[Module.finrank ℝ E] := by
    refine ⟨(Homeomorph.smulOfNeZero c₂ hc₂_pos.ne').measurable.aemeasurable, ?_⟩
    have hsmul_meas₂ : MeasurableEmbedding (fun z : E ↦ c₂ • z) :=
      (Homeomorph.smulOfNeZero c₂ hc₂_pos.ne').toMeasurableEquiv.measurableEmbedding
    have hmap₂ : Measure.map (fun z : E ↦ c₂ • z) μHE[Module.finrank ℝ E] =
        ENNReal.ofReal (c₂⁻¹ ^ Module.finrank ℝ E) • μHE[Module.finrank ℝ E] := by
      ext A hA
      rw [hsmul_meas₂.map_apply, smul_apply, smul_eq_mul]
      have hpre₂ : (fun z : E ↦ c₂ • z) ⁻¹' A = c₂⁻¹ • A := by
        ext w; simp only [Set.mem_preimage, Set.mem_smul_set]
        exact ⟨fun hw ↦ ⟨c₂ • w, hw, inv_smul_smul₀ hc₂_pos.ne' w⟩,
          fun ⟨y, hy, hyw⟩ ↦ by rw [← hyw, smul_inv_smul₀ hc₂_pos.ne']; exact hy⟩
      rw [hpre₂, Measure.addHaar_smul μHE[Module.finrank ℝ E] c₂⁻¹ A,
        abs_of_pos (pow_pos hc₂_inv_pos _)]
    rw [hmap₂]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hnull_cS : NullMeasurableSet (c₂⁻¹ • S) μHE[Module.finrank ℝ E] := by
    have heq : c₂⁻¹ • S = (fun z : E ↦ c₂ • z) ⁻¹' S := by
      ext y; simp only [Set.mem_smul_set, Set.mem_preimage]
      exact ⟨fun ⟨w, hw, hwy⟩ ↦ by rw [← hwy, smul_inv_smul₀ hc₂_pos.ne']; exact hw,
        fun hy ↦ ⟨c₂ • y, hy, inv_smul_smul₀ hc₂_pos.ne' y⟩⟩
    rw [heq]
    exact hnull_S.preimage hqmp
  have hres_map : Measure.map (fun y : E ↦ c₂⁻¹ • y) (μHE[Module.finrank ℝ E].restrict S) =
      (Measure.map (fun y : E ↦ c₂⁻¹ • y) μHE[Module.finrank ℝ E]).restrict (c₂⁻¹ • S) := by
    ext A hA
    rw [hsmul_meas.map_apply, Measure.restrict_apply hA, hsmul_meas.map_apply,
      Measure.restrict_apply (hsmul_meas.measurable hA), Set.preimage_inter, hpre_S]
  have haem : AEMeasurable (fun y : E ↦ ENNReal.ofReal (Θ y))
      (Measure.map (fun y : E ↦ c₂⁻¹ • y) (μHE[Module.finrank ℝ E].restrict S)) := by
    rw [hres_map]
    exact (hΘ.continuousOn.aemeasurable
      (C.isClosed.measurableSet.diff (measurableSet_singleton 0))).ennreal_ofReal.mono_measure
      (Measure.restrict_mono_set _ (Set.smul_set_mono hS_cone |>.trans (by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨C.smul_mem hw.1 hc₂_inv_pos.le, smul_ne_zero hc₂_inv_pos.ne' hw.2⟩)))
  have hmap_lint : ∫⁻ z in S, ENNReal.ofReal (Θ (c₂⁻¹ • z)) ∂μHE[Module.finrank ℝ E] =
      ∫⁻ y in c₂⁻¹ • S, ENNReal.ofReal (Θ y)
        ∂(Measure.map (fun y : E ↦ c₂⁻¹ • y) μHE[Module.finrank ℝ E]) := by
    rw [← hres_map, lintegral_map' haem hsmul_meas.measurable.aemeasurable]
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at hmap_lint
  have hpt_eq : EqOn (fun z : E ↦ ENNReal.ofReal (Θ (c₂⁻¹ • z)))
      (fun z : E ↦ ENNReal.ofReal (c₂ ^ q) * ENNReal.ofReal (Θ z)) S := by
    intro z hz
    dsimp only
    rw [hΘ.smul_pos (hS_cone hz) hc₂_inv_pos, Real.inv_rpow hc₂_pos.le, Real.rpow_neg hc₂_pos.le,
      inv_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hc₂_pos.le _)]
  rw [setLIntegral_congr_fun₀ hnull_S hpt_eq,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmap_lint
  have hmul_pow : ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ)))) *
      (ENNReal.ofReal (c₂ ^ Module.finrank ℝ E) *
        ∫⁻ y in c₂⁻¹ • S, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E]) =
      ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ)))) *
        (ENNReal.ofReal (c₂ ^ q) *
          ∫⁻ z in S, ENNReal.ofReal (Θ z) ∂μHE[Module.finrank ℝ E]) :=
    congrArg (fun x ↦ ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ)))) * x) hmap_lint.symm
  have h1_lhs : ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ)))) *
      ENNReal.ofReal (c₂ ^ Module.finrank ℝ E) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc₂_pos.le _),
      ← Real.rpow_natCast c₂ (Module.finrank ℝ E), ← Real.rpow_add hc₂_pos]
    simp
  have h1_rhs : ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ)))) *
      ENNReal.ofReal (c₂ ^ q) =
      ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ) - q))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc₂_pos.le _), ← Real.rpow_add hc₂_pos]
    congr 2; ring
  rw [← mul_assoc, h1_lhs, one_mul, ← mul_assoc, h1_rhs] at hmul_pow
  exact hmul_pow

/-- Scaling identity for `c₂⁻¹ • (coneStarSet C K (omegaDualCone C) \ {0})` under a `-q`-homogeneous
weight density `Θ`. -/
private lemma lintegral_smul_coneStarSet_eq
    (hn1 : 1 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    {K : Set E} (hK_pc : IsCPseudoCone C K)
    {c₂ : ℝ} (hc₂_pos : 0 < c₂) :
    ∫⁻ y in c₂⁻¹ • (coneStarSet C K (omegaDualCone C) \ {(0 : E)}),
        ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] =
      ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ) - q))) *
        weightedConeVolumeMeasure C K Θ Set.univ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
  have huniv_meas : MeasurableSet (Set.univ : Set (omegaDualCone C)) := MeasurableSet.univ
  have hcoe_univ : coeDualSet C (Set.univ : Set (omegaDualCone C)) = omegaDualCone C := by
    ext u; simp [coeDualSet_def]
  have hstar_eq : coneStarSet C K (coeDualSet C (Set.univ : Set (omegaDualCone C))) =
      coneStarSet C K (omegaDualCone C) :=
    congrArg (coneStarSet C K) hcoe_univ
  have hae_diff0 : coneStarSet C K (omegaDualCone C) =ᵐ[μHE[Module.finrank ℝ E]]
      coneStarSet C K (omegaDualCone C) \ {(0 : E)} := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun _ hx ↦ by_contra fun h0 ↦ hx.2 ⟨hx.1, h0⟩)
      (measure_singleton (0 : E)), by simp⟩
  rw [weightedConeVolumeMeasure_apply hn1 hint hK_pc Θ huniv_meas, hstar_eq,
    setLIntegral_congr hae_diff0]
  have hnull_S : NullMeasurableSet (coneStarSet C K (omegaDualCone C) \ {(0 : E)})
      μHE[Module.finrank ℝ E] := by
    have h0 := nullMeasurableSet_coneStarSet_diff_zero hn1 hint hK_pc huniv_meas
    rwa [hstar_eq] at h0
  have hS_cone : coneStarSet C K (omegaDualCone C) \ {(0 : E)} ⊆ (C : Set E) \ {0} := by
    intro z hz
    refine ⟨?_, hz.2⟩
    obtain ⟨x, hx_nu, a, b, _, hb0, _, hcomb⟩ := mem_coneStarSet.mp hz.1
    simp only [smul_zero, zero_add] at hcomb
    rw [← hcomb]
    exact C.smul_mem (hK_pc.subset (hK_pc.isClosed.frontier_subset hx_nu.1.1.1.1)) hb0
  exact lintegral_smul_cone_subset_eq hn1 hΘ hnull_S hS_cone hc₂_pos

/-- Auxiliary upper bound for Theorem 2: if $c_2 < b(K)$, then
$\int_{C \cap B^n \setminus \{o\}} \Theta \, d\mathcal{H}^n \le
c_2^{-(n-q)} V_K^\Theta(\Omega_{C^\circ})$. -/
private lemma lintegral_unitCap_le_weightedConeVolumeMeasure_univ
    (hn1 : 1 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty)
    {v_ax : E} (hv_ax_norm : ‖v_ax‖ = 1)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    {ω : Set (Metric.sphere (0 : E) 1)} (hω_cpt : IsCompact ω) (hω_sub : ω ⊆ omegaDualCone C)
    {K : Set E} (hK_det : IsCDetermined C ω K)
    {c₂ : ℝ} (hc₂_pos : 0 < c₂) (hgt : c₂ < pseudoConeDist K) :
    ∫⁻ y in ((C : Set E) ∩ Metric.closedBall (0 : E) 1) \ {(0 : E)},
        ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] ≤
      ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ) - q))) *
        weightedConeVolumeMeasure C K Θ Set.univ := by
  classical
  have hK_pc := hK_det.isCPseudoCone
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
  have hc₂_inv_pos : 0 < c₂⁻¹ := inv_pos.mpr hc₂_pos
  let B_unit : Set E := ((C : Set E) ∩ Metric.closedBall (0 : E) 1) \ {(0 : E)}
  obtain ⟨B_sing, hB_sing_sub, hB_sing_meas, hB_sing_zero⟩ :=
    exists_measurable_superset_of_null (toSphere_singularRadialDirs_eq_zero hK_pc)
  let dir : E → Metric.sphere (0 : E) 1 := fun y ↦
    if hy0 : y ≠ 0 then unitVec hy0 else ⟨v_ax, mem_sphere_zero_iff_norm.mpr hv_ax_norm⟩
  have hdir_meas : Measurable dir := by
    let f₀ : ({(0 : E)}ᶜ : Set E) → Metric.sphere (0 : E) 1 :=
      Set.codRestrict (fun y : ({(0 : E)}ᶜ : Set E) ↦ ‖y.1‖⁻¹ • y.1) (Metric.sphere (0 : E) 1)
        fun y ↦ mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)])
    have hf₀ : Continuous f₀ :=
      (((continuous_norm.comp continuous_subtype_val).inv₀
        fun y ↦ norm_ne_zero_iff.mpr y.2).smul continuous_subtype_val).codRestrict _
    intro t ht
    have hpre : dir ⁻¹' t = (if dir 0 ∈ t then {(0 : E)} else ∅) ∪
        Subtype.val '' (f₀ ⁻¹' t) := by
      ext y
      by_cases hy0 : y = 0
      · subst hy0; simp [dir]
      · simp only [Set.mem_preimage, dir, dite_eq_left hy0, Set.mem_union,
          Set.mem_image, Subtype.exists]
        refine ⟨fun h ↦ Or.inr ⟨y, hy0, h, rfl⟩, ?_⟩
        rintro (h | ⟨z, hz0, hzt, rfl⟩)
        · simp [hy0] at h
        · exact hzt
    rw [hpre]
    refine MeasurableSet.union (by split_ifs <;> simp) ?_
    exact (MeasurableEmbedding.subtype_coe
      (measurableSet_singleton (0 : E)).compl).measurableSet_image.mpr (hf₀.measurable ht)
  let NB : Set E := {(0 : E)}ᶜ ∩ dir ⁻¹' B_sing
  have hNB_meas : MeasurableSet NB :=
    (measurableSet_singleton (0 : E)).compl.inter (hdir_meas hB_sing_meas)
  let E_null : Set E := frontier (C : Set E) ∪ NB
  have hEnull_zero : μHE[Module.finrank ℝ E] E_null = 0 := by
    refine measure_union_null (Convex.addHaar_frontier μHE[Module.finrank ℝ E] C.convex) ?_
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume, ← lintegral_indicator_one hNB_meas,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (measurable_one.indicator hNB_meas)]
    have hB_ae : ∀ᵐ u ∂(volume : Measure E).toSphere, u ∉ B_sing := by
      rw [ae_iff]; simpa using hB_sing_zero
    have h0 : (fun u : Metric.sphere (0 : E) 1 ↦
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          NB.indicator 1 (r • u.1)) =ᵐ[(volume : Measure E).toSphere] 0 := by
      filter_upwards [hB_ae] with u huB
      refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
      have hnot : (r • u.1) ∉ NB := by
        rintro ⟨hr0, hrdir⟩
        have hr0' : r • u.1 ≠ 0 := hr0
        have hu_eq : dir (r • u.1) = u := by
          dsimp [dir]; rw [dite_eq_left hr0']; apply Subtype.ext
          rw [coe_unitVec, norm_smul, Real.norm_of_nonneg (le_of_lt hr),
            norm_eq_of_mem_sphere u, mul_one, inv_smul_smul₀ (ne_of_gt hr)]
        exact huB (hu_eq ▸ hrdir)
      simp [Set.indicator_of_notMem hnot]
    rw [lintegral_congr_ae h0]; simp
  let S_star : Set E := coneStarSet C K (omegaDualCone C) \ {(0 : E)}
  have hsub_ae : B_unit \ E_null ⊆ c₂⁻¹ • S_star := by
    rintro y ⟨⟨⟨hyC, hy_norm⟩, hy0⟩, hy_not_null⟩
    have hy0' : y ≠ 0 := hy0
    rw [Metric.mem_closedBall, dist_zero_right] at hy_norm
    have hy_not_fr : y ∉ frontier (C : Set E) := fun hfr ↦ hy_not_null (Or.inl hfr)
    have hy_int : y ∈ interior (C : Set E) := by
      have hy_cl : y ∈ closure (C : Set E) := subset_closure hyC
      rw [closure_eq_interior_union_frontier] at hy_cl
      rcases hy_cl with hy_i | hy_f
      · exact hy_i
      · exact False.elim (hy_not_fr hy_f)
    have hcy0 : c₂ • y ≠ 0 := smul_ne_zero hc₂_pos.ne' hy0'
    have hcy_int : c₂ • y ∈ interior (C : Set E) := smul_mem_interior_cone hc₂_pos hy_int
    have hdir_eq : unitVec hcy0 = unitVec hy0' := by
      apply Subtype.ext
      rw [coe_unitVec, coe_unitVec, norm_smul, Real.norm_of_nonneg hc₂_pos.le, mul_inv,
        mul_smul, smul_comm c₂⁻¹ ‖y‖⁻¹, inv_smul_smul₀ hc₂_pos.ne']
    have hcy_om : unitVec hcy0 ∈ omegaCone C := by
      rw [mem_omegaCone, coe_unitVec]
      exact smul_mem_interior_cone (inv_pos.mpr (norm_pos_iff.mpr hcy0)) hcy_int
    have hcy_notK : c₂ • y ∉ K := fun hmem ↦ by
      have hle : pseudoConeDist K ≤ ‖c₂ • y‖ := pseudoConeDist_le_norm hmem
      rw [norm_smul, Real.norm_of_nonneg hc₂_pos.le] at hle
      have hmul : c₂ * ‖y‖ ≤ c₂ * 1 := mul_le_mul_of_nonneg_left hy_norm hc₂_pos.le
      linarith
    have hcy_rad : ‖c₂ • y‖ ≤ pseudoRadialFun K (unitVec hcy0).1 := by
      by_contra hrad_gt
      push Not at hrad_gt
      have hv_dom : (unitVec hcy0).1 ∈ radialConeDomain C K :=
        interior_cone_subset_radialConeDomain hK_pc hcy_om
      have hmemK : ‖c₂ • y‖ • (unitVec hcy0).1 ∈ K :=
        (smul_mem_iff_pseudoRadialFun_le hK_pc.isPseudoCone hv_dom
          (norm_pos_iff.mpr hcy0)).mpr hrad_gt.le
      rw [norm_smul_unitVec hcy0] at hmemK
      exact hcy_notK hmemK
    have hnot_sing_dir : unitVec hcy0 ∉ singularRadialDirs K := by
      intro hsing
      apply hy_not_null
      refine Or.inr ⟨hy0, ?_⟩
      have hd0 : dir y = unitVec hy0' := dite_eq_left hy0'
      change dir y ∈ B_sing
      rw [hd0, ← hdir_eq]
      exact hB_sing_sub hsing
    have hnot_sing_pt : pseudoRadialMap K (unitVec hcy0) ∉ singularBoundary K :=
      hnot_sing_dir
    have hα_om : radialGaussMapPC K (unitVec hcy0) ∈ omegaDualCone C :=
      hω_sub (radialGaussMapPC_mem_of_isCDetermined hω_cpt hω_sub hK_det hcy_om hnot_sing_pt)
    have hcy_star : c₂ • y ∈ S_star :=
      ⟨(mem_coneStarSet_iff_radial hK_pc Set.Subset.rfl hcy0).mpr
        ⟨hcy_om, hcy_rad, hnot_sing_pt, hα_om⟩, hcy0⟩
    exact ⟨c₂ • y, hcy_star, inv_smul_smul₀ hc₂_pos.ne' y⟩
  have hlint_le : ∫⁻ y in B_unit, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] ≤
      ∫⁻ y in c₂⁻¹ • S_star, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] := by
    have h1 : ∫⁻ y in B_unit, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] =
        ∫⁻ y in B_unit \ E_null, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] := by
      refine setLIntegral_congr ?_
      rw [MeasureTheory.ae_eq_set]
      refine ⟨measure_mono_null (fun x hx ↦ by_contra fun hnot ↦ hx.2 ⟨hx.1, hnot⟩) hEnull_zero,
        measure_mono_null (fun x hx ↦ False.elim (hx.2 hx.1.1)) measure_empty⟩
    rw [h1]
    exact lintegral_mono_set hsub_ae
  exact hlint_le.trans_eq (lintegral_smul_coneStarSet_eq hn1 hint hΘ hK_pc hc₂_pos)

/-- **Theorem 2 (`\label{T1.2}`)**: let $C \subset \mathbb{R}^n$ ($n \ge 2$) be a salient closed
convex cone with nonempty interior and let $\Theta : C \setminus \{o\} \to (0, \infty)$ be a
continuous weight density homogeneous of degree $-q$ with $n - 1 < q < n$. A Borel measure
$\varphi$ on $\Omega_{C^\circ}$ is the $\Theta$-weighted cone-volume measure $V_K^\Theta$ of
some $C$-pseudo-cone $K \in ps(C)$ if and only if $\varphi$ is finite. -/
theorem exists_isCPseudoCone_weightedConeVolumeMeasure_eq_iff
    (hn : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ)
    (φ : Measure (omegaDualCone C)) :
    (∃ K : Set E, IsCPseudoCone C K ∧ weightedConeVolumeMeasure C K Θ = φ) ↔
      IsFiniteMeasure φ := by
  constructor
  · rintro ⟨K, hK, rfl⟩
    exact isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK hΘ
  · intro hφ_fin
    have hn1 : 1 ≤ Module.finrank ℝ E := by omega
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hn1
    have hnq_pos : 0 < (Module.finrank ℝ E : ℝ) - q := sub_pos.mpr hΘ.lt_finrank
    -- Case 1: φ = 0, realized by K = z +ᵥ C for any z ∈ interior C
    by_cases hφ0 : φ = 0
    · obtain ⟨z, hz⟩ := hint
      obtain ⟨hK_pc, hV_zero⟩ := weightedConeVolumeMeasure_vadd_eq_zero hn hsal ⟨z, hz⟩ hz Θ
      exact ⟨z +ᵥ (C : Set E), hK_pc, hV_zero.trans hφ0.symm⟩
    -- Case 2: φ ≠ 0
    obtain ⟨v_ax, hv_ax_norm, hv_ax_int, hv_ax_dual⟩ :=
      exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
    have hC_ne : ∃ p ∈ C, p ≠ 0 :=
      ⟨v_ax, interior_subset hv_ax_int, fun h0 ↦ by simp [h0] at hv_ax_norm⟩
    set F : Set (Metric.sphere (0 : E) 1) := frontier (omegaDualCone C)
    have hF_ne : F.Nonempty := frontier_omegaDualCone_nonempty hn hsal hint
    have hF_closed : IsClosed F := isClosed_frontier
    let d_bdry : omegaDualCone C → ℝ := fun u ↦ Metric.infDist u.1 F
    have hd_cont : Continuous d_bdry :=
      (Metric.continuous_infDist_pt F).comp continuous_subtype_val
    have hd_pos : ∀ u : omegaDualCone C, 0 < d_bdry u := fun u ↦ by
      rw [← hF_closed.notMem_iff_infDist_pos hF_ne]
      intro huF
      exact ((isOpen_omegaDualCone C).inter_frontier_eq ▸ ⟨u.2, huF⟩ : u.1 ∈ (∅ : Set _))
    let Ksub : ℝ → Set (omegaDualCone C) := fun r ↦ {u | r ≤ d_bdry u}
    let Lset : ℝ → Set (omegaDualCone C) := fun r ↦ {u | d_bdry u = r}
    have hKsub_meas : ∀ r : ℝ, MeasurableSet (Ksub r) := fun r ↦
      (isClosed_le continuous_const hd_cont).measurableSet
    have hLset_meas : ∀ r : ℝ, MeasurableSet (Lset r) := fun r ↦
      (isClosed_eq hd_cont continuous_const).measurableSet
    have hKsub_cpt : ∀ {r : ℝ}, 0 < r → IsCompact (coeDualSet C (Ksub r)) := by
      intro r hr
      refine (isCompact_iff_isCompact_univ.mp (isCompact_sphere (0 : E) 1)).of_isClosed_subset
        ?_ (Set.subset_univ _)
      rw [← closure_eq_iff_isClosed]
      refine subset_antisymm ?_ subset_closure
      intro x hx
      have hx_cl : x ∈ closure (omegaDualCone C) :=
        closure_mono (coeDualSet_subset_omegaDualCone C (Ksub r)) hx
      have hx_r : r ≤ Metric.infDist x F := by
        have h1 : x ∈ closure {y : Metric.sphere (0 : E) 1 | r ≤ Metric.infDist y F} :=
          closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact hu) hx
        exact (isClosed_le continuous_const (Metric.continuous_infDist_pt F)).closure_subset h1
      have hx_notF : x ∉ F := fun hxF ↦ by
        have h0 : Metric.infDist x F = 0 := Metric.infDist_zero_of_mem hxF
        linarith
      have hx_om : x ∈ omegaDualCone C := by
        rw [closure_eq_interior_union_frontier, (isOpen_omegaDualCone C).interior_eq] at hx_cl
        rcases hx_cl with hx_om | hxF
        · exact hx_om
        · exact False.elim (hx_notF hxF)
      exact ⟨⟨x, hx_om⟩, hx_r, rfl⟩
    have hKsub_int : ∀ {r₁ r₂ : ℝ}, 0 < r₁ → r₁ < r₂ →
        coeDualSet C (Ksub r₂) ⊆ interior (coeDualSet C (Ksub r₁)) := by
      intro r₁ r₂ _ hrlt
      let U₁ : Set (Metric.sphere (0 : E) 1) :=
        omegaDualCone C ∩ {x | r₁ < Metric.infDist x F}
      have hU₁_open : IsOpen U₁ :=
        (isOpen_omegaDualCone C).inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt F))
      have hU₁_sub : U₁ ⊆ coeDualSet C (Ksub r₁) := by
        rintro x ⟨hx_om, hx_gt⟩
        refine ⟨⟨x, hx_om⟩, ?_, rfl⟩
        dsimp [Ksub, d_bdry]
        exact le_of_lt hx_gt
      have hK₂_sub : coeDualSet C (Ksub r₂) ⊆ U₁ := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u.2, lt_of_lt_of_le hrlt hu⟩
      exact hK₂_sub.trans (hU₁_open.interior_eq ▸ interior_mono hU₁_sub)
    have hfrontier_sub : ∀ r : ℝ, frontier (Ksub r) ⊆ Lset r := by
      intro r u hu
      have hu_le : r ≤ d_bdry u :=
        (isClosed_le continuous_const hd_cont).closure_subset hu.1
      have hu_not_gt : ¬ r < d_bdry u := by
        intro hgt
        have hu_int : u ∈ interior (Ksub r) :=
          (interior_mono (s := {v : omegaDualCone C | r < d_bdry v}) (t := Ksub r)
            (fun _ (hv : r < d_bdry _) ↦ (le_of_lt hv : _ ∈ Ksub r)))
            ((isOpen_lt continuous_const hd_cont).interior_eq.symm ▸ hgt)
        exact hu.2 hu_int
      exact le_antisymm (le_of_not_gt hu_not_gt) hu_le
    -- Choose r₀ > 0 such that φ (Ksub r₀) > 0
    have hiUnion_univ : (⋃ m : ℕ, Ksub (1 / ((m : ℝ) + 1))) = Set.univ := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Ksub, Set.mem_ofPred_eq]
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hd_pos u)
      exact ⟨m, hm.le⟩
    have hex_m₀ : ∃ m : ℕ, 0 < φ (Ksub (1 / ((m : ℝ) + 1))) := by
      by_contra hall
      push Not at hall
      have huniv0 : φ Set.univ = 0 := by
        rw [← hiUnion_univ]
        exact measure_iUnion_null fun m ↦ le_antisymm (hall m) zero_le
      exact hφ0 (Measure.measure_univ_eq_zero.mp huniv0)
    obtain ⟨m₀, hm₀_pos⟩ := hex_m₀
    set r₀ : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
    let r_seq : ℕ → ℝ := fun j ↦ r₀ / (2 : ℝ) ^ j
    have hr_seq_zero : r_seq 0 = r₀ := by dsimp [r_seq]; simp
    have hm₀_seq_pos : 0 < φ (Ksub (r_seq 0)) := by rwa [hr_seq_zero]
    have hr_seq_pos : ∀ j, 0 < r_seq j := fun j ↦ div_pos hr₀_pos (by positivity)
    have hr_seq_anti : StrictAnti r_seq := fun i j hij ↦
      div_lt_div_of_pos_left hr₀_pos (by positivity) (pow_lt_pow_right₀ (by norm_num) hij)
    have hr_seq_lim : Tendsto r_seq atTop (nhds 0) := by
      have h1 : Tendsto (fun j : ℕ ↦ r₀ * ((1 / 2 : ℝ)) ^ j) atTop (nhds (r₀ * 0)) :=
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [mul_zero] at h1
      refine h1.congr fun j ↦ ?_
      dsimp [r_seq]; rw [one_div, inv_pow, div_eq_mul_inv]
    have hiUnion_r : (⋃ j : ℕ, Ksub (r_seq j)) = Set.univ := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Ksub, Set.mem_ofPred_eq]
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp (hr_seq_lim.eventually (gt_mem_nhds (hd_pos u)))
      exact ⟨N, le_of_lt (hN N le_rfl)⟩
    let ω_seq : ℕ → Set (Metric.sphere (0 : E) 1) := fun j ↦ coeDualSet C (Ksub (r_seq j))
    have hω_seq_cpt : ∀ j, IsCompact (ω_seq j) := fun j ↦ hKsub_cpt (hr_seq_pos j)
    have hω_seq_sub : ∀ j, ω_seq j ⊆ omegaDualCone C := fun j ↦
      coeDualSet_subset_omegaDualCone C _
    have hKsub_mono : ∀ {i j : ℕ}, i ≤ j → Ksub (r_seq i) ⊆ Ksub (r_seq j) :=
      fun hij _ hu ↦ (hr_seq_anti.antitone hij).trans hu
    have hω_seq_ne : ∀ j, (ω_seq j).Nonempty := by
      intro j
      have hpos : 0 < φ (Ksub (r_seq j)) :=
        lt_of_lt_of_le hm₀_seq_pos (measure_mono (hKsub_mono (Nat.zero_le j)))
      obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero hpos.ne'
      exact ⟨u.1, u, hu, rfl⟩
    -- Step 1: realize φ_j := φ.restrict (Ksub (r_seq j)) by K_j ∈ K(C, ω_seq j)
    let φ_seq : ℕ → Measure (omegaDualCone C) := fun j ↦ φ.restrict (Ksub (r_seq j))
    have hφ_seq_ne : ∀ j, φ_seq j ≠ 0 := fun j h0 ↦ by
      have hpos : 0 < φ (Ksub (r_seq j)) :=
        lt_of_lt_of_le hm₀_seq_pos (measure_mono (hKsub_mono (Nat.zero_le j)))
      have hev : φ_seq j (Ksub (r_seq j)) = 0 := by simp [h0]
      rw [Measure.restrict_apply_self] at hev
      exact hpos.ne' hev
    have hφ_seq_supp : ∀ j, φ_seq j {u : omegaDualCone C | u.1 ∉ ω_seq j} = 0 := by
      intro j
      rw [Measure.restrict_apply' (hKsub_meas (r_seq j))]
      have hempty : {u : omegaDualCone C | u.1 ∉ ω_seq j} ∩ Ksub (r_seq j) = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hnot, hu⟩; exact hnot ⟨u, hu, rfl⟩
      simp [hempty]
    have hex_Kseq : ∀ j : ℕ, ∃ K : Set E,
        IsCDetermined C (ω_seq j) K ∧ weightedConeVolumeMeasure C K Θ = φ_seq j := fun j ↦
      exists_isCDetermined_weightedConeVolumeMeasure_eq_of_isCompact_support hsal hint
        (hω_seq_ne j) (hω_seq_cpt j) (hω_seq_sub j) hΘ (hφ_seq_ne j) (hφ_seq_supp j)
    choose Kseq hKseq_det hKseq_meas using hex_Kseq
    -- Step 2: Uniform bounds (5.1): c₁ ≤ b(K_j) ≤ c₂
    have hΔ₀_pos : 0 < sphericalBoundaryDist C (coeDualSet C (Ksub (r_seq 0))) :=
      sphericalBoundaryDist_pos hn hsal hint (hω_seq_ne 0) (hω_seq_cpt 0) (hω_seq_sub 0)
    obtain ⟨c_low, hc_low_pos, hc_low⟩ :=
      weightedConeVolumeMeasure_lt_of_pseudoConeDist_eq_one hn hsal hint hΘ hΔ₀_pos
    set φ₀_real : ℝ := (φ (Ksub (r_seq 0))).toReal
    have hφ₀_real_pos : 0 < φ₀_real :=
      ENNReal.toReal_pos hm₀_seq_pos.ne' (measure_ne_top φ _)
    set c₁ : ℝ := (φ₀_real / c_low) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹)
    have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hφ₀_real_pos hc_low_pos) _
    have hb_ge_c₁ : ∀ j : ℕ, c₁ ≤ pseudoConeDist (Kseq j) := by
      intro j
      have hKj_pc := (hKseq_det j).isCPseudoCone
      have hbKj_pos := hKj_pc.isPseudoCone.pseudoConeDist_pos
      set b : ℝ := pseudoConeDist (Kseq j)
      have hb_inv_pos : 0 < b⁻¹ := inv_pos.mpr hbKj_pos
      let L : Set E := b⁻¹ • Kseq j
      have hL_pc : IsCPseudoCone C L := hKj_pc.smul_pos hb_inv_pos
      have hbL_one : pseudoConeDist L = 1 := by
        rw [pseudoConeDist_smul_pos hb_inv_pos, inv_mul_cancel₀ hbKj_pos.ne']
      have hV_L_lt : weightedConeVolumeMeasure C L Θ (Ksub (r_seq 0)) < ENNReal.ofReal c_low :=
        hc_low (hKsub_meas (r_seq 0)) le_rfl hL_pc hbL_one
      rw [weightedConeVolumeMeasure_smul_pos hint hKj_pc hΘ hb_inv_pos,
        smul_apply, smul_eq_mul, Real.inv_rpow hbKj_pos.le] at hV_L_lt
      have hV_Kj_eq : weightedConeVolumeMeasure C (Kseq j) Θ (Ksub (r_seq 0)) =
          φ (Ksub (r_seq 0)) := by
        rw [hKseq_meas j]
        dsimp [φ_seq]
        rw [Measure.restrict_apply (hKsub_meas (r_seq 0)),
          Set.inter_eq_left.mpr (hKsub_mono (Nat.zero_le j))]
      rw [hV_Kj_eq] at hV_L_lt
      have hV_L_real : (ENNReal.ofReal ((b ^ ((Module.finrank ℝ E : ℝ) - q))⁻¹) *
          φ (Ksub (r_seq 0))).toReal < c_low :=
        (ENNReal.toReal_lt_toReal
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top φ _))
          ENNReal.ofReal_ne_top).mpr hV_L_lt |>.trans_eq (ENNReal.toReal_ofReal hc_low_pos.le)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hV_L_real
      have hpow_gt : φ₀_real / c_low < b ^ ((Module.finrank ℝ E : ℝ) - q) := by
        rw [div_lt_iff₀' hc_low_pos]
        have h1 := (inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hbKj_pos _)).mp hV_L_real
        linarith
      calc c₁ = (φ₀_real / c_low) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹) := rfl
        _ ≤ (b ^ ((Module.finrank ℝ E : ℝ) - q)) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hpow_gt.le (inv_nonneg.mpr hnq_pos.le)
        _ = b := by
            rw [← Real.rpow_mul hbKj_pos.le, mul_inv_cancel₀ hnq_pos.ne', Real.rpow_one]
    -- Upper bound b(K_j) ≤ c₂
    set B_unit : Set E := ((C : Set E) ∩ Metric.closedBall (0 : E) 1) \ {0}
    have hB_unit_meas : MeasurableSet B_unit :=
      (C.isClosed.measurableSet.inter isClosed_closedBall.measurableSet).diff
        (measurableSet_singleton 0)
    have hB_unit_lt : ∫⁻ y in B_unit, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] < ⊤ :=
      lintegral_cone_closedBall_lt_top hn1 hC_ne hΘ zero_lt_one
    have hB_unit_pos :
        0 < (∫⁻ y in B_unit, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E]).toReal := by
      refine ENNReal.toReal_pos ?_ hB_unit_lt.ne
      intro hzero
      have hae : ∀ᵐ y ∂(μHE[Module.finrank ℝ E].restrict B_unit),
          ENNReal.ofReal (Θ y) = 0 := (lintegral_eq_zero_iff'
        ((hΘ.continuousOn.aemeasurable
          (C.isClosed.measurableSet.diff (measurableSet_singleton 0))).ennreal_ofReal.mono_measure
          (Measure.restrict_mono (s := B_unit) (s' := (C : Set E) \ {0})
            (fun _ hy ↦ ⟨hy.1.1, hy.2⟩) le_rfl))).mp hzero
      have hnull : μHE[Module.finrank ℝ E] B_unit = 0 := by
        rw [← Measure.restrict_apply_self, measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae] with y hy hyB
        rw [ENNReal.ofReal_eq_zero] at hy
        linarith [hΘ.pos ⟨hyB.1.1, hyB.2⟩]
      obtain ⟨p, hp_int⟩ := hint
      obtain ⟨δ₀, hδ₀_pos, hball_sub₀⟩ :=
        Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
      have hp0 : p ≠ 0 := by
        intro hp_eq
        subst hp_eq
        let w : E := (δ₀ / 2) • v_ax
        have hw_ball : w ∈ Metric.ball (0 : E) δ₀ := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by positivity), hv_ax_norm, mul_one]
          linarith
        have hneg_ball : -w ∈ Metric.ball (0 : E) δ₀ := by
          rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul,
            Real.norm_of_nonneg (by positivity), hv_ax_norm, mul_one]
          linarith
        have hw0 : w = 0 := by
          by_contra hne
          exact hsal w (hball_sub₀ hw_ball) hne (hball_sub₀ hneg_ball)
        have h1 : ‖w‖ = δ₀ / 2 := by
          dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hv_ax_norm, mul_one]
        rw [hw0, norm_zero] at h1
        linarith
      have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      let δ : ℝ := min δ₀ (‖p‖ / 2)
      have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hp_norm_pos)
      have hball_sub : Metric.ball p δ ⊆ (C : Set E) :=
        (Metric.ball_subset_ball (min_le_left _ _)).trans hball_sub₀
      let t_sc : ℝ := (2 * (‖p‖ + δ))⁻¹
      have ht_sc_pos : 0 < t_sc := by dsimp [t_sc]; positivity
      have hsmall_sub : Metric.closedBall (t_sc • p) (t_sc * (δ / 2)) ⊆ B_unit := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have hz_ball : t_sc⁻¹ • z ∈ Metric.ball p δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 : t_sc⁻¹ • z - p = t_sc⁻¹ • (z - t_sc • p) := by
            rw [smul_sub, inv_smul_smul₀ ht_sc_pos.ne']
          rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_sc_pos.le)]
          calc t_sc⁻¹ * ‖z - t_sc • p‖ ≤ t_sc⁻¹ * (t_sc * (δ / 2)) :=
                mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ht_sc_pos.le)
            _ = δ / 2 := inv_mul_cancel_left₀ ht_sc_pos.ne' _
            _ < δ := half_lt_self hδ_pos
        have hzC : z ∈ (C : Set E) := by
          have h := C.smul_mem (hball_sub hz_ball) ht_sc_pos.le
          rwa [smul_inv_smul₀ ht_sc_pos.ne'] at h
        have hz_norm : ‖z‖ ≤ 1 := by
          have hw_norm : ‖t_sc⁻¹ • z‖ ≤ ‖p‖ + δ := by
            calc ‖t_sc⁻¹ • z‖ = ‖(t_sc⁻¹ • z - p) + p‖ := by rw [sub_add_cancel]
              _ ≤ ‖t_sc⁻¹ • z - p‖ + ‖p‖ := norm_add_le _ _
              _ = ‖p‖ + ‖t_sc⁻¹ • z - p‖ := add_comm _ _
              _ ≤ ‖p‖ + δ := add_le_add_right
                  (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz_ball).le) _
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_sc_pos.le)] at hw_norm
          calc ‖z‖ = t_sc * (t_sc⁻¹ * ‖z‖) := (mul_inv_cancel_left₀ ht_sc_pos.ne' _).symm
            _ ≤ t_sc * (‖p‖ + δ) := mul_le_mul_of_nonneg_left hw_norm ht_sc_pos.le
            _ = 1 / 2 := by dsimp [t_sc]; field_simp [(by positivity : 0 < ‖p‖ + δ).ne']
            _ ≤ 1 := by norm_num
        have hz0 : z ≠ 0 := fun h0 ↦ by
          subst h0
          have h1 : ‖p‖ < δ := by simpa [Metric.mem_ball, dist_comm] using hz_ball
          have h2 : δ ≤ ‖p‖ / 2 := min_le_right _ _
          linarith
        exact ⟨⟨hzC, by simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm⟩, hz0⟩
      have hpos_m : 0 < μHE[Module.finrank ℝ E] (Metric.closedBall (t_sc • p) (t_sc * (δ / 2))) :=
        (Metric.isOpen_ball.measure_pos μHE[Module.finrank ℝ E]
          ⟨t_sc • p, Metric.mem_ball_self (by positivity)⟩).trans_le
          (measure_mono Metric.ball_subset_closedBall)
      exact hpos_m.ne' (measure_mono_null hsmall_sub hnull)
    set I_unit : ℝ := (∫⁻ y in B_unit, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E]).toReal
    set φ_tot : ℝ := (φ Set.univ).toReal
    set c₂ : ℝ := ((φ_tot + 1) / I_unit) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹) + 1 with hc₂_def
    have hc₂_pos : 0 < c₂ := by positivity
    have hb_le_c₂ : ∀ j : ℕ, pseudoConeDist (Kseq j) ≤ c₂ := by
      intro j
      by_contra hgt
      push Not at hgt
      have hunit_le := lintegral_unitCap_le_weightedConeVolumeMeasure_univ
        hn1 hint hv_ax_norm hΘ (hω_seq_cpt j) (hω_seq_sub j) (hKseq_det j) hc₂_pos hgt
      have hV_le_phi : weightedConeVolumeMeasure C (Kseq j) Θ Set.univ ≤ φ Set.univ := by
        rw [hKseq_meas j]
        dsimp [φ_seq]
        rw [Measure.restrict_apply_univ]
        exact measure_mono (Set.subset_univ _)
      have htot_le : ∫⁻ y in B_unit, ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] ≤
          ENNReal.ofReal (c₂ ^ (-((Module.finrank ℝ E : ℝ) - q))) * φ Set.univ :=
        hunit_le.trans (mul_le_mul_right hV_le_phi _)
      have hreal_le : I_unit ≤ c₂ ^ (-((Module.finrank ℝ E : ℝ) - q)) * φ_tot := by
        have h1 := (ENNReal.toReal_le_toReal hB_unit_lt.ne
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top φ Set.univ))).mpr htot_le
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc₂_pos.le _)] at h1
      have hc₂_pow_gt : (φ_tot + 1) / I_unit < c₂ ^ ((Module.finrank ℝ E : ℝ) - q) := by
        have hlt : ((φ_tot + 1) / I_unit) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹) < c₂ := by
          rw [hc₂_def]; exact lt_add_one _
        have heq_pow : (φ_tot + 1) / I_unit =
            (((φ_tot + 1) / I_unit) ^ (((Module.finrank ℝ E : ℝ) - q)⁻¹)) ^
              ((Module.finrank ℝ E : ℝ) - q) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hnq_pos.ne', Real.rpow_one]
        rw [heq_pow]
        exact Real.rpow_lt_rpow (by positivity) hlt hnq_pos
      have hcontra : c₂ ^ (-((Module.finrank ℝ E : ℝ) - q)) * φ_tot < I_unit := by
        rw [Real.rpow_neg hc₂_pos.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hc₂_pos _)]
        have hmul := (div_lt_iff₀ hB_unit_pos).mp hc₂_pow_gt
        have hphi_nn : 0 ≤ φ_tot := ENNReal.toReal_nonneg
        nlinarith
      linarith
    -- Step 3: Blaschke selection + exhaustion level-set step to conclude V_K^Θ = φ
    obtain ⟨K, ψ_sub, hK_pc, hψ_mono, hK_tendsto⟩ :=
      pseudoCone_blaschke_selection hv_ax_dual (fun j ↦ (hKseq_det j).isCPseudoCone)
        hc₁_pos hb_ge_c₁ hb_le_c₂
    have : IsFiniteMeasure (weightedConeVolumeMeasure C K Θ) :=
      isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK_pc hΘ
    let μ_tot : Measure (omegaDualCone C) := φ + weightedConeVolumeMeasure C K Θ
    have hμ_tot_fin : IsFiniteMeasure μ_tot := inferInstance
    obtain ⟨t₀, ht₀_pos, hcap_seq₀, hcapK₀, hhd_lim⟩ := hK_tendsto
    -- Prove φ.restrict (Ksub (r_seq i)) =
    --   (weightedConeVolumeMeasure C K Θ).restrict (Ksub (r_seq i))
    have hrest_eq_i : ∀ i : ℕ,
        φ.restrict (Ksub (r_seq i)) =
          (weightedConeVolumeMeasure C K Θ).restrict (Ksub (r_seq i)) := by
      intro i
      have hIoo_uncount : ¬ (Set.Ioo (r_seq (i + 1)) (r_seq i)).Countable := by
        intro hcnt
        have h0 : (volume : Measure ℝ) (Set.Ioo (r_seq (i + 1)) (r_seq i)) = 0 :=
          hcnt.measure_zero _
        rw [Real.volume_Ioo] at h0
        have hpos : 0 < r_seq i - r_seq (i + 1) :=
          sub_pos.mpr (hr_seq_anti (Nat.lt_succ_self i))
        linarith [ENNReal.ofReal_eq_zero.mp h0]
      have hL_count : {r : ℝ | 0 < μ_tot (Lset r)}.Countable := by
        have hdecomp : {r : ℝ | 0 < μ_tot (Lset r)} =
            ⋃ m : ℕ, {r : ℝ | ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ μ_tot (Lset r)} := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
          refine ⟨fun hpos ↦ ?_, fun ⟨m, hm⟩ ↦ lt_of_lt_of_le
            (ENNReal.ofReal_pos.mpr (by positivity)) hm⟩
          have hfin : μ_tot (Lset r) ≠ ⊤ := measure_ne_top μ_tot _
          have hr_pos : 0 < (μ_tot (Lset r)).toReal := ENNReal.toReal_pos hpos.ne' hfin
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
          exact ⟨m, (ENNReal.ofReal_le_iff_le_toReal hfin).mpr hm.le⟩
        rw [hdecomp]
        refine Set.countable_iUnion fun m ↦ Set.Finite.countable ?_
        by_contra hinf
        obtain ⟨S, hS_sub, hS_card⟩ :=
          Set.Infinite.exists_subset_card_eq hinf
            (Nat.floor ((μ_tot Set.univ).toReal * ((m : ℝ) + 1)) + 2)
        have hdisj : (S : Set ℝ).PairwiseDisjoint Lset := fun r₁ _ r₂ _ hne ↦
          Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (hu₁.symm.trans hu₂)
        have hsum_le : ∑ r ∈ S, μ_tot (Lset r) ≤ μ_tot Set.univ := by
          rw [← measure_biUnion_finset hdisj fun r _ ↦ hLset_meas r]
          exact measure_mono (Set.subset_univ _)
        have hsum_ge : (S.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤
            ∑ r ∈ S, μ_tot (Lset r) := by
          have h1 : ∑ _r ∈ S, ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ ∑ r ∈ S, μ_tot (Lset r) :=
            Finset.sum_le_sum fun r hr ↦ hS_sub hr
          simpa using h1
        have htot_lt : μ_tot Set.univ < ⊤ := measure_lt_top μ_tot Set.univ
        have hreal := (ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) htot_lt.ne).mpr
          (hsum_ge.trans hsum_le)
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_ofReal (by positivity), hS_card, Nat.cast_add] at hreal
        have hfl := Nat.lt_floor_add_one ((μ_tot Set.univ).toReal * ((m : ℝ) + 1))
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [mul_one_div, div_le_iff₀ hm_pos] at hreal
        norm_num at hreal
        linarith
      have hex_r : ∃ r ∈ Set.Ioo (r_seq (i + 1)) (r_seq i), μ_tot (Lset r) = 0 := by
        by_contra hall
        push Not at hall
        have hsub : Set.Ioo (r_seq (i + 1)) (r_seq i) ⊆ {r : ℝ | 0 < μ_tot (Lset r)} :=
          fun r hr ↦ pos_iff_ne_zero.mpr (hall r hr)
        exact hIoo_uncount (hL_count.mono hsub)
      obtain ⟨r_tilde, ⟨hr_gt, hr_lt⟩, hL_zero⟩ := hex_r
      have hr_tilde_pos : 0 < r_tilde := lt_trans (hr_seq_pos (i + 1)) hr_gt
      have hV_L_zero : weightedConeVolumeMeasure C K Θ (Lset r_tilde) = 0 := by
        change φ (Lset r_tilde) + weightedConeVolumeMeasure C K Θ (Lset r_tilde) = 0 at hL_zero
        exact (add_eq_zero.mp hL_zero).2
      have hV_fr_zero : weightedConeVolumeMeasure C K Θ (frontier (Ksub r_tilde)) = 0 :=
        measure_mono_null (hfrontier_sub r_tilde) hV_L_zero
      let ω_tilde : Set (Metric.sphere (0 : E) 1) := coeDualSet C (Ksub r_tilde)
      have hω_tilde_cpt : IsCompact ω_tilde := hKsub_cpt hr_tilde_pos
      have hω_tilde_sub : ω_tilde ⊆ omegaDualCone C := coeDualSet_subset_omegaDualCone C _
      have hω_tilde_ne : ω_tilde.Nonempty := by
        refine (hω_seq_ne i).mono ?_
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨u, hr_lt.le.trans hu, rfl⟩
      have hΔ_tilde_pos : 0 < sphericalBoundaryDist C ω_tilde :=
        sphericalBoundaryDist_pos hn hsal hint hω_tilde_ne hω_tilde_cpt hω_tilde_sub
      have hsin_tilde_pos : 0 < Real.sin (sphericalBoundaryDist C ω_tilde) :=
        Real.sin_pos_of_pos_of_lt_pi hΔ_tilde_pos
          (lt_trans (sphericalBoundaryDist_lt_half_pi hn hsal hint hω_tilde_ne hω_tilde_sub)
            (by linarith [Real.pi_pos]))
      set R_i : ℝ := max c₂ (pseudoConeDist K) / Real.sin (sphericalBoundaryDist C ω_tilde)
      have hRi_pos : 0 < R_i := div_pos (lt_max_of_lt_left hc₂_pos) hsin_tilde_pos
      set t_m : ℝ := max (t₀ + 1) (R_i + 1)
      have htm_gt : t₀ < t_m := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hrev_cap : revSphericalImage K (closure ω_tilde) ⊆ {y : E | ⟪y, v_ax⟫ < t_m} := by
        intro x ⟨hx_fr, u, hu_cl, hyH⟩
        rw [hω_tilde_cpt.isClosed.closure_eq] at hu_cl
        have hxK : x ∈ K := hK_pc.isClosed.frontier_subset hx_fr
        have hxC : x ∈ (C : Set E) := hK_pc.subset hxK
        have hx0 : x ≠ 0 := fun h0 ↦ hK_pc.zero_notMem (h0 ▸ hxK)
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        obtain ⟨x₀, hx₀K, hx₀_norm⟩ := hK_pc.isPseudoCone.exists_norm_eq_pseudoConeDist
        have hsupp_le : absPseudoSupportFun K u.1 ≤ pseudoConeDist K := by
          have h1 : ⟪u.1, x₀⟫ ≤ pseudoSupportFun K u.1 :=
            inner_le_pseudoSupportFun hK_pc.subset (interior_subset (hω_tilde_sub hu_cl)) hx₀K
          rw [real_inner_comm] at h1
          have h2 : -⟪x₀, u.1⟫ ≤ ‖x₀‖ := by
            calc -⟪x₀, u.1⟫ ≤ |⟪x₀, u.1⟫| := neg_le_abs _
              _ ≤ ‖x₀‖ * ‖u.1‖ := abs_real_inner_le_norm x₀ u.1
              _ = ‖x₀‖ * 1 := by rw [norm_eq_of_mem_sphere u]
              _ = ‖x₀‖ := mul_one _
          rw [absPseudoSupportFun_def]
          linarith
        have hx_norm_le : ‖x‖ ≤ R_i := by
          let w : E := ‖x‖⁻¹ • x
          have hwC : w ∈ (C : Set E) := C.smul_mem hxC (inv_nonneg.mpr hx_pos.le)
          have hw_norm : ‖w‖ = 1 := by
            dsimp [w]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
              inv_mul_cancel₀ hx_pos.ne']
          have hsin_w : Real.sin (sphericalBoundaryDist C ω_tilde) ≤ -⟪w, u.1⟫ :=
            sin_sphericalBoundaryDist_le_neg_inner hω_tilde_sub hu_cl hwC hw_norm
          have h1 : Real.sin (sphericalBoundaryDist C ω_tilde) * ‖x‖ ≤ -⟪x, u.1⟫ := by
            dsimp [w] at hsin_w
            rw [real_inner_smul_left, ← mul_neg] at hsin_w
            have h2 := (le_inv_mul_iff₀ hx_pos).mp hsin_w
            simpa [mul_comm] using h2
          have h2 : -⟪x, u.1⟫ = absPseudoSupportFun K u.1 := by
            rw [absPseudoSupportFun_def, hyH]
          have h3 : absPseudoSupportFun K u.1 ≤ max c₂ (pseudoConeDist K) :=
            hsupp_le.trans (le_max_right _ _)
          rw [le_div_iff₀' hsin_tilde_pos]
          linarith
        have hx_inner_le : ⟪x, v_ax⟫ ≤ ‖x‖ := by
          calc ⟪x, v_ax⟫ ≤ |⟪x, v_ax⟫| := le_abs_self _
            _ ≤ ‖x‖ * ‖v_ax‖ := abs_real_inner_le_norm x v_ax
            _ = ‖x‖ * 1 := by rw [hv_ax_norm]
            _ = ‖x‖ := mul_one _
        change ⟪x, v_ax⟫ < t_m
        have htm_ri : R_i + 1 ≤ t_m := le_max_right _ _
        linarith
      have hweak_tilde := tendsto_restrict_weightedConeVolumeMeasure_of_frontier_eq_zero
        hsal hint hv_ax_dual (hKsub_meas r_tilde) hω_tilde_cpt.closure
        (hω_tilde_cpt.isClosed.closure_eq ▸ hω_tilde_sub)
        (fun j ↦ (hKseq_det (ψ_sub j)).isCPseudoCone) hK_pc hrev_cap
        (fun j ↦ (hcap_seq₀ j).mono
          (Set.inter_subset_inter_right _ (coneCap_mono C v_ax htm_gt.le)))
        (hcapK₀.mono (Set.inter_subset_inter_right _ (coneCap_mono C v_ax htm_gt.le)))
        (hhd_lim t_m htm_gt.le) hΘ hV_fr_zero
      have hev_const : ∀ᶠ j in atTop,
          mkFiniteMeasure'
            ((weightedConeVolumeMeasure C (Kseq (ψ_sub j)) Θ).restrict (Ksub r_tilde))
            (have := isFiniteMeasure_weightedConeVolumeMeasure hsal hint
              (hKseq_det (ψ_sub j)).isCPseudoCone hΘ
             isFiniteMeasureRestrict _ _) =
          mkFiniteMeasure' (φ.restrict (Ksub r_tilde))
            (isFiniteMeasureRestrict φ (Ksub r_tilde)) := by
        refine eventually_atTop.mpr ⟨i + 1, fun j hj ↦ ?_⟩
        ext A hA
        change (weightedConeVolumeMeasure C (Kseq (ψ_sub j)) Θ).restrict (Ksub r_tilde) A =
          φ.restrict (Ksub r_tilde) A
        rw [hKseq_meas (ψ_sub j)]
        dsimp [φ_seq]
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
          Measure.restrict_apply (hA.inter (hKsub_meas r_tilde))]
        have hsub_j : Ksub r_tilde ⊆ Ksub (r_seq (ψ_sub j)) := by
          intro u hu
          have h1 : r_seq (ψ_sub j) ≤ r_seq (i + 1) :=
            hr_seq_anti.antitone (hj.trans (hψ_mono.id_le j))
          exact (h1.trans hr_gt.le).trans hu
        rw [Set.inter_assoc, Set.inter_eq_left.mpr hsub_j]
      have hlim_eq :
          mkFiniteMeasure' ((weightedConeVolumeMeasure C K Θ).restrict (Ksub r_tilde))
            (have := isFiniteMeasure_weightedConeVolumeMeasure hsal hint hK_pc hΘ
             isFiniteMeasureRestrict _ _) =
          mkFiniteMeasure' (φ.restrict (Ksub r_tilde))
            (isFiniteMeasureRestrict φ (Ksub r_tilde)) :=
        tendsto_nhds_unique hweak_tilde
          (tendsto_const_nhds.congr' (hev_const.mono fun _ h ↦ h.symm))
      have htilde_meas : (weightedConeVolumeMeasure C K Θ).restrict (Ksub r_tilde) =
          φ.restrict (Ksub r_tilde) := by
        ext A hA
        exact congrArg
          (fun ν : FiniteMeasure (omegaDualCone C) ↦ (ν : Measure (omegaDualCone C)) A) hlim_eq
      have hsub_i : Ksub (r_seq i) ⊆ Ksub r_tilde := fun _ hu ↦ hr_lt.le.trans hu
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      have h1 := congrArg (fun μ : Measure (omegaDualCone C) ↦ μ (A ∩ Ksub (r_seq i))) htilde_meas
      simpa [Measure.restrict_apply (hA.inter (hKsub_meas (r_seq i))),
        Set.inter_assoc, Set.inter_eq_left.mpr hsub_i] using h1.symm
    -- Conclude V_K^Θ = φ by monotone convergence along Ksub (r_seq i) ↑ univ
    refine ⟨K, hK_pc, Measure.ext fun A hA ↦ ?_⟩
    have hmono_A : Monotone (fun i : ℕ ↦ (Ksub (r_seq i)) ∩ A) := fun i j hij ↦
      Set.inter_subset_inter_left A (hKsub_mono hij)
    have hunion_A : (⋃ i : ℕ, Ksub (r_seq i) ∩ A) = A := by
      rw [← Set.iUnion_inter, hiUnion_r, Set.univ_inter]
    have h1 : Tendsto (fun i : ℕ ↦ φ (Ksub (r_seq i) ∩ A)) atTop (nhds (φ A)) := by
      have h1' : Tendsto (fun i : ℕ ↦ φ (Ksub (r_seq i) ∩ A)) atTop
          (nhds (φ (⋃ i : ℕ, Ksub (r_seq i) ∩ A))) :=
        tendsto_measure_iUnion_atTop hmono_A
      rwa [hunion_A] at h1'
    have h2 : Tendsto (fun i : ℕ ↦ weightedConeVolumeMeasure C K Θ (Ksub (r_seq i) ∩ A))
        atTop (nhds (weightedConeVolumeMeasure C K Θ A)) := by
      have h2' : Tendsto (fun i : ℕ ↦ weightedConeVolumeMeasure C K Θ (Ksub (r_seq i) ∩ A))
          atTop (nhds (weightedConeVolumeMeasure C K Θ (⋃ i : ℕ, Ksub (r_seq i) ∩ A))) :=
        tendsto_measure_iUnion_atTop hmono_A
      rwa [hunion_A] at h2'
    have heq_seq : (fun i : ℕ ↦ φ (Ksub (r_seq i) ∩ A)) =
        (fun i : ℕ ↦ weightedConeVolumeMeasure C K Θ (Ksub (r_seq i) ∩ A)) := by
      ext i
      have h := congrArg (fun μ : Measure (omegaDualCone C) ↦ μ A) (hrest_eq_i i)
      simpa [Measure.restrict_apply hA, Set.inter_comm] using h
    rw [heq_seq] at h1
    exact (tendsto_nhds_unique h1 h2).symm

end MainTheorem

end Papers.arxiv_2407_05095
