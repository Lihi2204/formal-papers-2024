module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Zhu, Xiongtao Zhang,
   "Exponential synchronization of the Kuramoto model with inertia and frustration under
   locally coupled network", arXiv:2404.18487 (v1), https://arxiv.org/abs/2404.18487.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2404_18487.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Global Well-Posedness, Scaling Regime, and Locally Coupled Network Witness

Global ODE existence for the second-order Kuramoto model with inertia and frustration,
non-emptiness of the synchronization parameter regime under the asymptotic scaling
$m = \alpha = K^{-2}$ ($K \gg 1$), sharpness of non-empty communication edges, and a concrete
locally coupled (non-complete) $3$-node path network $P_3$, formalized from Tingting Zhu and
Xiongtao Zhang, *Exponential synchronization of the Kuramoto model with inertia and frustration
under locally coupled network* (`arXiv:2404.18487v1`).

## Main declarations

- **First-order vector field and global well-posedness**:
  `Papers.arxiv_2404_18487.kuramotoVectorField`,
  `Papers.arxiv_2404_18487.exists_lipschitzWith_kuramotoVectorField`,
  `Papers.arxiv_2404_18487.exists_global_inertialKuramotoSol`.
- **Scaling regime and edge-set sharpness**:
  `Papers.arxiv_2404_18487.exists_kuramotoSyncAssumption_of_scaling`,
  `Papers.arxiv_2404_18487.not_phaseBoundAssumption_of_edgeFinset_empty`.
- **Concrete locally coupled $3$-node path network $P_3$**:
  `Papers.arxiv_2404_18487.pathMatrix3`, `Papers.arxiv_2404_18487.isSymmWeight_pathMatrix3`,
  `Papers.arxiv_2404_18487.connected_pathMatrix3`,
  `Papers.arxiv_2404_18487.not_adj_pathMatrix3_zero_two`.

## Source correspondence

- Section 1, Eqs. (1.1)–(1.2) (global ODE well-posedness):
  `Papers.arxiv_2404_18487.kuramotoVectorField`,
  `Papers.arxiv_2404_18487.exists_lipschitzWith_kuramotoVectorField`,
  `Papers.arxiv_2404_18487.exists_global_inertialKuramotoSol`.
- Section 2.3, Eqs. (2.3)–(2.8) and Remark 2.1(1) (non-emptiness of Assumption $(\mathcal{A})$
  under $m = \alpha = K^{-2}$, $K \gg 1$, and non-empty edge sharpness):
  `Papers.arxiv_2404_18487.exists_kuramotoSyncAssumption_of_scaling`,
  `Papers.arxiv_2404_18487.not_phaseBoundAssumption_of_edgeFinset_empty`.
- Locally coupled non-complete network witness ($3$-node path graph $P_3$):
  `Papers.arxiv_2404_18487.pathMatrix3`, `Papers.arxiv_2404_18487.isSymmWeight_pathMatrix3`,
  `Papers.arxiv_2404_18487.connected_pathMatrix3`,
  `Papers.arxiv_2404_18487.not_adj_pathMatrix3_zero_two`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18487

/-! ### First-Order Phase-Space Vector Field and Global Well-Posedness -/

/-- First-order phase-space vector field on $(\mathrm{Fin}\,N \to \mathbb{R}) \times
(\mathrm{Fin}\,N \to \mathbb{R})$ associated with the second-order inertial frustrated Kuramoto
system, mapping $(\theta, \omega)$ to $(\omega,\, i \mapsto (\Omega_i + \frac{K}{N} \sum_l A_{il}
\sin(\theta_l - \theta_i + \alpha) - \omega_i) / m)$. -/
noncomputable def kuramotoVectorField {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  (p.2, fun i ↦
    (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (p.1 l - p.1 i + α) - p.2 i) / m)

/-- Definitional unfolding of `kuramotoVectorField`. -/
lemma kuramotoVectorField_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    kuramotoVectorField A m K α Ω p =
      (p.2, fun i ↦
        (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (p.1 l - p.1 i + α) -
          p.2 i) / m) :=
  rfl

@[simp, grind =]
lemma kuramotoVectorField_fst {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    (kuramotoVectorField A m K α Ω p).1 = p.2 :=
  rfl

@[simp, grind =]
lemma kuramotoVectorField_snd {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m K α : ℝ)
    (Ω : Fin N → ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    (kuramotoVectorField A m K α Ω p).2 i =
      (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (p.1 l - p.1 i + α) - p.2 i) / m :=
  rfl

/-- For any symmetric nonnegative interaction matrix $A$, positive inertia $m > 0$, and positive
coupling strength $K > 0$, `kuramotoVectorField` is globally Lipschitz on
$(\mathrm{Fin}\,N \to \mathbb{R}) \times (\mathrm{Fin}\,N \to \mathbb{R})$. -/
theorem exists_lipschitzWith_kuramotoVectorField {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) {m K α : ℝ} (hm : 0 < m) (hK : 0 < K)
    (Ω : Fin N → ℝ) :
    ∃ L : NNReal, LipschitzWith L (kuramotoVectorField A m K α Ω) := by
  let C : ℝ := max 1 ((2 * K * maxWeight A + 1) / m)
  have hC_nonneg : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  let L : NNReal := ⟨C, hC_nonneg⟩
  refine ⟨L, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have hL : (L : ℝ) = C := rfl
  rw [hL, Prod.dist_eq, max_le_iff]
  constructor
  · rw [kuramotoVectorField_fst, kuramotoVectorField_fst]
    have h1 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    have hC1 : 1 ≤ C := le_max_left _ _
    calc dist p.2 q.2 ≤ 1 * dist p q := by linarith
      _ ≤ C * dist p q := mul_le_mul_of_nonneg_right hC1 dist_nonneg
  · rw [dist_pi_le_iff (mul_nonneg hC_nonneg dist_nonneg)]
    intro i
    simp only [kuramotoVectorField_snd, Real.dist_eq]
    have hdiff :
        (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (p.1 l - p.1 i + α) - p.2 i) / m -
        (Ω i + (K / (N : ℝ)) * ∑ l : Fin N, A i l * Real.sin (q.1 l - q.1 i + α) - q.2 i) / m =
        ((K / (N : ℝ)) * ∑ l : Fin N,
            A i l * (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α)) -
          (p.2 i - q.2 i)) / m := by
      rw [← sub_div]
      congr 1
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff, abs_div, abs_of_pos hm]
    have hsum_bound :
        |∑ l : Fin N, A i l *
            (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α))| ≤
          (N : ℝ) * (2 * maxWeight A * dist p q) := by
      calc |∑ l : Fin N, A i l *
              (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α))|
          ≤ ∑ l : Fin N, |A i l *
              (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin N, (2 * maxWeight A * dist p q) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hA.nonneg i l)]
            have hsin_lip :
                |Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α)| ≤
                  |(p.1 l - p.1 i + α) - (q.1 l - q.1 i + α)| := by
              simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
                Real.lipschitzWith_sin.dist_le_mul (p.1 l - p.1 i + α) (q.1 l - q.1 i + α)
            have harg : |(p.1 l - p.1 i + α) - (q.1 l - q.1 i + α)| ≤ 2 * dist p q := by
              have hl : |p.1 l - q.1 l| ≤ dist p q :=
                le_trans (dist_le_pi_dist p.1 q.1 l) (le_max_left _ _)
              have hi : |p.1 i - q.1 i| ≤ dist p q :=
                le_trans (dist_le_pi_dist p.1 q.1 i) (le_max_left _ _)
              calc |(p.1 l - p.1 i + α) - (q.1 l - q.1 i + α)|
                  = |(p.1 l - q.1 l) - (p.1 i - q.1 i)| := by ring_nf
                _ ≤ |p.1 l - q.1 l| + |p.1 i - q.1 i| := abs_sub _ _
                _ ≤ dist p q + dist p q := add_le_add hl hi
                _ = 2 * dist p q := by ring
            have hstep := le_trans hsin_lip harg
            calc A i l * |Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α)|
                ≤ maxWeight A * (2 * dist p q) :=
                  mul_le_mul (weight_le_maxWeight hA i l) hstep (abs_nonneg _)
                    (maxWeight_nonneg A)
              _ = 2 * maxWeight A * dist p q := by ring
        _ = (N : ℝ) * (2 * maxWeight A * dist p q) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hKsum :
        |(K / (N : ℝ)) * ∑ l : Fin N, A i l *
            (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α))| ≤
          2 * K * maxWeight A * dist p q := by
      by_cases hN0 : N = 0
      · subst hN0
        simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) hK.le) (maxWeight_nonneg A)) dist_nonneg
      · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        rw [abs_mul, abs_of_pos (div_pos hK hN_pos)]
        calc (K / (N : ℝ)) * |∑ l : Fin N, A i l *
                (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α))|
            ≤ (K / (N : ℝ)) * ((N : ℝ) * (2 * maxWeight A * dist p q)) :=
              mul_le_mul_of_nonneg_left hsum_bound (div_pos hK hN_pos).le
          _ = 2 * K * maxWeight A * dist p q := by
              field_simp [hN_pos.ne']
    have hω_le : |p.2 i - q.2 i| ≤ dist p q :=
      le_trans (dist_le_pi_dist p.2 q.2 i) (le_max_right _ _)
    have hnum :
        |(K / (N : ℝ)) * ∑ l : Fin N, A i l *
            (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α)) - (p.2 i - q.2 i)| ≤
          (2 * K * maxWeight A + 1) * dist p q := by
      calc |(K / (N : ℝ)) * ∑ l : Fin N, A i l *
              (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α)) - (p.2 i - q.2 i)|
          ≤ |(K / (N : ℝ)) * ∑ l : Fin N, A i l *
              (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α))| + |p.2 i - q.2 i| :=
            abs_sub _ _
        _ ≤ 2 * K * maxWeight A * dist p q + dist p q := add_le_add hKsum hω_le
        _ = (2 * K * maxWeight A + 1) * dist p q := by ring
    have hC2 : (2 * K * maxWeight A + 1) / m ≤ C := le_max_right _ _
    calc |(K / (N : ℝ)) * ∑ l : Fin N, A i l *
            (Real.sin (p.1 l - p.1 i + α) - Real.sin (q.1 l - q.1 i + α)) - (p.2 i - q.2 i)| / m
        ≤ ((2 * K * maxWeight A + 1) * dist p q) / m :=
          div_le_div_of_nonneg_right hnum hm.le
      _ = ((2 * K * maxWeight A + 1) / m) * dist p q := by ring
      _ ≤ C * dist p q := mul_le_mul_of_nonneg_right hC2 dist_nonneg

/-- Global existence of a classical solution $(\theta, \omega)$ on $[0, \infty)$ to the
second-order inertial frustrated Kuramoto system with arbitrary initial data
$(\theta_0, \omega_0)$ whenever $A$ is a symmetric nonnegative interaction matrix, $m > 0$,
and $K > 0$. -/
theorem exists_global_inertialKuramotoSol {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) {m K α : ℝ} (hm : 0 < m) (hK : 0 < K)
    (Ω θ₀ ω₀ : Fin N → ℝ) :
    ∃ θ ω : ℝ → Fin N → ℝ,
      IsInertialKuramotoSol A m K α Ω θ ω ∧ IsInertialKuramotoInit θ ω θ₀ ω₀ := by
  obtain ⟨L, hlip⟩ := exists_lipschitzWith_kuramotoVectorField hA hm hK Ω
  let φ := TauCeti.flowOfLipschitz (kuramotoVectorField A m K α Ω) hlip
  let θ : ℝ → Fin N → ℝ := fun t ↦ (φ t (θ₀, ω₀)).1
  let ω : ℝ → Fin N → ℝ := fun t ↦ (φ t (θ₀, ω₀)).2
  refine ⟨θ, ω, isInertialKuramotoSol_of_hasDerivAt fun t _ i ↦ ?_, ?_⟩
  · have hd := TauCeti.hasDerivAt_flowOfLipschitz hlip (θ₀, ω₀) t
    have hd1 :
        HasDerivAt (fun s ↦ (φ s (θ₀, ω₀)).1)
          (kuramotoVectorField A m K α Ω (φ t (θ₀, ω₀))).1 t :=
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    have hd2 :
        HasDerivAt (fun s ↦ (φ s (θ₀, ω₀)).2)
          (kuramotoVectorField A m K α Ω (φ t (θ₀, ω₀))).2 t :=
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    rw [kuramotoVectorField_fst] at hd1
    exact ⟨hasDerivAt_pi.mp hd1 i,
      by simpa only [kuramotoVectorField_snd] using hasDerivAt_pi.mp hd2 i⟩
  · rw [isInertialKuramotoInit_iff]
    exact ⟨congrArg Prod.fst (φ.map_zero_apply (θ₀, ω₀)),
      congrArg Prod.snd (φ.map_zero_apply (θ₀, ω₀))⟩

/-! ### Scaling Regime $m = \alpha = K^{-2}$ ($K \gg 1$) and Edge-Set Sharpness -/

/-- If `edgeFinset A` is empty (for instance on a $1$-vertex loopless network), then
`PhaseBoundAssumption` cannot hold because `minWeight A = 0` violates the positive lower bound
on $m K$. -/
theorem not_phaseBoundAssumption_of_edgeFinset_empty {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {hA : WeightedGraph.IsSymmWeight A} {m K α D₀ D_inf : ℝ} {Ω θ₀ ω₀ : Fin N → ℝ}
    (hemp : edgeFinset A = ∅) :
    ¬ PhaseBoundAssumption A hA m K α D₀ D_inf Ω θ₀ ω₀ := by
  intro h
  exact Finset.not_nonempty_empty (hemp ▸ h.edgeFinset_nonempty)

private lemma zpow_neg_two_bounds {K : ℝ} (hK : 16 ≤ K) :
    0 < K ^ (-2 : ℤ) ∧
    K ^ (-2 : ℤ) ≤ 1 / 256 ∧
    K ^ (-2 : ℤ) < Real.pi / 2 ∧
    (1 / 2 : ℝ) ≤ Real.cos (K ^ (-2 : ℤ)) ∧
    Real.sin (K ^ (-2 : ℤ)) ≤ K ^ (-2 : ℤ) := by
  have hm_eq : K ^ (-2 : ℤ) = (K ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hm_pos : 0 < K ^ (-2 : ℤ) := by rw [hm_eq]; positivity
  have hm_le : K ^ (-2 : ℤ) ≤ 1 / 256 := by
    rw [hm_eq]
    have hsq : (256 : ℝ) ≤ K ^ 2 := by nlinarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 256) hsq
    linarith
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hα_lt : K ^ (-2 : ℤ) < Real.pi / 2 := by linarith
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (K ^ (-2 : ℤ)) := by
    have hle : K ^ (-2 : ℤ) ≤ Real.pi / 3 := by linarith
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hm_pos.le, le_trans hle (by linarith)⟩
      ⟨by linarith, by linarith⟩ hle
    rwa [Real.cos_pi_div_three] at hanti
  have hsin_le : Real.sin (K ^ (-2 : ℤ)) ≤ K ^ (-2 : ℤ) :=
    le_trans (le_abs_self _)
      (by simpa only [abs_of_pos hm_pos] using Real.abs_sin_le_abs (x := K ^ (-2 : ℤ)))
  exact ⟨hm_pos, hm_le, hα_lt, hcos_ge, hsin_le⟩

private lemma zpow_neg_two_le_inv {K : ℝ} (hK : 1 ≤ K) :
    K ^ (-2 : ℤ) ≤ K⁻¹ ∧ (K ^ (-2 : ℤ)) ^ 2 ≤ K⁻¹ := by
  have hK_pos : 0 < K := by linarith
  have hm_eq : K ^ (-2 : ℤ) = (K ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have hK_sq : K ≤ K ^ 2 := by nlinarith
  have hK_pow4 : K ^ 2 ≤ (K ^ 2) ^ 2 := by nlinarith
  constructor
  · rw [hm_eq]
    exact inv_anti₀ hK_pos hK_sq
  · rw [hm_eq, inv_pow]
    exact inv_anti₀ hK_pos (le_trans hK_sq hK_pow4)

private lemma exists_phaseEnergy_scaling_lt {N : ℕ} {D₀ : ℝ} {θ₀ ω₀ : Fin N → ℝ}
    (hθ₀ : ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2 < (1 / 8) * D₀ ^ 2) :
    ∃ K₁ > 0, ∀ K ≥ K₁, phaseEnergy (K ^ (-2 : ℤ)) K θ₀ ω₀ < (1 / 8) * D₀ ^ 2 := by
  have hgap : 0 < (1 / 8) * D₀ ^ 2 - ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2 :=
    sub_pos.mpr hθ₀
  refine ⟨max 16 (((2 * |∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) * (ω₀ i - ω₀ j)| +
      2 * ∑ i : Fin N, ∑ j : Fin N, (ω₀ i - ω₀ j) ^ 2) /
      ((1 / 8) * D₀ ^ 2 - ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2)) + 1),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun K hK ↦ ?_⟩
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK
  have hK_gt :
      (2 * |∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) * (ω₀ i - ω₀ j)| +
        2 * ∑ i : Fin N, ∑ j : Fin N, (ω₀ i - ω₀ j) ^ 2) /
        ((1 / 8) * D₀ ^ 2 - ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2) < K :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hK)
  have hK_pos : 0 < K := by linarith
  obtain ⟨hm_pos, _, _, _, _⟩ := zpow_neg_two_bounds hK16
  obtain ⟨hm_inv, hm2_inv⟩ := zpow_neg_two_le_inv (by linarith : 1 ≤ K)
  rw [phaseEnergy_def]
  have hSθ : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSω : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (ω₀ i - ω₀ j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross :
      2 * K ^ (-2 : ℤ) * ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) * (ω₀ i - ω₀ j) ≤
        2 * K⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) * (ω₀ i - ω₀ j)| := by
    calc 2 * K ^ (-2 : ℤ) * ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) * (ω₀ i - ω₀ j)
        ≤ 2 * K ^ (-2 : ℤ) * |∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) * (ω₀ i - ω₀ j)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ 2 * K⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) * (ω₀ i - ω₀ j)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hωterm :
      2 * (K ^ (-2 : ℤ)) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (ω₀ i - ω₀ j) ^ 2 ≤
        2 * K⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (ω₀ i - ω₀ j) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hSω
  have hneg_θ : 0 ≤ K ^ (-2 : ℤ) * Real.sqrt K * ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2 :=
    by positivity
  have hsmall :
      (2 * |∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) * (ω₀ i - ω₀ j)| +
        2 * ∑ i : Fin N, ∑ j : Fin N, (ω₀ i - ω₀ j) ^ 2) * K⁻¹ <
        (1 / 8) * D₀ ^ 2 - ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hK_pos]
    linarith [(div_lt_iff₀ hgap).mp hK_gt]
  linarith

private lemma exists_sqrt_coupling_scaling_lt {X al D₀ D_inf : ℝ}
    (hX : 0 < X) (hal : 0 < al) (hD0 : 0 < D₀) (hsinD0 : 0 < Real.sin D₀) :
    ∃ K₂ > 0, ∀ K ≥ K₂,
      (X / (al * Real.cos (K ^ (-2 : ℤ)))) * max (D₀ / Real.sin D₀) (1 / Real.cos D_inf) <
        Real.sqrt K := by
  have hmax : 0 ≤ max (D₀ / Real.sin D₀) (1 / Real.cos D_inf) :=
    le_trans (by positivity) (le_max_left _ _)
  have hbase_nonneg : 0 ≤ (2 * X / al) * max (D₀ / Real.sin D₀) (1 / Real.cos D_inf) :=
    mul_nonneg (by positivity) hmax
  refine ⟨max 16 (((2 * X / al) * max (D₀ / Real.sin D₀) (1 / Real.cos D_inf)) ^ 2 + 1),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun K hK ↦ ?_⟩
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK
  have hsq_lt : ((2 * X / al) * max (D₀ / Real.sin D₀) (1 / Real.cos D_inf)) ^ 2 < K :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hK)
  obtain ⟨_, _, _, hcos_ge, _⟩ := zpow_neg_two_bounds hK16
  have hcos_pos : 0 < Real.cos (K ^ (-2 : ℤ)) := by linarith
  have hdiv_le : X / (al * Real.cos (K ^ (-2 : ℤ))) ≤ 2 * X / al := by
    rw [div_le_div_iff₀ (mul_pos hal hcos_pos) hal]
    have hprod : 0 < X * al := mul_pos hX hal
    nlinarith [hprod, hcos_ge]
  have hlt_sqrt :
      (2 * X / al) * max (D₀ / Real.sin D₀) (1 / Real.cos D_inf) < Real.sqrt K := by
    calc (2 * X / al) * max (D₀ / Real.sin D₀) (1 / Real.cos D_inf)
        = Real.sqrt (((2 * X / al) * max (D₀ / Real.sin D₀) (1 / Real.cos D_inf)) ^ 2) :=
          (Real.sqrt_sq hbase_nonneg).symm
      _ < Real.sqrt K := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdiv_le hmax) hlt_sqrt

private lemma exists_mK_scaling_lt {X al au D₀ D_inf : ℝ}
    (hX : 0 < X) (hal : 0 < al) (hau : 0 < au) (hD0 : 0 < D₀)
    (hsinD0 : 0 < Real.sin D₀) (hcosDinf : 0 < Real.cos D_inf) :
    ∃ K₃ > 0, ∀ K ≥ K₃,
      K ^ (-2 : ℤ) * K <
        (al / (au ^ 2 * X * Real.cos (K ^ (-2 : ℤ)))) *
          min (Real.sin D₀ / (36 * D₀)) (Real.cos D_inf / 24) := by
  have hmin_pos : 0 < min (Real.sin D₀ / (36 * D₀)) (Real.cos D_inf / 24) :=
    lt_min (by positivity) (by positivity)
  have hrhs_pos : 0 < (al / (au ^ 2 * X)) * min (Real.sin D₀ / (36 * D₀)) (Real.cos D_inf / 24) :=
    by positivity
  refine ⟨max 16 (((al / (au ^ 2 * X)) *
      min (Real.sin D₀ / (36 * D₀)) (Real.cos D_inf / 24))⁻¹ + 1),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun K hK ↦ ?_⟩
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK
  have hK_pos : 0 < K := by linarith
  have hgt :
      ((al / (au ^ 2 * X)) * min (Real.sin D₀ / (36 * D₀)) (Real.cos D_inf / 24))⁻¹ < K :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hK)
  have hKinv_lt :
      K⁻¹ < (al / (au ^ 2 * X)) * min (Real.sin D₀ / (36 * D₀)) (Real.cos D_inf / 24) := by
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hrhs_pos) hgt
  obtain ⟨_, _, _, hcos_ge, _⟩ := zpow_neg_two_bounds hK16
  have hcos_pos : 0 < Real.cos (K ^ (-2 : ℤ)) := by linarith
  have hdiv_le : al / (au ^ 2 * X) ≤ al / (au ^ 2 * X * Real.cos (K ^ (-2 : ℤ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : al * (au ^ 2 * X * Real.cos (K ^ (-2 : ℤ))) =
        (al * (au ^ 2 * X)) * Real.cos (K ^ (-2 : ℤ)) := by ring
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  have hlhs : K ^ (-2 : ℤ) * K = K⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
    field_simp [hK_pos.ne']
  rw [hlhs]
  exact lt_of_lt_of_le hKinv_lt (mul_le_mul_of_nonneg_right hdiv_le hmin_pos.le)

private lemma exists_phaseBoundConst_scaling_lt {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A) (hal : 0 < minWeight A) (hau : 0 < maxWeight A)
    {D₀ D_inf : ℝ} (hD0_pos : 0 < D₀) (hsinD0 : 0 < Real.sin D₀) (hDinf_pos : 0 < D_inf)
    (Ω : Fin N → ℝ) :
    ∃ K₄ > 0, ∀ K ≥ K₄,
      phaseBoundConst A hA (K ^ (-2 : ℤ)) K (K ^ (-2 : ℤ)) D₀ Ω < (1 / 16) * D_inf ^ 2 := by
  let X : ℝ := 1 + (complEdgeCard A : ℝ) * (graphDiam A hA : ℝ)
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  let B : ℝ :=
    (6 * X * D₀ / (minWeight A * Real.sin D₀) + 12) * natFreqSpread Ω +
      12 * (N : ℝ) ^ 2 * maxWeight A ^ 2 * (2 * X * D₀ / (minWeight A * Real.sin D₀) + 4)
  have hB_nonneg : 0 ≤ B := by
    have hspr := natFreqSpread_nonneg Ω
    dsimp only [B]
    positivity
  have hM_nonneg : 0 ≤ (16 * B + 1) / D_inf ^ 2 := by positivity
  refine ⟨max 16 (((16 * B + 1) / D_inf ^ 2) ^ 2 + 1),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun K hK ↦ ?_⟩
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK
  have hK_pos : 0 < K := by linarith
  have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
  have hsq_lt : ((16 * B + 1) / D_inf ^ 2) ^ 2 < K :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hK)
  have hM_lt_sqrt : (16 * B + 1) / D_inf ^ 2 < Real.sqrt K := by
    calc (16 * B + 1) / D_inf ^ 2
        = Real.sqrt (((16 * B + 1) / D_inf ^ 2) ^ 2) := (Real.sqrt_sq hM_nonneg).symm
      _ < Real.sqrt K := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  obtain ⟨hm_pos, hm_le_256, hα_lt, hcos_ge, hsin_le⟩ := zpow_neg_two_bounds hK16
  obtain ⟨hm_inv, hm2_inv⟩ := zpow_neg_two_le_inv (by linarith : 1 ≤ K)
  have hcos_pos : 0 < Real.cos (K ^ (-2 : ℤ)) := by linarith
  rw [phaseBoundConst_eq_sqrt A hA (K ^ (-2 : ℤ)) hK_pos.le (K ^ (-2 : ℤ)) D₀ Ω]
  change (3 * X * D₀ / (K * Real.sqrt K * minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) +
        12 * K ^ (-2 : ℤ) / Real.sqrt K) * natFreqSpread Ω +
      12 * (N : ℝ) ^ 2 * Real.sqrt K * maxWeight A ^ 2 * Real.sin (K ^ (-2 : ℤ)) ^ 2 *
        (X * D₀ / (minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) +
          4 * K ^ (-2 : ℤ) * K) < (1 / 16) * D_inf ^ 2
  have hp1 :
      3 * X * D₀ / (K * Real.sqrt K * minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) ≤
        (6 * X * D₀ / (minWeight A * Real.sin D₀)) / Real.sqrt K := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : 0 < X * D₀ * (minWeight A * Real.sin D₀ * Real.sqrt K) := by positivity
    have hKcos : (1 / 2 : ℝ) ≤ K * Real.cos (K ^ (-2 : ℤ)) := by nlinarith
    have h1 :
        3 * X * D₀ * (minWeight A * Real.sin D₀ * Real.sqrt K) =
          3 * (X * D₀ * (minWeight A * Real.sin D₀ * Real.sqrt K)) := by ring
    have h2 :
        6 * X * D₀ * (K * Real.sqrt K * minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) =
          6 * (K * Real.cos (K ^ (-2 : ℤ))) *
            (X * D₀ * (minWeight A * Real.sin D₀ * Real.sqrt K)) := by ring
    rw [h1, h2]
    nlinarith [hprod, hKcos]
  have hp2 : 12 * K ^ (-2 : ℤ) / Real.sqrt K ≤ 12 / Real.sqrt K :=
    div_le_div_of_nonneg_right (by linarith) hsqrtK_pos.le
  have hterm1 :
      (3 * X * D₀ / (K * Real.sqrt K * minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) +
        12 * K ^ (-2 : ℤ) / Real.sqrt K) * natFreqSpread Ω ≤
      ((6 * X * D₀ / (minWeight A * Real.sin D₀) + 12) * natFreqSpread Ω) / Real.sqrt K := by
    have hsum :
        3 * X * D₀ / (K * Real.sqrt K * minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) +
          12 * K ^ (-2 : ℤ) / Real.sqrt K ≤
          (6 * X * D₀ / (minWeight A * Real.sin D₀) + 12) / Real.sqrt K := by
      rw [add_div]
      linarith
    calc (3 * X * D₀ / (K * Real.sqrt K * minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) +
            12 * K ^ (-2 : ℤ) / Real.sqrt K) * natFreqSpread Ω
        ≤ ((6 * X * D₀ / (minWeight A * Real.sin D₀) + 12) / Real.sqrt K) * natFreqSpread Ω :=
          mul_le_mul_of_nonneg_right hsum (natFreqSpread_nonneg Ω)
      _ = ((6 * X * D₀ / (minWeight A * Real.sin D₀) + 12) * natFreqSpread Ω) / Real.sqrt K :=
          div_mul_eq_mul_div _ _ _
  have hsin_sq : Real.sin (K ^ (-2 : ℤ)) ^ 2 ≤ K⁻¹ := by
    have hsin_nn : 0 ≤ Real.sin (K ^ (-2 : ℤ)) :=
      (Real.sin_pos_of_pos_of_lt_pi hm_pos (lt_trans hα_lt (by linarith [Real.two_le_pi]))).le
    exact le_trans (pow_le_pow_left₀ hsin_nn hsin_le 2) hm2_inv
  have hbr1 :
      X * D₀ / (minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) ≤
        2 * X * D₀ / (minWeight A * Real.sin D₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : 0 < X * D₀ * (minWeight A * Real.sin D₀) := by positivity
    have h1 :
        2 * X * D₀ * (minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) =
          2 * Real.cos (K ^ (-2 : ℤ)) * (X * D₀ * (minWeight A * Real.sin D₀)) := by ring
    rw [h1]
    nlinarith [hprod, hcos_ge]
  have hbr2 : 4 * K ^ (-2 : ℤ) * K ≤ 4 := by
    calc 4 * K ^ (-2 : ℤ) * K ≤ 4 * K⁻¹ * K :=
          mul_le_mul_of_nonneg_right (by linarith) hK_pos.le
      _ = 4 := by field_simp [hK_pos.ne']
  have hsqrt_div : Real.sqrt K * K⁻¹ = 1 / Real.sqrt K := by
    have hsq : Real.sqrt K * Real.sqrt K = K := Real.mul_self_sqrt hK_pos.le
    field_simp [hsqrtK_pos.ne', hK_pos.ne']
    linarith
  have hterm2 :
      12 * (N : ℝ) ^ 2 * Real.sqrt K * maxWeight A ^ 2 * Real.sin (K ^ (-2 : ℤ)) ^ 2 *
        (X * D₀ / (minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) +
          4 * K ^ (-2 : ℤ) * K) ≤
      (12 * (N : ℝ) ^ 2 * maxWeight A ^ 2 *
        (2 * X * D₀ / (minWeight A * Real.sin D₀) + 4)) / Real.sqrt K := by
    have hfac :
        12 * (N : ℝ) ^ 2 * Real.sqrt K * maxWeight A ^ 2 * Real.sin (K ^ (-2 : ℤ)) ^ 2 ≤
          12 * (N : ℝ) ^ 2 * maxWeight A ^ 2 / Real.sqrt K := by
      calc 12 * (N : ℝ) ^ 2 * Real.sqrt K * maxWeight A ^ 2 * Real.sin (K ^ (-2 : ℤ)) ^ 2
          ≤ 12 * (N : ℝ) ^ 2 * Real.sqrt K * maxWeight A ^ 2 * K⁻¹ :=
            mul_le_mul_of_nonneg_left hsin_sq (by positivity)
        _ = 12 * (N : ℝ) ^ 2 * maxWeight A ^ 2 * (Real.sqrt K * K⁻¹) := by ring
        _ = 12 * (N : ℝ) ^ 2 * maxWeight A ^ 2 / Real.sqrt K := by rw [hsqrt_div]; ring
    calc 12 * (N : ℝ) ^ 2 * Real.sqrt K * maxWeight A ^ 2 * Real.sin (K ^ (-2 : ℤ)) ^ 2 *
          (X * D₀ / (minWeight A * Real.cos (K ^ (-2 : ℤ)) * Real.sin D₀) +
            4 * K ^ (-2 : ℤ) * K)
        ≤ (12 * (N : ℝ) ^ 2 * maxWeight A ^ 2 / Real.sqrt K) *
            (2 * X * D₀ / (minWeight A * Real.sin D₀) + 4) :=
          mul_le_mul hfac (by linarith) (by positivity) (by positivity)
      _ = (12 * (N : ℝ) ^ 2 * maxWeight A ^ 2 *
            (2 * X * D₀ / (minWeight A * Real.sin D₀) + 4)) / Real.sqrt K := by ring
  have hB_lt : B / Real.sqrt K < (1 / 16) * D_inf ^ 2 := by
    rw [div_lt_iff₀ hsqrtK_pos]
    have hlt := (div_lt_iff₀ (sq_pos_of_pos hDinf_pos)).mp hM_lt_sqrt
    linarith
  have hB_eq :
      ((6 * X * D₀ / (minWeight A * Real.sin D₀) + 12) * natFreqSpread Ω) / Real.sqrt K +
      (12 * (N : ℝ) ^ 2 * maxWeight A ^ 2 *
        (2 * X * D₀ / (minWeight A * Real.sin D₀) + 4)) / Real.sqrt K = B / Real.sqrt K := by
    dsimp only [B]
    rw [add_div]
  linarith

private lemma exists_sin_scaling_lt {X al au D_inf : ℝ}
    (hX : 0 < X) (hal : 0 < al) (hau : 0 < au)
    (hsinDinf : 0 < Real.sin D_inf) (hcosDinf : 0 < Real.cos D_inf) :
    ∃ K₅ > 0, ∀ K ≥ K₅,
      Real.sin (K ^ (-2 : ℤ)) <
        (al * Real.cos (K ^ (-2 : ℤ)) * Real.cos D_inf) / (12 * au * X * Real.sin D_inf) := by
  have hM_pos : 0 < (24 * au * X * Real.sin D_inf) / (al * Real.cos D_inf) := by positivity
  refine ⟨max 16 ((24 * au * X * Real.sin D_inf) / (al * Real.cos D_inf) + 1),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun K hK ↦ ?_⟩
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK
  obtain ⟨_, _, _, hcos_ge, hsin_le⟩ := zpow_neg_two_bounds hK16
  obtain ⟨hm_inv, _⟩ := zpow_neg_two_le_inv (by linarith : 1 ≤ K)
  have hgt : (24 * au * X * Real.sin D_inf) / (al * Real.cos D_inf) < K :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hK)
  have hKinv : K⁻¹ < ((24 * au * X * Real.sin D_inf) / (al * Real.cos D_inf))⁻¹ :=
    inv_strictAnti₀ hM_pos hgt
  rw [inv_div] at hKinv
  have hdiv_le :
      (al * Real.cos D_inf) / (24 * au * X * Real.sin D_inf) ≤
        (al * Real.cos (K ^ (-2 : ℤ)) * Real.cos D_inf) / (12 * au * X * Real.sin D_inf) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : 0 < (al * Real.cos D_inf) * (au * X * Real.sin D_inf) := by positivity
    have h1 :
        al * Real.cos D_inf * (12 * au * X * Real.sin D_inf) =
          12 * ((al * Real.cos D_inf) * (au * X * Real.sin D_inf)) := by ring
    have h2 :
        al * Real.cos (K ^ (-2 : ℤ)) * Real.cos D_inf * (24 * au * X * Real.sin D_inf) =
          24 * Real.cos (K ^ (-2 : ℤ)) * ((al * Real.cos D_inf) * (au * X * Real.sin D_inf)) := by
      ring
    rw [h1, h2]
    nlinarith [hprod, hcos_ge]
  exact lt_of_le_of_lt (le_trans hsin_le hm_inv) (lt_of_lt_of_le hKinv hdiv_le)

private lemma exists_K_sin_scaling_lt {au D_inf : ℝ}
    (hau : 0 < au) (hsinDinf : 0 < Real.sin D_inf) :
    ∃ K₆ > 0, ∀ K ≥ K₆, K * Real.sin (K ^ (-2 : ℤ)) < 1 / (8 * au * Real.sin D_inf) := by
  have hM_pos : 0 < 8 * au * Real.sin D_inf := by positivity
  refine ⟨max 16 (8 * au * Real.sin D_inf + 1),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun K hK ↦ ?_⟩
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK
  have hK_pos : 0 < K := by linarith
  obtain ⟨_, _, _, _, hsin_le⟩ := zpow_neg_two_bounds hK16
  have hgt : 8 * au * Real.sin D_inf < K :=
    lt_of_lt_of_le (lt_add_one _) (le_trans (le_max_right _ _) hK)
  have hKinv : K⁻¹ < (8 * au * Real.sin D_inf)⁻¹ := inv_strictAnti₀ hM_pos hgt
  have hprod_le : K * Real.sin (K ^ (-2 : ℤ)) ≤ K⁻¹ := by
    calc K * Real.sin (K ^ (-2 : ℤ))
        ≤ K * K ^ (-2 : ℤ) := mul_le_mul_of_nonneg_left hsin_le hK_pos.le
      _ = K⁻¹ := by
          rw [zpow_neg, zpow_ofNat]
          field_simp [hK_pos.ne']
  simpa only [one_div] using lt_of_le_of_lt hprod_le hKinv

/-- For any connected symmetric weighted network on $N \ge 2$ oscillators, any diameter thresholds
$0 < D^\infty < \pi / 2$ and $D^\infty < D_0 < \pi$, any natural frequencies $\Omega$, and any
initial configuration $(\theta_0, \omega_0)$ satisfying $\sum_{i,j} (\theta_{0,i} - \theta_{0,j})^2
< \frac{1}{8} D_0^2$, the scaling $m = \alpha = K^{-2}$ satisfies `KuramotoSyncAssumption` for all
sufficiently large coupling strengths $K \ge K_0 > 0$. -/
theorem exists_kuramotoSyncAssumption_of_scaling {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : WeightedGraph.IsSymmWeight A)
    (hconn : (WeightedGraph.loopFreeSupportGraph A hA).Connected) (hN : 2 ≤ N)
    {D₀ D_inf : ℝ} (hDinf_pos : 0 < D_inf) (hDinf_lt : D_inf < Real.pi / 2)
    (hD0_pos : 0 < D₀) (hD0_lt : D₀ < Real.pi) (hDinf_lt_D0 : D_inf < D₀)
    (Ω θ₀ ω₀ : Fin N → ℝ)
    (hθ₀ : ∑ i : Fin N, ∑ j : Fin N, (θ₀ i - θ₀ j) ^ 2 < (1 / 8) * D₀ ^ 2) :
    ∃ K₀ > 0, ∀ K ≥ K₀,
      KuramotoSyncAssumption A hA (K ^ (-2 : ℤ)) K (K ^ (-2 : ℤ)) D₀ D_inf Ω θ₀ ω₀ := by
  have hne : (edgeFinset A).Nonempty := edgeFinset_nonempty_of_connected hA hconn hN
  have hal : 0 < minWeight A := minWeight_pos_of_nonempty hne
  have hau : 0 < maxWeight A := maxWeight_pos_of_nonempty hne
  have hsinD0 : 0 < Real.sin D₀ := Real.sin_pos_of_pos_of_lt_pi hD0_pos hD0_lt
  have hcosDinf : 0 < Real.cos D_inf :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], hDinf_lt⟩
  have hsinDinf : 0 < Real.sin D_inf :=
    Real.sin_pos_of_pos_of_lt_pi hDinf_pos (lt_trans hDinf_lt (by linarith [Real.two_le_pi]))
  have hden : 0 < 1 + (graphDiam A hA : ℝ) * (complEdgeCard A : ℝ) :=
    one_add_graphDiam_mul_complEdgeCard_pos A hA
  obtain ⟨K₁, _, hK₁⟩ := exists_phaseEnergy_scaling_lt (ω₀ := ω₀) hθ₀
  obtain ⟨K₂, _, hK₂⟩ := exists_sqrt_coupling_scaling_lt hden hal hD0_pos hsinD0
  obtain ⟨K₃, _, hK₃⟩ := exists_mK_scaling_lt hden hal hau hD0_pos hsinD0 hcosDinf
  obtain ⟨K₄, _, hK₄⟩ :=
    exists_phaseBoundConst_scaling_lt hA hal hau hD0_pos hsinD0 hDinf_pos Ω
  obtain ⟨K₅, _, hK₅⟩ := exists_sin_scaling_lt hden hal hau hsinDinf hcosDinf
  obtain ⟨K₆, _, hK₆⟩ := exists_K_sin_scaling_lt hau hsinDinf
  refine ⟨max 16 (max (max K₁ K₂) (max (max K₃ K₄) (max K₅ K₆))),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun K hK ↦ ?_⟩
  have hK16 : 16 ≤ K := le_trans (le_max_left _ _) hK
  have hK_rest : max (max K₁ K₂) (max (max K₃ K₄) (max K₅ K₆)) ≤ K :=
    le_trans (le_max_right _ _) hK
  have hK12 : max K₁ K₂ ≤ K := le_trans (le_max_left _ _) hK_rest
  have hK3456 : max (max K₃ K₄) (max K₅ K₆) ≤ K := le_trans (le_max_right _ _) hK_rest
  have hK34 : max K₃ K₄ ≤ K := le_trans (le_max_left _ _) hK3456
  have hK56 : max K₅ K₆ ≤ K := le_trans (le_max_right _ _) hK3456
  have hK_pos : 0 < K := by linarith
  obtain ⟨hm_pos, hm_le_256, hα_lt, _, _⟩ := zpow_neg_two_bounds hK16
  have hm_sqrtK : K ^ (-2 : ℤ) * Real.sqrt K < 1 / 8 := by
    have hsqrt_le : Real.sqrt K ≤ K := by nlinarith [Real.sq_sqrt hK_pos.le]
    have hm_eq : K ^ (-2 : ℤ) = (K ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    have hprod : K ^ (-2 : ℤ) * Real.sqrt K ≤ K⁻¹ := by
      calc K ^ (-2 : ℤ) * Real.sqrt K
          ≤ (K ^ 2)⁻¹ * K := by
            rw [hm_eq]
            exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = K⁻¹ := by field_simp [hK_pos.ne']
    have hinv16 : K⁻¹ ≤ 1 / 16 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 16) hK16
    linarith
  exact
    { hm_pos := hm_pos
      hK_pos := hK_pos
      hα_pos := hm_pos
      hα_lt := hα_lt
      hE1_init := hK₁ K (le_trans (le_max_left _ _) hK12)
      hDinf_pos := hDinf_pos
      hDinf_lt := hDinf_lt
      hD0_pos := hD0_pos
      hD0_lt := hD0_lt
      hDinf_lt_D0 := hDinf_lt_D0
      hK_large := hK₂ K (le_trans (le_max_right _ _) hK12)
      hm_sqrtK := hm_sqrtK
      hmK := hK₃ K (le_trans (le_max_left _ _) hK34)
      hC1 := hK₄ K (le_trans (le_max_right _ _) hK34)
      hsinα := hK₅ K (le_trans (le_max_left _ _) hK56)
      hm_lt_one := by linarith
      hK_sinα := hK₆ K (le_trans (le_max_right _ _) hK56) }

/-! ### Concrete Locally Coupled $3$-Node Path Network $P_3$ -/

/-- Symmetric communication weight matrix of a locally coupled (non-complete) $3$-node path
network $P_3$, with positive edge weights $A_{01} = A_{10} = 1$ and $A_{12} = A_{21} = 2$ and
missing non-neighbor edge $A_{02} = A_{20} = 0$. -/
def pathMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
    else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 2
    else 0

/-- Definitional unfolding of `pathMatrix3`. -/
lemma pathMatrix3_def :
    pathMatrix3 =
      Matrix.of fun i j ↦
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
        else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 2
        else 0 :=
  rfl

@[simp, grind =]
lemma pathMatrix3_apply (i j : Fin 3) :
    pathMatrix3 i j =
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then 1
      else if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then 2
      else 0 :=
  rfl

/-- The $3$-node path weight matrix `pathMatrix3` is symmetric and nonnegative, hence satisfies
`WeightedGraph.IsSymmWeight`. -/
theorem isSymmWeight_pathMatrix3 : WeightedGraph.IsSymmWeight pathMatrix3 := by
  refine WeightedGraph.isSymmWeight_of_finite (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rw [pathMatrix3_apply]
    split_ifs <;> norm_num
  · fin_cases i <;> fin_cases j <;> norm_num [pathMatrix3_apply]

/-- The loop-free combinatorial support graph of `pathMatrix3` is connected. -/
theorem connected_pathMatrix3 :
    (WeightedGraph.loopFreeSupportGraph pathMatrix3 isSymmWeight_pathMatrix3).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h01 :
      (WeightedGraph.loopFreeSupportGraph pathMatrix3 isSymmWeight_pathMatrix3).Adj 0 1 := by
    refine (WeightedGraph.loopFreeSupportGraph_adj pathMatrix3 isSymmWeight_pathMatrix3 0 1).mpr
      ⟨by decide, ?_⟩
    rw [pathMatrix3_apply]
    norm_num
  have h12 :
      (WeightedGraph.loopFreeSupportGraph pathMatrix3 isSymmWeight_pathMatrix3).Adj 1 2 := by
    refine (WeightedGraph.loopFreeSupportGraph_adj pathMatrix3 isSymmWeight_pathMatrix3 1 2).mpr
      ⟨by decide, ?_⟩
    rw [pathMatrix3_apply]
    norm_num
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact h12.reachable
  · exact h12.symm.reachable.trans h01.symm.reachable
  · exact h12.symm.reachable
  · exact SimpleGraph.Reachable.refl _

/-- Vertices $0$ and $2$ are not adjacent in the loop-free support graph of `pathMatrix3`,
confirming that `pathMatrix3` is locally coupled rather than all-to-all. -/
theorem not_adj_pathMatrix3_zero_two :
    ¬ (WeightedGraph.loopFreeSupportGraph pathMatrix3 isSymmWeight_pathMatrix3).Adj 0 2 := by
  intro hadj
  have hpos : 0 < pathMatrix3 0 2 :=
    ((WeightedGraph.loopFreeSupportGraph_adj pathMatrix3 isSymmWeight_pathMatrix3 0 2).mp hadj).2
  rw [pathMatrix3_apply] at hpos
  norm_num at hpos

end Papers.arxiv_2404_18487
