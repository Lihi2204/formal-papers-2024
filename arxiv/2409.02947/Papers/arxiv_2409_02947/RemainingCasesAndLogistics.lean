module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muwen Wang, Ghulam Haidar, Faisal
   Yousafzai, Murad Ul Islam Khan, Waseem Sikandar, Asad Ul Islam Khan, "Metric dimensions of
   bicyclic graphs with potential applications in Supply Chain Logistics", arXiv:2409.02947
   (v1), https://arxiv.org/abs/2409.02947. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02947.Defs

import Papers.arxiv_2409_02947.MotivationAndBounds
import Papers.arxiv_2409_02947.ResolvingFamilies
import Papers.arxiv_2409_02947.ZeroAndFirstCases

/-!
# Metric Dimension of $\mathcal{C}_{p, q, r}$: Theorems 3--4, Corollary, and Logistics Application

This module completes the formalization of Section 2 and Section 3 of Wang--Haidar--Yousafzai--
Khan--Sikandar--Khan (`arXiv:2409.02947v1`):

1. **Theorem 3 (`p > q, p > r` or `r > q, r > p`, `paper.tex:1256-1418`)**:
   `bicyclicTypeIII_metricDim_of_max_left` and `bicyclicTypeIII_metricDim_of_max_right` prove
   $\beta(\mathcal{C}_{p, q, r}) = 2$.
2. **Family D2 and Theorem 4 (`p = r`, `paper.tex:1420-1646`)**:
   `isMetricGenerator_bicyclicTypeIII_familyD2` constructs the 3-element metric basis
   $\{v_1, v_2, v_{\lfloor (q-r)/2 \rfloor + p + 1}\}$ for `2 ≤ p = r`, `q - r ∈ {2, 4}`, and
   `bicyclicTypeIII_metricDim_of_outer_eq` proves $\beta(\mathcal{C}_{p, q, p}) = 3$ when
   `q - p ∈ {2, 4}` and `2` otherwise.
3. **Corollary (`\Theta_{p, p+2, p}`, `paper.tex:1648-1653`)**:
   `metricDim_thetaGraph_k_k2_k_eq_three` establishes $\beta(\Theta_{p, p+2, p}) = 3$ for
   all `p ≥ 2`.
4. **Agricultural Supply Chain Logistics (`\mathcal{C}_{5, 3, 4}`, `paper.tex:1656-1884`)**:
   `logisticsGraph`, `logisticsGraph_isBicyclic`, `isMetricGenerator_logisticsGraph_basis`
   (verifying $\{v_1, v_4\}$ as a landmark resolving set), and `logisticsGraph_metricDim`.
-/

public section

namespace Papers.arxiv_2409_02947

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Theorem 3 ($p > q, p > r$ and $r > q, r > p$) -/

private def thetaGraphCongr {k : ℕ} {a b : Fin k → ℕ} (h : a = b) :
    thetaGraph a ≃g thetaGraph b := by
  subst h; exact SimpleGraph.Iso.refl

private lemma fin3_cases (e : Fin 3) : e = 0 ∨ e = 1 ∨ e = 2 := by
  simp only [Fin.ext_iff]; omega

private def bicyclicTypeIII_iso_swap_mid_right {p q r : ℕ} (hq : 2 ≤ q) :
    bicyclicTypeIII p q r ≃g bicyclicTypeIII p (r + 2) (q - 2) :=
  let hcomp : ![p + 1, q - 1, r + 1] ∘ Equiv.swap (1 : Fin 3) 2 =
      ![p + 1, (r + 2) - 1, (q - 2) + 1] := by
    funext e
    rcases fin3_cases e with rfl | rfl | rfl <;> simp [Equiv.swap_apply_def]; omega
  (bicyclicTypeIIIIsoThetaGraph p q r hq).trans
    ((thetaGraphPerm ![p + 1, q - 1, r + 1] (Equiv.swap 1 2)).trans
      ((thetaGraphCongr hcomp).trans
        (bicyclicTypeIIIIsoThetaGraph p (r + 2) (q - 2) (by omega)).symm))

private theorem bicyclicTypeIII_metricDim_of_max_left_ge {p q r : ℕ}
    (hq : 2 ≤ q) (hqp : q < p) (hrp : r < p) (hrq : r ≤ q) :
    (bicyclicTypeIII p q r).metricDim = 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    exact bicyclicTypeIII_metricDim_of_right_zero (by omega) hq
  · have hr1 : 1 ≤ r := by omega
    refine le_antisymm ?_
      (two_le_metricDim_bicyclicTypeIII hq (fun _ ↦ by omega) (fun _ ↦ by omega))
    by_cases hlt : q ≤ r + 1
    · let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨(p + q) / 2 - 1, by omega⟩}
      have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set (Fin (p + q + r))) := by
        simpa [S] using isMetricGenerator_bicyclicTypeIII_familyE
          hr1 hq hlt (Or.inl (by omega)) (by omega) (by omega) (by omega)
      exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
    · by_cases hqr2 : q = r + 2
      · let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨p + 1, by omega⟩}
        have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set (Fin (p + q + r))) := by
          simpa [S] using isMetricGenerator_bicyclicTypeIII_familyB1 hr1 hrp hqr2 (by omega)
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · have hqr3 : r + 3 ≤ q := by omega
        let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨(p + r) / 2, by omega⟩}
        have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set (Fin (p + q + r))) := by
          simpa [S] using isMetricGenerator_bicyclicTypeIII_familyA
            hr1 hrp hqr3 (by omega) (by omega)
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two

/-- Theorem 3 (`paper.tex:1256-1258`): For $\mathcal{C}_{p, q, r}$ with `2 ≤ q`, $q < p$, and
$r < p$, $\beta(\mathcal{C}_{p, q, r}) = 2$. -/
theorem bicyclicTypeIII_metricDim_of_max_left {p q r : ℕ}
    (hq : 2 ≤ q) (hqp : q < p) (hrp : r < p) :
    (bicyclicTypeIII p q r).metricDim = 2 := by
  by_cases hrq : r ≤ q
  · exact bicyclicTypeIII_metricDim_of_max_left_ge hq hqp hrp hrq
  · rw [(bicyclicTypeIII_iso_swap_mid_right hq).metricDim_eq]
    by_cases hq2 : q = 2
    · subst hq2
      exact bicyclicTypeIII_metricDim_of_right_zero (by omega) (by omega)
    · by_cases hlt : p < r + 2
      · exact bicyclicTypeIII_metricDim_of_lt_lt (by omega) hlt
      · by_cases heq : p = r + 2
        · have hdim := bicyclicTypeIII_metricDim_of_eq_left
            (p := p) (q := r + 2) (r := q - 2) (by omega) (fun _ ↦ by omega) heq
          simp only [show r + 2 ≠ q - 2 + 2 by omega, ↓reduceIte] at hdim
          exact hdim
        · exact bicyclicTypeIII_metricDim_of_max_left_ge (by omega) (by omega) (by omega) (by omega)

/-- Theorem 3 (`paper.tex:1256-1258`, symmetric form): For $\mathcal{C}_{p, q, r}$ with `2 ≤ q`,
$q < r$, and $p < r$, $\beta(\mathcal{C}_{p, q, r}) = 2$. -/
theorem bicyclicTypeIII_metricDim_of_max_right {p q r : ℕ}
    (hq : 2 ≤ q) (hqr : q < r) (hpr : p < r) :
    (bicyclicTypeIII p q r).metricDim = 2 := by
  rw [bicyclicTypeIII_metricDim_comm]
  exact bicyclicTypeIII_metricDim_of_max_left hq hqr hpr

/-! ### 2. Family D2 and Theorem 4 ($p = r$) -/

private lemma familyD2_arm1_arm2_ne {p k j₁ j₂ : ℕ} (hj1 : j₁ < p + 2 * k)
    (hx : min (2 + j₁) (2 * p + 2 * k + 2 - (2 + j₁)) = j₂ + 2)
    (hy : min (3 + j₁) (2 * p + 2 * k + 2 - (3 + j₁)) = min (j₂ + 3) (2 * p - 1 - j₂))
    (hz : (j₁ - k) + (k - j₁) = k + 2 + j₂) : False := by
  omega

private lemma familyD2_formulas_inj {p k : ℕ} {a : Fin 3 → ℕ}
    (ha0' : a 0 - 1 = p) (ha1' : a 1 - 1 = p + 2 * k) (ha2' : a 2 - 1 = p)
    (hp : 2 ≤ p) (hk : k ≤ 1)
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → ℕ × ℕ × ℕ)
    (hf_inl0 : f (Sum.inl 0) = (1, 2, k + 1))
    (hf_inl1 : f (Sum.inl 1) = (p, p - 1, p + k))
    (hf0 : ∀ i : Fin (a 0 - 1), f (Sum.inr ⟨0, i⟩) =
      (i.1, (i.1 - 1) + (1 - i.1), min (k + 2 + i.1) (2 * p + k - i.1)))
    (hf1 : ∀ i : Fin (a 1 - 1), f (Sum.inr ⟨1, i⟩) =
      (min (2 + i.1) (2 * p + 2 * k + 2 - (2 + i.1)),
       min (3 + i.1) (2 * p + 2 * k + 2 - (3 + i.1)),
       (i.1 - k) + (k - i.1)))
    (hf2 : ∀ i : Fin (a 2 - 1), f (Sum.inr ⟨2, i⟩) =
      (i.1 + 2, min (i.1 + 3) (2 * p - 1 - i.1), k + 2 + i.1)) :
    Function.Injective f := by
  refine injective_of_theta_formulas ha0' ha1' ha2' f (1, 2, k + 1) (p, p - 1, p + k)
    (fun i ↦ (i, (i - 1) + (1 - i), min (k + 2 + i) (2 * p + k - i)))
    (fun i ↦ (min (2 + i) (2 * p + 2 * k + 2 - (2 + i)),
      min (3 + i) (2 * p + 2 * k + 2 - (3 + i)), (i - k) + (k - i)))
    (fun i ↦ (i + 2, min (i + 3) (2 * p - 1 - i), k + 2 + i))
    hf_inl0 hf_inl1 hf0 hf1 hf2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ne_eq, Prod.mk.injEq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq, Prod.mk.injEq]; omega
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq, Prod.mk.injEq] at heq
    exact eq_of_min_pair_eq (c₀ := 2) (c₁ := 3)
      (s₀ := 2 * p + 2 * k + 2) (s₁ := 2 * p + 2 * k + 2)
      (i := i₁) (j := i₂) (by omega) (by omega) (by omega) (by omega) (by omega)
      heq.1 heq.2.1
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₀ hj0 j₁ hj1 heq; rw [Prod.mk.injEq, Prod.mk.injEq] at heq; omega
  · intro j₀ hj0 j₂ hj2 heq; rw [Prod.mk.injEq, Prod.mk.injEq] at heq; omega
  · intro j₁ hj1 j₂ hj2 heq
    rw [Prod.mk.injEq, Prod.mk.injEq] at heq
    exact familyD2_arm1_arm2_ne hj1 heq.1 heq.2.1 heq.2.2

private lemma familyD2_hf0_1 {p i : ℕ} (hi : i < p) :
    min ((0 - i) + (i - 0))
        (min (1 + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
             (p + min (p + 1 - (i + 1)) (p + 1 + (i + 1)))) = i := by
  omega

private lemma familyD2_hf0_2 {p i : ℕ} (hp : 2 ≤ p) (hi : i < p) :
    min ((1 - i) + (i - 1))
        (min (2 + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
             ((p - 1) + min (p + 1 - (i + 1)) (p + 1 + (i + 1)))) = (i - 1) + (1 - i) := by
  omega

private lemma familyD2_hf0_3 {p k i : ℕ} (hk : k ≤ 1) (hi : i < p) :
    min ((k + 1) + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
        ((p + k) + min (p + 1 - (i + 1)) (p + 1 + (i + 1))) =
      min (k + 2 + i) (2 * p + k - i) := by
  omega

private lemma familyD2_hf1_1 {p k i : ℕ} (hi : i < p + 2 * k) :
    min (1 + min (i + 1) (p + 1 + (p + 1 + 2 * k - (i + 1))))
        (p + min (p + 1 + 2 * k - (i + 1)) (p + 1 + (i + 1))) =
      min (2 + i) (2 * p + 2 * k + 2 - (2 + i)) := by
  omega

private lemma familyD2_hf1_2 {p k i : ℕ} (hp : 2 ≤ p) (hi : i < p + 2 * k) :
    min (2 + min (i + 1) (p + 1 + (p + 1 + 2 * k - (i + 1))))
        ((p - 1) + min (p + 1 + 2 * k - (i + 1)) (p + 1 + (i + 1))) =
      min (3 + i) (2 * p + 2 * k + 2 - (3 + i)) := by
  omega

private lemma familyD2_hf1_3 {p k i : ℕ} (hp : 2 ≤ p) (hk : k ≤ 1) (hi : i < p + 2 * k) :
    min ((k - i) + (i - k))
        (min ((k + 1) + min (i + 1) (p + 1 + (p + 1 + 2 * k - (i + 1))))
             ((p + k) + min (p + 1 + 2 * k - (i + 1)) (p + 1 + (i + 1)))) =
      (i - k) + (k - i) := by
  omega

private lemma familyD2_hf2_1 {p i : ℕ} (hi : i < p) :
    min (1 + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
        (p + min (p + 1 - (i + 1)) (p + 1 + (i + 1))) = i + 2 := by
  omega

private lemma familyD2_hf2_2 {p i : ℕ} (hp : 2 ≤ p) (hi : i < p) :
    min (2 + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
        ((p - 1) + min (p + 1 - (i + 1)) (p + 1 + (i + 1))) = min (i + 3) (2 * p - 1 - i) := by
  omega

private lemma familyD2_hf2_3 {p k i : ℕ} (hi : i < p) :
    min ((k + 1) + min (i + 1) (p + 1 + (p + 1 - (i + 1))))
        ((p + k) + min (p + 1 - (i + 1)) (p + 1 + (i + 1))) = k + 2 + i := by
  omega

private lemma familyD2_inl0 {p k : ℕ} (hp : 2 ≤ p) :
    (min 1 (p + (p + 1)), min 2 ((p - 1) + (p + 1)), min (k + 1) ((p + k) + (p + 1))) =
      (1, 2, k + 1) := by
  rw [Prod.mk.injEq, Prod.mk.injEq]
  omega

private lemma familyD2_inl1 {p k : ℕ} :
    (min (1 + (p + 1)) p, min (2 + (p + 1)) (p - 1), min ((k + 1) + (p + 1)) (p + k)) =
      (p, p - 1, p + k) := by
  rw [Prod.mk.injEq, Prod.mk.injEq]
  omega

private lemma familyD2_hd0_x1 (p : ℕ) : min (0 + 1) (p + 1 + (p + 1 - (0 + 1))) = 1 := by omega
private lemma familyD2_hd1_x1 (p : ℕ) : min (p + 1 - (0 + 1)) (p + 1 + (0 + 1)) = p := by omega
private lemma familyD2_hd0_x2 {p : ℕ} (hp : 2 ≤ p) :
    min (1 + 1) (p + 1 + (p + 1 - (1 + 1))) = 2 := by omega
private lemma familyD2_hd1_x2 (p : ℕ) :
    min (p + 1 - (1 + 1)) (p + 1 + (1 + 1)) = p - 1 := by omega
private lemma familyD2_hd0_x3 (p k : ℕ) :
    min (k + 1) (p + 1 + (p + 1 + 2 * k - (k + 1))) = k + 1 := by omega
private lemma familyD2_hd1_x3 (p k : ℕ) :
    min (p + 1 + 2 * k - (k + 1)) (p + 1 + (k + 1)) = p + k := by omega

/-- Resolving set $\{v_1, v_2, v_{p+2+k}\}$ for `bicyclicTypeIII p q r` in Theorem 4 Part 1
(`2 ≤ p = r`, `k ≤ 1`, `q = p + 2 + 2 * k`). -/
theorem isMetricGenerator_bicyclicTypeIII_familyD2 {p q r k : ℕ}
    (hp : 2 ≤ p) (hk : k ≤ 1) (hq : q = p + 2 + 2 * k) (hpr : r = p) :
    (bicyclicTypeIII p q r).IsMetricGenerator
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨p + 1 + k, by omega⟩} : Set (Fin (p + q + r))) := by
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 3 → ℕ, a = ![p + 1, q - 1, r + 1] := ⟨_, rfl⟩
  obtain ⟨ha0, ha1_raw, ha2_raw, ha0', ha1_raw', ha2_raw'⟩ :=
    theta_pqr_arms_spec p q r (by omega) a ha_eq
  have ha1 : a 1 = p + 1 + 2 * k := by omega
  have ha2 : a 2 = p + 1 := by rw [ha2_raw, hpr]
  have ha1' : a 1 - 1 = p + 2 * k := by omega
  have ha2' : a 2 - 1 = p := by rw [ha2_raw', hpr]
  have hma : thetaMinArm a = p + 1 :=
    thetaMinArm_eq_of_arms (by rw [ha0]) (by rw [ha1]; omega) (by rw [ha2]) (Or.inl ha0)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (a 0 - 1), i₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (a 0 - 1), i₁.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨jₖ, hjₖ⟩ : ∃ jₖ : Fin (a 1 - 1), jₖ.1 = k := ⟨⟨k, by omega⟩, rfl⟩
  refine isMetricGenerator_bicyclicTypeIII_triple_of_arm_heq (by omega) a ha_eq
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₀ hi₀)
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₁ hi₁)
    (bicyclicToTheta_arm1_heq (by omega) a ha_eq (by omega) jₖ hjₖ) ?_
  have hd0_x1 : thetaArmDist0 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₀]; exact familyD2_hd0_x1 p
  have hd1_x1 : thetaArmDist1 a (Sum.inr ⟨0, i₀⟩) = p := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₀]; exact familyD2_hd1_x1 p
  have hd0_x2 : thetaArmDist0 a (Sum.inr ⟨0, i₁⟩) = 2 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₁]; exact familyD2_hd0_x2 hp
  have hd1_x2 : thetaArmDist1 a (Sum.inr ⟨0, i₁⟩) = p - 1 := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₁]; exact familyD2_hd1_x2 p
  have hd0_x3 : thetaArmDist0 a (Sum.inr ⟨1, jₖ⟩) = k + 1 := by
    rw [thetaArmDist0_inr_eq ha1, hma, hjₖ]; exact familyD2_hd0_x3 p k
  have hd1_x3 : thetaArmDist1 a (Sum.inr ⟨1, jₖ⟩) = p + k := by
    rw [thetaArmDist1_inr_eq ha1, hma, hjₖ]; exact familyD2_hd1_x3 p k
  have hf_inl0 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨1, jₖ⟩) (Sum.inl 0)) = (1, 2, k + 1) := by
    rw [thetaDist_triple_inl_zero i₀ i₁ jₖ
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 hma]
    exact familyD2_inl0 hp
  have hf_inl1 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨1, jₖ⟩) (Sum.inl 1)) = (p, p - 1, p + k) := by
    rw [thetaDist_triple_inl_one i₀ i₁ jₖ
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 hma]
    exact familyD2_inl1
  have hf0 : ∀ i : Fin (a 0 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨1, jₖ⟩) (Sum.inr ⟨0, i⟩)) =
      (i.1, (i.1 - 1) + (1 - i.1), min (k + 2 + i.1) (2 * p + k - i.1)) := fun i ↦ by
    have hi := i.2.trans_eq ha0'
    rw [thetaDist_triple_same_same_ne (by decide) i₀ i₁ jₖ i hi₀ hi₁
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 ha0 hma]
    exact Prod.ext (familyD2_hf0_1 hi)
      (Prod.ext (familyD2_hf0_2 hp hi) (familyD2_hf0_3 hk hi))
  have hf1 : ∀ i : Fin (a 1 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨1, jₖ⟩) (Sum.inr ⟨1, i⟩)) =
      (min (2 + i.1) (2 * p + 2 * k + 2 - (2 + i.1)),
       min (3 + i.1) (2 * p + 2 * k + 2 - (3 + i.1)),
       (i.1 - k) + (k - i.1)) := fun i ↦ by
    have hi := i.2.trans_eq ha1'
    rw [thetaDist_triple_ne_ne_same (by decide) i₀ i₁ jₖ i hjₖ
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 ha1 hma]
    exact Prod.ext (familyD2_hf1_1 hi)
      (Prod.ext (familyD2_hf1_2 hp hi) (familyD2_hf1_3 hp hk hi))
  have hf2 : ∀ i : Fin (a 2 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨1, jₖ⟩) (Sum.inr ⟨2, i⟩)) =
      (i.1 + 2, min (i.1 + 3) (2 * p - 1 - i.1), k + 2 + i.1) := fun i ↦ by
    have hi := i.2.trans_eq ha2'
    rw [thetaDist_triple_ne_ne_ne (by decide) (by decide) i₀ i₁ jₖ i
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 ha2 hma]
    exact Prod.ext (familyD2_hf2_1 hi)
      (Prod.ext (familyD2_hf2_2 hp hi) (familyD2_hf2_3 hi))
  exact familyD2_formulas_inj ha0' ha1' ha2' hp hk
    (fun z ↦ (thetaDist a (Sum.inr ⟨0, i₀⟩) z,
      thetaDist a (Sum.inr ⟨0, i₁⟩) z, thetaDist a (Sum.inr ⟨1, jₖ⟩) z))
    hf_inl0 hf_inl1 hf0 hf1 hf2

private theorem isMetricGenerator_outer_eq_131 :
    (bicyclicTypeIII 1 3 1).IsMetricGenerator
      ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} : Set (Fin (1 + 3 + 1))) := by
  refine isMetricGenerator_bicyclicTypeIII_triple_of_thetaDist (by decide) rfl rfl rfl ?_
  have h : ∀ x y : Fin 2 ⊕ Σ e : Fin 3, Fin (![1 + 1, 3 - 1, 1 + 1] e - 1),
      (thetaDist ![1 + 1, 3 - 1, 1 + 1] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) x,
       thetaDist ![1 + 1, 3 - 1, 1 + 1] (Sum.inl 0) x,
       thetaDist ![1 + 1, 3 - 1, 1 + 1] (Sum.inr ⟨1, ⟨0, by decide⟩⟩) x) =
      (thetaDist ![1 + 1, 3 - 1, 1 + 1] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) y,
       thetaDist ![1 + 1, 3 - 1, 1 + 1] (Sum.inl 0) y,
       thetaDist ![1 + 1, 3 - 1, 1 + 1] (Sum.inr ⟨1, ⟨0, by decide⟩⟩) y) → x = y := by
    decide
  exact fun _ _ heq ↦ h _ _ heq

private theorem isMetricGenerator_outer_eq_151 :
    (bicyclicTypeIII 1 5 1).IsMetricGenerator
      ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} : Set (Fin (1 + 5 + 1))) := by
  refine isMetricGenerator_bicyclicTypeIII_triple_of_thetaDist (by decide) rfl rfl rfl ?_
  have h : ∀ x y : Fin 2 ⊕ Σ e : Fin 3, Fin (![1 + 1, 5 - 1, 1 + 1] e - 1),
      (thetaDist ![1 + 1, 5 - 1, 1 + 1] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) x,
       thetaDist ![1 + 1, 5 - 1, 1 + 1] (Sum.inl 0) x,
       thetaDist ![1 + 1, 5 - 1, 1 + 1] (Sum.inr ⟨1, ⟨1, by decide⟩⟩) x) =
      (thetaDist ![1 + 1, 5 - 1, 1 + 1] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) y,
       thetaDist ![1 + 1, 5 - 1, 1 + 1] (Sum.inl 0) y,
       thetaDist ![1 + 1, 5 - 1, 1 + 1] (Sum.inr ⟨1, ⟨1, by decide⟩⟩) y) → x = y := by
    decide
  exact fun _ _ heq ↦ h _ _ heq

private theorem isMetricGenerator_outer_eq_121 :
    (bicyclicTypeIII 1 2 1).IsMetricGenerator
      ({⟨0, by decide⟩, ⟨1, by decide⟩} : Set (Fin (1 + 2 + 1))) := by
  refine isMetricGenerator_bicyclicTypeIII_pair_of_thetaDist (by decide) rfl rfl ?_
  have h : ∀ x y : Fin 2 ⊕ Σ e : Fin 3, Fin (![1 + 1, 2 - 1, 1 + 1] e - 1),
      (thetaDist ![1 + 1, 2 - 1, 1 + 1] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) x,
       thetaDist ![1 + 1, 2 - 1, 1 + 1] (Sum.inl 0) x) =
      (thetaDist ![1 + 1, 2 - 1, 1 + 1] (Sum.inr ⟨0, ⟨0, by decide⟩⟩) y,
       thetaDist ![1 + 1, 2 - 1, 1 + 1] (Sum.inl 0) y) → x = y := by
    decide
  exact fun _ _ heq ↦ h _ _ heq

/-- Theorem 4 (`paper.tex:1420-1430`): For $\mathcal{C}_{p, q, r}$ with `1 ≤ p = r` and `2 ≤ q`,
$\beta(\mathcal{C}_{p, q, r}) = 3$ if $q = r + 2$ or $q = r + 4$, and `2` otherwise. -/
theorem bicyclicTypeIII_metricDim_of_outer_eq {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) (hpr : p = r) :
    (bicyclicTypeIII p q r).metricDim = if q = r + 2 ∨ q = r + 4 then 3 else 2 := by
  by_cases hq24 : q = r + 2 ∨ q = r + 4
  · simp only [hq24, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · by_cases hp1 : p = 1
      · subst hp1
        have hr1 : r = 1 := hpr.symm
        subst hr1
        rcases hq24 with hq3 | hq5
        · subst hq3
          let S : Finset (Fin (1 + 3 + 1)) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}
          have hgen : (bicyclicTypeIII 1 3 1).IsMetricGenerator (S : Set _) := by
            simpa [S] using isMetricGenerator_outer_eq_131
          have hcard : S.card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
          exact (metricDim_le_of_isMetricGenerator hgen).trans hcard
        · subst hq5
          let S : Finset (Fin (1 + 5 + 1)) := {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩}
          have hgen : (bicyclicTypeIII 1 5 1).IsMetricGenerator (S : Set _) := by
            simpa [S] using isMetricGenerator_outer_eq_151
          have hcard : S.card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
          exact (metricDim_le_of_isMetricGenerator hgen).trans hcard
      · have hp2 : 2 ≤ p := by omega
        rcases hq24 with hq2 | hq4
        · let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨p + 1, by omega⟩}
          have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set _) := by
            simpa [S] using isMetricGenerator_bicyclicTypeIII_familyD2
              (k := 0) hp2 (by omega) (by omega) hpr.symm
          have hcard : S.card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
          exact (metricDim_le_of_isMetricGenerator hgen).trans hcard
        · let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨p + 2, by omega⟩}
          have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set _) := by
            simpa [S] using isMetricGenerator_bicyclicTypeIII_familyD2
              (k := 1) hp2 (by omega) (by omega) hpr.symm
          have hcard : S.card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
          exact (metricDim_le_of_isMetricGenerator hgen).trans hcard
    · rcases hq24 with rfl | rfl
      · rw [← hpr]
        exact three_le_metricDim_bicyclicTypeIII_of_eq_two hp
      · rw [← hpr]
        exact three_le_metricDim_bicyclicTypeIII_of_eq_four hp
  · simp only [hq24, ↓reduceIte]
    refine le_antisymm ?_
      (two_le_metricDim_bicyclicTypeIII hq (fun _ ↦ by omega) (fun _ ↦ by omega))
    by_cases hgt : r + 3 ≤ q
    · let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨p + 1, by omega⟩}
      have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set _) := by
        simpa [S] using isMetricGenerator_bicyclicTypeIII_familyB2
          hp hpr.symm (by omega) (by omega)
      exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
    · by_cases h12 : p = 1 ∧ q = 2
      · rcases h12 with ⟨rfl, rfl⟩
        have hr1 : r = 1 := hpr.symm
        subst hr1
        let S : Finset (Fin (1 + 2 + 1)) := {⟨0, by decide⟩, ⟨1, by decide⟩}
        have hgen : (bicyclicTypeIII 1 2 1).IsMetricGenerator (S : Set _) := by
          simpa [S] using isMetricGenerator_outer_eq_121
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨(p + q) / 2 - 1, by omega⟩}
        have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set _) := by
          simpa [S] using isMetricGenerator_bicyclicTypeIII_familyE
            (p := p) (q := q) (r := r) (m := (p + q) / 2)
            (by omega) hq (by omega) (Or.inl hpr.symm.le) (by omega) (by omega) (by omega)
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two

/-! ### 3. Corollary ($\Theta_{p, p+2, p}$) -/

/-- Corollary (`paper.tex:1648-1653`): For any `p ≥ 2`, $\beta(\Theta_{p, p+2, p}) = 3$. -/
theorem metricDim_thetaGraph_k_k2_k_eq_three {p : ℕ} (hp : 2 ≤ p) :
    (thetaGraph ![p, p + 2, p]).metricDim = 3 := by
  have hcomp : ![p - 1 + 1, p + 3 - 1, p - 1 + 1] = ![p, p + 2, p] := by
    funext e
    rcases fin3_cases e with rfl | rfl | rfl <;> simp <;> omega
  have hiso : thetaGraph ![p, p + 2, p] ≃g bicyclicTypeIII (p - 1) (p + 3) (p - 1) :=
    (thetaGraphCongr hcomp.symm).trans
      (bicyclicTypeIIIIsoThetaGraph (p - 1) (p + 3) (p - 1) (by omega)).symm
  rw [hiso.metricDim_eq, bicyclicTypeIII_metricDim_of_outer_eq (by omega) (by omega) rfl]
  simp only [show p + 3 = p - 1 + 2 ∨ p + 3 = p - 1 + 4 by omega, ↓reduceIte]

/-! ### 4. Section 3 Agricultural Supply Chain Logistics ($\mathcal{C}_{5, 3, 4}$) -/

/-- The 12-field agricultural supply chain logistics network (`paper.tex:1656-1884`, Figures
`\ref{application01}` and `\ref{application}`), modeled as $\mathcal{C}_{5, 3, 4}$ on `Fin 12`
with ground-truck cycle $v_1 \dots v_8$ and aerial-drone cycle $v_6 \dots v_{12}$ overlapping on
$\{v_6, v_7, v_8\}$. -/
@[expose] def logisticsGraph : SimpleGraph (Fin 12) :=
  bicyclicTypeIII 5 3 4

/-- Decidable adjacency instance for `logisticsGraph`. -/
instance instDecidableRelLogisticsGraphAdj : DecidableRel logisticsGraph.Adj :=
  instDecidableRelBicyclicTypeIIIAdj 5 3 4

/-- `logisticsGraph` is a finite bicyclic graph (`12` vertices and `13` edges). -/
theorem logisticsGraph_isBicyclic : logisticsGraph.IsBicyclic :=
  bicyclicTypeIII_isBicyclic (p := 5) (q := 3) (r := 4)
    (by decide) (fun h ↦ by cases h) (fun h ↦ by cases h)

/-- The landmark subset $\{v_1, v_4\}$ (0-indexed `{0, 3}`) is a metric generator for
`logisticsGraph` (`paper.tex:1871`). -/
theorem isMetricGenerator_logisticsGraph_basis :
    logisticsGraph.IsMetricGenerator ({⟨0, by decide⟩, ⟨3, by decide⟩} : Set (Fin 12)) := by
  simpa [logisticsGraph] using isMetricGenerator_bicyclicTypeIII_familyE
    (p := 5) (q := 3) (r := 4) (m := 4)
    (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega) (by omega)

/-- Exact metric dimension $\beta(\mathcal{C}_{5, 3, 4}) = 2$ for the Section 3 logistics network
(`paper.tex:1871`). -/
theorem logisticsGraph_metricDim : logisticsGraph.metricDim = 2 :=
  bicyclicTypeIII_metricDim_of_max_left (by omega) (by omega) (by omega)

end Papers.arxiv_2409_02947
