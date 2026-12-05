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

/-!
# Metric Dimension of $\mathcal{C}_{p, q, r}$: Boundary Cases ($r = 0$, $p = 0$) and Theorems 1--2

This module formalizes the first three main results of Section 2 of Wang--Haidar--Yousafzai--
Khan--Sikandar--Khan (`arXiv:2409.02947v1`):

1. **Boundary theorem (`r = 0` or `p = 0`, `paper.tex:776-855`)**:
   `bicyclicTypeIII_metricDim_of_right_zero` and `bicyclicTypeIII_metricDim_of_left_zero` prove
   $\beta(\mathcal{C}_{p, q, 0}) = 2$ for `1 ≤ p`, `2 ≤ q` (including the degenerate unicyclic
   edge case `q = 2`, $\mathcal{C}_{p, 2, 0} \simeq \mathcal{C}_{p+2}$).
2. **Theorem 1 (`r < p < q` and `p < r < q`, `paper.tex:860-1077`)**:
   `bicyclicTypeIII_metricDim_of_lt_lt` and `bicyclicTypeIII_metricDim_of_lt_lt_symm` prove
   $\beta(\mathcal{C}_{p, q, r}) = 2$.
3. **Theorem 2 (`p = q` or `r = q`, `paper.tex:1079-1254`)**:
   `bicyclicTypeIII_metricDim_of_eq_left` and `bicyclicTypeIII_metricDim_of_eq_right` prove
   $\beta(\mathcal{C}_{p, q, r}) = 3$ when $q - r = 2$ (resp. $q - p = 2$) and `2` otherwise
   (under the bicyclic standing condition `r = 0 → 3 ≤ q`, excluding the unicyclic cycle
   $\mathcal{C}_{2, 2, 0} \simeq \mathcal{C}_4$).

Shared triple-basis helpers (`isMetricGenerator_bicyclicTypeIII_triple_of_arm_heq` and
`thetaDist_triple_*`) are also provided for the `q - r ∈ {2, 4}` metric bases in Theorems 2 and 4.
-/

public section

namespace Papers.arxiv_2409_02947

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Triple-Basis `thetaDist` Helpers -/

/-- Transfers an injective triple-distance map on `thetaGraph a` back to `bicyclicTypeIII p q r`
via `HEq` arm witnesses. -/
lemma isMetricGenerator_bicyclicTypeIII_triple_of_arm_heq {p q r : ℕ} (hq : 2 ≤ q)
    {w₁ w₂ w₃ : Fin (p + q + r)} (a : Fin 3 → ℕ) (ha : a = ![p + 1, q - 1, r + 1])
    {x₁ x₂ x₃ : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)}
    (hx₁ : HEq (bicyclicToTheta p q r hq w₁) x₁)
    (hx₂ : HEq (bicyclicToTheta p q r hq w₂) x₂)
    (hx₃ : HEq (bicyclicToTheta p q r hq w₃) x₃)
    (hinj : Function.Injective fun z ↦
      (thetaDist a x₁ z, thetaDist a x₂ z, thetaDist a x₃ z)) :
    (bicyclicTypeIII p q r).IsMetricGenerator ({w₁, w₂, w₃} : Set (Fin (p + q + r))) := by
  subst ha
  cases eq_of_heq hx₁
  cases eq_of_heq hx₂
  cases eq_of_heq hx₃
  exact isMetricGenerator_bicyclicTypeIII_triple_of_thetaDist hq rfl rfl rfl hinj

/-- Triple `thetaDist` evaluation against the left branch vertex `Sum.inl 0`. -/
lemma thetaDist_triple_inl_zero {a : Fin 3 → ℕ} {e₁ e₂ e₃ : Fin 3}
    (i₁ : Fin (a e₁ - 1)) (i₂ : Fin (a e₂ - 1)) (i₃ : Fin (a e₃ - 1))
    {d01 d11 d02 d12 d03 d13 m : ℕ}
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₂, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₂, i₂⟩) = d12)
    (h03 : thetaArmDist0 a (Sum.inr ⟨e₃, i₃⟩) = d03)
    (h13 : thetaArmDist1 a (Sum.inr ⟨e₃, i₃⟩) = d13)
    (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨e₂, i₂⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨e₃, i₃⟩) (Sum.inl 0)) =
      (min d01 (d11 + m), min d02 (d12 + m), min d03 (d13 + m)) := by
  rw [thetaDist_inr_inl, thetaDist_inr_inl, thetaDist_inr_inl,
    h01, h11, h02, h12, h03, h13, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
    hma, add_zero, add_zero, add_zero]

/-- Triple `thetaDist` evaluation against the right branch vertex `Sum.inl 1`. -/
lemma thetaDist_triple_inl_one {a : Fin 3 → ℕ} {e₁ e₂ e₃ : Fin 3}
    (i₁ : Fin (a e₁ - 1)) (i₂ : Fin (a e₂ - 1)) (i₃ : Fin (a e₃ - 1))
    {d01 d11 d02 d12 d03 d13 m : ℕ}
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₂, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₂, i₂⟩) = d12)
    (h03 : thetaArmDist0 a (Sum.inr ⟨e₃, i₃⟩) = d03)
    (h13 : thetaArmDist1 a (Sum.inr ⟨e₃, i₃⟩) = d13)
    (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨e₂, i₂⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨e₃, i₃⟩) (Sum.inl 1)) =
      (min (d01 + m) d11, min (d02 + m) d12, min (d03 + m) d13) := by
  rw [thetaDist_inr_inl, thetaDist_inr_inl, thetaDist_inr_inl,
    h01, h11, h02, h12, h03, h13, thetaArmDist0_inl_one, thetaArmDist1_inl_one,
    hma, add_zero, add_zero, add_zero]

/-- Triple `thetaDist` evaluation on the common arm of `x₁, x₂` (with `x₃` on a different arm). -/
lemma thetaDist_triple_same_same_ne {a : Fin 3 → ℕ} {e e₃ : Fin 3} (hne : e₃ ≠ e)
    (i₁ i₂ : Fin (a e - 1)) (i₃ : Fin (a e₃ - 1)) (i : Fin (a e - 1))
    {k₁ k₂ d01 d11 d02 d12 d03 d13 n m : ℕ}
    (hk1 : i₁.1 = k₁) (hk2 : i₂.1 = k₂)
    (h01 : thetaArmDist0 a (Sum.inr ⟨e, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e, i₂⟩) = d12)
    (h03 : thetaArmDist0 a (Sum.inr ⟨e₃, i₃⟩) = d03)
    (h13 : thetaArmDist1 a (Sum.inr ⟨e₃, i₃⟩) = d13)
    (ha : a e = n) (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e, i₁⟩) (Sum.inr ⟨e, i⟩),
      thetaDist a (Sum.inr ⟨e, i₂⟩) (Sum.inr ⟨e, i⟩),
      thetaDist a (Sum.inr ⟨e₃, i₃⟩) (Sum.inr ⟨e, i⟩)) =
      (min ((k₁ - i.1) + (i.1 - k₁))
           (min (d01 + min (i.1 + 1) (m + (n - (i.1 + 1))))
                (d11 + min (n - (i.1 + 1)) (m + (i.1 + 1)))),
       min ((k₂ - i.1) + (i.1 - k₂))
           (min (d02 + min (i.1 + 1) (m + (n - (i.1 + 1))))
                (d12 + min (n - (i.1 + 1)) (m + (i.1 + 1)))),
       min (d03 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d13 + min (n - (i.1 + 1)) (m + (i.1 + 1)))) := by
  rw [thetaDist_inr_inr_same, thetaDist_inr_inr_same, thetaDist_inr_inr_ne _ hne,
    h01, h11, h02, h12, h03, h13, thetaArmDist0_inr_eq ha, thetaArmDist1_inr_eq ha,
    hma, hk1, hk2, nat_dist_eq, nat_dist_eq]

/-- Triple `thetaDist` evaluation on the arm of `x₃` (with `x₁, x₂` on a different arm). -/
lemma thetaDist_triple_ne_ne_same {a : Fin 3 → ℕ} {e₁ e₃ : Fin 3} (hne : e₁ ≠ e₃)
    (i₁ i₂ : Fin (a e₁ - 1)) (i₃ i : Fin (a e₃ - 1))
    {k₃ d01 d11 d02 d12 d03 d13 n m : ℕ} (hk3 : i₃.1 = k₃)
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₁, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₁, i₂⟩) = d12)
    (h03 : thetaArmDist0 a (Sum.inr ⟨e₃, i₃⟩) = d03)
    (h13 : thetaArmDist1 a (Sum.inr ⟨e₃, i₃⟩) = d13)
    (ha : a e₃ = n) (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e₃, i⟩),
      thetaDist a (Sum.inr ⟨e₁, i₂⟩) (Sum.inr ⟨e₃, i⟩),
      thetaDist a (Sum.inr ⟨e₃, i₃⟩) (Sum.inr ⟨e₃, i⟩)) =
      (min (d01 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d11 + min (n - (i.1 + 1)) (m + (i.1 + 1))),
       min (d02 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d12 + min (n - (i.1 + 1)) (m + (i.1 + 1))),
       min ((k₃ - i.1) + (i.1 - k₃))
           (min (d03 + min (i.1 + 1) (m + (n - (i.1 + 1))))
                (d13 + min (n - (i.1 + 1)) (m + (i.1 + 1))))) := by
  rw [thetaDist_inr_inr_ne _ hne, thetaDist_inr_inr_ne _ hne, thetaDist_inr_inr_same,
    h01, h11, h02, h12, h03, h13, thetaArmDist0_inr_eq ha, thetaArmDist1_inr_eq ha,
    hma, hk3, nat_dist_eq]

/-- Triple `thetaDist` evaluation on an arm disjoint from `x₁, x₂, x₃`. -/
lemma thetaDist_triple_ne_ne_ne {a : Fin 3 → ℕ} {e₁ e₃ e : Fin 3}
    (h1 : e₁ ≠ e) (h3 : e₃ ≠ e)
    (i₁ i₂ : Fin (a e₁ - 1)) (i₃ : Fin (a e₃ - 1)) (i : Fin (a e - 1))
    {d01 d11 d02 d12 d03 d13 n m : ℕ}
    (h01 : thetaArmDist0 a (Sum.inr ⟨e₁, i₁⟩) = d01)
    (h11 : thetaArmDist1 a (Sum.inr ⟨e₁, i₁⟩) = d11)
    (h02 : thetaArmDist0 a (Sum.inr ⟨e₁, i₂⟩) = d02)
    (h12 : thetaArmDist1 a (Sum.inr ⟨e₁, i₂⟩) = d12)
    (h03 : thetaArmDist0 a (Sum.inr ⟨e₃, i₃⟩) = d03)
    (h13 : thetaArmDist1 a (Sum.inr ⟨e₃, i₃⟩) = d13)
    (ha : a e = n) (hma : thetaMinArm a = m) :
    (thetaDist a (Sum.inr ⟨e₁, i₁⟩) (Sum.inr ⟨e, i⟩),
      thetaDist a (Sum.inr ⟨e₁, i₂⟩) (Sum.inr ⟨e, i⟩),
      thetaDist a (Sum.inr ⟨e₃, i₃⟩) (Sum.inr ⟨e, i⟩)) =
      (min (d01 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d11 + min (n - (i.1 + 1)) (m + (i.1 + 1))),
       min (d02 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d12 + min (n - (i.1 + 1)) (m + (i.1 + 1))),
       min (d03 + min (i.1 + 1) (m + (n - (i.1 + 1))))
           (d13 + min (n - (i.1 + 1)) (m + (i.1 + 1)))) := by
  rw [thetaDist_inr_inr_ne _ h1, thetaDist_inr_inr_ne _ h1, thetaDist_inr_inr_ne _ h3,
    h01, h11, h02, h12, h03, h13, thetaArmDist0_inr_eq ha, thetaArmDist1_inr_eq ha, hma]

/-! ### 2. Boundary Theorem ($r = 0$ and $p = 0$) -/

private theorem isMetricGenerator_right_zero_one {q : ℕ} (hq : 3 ≤ q) :
    (bicyclicTypeIII 1 q 0).IsMetricGenerator
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin (1 + q + 0))) := by
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 3 → ℕ, a = ![1 + 1, q - 1, 0 + 1] := ⟨_, rfl⟩
  obtain ⟨ha0, ha1, ha2, ha0', ha1', ha2'⟩ := theta_pqr_arms_spec 1 q 0 (by omega) a ha_eq
  have hma : thetaMinArm a = 1 :=
    thetaMinArm_eq_of_arms (by rw [ha0]; omega) (by rw [ha1]; omega) (by rw [ha2])
      (Or.inr (Or.inr ha2))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (a 0 - 1), i₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hx₂ : HEq (bicyclicToTheta 1 q 0 (by omega) ⟨1, by omega⟩)
      (Sum.inl 0 : Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) := by
    subst ha_eq; rw [bicyclicToTheta_eq_p (by omega) _ rfl]
  refine isMetricGenerator_bicyclicTypeIII_pair_of_arm_heq (by omega) a ha_eq
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₀ hi₀) hx₂ ?_
  have hd0_x1 : thetaArmDist0 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₀]; omega
  have hd1_x1 : thetaArmDist1 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₀]; omega
  have hf_inl0 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 0),
      thetaDist a (Sum.inl 0) (Sum.inl 0)) = (1, 0) := by
    rw [thetaDist_inr_inl, hd0_x1, hd1_x1, thetaArmDist0_inl_zero, thetaArmDist1_inl_zero,
      hma, thetaDist_self]
    exact Prod.ext (by omega) rfl
  have hf_inl1 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 1),
      thetaDist a (Sum.inl 0) (Sum.inl 1)) = (1, 1) := by
    rw [thetaDist_inr_inl, hd0_x1, hd1_x1, thetaArmDist0_inl_one, thetaArmDist1_inl_one,
      hma, thetaDist_inl_inl]
    simp only [Fin.reduceEq, ↓reduceIte, hma]
    exact Prod.ext (by omega) rfl
  have hf0 : ∀ i : Fin (a 0 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inl 0) (Sum.inr ⟨0, i⟩)) = (0, 1) := fun i ↦ by
    have hi := i.2.trans_eq ha0'
    rw [thetaDist_inr_inr_same, thetaDist_inl_inr, hd0_x1, hd1_x1,
      thetaArmDist0_inr_eq ha0, thetaArmDist1_inr_eq ha0,
      thetaArmDist0_inl_zero, thetaArmDist1_inl_zero, hma, hi₀, nat_dist_eq]
    exact Prod.ext (by omega) (by omega)
  have hf1 : ∀ i : Fin (a 1 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inl 0) (Sum.inr ⟨1, i⟩)) =
      (min (i.1 + 2) (1 + (q - 2 - i.1)), min (i.1 + 1) (1 + (q - 2 - i.1))) := fun i ↦ by
    have hi := i.2.trans_eq ha1'
    rw [thetaDist_inr_inr_ne _ (by decide), thetaDist_inl_inr, hd0_x1, hd1_x1,
      thetaArmDist0_inr_eq ha1, thetaArmDist1_inr_eq ha1,
      thetaArmDist0_inl_zero, thetaArmDist1_inl_zero, hma]
    exact Prod.ext (by omega) (by omega)
  have hf2 : ∀ i : Fin (a 2 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inl 0) (Sum.inr ⟨2, i⟩)) = (0, 0) := fun i ↦
    absurd (i.2.trans_eq ha2') (Nat.not_lt_zero _)
  refine injective_of_theta_formulas ha0' ha1' ha2'
    (fun z ↦ (thetaDist a (Sum.inr ⟨0, i₀⟩) z, thetaDist a (Sum.inl 0) z))
    (1, 0) (1, 1) (fun _ ↦ (0, 1))
    (fun i ↦ (min (i + 2) (1 + (q - 2 - i)), min (i + 1) (1 + (q - 2 - i))))
    (fun _ ↦ (0, 0)) hf_inl0 hf_inl1 hf0 hf1 hf2 (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; omega
  · intro i₁ hi1 i₂ hi2 _; omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    exact eq_of_min_add_sub_eq (c₀ := 2) (c₁ := 1) (d₀ := 1) (d₁ := 1) (n := q - 2)
      (i := i₁) (j := i₂) (by omega) (by omega) (by omega) heq.1 heq.2
  · intro i₁ hi1; omega
  · intro j₀ hj0 j₁ hj1 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₀ hj0 j₂ hj2; omega
  · intro j₁ hj1 j₂ hj2; omega

private lemma right_zero_arm0_arm1_ne {p q m j₀ j₁ : ℕ}
    (hm_lo : 2 * m ≤ p) (hm_hi : p ≤ 2 * m + 1) (hj0 : j₀ < p)
    (hx : min j₀ (2 + (p - j₀)) = min (j₁ + 2) (2 + (q - 2 - j₁)))
    (hy : (j₀ - m) + (m - j₀) = min (j₁ + (m + 2)) ((p - m) + (q - 2 - j₁))) : False := by
  set x := min j₀ (2 + (p - j₀))
  set y := (j₀ - m) + (m - j₀)
  have hsum0 : x + y ≤ 2 + p - m := by dsimp only [x, y]; omega
  rcases le_or_gt (j₁ + (m + 2)) ((p - m) + (q - 2 - j₁)) with hcmp | hcmp
  · have hy_eq : y = j₁ + (m + 2) := by rw [hy, min_eq_left hcmp]
    have hx_le : x ≤ j₁ + 2 := by rw [hx]; exact min_le_left _ _
    dsimp only [x, y] at hy_eq hx_le
    omega
  · have hy_eq : y = (p - m) + (q - 2 - j₁) := by rw [hy, min_eq_right hcmp.le]
    have hx_ge : 2 ≤ x := by rw [hx]; omega
    omega

private lemma right_zero_gt_one_formulas_inj {p q m : ℕ} {a : Fin 3 → ℕ}
    (ha0' : a 0 - 1 = p) (ha1' : a 1 - 1 = q - 2) (ha2' : a 2 - 1 = 0)
    (hp : 2 ≤ p) (hm_lo : 2 * m ≤ p) (hm_hi : p ≤ 2 * m + 1)
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → ℕ × ℕ)
    (hf_inl0 : f (Sum.inl 0) = (1, m + 1)) (hf_inl1 : f (Sum.inl 1) = (2, p - m))
    (hf0 : ∀ i : Fin (a 0 - 1), f (Sum.inr ⟨0, i⟩) =
      (min i.1 (2 + (p - i.1)), (i.1 - m) + (m - i.1)))
    (hf1 : ∀ i : Fin (a 1 - 1), f (Sum.inr ⟨1, i⟩) =
      (min (i.1 + 2) (2 + (q - 2 - i.1)), min (i.1 + (m + 2)) ((p - m) + (q - 2 - i.1))))
    (hf2 : ∀ i : Fin (a 2 - 1), f (Sum.inr ⟨2, i⟩) = (0, 0)) :
    Function.Injective f := by
  have hm1 : 1 ≤ m := by omega
  refine injective_of_theta_formulas ha0' ha1' ha2' f (1, m + 1) (2, p - m)
    (fun i ↦ (min i (2 + (p - i)), (i - m) + (m - i)))
    (fun i ↦ (min (i + 2) (2 + (q - 2 - i)), min (i + (m + 2)) ((p - m) + (q - 2 - i))))
    (fun _ ↦ (0, 0)) hf_inl0 hf_inl1 hf0 hf1 hf2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    rcases (by omega : i₁ = i₂ ∨ i₁ + i₂ = 2 + p) with rfl | hsum
    · rfl
    · omega
  · intro i₁ hi1 i₂ hi2 heq
    rw [Prod.mk.injEq] at heq
    exact eq_of_min_add_sub_eq (c₀ := 2) (c₁ := m + 2) (d₀ := 2) (d₁ := p - m) (n := q - 2)
      (i := i₁) (j := i₂) (by omega) (by omega) (by omega) heq.1 heq.2
  · intro i₁ hi1; omega
  · intro j₀ hj0 j₁ hj1 heq
    rw [Prod.mk.injEq] at heq
    exact right_zero_arm0_arm1_ne hm_lo hm_hi hj0 heq.1 heq.2
  · intro j₀ hj0 j₂ hj2; omega
  · intro j₁ hj1 j₂ hj2; omega

private lemma right_zero_hf1_snd (p q m i : ℕ) (hm_lo : 2 * m ≤ p) (hm_hi : p ≤ 2 * m + 1) :
    min (m + 1 + min (i + 1) (1 + (q - 1 - (i + 1))))
        (p - m + min (q - 1 - (i + 1)) (1 + (i + 1))) =
      min (i + (m + 2)) ((p - m) + (q - 2 - i)) := by
  omega

private theorem isMetricGenerator_right_zero_gt_one_aux {p q m : ℕ} (hp : 2 ≤ p) (hq : 3 ≤ q)
    (hm_lo : 2 * m ≤ p) (hm_hi : p ≤ 2 * m + 1) :
    (bicyclicTypeIII p q 0).IsMetricGenerator
      ({⟨0, by omega⟩, ⟨m, by omega⟩} : Set (Fin (p + q + 0))) := by
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 3 → ℕ, a = ![p + 1, q - 1, 0 + 1] := ⟨_, rfl⟩
  obtain ⟨ha0, ha1, ha2, ha0', ha1', ha2'⟩ := theta_pqr_arms_spec p q 0 (by omega) a ha_eq
  have hma : thetaMinArm a = 1 :=
    thetaMinArm_eq_of_arms (by rw [ha0]; omega) (by rw [ha1]; omega) (by rw [ha2])
      (Or.inr (Or.inr ha2))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (a 0 - 1), i₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨iₘ, hiₘ⟩ : ∃ iₘ : Fin (a 0 - 1), iₘ.1 = m := ⟨⟨m, by omega⟩, rfl⟩
  refine isMetricGenerator_bicyclicTypeIII_pair_of_arm_heq (by omega) a ha_eq
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₀ hi₀)
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) iₘ hiₘ) ?_
  have hd0_x1 : thetaArmDist0 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₀]; omega
  have hd1_x1 : thetaArmDist1 a (Sum.inr ⟨0, i₀⟩) = 2 := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₀]; omega
  have hd0_x2 : thetaArmDist0 a (Sum.inr ⟨0, iₘ⟩) = m + 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hiₘ]; omega
  have hd1_x2 : thetaArmDist1 a (Sum.inr ⟨0, iₘ⟩) = p - m := by
    rw [thetaArmDist1_inr_eq ha0, hma, hiₘ]; omega
  have hf_inl0 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inl 0)) = (1, m + 1) :=
    (thetaDist_pair_inl_zero i₀ iₘ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf_inl1 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inl 1)) = (2, p - m) :=
    (thetaDist_pair_inl_one i₀ iₘ hd0_x1 hd1_x1 hd0_x2 hd1_x2 hma).trans
      (Prod.ext (by omega) (by omega))
  have hf0 : ∀ i : Fin (a 0 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨0, i⟩)) =
      (min i.1 (2 + (p - i.1)), (i.1 - m) + (m - i.1)) := fun i ↦ by
    have hi := i.2.trans_eq ha0'
    exact (thetaDist_pair_same_same i₀ iₘ i hi₀ hiₘ
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha0 hma).trans (Prod.ext (by omega) (by omega))
  have hf1 : ∀ i : Fin (a 1 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨1, i⟩)) =
      (min (i.1 + 2) (2 + (q - 2 - i.1)),
       min (i.1 + (m + 2)) ((p - m) + (q - 2 - i.1))) := fun i ↦
    (thetaDist_pair_ne_arm (by decide) (by decide) i₀ iₘ i
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 ha1 hma).trans
      (Prod.ext (by omega) (right_zero_hf1_snd p q m i.1 hm_lo hm_hi))
  have hf2 : ∀ i : Fin (a 2 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨0, iₘ⟩) (Sum.inr ⟨2, i⟩)) = (0, 0) := fun i ↦
    absurd (i.2.trans_eq ha2') (Nat.not_lt_zero _)
  exact right_zero_gt_one_formulas_inj ha0' ha1' ha2' hp hm_lo hm_hi
    (fun z ↦ (thetaDist a (Sum.inr ⟨0, i₀⟩) z, thetaDist a (Sum.inr ⟨0, iₘ⟩) z))
    hf_inl0 hf_inl1 hf0 hf1 hf2

/-- Unnumbered Theorem (`paper.tex:776-778`): For $r = 0$ with $1 \le p$ and $2 \le q$,
$\beta(\mathcal{C}_{p, q, 0}) = 2$. -/
theorem bicyclicTypeIII_metricDim_of_right_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    (bicyclicTypeIII p q 0).metricDim = 2 := by
  by_cases hq2 : q = 2
  · subst hq2
    rw [(bicyclicTypeIIIIsoCycleGraphOfTwoZero p hp).metricDim_eq, metricDim_cycleGraph (by omega)]
  · have hq3 : 3 ≤ q := by omega
    refine le_antisymm ?_
      (two_le_metricDim_bicyclicTypeIII hq (fun h ↦ by omega) (fun _ ↦ ⟨hp, hq3⟩))
    by_cases hp1 : p = 1
    · subst hp1
      let S : Finset (Fin (1 + q + 0)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      have hgen : (bicyclicTypeIII 1 q 0).IsMetricGenerator (S : Set (Fin (1 + q + 0))) := by
        simpa [S] using isMetricGenerator_right_zero_one hq3
      exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
    · have hp2 : 2 ≤ p := by omega
      let S : Finset (Fin (p + q + 0)) := {⟨0, by omega⟩, ⟨p / 2, by omega⟩}
      have hgen : (bicyclicTypeIII p q 0).IsMetricGenerator (S : Set (Fin (p + q + 0))) := by
        simpa [S] using isMetricGenerator_right_zero_gt_one_aux hp2 hq3 (by omega) (by omega)
      exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two

/-- Unnumbered Theorem (`paper.tex:776-778`, symmetric form): For $p = 0$ with $1 \le r$ and
$2 \le q$, $\beta(\mathcal{C}_{0, q, r}) = 2$. -/
theorem bicyclicTypeIII_metricDim_of_left_zero {q r : ℕ} (hr : 1 ≤ r) (hq : 2 ≤ q) :
    (bicyclicTypeIII 0 q r).metricDim = 2 := by
  rw [bicyclicTypeIII_metricDim_comm]
  exact bicyclicTypeIII_metricDim_of_right_zero hr hq

/-! ### 3. Theorem 1 ($r < p < q$ and $p < r < q$) -/

/-- Theorem 1 (`paper.tex:860-863`): For $r < p < q$, $\beta(\mathcal{C}_{p, q, r}) = 2$. -/
theorem bicyclicTypeIII_metricDim_of_lt_lt {p q r : ℕ} (hrp : r < p) (hpq : p < q) :
    (bicyclicTypeIII p q r).metricDim = 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    exact bicyclicTypeIII_metricDim_of_right_zero (by omega) (by omega)
  · have hr1 : 1 ≤ r := by omega
    refine le_antisymm ?_
      (two_le_metricDim_bicyclicTypeIII (by omega) (fun _ ↦ by omega) (fun _ ↦ by omega))
    by_cases hqr2 : q = r + 2
    · let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨p + 1, by omega⟩}
      have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set (Fin (p + q + r))) := by
        simpa [S] using isMetricGenerator_bicyclicTypeIII_familyB1 hr1 hrp hqr2 (by omega)
      exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
    · have hqr3 : r + 3 ≤ q := by omega
      let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨(p + r) / 2, by omega⟩}
      have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set (Fin (p + q + r))) := by
        simpa [S] using isMetricGenerator_bicyclicTypeIII_familyA hr1 hrp hqr3 (by omega) (by omega)
      exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two

/-- Theorem 1 (`paper.tex:860-863`, symmetric form): For $p < r < q$,
$\beta(\mathcal{C}_{p, q, r}) = 2$. -/
theorem bicyclicTypeIII_metricDim_of_lt_lt_symm {p q r : ℕ} (hpr : p < r) (hrq : r < q) :
    (bicyclicTypeIII p q r).metricDim = 2 := by
  rw [bicyclicTypeIII_metricDim_comm]
  exact bicyclicTypeIII_metricDim_of_lt_lt hpr hrq

/-! ### 4. Family D1 and Theorem 2 ($p = q$ or $r = q$) -/

private lemma familyD1_formulas_inj {r : ℕ} {a : Fin 3 → ℕ}
    (ha0' : a 0 - 1 = r + 2) (ha1' : a 1 - 1 = r) (ha2' : a 2 - 1 = r) (hr : 1 ≤ r)
    (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (a e - 1)) → ℕ × ℕ × ℕ)
    (hf_inl0 : f (Sum.inl 0) = (1, 2, 1))
    (hf_inl1 : f (Sum.inl 1) = (r + 2, r + 1, r))
    (hf0 : ∀ i : Fin (a 0 - 1), f (Sum.inr ⟨0, i⟩) =
      (i.1, (i.1 - 1) + (1 - i.1), min (i.1 + 2) (2 * r + 2 - i.1)))
    (hf1 : ∀ i : Fin (a 1 - 1), f (Sum.inr ⟨1, i⟩) = (i.1 + 2, i.1 + 3, i.1))
    (hf2 : ∀ i : Fin (a 2 - 1), f (Sum.inr ⟨2, i⟩) = (i.1 + 2, i.1 + 3, i.1 + 2)) :
    Function.Injective f := by
  refine injective_of_theta_formulas ha0' ha1' ha2' f (1, 2, 1) (r + 2, r + 1, r)
    (fun i ↦ (i, (i - 1) + (1 - i), min (i + 2) (2 * r + 2 - i)))
    (fun i ↦ (i + 2, i + 3, i))
    (fun i ↦ (i + 2, i + 3, i + 2))
    hf_inl0 hf_inl1 hf0 hf1 hf2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ne_eq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq, Prod.mk.injEq]; omega
  · intro i hi; constructor <;> · rw [ne_eq, Prod.mk.injEq, Prod.mk.injEq]; omega
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro i₁ hi1 i₂ hi2 heq; rw [Prod.mk.injEq] at heq; omega
  · intro j₀ hj0 j₁ hj1 heq; rw [Prod.mk.injEq, Prod.mk.injEq] at heq; omega
  · intro j₀ hj0 j₂ hj2 heq; rw [Prod.mk.injEq, Prod.mk.injEq] at heq; omega
  · intro j₁ hj1 j₂ hj2 heq; rw [Prod.mk.injEq, Prod.mk.injEq] at heq; omega

private lemma familyD1_hf0_1 {r i : ℕ} (hi : i < r + 2) :
    min ((0 - i) + (i - 0))
        (min (1 + min (i + 1) (r + 1 + (r + 3 - (i + 1))))
             (r + 2 + min (r + 3 - (i + 1)) (r + 1 + (i + 1)))) = i := by
  omega

private lemma familyD1_hf0_2 {r i : ℕ} (hi : i < r + 2) :
    min ((1 - i) + (i - 1))
        (min (2 + min (i + 1) (r + 1 + (r + 3 - (i + 1))))
             (r + 1 + min (r + 3 - (i + 1)) (r + 1 + (i + 1)))) = (i - 1) + (1 - i) := by
  omega

private lemma familyD1_hf0_3 {r i : ℕ} (hi : i < r + 2) :
    min (1 + min (i + 1) (r + 1 + (r + 3 - (i + 1))))
        (r + min (r + 3 - (i + 1)) (r + 1 + (i + 1))) = min (i + 2) (2 * r + 2 - i) := by
  omega

private lemma familyD1_hf1_1 {r i : ℕ} (hi : i < r) :
    min (1 + min (i + 1) (r + 1 + (r + 1 - (i + 1))))
        (r + 2 + min (r + 1 - (i + 1)) (r + 1 + (i + 1))) = i + 2 := by
  omega

private lemma familyD1_hf1_2 {r i : ℕ} (hi : i < r) :
    min (2 + min (i + 1) (r + 1 + (r + 1 - (i + 1))))
        (r + 1 + min (r + 1 - (i + 1)) (r + 1 + (i + 1))) = i + 3 := by
  omega

private lemma familyD1_hf1_3 {r i : ℕ} (hi : i < r) :
    min ((0 - i) + (i - 0))
        (min (1 + min (i + 1) (r + 1 + (r + 1 - (i + 1))))
             (r + min (r + 1 - (i + 1)) (r + 1 + (i + 1)))) = i := by
  omega

private lemma familyD1_hf2_3 {r i : ℕ} (hi : i < r) :
    min (1 + min (i + 1) (r + 1 + (r + 1 - (i + 1))))
        (r + min (r + 1 - (i + 1)) (r + 1 + (i + 1))) = i + 2 := by
  omega

/-- Resolving set $\{v_1, v_2, v_{p+2}\}$ for `bicyclicTypeIII p q r` in Theorem 2 Part 2
(`1 ≤ r`, `p = q = r + 2`). -/
theorem isMetricGenerator_bicyclicTypeIII_familyD1 {p q r : ℕ}
    (hr : 1 ≤ r) (hpq : p = q) (hqr : q = r + 2) :
    (bicyclicTypeIII p q r).IsMetricGenerator
      ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨p + 1, by omega⟩} : Set (Fin (p + q + r))) := by
  obtain ⟨a, ha_eq⟩ : ∃ a : Fin 3 → ℕ, a = ![p + 1, q - 1, r + 1] := ⟨_, rfl⟩
  obtain ⟨ha0_raw, ha1_raw, ha2, ha0_raw', ha1_raw', ha2'⟩ :=
    theta_pqr_arms_spec p q r (by omega) a ha_eq
  have ha0 : a 0 = r + 3 := by omega
  have ha1 : a 1 = r + 1 := by omega
  have ha0' : a 0 - 1 = r + 2 := by omega
  have ha1' : a 1 - 1 = r := by omega
  have hma : thetaMinArm a = r + 1 :=
    thetaMinArm_eq_of_arms (by rw [ha0]; omega) (by rw [ha1]) (by rw [ha2])
      (Or.inr (Or.inr ha2))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (a 0 - 1), i₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (a 0 - 1), i₁.1 = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (a 1 - 1), j₀.1 = 0 := ⟨⟨0, by omega⟩, rfl⟩
  refine isMetricGenerator_bicyclicTypeIII_triple_of_arm_heq (by omega) a ha_eq
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₀ hi₀)
    (bicyclicToTheta_arm0_heq (by omega) a ha_eq (by omega) i₁ hi₁)
    (bicyclicToTheta_arm1_heq (by omega) a ha_eq (by omega) j₀ hj₀) ?_
  have hd0_x1 : thetaArmDist0 a (Sum.inr ⟨0, i₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₀]; omega
  have hd1_x1 : thetaArmDist1 a (Sum.inr ⟨0, i₀⟩) = r + 2 := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₀]; omega
  have hd0_x2 : thetaArmDist0 a (Sum.inr ⟨0, i₁⟩) = 2 := by
    rw [thetaArmDist0_inr_eq ha0, hma, hi₁]; omega
  have hd1_x2 : thetaArmDist1 a (Sum.inr ⟨0, i₁⟩) = r + 1 := by
    rw [thetaArmDist1_inr_eq ha0, hma, hi₁]; omega
  have hd0_x3 : thetaArmDist0 a (Sum.inr ⟨1, j₀⟩) = 1 := by
    rw [thetaArmDist0_inr_eq ha1, hma, hj₀]; omega
  have hd1_x3 : thetaArmDist1 a (Sum.inr ⟨1, j₀⟩) = r := by
    rw [thetaArmDist1_inr_eq ha1, hma, hj₀]; omega
  have hf_inl0 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inl 0),
      thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inl 0)) = (1, 2, 1) := by
    rw [thetaDist_triple_inl_zero i₀ i₁ j₀
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 hma, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  have hf_inl1 : (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inl 1),
      thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inl 1)) = (r + 2, r + 1, r) := by
    rw [thetaDist_triple_inl_one i₀ i₁ j₀
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 hma, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  have hf0 : ∀ i : Fin (a 0 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inr ⟨0, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨0, i⟩)) =
      (i.1, (i.1 - 1) + (1 - i.1), min (i.1 + 2) (2 * r + 2 - i.1)) := fun i ↦ by
    have hi := i.2.trans_eq ha0'
    rw [thetaDist_triple_same_same_ne (by decide) i₀ i₁ j₀ i hi₀ hi₁
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 ha0 hma]
    exact Prod.ext (familyD1_hf0_1 hi) (Prod.ext (familyD1_hf0_2 hi) (familyD1_hf0_3 hi))
  have hf1 : ∀ i : Fin (a 1 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inr ⟨1, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨1, i⟩)) = (i.1 + 2, i.1 + 3, i.1) := fun i ↦ by
    have hi := i.2.trans_eq ha1'
    rw [thetaDist_triple_ne_ne_same (by decide) i₀ i₁ j₀ i hj₀
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 ha1 hma]
    exact Prod.ext (familyD1_hf1_1 hi) (Prod.ext (familyD1_hf1_2 hi) (familyD1_hf1_3 hi))
  have hf2 : ∀ i : Fin (a 2 - 1),
      (thetaDist a (Sum.inr ⟨0, i₀⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨0, i₁⟩) (Sum.inr ⟨2, i⟩),
        thetaDist a (Sum.inr ⟨1, j₀⟩) (Sum.inr ⟨2, i⟩)) =
      (i.1 + 2, i.1 + 3, i.1 + 2) := fun i ↦ by
    have hi := i.2.trans_eq ha2'
    rw [thetaDist_triple_ne_ne_ne (by decide) (by decide) i₀ i₁ j₀ i
      hd0_x1 hd1_x1 hd0_x2 hd1_x2 hd0_x3 hd1_x3 ha2 hma]
    exact Prod.ext (familyD1_hf1_1 hi) (Prod.ext (familyD1_hf1_2 hi) (familyD1_hf2_3 hi))
  exact familyD1_formulas_inj ha0' ha1' ha2' hr
    (fun z ↦ (thetaDist a (Sum.inr ⟨0, i₀⟩) z,
      thetaDist a (Sum.inr ⟨0, i₁⟩) z, thetaDist a (Sum.inr ⟨1, j₀⟩) z))
    hf_inl0 hf_inl1 hf0 hf1 hf2

/-- Theorem 2 (`paper.tex:1079-1087`): For bicyclic $\mathcal{C}_{p, q, r}$ with $p = q$
(`2 ≤ q` and `r = 0 → 3 ≤ q`), $\beta(\mathcal{C}_{p, q, r}) = 3$ if $q = r + 2$ and `2`
otherwise. -/
theorem bicyclicTypeIII_metricDim_of_eq_left {p q r : ℕ}
    (hq : 2 ≤ q) (hr0 : r = 0 → 3 ≤ q) (hpq : p = q) :
    (bicyclicTypeIII p q r).metricDim = if q = r + 2 then 3 else 2 := by
  by_cases hr : r = 0
  · subst hr
    have hq3 : 3 ≤ q := hr0 rfl
    simp only [show q ≠ 0 + 2 by omega, ↓reduceIte]
    exact bicyclicTypeIII_metricDim_of_right_zero (by omega) hq
  · have hr1 : 1 ≤ r := by omega
    by_cases hqr : q = r + 2
    · simp only [hqr, ↓reduceIte]
      refine le_antisymm ?_ (three_le_metricDim_bicyclicTypeIII_of_eq_of_sub_two hr1 hpq hqr)
      let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨p + 1, by omega⟩}
      have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set (Fin (p + q + r))) := by
        simpa [S] using isMetricGenerator_bicyclicTypeIII_familyD1 hr1 hpq hqr
      have hcard : S.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      exact (metricDim_le_of_isMetricGenerator hgen).trans hcard
    · simp only [hqr, ↓reduceIte]
      refine le_antisymm ?_
        (two_le_metricDim_bicyclicTypeIII hq (fun _ ↦ by omega) (fun _ ↦ by omega))
      by_cases hlt : q ≤ r + 1
      · let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨(p + q) / 2 - 1, by omega⟩}
        have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set (Fin (p + q + r))) := by
          simpa [S] using isMetricGenerator_bicyclicTypeIII_familyE
            hr1 hq hlt (Or.inr hpq) (by omega) (by omega) (by omega)
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two
      · have hqr3 : r + 3 ≤ q := by omega
        let S : Finset (Fin (p + q + r)) := {⟨0, by omega⟩, ⟨(p + r) / 2, by omega⟩}
        have hgen : (bicyclicTypeIII p q r).IsMetricGenerator (S : Set (Fin (p + q + r))) := by
          simpa [S] using isMetricGenerator_bicyclicTypeIII_familyA
            hr1 (by omega) hqr3 (by omega) (by omega)
        exact (metricDim_le_of_isMetricGenerator hgen).trans Finset.card_le_two

/-- Theorem 2 (`paper.tex:1079-1087`, symmetric form): For bicyclic $\mathcal{C}_{p, q, r}$ with
$r = q$ (`2 ≤ q` and `p = 0 → 3 ≤ q`), $\beta(\mathcal{C}_{p, q, r}) = 3$ if $q = p + 2$ and `2`
otherwise. -/
theorem bicyclicTypeIII_metricDim_of_eq_right {p q r : ℕ}
    (hq : 2 ≤ q) (hp0 : p = 0 → 3 ≤ q) (hrq : r = q) :
    (bicyclicTypeIII p q r).metricDim = if q = p + 2 then 3 else 2 := by
  rw [bicyclicTypeIII_metricDim_comm]
  exact bicyclicTypeIII_metricDim_of_eq_left hq hp0 hrq

end Papers.arxiv_2409_02947
