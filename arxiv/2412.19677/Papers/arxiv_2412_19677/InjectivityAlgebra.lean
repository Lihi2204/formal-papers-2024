module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.Defs

/-!
# Algebraic Injectivity Representations and Ball-Regularized Primal/Dual Forms

Establishes the dual-solved Euclidean-norm representations of the unconstrained and
ball-regularized 2-layer and 3-layer random dual and primal minimax objectives, operator-norm
ball-to-unconstrained primal coercion bounds, positive homogeneity of multi-layer ReLU networks,
and deterministic primal minimax equivalences connecting `fRp2`, `fRp3`, and `fRpMulti` to
active-support lower bounds under standard Lean axioms.

## Source Correspondence

- `sSup_phiRd2_eq`, `fRd2_eq_sInf_norm`, `fRd2Ball_eq_sInf_norm`, `fRdLifted2AtR_eq_sInf_norm`,
  `fRdLifted2AtRBall_eq_sInf_norm`: Equations `(eq:hrd1)`, `(eq:hrd2)`, and `(eq:plta16)`.
- `sSup_phiRd3_eq`, `fRd3_eq_sInf_norm`, `fRd3Ball_eq_sInf_norm`: Equation `(eq:3layhrd1)`.
- `fRp2_eq_sInf_norm`, `fRp2Ball_eq_sInf_norm`, `min_fRp2Ball_le_fRp2`,
  `fInj_nonneg_of_fRp2_pos_unit`, `fInj_nonneg_of_fRp2_pos`,
  `threshold_le_activeSupportCard_of_fRp2_pos`: Section 3.1, Lemma 1 (`lemma:lemma1`, L1206–1224,
  Equations `(eq:ta10)`–`(eq:ta11a0)`).
- `fRp3_eq_sInf_norm`, `fRp3Ball_eq_sInf_norm`, `min_fRp3Ball_le_fRp3`,
  `fInj_nonneg_of_fRp3_pos_unit`, `fInj_nonneg_of_fRp3_pos`,
  `threshold_le_activeSupportCard_of_fRp3_pos`: Section 3.1.1, Lemma 2 (`lemma:lemma1`,
  L1642–1666, Equations `(eq:3layta10)`–`(eq:3layta11a0)`).
- `reluNet_smul_of_nonneg`, `reluNet_zero_input`: Positive homogeneity and zero-input invariance of
  multi-layer ReLU networks (Section 2, `(eq:ex1a2)`).
- `fRpMulti_two_eq_fRp2`, `fRpMulti_three_eq_fRp3`, `fInj_nonneg_of_fRpMulti_pos_unit`,
  `fInj_nonneg_of_fRpMulti_pos`, `threshold_le_activeSupportCard_of_fRpMulti_pos`: General
  `L`-layer algebraic injectivity representation (Section 3.2).

## Formalization Notes

Operator-norm ball regularizations `fRp2Ball`, `fRd2Ball`, `fRdLifted2AtRBall`, `fRp3Ball`, and
`fRd3Ball` ensure finite lower bounds on the outer infima; see `README.md`.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2412_19677

/-! ### 1. Conditionally complete lattice helpers and dual-solved norm representations -/

private lemma sSup_add_const {A : Set ℝ} (hAne : A.Nonempty) (hAbdd : BddAbove A) (c : ℝ) :
    sSup {w : ℝ | ∃ a ∈ A, w = a + c} = sSup A + c := by
  let S : Set ℝ := {w : ℝ | ∃ a ∈ A, w = a + c}
  obtain ⟨a₀, ha₀⟩ := hAne
  have hSne : S.Nonempty := ⟨a₀ + c, a₀, ha₀, rfl⟩
  have hSbdd : BddAbove S := by
    obtain ⟨M, hM⟩ := hAbdd
    exact ⟨M + c, fun _ ⟨a, ha, hw⟩ ↦ by linarith [hM ha]⟩
  refine le_antisymm
    (csSup_le hSne fun _ ⟨a, ha, hw⟩ ↦ by linarith [le_csSup hAbdd ha]) ?_
  have hle : sSup A ≤ sSup S - c := csSup_le ⟨a₀, ha₀⟩ fun a ha ↦
    le_sub_iff_add_le.mpr (le_csSup hSbdd ⟨a, ha, rfl⟩)
  linarith

private lemma sSup_add_eq {A B : Set ℝ} (hAne : A.Nonempty) (hAbdd : BddAbove A)
    (hBne : B.Nonempty) (hBbdd : BddAbove B) :
    sSup {w : ℝ | ∃ a ∈ A, ∃ b ∈ B, w = a + b} = sSup A + sSup B := by
  let S : Set ℝ := {w : ℝ | ∃ a ∈ A, ∃ b ∈ B, w = a + b}
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have hSne : S.Nonempty := ⟨a₀ + b₀, a₀, ha₀, b₀, hb₀, rfl⟩
  have hSbdd : BddAbove S := by
    obtain ⟨Ma, hMa⟩ := hAbdd
    obtain ⟨Mb, hMb⟩ := hBbdd
    exact ⟨Ma + Mb, fun _ ⟨a, ha, b, hb, hw⟩ ↦ hw ▸ add_le_add (hMa ha) (hMb hb)⟩
  refine le_antisymm
    (csSup_le hSne fun _ ⟨a, ha, b, hb, hw⟩ ↦
      hw ▸ add_le_add (le_csSup hAbdd ha) (le_csSup hBbdd hb)) ?_
  have hleB : ∀ b ∈ B, sSup A ≤ sSup S - b := fun b hb ↦
    csSup_le ⟨a₀, ha₀⟩ fun a ha ↦ le_sub_iff_add_le.mpr (le_csSup hSbdd ⟨a, ha, b, hb, rfl⟩)
  have hle : sSup B ≤ sSup S - sSup A := csSup_le ⟨b₀, hb₀⟩ fun b hb ↦ by
    linarith [hleB b hb]
  linarith

private lemma sInf_add_eq_sInf_add_sInf {A B : Set ℝ} (hBne : B.Nonempty) (hBbdd : BddBelow B) :
    sInf {v : ℝ | ∃ a ∈ A, ∃ b ∈ B, v = a + b} = sInf {v : ℝ | ∃ a ∈ A, v = a + sInf B} := by
  let S₁ : Set ℝ := {v : ℝ | ∃ a ∈ A, ∃ b ∈ B, v = a + b}
  let S₂ : Set ℝ := {v : ℝ | ∃ a ∈ A, v = a + sInf B}
  change sInf S₁ = sInf S₂
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have h₁ : S₁ = ∅ := by ext v; simp [S₁]
    have h₂ : S₂ = ∅ := by ext v; simp [S₂]
    rw [h₁, h₂]
  · obtain ⟨b₀, hb₀⟩ := hBne
    by_cases hAbdd : BddBelow A
    · obtain ⟨la, hla⟩ := hAbdd
      have hS₁ne : S₁.Nonempty := ⟨a₀ + b₀, a₀, ha₀, b₀, hb₀, rfl⟩
      have hS₂ne : S₂.Nonempty := ⟨a₀ + sInf B, a₀, ha₀, rfl⟩
      have hS₁bdd : BddBelow S₁ := ⟨la + sInf B, fun _ ⟨a, ha, b, hb, hv⟩ ↦
        hv ▸ add_le_add (hla ha) (csInf_le hBbdd hb)⟩
      have hS₂bdd : BddBelow S₂ := ⟨la + sInf B, fun _ ⟨a, ha, hv⟩ ↦ by linarith [hla ha]⟩
      refine le_antisymm ?_ ?_
      · refine le_csInf hS₂ne fun _ ⟨a, ha, hv⟩ ↦ hv ▸ ?_
        have hle : sInf S₁ - a ≤ sInf B := le_csInf ⟨b₀, hb₀⟩ fun b hb ↦ by
          linarith [csInf_le hS₁bdd ⟨a, ha, b, hb, rfl⟩]
        linarith
      · exact le_csInf hS₁ne fun _ ⟨a, ha, b, hb, hv⟩ ↦ by
          linarith [csInf_le hS₂bdd ⟨a, ha, rfl⟩, csInf_le hBbdd hb]
    · have hS₁not : ¬BddBelow S₁ := fun ⟨L, hL⟩ ↦
        hAbdd ⟨L - b₀, fun a ha ↦ by linarith [hL ⟨a, ha, b₀, hb₀, rfl⟩]⟩
      have hS₂not : ¬BddBelow S₂ := fun ⟨L, hL⟩ ↦
        hAbdd ⟨L - sInf B, fun a ha ↦ by linarith [hL ⟨a, ha, rfl⟩]⟩
      rw [csInf_of_not_bddBelow hS₁not, csInf_of_not_bddBelow hS₂not]

private def sphereInnerSet {d : ℕ} (c : ℝ) (v : Fin d → ℝ) : Set ℝ :=
  {w : ℝ | ∃ y : Fin d → ℝ, euclNorm y = c ∧ w = ∑ i : Fin d, y i * v i}

private lemma sphereInnerSet_nonempty {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 ≤ c) (v : Fin d → ℝ) :
    (sphereInnerSet c v).Nonempty := by
  refine ⟨∑ i : Fin d, (c • Pi.single (0 : Fin d) (1 : ℝ)) i * v i,
    c • Pi.single (0 : Fin d) (1 : ℝ), ?_, rfl⟩
  rw [euclNorm_smul, abs_of_nonneg hc, euclNorm_def]
  simp [Pi.single_apply]

private lemma sphereInnerSet_bddAbove {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    BddAbove (sphereInnerSet c v) := by
  refine ⟨|c| * euclNorm v, ?_⟩
  rintro w ⟨y, hy, rfl⟩
  calc ∑ i : Fin d, y i * v i ≤ |∑ i : Fin d, y i * v i| := le_abs_self _
    _ ≤ euclNorm y * euclNorm v := abs_sum_mul_le_euclNorm y v
    _ = c * euclNorm v := by rw [hy]
    _ ≤ |c| * euclNorm v := mul_le_mul_of_nonneg_right (le_abs_self c) (euclNorm_nonneg v)

private lemma sphereInnerSet_bddBelow {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    BddBelow (sphereInnerSet c v) := by
  refine ⟨-(|c| * euclNorm v), ?_⟩
  rintro w ⟨y, hy, rfl⟩
  have habs := neg_le_of_abs_le (abs_sum_mul_le_euclNorm y v)
  have hle : c * euclNorm v ≤ |c| * euclNorm v :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (euclNorm_nonneg v)
  rw [hy] at habs
  linarith

private lemma sSup_sphereInnerSet {d : ℕ} [NeZero d] {c : ℝ} (hc : 0 ≤ c) (v : Fin d → ℝ) :
    sSup (sphereInnerSet c v) = c * euclNorm v :=
  sSup_inner_eq_mul_euclNorm hc v

private lemma sInf_sphereInnerSet_one {d : ℕ} [NeZero d] (h : Fin d → ℝ) :
    sInf (sphereInnerSet 1 h) = -euclNorm h :=
  sInf_inner_eq_neg_euclNorm h

private def sphereInnerSum2 {d₁ d₂ : ℕ} (c₂ : ℝ) (v₁ : Fin d₁ → ℝ) (v₂ : Fin d₂ → ℝ) : Set ℝ :=
  {u : ℝ | ∃ a ∈ sphereInnerSet 1 v₁, ∃ b ∈ sphereInnerSet c₂ v₂, u = a + b}

private lemma sphereInnerSum2_nonempty {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (v₁ : Fin d₁ → ℝ) (v₂ : Fin d₂ → ℝ) :
    (sphereInnerSum2 c₂ v₁ v₂).Nonempty := by
  obtain ⟨a, ha⟩ := sphereInnerSet_nonempty zero_le_one v₁
  obtain ⟨b, hb⟩ := sphereInnerSet_nonempty hc₂ v₂
  exact ⟨a + b, a, ha, b, hb, rfl⟩

private lemma sphereInnerSum2_bddAbove {d₁ d₂ : ℕ} (c₂ : ℝ) (v₁ : Fin d₁ → ℝ) (v₂ : Fin d₂ → ℝ) :
    BddAbove (sphereInnerSum2 c₂ v₁ v₂) := by
  obtain ⟨Ma, hMa⟩ := sphereInnerSet_bddAbove 1 v₁
  obtain ⟨Mb, hMb⟩ := sphereInnerSet_bddAbove c₂ v₂
  exact ⟨Ma + Mb, fun _ ⟨a, ha, b, hb, hu⟩ ↦ hu ▸ add_le_add (hMa ha) (hMb hb)⟩

private lemma sSup_sphereInnerSum2 {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (v₁ : Fin d₁ → ℝ) (v₂ : Fin d₂ → ℝ) :
    sSup (sphereInnerSum2 c₂ v₁ v₂) = euclNorm v₁ + c₂ * euclNorm v₂ := by
  rw [sphereInnerSum2, sSup_add_eq (sphereInnerSet_nonempty zero_le_one v₁)
    (sphereInnerSet_bddAbove 1 v₁) (sphereInnerSet_nonempty hc₂ v₂) (sphereInnerSet_bddAbove c₂ v₂),
    sSup_sphereInnerSet zero_le_one v₁, sSup_sphereInnerSet hc₂ v₂, one_mul]

public section

/-- Inner spherical supremum of `phiRd2` over `y₁` and `y₂` in closed Euclidean-norm form. -/
theorem sSup_phiRd2_eq {m₀ m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (G : GaussianDual2 m₀ m₁ m₂) (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) :
    sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂} =
      euclNorm (fun i ↦ G.1 i - z i) + (∑ a : Fin m₀, x a * G.2.2.1 a) +
        (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
        (√(m₀ : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i) := by
  let v₁ : Fin m₁ → ℝ := fun i ↦ G.1 i - z i
  let v₂ : Fin m₂ → ℝ := fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j
  let c₂ : ℝ := (√(m₀ : ℝ))⁻¹
  let K : ℝ := (∑ a : Fin m₀, x a * G.2.2.1 a) +
    c₂ * (∑ i : Fin m₁, relu (z i) * G.2.2.2 i)
  have hc₂ : 0 ≤ c₂ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hphi (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) :
      phiRd2 G x z t y₁ y₂ =
        ((∑ i : Fin m₁, y₁ i * v₁ i) + (∑ j : Fin m₂, y₂ j * v₂ j)) + K := by
    rw [phiRd2_def, Finset.mul_sum]
    simp only [v₁, v₂, c₂, K, mul_sub, Finset.sum_sub_distrib,
      mul_left_comm (euclNorm (reluVec z))]
    ring
  have hset : {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = c₂ ∧ w = phiRd2 G x z t y₁ y₂} =
      {w : ℝ | ∃ u ∈ sphereInnerSum2 c₂ v₁ v₂, w = u + K} := by
    ext w; constructor
    · rintro ⟨y₁, y₂, hy₁, hy₂, rfl⟩
      exact ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, hphi y₁ y₂⟩
    · rintro ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, rfl⟩
      exact ⟨y₁, y₂, hy₁, hy₂, (hphi y₁ y₂).symm⟩
  rw [hset, sSup_add_const (sphereInnerSum2_nonempty hc₂ v₁ v₂)
    (sphereInnerSum2_bddAbove c₂ v₁ v₂) K, sSup_sphereInnerSum2 hc₂ v₁ v₂]
  simp only [K, c₂, v₁, v₂]
  ring

/-- Inner spherical supremum of `phiRd3` over `y₁`, `y₂`, and `y₃` in closed Euclidean-norm
form. -/
theorem sSup_phiRd3_eq {m₀ m₁ m₂ m₃ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (G : GaussianDual3 m₀ m₁ m₂ m₃) (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ)
    (t₁ : Fin m₃ → ℝ) :
    sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ euclNorm y₃ = (m₀ : ℝ)⁻¹ ∧
      w = phiRd3 G x z t t₁ y₁ y₂ y₃} =
      euclNorm (fun i ↦ G.1 i - z i) + (∑ a : Fin m₀, x a * G.2.2.2.1 a) +
        (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
        (m₀ : ℝ)⁻¹ * euclNorm (fun k ↦ euclNorm (reluVec t) * G.2.2.1 k - t₁ k) +
        (√(m₀ : ℝ))⁻¹ * (∑ i : Fin m₁, relu (z i) * G.2.2.2.2.1 i) +
        (m₀ : ℝ)⁻¹ * (∑ j : Fin m₂, relu (t j) * G.2.2.2.2.2 j) := by
  let v₁ : Fin m₁ → ℝ := fun i ↦ G.1 i - z i
  let v₂ : Fin m₂ → ℝ := fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j
  let v₃ : Fin m₃ → ℝ := fun k ↦ euclNorm (reluVec t) * G.2.2.1 k - t₁ k
  let c₂ : ℝ := (√(m₀ : ℝ))⁻¹
  let c₃ : ℝ := (m₀ : ℝ)⁻¹
  let K : ℝ := (∑ a : Fin m₀, x a * G.2.2.2.1 a) +
    c₂ * (∑ i : Fin m₁, relu (z i) * G.2.2.2.2.1 i) +
    c₃ * (∑ j : Fin m₂, relu (t j) * G.2.2.2.2.2 j)
  have hc₂ : 0 ≤ c₂ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc₃ : 0 ≤ c₃ := inv_nonneg.mpr (Nat.cast_nonneg m₀)
  have hphi (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ) :
      phiRd3 G x z t t₁ y₁ y₂ y₃ =
        (((∑ i : Fin m₁, y₁ i * v₁ i) + (∑ j : Fin m₂, y₂ j * v₂ j)) +
          (∑ k : Fin m₃, y₃ k * v₃ k)) + K := by
    have hz : ∑ j : Fin m₂, y₂ j * (euclNorm (reluVec z) * G.2.1 j) =
        euclNorm (reluVec z) * ∑ j : Fin m₂, y₂ j * G.2.1 j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ht : ∑ k : Fin m₃, y₃ k * (euclNorm (reluVec t) * G.2.2.1 k) =
        euclNorm (reluVec t) * ∑ k : Fin m₃, y₃ k * G.2.2.1 k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [phiRd3_def]
    simp only [v₁, v₂, v₃, c₂, c₃, K, mul_sub, Finset.sum_sub_distrib, hz, ht]
    ring
  let S₁₂₃ : Set ℝ :=
    {u : ℝ | ∃ ab ∈ sphereInnerSum2 c₂ v₁ v₂, ∃ d ∈ sphereInnerSet c₃ v₃, u = ab + d}
  have hset : {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = c₂ ∧ euclNorm y₃ = c₃ ∧
      w = phiRd3 G x z t t₁ y₁ y₂ y₃} =
      {w : ℝ | ∃ u ∈ S₁₂₃, w = u + K} := by
    ext w; constructor
    · rintro ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, rfl⟩
      exact ⟨_, ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, _, ⟨y₃, hy₃, rfl⟩, rfl⟩,
        hphi y₁ y₂ y₃⟩
    · rintro ⟨_, ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, _, ⟨y₃, hy₃, rfl⟩, rfl⟩, rfl⟩
      exact ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, (hphi y₁ y₂ y₃).symm⟩
  have hS₁₂₃_ne : S₁₂₃.Nonempty := by
    obtain ⟨ab, hab⟩ := sphereInnerSum2_nonempty hc₂ v₁ v₂
    obtain ⟨d, hd⟩ := sphereInnerSet_nonempty hc₃ v₃
    exact ⟨ab + d, ab, hab, d, hd, rfl⟩
  have hS₁₂₃_bdd : BddAbove S₁₂₃ := by
    obtain ⟨Mab, hMab⟩ := sphereInnerSum2_bddAbove c₂ v₁ v₂
    obtain ⟨Md, hMd⟩ := sphereInnerSet_bddAbove c₃ v₃
    exact ⟨Mab + Md, fun _ ⟨ab, hab, d, hd, hu⟩ ↦ hu ▸ add_le_add (hMab hab) (hMd hd)⟩
  have hS₁₂₃_eq : sSup S₁₂₃ = euclNorm v₁ + c₂ * euclNorm v₂ + c₃ * euclNorm v₃ := by
    rw [sSup_add_eq (sphereInnerSum2_nonempty hc₂ v₁ v₂) (sphereInnerSum2_bddAbove c₂ v₁ v₂)
      (sphereInnerSet_nonempty hc₃ v₃) (sphereInnerSet_bddAbove c₃ v₃),
      sSup_sphereInnerSum2 hc₂ v₁ v₂, sSup_sphereInnerSet hc₃ v₃]
  rw [hset, sSup_add_const hS₁₂₃_ne hS₁₂₃_bdd K, hS₁₂₃_eq]
  simp only [K, c₂, c₃, v₁, v₂, v₃]
  ring

/-- Dual-solved Euclidean-norm representation of the 2-layer random dual objective `fRd2` after
analytically optimizing over `y₁`, `y₂`, and `x`. -/
theorem fRd2_eq_sInf_norm (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ}
    [NeZero m₀] [NeZero m₁] [NeZero m₂] (G : GaussianDual2 m₀ m₁ m₂) :
    fRd2 mode G = (√(m₀ : ℝ))⁻¹ * sInf {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      fInj mode m₀ t < 0 ∧
      v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
        (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
        (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)} := by
  rw [fRd2_def]
  congr 1
  let A : Set ℝ := {u : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ), fInj mode m₀ t < 0 ∧
    u = euclNorm (fun i ↦ G.1 i - z i) +
      (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
      (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)}
  have hL : {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ fInj mode m₀ t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂}} =
      {v : ℝ | ∃ a ∈ A, ∃ b ∈ sphereInnerSet 1 G.2.2.1, v = a + b} := by
    ext v; constructor
    · rintro ⟨x, z, t, hx, ht, rfl⟩
      rw [sSup_phiRd2_eq]
      exact ⟨_, ⟨z, t, ht, rfl⟩, _, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨z, t, ht, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, z, t, hx, ht, ?_⟩
      rw [sSup_phiRd2_eq]
      ring
  have hR : {v : ℝ | ∃ a ∈ A, v = a + sInf (sphereInnerSet 1 G.2.2.1)} =
      {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ), fInj mode m₀ t < 0 ∧
        v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
          (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
          (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)} := by
    rw [sInf_sphereInnerSet_one]
    ext v; constructor
    · rintro ⟨_, ⟨z, t, ht, rfl⟩, rfl⟩
      exact ⟨z, t, ht, by ring⟩
    · rintro ⟨z, t, ht, rfl⟩
      exact ⟨_, ⟨z, t, ht, rfl⟩, by ring⟩
  rw [hL, sInf_add_eq_sInf_add_sInf (sphereInnerSet_nonempty zero_le_one G.2.2.1)
    (sphereInnerSet_bddBelow 1 G.2.2.1), hR]

/-- Dual-solved Euclidean-norm representation of the ball-regularized 2-layer random dual objective
`fRd2Ball`. -/
theorem fRd2Ball_eq_sInf_norm (mode : InjectivityMode) (R₁ R₂ : ℝ) {m₀ m₁ m₂ : ℕ}
    [NeZero m₀] [NeZero m₁] [NeZero m₂] (G : GaussianDual2 m₀ m₁ m₂) :
    fRd2Ball mode R₁ R₂ G = (√(m₀ : ℝ))⁻¹ * sInf {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧ fInj mode m₀ t < 0 ∧
      v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
        (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
        (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)} := by
  rw [fRd2Ball_def]
  congr 1
  let A : Set ℝ := {u : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧ fInj mode m₀ t < 0 ∧
    u = euclNorm (fun i ↦ G.1 i - z i) +
      (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
      (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)}
  have hL : {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
      fInj mode m₀ t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂}} =
      {v : ℝ | ∃ a ∈ A, ∃ b ∈ sphereInnerSet 1 G.2.2.1, v = a + b} := by
    ext v; constructor
    · rintro ⟨x, z, t, hx, hz, ht, hfi, rfl⟩
      rw [sSup_phiRd2_eq]
      exact ⟨_, ⟨z, t, hz, ht, hfi, rfl⟩, _, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨z, t, hz, ht, hfi, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, z, t, hx, hz, ht, hfi, ?_⟩
      rw [sSup_phiRd2_eq]
      ring
  have hR : {v : ℝ | ∃ a ∈ A, v = a + sInf (sphereInnerSet 1 G.2.2.1)} =
      {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧ fInj mode m₀ t < 0 ∧
        v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
          (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
          (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)} := by
    rw [sInf_sphereInnerSet_one]
    ext v; constructor
    · rintro ⟨_, ⟨z, t, hz, ht, hfi, rfl⟩, rfl⟩
      exact ⟨z, t, hz, ht, hfi, by ring⟩
    · rintro ⟨z, t, hz, ht, hfi, rfl⟩
      exact ⟨_, ⟨z, t, hz, ht, hfi, rfl⟩, by ring⟩
  rw [hL, sInf_add_eq_sInf_add_sInf (sphereInnerSet_nonempty zero_le_one G.2.2.1)
    (sphereInnerSet_bddBelow 1 G.2.2.1), hR]

/-- Dual-solved Euclidean-norm representation of the fixed-radius 2-layer partially lifted random
dual objective `fRdLifted2AtR`. -/
theorem fRdLifted2AtR_eq_sInf_norm (mode : InjectivityMode) {m₀ m₁ m₂ : ℕ}
    [NeZero m₀] [NeZero m₁] [NeZero m₂] (G : GaussianDual2 m₀ m₁ m₂) (r : ℝ) :
    fRdLifted2AtR mode G r = sInf {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm (reluVec z) = r ∧ fInj mode m₀ t < 0 ∧
      v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
        (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ r * G.2.1 j - t j) +
        (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)} := by
  rw [fRdLifted2AtR_def]
  let A : Set ℝ := {u : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    euclNorm (reluVec z) = r ∧ fInj mode m₀ t < 0 ∧
    u = euclNorm (fun i ↦ G.1 i - z i) +
      (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ r * G.2.1 j - t j) +
      (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)}
  have hL : {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ euclNorm (reluVec z) = r ∧ fInj mode m₀ t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂}} =
      {v : ℝ | ∃ a ∈ A, ∃ b ∈ sphereInnerSet 1 G.2.2.1, v = a + b} := by
    ext v; constructor
    · rintro ⟨x, z, t, hx, hz, ht, rfl⟩
      rw [sSup_phiRd2_eq, hz]
      exact ⟨_, ⟨z, t, hz, ht, rfl⟩, _, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨z, t, hz, ht, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, z, t, hx, hz, ht, ?_⟩
      rw [sSup_phiRd2_eq, hz]
      ring
  have hR : {v : ℝ | ∃ a ∈ A, v = a + sInf (sphereInnerSet 1 G.2.2.1)} =
      {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm (reluVec z) = r ∧ fInj mode m₀ t < 0 ∧
        v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
          (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ r * G.2.1 j - t j) +
          (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)} := by
    rw [sInf_sphereInnerSet_one]
    ext v; constructor
    · rintro ⟨_, ⟨z, t, hz, ht, rfl⟩, rfl⟩
      exact ⟨z, t, hz, ht, by ring⟩
    · rintro ⟨z, t, hz, ht, rfl⟩
      exact ⟨_, ⟨z, t, hz, ht, rfl⟩, by ring⟩
  rw [hL, sInf_add_eq_sInf_add_sInf (sphereInnerSet_nonempty zero_le_one G.2.2.1)
    (sphereInnerSet_bddBelow 1 G.2.2.1), hR]

/-- Dual-solved Euclidean-norm representation of the ball-regularized fixed-radius 2-layer
partially lifted random dual objective `fRdLifted2AtRBall`. -/
theorem fRdLifted2AtRBall_eq_sInf_norm (mode : InjectivityMode) (R₁ R₂ : ℝ) {m₀ m₁ m₂ : ℕ}
    [NeZero m₀] [NeZero m₁] [NeZero m₂] (G : GaussianDual2 m₀ m₁ m₂) (R : ℝ) :
    fRdLifted2AtRBall mode R₁ R₂ G R = sInf {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
      euclNorm (reluVec z) = R ∧ fInj mode m₀ t < 0 ∧
      v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
        (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ R * G.2.1 j - t j) +
        (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)} := by
  rw [fRdLifted2AtRBall_def]
  let A : Set ℝ := {u : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
    euclNorm (reluVec z) = R ∧ fInj mode m₀ t < 0 ∧
    u = euclNorm (fun i ↦ G.1 i - z i) +
      (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ R * G.2.1 j - t j) +
      (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)}
  have hL : {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
      euclNorm (reluVec z) = R ∧ fInj mode m₀ t < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ w = phiRd2 G x z t y₁ y₂}} =
      {v : ℝ | ∃ a ∈ A, ∃ b ∈ sphereInnerSet 1 G.2.2.1, v = a + b} := by
    ext v; constructor
    · rintro ⟨x, z, t, hx, hz, ht, hR, hfi, rfl⟩
      rw [sSup_phiRd2_eq, hR]
      exact ⟨_, ⟨z, t, hz, ht, hR, hfi, rfl⟩, _, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨z, t, hz, ht, hR, hfi, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, z, t, hx, hz, ht, hR, hfi, ?_⟩
      rw [sSup_phiRd2_eq, hR]
      ring
  have hR' : {v : ℝ | ∃ a ∈ A, v = a + sInf (sphereInnerSet 1 G.2.2.1)} =
      {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
        euclNorm (reluVec z) = R ∧ fInj mode m₀ t < 0 ∧
        v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.1 +
          (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ R * G.2.1 j - t j) +
          (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2 i)} := by
    rw [sInf_sphereInnerSet_one]
    ext v; constructor
    · rintro ⟨_, ⟨z, t, hz, ht, hR, hfi, rfl⟩, rfl⟩
      exact ⟨z, t, hz, ht, hR, hfi, by ring⟩
    · rintro ⟨z, t, hz, ht, hR, hfi, rfl⟩
      exact ⟨_, ⟨z, t, hz, ht, hR, hfi, rfl⟩, by ring⟩
  rw [hL, sInf_add_eq_sInf_add_sInf (sphereInnerSet_nonempty zero_le_one G.2.2.1)
    (sphereInnerSet_bddBelow 1 G.2.2.1), hR']

/-- Dual-solved Euclidean-norm representation of the 3-layer random dual objective `fRd3` after
analytically optimizing over `y₁`, `y₂`, `y₃`, and `x`. -/
theorem fRd3_eq_sInf_norm (mode : InjectivityMode) {m₀ m₁ m₂ m₃ : ℕ}
    [NeZero m₀] [NeZero m₁] [NeZero m₂] [NeZero m₃] (G : GaussianDual3 m₀ m₁ m₂ m₃) :
    fRd3 mode G = (√(m₀ : ℝ))⁻¹ * sInf {v : ℝ |
      ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        fInj mode m₀ t₁ < 0 ∧
        v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.2.1 +
          (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
          (m₀ : ℝ)⁻¹ * euclNorm (fun k ↦ euclNorm (reluVec t) * G.2.2.1 k - t₁ k) +
          (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2.2.1 i) +
          (m₀ : ℝ)⁻¹ * (∑ j, relu (t j) * G.2.2.2.2.2 j)} := by
  rw [fRd3_def]
  congr 1
  let A : Set ℝ := {u : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
    fInj mode m₀ t₁ < 0 ∧
    u = euclNorm (fun i ↦ G.1 i - z i) +
      (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
      (m₀ : ℝ)⁻¹ * euclNorm (fun k ↦ euclNorm (reluVec t) * G.2.2.1 k - t₁ k) +
      (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2.2.1 i) +
      (m₀ : ℝ)⁻¹ * (∑ j, relu (t j) * G.2.2.2.2.2 j)}
  have hL : {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
      euclNorm x = 1 ∧ fInj mode m₀ t₁ < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ euclNorm y₃ = (m₀ : ℝ)⁻¹ ∧
        w = phiRd3 G x z t t₁ y₁ y₂ y₃}} =
      {v : ℝ | ∃ a ∈ A, ∃ b ∈ sphereInnerSet 1 G.2.2.2.1, v = a + b} := by
    ext v; constructor
    · rintro ⟨x, z, t, t₁, hx, ht₁, rfl⟩
      rw [sSup_phiRd3_eq]
      exact ⟨_, ⟨z, t, t₁, ht₁, rfl⟩, _, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨z, t, t₁, ht₁, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, z, t, t₁, hx, ht₁, ?_⟩
      rw [sSup_phiRd3_eq]
      ring
  have hR : {v : ℝ | ∃ a ∈ A, v = a + sInf (sphereInnerSet 1 G.2.2.2.1)} =
      {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        fInj mode m₀ t₁ < 0 ∧
        v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.2.1 +
          (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
          (m₀ : ℝ)⁻¹ * euclNorm (fun k ↦ euclNorm (reluVec t) * G.2.2.1 k - t₁ k) +
          (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2.2.1 i) +
          (m₀ : ℝ)⁻¹ * (∑ j, relu (t j) * G.2.2.2.2.2 j)} := by
    rw [sInf_sphereInnerSet_one]
    ext v; constructor
    · rintro ⟨_, ⟨z, t, t₁, ht₁, rfl⟩, rfl⟩
      exact ⟨z, t, t₁, ht₁, by ring⟩
    · rintro ⟨z, t, t₁, ht₁, rfl⟩
      exact ⟨_, ⟨z, t, t₁, ht₁, rfl⟩, by ring⟩
  rw [hL, sInf_add_eq_sInf_add_sInf (sphereInnerSet_nonempty zero_le_one G.2.2.2.1)
    (sphereInnerSet_bddBelow 1 G.2.2.2.1), hR]

/-- Dual-solved Euclidean-norm representation of the ball-regularized 3-layer random dual objective
`fRd3Ball`. -/
theorem fRd3Ball_eq_sInf_norm (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) {m₀ m₁ m₂ m₃ : ℕ}
    [NeZero m₀] [NeZero m₁] [NeZero m₂] [NeZero m₃] (G : GaussianDual3 m₀ m₁ m₂ m₃) :
    fRd3Ball mode R₁ R₂ R₃ G = (√(m₀ : ℝ))⁻¹ * sInf {v : ℝ |
      ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
        euclNorm t₁ ≤ R₃ * (m₀ : ℝ) * √(m₀ : ℝ) ∧ fInj mode m₀ t₁ < 0 ∧
        v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.2.1 +
          (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
          (m₀ : ℝ)⁻¹ * euclNorm (fun k ↦ euclNorm (reluVec t) * G.2.2.1 k - t₁ k) +
          (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2.2.1 i) +
          (m₀ : ℝ)⁻¹ * (∑ j, relu (t j) * G.2.2.2.2.2 j)} := by
  rw [fRd3Ball_def]
  congr 1
  let A : Set ℝ := {u : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
    euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
    euclNorm t₁ ≤ R₃ * (m₀ : ℝ) * √(m₀ : ℝ) ∧ fInj mode m₀ t₁ < 0 ∧
    u = euclNorm (fun i ↦ G.1 i - z i) +
      (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
      (m₀ : ℝ)⁻¹ * euclNorm (fun k ↦ euclNorm (reluVec t) * G.2.2.1 k - t₁ k) +
      (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2.2.1 i) +
      (m₀ : ℝ)⁻¹ * (∑ j, relu (t j) * G.2.2.2.2.2 j)}
  have hL : {v : ℝ | ∃ (x : Fin m₀ → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
      euclNorm t₁ ≤ R₃ * (m₀ : ℝ) * √(m₀ : ℝ) ∧ fInj mode m₀ t₁ < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(m₀ : ℝ))⁻¹ ∧ euclNorm y₃ = (m₀ : ℝ)⁻¹ ∧
        w = phiRd3 G x z t t₁ y₁ y₂ y₃}} =
      {v : ℝ | ∃ a ∈ A, ∃ b ∈ sphereInnerSet 1 G.2.2.2.1, v = a + b} := by
    ext v; constructor
    · rintro ⟨x, z, t, t₁, hx, hz, ht, ht₁, hfi, rfl⟩
      rw [sSup_phiRd3_eq]
      exact ⟨_, ⟨z, t, t₁, hz, ht, ht₁, hfi, rfl⟩, _, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨z, t, t₁, hz, ht, ht₁, hfi, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, z, t, t₁, hx, hz, ht, ht₁, hfi, ?_⟩
      rw [sSup_phiRd3_eq]
      ring
  have hR : {v : ℝ | ∃ a ∈ A, v = a + sInf (sphereInnerSet 1 G.2.2.2.1)} =
      {v : ℝ | ∃ (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm z ≤ R₁ * √(m₀ : ℝ) ∧ euclNorm t ≤ R₂ * (m₀ : ℝ) ∧
        euclNorm t₁ ≤ R₃ * (m₀ : ℝ) * √(m₀ : ℝ) ∧ fInj mode m₀ t₁ < 0 ∧
        v = euclNorm (fun i ↦ G.1 i - z i) - euclNorm G.2.2.2.1 +
          (√(m₀ : ℝ))⁻¹ * euclNorm (fun j ↦ euclNorm (reluVec z) * G.2.1 j - t j) +
          (m₀ : ℝ)⁻¹ * euclNorm (fun k ↦ euclNorm (reluVec t) * G.2.2.1 k - t₁ k) +
          (√(m₀ : ℝ))⁻¹ * (∑ i, relu (z i) * G.2.2.2.2.1 i) +
          (m₀ : ℝ)⁻¹ * (∑ j, relu (t j) * G.2.2.2.2.2 j)} := by
    rw [sInf_sphereInnerSet_one]
    ext v; constructor
    · rintro ⟨_, ⟨z, t, t₁, hz, ht, ht₁, hfi, rfl⟩, rfl⟩
      exact ⟨z, t, t₁, hz, ht, ht₁, hfi, by ring⟩
    · rintro ⟨z, t, t₁, hz, ht, ht₁, hfi, rfl⟩
      exact ⟨_, ⟨z, t, t₁, hz, ht, ht₁, hfi, rfl⟩, by ring⟩
  rw [hL, sInf_add_eq_sInf_add_sInf (sphereInnerSet_nonempty zero_le_one G.2.2.2.1)
    (sphereInnerSet_bddBelow 1 G.2.2.2.1), hR]

/-- Inner spherical supremum of `phiRp2` over `y₁` and `y₂` in closed Euclidean-norm form. -/
theorem sSup_phiRp2_eq {n m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) :
    sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ w = phiRp2 A₁ A₂ x z t y₁ y₂} =
      euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) := by
  let v₁ : Fin m₁ → ℝ := A₁.mulVec x - z
  let v₂ : Fin m₂ → ℝ := A₂.mulVec (reluVec z) - t
  let c₂ : ℝ := (√(n : ℝ))⁻¹
  have hc₂ : 0 ≤ c₂ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hset : {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = c₂ ∧ w = phiRp2 A₁ A₂ x z t y₁ y₂} =
      {w : ℝ | ∃ a ∈ sphereInnerSet 1 v₁, ∃ b ∈ sphereInnerSet c₂ v₂, w = a + b} := by
    ext w; constructor
    · rintro ⟨y₁, y₂, hy₁, hy₂, rfl⟩
      exact ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, by rw [phiRp2_def]; rfl⟩
    · rintro ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
      exact ⟨y₁, y₂, hy₁, hy₂, by rw [phiRp2_def]; rfl⟩
  rw [hset, sSup_add_eq (sphereInnerSet_nonempty zero_le_one v₁) (sphereInnerSet_bddAbove 1 v₁)
    (sphereInnerSet_nonempty hc₂ v₂) (sphereInnerSet_bddAbove c₂ v₂),
    sSup_sphereInnerSet zero_le_one v₁, sSup_sphereInnerSet hc₂ v₂, one_mul]

/-- Dual-solved Euclidean-norm representation of the 2-layer primal minimax value `fRp2`. -/
theorem fRp2_eq_sInf_norm (mode : InjectivityMode) {n m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) :
    fRp2 mode A₁ A₂ = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ fInj mode n t < 0 ∧
        v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t)} := by
  rw [fRp2_def]
  congr 2
  ext v; simp only [Set.mem_ofPred_eq, sSup_phiRp2_eq]

/-- Dual-solved Euclidean-norm representation of the ball-regularized 2-layer primal minimax value
`fRp2Ball`. -/
theorem fRp2Ball_eq_sInf_norm (mode : InjectivityMode) (R₁ R₂ : ℝ) {n m₁ m₂ : ℕ}
    [NeZero m₁] [NeZero m₂]
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ) :
    fRp2Ball mode R₁ R₂ A₁ A₂ = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
        fInj mode n t < 0 ∧
        v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t)} := by
  rw [fRp2Ball_def]
  congr 2
  ext v; simp only [Set.mem_ofPred_eq, sSup_phiRp2_eq]

/-- Inner spherical supremum of `phiRp3` over `y₁`, `y₂`, and `y₃` in closed Euclidean-norm
form. -/
theorem sSup_phiRp3_eq {n m₁ m₂ m₃ : ℕ} [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ)
    (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ) :
    sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ euclNorm y₃ = (n : ℝ)⁻¹ ∧
      w = phiRp3 A₁ A₂ A₃ x z t t₁ y₁ y₂ y₃} =
      euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) +
        (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁) := by
  let v₁ : Fin m₁ → ℝ := A₁.mulVec x - z
  let v₂ : Fin m₂ → ℝ := A₂.mulVec (reluVec z) - t
  let v₃ : Fin m₃ → ℝ := A₃.mulVec (reluVec t) - t₁
  let c₂ : ℝ := (√(n : ℝ))⁻¹
  let c₃ : ℝ := (n : ℝ)⁻¹
  have hc₂ : 0 ≤ c₂ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc₃ : 0 ≤ c₃ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hset : {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = c₂ ∧ euclNorm y₃ = c₃ ∧
      w = phiRp3 A₁ A₂ A₃ x z t t₁ y₁ y₂ y₃} =
      {w : ℝ | ∃ ab ∈ sphereInnerSum2 c₂ v₁ v₂, ∃ d ∈ sphereInnerSet c₃ v₃, w = ab + d} := by
    ext w; constructor
    · rintro ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, rfl⟩
      exact ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, _, ⟨y₃, hy₃, rfl⟩, by
        rw [phiRp3_def]; rfl⟩
    · rintro ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, _, ⟨y₃, hy₃, rfl⟩, rfl⟩
      exact ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, by rw [phiRp3_def]; rfl⟩
  rw [hset, sSup_add_eq (sphereInnerSum2_nonempty hc₂ v₁ v₂) (sphereInnerSum2_bddAbove c₂ v₁ v₂)
    (sphereInnerSet_nonempty hc₃ v₃) (sphereInnerSet_bddAbove c₃ v₃),
    sSup_sphereInnerSum2 hc₂ v₁ v₂, sSup_sphereInnerSet hc₃ v₃]

/-- Dual-solved Euclidean-norm representation of the 3-layer primal minimax value `fRp3`. -/
theorem fRp3_eq_sInf_norm (mode : InjectivityMode) {n m₁ m₂ m₃ : ℕ}
    [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ) :
    fRp3 mode A₁ A₂ A₃ = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm x = 1 ∧ fInj mode n t₁ < 0 ∧
        v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) +
          (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁)} := by
  rw [fRp3_def]
  congr 2
  ext v; simp only [Set.mem_ofPred_eq, sSup_phiRp3_eq]

/-- Dual-solved Euclidean-norm representation of the ball-regularized 3-layer primal minimax value
`fRp3Ball`. -/
theorem fRp3Ball_eq_sInf_norm (mode : InjectivityMode) (R₁ R₂ R₃ : ℝ) {n m₁ m₂ m₃ : ℕ}
    [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ) :
    fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃ = (√(n : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
        euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
        euclNorm t₁ ≤ R₃ * (n : ℝ) * √(n : ℝ) ∧ fInj mode n t₁ < 0 ∧
        v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) +
          (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁)} := by
  rw [fRp3Ball_def]
  congr 2
  ext v; simp only [Set.mem_ofPred_eq, sSup_phiRp3_eq]

end

/-! ### 2. Positive homogeneity and primal minimax representations -/

private lemma sInf_le_zero_of_zero_mem {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) : sInf S ≤ 0 := by
  by_cases hbdd : BddBelow S
  · exact csInf_le hbdd h0
  · rw [csInf_of_not_bddBelow hbdd]
    simp

private lemma sSup_eq_zero_of_forall_eq_zero {S : Set ℝ} (h : ∀ w ∈ S, w = 0) : sSup S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  · have hsub : S = {0} := by
      ext w; constructor
      · exact fun hw ↦ Set.mem_singleton_iff.mpr (h w hw)
      · rintro rfl; rwa [← h w₀ hw₀]
    rw [hsub, csSup_singleton]

public section

/-- Componentwise ReLU preserves the cardinality of strictly positive coordinates. -/
theorem activeSupportCard_reluVec {m : ℕ} (u : Fin m → ℝ) :
    activeSupportCard (reluVec u) = activeSupportCard u := by
  rw [activeSupportCard_def, activeSupportCard_def]
  congr 1
  ext i
  simp [reluVec_apply, relu_def]

/-- Componentwise ReLU preserves `fInj`. -/
@[simp]
theorem fInj_reluVec (mode : InjectivityMode) (n : ℕ) {m : ℕ} (u : Fin m → ℝ) :
    fInj mode n (reluVec u) = fInj mode n u := by
  rw [fInj_def, fInj_def, activeSupportCard_reluVec]

/-- Nonnegative scalar homogeneity of `reluVec`. -/
theorem reluVec_smul_of_nonneg {m : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin m → ℝ) :
    reluVec (c • u) = c • reluVec u := by
  ext i
  simp only [reluVec_apply, Pi.smul_apply, smul_eq_mul, relu_def]
  calc max (c * u i) 0 = max (c * u i) (c * 0) := by rw [mul_zero]
    _ = c * max (u i) 0 := (mul_max_of_nonneg (u i) 0 hc).symm

/-- Nonnegative scalar homogeneity of `reluNet`. -/
theorem reluNet_smul_of_nonneg : ∀ {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) {c : ℝ}
    (_ : 0 ≤ c) (x : Fin (dims 0) → ℝ),
    reluNet dims W (c • x) = c • reluNet dims W x
  | 0, dims, W, _, _, x => by simp [reluNet_zero]
  | L + 1, dims, W, c, hc, x => by
    have ih := reluNet_smul_of_nonneg (fun j ↦ dims j.castSucc) (fun l ↦ W l.castSucc) hc x
    rw [reluNet_succ, reluNet_succ, ← reluVec_smul_of_nonneg hc, ← Matrix.mulVec_smul]
    exact congrArg (fun u ↦ reluVec ((W (Fin.last L)).mulVec u)) ih

/-- Every multi-layer ReLU network maps `0` to `0`. -/
theorem reluNet_zero_input {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    reluNet dims W 0 = 0 := by
  simpa using reluNet_smul_of_nonneg dims W (le_refl (0 : ℝ)) 0

/-- Strictly positive scalar invariance of `activeSupportCard`. -/
theorem activeSupportCard_smul_of_pos {m : ℕ} {c : ℝ} (hc : 0 < c) (u : Fin m → ℝ) :
    activeSupportCard (c • u) = activeSupportCard u := by
  rw [activeSupportCard_def, activeSupportCard_def]
  congr 1
  ext i
  simp [Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hc]

/-- Strictly positive scalar invariance of `fInj`. -/
theorem fInj_smul_of_pos (mode : InjectivityMode) (n : ℕ) {m : ℕ} {c : ℝ} (hc : 0 < c)
    (u : Fin m → ℝ) :
    fInj mode n (c • u) = fInj mode n u := by
  rw [fInj_def, fInj_def, activeSupportCard_smul_of_pos hc]

/-- Forward implication of the 2-layer primal minimax representation on the unit sphere: if
`0 < fRp2 mode A₁ A₂`, then every unit vector `x` produces a nonnegative `fInj` output. -/
theorem fInj_nonneg_of_fRp2_pos_unit {mode : InjectivityMode} {n m₁ m₂ : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {A₂ : Matrix (Fin m₂) (Fin m₁) ℝ}
    (hpos : 0 < fRp2 mode A₁ A₂) {x : Fin n → ℝ} (hx : euclNorm x = 1) :
    0 ≤ fInj mode n (A₂.mulVec (reluVec (A₁.mulVec x))) := by
  by_contra hlt
  push Not at hlt
  let z : Fin m₁ → ℝ := A₁.mulVec x
  let t : Fin m₂ → ℝ := A₂.mulVec (reluVec z)
  have hinner : sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ w = phiRp2 A₁ A₂ x z t y₁ y₂} = 0 := by
    refine sSup_eq_zero_of_forall_eq_zero ?_
    rintro w ⟨y₁, y₂, -, -, rfl⟩
    simp [phiRp2_def, z, t]
  have hmem : (0 : ℝ) ∈ {v : ℝ | ∃ (x' : Fin n → ℝ) (z' : Fin m₁ → ℝ) (t' : Fin m₂ → ℝ),
      euclNorm x' = 1 ∧ fInj mode n t' < 0 ∧
      v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ w = phiRp2 A₁ A₂ x' z' t' y₁ y₂}} :=
    ⟨x, z, t, hx, hlt, hinner.symm⟩
  have hle : fRp2 mode A₁ A₂ ≤ 0 := by
    rw [fRp2_def]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (sInf_le_zero_of_zero_mem hmem)
  linarith

/-- Forward implication of the 2-layer primal minimax representation for all nonzero inputs `x`. -/
theorem fInj_nonneg_of_fRp2_pos {mode : InjectivityMode} {n m₁ m₂ : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {A₂ : Matrix (Fin m₂) (Fin m₁) ℝ}
    (hpos : 0 < fRp2 mode A₁ A₂) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 ≤ fInj mode n (A₂.mulVec (reluVec (A₁.mulVec x))) := by
  have hnx : 0 < euclNorm x :=
    lt_of_le_of_ne (euclNorm_nonneg x) (Ne.symm (mt (euclNorm_eq_zero_iff x).mp hx))
  let u : Fin n → ℝ := (euclNorm x)⁻¹ • x
  have hu : euclNorm u = 1 := by
    rw [euclNorm_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
  have hxu : x = euclNorm x • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
  rw [hxu, Matrix.mulVec_smul, reluVec_smul_of_nonneg hnx.le, Matrix.mulVec_smul,
    fInj_smul_of_pos mode n hnx]
  exact fInj_nonneg_of_fRp2_pos_unit hpos hu

/-- If `0 < fRp2 mode A₁ A₂`, every nonzero input `x` activates at least `mode.threshold n`
coordinates at the second layer. -/
theorem threshold_le_activeSupportCard_of_fRp2_pos {mode : InjectivityMode} {n m₁ m₂ : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {A₂ : Matrix (Fin m₂) (Fin m₁) ℝ}
    (hpos : 0 < fRp2 mode A₁ A₂) {x : Fin n → ℝ} (hx : x ≠ 0) :
    mode.threshold n ≤ activeSupportCard (A₂.mulVec (reluVec (A₁.mulVec x))) := by
  have h := fInj_nonneg_of_fRp2_pos hpos hx
  rw [fInj_def, sub_nonneg, Nat.cast_le] at h
  exact h

/-- Forward implication of the 3-layer primal minimax representation on the unit sphere. -/
theorem fInj_nonneg_of_fRp3_pos_unit {mode : InjectivityMode} {n m₁ m₂ m₃ : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {A₂ : Matrix (Fin m₂) (Fin m₁) ℝ}
    {A₃ : Matrix (Fin m₃) (Fin m₂) ℝ} (hpos : 0 < fRp3 mode A₁ A₂ A₃)
    {x : Fin n → ℝ} (hx : euclNorm x = 1) :
    0 ≤ fInj mode n (A₃.mulVec (reluVec (A₂.mulVec (reluVec (A₁.mulVec x))))) := by
  by_contra hlt
  push Not at hlt
  let z : Fin m₁ → ℝ := A₁.mulVec x
  let t : Fin m₂ → ℝ := A₂.mulVec (reluVec z)
  let t₁ : Fin m₃ → ℝ := A₃.mulVec (reluVec t)
  have hinner : sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
      euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ euclNorm y₃ = (n : ℝ)⁻¹ ∧
      w = phiRp3 A₁ A₂ A₃ x z t t₁ y₁ y₂ y₃} = 0 := by
    refine sSup_eq_zero_of_forall_eq_zero ?_
    rintro w ⟨y₁, y₂, y₃, -, -, -, rfl⟩
    simp [phiRp3_def, z, t, t₁]
  have hmem : (0 : ℝ) ∈ {v : ℝ |
      ∃ (x' : Fin n → ℝ) (z' : Fin m₁ → ℝ) (t' : Fin m₂ → ℝ) (t₁' : Fin m₃ → ℝ),
        euclNorm x' = 1 ∧ fInj mode n t₁' < 0 ∧
        v = sSup {w : ℝ | ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) (y₃ : Fin m₃ → ℝ),
          euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(n : ℝ))⁻¹ ∧ euclNorm y₃ = (n : ℝ)⁻¹ ∧
          w = phiRp3 A₁ A₂ A₃ x' z' t' t₁' y₁ y₂ y₃}} :=
    ⟨x, z, t, t₁, hx, hlt, hinner.symm⟩
  have hle : fRp3 mode A₁ A₂ A₃ ≤ 0 := by
    rw [fRp3_def]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (sInf_le_zero_of_zero_mem hmem)
  linarith

/-- Forward implication of the 3-layer primal minimax representation for all nonzero inputs `x`. -/
theorem fInj_nonneg_of_fRp3_pos {mode : InjectivityMode} {n m₁ m₂ m₃ : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {A₂ : Matrix (Fin m₂) (Fin m₁) ℝ}
    {A₃ : Matrix (Fin m₃) (Fin m₂) ℝ} (hpos : 0 < fRp3 mode A₁ A₂ A₃)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 ≤ fInj mode n (A₃.mulVec (reluVec (A₂.mulVec (reluVec (A₁.mulVec x))))) := by
  have hnx : 0 < euclNorm x :=
    lt_of_le_of_ne (euclNorm_nonneg x) (Ne.symm (mt (euclNorm_eq_zero_iff x).mp hx))
  let u : Fin n → ℝ := (euclNorm x)⁻¹ • x
  have hu : euclNorm u = 1 := by
    rw [euclNorm_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
  have hxu : x = euclNorm x • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
  rw [hxu, Matrix.mulVec_smul, reluVec_smul_of_nonneg hnx.le, Matrix.mulVec_smul,
    reluVec_smul_of_nonneg hnx.le, Matrix.mulVec_smul, fInj_smul_of_pos mode n hnx]
  exact fInj_nonneg_of_fRp3_pos_unit hpos hu

/-- If `0 < fRp3 mode A₁ A₂ A₃`, every nonzero input `x` activates at least `mode.threshold n`
coordinates at the third layer. -/
theorem threshold_le_activeSupportCard_of_fRp3_pos {mode : InjectivityMode} {n m₁ m₂ m₃ : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {A₂ : Matrix (Fin m₂) (Fin m₁) ℝ}
    {A₃ : Matrix (Fin m₃) (Fin m₂) ℝ} (hpos : 0 < fRp3 mode A₁ A₂ A₃)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    mode.threshold n ≤
      activeSupportCard (A₃.mulVec (reluVec (A₂.mulVec (reluVec (A₁.mulVec x))))) := by
  have h := fInj_nonneg_of_fRp3_pos hpos hx
  rw [fInj_def, sub_nonneg, Nat.cast_le] at h
  exact h

end

private noncomputable def forwardPreAct {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : Fin (dims 0) → ℝ) : (j : Fin (L + 1)) → Fin (dims j) → ℝ :=
  Fin.induction x fun l prev ↦
    (W l).mulVec (if l.val = 0 then prev else reluVec prev)

private lemma forwardPreAct_zero {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : Fin (dims 0) → ℝ) :
    forwardPreAct dims W x 0 = x := by
  simp [forwardPreAct]

private lemma forwardPreAct_succ {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : Fin (dims 0) → ℝ) (l : Fin L) :
    forwardPreAct dims W x l.succ =
      (W l).mulVec (if l.val = 0 then forwardPreAct dims W x l.castSucc
        else reluVec (forwardPreAct dims W x l.castSucc)) := by
  simp [forwardPreAct]

private lemma forwardPreAct_castSucc {L : ℕ} (dims : Fin (L + 2) → ℕ)
    (W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : Fin (dims 0) → ℝ) (j : Fin (L + 1)) :
    forwardPreAct dims W x j.castSucc =
      forwardPreAct (fun i ↦ dims i.castSucc) (fun l ↦ W l.castSucc) x j := by
  refine Fin.induction ?_ ?_ j
  · rfl
  · intro l ih
    have h1 := forwardPreAct_succ dims W x l.castSucc
    have h2 := forwardPreAct_succ (fun i ↦ dims i.castSucc) (fun l ↦ W l.castSucc) x l
    change forwardPreAct dims W x l.castSucc.succ =
      forwardPreAct (fun i ↦ dims i.castSucc) (fun l ↦ W l.castSucc) x l.succ
    exact h1.trans (by simp only [Fin.val_castSucc, ih]; exact h2.symm)

private lemma reluVec_forwardPreAct_last : ∀ {L : ℕ} (dims : Fin (L + 2) → ℕ)
    (W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : Fin (dims 0) → ℝ),
    reluVec (forwardPreAct dims W x (Fin.last (L + 1))) = reluNet dims W x
  | 0, dims, W, x => by
    change reluVec (forwardPreAct dims W x (0 : Fin 1).succ) = reluNet dims W x
    rw [forwardPreAct_succ, reluNet_succ, reluNet_zero]
    rfl
  | L + 1, dims, W, x => by
    have hne : (Fin.last (L + 1)).val ≠ 0 := Nat.succ_ne_zero L
    have ih := reluVec_forwardPreAct_last (fun i ↦ dims i.castSucc) (fun l ↦ W l.castSucc) x
    change reluVec (forwardPreAct dims W x (Fin.last (L + 1)).succ) = reluNet dims W x
    rw [forwardPreAct_succ, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, forwardPreAct_castSucc, ih,
      reluNet_succ]

public section

/-- Forward implication of the `(L + 1)`-layer primal minimax representation on the unit sphere:
if `0 < fRpMulti mode dims W`, then every unit input `x` yields `0 ≤ fInj mode (dims 0)
(reluNet dims W x)`. -/
theorem fInj_nonneg_of_fRpMulti_pos_unit {mode : InjectivityMode} {L : ℕ}
    {dims : Fin (L + 2) → ℕ}
    {W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ}
    (hpos : 0 < fRpMulti mode dims W) {x : Fin (dims 0) → ℝ} (hx : euclNorm x = 1) :
    0 ≤ fInj mode (dims 0) (reluNet dims W x) := by
  by_contra hlt
  push Not at hlt
  let s := forwardPreAct dims W x
  have hs0 : euclNorm (s 0) = 1 := by simpa [s, forwardPreAct_zero] using hx
  have hslast : fInj mode (dims 0) (s (Fin.last (L + 1))) < 0 := by
    rwa [← fInj_reluVec, reluVec_forwardPreAct_last]
  have hinner : sSup {w : ℝ | ∃ y : (l : Fin (L + 1)) → Fin (dims l.succ) → ℝ,
      (∀ l : Fin (L + 1), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
      w = phiRpMulti dims W s y} = 0 := by
    refine sSup_eq_zero_of_forall_eq_zero ?_
    rintro w ⟨y, -, rfl⟩
    simp [phiRpMulti_def, s, forwardPreAct_succ]
  have hmem : (0 : ℝ) ∈ {v : ℝ | ∃ s' : (j : Fin (L + 2)) → Fin (dims j) → ℝ,
      euclNorm (s' 0) = 1 ∧ fInj mode (dims 0) (s' (Fin.last (L + 1))) < 0 ∧
      v = sSup {w : ℝ | ∃ y : (l : Fin (L + 1)) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin (L + 1), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRpMulti dims W s' y}} :=
    ⟨s, hs0, hslast, hinner.symm⟩
  have hle : fRpMulti mode dims W ≤ 0 := by
    rw [fRpMulti_def]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (sInf_le_zero_of_zero_mem hmem)
  linarith

/-- Forward implication of the `(L + 1)`-layer primal minimax representation for all nonzero
inputs `x`. -/
theorem fInj_nonneg_of_fRpMulti_pos {mode : InjectivityMode} {L : ℕ}
    {dims : Fin (L + 2) → ℕ}
    {W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ}
    (hpos : 0 < fRpMulti mode dims W) {x : Fin (dims 0) → ℝ} (hx : x ≠ 0) :
    0 ≤ fInj mode (dims 0) (reluNet dims W x) := by
  have hnx : 0 < euclNorm x :=
    lt_of_le_of_ne (euclNorm_nonneg x) (Ne.symm (mt (euclNorm_eq_zero_iff x).mp hx))
  let u : Fin (dims 0) → ℝ := (euclNorm x)⁻¹ • x
  have hu : euclNorm u = 1 := by
    rw [euclNorm_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
  have hxu : x = euclNorm x • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
  rw [hxu, reluNet_smul_of_nonneg dims W hnx.le, fInj_smul_of_pos mode (dims 0) hnx]
  exact fInj_nonneg_of_fRpMulti_pos_unit hpos hu

/-- If `0 < fRpMulti mode dims W`, every nonzero input `x` activates at least
`mode.threshold (dims 0)` output neurons. -/
theorem threshold_le_activeSupportCard_of_fRpMulti_pos {mode : InjectivityMode} {L : ℕ}
    {dims : Fin (L + 2) → ℕ}
    {W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ}
    (hpos : 0 < fRpMulti mode dims W) {x : Fin (dims 0) → ℝ} (hx : x ≠ 0) :
    mode.threshold (dims 0) ≤ activeSupportCard (reluNet dims W x) := by
  have h := fInj_nonneg_of_fRpMulti_pos hpos hx
  rw [fInj_def, sub_nonneg, Nat.cast_le] at h
  exact h

end

/-! ### 3. Operator-norm ball coercion bounds and depth-2 / depth-3 `fRpMulti` specializations -/

private lemma fInj_zero_lt_zero (mode : InjectivityMode) (n m : ℕ) [NeZero n] :
    fInj mode n (0 : Fin m → ℝ) < 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h0 : activeSupportCard (0 : Fin m → ℝ) = 0 := by simp [activeSupportCard_def]
  rw [fInj_lt_zero_iff, h0]
  cases mode <;> simp <;> omega

private lemma euclNorm_add_le {d : ℕ} (a b : Fin d → ℝ) :
    euclNorm (a + b) ≤ euclNorm a + euclNorm b := by
  have hsq : euclNorm (a + b) ^ 2 ≤ (euclNorm a + euclNorm b) ^ 2 := by
    have hcs : ∑ i : Fin d, a i * b i ≤ euclNorm a * euclNorm b :=
      (le_abs_self _).trans (abs_sum_mul_le_euclNorm a b)
    have hexp : ∑ i : Fin d, (a i + b i) ^ 2 =
        (∑ i : Fin d, a i ^ 2) + 2 * (∑ i : Fin d, a i * b i) + (∑ i : Fin d, b i ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [euclNorm_sq, Pi.add_def, hexp, add_sq, euclNorm_sq, euclNorm_sq]
    linarith
  nlinarith [euclNorm_nonneg (a + b), euclNorm_nonneg a, euclNorm_nonneg b]

public section

/-- Reverse triangle inequality for `euclNorm`: `‖v‖₂ - ‖u‖₂ ≤ ‖u - v‖₂`. -/
theorem sub_le_euclNorm_sub {d : ℕ} (u v : Fin d → ℝ) :
    euclNorm v - euclNorm u ≤ euclNorm (u - v) := by
  have h1 : euclNorm v ≤ euclNorm u + euclNorm (v - u) := by
    simpa [add_sub_cancel] using euclNorm_add_le u (v - u)
  have h2 : euclNorm (v - u) = euclNorm (u - v) := by
    have hneg : v - u = (-1 : ℝ) • (u - v) := by ext i; simp
    rw [hneg, euclNorm_smul]
    simp
  linarith

/-- Componentwise ReLU does not increase the Euclidean norm: `‖reluVec z‖₂ ≤ ‖z‖₂`. -/
theorem euclNorm_reluVec_le {m : ℕ} (z : Fin m → ℝ) :
    euclNorm (reluVec z) ≤ euclNorm z := by
  rw [euclNorm_def, euclNorm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hz : 0 ≤ z i
  · rw [reluVec_apply, relu_of_nonneg hz]
  · rw [reluVec_apply, relu_of_nonpos (le_of_not_ge hz)]
    nlinarith

/-- **2-layer operator-norm ball-to-unconstrained primal coercion.** Under operator-norm bounds
`‖A₁ x‖₂ ≤ (R₁ / 2) √n ‖x‖₂` and `‖A₂ u‖₂ ≤ (R₂ / (2 R₁)) √n ‖u‖₂`, the unconstrained 2-layer
primal value `fRp2` is bounded below by
`min (fRp2Ball mode R₁ R₂ A₁ A₂) (min (R₁ / 2) (R₂ / 2))`. -/
theorem min_fRp2Ball_le_fRp2 (mode : InjectivityMode) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {n m₁ m₂ : ℕ} [NeZero n] [NeZero m₁] [NeZero m₂]
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (hA₁ : ∀ x : Fin n → ℝ, euclNorm (A₁.mulVec x) ≤ (R₁ / 2) * √(n : ℝ) * euclNorm x)
    (hA₂ : ∀ u : Fin m₁ → ℝ, euclNorm (A₂.mulVec u) ≤ (R₂ / (2 * R₁)) * √(n : ℝ) * euclNorm u) :
    min (fRp2Ball mode R₁ R₂ A₁ A₂) (min (R₁ / 2) (R₂ / 2)) ≤ fRp2 mode A₁ A₂ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let S : Set ℝ := {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    euclNorm x = 1 ∧ fInj mode n t < 0 ∧
    v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t)}
  let Sball : Set ℝ := {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ),
    euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
    fInj mode n t < 0 ∧
    v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t)}
  have hSball_ne : Sball.Nonempty := by
    let x₀ : Fin n → ℝ := Pi.single (0 : Fin n) (1 : ℝ)
    refine ⟨_, x₀, 0, 0, by simp [x₀, euclNorm_def, Pi.single_apply], ?_, ?_,
      fInj_zero_lt_zero mode n m₂, rfl⟩
    · rw [euclNorm_zero]; positivity
    · rw [euclNorm_zero]; positivity
  have hSne : S.Nonempty := by
    obtain ⟨v₀, x₀, z₀, t₀, hx₀, -, -, hfi, hv₀⟩ := hSball_ne
    exact ⟨v₀, x₀, z₀, t₀, hx₀, hfi, hv₀⟩
  have hSball_bdd : BddBelow Sball := ⟨0, fun _ ⟨_, _, _, _, _, _, _, hv⟩ ↦ by
    rw [hv]
    exact add_nonneg (euclNorm_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hsn_pos.le) (euclNorm_nonneg _))⟩
  let c : ℝ := min (fRp2Ball mode R₁ R₂ A₁ A₂) (min (R₁ / 2) (R₂ / 2))
  rw [fRp2_eq_sInf_norm]
  change c ≤ (√(n : ℝ))⁻¹ * sInf S
  suffices hle : c * √(n : ℝ) ≤ sInf S by
    calc c = (√(n : ℝ))⁻¹ * (c * √(n : ℝ)) := by field_simp [hsn_pos.ne']
      _ ≤ (√(n : ℝ))⁻¹ * sInf S := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsn_pos.le)
  refine le_csInf hSne ?_
  rintro v ⟨x, z, t, hx, hfi, rfl⟩
  by_cases hz : euclNorm z ≤ R₁ * √(n : ℝ)
  · by_cases ht : euclNorm t ≤ R₂ * (n : ℝ)
    · have hmem : euclNorm (A₁.mulVec x - z) +
          (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) ∈ Sball :=
        ⟨x, z, t, hx, hz, ht, hfi, rfl⟩
      have hc1 : c ≤ fRp2Ball mode R₁ R₂ A₁ A₂ := min_le_left _ _
      rw [fRp2Ball_eq_sInf_norm] at hc1
      change c ≤ (√(n : ℝ))⁻¹ * sInf Sball at hc1
      have hcs : c * √(n : ℝ) ≤ sInf Sball := by
        calc c * √(n : ℝ) ≤ ((√(n : ℝ))⁻¹ * sInf Sball) * √(n : ℝ) :=
              mul_le_mul_of_nonneg_right hc1 hsn_pos.le
          _ = sInf Sball := by field_simp [hsn_pos.ne']
      exact hcs.trans (csInf_le hSball_bdd hmem)
    · push Not at ht
      have hrz : euclNorm (reluVec z) ≤ R₁ * √(n : ℝ) := (euclNorm_reluVec_le z).trans hz
      have hA₂_le : euclNorm (A₂.mulVec (reluVec z)) ≤ (R₂ / 2) * (n : ℝ) := by
        calc euclNorm (A₂.mulVec (reluVec z))
            ≤ (R₂ / (2 * R₁)) * √(n : ℝ) * euclNorm (reluVec z) := hA₂ (reluVec z)
          _ ≤ (R₂ / (2 * R₁)) * √(n : ℝ) * (R₁ * √(n : ℝ)) :=
              mul_le_mul_of_nonneg_left hrz (by positivity)
          _ = (R₂ / 2) * (√(n : ℝ) * √(n : ℝ)) := by field_simp [hR₁.ne']
          _ = (R₂ / 2) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      have hdiff : (R₂ / 2) * (n : ℝ) ≤ euclNorm (A₂.mulVec (reluVec z) - t) := by
        linarith [sub_le_euclNorm_sub (A₂.mulVec (reluVec z)) t]
      have hterm2 : (R₂ / 2) * √(n : ℝ) ≤
          (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) := by
        calc (R₂ / 2) * √(n : ℝ)
            = (√(n : ℝ))⁻¹ * ((R₂ / 2) * (√(n : ℝ) * √(n : ℝ))) := by field_simp [hsn_pos.ne']
          _ = (√(n : ℝ))⁻¹ * ((R₂ / 2) * (n : ℝ)) := by rw [Real.mul_self_sqrt hn_pos.le]
          _ ≤ (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hsn_pos.le)
      have hc2 : c * √(n : ℝ) ≤ (R₂ / 2) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hsn_pos.le
      linarith [euclNorm_nonneg (A₁.mulVec x - z)]
  · push Not at hz
    have hA₁_le : euclNorm (A₁.mulVec x) ≤ (R₁ / 2) * √(n : ℝ) := by
      simpa [hx] using hA₁ x
    have hdiff : (R₁ / 2) * √(n : ℝ) ≤ euclNorm (A₁.mulVec x - z) := by
      linarith [sub_le_euclNorm_sub (A₁.mulVec x) z]
    have hc1 : c * √(n : ℝ) ≤ (R₁ / 2) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hsn_pos.le
    have hnonneg2 : 0 ≤ (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) :=
      mul_nonneg (inv_nonneg.mpr hsn_pos.le) (euclNorm_nonneg _)
    linarith

/-- **3-layer operator-norm ball-to-unconstrained primal coercion.** Under operator-norm bounds on
`A₁`, `A₂`, and `A₃`, the unconstrained 3-layer primal value `fRp3` is bounded below by
`min (fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃) (min (R₁ / 2) (min (R₂ / 2) (R₃ / 2)))`. -/
theorem min_fRp3Ball_le_fRp3 (mode : InjectivityMode) {R₁ R₂ R₃ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    {n m₁ m₂ m₃ : ℕ} [NeZero n] [NeZero m₁] [NeZero m₂] [NeZero m₃]
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (A₂ : Matrix (Fin m₂) (Fin m₁) ℝ)
    (A₃ : Matrix (Fin m₃) (Fin m₂) ℝ)
    (hA₁ : ∀ x : Fin n → ℝ, euclNorm (A₁.mulVec x) ≤ (R₁ / 2) * √(n : ℝ) * euclNorm x)
    (hA₂ : ∀ u : Fin m₁ → ℝ, euclNorm (A₂.mulVec u) ≤ (R₂ / (2 * R₁)) * √(n : ℝ) * euclNorm u)
    (hA₃ : ∀ w : Fin m₂ → ℝ, euclNorm (A₃.mulVec w) ≤ (R₃ / (2 * R₂)) * √(n : ℝ) * euclNorm w) :
    min (fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃) (min (R₁ / 2) (min (R₂ / 2) (R₃ / 2))) ≤
      fRp3 mode A₁ A₂ A₃ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let S : Set ℝ := {v : ℝ | ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
    euclNorm x = 1 ∧ fInj mode n t₁ < 0 ∧
    v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) +
      (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁)}
  let Sball : Set ℝ := {v : ℝ |
    ∃ (x : Fin n → ℝ) (z : Fin m₁ → ℝ) (t : Fin m₂ → ℝ) (t₁ : Fin m₃ → ℝ),
      euclNorm x = 1 ∧ euclNorm z ≤ R₁ * √(n : ℝ) ∧ euclNorm t ≤ R₂ * (n : ℝ) ∧
      euclNorm t₁ ≤ R₃ * (n : ℝ) * √(n : ℝ) ∧ fInj mode n t₁ < 0 ∧
      v = euclNorm (A₁.mulVec x - z) + (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) +
        (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁)}
  have hSball_ne : Sball.Nonempty := by
    let x₀ : Fin n → ℝ := Pi.single (0 : Fin n) (1 : ℝ)
    refine ⟨_, x₀, 0, 0, 0, by simp [x₀, euclNorm_def, Pi.single_apply], ?_, ?_, ?_,
      fInj_zero_lt_zero mode n m₃, rfl⟩
    · rw [euclNorm_zero]; positivity
    · rw [euclNorm_zero]; positivity
    · rw [euclNorm_zero]; positivity
  have hSne : S.Nonempty := by
    obtain ⟨v₀, x₀, z₀, t₀, t₁₀, hx₀, -, -, -, hfi, hv₀⟩ := hSball_ne
    exact ⟨v₀, x₀, z₀, t₀, t₁₀, hx₀, hfi, hv₀⟩
  have hSball_bdd : BddBelow Sball := ⟨0, fun _ ⟨_, _, _, _, _, _, _, _, _, hv⟩ ↦ by
    rw [hv]
    exact add_nonneg
      (add_nonneg (euclNorm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hsn_pos.le) (euclNorm_nonneg _)))
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (euclNorm_nonneg _))⟩
  let c : ℝ := min (fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃) (min (R₁ / 2) (min (R₂ / 2) (R₃ / 2)))
  rw [fRp3_eq_sInf_norm]
  change c ≤ (√(n : ℝ))⁻¹ * sInf S
  suffices hle : c * √(n : ℝ) ≤ sInf S by
    calc c = (√(n : ℝ))⁻¹ * (c * √(n : ℝ)) := by field_simp [hsn_pos.ne']
      _ ≤ (√(n : ℝ))⁻¹ * sInf S := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsn_pos.le)
  refine le_csInf hSne ?_
  rintro v ⟨x, z, t, t₁, hx, hfi, rfl⟩
  by_cases hz : euclNorm z ≤ R₁ * √(n : ℝ)
  · by_cases ht : euclNorm t ≤ R₂ * (n : ℝ)
    · by_cases ht₁ : euclNorm t₁ ≤ R₃ * (n : ℝ) * √(n : ℝ)
      · have hmem : euclNorm (A₁.mulVec x - z) +
            (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) +
            (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁) ∈ Sball :=
          ⟨x, z, t, t₁, hx, hz, ht, ht₁, hfi, rfl⟩
        have hc1 : c ≤ fRp3Ball mode R₁ R₂ R₃ A₁ A₂ A₃ := min_le_left _ _
        rw [fRp3Ball_eq_sInf_norm] at hc1
        change c ≤ (√(n : ℝ))⁻¹ * sInf Sball at hc1
        have hcs : c * √(n : ℝ) ≤ sInf Sball := by
          calc c * √(n : ℝ) ≤ ((√(n : ℝ))⁻¹ * sInf Sball) * √(n : ℝ) :=
                mul_le_mul_of_nonneg_right hc1 hsn_pos.le
            _ = sInf Sball := by field_simp [hsn_pos.ne']
        exact hcs.trans (csInf_le hSball_bdd hmem)
      · push Not at ht₁
        have hrt : euclNorm (reluVec t) ≤ R₂ * (n : ℝ) := (euclNorm_reluVec_le t).trans ht
        have hA₃_le : euclNorm (A₃.mulVec (reluVec t)) ≤ (R₃ / 2) * (n : ℝ) * √(n : ℝ) := by
          calc euclNorm (A₃.mulVec (reluVec t))
              ≤ (R₃ / (2 * R₂)) * √(n : ℝ) * euclNorm (reluVec t) := hA₃ (reluVec t)
            _ ≤ (R₃ / (2 * R₂)) * √(n : ℝ) * (R₂ * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hrt (by positivity)
            _ = (R₃ / 2) * (n : ℝ) * √(n : ℝ) := by field_simp [hR₂.ne']
        have hdiff : (R₃ / 2) * (n : ℝ) * √(n : ℝ) ≤ euclNorm (A₃.mulVec (reluVec t) - t₁) := by
          linarith [sub_le_euclNorm_sub (A₃.mulVec (reluVec t)) t₁]
        have hterm3 : (R₃ / 2) * √(n : ℝ) ≤
            (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁) := by
          calc (R₃ / 2) * √(n : ℝ)
              = (n : ℝ)⁻¹ * ((R₃ / 2) * (n : ℝ) * √(n : ℝ)) := by field_simp [hn_pos.ne']
            _ ≤ (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁) :=
                mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hn_pos.le)
        have hc3 : c * √(n : ℝ) ≤ (R₃ / 2) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hsn_pos.le
        have hnonneg2 : 0 ≤ (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) :=
          mul_nonneg (inv_nonneg.mpr hsn_pos.le) (euclNorm_nonneg _)
        linarith [euclNorm_nonneg (A₁.mulVec x - z)]
    · push Not at ht
      have hrz : euclNorm (reluVec z) ≤ R₁ * √(n : ℝ) := (euclNorm_reluVec_le z).trans hz
      have hA₂_le : euclNorm (A₂.mulVec (reluVec z)) ≤ (R₂ / 2) * (n : ℝ) := by
        calc euclNorm (A₂.mulVec (reluVec z))
            ≤ (R₂ / (2 * R₁)) * √(n : ℝ) * euclNorm (reluVec z) := hA₂ (reluVec z)
          _ ≤ (R₂ / (2 * R₁)) * √(n : ℝ) * (R₁ * √(n : ℝ)) :=
              mul_le_mul_of_nonneg_left hrz (by positivity)
          _ = (R₂ / 2) * (√(n : ℝ) * √(n : ℝ)) := by field_simp [hR₁.ne']
          _ = (R₂ / 2) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      have hdiff : (R₂ / 2) * (n : ℝ) ≤ euclNorm (A₂.mulVec (reluVec z) - t) := by
        linarith [sub_le_euclNorm_sub (A₂.mulVec (reluVec z)) t]
      have hterm2 : (R₂ / 2) * √(n : ℝ) ≤
          (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) := by
        calc (R₂ / 2) * √(n : ℝ)
            = (√(n : ℝ))⁻¹ * ((R₂ / 2) * (√(n : ℝ) * √(n : ℝ))) := by field_simp [hsn_pos.ne']
          _ = (√(n : ℝ))⁻¹ * ((R₂ / 2) * (n : ℝ)) := by rw [Real.mul_self_sqrt hn_pos.le]
          _ ≤ (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) :=
              mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hsn_pos.le)
      have hc2 : c * √(n : ℝ) ≤ (R₂ / 2) * √(n : ℝ) :=
        mul_le_mul_of_nonneg_right
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hsn_pos.le
      have hnonneg3 : 0 ≤ (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁) :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (euclNorm_nonneg _)
      linarith [euclNorm_nonneg (A₁.mulVec x - z)]
  · push Not at hz
    have hA₁_le : euclNorm (A₁.mulVec x) ≤ (R₁ / 2) * √(n : ℝ) := by
      simpa [hx] using hA₁ x
    have hdiff : (R₁ / 2) * √(n : ℝ) ≤ euclNorm (A₁.mulVec x - z) := by
      linarith [sub_le_euclNorm_sub (A₁.mulVec x) z]
    have hc1 : c * √(n : ℝ) ≤ (R₁ / 2) * √(n : ℝ) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hsn_pos.le
    have hnonneg2 : 0 ≤ (√(n : ℝ))⁻¹ * euclNorm (A₂.mulVec (reluVec z) - t) :=
      mul_nonneg (inv_nonneg.mpr hsn_pos.le) (euclNorm_nonneg _)
    have hnonneg3 : 0 ≤ (n : ℝ)⁻¹ * euclNorm (A₃.mulVec (reluVec t) - t₁) :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (euclNorm_nonneg _)
    linarith

/-- At depth `L = 2`, the general multi-layer primal minimax functional `fRpMulti` coincides with
`fRp2`. -/
theorem fRpMulti_two_eq_fRp2 (mode : InjectivityMode) (dims : Fin 3 → ℕ)
    (W : (l : Fin 2) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    fRpMulti mode dims W = fRp2 mode (W 0) (W 1) := by
  rw [fRpMulti_def, fRp2_def]
  congr 2
  ext v
  have hinner (s : (j : Fin 3) → Fin (dims j) → ℝ) :
      {w : ℝ | ∃ y : (l : Fin 2) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin 2, euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRpMulti dims W s y} =
      {w : ℝ | ∃ (y₁ : Fin (dims 1) → ℝ) (y₂ : Fin (dims 2) → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(dims 0 : ℝ))⁻¹ ∧
        w = phiRp2 (W 0) (W 1) (s 0) (s 1) (s 2) y₁ y₂} := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y 0, y 1, by simpa using hy 0, by simpa using hy 1, ?_⟩
      rw [phiRpMulti_def, Fin.sum_univ_two, phiRp2_def]
      rfl
    · rintro ⟨y₁, y₂, hy₁, hy₂, rfl⟩
      let y : (l : Fin 2) → Fin (dims l.succ) → ℝ := Fin.cases y₁ (Fin.cases y₂ (fun i ↦ i.elim0))
      have hy0 : y 0 = y₁ := rfl
      have hy1 : y 1 = y₂ := rfl
      refine ⟨y, fun l ↦ ?_, ?_⟩
      · fin_cases l
        · change euclNorm (y 0) = ((√(dims 0 : ℝ))⁻¹) ^ 0
          rw [hy0, pow_zero]; exact hy₁
        · change euclNorm (y 1) = ((√(dims 0 : ℝ))⁻¹) ^ 1
          rw [hy1, pow_one]; exact hy₂
      · rw [phiRpMulti_def, Fin.sum_univ_two, phiRp2_def]
        rfl
  constructor
  · rintro ⟨s, hs0, hfi, rfl⟩
    rw [hinner s]
    exact ⟨s 0, s 1, s 2, hs0, hfi, rfl⟩
  · rintro ⟨x, z, t, hx, hfi, rfl⟩
    let s : (j : Fin 3) → Fin (dims j) → ℝ :=
      Fin.cases x (Fin.cases z (Fin.cases t (fun i ↦ i.elim0)))
    refine ⟨s, hx, hfi, ?_⟩
    rw [hinner s]
    rfl

/-- At depth `L = 3`, the general multi-layer primal minimax functional `fRpMulti` coincides with
`fRp3`. -/
theorem fRpMulti_three_eq_fRp3 (mode : InjectivityMode) (dims : Fin 4 → ℕ)
    (W : (l : Fin 3) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    fRpMulti mode dims W = fRp3 mode (W 0) (W 1) (W 2) := by
  rw [fRpMulti_def, fRp3_def]
  congr 2
  ext v
  have hsq : ((√(dims 0 : ℝ))⁻¹) ^ 2 = (dims 0 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hinner (s : (j : Fin 4) → Fin (dims j) → ℝ) :
      {w : ℝ | ∃ y : (l : Fin 3) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin 3, euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRpMulti dims W s y} =
      {w : ℝ | ∃ (y₁ : Fin (dims 1) → ℝ) (y₂ : Fin (dims 2) → ℝ) (y₃ : Fin (dims 3) → ℝ),
        euclNorm y₁ = 1 ∧ euclNorm y₂ = (√(dims 0 : ℝ))⁻¹ ∧ euclNorm y₃ = (dims 0 : ℝ)⁻¹ ∧
        w = phiRp3 (W 0) (W 1) (W 2) (s 0) (s 1) (s 2) (s 3) y₁ y₂ y₃} := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩
      have hy2 : euclNorm (y 2) = (dims 0 : ℝ)⁻¹ := by simpa [hsq] using hy 2
      refine ⟨y 0, y 1, y 2, by simpa using hy 0, by simpa using hy 1, hy2, ?_⟩
      rw [phiRpMulti_def, Fin.sum_univ_three, phiRp3_def]
      rfl
    · rintro ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, rfl⟩
      let y : (l : Fin 3) → Fin (dims l.succ) → ℝ :=
        Fin.cases y₁ (Fin.cases y₂ (Fin.cases y₃ (fun i ↦ i.elim0)))
      have hy0' : y 0 = y₁ := rfl
      have hy1' : y 1 = y₂ := rfl
      have hy2' : y 2 = y₃ := rfl
      refine ⟨y, fun l ↦ ?_, ?_⟩
      · fin_cases l
        · change euclNorm (y 0) = ((√(dims 0 : ℝ))⁻¹) ^ 0
          rw [hy0', pow_zero]; exact hy₁
        · change euclNorm (y 1) = ((√(dims 0 : ℝ))⁻¹) ^ 1
          rw [hy1', pow_one]; exact hy₂
        · change euclNorm (y 2) = ((√(dims 0 : ℝ))⁻¹) ^ 2
          rw [hy2', hsq]; exact hy₃
      · rw [phiRpMulti_def, Fin.sum_univ_three, phiRp3_def]
        rfl
  constructor
  · rintro ⟨s, hs0, hfi, rfl⟩
    rw [hinner s]
    exact ⟨s 0, s 1, s 2, s 3, hs0, hfi, rfl⟩
  · rintro ⟨x, z, t, t₁, hx, hfi, rfl⟩
    let s : (j : Fin 4) → Fin (dims j) → ℝ :=
      Fin.cases x (Fin.cases z (Fin.cases t (Fin.cases t₁ (fun i ↦ i.elim0))))
    refine ⟨s, hx, hfi, ?_⟩
    rw [hinner s]
    rfl

end

end Papers.arxiv_2412_19677
