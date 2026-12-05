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

public import Papers.arxiv_2412_19677.GaussianCoordinates
public import Papers.arxiv_2412_19677.InjectivityAlgebra

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Multi-Layer Random Duality Spaces, Euclidean-Norm Forms, and Flat Gaussian Coordinates

Defines the `(d + 2)`-layer Gaussian dual space, product Gaussian measure, random dual objective,
operator-norm ball-regularized primal and dual minimax functionals, dual-solved Euclidean-norm
representations, operator-norm ball-to-unconstrained primal coercion, and measure-preserving flat
Gaussian coordinate equivalences for Mihailo Stojnic, *"Deep ReLU networks -- injectivity capacity
upper bounds"*, `arXiv:2412.19677v1` (Section 3.2).

## Source Correspondence

- `GaussianDualMulti`, `gaussianDualMultiMeasure`, `phiRdMulti`, `fRpMultiBall`, `fRdMultiBall`,
  `phi0_MultiBall`: Multi-layer RDT minimax programs generalizing `(eq:ta11)`, `(eq:ta16)`,
  `(eq:3layta11)`, and `(eq:3layta16)` to `(d + 2)` layers.
- `sSup_phiRpMulti_eq`, `sSup_phiRdMulti_eq`, `fRpMulti_eq_sInf_norm`, `fRpMultiBall_eq_sInf_norm`,
  `fRdMultiBall_eq_sInf_norm`: Closed Euclidean-norm forms of the multi-layer primal and dual
  minimax programs.
- `min_fRpMultiBall_le_fRpMulti`, `norm_inv_pow_sqrt_sq_mul_le`: Operator-norm ball coercion and
  layerwise inverse-square-root variance scaling.
- `PrimalMultiIdx`, `DualMultiIdx`, `primalMultiOfFlat`, `dualMultiOfFlat`,
  `primalMultiMeasEquiv`, `dualMultiMeasEquiv`, `measurePreserving_primalMultiMeasEquiv`,
  `measurePreserving_dualMultiMeasEquiv`: Flat Gaussian coordinates for multi-layer Gordon
  comparison and Lipschitz concentration.
-/

namespace Papers.arxiv_2412_19677

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix

public section

/-! ### Part 1: Multi-Layer Dual Space, Measure, and Minimax Objectives -/

/-- `(d + 2)`-layer Gaussian dual tuple `(g^{(1)}, …, g^{(d+2)}, h^{(1)}, …, h^{(d+2)})`. -/
abbrev GaussianDualMulti {d : ℕ} (dims : Fin (d + 3) → ℕ) :=
  ((l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) ×
    ((l : Fin (d + 2)) → Fin (dims l.castSucc) → ℝ)

/-- Standard i.i.d. normal product measure on `GaussianDualMulti dims`. -/
noncomputable def gaussianDualMultiMeasure {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    Measure (GaussianDualMulti dims) :=
  (Measure.pi fun l : Fin (d + 2) ↦
      Measure.pi fun _ : Fin (dims l.succ) ↦ gaussianReal 0 1).prod
    (Measure.pi fun l : Fin (d + 2) ↦
      Measure.pi fun _ : Fin (dims l.castSucc) ↦ gaussianReal 0 1)

/-- Unfolding lemma for `gaussianDualMultiMeasure`. -/
theorem gaussianDualMultiMeasure_def {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    gaussianDualMultiMeasure dims =
      (Measure.pi fun l : Fin (d + 2) ↦
          Measure.pi fun _ : Fin (dims l.succ) ↦ gaussianReal 0 1).prod
        (Measure.pi fun l : Fin (d + 2) ↦
          Measure.pi fun _ : Fin (dims l.castSucc) ↦ gaussianReal 0 1) := by
  unfold gaussianDualMultiMeasure; rfl

instance isProbabilityMeasure_gaussianDualMultiMeasure {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    IsProbabilityMeasure (gaussianDualMultiMeasure dims) := by
  rw [gaussianDualMultiMeasure_def]; infer_instance

/-- `(d + 2)`-layer random dual Lagrangian objective `ϕ_{rd}^{(d + 2)}`. -/
noncomputable def phiRdMulti {d : ℕ} (dims : Fin (d + 3) → ℕ) (G : GaussianDualMulti dims)
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ)
    (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) : ℝ :=
  (∑ a : Fin (dims 0), s 0 a * G.2 0 a) +
    (∑ l : Fin (d + 2), if l.val = 0 then 0 else ((√(dims 0 : ℝ))⁻¹) ^ l.val *
      (∑ a : Fin (dims l.castSucc), relu (s l.castSucc a) * G.2 l a)) +
    (∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ),
      y l i * ((if l.val = 0 then 1 else euclNorm (reluVec (s l.castSucc))) * G.1 l i -
        s l.succ i))

/-- Unfolding lemma for `phiRdMulti`. -/
theorem phiRdMulti_def {d : ℕ} (dims : Fin (d + 3) → ℕ) (G : GaussianDualMulti dims)
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ)
    (y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ) :
    phiRdMulti dims G s y =
      (∑ a : Fin (dims 0), s 0 a * G.2 0 a) +
        (∑ l : Fin (d + 2), if l.val = 0 then 0 else ((√(dims 0 : ℝ))⁻¹) ^ l.val *
          (∑ a : Fin (dims l.castSucc), relu (s l.castSucc a) * G.2 l a)) +
        (∑ l : Fin (d + 2), ∑ i : Fin (dims l.succ),
          y l i * ((if l.val = 0 then 1 else euclNorm (reluVec (s l.castSucc))) * G.1 l i -
            s l.succ i)) := by
  unfold phiRdMulti; rfl

/-- Operator-norm ball-regularized `(d + 2)`-layer primal minimax value `f_{rp}^{ball}`. -/
noncomputable def fRpMultiBall (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ)
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) : ℝ :=
  (√(dims 0 : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
      euclNorm (s 0) = 1 ∧
      (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
      fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
      v = sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRpMulti dims W s y}}

/-- Unfolding lemma for `fRpMultiBall`. -/
theorem fRpMultiBall_def (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ)
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    fRpMultiBall mode R dims W = (√(dims 0 : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
        euclNorm (s 0) = 1 ∧
        (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
        fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
        v = sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
          (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
          w = phiRpMulti dims W s y}} := by
  unfold fRpMultiBall; rfl

/-- Operator-norm ball-regularized `(d + 2)`-layer random dual minimax value `f_{rd}^{ball}`. -/
noncomputable def fRdMultiBall (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) (G : GaussianDualMulti dims) : ℝ :=
  (√(dims 0 : ℝ))⁻¹ *
    sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
      euclNorm (s 0) = 1 ∧
      (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
      fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
      v = sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRdMulti dims G s y}}

/-- Unfolding lemma for `fRdMultiBall`. -/
theorem fRdMultiBall_def (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) (G : GaussianDualMulti dims) :
    fRdMultiBall mode R dims G = (√(dims 0 : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
        euclNorm (s 0) = 1 ∧
        (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
        fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
        v = sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
          (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
          w = phiRdMulti dims G s y}} := by
  unfold fRdMultiBall; rfl

/-- Asymptotic expected ball-regularized `(d + 2)`-layer random dual value `ϕ₀^{ball}`. -/
noncomputable def phi0_MultiBall (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (m : ℕ → Fin (d + 3) → ℕ) : ℝ :=
  limUnder atTop fun n : ℕ ↦
    ∫ G, fRdMultiBall mode R (m n) G ∂(gaussianDualMultiMeasure (m n))

/-- Unfolding lemma for `phi0_MultiBall`. -/
theorem phi0_MultiBall_def (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (m : ℕ → Fin (d + 3) → ℕ) :
    phi0_MultiBall mode R m = limUnder atTop fun n : ℕ ↦
      ∫ G, fRdMultiBall mode R (m n) G ∂(gaussianDualMultiMeasure (m n)) := by
  unfold phi0_MultiBall; rfl

end

/-! ### Part 2: Dual-Solved Euclidean-Norm Representations -/

private lemma sSup_sum_inner_eq_sum_mul_euclNorm {L : ℕ} {m : Fin L → ℕ}
    [∀ l : Fin L, NeZero (m l)] {c : Fin L → ℝ} (hc : ∀ l, 0 ≤ c l)
    (v : (l : Fin L) → Fin (m l) → ℝ) :
    sSup {w : ℝ | ∃ y : (l : Fin L) → Fin (m l) → ℝ,
      (∀ l : Fin L, euclNorm (y l) = c l) ∧
      w = ∑ l : Fin L, ∑ i : Fin (m l), y l i * v l i} =
      ∑ l : Fin L, c l * euclNorm (v l) := by
  let S : Set ℝ := {w : ℝ | ∃ y : (l : Fin L) → Fin (m l) → ℝ,
    (∀ l : Fin L, euclNorm (y l) = c l) ∧ w = ∑ l : Fin L, ∑ i : Fin (m l), y l i * v l i}
  have hne : S.Nonempty := ⟨_, fun l ↦ c l • Pi.single 0 1, fun l ↦ euclNorm_single_eq (hc l), rfl⟩
  have hle : ∀ w ∈ S, w ≤ ∑ l : Fin L, c l * euclNorm (v l) := by
    rintro w ⟨y, hy, rfl⟩
    refine Finset.sum_le_sum fun l _ ↦ ?_
    calc ∑ i : Fin (m l), y l i * v l i ≤ |∑ i : Fin (m l), y l i * v l i| := le_abs_self _
      _ ≤ euclNorm (y l) * euclNorm (v l) := abs_sum_mul_le_euclNorm (y l) (v l)
      _ = c l * euclNorm (v l) := by rw [hy l]
  refine le_antisymm (csSup_le hne hle) (le_csSup ⟨_, hle⟩ ?_)
  let yStar : (l : Fin L) → Fin (m l) → ℝ := fun l ↦
    if v l = 0 then c l • Pi.single (0 : Fin (m l)) (1 : ℝ) else (c l / euclNorm (v l)) • v l
  refine ⟨yStar, fun l ↦ ?_, (Finset.sum_congr rfl fun l _ ↦ ?_).symm⟩
  · by_cases hv : v l = 0
    · simp only [yStar, ite_eq_left_iff.mpr fun h ↦ absurd hv h]; exact euclNorm_single_eq (hc l)
    · have hnv : 0 < euclNorm (v l) :=
        lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm (mt (euclNorm_eq_zero_iff (v l)).mp hv))
      simp only [yStar, ite_eq_right_iff.mpr fun h ↦ absurd h hv, euclNorm_smul,
        abs_of_nonneg (div_nonneg (hc l) hnv.le), div_mul_cancel₀ _ hnv.ne']
  · by_cases hv : v l = 0
    · simp [yStar, hv]
    · have hnv : 0 < euclNorm (v l) :=
        lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm (mt (euclNorm_eq_zero_iff (v l)).mp hv))
      simp only [yStar, ite_eq_right_iff.mpr fun h ↦ absurd h hv, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin (m l), (c l / euclNorm (v l) * v l i) * v l i
          = (c l / euclNorm (v l)) * ∑ i : Fin (m l), v l i ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (c l / euclNorm (v l)) * euclNorm (v l) ^ 2 := by rw [euclNorm_sq]
        _ = c l * euclNorm (v l) := by field_simp [hnv.ne']

private lemma sSup_const_add {A : Set ℝ} (hAne : A.Nonempty) (hAbdd : BddAbove A) (K : ℝ) :
    sSup {w : ℝ | ∃ a ∈ A, w = K + a} = K + sSup A := by
  let S : Set ℝ := {w : ℝ | ∃ a ∈ A, w = K + a}
  obtain ⟨a₀, ha₀⟩ := hAne; obtain ⟨M, hM⟩ := hAbdd
  have hSne : S.Nonempty := ⟨K + a₀, a₀, ha₀, rfl⟩
  have hSbdd : BddAbove S := ⟨K + M, fun _ ⟨a, ha, hw⟩ ↦ by linarith [hM ha]⟩
  refine le_antisymm (csSup_le hSne fun _ ⟨a, ha, hw⟩ ↦ by linarith [le_csSup ⟨M, hM⟩ ha]) ?_
  have hle : sSup A ≤ sSup S - K :=
    csSup_le ⟨a₀, ha₀⟩ fun a ha ↦ le_sub_iff_add_le.mpr (le_csSup hSbdd ⟨a, ha, add_comm a K⟩)
  linarith

private lemma sInf_const_add_eq {A B : Set ℝ} (hBne : B.Nonempty) (hBbdd : BddBelow B) :
    sInf {v : ℝ | ∃ b ∈ B, ∃ a ∈ A, v = b + a} = sInf {v : ℝ | ∃ a ∈ A, v = sInf B + a} := by
  let S₁ : Set ℝ := {v : ℝ | ∃ b ∈ B, ∃ a ∈ A, v = b + a}
  let S₂ : Set ℝ := {v : ℝ | ∃ a ∈ A, v = sInf B + a}
  change sInf S₁ = sInf S₂
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have h₁ : S₁ = ∅ := by ext v; simp [S₁]
    have h₂ : S₂ = ∅ := by ext v; simp [S₂]
    rw [h₁, h₂]
  · obtain ⟨b₀, hb₀⟩ := hBne
    by_cases hAbdd : BddBelow A
    · obtain ⟨la, hla⟩ := hAbdd
      have hS₁ne : S₁.Nonempty := ⟨b₀ + a₀, b₀, hb₀, a₀, ha₀, rfl⟩
      have hS₂ne : S₂.Nonempty := ⟨sInf B + a₀, a₀, ha₀, rfl⟩
      have hS₁bdd : BddBelow S₁ := ⟨sInf B + la, fun _ ⟨b, hb, a, ha, hv⟩ ↦
        hv ▸ add_le_add (csInf_le hBbdd hb) (hla ha)⟩
      have hS₂bdd : BddBelow S₂ := ⟨sInf B + la, fun _ ⟨a, ha, hv⟩ ↦ by linarith [hla ha]⟩
      refine le_antisymm ?_ ?_
      · refine le_csInf hS₂ne fun _ ⟨a, ha, hv⟩ ↦ hv ▸ ?_
        have hle : sInf S₁ - a ≤ sInf B :=
          le_csInf ⟨b₀, hb₀⟩ fun b hb ↦ by linarith [csInf_le hS₁bdd ⟨b, hb, a, ha, rfl⟩]
        linarith
      · exact le_csInf hS₁ne fun _ ⟨b, hb, a, ha, hv⟩ ↦ by
          linarith [csInf_le hS₂bdd ⟨a, ha, rfl⟩, csInf_le hBbdd hb]
    · have hS₁not : ¬BddBelow S₁ := fun ⟨L, hL⟩ ↦
        hAbdd ⟨L - b₀, fun a ha ↦ by linarith [hL ⟨b₀, hb₀, a, ha, rfl⟩]⟩
      have hS₂not : ¬BddBelow S₂ := fun ⟨L, hL⟩ ↦
        hAbdd ⟨L - sInf B, fun a ha ↦ by linarith [hL ⟨a, ha, rfl⟩]⟩
      rw [csInf_of_not_bddBelow hS₁not, csInf_of_not_bddBelow hS₂not]

public section

/-- Inner spherical supremum of `phiRpMulti` in closed Euclidean-norm form. -/
theorem sSup_phiRpMulti_eq {d : ℕ} (dims : Fin (d + 3) → ℕ)
    [∀ l : Fin (d + 2), NeZero (dims l.succ)]
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) :
    sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
      (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
      w = phiRpMulti dims W s y} =
      ∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        euclNorm ((W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) -
          s l.succ) := by
  have hc : ∀ l : Fin (d + 2), 0 ≤ ((√(dims 0 : ℝ))⁻¹) ^ l.val := fun _ ↦ by positivity
  simpa only [phiRpMulti_def, Pi.sub_apply] using
    sSup_sum_inner_eq_sum_mul_euclNorm hc fun l ↦
      (W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) - s l.succ

/-- Inner spherical supremum of `phiRdMulti` in closed Euclidean-norm form. -/
theorem sSup_phiRdMulti_eq {d : ℕ} (dims : Fin (d + 3) → ℕ)
    [∀ l : Fin (d + 2), NeZero (dims l.succ)] (G : GaussianDualMulti dims)
    (s : (j : Fin (d + 3)) → Fin (dims j) → ℝ) :
    sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
      (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
      w = phiRdMulti dims G s y} =
      (∑ a : Fin (dims 0), s 0 a * G.2 0 a) +
        (∑ l : Fin (d + 2), if l.val = 0 then 0 else ((√(dims 0 : ℝ))⁻¹) ^ l.val *
          (∑ a : Fin (dims l.castSucc), relu (s l.castSucc a) * G.2 l a)) +
        (∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
          euclNorm (fun i ↦ (if l.val = 0 then 1 else euclNorm (reluVec (s l.castSucc))) *
            G.1 l i - s l.succ i)) := by
  let K : ℝ := (∑ a : Fin (dims 0), s 0 a * G.2 0 a) +
    (∑ l : Fin (d + 2), if l.val = 0 then 0 else ((√(dims 0 : ℝ))⁻¹) ^ l.val *
      (∑ a : Fin (dims l.castSucc), relu (s l.castSucc a) * G.2 l a))
  let v : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ := fun l i ↦
    (if l.val = 0 then 1 else euclNorm (reluVec (s l.castSucc))) * G.1 l i - s l.succ i
  let c : Fin (d + 2) → ℝ := fun l ↦ ((√(dims 0 : ℝ))⁻¹) ^ l.val
  have hc : ∀ l, 0 ≤ c l := fun _ ↦ by positivity
  let A : Set ℝ := {u : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
    (∀ l : Fin (d + 2), euclNorm (y l) = c l) ∧ u = ∑ l, ∑ i, y l i * v l i}
  have hAne : A.Nonempty := ⟨_, fun l ↦ c l • Pi.single 0 1,
    fun l ↦ euclNorm_single_eq (hc l), rfl⟩
  have hAbdd : BddAbove A := ⟨∑ l, c l * euclNorm (v l), fun _ ⟨y, hy, hw⟩ ↦
    hw ▸ Finset.sum_le_sum fun l _ ↦ (le_abs_self _).trans
      ((abs_sum_mul_le_euclNorm (y l) (v l)).trans_eq (by rw [hy l]))⟩
  have hset : {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
      (∀ l : Fin (d + 2), euclNorm (y l) = c l) ∧ w = phiRdMulti dims G s y} =
      {w : ℝ | ∃ a ∈ A, w = K + a} := by
    ext w; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, phiRdMulti_def dims G s y⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (phiRdMulti_def dims G s y).symm⟩
  change sSup {w : ℝ | ∃ y, (∀ l, euclNorm (y l) = c l) ∧ w = phiRdMulti dims G s y} = _
  rw [hset, sSup_const_add hAne hAbdd K, sSup_sum_inner_eq_sum_mul_euclNorm hc v]

/-- Dual-solved Euclidean-norm representation of the `(d + 2)`-layer primal minimax value
`fRpMulti`. -/
theorem fRpMulti_eq_sInf_norm (mode : InjectivityMode) {d : ℕ} (dims : Fin (d + 3) → ℕ)
    [∀ l : Fin (d + 2), NeZero (dims l.succ)]
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    fRpMulti mode dims W = (√(dims 0 : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
        euclNorm (s 0) = 1 ∧ fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
        v = ∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
          euclNorm ((W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) -
            s l.succ)} := by
  rw [fRpMulti_def]; congr 2; ext v; simp only [Set.mem_ofPred_eq, sSup_phiRpMulti_eq]

/-- Dual-solved Euclidean-norm representation of the ball-regularized `(d + 2)`-layer primal
minimax value `fRpMultiBall`. -/
theorem fRpMultiBall_eq_sInf_norm (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) [∀ l : Fin (d + 2), NeZero (dims l.succ)]
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) :
    fRpMultiBall mode R dims W = (√(dims 0 : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
        euclNorm (s 0) = 1 ∧
        (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
        fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
        v = ∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
          euclNorm ((W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) -
            s l.succ)} := by
  rw [fRpMultiBall_def]; congr 2; ext v; simp only [Set.mem_ofPred_eq, sSup_phiRpMulti_eq]

/-- Dual-solved Euclidean-norm representation of the ball-regularized `(d + 2)`-layer random dual
minimax value `fRdMultiBall`, analytically optimizing out `s 0` on the unit sphere. -/
theorem fRdMultiBall_eq_sInf_norm (mode : InjectivityMode) {d : ℕ} (R : Fin (d + 2) → ℝ)
    (dims : Fin (d + 3) → ℕ) [∀ j : Fin (d + 3), NeZero (dims j)]
    (G : GaussianDualMulti dims) :
    fRdMultiBall mode R dims G = (√(dims 0 : ℝ))⁻¹ *
      sInf {v : ℝ | ∃ z : (j : Fin (d + 2)) → Fin (dims j.succ) → ℝ,
        (∀ j : Fin (d + 2), euclNorm (z j) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
        fInj mode (dims 0) (z (Fin.last (d + 1))) < 0 ∧
        v = euclNorm (fun i ↦ G.1 0 i - z 0 i) - euclNorm (G.2 0) +
          (∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
            euclNorm (fun i ↦ euclNorm (reluVec (z j.castSucc)) * G.1 j.succ i - z j.succ i)) +
          (∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
            (∑ a : Fin (dims j.castSucc.succ), relu (z j.castSucc a) * G.2 j.succ a))} := by
  rw [fRdMultiBall_def]; congr 1
  let B : Set ℝ := {b : ℝ | ∃ x : Fin (dims 0) → ℝ,
    euclNorm x = 1 ∧ b = ∑ a : Fin (dims 0), x a * G.2 0 a}
  let rest : ((j : Fin (d + 2)) → Fin (dims j.succ) → ℝ) → ℝ := fun z ↦
    euclNorm (fun i ↦ G.1 0 i - z 0 i) +
      (∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
        euclNorm (fun i ↦ euclNorm (reluVec (z j.castSucc)) * G.1 j.succ i - z j.succ i)) +
      (∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
        (∑ a : Fin (dims j.castSucc.succ), relu (z j.castSucc a) * G.2 j.succ a))
  let A : Set ℝ := {a : ℝ | ∃ z : (j : Fin (d + 2)) → Fin (dims j.succ) → ℝ,
    (∀ j : Fin (d + 2), euclNorm (z j) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
    fInj mode (dims 0) (z (Fin.last (d + 1))) < 0 ∧ a = rest z}
  have hBne : B.Nonempty := ⟨_, (1 : ℝ) • Pi.single 0 1, euclNorm_single_eq zero_le_one, rfl⟩
  have hBbdd : BddBelow B := ⟨-euclNorm (G.2 0), by
    rintro _ ⟨x, hx, rfl⟩
    have h := neg_le_of_abs_le (abs_sum_mul_le_euclNorm x (G.2 0))
    rwa [hx, one_mul] at h⟩
  have hsplit (x : Fin (dims 0) → ℝ) (z : (j : Fin (d + 2)) → Fin (dims j.succ) → ℝ) :
      sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRdMulti dims G (Fin.cases x z) y} =
        (∑ a : Fin (dims 0), x a * G.2 0 a) + rest z := by
    let s : (j : Fin (d + 3)) → Fin (dims j) → ℝ := Fin.cases x z
    have hsum1 : (∑ l : Fin (d + 2), if l.val = 0 then 0 else ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        (∑ a : Fin (dims l.castSucc), relu (s l.castSucc a) * G.2 l a)) =
        ∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
          (∑ a : Fin (dims j.castSucc.succ), relu (z j.castSucc a) * G.2 j.succ a) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
        (∑ a : Fin (dims j.castSucc.succ), relu (s j.castSucc.succ a) * G.2 j.succ a) = _
      simp only [s, Fin.cases_succ]
    have hsum2 : (∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        euclNorm (fun i ↦ (if l.val = 0 then 1 else euclNorm (reluVec (s l.castSucc))) *
          G.1 l i - s l.succ i)) =
        euclNorm (fun i ↦ G.1 0 i - z 0 i) +
          ∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
            euclNorm (fun i ↦ euclNorm (reluVec (z j.castSucc)) * G.1 j.succ i - z j.succ i) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have h0 : (fun i : Fin (dims (Fin.succ 0)) ↦ G.1 0 i - s (Fin.succ 0) i) =
          fun i ↦ G.1 0 i - z 0 i := by
        funext i; simp only [s, Fin.cases_succ]
      rw [h0]; congr 1
    change sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRdMulti dims G s y} = _
    rw [sSup_phiRdMulti_eq, hsum1, hsum2]
    have hs0_eq : s 0 = x := by simp [s]
    rw [hs0_eq]; dsimp [rest]; ring
  have hL : {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
      euclNorm (s 0) = 1 ∧
      (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
      fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
      v = sSup {w : ℝ | ∃ y : (l : Fin (d + 2)) → Fin (dims l.succ) → ℝ,
        (∀ l : Fin (d + 2), euclNorm (y l) = ((√(dims 0 : ℝ))⁻¹) ^ l.val) ∧
        w = phiRdMulti dims G s y}} =
      {v : ℝ | ∃ b ∈ B, ∃ a ∈ A, v = b + a} := by
    ext v; constructor
    · rintro ⟨s, hs0, hsb, hfi, rfl⟩
      have hseq : s = Fin.cases (s 0) (fun j ↦ s j.succ) :=
        funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
      refine ⟨_, ⟨s 0, hs0, rfl⟩, _, ⟨fun j ↦ s j.succ, hsb, hfi, rfl⟩, ?_⟩
      simpa only [← hseq] using hsplit (s 0) (fun j ↦ s j.succ)
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, hfi, rfl⟩, rfl⟩
      let s : (j : Fin (d + 3)) → Fin (dims j) → ℝ := Fin.cases x z
      exact ⟨s, hx, hz, hfi, (hsplit x z).symm⟩
  have hR : {v : ℝ | ∃ a ∈ A, v = sInf B + a} =
      {v : ℝ | ∃ z : (j : Fin (d + 2)) → Fin (dims j.succ) → ℝ,
        (∀ j : Fin (d + 2), euclNorm (z j) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
        fInj mode (dims 0) (z (Fin.last (d + 1))) < 0 ∧
        v = euclNorm (fun i ↦ G.1 0 i - z 0 i) - euclNorm (G.2 0) +
          (∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
            euclNorm (fun i ↦ euclNorm (reluVec (z j.castSucc)) * G.1 j.succ i - z j.succ i)) +
          (∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
            (∑ a : Fin (dims j.castSucc.succ), relu (z j.castSucc a) * G.2 j.succ a))} := by
    rw [show sInf B = -euclNorm (G.2 0) from sInf_inner_eq_neg_euclNorm (G.2 0)]
    ext v; constructor
    · rintro ⟨_, ⟨z, hz, hfi, rfl⟩, rfl⟩; exact ⟨z, hz, hfi, by dsimp [rest]; ring⟩
    · rintro ⟨z, hz, hfi, rfl⟩; exact ⟨_, ⟨z, hz, hfi, rfl⟩, by dsimp [rest]; ring⟩
  rw [hL, sInf_const_add_eq hBne hBbdd, hR]

/-! ### Part 3: Scaling and Operator-Norm Ball Coercion -/

/-- Layerwise inverse-square-root variance bound: if `0 ≤ u ≤ R * √n ^ k`, then
`(((√n)⁻¹) ^ k) ^ 2 * u ^ 2 ≤ R ^ 2`. -/
theorem norm_inv_pow_sqrt_sq_mul_le {R : ℝ} (hR : 0 ≤ R) {n k : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ R * √(n : ℝ) ^ k) :
    (((√(n : ℝ))⁻¹) ^ k) ^ 2 * u ^ 2 ≤ R ^ 2 := by
  have hinv_le : (√(n : ℝ))⁻¹ * √(n : ℝ) ≤ 1 := by
    by_cases h : √(n : ℝ) = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h]
  have hinv_nn : 0 ≤ (√(n : ℝ))⁻¹ * √(n : ℝ) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have husq : u ^ 2 ≤ (R * √(n : ℝ) ^ k) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hu0, abs_of_nonneg (mul_nonneg hR (pow_nonneg (Real.sqrt_nonneg n) k))]
    exact hu)
  calc (((√(n : ℝ))⁻¹) ^ k) ^ 2 * u ^ 2
      ≤ (((√(n : ℝ))⁻¹) ^ k) ^ 2 * (R * √(n : ℝ) ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_left husq (sq_nonneg _)
    _ = R ^ 2 * (((√(n : ℝ))⁻¹ * √(n : ℝ)) ^ k) ^ 2 := by ring
    _ ≤ R ^ 2 * (1 ^ k) ^ 2 := by gcongr
    _ = R ^ 2 := by ring

/-- **Multi-layer operator-norm ball-to-unconstrained primal coercion.** Under operator-norm bounds
on all weight matrices `W 0, …, W (d + 1)`, the unconstrained `(d + 2)`-layer primal value
`fRpMulti` is bounded below by `min (fRpMultiBall mode R dims W) (inf_j R_j / 2)`. -/
theorem min_fRpMultiBall_le_fRpMulti (mode : InjectivityMode) {d : ℕ} {R : Fin (d + 2) → ℝ}
    (hR : ∀ l : Fin (d + 2), 0 < R l) (dims : Fin (d + 3) → ℕ)
    [∀ j : Fin (d + 3), NeZero (dims j)]
    (W : (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (hW0 : ∀ x : Fin (dims 0) → ℝ,
      euclNorm ((W 0).mulVec x) ≤ (R 0 / 2) * √(dims 0 : ℝ) * euclNorm x)
    (hWsucc : ∀ i : Fin (d + 1), ∀ u : Fin (dims i.succ.castSucc) → ℝ,
      euclNorm ((W i.succ).mulVec u) ≤
        (R i.succ / (2 * R i.castSucc)) * √(dims 0 : ℝ) * euclNorm u) :
    min (fRpMultiBall mode R dims W)
        (Finset.univ.inf' Finset.univ_nonempty fun j : Fin (d + 2) ↦ R j / 2) ≤
      fRpMulti mode dims W := by
  classical
  have hn_pos : (0 : ℝ) < dims 0 := Nat.cast_pos.mpr (NeZero.pos (dims 0))
  have hsn_pos : 0 < √(dims 0 : ℝ) := Real.sqrt_pos.mpr hn_pos
  let S : Set ℝ := {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
    euclNorm (s 0) = 1 ∧ fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
    v = ∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
      euclNorm ((W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) -
        s l.succ)}
  let Sball : Set ℝ := {v : ℝ | ∃ s : (j : Fin (d + 3)) → Fin (dims j) → ℝ,
    euclNorm (s 0) = 1 ∧
    (∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
    fInj mode (dims 0) (s (Fin.last (d + 2))) < 0 ∧
    v = ∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val *
      euclNorm ((W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) -
        s l.succ)}
  let s₀ : (j : Fin (d + 3)) → Fin (dims j) → ℝ := Fin.cases ((1 : ℝ) • Pi.single 0 1) (fun _ ↦ 0)
  have hSball_ne : Sball.Nonempty := ⟨_, s₀, euclNorm_single_eq zero_le_one,
    fun j ↦ by
      simp only [s₀, Fin.cases_succ, euclNorm_zero]
      exact mul_nonneg (hR j).le (pow_nonneg hsn_pos.le _),
    fInj_zero_lt_zero mode (dims 0) (dims (Fin.last (d + 2))), rfl⟩
  have hSne : S.Nonempty :=
    let ⟨v₀, s, hs0, _, hfi, hv₀⟩ := hSball_ne; ⟨v₀, s, hs0, hfi, hv₀⟩
  have hSball_bdd : BddBelow Sball := ⟨0, fun _ ⟨_, _, _, _, hv⟩ ↦
    hv ▸ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (euclNorm_nonneg _)⟩
  let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (d + 2) ↦ R j / 2
  let c : ℝ := min (fRpMultiBall mode R dims W) rmin
  rw [fRpMulti_eq_sInf_norm]
  change c ≤ (√(dims 0 : ℝ))⁻¹ * sInf S
  suffices hle : c * √(dims 0 : ℝ) ≤ sInf S by
    calc c = (√(dims 0 : ℝ))⁻¹ * (c * √(dims 0 : ℝ)) := by field_simp [hsn_pos.ne']
      _ ≤ (√(dims 0 : ℝ))⁻¹ * sInf S := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hsn_pos.le)
  refine le_csInf hSne fun v ⟨s, hs0, hfi, hv⟩ ↦ hv ▸ ?_
  by_cases hball : ∀ j : Fin (d + 2), euclNorm (s j.succ) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)
  · have hc1 : c ≤ fRpMultiBall mode R dims W := min_le_left _ _
    rw [fRpMultiBall_eq_sInf_norm] at hc1
    have hcs : c * √(dims 0 : ℝ) ≤ sInf Sball := by
      calc c * √(dims 0 : ℝ) ≤ ((√(dims 0 : ℝ))⁻¹ * sInf Sball) * √(dims 0 : ℝ) :=
            mul_le_mul_of_nonneg_right hc1 hsn_pos.le
        _ = sInf Sball := by field_simp [hsn_pos.ne']
    exact hcs.trans (csInf_le hSball_bdd ⟨s, hs0, hball, hfi, rfl⟩)
  · push Not at hball
    let F : Finset (Fin (d + 2)) := Finset.univ.filter fun j : Fin (d + 2) ↦
      R j * √(dims 0 : ℝ) ^ (j.val + 1) < euclNorm (s j.succ)
    have hFne : F.Nonempty :=
      let ⟨j, hj⟩ := hball; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ : Fin (d + 2) := F.min' hFne
    have hj₀_lt : R j₀ * √(dims 0 : ℝ) ^ (j₀.val + 1) < euclNorm (s j₀.succ) :=
      (Finset.mem_filter.mp (Finset.min'_mem F hFne)).2
    have hterm_ge : ((√(dims 0 : ℝ))⁻¹) ^ j₀.val * euclNorm ((W j₀).mulVec
        (if j₀.val = 0 then s j₀.castSucc else reluVec (s j₀.castSucc)) - s j₀.succ) ≤
        ∑ l : Fin (d + 2), ((√(dims 0 : ℝ))⁻¹) ^ l.val * euclNorm ((W l).mulVec
          (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) - s l.succ) :=
      Finset.single_le_sum (f := fun l : Fin (d + 2) ↦ ((√(dims 0 : ℝ))⁻¹) ^ l.val *
        euclNorm ((W l).mulVec (if l.val = 0 then s l.castSucc else reluVec (s l.castSucc)) -
          s l.succ))
        (fun l _ ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hsn_pos.le) _) (euclNorm_nonneg _))
        (Finset.mem_univ j₀)
    have hc_le : c * √(dims 0 : ℝ) ≤ (R j₀ / 2) * √(dims 0 : ℝ) :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
        (Finset.inf'_le (fun j : Fin (d + 2) ↦ R j / 2) (Finset.mem_univ j₀))) hsn_pos.le
    refine le_trans ?_ hterm_ge
    by_cases hj₀0 : j₀ = 0
    · rw [hj₀0] at hj₀_lt hc_le ⊢
      have hW0_le : euclNorm ((W 0).mulVec (s 0)) ≤ (R 0 / 2) * √(dims 0 : ℝ) := by
        simpa [hs0] using hW0 (s 0)
      have hdiff : (R 0 / 2) * √(dims 0 : ℝ) ≤
          euclNorm ((W 0).mulVec (s 0) - s (0 : Fin (d + 2)).succ) := by
        have hj0' : R 0 * √(dims 0 : ℝ) < euclNorm (s (0 : Fin (d + 2)).succ) := by
          simpa using hj₀_lt
        linarith [sub_le_euclNorm_sub ((W 0).mulVec (s 0)) (s (0 : Fin (d + 2)).succ)]
      simpa using hc_le.trans hdiff
    · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hj₀0
      rw [← hi] at hj₀_lt hc_le ⊢
      have hi_le : euclNorm (s i.castSucc.succ) ≤ R i.castSucc * √(dims 0 : ℝ) ^ (i.val + 1) := by
        by_contra! hgt
        have hle := Finset.min'_le F i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        change j₀ ≤ i.castSucc at hle; rw [← hi] at hle
        exact not_lt_of_ge hle Fin.castSucc_lt_succ
      have hrelu_le : euclNorm (reluVec (s i.castSucc.succ)) ≤
          R i.castSucc * √(dims 0 : ℝ) ^ (i.val + 1) := (euclNorm_reluVec_le _).trans hi_le
      have hcoeff_nn : 0 ≤ (R i.succ / (2 * R i.castSucc)) * √(dims 0 : ℝ) :=
        mul_nonneg (div_nonneg (hR i.succ).le (mul_nonneg zero_le_two (hR i.castSucc).le))
          hsn_pos.le
      have hW_le : euclNorm ((W i.succ).mulVec (reluVec (s i.succ.castSucc))) ≤
          (R i.succ / 2) * √(dims 0 : ℝ) ^ (i.val + 2) := by
        calc euclNorm ((W i.succ).mulVec (reluVec (s i.succ.castSucc)))
            ≤ (R i.succ / (2 * R i.castSucc)) * √(dims 0 : ℝ) *
                euclNorm (reluVec (s i.succ.castSucc)) := hWsucc i (reluVec (s i.succ.castSucc))
          _ ≤ (R i.succ / (2 * R i.castSucc)) * √(dims 0 : ℝ) *
                (R i.castSucc * √(dims 0 : ℝ) ^ (i.val + 1)) :=
              mul_le_mul_of_nonneg_left hrelu_le hcoeff_nn
          _ = (R i.succ / 2) * √(dims 0 : ℝ) ^ (i.val + 2) := by
              rw [show i.val + 2 = (i.val + 1) + 1 from rfl, pow_succ]
              field_simp [(hR i.castSucc).ne']
              rw [pow_add, pow_two]; ring
      have hdiff : (R i.succ / 2) * √(dims 0 : ℝ) ^ (i.val + 2) ≤
          euclNorm ((W i.succ).mulVec (reluVec (s i.succ.castSucc)) - s i.succ.succ) := by
        have hj' : R i.succ * √(dims 0 : ℝ) ^ (i.val + 2) < euclNorm (s i.succ.succ) := hj₀_lt
        linarith [sub_le_euclNorm_sub ((W i.succ).mulVec (reluVec (s i.succ.castSucc)))
          (s i.succ.succ)]
      have hmul : (R i.succ / 2) * √(dims 0 : ℝ) ≤ ((√(dims 0 : ℝ))⁻¹) ^ i.succ.val *
          euclNorm ((W i.succ).mulVec (if i.succ.val = 0 then s i.succ.castSucc
            else reluVec (s i.succ.castSucc)) - s i.succ.succ) := by
        rw [ite_eq_right_iff.mpr (fun h ↦ by simp at h)]
        calc (R i.succ / 2) * √(dims 0 : ℝ)
            = ((√(dims 0 : ℝ))⁻¹) ^ (i.val + 1) *
                ((R i.succ / 2) * √(dims 0 : ℝ) ^ (i.val + 2)) := by
              rw [show i.val + 2 = (i.val + 1) + 1 from rfl, pow_succ, inv_pow]
              field_simp [hsn_pos.ne']
              rw [pow_add, pow_two]; ring
          _ ≤ ((√(dims 0 : ℝ))⁻¹) ^ i.succ.val *
                euclNorm ((W i.succ).mulVec (reluVec (s i.succ.castSucc)) - s i.succ.succ) := by
              simpa [Fin.val_succ] using mul_le_mul_of_nonneg_left hdiff
                (pow_nonneg (inv_nonneg.mpr hsn_pos.le) _)
      exact hc_le.trans hmul

end

/-! ### Part 4: Flat Gaussian Coordinates and Measure-Preserving Maps -/

private def sigmaPiEquivPi (ι : Type*) (κ : ι → Type*) :
    ((Σ l : ι, κ l) → ℝ) ≃ᵐ ((l : ι) → (κ l → ℝ)) where
  toFun f l k := f ⟨l, k⟩
  invFun f p := f p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun l ↦
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (⟨l, k⟩ : Σ l : ι, κ l)
  measurable_invFun := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2 : Measurable fun v : κ p.1 → ℝ ↦ v p.2).comp
      (measurable_pi_apply p.1 : Measurable fun f : (l : ι) → (κ l → ℝ) ↦ f p.1)

private lemma measurePreserving_sigmaPiEquivPi {ι : Type*} [Fintype ι]
    (κ : ι → Type*) [∀ l, Fintype (κ l)] :
    MeasurePreserving (sigmaPiEquivPi ι κ)
      (Measure.pi fun _ : Σ l : ι, κ l ↦ gaussianReal 0 1)
      (Measure.pi fun l : ι ↦ Measure.pi fun _ : κ l ↦ gaussianReal 0 1) := by
  let e := sigmaPiEquivPi ι κ
  have hinv : MeasurePreserving e.symm
      (Measure.pi fun l : ι ↦ Measure.pi fun _ : κ l ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Σ l : ι, κ l ↦ gaussianReal 0 1) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : e.symm ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun l : ι ↦ Set.univ.pi fun k : κ l ↦ s ⟨l, k⟩ := by
      ext f; simp [e, sigmaPiEquivPi, Sigma.forall]
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun p ↦ gaussianReal 0 1 (s p))).symm
  exact hinv.symm e.symm

public section

/-- Flat Gaussian index type for the `(d + 2)`-layer primal weight chain `W`. -/
abbrev PrimalMultiIdx {d : ℕ} (dims : Fin (d + 3) → ℕ) :=
  Σ l : Fin (d + 2), Fin (dims l.succ) × Fin (dims l.castSucc)

/-- Flat Gaussian index type for the `(d + 2)`-layer Gaussian dual tuple `GaussianDualMulti dims`.
-/
abbrev DualMultiIdx {d : ℕ} (dims : Fin (d + 3) → ℕ) :=
  (Σ l : Fin (d + 2), Fin (dims l.succ)) ⊕ (Σ l : Fin (d + 2), Fin (dims l.castSucc))

/-- Reconstruction of the `(d + 2)`-layer weight chain from flat standard normal coordinates. -/
def primalMultiOfFlat {d : ℕ} {dims : Fin (d + 3) → ℕ} (g : PrimalMultiIdx dims → ℝ) :
    (l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ :=
  fun l ↦ Matrix.of fun i a ↦ g ⟨l, (i, a)⟩

/-- Reconstruction of `GaussianDualMulti dims` from flat standard normal coordinates. -/
def dualMultiOfFlat {d : ℕ} {dims : Fin (d + 3) → ℕ} (h : DualMultiIdx dims → ℝ) :
    GaussianDualMulti dims :=
  (fun l i ↦ h (.inl ⟨l, i⟩), fun l a ↦ h (.inr ⟨l, a⟩))

/-- Unfolding lemma for `primalMultiOfFlat`. -/
theorem primalMultiOfFlat_def {d : ℕ} {dims : Fin (d + 3) → ℕ} (g : PrimalMultiIdx dims → ℝ) :
    primalMultiOfFlat g = fun l ↦ Matrix.of fun i a ↦ g ⟨l, (i, a)⟩ := by
  unfold primalMultiOfFlat; rfl

/-- Unfolding lemma for `dualMultiOfFlat`. -/
theorem dualMultiOfFlat_def {d : ℕ} {dims : Fin (d + 3) → ℕ} (h : DualMultiIdx dims → ℝ) :
    dualMultiOfFlat h = (fun l i ↦ h (.inl ⟨l, i⟩), fun l a ↦ h (.inr ⟨l, a⟩)) := by
  unfold dualMultiOfFlat; rfl

/-- Measurable equivalence for flat `(d + 2)`-layer primal weight coordinates. -/
def primalMultiMeasEquiv {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    (PrimalMultiIdx dims → ℝ) ≃ᵐ
      ((l : Fin (d + 2)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) where
  toFun := primalMultiOfFlat
  invFun W p := W p.1 p.2.1 p.2.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun l ↦ by
    change Measurable fun g : PrimalMultiIdx dims → ℝ ↦ fun i a ↦ g ⟨l, (i, a)⟩
    exact measurable_pi_iff.mpr fun i ↦
      measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (⟨l, (i, a)⟩ : PrimalMultiIdx dims)
  measurable_invFun := measurable_pi_iff.mpr fun p ↦
    ((measurable_pi_apply p.2.2 : Measurable fun v : Fin (dims p.1.castSucc) → ℝ ↦
        v p.2.2).comp
      (measurable_pi_apply p.2.1 : Measurable fun M : Matrix _ _ ℝ ↦ M p.2.1)).comp
      (measurable_pi_apply p.1 : Measurable fun W : (l : Fin (d + 2)) → Matrix _ _ ℝ ↦ W p.1)

/-- Measurable equivalence for flat `(d + 2)`-layer Gaussian dual coordinates. -/
def dualMultiMeasEquiv {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    (DualMultiIdx dims → ℝ) ≃ᵐ GaussianDualMulti dims :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : DualMultiIdx dims ↦ ℝ)).trans
    ((sigmaPiEquivPi (Fin (d + 2)) fun l ↦ Fin (dims l.succ)).prodCongr
      (sigmaPiEquivPi (Fin (d + 2)) fun l ↦ Fin (dims l.castSucc)))

/-- Unfolding lemma for `primalMultiMeasEquiv`. -/
theorem primalMultiMeasEquiv_def {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    ⇑(primalMultiMeasEquiv dims) = primalMultiOfFlat := by
  unfold primalMultiMeasEquiv; rfl

/-- Unfolding lemma for `dualMultiMeasEquiv`. -/
theorem dualMultiMeasEquiv_def {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    ⇑(dualMultiMeasEquiv dims) = dualMultiOfFlat := by
  unfold dualMultiMeasEquiv dualMultiOfFlat sigmaPiEquivPi; rfl

/-- Evaluation of `primalMultiMeasEquiv` equals `primalMultiOfFlat`. -/
@[simp]
theorem primalMultiMeasEquiv_apply {d : ℕ} (dims : Fin (d + 3) → ℕ)
    (g : PrimalMultiIdx dims → ℝ) :
    primalMultiMeasEquiv dims g = primalMultiOfFlat g := by
  rw [primalMultiMeasEquiv_def]

/-- Evaluation of `dualMultiMeasEquiv` equals `dualMultiOfFlat`. -/
@[simp]
theorem dualMultiMeasEquiv_apply {d : ℕ} (dims : Fin (d + 3) → ℕ)
    (h : DualMultiIdx dims → ℝ) :
    dualMultiMeasEquiv dims h = dualMultiOfFlat h := by
  rw [dualMultiMeasEquiv_def]

/-- `primalMultiMeasEquiv` pushes the flat standard normal product measure onto
`matrixChainMeasure dims (fun _ ↦ 1)`. -/
theorem measurePreserving_primalMultiMeasEquiv {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    MeasurePreserving (⇑(primalMultiMeasEquiv dims))
      (Measure.pi fun _ : PrimalMultiIdx dims ↦ gaussianReal 0 1)
      (matrixChainMeasure dims (fun _ ↦ 1)) := by
  have h1 := measurePreserving_sigmaPiEquivPi (ι := Fin (d + 2))
    (fun l ↦ Fin (dims l.succ) × Fin (dims l.castSucc))
  have h2 := MeasureTheory.measurePreserving_pi
    (fun l : Fin (d + 2) ↦
      Measure.pi fun _ : Fin (dims l.succ) × Fin (dims l.castSucc) ↦ gaussianReal 0 1)
    (fun l : Fin (d + 2) ↦ stdGaussianMatrix (dims l.succ) (dims l.castSucc))
    (fun l ↦ measurePreserving_of_pi_stdGaussianMatrix (dims l.succ) (dims l.castSucc))
  have hchain : (Measure.pi fun l : Fin (d + 2) ↦
      stdGaussianMatrix (dims l.succ) (dims l.castSucc)) =
      matrixChainMeasure dims (fun _ ↦ 1) := by
    rw [matrixChainMeasure_def]; congr 1; funext l
    exact (scaledGaussianMatrix_one (dims l.succ) (dims l.castSucc)).symm
  rw [primalMultiMeasEquiv_def, ← hchain]
  exact h2.comp h1

/-- `dualMultiMeasEquiv` pushes the flat standard normal product measure onto
`gaussianDualMultiMeasure dims`. -/
theorem measurePreserving_dualMultiMeasEquiv {d : ℕ} (dims : Fin (d + 3) → ℕ) :
    MeasurePreserving (⇑(dualMultiMeasEquiv dims))
      (Measure.pi fun _ : DualMultiIdx dims ↦ gaussianReal 0 1)
      (gaussianDualMultiMeasure dims) := by
  rw [dualMultiMeasEquiv_def, gaussianDualMultiMeasure_def]
  exact measurePreserving_sum_to_prod
    (measurePreserving_sigmaPiEquivPi fun l : Fin (d + 2) ↦ Fin (dims l.succ))
    (measurePreserving_sigmaPiEquivPi fun l : Fin (d + 2) ↦ Fin (dims l.castSucc))

end

end Papers.arxiv_2412_19677
