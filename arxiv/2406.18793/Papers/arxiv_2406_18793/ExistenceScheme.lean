module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.ExistenceGronwall

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Semi-Implicit Rothe Scheme Construction and Discrete Equations (`arXiv:2406.18793`)

Inductive construction of the semi-implicit Rothe iterates `rotheU`, `rotheV`, `rotheD`, and
`rotheW` on `[0, 1]`, three-BC compatibility, and exact discrete Rothe-step equations for `U_k`,
`D_k`, and `W_k` (`k = 1`, `k = 2`, and `k ≥ 3`), verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology

section RotheSequence

private lemma rotheThreshold_mono_gamma {χ γs Mγ ML : ℝ} (hχ : 0 < χ) (hγ : |γs| ≤ Mγ) :
    rotheThreshold χ γs ML ≤ rotheThreshold χ Mγ ML := by
  rw [rotheThreshold_apply, rotheThreshold_apply, ← sq_abs γs]
  linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg γs) hγ 2) hχ.le]

private def rotheAdmissible (α β : ℝ → ℝ) (γ χ T : ℝ) (N : ℕ) : Prop :=
  0 < T ∧ 0 < χ ∧ 0 < N ∧ ContDiff ℝ 3 α ∧ ContDiff ℝ 3 β ∧
    (∃ α₀ β₀, IsBoundedMovingWidth α β α₀ β₀) ∧
    ∃ Mγ ML : ℝ, 0 ≤ Mγ ∧ 0 ≤ ML ∧
      (∀ s ∈ Icc 0 (reparamHorizon α β T),
        |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML) ∧
      (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2

private noncomputable def rotheNext (α β : ℝ → ℝ) (γ χ T : ℝ) (N k : ℕ)
    (Uprev : ℝ → ℂ) : ℝ → ℂ := by
  classical
  exact if h : rotheAdmissible α β γ χ T N ∧ ContinuousOn Uprev (Icc 0 1) then
    let hw := Classical.choose_spec (Classical.choose_spec h.1.2.2.2.2.2.1)
    let Mγ := Classical.choose h.1.2.2.2.2.2.2
    let ML := Classical.choose (Classical.choose_spec h.1.2.2.2.2.2.2)
    let hM := Classical.choose_spec (Classical.choose_spec h.1.2.2.2.2.2.2)
    let S := reparamHorizon α β T
    let s := gridTime S N (k + 1)
    have hS : 0 < S := reparamHorizon_pos h.1.1 hw h.1.2.2.2.1 h.1.2.2.2.2.1
    have hs : s ∈ Icc 0 S := gridTime_mem hS.le N (k + 1)
    have hsmall : (S / N) * rotheThreshold χ (reparamGamma α β γ T s) ML ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (rotheThreshold_mono_gamma h.1.2.1 (hM.2.2.1 s hs).1)
        (div_pos hS (Nat.cast_pos.2 h.1.2.2.1)).le).trans hM.2.2.2
    Classical.choose (exists_unique_rotheStepSol h.1.2.1
      (div_pos hS (Nat.cast_pos.2 h.1.2.2.1))
      (Ls := fun x ↦ reparamL α β T x s)
      (Vs := fun x ↦ reparamEta α β T s * ‖Uprev x‖ ^ 2)
      (rhs := fun x ↦ Complex.I * Uprev x)
      (continuousOn_reparamL_x α β T s)
      (ContinuousOn.mul (continuousOn_const : ContinuousOn (fun _ ↦ reparamEta α β T s) _)
        (h.2.norm.pow 2))
      (ContinuousOn.mul (continuousOn_const : ContinuousOn (fun _ ↦ Complex.I) _) h.2)
      (hM.2.2.1 s hs).2 hsmall)
  else 0

/-- `k`-th semi-implicit Rothe spatial iterate `U_k` on `[0, 1]`. -/
noncomputable def rotheU (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N : ℕ) : ℕ → ℝ → ℂ
  | 0 => u₀
  | k + 1 => rotheNext α β γ χ T N k (rotheU α β γ χ T u₀ N k)

/-- Shifted previous iterate `V_0 = u₀`, `V_{k+1} = U_k` unifying `k = 1` and `k ≥ 2`. -/
noncomputable def rotheV (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N : ℕ) : ℕ → ℝ → ℂ
  | 0 => u₀
  | k + 1 => rotheU α β γ χ T u₀ N k

/-- Discrete first time-difference quotient `D_0 = rotheInitVel`, `D_k = (U_k - U_{k-1}) / τ`. -/
noncomputable def rotheD (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N : ℕ) : ℕ → ℝ → ℂ
  | 0 => rotheInitVel α β γ χ u₀
  | k + 1 => fun x ↦ (rotheU α β γ χ T u₀ N (k + 1) x - rotheU α β γ χ T u₀ N k x) /
      ((reparamHorizon α β T / N : ℝ) : ℂ)

/-- Discrete second time-difference quotient `W_k = (D_k - D_{k-1}) / τ` for `k ≥ 1`. -/
noncomputable def rotheW (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N k : ℕ) (x : ℝ) : ℂ :=
  (rotheD α β γ χ T u₀ N k x - rotheD α β γ χ T u₀ N (k - 1) x) /
    ((reparamHorizon α β T / N : ℝ) : ℂ)

@[simp] theorem rotheU_zero (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N : ℕ) :
    rotheU α β γ χ T u₀ N 0 = u₀ := by rw [rotheU]

@[simp] theorem rotheD_zero (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N : ℕ) :
    rotheD α β γ χ T u₀ N 0 = rotheInitVel α β γ χ u₀ := by rw [rotheD]

@[simp] theorem rotheV_zero (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N : ℕ) :
    rotheV α β γ χ T u₀ N 0 = u₀ := by rw [rotheV]

@[simp] theorem rotheV_succ (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N k : ℕ) :
    rotheV α β γ χ T u₀ N (k + 1) = rotheU α β γ χ T u₀ N k := by rw [rotheV]

@[simp] theorem rotheD_succ (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N k : ℕ) (x : ℝ) :
    rotheD α β γ χ T u₀ N (k + 1) x =
      (rotheU α β γ χ T u₀ N (k + 1) x - rotheU α β γ χ T u₀ N k x) /
        ((reparamHorizon α β T / N : ℝ) : ℂ) := by rw [rotheD]

theorem rotheW_apply (α β : ℝ → ℝ) (γ χ T : ℝ) (u₀ : ℝ → ℂ) (N k : ℕ) (x : ℝ) :
    rotheW α β γ χ T u₀ N k x =
      (rotheD α β γ χ T u₀ N k x - rotheD α β γ χ T u₀ N (k - 1) x) /
        ((reparamHorizon α β T / N : ℝ) : ℂ) := by rfl

section Steps
variable {α₀ β₀ γ χ T Mγ ML : ℝ} {α β : ℝ → ℝ} {u₀ : ℝ → ℂ} {N : ℕ}

theorem rotheU_step_spec (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContinuousOn u₀ (Icc 0 1)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) :
    ∀ k : ℕ, ContinuousOn (rotheU α β γ χ T u₀ N k) (Icc 0 1) ∧
      (k = 0 ∨ ∃ j, k = j + 1 ∧
        IsRotheStepSol χ (reparamHorizon α β T / N)
          (reparamGamma α β γ T (gridTime (reparamHorizon α β T) N (j + 1)))
          (fun x ↦ reparamL α β T x (gridTime (reparamHorizon α β T) N (j + 1)))
          (fun x ↦ reparamEta α β T (gridTime (reparamHorizon α β T) N (j + 1)) *
            ‖rotheU α β γ χ T u₀ N j x‖ ^ 2)
          (fun x ↦ Complex.I * rotheU α β γ χ T u₀ N j x)
          (rotheU α β γ χ T u₀ N (j + 1)) ∧
        ContDiffOn ℝ 3 (rotheU α β γ χ T u₀ N (j + 1)) (Ioo (-1) 2)) := by
  have hadm : rotheAdmissible α β γ χ T N :=
    ⟨hT, hχ, hN, hα, hβ, ⟨α₀, β₀, hw⟩, ⟨Mγ, ML, hMγ0, hML0, hbd, hsmall⟩⟩
  intro k
  induction k with
  | zero => exact ⟨hu₀, Or.inl rfl⟩
  | succ k ih =>
    have hcond : rotheAdmissible α β γ χ T N ∧ ContinuousOn (rotheU α β γ χ T u₀ N k) (Icc 0 1) :=
      ⟨hadm, ih.1⟩
    have hex := exists_unique_rotheStepSol hcond.1.2.1
      (div_pos (reparamHorizon_pos hcond.1.1
        (Classical.choose_spec (Classical.choose_spec hcond.1.2.2.2.2.2.1))
        hcond.1.2.2.2.1 hcond.1.2.2.2.2.1) (Nat.cast_pos.2 hcond.1.2.2.1))
      (Ls := fun x ↦ reparamL α β T x (gridTime (reparamHorizon α β T) N (k + 1)))
      (Vs := fun x ↦ reparamEta α β T (gridTime (reparamHorizon α β T) N (k + 1)) *
        ‖rotheU α β γ χ T u₀ N k x‖ ^ 2)
      (rhs := fun x ↦ Complex.I * rotheU α β γ χ T u₀ N k x)
      (continuousOn_reparamL_x α β T (gridTime (reparamHorizon α β T) N (k + 1)))
      (ContinuousOn.mul (continuousOn_const : ContinuousOn (fun _ ↦ reparamEta α β T _) _)
        (hcond.2.norm.pow 2))
      (ContinuousOn.mul (continuousOn_const : ContinuousOn (fun _ ↦ Complex.I) _) hcond.2)
      ((Classical.choose_spec (Classical.choose_spec hcond.1.2.2.2.2.2.2)).2.2.1 _
        (gridTime_mem (reparamHorizon_pos hcond.1.1
          (Classical.choose_spec (Classical.choose_spec hcond.1.2.2.2.2.2.1))
          hcond.1.2.2.2.1 hcond.1.2.2.2.2.1).le N (k + 1))).2
      (by
        have hM := Classical.choose_spec (Classical.choose_spec hcond.1.2.2.2.2.2.2)
        have hS := reparamHorizon_pos hcond.1.1
          (Classical.choose_spec (Classical.choose_spec hcond.1.2.2.2.2.2.1))
          hcond.1.2.2.2.1 hcond.1.2.2.2.2.1
        exact (mul_le_mul_of_nonneg_left (rotheThreshold_mono_gamma hcond.1.2.1
          (hM.2.2.1 _ (gridTime_mem hS.le N (k + 1))).1)
          (div_pos hS (Nat.cast_pos.2 hcond.1.2.2.1)).le).trans hM.2.2.2)
    have hnext : rotheU α β γ χ T u₀ N (k + 1) = Classical.choose hex := by
      have hu : rotheU α β γ χ T u₀ N (k + 1) =
          rotheNext α β γ χ T N k (rotheU α β γ χ T u₀ N k) := by rw [rotheU]
      rw [hu, rotheNext]
      split_ifs
      rfl
    have hspec := Classical.choose_spec hex
    rw [← hnext] at hspec
    exact ⟨(isRotheStepSol_iff.1 hspec.1).1, Or.inr ⟨k, rfl, hspec.1, hspec.2.1⟩⟩

theorem rotheU_contDiffOn (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) (k : ℕ) :
    ContDiffOn ℝ 3 (rotheU α β γ χ T u₀ N k) (Ioo (-1) 2) := by
  rcases (rotheU_step_spec hT hχ hN hw hα hβ hu₀.continuous.continuousOn
      hMγ0 hML0 hbd hsmall k).2 with rfl | ⟨j, rfl, _, hcd⟩
  · simpa only [rotheU_zero] using (hu₀.of_le (by norm_num)).contDiffOn
  · exact hcd

theorem rotheU_isRotheStepSol (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContinuousOn u₀ (Icc 0 1)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) (j : ℕ) :
    IsRotheStepSol χ (reparamHorizon α β T / N)
      (reparamGamma α β γ T (gridTime (reparamHorizon α β T) N (j + 1)))
      (fun x ↦ reparamL α β T x (gridTime (reparamHorizon α β T) N (j + 1)))
      (fun x ↦ reparamEta α β T (gridTime (reparamHorizon α β T) N (j + 1)) *
        ‖rotheU α β γ χ T u₀ N j x‖ ^ 2)
      (fun x ↦ Complex.I * rotheU α β γ χ T u₀ N j x)
      (rotheU α β γ χ T u₀ N (j + 1)) := by
  rcases (rotheU_step_spec hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (j + 1)).2 with
    h0 | ⟨j', hj', hsol, _⟩
  · omega
  · cases hj'; exact hsol

private lemma sub_div_contDiffOn {f g : ℝ → ℂ} {c : ℂ}
    (hf : ContDiffOn ℝ 3 f (Ioo (-1) 2)) (hg : ContDiffOn ℝ 3 g (Ioo (-1) 2)) :
    ContDiffOn ℝ 3 (fun x ↦ (f x - g x) / c) (Ioo (-1) 2) := by
  simpa [div_eq_mul_inv] using (hf.sub hg).mul contDiffOn_const

theorem sub_div_derivs_on_Icc {f g : ℝ → ℂ} {c : ℂ}
    (hf : ContDiffOn ℝ 3 f (Ioo (-1) 2)) (hg : ContDiffOn ℝ 3 g (Ioo (-1) 2))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    let h : ℝ → ℂ := fun y ↦ (f y - g y) / c
    deriv h x = (deriv f x - deriv g x) / c ∧
      iteratedDeriv 2 h x = (iteratedDeriv 2 f x - iteratedDeriv 2 g x) / c ∧
      iteratedDeriv 3 h x = (iteratedDeriv 3 f x - iteratedDeriv 3 g x) / c := by
  intro h
  have hx' : x ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have rf := c3_reg_of_contDiffOn_Ioo hf; have rg := c3_reg_of_contDiffOn_Ioo hg
  have hev1 : ∀ y ∈ Ioo (-1 : ℝ) 2, deriv h y = (deriv f y - deriv g y) / c := fun y hy ↦ by
    have hn := isOpen_Ioo.mem_nhds hy
    have df := ((hf.contDiffAt hn).differentiableAt (by norm_num)).hasDerivAt
    have dg := ((hg.contDiffAt hn).differentiableAt (by norm_num)).hasDerivAt
    exact ((df.sub dg).div_const c).deriv
  have hev2 : ∀ y ∈ Ioo (-1 : ℝ) 2,
      iteratedDeriv 2 h y = (iteratedDeriv 2 f y - iteratedDeriv 2 g y) / c := fun y hy ↦ by
    have hn := isOpen_Ioo.mem_nhds hy
    have df := (((hf.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt hn).differentiableAt
      two_ne_zero).hasDerivAt
    have dg := (((hg.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt hn).differentiableAt
      two_ne_zero).hasDerivAt
    have hd : deriv (fun z ↦ (deriv f z - deriv g z) / c) y =
        (deriv (deriv f) y - deriv (deriv g) y) / c := ((df.sub dg).div_const c).deriv
    have h2 : ∀ q : ℝ → ℂ, iteratedDeriv 2 q y = deriv (deriv q) y := fun q ↦ by
      rw [congrFun (iteratedDeriv_succ (n := 1)) y, iteratedDeriv_one]
    rw [h2 h, h2 f, h2 g, (Filter.eventuallyEq_of_mem hn hev1).deriv_eq]; exact hd
  have hd3 : iteratedDeriv 3 h x = (iteratedDeriv 3 f x - iteratedDeriv 3 g x) / c := by
    have hd : deriv (fun z ↦ (iteratedDeriv 2 f z - iteratedDeriv 2 g z) / c) x =
        (iteratedDeriv 3 f x - iteratedDeriv 3 g x) / c :=
      (((rf.2.2.2.2 x hx).2.2.sub (rg.2.2.2.2 x hx).2.2).div_const c).deriv
    rw [congrFun (iteratedDeriv_succ (n := 2)) x,
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx') hev2).deriv_eq]
    exact hd
  exact ⟨hev1 x hx', hev2 x hx', hd3⟩

theorem rotheD_contDiffOn (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) (k : ℕ) :
    ContDiffOn ℝ 3 (rotheD α β γ χ T u₀ N k) (Ioo (-1) 2) := by
  cases k with
  | zero => rw [rotheD_zero]; exact contDiffOn_rotheInitVel hu₀
  | succ j =>
    rw [show rotheD α β γ χ T u₀ N (j + 1) =
      fun x ↦ (rotheU α β γ χ T u₀ N (j + 1) x - rotheU α β γ χ T u₀ N j x) /
        ((reparamHorizon α β T / N : ℝ) : ℂ) from funext (rotheD_succ α β γ χ T u₀ N j)]
    exact sub_div_contDiffOn
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (j + 1))
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall j)

theorem rotheW_contDiffOn (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) (k : ℕ) :
    ContDiffOn ℝ 3 (rotheW α β γ χ T u₀ N k) (Ioo (-1) 2) :=
  sub_div_contDiffOn
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall k)
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (k - 1))

theorem rotheD_isThreeBCCompatible (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hc0 : IsThreeBCCompatible u₀)
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) (k : ℕ) :
    IsThreeBCCompatible (rotheD α β γ χ T u₀ N k) := by
  have hU_bc : ∀ m : ℕ, IsThreeBCCompatible (rotheU α β γ χ T u₀ N m) := fun m ↦ by
    cases m with
    | zero => rw [rotheU_zero]; exact hc0
    | succ j =>
      have hs := isRotheStepSol_iff.1 (rotheU_isRotheStepSol hT hχ hN hw hα hβ
        hu₀.continuous.continuousOn hMγ0 hML0 hbd hsmall j)
      exact isThreeBCCompatible_iff.2 ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1⟩
  cases k with
  | zero => rw [rotheD_zero]; exact hc1
  | succ j =>
    have hd := sub_div_derivs_on_Icc (c := ((reparamHorizon α β T / N : ℝ) : ℂ))
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (j + 1))
      (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall j)
      (right_mem_Icc.2 zero_le_one)
    have hbc1 := isThreeBCCompatible_iff.1 (hU_bc (j + 1))
    have hbc0 := isThreeBCCompatible_iff.1 (hU_bc j)
    refine isThreeBCCompatible_iff.2 ⟨?_, ?_, ?_⟩
    · simp only [rotheD_succ, hbc1.1, hbc0.1, sub_self, zero_div]
    · simp only [rotheD_succ, hbc1.2.1, hbc0.2.1, sub_self, zero_div]
    · have hfn : rotheD α β γ χ T u₀ N (j + 1) =
          fun y ↦ (rotheU α β γ χ T u₀ N (j + 1) y - rotheU α β γ χ T u₀ N j y) /
            ((reparamHorizon α β T / N : ℝ) : ℂ) := funext (rotheD_succ α β γ χ T u₀ N j)
      rw [hfn, hd.1, hbc1.2.2, hbc0.2.2, sub_zero, zero_div]

theorem rotheW_isThreeBCCompatible (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hc0 : IsThreeBCCompatible u₀)
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) (k : ℕ) :
    IsThreeBCCompatible (rotheW α β γ χ T u₀ N k) := by
  have hD_bc := rotheD_isThreeBCCompatible hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd hsmall
  have hd := sub_div_derivs_on_Icc (c := ((reparamHorizon α β T / N : ℝ) : ℂ))
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall k)
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (k - 1))
    (right_mem_Icc.2 zero_le_one)
  have hbc1 := isThreeBCCompatible_iff.1 (hD_bc k)
  have hbc0 := isThreeBCCompatible_iff.1 (hD_bc (k - 1))
  refine isThreeBCCompatible_iff.2 ⟨?_, ?_, ?_⟩
  · simp only [rotheW_apply, hbc1.1, hbc0.1, sub_self, zero_div]
  · simp only [rotheW_apply, hbc1.2.1, hbc0.2.1, sub_self, zero_div]
  · have hfn : rotheW α β γ χ T u₀ N k = fun y ↦
        (rotheD α β γ χ T u₀ N k y - rotheD α β γ χ T u₀ N (k - 1) y) /
          ((reparamHorizon α β T / N : ℝ) : ℂ) := funext (rotheW_apply α β γ χ T u₀ N k)
    rw [hfn, hd.1, hbc1.2.2, hbc0.2.2, sub_zero, zero_div]

theorem rotheD_eq_pde (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    let S := reparamHorizon α β T; let s := gridTime S N k
    let U := rotheU α β γ χ T u₀ N k; let V := rotheV α β γ χ T u₀ N k
    let D := rotheD α β γ χ T u₀ N k
    Complex.I * D x + Complex.I * (χ : ℂ) * iteratedDeriv 3 U x +
      (reparamGamma α β γ T s : ℂ) * iteratedDeriv 2 U x +
      Complex.I * (reparamL α β T x s : ℂ) * deriv U x -
      (reparamEta α β T s : ℂ) * ((‖V x‖ ^ 2 : ℝ) : ℂ) * U x = 0 := by
  cases k with
  | zero =>
    dsimp only; rw [gridTime_zero _ (reparamHorizon_pos hT hw hα hβ).le N, rotheD_zero,
      rotheU_zero, rotheV_zero]
    exact rotheInitVel_pde hT.le hw hα hβ u₀ x
  | succ j =>
    have hs := isRotheStepSol_iff.1 (rotheU_isRotheStepSol hT hχ hN hw hα hβ
      hu₀.continuous.continuousOn hMγ0 hML0 hbd hsmall j)
    have heq := hs.2.2.2.2.2.2.2.2 x hx
    have hτ : ((reparamHorizon α β T / N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      ((div_pos (reparamHorizon_pos hT hw hα hβ) (Nat.cast_pos.2 hN)).ne')
    dsimp only; rw [rotheV_succ]
    have hD_mul : ((reparamHorizon α β T / N : ℝ) : ℂ) * rotheD α β γ χ T u₀ N (j + 1) x =
        rotheU α β γ χ T u₀ N (j + 1) x - rotheU α β γ χ T u₀ N j x := by
      rw [rotheD_succ]; exact mul_div_cancel₀ _ hτ
    rw [Complex.ofReal_mul] at heq
    apply mul_left_cancel₀ hτ
    linear_combination heq + Complex.I * hD_mul

private lemma rotheQ_eq {τ : ℝ} (hτr : τ ≠ 0) (a b d : ℂ) (hab : a - b = (τ : ℂ) * d) :
    (‖a‖ ^ 2 - ‖b‖ ^ 2) / τ = (d * star a + b * star d).re := by
  have hre := norm_sq_sub_norm_sq_eq_re a b
  rw [hab, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def] at hre
  have h1 : ((τ : ℂ) * d * star a).re = τ * (d * star a).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  have h2 : (b * (star d * (τ : ℂ))).re = τ * (b * star d).re := by
    rw [mul_comm (star d) (τ : ℂ), ← mul_assoc, mul_comm b (τ : ℂ), mul_assoc,
      Complex.re_ofReal_mul]
  rw [hre, Complex.add_re, h1, h2, ← mul_add, mul_div_cancel_left₀ _ hτr, Complex.add_re]

theorem rotheD_isRotheStepSol (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hc0 : IsThreeBCCompatible u₀)
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    {k : ℕ} (hk1 : 1 ≤ k) :
    let S := reparamHorizon α β T; let τ := S / N
    let sk := gridTime S N k; let skm := gridTime S N (k - 1)
    let γk := reparamGamma α β γ T sk; let γ'k := (γk - reparamGamma α β γ T skm) / τ
    let Lk := fun x ↦ reparamL α β T x sk
    let L'k := fun x ↦ (Lk x - reparamL α β T x skm) / τ
    let ηk := reparamEta α β T sk; let η'k := (ηk - reparamEta α β T skm) / τ
    let Ukm := rotheU α β γ χ T u₀ N (k - 1)
    let Vk := rotheV α β γ χ T u₀ N k; let Vkm := rotheV α β γ χ T u₀ N (k - 1)
    let Dk := rotheD α β γ χ T u₀ N k; let Dkm := rotheD α β γ χ T u₀ N (k - 1)
    let Qk := fun x ↦ (‖Vk x‖ ^ 2 - ‖Vkm x‖ ^ 2) / τ
    let rhs := fun x ↦ Complex.I * Dkm x + (τ : ℂ) * (-(γ'k : ℂ) * iteratedDeriv 2 Ukm x -
      Complex.I * (L'k x : ℂ) * deriv Ukm x + (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x +
      (ηk : ℂ) * (Qk x : ℂ) * Ukm x)
    IsRotheStepSol χ τ γk Lk (fun x ↦ ηk * ‖Vk x‖ ^ 2) rhs Dk := by
  intro S τ sk skm γk γ'k Lk L'k ηk η'k Ukm Vk Vkm Dk Dkm Qk rhs
  have hS := reparamHorizon_pos hT hw hα hβ
  have hτr : τ ≠ 0 := (div_pos hS (Nat.cast_pos.2 hN)).ne'
  have hτ : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτr
  have hD_reg := c3_reg_of_contDiffOn_Ioo
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall k)
  have hD_bc := isThreeBCCompatible_iff.1
    (rotheD_isThreeBCCompatible hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd hsmall k)
  refine isRotheStepSol_iff.2 ⟨hD_reg.1, hD_reg.2.1, hD_reg.2.2.1, hD_reg.2.2.2.1, hD_reg.2.2.2.2,
    hD_bc.1, hD_bc.2.1, hD_bc.2.2, fun x hx ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsk_def : gridTime S N (j + 1) = sk := rfl
  have hskm_def : gridTime S N j = skm := rfl
  have hUkm_def : rotheU α β γ χ T u₀ N j = Ukm := rfl
  have hVkm_def : rotheV α β γ χ T u₀ N j = Vkm := rfl
  have hDk_def : rotheD α β γ χ T u₀ N (j + 1) = Dk := rfl
  have hDkm_def : rotheD α β γ χ T u₀ N j = Dkm := rfl
  have heq_k := rotheD_eq_pde hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (j + 1) hx
  have heq_km := rotheD_eq_pde hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall j hx
  have hder := sub_div_derivs_on_Icc (c := (τ : ℂ))
    (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (j + 1))
    (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall j) hx
  have hDk_fn : Dk = fun y ↦ (rotheU α β γ χ T u₀ N (j + 1) y -
      rotheU α β γ χ T u₀ N j y) / (τ : ℂ) := funext (rotheD_succ α β γ χ T u₀ N j)
  have hU0 : rotheU α β γ χ T u₀ N (j + 1) x =
      rotheU α β γ χ T u₀ N j x + (τ : ℂ) * Dk x := by
    rw [hDk_fn, mul_div_cancel₀ _ hτ]; ring
  have hU1 : deriv (rotheU α β γ χ T u₀ N (j + 1)) x =
      deriv (rotheU α β γ χ T u₀ N j) x + (τ : ℂ) * deriv Dk x := by
    rw [hDk_fn, hder.1, mul_div_cancel₀ _ hτ]; ring
  have hU2 : iteratedDeriv 2 (rotheU α β γ χ T u₀ N (j + 1)) x =
      iteratedDeriv 2 (rotheU α β γ χ T u₀ N j) x + (τ : ℂ) * iteratedDeriv 2 Dk x := by
    rw [hDk_fn, hder.2.1, mul_div_cancel₀ _ hτ]; ring
  have hU3 : iteratedDeriv 3 (rotheU α β γ χ T u₀ N (j + 1)) x =
      iteratedDeriv 3 (rotheU α β γ χ T u₀ N j) x + (τ : ℂ) * iteratedDeriv 3 Dk x := by
    rw [hDk_fn, hder.2.2, mul_div_cancel₀ _ hτ]; ring
  have hγ : (γk : ℂ) = (reparamGamma α β γ T skm : ℂ) + (τ : ℂ) * (γ'k : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hτr]; push_cast; ring
  have hL : (Lk x : ℂ) = (reparamL α β T x skm : ℂ) + (τ : ℂ) * (L'k x : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hτr]; push_cast; ring
  have hη : (ηk : ℂ) = (reparamEta α β T skm : ℂ) + (τ : ℂ) * (η'k : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hτr]; push_cast; ring
  have hV : ((‖Vk x‖ ^ 2 : ℝ) : ℂ) = ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) + (τ : ℂ) * (Qk x : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hτr]; push_cast; ring
  dsimp only [rhs] at heq_k heq_km ⊢
  rw [hskm_def, hUkm_def, hVkm_def, hDkm_def] at heq_km
  rw [hsk_def, hDk_def, rotheV_succ, hUkm_def] at heq_k
  have hVk_eq : Vk x = Ukm x := by dsimp only [Vk]; rw [rotheV_succ, hUkm_def]
  simp only [Complex.ofReal_mul] at hγ hL hη hV heq_k heq_km ⊢
  rw [hVk_eq] at hV ⊢
  rw [hU3, hU2, hU1, hU0, hγ, hL, hη, hV, hUkm_def] at heq_k
  rw [← sub_eq_zero, hγ, hL, hη, hV]
  linear_combination heq_k - heq_km

theorem rotheD_elliptic_eq (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hc0 : IsThreeBCCompatible u₀)
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    {k : ℕ} (hk1 : 1 ≤ k) {x : ℝ} (hx : x ∈ Icc 0 1) :
    let S := reparamHorizon α β T; let τ := S / N
    let sk := gridTime S N k; let skm := gridTime S N (k - 1)
    let γk := reparamGamma α β γ T sk; let γ'k := (γk - reparamGamma α β γ T skm) / τ
    let Lk := fun x ↦ reparamL α β T x sk
    let L'k := fun x ↦ (Lk x - reparamL α β T x skm) / τ
    let ηk := reparamEta α β T sk; let η'k := (ηk - reparamEta α β T skm) / τ
    let Ukm := rotheU α β γ χ T u₀ N (k - 1)
    let Vk := rotheV α β γ χ T u₀ N k; let Vkm := rotheV α β γ χ T u₀ N (k - 1)
    let Dk := rotheD α β γ χ T u₀ N k
    let Qk := fun x ↦ (‖Vk x‖ ^ 2 - ‖Vkm x‖ ^ 2) / τ
    Complex.I * (χ : ℂ) * iteratedDeriv 3 Dk x + (γk : ℂ) * iteratedDeriv 2 Dk x =
      -Complex.I * rotheW α β γ χ T u₀ N k x - Complex.I * (Lk x : ℂ) * deriv Dk x +
        ((ηk * ‖Vk x‖ ^ 2 : ℝ) : ℂ) * Dk x - (γ'k : ℂ) * iteratedDeriv 2 Ukm x -
        Complex.I * (L'k x : ℂ) * deriv Ukm x + (η'k : ℂ) * ((‖Vkm x‖ ^ 2 : ℝ) : ℂ) * Ukm x +
        (ηk : ℂ) * (Qk x : ℂ) * Ukm x := by
  intro S τ sk skm γk γ'k Lk L'k ηk η'k Ukm Vk Vkm Dk Qk
  have hsol := isRotheStepSol_iff.1 (rotheD_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1
    hMγ0 hML0 hbd hsmall hk1)
  have heq := hsol.2.2.2.2.2.2.2.2 x hx
  have hS := reparamHorizon_pos hT hw hα hβ
  have hτ : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos hS (Nat.cast_pos.2 hN)).ne'
  have hW : (τ : ℂ) * rotheW α β γ χ T u₀ N k x = Dk x - rotheD α β γ χ T u₀ N (k - 1) x := by
    rw [rotheW_apply]; exact mul_div_cancel₀ _ hτ
  apply mul_left_cancel₀ hτ
  linear_combination heq + Complex.I * hW

private lemma rothe_step_derivs_of_W {k : ℕ} (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    let τ : ℂ := ((reparamHorizon α β T / N : ℝ) : ℂ)
    let Dk := rotheD α β γ χ T u₀ N k; let Dkm := rotheD α β γ χ T u₀ N (k - 1)
    let Wk := rotheW α β γ χ T u₀ N k
    τ * Wk x = Dk x - Dkm x ∧ τ * deriv Wk x = deriv Dk x - deriv Dkm x ∧
      τ * iteratedDeriv 2 Wk x = iteratedDeriv 2 Dk x - iteratedDeriv 2 Dkm x ∧
      τ * iteratedDeriv 3 Wk x = iteratedDeriv 3 Dk x - iteratedDeriv 3 Dkm x := by
  intro τ Dk Dkm Wk
  have hS := reparamHorizon_pos hT hw hα hβ
  have hτ : τ ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos hS (Nat.cast_pos.2 hN)).ne'
  have hder := sub_div_derivs_on_Icc (c := τ)
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall k)
    (rotheD_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (k - 1)) hx
  have hfn : Wk = fun y ↦ (Dk y - Dkm y) / τ := funext (rotheW_apply α β γ χ T u₀ N k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfn]; exact mul_div_cancel₀ _ hτ
  · rw [hfn, hder.1]; exact mul_div_cancel₀ _ hτ
  · rw [hfn, hder.2.1]; exact mul_div_cancel₀ _ hτ
  · rw [hfn, hder.2.2]; exact mul_div_cancel₀ _ hτ

theorem rotheW_one_isRotheStepSol (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hc0 : IsThreeBCCompatible u₀)
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) :
    let S := reparamHorizon α β T; let τ := S / N; let s1 := gridTime S N 1
    let γ1 := reparamGamma α β γ T s1; let γ'1 := (γ1 - reparamGamma α β γ T 0) / τ
    let L1 := fun x ↦ reparamL α β T x s1; let L'1 := fun x ↦ (L1 x - reparamL α β T x 0) / τ
    let η1 := reparamEta α β T s1; let η'1 := (η1 - reparamEta α β T 0) / τ
    let V0 := rotheInitVel α β γ χ u₀
    let rhs := fun x ↦
      -(Complex.I * (χ : ℂ) * iteratedDeriv 3 V0 x + (γ1 : ℂ) * iteratedDeriv 2 V0 x +
        Complex.I * (L1 x : ℂ) * deriv V0 x -
        ((η1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * V0 x) -
        (γ'1 : ℂ) * iteratedDeriv 2 u₀ x - Complex.I * (L'1 x : ℂ) * deriv u₀ x +
        (η'1 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x
    IsRotheStepSol χ τ γ1 L1 (fun x ↦ η1 * ‖u₀ x‖ ^ 2) rhs (rotheW α β γ χ T u₀ N 1) := by
  intro S τ s1 γ1 γ'1 L1 L'1 η1 η'1 V0 rhs
  have hS := reparamHorizon_pos hT hw hα hβ
  have hτ : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos hS (Nat.cast_pos.2 hN)).ne'
  have hW_reg := c3_reg_of_contDiffOn_Ioo
    (rotheW_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall 1)
  have hW_bc := isThreeBCCompatible_iff.1
    (rotheW_isThreeBCCompatible hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd hsmall 1)
  refine isRotheStepSol_iff.2 ⟨hW_reg.1, hW_reg.2.1, hW_reg.2.2.1, hW_reg.2.2.2.1, hW_reg.2.2.2.2,
    hW_bc.1, hW_bc.2.1, hW_bc.2.2, fun x hx ↦ ?_⟩
  have hD := (isRotheStepSol_iff.1 (rotheD_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1
    hMγ0 hML0 hbd hsmall (k := 1) le_rfl)).2.2.2.2.2.2.2.2 x hx
  obtain ⟨hw0, hw1, hw2, hw3⟩ := rothe_step_derivs_of_W (k := 1) hT hχ hN hw hα hβ hu₀
    hMγ0 hML0 hbd hsmall hx
  simp only [Nat.sub_self, gridTime_zero _ hS.le, rotheU_zero, rotheV_succ, rotheV_zero,
    rotheD_zero, sub_self, zero_div, Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at hD
  simp only [Nat.sub_self, rotheD_zero] at hw0 hw1 hw2 hw3
  apply mul_left_cancel₀ hτ
  have hcomb : (τ : ℂ) * (Complex.I * rotheW α β γ χ T u₀ N 1 x +
        (τ : ℂ) * (Complex.I * (χ : ℂ) * iteratedDeriv 3 (rotheW α β γ χ T u₀ N 1) x +
          (γ1 : ℂ) * iteratedDeriv 2 (rotheW α β γ χ T u₀ N 1) x +
          Complex.I * (L1 x : ℂ) * deriv (rotheW α β γ χ T u₀ N 1) x -
          ((η1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * rotheW α β γ χ T u₀ N 1 x)) -
      (τ : ℂ) * rhs x =
      Complex.I * rotheD α β γ χ T u₀ N 1 x + (τ : ℂ) * (Complex.I * (χ : ℂ) *
        iteratedDeriv 3 (rotheD α β γ χ T u₀ N 1) x +
        (γ1 : ℂ) * iteratedDeriv 2 (rotheD α β γ χ T u₀ N 1) x +
        Complex.I * (L1 x : ℂ) * deriv (rotheD α β γ χ T u₀ N 1) x -
        ((η1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * rotheD α β γ χ T u₀ N 1 x) -
      (Complex.I * V0 x + (τ : ℂ) * (-(γ'1 : ℂ) * iteratedDeriv 2 u₀ x -
        Complex.I * (L'1 x : ℂ) * deriv u₀ x +
        (η'1 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x)) := by
    dsimp only [rhs, V0]
    linear_combination Complex.I * hw0 + (τ : ℂ) * (Complex.I * (χ : ℂ) * hw3 +
      (γ1 : ℂ) * hw2 + Complex.I * (L1 x : ℂ) * hw1 - ((η1 * ‖u₀ x‖ ^ 2 : ℝ) : ℂ) * hw0)
  rw [← sub_eq_zero] at hD; rw [← sub_eq_zero, hcomb, hD]

theorem rotheW_two_isRotheStepSol (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hc0 : IsThreeBCCompatible u₀)
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2) :
    let S := reparamHorizon α β T; let τ := S / N
    let s2 := gridTime S N 2; let s1 := gridTime S N 1
    let γ2 := reparamGamma α β γ T s2; let γ'2 := (γ2 - reparamGamma α β γ T s1) / τ
    let L2 := fun x ↦ reparamL α β T x s2; let L'2 := fun x ↦ (L2 x - reparamL α β T x s1) / τ
    let η2 := reparamEta α β T s2; let η'2 := (η2 - reparamEta α β T s1) / τ
    let U1 := rotheU α β γ χ T u₀ N 1; let D1 := rotheD α β γ χ T u₀ N 1
    let Q2 := fun x ↦ (D1 x * star (U1 x) + u₀ x * star (D1 x)).re
    let rhs := fun x ↦
      -(Complex.I * (χ : ℂ) * iteratedDeriv 3 D1 x + (γ2 : ℂ) * iteratedDeriv 2 D1 x +
        Complex.I * (L2 x : ℂ) * deriv D1 x - ((η2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * D1 x) -
        (γ'2 : ℂ) * iteratedDeriv 2 U1 x - Complex.I * (L'2 x : ℂ) * deriv U1 x +
        (η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * U1 x + (η2 : ℂ) * (Q2 x : ℂ) * U1 x
    IsRotheStepSol χ τ γ2 L2 (fun x ↦ η2 * ‖U1 x‖ ^ 2) rhs (rotheW α β γ χ T u₀ N 2) := by
  intro S τ s2 s1 γ2 γ'2 L2 L'2 η2 η'2 U1 D1 Q2 rhs
  have hS := reparamHorizon_pos hT hw hα hβ
  have hτ : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (div_pos hS (Nat.cast_pos.2 hN)).ne'
  have hW_reg := c3_reg_of_contDiffOn_Ioo
    (rotheW_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall 2)
  have hW_bc := isThreeBCCompatible_iff.1
    (rotheW_isThreeBCCompatible hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd hsmall 2)
  refine isRotheStepSol_iff.2 ⟨hW_reg.1, hW_reg.2.1, hW_reg.2.2.1, hW_reg.2.2.2.1, hW_reg.2.2.2.2,
    hW_bc.1, hW_bc.2.1, hW_bc.2.2, fun x hx ↦ ?_⟩
  have hD := (isRotheStepSol_iff.1 (rotheD_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1
    hMγ0 hML0 hbd hsmall (k := 2) (by norm_num))).2.2.2.2.2.2.2.2 x hx
  obtain ⟨hw0, hw1, hw2, hw3⟩ := rothe_step_derivs_of_W (k := 2) hT hχ hN hw hα hβ hu₀
    hMγ0 hML0 hbd hsmall hx
  have hQ2 : (‖U1 x‖ ^ 2 - ‖u₀ x‖ ^ 2) / τ = Q2 x :=
    rotheQ_eq (div_pos hS (Nat.cast_pos.2 hN)).ne' _ _ _ (by
      dsimp only [U1, D1]; rw [rotheD_succ, rotheU_zero]; exact (mul_div_cancel₀ _ hτ).symm)
  simp only [rotheV_succ, show (2 : ℕ) - 1 = 1 from rfl, rotheU_zero] at hD hw0 hw1 hw2 hw3
  change _ = _ at hD
  have hQ2' : (‖rotheU α β γ χ T u₀ N 1 x‖ ^ 2 - ‖u₀ x‖ ^ 2) / (reparamHorizon α β T / N) =
      Q2 x := hQ2
  rw [hQ2'] at hD
  apply mul_left_cancel₀ hτ
  have hcomb : (τ : ℂ) * (Complex.I * rotheW α β γ χ T u₀ N 2 x +
        (τ : ℂ) * (Complex.I * (χ : ℂ) * iteratedDeriv 3 (rotheW α β γ χ T u₀ N 2) x +
          (γ2 : ℂ) * iteratedDeriv 2 (rotheW α β γ χ T u₀ N 2) x +
          Complex.I * (L2 x : ℂ) * deriv (rotheW α β γ χ T u₀ N 2) x -
          ((η2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * rotheW α β γ χ T u₀ N 2 x)) -
      (τ : ℂ) * rhs x =
      Complex.I * rotheD α β γ χ T u₀ N 2 x + (τ : ℂ) * (Complex.I * (χ : ℂ) *
        iteratedDeriv 3 (rotheD α β γ χ T u₀ N 2) x +
        (γ2 : ℂ) * iteratedDeriv 2 (rotheD α β γ χ T u₀ N 2) x +
        Complex.I * (L2 x : ℂ) * deriv (rotheD α β γ χ T u₀ N 2) x -
        ((η2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * rotheD α β γ χ T u₀ N 2 x) -
      (Complex.I * D1 x + (τ : ℂ) * (-(γ'2 : ℂ) * iteratedDeriv 2 U1 x -
        Complex.I * (L'2 x : ℂ) * deriv U1 x +
        (η'2 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * U1 x + (η2 : ℂ) * (Q2 x : ℂ) * U1 x)) := by
    dsimp only [rhs, U1, D1]
    linear_combination Complex.I * hw0 + (τ : ℂ) * (Complex.I * (χ : ℂ) * hw3 +
      (γ2 : ℂ) * hw2 + Complex.I * (L2 x : ℂ) * hw1 - ((η2 * ‖U1 x‖ ^ 2 : ℝ) : ℂ) * hw0)
  rw [← sub_eq_zero] at hD; rw [← sub_eq_zero, hcomb, hD]

theorem rotheW_ge_three_isRotheStepSol (hT : 0 < T) (hχ : 0 < χ) (hN : 0 < N)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (hu₀ : ContDiff ℝ 6 u₀) (hc0 : IsThreeBCCompatible u₀)
    (hc1 : IsThreeBCCompatible (rotheInitVel α β γ χ u₀)) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML)
    (hbd : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hsmall : (reparamHorizon α β T / N) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    {k : ℕ} (hk3 : 3 ≤ k) :
    let S := reparamHorizon α β T; let τ := S / N
    let sk := gridTime S N k; let skm := gridTime S N (k - 1); let skmm := gridTime S N (k - 2)
    let γk := reparamGamma α β γ T sk; let γkm := reparamGamma α β γ T skm
    let γkmm := reparamGamma α β γ T skmm
    let γ'k : ℝ := (γk - γkm) / τ; let γ''k : ℝ := (γk - 2 * γkm + γkmm) / τ ^ 2
    let Lk : ℝ → ℝ := fun x ↦ reparamL α β T x sk
    let Lkm : ℝ → ℝ := fun x ↦ reparamL α β T x skm
    let Lkmm : ℝ → ℝ := fun x ↦ reparamL α β T x skmm
    let L'k : ℝ → ℝ := fun x ↦ (Lk x - Lkm x) / τ
    let L''k : ℝ → ℝ := fun x ↦ (Lk x - 2 * Lkm x + Lkmm x) / τ ^ 2
    let ηk : ℝ := reparamEta α β T sk; let ηkm : ℝ := reparamEta α β T skm
    let ηkmm : ℝ := reparamEta α β T skmm
    let η'k : ℝ := (ηk - ηkm) / τ; let η''k : ℝ := (ηk - 2 * ηkm + ηkmm) / τ ^ 2
    let Ukm := rotheU α β γ χ T u₀ N (k - 1); let Ukmm := rotheU α β γ χ T u₀ N (k - 2)
    let Ukmmm := rotheU α β γ χ T u₀ N (k - 3)
    let Dkm := rotheD α β γ χ T u₀ N (k - 1); let Dkmm := rotheD α β γ χ T u₀ N (k - 2)
    let Wkm := rotheW α β γ χ T u₀ N (k - 1)
    let Qk : ℝ → ℝ := fun x ↦ (Dkm x * star (Ukm x) + Ukmm x * star (Dkm x)).re
    let Qkm : ℝ → ℝ := fun x ↦ (Dkmm x * star (Ukmm x) + Ukmmm x * star (Dkmm x)).re
    let Rk : ℝ → ℝ := fun x ↦ 2 * (Wkm x * star (Ukmm x)).re + ‖Dkm x‖ ^ 2 + ‖Dkmm x‖ ^ 2
    let rhs := fun x ↦ Complex.I * Wkm x + (τ : ℂ) * (
      -2 * (γ'k : ℂ) * iteratedDeriv 2 Dkm x - (γ''k : ℂ) * iteratedDeriv 2 Ukmm x -
      2 * Complex.I * (L'k x : ℂ) * deriv Dkm x - Complex.I * (L''k x : ℂ) * deriv Ukmm x +
      2 * (η'k : ℂ) * ((‖Ukmm x‖ ^ 2 : ℝ) : ℂ) * Dkm x +
      2 * (η'k : ℂ) * (Qkm x : ℂ) * Ukmm x +
      (η''k : ℂ) * ((‖Ukmmm x‖ ^ 2 : ℝ) : ℂ) * Ukmm x +
      2 * (ηk : ℂ) * (Qk x : ℂ) * Dkm x + (ηk : ℂ) * (Rk x : ℂ) * Ukmm x)
    IsRotheStepSol χ τ γk Lk (fun x ↦ ηk * ‖Ukm x‖ ^ 2) rhs (rotheW α β γ χ T u₀ N k) := by
  intro S τ sk skm skmm γk γkm γkmm γ'k γ''k Lk Lkm Lkmm L'k L''k ηk ηkm ηkmm η'k η''k
    Ukm Ukmm Ukmmm Dkm Dkmm Wkm Qk Qkm Rk rhs
  have hS := reparamHorizon_pos hT hw hα hβ
  have hτr : τ ≠ 0 := (div_pos hS (Nat.cast_pos.2 hN)).ne'
  have hτ : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτr
  have hW_reg := c3_reg_of_contDiffOn_Ioo
    (rotheW_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall k)
  have hW_bc := isThreeBCCompatible_iff.1
    (rotheW_isThreeBCCompatible hT hχ hN hw hα hβ hu₀ hc0 hc1 hMγ0 hML0 hbd hsmall k)
  refine isRotheStepSol_iff.2 ⟨hW_reg.1, hW_reg.2.1, hW_reg.2.2.1, hW_reg.2.2.2.1, hW_reg.2.2.2.2,
    hW_bc.1, hW_bc.2.1, hW_bc.2.2, fun x hx ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hskm_def : gridTime S N (m + 2) = skm := rfl
  have hskmm_def : gridTime S N (m + 1) = skmm := rfl
  have hUkm_def : Ukm = rotheU α β γ χ T u₀ N (m + 2) := rfl
  have hUkmm_def : Ukmm = rotheU α β γ χ T u₀ N (m + 1) := rfl
  have hUkmmm_def : Ukmmm = rotheU α β γ χ T u₀ N m := rfl
  have hDkm_def : Dkm = rotheD α β γ χ T u₀ N (m + 2) := rfl
  have hDkmm_def : Dkmm = rotheD α β γ χ T u₀ N (m + 1) := rfl
  have hWkm_def : Wkm = rotheW α β γ χ T u₀ N (m + 2) := rfl
  have heq_k := (isRotheStepSol_iff.1 (rotheD_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1
    hMγ0 hML0 hbd hsmall (k := m + 3) (by omega))).2.2.2.2.2.2.2.2 x hx
  have heq_km := (isRotheStepSol_iff.1 (rotheD_isRotheStepSol hT hχ hN hw hα hβ hu₀ hc0 hc1
    hMγ0 hML0 hbd hsmall (k := m + 2) (by omega))).2.2.2.2.2.2.2.2 x hx
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
    rotheV_succ] at heq_k heq_km
  rw [hskm_def, ← hUkm_def, ← hDkm_def] at heq_k
  rw [hskm_def, hskmm_def, ← hUkmm_def, ← hDkm_def, ← hDkmm_def] at heq_km
  obtain ⟨hw0, hw1, hw2, hw3⟩ := rothe_step_derivs_of_W (k := m + 3) hT hχ hN hw hα hβ
    hu₀ hMγ0 hML0 hbd hsmall hx
  obtain ⟨hwm0, _, _, _⟩ := rothe_step_derivs_of_W (k := m + 2) hT hχ hN hw hα hβ
    hu₀ hMγ0 hML0 hbd hsmall hx
  rw [show m + 3 - 1 = m + 2 by omega, ← hDkm_def] at hw0 hw1 hw2 hw3
  rw [show m + 2 - 1 = m + 1 by omega, ← hDkm_def, ← hDkmm_def, ← hWkm_def] at hwm0
  have hd_u := sub_div_derivs_on_Icc (c := (τ : ℂ))
    (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (m + 2))
    (rotheU_contDiffOn hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd hsmall (m + 1)) hx
  rw [← hUkm_def, ← hUkmm_def] at hd_u
  have hDkm_fn : Dkm = fun y ↦ (Ukm y - Ukmm y) / (τ : ℂ) := by
    rw [hDkm_def, hUkm_def, hUkmm_def]; exact funext (rotheD_succ α β γ χ T u₀ N (m + 1))
  have hu0 : (τ : ℂ) * Dkm x = Ukm x - Ukmm x := by rw [hDkm_fn]; exact mul_div_cancel₀ _ hτ
  have hu1 : (τ : ℂ) * deriv Dkm x = deriv Ukm x - deriv Ukmm x := by
    rw [hDkm_fn, hd_u.1]; exact mul_div_cancel₀ _ hτ
  have hu2 : (τ : ℂ) * iteratedDeriv 2 Dkm x = iteratedDeriv 2 Ukm x - iteratedDeriv 2 Ukmm x := by
    rw [hDkm_fn, hd_u.2.1]; exact mul_div_cancel₀ _ hτ
  have hDkmm_fn : Dkmm = fun y ↦ (Ukmm y - Ukmmm y) / (τ : ℂ) := by
    rw [hDkmm_def, hUkmm_def, hUkmmm_def]; exact funext (rotheD_succ α β γ χ T u₀ N m)
  have hum0 : (τ : ℂ) * Dkmm x = Ukmm x - Ukmmm x := by rw [hDkmm_fn]; exact mul_div_cancel₀ _ hτ
  have hWkm_eq : (τ : ℂ) * Wkm x = Dkm x - Dkmm x := hwm0
  have hQk : (‖Ukm x‖ ^ 2 - ‖Ukmm x‖ ^ 2) / τ = Qk x := rotheQ_eq hτr _ _ _ hu0.symm
  have hQkm : (‖Ukmm x‖ ^ 2 - ‖Ukmmm x‖ ^ 2) / τ = Qkm x := rotheQ_eq hτr _ _ _ hum0.symm
  have h2r : Qk x - Qkm x = τ * Rk x := by
    have hUkm_eq : Ukm x = Ukmm x + (τ : ℂ) * Dkm x := by linear_combination -hu0
    have hUkmmm_eq : Ukmmm x = Ukmm x - (τ : ℂ) * Dkmm x := by linear_combination hum0
    have hWkm_d : (τ : ℂ) * Dkm x - (τ : ℂ) * Dkmm x = (τ : ℂ) ^ 2 * Wkm x := by
      linear_combination -(τ : ℂ) * hWkm_eq
    have h2 := norm_sq_second_diff_eq_re (Ukmm x) ((τ : ℂ) * Dkm x) ((τ : ℂ) * Dkmm x)
    rw [← hUkm_eq, ← hUkmmm_eq, hWkm_d] at h2
    have hr1 : ((τ : ℂ) ^ 2 * Wkm x * star (Ukmm x)).re =
        τ ^ 2 * (Wkm x * star (Ukmm x)).re := by
      rw [← Complex.ofReal_pow, mul_assoc, Complex.re_ofReal_mul]
    rw [← hQk, ← hQkm]
    have hsub : (‖Ukm x‖ ^ 2 - ‖Ukmm x‖ ^ 2) / τ - (‖Ukmm x‖ ^ 2 - ‖Ukmmm x‖ ^ 2) / τ =
        (‖Ukm x‖ ^ 2 - 2 * ‖Ukmm x‖ ^ 2 + ‖Ukmmm x‖ ^ 2) / τ := by ring
    rw [hsub, h2, hr1]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [Rk]
    have hnum : 2 * (τ ^ 2 * (Wkm x * star (Ukmm x)).re) + τ ^ 2 * ‖Dkm x‖ ^ 2 +
        τ ^ 2 * ‖Dkmm x‖ ^ 2 = τ * (τ * (2 * (Wkm x * star (Ukmm x)).re +
        ‖Dkm x‖ ^ 2 + ‖Dkmm x‖ ^ 2)) := by ring
    rw [hnum, mul_div_cancel_left₀ _ hτr]
  have hτγ' : (((γkm - γkmm) / τ : ℝ) : ℂ) = (γ'k : ℂ) - (τ : ℂ) * (γ''k : ℂ) := by
    have hr : (γkm - γkmm) / τ = γ'k - τ * γ''k := by
      dsimp only [γ'k, γ''k]; field_simp [hτr]; ring
    exact_mod_cast hr
  have hτL' : (((Lkm x - Lkmm x) / τ : ℝ) : ℂ) = (L'k x : ℂ) - (τ : ℂ) * (L''k x : ℂ) := by
    have hr : (Lkm x - Lkmm x) / τ = L'k x - τ * L''k x := by
      dsimp only [L'k, L''k]; field_simp [hτr]; ring
    exact_mod_cast hr
  have hτη' : (((ηkm - ηkmm) / τ : ℝ) : ℂ) = (η'k : ℂ) - (τ : ℂ) * (η''k : ℂ) := by
    have hr : (ηkm - ηkmm) / τ = η'k - τ * η''k := by
      dsimp only [η'k, η''k]; field_simp [hτr]; ring
    exact_mod_cast hr
  have hγk_eq : (γk : ℂ) = (γkm : ℂ) + (τ : ℂ) * (γ'k : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hτr]; push_cast; ring
  have hLk_eq : (Lk x : ℂ) = (Lkm x : ℂ) + (τ : ℂ) * (L'k x : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hτr]; push_cast; ring
  have hηk_eq : (ηk : ℂ) = (ηkm : ℂ) + (τ : ℂ) * (η'k : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hτr]; push_cast; ring
  have hUkm_sq : ((‖Ukm x‖ ^ 2 : ℝ) : ℂ) =
      ((‖Ukmm x‖ ^ 2 : ℝ) : ℂ) + (τ : ℂ) * (Qk x : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg (fun r : ℝ ↦ (r : ℂ)) (by rw [← hQk, mul_div_cancel₀ _ hτr]; ring)
  have hUkmmm_sq : ((‖Ukmmm x‖ ^ 2 : ℝ) : ℂ) =
      ((‖Ukmm x‖ ^ 2 : ℝ) : ℂ) - (τ : ℂ) * (Qkm x : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact congrArg (fun r : ℝ ↦ (r : ℂ)) (by rw [← hQkm, mul_div_cancel₀ _ hτr]; ring)
  have hQk_eq : (Qk x : ℂ) = (Qkm x : ℂ) + (τ : ℂ) * (Rk x : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1; linarith
  have hD3 : iteratedDeriv 3 (rotheD α β γ χ T u₀ N (m + 3)) x =
      iteratedDeriv 3 Dkm x + (τ : ℂ) * iteratedDeriv 3 (rotheW α β γ χ T u₀ N (m + 3)) x := by
    linear_combination -hw3
  have hD2 : iteratedDeriv 2 (rotheD α β γ χ T u₀ N (m + 3)) x =
      iteratedDeriv 2 Dkm x + (τ : ℂ) * iteratedDeriv 2 (rotheW α β γ χ T u₀ N (m + 3)) x := by
    linear_combination -hw2
  have hD1 : deriv (rotheD α β γ χ T u₀ N (m + 3)) x =
      deriv Dkm x + (τ : ℂ) * deriv (rotheW α β γ χ T u₀ N (m + 3)) x := by
    linear_combination -hw1
  have hD0 : rotheD α β γ χ T u₀ N (m + 3) x =
      Dkm x + (τ : ℂ) * rotheW α β γ χ T u₀ N (m + 3) x := by
    linear_combination -hw0
  have hDkmm_eq : Dkmm x = Dkm x - (τ : ℂ) * Wkm x := by linear_combination hWkm_eq
  have hUkm2 : iteratedDeriv 2 Ukm x =
      iteratedDeriv 2 Ukmm x + (τ : ℂ) * iteratedDeriv 2 Dkm x := by linear_combination -hu2
  have hUkm1 : deriv Ukm x = deriv Ukmm x + (τ : ℂ) * deriv Dkm x := by linear_combination -hu1
  have hUkm0 : Ukm x = Ukmm x + (τ : ℂ) * Dkm x := by linear_combination -hu0
  rw [← hUkmm_def] at heq_k; rw [← hUkmmm_def] at heq_km
  have hQk' : (‖Ukm x‖ ^ 2 - ‖Ukmm x‖ ^ 2) / (reparamHorizon α β T / N) = Qk x := hQk
  have hQkm' : (‖Ukmm x‖ ^ 2 - ‖Ukmmm x‖ ^ 2) / (reparamHorizon α β T / N) = Qkm x := hQkm
  rw [hQk'] at heq_k; rw [hQkm'] at heq_km
  dsimp only [S, τ, sk, skm, skmm, γk, γkm, γkmm, γ'k, γ''k, Lk, Lkm, Lkmm, L'k, L''k,
    ηk, ηkm, ηkmm, η'k, η''k, Qk, Qkm, Rk, rhs] at *
  simp only [Complex.ofReal_mul] at heq_k heq_km ⊢
  rw [hUkm_sq, hγk_eq, hLk_eq, hηk_eq, hQk_eq, hD3, hD2, hD1, hD0, hUkm2, hUkm1, hUkm0] at heq_k
  rw [hDkmm_eq] at heq_k
  rw [hUkmmm_sq, hDkmm_eq, hτγ', hτL', hτη'] at heq_km
  rw [hγk_eq, hLk_eq, hηk_eq, hUkm_sq, hQk_eq, hUkmmm_sq, hDkmm_eq]
  apply mul_left_cancel₀ (pow_ne_zero 2 hτ)
  rw [← sub_eq_zero]
  linear_combination ((reparamHorizon α β T / N : ℝ) : ℂ) * heq_k -
    ((reparamHorizon α β T / N : ℝ) : ℂ) * heq_km

end Steps
end RotheSequence
end Papers.arxiv_2406_18793
