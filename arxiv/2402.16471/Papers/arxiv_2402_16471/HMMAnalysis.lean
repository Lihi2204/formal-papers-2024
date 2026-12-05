module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Ocampo-Espindola, István Z. Kiss,
   Christian Bick, Kyle C. A. Wedgwood, "Strong coupling yields abrupt synchronization
   transitions in coupled oscillators", arXiv:2402.16471, https://arxiv.org/abs/2402.16471, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033328. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16471.TwoHarmonicBranch

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 4: Hansel--Mato--Meunier (HMM) Phase-Difference Analysis and Erratum

Formalizes the remaining analytical claims of Section 4 (`GoingStrong_FINAL.tex:693-697`):
1. `isPhaseOscillatorSol_hmm_iff` and `hmm_arbitrary_phase_diff_realized` (`L693-694`): at
   $r = 1/2$, varying $\tau \in [\pi/3, 2\pi/3]$ realizes every steady-state phase difference
   $\psi \in \mathbb{R}$, lifting to coupled phase-locked trajectories outside `inPhaseManifold`
   and `antiPhaseManifold` for $\psi \in (0, \pi)$.
2. `erratum_hmm_half_subcritical_and_bistable` (`L695-697`): refutation under literal Eq. (11a)
   (`hmmCoupling`) at $r = 1/2$, proving that both unique pitchfork bifurcations ($2\pi/3$ in-phase
   and $\pi/3$ anti-phase) are subcritical (`critD3 = 1/2 > 0`) and that $\psi = 0, \pi$ are
   simultaneously linearly stable on $\alpha \in (\pi/3, 2\pi/3)$.
3. `hmm_neg_half_to_zero_supercritical_and_no_bistability`,
   `hmm_neg_half_supercritical_and_no_bistability`, and
   `hmm_lit_neg_coupling_supercritical_and_no_bistability`: repaired supercriticality and
   absence of bistability both for $r \in [-1/2, 0)$ and for sign-reversed `-hmmCoupling`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2402_16471

section HMMAnalysis

private lemma hmmAmps_eq_two_mul_threeHarmonic (r : ℝ) :
    hmmAmps r = fun m ↦ 2 * threeHarmonicAmps (-r) 0 m := by
  ext m
  simp only [hmmAmps_apply, threeHarmonicAmps_apply]
  split_ifs <;> ring

private lemma twoHarmonic_shifts_zero :
    threeHarmonicShifts 0 0 = fun _ ↦ (0 : ℝ) := by
  ext m
  simp only [threeHarmonicShifts_apply]
  split_ifs <;> rfl

private lemma phaseDiffField_scale {n : ℕ} {c : ℝ} {a γ : ℕ → ℝ} (α ψ : ℝ) :
    phaseDiffField n (fun m ↦ c * a m) γ α ψ = c * phaseDiffField n a γ α ψ := by
  simp only [phaseDiffField_eq_neg_sum, phaseDiffLitSum_apply]
  calc
    -(∑ m ∈ Finset.Icc 1 n, c * a m * Real.cos (↑m * α + γ m) * Real.sin (↑m * ψ))
        = -(∑ m ∈ Finset.Icc 1 n, c * (a m * Real.cos (↑m * α + γ m) * Real.sin (↑m * ψ))) := by
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = -(c * ∑ m ∈ Finset.Icc 1 n, a m * Real.cos (↑m * α + γ m) * Real.sin (↑m * ψ)) := by
          rw [← Finset.mul_sum]
    _ = c * -(∑ m ∈ Finset.Icc 1 n, a m * Real.cos (↑m * α + γ m) * Real.sin (↑m * ψ)) := by
          ring

private lemma critD1Zero_scale {n : ℕ} {c : ℝ} {a γ : ℕ → ℝ} (α : ℝ) :
    critD1Zero n (fun m ↦ c * a m) γ α = c * critD1Zero n a γ α := by
  simp only [critD1Zero_apply]
  calc
    -(∑ m ∈ Finset.Icc 1 n, (m : ℝ) * (c * a m) * Real.cos (m * α + γ m))
        = -(∑ m ∈ Finset.Icc 1 n, c * ((m : ℝ) * a m * Real.cos (m * α + γ m))) := by
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = -(c * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * a m * Real.cos (m * α + γ m)) := by
          rw [← Finset.mul_sum]
    _ = c * -(∑ m ∈ Finset.Icc 1 n, (m : ℝ) * a m * Real.cos (m * α + γ m)) := by ring

private lemma critD3Zero_scale {n : ℕ} {c : ℝ} {a γ : ℕ → ℝ} (α : ℝ) :
    critD3Zero n (fun m ↦ c * a m) γ α = c * critD3Zero n a γ α := by
  simp only [critD3Zero_apply]
  calc
    (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n, (m : ℝ) ^ 3 * (c * a m) * Real.cos (m * α + γ m)
        = (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n,
            c * ((m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)) := by
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = c * ((1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n,
            (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)) := by
          rw [← Finset.mul_sum]; ring

private lemma critD1Pi_scale {n : ℕ} {c : ℝ} {a γ : ℕ → ℝ} (α : ℝ) :
    critD1Pi n (fun m ↦ c * a m) γ α = c * critD1Pi n a γ α := by
  simp only [critD1Pi_apply]
  calc
    -(∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * m * (c * a m) * Real.cos (m * α + γ m))
        = -(∑ m ∈ Finset.Icc 1 n,
            c * ((-1 : ℝ) ^ m * m * a m * Real.cos (m * α + γ m))) := by
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = -(c * ∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * m * a m * Real.cos (m * α + γ m)) := by
          rw [← Finset.mul_sum]
    _ = c * -(∑ m ∈ Finset.Icc 1 n, (-1 : ℝ) ^ m * m * a m * Real.cos (m * α + γ m)) := by
          ring

private lemma critD3Pi_scale {n : ℕ} {c : ℝ} {a γ : ℕ → ℝ} (α : ℝ) :
    critD3Pi n (fun m ↦ c * a m) γ α = c * critD3Pi n a γ α := by
  simp only [critD3Pi_apply]
  calc
    (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * (c * a m) * Real.cos (m * α + γ m)
        = (1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n,
            c * ((-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)) := by
          congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = c * ((1 / 6 : ℝ) * ∑ m ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ m * (m : ℝ) ^ 3 * a m * Real.cos (m * α + γ m)) := by
          rw [← Finset.mul_sum]; ring

private lemma deriv_scale (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun y ↦ c * f y) x = c * deriv f x := by
  simp

private lemma deriv_critD1Zero_hmm_eq_two_mul (r α : ℝ) :
    deriv (critD1Zero 2 (hmmAmps r) (fun _ ↦ 0)) α =
      2 * deriv (critD1Zero 2 (threeHarmonicAmps (-r) 0) (threeHarmonicShifts 0 0)) α := by
  have heq : critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) =
      fun x ↦ 2 * critD1Zero 2 (threeHarmonicAmps (-r) 0) (threeHarmonicShifts 0 0) x := by
    ext x
    rw [hmmAmps_eq_two_mul_threeHarmonic, twoHarmonic_shifts_zero, critD1Zero_scale]
  rw [heq]
  exact deriv_scale _ 2 α

private lemma deriv_critD1Pi_hmm_eq_two_mul (r α : ℝ) :
    deriv (critD1Pi 2 (hmmAmps r) (fun _ ↦ 0)) α =
      2 * deriv (critD1Pi 2 (threeHarmonicAmps (-r) 0) (threeHarmonicShifts 0 0)) α := by
  have heq : critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) =
      fun x ↦ 2 * critD1Pi 2 (threeHarmonicAmps (-r) 0) (threeHarmonicShifts 0 0) x := by
    ext x
    rw [hmmAmps_eq_two_mul_threeHarmonic, twoHarmonic_shifts_zero, critD1Pi_scale]
  rw [heq]
  exact deriv_scale _ 2 α

/-- Exact equivalence between the coupled Eq. (2) system with parameters `(2, hmmAmps r, 0, -τ)`
and the delayed-coupling phase-oscillator ODE driven by `hmmCoupling r τ` (`Eq. (11a)`). -/
theorem isPhaseOscillatorSol_hmm_iff (r τ ω : ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsPhaseOscillatorSol 2 (hmmAmps r) (fun _ ↦ 0) ω (-τ) θ₁ θ₂ ↔
      ∀ t : ℝ,
        HasDerivAt θ₁ (ω + hmmCoupling r τ (θ₂ t - θ₁ t)) t ∧
        HasDerivAt θ₂ (ω + hmmCoupling r τ (θ₁ t - θ₂ t)) t := by
  simp only [isPhaseOscillatorSol_iff, hmmCoupling_eq_couplingFn_hmmAmps, sub_eq_add_neg]

private lemma phaseDiffField_hmm_neg_alpha (r α ψ : ℝ) :
    phaseDiffField 2 (hmmAmps r) (fun _ ↦ 0) (-α) ψ =
      phaseDiffField 2 (hmmAmps r) (fun _ ↦ 0) α ψ := by
  simp only [phaseDiffField_eq_neg_sum, phaseDiffLitSum_apply, add_zero, mul_neg, Real.cos_neg]

private lemma critD1Zero_hmm_neg_alpha (r α : ℝ) :
    critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) (-α) = critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) α := by
  simp only [critD1Zero_apply, add_zero, mul_neg, Real.cos_neg]

private lemma critD1Pi_hmm_neg_alpha (r α : ℝ) :
    critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) (-α) = critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) α := by
  simp only [critD1Pi_apply, add_zero, mul_neg, Real.cos_neg]

private lemma twoHarmonicBranch_neg_half_zero :
    twoHarmonicBranch (-1 / 2) 0 = 2 * Real.pi / 3 := by
  rw [twoHarmonicBranch_apply, Real.cos_zero]
  have hrad : Real.sqrt (1 + 32 * (-1 / 2 : ℝ) ^ 2 * 1 ^ 2) = 3 := by
    rw [show (1 + 32 * (-1 / 2 : ℝ) ^ 2 * 1 ^ 2 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hrad, show (4 * (-1 / 2 : ℝ) * 1) / (1 + 3) = -(1 / 2 : ℝ) by norm_num, Real.arcsin_neg,
    show Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 by
      rw [← Real.sin_pi_div_six]; exact Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
  ring

private lemma twoHarmonicBranch_neg_half_pi :
    twoHarmonicBranch (-1 / 2) Real.pi = Real.pi / 3 := by
  rw [show twoHarmonicBranch (-1 / 2) Real.pi = Real.pi - twoHarmonicBranch (-1 / 2) 0 by
      simpa using twoHarmonicBranch_pi_sub (-1 / 2) 0,
    twoHarmonicBranch_neg_half_zero]
  ring

/-- Section 4 (`GoingStrong_FINAL.tex:693-694`): for the $r = 1/2$ Hansel--Mato--Meunier
interaction `hmmCoupling (1 / 2) τ`, every phase difference $\psi \in \mathbb{R}$ is realized as a
steady-state phase difference at some $\tau \in [\pi/3, 2\pi/3]$ (strictly in $(\pi/3, 2\pi/3)$
for $\psi \in (0, \pi)$), lifting to phase-locked coupled trajectories outside `inPhaseManifold`
and `antiPhaseManifold`. -/
theorem hmm_arbitrary_phase_diff_realized (ψ : ℝ) :
    ∃ τ ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3),
      phaseDiffField 2 (hmmAmps (1 / 2)) (fun _ ↦ 0) (-τ) ψ = 0 ∧
      (ψ ∈ Set.Ioo 0 Real.pi → τ ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3)) ∧
      ∀ ω θ₀ : ℝ,
        ∃ θ₁ θ₂ : ℝ → ℝ,
          θ₁ 0 = θ₀ ∧ θ₂ 0 = θ₀ + ψ ∧
          (∀ t : ℝ,
            HasDerivAt θ₁ (ω + hmmCoupling (1 / 2) τ (θ₂ t - θ₁ t)) t ∧
            HasDerivAt θ₂ (ω + hmmCoupling (1 / 2) τ (θ₁ t - θ₂ t)) t) ∧
          (∀ t : ℝ, θ₂ t - θ₁ t = ψ) ∧
          (ψ ∈ Set.Ioo 0 Real.pi →
            ∀ t : ℝ,
              ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                inPhaseManifold ∧
              ((θ₁ t : AddCircle (2 * Real.pi)), (θ₂ t : AddCircle (2 * Real.pi))) ∉
                antiPhaseManifold) := by
  let τ : ℝ := twoHarmonicBranch (-1 / 2) ψ
  have hanti : AntitoneOn (twoHarmonicBranch (-1 / 2)) (Set.Icc 0 Real.pi) :=
    (twoHarmonicBranch_strictAntiOn (r := -1 / 2) (by norm_num)).antitoneOn
  have hτ_Icc : τ ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3) := by
    let θ : ℝ := Real.arccos (Real.cos ψ)
    have hθ_mem : θ ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hcos_θ : Real.cos θ = Real.cos ψ :=
      Real.cos_arccos (Real.neg_one_le_cos ψ) (Real.cos_le_one ψ)
    have hτ_eq : τ = twoHarmonicBranch (-1 / 2) θ := by
      simp [τ, twoHarmonicBranch_apply, hcos_θ]
    have h1 := hanti hθ_mem ⟨Real.pi_pos.le, le_rfl⟩ (Real.arccos_le_pi _)
    have h2 := hanti ⟨le_rfl, Real.pi_pos.le⟩ hθ_mem (Real.arccos_nonneg _)
    rw [twoHarmonicBranch_neg_half_pi] at h1
    rw [twoHarmonicBranch_neg_half_zero] at h2
    exact ⟨hτ_eq ▸ h1, hτ_eq ▸ h2⟩
  have hzero : phaseDiffField 2 (hmmAmps (1 / 2)) (fun _ ↦ 0) (-τ) ψ = 0 := by
    rw [phaseDiffField_hmm_neg_alpha, hmmAmps_eq_two_mul_threeHarmonic,
      ← twoHarmonic_shifts_zero, phaseDiffField_scale]
    have h := phaseDiffField_twoHarmonicBranch_eq_zero (-1 / 2) ψ
    rw [show (-1 / 2 : ℝ) = -1 / 2 by ring] at h
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, h, mul_zero]
  refine ⟨τ, hτ_Icc, hzero, fun hψ ↦ ?_, fun ω θ₀ ↦ ?_⟩
  · have hsanti := twoHarmonicBranch_strictAntiOn (r := -1 / 2) (by norm_num)
    have h1 : τ < twoHarmonicBranch (-1 / 2) 0 :=
      hsanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hψ.1.le, hψ.2.le⟩ hψ.1
    have h2 : twoHarmonicBranch (-1 / 2) Real.pi < τ :=
      hsanti ⟨hψ.1.le, hψ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hψ.2
    rw [twoHarmonicBranch_neg_half_zero] at h1
    rw [twoHarmonicBranch_neg_half_pi] at h2
    exact ⟨h2, h1⟩
  · obtain ⟨θ₁, θ₂, hθ₁, hθ₂, hode, hdiff, hout⟩ :=
      isPhaseOscillatorSol_of_phaseDiffField_eq_zero hzero ω θ₀
    refine ⟨θ₁, θ₂, hθ₁, hθ₂, (isPhaseOscillatorSol_hmm_iff (1 / 2) τ ω θ₁ θ₂).mp hode, hdiff,
      fun hψ t ↦ ?_⟩
    have hpsi_pos : 0 < |ψ| := abs_pos.mpr hψ.1.ne'
    have hpsi_lt : |ψ| < 2 * Real.pi := by rw [abs_of_pos hψ.1]; linarith [hψ.2, Real.pi_pos]
    have hu_pos : 0 < |ψ - Real.pi| := by
      rw [abs_pos, sub_ne_zero]; exact hψ.2.ne
    have hu_lt : |ψ - Real.pi| < 2 * Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hψ.1, hψ.2, Real.pi_pos]
    exact ⟨hout hpsi_pos hpsi_lt t,
      notMem_antiPhaseManifold_of_sub_eq (by rw [hdiff t]; ring) hu_pos hu_lt⟩

private lemma hmm_half_critD1Zero_eq (α : ℝ) :
    critD1Zero 2 (hmmAmps (1 / 2)) (fun _ ↦ 0) α =
      2 * (2 * Real.cos α + 1) * (Real.cos α - 1) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [critD1Zero_apply, hIcc, Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, add_zero, Nat.cast_ofNat, hmmAmps_apply]
  norm_num
  rw [Real.cos_two_mul]
  ring

private lemma hmm_half_critD1Pi_eq (α : ℝ) :
    critD1Pi 2 (hmmAmps (1 / 2)) (fun _ ↦ 0) α =
      2 * (2 * Real.cos α - 1) * (Real.cos α + 1) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [critD1Pi_apply, hIcc, Finset.sum_pair (by norm_num)]
  simp only [Nat.cast_one, add_zero, Nat.cast_ofNat, hmmAmps_apply]
  norm_num
  rw [Real.cos_two_mul]
  ring

/-- Refutation of `GoingStrong_FINAL.tex:695-697` under the paper's stated coupling Eq. (11a)
(`hmmCoupling`) at $r = 1/2$ (`L681`) and Eq. (4) (`phaseDiffField`):
1. The unique in-phase bifurcation in $(0, \pi)$ is at $\alpha_0 = 2\pi/3$ with
   `critD3Zero = 1/2 > 0` (`HasSubcriticalInPhase`), and there is no supercritical in-phase
   bifurcation in $(0, \pi)$.
2. The unique anti-phase bifurcation in $(0, \pi)$ is at $\alpha_\pi = \pi/3$ with
   `critD3Pi = 1/2 > 0` (`HasSubcriticalAntiPhase`), and there is no supercritical anti-phase
   bifurcation in $(0, \pi)$.
3. For every $\alpha \in (\pi/3, 2\pi/3)$ (and delayed parameter $\tau \in (\pi/3, 2\pi/3)$ via
   $-\tau$), both $\psi = 0$ and $\psi = \pi$ are simultaneously linearly stable (`critD1Zero < 0`
   and `critD1Pi < 0`), yielding bistability (specifically at $\alpha = \pi/2$, where both
   eigenvalues equal $-2$ and $\psi = \pi/2$ is an unstable intermediate equilibrium). -/
theorem erratum_hmm_half_subcritical_and_bistable :
    let a := hmmAmps (1 / 2)
    let γ : ℕ → ℝ := fun _ ↦ 0
    HasSubcriticalInPhase 2 a γ (2 * Real.pi / 3) ∧
      critD3Zero 2 a γ (2 * Real.pi / 3) = 1 / 2 ∧
      (∀ α₀ ∈ Set.Ioo 0 Real.pi, ¬ HasSupercriticalInPhase 2 a γ α₀) ∧
      HasSubcriticalAntiPhase 2 a γ (Real.pi / 3) ∧
      critD3Pi 2 a γ (Real.pi / 3) = 1 / 2 ∧
      (∀ απ ∈ Set.Ioo 0 Real.pi, ¬ HasSupercriticalAntiPhase 2 a γ απ) ∧
      (∀ α ∈ Set.Ioo (Real.pi / 3) (2 * Real.pi / 3),
        critD1Zero 2 a γ α < 0 ∧ critD1Pi 2 a γ α < 0 ∧
          critD1Zero 2 a γ (-α) < 0 ∧ critD1Pi 2 a γ (-α) < 0) ∧
      critD1Zero 2 a γ (Real.pi / 2) = -2 ∧
      critD1Pi 2 a γ (Real.pi / 2) = -2 ∧
      (∀ ψ : ℝ, phaseDiffField 2 a γ (Real.pi / 2) ψ = -Real.sin (2 * ψ)) ∧
      phaseDiffField 2 a γ (Real.pi / 2) (Real.pi / 2) = 0 ∧
      deriv (phaseDiffField 2 a γ (Real.pi / 2)) (Real.pi / 2) = 2 := by
  dsimp only
  let a := hmmAmps (1 / 2)
  let γ : ℕ → ℝ := fun _ ↦ 0
  have hcos_23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hcos_43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; norm_num
  have hsin_23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hz_eq : critD1Zero 2 a γ (2 * Real.pi / 3) = 0 := by
    rw [hmm_half_critD1Zero_eq, hcos_23]; ring
  have hp_eq : critD1Pi 2 a γ (Real.pi / 3) = 0 := by
    rw [hmm_half_critD1Pi_eq, Real.cos_pi_div_three]; ring
  have hz_der : deriv (critD1Zero 2 a γ) (2 * Real.pi / 3) = 3 * Real.sqrt 3 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [deriv_critD1Zero_eq, hIcc, Finset.sum_pair (by norm_num)]
    simp only [Nat.cast_one, add_zero, Nat.cast_ofNat, a, γ, hmmAmps_apply]
    norm_num
    rw [show (2 : ℝ) * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three, hsin_23]
    ring
  have hp_der : deriv (critD1Pi 2 a γ) (Real.pi / 3) = -(3 * Real.sqrt 3) := by
    rw [show Real.pi / 3 = Real.pi - 2 * Real.pi / 3 by ring,
      deriv_critD1Pi_pi_sub_of_gamma_zero (fun _ _ ↦ rfl), hz_der]
  have hz_c3 : critD3Zero 2 a γ (2 * Real.pi / 3) = 1 / 2 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [critD3Zero_apply, hIcc, Finset.sum_pair (by norm_num)]
    simp only [Nat.cast_one, add_zero, Nat.cast_ofNat, a, γ, hmmAmps_apply]
    norm_num
    rw [show (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring, hcos_23, hcos_43]
    norm_num
  have hp_c3 : critD3Pi 2 a γ (Real.pi / 3) = 1 / 2 := by
    rw [show Real.pi / 3 = Real.pi - 2 * Real.pi / 3 by ring,
      critD3Pi_pi_sub_of_gamma_zero (fun _ _ ↦ rfl), hz_c3]
  have hmem0 : (2 * Real.pi / 3) ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmemPi : (Real.pi / 3) ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hz_sub : HasSubcriticalInPhase 2 a γ (2 * Real.pi / 3) :=
    (hasSubcriticalInPhase_iff _ _ _ _).mpr
      ⟨hmem0, hz_eq, by rw [hz_der]; positivity, by linarith⟩
  have hp_sub : HasSubcriticalAntiPhase 2 a γ (Real.pi / 3) :=
    (hasSubcriticalAntiPhase_iff _ _ _ _).mpr
      ⟨hmemPi, hp_eq, by rw [hp_der]; exact neg_ne_zero.mpr (by positivity), by linarith⟩
  have hr_abs : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have hno_sup0 : ∀ α₀ ∈ Set.Ioo 0 Real.pi, ¬ HasSupercriticalInPhase 2 a γ α₀ := by
    intro α₀ hα₀ hsup
    rw [hasSupercriticalInPhase_iff] at hsup
    obtain ⟨heq, hc3⟩ := hmm_identical_criticality_of_abs_le_half hr_abs hα₀ hmemPi
      hsup.2.1 hp_eq
    have hα₀_eq : α₀ = 2 * Real.pi / 3 := by linarith
    rw [hα₀_eq, hz_c3] at hsup
    linarith [hsup.2.2.2]
  have hno_supPi : ∀ απ ∈ Set.Ioo 0 Real.pi, ¬ HasSupercriticalAntiPhase 2 a γ απ := by
    intro απ hαπ hsup
    rw [hasSupercriticalAntiPhase_iff] at hsup
    have heq := hmm_critD1Pi_unique_of_abs_le_half hr_abs hαπ hmemPi hsup.2.1 hp_eq
    rw [heq, hp_c3] at hsup
    linarith [hsup.2.2.2]
  have hpd_half : ∀ ψ : ℝ, phaseDiffField 2 a γ (Real.pi / 2) ψ = -Real.sin (2 * ψ) := fun ψ ↦ by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [phaseDiffField_eq_neg_sum, phaseDiffLitSum_apply, hIcc, Finset.sum_pair (by norm_num)]
    simp only [Nat.cast_one, add_zero, Nat.cast_ofNat, a, γ, hmmAmps_apply]
    norm_num
    rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    ring
  have hder_half : deriv (phaseDiffField 2 a γ (Real.pi / 2)) (Real.pi / 2) = 2 := by
    rw [show phaseDiffField 2 a γ (Real.pi / 2) = fun ψ ↦ -Real.sin (2 * ψ) from funext hpd_half]
    have hd : HasDerivAt (fun ψ ↦ -Real.sin (2 * ψ)) (-2 * Real.cos (2 * (Real.pi / 2)))
        (Real.pi / 2) :=
      ((Real.hasDerivAt_sin (2 * (Real.pi / 2))).comp (Real.pi / 2)
        ((hasDerivAt_id' (Real.pi / 2)).const_mul 2)).neg.congr_deriv (by ring)
    rw [hd.deriv, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
    ring
  refine ⟨hz_sub, hz_c3, hno_sup0, hp_sub, hp_c3, hno_supPi, fun α hα ↦ ?_, ?_, ?_, hpd_half,
    ?_, hder_half⟩
  · have hcos_lt : Real.cos α < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos, hα.2]⟩ hα.1
    have hcos_gt : -1 / 2 < Real.cos α := by
      rw [show (-1 / 2 : ℝ) = -1 / 2 by ring, ← hcos_23]
      exact Real.strictAntiOn_cos
        ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos, hα.2]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα.2
    have hz_neg : critD1Zero 2 a γ α < 0 := by
      rw [hmm_half_critD1Zero_eq]
      nlinarith
    have hp_neg : critD1Pi 2 a γ α < 0 := by
      rw [hmm_half_critD1Pi_eq]
      nlinarith
    exact ⟨hz_neg, hp_neg, by rwa [critD1Zero_hmm_neg_alpha], by rwa [critD1Pi_hmm_neg_alpha]⟩
  · rw [hmm_half_critD1Zero_eq, Real.cos_pi_div_two]; norm_num
  · rw [hmm_half_critD1Pi_eq, Real.cos_pi_div_two]; norm_num
  · rw [hpd_half, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, neg_zero]

private lemma hmm_no_bistability_of_neg_half_to_zero {r : ℝ} (hr : r ∈ Set.Ico (-1 / 2 : ℝ) 0) :
    (∀ α : ℝ,
      ¬ (critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) α < 0 ∧
        critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) α < 0)) ∧
    (∀ α ∈ Set.Ioo 0 Real.pi,
      ¬ (critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) α ≤ 0 ∧
        critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) α ≤ 0)) := by
  have hz_eq : ∀ α : ℝ,
      critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) α =
        -2 * Real.cos α + 4 * r * (2 * Real.cos α ^ 2 - 1) := fun α ↦ by
    rw [hmmAmps_eq_two_mul_threeHarmonic, ← twoHarmonic_shifts_zero, critD1Zero_scale,
      twoHarmonic_critD1Zero_eq, add_zero, Real.cos_two_mul]
    ring
  have hp_eq : ∀ α : ℝ,
      critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) α =
        2 * Real.cos α + 4 * r * (2 * Real.cos α ^ 2 - 1) := fun α ↦ by
    rw [hmmAmps_eq_two_mul_threeHarmonic, ← twoHarmonic_shifts_zero, critD1Pi_scale,
      twoHarmonic_critD1Pi_eq, add_zero, Real.cos_two_mul]
    ring
  constructor
  · intro α ⟨h0, hπ⟩
    rw [hz_eq] at h0
    rw [hp_eq] at hπ
    have habs : 2 * |Real.cos α| < -4 * r * (2 * Real.cos α ^ 2 - 1) := by
      rcases abs_choice (Real.cos α) with h | h <;> rw [h] <;> linarith
    have hsq_pos : 0 < 2 * Real.cos α ^ 2 - 1 := by
      have hnonneg : 0 ≤ 2 * |Real.cos α| := by positivity
      have hr4 : 0 < -4 * r := by linarith [hr.2]
      nlinarith
    have hbound : -4 * r * (2 * Real.cos α ^ 2 - 1) ≤ 2 * (2 * Real.cos α ^ 2 - 1) := by
      have hr4_le : -4 * r ≤ 2 := by linarith [hr.1]
      exact mul_le_mul_of_nonneg_right hr4_le hsq_pos.le
    have hlt : |Real.cos α| < 2 * |Real.cos α| ^ 2 - 1 := by
      rw [sq_abs]; linarith
    have hfac : 0 < (2 * |Real.cos α| + 1) * (|Real.cos α| - 1) := by linarith
    have h1 : 0 < 2 * |Real.cos α| + 1 := by positivity
    have h2 : |Real.cos α| - 1 ≤ 0 := sub_nonpos.mpr (Real.abs_cos_le_one α)
    have hle : (2 * |Real.cos α| + 1) * (|Real.cos α| - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1.le h2
    linarith
  · intro α hα ⟨h0, hπ⟩
    rw [hz_eq] at h0
    rw [hp_eq] at hπ
    have habs : 2 * |Real.cos α| ≤ -4 * r * (2 * Real.cos α ^ 2 - 1) := by
      rcases abs_choice (Real.cos α) with h | h <;> rw [h] <;> linarith
    have hsq_nonneg : 0 ≤ 2 * Real.cos α ^ 2 - 1 := by
      have hnonneg : 0 ≤ 2 * |Real.cos α| := by positivity
      have hr4 : 0 < -4 * r := by linarith [hr.2]
      by_contra hneg
      have : -4 * r * (2 * Real.cos α ^ 2 - 1) < 0 := mul_neg_of_pos_of_neg hr4 (not_le.mp hneg)
      linarith
    have hbound : -4 * r * (2 * Real.cos α ^ 2 - 1) ≤ 2 * (2 * Real.cos α ^ 2 - 1) := by
      have hr4_le : -4 * r ≤ 2 := by linarith [hr.1]
      exact mul_le_mul_of_nonneg_right hr4_le hsq_nonneg
    have hle : |Real.cos α| ≤ 2 * |Real.cos α| ^ 2 - 1 := by
      rw [sq_abs]; linarith
    have hfac : 0 ≤ (2 * |Real.cos α| + 1) * (|Real.cos α| - 1) := by linarith
    have hcos_gt : -1 < Real.cos α := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    have hcos_lt : Real.cos α < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1.le, hα.2.le⟩ hα.1
    have hcos_abs_lt : |Real.cos α| < 1 := abs_lt.mpr ⟨hcos_gt, hcos_lt⟩
    have h1 : 0 < 2 * |Real.cos α| + 1 := by positivity
    have h2 : |Real.cos α| - 1 < 0 := sub_neg.mpr hcos_abs_lt
    have hneg : (2 * |Real.cos α| + 1) * (|Real.cos α| - 1) < 0 :=
      mul_neg_of_pos_of_neg h1 h2
    linarith

/-- Repaired supercriticality and no-bistability theorem (`GoingStrong_FINAL.tex:695-697`) for
`hmmCoupling r` with $r \in [-1/2, 0)$: both the unique in-phase bifurcation $\alpha_0 \in (0, \pi)$
and the unique anti-phase bifurcation $\alpha_\pi = \pi - \alpha_0 \in (0, \pi)$ are supercritical,
the connecting out-of-phase branch is linearly stable on $(0, \pi)$, and $\psi = 0$ and $\psi = \pi$
are never simultaneously linearly stable. -/
theorem hmm_neg_half_to_zero_supercritical_and_no_bistability {r : ℝ}
    (hr : r ∈ Set.Ico (-1 / 2 : ℝ) 0) :
    let a := hmmAmps r
    let γ : ℕ → ℝ := fun _ ↦ 0
    ∃ α₀ ∈ Set.Ioo 0 Real.pi, ∃ απ ∈ Set.Ioo 0 Real.pi,
      απ = Real.pi - α₀ ∧
      HasSupercriticalInPhase 2 a γ α₀ ∧
      HasSupercriticalAntiPhase 2 a γ απ ∧
      (∀ x ∈ Set.Ioo 0 Real.pi, critD1Zero 2 a γ x = 0 → x = α₀) ∧
      (∀ y ∈ Set.Ioo 0 Real.pi, critD1Pi 2 a γ y = 0 → y = απ) ∧
      (∀ ψ ∈ Set.Ioo 0 Real.pi,
        deriv (phaseDiffField 2 a γ (twoHarmonicBranch (-r) ψ)) ψ < 0) ∧
      (∀ α : ℝ, ¬ (critD1Zero 2 a γ α < 0 ∧ critD1Pi 2 a γ α < 0)) ∧
      (∀ α ∈ Set.Ioo 0 Real.pi, ¬ (critD1Zero 2 a γ α ≤ 0 ∧ critD1Pi 2 a γ α ≤ 0)) := by
  dsimp only
  have hneg_pos : 0 < -r := by linarith [hr.2]
  obtain ⟨-, -, hpi_sub, hmem_zero, -, hpos_branch, -, -⟩ :=
    twoHarmonic_connecting_branch_gamma_zero hneg_pos.ne'
  obtain ⟨_, hstab, hsup0, hsupPi⟩ := hpos_branch hneg_pos
  rw [hasSupercriticalInPhase_iff] at hsup0
  rw [hasSupercriticalAntiPhase_iff] at hsupPi
  let α₀ := twoHarmonicBranch (-r) 0
  let απ := twoHarmonicBranch (-r) Real.pi
  have hmem0 : α₀ ∈ Set.Ioo 0 Real.pi := hsup0.1
  have hmemPi : απ ∈ Set.Ioo 0 Real.pi := hsupPi.1
  have h0_eq : critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) α₀ = 0 := by
    rw [hmmAmps_eq_two_mul_threeHarmonic, ← twoHarmonic_shifts_zero, critD1Zero_scale, hsup0.2.1,
      mul_zero]
  have hPi_eq : critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) απ = 0 := by
    rw [hmmAmps_eq_two_mul_threeHarmonic, ← twoHarmonic_shifts_zero, critD1Pi_scale, hsupPi.2.1,
      mul_zero]
  have h0_der : deriv (critD1Zero 2 (hmmAmps r) (fun _ ↦ 0)) α₀ ≠ 0 := by
    rw [deriv_critD1Zero_hmm_eq_two_mul]
    exact mul_ne_zero (by norm_num) hsup0.2.2.1
  have hPi_der : deriv (critD1Pi 2 (hmmAmps r) (fun _ ↦ 0)) απ ≠ 0 := by
    rw [deriv_critD1Pi_hmm_eq_two_mul]
    exact mul_ne_zero (by norm_num) hsupPi.2.2.1
  have h0_c3 : critD3Zero 2 (hmmAmps r) (fun _ ↦ 0) α₀ < 0 := by
    rw [hmmAmps_eq_two_mul_threeHarmonic, ← twoHarmonic_shifts_zero, critD3Zero_scale]
    linarith [hsup0.2.2.2]
  have hPi_c3 : critD3Pi 2 (hmmAmps r) (fun _ ↦ 0) απ < 0 := by
    rw [hmmAmps_eq_two_mul_threeHarmonic, ← twoHarmonic_shifts_zero, critD3Pi_scale]
    linarith [hsupPi.2.2.2]
  have hr_abs : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have huniqPi : ∀ y ∈ Set.Ioo 0 Real.pi, critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) y = 0 → y = απ :=
    fun y hy hy0 ↦ hmm_critD1Pi_unique_of_abs_le_half hr_abs hy hmemPi hy0 hPi_eq
  have huniq0 : ∀ x ∈ Set.Ioo 0 Real.pi, critD1Zero 2 (hmmAmps r) (fun _ ↦ 0) x = 0 → x = α₀ := by
    intro x hx hx0
    have hsub_mem : Real.pi - x ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hsub_eq : critD1Pi 2 (hmmAmps r) (fun _ ↦ 0) (Real.pi - x) = 0 := by
      rw [critD1Pi_pi_sub_of_gamma_zero (fun _ _ ↦ rfl), hx0]
    have hy := huniqPi (Real.pi - x) hsub_mem hsub_eq
    linarith
  have hstab_hmm : ∀ ψ ∈ Set.Ioo 0 Real.pi,
      deriv (phaseDiffField 2 (hmmAmps r) (fun _ ↦ 0) (twoHarmonicBranch (-r) ψ)) ψ < 0 := by
    intro ψ hψ
    have heq : phaseDiffField 2 (hmmAmps r) (fun _ ↦ 0) (twoHarmonicBranch (-r) ψ) =
        fun y ↦ 2 * phaseDiffField 2 (threeHarmonicAmps (-r) 0) (threeHarmonicShifts 0 0)
          (twoHarmonicBranch (-r) ψ) y := by
      ext y
      rw [hmmAmps_eq_two_mul_threeHarmonic, ← twoHarmonic_shifts_zero, phaseDiffField_scale]
    rw [heq, deriv_scale]
    linarith [hstab ψ hψ]
  obtain ⟨hnb1, hnb2⟩ := hmm_no_bistability_of_neg_half_to_zero hr
  exact ⟨α₀, hmem0, απ, hmemPi, hpi_sub,
    (hasSupercriticalInPhase_iff _ _ _ _).mpr ⟨hmem0, h0_eq, h0_der, h0_c3⟩,
    (hasSupercriticalAntiPhase_iff _ _ _ _).mpr ⟨hmemPi, hPi_eq, hPi_der, hPi_c3⟩,
    huniq0, huniqPi, hstab_hmm, hnb1, hnb2⟩

/-- Explicit $r = -1/2$ specialization of `hmm_neg_half_to_zero_supercritical_and_no_bistability`
at $\alpha_0 = \pi/3$ and $\alpha_\pi = 2\pi/3$ with `critD3Zero = critD3Pi = -1 / 2`. -/
theorem hmm_neg_half_supercritical_and_no_bistability :
    let a := hmmAmps (-1 / 2)
    let γ : ℕ → ℝ := fun _ ↦ 0
    HasSupercriticalInPhase 2 a γ (Real.pi / 3) ∧
      critD3Zero 2 a γ (Real.pi / 3) = -1 / 2 ∧
      HasSupercriticalAntiPhase 2 a γ (2 * Real.pi / 3) ∧
      critD3Pi 2 a γ (2 * Real.pi / 3) = -1 / 2 ∧
      (∀ α : ℝ, ¬ (critD1Zero 2 a γ α < 0 ∧ critD1Pi 2 a γ α < 0)) ∧
      (∀ α ∈ Set.Ioo 0 Real.pi, ¬ (critD1Zero 2 a γ α ≤ 0 ∧ critD1Pi 2 a γ α ≤ 0)) := by
  dsimp only
  have h12 : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have h23_cos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hc30 : critD3Zero 2 (hmmAmps (-1 / 2)) (fun _ ↦ 0) (Real.pi / 3) = -1 / 2 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [critD3Zero_apply, hIcc, Finset.sum_pair (by norm_num)]
    simp only [Nat.cast_one, add_zero, Nat.cast_ofNat, hmmAmps_apply]
    norm_num
    rw [h12]
    norm_num
  have hc3Pi : critD3Pi 2 (hmmAmps (-1 / 2)) (fun _ ↦ 0) (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      critD3Pi_pi_sub_of_gamma_zero (fun _ _ ↦ rfl), hc30]
  obtain ⟨α₀, -, απ, -, -, hsup0, hsupPi, huniq0, huniqPi, -, hnb1, hnb2⟩ :=
    hmm_neg_half_to_zero_supercritical_and_no_bistability (r := -1 / 2) ⟨le_rfl, by norm_num⟩
  have h0_at : critD1Zero 2 (hmmAmps (-1 / 2)) (fun _ ↦ 0) (Real.pi / 3) = 0 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [critD1Zero_apply, hIcc, Finset.sum_pair (by norm_num)]
    simp only [Nat.cast_one, add_zero, Nat.cast_ofNat, hmmAmps_apply]
    norm_num
    rw [h12]
    norm_num
  have hPi_at : critD1Pi 2 (hmmAmps (-1 / 2)) (fun _ ↦ 0) (2 * Real.pi / 3) = 0 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      critD1Pi_pi_sub_of_gamma_zero (fun _ _ ↦ rfl), h0_at]
  have hα₀_eq : Real.pi / 3 = α₀ :=
    huniq0 (Real.pi / 3) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h0_at
  have hαπ_eq : 2 * Real.pi / 3 = απ :=
    huniqPi (2 * Real.pi / 3) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hPi_at
  exact ⟨hα₀_eq ▸ hsup0, hc30, hαπ_eq ▸ hsupPi, hc3Pi, hnb1, hnb2⟩

/-- Companion repair for `GoingStrong_FINAL.tex:695-697` under the sign-reversed coupling
`-hmmCoupling (1 / 2)` (matching `hmmLitComplexRHS` in Eq. (11b)): reversing the overall sign
turns the $r = 1/2$ subcritical pitchforks at $2\pi/3$ and $\pi/3$ into supercritical ones with
no simultaneous linear stability of $\psi = 0$ and $\psi = \pi$. -/
theorem hmm_lit_neg_coupling_supercritical_and_no_bistability :
    let a : ℕ → ℝ := fun m ↦ -hmmAmps (1 / 2) m
    let γ : ℕ → ℝ := fun _ ↦ 0
    HasSupercriticalInPhase 2 a γ (2 * Real.pi / 3) ∧
      critD3Zero 2 a γ (2 * Real.pi / 3) = -1 / 2 ∧
      HasSupercriticalAntiPhase 2 a γ (Real.pi / 3) ∧
      critD3Pi 2 a γ (Real.pi / 3) = -1 / 2 ∧
      (∀ α : ℝ, ¬ (critD1Zero 2 a γ α < 0 ∧ critD1Pi 2 a γ α < 0)) ∧
      (∀ α ∈ Set.Ioo 0 Real.pi, ¬ (critD1Zero 2 a γ α ≤ 0 ∧ critD1Pi 2 a γ α ≤ 0)) := by
  dsimp only
  let a0 := hmmAmps (1 / 2)
  let a : ℕ → ℝ := fun m ↦ -a0 m
  let γ : ℕ → ℝ := fun _ ↦ 0
  have ha_scale : a = fun m ↦ (-1 : ℝ) * a0 m := by ext m; simp [a]
  obtain ⟨hsub0, hc30, -, hsubPi, hc3Pi, -⟩ := erratum_hmm_half_subcritical_and_bistable
  rw [hasSubcriticalInPhase_iff] at hsub0
  rw [hasSubcriticalAntiPhase_iff] at hsubPi
  have hd0_eq : critD1Zero 2 a γ = fun α ↦ (-1 : ℝ) * critD1Zero 2 a0 γ α := by
    ext α; rw [ha_scale, critD1Zero_scale]
  have hdPi_eq : critD1Pi 2 a γ = fun α ↦ (-1 : ℝ) * critD1Pi 2 a0 γ α := by
    ext α; rw [ha_scale, critD1Pi_scale]
  have h0_eq : critD1Zero 2 a γ (2 * Real.pi / 3) = 0 := by
    rw [hd0_eq]; dsimp only [a0, γ]; rw [hsub0.2.1, mul_zero]
  have hPi_eq : critD1Pi 2 a γ (Real.pi / 3) = 0 := by
    rw [hdPi_eq]; dsimp only [a0, γ]; rw [hsubPi.2.1, mul_zero]
  have h0_der : deriv (critD1Zero 2 a γ) (2 * Real.pi / 3) ≠ 0 := by
    rw [hd0_eq, deriv_scale]
    exact mul_ne_zero (by norm_num) hsub0.2.2.1
  have hPi_der : deriv (critD1Pi 2 a γ) (Real.pi / 3) ≠ 0 := by
    rw [hdPi_eq, deriv_scale]
    exact mul_ne_zero (by norm_num) hsubPi.2.2.1
  have h0_c3 : critD3Zero 2 a γ (2 * Real.pi / 3) = -1 / 2 := by
    rw [ha_scale, critD3Zero_scale, hc30]; norm_num
  have hPi_c3 : critD3Pi 2 a γ (Real.pi / 3) = -1 / 2 := by
    rw [ha_scale, critD3Pi_scale, hc3Pi]; norm_num
  have hz_fac : ∀ α : ℝ,
      critD1Zero 2 a γ α = -2 * (2 * Real.cos α + 1) * (Real.cos α - 1) := fun α ↦ by
    rw [hd0_eq]; dsimp only [a0, γ]; rw [hmm_half_critD1Zero_eq]; ring
  have hp_fac : ∀ α : ℝ,
      critD1Pi 2 a γ α = -2 * (2 * Real.cos α - 1) * (Real.cos α + 1) := fun α ↦ by
    rw [hdPi_eq]; dsimp only [a0, γ]; rw [hmm_half_critD1Pi_eq]; ring
  refine ⟨(hasSupercriticalInPhase_iff _ _ _ _).mpr ⟨hsub0.1, h0_eq, h0_der, by linarith⟩, h0_c3,
    (hasSupercriticalAntiPhase_iff _ _ _ _).mpr ⟨hsubPi.1, hPi_eq, hPi_der, by linarith⟩,
    hPi_c3, fun α ⟨h0, hπ⟩ ↦ ?_, fun α hα ⟨h0, hπ⟩ ↦ ?_⟩
  · rw [hz_fac] at h0
    rw [hp_fac] at hπ
    have hc_le : Real.cos α ≤ 1 := (abs_le.mp (Real.abs_cos_le_one α)).2
    have hc_ge : -1 ≤ Real.cos α := (abs_le.mp (Real.abs_cos_le_one α)).1
    have hc_lt1 : Real.cos α < 1 := lt_of_le_of_ne hc_le fun h ↦ by
      rw [h] at h0; norm_num at h0
    have hc_gt1 : -1 < Real.cos α := lt_of_le_of_ne hc_ge fun h ↦ by
      rw [← h] at hπ; norm_num at hπ
    nlinarith
  · rw [hz_fac] at h0
    rw [hp_fac] at hπ
    have hcos_gt : -1 < Real.cos α := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα.2
    have hcos_lt : Real.cos α < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα.1.le, hα.2.le⟩ hα.1
    nlinarith

end HMMAnalysis

end Papers.arxiv_2402_16471
