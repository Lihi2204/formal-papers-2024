module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Zhang, Mingjie Shao, Tong Zhang,
   Gaojie Chen, Ju Liu, P. C. Ching, "An Efficient Sum-Rate Maximization Algorithm for Fluid
   Antenna-Assisted ISAC System", arXiv:2405.06516 (v1), https://arxiv.org/abs/2405.06516.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06516/README.md.
-/

public import Papers.arxiv_2405_06516.SystemModel
public import Papers.arxiv_2405_06516.WmmsePda
public import Papers.arxiv_2405_06516.ApvMinorization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formula Discrepancy Verification, Joint Domain Feasibility, and Complexity Bound

Formal verification of:
1. Compiling counterexamples demonstrating the two formula discrepancies documented in
   `Papers/arxiv-2405.06516/README.md` (`## Formalization Notes`: Eq. (6), `CL2024_FA.tex:182-184`,
   and the unnumbered Section III-B gradient display, `CL2024_FA.tex:315-320`).
2. Joint satisfiability of all primal constraints ($\mathcal{C}_{\mathsf{BS}}, \mathcal{C}_t,
   \mathcal{C}_{\mathsf{FR}}, \mathcal{C}_{\mathsf{AC}}$) and algorithm preconditions on the
   Section IV simulation parameters (`CL2024_FA.tex:423-430`).
3. Per-iteration computational complexity combination in Section III-C (`CL2024_FA.tex:366-371`).

## Main declarations

- `Papers.«arxiv-2405.06516».wmmseObjPrinted`: literal printed objective from Eq. (6)
  (`CL2024_FA.tex:182-184`) omitting the $\sum_{k=1}^K \rho_k(1 + |u_k|^2\sigma_k^2)$ term.
- `Papers.«arxiv-2405.06516».wmmseObjPrinted_counterexample`: compiling counterexample showing
  that `wmmseOptRho` fails to minimize `wmmseObjPrinted` over $\boldsymbol{\rho} \in
  \mathbb{R}_{++}^K$.
- `Papers.«arxiv-2405.06516».epgGradWmmsePrinted`: literal printed gradient formula from
  `CL2024_FA.tex:317-318` omitting the imaginary-part term.
- `Papers.«arxiv-2405.06516».epgGradWmmsePrinted_counterexample`: compiling counterexample showing
  that `epgGradWmmsePrinted` disagrees with the true partial derivative of `wmmseQuadPart` even
  for real channel gain $\delta_1 = 1$.
- `Papers.«arxiv-2405.06516».simulation_joint_feasibility`: joint inhabitation of all primal
  constraints and block-descent preconditions on the Section IV simulation setup ($M = 8, K = 2$,
  $D = 10\lambda$, $D_0 = \lambda/2$, $\lambda = 0.01$, $\theta = \pi/3$, $P_{\max} = 1$,
  $P_t = 6$).
- `Papers.«arxiv-2405.06516».bsum_iteration_complexity_bound`: algebraic upper bound verifying
  Section III-C's $\mathcal{O}(M^{4.5} + M^2(MK + M + K))$ complexity combination.
-/

public section

namespace Papers.arxiv_2405_06516

open scoped ComplexConjugate Matrix

/-! ### Counterexample 1: Eq. (6) WMMSE objective transcription (`CL2024_FA.tex:182-184`) -/

/-- Literal printed WMMSE objective from `CL2024_FA.tex:182-184` (`op:WMMSE`) with
$\mathbf{A}_{\mathrm{printed}}(\mathbf{t}) =
\sum_{j=1}^K \rho_j |u_j|^2 \mathbf{h}_j \mathbf{h}_j^{\mathrm{H}} + \sigma_j^2 \mathbf{I}$
and without the additive $\sum_{k=1}^K \rho_k(1 + |u_k|^2 \sigma_k^2)$ term. -/
@[expose] noncomputable def wmmseObjPrinted {M K : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin M))
    (sigmaSq : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) : ℝ :=
  let Apr : Matrix (Fin M) (Fin M) ℂ :=
    wmmseMatrixA h u rho +
      (((∑ j : Fin K, sigmaSq j : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
  ∑ k : Fin K,
    ((star (w k : Fin M → ℂ) ⬝ᵥ (Apr *ᵥ (w k : Fin M → ℂ))).re -
      2 * (inner ℂ (wmmseVecB h u rho k) (w k)).re - Real.log (rho k))

/-- Counterexample showing the closed-form $\rho$-update (`CL2024_FA.tex:195-200`) does not
minimize the literal printed objective `wmmseObjPrinted` for Eq. (7b): on a
concrete $M = 2, K = 1$ instance with $\sigma_1^2 = 1$, $\mathbf{w} = \mathbf{0}$, and
$\mathbf{u} = \mathbf{0}$, the closed-form update gives $\rho_1^\star = 1$ with
`wmmseObjPrinted = 0`, whereas $\rho_1 = \exp(2) > 0$ gives `wmmseObjPrinted = -2 < 0`
(and `wmmseObjPrinted → -∞` as $\rho_1 \to +\infty$). -/
theorem wmmseObjPrinted_counterexample :
    let h : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ losChannel 1 0 1 (fun _ ↦ 0)
    let sigmaSq : Fin 1 → ℝ := fun _ ↦ 1
    let w : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ 0
    let u : Fin 1 → ℂ := fun _ ↦ 0
    let rhoStar : Fin 1 → ℝ := wmmseOptRho h sigmaSq w
    let rhoAlt : Fin 1 → ℝ := fun _ ↦ Real.exp 2
    (∀ k, 0 < rhoStar k) ∧
      (∀ k, 0 < rhoAlt k) ∧
      wmmseObjPrinted h sigmaSq w u rhoAlt < wmmseObjPrinted h sigmaSq w u rhoStar := by
  intro h sigmaSq w u rhoStar rhoAlt
  have hrhoStar_val : rhoStar 0 = 1 := by
    have h1 := (wmmseOptRho_eq_one_add_sinr h (fun _ ↦ zero_lt_one) w 0).1
    change wmmseOptRho h (fun _ ↦ 1) w 0 = 1
    rw [h1, userSinr_def]
    dsimp [w]
    simp
  have hrhoStar_pos : ∀ k : Fin 1, 0 < rhoStar k := by
    intro k
    fin_cases k
    change 0 < rhoStar 0
    rw [hrhoStar_val]
    norm_num
  have hrhoAlt_pos : ∀ k : Fin 1, 0 < rhoAlt k := fun _ ↦ Real.exp_pos 2
  have hval_star : wmmseObjPrinted h sigmaSq w u rhoStar = 0 := by
    dsimp [wmmseObjPrinted, w, u]
    simp [hrhoStar_val]
  have hval_alt : wmmseObjPrinted h sigmaSq w u rhoAlt = -2 := by
    dsimp [wmmseObjPrinted, w, u, rhoAlt]
    simp [Real.log_exp]
  refine ⟨hrhoStar_pos, hrhoAlt_pos, ?_⟩
  rw [hval_alt, hval_star]
  norm_num

/-! ### Counterexample 2: Section III-B gradient with complex $u_k$ (`CL2024_FA.tex:315-320`) -/

/-- Literal printed gradient formula from `CL2024_FA.tex:317-318`, which retains only
$-2\mathscr{R}\{\rho_k u_k^* \delta_k\} \frac{\partial h_{k,k}}{\partial t_m}$ and drops the
imaginary-part derivative term $+2\rho_k \mathscr{I}\{u_k^* \delta_k^*\}
\frac{\partial \tilde{h}_{k,k}}{\partial t_m}$. -/
@[expose] noncomputable def epgGradWmmsePrinted {M K : ℕ} (lam : ℝ) (thetaU : Fin K → ℝ)
    (delta : Fin K → ℝ) (w : Fin K → EuclideanSpace ℂ (Fin M))
    (u : Fin K → ℂ) (rho : Fin K → ℝ) (t : Fin M → ℝ) (m : Fin M) : ℝ :=
  ∑ k : Fin K,
    let vk := wavenumber lam (thetaU k)
    let g := steeringCosVec vk t
    let q := steeringSinVec vk t
    let df_sum := ∑ i : Fin K,
      let C := beamRealSymMat (w i)
      let D := beamRealSkewMat (w i)
      2 * vk * (g m * ((C *ᵥ q) m - (D *ᵥ g) m) - q m * ((C *ᵥ g) m + (D *ᵥ q) m))
    let dh_re := vk * (Real.cos (vk * t m) * (w k m).im - Real.sin (vk * t m) * (w k m).re)
    rho k * Complex.normSq (u k) * delta k ^ 2 * df_sum -
      2 * (((rho k : ℝ) : ℂ) * star (u k) * ((delta k : ℝ) : ℂ)).re * dh_re

/-- Counterexample to the printed gradient formula (`CL2024_FA.tex:315-320`): for $M = 2, K = 1$,
$\lambda = 1$, $\theta_1 = 0$ ($v_1 = 2\pi$), real propagation gain $\delta_1 = 1$, $\rho_1 = 1$,
complex equalizer $u_1 = j \in \mathbb{C}$, $\mathbf{t} = \mathbf{0}$, and
$\mathbf{w}_1 = [1, 0]^{\mathrm{T}}$, the true $0$-th partial derivative of `wmmseQuadPart` is
$4\pi$, whereas `epgGradWmmsePrinted` evaluates to $0$. -/
theorem epgGradWmmsePrinted_counterexample :
    let thetaU : Fin 1 → ℝ := fun _ ↦ 0
    let deltaR : Fin 1 → ℝ := fun _ ↦ 1
    let deltaC : Fin 1 → ℂ := fun _ ↦ 1
    let w : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
      fun _ ↦ (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0]
    let u : Fin 1 → ℂ := fun _ ↦ Complex.I
    let rho : Fin 1 → ℝ := fun _ ↦ 1
    let t : Fin 2 → ℝ := fun _ ↦ 0
    HasDerivAt (fun s : ℝ ↦ wmmseQuadPart 1 thetaU deltaC w u rho (Function.update t 0 s))
        (4 * Real.pi) (t 0) ∧
      epgGradWmmsePrinted 1 thetaU deltaR w u rho t 0 = 0 ∧
      epgGradWmmsePrinted 1 thetaU deltaR w u rho t 0 ≠
        epgGradWmmse 1 thetaU deltaC w u rho t 0 := by
  intro thetaU deltaR deltaC w u rho t
  have hderiv := hasDerivAt_wmmseQuadPart_coord 1 thetaU deltaC w u rho t 0
  have htrue : epgGradWmmse 1 thetaU deltaC w u rho t 0 = 4 * Real.pi := by
    rw [epgGradWmmse_def]
    dsimp [thetaU, deltaC, w, u, rho, t, dotProduct, Matrix.mulVec]
    simp only [wavenumber_def, steeringCosVec_apply, steeringSinVec_apply,
      beamRealSymMat_apply, beamRealSkewMat_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      Real.cos_zero, mul_one, mul_zero, Real.sin_zero, Complex.normSq_I, Complex.conj_I,
      map_one, Complex.neg_im, Complex.I_im, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im]
    ring
  have hprinted : epgGradWmmsePrinted 1 thetaU deltaR w u rho t 0 = 0 := by
    dsimp [epgGradWmmsePrinted, thetaU, deltaR, w, u, rho, t, dotProduct, Matrix.mulVec]
    simp only [wavenumber_def, steeringCosVec_apply, steeringSinVec_apply,
      beamRealSymMat_apply, beamRealSkewMat_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      Real.cos_zero, mul_one, mul_zero, Real.sin_zero, Complex.normSq_I, Complex.conj_I,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im]
    ring
  rw [htrue] at hderiv
  refine ⟨hderiv, hprinted, ?_⟩
  rw [htrue, hprinted]
  intro h0
  have hpi : Real.pi = 0 := by linarith
  exact Real.pi_ne_zero hpi

/-! ### Joint intended-domain feasibility on the Section IV simulation setup -/

/-- Joint satisfiability of all primal constraints ($\mathcal{C}_{\mathsf{BS}}, \mathcal{C}_t,
\mathcal{C}_{\mathsf{FR}}, \mathcal{C}_{\mathsf{AC}}$) and block-descent preconditions on the
Section IV simulation parameters (`CL2024_FA.tex:424-429`): $M = 8$ antennas, $K = 2$ users,
wavelength $\lambda = 0.01\text{ m}$, minimum spacing $D_0 = \lambda/2$, aperture $D = 10\lambda$,
target AOD $\theta = \pi/3$ ($60^\circ$), power budget $P_{\max} = 1\text{ W}$ ($30\text{ dBm}$),
and probing threshold $P_t = 6\text{ W}$. -/
theorem simulation_joint_feasibility :
    let lam : ℝ := 1 / 100
    let D0 : ℝ := lam / 2
    let D : ℝ := 10 * lam
    let theta : ℝ := Real.pi / 3
    let P_max : ℝ := 1
    let P_t : ℝ := 6
    let tSim : Fin 8 → ℝ := uniformApv 8 D0
    let wSim : Fin 2 → EuclideanSpace ℂ (Fin 8) :=
      fun k ↦ if k = 0 then ((1 / Real.sqrt 8 : ℝ) : ℂ) • steeringVec lam theta tSim else 0
    tSim ∈ apvFeasibleSet D D0 ∧
      wSim ∈ bsPowerSet P_max ∧
      wSim ∈ probingSet lam theta P_t tSim ∧
      0 < probingEnergy (steeringVec lam theta tSim) wSim := by
  intro lam D0 D theta P_max P_t tSim wSim
  have hD0 : 0 ≤ D0 := by dsimp [D0, lam]; norm_num
  have ht_feas : tSim ∈ apvFeasibleSet D D0 := by
    refine ⟨fun m ↦ ?_, fun m hm ↦ ?_⟩
    · change 0 ≤ uniformApv 8 D0 m ∧ uniformApv 8 D0 m ≤ D
      rw [uniformApv_apply]
      refine ⟨mul_nonneg (Nat.cast_nonneg _) hD0, ?_⟩
      have hm_le : ((m : ℕ) : ℝ) ≤ 7 := Nat.cast_le.mpr (Nat.le_sub_one_of_lt m.2)
      dsimp only [D0, D, lam]
      nlinarith
    · change D0 ≤ uniformApv 8 D0 m - uniformApv 8 D0 ⟨(m : ℕ) - 1, by omega⟩
      rw [uniformApv_apply, uniformApv_apply]
      dsimp only [D0, lam]
      have hcast : ((m : ℕ) : ℝ) = (((m : ℕ) - 1 : ℕ) : ℝ) + 1 := by
        have : (m : ℕ) = ((m : ℕ) - 1) + 1 := by omega
        exact_mod_cast this
      rw [hcast]
      linarith
  have hnorm_a : ‖steeringVec lam theta tSim‖ ^ 2 = 8 := by
    simpa using normSq_steeringVec (M := 8) lam theta tSim
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt8_sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hw0_norm : ‖wSim 0‖ ^ 2 = 1 := by
    change ‖((1 / Real.sqrt 8 : ℝ) : ℂ) • steeringVec lam theta tSim‖ ^ 2 = 1
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hsqrt8_pos), div_pow, one_pow, hsqrt8_sq, hnorm_a]
    norm_num
  have hw1_norm : ‖wSim 1‖ ^ 2 = 0 := by
    change ‖(0 : EuclideanSpace ℂ (Fin 8))‖ ^ 2 = 0
    simp
  have hw_bs : wSim ∈ bsPowerSet P_max := by
    rw [mem_bsPowerSet_iff, Fin.sum_univ_two, hw0_norm, hw1_norm]
    dsimp [P_max]
    norm_num
  have hinner0 : inner ℂ (steeringVec lam theta tSim) (wSim 0) = ((Real.sqrt 8 : ℝ) : ℂ) := by
    change inner ℂ (steeringVec lam theta tSim)
        (((1 / Real.sqrt 8 : ℝ) : ℂ) • steeringVec lam theta tSim) = ((Real.sqrt 8 : ℝ) : ℂ)
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← map_pow, hnorm_a]
    simp only [map_ofNat]
    push_cast
    have hsq8C : ((Real.sqrt 8 : ℝ) : ℂ) ^ 2 = (8 : ℂ) := by exact_mod_cast hsqrt8_sq
    have hne : ((Real.sqrt 8 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hsqrt8_pos
    calc ((1 / ((Real.sqrt 8 : ℝ) : ℂ)) * (8 : ℂ))
        = (1 / ((Real.sqrt 8 : ℝ) : ℂ)) * ((Real.sqrt 8 : ℝ) : ℂ) ^ 2 := by rw [hsq8C]
      _ = ((Real.sqrt 8 : ℝ) : ℂ) := by field_simp [hne]
  have hprobe_eq : probingPower lam theta tSim wSim = 8 := by
    rw [probingPower_eq_sum_normSq, Fin.sum_univ_two, hinner0]
    have h1 : inner ℂ (steeringVec lam theta tSim) (wSim 1) = 0 := by
      change inner ℂ (steeringVec lam theta tSim) (0 : EuclideanSpace ℂ (Fin 8)) = 0
      exact inner_zero_right _
    rw [h1]
    simp [Complex.norm_real, Real.norm_eq_abs, sq_abs, hsqrt8_sq]
  have hw_probe : wSim ∈ probingSet lam theta P_t tSim := by
    rw [mem_probingSet_iff, hprobe_eq]
    dsimp [P_t]
    norm_num
  have hS_pos : 0 < probingEnergy (steeringVec lam theta tSim) wSim := by
    have hsame : probingEnergy (steeringVec lam theta tSim) wSim =
        probingPower lam theta tSim wSim :=
      (probingPower_eq_sum_normSq lam theta tSim wSim).symm
    rw [hsame, hprobe_eq]
    norm_num
  exact ⟨ht_feas, hw_bs, hw_probe, hS_pos⟩

/-! ### Section III-C computational complexity combination (`CL2024_FA.tex:366-371`) -/

/-- Exact complexity combination bound from Section III-C (`CL2024_FA.tex:368-370`):
for all $M \ge 1$ and $K \ge 1$, the sum of the per-iteration block costs
$\mathcal{O}(M^2 K) + \mathcal{O}(M^3 + M^2 K) + \mathcal{O}(M^{4.5} + M^3 K)$ is bounded above
by $2\left(M^{4.5} + M^2(MK + M + K)\right)$. -/
theorem bsum_iteration_complexity_bound {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) :
    let m : ℝ := (M : ℝ)
    let k : ℝ := (K : ℝ)
    (m ^ 2 * k) + (m ^ 3 + m ^ 2 * k) + (m ^ (9 / 2 : ℝ) + m ^ 3 * k) ≤
      2 * (m ^ (9 / 2 : ℝ) + m ^ 2 * (m * k + m + k)) := by
  intro m k
  have hm : 1 ≤ m := Nat.one_le_cast.mpr hM
  have hk : 1 ≤ k := Nat.one_le_cast.mpr hK
  have hm_nonneg : 0 ≤ m := by linarith
  have hk_nonneg : 0 ≤ k := by linarith
  have hrpow_nonneg : 0 ≤ m ^ (9 / 2 : ℝ) := Real.rpow_nonneg hm_nonneg _
  have hm2_nonneg : 0 ≤ m ^ 2 := sq_nonneg m
  have hm3_nonneg : 0 ≤ m ^ 3 := by positivity
  nlinarith [mul_nonneg hm2_nonneg hk_nonneg, mul_nonneg hm3_nonneg hk_nonneg]

end Papers.arxiv_2405_06516
