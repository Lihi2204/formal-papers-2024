module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_02628.NashMoserScales

/-!
# Nash–Moser Inductive Iteration Step (`Lemma 4.1`, Step 2)

This module formalizes Step 2 (Iteration) of `Lemma 4.1` from
`arXiv:2401.02628v3` (`main.tex`, Section 4.1, lines 833–965):

1. Step radius constants `stepRadiusConst` ($\Theta_1 = 4 K_0 (\alpha C_{\mathrm{nl}} + \|f\|)$),
   `stepBallRadius` ($\eta_{n+1} = \delta^{\min\{2p-1, 1-p\}} \Theta_1 N_0^{12} e^{-(3/2)^{n+1}}$),
   and uniform $n$-independent smallness threshold `stepSmallConst`.
2. Taylor remainder `stepTaylorRemainder` ($R_n$), high-frequency Galerkin tail remainder
   `stepProjRemainder` ($r_n$), and exact residual linearization identity
   `galerkinBeamResidual_add_eq` around $v_n \in H_{N_n}(\rho_n, s)$ (`main.tex` lines 846–852).
3. Step contraction mapping $\mathcal{U}_{n+1}(h) = -\mathcal{L}_{N_{n+1}}^{-1}(\varepsilon,
   \omega, v_n)(R_n(h) + r_n)$ on $\overline{B}(0, \eta_{n+1}) \subset H_{N_{n+1}}(\rho_{n+1}, s)$
   (`stepContractionMap`, `mapsTo_stepContractionMap`, `contractingWith_stepContractionMap`,
   `exists_nextGalerkinSol`, `main.tex` lines 867–964).

## Main declarations

- `stepRadiusConst`, `stepBallRadius`, `stepSmallConst`, `step_small_bounds`
- `stepTaylorRemainder`, `stepProjRemainder`, `galerkinBeamResidual_add_eq`
- `stepContractionMap`, `mapsTo_stepContractionMap`, `contractingWith_stepContractionMap`,
  `exists_nextGalerkinSol`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`, Section 4.1, lines 833–965):
- Lines 846–852 ($R_n$, $r_n$, linearization of `\eqref{Pn+1}`): `stepTaylorRemainder`,
  `stepProjRemainder`, `galerkinBeamResidual_add_eq`.
- Lines 867–964 (`\mathcal{U}_{n+1}` contraction and `\eqref{eta_n+1}`): `stepContractionMap`,
  `mapsTo_stepContractionMap`, `contractingWith_stepContractionMap`, `exists_nextGalerkinSol`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics Filter Topology
open scoped ENNReal NNReal

/-! ### Step 2: Iterative step contraction $\mathcal{U}_{n+1}$ -/

section IterationStep

/-- Iterative step radius constant
$\Theta_1 = 4 K_0(\lambda,\mu) (\alpha C_{\mathrm{nl}}(\nu, d, s, \lambda) + \|f\|_{\rho_0, s})$
(`main.tex` lines 916–938). -/
noncomputable def stepRadiusConst {ν d : ℕ} {ρ₀ s : ℝ} (lam mu α : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) : ℝ :=
  4 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam + ‖f‖)

lemma stepRadiusConst_def {ν d : ℕ} {ρ₀ s : ℝ} (lam mu α : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    stepRadiusConst lam mu α f =
      4 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam + ‖f‖) := by rfl

theorem stepRadiusConst_pos {ν d : ℕ} {ρ₀ s lam mu α : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (f : BeamZeroMeanSpace ν d ρ₀ s) :
    0 < stepRadiusConst lam mu α f := by
  rw [stepRadiusConst_def]
  exact mul_pos (mul_pos (by norm_num) (beamDiagInvConst_pos hlam hmu))
    (add_pos_of_pos_of_nonneg (mul_pos hα (beamNonlinConst_pos d hs lam)) (norm_nonneg f))

/-- Step contraction ball radius
$\eta_{n+1} = \delta^{\min\{2p-1, 1-p\}} \Theta_1 N_0^{12} \exp(-(3/2)^{n+1})$
(`main.tex` lines 884–885). -/
noncomputable def stepBallRadius {ν d : ℕ} {ρ₀ s : ℝ} (lam mu α p δ N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) (n : ℕ) : ℝ :=
  δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12 *
    Real.exp (-(3 / 2 : ℝ) ^ (n + 1))

lemma stepBallRadius_def {ν d : ℕ} {ρ₀ s : ℝ} (lam mu α p δ N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) (n : ℕ) :
    stepBallRadius lam mu α p δ N₀ f n =
      δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12 *
        Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by rfl

theorem stepBallRadius_pos {ν d : ℕ} {ρ₀ s lam mu α p δ N₀ : ℝ} (hs : (ν : ℝ) / 2 < s)
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α) (hδ : 0 < δ) (hN₀ : 1 ≤ N₀)
    (f : BeamZeroMeanSpace ν d ρ₀ s) (n : ℕ) :
    0 < stepBallRadius lam mu α p δ N₀ f n := by
  rw [stepBallRadius_def]
  exact mul_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hδ _) (stepRadiusConst_pos hs hlam hmu hα f))
      (pow_pos (zero_lt_one.trans_le hN₀) 12))
    (Real.exp_pos _)

/-- Unified smallness threshold constant for Step 2 (iteration), independent of
$\delta$, $n$, and $\varepsilon$. -/
noncomputable def stepSmallConst (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) : ℝ :=
  let C_nl := α * beamNonlinConst ν d s lam
  let K₀ := beamDiagInvConst lam mu
  let S₄ := galerkinChiDecaySup N₀ 4
  let S₈ := galerkinChiDecaySup N₀ 8
  max 1
    (max (2 * truncPerturbConst ν d s lam mu α)
      (max (16 * stepRadiusConst lam mu α f * N₀ ^ 12 * S₄)
        (max (11264 * K₀ * C_nl * stepRadiusConst lam mu α f * N₀ ^ 12 * S₈)
          (initRadiusConst lam mu α f * N₀ ^ 16 +
            16 * stepRadiusConst lam mu α f * N₀ ^ 12 * S₄))))

lemma stepSmallConst_def (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) :
    stepSmallConst ν d lam mu α N₀ f =
      max 1
        (max (2 * truncPerturbConst ν d s lam mu α)
          (max (16 * stepRadiusConst lam mu α f * N₀ ^ 12 * galerkinChiDecaySup N₀ 4)
            (max (11264 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
                stepRadiusConst lam mu α f * N₀ ^ 12 * galerkinChiDecaySup N₀ 8)
              (initRadiusConst lam mu α f * N₀ ^ 16 +
                16 * stepRadiusConst lam mu α f * N₀ ^ 12 * galerkinChiDecaySup N₀ 4)))) := by
  rfl

lemma one_le_stepSmallConst (ν d : ℕ) {ρ₀ s : ℝ} (lam mu α N₀ : ℝ)
    (f : BeamZeroMeanSpace ν d ρ₀ s) : 1 ≤ stepSmallConst ν d lam mu α N₀ f :=
  le_max_left _ _

/-- Quadratic-cubic Taylor remainder
$R_n(h) = \varepsilon^{2p} \alpha \mathcal{P}_{N_{n+1}}(F(v_n + h) - F(v_n) -
\mathrm{D}F(v_n)[h]) \in H_{N_{n+1}}(\rho_{n+1}, s)$ (`main.tex` line 851). -/
noncomputable def stepTaylorRemainder {ν d : ℕ} {ρ' s : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (v_n : BeamZeroMeanSpace ν d ρ' (s + 4)) (N_next : ℝ)
    (h : galerkinSubspace ν d ρ' s N_next) : galerkinSubspace ν d ρ' s N_next :=
  let h₄ := galerkinUpgradeSubspace ν d ρ' s 4 N_next (by norm_num) h
  (ε ^ (2 * p) * α) •
    galerkinProjSubspace ν d ρ' s N_next
      (beamNonlin hρ' hs lam ω (v_n + h₄) - beamNonlin hρ' hs lam ω v_n -
        beamNonlinDeriv hρ' hs lam ω v_n h₄)

lemma stepTaylorRemainder_def {ν d : ℕ} {ρ' s : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (v_n : BeamZeroMeanSpace ν d ρ' (s + 4)) (N_next : ℝ)
    (h : galerkinSubspace ν d ρ' s N_next) :
    stepTaylorRemainder hρ' hs lam α p ε ω v_n N_next h =
      (ε ^ (2 * p) * α) •
        galerkinProjSubspace ν d ρ' s N_next
          (beamNonlin hρ' hs lam ω
              (v_n + galerkinUpgradeSubspace ν d ρ' s 4 N_next (by norm_num) h) -
            beamNonlin hρ' hs lam ω v_n -
            beamNonlinDeriv hρ' hs lam ω v_n
              (galerkinUpgradeSubspace ν d ρ' s 4 N_next (by norm_num) h)) := by rfl

@[simp, grind =]
lemma coe_stepTaylorRemainder {ν d : ℕ} {ρ' s : ℝ} (hρ' : 0 ≤ ρ')
    (hs : (ν : ℝ) / 2 < s) (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν))
    (v_n : BeamZeroMeanSpace ν d ρ' (s + 4)) (N_next : ℝ)
    (h : galerkinSubspace ν d ρ' s N_next) :
    (stepTaylorRemainder hρ' hs lam α p ε ω v_n N_next h : BeamZeroMeanSpace ν d ρ' s) =
      (ε ^ (2 * p) * α) •
        galerkinProj ν d ρ' s N_next
          (beamNonlin hρ' hs lam ω
              (v_n + galerkinUpgradeSubspace ν d ρ' s 4 N_next (by norm_num) h) -
            beamNonlin hρ' hs lam ω v_n -
            beamNonlinDeriv hρ' hs lam ω v_n
              (galerkinUpgradeSubspace ν d ρ' s 4 N_next (by norm_num) h)) := by
  simp [stepTaylorRemainder_def]

/-- High-frequency Galerkin truncation remainder
$r_n = \varepsilon^{2p} \alpha \mathcal{P}_{N_{n+1}} \mathcal{P}_{N_n}^\perp F(v_n) -
\varepsilon^{2-p} \mathcal{P}_{N_{n+1}} \mathcal{P}_{N_n}^\perp f \in
H_{N_{n+1}}(\rho_{n+1}, s)$ (`main.tex` line 851). -/
noncomputable def stepProjRemainder {ν d : ℕ} {ρ_n ρ_next s : ℝ} (hρ_n : 0 ≤ ρ_n)
    (_hρ_next : 0 ≤ ρ_next) (hρ_le : ρ_next ≤ ρ_n) (hs : (ν : ℝ) / 2 < s)
    (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ_n s)
    (v_n : BeamZeroMeanSpace ν d ρ_n (s + 4)) (N_n N_next : ℝ) :
    galerkinSubspace ν d ρ_next s N_next :=
  (ε ^ (2 * p) * α) •
      galerkinProjSubspace ν d ρ_next s N_next
        (inclusionZeroMean hρ_le (le_refl s)
          (galerkinOrthProj ν d ρ_n s N_n (beamNonlin hρ_n hs lam ω v_n))) -
    (ε ^ (2 - p)) •
      galerkinProjSubspace ν d ρ_next s N_next
        (inclusionZeroMean hρ_le (le_refl s) (galerkinOrthProj ν d ρ_n s N_n f))

lemma stepProjRemainder_def {ν d : ℕ} {ρ_n ρ_next s : ℝ} (hρ_n : 0 ≤ ρ_n)
    (hρ_next : 0 ≤ ρ_next) (hρ_le : ρ_next ≤ ρ_n) (hs : (ν : ℝ) / 2 < s)
    (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ_n s)
    (v_n : BeamZeroMeanSpace ν d ρ_n (s + 4)) (N_n N_next : ℝ) :
    stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f v_n N_n N_next =
      (ε ^ (2 * p) * α) •
          galerkinProjSubspace ν d ρ_next s N_next
            (inclusionZeroMean hρ_le (le_refl s)
              (galerkinOrthProj ν d ρ_n s N_n (beamNonlin hρ_n hs lam ω v_n))) -
        (ε ^ (2 - p)) •
          galerkinProjSubspace ν d ρ_next s N_next
            (inclusionZeroMean hρ_le (le_refl s) (galerkinOrthProj ν d ρ_n s N_n f)) := by rfl

@[simp, grind =]
lemma coe_stepProjRemainder {ν d : ℕ} {ρ_n ρ_next s : ℝ} (hρ_n : 0 ≤ ρ_n)
    (hρ_next : 0 ≤ ρ_next) (hρ_le : ρ_next ≤ ρ_n) (hs : (ν : ℝ) / 2 < s)
    (lam α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ_n s)
    (v_n : BeamZeroMeanSpace ν d ρ_n (s + 4)) (N_n N_next : ℝ) :
    (stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f v_n N_n N_next :
        BeamZeroMeanSpace ν d ρ_next s) =
      (ε ^ (2 * p) * α) •
          galerkinProj ν d ρ_next s N_next
            (inclusionZeroMean hρ_le (le_refl s)
              (galerkinOrthProj ν d ρ_n s N_n (beamNonlin hρ_n hs lam ω v_n))) -
        (ε ^ (2 - p)) •
          galerkinProj ν d ρ_next s N_next
            (inclusionZeroMean hρ_le (le_refl s) (galerkinOrthProj ν d ρ_n s N_n f)) := by
  simp [stepProjRemainder_def]

private lemma coeff_galerkinProj_inclusion_split {ν d : ℕ} {ρ_n ρ_next s N_n N_next : ℝ}
    (hρ_le : ρ_next ≤ ρ_n) (hN : N_n ≤ N_next) (u : BeamZeroMeanSpace ν d ρ_n s)
    (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    (galerkinProj ν d ρ_next s N_next (inclusionZeroMean hρ_le (le_refl s) u)).coeff (k, j) =
      (galerkinProj ν d ρ_n s N_n u).coeff (k, j) +
        (galerkinProj ν d ρ_next s N_next
          (inclusionZeroMean hρ_le (le_refl s) (galerkinOrthProj ν d ρ_n s N_n u))).coeff
          (k, j) := by
  simp only [coeff_galerkinProj, coeff_inclusionZeroMean, coeff_galerkinOrthProj]
  by_cases h1 : spatiotemporalBracket k j ≤ N_n
  · have h2 : spatiotemporalBracket k j ≤ N_next := h1.trans hN
    simp [h1, h2, not_lt.mpr h1]
  · by_cases h2 : spatiotemporalBracket k j ≤ N_next
    · simp [h1, h2, not_le.mp h1]
    · simp [h1, h2]

/-- Exact Newton–Nash–Moser residual linearization identity (`main.tex` line 847):
if $v_n \in H_{N_n}(\rho_n, s)$ solves $(\mathcal{P}_n)$ and $v_{\mathrm{low}}$ is its restriction
to $H_{N_{n+1}}(\rho_{n+1}, s)$, then for every $h \in H_{N_{n+1}}(\rho_{n+1}, s)$,
$\mathcal{P}_{N_{n+1}} \mathcal{F}(\varepsilon, \omega, v_{\mathrm{low}} + h) =
\mathcal{L}_{N_{n+1}}(\varepsilon, \omega, v_n) h + R_n(h) + r_n$. -/
theorem galerkinBeamResidual_add_eq {ν d : ℕ} {ρ_n ρ_next s : ℝ} (hρ_n : 0 ≤ ρ_n)
    (hρ_next : 0 ≤ ρ_next) (hρ_le : ρ_next ≤ ρ_n) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ_n s)
    {N_n N_next : ℝ} (hN : N_n ≤ N_next)
    (v_n : galerkinSubspace ν d ρ_n s N_n)
    (hv_sol : galerkinBeamResidual hρ_n hs lam mu α p ε ω f N_n v_n = 0)
    (h : galerkinSubspace ν d ρ_next s N_next) :
    let v_low : galerkinSubspace ν d ρ_next s N_next :=
      ⟨inclusionZeroMean hρ_le (le_refl s) v_n.1,
        (fun k j hgt ↦ by
          rw [coeff_inclusionZeroMean]
          exact (mem_galerkinSubspace_iff.mp v_n.2) k j (hN.trans_lt hgt))⟩
    let v_hi_n : BeamZeroMeanSpace ν d ρ_n (s + 4) :=
      galerkinUpgrade (ρ' := ρ_n) (s' := s + 4) v_n.1 (mem_galerkinSubspace_iff.mp v_n.2)
    let v_hi : BeamZeroMeanSpace ν d ρ_next (s + 4) :=
      inclusionZeroMean hρ_le (le_refl (s + 4)) v_hi_n
    galerkinBeamResidual hρ_next hs lam mu α p ε ω
        (inclusionZeroMean hρ_le (le_refl s) f) N_next (v_low + h) =
      truncLinearizedOp hρ_next hs lam mu α p ε ω v_hi N_next h +
        stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next h +
        stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f v_hi_n N_n N_next := by
  intro v_low v_hi_n v_hi
  ext ⟨k, j⟩
  have hv_sol_c :
      (constBeamOp lam mu ε ω v_hi_n).coeff (k, j) +
        ((ε ^ (2 * p) * α : ℝ) : ℂ) *
          (galerkinProj ν d ρ_n s N_n (beamNonlin hρ_n hs lam ω v_hi_n)).coeff (k, j) -
        ((ε ^ (2 - p) : ℝ) : ℂ) * (galerkinProj ν d ρ_n s N_n f).coeff (k, j) = 0 := by
    have h0 := congr_arg (fun z : galerkinSubspace ν d ρ_n s N_n ↦ z.1.coeff (k, j)) hv_sol
    simpa [coe_galerkinBeamResidual, galerkinUpgradeSubspace_apply] using h0
  let h₄ := galerkinUpgrade (ρ' := ρ_next) (s' := s + 4) h.1 h.2
  have hup_add :
      galerkinUpgrade (ρ' := ρ_next) (s' := s + 4) (v_low + h).1 (v_low + h).2 =
        v_hi + h₄ := by
    ext q
    rfl
  have hL_add :
      (constBeamOp lam mu ε ω (v_hi + h₄)).coeff (k, j) =
        (constBeamOp lam mu ε ω v_hi_n).coeff (k, j) +
          (constBeamOp lam mu ε ω h₄).coeff (k, j) := by
    simp only [map_add, BeamZeroMeanSpace.coeff_add, coeff_constBeamOp, coeff_inclusionZeroMean,
      v_hi]
  have hF_split :
      (galerkinProj ν d ρ_next s N_next (beamNonlin hρ_next hs lam ω (v_hi + h₄))).coeff (k, j) =
        (galerkinProj ν d ρ_next s N_next
            (inclusionZeroMean hρ_le (le_refl s) (beamNonlin hρ_n hs lam ω v_hi_n))).coeff
            (k, j) +
          (galerkinProj ν d ρ_next s N_next (beamNonlinDeriv hρ_next hs lam ω v_hi h₄)).coeff
            (k, j) +
          (galerkinProj ν d ρ_next s N_next
            (beamNonlin hρ_next hs lam ω (v_hi + h₄) - beamNonlin hρ_next hs lam ω v_hi -
              beamNonlinDeriv hρ_next hs lam ω v_hi h₄)).coeff (k, j) := by
    have h0 :
        beamNonlin hρ_next hs lam ω (v_hi + h₄) =
          beamNonlin hρ_next hs lam ω v_hi + beamNonlinDeriv hρ_next hs lam ω v_hi h₄ +
            (beamNonlin hρ_next hs lam ω (v_hi + h₄) - beamNonlin hρ_next hs lam ω v_hi -
              beamNonlinDeriv hρ_next hs lam ω v_hi h₄) := by
      abel
    have hincl :
        beamNonlin hρ_next hs lam ω v_hi =
          inclusionZeroMean hρ_le (le_refl s) (beamNonlin hρ_n hs lam ω v_hi_n) :=
      (beamNonlin_inclusion hρ_n hρ_next hρ_le hs hs (le_refl s) lam ω v_hi_n).symm
    have h1 := congrArg (fun z ↦ (galerkinProj ν d ρ_next s N_next z).coeff (k, j)) h0
    rw [map_add, map_add, BeamZeroMeanSpace.coeff_add, BeamZeroMeanSpace.coeff_add] at h1
    exact h1.trans (congrArg (fun x ↦ x + _ + _)
      (congrArg (fun z ↦ (galerkinProj ν d ρ_next s N_next z).coeff (k, j)) hincl))
  have hF_proj_v := coeff_galerkinProj_inclusion_split hρ_le hN
    (beamNonlin hρ_n hs lam ω v_hi_n) k j
  have hf_proj := coeff_galerkinProj_inclusion_split hρ_le hN f k j
  rw [coe_galerkinBeamResidual, hup_add, Submodule.coe_add, Submodule.coe_add,
    truncLinearizedOp_apply, coe_stepTaylorRemainder, coe_stepProjRemainder]
  simp only [galerkinUpgradeSubspace_apply, BeamZeroMeanSpace.coeff_sub,
    BeamZeroMeanSpace.coeff_add, BeamZeroMeanSpace.coeff_smul]
  rw [hL_add, hF_split, hF_proj_v, hf_proj]
  linear_combination hv_sol_c

/-- Step contraction map
$\mathcal{U}_{n+1}(h) = -\mathcal{L}_{N_{n+1}}^{-1}(\varepsilon, \omega, v_n)(R_n(h) + r_n)$
on $H_{N_{n+1}}(\rho_{n+1}, s)$ (`main.tex` lines 872–875). -/
noncomputable def stepContractionMap {ν d : ℕ} {ρ_n ρ_next s δ : ℝ} (hρ_n : 0 ≤ ρ_n)
    (hρ_next : 0 ≤ ρ_next) (hρ_le : ρ_next ≤ ρ_n) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε ∈ dampingInterval δ)
    (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ_n s)
    (v_n : BeamZeroMeanSpace ν d ρ_n (s + 4)) (N_n N_next : ℝ)
    (h : galerkinSubspace ν d ρ_next s N_next) : galerkinSubspace ν d ρ_next s N_next :=
  let v_hi : BeamZeroMeanSpace ν d ρ_next (s + 4) :=
    inclusionZeroMean hρ_le (le_refl (s + 4)) v_n;
  -(invTruncLinearizedOp hρ_next hs lam mu α p ε ω hlam hmu hδ (hδ1.trans (by norm_num)) hε
      v_hi N_next
      (stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next h +
        stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f v_n N_n N_next))

lemma stepContractionMap_def {ν d : ℕ} {ρ_n ρ_next s δ : ℝ} (hρ_n : 0 ≤ ρ_n)
    (hρ_next : 0 ≤ ρ_next) (hρ_le : ρ_next ≤ ρ_n) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : ε ∈ dampingInterval δ)
    (ω : EuclideanSpace ℝ (Fin ν)) (f : BeamZeroMeanSpace ν d ρ_n s)
    (v_n : BeamZeroMeanSpace ν d ρ_n (s + 4)) (N_n N_next : ℝ)
    (h : galerkinSubspace ν d ρ_next s N_next) :
    stepContractionMap hρ_n hρ_next hρ_le hs lam mu α p ε hlam hmu hδ hδ1 hε ω f v_n N_n
        N_next h =
      -(invTruncLinearizedOp hρ_next hs lam mu α p ε ω hlam hmu hδ (hδ1.trans (by norm_num)) hε
          (inclusionZeroMean hρ_le (le_refl (s + 4)) v_n) N_next
          (stepTaylorRemainder hρ_next hs lam α p ε ω
              (inclusionZeroMean hρ_le (le_refl (s + 4)) v_n) N_next h +
            stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f v_n N_n N_next)) := by rfl

/-- Quantitative consequences of `δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ≤ 1`. -/
lemma step_small_bounds {ν d : ℕ} {ρ₀ s lam mu α p δ N₀ : ℝ}
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN₀ : 1 ≤ N₀)
    (f : BeamZeroMeanSpace ν d ρ₀ s)
    (hstep : δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1) (n : ℕ) :
    (truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) ≤ 1 / 2) ∧
      (galerkinScale N₀ (n + 1) ^ 4 * stepBallRadius lam mu α p δ N₀ f n ≤ 1) ∧
      (galerkinScale N₀ (n + 1) ^ 2 * stepBallRadius lam mu α p δ N₀ f n ≤ 1) ∧
      (stepBallRadius lam mu α p δ N₀ f n ≤ 1) ∧
      (4 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
        δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
        stepBallRadius lam mu α p δ N₀ f n ≤ 1 / 2) ∧
      (22 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
        δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
        stepBallRadius lam mu α p δ N₀ f n ≤ 1 / 2) ∧
      (δ ^ min (2 * p - 1) (1 - p) * initRadiusConst lam mu α f * N₀ ^ 16 +
        16 * δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12 *
          galerkinChiDecaySup N₀ 4 ≤ 1) := by
  have hK₀ := (beamDiagInvConst_pos hlam hmu).le
  have hCnl := (beamNonlinConst_pos d hs lam).le
  have hΘ₁ := (stepRadiusConst_pos hs hlam hmu hα f).le
  have htr := (truncPerturbConst_pos (d := d) hs hlam hmu hα).le
  have hN₀_nn : 0 ≤ N₀ := zero_le_one.trans hN₀
  have hN_next : 1 ≤ galerkinScale N₀ (n + 1) := one_le_galerkinScale hN₀ (n + 1)
  have hδm_nn : 0 ≤ δ ^ min (2 * p - 1) (1 - p) := Real.rpow_nonneg hδ.le _
  have hδ2p_le_m : δ ^ (2 * p - 1) ≤ δ ^ min (2 * p - 1) (1 - p) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_left _ _)
  have hδ2p_le_one : δ ^ (2 * p - 1) ≤ 1 :=
    Real.rpow_le_one hδ.le hδ1 (by linarith)
  rw [stepSmallConst_def] at hstep
  have h1 : δ ^ min (2 * p - 1) (1 - p) * (2 * truncPerturbConst ν d s lam mu α) ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hδm_nn).trans hstep
  have h2 : δ ^ min (2 * p - 1) (1 - p) *
      (16 * stepRadiusConst lam mu α f * N₀ ^ 12 * galerkinChiDecaySup N₀ 4) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hδm_nn).trans
      hstep
  have h3 : δ ^ min (2 * p - 1) (1 - p) *
      (11264 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
        stepRadiusConst lam mu α f * N₀ ^ 12 * galerkinChiDecaySup N₀ 8) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      hδm_nn).trans hstep
  have h4 : δ ^ min (2 * p - 1) (1 - p) *
      (initRadiusConst lam mu α f * N₀ ^ 16 +
        16 * stepRadiusConst lam mu α f * N₀ ^ 12 * galerkinChiDecaySup N₀ 4) ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      hδm_nn).trans hstep
  have htr_le : truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1) ≤ 1 / 2 := by
    have hmul : 2 * (truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1)) ≤ 1 := by
      calc 2 * (truncPerturbConst ν d s lam mu α * δ ^ (2 * p - 1))
          = δ ^ (2 * p - 1) * (2 * truncPerturbConst ν d s lam mu α) := by ring
        _ ≤ δ ^ min (2 * p - 1) (1 - p) * (2 * truncPerturbConst ν d s lam mu α) :=
            mul_le_mul_of_nonneg_right hδ2p_le_m (mul_nonneg zero_le_two htr)
        _ ≤ 1 := h1
    linarith
  have hN4_eta :
      galerkinScale N₀ (n + 1) ^ 4 * stepBallRadius lam mu α p δ N₀ f n ≤ 1 := by
    have hchi4 := galerkinScale_succ_pow_mul_exp_chi_le hN₀_nn 4 n
    calc galerkinScale N₀ (n + 1) ^ 4 * stepBallRadius lam mu α p δ N₀ f n
        = δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12 *
            (galerkinScale N₀ (n + 1) ^ 4 * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) := by
          rw [stepBallRadius_def]; ring
      _ ≤ δ ^ min (2 * p - 1) (1 - p) * stepRadiusConst lam mu α f * N₀ ^ 12 *
            ((2 : ℝ) ^ 4 * galerkinChiDecaySup N₀ 4) :=
          mul_le_mul_of_nonneg_left hchi4 (by positivity)
      _ = δ ^ min (2 * p - 1) (1 - p) *
            (16 * stepRadiusConst lam mu α f * N₀ ^ 12 * galerkinChiDecaySup N₀ 4) := by ring
      _ ≤ 1 := h2
  have hη_nn : 0 ≤ stepBallRadius lam mu α p δ N₀ f n :=
    (stepBallRadius_pos (p := p) hs hlam hmu hα hδ hN₀ f n).le
  have hN2_eta :
      galerkinScale N₀ (n + 1) ^ 2 * stepBallRadius lam mu α p δ N₀ f n ≤ 1 := by
    have hpow : galerkinScale N₀ (n + 1) ^ 2 ≤ galerkinScale N₀ (n + 1) ^ 4 :=
      pow_le_pow_right₀ hN_next (by norm_num)
    exact (mul_le_mul_of_nonneg_right hpow hη_nn).trans hN4_eta
  have hη_one : stepBallRadius lam mu α p δ N₀ f n ≤ 1 := by
    have h1_le : (1 : ℝ) ≤ galerkinScale N₀ (n + 1) ^ 4 := one_le_pow₀ hN_next
    exact (le_mul_of_one_le_left hη_nn h1_le).trans hN4_eta
  have hlip :
      22 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
        δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
        stepBallRadius lam mu α p δ N₀ f n ≤ 1 / 2 := by
    have hchi8 := galerkinScale_succ_pow_mul_exp_chi_le hN₀_nn 8 n
    have hmul : 2 * (22 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
        δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
        stepBallRadius lam mu α p δ N₀ f n) ≤ 1 := by
      calc 2 * (22 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
              δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
              stepBallRadius lam mu α p δ N₀ f n)
          = 44 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
              δ ^ (2 * p - 1) * δ ^ min (2 * p - 1) (1 - p) *
              stepRadiusConst lam mu α f * N₀ ^ 12 *
              (galerkinScale N₀ (n + 1) ^ 8 * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) := by
            rw [stepBallRadius_def]; ring
        _ ≤ 44 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
              1 * δ ^ min (2 * p - 1) (1 - p) *
              stepRadiusConst lam mu α f * N₀ ^ 12 *
              ((2 : ℝ) ^ 8 * galerkinChiDecaySup N₀ 8) := by
            refine mul_le_mul ?_ hchi8 (by positivity) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hN₀_nn 12)
            refine mul_le_mul_of_nonneg_right ?_ hΘ₁
            refine mul_le_mul_of_nonneg_right ?_ hδm_nn
            exact mul_le_mul_of_nonneg_left hδ2p_le_one
              (mul_nonneg (mul_nonneg (by norm_num) hK₀) (mul_nonneg hα.le hCnl))
        _ = δ ^ min (2 * p - 1) (1 - p) *
              (11264 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
                stepRadiusConst lam mu α f * N₀ ^ 12 * galerkinChiDecaySup N₀ 8) := by ring
        _ ≤ 1 := h3
    linarith
  have hquad :
      4 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
        δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
        stepBallRadius lam mu α p δ N₀ f n ≤ 1 / 2 := by
    have hle :
        4 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
          δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
          stepBallRadius lam mu α p δ N₀ f n ≤
        22 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
          δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
          stepBallRadius lam mu α p δ N₀ f n := by
      have hpos : 0 ≤ beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
          δ ^ (2 * p - 1) * galerkinScale N₀ (n + 1) ^ 8 *
          stepBallRadius lam mu α p δ N₀ f n :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK₀ (mul_nonneg hα.le hCnl))
          (Real.rpow_nonneg hδ.le _)) (pow_nonneg (zero_le_one.trans hN_next) 8)) hη_nn
      linarith
    exact hle.trans hlip
  exact ⟨htr_le, hN4_eta, hN2_eta, hη_one, hquad, hlip, by linarith⟩

private lemma norm_stepTaylorRemainder_le {ν d : ℕ} {ρ_next s lam α p δ ε : ℝ}
    (hρ_next : 0 ≤ ρ_next) (hs : (ν : ℝ) / 2 < s) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    {v_hi : BeamZeroMeanSpace ν d ρ_next (s + 4)} (hv_hi : ‖v_hi‖ ≤ 1)
    {N_next η : ℝ} (hN_next : 1 ≤ N_next) (hN4η : N_next ^ 4 * η ≤ 1)
    {h : galerkinSubspace ν d ρ_next s N_next} (hh : ‖h‖ ≤ η) :
    ‖stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next h‖ ≤
      2 * δ * δ ^ (2 * p - 1) * (α * beamNonlinConst ν d s lam) * N_next ^ 8 * η ^ 2 := by
  have hε_pos := pos_of_mem_dampingInterval hδ hε
  have hCnl := (beamNonlinConst_pos d hs lam).le
  have hN_nn : 0 ≤ N_next := zero_le_one.trans hN_next
  let h₄ := galerkinUpgradeSubspace ν d ρ_next s 4 N_next (by norm_num) h
  have hh₄_le : ‖h₄‖ ≤ N_next ^ 4 * η :=
    (norm_galerkinUpgradeSubspace_four_le hN_next h).trans
      (mul_le_mul_of_nonneg_left hh (pow_nonneg hN_nn 4))
  have hh₄_1 : ‖h₄‖ ≤ 1 := hh₄_le.trans hN4η
  have htay := (norm_galerkinProjSubspace_le ν d ρ_next s N_next _).trans
    (norm_beamNonlin_taylor_le hρ_next hs lam hω v_hi h₄)
  have hcub : ‖v_hi‖ * ‖h₄‖ ^ 2 + ‖h₄‖ ^ 3 ≤ 2 * (N_next ^ 4 * η) ^ 2 := by
    have h1 : ‖v_hi‖ * ‖h₄‖ ^ 2 ≤ 1 * (N_next ^ 4 * η) ^ 2 :=
      mul_le_mul hv_hi (pow_le_pow_left₀ (norm_nonneg _) hh₄_le 2) (sq_nonneg _) zero_le_one
    have h2 : ‖h₄‖ ^ 3 ≤ ‖h₄‖ ^ 2 := by nlinarith [norm_nonneg h₄]
    have h3 : ‖h₄‖ ^ 2 ≤ (N_next ^ 4 * η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh₄_le 2
    linarith
  rw [stepTaylorRemainder_def, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hε_pos.le _) hα.le)]
  calc ε ^ (2 * p) * α * ‖galerkinProjSubspace ν d ρ_next s N_next _‖
      ≤ (δ ^ (2 * p - 1) * δ * α) *
          (beamNonlinConst ν d s lam * (2 * (N_next ^ 4 * η) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (rpow_two_mul_le_mul hp1 hδ hε) hα.le)
          (htay.trans (mul_le_mul_of_nonneg_left hcub hCnl)) (norm_nonneg _) (by positivity)
    _ = 2 * δ * δ ^ (2 * p - 1) * (α * beamNonlinConst ν d s lam) * N_next ^ 8 * η ^ 2 := by
        ring

private lemma norm_stepProjRemainder_le {ν d : ℕ} {ρ₀ s lam mu α p δ ε N₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hs : (ν : ℝ) / 2 < s) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (f : BeamZeroMeanSpace ν d ρ₀ s) (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀) (n : ℕ)
    (v_n : BeamZeroMeanSpace ν d (analyticStripSeq ρ₀ n) (s + 4)) (hv_n : ‖v_n‖ ≤ 1) :
    ‖stepProjRemainder (analyticStripSeq_pos hρ₀ n).le (analyticStripSeq_pos hρ₀ (n + 1)).le
        (analyticStripSeq_succ_le hρ₀ n) hs lam α p ε ω
        (inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f) v_n
        (galerkinScale N₀ n) (galerkinScale N₀ (n + 1))‖ ≤
      δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam + ‖f‖) * N₀ ^ 12 *
        Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by
  let ρ_n := analyticStripSeq ρ₀ n
  let ρ_next := analyticStripSeq ρ₀ (n + 1)
  let f_n := inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f
  have hN₀_1 : 1 ≤ N₀ := (one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀
  have hN_n : 1 ≤ galerkinScale N₀ n := one_le_galerkinScale hN₀_1 n
  have hN12 : (1 : ℝ) ≤ galerkinScale N₀ n ^ 12 := one_le_pow₀ hN_n
  have hε_pos := pos_of_mem_dampingInterval hδ hε
  have hCnl := (beamNonlinConst_pos d hs lam).le
  have hρ_le := analyticStripSeq_succ_le hρ₀ n
  have hstrip := galerkinScale_pow_twelve_mul_exp_strip_sub_le hρ₀ hN₀ n
  let E_tail := Real.exp (-(ρ_n - ρ_next) * galerkinScale N₀ n)
  have hN_strip : galerkinScale N₀ n ^ 12 * E_tail ≤
      N₀ ^ 12 * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := hstrip
  have hE_strip : E_tail ≤ N₀ ^ 12 * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) :=
    (le_mul_of_one_le_left (Real.exp_nonneg _) hN12).trans hN_strip
  have h1 :
      ‖(ε ^ (2 * p) * α) •
          galerkinProjSubspace ν d ρ_next s (galerkinScale N₀ (n + 1))
            (inclusionZeroMean hρ_le (le_refl s)
              (galerkinOrthProj ν d ρ_n s (galerkinScale N₀ n)
                (beamNonlin (analyticStripSeq_pos hρ₀ n).le hs lam ω v_n)))‖ ≤
        δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam) * N₀ ^ 12 *
          Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hε_pos.le _) hα.le)]
    have hε_mul : ε ^ (2 * p) * α ≤ δ * δ ^ min (2 * p - 1) (1 - p) * α := by
      have hm := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_left (2 * p - 1) (1 - p))
      calc ε ^ (2 * p) * α ≤ (δ ^ (2 * p - 1) * δ) * α :=
            mul_le_mul_of_nonneg_right (rpow_two_mul_le_mul hp1 hδ hε) hα.le
        _ ≤ (δ ^ min (2 * p - 1) (1 - p) * δ) * α :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hδ.le) hα.le
        _ = δ * δ ^ min (2 * p - 1) (1 - p) * α := by ring
    have horth := (norm_galerkinProjSubspace_le ν d ρ_next s (galerkinScale N₀ (n + 1)) _).trans
      (norm_inclusionZeroMean_galerkinOrthProj_le (N := galerkinScale N₀ n) hρ_le
        (beamNonlin (analyticStripSeq_pos hρ₀ n).le hs lam ω v_n))
    have hFv : ‖beamNonlin (analyticStripSeq_pos hρ₀ n).le hs lam ω v_n‖ ≤
        beamNonlinConst ν d s lam * galerkinScale N₀ n ^ 12 := by
      refine (norm_beamNonlin_le (analyticStripSeq_pos hρ₀ n).le hs lam hω v_n).trans ?_
      have hv3 : ‖v_n‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg v_n) hv_n
      calc beamNonlinConst ν d s lam * ‖v_n‖ ^ 3
          ≤ beamNonlinConst ν d s lam * 1 := mul_le_mul_of_nonneg_left hv3 hCnl
        _ ≤ beamNonlinConst ν d s lam * galerkinScale N₀ n ^ 12 :=
            mul_le_mul_of_nonneg_left hN12 hCnl
    calc ε ^ (2 * p) * α * ‖galerkinProjSubspace ν d ρ_next s (galerkinScale N₀ (n + 1)) _‖
        ≤ (δ * δ ^ min (2 * p - 1) (1 - p) * α) *
            (E_tail * (beamNonlinConst ν d s lam * galerkinScale N₀ n ^ 12)) :=
          mul_le_mul hε_mul
            (horth.trans (mul_le_mul_of_nonneg_left hFv (Real.exp_nonneg _)))
            (norm_nonneg _) (by positivity)
      _ = δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam) *
            (galerkinScale N₀ n ^ 12 * E_tail) := by ring
      _ ≤ δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam) *
            (N₀ ^ 12 * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hN_strip (by positivity)
      _ = δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam) * N₀ ^ 12 *
            Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by ring
  have h2 :
      ‖(ε ^ (2 - p)) •
          galerkinProjSubspace ν d ρ_next s (galerkinScale N₀ (n + 1))
            (inclusionZeroMean hρ_le (le_refl s)
              (galerkinOrthProj ν d ρ_n s (galerkinScale N₀ n) f_n))‖ ≤
        δ * δ ^ min (2 * p - 1) (1 - p) * ‖f‖ * N₀ ^ 12 * Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hε_pos.le _)]
    have hε_sub : ε ^ (2 - p) ≤ δ * δ ^ min (2 * p - 1) (1 - p) := by
      have hm := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_right (2 * p - 1) (1 - p))
      calc ε ^ (2 - p) ≤ δ ^ (1 - p) * δ := rpow_two_sub_le_mul hp2 hδ hε
        _ ≤ δ ^ min (2 * p - 1) (1 - p) * δ := mul_le_mul_of_nonneg_right hm hδ.le
        _ = δ * δ ^ min (2 * p - 1) (1 - p) := by ring
    have horth := (norm_galerkinProjSubspace_le ν d ρ_next s (galerkinScale N₀ (n + 1)) _).trans
      (norm_inclusionZeroMean_galerkinOrthProj_le (N := galerkinScale N₀ n) hρ_le f_n)
    have hfn : ‖f_n‖ ≤ ‖f‖ := norm_inclusionZeroMean_le _ _ f
    calc ε ^ (2 - p) * ‖galerkinProjSubspace ν d ρ_next s (galerkinScale N₀ (n + 1)) _‖
        ≤ (δ * δ ^ min (2 * p - 1) (1 - p)) * (E_tail * ‖f‖) :=
          mul_le_mul hε_sub
            (horth.trans (mul_le_mul_of_nonneg_left hfn (Real.exp_nonneg _)))
            (norm_nonneg _) (by positivity)
      _ = δ * δ ^ min (2 * p - 1) (1 - p) * ‖f‖ * E_tail := by ring
      _ ≤ δ * δ ^ min (2 * p - 1) (1 - p) * ‖f‖ *
            (N₀ ^ 12 * Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hE_strip (by positivity)
      _ = δ * δ ^ min (2 * p - 1) (1 - p) * ‖f‖ * N₀ ^ 12 *
            Real.exp (-(3 / 2 : ℝ) ^ (n + 1)) := by ring
  rw [stepProjRemainder_def]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma norm_stepTaylorRemainder_sub_le {ν d : ℕ} {ρ_next s lam α p δ ε : ℝ}
    (hρ_next : 0 ≤ ρ_next) (hs : (ν : ℝ) / 2 < s) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hδ : 0 < δ) (hε : ε ∈ dampingInterval δ)
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    {v_hi : BeamZeroMeanSpace ν d ρ_next (s + 4)} (hv_hi : ‖v_hi‖ ≤ 1)
    {N_next η : ℝ} (hN_next : 1 ≤ N_next) (hN4η : N_next ^ 4 * η ≤ 1)
    {w₁ w₂ : galerkinSubspace ν d ρ_next s N_next} (hw₁ : ‖w₁‖ ≤ η) (hw₂ : ‖w₂‖ ≤ η) :
    ‖stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next w₁ -
        stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next w₂‖ ≤
      11 * δ * δ ^ (2 * p - 1) * (α * beamNonlinConst ν d s lam) *
        N_next ^ 8 * η * ‖w₁ - w₂‖ := by
  have hε_pos := pos_of_mem_dampingInterval hδ hε
  have hCnl := (beamNonlinConst_pos d hs lam).le
  have hN_nn : 0 ≤ N_next := zero_le_one.trans hN_next
  have hη_nn : 0 ≤ η := (norm_nonneg w₁).trans hw₁
  let up := galerkinUpgradeSubspace ν d ρ_next s 4 N_next (by norm_num)
  let dw := w₁ - w₂
  have hw₁_eq : w₁ = w₂ + dw := (add_sub_cancel w₂ w₁).symm
  have hF_diff :
      (beamNonlin hρ_next hs lam ω (v_hi + up w₁) - beamNonlin hρ_next hs lam ω v_hi -
          beamNonlinDeriv hρ_next hs lam ω v_hi (up w₁)) -
        (beamNonlin hρ_next hs lam ω (v_hi + up w₂) - beamNonlin hρ_next hs lam ω v_hi -
          beamNonlinDeriv hρ_next hs lam ω v_hi (up w₂)) =
      (beamNonlin hρ_next hs lam ω ((v_hi + up w₂) + up dw) -
          beamNonlin hρ_next hs lam ω (v_hi + up w₂) -
          beamNonlinDeriv hρ_next hs lam ω (v_hi + up w₂) (up dw)) +
        (beamNonlinDeriv hρ_next hs lam ω (v_hi + up w₂) (up dw) -
          beamNonlinDeriv hρ_next hs lam ω v_hi (up dw)) := by
    have hup_w₁ : up w₁ = up w₂ + up dw := by rw [hw₁_eq, map_add]
    rw [hup_w₁, map_add (beamNonlinDeriv hρ_next hs lam ω v_hi)]
    simp only [add_assoc]
    abel
  have hw₂_up : ‖up w₂‖ ≤ N_next ^ 4 * η :=
    (norm_galerkinUpgradeSubspace_four_le hN_next w₂).trans
      (mul_le_mul_of_nonneg_left hw₂ (pow_nonneg hN_nn 4))
  have hw₂_1 : ‖up w₂‖ ≤ 1 := hw₂_up.trans hN4η
  have hdw_up : ‖up dw‖ ≤ N_next ^ 4 * ‖dw‖ :=
    norm_galerkinUpgradeSubspace_four_le hN_next dw
  have hdw_le : ‖dw‖ ≤ 2 * η := by
    have h := norm_sub_le w₁ w₂
    linarith
  have hdw_up_2 : ‖up dw‖ ≤ 2 := by
    calc ‖up dw‖ ≤ N_next ^ 4 * (2 * η) :=
          hdw_up.trans (mul_le_mul_of_nonneg_left hdw_le (pow_nonneg hN_nn 4))
      _ = 2 * (N_next ^ 4 * η) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hN4η zero_le_two
      _ = 2 := mul_one 2
  have hvw2 : ‖v_hi + up w₂‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have ht1 : ‖beamNonlin hρ_next hs lam ω ((v_hi + up w₂) + up dw) -
        beamNonlin hρ_next hs lam ω (v_hi + up w₂) -
        beamNonlinDeriv hρ_next hs lam ω (v_hi + up w₂) (up dw)‖ ≤
      8 * beamNonlinConst ν d s lam * N_next ^ 8 * η * ‖dw‖ := by
    have hsq_dw : ‖up dw‖ ^ 2 ≤ (N_next ^ 4 * (2 * η)) * (N_next ^ 4 * ‖dw‖) := by
      calc ‖up dw‖ ^ 2 = ‖up dw‖ * ‖up dw‖ := sq _
        _ ≤ (N_next ^ 4 * (2 * η)) * (N_next ^ 4 * ‖dw‖) :=
            mul_le_mul (hdw_up.trans (mul_le_mul_of_nonneg_left hdw_le (pow_nonneg hN_nn 4)))
              hdw_up (norm_nonneg _) (by positivity)
    have hcub_dw : ‖up dw‖ ^ 3 ≤ 2 * (N_next ^ 4 * (2 * η)) * (N_next ^ 4 * ‖dw‖) := by
      calc ‖up dw‖ ^ 3 = ‖up dw‖ * ‖up dw‖ ^ 2 := by ring
        _ ≤ 2 * ((N_next ^ 4 * (2 * η)) * (N_next ^ 4 * ‖dw‖)) :=
            mul_le_mul hdw_up_2 hsq_dw (sq_nonneg _) zero_le_two
        _ = 2 * (N_next ^ 4 * (2 * η)) * (N_next ^ 4 * ‖dw‖) := by ring
    calc ‖beamNonlin hρ_next hs lam ω ((v_hi + up w₂) + up dw) -
            beamNonlin hρ_next hs lam ω (v_hi + up w₂) -
            beamNonlinDeriv hρ_next hs lam ω (v_hi + up w₂) (up dw)‖
        ≤ beamNonlinConst ν d s lam * (‖v_hi + up w₂‖ * ‖up dw‖ ^ 2 + ‖up dw‖ ^ 3) :=
          norm_beamNonlin_taylor_le hρ_next hs lam hω (v_hi + up w₂) (up dw)
      _ ≤ beamNonlinConst ν d s lam *
            (2 * ((N_next ^ 4 * (2 * η)) * (N_next ^ 4 * ‖dw‖)) +
              2 * (N_next ^ 4 * (2 * η)) * (N_next ^ 4 * ‖dw‖)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul hvw2 hsq_dw (sq_nonneg _) zero_le_two) hcub_dw) hCnl
      _ = 8 * beamNonlinConst ν d s lam * N_next ^ 8 * η * ‖dw‖ := by ring
  have ht2 : ‖beamNonlinDeriv hρ_next hs lam ω (v_hi + up w₂) (up dw) -
        beamNonlinDeriv hρ_next hs lam ω v_hi (up dw)‖ ≤
      3 * beamNonlinConst ν d s lam * N_next ^ 8 * η * ‖dw‖ := by
    calc ‖beamNonlinDeriv hρ_next hs lam ω (v_hi + up w₂) (up dw) -
            beamNonlinDeriv hρ_next hs lam ω v_hi (up dw)‖
        ≤ beamNonlinConst ν d s lam * (‖v_hi + up w₂‖ + ‖v_hi‖) *
            ‖(v_hi + up w₂) - v_hi‖ * ‖up dw‖ :=
          norm_beamNonlinDeriv_sub_le hρ_next hs lam hω (v_hi + up w₂) v_hi (up dw)
      _ = beamNonlinConst ν d s lam * (‖v_hi + up w₂‖ + ‖v_hi‖) * ‖up w₂‖ * ‖up dw‖ := by
          rw [add_sub_cancel_left]
      _ ≤ beamNonlinConst ν d s lam * 3 * (N_next ^ 4 * η) * (N_next ^ 4 * ‖dw‖) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCnl)
              hw₂_up (norm_nonneg _) (by positivity))
            hdw_up (norm_nonneg _) (by positivity)
      _ = 3 * beamNonlinConst ν d s lam * N_next ^ 8 * η * ‖dw‖ := by ring
  rw [stepTaylorRemainder_def, stepTaylorRemainder_def, ← smul_sub, ← map_sub, hF_diff,
    norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hε_pos.le _) hα.le)]
  calc ε ^ (2 * p) * α * ‖galerkinProjSubspace ν d ρ_next s N_next _‖
      ≤ (δ ^ (2 * p - 1) * δ * α) *
          (11 * beamNonlinConst ν d s lam * N_next ^ 8 * η * ‖dw‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (rpow_two_mul_le_mul hp1 hδ hε) hα.le)
          ((norm_galerkinProjSubspace_le ν d ρ_next s N_next _).trans
            ((norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))))
          (norm_nonneg _) (by positivity)
    _ = 11 * δ * δ ^ (2 * p - 1) * (α * beamNonlinConst ν d s lam) *
          N_next ^ 8 * η * ‖w₁ - w₂‖ := by
        dsimp only [dw]; ring

/-- Self-mapping of $\overline{B}(0, \eta_{n+1}) \subset H_{N_{n+1}}(\rho_{n+1}, s)$ under
$\mathcal{U}_{n+1}$ (`main.tex` lines 888–940). -/
theorem mapsTo_stepContractionMap {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hstep : δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1) (n : ℕ)
    (v_n : BeamZeroMeanSpace ν d (analyticStripSeq ρ₀ n) (s + 4)) (hv_n : ‖v_n‖ ≤ 1) :
    let ρ_n := analyticStripSeq ρ₀ n
    let ρ_next := analyticStripSeq ρ₀ (n + 1)
    let hρ_n : 0 ≤ ρ_n := (analyticStripSeq_pos hρ₀ n).le
    let hρ_next : 0 ≤ ρ_next := (analyticStripSeq_pos hρ₀ (n + 1)).le
    let hρ_le : ρ_next ≤ ρ_n := analyticStripSeq_succ_le hρ₀ n
    let f_n : BeamZeroMeanSpace ν d ρ_n s :=
      inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f
    Set.MapsTo
      (stepContractionMap hρ_n hρ_next hρ_le hs lam mu α p ε hlam hmu hδ hδ1 hε ω f_n v_n
        (galerkinScale N₀ n) (galerkinScale N₀ (n + 1)))
      (Metric.closedBall 0 (stepBallRadius lam mu α p δ N₀ f n))
      (Metric.closedBall 0 (stepBallRadius lam mu α p δ N₀ f n)) := by
  intro ρ_n ρ_next hρ_n hρ_next hρ_le f_n h hh
  rw [Metric.mem_closedBall, dist_zero_right] at hh ⊢
  have hN₀_1 : 1 ≤ N₀ := (one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀
  have hK₀ : 0 ≤ beamDiagInvConst lam mu := (beamDiagInvConst_pos hlam hmu).le
  have hinv_nn : 0 ≤ 2 * beamDiagInvConst lam mu * δ⁻¹ := by positivity
  obtain ⟨htrunc, hN4η, _, _, hquad_small, _, _⟩ :=
    step_small_bounds hs hlam hmu hα hp1 hδ hδ1 hN₀_1 f hstep n
  let η := stepBallRadius lam mu α p δ N₀ f n
  let N_next := galerkinScale N₀ (n + 1)
  have hN_next : 1 ≤ N_next := one_le_galerkinScale hN₀_1 (n + 1)
  have hη_nn : 0 ≤ η := (stepBallRadius_pos hs hlam hmu hα hδ hN₀_1 f n).le
  let v_hi : BeamZeroMeanSpace ν d ρ_next (s + 4) := inclusionZeroMean hρ_le (le_refl (s + 4)) v_n
  have hv_hi1 : ‖v_hi‖ ≤ 1 := (norm_inclusionZeroMean_le _ _ v_n).trans hv_n
  have hsmall := truncPerturb_small_of_norm_le_one hs hlam hmu hα hδ hv_hi1 htrunc
  have hinv := norm_invTruncLinearizedOp_le hρ_next hs lam mu α p ε hlam hmu hα hp1 hδ
    (hδ1.trans (by norm_num)) hε hω v_hi hsmall N_next
    (stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next h +
      stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f_n v_n (galerkinScale N₀ n) N_next)
  have hR := norm_stepTaylorRemainder_le (lam := lam) hρ_next hs hα hp1 hδ hε hω hv_hi1 hN_next
    hN4η hh
  have hr := norm_stepProjRemainder_le hρ₀ hs hα hp1 hp2 hδ hδ1 hε hω f hN₀ n v_n hv_n
  have hterm1 : 2 * beamDiagInvConst lam mu * δ⁻¹ *
      ‖stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next h‖ ≤ (1 / 2 : ℝ) * η := by
    calc 2 * beamDiagInvConst lam mu * δ⁻¹ *
            ‖stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next h‖
        ≤ 2 * beamDiagInvConst lam mu * δ⁻¹ *
            (2 * δ * δ ^ (2 * p - 1) * (α * beamNonlinConst ν d s lam) * N_next ^ 8 * η ^ 2) :=
          mul_le_mul_of_nonneg_left hR hinv_nn
      _ = (δ * δ⁻¹) * (4 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
            δ ^ (2 * p - 1) * N_next ^ 8 * η) * η := by ring
      _ ≤ 1 * (1 / 2 : ℝ) * η := by
          rw [mul_inv_cancel₀ hδ.ne']
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hquad_small zero_le_one) hη_nn
      _ = (1 / 2 : ℝ) * η := by ring
  have hterm2 : 2 * beamDiagInvConst lam mu * δ⁻¹ *
      ‖stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f_n v_n
        (galerkinScale N₀ n) N_next‖ ≤ (1 / 2 : ℝ) * η := by
    calc 2 * beamDiagInvConst lam mu * δ⁻¹ *
            ‖stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f_n v_n
              (galerkinScale N₀ n) N_next‖
        ≤ 2 * beamDiagInvConst lam mu * δ⁻¹ *
            (δ * δ ^ min (2 * p - 1) (1 - p) * (α * beamNonlinConst ν d s lam + ‖f‖) * N₀ ^ 12 *
              Real.exp (-(3 / 2 : ℝ) ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hr hinv_nn
      _ = (δ * δ⁻¹) * ((1 / 2 : ℝ) * η) := by
          dsimp only [η]
          rw [stepBallRadius_def, stepRadiusConst_def]; ring
      _ = (1 / 2 : ℝ) * η := by rw [mul_inv_cancel₀ hδ.ne', one_mul]
  rw [stepContractionMap_def, norm_neg]
  exact hinv.trans ((mul_le_mul_of_nonneg_left (norm_add_le _ _) hinv_nn).trans (by linarith))

/-- Contraction property (`ContractingWith (1 / 2)`) of $\mathcal{U}_{n+1}$ on
$\overline{B}(0, \eta_{n+1}) \subset H_{N_{n+1}}(\rho_{n+1}, s)$ (`main.tex` lines 942–964). -/
theorem contractingWith_stepContractionMap {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hstep : δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1) (n : ℕ)
    (v_n : BeamZeroMeanSpace ν d (analyticStripSeq ρ₀ n) (s + 4)) (hv_n : ‖v_n‖ ≤ 1) :
    ContractingWith (1 / 2 : ℝ≥0)
      ((mapsTo_stepContractionMap hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hstep n
        v_n hv_n).restrict _ _ _) := by
  let ρ_n := analyticStripSeq ρ₀ n
  let ρ_next := analyticStripSeq ρ₀ (n + 1)
  have hρ_n : 0 ≤ ρ_n := (analyticStripSeq_pos hρ₀ n).le
  have hρ_next : 0 ≤ ρ_next := (analyticStripSeq_pos hρ₀ (n + 1)).le
  have hρ_le : ρ_next ≤ ρ_n := analyticStripSeq_succ_le hρ₀ n
  let f_n : BeamZeroMeanSpace ν d ρ_n s :=
    inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hw₁ hw₂
  rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  have hN₀_1 : 1 ≤ N₀ := (one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀
  have hK₀ : 0 ≤ beamDiagInvConst lam mu := (beamDiagInvConst_pos hlam hmu).le
  have hinv_nn : 0 ≤ 2 * beamDiagInvConst lam mu * δ⁻¹ := by positivity
  obtain ⟨htrunc, hN4η, _, _, _, hlip_small, _⟩ :=
    step_small_bounds hs hlam hmu hα hp1 hδ hδ1 hN₀_1 f hstep n
  let η := stepBallRadius lam mu α p δ N₀ f n
  let N_n := galerkinScale N₀ n
  let N_next := galerkinScale N₀ (n + 1)
  have hN_next : 1 ≤ N_next := one_le_galerkinScale hN₀_1 (n + 1)
  let v_hi : BeamZeroMeanSpace ν d ρ_next (s + 4) := inclusionZeroMean hρ_le (le_refl (s + 4)) v_n
  have hv_hi1 : ‖v_hi‖ ≤ 1 := (norm_inclusionZeroMean_le _ _ v_n).trans hv_n
  have hsmall := truncPerturb_small_of_norm_le_one hs hlam hmu hα hδ hv_hi1 htrunc
  let inv := invTruncLinearizedOp hρ_next hs lam mu α p ε ω hlam hmu hδ
    (hδ1.trans (by norm_num)) hε v_hi N_next
  have hdiff :
      stepContractionMap hρ_n hρ_next hρ_le hs lam mu α p ε hlam hmu hδ hδ1 hε ω f_n v_n N_n
          N_next w₁ -
        stepContractionMap hρ_n hρ_next hρ_le hs lam mu α p ε hlam hmu hδ hδ1 hε ω f_n v_n N_n
          N_next w₂ =
      -(inv (stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next w₁ -
        stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next w₂)) := by
    rw [stepContractionMap_def, stepContractionMap_def]
    change -(inv _) - -(inv _) = _
    rw [sub_neg_eq_add, neg_add_eq_sub, ← ContinuousLinearMap.map_sub inv,
      add_sub_add_right_eq_sub, ← map_neg, neg_sub]
  change ‖stepContractionMap hρ_n hρ_next hρ_le hs lam mu α p ε hlam hmu hδ hδ1 hε ω f_n v_n N_n
      N_next w₁ -
    stepContractionMap hρ_n hρ_next hρ_le hs lam mu α p ε hlam hmu hδ hδ1 hε ω f_n v_n N_n
      N_next w₂‖ ≤ _
  rw [hdiff, norm_neg]
  have hinv := norm_invTruncLinearizedOp_le hρ_next hs lam mu α p ε hlam hmu hα hp1 hδ
    (hδ1.trans (by norm_num)) hε hω v_hi hsmall N_next
    (stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next w₁ -
      stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next w₂)
  have hrem := norm_stepTaylorRemainder_sub_le (lam :=
    lam) hρ_next hs hα hp1 hδ hε hω hv_hi1 hN_next
    hN4η hw₁ hw₂
  calc ‖inv (stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next w₁ -
          stepTaylorRemainder hρ_next hs lam α p ε ω v_hi N_next w₂)‖
      ≤ 2 * beamDiagInvConst lam mu * δ⁻¹ *
          (11 * δ * δ ^ (2 * p - 1) * (α * beamNonlinConst ν d s lam) *
            N_next ^ 8 * η * ‖w₁ - w₂‖) :=
        hinv.trans (mul_le_mul_of_nonneg_left hrem hinv_nn)
    _ = (δ * δ⁻¹) * (22 * beamDiagInvConst lam mu * (α * beamNonlinConst ν d s lam) *
          δ ^ (2 * p - 1) * N_next ^ 8 * η) * ‖w₁ - w₂‖ := by ring
    _ ≤ 1 * (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
        rw [mul_inv_cancel₀ hδ.ne']
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlip_small zero_le_one) (norm_nonneg _)
    _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by ring

/-- Inductive step existence: given $v_n \in H_{N_n}(\rho_n, s)$ solving $(\mathcal{P}_n)$ with
$\|v_n\|_{\rho_n, s+4} \le 1$, there exists $v_{n+1} \in H_{N_{n+1}}(\rho_{n+1}, s)$ solving
$(\mathcal{P}_{n+1})$ with $\|v_{n+1} - v_n\|_{\rho_{n+1}, s} \le \eta_{n+1}$. -/
theorem exists_nextGalerkinSol {ν d : ℕ} {ρ₀ s lam mu α p δ : ℝ} (hρ₀ : 0 < ρ₀)
    (hs : (ν : ℝ) / 2 < s) (hlam : 0 < lam) (hmu : 0 ≤ mu) (hα : 0 < α)
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ε : ℝ) (hε : ε ∈ dampingInterval δ) {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (f : BeamZeroMeanSpace ν d ρ₀ s) {N₀ : ℝ}
    (hN₀ : initBaseCutoff ν d ρ₀ s lam mu α ≤ N₀)
    (hstep : δ ^ min (2 * p - 1) (1 - p) * stepSmallConst ν d lam mu α N₀ f ≤ 1) (n : ℕ)
    (v_n : galerkinSubspace ν d (analyticStripSeq ρ₀ n) s (galerkinScale N₀ n))
    (hv_sol : galerkinBeamResidual (analyticStripSeq_pos hρ₀ n).le hs lam mu α p ε ω
      (inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f)
      (galerkinScale N₀ n) v_n = 0)
    (hv_bound : ‖galerkinUpgrade (ρ' := analyticStripSeq ρ₀ n) (s' := s + 4) v_n.1 v_n.2‖ ≤ 1) :
    ∃ v_next : galerkinSubspace ν d (analyticStripSeq ρ₀ (n + 1)) s (galerkinScale N₀ (n + 1)),
      galerkinBeamResidual (analyticStripSeq_pos hρ₀ (n + 1)).le hs lam mu α p ε ω
        (inclusionZeroMean (analyticStripSeq_le_init hρ₀ (n + 1)) (le_refl s) f)
        (galerkinScale N₀ (n + 1)) v_next = 0 ∧
      ‖v_next.1 - inclusionZeroMean (analyticStripSeq_succ_le hρ₀ n) (le_refl s) v_n.1‖ ≤
        stepBallRadius lam mu α p δ N₀ f n := by
  let ρ_n := analyticStripSeq ρ₀ n
  let ρ_next := analyticStripSeq ρ₀ (n + 1)
  have hρ_n : 0 ≤ ρ_n := (analyticStripSeq_pos hρ₀ n).le
  have hρ_next : 0 ≤ ρ_next := (analyticStripSeq_pos hρ₀ (n + 1)).le
  have hρ_le : ρ_next ≤ ρ_n := analyticStripSeq_succ_le hρ₀ n
  have hN₀_1 : 1 ≤ N₀ := (one_le_initBaseCutoff ν d ρ₀ s lam mu α).trans hN₀
  let f_n : BeamZeroMeanSpace ν d ρ_n s :=
    inclusionZeroMean (analyticStripSeq_le_init hρ₀ n) (le_refl s) f
  let v_hi : BeamZeroMeanSpace ν d ρ_n (s + 4) :=
    galerkinUpgrade (ρ' := ρ_n) (s' := s + 4) v_n.1 v_n.2
  have hmaps := mapsTo_stepContractionMap hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f hN₀ hstep
    n v_hi hv_bound
  have hcontr := contractingWith_stepContractionMap hρ₀ hs hlam hmu hα hp1 hp2 hδ hδ1 ε hε hω f
    hN₀ hstep n v_hi hv_bound
  have hcomp : IsComplete (Metric.closedBall
      (0 : galerkinSubspace ν d ρ_next s (galerkinScale N₀ (n + 1)))
      (stepBallRadius lam mu α p δ N₀ f n)) := Metric.isClosed_closedBall.isComplete
  have hmem0 : (0 : galerkinSubspace ν d ρ_next s (galerkinScale N₀ (n + 1))) ∈
      Metric.closedBall 0 (stepBallRadius lam mu α p δ N₀ f n) := by
    rw [Metric.mem_closedBall, dist_self]
    exact (stepBallRadius_pos hs hlam hmu hα hδ hN₀_1 f n).le
  obtain ⟨h_next, hh_mem, hh_fix, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmaps hmem0 (edist_ne_top 0 _)
  rw [Metric.mem_closedBall, dist_zero_right] at hh_mem
  have hN_le : galerkinScale N₀ n ≤ galerkinScale N₀ (n + 1) :=
    galerkinScale_mono hN₀_1 (Nat.le_succ n)
  let v_low : galerkinSubspace ν d ρ_next s (galerkinScale N₀ (n + 1)) :=
    ⟨inclusionZeroMean hρ_le (le_refl s) v_n.1, fun k j hgt ↦ by
      rw [coeff_inclusionZeroMean]
      exact (mem_galerkinSubspace_iff.mp v_n.2) k j (hN_le.trans_lt hgt)⟩
  let v_hi' : BeamZeroMeanSpace ν d ρ_next (s + 4) :=
    inclusionZeroMean hρ_le (le_refl (s + 4)) v_hi
  obtain ⟨htrunc, _, _, _, _, _, _⟩ :=
    step_small_bounds hs hlam hmu hα hp1 hδ hδ1 hN₀_1 f hstep n
  have hv_hi'_1 : ‖v_hi'‖ ≤ 1 := (norm_inclusionZeroMean_le _ _ v_hi).trans hv_bound
  have hsmall := truncPerturb_small_of_norm_le_one hs hlam hmu hα hδ hv_hi'_1 htrunc
  have hlin_eq :
      truncLinearizedOp hρ_next hs lam mu α p ε ω v_hi' (galerkinScale N₀ (n + 1)) h_next =
        -(stepTaylorRemainder hρ_next hs lam α p ε ω v_hi' (galerkinScale N₀ (n + 1)) h_next +
          stepProjRemainder hρ_n hρ_next hρ_le hs lam α p ε ω f_n v_hi
            (galerkinScale N₀ n) (galerkinScale N₀ (n + 1))) := by
    have happ := congr_arg
      (truncLinearizedOp hρ_next hs lam mu α p ε ω v_hi' (galerkinScale N₀ (n + 1))) hh_fix
    rw [stepContractionMap_def,
      map_neg (truncLinearizedOp hρ_next hs lam mu α p ε ω v_hi' (galerkinScale N₀ (n + 1))),
      truncLinearizedOp_invTruncLinearizedOp hρ_next hs lam mu α p ε hlam hmu hα hp1 hδ
        (hδ1.trans (by norm_num)) hε hω v_hi' hsmall (galerkinScale N₀ (n + 1))] at happ
    exact happ.symm
  have hres_eq := galerkinBeamResidual_add_eq hρ_n hρ_next hρ_le hs lam mu α p ε ω f_n hN_le
    v_n hv_sol h_next
  have hf_inc : inclusionZeroMean hρ_le (le_refl s) f_n =
      inclusionZeroMean (analyticStripSeq_le_init hρ₀ (n + 1)) (le_refl s) f := by
    ext q; rfl
  refine ⟨v_low + h_next, ?_, ?_⟩
  · rw [← hf_inc, hres_eq, hlin_eq]
    abel
  · have hdiff_v :
        (v_low + h_next).1 - inclusionZeroMean hρ_le (le_refl s) v_n.1 = h_next.1 := by
      change (inclusionZeroMean hρ_le (le_refl s) v_n.1 + h_next.1) -
        inclusionZeroMean hρ_le (le_refl s) v_n.1 = h_next.1
      abel
    rw [hdiff_v]
    exact hh_mem

end IterationStep

end Papers.arxiv_2401_02628
