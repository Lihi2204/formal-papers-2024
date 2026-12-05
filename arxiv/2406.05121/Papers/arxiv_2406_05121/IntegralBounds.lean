module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.ParsevalFrame
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Cone-Annulus Localization and Integral Bounds for Scattering Energy Remainders

Geometric cone-annulus distance bounds (Lemmas 3.2 and 3.3), Mallat's integral inequality for
nonnegative $L^1$ kernels (Lemma 3.4), monotonicity and limit behavior of the contraction factor
$\alpha(\gamma, \rho)$ (Remark 3.6), frequency-gap vanishing, and integral upper bounds on
$W_N[\Psi](f)$ (Theorem 3.5, including the sharp $N \ge 1$ domination branch and the repaired
$N \ge 2$ general branch requiring $\vartheta \in L^1 \cap L^2$) for `arXiv:2406.05121v2` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.max_dist_orthantCone_canonicalAxis`,
  `Papers.arxiv_2406_05121.decayFactor_mem_Ioo`,
  `Papers.arxiv_2406_05121.exists_center_coneAnnulusLocalized`: cone-annulus geometry and
  frequency-center selection (Lemmas 3.2 and 3.3).
* `Papers.arxiv_2406_05121.mallat_integral_le`: Mallat's integral inequality for $L^2 * L^1$
  convolution with nonnegative kernels (Lemma 3.4).
* `Papers.arxiv_2406_05121.decayFactor_strictAntiOn_gamma`,
  `Papers.arxiv_2406_05121.decayFactor_strictMonoOn_rho`,
  `Papers.arxiv_2406_05121.tendsto_decayFactor_zero`: dependence of $\alpha(\gamma, \rho)$ on
  $(\gamma, \rho)$ (Remark 3.6).
* `Papers.arxiv_2406_05121.frequencyGap_ae_vanish`,
  `Papers.arxiv_2406_05121.energyRemainder_le_integral_of_ae_gap_le`,
  `Papers.arxiv_2406_05121.energyRemainder_le_integral_of_le`,
  `Papers.arxiv_2406_05121.energyRemainder_le_integral`: frequency-gap vanishing and integral
  upper bounds on $W_N[\Psi](f)$ (Theorem 3.5).

## Source correspondence

* Section 3 (`ACHA_FuGe25.tex`, lines 1092–1322): Lemmas 3.2–3.4, Theorem 3.5, and
  Remark 3.6.

## Formalization notes

* Theorem 3.5 (`thm: W_N(f) is upper-bounded by integral`, `ACHA_FuGe25.tex`, line 1214): the
  general $N \ge 2$ branch requires $\vartheta \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$
  (`MemLp ϑ 2 volume`, matching Remark 3.10 at line 1387) so that the radial majorant
  $c \in L^1(\mathbb{R}^d)$ exists in Step 2; see `L1KernelCounterexample.lean` for a
  counterexample when $\vartheta \in L^1 \setminus L^2$. The `Moreover` branch
  (`energyRemainder_le_integral_of_le`) holds for all $N \ge 1$ without assuming
  $\vartheta \in L^2$.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Convolution SchwartzMap

/-! ### Cone-Annulus Geometry (Lemmas 3.2 and 3.3) and Contraction Factor (Remark 3.6) -/

private lemma norm_canonicalAxis {d : ℕ} [NeZero d] : ‖canonicalAxis d‖ = 1 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsq : ‖canonicalAxis d‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [canonicalAxis_apply, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, inv_pow, Real.sq_sqrt hd.le]
    exact mul_inv_cancel₀ hd.ne'
  nlinarith [norm_nonneg (canonicalAxis d)]

private lemma norm_orthogonal_toEuclideanLin {d : ℕ}
    (A : Matrix.orthogonalGroup (Fin d) ℝ) (x : Eucl d) :
    ‖(A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x‖ = ‖x‖ := by
  have heq : (A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x =
      Matrix.UnitaryGroup.toLinearIsometryEquiv A x := by
    ext i
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]; rfl
  rw [heq]; exact LinearIsometryEquiv.norm_map _ x

private lemma inv_smul_mem_orthantCone {d : ℕ} {ρ s : ℝ} {ω : Eucl d}
    (hω : ω ∈ orthantCone d ρ) (hs : 0 < s) : s⁻¹ • ω ∈ orthantCone d ρ := by
  rw [mem_orthantCone_iff] at hω ⊢
  refine ⟨fun k ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hω.1 k), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inner_smul_left, RCLike.conj_to_real]
  calc (1 - ρ) * (s⁻¹ * ‖ω‖) = s⁻¹ * ((1 - ρ) * ‖ω‖) := by ring
    _ ≤ s⁻¹ * ⟪ω, canonicalAxis d⟫_ℝ := mul_le_mul_of_nonneg_left hω.2 (inv_nonneg.mpr hs.le)

/-- Maximum squared distance from a unit vector $x \in C^\rho \cap \mathbb{S}^{d-1}$ to
$t \nu^*$ along the canonical diagonal axis (`Lemma 3.2`). -/
theorem max_dist_orthantCone_canonicalAxis {d : ℕ} [NeZero d] {ρ t : ℝ} (ht : 0 < t)
    {x : Eucl d} (hx : x ∈ orthantCone d ρ) (hx_norm : ‖x‖ = 1) :
    ‖x - t • canonicalAxis d‖ ^ 2 ≤ t ^ 2 - 2 * t * (1 - ρ) + 1 := by
  rw [mem_orthantCone_iff, hx_norm, mul_one] at hx
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, norm_canonicalAxis, mul_one,
    hx_norm, one_pow, inner_smul_right]
  linarith [mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ 2 * t)]

/-- Range enclosure $\alpha(\gamma, \rho) \in (0, 1)$ for $\gamma \in (0, 1)$ and
$\rho \in [0, 1)$. -/
theorem decayFactor_mem_Ioo {γ ρ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    decayFactor γ ρ ∈ Ioo 0 1 := by
  have h4γ_lt : 4 * γ / (1 + γ) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos (by linarith))]; nlinarith [sq_pos_of_pos (sub_pos.mpr hγ1)]
  have h4γ_pos : 0 < 4 * γ / (1 + γ) ^ 2 := by positivity
  have hsq_pos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ1)
  have hsq_le : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
  have hterm_lt : 4 * γ / (1 + γ) ^ 2 * (1 - ρ) ^ 2 < 1 :=
    (mul_le_of_le_one_right h4γ_pos.le hsq_le).trans_lt h4γ_lt
  rw [decayFactor_def, mem_Ioo]
  exact ⟨Real.sqrt_pos.mpr (sub_pos.mpr hterm_lt),
    (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith [mul_pos h4γ_pos hsq_pos])⟩

private lemma isConeAnnulusLocalized_gamma_lt_one {d : ℕ} {Ψ : Set (FilterFun d)} {κ : ℕ}
    {r : ℕ → ℝ} {γ ρ : ℝ} (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) : γ < 1 := by
  rw [isConeAnnulusLocalized_def] at hloc
  rcases hloc with ⟨hκ, -, -, hr_pos, hr_mono, hγ_eq, -⟩
  have hdiv_lt : r 1 / r (1 + κ) < 1 := (div_lt_one (hr_pos (1 + κ) (by omega))).mpr
    (hr_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega))
  have hbdd : BddBelow ((fun j : ℕ ↦ r j / r (j + κ)) '' Ici 1) :=
    ⟨0, by rintro _ ⟨j, hj, rfl⟩; exact div_nonneg (hr_pos j hj).le (hr_pos (j + κ) (by omega)).le⟩
  exact (hγ_eq ▸ csInf_le hbdd ⟨1, mem_Ici.mpr le_rfl, rfl⟩).trans_lt hdiv_lt

/-- Frequency-center selection for cone-annulus localized filter banks (`Lemma 3.3`): there
exists $(\nu_\psi)_{\psi \in \Psi} \subseteq \mathbb{R}^d$ such that
$\|\xi - \nu_\psi\|_2 \le \alpha(\gamma, \rho) \|\xi\|_2$ for all $\psi \in \Psi$ and
$\xi \in \mathrm{supp}(\widehat{\psi})$, with $\alpha(\gamma, \rho) \in (0, 1)$. -/
theorem exists_center_coneAnnulusLocalized {d : ℕ} [NeZero d] {Ψ : Set (FilterFun d)}
    {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ} (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) :
    decayFactor γ ρ ∈ Ioo 0 1 ∧
      ∃ ν : Ψ → Eucl d, ∀ (ψ : Ψ) (ξ : Eucl d),
        ξ ∈ tsupport (𝓕 (⇑ψ.1.1)) → ‖ξ - ν ψ‖ ≤ decayFactor γ ρ * ‖ξ‖ := by
  have hγ1 : γ < 1 := isConeAnnulusLocalized_gamma_lt_one hloc
  rw [isConeAnnulusLocalized_def] at hloc
  rcases hloc with ⟨hκ, hρ0, hρ1, hr_pos, -, hγ_eq, hγ0, Ψpart, -, hΨ_eq, hsupp⟩
  have hα_mem := decayFactor_mem_Ioo hγ0 hγ1 hρ0 hρ1
  refine ⟨hα_mem, ?_⟩
  have hmem_part : ∀ ψ : Ψ, ∃ j : ℕ, 1 ≤ j ∧ ψ.1 ∈ Ψpart j := fun ψ ↦ by
    have hψ : (ψ : FilterFun d) ∈ ⋃ j ∈ Ici 1, Ψpart j := hΨ_eq ▸ ψ.2
    rw [mem_iUnion₂] at hψ; rcases hψ with ⟨j, hj, hmem⟩; exact ⟨j, mem_Ici.mp hj, hmem⟩
  choose jOf hjOf_ge hjOf_mem using hmem_part
  choose AOf hAOf using fun ψ ↦ hsupp (jOf ψ) (hjOf_ge ψ) ψ.1 (hjOf_mem ψ)
  refine ⟨fun ψ ↦ (2 * r (jOf ψ) * (1 - ρ) / (1 + γ)) •
      (AOf ψ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (canonicalAxis d), fun ψ ξ hξ ↦ ?_⟩
  rcases hAOf ψ hξ with ⟨hcone_mem, hξ_shell⟩
  rw [rotatedOrthantCone_def] at hcone_mem; rcases hcone_mem with ⟨ω, hω_cone, hω_eq⟩
  rw [mem_sphericalShell_zero_iff] at hξ_shell
  have hnorm_eq : ‖ω‖ = ‖ξ‖ := by rw [← hω_eq, norm_orthogonal_toEuclideanLin]
  have hr_j_pos : 0 < r (jOf ψ) := hr_pos (jOf ψ) (hjOf_ge ψ)
  have hbdd : BddBelow ((fun j : ℕ ↦ r j / r (j + κ)) '' Ici 1) :=
    ⟨0, by rintro _ ⟨j, hj, rfl⟩; exact div_nonneg (hr_pos j hj).le (hr_pos (j + κ) (by omega)).le⟩
  have hγ_le : γ ≤ r (jOf ψ) / r (jOf ψ + κ) :=
    hγ_eq ▸ csInf_le hbdd ⟨jOf ψ, mem_Ici.mpr (hjOf_ge ψ), rfl⟩
  have hs_pos : 0 < ‖ω‖ := hnorm_eq.symm ▸ (hr_j_pos.trans_le hξ_shell.1)
  have hr_hi : r (jOf ψ + κ) ≤ γ⁻¹ * r (jOf ψ) := by
    have h1 : γ * r (jOf ψ + κ) ≤ r (jOf ψ) :=
      (le_div_iff₀ (hr_pos (jOf ψ + κ) (by omega))).mp hγ_le
    calc r (jOf ψ + κ) = γ⁻¹ * (γ * r (jOf ψ + κ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hγ0.ne', one_mul]
      _ ≤ γ⁻¹ * r (jOf ψ) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hγ0.le)
  have hs_lo : r (jOf ψ) ≤ ‖ω‖ := hnorm_eq.symm ▸ hξ_shell.1
  have hs_hi : ‖ω‖ ≤ γ⁻¹ * r (jOf ψ) := (hnorm_eq.symm ▸ hξ_shell.2).trans hr_hi
  let c₀ : ℝ := 2 * r (jOf ψ) * (1 - ρ) / (1 + γ)
  let t : ℝ := c₀ / ‖ω‖
  have ht_pos : 0 < t := div_pos (div_pos (mul_pos (mul_pos two_pos hr_j_pos)
    (sub_pos.mpr hρ1)) (by linarith)) hs_pos
  let x : Eucl d := ‖ω‖⁻¹ • ω
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
  have hsub_eq : ξ - c₀ • (AOf ψ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (canonicalAxis d) =
      ‖ω‖ • (AOf ψ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (x - t • canonicalAxis d) := by
    simp only [x, ← hω_eq, map_sub, map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hs_pos.ne',
      one_smul]
    rw [show ‖ω‖ * t = c₀ by dsimp only [t]; exact mul_div_cancel₀ _ hs_pos.ne']
  have hnorm_dist : ‖ξ - c₀ • (AOf ψ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin
      (canonicalAxis d)‖ = ‖ξ‖ * ‖x - t • canonicalAxis d‖ := by
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg hs_pos.le, norm_orthogonal_toEuclideanLin, hnorm_eq]
  have hdist_sq :=
    max_dist_orthantCone_canonicalAxis ht_pos (inv_smul_mem_orthantCone hω_cone hs_pos) hx_norm
  let a : ℝ := 2 * γ * (1 - ρ) / (1 + γ)
  let b : ℝ := 2 * (1 - ρ) / (1 + γ)
  have h1γ_ne : 1 + γ ≠ 0 := by linarith
  have ha_le_t : a ≤ t := by
    dsimp only [a, t, c₀]
    rw [div_div, le_div_iff₀ (mul_pos (by linarith : 0 < 1 + γ) hs_pos)]
    have hmul : 2 * γ * (1 - ρ) / (1 + γ) * ((1 + γ) * ‖ω‖) = 2 * (γ * ‖ω‖) * (1 - ρ) := by
      field_simp [h1γ_ne]
    have hγω : γ * ‖ω‖ ≤ r (jOf ψ) :=
      (mul_le_mul_of_nonneg_left hs_hi hγ0.le).trans_eq (by
        rw [← mul_assoc, mul_inv_cancel₀ hγ0.ne', one_mul])
    rw [hmul]; nlinarith [sub_nonneg.mpr hρ1.le]
  have ht_le_b : t ≤ b := by
    dsimp only [b, t, c₀]
    rw [div_div, div_le_iff₀ (mul_pos (by linarith : 0 < 1 + γ) hs_pos)]
    have hmul : 2 * (1 - ρ) / (1 + γ) * ((1 + γ) * ‖ω‖) = 2 * ‖ω‖ * (1 - ρ) := by
      field_simp [h1γ_ne]
    rw [hmul]; nlinarith [sub_nonneg.mpr hρ1.le]
  have hpoly_id : t ^ 2 - 2 * t * (1 - ρ) + 1 - (1 - 4 * γ / (1 + γ) ^ 2 * (1 - ρ) ^ 2) =
      (t - a) * (t - b) := by dsimp only [a, b]; field_simp [h1γ_ne]; ring
  have hpoly_le : t ^ 2 - 2 * t * (1 - ρ) + 1 ≤ 1 - 4 * γ / (1 + γ) ^ 2 * (1 - ρ) ^ 2 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha_le_t) (sub_nonpos.mpr ht_le_b)]
  have hsq_le : ‖x - t • canonicalAxis d‖ ^ 2 ≤ decayFactor γ ρ ^ 2 := by
    rw [decayFactor_def, Real.sq_sqrt
      (by linarith [hdist_sq.trans hpoly_le, sq_nonneg ‖x - t • canonicalAxis d‖])]
    exact hdist_sq.trans hpoly_le
  change ‖ξ - c₀ • (AOf ψ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (canonicalAxis d)‖ ≤ _
  rw [hnorm_dist, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq hsq_le hα_mem.1.le) (norm_nonneg ξ)

/-- Strict monotonicity (decreasing in $\gamma$) of $\alpha(\gamma, \rho)$ on $(0, 1)$ for fixed
$\rho \in [0, 1)$ (`Remark 3.6`). -/
theorem decayFactor_strictAntiOn_gamma {ρ : ℝ} (hρ : ρ ∈ Ico 0 1) :
    StrictAntiOn (fun γ ↦ decayFactor γ ρ) (Ioo 0 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hdiff : 0 < 4 * γ₂ / (1 + γ₂) ^ 2 - 4 * γ₁ / (1 + γ₁) ^ 2 := by
    have h1 : 0 < (1 + γ₁) ^ 2 := sq_pos_of_pos (by linarith [hγ₁.1])
    have h2 : 0 < (1 + γ₂) ^ 2 := sq_pos_of_pos (by linarith [hγ₂.1])
    rw [div_sub_div _ _ h2.ne' h1.ne']; refine div_pos ?_ (mul_pos h2 h1)
    have hid : 4 * γ₂ * (1 + γ₁) ^ 2 - (1 + γ₂) ^ 2 * (4 * γ₁) =
        4 * (γ₂ - γ₁) * (1 - γ₁ * γ₂) := by ring
    rw [hid]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hlt))
      (sub_pos.mpr (by nlinarith [hγ₁.1, hγ₁.2, hγ₂.1, hγ₂.2]))
  have harg : 1 - 4 * γ₂ / (1 + γ₂) ^ 2 * (1 - ρ) ^ 2 <
      1 - 4 * γ₁ / (1 + γ₁) ^ 2 * (1 - ρ) ^ 2 := by
    nlinarith [mul_pos hdiff (sq_pos_of_pos (sub_pos.mpr hρ.2))]
  have hmem := decayFactor_mem_Ioo hγ₂.1 hγ₂.2 hρ.1 hρ.2
  rw [decayFactor_def, mem_Ioo, Real.sqrt_pos] at hmem
  dsimp only; rw [decayFactor_def, decayFactor_def]; exact Real.sqrt_lt_sqrt hmem.1.le harg

/-- Strict monotonicity (increasing in $\rho$) of $\alpha(\gamma, \rho)$ on $[0, 1)$ for fixed
$\gamma \in (0, 1)$ (`Remark 3.6`). -/
theorem decayFactor_strictMonoOn_rho {γ : ℝ} (hγ : γ ∈ Ioo 0 1) :
    StrictMonoOn (fun ρ ↦ decayFactor γ ρ) (Ico 0 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hsq : (1 - ρ₂) ^ 2 < (1 - ρ₁) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2, hρ₂.1, hρ₂.2]
  have h4γ : 0 < 4 * γ / (1 + γ) ^ 2 :=
    div_pos (mul_pos (by norm_num) hγ.1) (sq_pos_of_pos (by linarith [hγ.1]))
  have hmem := decayFactor_mem_Ioo hγ.1 hγ.2 hρ₁.1 hρ₁.2
  rw [decayFactor_def, mem_Ioo, Real.sqrt_pos] at hmem
  dsimp only; rw [decayFactor_def, decayFactor_def]
  exact Real.sqrt_lt_sqrt hmem.1.le (by nlinarith)

/-- Asymptotic limit $\lim_{(\gamma, \rho) \to (1, 0)} \alpha(\gamma, \rho) = 0$ (`Remark 3.6`). -/
theorem tendsto_decayFactor_zero :
    Tendsto (fun p : ℝ × ℝ ↦ decayFactor p.1 p.2) (𝓝 (1, 0)) (𝓝 0) := by
  have harg : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - 4 * p.1 / (1 + p.1) ^ 2 * (1 - p.2) ^ 2)
      (1, 0) :=
    continuousAt_const.sub ((ContinuousAt.div (continuousAt_const.mul continuousAt_fst)
      ((continuousAt_const.add continuousAt_fst).pow 2) (by norm_num)).mul
      ((continuousAt_const.sub continuousAt_snd).pow 2))
  have hfun : (fun p : ℝ × ℝ ↦ decayFactor p.1 p.2) =
      fun p : ℝ × ℝ ↦ Real.sqrt (1 - 4 * p.1 / (1 + p.1) ^ 2 * (1 - p.2) ^ 2) :=
    funext fun p ↦ decayFactor_def p.1 p.2
  have h0 : Real.sqrt (1 - 4 * (1 : ℝ) / (1 + 1) ^ 2 * (1 - 0 : ℝ) ^ 2) = 0 := by norm_num
  rw [hfun]; simpa only [Function.comp_def, h0] using
    (Real.continuous_sqrt.continuousAt.comp harg).tendsto

/-! ### Convolution $L^2 * L^1 \to L^2$ and Mallat's Integral Inequality (Lemma 3.4) -/

private lemma eLpNorm_conv_le_L2_L1 {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    eLpNorm ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) 2 volume ≤
      eLpNorm g 1 volume * eLpNorm (⇑f) 2 volume := by
  have hsymm : ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) =
      (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑f)) :=
    convolution_symm (ContinuousLinearMap.mul ℂ ℂ)
      (ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a)
  have hmul_le : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  calc eLpNorm ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) 2 volume
      = eLpNorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑f)) 2 volume := by rw [hsymm]
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm g 1 volume * eLpNorm (⇑f) 2 volume :=
        eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ) hg.aestronglyMeasurable
          (Lp.aestronglyMeasurable f) (by norm_num)
    _ ≤ 1 * eLpNorm g 1 volume * eLpNorm (⇑f) 2 volume := by gcongr
    _ = eLpNorm g 1 volume * eLpNorm (⇑f) 2 volume := by rw [one_mul]

private lemma memLp_convL2OfL1 {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    MemLp ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) 2 volume :=
  memLp_iff.mpr <| (eLpNorm_conv_le_L2_L1 f g hg).trans_lt <|
    ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top (Lp.memLp f).eLpNorm_lt_top

private def convL2OfL1 {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) : L2Signal d :=
  (memLp_convL2OfL1 f g hg).toLp ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g)

private lemma coeFn_convL2OfL1 {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    (convL2OfL1 f g hg : Eucl d → ℂ) =ᵐ[volume]
      ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) :=
  (memLp_convL2OfL1 f g hg).coeFn_toLp

private lemma ae_convolutionExistsAt_L2_L1 {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    ∀ᵐ x : Eucl d ∂volume, ConvolutionExistsAt (⇑f) g x (ContinuousLinearMap.mul ℂ ℂ) volume := by
  let G : Eucl d → ℝ≥0∞ := fun t ↦ ‖g t‖ₑ
  let F : Eucl d → ℝ≥0∞ := fun t ↦ ‖f t‖ₑ
  have hG : AEMeasurable G volume := hg.aestronglyMeasurable.eNorm
  have hF : AEMeasurable F volume := (Lp.aestronglyMeasurable f).eNorm
  have hG_lt : ∫⁻ y : Eucl d, G y ≠ ⊤ :=
    (eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable ▸
      (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top).ne
  have hF_sq_lt : ∫⁻ x : Eucl d, F x ^ 2 ≠ ⊤ := by
    have h2 : eLpNorm (⇑f) 2 volume ≠ ⊤ := (Lp.memLp f).eLpNorm_lt_top.ne
    have hpow := eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞)) (by simp) (by simp)
      (Lp.aestronglyMeasurable f)
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hpow
    rw [hpow] at h2
    exact fun htop ↦ h2 (htop ▸ ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2))
  have hconv_lt : ∫⁻ x : Eucl d, (G ⋆ₗ[volume] F) x ^ 2 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hG_lt) hF_sq_lt)
      (lintegral_lconvolution_sq_le hG hF)
  filter_upwards [ae_lt_top' ((aemeasurable_lconvolution hG hF).pow_const 2) hconv_lt] with x hx
  have hlt : (G ⋆ₗ[volume] F) x < ⊤ := by
    by_contra htop
    rw [top_le_iff.mp (not_lt.mp htop), ENNReal.top_pow two_ne_zero] at hx; exact lt_irrefl ⊤ hx
  refine ⟨(Lp.aestronglyMeasurable f).mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (∫⁻ u : Eucl d, ‖f u * g (x - u)‖ₑ) = (G ⋆ₗ[volume] F) x := by
    rw [lconvolution_def, ← lintegral_sub_left_eq_self (fun y : Eucl d ↦ G y * F (-y + x)) x]
    exact lintegral_congr fun u ↦ by simp only [G, F, eNorm_mul, neg_sub, sub_add_cancel, mul_comm]
  exact hcongr ▸ hlt

private lemma convL2OfL1_add {d : ℕ} (f₁ f₂ : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    convL2OfL1 (f₁ + f₂) g hg = convL2OfL1 f₁ g hg + convL2OfL1 f₂ g hg := by
  have hcongr := convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ)
    (Lp.coeFn_add f₁ f₂) (ae_eq_refl g)
  rw [Lp.ext_iff]
  filter_upwards [coeFn_convL2OfL1 (f₁ + f₂) g hg,
    Lp.coeFn_add (convL2OfL1 f₁ g hg) (convL2OfL1 f₂ g hg), coeFn_convL2OfL1 f₁ g hg,
    coeFn_convL2OfL1 f₂ g hg, ae_convolutionExistsAt_L2_L1 f₁ g hg,
    ae_convolutionExistsAt_L2_L1 f₂ g hg] with x hfg hadd hfx1 hfx2 hx1 hx2
  have hsum : ((⇑f₁ + ⇑f₂) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x =
      ((⇑f₁) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x +
        ((⇑f₂) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x := by
    simp only [convolution_def, Pi.add_apply, map_add, add_apply]; exact integral_add hx1 hx2
  rw [hfg, hadd, Pi.add_apply, hfx1, hfx2, congrFun hcongr x, hsum]

private lemma convL2OfL1_smul {d : ℕ} (c : ℂ) (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) : convL2OfL1 (c • f) g hg = c • convL2OfL1 f g hg := by
  have hcongr := convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ)
    (Lp.coeFn_smul c f) (ae_eq_refl g)
  rw [Lp.ext_iff]
  filter_upwards [coeFn_convL2OfL1 (c • f) g hg, Lp.coeFn_smul c (convL2OfL1 f g hg),
    coeFn_convL2OfL1 f g hg] with x hcf hsmul hfx
  rw [hcf, hsmul, Pi.smul_apply, hfx, congrFun hcongr x, smul_convolution, Pi.smul_apply]

private lemma norm_convL2OfL1_le_l1 {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) : ‖convL2OfL1 f g hg‖ ≤ (∫ x : Eucl d, ‖g x‖) * ‖f‖ := by
  have he : eLpNorm (⇑(convL2OfL1 f g hg)) 2 volume ≤ eLpNorm g 1 volume * eLpNorm (⇑f) 2 volume :=
    (eLpNorm_congr_ae (coeFn_convL2OfL1 f g hg)).trans_le (eLpNorm_conv_le_L2_L1 f g hg)
  have hfin : eLpNorm g 1 volume * eLpNorm (⇑f) 2 volume ≠ ⊤ := ENNReal.mul_ne_top
    (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top.ne (Lp.memLp f).eLpNorm_lt_top.ne
  have h1 : (eLpNorm g 1 volume).toReal = ∫ x : Eucl d, ‖g x‖ := by
    rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  rw [Lp.norm_def, Lp.norm_def, ← h1, ← ENNReal.toReal_mul]
  exact (ENNReal.toReal_le_toReal (Lp.memLp _).eLpNorm_lt_top.ne hfin).mpr he

private def convL2OfL1CLM {d : ℕ} (g : Eucl d → ℂ) (hg : Integrable g volume) :
    L2Signal d →L[ℂ] L2Signal d :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ convL2OfL1 f g hg, map_add' := fun f₁ f₂ ↦ convL2OfL1_add f₁ f₂ g hg
      map_smul' := fun c f ↦ convL2OfL1_smul c f g hg }
    (∫ x : Eucl d, ‖g x‖) (fun f ↦ norm_convL2OfL1_le_l1 f g hg)

private lemma memLp_fourier_L1_top {d : ℕ} (g : Eucl d → ℂ) (hg : Integrable g volume) :
    MemLp (𝓕 g) ∞ (volume : Measure (Eucl d)) :=
  memLp_iff.mpr <| (TauCeti.eLpNorm_fourier_top_le g).trans_lt
    (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top

private lemma convL2OfL1_schwartz {d : ℕ} (φ : 𝓢(Eucl d, ℂ)) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    convL2OfL1 (φ.toLp 2 volume) g hg =
      Lp.fourierMultiplierCLM ℂ ((memLp_fourier_L1_top g hg).toLp (𝓕 g)) (φ.toLp 2 volume) := by
  let m : Lp ℂ ∞ (volume : Measure (Eucl d)) := (memLp_fourier_L1_top g hg).toLp (𝓕 g)
  apply (Lp.fourierTransformₗᵢ (Eucl d) ℂ).injective
  have hconv_eq := convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ)
    (φ.coeFn_toLp 2 volume) (ae_eq_refl g)
  have hint_conv := φ.integrable.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hg
  have hae_conv : (convL2OfL1 (φ.toLp 2 volume) g hg : Eucl d → ℂ) =ᵐ[volume]
      ((⇑φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) :=
    hconv_eq ▸ coeFn_convL2OfL1 (φ.toLp 2 volume) g hg
  have hmem_conv : MemLp ((⇑φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) 2 volume :=
    (Lp.memLp (convL2OfL1 (φ.toLp 2 volume) g hg)).ae_eq hae_conv
  have htoLp_eq : convL2OfL1 (φ.toLp 2 volume) g hg =
      hmem_conv.toLp ((⇑φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) :=
    Lp.ext_iff.mpr (hae_conv.trans hmem_conv.coeFn_toLp.symm)
  change 𝓕 (convL2OfL1 (φ.toLp 2 volume) g hg) = 𝓕 (Lp.fourierMultiplierCLM ℂ m (φ.toLp 2 volume))
  rw [htoLp_eq, Lp.fourier_fourierMultiplierCLM, SchwartzMap.toLp_fourier_eq, Lp.ext_iff]
  filter_upwards [hint_conv.coeFn_fourier_toLp hmem_conv,
    Lp.coeFn_lpSMul (r := 2) m ((𝓕 φ).toLp 2 volume),
    (memLp_fourier_L1_top g hg).coeFn_toLp, (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', h3, h4, smul_eq_mul, mul_comm,
    Real.fourier_mul_convolution_eq φ.integrable hg ξ]; rfl

private lemma convL2OfL1_eq_fourierMultiplierCLM {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    convL2OfL1 f g hg = Lp.fourierMultiplierCLM ℂ ((memLp_fourier_L1_top g hg).toLp (𝓕 g)) f := by
  let m : Lp ℂ ∞ (volume : Measure (Eucl d)) := (memLp_fourier_L1_top g hg).toLp (𝓕 g)
  change convL2OfL1CLM g hg f = Lp.fourierMultiplierCLM ℂ m f
  exact DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (convL2OfL1CLM g hg).continuous (Lp.fourierMultiplierCLM ℂ m).continuous)
    fun φ ↦ convL2OfL1_schwartz φ g hg

private lemma fourier_convL2OfL1 {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    (𝓕 (convL2OfL1 f g hg) : L2Signal d) =ᵐ[volume]
      fun ξ : Eucl d ↦ (𝓕 f : L2Signal d) ξ * 𝓕 g ξ := by
  rw [convL2OfL1_eq_fourierMultiplierCLM f g hg, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) ((memLp_fourier_L1_top g hg).toLp (𝓕 g)) (𝓕 f),
    (memLp_fourier_L1_top g hg).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul, mul_comm]

private lemma integrable_fourier_sq_mul_L1_sq {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) volume := by
  have hf_int := integrable_norm_sq_l2Signal (𝓕 f)
  refine Integrable.mono' (hf_int.mul_const ((∫ x : Eucl d, ‖g x‖) ^ 2))
    (hf_int.aestronglyMeasurable.mul (hg.continuous_fourier.norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm g ξ) 2) (by positivity)

private lemma norm_convL2OfL1_sq {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) :
    ‖convL2OfL1 f g hg‖ ^ 2 = ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq (convL2OfL1 f g hg), norm_sq_l2Signal]
  exact integral_congr_ae ((fourier_convL2OfL1 f g hg).mono fun ξ hξ ↦ by
    dsimp only; rw [hξ, norm_mul, mul_pow])

private lemma integrable_norm_sq_mul_one_sub_fourier {d : ℕ} (u : L2Signal d) (g : Eucl d → ℂ)
    (hg : Integrable g volume) (ν : Eucl d) :
    Integrable (fun ξ : Eucl d ↦ ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2))
      volume := by
  have hf_int := integrable_norm_sq_l2Signal (𝓕 u)
  let M : ℝ := 1 + (∫ x : Eucl d, ‖g x‖) ^ 2
  have hcont : Continuous fun ξ : Eucl d ↦ 1 - ‖𝓕 g (ξ - ν)‖ ^ 2 := continuous_const.sub
    ((hg.continuous_fourier.comp (continuous_id.sub continuous_const)).norm.pow 2)
  refine Integrable.mono' (hf_int.mul_const M)
    (hf_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
  have hbd : ‖1 - ‖𝓕 g (ξ - ν)‖ ^ 2‖ ≤ M := by
    have h1 : ‖𝓕 g (ξ - ν)‖ ^ 2 ≤ (∫ x : Eucl d, ‖g x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm g (ξ - ν)) 2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [sq_nonneg ‖𝓕 g (ξ - ν)‖, sq_nonneg (∫ x : Eucl d, ‖g x‖)]
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)

private lemma modulate_integrable {d : ℕ} (g : Eucl d → ℂ) (hg : Integrable g volume)
    (ν : Eucl d) : Integrable (fun x : Eucl d ↦ 𝐞 (⟪x, ν⟫_ℝ) • g x) volume :=
  hg.mono ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_id.inner continuous_const))).aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by simp [Circle.norm_smul])

private lemma fourier_modulate {d : ℕ} (g : Eucl d → ℂ) (ν ξ : Eucl d) :
    𝓕 (fun x : Eucl d ↦ 𝐞 (⟪x, ν⟫_ℝ) • g x) ξ = 𝓕 g (ξ - ν) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Circle.smul_def, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Real.fourierChar_apply, Real.fourierChar_apply,
    Real.fourierChar_apply, ← Complex.exp_add, inner_sub_right]
  congr 2; push_cast; ring

private lemma integral_fourier_sq_mul_one_sub {d : ℕ} (u : L2Signal d) (h : Eucl d → ℂ)
    (hh : Integrable h volume) :
    (∫ ξ : Eucl d, ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 h ξ‖ ^ 2)) =
      ‖u‖ ^ 2 - ‖convL2OfL1 u h hh‖ ^ 2 := by
  have hsub : (fun ξ : Eucl d ↦ ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 h ξ‖ ^ 2)) =
      fun ξ ↦ ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 - ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * ‖𝓕 h ξ‖ ^ 2 := by
    ext ξ; ring
  rw [congr_arg (integral volume) hsub, integral_sub (integrable_norm_sq_l2Signal _)
    (integrable_fourier_sq_mul_L1_sq u h hh), ← norm_sq_l2Signal, Lp.norm_fourier_eq,
    norm_convL2OfL1_sq u h hh]

/-- Mallat's integral inequality for $L^2(\mathbb{R}^d)$ signals and nonnegative integrable kernels
(`Lemma 3.4`): for $f \in L^2(\mathbb{R}^d)$, nonnegative $g \in L^1(\mathbb{R}^d)$, and
$\nu \in \mathbb{R}^d$, both integrands are integrable and
$\int |\mathcal{F}(|f|)(\xi)|^2 (1 - |\widehat{g}(\xi)|^2)\,\mathrm{d}\xi \le
\int |\widehat{f}(\xi)|^2 (1 - |\widehat{g}(\xi - \nu)|^2)\,\mathrm{d}\xi$. -/
theorem mallat_integral_le {d : ℕ} (f : L2Signal d) (g : Eucl d → ℂ)
    (hg_int : Integrable g volume) (hg_nn : ∀ x : Eucl d, 0 ≤ (g x).re ∧ (g x).im = 0)
    (ν : Eucl d) :
    Integrable (fun ξ : Eucl d ↦
      ‖(𝓕 (modulusL2 f) : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g ξ‖ ^ 2)) volume ∧
    Integrable (fun ξ : Eucl d ↦
      ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2)) volume ∧
    (∫ ξ : Eucl d, ‖(𝓕 (modulusL2 f) : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g ξ‖ ^ 2)) ≤
      ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2) := by
  have hint_lhs : Integrable (fun ξ : Eucl d ↦
      ‖(𝓕 (modulusL2 f) : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g ξ‖ ^ 2)) volume := by
    simpa only [sub_zero] using integrable_norm_sq_mul_one_sub_fourier (modulusL2 f) g hg_int 0
  refine ⟨hint_lhs, integrable_norm_sq_mul_one_sub_fourier f g hg_int ν, ?_⟩
  let g_mod : Eucl d → ℂ := fun x ↦ 𝐞 (⟪x, ν⟫_ℝ) • g x
  have hg_mod_int : Integrable g_mod volume := modulate_integrable g hg_int ν
  have hnorm_conv : ‖convL2OfL1 f g_mod hg_mod_int‖ ≤
      ‖convL2OfL1 (modulusL2 f) g hg_int‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sq_l2Signal, norm_sq_l2Signal]
    refine integral_mono_ae (integrable_norm_sq_l2Signal _) (integrable_norm_sq_l2Signal _) ?_
    filter_upwards [coeFn_convL2OfL1 f g_mod hg_mod_int,
      coeFn_convL2OfL1 (modulusL2 f) g hg_int] with x hfx hmx
    rw [hfx, hmx]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    let h₁ : Eucl d → ℂ := fun t ↦ f t * g_mod (x - t)
    let h₂ : Eucl d → ℂ := fun t ↦ (modulusL2 f) t * g (x - t)
    let h_real : Eucl d → ℝ := fun t ↦ ‖f t‖ * ‖g (x - t)‖
    change ‖∫ t : Eucl d, h₁ t‖ ≤ ‖∫ t : Eucl d, h₂ t‖
    by_cases h1_int : Integrable h₁ volume
    · have hg_coe : ∀ y : Eucl d, g y = ((‖g y‖ : ℝ) : ℂ) := fun y ↦ by
        have hre : g y = (((g y).re : ℝ) : ℂ) := Complex.ext rfl (hg_nn y).2
        have hnorm : ‖g y‖ = (g y).re := by
          conv_lhs => rw [hre]; rw [Complex.norm_real, Real.norm_of_nonneg (hg_nn y).1]
        exact hnorm ▸ hre
      have h2_ae : h₂ =ᵐ[volume] fun t : Eucl d ↦ ((h_real t : ℝ) : ℂ) :=
        (coeFn_modulusL2 f).mono fun t ht ↦ by
          dsimp only [h₂, h_real]; rw [ht]
          conv_lhs => rw [hg_coe (x - t)]; rw [← Complex.ofReal_mul]
      rw [(integral_congr_ae h2_ae).trans (integral_complex_ofReal), Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun t ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc ‖∫ t : Eucl d, h₁ t‖ ≤ ∫ t : Eucl d, ‖h₁ t‖ := norm_integral_le_integral_norm h₁
        _ = ∫ t : Eucl d, h_real t := integral_congr_ae (Eventually.of_forall fun t ↦ by
            dsimp only [h₁, g_mod, h_real]; rw [norm_mul, Circle.norm_smul])
    · rw [integral_undef h1_int, norm_zero]; exact norm_nonneg _
  have hlhs_eq :=
    (integral_fourier_sq_mul_one_sub (modulusL2 f) g hg_int).trans (by rw [norm_modulusL2])
  have hrhs_eq : (∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2)) =
      ‖f‖ ^ 2 - ‖convL2OfL1 f g_mod hg_mod_int‖ ^ 2 := by
    simp_rw [← fourier_modulate g ν]; exact integral_fourier_sq_mul_one_sub f g_mod hg_mod_int
  rw [hlhs_eq, hrhs_eq]; linarith [pow_le_pow_left₀ (norm_nonneg _) hnorm_conv 2]

/-! ### Frequency Gap, Scaling, and Theorem 3.5 Integral Upper Bounds -/

/-- Frequency-gap vanishing (`Equation (frequency gap)`): under `IsConeAnnulusLocalized Ψ κ r γ ρ`,
every high-pass filter $\psi \in \Psi$ has $\widehat{\psi}(\xi) = 0$ on $B_{r_1}(0)$, and in a
scattering filter bank $|\widehat{\chi}(\xi)|^2 = 1$ almost everywhere on $B_{r_1}(0)$. -/
theorem frequencyGap_ae_vanish {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) :
    (∀ ψ ∈ Ψ, ∀ ξ ∈ Metric.ball (0 : Eucl d) (r 1), 𝓕 (⇑ψ.1) ξ = 0) ∧
      (∀ᵐ ξ : Eucl d ∂volume, ξ ∈ Metric.ball (0 : Eucl d) (r 1) → ‖𝓕 (⇑χ.1) ξ‖ ^ 2 = 1) := by
  rw [isConeAnnulusLocalized_def] at hloc
  rcases hloc with ⟨-, -, -, -, hr_mono, -, -, Ψpart, -, hΨ_eq, hsupp⟩
  have hvan : ∀ ψ ∈ Ψ, ∀ ξ ∈ Metric.ball (0 : Eucl d) (r 1), 𝓕 (⇑ψ.1) ξ = 0 := by
    intro ψ hψ ξ hξ
    rw [hΨ_eq, mem_iUnion₂] at hψ; rcases hψ with ⟨j, hj, hψj⟩
    rcases hsupp j (mem_Ici.mp hj) ψ hψj with ⟨A, hA⟩
    rw [Metric.mem_ball, dist_zero_right] at hξ
    have hr_le : r 1 ≤ r j := hr_mono.monotoneOn (mem_Ici.mpr le_rfl) hj (mem_Ici.mp hj)
    by_contra hne
    have hmem := (hA (subset_tsupport _ (Function.mem_support.mpr hne))).2
    rw [mem_sphericalShell_zero_iff] at hmem; linarith
  refine ⟨hvan, ?_⟩
  filter_upwards [littlewoodPaley_ae χ Ψ] with ξ hlp hξ
  have hzero : (fun ψ : Ψ ↦ ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) = fun _ ↦ 0 := by
    ext ψ; rw [hvan ψ.1 ψ.2 ξ hξ, norm_zero, zero_pow two_ne_zero]
  rw [hzero] at hlp; linarith [(hasSum_zero.unique hlp).symm]

private lemma scaleKernel_fourier {d : ℕ} (ϑ : Eucl d → ℂ) (hϑ_int : Integrable ϑ volume)
    (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0) {c : ℝ} (hc : 0 < c) :
    let ϑc : Eucl d → ℂ := fun x ↦ ((c ^ (-(d : ℤ)) : ℝ) : ℂ) * ϑ (c⁻¹ • x)
    Integrable ϑc volume ∧ (∀ x : Eucl d, 0 ≤ (ϑc x).re ∧ (ϑc x).im = 0) ∧
      ∀ ξ : Eucl d, 𝓕 ϑc ξ = 𝓕 ϑ (c • ξ) := by
  intro ϑc
  refine ⟨(hϑ_int.comp_smul (inv_ne_zero hc.ne')).const_mul _, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · dsimp only [ϑc]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, (hϑ_nn _).2,
      mul_zero]
    exact ⟨mul_nonneg (zpow_pos hc _).le (hϑ_nn _).1, rfl⟩
  · rw [Real.fourier_eq, Real.fourier_eq]
    have hfun : (fun x : Eucl d ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • ϑc x) =
        fun x : Eucl d ↦ ((c ^ (-(d : ℤ)) : ℝ) : ℂ) * (𝐞 (-⟪c⁻¹ • x, c • ξ⟫_ℝ) • ϑ (c⁻¹ • x)) := by
      ext x
      have hinner : ⟪c⁻¹ • x, c • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
          inv_mul_cancel₀ hc.ne', one_mul]
      rw [hinner, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; dsimp only [ϑc]; ring
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul volume (fun y : Eucl d ↦ 𝐞 (-⟪y, c • ξ⟫_ℝ) • ϑ y) c⁻¹]
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hc d), zpow_neg,
      zpow_natCast, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_pos hc d).ne', Complex.ofReal_one, one_mul]

private lemma integrable_fourier_sq_mul_one_sub_scaled {d : ℕ} (f : L2Signal d)
    (ϑ : Eucl d → ℂ) (hϑ_int : Integrable ϑ volume) (s : ℝ) :
    Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (s • ξ)‖ ^ 2))
      volume := by
  have hf_int := integrable_norm_sq_l2Signal (𝓕 f)
  let M : ℝ := 1 + (∫ x : Eucl d, ‖ϑ x‖) ^ 2
  have hcont : Continuous fun ξ : Eucl d ↦ 1 - ‖𝓕 ϑ (s • ξ)‖ ^ 2 :=
    continuous_const.sub ((hϑ_int.continuous_fourier.comp (continuous_const_smul s)).norm.pow 2)
  refine Integrable.mono' (hf_int.mul_const M)
    (hf_int.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun ξ ↦ ?_)
  have hbd : ‖1 - ‖𝓕 ϑ (s • ξ)‖ ^ 2‖ ≤ M := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm ϑ (s • ξ)) 2
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [sq_nonneg ‖𝓕 ϑ (s • ξ)‖,
      sq_nonneg (∫ x : Eucl d, ‖ϑ x‖)]
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left hbd (sq_nonneg _)

private lemma integrable_mul_fourier_filter_sq {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {w : Eucl d → ℝ} (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hw_int : Integrable w volume) {ψ : FilterFun d} (hψ : ψ ∈ Ψ) :
    Integrable (fun ξ : Eucl d ↦ w ξ * ‖𝓕 (⇑ψ.1) ξ‖ ^ 2) volume := by
  refine Integrable.mono' hw_int
    (hw_int.aestronglyMeasurable.mul
      ((continuous_fourier_filter ψ).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hw_nn ξ) (sq_nonneg _))]
  exact mul_le_of_le_one_right (hw_nn ξ)
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_filter_le_one χ Ψ hψ ξ) 2)

private lemma tsum_set_integral_filter_sq_mul_le {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {w : Eucl d → ℝ} (hw_nn : ∀ ξ, 0 ≤ w ξ)
    (hw_int : Integrable w volume) {a : Ψ → ℝ} (ha_nn : ∀ ψ, 0 ≤ a ψ) (ha_sum : Summable a)
    (ha_le : ∀ ψ : Ψ, a ψ ≤ ∫ ξ : Eucl d, w ξ * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) :
    (∑' ψ : Ψ, a ψ) ≤ ∫ ξ : Eucl d, w ξ := by
  have : Countable Ψ := (IsScatteringFilterBank.countable_filters (χ := χ)).to_subtype
  have hI_eq : ∀ ψ : Ψ, ENNReal.ofReal (∫ ξ : Eucl d, w ξ * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) =
      ∫⁻ ξ : Eucl d, ENNReal.ofReal (w ξ) * ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) := fun ψ ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_mul_fourier_filter_sq χ Ψ hw_nn hw_int ψ.2)
      (Eventually.of_forall fun ξ ↦ mul_nonneg (hw_nn ξ) (sq_nonneg _))]
    exact lintegral_congr fun ξ ↦ ENNReal.ofReal_mul (hw_nn ξ)
  have hw_aemeas : AEMeasurable (fun ξ : Eucl d ↦ ENNReal.ofReal (w ξ)) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      hw_int.aestronglyMeasurable.aemeasurable
  have hψ_meas : ∀ ψ : Ψ, Measurable (fun ξ : Eucl d ↦ ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) :=
    fun ψ ↦ ENNReal.continuous_ofReal.measurable.comp
      ((continuous_fourier_filter ψ.1).norm.pow 2).measurable
  have hsum_le := tsum_le_tsum fun ψ ↦ ENNReal.ofReal_le_ofReal (ha_le ψ)
  have hlhs_eq : (∑' ψ : Ψ, ENNReal.ofReal (a ψ)) = ENNReal.ofReal (∑' ψ : Ψ, a ψ) :=
    (hasSum_iff_tsum_ofReal_eq ha_nn (tsum_nonneg ha_nn)).mp ha_sum.hasSum
  have hrhs_le : (∑' ψ : Ψ, ENNReal.ofReal (∫ ξ : Eucl d, w ξ * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) ≤
      ENNReal.ofReal (∫ ξ : Eucl d, w ξ) := by
    simp_rw [hI_eq]
    rw [← lintegral_tsum (f := fun ψ : Ψ ↦ fun ξ : Eucl d ↦
      ENNReal.ofReal (w ξ) * ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2))
      fun ψ ↦ hw_aemeas.mul (hψ_meas ψ).aemeasurable]
    have hcongr1 := lintegral_congr (μ := volume) fun ξ : Eucl d ↦
      (ENNReal.tsum_mul_left (f := fun ψ : Ψ ↦ ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2))
        (a := ENNReal.ofReal (w ξ)))
    have hle_lp : (∫⁻ ξ : Eucl d, ENNReal.ofReal (w ξ) *
        ∑' ψ : Ψ, ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) ≤
        ∫⁻ ξ : Eucl d, ENNReal.ofReal (w ξ) := by
      refine lintegral_mono_ae ?_; filter_upwards [littlewoodPaley_ae χ Ψ] with ξ hlp
      have hχ_sq : ‖𝓕 (⇑χ.1) ξ‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_window_le_one χ Ψ ξ) 2
      rw [(hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) (sub_nonneg.mpr hχ_sq)).mp hlp]
      exact mul_le_of_le_one_right'
        (ENNReal.ofReal_le_one.mpr (by linarith [sq_nonneg ‖𝓕 (⇑χ.1) ξ‖]))
    rw [hcongr1]
    exact hle_lp.trans (ofReal_integral_eq_lintegral_ofReal hw_int
      (Eventually.of_forall hw_nn)).symm.le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hw_nn)).mp
    (hlhs_eq ▸ hsum_le.trans hrhs_le)

private lemma energyRemainder_integral_succ_step {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (ϑ : Eucl d → ℂ) (hϑ_int : Integrable ϑ volume)
    (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0) (η : ℝ → ℝ)
    (hη_anti : AntitoneOn η (Ici 0)) (hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1)
    (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖) {C : ℝ} (hC : 0 < C) {N : ℕ} (hN : 1 ≤ N)
    (ih : ∀ g : L2Signal d, energyRemainder Ψ N g ≤
      ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 *
        (1 - ‖𝓕 ϑ ((C * decayFactor γ ρ ^ (N - 1)) • ξ)‖ ^ 2))
    (f : L2Signal d) :
    energyRemainder Ψ (N + 1) f ≤
      ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
        (1 - ‖𝓕 ϑ ((C * decayFactor γ ρ ^ N) • ξ)‖ ^ 2) := by
  obtain ⟨hα_mem, ν, hν⟩ := exists_center_coneAnnulusLocalized hloc
  let α := decayFactor γ ρ; let c : ℝ := C * α ^ (N - 1)
  have hc_pos : 0 < c := mul_pos hC (pow_pos hα_mem.1 _)
  let ϑc : Eucl d → ℂ := fun x ↦ ((c ^ (-(d : ℤ)) : ℝ) : ℂ) * ϑ (c⁻¹ • x)
  obtain ⟨hϑc_int, hϑc_nn, hϑc_F⟩ := scaleKernel_fourier ϑ hϑ_int hϑ_nn hc_pos
  let w : Eucl d → ℝ := fun ξ ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ ((C * α ^ N) • ξ)‖ ^ 2)
  have hw_nn : ∀ ξ : Eucl d, 0 ≤ w ξ := fun ξ ↦ by
    have hη := hη_range ‖(C * α ^ N) • ξ‖ (norm_nonneg _)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by rw [hϑ_rad]; nlinarith [hη.1, hη.2]))
  have hw_int : Integrable w volume := integrable_fourier_sq_mul_one_sub_scaled f ϑ hϑ_int _
  have ha_summ : Summable (fun ψ : Ψ ↦ energyRemainder Ψ N (stepPropagator ψ.1 f)) :=
    Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ N _)
      (fun ψ ↦ energyRemainder_le_norm_sq χ Ψ (subset_insert χ Ψ) N _)
      (summable_stepPropagator_norm_sq χ Ψ (subset_insert χ Ψ) f).1
  have ha_le : ∀ ψ : Ψ,
      energyRemainder Ψ N (stepPropagator ψ.1 f) ≤ ∫ ξ : Eucl d, w ξ * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := by
    intro ψ
    have h1 : energyRemainder Ψ N (stepPropagator ψ.1 f) ≤
        ∫ ξ : Eucl d, ‖(𝓕 (modulusL2 (convL2 f ψ.1)) : L2Signal d) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑc ξ‖ ^ 2) := by
      have ih_ψ := ih (stepPropagator ψ.1 f); rw [stepPropagator_apply] at ih_ψ ⊢
      refine ih_ψ.trans_eq (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_))
      dsimp only [ϑc, c, α]; rw [hϑc_F]
    have hmal := mallat_integral_le (convL2 f ψ.1) ϑc hϑc_int hϑc_nn (ν ψ)
    have hconv_eq : (fun ξ : Eucl d ↦ ‖(𝓕 (convL2 f ψ.1) : L2Signal d) ξ‖ ^ 2 *
        (1 - ‖𝓕 ϑc (ξ - ν ψ)‖ ^ 2)) =ᵐ[volume]
        fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑ (c • (ξ - ν ψ))‖ ^ 2) :=
      (fourier_convL2 f ψ.1).mono fun ξ hξ ↦ by
        dsimp only; rw [hξ, norm_mul, mul_pow, hϑc_F, mul_assoc]
    have hpt : ∀ ξ : Eucl d,
        ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (c • (ξ - ν ψ))‖ ^ 2) ≤
          w ξ * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := fun ξ ↦ by
      by_cases hψ0 : 𝓕 (⇑ψ.1.1) ξ = 0
      · simp [hψ0]
      · have hdist := hν ψ ξ (subset_tsupport _ (Function.mem_support.mpr hψ0))
        have hcα : c * α = C * α ^ N := by
          dsimp only [c]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hN]
        have hnorm_le : ‖c • (ξ - ν ψ)‖ ≤ ‖(C * α ^ N) • ξ‖ := by
          calc ‖c • (ξ - ν ψ)‖ = c * ‖ξ - ν ψ‖ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
            _ ≤ c * (α * ‖ξ‖) := mul_le_mul_of_nonneg_left hdist hc_pos.le
            _ = ‖(C * α ^ N) • ξ‖ := by
                rw [← mul_assoc, hcα, norm_smul,
                  Real.norm_of_nonneg (mul_pos hC (pow_pos hα_mem.1 N)).le]
        have hη_le : ‖𝓕 ϑ ((C * α ^ N) • ξ)‖ ≤ ‖𝓕 ϑ (c • (ξ - ν ψ))‖ := by
          rw [hϑ_rad, hϑ_rad]
          exact hη_anti (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg _)) hnorm_le
        have hdiff_le : 1 - ‖𝓕 ϑ (c • (ξ - ν ψ))‖ ^ 2 ≤ 1 - ‖𝓕 ϑ ((C * α ^ N) • ξ)‖ ^ 2 := by
          linarith [pow_le_pow_left₀ (norm_nonneg _) hη_le 2]
        dsimp only [w]
        calc ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (c • (ξ - ν ψ))‖ ^ 2)
            ≤ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
                (1 - ‖𝓕 ϑ ((C * α ^ N) • ξ)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ ((C * α ^ N) • ξ)‖ ^ 2) *
                ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := by ring
    exact (h1.trans hmal.2.2).trans
      ((integral_congr_ae hconv_eq) ▸ integral_mono (hmal.2.1.congr hconv_eq)
        (integrable_mul_fourier_filter_sq χ Ψ hw_nn hw_int ψ.2) hpt)
  rw [energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) N f]
  exact tsum_set_integral_filter_sq_mul_le χ Ψ hw_nn hw_int (fun _ ↦ energyRemainder_nonneg _ _ _)
    ha_summ ha_le

private lemma energyRemainder_one_eq {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (u : L2Signal d) :
    Integrable (fun ξ : Eucl d ↦ ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2))
      volume ∧
    energyRemainder Ψ 1 u =
      ∫ ξ : Eucl d, ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2) := by
  have hsub : (fun ξ : Eucl d ↦ ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) =
      fun ξ ↦ ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 - ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
    ext ξ; ring
  have hint : Integrable (fun ξ : Eucl d ↦
      ‖(𝓕 u : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) volume := by
    rw [hsub]
    exact (integrable_norm_sq_l2Signal (𝓕 u)).sub (integrable_fourier_sq_mul_filter_sq u χ)
  refine ⟨hint, ?_⟩
  have h1 : energyRemainder Ψ 1 u = ‖u‖ ^ 2 - ‖convL2 u χ‖ ^ 2 := by
    rw [energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) 0 u]
    have hterm : (fun ψ : Ψ ↦ energyRemainder Ψ 0 (stepPropagator ψ.1 u)) =
        fun ψ : Ψ ↦ ‖convL2 u ψ.1‖ ^ 2 := by
      ext ψ; rw [energyRemainder_zero, stepPropagator_apply, norm_modulusL2]
    rw [hterm]; exact (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) u).tsum_eq
  rw [h1, congr_arg (integral volume) hsub,
    integral_sub (integrable_norm_sq_l2Signal (𝓕 u)) (integrable_fourier_sq_mul_filter_sq u χ),
    ← norm_sq_l2Signal, Lp.norm_fourier_eq, norm_convL2_sq]

/-- `Moreover` branch of Theorem 3.5 (a.e. gap domination variant): if
$\|\widehat{\vartheta}(\widetilde{C} \xi)\|^2 \le \|\widehat{\chi}(\xi)\|^2$ almost everywhere
(without requiring $\vartheta \in L^2$), then the integral upper bound holds for all $N \ge 1$. -/
theorem energyRemainder_le_integral_of_ae_gap_le {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (ϑ : Eucl d → ℂ) (hϑ_int : Integrable ϑ volume)
    (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0) (η : ℝ → ℝ)
    (hη_anti : AntitoneOn η (Ici 0)) (hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1)
    (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖) {Ctilde : ℝ} (hCtilde : 0 < Ctilde)
    (hle_chi : ∀ᵐ ξ : Eucl d ∂volume, ‖𝓕 ϑ (Ctilde • ξ)‖ ^ 2 ≤ ‖𝓕 (⇑χ.1) ξ‖ ^ 2)
    (f : L2Signal d) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
      (1 - ‖𝓕 ϑ ((Ctilde * decayFactor γ ρ ^ (N - 1)) • ξ)‖ ^ 2)) volume ∧
    energyRemainder Ψ N f ≤
      ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
        (1 - ‖𝓕 ϑ ((Ctilde * decayFactor γ ρ ^ (N - 1)) • ξ)‖ ^ 2) := by
  refine ⟨integrable_fourier_sq_mul_one_sub_scaled f ϑ hϑ_int _, ?_⟩
  revert f; refine Nat.le_induction ?_ ?_ N hN
  · intro f; obtain ⟨hint_chi, h1⟩ := energyRemainder_one_eq χ Ψ f
    rw [Nat.sub_self, pow_zero, mul_one, h1]
    refine integral_mono_ae hint_chi (integrable_fourier_sq_mul_one_sub_scaled f ϑ hϑ_int Ctilde) ?_
    filter_upwards [hle_chi] with ξ hξ
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hξ 1) (sq_nonneg _)
  · intro k hk ih f; simpa only [Nat.add_sub_cancel] using
      energyRemainder_integral_succ_step χ Ψ hloc ϑ hϑ_int hϑ_nn η hη_anti hη_range hϑ_rad
        hCtilde hk ih f

/-- `Moreover` branch of Theorem 3.5 (`ACHA_FuGe25.tex`, line 1222): if
$|\widehat{\vartheta}(\widetilde{C} \xi)| \le |\widehat{\chi}(\xi)|$ everywhere on
$\mathbb{R}^d$, then the integral bound holds for all $N \ge 1$ and $f \in L^2(\mathbb{R}^d)$
without requiring $\vartheta \in L^2(\mathbb{R}^d)$. -/
theorem energyRemainder_le_integral_of_le {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (ϑ : Eucl d → ℂ) (hϑ_int : Integrable ϑ volume)
    (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0) (η : ℝ → ℝ)
    (hη_anti : AntitoneOn η (Ici 0)) (hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1)
    (_hη0 : η 0 = 1) (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖) {Ctilde : ℝ} (hCtilde : 0 < Ctilde)
    (hle_chi : ∀ ξ : Eucl d, ‖𝓕 ϑ (Ctilde • ξ)‖ ≤ ‖𝓕 (⇑χ.1) ξ‖)
    (f : L2Signal d) {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
      (1 - ‖𝓕 ϑ ((Ctilde * decayFactor γ ρ ^ (N - 1)) • ξ)‖ ^ 2)) volume ∧
    energyRemainder Ψ N f ≤
      ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
        (1 - ‖𝓕 ϑ ((Ctilde * decayFactor γ ρ ^ (N - 1)) • ξ)‖ ^ 2) :=
  energyRemainder_le_integral_of_ae_gap_le χ Ψ hloc ϑ hϑ_int hϑ_nn η hη_anti hη_range hϑ_rad
    hCtilde (Eventually.of_forall fun ξ ↦ pow_le_pow_left₀ (norm_nonneg _) (hle_chi ξ) 2) f hN

private lemma volume_real_closedBall_pos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.closedBall (0 : Eucl d) r) :=
  ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne

private lemma step1_bump_filter {d : ℕ} {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ (g : Eucl d → ℂ) (m_g : ℝ), 0 < m_g ∧ Integrable g volume ∧
      (∀ x : Eucl d, 0 ≤ (g x).re ∧ (g x).im = 0) ∧
      (∀ ξ : Eucl d, ‖𝓕 g ξ‖ ≤ 1) ∧
      (∀ ξ : Eucl d, r₁ ≤ ‖ξ‖ → 𝓕 g ξ = 0) ∧
      (∀ ξ ∈ Metric.closedBall (0 : Eucl d) (r₁ / 8), m_g ≤ ‖𝓕 g ξ‖ ^ 2) := by
  let b : ContDiffBump (0 : Eucl d) :=
    { rIn := r₁ / 4, rOut := r₁ / 3
      rIn_pos := div_pos hr₁ (by norm_num)
      rIn_lt_rOut := div_lt_div_of_pos_left hr₁ (by norm_num) (by norm_num) }
  have hb_int : Integrable (fun x : Eucl d ↦ b x) volume :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  let Ib : ℝ := ∫ x : Eucl d, b x
  have hIb_pos : 0 < Ib := by
    have hset : (∫ x in Metric.closedBall (0 : Eucl d) (r₁ / 4), b x) =
        volume.real (Metric.closedBall (0 : Eucl d) (r₁ / 4)) := by
      rw [setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ b.one_of_mem_closedBall hx,
        setIntegral_const, smul_eq_mul, mul_one]
    exact (volume_real_closedBall_pos (div_pos hr₁ (by norm_num))).trans_le
      (hset ▸ setIntegral_le_integral hb_int (Eventually.of_forall b.nonneg'))
  let c₀ : ℝ := (1 + Ib)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (by linarith)
  have hc₀_le_one : c₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc₀_Ib_le : c₀ * Ib ≤ 1 := by
    dsimp only [c₀]; rw [inv_mul_eq_div, div_le_one (by linarith)]; linarith
  let Hfun : Eucl d → ℂ := fun x ↦ ((c₀ * b x : ℝ) : ℂ)
  have hH_cont : Continuous Hfun :=
    Complex.continuous_ofReal.comp (continuous_const.mul b.continuous)
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) Hfun :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (b.contDiff (n := (⊤ : ℕ∞))))
  have hH_supp : HasCompactSupport Hfun :=
    b.hasCompactSupport.comp_left (g := fun y : ℝ ↦ ((c₀ * y : ℝ) : ℂ)) (by simp)
  let H : 𝓢(Eucl d, ℂ) := hH_supp.toSchwartzMap hH_smooth
  let convH : 𝓢(Eucl d, ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) H H
  let gS : 𝓢(Eucl d, ℂ) := 𝓕⁻ convH
  let g : Eucl d → ℂ := ⇑gS
  have hFg_eq : ∀ ξ : Eucl d, 𝓕 g ξ = ∫ t : Eucl d, Hfun t * Hfun (ξ - t) := fun ξ ↦ by
    have h1 : 𝓕 g ξ = (𝓕 gS : 𝓢(Eucl d, ℂ)) ξ := by rw [← SchwartzMap.fourier_coe]
    have h2 : (𝓕 gS : 𝓢(Eucl d, ℂ)) ξ = convH ξ := by
      dsimp only [gS]; rw [FourierTransform.fourier_fourierInv_eq]
    rw [h1, h2]; exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) H H ξ
  have hg_nn : ∀ x : Eucl d, 0 ≤ (g x).re ∧ (g x).im = 0 := fun x ↦ by
    have hgx : g x = 𝓕 (⇑H) (-x) * 𝓕 (⇑H) (-x) := by
      change (𝓕⁻ convH) x = _
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
        ← SchwartzMap.fourier_coe convH]
      dsimp only [convH]
      rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
        ContinuousLinearMap.mul_apply', SchwartzMap.fourier_coe]
    have hconj : starRingEnd ℂ (𝓕 (⇑H) (-x)) = 𝓕 (⇑H) (-x) := by
      rw [Real.fourier_eq, ← integral_conj, ← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      have hHv : H (-v) = ((c₀ * b v : ℝ) : ℂ) := by
        change Hfun (-v) = _; simp [Hfun, b.neg]
      simp only [Circle.smul_def, smul_eq_mul, map_mul, Real.fourierChar_apply,
        ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, hHv, inner_neg_left]
      congr 2; push_cast; ring
    have hre : 𝓕 (⇑H) (-x) = (((𝓕 (⇑H) (-x)).re : ℝ) : ℂ) :=
      Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj)
    rw [hgx, hre, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_self_nonneg _, rfl⟩
  have hg_bd : ∀ ξ : Eucl d, ‖𝓕 g ξ‖ ≤ 1 := fun ξ ↦ by
    rw [hFg_eq]
    have hpt_le : ∀ t : Eucl d, ‖Hfun t * Hfun (ξ - t)‖ ≤ c₀ * b t := fun t ↦ by
      dsimp only [Hfun]
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (b.nonneg' t)),
        Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (b.nonneg' (ξ - t)))]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mul_le_mul hc₀_le_one b.le_one
        (b.nonneg' _) zero_le_one) (mul_nonneg hc₀_pos.le (b.nonneg' t))
    have hint_prod : Integrable (fun t : Eucl d ↦ Hfun t * Hfun (ξ - t)) volume :=
      (hb_int.const_mul c₀).mono'
        ((hH_cont.mul (hH_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall hpt_le)
    calc ‖∫ t : Eucl d, Hfun t * Hfun (ξ - t)‖
        ≤ ∫ t : Eucl d, ‖Hfun t * Hfun (ξ - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : Eucl d, c₀ * b t := integral_mono hint_prod.norm (hb_int.const_mul c₀) hpt_le
      _ = c₀ * Ib := integral_const_mul c₀ (fun t ↦ b t)
      _ ≤ 1 := hc₀_Ib_le
  have hg_zero : ∀ ξ : Eucl d, r₁ ≤ ‖ξ‖ → 𝓕 g ξ = 0 := fun ξ hξ ↦ by
    rw [hFg_eq]
    have h0 : (fun t : Eucl d ↦ Hfun t * Hfun (ξ - t)) = fun _ ↦ 0 := by
      ext t; by_cases ht : r₁ / 3 ≤ ‖t‖
      · simp [Hfun, b.zero_of_le_dist (by rw [dist_zero_right]; exact ht)]
      · have hsub : b.rOut ≤ dist (ξ - t) 0 := by
          rw [dist_zero_right]; change r₁ / 3 ≤ ‖ξ - t‖
          have ht_lt : ‖t‖ < r₁ / 3 := lt_of_not_ge ht
          exact (by nlinarith : r₁ / 3 ≤ ‖ξ‖ - ‖t‖).trans (norm_sub_norm_le ξ t)
        simp [Hfun, b.zero_of_le_dist hsub]
    rw [h0, integral_zero]
  let m_g : ℝ := (c₀ ^ 2 * volume.real (Metric.closedBall (0 : Eucl d) (r₁ / 8))) ^ 2
  have hm_g_pos : 0 < m_g := sq_pos_of_pos (mul_pos (sq_pos_of_pos hc₀_pos)
    (volume_real_closedBall_pos (div_pos hr₁ (by norm_num))))
  have hg_pos : ∀ ξ ∈ Metric.closedBall (0 : Eucl d) (r₁ / 8), m_g ≤ ‖𝓕 g ξ‖ ^ 2 := fun ξ hξ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hξ; rw [hFg_eq]
    let fR : Eucl d → ℝ := fun t ↦ c₀ ^ 2 * (b t * b (ξ - t))
    have hfR_eq : (fun t : Eucl d ↦ Hfun t * Hfun (ξ - t)) = fun t ↦ ((fR t : ℝ) : ℂ) := by
      ext t; dsimp only [Hfun, fR]; push_cast; ring
    have hfR_nn : ∀ t : Eucl d, 0 ≤ fR t := fun t ↦
      mul_nonneg (sq_nonneg _) (mul_nonneg (b.nonneg' _) (b.nonneg' _))
    have hfR_int : Integrable fR volume := (hb_int.const_mul (c₀ ^ 2)).mono'
      ((b.continuous.mul (b.continuous.comp (continuous_const.sub continuous_id))).const_mul
        (c₀ ^ 2)).aestronglyMeasurable (Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (hfR_nn t)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (b.nonneg' _) b.le_one)
          (sq_nonneg _))
    have hset : (∫ t in Metric.closedBall (0 : Eucl d) (r₁ / 8), fR t) =
        c₀ ^ 2 * volume.real (Metric.closedBall (0 : Eucl d) (r₁ / 8)) := by
      have hcongr : Set.EqOn fR (fun _ ↦ c₀ ^ 2) (Metric.closedBall (0 : Eucl d) (r₁ / 8)) := by
        intro t ht; rw [Metric.mem_closedBall, dist_zero_right] at ht
        have hbt := b.one_of_mem_closedBall
          (by rw [Metric.mem_closedBall, dist_zero_right]; change ‖t‖ ≤ r₁ / 4; linarith)
        have hbst := b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; change ‖ξ - t‖ ≤ r₁ / 4
          exact (norm_sub_le ξ t).trans (by linarith))
        simp [fR, hbt, hbst]
      rw [setIntegral_congr_fun measurableSet_closedBall hcongr, setIntegral_const,
        smul_eq_mul, mul_comm]
    have hre_ge := hset ▸ setIntegral_le_integral hfR_int (Eventually.of_forall hfR_nn)
    rw [hfR_eq, integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg hfR_nn)]
    exact pow_le_pow_left₀ (by positivity) hre_ge 2
  exact ⟨g, m_g, hm_g_pos, gS.integrable, hg_nn, hg_bd, hg_zero, hg_pos⟩

private lemma volume_ball_le_two_sdiff {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : Eucl d) r) ≤
      2 * volume.real (Metric.ball (0 : Eucl d) r \ Metric.ball (0 : Eucl d) (r / 2)) := by
  have hNontriv : Nontrivial (Eucl d) := ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) ⟨0, NeZero.pos d⟩; simp at h0⟩⟩
  have hBh_eq : volume (Metric.ball (0 : Eucl d) (r / 2)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * volume (Metric.ball (0 : Eucl d) r) := by
    rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
      Measure.addHaar_ball_mul volume (0 : Eucl d) (by norm_num) r, finrank_euclideanSpace_fin]
  have hBh_real : volume.real (Metric.ball (0 : Eucl d) (r / 2)) =
      (1 / 2 : ℝ) ^ d * volume.real (Metric.ball (0 : Eucl d) r) := by
    simp only [Measure.real, hBh_eq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / 2 : ℝ) ^ d)]
  have hpow_le : (1 / 2 : ℝ) ^ d ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (NeZero.ne d)
  rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
    measure_ball_lt_top.ne, hBh_real]
  have hmul : (1 / 2 : ℝ) ^ d * volume.real (Metric.ball (0 : Eucl d) r) ≤
      (1 / 2 : ℝ) * volume.real (Metric.ball (0 : Eucl d) r) :=
    mul_le_mul_of_nonneg_right hpow_le ENNReal.toReal_nonneg
  linarith

private lemma min_w₀_integral_le {d : ℕ} [NeZero d] (w₀ : ℝ → ℝ) (hw₀_pos : ∀ t, 0 < w₀ t)
    (hw₀_anti : Antitone w₀) (hw₀_int : Integrable (fun ξ : Eucl d ↦ w₀ ‖ξ‖) volume)
    (k : ℕ) (hk : 2 ≤ k) :
    Integrable (fun ν : Eucl d ↦ min (w₀ ‖ν‖) (w₀ (k : ℝ))) volume ∧
    ∫ ν : Eucl d, min (w₀ ‖ν‖) (w₀ (k : ℝ)) ≤
      3 * ∫ ν in {ν : Eucl d | (k : ℝ) / 2 ≤ ‖ν‖}, w₀ ‖ν‖ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmin_int : Integrable (fun ν : Eucl d ↦ min (w₀ ‖ν‖) (w₀ (k : ℝ))) volume :=
    hw₀_int.mono (((hw₀_anti.measurable.comp
      (continuous_norm (E := Eucl d)).measurable).min measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun ν ↦ by
        rw [Real.norm_of_nonneg (le_min (hw₀_pos _).le (hw₀_pos _).le),
          Real.norm_of_nonneg (hw₀_pos _).le]; exact min_le_left _ _)
  let B : Set (Eucl d) := Metric.ball (0 : Eucl d) (k : ℝ)
  let Bh : Set (Eucl d) := Metric.ball (0 : Eucl d) ((k : ℝ) / 2)
  let S : Set (Eucl d) := {ν : Eucl d | (k : ℝ) / 2 ≤ ‖ν‖}
  have hB_eq : (∫ ν in B, min (w₀ ‖ν‖) (w₀ (k : ℝ))) = w₀ (k : ℝ) * volume.real B := by
    have hcongr : (∫ ν in B, min (w₀ ‖ν‖) (w₀ (k : ℝ))) = ∫ _ in B, w₀ (k : ℝ) :=
      setIntegral_congr_fun measurableSet_ball fun ν hν ↦ by
        dsimp only [B] at hν; rw [Metric.mem_ball, dist_zero_right] at hν
        exact min_eq_right (hw₀_anti hν.le)
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  have hBc_le : (∫ ν in Bᶜ, min (w₀ ‖ν‖) (w₀ (k : ℝ))) ≤ ∫ ν in S, w₀ ‖ν‖ := by
    have hcongr : (∫ ν in Bᶜ, min (w₀ ‖ν‖) (w₀ (k : ℝ))) = ∫ ν in Bᶜ, w₀ ‖ν‖ :=
      setIntegral_congr_fun measurableSet_ball.compl fun ν hν ↦ by
        dsimp only [B] at hν
        rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hν
        exact min_eq_left (hw₀_anti hν)
    rw [hcongr]
    refine setIntegral_mono_set hw₀_int.integrableOn (Eventually.of_forall fun _ ↦ (hw₀_pos _).le)
      (Eventually.of_forall fun ν hν ↦ ?_)
    have hν' : ν ∉ Metric.ball (0 : Eucl d) (k : ℝ) := hν
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hν'
    change (k : ℝ) / 2 ≤ ‖ν‖; linarith
  have hdiff_le : w₀ (k : ℝ) * volume.real (B \ Bh) ≤ ∫ ν in S, w₀ ‖ν‖ := by
    have h1 : w₀ (k : ℝ) * volume.real (B \ Bh) = ∫ _ in B \ Bh, w₀ (k : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hfin : volume (B \ Bh) < ⊤ := (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
    have h2 : (∫ _ in B \ Bh, w₀ (k : ℝ)) ≤ ∫ ν in B \ Bh, w₀ ‖ν‖ :=
      setIntegral_mono_on (integrableOn_const (s := B \ Bh) (C := w₀ (k : ℝ)) hfin.ne)
        hw₀_int.integrableOn (measurableSet_ball.diff measurableSet_ball) fun ν hν ↦ by
          have hν1 : ν ∈ Metric.ball (0 : Eucl d) (k : ℝ) := hν.1
          rw [Metric.mem_ball, dist_zero_right] at hν1; exact hw₀_anti hν1.le
    have h3 : (∫ ν in B \ Bh, w₀ ‖ν‖) ≤ ∫ ν in S, w₀ ‖ν‖ :=
      setIntegral_mono_set hw₀_int.integrableOn (Eventually.of_forall fun _ ↦ (hw₀_pos _).le)
        (Eventually.of_forall fun ν hν ↦ by
          have hν2 : ν ∉ Metric.ball (0 : Eucl d) ((k : ℝ) / 2) := hν.2
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hν2; exact hν2)
    exact h1 ▸ h2.trans h3
  have hB_le : w₀ (k : ℝ) * volume.real B ≤ 2 * ∫ ν in S, w₀ ‖ν‖ :=
    (mul_le_mul_of_nonneg_left (volume_ball_le_two_sdiff hk_pos) (hw₀_pos _).le).trans
      (by linarith)
  refine ⟨hmin_int, ?_⟩
  rw [← integral_add_compl measurableSet_ball hmin_int, hB_eq]; linarith

private lemma integrable_tsum_nonneg {d : ℕ} {Fn : ℕ → Eucl d → ℝ}
    (hFn_int : ∀ n : ℕ, Integrable (Fn n) volume) (hFn_nn : ∀ n ν, 0 ≤ Fn n ν)
    (hFn_sum : ∀ ν : Eucl d, Summable (fun n ↦ Fn n ν))
    (hFn_bound : ∀ n : ℕ, ∫ ν : Eucl d, Fn n ν ≤ (2 : ℝ)⁻¹ ^ n) :
    Integrable (fun ν : Eucl d ↦ ∑' n : ℕ, Fn n ν) volume := by
  have hsum_meas : AEStronglyMeasurable (fun ν : Eucl d ↦ ∑' n : ℕ, Fn n ν) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (hFn_int n).aestronglyMeasurable)
      (Eventually.of_forall fun ν ↦ (hFn_sum ν).hasSum.tendsto_sum_nat)
  refine ⟨hsum_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq_sum : (fun ν : Eucl d ↦ ‖∑' n : ℕ, Fn n ν‖ₑ) =
      fun ν ↦ ∑' n : ℕ, ENNReal.ofReal (Fn n ν) := by
    ext ν; rw [Real.eNorm_of_nonneg (tsum_nonneg fun n ↦ hFn_nn n ν),
      ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hFn_nn n ν) (hFn_sum ν)]
  rw [heq_sum, lintegral_tsum (f := fun n ν ↦ ENNReal.ofReal (Fn n ν)) fun n ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hFn_int n).aestronglyMeasurable.aemeasurable]
  have hterm_le : ∀ n : ℕ, (∫⁻ ν : Eucl d, ENNReal.ofReal (Fn n ν)) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := fun n ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFn_int n) (Eventually.of_forall (hFn_nn n))]
    exact ENNReal.ofReal_le_ofReal (hFn_bound n)
  calc ∑' n : ℕ, ∫⁻ ν : Eucl d, ENNReal.ofReal (Fn n ν)
      ≤ ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma step2_probability_majorant {d : ℕ} [NeZero d] {δ r₁ α m_g : ℝ} (hδ : 0 < δ)
    (hr₁ : 0 < r₁) (hα0 : 0 < α) (hm_g : 0 < m_g) (ϑ : Eucl d → ℂ)
    (hϑ_int : Integrable ϑ volume) (hϑ_l2 : MemLp ϑ 2 volume) (η : ℝ → ℝ)
    (hη_anti : AntitoneOn η (Ici 0)) (hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1)
    (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖) (g : Eucl d → ℂ) (hg_int : Integrable g volume)
    (hg_bd : ∀ ξ : Eucl d, ‖𝓕 g ξ‖ ≤ 1)
    (hg_pos : ∀ ξ ∈ Metric.closedBall (0 : Eucl d) δ, m_g ≤ ‖𝓕 g ξ‖ ^ 2) :
    ∃ (c : Eucl d → ℝ) (C : ℝ), 0 < C ∧ (∀ ν : Eucl d, 0 ≤ c ν) ∧ Integrable c volume ∧
      (∫ ν : Eucl d, c ν) = 1 ∧
      ∀ ξ : Eucl d, r₁ ≤ ‖ξ‖ →
        ‖𝓕 ϑ ((C * α) • ξ)‖ ^ 2 ≤ ∫ ν : Eucl d, c ν * ‖𝓕 g (ξ - ν)‖ ^ 2 := by
  have hϑ_hat_sq_int : Integrable (fun ξ : Eucl d ↦ η ‖ξ‖ ^ 2) volume := by
    let ϑL2 : L2Signal d := hϑ_l2.toLp ϑ
    refine (integrable_norm_sq_l2Signal (𝓕 ϑL2)).congr ?_
    filter_upwards [fourier_L2_ae_eq_fourier_L1 ϑL2
      (hϑ_int.congr hϑ_l2.coeFn_toLp.symm)] with ξ hξ
    rw [hξ, fourier_congr_ae hϑ_l2.coeFn_toLp ξ, hϑ_rad]
  let w₀ : ℝ → ℝ := fun t ↦ η (max 0 (t - δ)) ^ 2 + Real.exp (-t)
  have hw₀_pos : ∀ t : ℝ, 0 < w₀ t := fun t ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.exp_pos _)
  have hw₀_anti : Antitone w₀ := fun t₁ t₂ ht ↦ by
    have h1 : 0 ≤ max 0 (t₁ - δ) := le_max_left _ _
    have h2 : max 0 (t₁ - δ) ≤ max 0 (t₂ - δ) := max_le_max le_rfl (sub_le_sub_right ht δ)
    exact add_le_add (pow_le_pow_left₀ (hη_range _ (h1.trans h2)).1
      (hη_anti (mem_Ici.mpr h1) (mem_Ici.mpr (h1.trans h2)) h2) 2)
      (Real.exp_le_exp.mpr (neg_le_neg ht))
  have hw₀_int : Integrable (fun ξ : Eucl d ↦ w₀ ‖ξ‖) volume := by
    have hmeas : AEStronglyMeasurable (fun ξ : Eucl d ↦ w₀ ‖ξ‖) volume :=
      (hw₀_anti.measurable.comp (continuous_norm (E := Eucl d)).measurable).aestronglyMeasurable
    have hind : Integrable
        ((Metric.closedBall (0 : Eucl d) (2 * δ)).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (s := Metric.closedBall (0 : Eucl d) (2 * δ)) (C := (1 : ℝ))
        measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
    have hdom := hind.add ((hϑ_hat_sq_int.comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)).add
      (TauCeti.integrable_exp_neg_mul_norm volume one_pos))
    refine Integrable.mono' hdom hmeas (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (hw₀_pos ‖ξ‖).le]
    dsimp only [w₀]; simp only [Pi.add_apply]; rw [show (-‖ξ‖) = -(1 * ‖ξ‖) by ring]
    by_cases hξ : ξ ∈ Metric.closedBall (0 : Eucl d) (2 * δ)
    · rw [Set.indicator_of_mem hξ]; have hmem := hη_range _ (le_max_left 0 (‖ξ‖ - δ))
      nlinarith [hmem.1, hmem.2, sq_nonneg (η ‖(1 / 2 : ℝ) • ξ‖)]
    · rw [Set.indicator_of_notMem hξ, zero_add]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
      have hnh : ‖(1 / 2 : ℝ) • ξ‖ ≤ max 0 (‖ξ‖ - δ) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        exact le_max_of_le_right (by linarith)
      have hη_sq := pow_le_pow_left₀ (hη_range _ (le_max_left _ _)).1
        (hη_anti (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (le_max_left _ _)) hnh) 2
      linarith
  let sTail : ℕ → Set (Eucl d) := fun k ↦ {ν : Eucl d | (k : ℝ) / 2 ≤ ‖ν‖}
  have hsTail_inter : (⋂ k : ℕ, sTail k) = ∅ := by
    ext ν; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, sTail,
      mem_ofPred_eq, not_le]
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * ‖ν‖); exact ⟨k, by linarith⟩
  have htend_tail : Tendsto (fun k : ℕ ↦ 3 * ∫ ν in sTail k, w₀ ‖ν‖) atTop (𝓝 0) := by
    have ht := Antitone.tendsto_setIntegral
      (fun k ↦ measurableSet_le measurable_const (continuous_norm (E := Eucl d)).measurable)
      (fun _ _ hij _ (hν : _ ≤ _) ↦
        le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le_two) hν)
      hw₀_int.integrableOn
    rw [hsTail_inter, setIntegral_empty] at ht; simpa only [mul_zero] using ht.const_mul 3
  choose R hR_ge hR_bound using
    (show ∀ n : ℕ, ∃ k : ℕ, 2 ≤ k ∧ 3 * ∫ ν in sTail k, w₀ ‖ν‖ ≤ (4 : ℝ)⁻¹ ^ n from fun n ↦ by
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        (htend_tail.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹ ^ n)))
      exact ⟨max 2 N₁, le_max_left _ _, hN₁ _ (le_max_right _ _)⟩)
  have hmin_int : ∀ n : ℕ, Integrable (fun ν : Eucl d ↦ min (w₀ ‖ν‖) (w₀ (R n : ℝ))) volume :=
    fun n ↦ (min_w₀_integral_le w₀ hw₀_pos hw₀_anti hw₀_int (R n) (hR_ge n)).1
  have hmin_bound : ∀ n : ℕ, ∫ ν : Eucl d, min (w₀ ‖ν‖) (w₀ (R n : ℝ)) ≤ (4 : ℝ)⁻¹ ^ n :=
    fun n ↦ (min_w₀_integral_le w₀ hw₀_pos hw₀_anti hw₀_int (R n) (hR_ge n)).2.trans (hR_bound n)
  have hw₀_R_bound : ∀ n : ℕ, (2 : ℝ) ^ n * w₀ (R n : ℝ) ≤
      (2 : ℝ)⁻¹ ^ n / volume.real (Metric.ball (0 : Eucl d) 1) := fun n ↦ by
    have hvol1 : 0 < volume.real (Metric.ball (0 : Eucl d) 1) := ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
      measure_ball_lt_top.ne
    have hR1 : (1 : ℝ) ≤ (R n : ℝ) := by exact_mod_cast le_trans (by omega) (hR_ge n)
    have h1 : w₀ (R n : ℝ) * volume.real (Metric.ball (0 : Eucl d) 1) =
        ∫ _ in Metric.ball (0 : Eucl d) 1, w₀ (R n : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : (∫ _ in Metric.ball (0 : Eucl d) 1, w₀ (R n : ℝ)) ≤
        ∫ ν in Metric.ball (0 : Eucl d) 1, min (w₀ ‖ν‖) (w₀ (R n : ℝ)) :=
      setIntegral_mono_on (integrableOn_const (s := Metric.ball (0 : Eucl d) 1)
        (C := w₀ (R n : ℝ)) measure_ball_lt_top.ne) (hmin_int n).integrableOn
        measurableSet_ball fun ν hν ↦ by
          rw [Metric.mem_ball, dist_zero_right] at hν
          exact le_min (hw₀_anti (hν.le.trans hR1)) le_rfl
    have h3 := (h1 ▸ h2).trans (setIntegral_le_integral (hmin_int n)
      (Eventually.of_forall fun _ ↦ le_min (hw₀_pos _).le (hw₀_pos _).le))
    rw [le_div_iff₀ hvol1]
    calc (2 : ℝ) ^ n * w₀ (R n : ℝ) * volume.real (Metric.ball (0 : Eucl d) 1)
        = (2 : ℝ) ^ n * (w₀ (R n : ℝ) * volume.real (Metric.ball (0 : Eucl d) 1)) := by ring
      _ ≤ (2 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ n :=
          mul_le_mul_of_nonneg_left (h3.trans (hmin_bound n)) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ n := by rw [← mul_pow]; congr 1; norm_num
  have hterm_summ : ∀ t : ℝ, Summable (fun n : ℕ ↦ (2 : ℝ) ^ n * min (w₀ t) (w₀ (R n : ℝ))) :=
    fun t ↦ Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (le_min (hw₀_pos _).le (hw₀_pos _).le))
      (fun n ↦ (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
        (hw₀_R_bound n))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).div_const _)
  let c₀ : ℝ → ℝ := fun t ↦ w₀ t + ∑' n : ℕ, (2 : ℝ) ^ n * min (w₀ t) (w₀ (R n : ℝ))
  have hc₀_pos : ∀ t : ℝ, 0 < c₀ t := fun t ↦ add_pos_of_pos_of_nonneg (hw₀_pos t)
    (tsum_nonneg fun n ↦ mul_nonneg (by positivity) (le_min (hw₀_pos _).le (hw₀_pos _).le))
  have hc₀_anti : Antitone c₀ := fun t₁ t₂ ht ↦ add_le_add (hw₀_anti ht)
    ((hterm_summ t₂).tsum_le_tsum (fun n ↦
      mul_le_mul_of_nonneg_left (min_le_min (hw₀_anti ht) le_rfl) (by positivity)) (hterm_summ t₁))
  have hc₀_int : Integrable (fun ν : Eucl d ↦ c₀ ‖ν‖) volume := by
    refine hw₀_int.add (integrable_tsum_nonneg (fun n ↦ (hmin_int n).const_mul _)
      (fun _ _ ↦ mul_nonneg (by positivity) (le_min (hw₀_pos _).le (hw₀_pos _).le))
      (fun ν ↦ hterm_summ ‖ν‖) fun n ↦ ?_)
    calc ∫ ν : Eucl d, (2 : ℝ) ^ n * min (w₀ ‖ν‖) (w₀ (R n : ℝ))
        = (2 : ℝ) ^ n * ∫ ν : Eucl d, min (w₀ ‖ν‖) (w₀ (R n : ℝ)) := integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_left (hmin_bound n) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ n := by rw [← mul_pow]; congr 1; norm_num
  let Ic : ℝ := ∫ ν : Eucl d, c₀ ‖ν‖
  have hIc_pos : 0 < Ic := by
    have h1 : w₀ 1 * volume.real (Metric.closedBall (0 : Eucl d) 1) =
        ∫ _ in Metric.closedBall (0 : Eucl d) 1, w₀ 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : (∫ _ in Metric.closedBall (0 : Eucl d) 1, w₀ 1) ≤
        ∫ ν in Metric.closedBall (0 : Eucl d) 1, c₀ ‖ν‖ :=
      setIntegral_mono_on (integrableOn_const (s := Metric.closedBall (0 : Eucl d) 1) (C := w₀ 1)
        measure_closedBall_lt_top.ne) hc₀_int.integrableOn measurableSet_closedBall fun ν hν ↦ by
          rw [Metric.mem_closedBall, dist_zero_right] at hν
          exact (hw₀_anti hν).trans (le_add_of_nonneg_right (tsum_nonneg fun n ↦
            mul_nonneg (by positivity) (le_min (hw₀_pos _).le (hw₀_pos _).le)))
    exact (mul_pos (hw₀_pos 1) (volume_real_closedBall_pos zero_lt_one)).trans_le
      ((h1 ▸ h2).trans (setIntegral_le_integral hc₀_int
        (Eventually.of_forall fun _ ↦ (hc₀_pos _).le)))
  let cRad : ℝ → ℝ := fun t ↦ Ic⁻¹ * c₀ t
  let c : Eucl d → ℝ := fun ν ↦ cRad ‖ν‖
  have hcRad_pos : ∀ t : ℝ, 0 < cRad t := fun t ↦ mul_pos (inv_pos.mpr hIc_pos) (hc₀_pos t)
  have hcRad_anti : Antitone cRad := fun _ _ ht ↦
    mul_le_mul_of_nonneg_left (hc₀_anti ht) (inv_nonneg.mpr hIc_pos.le)
  have hc_int : Integrable c volume := hc₀_int.const_mul Ic⁻¹
  have hc_int_one : (∫ ν : Eucl d, c ν) = 1 := by
    dsimp only [c, cRad]; rw [integral_const_mul, inv_mul_cancel₀ hIc_pos.ne']
  let F : Eucl d → ℝ := (fun ν : Eucl d ↦ ‖𝓕 g ν‖ ^ 2) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] c
  have hF_swap : ∀ ξ : Eucl d, F ξ = ∫ ν : Eucl d, c ν * ‖𝓕 g (ξ - ν)‖ ^ 2 := fun ξ ↦ by
    dsimp only [F]; rw [convolution_def]
    simp_rw [ContinuousLinearMap.mul_apply', mul_comm _ (c _)]
    simpa only [sub_sub_cancel] using
      integral_sub_left_eq_self (fun ν : Eucl d ↦ c ν * ‖𝓕 g (ξ - ν)‖ ^ 2) volume ξ
  have hF_bdd : BddAbove (range fun ν : Eucl d ↦ ‖‖𝓕 g ν‖ ^ 2‖) :=
    ⟨1, by rintro _ ⟨ν, rfl⟩; simpa [Real.norm_of_nonneg (sq_nonneg _)] using
      pow_le_pow_left₀ (norm_nonneg _) (hg_bd ν) 2⟩
  have hF_cont : Continuous F := hF_bdd.continuous_convolution_left_of_integrable
    (ContinuousLinearMap.mul ℝ ℝ) ((continuous_fourier_L1 hg_int).norm.pow 2) hc_int
  let κ₀ : ℝ := m_g * volume.real (Metric.closedBall (0 : Eucl d) δ)
  have hκ₀_pos : 0 < κ₀ := mul_pos hm_g (volume_real_closedBall_pos hδ)
  have hF_low : ∀ ξ : Eucl d, κ₀ * cRad (‖ξ‖ + δ) ≤ F ξ := fun ξ ↦ by
    have hc_shift :=
      (Measure.measurePreserving_sub_left volume ξ).integrable_comp_of_integrable hc_int
    have hF_int : Integrable (fun ν : Eucl d ↦ ‖𝓕 g ν‖ ^ 2 * c (ξ - ν)) volume :=
      hc_shift.mono (((continuous_fourier_L1 hg_int).norm.pow 2).aestronglyMeasurable.mul
        hc_shift.aestronglyMeasurable) (Eventually.of_forall fun ν ↦ by
        dsimp only [Function.comp_def, c]
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hcRad_pos _).le),
          Real.norm_of_nonneg (hcRad_pos _).le]
        exact mul_le_of_le_one_left (hcRad_pos _).le
          (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg_bd ν) 2))
    have h1 : κ₀ * cRad (‖ξ‖ + δ) =
        ∫ _ in Metric.closedBall (0 : Eucl d) δ, m_g * cRad (‖ξ‖ + δ) := by
      rw [setIntegral_const, smul_eq_mul]; dsimp only [κ₀]; ring
    have h2 : (∫ _ in Metric.closedBall (0 : Eucl d) δ, m_g * cRad (‖ξ‖ + δ)) ≤
        ∫ ν in Metric.closedBall (0 : Eucl d) δ, ‖𝓕 g ν‖ ^ 2 * c (ξ - ν) :=
      setIntegral_mono_on (integrableOn_const (s := Metric.closedBall (0 : Eucl d) δ)
        (C := m_g * cRad (‖ξ‖ + δ)) measure_closedBall_lt_top.ne) hF_int.integrableOn
        measurableSet_closedBall fun ν hν ↦ mul_le_mul (hg_pos ν hν)
          (hcRad_anti ((norm_sub_le ξ ν).trans
            (by linarith [Metric.mem_closedBall.mp hν, dist_zero_right ν])))
          (hcRad_pos _).le (sq_nonneg _)
    exact (h1 ▸ h2).trans (setIntegral_le_integral hF_int
      (Eventually.of_forall fun ν ↦ mul_nonneg (sq_nonneg _) (hcRad_pos _).le))
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt (Ic / κ₀) (by norm_num : (1 : ℝ) < 2)
  let M : ℝ := max 1 (R N₀ : ℝ)
  have hF_tail : ∀ ξ : Eucl d, M ≤ ‖ξ‖ → ‖𝓕 ϑ ξ‖ ^ 2 ≤ F ξ := fun ξ hξ ↦ by
    have hR_le : (R N₀ : ℝ) ≤ ‖ξ‖ + δ := by linarith [le_trans (le_max_right 1 (R N₀ : ℝ)) hξ]
    have hw₀_ge : η ‖ξ‖ ^ 2 ≤ w₀ (‖ξ‖ + δ) := by
      dsimp only [w₀]; rw [add_sub_cancel_right, max_eq_right (norm_nonneg ξ)]
      linarith [Real.exp_pos (-(‖ξ‖ + δ))]
    have hc₀_ge : (2 : ℝ) ^ N₀ * η ‖ξ‖ ^ 2 ≤ c₀ (‖ξ‖ + δ) := by
      have hle_ts := (hterm_summ (‖ξ‖ + δ)).le_tsum N₀ fun n _ ↦
        mul_nonneg (by positivity) (le_min (hw₀_pos _).le (hw₀_pos _).le)
      calc (2 : ℝ) ^ N₀ * η ‖ξ‖ ^ 2 ≤ (2 : ℝ) ^ N₀ * w₀ (‖ξ‖ + δ) :=
            mul_le_mul_of_nonneg_left hw₀_ge (by positivity)
        _ = (2 : ℝ) ^ N₀ * min (w₀ (‖ξ‖ + δ)) (w₀ (R N₀ : ℝ)) := by
            rw [min_eq_left (hw₀_anti hR_le)]
        _ ≤ c₀ (‖ξ‖ + δ) := hle_ts.trans (le_add_of_nonneg_left (hw₀_pos _).le)
    have h1 : Ic ≤ κ₀ * (2 : ℝ) ^ N₀ :=
      ((div_lt_iff₀ hκ₀_pos).mp hN₀).le.trans_eq (mul_comm _ _)
    have hscale : 1 ≤ κ₀ * Ic⁻¹ * (2 : ℝ) ^ N₀ := calc
      (1 : ℝ) = Ic * Ic⁻¹ := (mul_inv_cancel₀ hIc_pos.ne').symm
      _ ≤ (κ₀ * (2 : ℝ) ^ N₀) * Ic⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hIc_pos.le)
      _ = κ₀ * Ic⁻¹ * (2 : ℝ) ^ N₀ := by ring
    rw [hϑ_rad]
    calc η ‖ξ‖ ^ 2
        ≤ (κ₀ * Ic⁻¹ * (2 : ℝ) ^ N₀) * η ‖ξ‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hscale
      _ = κ₀ * (Ic⁻¹ * ((2 : ℝ) ^ N₀ * η ‖ξ‖ ^ 2)) := by ring
      _ ≤ κ₀ * cRad (‖ξ‖ + δ) := by dsimp only [cRad]; gcongr
      _ ≤ F ξ := hF_low ξ
  obtain ⟨ξ₀, _, hξ₀_min⟩ := isCompact_closedBall (0 : Eucl d) M |>.exists_isMinOn
    (Metric.nonempty_closedBall.mpr (by positivity : 0 ≤ M)) hF_cont.continuousOn
  have hmF_pos : 0 < F ξ₀ := (mul_pos hκ₀_pos (hcRad_pos _)).trans_le (hF_low ξ₀)
  have hRL : Tendsto (𝓕 ϑ) (cocompact (Eucl d)) (𝓝 0) := by
    rw [show 𝓕 ϑ = fun w : Eucl d ↦ ∫ v : Eucl d, 𝐞 (-⟪v, w⟫_ℝ) • ϑ v from
      funext (Real.fourier_eq ϑ)]; exact tendsto_integral_exp_inner_smul_cocompact ϑ
  have hev : ∀ᶠ ζ : Eucl d in cocompact (Eucl d), ‖𝓕 ϑ ζ‖ < Real.sqrt (F ξ₀) :=
    hRL.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using Real.sqrt_pos.mpr hmF_pos))
  rw [← Metric.cobounded_eq_cocompact,
    (Metric.hasBasis_cobounded_compl_ball (0 : Eucl d)).eventually_iff] at hev
  obtain ⟨K, -, hK⟩ := hev
  let C : ℝ := max (α⁻¹ + 1) ((max K 1) / (α * r₁))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hCα_gt : 1 < C * α := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (α⁻¹ + 1) ((max K 1) / (α * r₁))) hα0.le
    rw [add_mul, inv_mul_cancel₀ hα0.ne', one_mul] at h1; linarith
  refine ⟨c, C, hC_pos, fun ν ↦ (hcRad_pos ‖ν‖).le, hc_int, hc_int_one, fun ξ hξ ↦ ?_⟩
  rw [← hF_swap]
  by_cases hM_le : M ≤ ‖ξ‖
  · have hnorm_ge : ‖ξ‖ ≤ ‖(C * α) • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hC_pos hα0).le]
      exact le_mul_of_one_le_left (norm_nonneg ξ) hCα_gt.le
    exact (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [hϑ_rad, hϑ_rad]
      exact hη_anti (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg _)) hnorm_ge) 2).trans
      (hF_tail ξ hM_le)
  · have hK_le : K ≤ ‖(C * α) • ξ‖ := by
      have h2 := (div_le_iff₀ (mul_pos hα0 hr₁)).mp (le_max_right (α⁻¹ + 1) ((max K 1) / (α * r₁)))
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hC_pos hα0).le]
      calc K ≤ max K 1 := le_max_left _ _
        _ ≤ C * (α * r₁) := h2
        _ = (C * α) * r₁ := by ring
        _ ≤ (C * α) * ‖ξ‖ := mul_le_mul_of_nonneg_left hξ (mul_pos hC_pos hα0).le
    have hlt := hK (by rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]; exact hK_le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    rw [Real.sq_sqrt hmF_pos.le] at hsq
    exact hsq.trans (hξ₀_min (by rw [Metric.mem_closedBall, dist_zero_right]; linarith))

private lemma step3_base_case_two {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (g : Eucl d → ℂ) (hg_int : Integrable g volume)
    (hg_nn : ∀ x : Eucl d, 0 ≤ (g x).re ∧ (g x).im = 0) (hg_bd : ∀ ξ : Eucl d, ‖𝓕 g ξ‖ ≤ 1)
    (hg_zero : ∀ ξ : Eucl d, r 1 ≤ ‖ξ‖ → 𝓕 g ξ = 0) (c : Eucl d → ℝ)
    (hc_nn : ∀ ν : Eucl d, 0 ≤ c ν) (hc_int : Integrable c volume)
    (hc_one : (∫ ν : Eucl d, c ν) = 1) (ϑ : Eucl d → ℂ) (hϑ_int : Integrable ϑ volume)
    (hϑ_rad_bd : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ ≤ 1) {C α : ℝ}
    (hF_dom : ∀ ξ : Eucl d, r 1 ≤ ‖ξ‖ →
      ‖𝓕 ϑ ((C * α) • ξ)‖ ^ 2 ≤ ∫ ν : Eucl d, c ν * ‖𝓕 g (ξ - ν)‖ ^ 2)
    (f : L2Signal d) :
    energyRemainder Ψ 2 f ≤
      ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ ((C * α) • ξ)‖ ^ 2) := by
  have : Countable Ψ := (IsScatteringFilterBank.countable_filters (χ := χ)).to_subtype
  let S : Set (Eucl d) := (Metric.ball (0 : Eucl d) (r 1))ᶜ
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.compl
  have hfreq := frequencyGap_ae_vanish χ Ψ hloc
  have hper_nu : ∀ ν : Eucl d, energyRemainder Ψ 2 f ≤
      ∫ ξ in S, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2) := fun ν ↦ by
    let w : Eucl d → ℝ := fun ξ ↦
      S.indicator (fun ξ ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2)) ξ
    have hw_nn : ∀ ξ : Eucl d, 0 ≤ w ξ := fun ξ ↦ by
      dsimp only [w]; by_cases hmem : ξ ∈ S
      · rw [Set.indicator_of_mem hmem]; exact mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg_bd (ξ - ν)) 2))
      · rw [Set.indicator_of_notMem hmem]
    have hw_int := (integrable_norm_sq_mul_one_sub_fourier f g hg_int ν).indicator hS_meas
    have ha_summ : Summable (fun ψ : Ψ ↦ energyRemainder Ψ 1 (stepPropagator ψ.1 f)) :=
      Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ 1 _)
        (fun ψ ↦ energyRemainder_le_norm_sq χ Ψ (subset_insert χ Ψ) 1 _)
        (summable_stepPropagator_norm_sq χ Ψ (subset_insert χ Ψ) f).1
    have ha_le : ∀ ψ : Ψ,
        energyRemainder Ψ 1 (stepPropagator ψ.1 f) ≤ ∫ ξ : Eucl d, w ξ * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 :=
      fun ψ ↦ by
        obtain ⟨hchi_int, h1⟩ := energyRemainder_one_eq χ Ψ (stepPropagator ψ.1 f)
        have hmal := mallat_integral_le (convL2 f ψ.1) g hg_int hg_nn ν
        have hgap : energyRemainder Ψ 1 (stepPropagator ψ.1 f) ≤ ∫ ξ : Eucl d,
            ‖(𝓕 (modulusL2 (convL2 f ψ.1)) : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g ξ‖ ^ 2) := by
          rw [h1, ← stepPropagator_apply]
          refine integral_mono_ae hchi_int (by simpa only [stepPropagator_apply] using hmal.1) ?_
          filter_upwards [hfreq.2] with ξ hξ_ball
          by_cases hmem : ξ ∈ Metric.ball (0 : Eucl d) (r 1)
          · rw [hξ_ball hmem, sub_self, mul_zero]; exact mul_nonneg (sq_nonneg _)
              (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg_bd ξ) 2))
          · have hr1_le : r 1 ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hmem
            have hfg0 : ‖𝓕 g ξ‖ ^ 2 ≤ ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
              rw [hg_zero ξ hr1_le, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
            exact mul_le_mul_of_nonneg_left (sub_le_sub_left hfg0 1) (sq_nonneg _)
        have h2 : (∫ ξ : Eucl d, ‖(𝓕 (convL2 f ψ.1) : L2Signal d) ξ‖ ^ 2 *
            (1 - ‖𝓕 g (ξ - ν)‖ ^ 2)) = ∫ ξ : Eucl d, w ξ * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := by
          refine integral_congr_ae ((fourier_convL2 f ψ.1).mono fun ξ hξ ↦ ?_)
          dsimp only; rw [hξ, norm_mul, mul_pow]
          by_cases hmem : ξ ∈ S
          · dsimp only [w]; rw [Set.indicator_of_mem hmem]; ring
          · have h0 := hfreq.1 ψ.1 ψ.2 ξ (by simpa [S] using hmem)
            dsimp only [w]
            rw [Set.indicator_of_notMem hmem, h0, norm_zero, zero_pow two_ne_zero]; ring
        exact (hgap.trans hmal.2.2).trans_eq h2
    have hsum_le := tsum_set_integral_filter_sq_mul_le χ Ψ hw_nn hw_int
      (fun _ ↦ energyRemainder_nonneg _ _ _) ha_summ ha_le
    rw [← energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) 1 f] at hsum_le
    rwa [integral_indicator hS_meas] at hsum_le
  let G : Eucl d → Eucl d → ℝ := fun ν ξ ↦
    c ν * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2))
  have hprod_int : Integrable (Function.uncurry G) (volume.prod (volume.restrict S)) := by
    have hf_on := (integrable_norm_sq_l2Signal (𝓕 f)).integrableOn (s := S)
    have hcont_g : Continuous fun p : Eucl d × Eucl d ↦ 1 - ‖𝓕 g (p.2 - p.1)‖ ^ 2 :=
      continuous_const.sub (((continuous_fourier_L1 hg_int).comp
        (continuous_snd.sub continuous_fst)).norm.pow 2)
    have hmeas : AEStronglyMeasurable (Function.uncurry G) (volume.prod (volume.restrict S)) :=
      (hc_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        ((hf_on.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul hcont_g.aestronglyMeasurable)
    refine Integrable.mono' (hc_int.mul_prod (ν := volume.restrict S) hf_on) hmeas
      (Eventually.of_forall fun p ↦ ?_)
    have hle1 : ‖𝓕 g (p.2 - p.1)‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hg_bd (p.2 - p.1)) 2
    rw [Function.uncurry_apply_pair,
      Real.norm_of_nonneg (mul_nonneg (hc_nn p.1) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle1)))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self 1 (sq_nonneg _))) (hc_nn p.1)
  have havg : energyRemainder Ψ 2 f ≤
      ∫ ν : Eucl d, c ν * ∫ ξ in S, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2) := by
    have hlhs : energyRemainder Ψ 2 f = ∫ ν : Eucl d, c ν * energyRemainder Ψ 2 f := by
      rw [integral_mul_const, hc_one, one_mul]
    have hrhs_int : Integrable (fun ν : Eucl d ↦
        c ν * ∫ ξ in S, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2)) volume := by
      simpa only [G, Function.uncurry_apply_pair, ← integral_const_mul] using
        hprod_int.integral_prod_left
    exact hlhs ▸ integral_mono (hc_int.mul_const _) hrhs_int fun ν ↦
      mul_le_mul_of_nonneg_left (hper_nu ν) (hc_nn ν)
  have hinner_eq : ∀ ξ : Eucl d, (∫ ν : Eucl d, G ν ξ) =
      ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ∫ ν : Eucl d, c ν * ‖𝓕 g (ξ - ν)‖ ^ 2) := fun ξ ↦ by
    have h1 : (fun ν : Eucl d ↦ G ν ξ) =
        fun ν ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (c ν - c ν * ‖𝓕 g (ξ - ν)‖ ^ 2) := by
      ext ν; dsimp only [G]; ring
    have h2 : Integrable (fun ν : Eucl d ↦ c ν * ‖𝓕 g (ξ - ν)‖ ^ 2) volume :=
      hc_int.mono (hc_int.aestronglyMeasurable.mul (((continuous_fourier_L1 hg_int).comp
          (continuous_const.sub continuous_id)).norm.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun ν ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hc_nn ν) (sq_nonneg _)),
            Real.norm_of_nonneg (hc_nn ν)]
          exact mul_le_of_le_one_right (hc_nn ν)
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg_bd (ξ - ν)) 2))
    rw [congr_arg (integral volume) h1, integral_const_mul, integral_sub hc_int h2, hc_one]
  calc energyRemainder Ψ 2 f
      ≤ ∫ ν : Eucl d, c ν * ∫ ξ in S, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 g (ξ - ν)‖ ^ 2) :=
        havg
    _ = ∫ ν : Eucl d, ∫ ξ in S, G ν ξ := integral_congr_ae (Eventually.of_forall fun ν ↦
          (integral_const_mul (c ν) _).symm)
    _ = ∫ ξ in S, ∫ ν : Eucl d, G ν ξ := integral_integral_swap hprod_int
    _ = ∫ ξ in S, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ∫ ν : Eucl d, c ν * ‖𝓕 g (ξ - ν)‖ ^ 2) :=
        setIntegral_congr_fun hS_meas fun ξ _ ↦ hinner_eq ξ
    _ ≤ ∫ ξ in S, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ ((C * α) • ξ)‖ ^ 2) :=
        setIntegral_mono_on (hprod_int.integral_prod_right.congr (Eventually.of_forall hinner_eq))
          (integrable_fourier_sq_mul_one_sub_scaled f ϑ hϑ_int (C * α)).integrableOn hS_meas
          fun ξ hξ ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left
            (hF_dom ξ (by simpa [S, Metric.mem_ball, dist_zero_right] using hξ)) 1) (sq_nonneg _)
    _ ≤ ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ ((C * α) • ξ)‖ ^ 2) :=
        setIntegral_le_integral (integrable_fourier_sq_mul_one_sub_scaled f ϑ hϑ_int (C * α))
          (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _)
            (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hϑ_rad_bd _) 2)))

/-- Integral upper bound on the scattering energy remainder (`Theorem 3.5`, general $N \ge 2$
branch, repaired with $\vartheta \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ as noted in
Remark 3.10): under `IsConeAnnulusLocalized Ψ κ r γ ρ`, for every nonnegative radial kernel
$\vartheta \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with $|\widehat{\vartheta}| =
\eta(\|\cdot\|_2)$ for a nonincreasing $\eta : [0, \infty) \to [0, 1]$ satisfying $\eta(0) = 1$,
there exists $C > 0$ such that for all $f \in L^2(\mathbb{R}^d)$ and $N \ge 2$,
$W_N[\Psi](f) \le \int_{\mathbb{R}^d} |\widehat{f}(\xi)|^2 (1 - |\widehat{\vartheta}(C
\alpha(\gamma, \rho)^{N-1} \xi)|^2)\,\mathrm{d}\xi$. -/
theorem energyRemainder_le_integral {d : ℕ} [NeZero d] (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (ϑ : Eucl d → ℂ) (hϑ_int : Integrable ϑ volume)
    (hϑ_l2 : MemLp ϑ 2 volume) (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0)
    (η : ℝ → ℝ) (hη_anti : AntitoneOn η (Ici 0)) (hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1)
    (_hη0 : η 0 = 1) (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : L2Signal d) (N : ℕ), 2 ≤ N →
      Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
        (1 - ‖𝓕 ϑ ((C * decayFactor γ ρ ^ (N - 1)) • ξ)‖ ^ 2)) volume ∧
      energyRemainder Ψ N f ≤
        ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑ ((C * decayFactor γ ρ ^ (N - 1)) • ξ)‖ ^ 2) := by
  have hloc' := hloc
  rw [isConeAnnulusLocalized_def] at hloc'
  rcases hloc' with ⟨-, -, -, hr_pos, -⟩
  have hr₁ : 0 < r 1 := hr_pos 1 le_rfl
  obtain ⟨hα_mem, -, _⟩ := exists_center_coneAnnulusLocalized hloc
  obtain ⟨g, m_g, hm_g, hg_int, hg_nn, hg_bd, hg_zero, hg_pos⟩ := step1_bump_filter (d := d) hr₁
  obtain ⟨c, C, hC, hc_nn, hc_int, hc_one, hF_dom⟩ :=
    step2_probability_majorant (by positivity : 0 < r 1 / 8) hr₁ hα_mem.1 hm_g ϑ hϑ_int hϑ_l2 η
      hη_anti hη_range hϑ_rad g hg_int hg_bd hg_pos
  refine ⟨C, hC, fun f N hN ↦ ⟨integrable_fourier_sq_mul_one_sub_scaled f ϑ hϑ_int _, ?_⟩⟩
  revert f
  refine Nat.le_induction ?_ ?_ N hN
  · intro f
    simpa only [Nat.reduceSub, pow_one] using
      step3_base_case_two χ Ψ hloc g hg_int hg_nn hg_bd hg_zero c hc_nn hc_int hc_one ϑ hϑ_int
        (fun ξ ↦ by rw [hϑ_rad]; exact (hη_range _ (norm_nonneg _)).2) hF_dom f
  · intro k hk ih f
    simpa only [Nat.add_sub_cancel] using
      energyRemainder_integral_succ_step χ Ψ hloc ϑ hϑ_int hϑ_nn η hη_anti hη_range hϑ_rad hC
        (le_trans (by decide : 1 ≤ 2) hk) ih f

end Papers.arxiv_2406_05121
