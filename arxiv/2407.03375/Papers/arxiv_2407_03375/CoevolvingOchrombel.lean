module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Burger, N. Loy, A. Rossi, "Asymptotic
   and stability analysis of kinetic models for opinion formation on networks: an Allen-Cahn
   approach", arXiv:2407.03375 (v1), https://arxiv.org/abs/2407.03375. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03375.Defs
public import Papers.arxiv_2407_03375.GeneralRelativeEntropy
public import Papers.arxiv_2407_03375.ScatteringStability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Co-evolving Ochrombel Equilibrium and Theorem 5 (Section 4.1)

Formalization of the co-evolving Ochrombel linear scattering operators, **Assumption 5** closure
for the
combined kernel $T_{BP} = \frac{1}{2} B + \chi P_g^\infty$, **Theorem 5** (Section 4.1,
`main.tex:731-736`), and unconditional non-degenerate joint-hypothesis witnesses for Theorems 2, 3,
and 5 of Burger, Loy, and Rossi, *"Asymptotic and stability analysis of kinetic models for opinion
formation on networks: an Allen-Cahn approach"* (`arXiv:2407.03375v1`), proved under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2407_03375

open Filter MeasureTheory Set
open scoped ENNReal

/-! ### 1. Co-evolving Ochrombel Operators and Derivation (`och_eq_ev8`) -/

/-- Transition rate $\Gamma_P(c) := \int_{\mathbb{R}_+} P_g(c, c_*) g(c_*)\,\mathrm{d}c_*$. -/
noncomputable def transitionRate (P : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ c₁ in connDomain, normalizedTransitionKernel P g c c₁ * g c₁

/-- Unfolding lemma for `transitionRate`. -/
lemma transitionRate_def (P : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) :
    transitionRate P g c = ∫ c₁ in connDomain, normalizedTransitionKernel P g c c₁ * g c₁ := by
  rw [transitionRate]

/-- Combined co-evolving scattering kernel
$T_{BP}(c, c_*) := \frac{1}{2} B(c, c_*) + \chi P_g(c, c_*)$. -/
noncomputable def coevolvingScatteringKernel (B P : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (χ : ℝ)
    (c c₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * B c c₁ + χ * normalizedTransitionKernel P g c c₁

/-- Unfolding lemma for `coevolvingScatteringKernel`. -/
lemma coevolvingScatteringKernel_def (B P : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (χ c c₁ : ℝ) :
    coevolvingScatteringKernel B P g χ c c₁ =
      (1 / 2 : ℝ) * B c c₁ + χ * normalizedTransitionKernel P g c c₁ := by
  rw [coevolvingScatteringKernel]

/-- Co-evolving transition scattering operator
$(\mathcal{T}_P k)(c) := \int_{\mathbb{R}_+} P_g(c, c_*) k(c_*) g(c_*)\,\mathrm{d}c_*$. -/
noncomputable def coevolvingTransitionOp (P : ℝ → ℝ → ℝ) (g k : ℝ → ℝ) (c : ℝ) : ℝ :=
  scatteringOp (normalizedTransitionKernel P g) g k c

/-- Unfolding lemma for `coevolvingTransitionOp`. -/
lemma coevolvingTransitionOp_def (P : ℝ → ℝ → ℝ) (g k : ℝ → ℝ) (c : ℝ) :
    coevolvingTransitionOp P g k c = scatteringOp (normalizedTransitionKernel P g) g k c := by
  rw [coevolvingTransitionOp]

/-- Right-hand side of the co-evolving Ochrombel equation:
$\mathcal{T}_{BP} \tilde{p}(c) - \bigl(\frac{1}{2}\Gamma_B(c) + \chi\Gamma_P(c)\bigr)\tilde{p}(c)$.
-/
noncomputable def coevolvingOchrombelRhs (B P : ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (χ : ℝ)
    (c : ℝ) : ℝ :=
  scatteringRhs (coevolvingScatteringKernel B P g χ) g p c

/-- Unfolding lemma for `coevolvingOchrombelRhs`. -/
lemma coevolvingOchrombelRhs_def (B P : ℝ → ℝ → ℝ) (g p : ℝ → ℝ) (χ c : ℝ) :
    coevolvingOchrombelRhs B P g p χ c =
      scatteringRhs (coevolvingScatteringKernel B P g χ) g p c := by
  rw [coevolvingOchrombelRhs]

/-- At a stationary connectivity density $g^\infty$ satisfying
$\int_{\mathbb{R}_+} P(c, c_*) g^\infty(c_*)\,\mathrm{d}c_* = g^\infty(c)$, the normalized
transition rate equals $\Gamma_P^\infty(c) = 1$. -/
theorem transitionRate_eq_one_of_stationary {P : ℝ → ℝ → ℝ} {gInf : ℝ → ℝ} {c : ℝ}
    (hg : gInf c ≠ 0) (hstat : ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c) :
    transitionRate P gInf c = 1 := by
  rw [transitionRate_def]
  have heq : EqOn (fun c₁ ↦ normalizedTransitionKernel P gInf c c₁ * gInf c₁)
      (fun c₁ ↦ (gInf c)⁻¹ * (P c c₁ * gInf c₁)) connDomain := fun c₁ _ ↦ by
    dsimp only; rw [normalizedTransitionKernel_def]; ring
  rw [setIntegral_congr_fun measurableSet_connDomain heq, integral_const_mul, hstat,
    inv_mul_cancel₀ hg]

/-- Derivation of the co-evolving Ochrombel equation from the $c$-strong
Boltzmann evolution and the connectivity equation. -/
theorem coevolving_ochrombel_derivation {B P : ℝ → ℝ → ℝ} {g p ptilde : ℝ → ℝ → ℝ} {χ t c : ℝ}
    (hg_ne : g t c ≠ 0) (hptilde : ∀ s, ptilde s c = p s c / g s c)
    (hp_all : ∀ c₁ ∈ connDomain, p t c₁ = ptilde t c₁ * g t c₁)
    (hd_g : HasDerivAt (fun s ↦ g s c) (χ * ((∫ c₁ in connDomain, P c c₁ * g t c₁) - g t c)) t)
    (hd_p : HasDerivAt (fun s ↦ p s c)
      ((1 / 2 : ℝ) * g t c * scatteringRhs B (g t) (ptilde t) c +
        χ * ((∫ c₁ in connDomain, P c c₁ * p t c₁) - p t c)) t)
    (hB_int₁ : IntegrableOn (fun c₁ ↦ B c c₁ * ptilde t c₁ * g t c₁) connDomain volume)
    (hB_int₂ : IntegrableOn (fun c₁ ↦ B c c₁ * g t c₁) connDomain volume)
    (hP_int₁ : IntegrableOn (fun c₁ ↦ P c c₁ * ptilde t c₁ * g t c₁) connDomain volume)
    (hP_int₂ : IntegrableOn (fun c₁ ↦ P c c₁ * g t c₁) connDomain volume) :
    HasDerivAt (fun s ↦ ptilde s c) (coevolvingOchrombelRhs B P (g t) (ptilde t) χ c) t := by
  have hdiv : HasDerivAt (fun s ↦ p s c / g s c)
      ((((1 / 2 : ℝ) * g t c * scatteringRhs B (g t) (ptilde t) c +
          χ * ((∫ c₁ in connDomain, P c c₁ * p t c₁) - p t c)) * g t c -
        p t c * (χ * ((∫ c₁ in connDomain, P c c₁ * g t c₁) - g t c))) / g t c ^ 2) t :=
    hd_p.div hd_g hg_ne
  have hfun : (fun s ↦ ptilde s c) = fun s ↦ p s c / g s c := funext hptilde
  rw [hfun]
  refine hdiv.congr_deriv ?_
  have hPg_int₁ : IntegrableOn
      (fun c₁ ↦ normalizedTransitionKernel P (g t) c c₁ * ptilde t c₁ * g t c₁)
      connDomain volume := by
    have heq : (fun c₁ ↦ normalizedTransitionKernel P (g t) c c₁ * ptilde t c₁ * g t c₁) =
        fun c₁ ↦ (g t c)⁻¹ * (P c c₁ * ptilde t c₁ * g t c₁) := by
      ext c₁; rw [normalizedTransitionKernel_def]; ring
    rw [heq]; exact hP_int₁.const_mul (g t c)⁻¹
  have hPg_int₂ : IntegrableOn (fun c₁ ↦ normalizedTransitionKernel P (g t) c c₁ * g t c₁)
      connDomain volume := by
    have heq : (fun c₁ ↦ normalizedTransitionKernel P (g t) c c₁ * g t c₁) =
        fun c₁ ↦ (g t c)⁻¹ * (P c c₁ * g t c₁) := by
      ext c₁; rw [normalizedTransitionKernel_def]; ring
    rw [heq]; exact hP_int₂.const_mul (g t c)⁻¹
  have hB_int : IntegrableOn (fun c₁ ↦ B c c₁ * (ptilde t c₁ - ptilde t c) * g t c₁)
      connDomain volume := by
    have heq : (fun c₁ ↦ B c c₁ * (ptilde t c₁ - ptilde t c) * g t c₁) =
        fun c₁ ↦ B c c₁ * ptilde t c₁ * g t c₁ - ptilde t c * (B c c₁ * g t c₁) := by
      ext c₁; ring
    rw [heq]; exact hB_int₁.sub (hB_int₂.const_mul _)
  have hPg_int : IntegrableOn
      (fun c₁ ↦ normalizedTransitionKernel P (g t) c c₁ * (ptilde t c₁ - ptilde t c) * g t c₁)
      connDomain volume := by
    have heq : (fun c₁ ↦ normalizedTransitionKernel P (g t) c c₁ * (ptilde t c₁ - ptilde t c) *
          g t c₁) =
        fun c₁ ↦ normalizedTransitionKernel P (g t) c c₁ * ptilde t c₁ * g t c₁ -
          ptilde t c * (normalizedTransitionKernel P (g t) c c₁ * g t c₁) := by
      ext c₁; ring
    rw [heq]; exact hPg_int₁.sub (hPg_int₂.const_mul _)
  have hcomb_int₁ : IntegrableOn
      (fun c₁ ↦ coevolvingScatteringKernel B P (g t) χ c c₁ * ptilde t c₁ * g t c₁)
      connDomain volume := by
    have heq : (fun c₁ ↦ coevolvingScatteringKernel B P (g t) χ c c₁ * ptilde t c₁ * g t c₁) =
        fun c₁ ↦ (1 / 2 : ℝ) * (B c c₁ * ptilde t c₁ * g t c₁) +
          χ * (normalizedTransitionKernel P (g t) c c₁ * ptilde t c₁ * g t c₁) := by
      ext c₁; rw [coevolvingScatteringKernel_def]; ring
    rw [heq]; exact (hB_int₁.const_mul _).add (hPg_int₁.const_mul _)
  have hcomb_int₂ : IntegrableOn (fun c₁ ↦ coevolvingScatteringKernel B P (g t) χ c c₁ * g t c₁)
      connDomain volume := by
    have heq : (fun c₁ ↦ coevolvingScatteringKernel B P (g t) χ c c₁ * g t c₁) =
        fun c₁ ↦ (1 / 2 : ℝ) * (B c c₁ * g t c₁) +
          χ * (normalizedTransitionKernel P (g t) c c₁ * g t c₁) := by
      ext c₁; rw [coevolvingScatteringKernel_def]; ring
    rw [heq]; exact (hB_int₂.const_mul _).add (hPg_int₂.const_mul _)
  have hrhs_split : coevolvingOchrombelRhs B P (g t) (ptilde t) χ c =
      (1 / 2 : ℝ) * scatteringRhs B (g t) (ptilde t) c +
        χ * scatteringRhs (normalizedTransitionKernel P (g t)) (g t) (ptilde t) c := by
    rw [coevolvingOchrombelRhs_def, scatteringRhs_eq_sub_integral hcomb_int₁ hcomb_int₂,
      scatteringRhs_eq_sub_integral hB_int₁ hB_int₂,
      scatteringRhs_eq_sub_integral hPg_int₁ hPg_int₂]
    have heq : (fun c₁ ↦ coevolvingScatteringKernel B P (g t) χ c c₁ *
          (ptilde t c₁ - ptilde t c) * g t c₁) =
        fun c₁ ↦ (1 / 2 : ℝ) * (B c c₁ * (ptilde t c₁ - ptilde t c) * g t c₁) +
          χ * (normalizedTransitionKernel P (g t) c c₁ * (ptilde t c₁ - ptilde t c) * g t c₁) := by
      ext c₁; rw [coevolvingScatteringKernel_def]; ring
    rw [heq, integral_add (hB_int.const_mul _) (hPg_int.const_mul _), integral_const_mul,
      integral_const_mul]
  have hp_eq : ∫ c₁ in connDomain, P c c₁ * p t c₁ =
      g t c * ∫ c₁ in connDomain, normalizedTransitionKernel P (g t) c c₁ * ptilde t c₁ *
        g t c₁ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ hc₁ ↦ ?_
    rw [hp_all c₁ hc₁, normalizedTransitionKernel_def]; field_simp [hg_ne]
  have hg_eq : ∫ c₁ in connDomain, P c c₁ * g t c₁ =
      g t c * ∫ c₁ in connDomain, normalizedTransitionKernel P (g t) c c₁ * g t c₁ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_connDomain fun c₁ _ ↦ ?_
    rw [normalizedTransitionKernel_def]; field_simp [hg_ne]
  have hpt : p t c = ptilde t c * g t c := by rw [hptilde t, div_mul_cancel₀ _ hg_ne]
  rw [hrhs_split, scatteringRhs_def, scatteringRhs_def, scatteringOp_def, scatteringOp_def,
    scatteringRate_def, scatteringRate_def, hp_eq, hg_eq, hpt]
  field_simp [hg_ne]
  ring

/-- **Assumption 3 and Assumption 5 imply Assumption 3** for `coevolvingScatteringKernel B P gInf χ`
whenever `0 < χ`. -/
theorem assumption3_coevolvingScatteringKernel {B P : ℝ → ℝ → ℝ} {gInf : ℝ → ℝ} {χ : ℝ}
    (h3 : Assumption3 B gInf) (h5 : Assumption5 P gInf) (hχ : 0 < χ) :
    Assumption3 (coevolvingScatteringKernel B P gInf χ) gInf where
  pos c hc c₁ hc₁ := by
    rw [coevolvingScatteringKernel_def]
    exact add_pos (mul_pos (by norm_num) (h3.pos c hc c₁ hc₁)) (mul_pos hχ (h5.pos c hc c₁ hc₁))
  mem_Linf := by
    let μ₂ := (connMeasure gInf).prod (connMeasure gInf)
    have hfun : Function.uncurry (coevolvingScatteringKernel B P gInf χ) =
        ((1 / 2 : ℝ) • Function.uncurry B) +
          (χ • Function.uncurry (normalizedTransitionKernel P gInf)) := by
      ext p
      change coevolvingScatteringKernel B P gInf χ p.1 p.2 =
        (1 / 2 : ℝ) * B p.1 p.2 + χ * normalizedTransitionKernel P gInf p.1 p.2
      rw [coevolvingScatteringKernel_def]
    rw [hfun]
    have htri : eLpNorm (((1 / 2 : ℝ) • Function.uncurry B) +
          (χ • Function.uncurry (normalizedTransitionKernel P gInf))) ⊤ μ₂ ≤
        eLpNorm ((1 / 2 : ℝ) • Function.uncurry B) ⊤ μ₂ +
          eLpNorm (χ • Function.uncurry (normalizedTransitionKernel P gInf)) ⊤ μ₂ :=
      eLpNorm_add_le le_top
    refine lt_of_le_of_lt (htri.trans (add_le_add eLpNorm_const_smul_le eLpNorm_const_smul_le)) ?_
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top eNorm_lt_top h3.mem_Linf, ENNReal.mul_lt_top eNorm_lt_top h5.mem_Linf⟩

/-! ### 2. Theorem 5 (`coevolving_ochrombel_asymptotic_equilibrium`) -/

/-- **Theorem 5** (`main.tex:731-736`): for the co-evolving Ochrombel equation around a
stationary connectivity density $g^\infty$ satisfying
Assumptions 3 and 5 with $\chi > 0$, normalized eigenpair $(1, m^{BP})$, and weighted Poincaré
bound, $\tilde{p}(t, c)$ converges exponentially in $L^2(m^{BP} g^\infty)$ to $\rho_g =
\int_{\mathbb{R}_+} m^{BP}(c) p_0(c)\,\mathrm{d}c$. -/
theorem coevolving_ochrombel_asymptotic_equilibrium
    {B P : ℝ → ℝ → ℝ} {gInf mBP p₀ : ℝ → ℝ} {ptilde : ℝ → ℝ → ℝ} {χ M_m M_K t : ℝ}
    (hg : IsConnectivityDensity gInf) (hg_pos : ∀ c ∈ connDomain, 0 < gInf c)
    (h3 : Assumption3 B gInf) (h5 : Assumption5 P gInf) (hχ : 0 < χ)
    (heig : IsNormalizedEigenpair (coevolvingScatteringKernel B P gInf χ) gInf (fun _ ↦ 1) mBP)
    (hp : HasWeightedPoincareBound (coevolvingScatteringKernel B P gInf χ) gInf (fun _ ↦ 1) mBP)
    (hp₀ : ∀ c ∈ connDomain, ptilde 0 c = p₀ c / gInf c)
    (h_sol : ∀ s, ∀ c ∈ connDomain,
      HasDerivAt (fun r ↦ ptilde r c) (coevolvingOchrombelRhs B P gInf (ptilde s) χ c) s)
    (hp_meas : ∀ s, AEStronglyMeasurable (ptilde s) (volume.restrict connDomain))
    (hm_meas : AEStronglyMeasurable mBP (volume.restrict connDomain))
    (hK_meas : AEStronglyMeasurable (Function.uncurry (coevolvingScatteringKernel B P gInf χ))
      ((volume.restrict connDomain).prod (volume.restrict connDomain)))
    (hK_meas_c : ∀ c ∈ connDomain,
      AEStronglyMeasurable (coevolvingScatteringKernel B P gInf χ c) (volume.restrict connDomain))
    (hp_loc_bdd : ∀ s, ∃ M_p, ∀ r ∈ Metric.ball s 1, ∀ c ∈ connDomain, |ptilde r c| ≤ M_p)
    (hm_bdd : ∀ c ∈ connDomain, mBP c ≤ M_m)
    (hK_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain,
      coevolvingScatteringKernel B P gInf χ c c₁ ≤ M_K)
    (hψ_int : IntegrableOn (fun c ↦ hp.ψ c * 1 * gInf c) connDomain volume)
    (ht : 0 ≤ t) :
    let ρg := ∫ c in connDomain, mBP c * p₀ c
    let ν₃ := poincareSpectralGap (coevolvingScatteringKernel B P gInf χ) gInf (fun _ ↦ 1) mBP
      hp.ψ hp.ν₂
    (∫ c in connDomain, mBP c * (ptilde t c - ρg) ^ 2 * gInf c ≤
      (∫ c in connDomain, mBP c * (ptilde 0 c - ρg) ^ 2 * gInf c) * Real.exp (-ν₃ * t)) ∧
    (∀ c : ℝ, coevolvingOchrombelRhs B P gInf (fun _ ↦ ρg) χ c = 0) ∧
    (∀ c : ℝ, ρg * gInf c + (1 - ρg) * gInf c = gInf c) ∧
    ((∀ c ∈ connDomain, ∀ c₁ ∈ connDomain,
        coevolvingScatteringKernel B P gInf χ c c₁ = coevolvingScatteringKernel B P gInf χ c₁ c) →
      IsNormalizedEigenpair (coevolvingScatteringKernel B P gInf χ) gInf (fun _ ↦ 1) (fun _ ↦ 1)) ∧
    ((mBP = fun _ ↦ 1) → ρg = ∫ c in connDomain, p₀ c) := by
  have hK_pos := (assumption3_coevolvingScatteringKernel h3 h5 hχ).pos
  exact ochrombel_asymptotic_equilibrium hg hg_pos heig hp hp₀ h_sol hp_meas hm_meas hK_meas
    hK_meas_c hp_loc_bdd hm_bdd (fun c hc c₁ hc₁ ↦ (hK_pos c hc c₁ hc₁).le) hK_bdd hψ_int ht

/-! ### 3. Unconditional Non-Degenerate Witnesses for Theorems 2, 3, and 5 -/

private lemma isConnectivityDensity_exp : IsConnectivityDensity (fun c : ℝ ↦ Real.exp (-c)) where
  nonneg _ _ := (Real.exp_pos _).le
  integrable := integrableOn_exp_neg_Ioi 0
  integral_eq_one := integral_exp_neg_Ioi_zero

/-- Explicit non-constant time-dependent solution profile
$\tilde{p}_a(s, c) = \frac{1}{2} + \frac{1}{4} e^{-a s} (e^{-c} - \frac{1}{2})$ used for
unconditional non-vacuity witnesses of Theorems 2, 3, and 5. -/
noncomputable def witnessProfile (a s c : ℝ) : ℝ :=
  1 / 2 + (1 / 4 : ℝ) * Real.exp (-a * s) * (Real.exp (-c) - 1 / 2)

/-- Unfolding lemma for `witnessProfile`. -/
lemma witnessProfile_def (a s c : ℝ) :
    witnessProfile a s c = 1 / 2 + (1 / 4 : ℝ) * Real.exp (-a * s) * (Real.exp (-c) - 1 / 2) := by
  rw [witnessProfile]

private lemma witnessProfile_integral (a s : ℝ) :
    ∫ c in connDomain, witnessProfile a s c * Real.exp (-c) = 1 / 2 := by
  have h1 : IntegrableOn (fun c : ℝ ↦ Real.exp (-c)) connDomain volume :=
    integrableOn_exp_neg_Ioi 0
  have h2 : IntegrableOn (fun c : ℝ ↦ Real.exp (-2 * c)) connDomain volume :=
    integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
  have hint2 : ∫ c in connDomain, Real.exp (-c) * Real.exp (-c) = 1 / 2 := by
    have heq : (fun c : ℝ ↦ Real.exp (-c) * Real.exp (-c)) = fun c ↦ Real.exp (-2 * c) := by
      ext c; rw [← Real.exp_add]; congr 1; ring
    rw [heq, connDomain_def, integral_exp_mul_Ioi (by norm_num) 0]
    norm_num
  have h2' : IntegrableOn (fun c : ℝ ↦ Real.exp (-c) * Real.exp (-c)) connDomain volume := by
    simpa [← Real.exp_add, two_mul, neg_add] using h2
  have heq : (fun c : ℝ ↦ witnessProfile a s c * Real.exp (-c)) =
      fun c ↦ (1 / 2 : ℝ) * Real.exp (-c) + ((1 / 4 : ℝ) * Real.exp (-a * s)) *
        (Real.exp (-c) * Real.exp (-c) - (1 / 2 : ℝ) * Real.exp (-c)) := by
    ext c; rw [witnessProfile_def]; ring
  rw [heq, integral_add (f := fun c ↦ (1 / 2 : ℝ) * Real.exp (-c))
      (g := fun c ↦ ((1 / 4 : ℝ) * Real.exp (-a * s)) *
        (Real.exp (-c) * Real.exp (-c) - (1 / 2 : ℝ) * Real.exp (-c)))
      (h1.const_mul _) ((h2'.sub (h1.const_mul _)).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub (f := fun c ↦ Real.exp (-c) * Real.exp (-c))
      (g := fun c ↦ (1 / 2 : ℝ) * Real.exp (-c)) h2' (h1.const_mul _),
    integral_const_mul, hint2, connDomain_def, integral_exp_neg_Ioi_zero]
  ring

private lemma measurable_witnessProfile (a s : ℝ) : Measurable (witnessProfile a s) := by
  have h : witnessProfile a s = fun c ↦ 1 / 2 + (1 / 4 : ℝ) * Real.exp (-a * s) *
      (Real.exp (-c) - 1 / 2) := by
    ext c; rw [witnessProfile_def]
  rw [h]; fun_prop

private lemma witnessProfile_hasDerivAt (a s c : ℝ) :
    HasDerivAt (fun r ↦ witnessProfile a r c)
      (scatteringRhs (fun _ _ ↦ a) (fun x ↦ Real.exp (-x)) (witnessProfile a s) c) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ -a * r) (-a) s := by
    simpa using (hasDerivAt_id s).const_mul (-a)
  have hd : HasDerivAt (fun r ↦ witnessProfile a r c)
      (-a * (1 / 4 : ℝ) * Real.exp (-a * s) * (Real.exp (-c) - 1 / 2)) s := by
    have h := (hlin.exp.const_mul ((1 / 4 : ℝ) * (Real.exp (-c) - 1 / 2))).const_add (1 / 2 : ℝ)
    refine (h.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)).congr_deriv (by ring)
    rw [witnessProfile_def]; ring
  refine hd.congr_deriv ?_
  rw [scatteringRhs_def, scatteringOp_def, scatteringRate_def]
  have hop : ∫ c₁ in connDomain, a * witnessProfile a s c₁ * Real.exp (-c₁) = a * (1 / 2) := by
    have heq : (fun c₁ ↦ a * witnessProfile a s c₁ * Real.exp (-c₁)) =
        fun c₁ ↦ a * (witnessProfile a s c₁ * Real.exp (-c₁)) := by ext c₁; ring
    rw [heq, integral_const_mul, witnessProfile_integral]
  have hrate : ∫ c₁ in connDomain, a * Real.exp (-c₁) = a := by
    rw [integral_const_mul, connDomain_def, integral_exp_neg_Ioi_zero, mul_one]
  rw [hop, hrate, witnessProfile_def]; ring

private lemma witnessProfile_loc_bdd (a s : ℝ) :
    ∃ M_p, ∀ r ∈ Metric.ball s 1, ∀ c ∈ connDomain, |witnessProfile a r c| ≤ M_p := by
  refine ⟨1 / 2 + (1 / 4 : ℝ) * Real.exp (|a| * (|s| + 1)), fun r hr c hc ↦ ?_⟩
  have hball : |r| ≤ |s| + 1 := by
    have hdr : |r - s| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hr
    linarith [abs_sub_abs_le_abs_sub r s]
  have hexp_r : Real.exp (-a * r) ≤ Real.exp (|a| * (|s| + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    calc -a * r ≤ |(-a * r)| := le_abs_self _
      _ = |a| * |r| := by rw [abs_mul, abs_neg]
      _ ≤ |a| * (|s| + 1) := mul_le_mul_of_nonneg_left hball (abs_nonneg _)
  have hc0 : 0 < c := hc
  have hdiff : |Real.exp (-c) - 1 / 2| ≤ 1 := by
    have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : 0 < Real.exp (-c) := Real.exp_pos (-c)
    rw [abs_le]; constructor <;> linarith
  rw [witnessProfile_def]
  calc |1 / 2 + (1 / 4 : ℝ) * Real.exp (-a * r) * (Real.exp (-c) - 1 / 2)|
      ≤ |1 / 2| + |(1 / 4 : ℝ) * Real.exp (-a * r) * (Real.exp (-c) - 1 / 2)| := abs_add_le _ _
    _ = 1 / 2 + (1 / 4 : ℝ) * Real.exp (-a * r) * |Real.exp (-c) - 1 / 2| := by
        rw [abs_of_pos (by norm_num), abs_mul, abs_mul, abs_of_pos (by norm_num),
          abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 / 2 + (1 / 4 : ℝ) * Real.exp (|a| * (|s| + 1)) * 1 := by gcongr
    _ = 1 / 2 + (1 / 4 : ℝ) * Real.exp (|a| * (|s| + 1)) := by ring

private lemma witnessProfile_nonconst_space {a : ℝ} :
    witnessProfile a 0 1 ≠ witnessProfile a 0 2 := by
  simp only [witnessProfile_def]
  intro h
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * Real.exp (-a * 0) := by positivity
  have hexp : Real.exp (-1 : ℝ) = Real.exp (-2 : ℝ) := by
    have hsub : (1 / 4 : ℝ) * Real.exp (-a * 0) * (Real.exp (-1 : ℝ) - Real.exp (-2 : ℝ)) = 0 := by
      linarith
    have h0 := (mul_eq_zero.mp hsub).resolve_left hpos.ne'
    linarith
  have := Real.exp_injective hexp
  norm_num at this

private lemma witnessProfile_nonconst_time {a : ℝ} (ha : a ≠ 0) :
    witnessProfile a 0 1 ≠ witnessProfile a 1 1 := by
  simp only [witnessProfile_def]
  intro h
  have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 3
  have hexp_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using (by norm_num at hsum; exact hsum : _)
  have hneg1 : Real.exp (-1 : ℝ) ≤ 2 / 5 := by
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
  have hne : Real.exp (-1 : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hexp : Real.exp (-a * 0) = Real.exp (-a * 1) := by
    have hmul : (1 / 4 : ℝ) * Real.exp (-a * 0) * (Real.exp (-1 : ℝ) - 1 / 2) =
        (1 / 4 : ℝ) * Real.exp (-a * 1) * (Real.exp (-1 : ℝ) - 1 / 2) := by linarith
    have h' := mul_right_cancel₀ hne hmul
    linarith
  have := Real.exp_injective hexp
  apply ha; linarith

private lemma assumption3_const (a : ℝ) (ha : 0 < a) :
    Assumption3 (fun _ _ ↦ a) (fun c ↦ Real.exp (-c)) where
  pos _ _ _ _ := ha
  mem_Linf := by
    have : IsProbabilityMeasure (connMeasure fun c : ℝ ↦ Real.exp (-c)) :=
      isProbabilityMeasure_connMeasure isConnectivityDensity_exp
    have hconst := eLpNorm_const (μ := (connMeasure fun c : ℝ ↦ Real.exp (-c)).prod
      (connMeasure fun c : ℝ ↦ Real.exp (-c))) (p := ⊤) a ENNReal.top_ne_zero (NeZero.ne _)
    change eLpNorm (fun _ : ℝ × ℝ ↦ a) ⊤ _ < ⊤
    rw [hconst]
    exact ENNReal.mul_lt_top eNorm_lt_top (by simp)

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 2** (`\label{rho}`,
`ochrombel_asymptotic_equilibrium`) using $g(c) = e^{-c}$, $B \equiv 1$, and a non-constant
time-dependent solution $\tilde{p}(s, c)$ converging to $\rho = 1/2$. -/
theorem witness_theorem2_ochrombel (t : ℝ) (ht : 0 ≤ t) :
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g : ℝ → ℝ := fun c ↦ Real.exp (-c)
    let m : ℝ → ℝ := fun _ ↦ 1
    let ptilde : ℝ → ℝ → ℝ := witnessProfile 1
    IsConnectivityDensity g ∧ Assumption3 B g ∧
      ptilde 0 1 ≠ ptilde 0 2 ∧ ptilde 0 1 ≠ ptilde 1 1 ∧
      (∫ c in connDomain, m c * (ptilde t c - (1 / 2 : ℝ)) ^ 2 * g c ≤
        (∫ c in connDomain, m c * (ptilde 0 c - (1 / 2 : ℝ)) ^ 2 * g c) *
          Real.exp (-(poincareSpectralGap B g (fun _ ↦ 1) m (fun _ ↦ 1) 1) * t)) ∧
      (∀ c : ℝ, scatteringRhs B g (fun _ ↦ (1 / 2 : ℝ)) c = 0) := by
  intro B g m ptilde
  let p₀ : ℝ → ℝ := fun c ↦ witnessProfile 1 0 c * g c
  have hg := isConnectivityDensity_exp
  have heig := isNormalizedEigenpair_one_of_symm (B := B) hg (fun _ _ _ _ ↦ rfl)
  let hp := hasWeightedPoincareBound_of_uniform_lower_bound (B := B) (M_n := 1) (M_m := 1)
    (bMin := 1) hg heig aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) zero_lt_one (fun _ _ _ _ ↦ le_rfl)
  have hthm := ochrombel_asymptotic_equilibrium (B := B) (g := g) (m := m) (p₀ := p₀)
    (ptilde := ptilde) (M_m := 1) (M_B := 1) hg (fun c _ ↦ Real.exp_pos _) heig hp
    (fun c _ ↦ by dsimp [p₀, ptilde, g]; field_simp [(Real.exp_pos (-c)).ne'])
    (fun s c _ ↦ witnessProfile_hasDerivAt 1 s c)
    (fun s ↦ (measurable_witnessProfile 1 s).aestronglyMeasurable)
    aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ aestronglyMeasurable_const)
    (witnessProfile_loc_bdd 1) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ zero_le_one)
    (fun _ _ _ _ ↦ le_rfl)
    (by change IntegrableOn (fun c ↦ (1 : ℝ) * 1 * g c) connDomain volume
        simpa [one_mul] using hg.integrable) ht
  have hρ : ∫ c in connDomain, m c * p₀ c = 1 / 2 := by
    simpa [m, p₀, one_mul] using witnessProfile_integral 1 0
  have hψ : hp.ψ = fun _ ↦ 1 := rfl
  have hν₂ : hp.ν₂ = 1 := div_one 1
  rw [hρ, hψ, hν₂] at hthm
  exact ⟨hg, assumption3_const 1 zero_lt_one, witnessProfile_nonconst_space,
    witnessProfile_nonconst_time one_ne_zero, hthm.1, hthm.2.1⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3** (`\label{thm5}`,
`continuous_opinion_asymptotic_equilibrium`) using $g(c) = e^{-c}$, $B \equiv 1$, $K \equiv 1$,
and a non-constant time-dependent solution $m_w(s, c)$ converging to $\rho_w = 1/2$. -/
theorem witness_theorem3_continuous_opinion (t : ℝ) (ht : 0 ≤ t) :
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let g : ℝ → ℝ := fun c ↦ Real.exp (-c)
    let mBK : ℝ → ℝ := fun _ ↦ 1
    let mw : ℝ → ℝ → ℝ := witnessProfile 1
    IsConnectivityDensity g ∧ Assumption4 B K g ∧
      mw 0 1 ≠ mw 0 2 ∧ mw 0 1 ≠ mw 1 1 ∧
      (∫ c in connDomain, mBK c * (mw t c - (1 / 2 : ℝ)) ^ 2 * g c ≤
        (∫ c in connDomain, mBK c * (mw 0 c - (1 / 2 : ℝ)) ^ 2 * g c) *
          Real.exp (-(poincareSpectralGap (continuousOpinionKernel B K) g (fun _ ↦ 1) mBK
            (fun _ ↦ 1) 1) * t)) ∧
      (∀ c : ℝ, continuousOpinionRhs B K g (fun _ ↦ (1 / 2 : ℝ)) c = 0) := by
  intro B K g mBK mw
  have hg := isConnectivityDensity_exp
  have h4 : Assumption4 B K g :=
    ⟨fun _ _ _ _ ↦ zero_lt_one, fun _ _ _ _ ↦ zero_lt_one, by
      change eLpNorm (fun _ : ℝ × ℝ ↦ (1 : ℝ) * 1) ∞ ((connMeasure g).prod (connMeasure g)) < ∞
      rw [show (fun _ : ℝ × ℝ ↦ (1 : ℝ) * 1) = Function.uncurry (fun _ _ ↦ 1) from by
        ext p; simp; rfl]
      exact (assumption3_const 1 zero_lt_one).mem_Linf⟩
  have hBK_eq : continuousOpinionKernel B K = fun _ _ ↦ 1 := by
    ext c c₁; rw [continuousOpinionKernel_def]; norm_num
  have heig := isNormalizedEigenpair_one_of_symm (B := continuousOpinionKernel B K) hg
    (fun _ _ _ _ ↦ by rw [hBK_eq])
  let hp := hasWeightedPoincareBound_of_uniform_lower_bound (B := continuousOpinionKernel B K)
    (M_n := 1) (M_m := 1) (bMin := 1) hg heig aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) zero_lt_one
    (fun _ _ _ _ ↦ by rw [hBK_eq])
  have hthm := continuous_opinion_asymptotic_equilibrium (B := B) (K := K) (g := g) (mBK := mBK)
    (mw := mw) (M_m := 1) (M_BK := 1) hg h4 heig hp
    (fun s c _ ↦ by rw [continuousOpinionRhs_def, hBK_eq]; exact witnessProfile_hasDerivAt 1 s c)
    (fun s ↦ (measurable_witnessProfile 1 s).aestronglyMeasurable) aestronglyMeasurable_const
    (by rw [hBK_eq]; exact aestronglyMeasurable_const)
    (fun _ _ ↦ by rw [hBK_eq]; exact aestronglyMeasurable_const)
    (witnessProfile_loc_bdd 1) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ by rw [hBK_eq])
    (by change IntegrableOn (fun c ↦ (1 : ℝ) * 1 * g c) connDomain volume
        simpa [one_mul] using hg.integrable) ht
  have hρ : ∫ c in connDomain, mBK c * mw 0 c * g c = 1 / 2 := by
    simpa [mBK, one_mul] using witnessProfile_integral 1 0
  have hψ : hp.ψ = fun _ ↦ 1 := rfl
  have hν₂ : hp.ν₂ = 1 := div_one 1
  rw [hρ, hψ, hν₂] at hthm
  exact ⟨hg, h4, witnessProfile_nonconst_space, witnessProfile_nonconst_time one_ne_zero,
    hthm.1, hthm.2.1⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 5** (`main.tex:731-736`,
`coevolving_ochrombel_asymptotic_equilibrium`) using $g^\infty(c) = e^{-c}$, $B \equiv 1$,
$P(c, c_*) = g^\infty(c)$ (stationary reset kernel with $P_g^\infty \equiv 1$), $\chi = 1$, and a
non-constant time-dependent solution $\tilde{p}(s, c)$ converging to $\rho_g = 1/2$. -/
theorem witness_theorem5_coevolving_ochrombel (t : ℝ) (ht : 0 ≤ t) :
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let gInf : ℝ → ℝ := fun c ↦ Real.exp (-c)
    let P : ℝ → ℝ → ℝ := fun c _ ↦ gInf c
    let mBP : ℝ → ℝ := fun _ ↦ 1
    let ptilde : ℝ → ℝ → ℝ := witnessProfile (3 / 2)
    IsConnectivityDensity gInf ∧ Assumption3 B gInf ∧ Assumption5 P gInf ∧
      (∀ c : ℝ, ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c) ∧
      ptilde 0 1 ≠ ptilde 0 2 ∧ ptilde 0 1 ≠ ptilde 1 1 ∧
      (∫ c in connDomain, mBP c * (ptilde t c - (1 / 2 : ℝ)) ^ 2 * gInf c ≤
        (∫ c in connDomain, mBP c * (ptilde 0 c - (1 / 2 : ℝ)) ^ 2 * gInf c) *
          Real.exp (-(poincareSpectralGap (coevolvingScatteringKernel B P gInf 1) gInf
            (fun _ ↦ 1) mBP (fun _ ↦ 1) (3 / 2)) * t)) ∧
      (∀ c : ℝ, coevolvingOchrombelRhs B P gInf (fun _ ↦ (1 / 2 : ℝ)) 1 c = 0) := by
  intro B gInf P mBP ptilde
  let p₀ : ℝ → ℝ := fun c ↦ witnessProfile (3 / 2) 0 c * gInf c
  have hg := isConnectivityDensity_exp
  have h3 := assumption3_const 1 zero_lt_one
  have hPg : ∀ c c₁, normalizedTransitionKernel P gInf c c₁ = 1 := fun c _ ↦ by
    rw [normalizedTransitionKernel_def, div_self (Real.exp_pos _).ne']
  have h5 : Assumption5 P gInf := by
    refine ⟨fun c _ c₁ _ ↦ by rw [hPg]; exact zero_lt_one, ?_⟩
    have hfun : Function.uncurry (normalizedTransitionKernel P gInf) = fun _ ↦ 1 := by
      ext p; exact hPg p.1 p.2
    rw [hfun]
    exact (assumption3_const 1 zero_lt_one).mem_Linf
  have hK_eq : coevolvingScatteringKernel B P gInf 1 = fun _ _ ↦ (3 / 2 : ℝ) := by
    ext c c₁; rw [coevolvingScatteringKernel_def, hPg]; norm_num
  have heig := isNormalizedEigenpair_one_of_symm (B := coevolvingScatteringKernel B P gInf 1) hg
    (fun _ _ _ _ ↦ by rw [hK_eq])
  let hp := hasWeightedPoincareBound_of_uniform_lower_bound
    (B := coevolvingScatteringKernel B P gInf 1) (M_n := 1) (M_m := 1) (bMin := 3 / 2)
    hg heig aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) (by norm_num) (fun _ _ _ _ ↦ by rw [hK_eq])
  have hthm := coevolving_ochrombel_asymptotic_equilibrium (B := B) (P := P) (gInf := gInf)
    (mBP := mBP) (p₀ := p₀) (ptilde := ptilde) (χ := 1) (M_m := 1) (M_K := 3 / 2)
    hg (fun c _ ↦ Real.exp_pos _) h3 h5 zero_lt_one heig hp
    (fun c _ ↦ by dsimp [p₀, ptilde, gInf]; field_simp [(Real.exp_pos (-c)).ne'])
    (fun s c _ ↦ by
      rw [coevolvingOchrombelRhs_def, hK_eq]; exact witnessProfile_hasDerivAt (3 / 2) s c)
    (fun s ↦ (measurable_witnessProfile (3 / 2) s).aestronglyMeasurable)
    aestronglyMeasurable_const
    (by rw [hK_eq]; exact aestronglyMeasurable_const)
    (fun _ _ ↦ by rw [hK_eq]; exact aestronglyMeasurable_const)
    (witnessProfile_loc_bdd (3 / 2)) (fun _ _ ↦ le_rfl) (fun _ _ _ _ ↦ by rw [hK_eq])
    (by change IntegrableOn (fun c ↦ (1 : ℝ) * 1 * gInf c) connDomain volume
        simpa [one_mul] using hg.integrable) ht
  have hρ : ∫ c in connDomain, mBP c * p₀ c = 1 / 2 := by
    simpa [mBP, p₀, one_mul] using witnessProfile_integral (3 / 2) 0
  have hstat : ∀ c : ℝ, ∫ c₁ in connDomain, P c c₁ * gInf c₁ = gInf c := fun c ↦ by
    change ∫ c₁ in connDomain, gInf c * gInf c₁ = gInf c
    rw [integral_const_mul, connDomain_def, integral_exp_neg_Ioi_zero, mul_one]
  have hψ : hp.ψ = fun _ ↦ 1 := rfl
  have hν₂ : hp.ν₂ = 3 / 2 := div_one (3 / 2)
  rw [hρ, hψ, hν₂] at hthm
  exact ⟨hg, h3, h5, hstat, witnessProfile_nonconst_space,
    witnessProfile_nonconst_time (by norm_num), hthm.1, hthm.2.1⟩

end Papers.arxiv_2407_03375
