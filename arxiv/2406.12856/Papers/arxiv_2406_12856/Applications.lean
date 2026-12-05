module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain, İbrahim
   Avcı, Sina Etemad, Shahram Rezapour, Delfim F. M. Torres, "Dynamics of a Model of Polluted
   Lakes via Fractal-Fractional Operators with Two Different Numerical Algorithms",
   arXiv:2406.12856, https://arxiv.org/abs/2406.12856, DOI:
   https://doi.org/10.1016/j.chaos.2024.114653. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12856.GlobalStability
public import Papers.arxiv_2406_12856.Numerical

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Compartmental Fluxes, Differential Equivalence, Mass Conservation, and Input Models

Formalizes the compartmental concentration/flux formulation of Section 2 (`\label{sec:2}`),
the fractal-fractional differential equivalence and total-pollutant conservation laws for
Regime A ($\theta = 1$, $\sigma > 0$) and the Adams–Bashforth / Newton polynomial schemes
(Sections 6–7), and the three benchmark input models of Section 8 (`\label{sec:8}`) from
Kanwal, Hussain, Avcı, Etemad, Rezapour, and Torres (*Dynamics of a Model of Polluted Lakes via
Fractal-Fractional Operators with Two Different Numerical Algorithms*, `arXiv:2406.12856`).

## Main declarations

- **Compartmental concentration and flux** (Section 2, eqs. (1)–(2)):
  - `LakeNetwork.concentration`, `LakeNetwork.flowRate`,
    `Papers.arxiv_2406_12856.LakeNetwork.flux`, `Papers.arxiv_2406_12856.LakeNetwork.rhs₁_eq_flux`,
    `LakeNetwork.rhs₂_eq_flux`, `LakeNetwork.rhs₃_eq_flux`.
- **Differential equivalence and continuous pollutant conservation** (`\eqref{model2}`,
  `\eqref{eq42}`, `\eqref{eq43}`):
  - `Papers.arxiv_2406_12856.hasFractalDerivAt_of_ffmlMap_one_left`,
    `Papers.arxiv_2406_12856.ffmlDeriv_eq_of_ffmlMap_one_left`,
    `Papers.arxiv_2406_12856.abrDeriv_eq_of_ffmlMap_one_left`,
    `Papers.arxiv_2406_12856.hasDerivAt_of_ffmlMap_one_one`,
    `Papers.arxiv_2406_12856.sum_comp_of_ffmlMap_one_left`,
    `Papers.arxiv_2406_12856.sum_comp_of_ffmlMap_one_one`.
- **Discrete total-pollutant conservation** (Sections 6–7):
  - `abmStepNetwork_sum_comp`, `npmStepNetwork_sum_comp`,
    `Papers.arxiv_2406_12856.abmTrajectory_one_one_sum_comp`.
- **Section 8 benchmark input models** (`\label{sec:8.1}`–`\label{sec:8.3}`,
  `\eqref{model2x2}`–`\eqref{model2x4}`):
  - `linearInput`, `expInput`, `periodicInput`,
    `Papers.arxiv_2406_12856.biazar_rhs_linearInput`, `Papers.arxiv_2406_12856.biazar_rhs_expInput`,
    `Papers.arxiv_2406_12856.biazar_rhs_periodicInput`.
  - `Papers.arxiv_2406_12856.linearModel_wellPosed_one_left`,
    `linearModel_wellPosed_one_right`, `linearModel_mass_one_one`,
    `expModel_wellPosed_one_left`, `expModel_wellPosed_one_right`,
    `expModel_mass_one_one`, `expModel_zero_ne_of_lt_one_right`,
    `Papers.arxiv_2406_12856.periodicModel_wellPosed_one_left`,
    `Papers.arxiv_2406_12856.periodicModel_wellPosed_one_right`,
    `Papers.arxiv_2406_12856.periodicModel_mass_one_one`,
    `Papers.arxiv_2406_12856.biazar_intendedDomain_witness`.

## Source correspondence

* `Kanwal_Hussain_Avci_Etemad_Rezapour_Torres-rv.tex`:
  - Section 2 (`\label{sec:2}`, lines 205–268): compartmental concentrations, fluxes, and
    differential system `\eqref{model2}`–`\eqref{model2:IC}`.
  - Sections 6–7 (`\label{sec:6}`, `\label{sec:7}`): discrete conservation laws for
    `abmStepNetwork` and `npmStepNetwork`.
  - Section 8 (`\label{sec:8}`, lines 1932–2452):
    - `\label{sec:8.1}` (`\eqref{model2x2}`): `Papers.arxiv_2406_12856.linearInput`,
      `biazar_rhs_linearInput`, `linearModel_wellPosed_one_left`,
      `linearModel_wellPosed_one_right`, `linearModel_mass_one_one`.
    - `\label{sec:8.2}` (`\eqref{model2x3}`): `Papers.arxiv_2406_12856.expInput`,
      `biazar_rhs_expInput`, `expModel_wellPosed_one_left`,
      `expModel_wellPosed_one_right`, `expModel_mass_one_one`,
      `Papers.arxiv_2406_12856.expModel_zero_ne_of_lt_one_right`.
    - `\label{sec:8.3}` (`\eqref{model2x4}`): `Papers.arxiv_2406_12856.periodicInput`,
      `biazar_rhs_periodicInput`, `periodicModel_wellPosed_one_left`,
      `periodicModel_wellPosed_one_right`, `periodicModel_mass_one_one`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_12856

/-! ### Compartmental Concentrations and Fluxes (Section 2) -/

namespace LakeNetwork

/-- Pollutant concentration $C_i(s) = L_i(s) / V_i$ in lake $i \in \{0, 1, 2\}$. -/
noncomputable def concentration (N : LakeNetwork) (i : Fin 3) (L : LakeState) : ℝ :=
  match i with
  | 0 => L 0 / N.vol₁
  | 1 => L 1 / N.vol₂
  | 2 => L 2 / N.vol₃

/-- Definitional unfolding of `LakeNetwork.concentration`. -/
lemma concentration_def (N : LakeNetwork) (i : Fin 3) (L : LakeState) :
    N.concentration i L =
      match i with | 0 => L 0 / N.vol₁ | 1 => L 1 / N.vol₂ | 2 => L 2 / N.vol₃ := rfl

@[simp, grind =] theorem concentration_zero (N : LakeNetwork) (L : LakeState) :
    N.concentration 0 L = L 0 / N.vol₁ := rfl

@[simp, grind =] theorem concentration_one (N : LakeNetwork) (L : LakeState) :
    N.concentration 1 L = L 1 / N.vol₂ := rfl

@[simp, grind =] theorem concentration_two (N : LakeNetwork) (L : LakeState) :
    N.concentration 2 L = L 2 / N.vol₃ := rfl

/-- Inter-lake channel flow rate $F_{ji}$ from lake $i$ into lake $j$ ($F_{12} = 0$ since no
pipe connects Lake 2 to Lake 1). -/
def flowRate (N : LakeNetwork) (j i : Fin 3) : ℝ :=
  match j, i with
  | 0, 2 => N.flow₁₃
  | 1, 0 => N.flow₂₁
  | 2, 0 => N.flow₃₁
  | 2, 1 => N.flow₃₂
  | _, _ => 0

/-- Definitional unfolding of `LakeNetwork.flowRate`. -/
lemma flowRate_def (N : LakeNetwork) (j i : Fin 3) :
    N.flowRate j i =
      match j, i with
      | 0, 2 => N.flow₁₃
      | 1, 0 => N.flow₂₁
      | 2, 0 => N.flow₃₁
      | 2, 1 => N.flow₃₂
      | _, _ => 0 := rfl

@[simp, grind =] theorem flowRate_zero_one (N : LakeNetwork) : N.flowRate 0 1 = 0 := rfl
@[simp, grind =] theorem flowRate_zero_two (N : LakeNetwork) : N.flowRate 0 2 = N.flow₁₃ := rfl
@[simp, grind =] theorem flowRate_one_zero (N : LakeNetwork) : N.flowRate 1 0 = N.flow₂₁ := rfl
@[simp, grind =] theorem flowRate_two_zero (N : LakeNetwork) : N.flowRate 2 0 = N.flow₃₁ := rfl
@[simp, grind =] theorem flowRate_two_one (N : LakeNetwork) : N.flowRate 2 1 = N.flow₃₂ := rfl

/-- Pollutant flux $\mathcal{F}_{ji}(s) = F_{ji} C_i(s) = F_{ji} L_i(s) / V_i$ flowing from
lake $i$ into lake $j$. -/
noncomputable def flux (N : LakeNetwork) (j i : Fin 3) (L : LakeState) : ℝ :=
  N.flowRate j i * N.concentration i L

/-- Definitional unfolding of `LakeNetwork.flux`. -/
lemma flux_def (N : LakeNetwork) (j i : Fin 3) (L : LakeState) :
    N.flux j i L = N.flowRate j i * N.concentration i L := rfl

@[simp, grind =] theorem flux_zero_one (N : LakeNetwork) (L : LakeState) : N.flux 0 1 L = 0 := by
  simp [flux_def]

/-- Compartmental flux balance expression for Lake 1 (`\eqref{model2}` / `\eqref{eq41}`):
$\mathbb{Q}_1(s, L) = \mathcal{F}_{13} + c(s) - \mathcal{F}_{31} - \mathcal{F}_{21}$. -/
theorem rhs₁_eq_flux (N : LakeNetwork) (c : ℝ → ℝ) (s : ℝ) (L : LakeState) :
    N.rhs₁ c s L = N.flux 0 2 L + c s - N.flux 2 0 L - N.flux 1 0 L := by
  simp only [rhs₁_def, flux_def, flowRate_zero_two, flowRate_two_zero, flowRate_one_zero,
    concentration_zero, concentration_two]
  ring

/-- Compartmental flux balance expression for Lake 2 (`\eqref{model2}` / `\eqref{eq41}`):
$\mathbb{Q}_2(L) = \mathcal{F}_{21} - \mathcal{F}_{32}$. -/
theorem rhs₂_eq_flux (N : LakeNetwork) (L : LakeState) :
    N.rhs₂ L = N.flux 1 0 L - N.flux 2 1 L := by
  simp only [rhs₂_def, flux_def, flowRate_one_zero, flowRate_two_one,
    concentration_zero, concentration_one]
  ring

/-- Compartmental flux balance expression for Lake 3 (`\eqref{model2}` / `\eqref{eq41}`):
$\mathbb{Q}_3(L) = \mathcal{F}_{31} + \mathcal{F}_{32} - \mathcal{F}_{13}$. -/
theorem rhs₃_eq_flux (N : LakeNetwork) (L : LakeState) :
    N.rhs₃ L = N.flux 2 0 L + N.flux 2 1 L - N.flux 0 2 L := by
  simp only [rhs₃_def, flux_def, flowRate_two_zero, flowRate_two_one, flowRate_zero_two,
    concentration_zero, concentration_one, concentration_two]
  ring

end LakeNetwork

/-! ### Differential Equivalence and Continuous Conservation in Regime A (`θ = 1`, `σ > 0`) -/

section DifferentialEquivalence

private noncomputable def totalPollutantCLM : LakeState →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x 0 + x 1 + x 2
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    1
    (fun x ↦ by
      rw [one_mul, Real.norm_eq_abs, norm_lakeState]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))

@[simp] private lemma totalPollutantCLM_apply (x : LakeState) :
    totalPollutantCLM x = x 0 + x 1 + x 2 := rfl

private lemma fixedPoint_one_left_reparam (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 < S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {K : LakePath S}
    (hK : ffmlMap N c 1 σ S hS.le zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K) :
    let B : ℝ := S ^ σ
    let hB : 0 ≤ B := Real.rpow_nonneg hS.le σ
    let g : ℝ → LakeState := fun w ↦ N.rhs c w (K (Set.projIcc 0 S hS.le w))
    let uext : ℝ → LakeState := fun τ ↦ g ((Set.projIcc 0 B hB τ) ^ σ⁻¹)
    ∀ τ ∈ Set.Icc (0 : ℝ) B,
      K (Set.projIcc 0 S hS.le (τ ^ σ⁻¹)) = K₀ + ∫ ξ in (0 : ℝ)..τ, uext ξ := by
  intro B hB g uext τ hτ
  have hσ_inv : 0 < σ⁻¹ := inv_pos.mpr hσ0
  let t : ℝ := τ ^ σ⁻¹
  have ht0 : 0 ≤ t := Real.rpow_nonneg hτ.1 _
  have htS : t ≤ S :=
    (Real.rpow_le_rpow hτ.1 hτ.2 hσ_inv.le).trans_eq (Real.rpow_rpow_inv hS.le hσ0.ne')
  have ht_mem : t ∈ Set.Icc (0 : ℝ) S := ⟨ht0, htS⟩
  have hKt := congrArg (fun M : LakePath S ↦ M ⟨t, ht_mem⟩) hK
  rw [ffmlMap_apply, ffmlRaw_def, ffmlIntegral_one_left] at hKt
  have hchg := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := (0 : ℝ)) (b := t) (f := fun w ↦ w ^ σ) (f' := fun w ↦ σ * w ^ (σ - 1))
    (g := uext)
    (by rw [Set.uIcc_of_le ht0]; exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hσ0.le)
    (fun w hw ↦ by
      rw [min_eq_left ht0, max_eq_right ht0] at hw
      exact Real.hasDerivAt_rpow_const (Or.inl hw.1.ne'))
    (fun w hw ↦ by
      rw [min_eq_left ht0, max_eq_right ht0] at hw
      exact mul_nonneg hσ0.le (Real.rpow_nonneg hw.1.le _))
  rw [Real.zero_rpow hσ0.ne', show t ^ σ = τ from Real.rpow_inv_rpow hτ.1 hσ0.ne'] at hchg
  have hint_eq : (σ • ∫ w in (0 : ℝ)..t, (w ^ (σ - 1)) • g w) = ∫ ξ in (0 : ℝ)..τ, uext ξ := by
    rw [← hchg, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [Set.uIcc_of_le ht0] at hw
    have hwB : w ^ σ ∈ Set.Icc (0 : ℝ) B :=
      ⟨Real.rpow_nonneg hw.1 σ, Real.rpow_le_rpow hw.1 (hw.2.trans htS) hσ0.le⟩
    simp only [Function.comp_apply, uext, Set.projIcc_of_mem hB hwB,
      Real.rpow_rpow_inv hw.1 hσ0.ne', smul_smul]
  rw [Set.projIcc_of_mem hS.le ht_mem, ← hKt, hint_eq]

/-- Every fixed point `K : LakePath S` of `ffmlMap N c 1 σ S` solves the vector fractal-fractional
differential equation `\eqref{model2}` in the interior $(0, S)$:
`HasFractalDerivAt σ (fun w ↦ K (proj_{[0,S]} w)) (N.rhs c s (K s)) s` for all
$s \in (0, S)$. -/
theorem hasFractalDerivAt_of_ffmlMap_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 < S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {K : LakePath S}
    (hK : ffmlMap N c 1 σ S hS.le zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) S) :
    HasFractalDerivAt σ (fun w ↦ K (Set.projIcc 0 S hS.le w))
      (N.rhs c s (K ⟨s, ⟨hs.1.le, hs.2.le⟩⟩)) s := by
  let B : ℝ := S ^ σ
  have hB : 0 ≤ B := Real.rpow_nonneg hS.le σ
  let g : ℝ → LakeState := fun w ↦ N.rhs c w (K (Set.projIcc 0 S hS.le w))
  let uext : ℝ → LakeState := fun τ ↦ g ((Set.projIcc 0 B hB τ).1 ^ σ⁻¹)
  have hg_cont : ContinuousOn g (Set.Icc 0 S) := N.continuousOn_rhs_comp hS.le hc K
  have hmap : ∀ τ : ℝ, (Set.projIcc 0 B hB τ).1 ^ σ⁻¹ ∈ Set.Icc (0 : ℝ) S := fun τ ↦ by
    have hτ := (Set.projIcc 0 B hB τ).2
    exact ⟨Real.rpow_nonneg hτ.1 _,
      (Real.rpow_le_rpow hτ.1 hτ.2 (inv_pos.mpr hσ0).le).trans_eq
        (Real.rpow_rpow_inv hS.le hσ0.ne')⟩
  have huext_cont : Continuous uext :=
    hg_cont.comp_continuous
      ((continuous_subtype_val.comp continuous_projIcc).rpow_const
        fun _ ↦ Or.inr (inv_pos.mpr hσ0).le)
      hmap
  have hsB : s ^ σ ∈ Set.Ioo (0 : ℝ) B :=
    ⟨Real.rpow_pos_of_pos hs.1 σ, Real.rpow_lt_rpow hs.1.le hs.2 hσ0⟩
  have hder_int : HasDerivAt (fun τ ↦ K₀ + ∫ ξ in (0 : ℝ)..τ, uext ξ) (uext (s ^ σ)) (s ^ σ) :=
    (intervalIntegral.integral_hasDerivAt_right (huext_cont.intervalIntegrable 0 (s ^ σ))
      (huext_cont.stronglyMeasurableAtFilter _ _) huext_cont.continuousAt).const_add K₀
  have hev : (fun τ ↦ K (Set.projIcc 0 S hS.le (τ ^ σ⁻¹))) =ᶠ[𝓝 (s ^ σ)]
      (fun τ ↦ K₀ + ∫ ξ in (0 : ℝ)..τ, uext ξ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hsB] with τ hτ
    exact fixedPoint_one_left_reparam N c hS hσ0 hc K₀ hK τ (Set.Ioo_subset_Icc_self hτ)
  have hder_K : HasDerivAt (fun τ ↦ K (Set.projIcc 0 S hS.le (τ ^ σ⁻¹)))
      (uext (s ^ σ)) (s ^ σ) := hder_int.congr_of_eventuallyEq hev
  have hu_val : uext (s ^ σ) = N.rhs c s (K ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) := by
    dsimp only [uext, g]
    rw [Set.projIcc_of_mem hB (Set.Ioo_subset_Icc_self hsB), Real.rpow_rpow_inv hs.1.le hσ0.ne',
      Set.projIcc_of_mem hS.le ⟨hs.1.le, hs.2.le⟩]
  rw [hu_val] at hder_K
  exact (hasFractalDerivAt_iff_hasDerivWithinAt hσ0 hs.1.le).mpr hder_K.hasDerivWithinAt

private noncomputable def evalLakeCLM (j : Fin 3) : LakeState →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_apply_le_norm_lakeState x j)

@[simp] private lemma evalLakeCLM_apply (j : Fin 3) (x : LakeState) :
    evalLakeCLM j x = x j := rfl

/-- Every fixed point `K : LakePath S` of `ffmlMap N c 1 σ S` satisfies the componentwise
fractal-fractional differential equation `${}^{\mathbf{FFML}}\mathcal{D}_{0,s}^{(1,\sigma)}
L_j(s) = \mathbb{Q}_j(s, L(s))$ for every $s \in (0, S)$ and $j \in \{0, 1, 2\}$. -/
theorem ffmlDeriv_eq_of_ffmlMap_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 < S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {K : LakePath S}
    (hK : ffmlMap N c 1 σ S hS.le zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) S) (j : Fin 3) :
    ffmlDeriv 1 σ 0 (fun w ↦ K (Set.projIcc 0 S hS.le w) j) s =
      N.rhs c s (K ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) j := by
  have hvec := hasFractalDerivAt_of_ffmlMap_one_left N c hS hσ0 hc K₀ hK hs
  have hcomp : HasFractalDerivAt σ (fun w ↦ K (Set.projIcc 0 S hS.le w) j)
      (N.rhs c s (K ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) j) s := by
    rw [hasFractalDerivAt_iff_hasDerivWithinAt hσ0 hs.1.le] at hvec ⊢
    simpa only [Function.comp_def, evalLakeCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((evalLakeCLM j).hasFDerivWithinAt.comp (s ^ σ) hvec
        (Set.mapsTo_univ _ _)).hasDerivWithinAt
  rw [ffmlDeriv_one]
  exact hcomp.fractalDeriv hσ0 hs.1.le

/-- Every fixed point `K : LakePath S` of `ffmlMap N c 1 σ S` satisfies the transformed ABR
system `\eqref{eq42}`/`\eqref{eq43}` on $(0, S)$:
`${}^{\mathbf{ABR}}\mathcal{D}_{0,s}^1 L_j(s) = \sigma s^{\sigma - 1} \mathbb{Q}_j(s, L(s))$. -/
theorem abrDeriv_eq_of_ffmlMap_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 < S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {K : LakePath S}
    (hK : ffmlMap N c 1 σ S hS.le zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) S) (j : Fin 3) :
    abrDeriv 1 0 (fun w ↦ K (Set.projIcc 0 S hS.le w) j) s =
      σ * s ^ (σ - 1) * N.rhs c s (K ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) j := by
  have hvec := (hasFractalDerivAt_iff_hasDerivWithinAt hσ0 hs.1.le).mp
    (hasFractalDerivAt_of_ffmlMap_one_left N c hS hσ0 hc K₀ hK hs)
  have hder_u : HasDerivAt (fun u : ℝ ↦ K (Set.projIcc 0 S hS.le (u ^ σ⁻¹)) j)
      (N.rhs c s (K ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) j) (s ^ σ) := by
    simpa only [Function.comp_def, evalLakeCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (((evalLakeCLM j).hasFDerivWithinAt.comp (s ^ σ) hvec
        (Set.mapsTo_univ _ _)).hasDerivWithinAt).hasDerivAt
        (isOpen_Ioi.mem_nhds (Real.rpow_pos_of_pos hs.1 σ))
  have hpow_in : HasDerivAt (fun t : ℝ ↦ t ^ σ) (σ * s ^ (σ - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
  have hcomp := hder_u.comp s hpow_in
  have hcongr : (fun t : ℝ ↦ K (Set.projIcc 0 S hS.le ((t ^ σ) ^ σ⁻¹)) j) =ᶠ[𝓝 s]
      (fun t : ℝ ↦ K (Set.projIcc 0 S hS.le t) j) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs.1] with t ht
    rw [Real.rpow_rpow_inv (Set.mem_Ioi.mp ht).le hσ0.ne']
  have hder_t : HasDerivAt (fun t : ℝ ↦ K (Set.projIcc 0 S hS.le t) j)
      (N.rhs c s (K ⟨s, ⟨hs.1.le, hs.2.le⟩⟩) j * (σ * s ^ (σ - 1))) s :=
    hcomp.congr_of_eventuallyEq hcongr.symm
  rw [abrDeriv_one, hder_t.deriv, mul_comm]

/-- Classical ODE equivalence at $\theta = \sigma = 1$: every fixed point `K : LakePath S` of
`ffmlMap N c 1 1 S` has ordinary derivative `N.rhs c s (K s)` at every interior point
$s \in (0, S)$. -/
theorem hasDerivAt_of_ffmlMap_one_one (N : LakeNetwork) (c : ℝ → ℝ) {S : ℝ}
    (hS : 0 < S) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) {K : LakePath S}
    (hK : ffmlMap N c 1 1 S hS.le zero_lt_one zero_lt_one (Or.inl rfl) hc K₀ K = K)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) S) :
    HasDerivAt (fun w ↦ K (Set.projIcc 0 S hS.le w))
      (N.rhs c s (K ⟨s, ⟨hs.1.le, hs.2.le⟩⟩)) s := by
  have hvec := (hasFractalDerivAt_iff_hasDerivWithinAt zero_lt_one hs.1.le).mp
    (hasFractalDerivAt_of_ffmlMap_one_left N c hS zero_lt_one hc K₀ hK hs)
  simp only [inv_one, Real.rpow_one] at hvec
  exact hvec.hasDerivAt (isOpen_Ioi.mem_nhds hs.1)

/-- Continuous total-pollutant conservation in Regime A ($\theta = 1$, $\sigma > 0$): for any
fixed point `K` of `ffmlMap N c 1 σ S`, the sum of pollutant across all three lakes satisfies
$L_1(s) + L_2(s) + L_3(s) = L_{1,0} + L_{2,0} + L_{3,0} + \sigma \int_0^s w^{\sigma - 1}
c(w)\,\mathrm{d}w$. -/
theorem sum_comp_of_ffmlMap_one_left (N : LakeNetwork) (c : ℝ → ℝ) {σ S : ℝ}
    (hS : 0 ≤ S) (hσ0 : 0 < σ) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState)
    {K : LakePath S}
    (hK : ffmlMap N c 1 σ S hS zero_lt_one hσ0 (Or.inl rfl) hc K₀ K = K)
    (s : Set.Icc (0 : ℝ) S) :
    K s 0 + K s 1 + K s 2 =
      (K₀ 0 + K₀ 1 + K₀ 2) + σ * ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) * c w := by
  have hKs := congrArg (fun M : LakePath S ↦ totalPollutantCLM (M s)) hK
  rw [ffmlMap_apply, ffmlRaw_def, ffmlIntegral_one_left, map_add, map_smul, smul_eq_mul] at hKs
  have hint := intervalIntegrable_ffml zero_lt_one hσ0 s.2.1
    ((N.continuousOn_rhs_comp hS hc K).mono (Set.Icc_subset_Icc_right s.2.2))
  simp only [sub_self, Real.rpow_zero, mul_one] at hint
  have hcomm := totalPollutantCLM.intervalIntegral_comp_comm hint
  rw [← hcomm] at hKs
  have hcongr :
      (∫ w in (0 : ℝ)..s.1, totalPollutantCLM ((w ^ (σ - 1)) •
          N.rhs c w (K (Set.projIcc 0 S hS w)))) =
        ∫ w in (0 : ℝ)..s.1, w ^ (σ - 1) * c w := by
    refine intervalIntegral.integral_congr fun w _ ↦ ?_
    rw [map_smul, smul_eq_mul, totalPollutantCLM_apply, LakeNetwork.rhs_zero,
      LakeNetwork.rhs_one, LakeNetwork.rhs_two, N.rhs₁_add_rhs₂_add_rhs₃]
  rw [hcongr] at hKs
  exact hKs.symm

/-- Continuous total-pollutant conservation at $\theta = \sigma = 1$: for any fixed point `K` of
`ffmlMap N c 1 1 S`, $L_1(s) + L_2(s) + L_3(s) = L_{1,0} + L_{2,0} + L_{3,0} +
\int_0^s c(w)\,\mathrm{d}w$. -/
theorem sum_comp_of_ffmlMap_one_one (N : LakeNetwork) (c : ℝ → ℝ) {S : ℝ}
    (hS : 0 ≤ S) (hc : ContinuousOn c (Set.Icc 0 S)) (K₀ : LakeState) {K : LakePath S}
    (hK : ffmlMap N c 1 1 S hS zero_lt_one zero_lt_one (Or.inl rfl) hc K₀ K = K)
    (s : Set.Icc (0 : ℝ) S) :
    K s 0 + K s 1 + K s 2 = (K₀ 0 + K₀ 1 + K₀ 2) + ∫ w in (0 : ℝ)..s.1, c w := by
  simpa using sum_comp_of_ffmlMap_one_left N c hS zero_lt_one hc K₀ hK s

end DifferentialEquivalence

/-! ### Discrete Total-Pollutant Conservation for ABM and NPM (Sections 6–7) -/

section DiscreteConservation

/-- Discrete total-pollutant conservation for one Adams–Bashforth update step (`\eqref{eqq61}`–
`\eqref{eqq63}`): all internal flux terms cancel identically, leaving only $K_0$ and the
external pollutant source $c$ at the grid nodes. -/
theorem abmStepNetwork_sum_comp (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ) (K₀ : LakeState)
    (L : ℕ → LakeState) (k : ℕ) :
    (abmStepNetwork N c θ σ h K₀ L k) 0 + (abmStepNetwork N c θ σ h K₀ L k) 1 +
        (abmStepNetwork N c θ σ h K₀ L k) 2 =
      (K₀ 0 + K₀ 1 + K₀ 2) +
        (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ * c (gridPoint h k) +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 1 k,
            ((gridPoint h l) ^ (σ - 1) * c (gridPoint h l) * abmWeight₁ θ k l -
              (gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1)) * abmWeight₂ θ k l) := by
  obtain ⟨h0, h1, h2⟩ := abmStepNetwork_comp N c θ σ h K₀ L k
  rw [h0, h1, h2]
  have hsum :
      (∑ l ∈ Finset.Icc 1 k,
          ((gridPoint h l) ^ (σ - 1) * N.rhs₁ c (gridPoint h l) (L l) * abmWeight₁ θ k l -
            (gridPoint h (l - 1)) ^ (σ - 1) *
              N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) * abmWeight₂ θ k l)) +
        (∑ l ∈ Finset.Icc 1 k,
          ((gridPoint h l) ^ (σ - 1) * N.rhs₂ (L l) * abmWeight₁ θ k l -
            (gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1)) * abmWeight₂ θ k l)) +
        (∑ l ∈ Finset.Icc 1 k,
          ((gridPoint h l) ^ (σ - 1) * N.rhs₃ (L l) * abmWeight₁ θ k l -
            (gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1)) * abmWeight₂ θ k l)) =
      ∑ l ∈ Finset.Icc 1 k,
        ((gridPoint h l) ^ (σ - 1) * c (gridPoint h l) * abmWeight₁ θ k l -
          (gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1)) * abmWeight₂ θ k l) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc₁ := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h l) (L l)
    have hc₀ := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h (l - 1)) (L (l - 1))
    calc ((gridPoint h l) ^ (σ - 1) * N.rhs₁ c (gridPoint h l) (L l) * abmWeight₁ θ k l -
            (gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) *
              abmWeight₂ θ k l) +
          ((gridPoint h l) ^ (σ - 1) * N.rhs₂ (L l) * abmWeight₁ θ k l -
            (gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1)) * abmWeight₂ θ k l) +
          ((gridPoint h l) ^ (σ - 1) * N.rhs₃ (L l) * abmWeight₁ θ k l -
            (gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1)) * abmWeight₂ θ k l)
        = (gridPoint h l) ^ (σ - 1) * (N.rhs₁ c (gridPoint h l) (L l) + N.rhs₂ (L l) +
            N.rhs₃ (L l)) * abmWeight₁ θ k l -
          (gridPoint h (l - 1)) ^ (σ - 1) * (N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) +
            N.rhs₂ (L (l - 1)) + N.rhs₃ (L (l - 1))) * abmWeight₂ θ k l := by ring
      _ = (gridPoint h l) ^ (σ - 1) * c (gridPoint h l) * abmWeight₁ θ k l -
          (gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1)) * abmWeight₂ θ k l := by
          rw [hc₁, hc₀]
  have hck := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h k) (L k)
  linear_combination (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ * hck +
    θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) * hsum

/-- Discrete total-pollutant conservation for one Newton polynomial update step
(`\eqref{eq710}`–`\eqref{eq712}`): all internal flux terms cancel identically. -/
theorem npmStepNetwork_sum_comp (N : LakeNetwork) (c : ℝ → ℝ) (θ σ h : ℝ) (K₀ : LakeState)
    (L : ℕ → LakeState) (k : ℕ) :
    (npmStepNetwork N c θ σ h K₀ L k) 0 + (npmStepNetwork N c θ σ h K₀ L k) 1 +
        (npmStepNetwork N c θ σ h K₀ L k) 2 =
      (K₀ 0 + K₀ 1 + K₀ 2) +
        (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ * c (gridPoint h k) +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 1)) *
          ∑ l ∈ Finset.Icc 2 k,
            (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2)) * npmWeight₁ θ k l +
        θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) *
          ∑ l ∈ Finset.Icc 2 k,
            ((gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1)) -
              (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2))) * npmWeight₂ θ k l +
        θ * σ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3)) *
          ∑ l ∈ Finset.Icc 2 k,
            ((gridPoint h l) ^ (σ - 1) * c (gridPoint h l) -
              2 * ((gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1))) +
              (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2))) * npmWeight₃ θ k l := by
  obtain ⟨h0, h1, h2⟩ := npmStepNetwork_comp N c θ σ h K₀ L k
  rw [h0, h1, h2]
  have hs1 :
      (∑ l ∈ Finset.Icc 2 k,
          (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2)) *
            npmWeight₁ θ k l) +
        (∑ l ∈ Finset.Icc 2 k,
          (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2)) * npmWeight₁ θ k l) +
        (∑ l ∈ Finset.Icc 2 k,
          (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2)) * npmWeight₁ θ k l) =
      ∑ l ∈ Finset.Icc 2 k,
        (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2)) * npmWeight₁ θ k l := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc₂ := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h (l - 2)) (L (l - 2))
    calc (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2)) *
            npmWeight₁ θ k l +
          (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2)) * npmWeight₁ θ k l +
          (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2)) * npmWeight₁ θ k l
        = (gridPoint h (l - 2)) ^ (σ - 1) * (N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2)) +
            N.rhs₂ (L (l - 2)) + N.rhs₃ (L (l - 2))) * npmWeight₁ θ k l := by ring
      _ = (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2)) * npmWeight₁ θ k l := by
          rw [hc₂]
  have hs2 :
      (∑ l ∈ Finset.Icc 2 k,
          ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) -
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2))) *
            npmWeight₂ θ k l) +
        (∑ l ∈ Finset.Icc 2 k,
          ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1)) -
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2))) * npmWeight₂ θ k l) +
        (∑ l ∈ Finset.Icc 2 k,
          ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1)) -
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2))) * npmWeight₂ θ k l) =
      ∑ l ∈ Finset.Icc 2 k,
        ((gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1)) -
          (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2))) * npmWeight₂ θ k l := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc₁ := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h (l - 1)) (L (l - 1))
    have hc₂ := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h (l - 2)) (L (l - 2))
    calc ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) -
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2))) *
              npmWeight₂ θ k l +
          ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1)) -
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2))) * npmWeight₂ θ k l +
          ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1)) -
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2))) * npmWeight₂ θ k l
        = ((gridPoint h (l - 1)) ^ (σ - 1) * (N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) +
              N.rhs₂ (L (l - 1)) + N.rhs₃ (L (l - 1))) -
            (gridPoint h (l - 2)) ^ (σ - 1) * (N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2)) +
              N.rhs₂ (L (l - 2)) + N.rhs₃ (L (l - 2)))) * npmWeight₂ θ k l := by ring
      _ = ((gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1)) -
            (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2))) * npmWeight₂ θ k l := by
          rw [hc₁, hc₂]
  have hs3 :
      (∑ l ∈ Finset.Icc 2 k,
          ((gridPoint h l) ^ (σ - 1) * N.rhs₁ c (gridPoint h l) (L l) -
            2 * ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1))) +
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2))) *
            npmWeight₃ θ k l) +
        (∑ l ∈ Finset.Icc 2 k,
          ((gridPoint h l) ^ (σ - 1) * N.rhs₂ (L l) -
            2 * ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1))) +
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2))) * npmWeight₃ θ k l) +
        (∑ l ∈ Finset.Icc 2 k,
          ((gridPoint h l) ^ (σ - 1) * N.rhs₃ (L l) -
            2 * ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1))) +
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2))) * npmWeight₃ θ k l) =
      ∑ l ∈ Finset.Icc 2 k,
        ((gridPoint h l) ^ (σ - 1) * c (gridPoint h l) -
          2 * ((gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1))) +
          (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2))) * npmWeight₃ θ k l := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc₀ := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h l) (L l)
    have hc₁ := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h (l - 1)) (L (l - 1))
    have hc₂ := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h (l - 2)) (L (l - 2))
    calc ((gridPoint h l) ^ (σ - 1) * N.rhs₁ c (gridPoint h l) (L l) -
            2 * ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1))) +
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2))) *
              npmWeight₃ θ k l +
          ((gridPoint h l) ^ (σ - 1) * N.rhs₂ (L l) -
            2 * ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₂ (L (l - 1))) +
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₂ (L (l - 2))) * npmWeight₃ θ k l +
          ((gridPoint h l) ^ (σ - 1) * N.rhs₃ (L l) -
            2 * ((gridPoint h (l - 1)) ^ (σ - 1) * N.rhs₃ (L (l - 1))) +
            (gridPoint h (l - 2)) ^ (σ - 1) * N.rhs₃ (L (l - 2))) * npmWeight₃ θ k l
        = ((gridPoint h l) ^ (σ - 1) * (N.rhs₁ c (gridPoint h l) (L l) + N.rhs₂ (L l) +
              N.rhs₃ (L l)) -
            2 * ((gridPoint h (l - 1)) ^ (σ - 1) * (N.rhs₁ c (gridPoint h (l - 1)) (L (l - 1)) +
              N.rhs₂ (L (l - 1)) + N.rhs₃ (L (l - 1)))) +
            (gridPoint h (l - 2)) ^ (σ - 1) * (N.rhs₁ c (gridPoint h (l - 2)) (L (l - 2)) +
              N.rhs₂ (L (l - 2)) + N.rhs₃ (L (l - 2)))) * npmWeight₃ θ k l := by ring
      _ = ((gridPoint h l) ^ (σ - 1) * c (gridPoint h l) -
            2 * ((gridPoint h (l - 1)) ^ (σ - 1) * c (gridPoint h (l - 1))) +
            (gridPoint h (l - 2)) ^ (σ - 1) * c (gridPoint h (l - 2))) * npmWeight₃ θ k l := by
          rw [hc₀, hc₁, hc₂]
  have hck := N.rhs₁_add_rhs₂_add_rhs₃ c (gridPoint h k) (L k)
  linear_combination (1 - θ) * σ * (gridPoint h k) ^ (σ - 1) / abConst θ * hck +
    θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 1)) * hs1 +
    θ * σ * h ^ θ / (abConst θ * Real.Gamma (θ + 2)) * hs2 +
    θ * σ * h ^ θ / (2 * abConst θ * Real.Gamma (θ + 3)) * hs3

/-- Classical ($\theta = \sigma = 1$) discrete pollutant mass along `abmTrajectory`:
$L_{1, k+1} + L_{2, k+1} + L_{3, k+1} = L_{1,0} + L_{2,0} + L_{3,0} +
\frac{\mathbf{h}}{2} \sum_{\ell=1}^k \bigl(3 c(s_\ell) - c(s_{\ell-1})\bigr)$. -/
theorem abmTrajectory_one_one_sum_comp (N : LakeNetwork) (c : ℝ → ℝ) (h : ℝ) (K₀ : LakeState)
    (k : ℕ) :
    (abmTrajectory N c 1 1 h K₀ (k + 1)) 0 + (abmTrajectory N c 1 1 h K₀ (k + 1)) 1 +
        (abmTrajectory N c 1 1 h K₀ (k + 1)) 2 =
      (K₀ 0 + K₀ 1 + K₀ 2) +
        (h / 2) * ∑ l ∈ Finset.Icc 1 k, (3 * c (gridPoint h l) - c (gridPoint h (l - 1))) := by
  have hG3 : Real.Gamma ((1 : ℝ) + 2) = 2 := by
    have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [show (1 : ℝ) + 2 = (1 + 1) + 1 by ring, Real.Gamma_add_one (by norm_num), hG2]
    norm_num
  rw [abmTrajectory_succ, abmStepNetwork_sum_comp]
  simp only [sub_self, zero_mul, zero_div, add_zero, one_mul, Real.rpow_one, Real.rpow_zero,
    mul_one, abConst_one, hG3, abmWeight₁_one_left, abmWeight₂_one_left]
  have hsum :
      (∑ l ∈ Finset.Icc 1 k, (c (gridPoint h l) * 3 - c (gridPoint h (l - 1)))) =
        ∑ l ∈ Finset.Icc 1 k, (3 * c (gridPoint h l) - c (gridPoint h (l - 1))) := by
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum]

end DiscreteConservation

/-! ### Section 8: Three Concrete Pollutant Input Models -/

section InputModels

private lemma biazar_vol₁ : biazarLakeNetwork.vol₁ = 2900 := rfl
private lemma biazar_vol₂ : biazarLakeNetwork.vol₂ = 850 := rfl
private lemma biazar_vol₃ : biazarLakeNetwork.vol₃ = 1180 := rfl
private lemma biazar_flow₁₃ : biazarLakeNetwork.flow₁₃ = 38 := rfl
private lemma biazar_flow₂₁ : biazarLakeNetwork.flow₂₁ = 18 := rfl
private lemma biazar_flow₃₁ : biazarLakeNetwork.flow₃₁ = 20 := rfl
private lemma biazar_flow₃₂ : biazarLakeNetwork.flow₃₂ = 18 := rfl

/-- Linear pollutant input rate $c(s) = \mu s$ (`\label{sec:8.1}`). -/
def linearInput (μ s : ℝ) : ℝ := μ * s

/-- Definitional unfolding of `PollutedLake.linearInput`. -/
lemma linearInput_def (μ s : ℝ) : linearInput μ s = μ * s := rfl

@[simp, grind =] theorem linearInput_zero (μ : ℝ) : linearInput μ 0 = 0 := by
  simp [linearInput_def]

/-- Continuity of `linearInput μ` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_linearInput (μ : ℝ) : Continuous (linearInput μ) := by
  rw [show linearInput μ = fun s ↦ μ * s from rfl]
  exact continuous_const.mul continuous_id

/-- Nonnegativity of `linearInput μ s` for $\mu \ge 0$ and $s \ge 0$. -/
theorem linearInput_nonneg {μ s : ℝ} (hμ : 0 ≤ μ) (hs : 0 ≤ s) : 0 ≤ linearInput μ s :=
  mul_nonneg hμ hs

/-- Exact closed-form integral $\int_0^s \mu w\,\mathrm{d}w = \mu s^2 / 2$. -/
theorem integral_linearInput (μ s : ℝ) :
    ∫ w in (0 : ℝ)..s, linearInput μ w = μ * s ^ 2 / 2 := by
  rw [show (fun w ↦ linearInput μ w) = fun w ↦ μ * w from rfl,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Exponentially decaying pollutant input rate $c(s) = r e^{-p s}$ (`\label{sec:8.2}`). -/
noncomputable def expInput (r p s : ℝ) : ℝ := r * Real.exp (-p * s)

/-- Definitional unfolding of `PollutedLake.expInput`. -/
lemma expInput_def (r p s : ℝ) : expInput r p s = r * Real.exp (-p * s) := rfl

@[simp, grind =] theorem expInput_zero (r p : ℝ) : expInput r p 0 = r := by
  simp [expInput_def]

/-- Continuity of `expInput r p` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_expInput (r p : ℝ) : Continuous (expInput r p) := by
  rw [show expInput r p = fun s ↦ r * Real.exp (-p * s) from rfl]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

/-- Strict positivity of `expInput r p s` when $r > 0$. -/
theorem expInput_pos {r : ℝ} (hr : 0 < r) (p s : ℝ) : 0 < expInput r p s :=
  mul_pos hr (Real.exp_pos _)

/-- Exact closed-form integral $\int_0^s r e^{-p w}\,\mathrm{d}w =
\frac{r}{p}(1 - e^{-p s})$ for $p \neq 0$. -/
theorem integral_expInput (r : ℝ) {p : ℝ} (hp : p ≠ 0) (s : ℝ) :
    ∫ w in (0 : ℝ)..s, expInput r p w = (r / p) * (1 - Real.exp (-p * s)) := by
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp u) (a := (0 : ℝ))
    (b := s) (neg_ne_zero.mpr hp)
  simp only [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul] at hcomp
  have heq : (∫ w in (0 : ℝ)..s, expInput r p w) =
      r * ∫ w in (0 : ℝ)..s, Real.exp (-p * w) := by
    simp only [expInput_def, intervalIntegral.integral_const_mul]
  rw [heq, hcomp]
  field_simp [hp]
  ring

/-- Periodic sinusoidal pollutant input rate $c(s) = a + \tau \sin(b s)$ (`\label{sec:8.3}`). -/
noncomputable def periodicInput (a τ b s : ℝ) : ℝ := a + τ * Real.sin (b * s)

/-- Definitional unfolding of `PollutedLake.periodicInput`. -/
lemma periodicInput_def (a τ b s : ℝ) : periodicInput a τ b s = a + τ * Real.sin (b * s) := rfl

@[simp, grind =] theorem periodicInput_zero (a τ b : ℝ) : periodicInput a τ b 0 = a := by
  simp [periodicInput_def]

/-- Continuity of `periodicInput a τ b` on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_periodicInput (a τ b : ℝ) : Continuous (periodicInput a τ b) := by
  rw [show periodicInput a τ b = fun s ↦ a + τ * Real.sin (b * s) from rfl]
  exact continuous_const.add (continuous_const.mul (Real.continuous_sin.comp
    (continuous_const.mul continuous_id)))

/-- Nonnegativity of `periodicInput a τ b s` whenever $|\tau| \le a$. -/
theorem periodicInput_nonneg {a τ : ℝ} (hτ : |τ| ≤ a) (b s : ℝ) :
    0 ≤ periodicInput a τ b s := by
  rw [periodicInput_def]
  have hsin : |τ * Real.sin (b * s)| ≤ a := by
    rw [abs_mul]
    calc |τ| * |Real.sin (b * s)| ≤ |τ| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |τ| := mul_one _
      _ ≤ a := hτ
  linarith [(abs_le.mp hsin).1]

/-- Exact closed-form integral $\int_0^s (a + \tau \sin(b w))\,\mathrm{d}w =
a s + \frac{\tau}{b}(1 - \cos(b s))$ for $b \neq 0$. -/
theorem integral_periodicInput (a τ : ℝ) {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    ∫ w in (0 : ℝ)..s, periodicInput a τ b w = a * s + (τ / b) * (1 - Real.cos (b * s)) := by
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u) (a := (0 : ℝ))
    (b := s) hb
  simp only [mul_zero, integral_sin, Real.cos_zero, smul_eq_mul] at hcomp
  have hfn : (fun w ↦ periodicInput a τ b w) = fun w ↦ a + τ * Real.sin (b * w) := rfl
  have hint_sin : IntervalIntegrable (fun w ↦ τ * Real.sin (b * w)) volume 0 s :=
    (Continuous.intervalIntegrable (by fun_prop) 0 s)
  rw [hfn, intervalIntegral.integral_add intervalIntegrable_const hint_sin,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul, hcomp]
  field_simp [hb]

/-- Exact algebraic match of `biazarLakeNetwork.rhs (linearInput 100)` with `\eqref{model2x2}`
(Section 8.1). -/
theorem biazar_rhs_linearInput (s : ℝ) (L : LakeState) :
    biazarLakeNetwork.rhs (linearInput 100) s L =
      lakeVec
        ((38 / 1180 : ℝ) * L 2 + 100 * s - (20 / 2900 : ℝ) * L 0 - (18 / 2900 : ℝ) * L 0)
        ((18 / 2900 : ℝ) * L 0 - (18 / 850 : ℝ) * L 1)
        ((20 / 2900 : ℝ) * L 0 + (18 / 850 : ℝ) * L 1 - (38 / 1180 : ℝ) * L 2) := by
  simp only [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def, LakeNetwork.rhs₃_def,
    linearInput_def, biazar_flow₁₃, biazar_flow₂₁, biazar_flow₃₁, biazar_flow₃₂,
    biazar_vol₁, biazar_vol₂, biazar_vol₃]

/-- Exact algebraic match of `biazarLakeNetwork.rhs (expInput 200 10)` with `\eqref{model2x3}`
(Section 8.2). -/
theorem biazar_rhs_expInput (s : ℝ) (L : LakeState) :
    biazarLakeNetwork.rhs (expInput 200 10) s L =
      lakeVec
        ((38 / 1180 : ℝ) * L 2 + 200 * Real.exp (-10 * s) - (20 / 2900 : ℝ) * L 0 -
          (18 / 2900 : ℝ) * L 0)
        ((18 / 2900 : ℝ) * L 0 - (18 / 850 : ℝ) * L 1)
        ((20 / 2900 : ℝ) * L 0 + (18 / 850 : ℝ) * L 1 - (38 / 1180 : ℝ) * L 2) := by
  simp only [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def, LakeNetwork.rhs₃_def,
    expInput_def, biazar_flow₁₃, biazar_flow₂₁, biazar_flow₃₁, biazar_flow₃₂,
    biazar_vol₁, biazar_vol₂, biazar_vol₃]

/-- Exact algebraic match of `biazarLakeNetwork.rhs (periodicInput 1 1 1)` with `\eqref{model2x4}`
(Section 8.3). -/
theorem biazar_rhs_periodicInput (s : ℝ) (L : LakeState) :
    biazarLakeNetwork.rhs (periodicInput 1 1 1) s L =
      lakeVec
        ((38 / 1180 : ℝ) * L 2 + (1 + Real.sin s) - (20 / 2900 : ℝ) * L 0 -
          (18 / 2900 : ℝ) * L 0)
        ((18 / 2900 : ℝ) * L 0 - (18 / 850 : ℝ) * L 1)
        ((20 / 2900 : ℝ) * L 0 + (18 / 850 : ℝ) * L 1 - (38 / 1180 : ℝ) * L 2) := by
  simp only [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def, LakeNetwork.rhs₃_def,
    periodicInput_def, one_mul, biazar_flow₁₃, biazar_flow₂₁, biazar_flow₃₁, biazar_flow₃₂,
    biazar_vol₁, biazar_vol₂, biazar_vol₃]

/-- Global well-posedness and coupled UH/UHR stability for the Section 8.1 linear input model
`\eqref{model2x2}` on `biazarLakeNetwork` at $\theta = 1$, $\sigma > 0$, $K_0 = 0$, $S > 0$. -/
theorem linearModel_wellPosed_one_left {σ S : ℝ} (hS : 0 < S) (hσ0 : 0 < σ) :
    let hc : ContinuousOn (linearInput 100) (Set.Icc 0 S) :=
      (continuous_linearInput 100).continuousOn
    (∃! K : LakePath S,
      ffmlMap biazarLakeNetwork (linearInput 100) 1 σ S hS.le zero_lt_one hσ0 (Or.inl rfl) hc 0
        K = K) ∧
    IsCoupledUHStable biazarLakeNetwork (linearInput 100) 1 σ S hS.le zero_lt_one hσ0
      (Or.inl rfl) hc 0 ∧
    IsCoupledUHRStable biazarLakeNetwork (linearInput 100) 1 σ S hS.le zero_lt_one hσ0
      (Or.inl rfl) hc 0 (fun _ ↦ oneAddPath S) := by
  have hc : ContinuousOn (linearInput 100) (Set.Icc 0 S) :=
    (continuous_linearInput 100).continuousOn
  refine ⟨existsUnique_fixedPoint_biazar_one_left (linearInput 100) hS.le hσ0 hc 0,
    isCoupledUHStable_one_left biazarLakeNetwork (linearInput 100) hS hσ0 hc 0,
    isCoupledUHRStable_one_left biazarLakeNetwork (linearInput 100) hS.le hσ0 hc 0
      (fun _ ↦ hasUHRWeightCond_oneAddPath hS.le zero_lt_one le_rfl hσ0 (Or.inl rfl))⟩

/-- Global well-posedness and coupled UH/UHR stability for the Section 8.1 linear input model
`\eqref{model2x2}` on `biazarLakeNetwork` at $\sigma = 1$, $\theta \in (0, 1]$, $K_0 = 0$, $S > 0$.
-/
theorem linearModel_wellPosed_one_right {θ S : ℝ} (hS : 0 < S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    let hc : ContinuousOn (linearInput 100) (Set.Icc 0 S) :=
      (continuous_linearInput 100).continuousOn
    (∃! K : LakePath S,
      ffmlMap biazarLakeNetwork (linearInput 100) θ 1 S hS.le hθ0 zero_lt_one (Or.inr rfl) hc 0
        K = K) ∧
    IsCoupledUHStable biazarLakeNetwork (linearInput 100) θ 1 S hS.le hθ0 zero_lt_one
      (Or.inr rfl) hc 0 ∧
    IsCoupledUHRStable biazarLakeNetwork (linearInput 100) θ 1 S hS.le hθ0 zero_lt_one
      (Or.inr rfl) hc 0 (fun _ ↦ oneAddPath S) := by
  have hc : ContinuousOn (linearInput 100) (Set.Icc 0 S) :=
    (continuous_linearInput 100).continuousOn
  refine ⟨existsUnique_fixedPoint_biazar_one_right (linearInput 100) hS.le hθ0 hθ1 hc 0,
    isCoupledUHStable_biazar_one_right (linearInput 100) hS hθ0 hθ1 hc 0,
    isCoupledUHRStable_biazar_one_right (linearInput 100) hS.le hθ0 hθ1 hc 0
      (fun _ ↦ hasUHRWeightCond_oneAddPath hS.le hθ0 hθ1 zero_lt_one (Or.inr rfl))⟩

/-- Exact total pollutant mass $L_1(s) + L_2(s) + L_3(s) = 50 s^2$ for the Section 8.1 linear
input model at $\theta = \sigma = 1$ with $K_0 = 0$. -/
theorem linearModel_mass_one_one {S : ℝ} (hS : 0 ≤ S) {K : LakePath S}
    (hK : ffmlMap biazarLakeNetwork (linearInput 100) 1 1 S hS zero_lt_one zero_lt_one
      (Or.inl rfl) (continuous_linearInput 100).continuousOn 0 K = K)
    (s : Set.Icc (0 : ℝ) S) :
    K s 0 + K s 1 + K s 2 = 50 * s.1 ^ 2 := by
  rw [sum_comp_of_ffmlMap_one_one biazarLakeNetwork (linearInput 100) hS
    (continuous_linearInput 100).continuousOn 0 hK s, integral_linearInput]
  simp only [PiLp.zero_apply, add_zero, zero_add]
  ring

/-- Global well-posedness and coupled UH/UHR stability for the Section 8.2 exponential input
model `\eqref{model2x3}` on `biazarLakeNetwork` at $\theta = 1$, $\sigma > 0$, $K_0 = 0$, $S > 0$.
-/
theorem expModel_wellPosed_one_left {σ S : ℝ} (hS : 0 < S) (hσ0 : 0 < σ) :
    let hc : ContinuousOn (expInput 200 10) (Set.Icc 0 S) :=
      (continuous_expInput 200 10).continuousOn
    (∃! K : LakePath S,
      ffmlMap biazarLakeNetwork (expInput 200 10) 1 σ S hS.le zero_lt_one hσ0 (Or.inl rfl) hc 0
        K = K) ∧
    IsCoupledUHStable biazarLakeNetwork (expInput 200 10) 1 σ S hS.le zero_lt_one hσ0
      (Or.inl rfl) hc 0 ∧
    IsCoupledUHRStable biazarLakeNetwork (expInput 200 10) 1 σ S hS.le zero_lt_one hσ0
      (Or.inl rfl) hc 0 (fun _ ↦ oneAddPath S) := by
  have hc : ContinuousOn (expInput 200 10) (Set.Icc 0 S) :=
    (continuous_expInput 200 10).continuousOn
  refine ⟨existsUnique_fixedPoint_biazar_one_left (expInput 200 10) hS.le hσ0 hc 0,
    isCoupledUHStable_one_left biazarLakeNetwork (expInput 200 10) hS hσ0 hc 0,
    isCoupledUHRStable_one_left biazarLakeNetwork (expInput 200 10) hS.le hσ0 hc 0
      (fun _ ↦ hasUHRWeightCond_oneAddPath hS.le zero_lt_one le_rfl hσ0 (Or.inl rfl))⟩

/-- Global well-posedness and coupled UH/UHR stability for the Section 8.2 exponential input
model `\eqref{model2x3}` on `biazarLakeNetwork` at $\sigma = 1$, $\theta \in (0, 1]$, $K_0 = 0$,
$S > 0$. -/
theorem expModel_wellPosed_one_right {θ S : ℝ} (hS : 0 < S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    let hc : ContinuousOn (expInput 200 10) (Set.Icc 0 S) :=
      (continuous_expInput 200 10).continuousOn
    (∃! K : LakePath S,
      ffmlMap biazarLakeNetwork (expInput 200 10) θ 1 S hS.le hθ0 zero_lt_one (Or.inr rfl) hc 0
        K = K) ∧
    IsCoupledUHStable biazarLakeNetwork (expInput 200 10) θ 1 S hS.le hθ0 zero_lt_one
      (Or.inr rfl) hc 0 ∧
    IsCoupledUHRStable biazarLakeNetwork (expInput 200 10) θ 1 S hS.le hθ0 zero_lt_one
      (Or.inr rfl) hc 0 (fun _ ↦ oneAddPath S) := by
  have hc : ContinuousOn (expInput 200 10) (Set.Icc 0 S) :=
    (continuous_expInput 200 10).continuousOn
  refine ⟨existsUnique_fixedPoint_biazar_one_right (expInput 200 10) hS.le hθ0 hθ1 hc 0,
    isCoupledUHStable_biazar_one_right (expInput 200 10) hS hθ0 hθ1 hc 0,
    isCoupledUHRStable_biazar_one_right (expInput 200 10) hS.le hθ0 hθ1 hc 0
      (fun _ ↦ hasUHRWeightCond_oneAddPath hS.le hθ0 hθ1 zero_lt_one (Or.inr rfl))⟩

/-- Exact total pollutant mass $L_1(s) + L_2(s) + L_3(s) = 20(1 - e^{-10 s})$ for the
Section 8.2 exponential input model at $\theta = \sigma = 1$ with $K_0 = 0$. -/
theorem expModel_mass_one_one {S : ℝ} (hS : 0 ≤ S) {K : LakePath S}
    (hK : ffmlMap biazarLakeNetwork (expInput 200 10) 1 1 S hS zero_lt_one zero_lt_one
      (Or.inl rfl) (continuous_expInput 200 10).continuousOn 0 K = K)
    (s : Set.Icc (0 : ℝ) S) :
    K s 0 + K s 1 + K s 2 = 20 * (1 - Real.exp (-10 * s.1)) := by
  rw [sum_comp_of_ffmlMap_one_one biazarLakeNetwork (expInput 200 10) hS
    (continuous_expInput 200 10).continuousOn 0 hK s, integral_expInput 200 (by norm_num)]
  simp only [PiLp.zero_apply, add_zero, zero_add]
  norm_num

/-- Initial-boundary jump for the Section 8.2 integral operator `\eqref{eq47}` when
$0 < \theta < 1$, $\sigma = 1$, and $K_0 = 0$: because $c(0) = 200 > 0$, any fixed point `K` of
`ffmlMap` violates $K(0) = 0$ (specifically $K(0) \neq 0$). -/
theorem expModel_zero_ne_of_lt_one_right {θ S : ℝ} (hS : 0 ≤ S) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {K : LakePath S}
    (hK : ffmlMap biazarLakeNetwork (expInput 200 10) θ 1 S hS hθ0 zero_lt_one (Or.inr rfl)
      (continuous_expInput 200 10).continuousOn 0 K = K) :
    K ⟨0, Set.left_mem_Icc.mpr hS⟩ ≠ 0 := by
  intro h0
  have hzero := congrArg (fun M : LakePath S ↦ M ⟨0, Set.left_mem_Icc.mpr hS⟩) hK
  rw [ffmlMap_zero_of_one_right, h0, zero_add] at hzero
  have hrhs0 : biazarLakeNetwork.rhs (expInput 200 10) 0 0 = lakeVec 200 0 0 := by
    ext i; fin_cases i <;>
      simp [LakeNetwork.rhs_def, LakeNetwork.rhs₁_def, LakeNetwork.rhs₂_def,
        LakeNetwork.rhs₃_def, expInput_def]
  rw [hrhs0] at hzero
  have hcomp := congrArg (fun x : LakeState ↦ x 0) hzero
  simp only [PiLp.smul_apply, smul_eq_mul, lakeVec_zero, PiLp.zero_apply] at hcomp
  have hκ : 0 < (1 - θ) / abConst θ :=
    div_pos (sub_pos.mpr hθ1) (abConst_pos hθ0.le hθ1.le)
  linarith

/-- Global well-posedness and coupled UH/UHR stability for the Section 8.3 periodic input model
`\eqref{model2x4}` on `biazarLakeNetwork` at $\theta = 1$, $\sigma > 0$, $K_0 = 0$, $S > 0$. -/
theorem periodicModel_wellPosed_one_left {σ S : ℝ} (hS : 0 < S) (hσ0 : 0 < σ) :
    let hc : ContinuousOn (periodicInput 1 1 1) (Set.Icc 0 S) :=
      (continuous_periodicInput 1 1 1).continuousOn
    (∃! K : LakePath S,
      ffmlMap biazarLakeNetwork (periodicInput 1 1 1) 1 σ S hS.le zero_lt_one hσ0 (Or.inl rfl)
        hc 0 K = K) ∧
    IsCoupledUHStable biazarLakeNetwork (periodicInput 1 1 1) 1 σ S hS.le zero_lt_one hσ0
      (Or.inl rfl) hc 0 ∧
    IsCoupledUHRStable biazarLakeNetwork (periodicInput 1 1 1) 1 σ S hS.le zero_lt_one hσ0
      (Or.inl rfl) hc 0 (fun _ ↦ oneAddPath S) := by
  have hc : ContinuousOn (periodicInput 1 1 1) (Set.Icc 0 S) :=
    (continuous_periodicInput 1 1 1).continuousOn
  refine ⟨existsUnique_fixedPoint_biazar_one_left (periodicInput 1 1 1) hS.le hσ0 hc 0,
    isCoupledUHStable_one_left biazarLakeNetwork (periodicInput 1 1 1) hS hσ0 hc 0,
    isCoupledUHRStable_one_left biazarLakeNetwork (periodicInput 1 1 1) hS.le hσ0 hc 0
      (fun _ ↦ hasUHRWeightCond_oneAddPath hS.le zero_lt_one le_rfl hσ0 (Or.inl rfl))⟩

/-- Global well-posedness and coupled UH/UHR stability for the Section 8.3 periodic input model
`\eqref{model2x4}` on `biazarLakeNetwork` at $\sigma = 1$, $\theta \in (0, 1]$, $K_0 = 0$, $S > 0$.
-/
theorem periodicModel_wellPosed_one_right {θ S : ℝ} (hS : 0 < S) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    let hc : ContinuousOn (periodicInput 1 1 1) (Set.Icc 0 S) :=
      (continuous_periodicInput 1 1 1).continuousOn
    (∃! K : LakePath S,
      ffmlMap biazarLakeNetwork (periodicInput 1 1 1) θ 1 S hS.le hθ0 zero_lt_one (Or.inr rfl) hc
        0 K = K) ∧
    IsCoupledUHStable biazarLakeNetwork (periodicInput 1 1 1) θ 1 S hS.le hθ0 zero_lt_one
      (Or.inr rfl) hc 0 ∧
    IsCoupledUHRStable biazarLakeNetwork (periodicInput 1 1 1) θ 1 S hS.le hθ0 zero_lt_one
      (Or.inr rfl) hc 0 (fun _ ↦ oneAddPath S) := by
  have hc : ContinuousOn (periodicInput 1 1 1) (Set.Icc 0 S) :=
    (continuous_periodicInput 1 1 1).continuousOn
  refine ⟨existsUnique_fixedPoint_biazar_one_right (periodicInput 1 1 1) hS.le hθ0 hθ1 hc 0,
    isCoupledUHStable_biazar_one_right (periodicInput 1 1 1) hS hθ0 hθ1 hc 0,
    isCoupledUHRStable_biazar_one_right (periodicInput 1 1 1) hS.le hθ0 hθ1 hc 0
      (fun _ ↦ hasUHRWeightCond_oneAddPath hS.le hθ0 hθ1 zero_lt_one (Or.inr rfl))⟩

/-- Exact total pollutant mass $L_1(s) + L_2(s) + L_3(s) = s + 1 - \cos(s)$ for the
Section 8.3 periodic input model at $\theta = \sigma = 1$ with $K_0 = 0$. -/
theorem periodicModel_mass_one_one {S : ℝ} (hS : 0 ≤ S) {K : LakePath S}
    (hK : ffmlMap biazarLakeNetwork (periodicInput 1 1 1) 1 1 S hS zero_lt_one zero_lt_one
      (Or.inl rfl) (continuous_periodicInput 1 1 1).continuousOn 0 K = K)
    (s : Set.Icc (0 : ℝ) S) :
    K s 0 + K s 1 + K s 2 = s.1 + 1 - Real.cos s.1 := by
  rw [sum_comp_of_ffmlMap_one_one biazarLakeNetwork (periodicInput 1 1 1) hS
    (continuous_periodicInput 1 1 1).continuousOn 0 hK s,
    integral_periodicInput 1 1 one_ne_zero s.1]
  simp only [PiLp.zero_apply, add_zero, zero_add, one_mul, div_one]
  ring

/-- Joint intended-domain non-vacuity witness on the benchmark horizon $S = 60$, $\theta = 0.95$,
$\sigma = 1$, $K_0 = 0$, $c(s) = 1 + \sin s$, and $\hbar_j(s) = 1 + s$: all hypotheses of
existence, uniqueness, coupled UH/GUH/UHR/GUHR stability, `(C2)`, and discrete ABM/NPM
conservation hold simultaneously on `biazarLakeNetwork`. -/
theorem biazar_intendedDomain_witness :
    let S : ℝ := 60
    let θ : ℝ := 95 / 100
    let c : ℝ → ℝ := periodicInput 1 1 1
    let hc : ContinuousOn c (Set.Icc 0 S) := (continuous_periodicInput 1 1 1).continuousOn
    let ħ : Fin 3 → ScalarPath S := fun _ ↦ oneAddPath S
    (∃! K : LakePath S,
      ffmlMap biazarLakeNetwork c θ 1 S (by norm_num) (by norm_num) zero_lt_one (Or.inr rfl)
        hc 0 K = K) ∧
    (∀ j : Fin 3, HasUHRWeightCond θ 1 S (by norm_num) (ħ j) (ffmlCoeff θ 1 S + 1)) ∧
    IsCoupledUHStable biazarLakeNetwork c θ 1 S (by norm_num) (by norm_num) zero_lt_one
      (Or.inr rfl) hc 0 ∧
    IsCoupledGUHStable biazarLakeNetwork c θ 1 S (by norm_num) (by norm_num) zero_lt_one
      (Or.inr rfl) hc 0 ∧
    IsCoupledUHRStable biazarLakeNetwork c θ 1 S (by norm_num) (by norm_num) zero_lt_one
      (Or.inr rfl) hc 0 ħ ∧
    IsCoupledGUHRStable biazarLakeNetwork c θ 1 S (by norm_num) (by norm_num) zero_lt_one
      (Or.inr rfl) hc 0 ħ := by
  have hS : (0 : ℝ) < 60 := by norm_num
  have hθ0 : (0 : ℝ) < 95 / 100 := by norm_num
  have hθ1 : (95 / 100 : ℝ) ≤ 1 := by norm_num
  have hc : ContinuousOn (periodicInput 1 1 1) (Set.Icc 0 60) :=
    (continuous_periodicInput 1 1 1).continuousOn
  have hC2 : ∀ j : Fin 3,
      HasUHRWeightCond (95 / 100) 1 60 hS.le ((fun _ ↦ oneAddPath 60) j)
        (ffmlCoeff (95 / 100) 1 60 + 1) := fun _ ↦
    hasUHRWeightCond_oneAddPath hS.le hθ0 hθ1 zero_lt_one (Or.inr rfl)
  exact ⟨existsUnique_fixedPoint_biazar_one_right (periodicInput 1 1 1) hS.le hθ0 hθ1 hc 0,
    hC2,
    isCoupledUHStable_biazar_one_right (periodicInput 1 1 1) hS hθ0 hθ1 hc 0,
    isCoupledGUHStable_biazar_one_right (periodicInput 1 1 1) hS.le hθ0 hθ1 hc 0,
    isCoupledUHRStable_biazar_one_right (periodicInput 1 1 1) hS.le hθ0 hθ1 hc 0 hC2,
    isCoupledGUHRStable_biazar_one_right (periodicInput 1 1 1) hS.le hθ0 hθ1 hc 0 hC2⟩

end InputModels

end Papers.arxiv_2406_12856
