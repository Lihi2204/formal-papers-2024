module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.Model
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mechanical Relaxation Procedures: Velocity and Isothermal Pressure Equilibrium

Formalizes Section 5 velocity relaxation (`Algorithm 5.1`) and Section 5.1.1 isothermal
stiffened-gas pressure relaxation (`Algorithm 5.2` and `Theorem 5.1`) of Hantke, Müller, Sikstel,
and Thein (`arXiv:2407.06919v1`) under standard Lean axioms.

## Main declarations

* `velocityRelaxEquilibrium`, `velocityRelaxEquilibrium_conserves`, `velocityRelaxEquilibrium_eq`:
  velocity relaxation equilibrium (`Algorithm 5.1`), bulk conservation, and velocity equilibrium.
* `IsIsothermalPressureEquilibrium`, `existsUnique_isothermalPressureEquilibrium`,
  `isothermalPressureEquilibrium_case1`, `isothermalPressureEquilibrium_case2`,
  `isothermalPressureEquilibrium_case3`: general $K$-component isothermal pressure relaxation
  (`Algorithm 5.2`, `Theorem 5.1`) and closed-form special cases.
* `case3_proof_density_formula_ne_of_pi1_eq_pi2`: formal witness to the index typo in the proof
  of `Theorem 5.1` (Case 3).

## Formalization Notes

* In Section 5.1.1, `Theorem 5.1` Case (3) (line 2938 of `baer-nunziato-barotrop-arXiv-v1.tex`,
  `arXiv:2407.06919v1`) and the opening of its proof (line 2974) state $\pi_1 = \pi_2 \ne \pi_3$,
  and line 2985 writes $\rho_3^\infty = (C_1 / C_3) \rho_1^\infty$. That identity holds for
  Special Case 3 ($\pi_1 = \pi_3 = 0 \ne \pi_2$, line 2882), whereas for $\pi_1 = \pi_2 = 10$,
  $\pi_3 = 0$, $C_k = 1$, $\alpha_k^0 = 1/3$, $p_k^0 = 1$, the equilibrium satisfies
  $\rho_3^\infty = p^\infty \ne p^\infty + 10 = (C_1 / C_3) \rho_1^\infty$
  (`case3_proof_density_formula_ne_of_pi1_eq_pi2`).
-/

@[expose] public section
noncomputable section
open Filter Set Topology
namespace Papers.arxiv_2407_06919

/-! ### Section 5: Velocity relaxation (Algorithm 5.1) -/

section VelocityRelaxation

/-- Velocity relaxation equilibrium state, preserving volume fractions and phasic densities while
setting all phasic velocities equal to the initial mixture velocity. -/
def velocityRelaxEquilibrium {K d : ℕ} (w : PrimitiveState K d) : PrimitiveState K d where
  alpha := w.alpha
  rho := w.rho
  vel _ := mixtureVelocity w

theorem velocityRelaxEquilibrium_def {K d : ℕ} (w : PrimitiveState K d) :
    velocityRelaxEquilibrium w =
      { alpha := w.alpha, rho := w.rho, vel := fun _ ↦ mixtureVelocity w } := rfl

@[simp, grind =] theorem velocityRelaxEquilibrium_alpha {K d : ℕ} (w : PrimitiveState K d) :
    (velocityRelaxEquilibrium w).alpha = w.alpha := rfl

@[simp, grind =] theorem velocityRelaxEquilibrium_rho {K d : ℕ} (w : PrimitiveState K d) :
    (velocityRelaxEquilibrium w).rho = w.rho := rfl

@[simp, grind =] theorem velocityRelaxEquilibrium_vel {K d : ℕ} (w : PrimitiveState K d)
    (k : Fin K) : (velocityRelaxEquilibrium w).vel k = mixtureVelocity w := rfl

theorem velocityRelaxEquilibrium_mixtureDensity {K d : ℕ} (w : PrimitiveState K d) :
    mixtureDensity (velocityRelaxEquilibrium w) = mixtureDensity w := by
  rw [mixtureDensity_def, mixtureDensity_def]
  simp only [velocityRelaxEquilibrium_alpha, velocityRelaxEquilibrium_rho]

theorem velocityRelaxEquilibrium_mixtureMomentum {K d : ℕ} (w : PrimitiveState K d)
    (hρ : mixtureDensity w ≠ 0) :
    mixtureMomentum (velocityRelaxEquilibrium w) = mixtureMomentum w := by
  rw [mixtureMomentum_def]
  simp_rw [velocityRelaxEquilibrium_alpha, velocityRelaxEquilibrium_rho,
    velocityRelaxEquilibrium_vel, ← Finset.sum_smul, ← mixtureDensity_def]
  exact mixtureDensity_smul_mixtureVelocity w hρ

/-- Velocity relaxation preserves saturation, phasic partial masses, mixture density, and total
mixture momentum. -/
theorem velocityRelaxEquilibrium_conserves {K d : ℕ} (w : PrimitiveState K d)
    (hρ : mixtureDensity w ≠ 0) :
    (IsSaturated w.alpha → IsSaturated (velocityRelaxEquilibrium w).alpha) ∧
      (∀ k, (primToCons (velocityRelaxEquilibrium w)).mass k = (primToCons w).mass k) ∧
      mixtureDensity (velocityRelaxEquilibrium w) = mixtureDensity w ∧
      mixtureMomentum (velocityRelaxEquilibrium w) = mixtureMomentum w :=
  ⟨fun h ↦ h, fun k ↦ by rw [primToCons_mass, primToCons_mass]; rfl,
    velocityRelaxEquilibrium_mixtureDensity w, velocityRelaxEquilibrium_mixtureMomentum w hρ⟩

/-- Velocity relaxation equilibrates all phasic velocities while preserving the mixture velocity. -/
theorem velocityRelaxEquilibrium_eq {K d : ℕ} (w : PrimitiveState K d)
    (hρ : mixtureDensity w ≠ 0) :
    (∀ k l, (velocityRelaxEquilibrium w).vel k = (velocityRelaxEquilibrium w).vel l) ∧
      mixtureVelocity (velocityRelaxEquilibrium w) = mixtureVelocity w := by
  refine ⟨fun k l ↦ rfl, ?_⟩
  apply mixtureVelocity_eq_const
  · rw [velocityRelaxEquilibrium_mixtureDensity]; exact hρ
  · exact velocityRelaxEquilibrium_vel w

end VelocityRelaxation

/-! ### Section 5.1.1: Isothermal pressure relaxation (Algorithm 5.2 and Theorem 5.1) -/

section IsothermalPressureRelaxation

/-- Admissible isothermal stiffened-gas pressure equilibrium for $K$ components: positive phasic
densities, saturated volume fractions in $(0, 1)$, phasic mass conservation, and uniform
pressure `pInf`. -/
def IsIsothermalPressureEquilibrium (K : ℕ) (C π α₀ ρ₀ : Fin K → ℝ)
    (pInf : ℝ) (αInf ρInf : Fin K → ℝ) : Prop :=
  (∀ k, 0 < ρInf k) ∧
    (∀ k, 0 < αInf k ∧ αInf k < 1) ∧
    (∑ k, αInf k = 1) ∧
    (∀ k, αInf k * ρInf k = α₀ k * ρ₀ k) ∧
    (∀ k, C k * ρInf k - π k = pInf)

theorem isIsothermalPressureEquilibrium_def (K : ℕ) (C π α₀ ρ₀ : Fin K → ℝ)
    (pInf : ℝ) (αInf ρInf : Fin K → ℝ) :
    IsIsothermalPressureEquilibrium K C π α₀ ρ₀ pInf αInf ρInf ↔
      (∀ k, 0 < ρInf k) ∧ (∀ k, 0 < αInf k ∧ αInf k < 1) ∧ (∑ k, αInf k = 1) ∧
        (∀ k, αInf k * ρInf k = α₀ k * ρ₀ k) ∧ (∀ k, C k * ρInf k - π k = pInf) := Iff.rfl

@[simp, grind =] theorem isIsothermalPressureEquilibrium_iff (K : ℕ) (C π α₀ ρ₀ : Fin K → ℝ)
    (pInf : ℝ) (αInf ρInf : Fin K → ℝ) :
    IsIsothermalPressureEquilibrium K C π α₀ ρ₀ pInf αInf ρInf ↔
      (∀ k, 0 < ρInf k) ∧ (∀ k, 0 < αInf k ∧ αInf k < 1) ∧ (∑ k, αInf k = 1) ∧
        (∀ k, αInf k * ρInf k = α₀ k * ρ₀ k) ∧ (∀ k, C k * ρInf k - π k = pInf) := Iff.rfl

theorem isIsothermalPressureEquilibrium_stiffenedGas_iff {K : ℕ}
    (sg : Fin K → StiffenedGasParams) (α₀ ρ₀ : Fin K → ℝ)
    (pInf : ℝ) (αInf ρInf : Fin K → ℝ) :
    IsIsothermalPressureEquilibrium K (fun k ↦ isothermalSoundSpeed (sg k) ^ 2)
        (fun k ↦ (sg k).pi) α₀ ρ₀ pInf αInf ρInf ↔
      (∀ k, 0 < ρInf k) ∧ IsSaturated αInf ∧
        (∀ k, αInf k * ρInf k = α₀ k * ρ₀ k) ∧
        (∀ k, isothermalPressure (sg k) (ρInf k) = pInf) := by
  rw [isIsothermalPressureEquilibrium_iff, isSaturated_iff]
  simp_rw [isothermalPressure_def]; tauto

private def isoPressResidual (K : ℕ) (C π α₀ ρ₀ : Fin K → ℝ) (p : ℝ) : ℝ :=
  (∑ k : Fin K, α₀ k * ρ₀ k * C k / (p + π k)) - 1

private theorem strictAntiOn_isoPressResidual {K : ℕ}
    (hK_ne : (Finset.univ : Finset (Fin K)).Nonempty)
    (C π α₀ ρ₀ : Fin K → ℝ) (hm : ∀ k, 0 < α₀ k * ρ₀ k * C k) (pStar : ℝ)
    (hpStar : ∀ k, -π k ≤ pStar) :
    StrictAntiOn (isoPressResidual K C π α₀ ρ₀) (Ioi pStar) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂
  rw [isoPressResidual, isoPressResidual]
  refine sub_lt_sub_right (Finset.sum_lt_sum_of_nonempty hK_ne fun k _ ↦ ?_) 1
  have h1 : 0 < p₁ + π k := by linarith [hpStar k, mem_Ioi.1 hp₁]
  exact div_lt_div_of_pos_left (hm k) h1 (by linarith)

private theorem continuousOn_isoPressResidual {K : ℕ} (C π α₀ ρ₀ : Fin K → ℝ) (pStar : ℝ)
    (hpStar : ∀ k, -π k ≤ pStar) :
    ContinuousOn (isoPressResidual K C π α₀ ρ₀) (Ioi pStar) := by
  refine (continuousOn_finsetSum Finset.univ fun k _ ↦ ?_).sub continuousOn_const
  refine ContinuousOn.div continuousOn_const (continuousOn_id.add continuousOn_const) fun p hp ↦ ?_
  exact ne_of_gt (by linarith [hpStar k, mem_Ioi.1 hp])

private theorem isoPressResidual_eq_zero_iff {K : ℕ} (C π α₀ ρ₀ : Fin K → ℝ) (p : ℝ)
    (hC : ∀ k, 0 < C k) (hp : ∀ k, -π k < p) :
    isoPressResidual K C π α₀ ρ₀ p = 0 ↔
      ∑ k : Fin K, (α₀ k * ρ₀ k) / ((p + π k) / C k) = 1 := by
  rw [isoPressResidual, sub_eq_zero]
  refine iff_of_eq (congr_arg (· = 1) (Finset.sum_congr rfl fun k _ ↦ ?_))
  field_simp [(hC k).ne', (by linarith [hp k] : p + π k ≠ 0)]

/-- General existence, uniqueness, positivity, and sharp pressure bounds for isothermal
stiffened-gas pressure relaxation with arbitrary $K \ge 2$ components and minimal pressures
$\pi_1, \dots, \pi_K$. -/
theorem existsUnique_isothermalPressureEquilibrium (K : ℕ) (hK : 2 ≤ K)
    (C π α₀ ρ₀ : Fin K → ℝ) (hα₀ : IsSaturated α₀)
    (hC : ∀ k, 0 < C k) (hp₀ : ∀ k, 0 < C k * ρ₀ k) :
    ∃! sol : ℝ × (Fin K → ℝ) × (Fin K → ℝ),
      IsIsothermalPressureEquilibrium K C π α₀ ρ₀ sol.1 sol.2.1 sol.2.2 ∧
      (∀ k, -π k < sol.1) ∧
      -(Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ π) < sol.1 ∧
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k ↦ C k * ρ₀ k - π k) ≤ sol.1 ∧
      sol.1 ≤ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun k ↦ C k * ρ₀ k - π k) := by
  have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [isSaturated_iff] at hα₀
  have hρ₀ : ∀ k, 0 < ρ₀ k := fun k ↦ pos_of_mul_pos_right (hp₀ k) (hC k).le
  have hmC : ∀ k, 0 < α₀ k * ρ₀ k * C k :=
    fun k ↦ mul_pos (mul_pos (hα₀.2 k).1 (hρ₀ k)) (hC k)
  set pStar : ℝ := Finset.univ.sup' hK_ne (fun k ↦ -π k)
  have hpStar : ∀ k, -π k ≤ pStar := fun k ↦ Finset.le_sup' (fun k ↦ -π k) (Finset.mem_univ k)
  obtain ⟨kStar, _, hkStar⟩ := Finset.exists_mem_eq_sup' hK_ne (fun k ↦ -π k)
  have hpStar_eq : pStar = -π kStar := hkStar
  set pMax₀ : ℝ := Finset.univ.sup' hK_ne (fun k ↦ C k * ρ₀ k - π k)
  set pMin₀ : ℝ := Finset.univ.inf' hK_ne (fun k ↦ C k * ρ₀ k - π k)
  have hpMax₀_gt : ∀ k, -π k < pMax₀ := fun k ↦ lt_of_lt_of_le (by linarith [hp₀ k])
    (Finset.le_sup' (fun j ↦ C j * ρ₀ j - π j) (Finset.mem_univ k))
  have hpStar_lt_max : pStar < pMax₀ := by
    rw [hpStar_eq]; exact hpMax₀_gt kStar
  have hg_max : isoPressResidual K C π α₀ ρ₀ pMax₀ ≤ 0 := by
    rw [isoPressResidual, sub_nonpos]
    calc ∑ k : Fin K, α₀ k * ρ₀ k * C k / (pMax₀ + π k)
        ≤ ∑ k : Fin K, α₀ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle : C k * ρ₀ k ≤ pMax₀ + π k := by
            linarith [Finset.le_sup' (fun j ↦ C j * ρ₀ j - π j) (Finset.mem_univ k)]
          calc α₀ k * ρ₀ k * C k / (pMax₀ + π k)
              ≤ α₀ k * ρ₀ k * C k / (C k * ρ₀ k) :=
                div_le_div_of_nonneg_left (hmC k).le (hp₀ k) hle
            _ = α₀ k := by field_simp [(hC k).ne', (hρ₀ k).ne']
      _ = 1 := hα₀.1
  set pLo : ℝ := pStar + α₀ kStar * ρ₀ kStar * C kStar / 2
  have hpLo_gt : pStar < pLo := by dsimp only [pLo]; linarith [hmC kStar]
  have hg_lo : 0 < isoPressResidual K C π α₀ ρ₀ pLo := by
    rw [isoPressResidual, sub_pos]
    have hterm : α₀ kStar * ρ₀ kStar * C kStar / (pLo + π kStar) = 2 := by
      have hden : pLo + π kStar = α₀ kStar * ρ₀ kStar * C kStar / 2 := by
        dsimp only [pLo]; rw [hpStar_eq]; ring
      rw [hden, div_div_eq_mul_div, mul_div_cancel_left₀ _ (hmC kStar).ne']
    have hle_sum : α₀ kStar * ρ₀ kStar * C kStar / (pLo + π kStar) ≤
        ∑ k : Fin K, α₀ k * ρ₀ k * C k / (pLo + π k) :=
      Finset.single_le_sum (f := fun k ↦ α₀ k * ρ₀ k * C k / (pLo + π k))
        (fun k _ ↦ div_nonneg (hmC k).le (by linarith [hpStar k, hpLo_gt]))
        (Finset.mem_univ kStar)
    linarith
  have hAnti := strictAntiOn_isoPressResidual hK_ne C π α₀ ρ₀ hmC pStar hpStar
  have hCont := continuousOn_isoPressResidual C π α₀ ρ₀ pStar hpStar
  have hpLo_lt_max : pLo < pMax₀ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hg_lo; linarith
    · exact absurd (hAnti hpStar_lt_max hpLo_gt hlt) (by linarith)
  obtain ⟨pInf, hpInf_mem, hpInf_eq⟩ :
      ∃ pInf ∈ Ioc pLo pMax₀, isoPressResidual K C π α₀ ρ₀ pInf = 0 := by
    rcases eq_or_lt_of_le hg_max with heq | hlt
    · exact ⟨pMax₀, ⟨hpLo_lt_max, le_rfl⟩, heq⟩
    · have hIcc : Icc pLo pMax₀ ⊆ Ioi pStar := fun p hp ↦ lt_of_lt_of_le hpLo_gt hp.1
      obtain ⟨p, hp_mem, hp_eq⟩ :=
        intermediate_value_Ioo' hpLo_lt_max.le (hCont.mono hIcc) ⟨hlt, hg_lo⟩
      exact ⟨p, ⟨hp_mem.1, hp_mem.2.le⟩, hp_eq⟩
  have hpInf_star : pStar < pInf := lt_trans hpLo_gt hpInf_mem.1
  have hpInf_neg_pi : ∀ k, -π k < pInf := fun k ↦ lt_of_le_of_lt (hpStar k) hpInf_star
  let ρInf : Fin K → ℝ := fun k ↦ (pInf + π k) / C k
  let αInf : Fin K → ℝ := fun k ↦ (α₀ k * ρ₀ k) / ρInf k
  have hρInf_pos : ∀ k, 0 < ρInf k := fun k ↦ div_pos (by linarith [hpInf_neg_pi k]) (hC k)
  have hαInf_pos : ∀ k, 0 < αInf k :=
    fun k ↦ div_pos (mul_pos (hα₀.2 k).1 (hρ₀ k)) (hρInf_pos k)
  have hαInf_sum : ∑ k, αInf k = 1 :=
    (isoPressResidual_eq_zero_iff C π α₀ ρ₀ pInf hC hpInf_neg_pi).1 hpInf_eq
  have hαInf_lt_one : ∀ k, αInf k < 1 := by
    intro k
    have hj_ex : ∃ j : Fin K, j ≠ k := by
      by_cases hk0 : k.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by have hval : (1 : ℕ) = k.val := congr_arg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hk0 (congr_arg Fin.val h).symm⟩
    obtain ⟨j, hj⟩ := hj_ex
    have hsum2 : αInf k + αInf j ≤ ∑ i, αInf i :=
      Finset.add_le_sum (fun i _ ↦ (hαInf_pos i).le) (Finset.mem_univ k) (Finset.mem_univ j) hj.symm
    linarith [hαInf_pos j]
  have hEq : IsIsothermalPressureEquilibrium K C π α₀ ρ₀ pInf αInf ρInf := by
    refine ⟨hρInf_pos, fun k ↦ ⟨hαInf_pos k, hαInf_lt_one k⟩, hαInf_sum, ?_, ?_⟩
    · intro k; simp only [αInf]; exact div_mul_cancel₀ _ (hρInf_pos k).ne'
    · intro k; simp only [ρInf]; field_simp [(hC k).ne']; ring
  have hSup_pi : -(Finset.univ.sup' hK_ne π) < pInf := by
    have h0 : π ⟨0, by omega⟩ ≤ Finset.univ.sup' hK_ne π :=
      Finset.le_sup' π (Finset.mem_univ ⟨0, by omega⟩)
    linarith [hpInf_neg_pi ⟨0, by omega⟩]
  have hMin_le : pMin₀ ≤ pInf := by
    by_cases hle : pMin₀ ≤ pStar
    · exact le_trans hle hpInf_star.le
    · push Not at hle
      have hg_min : 0 ≤ isoPressResidual K C π α₀ ρ₀ pMin₀ := by
        rw [isoPressResidual, sub_nonneg]
        calc (1 : ℝ) = ∑ k : Fin K, α₀ k := hα₀.1.symm
          _ ≤ ∑ k : Fin K, α₀ k * ρ₀ k * C k / (pMin₀ + π k) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hle_k : pMin₀ + π k ≤ C k * ρ₀ k := by
              linarith [Finset.inf'_le (fun j ↦ C j * ρ₀ j - π j) (Finset.mem_univ k)]
            have hpos_k : 0 < pMin₀ + π k := by linarith [hpStar k, hle]
            calc α₀ k = α₀ k * ρ₀ k * C k / (C k * ρ₀ k) := by
                  field_simp [(hC k).ne', (hρ₀ k).ne']
              _ ≤ α₀ k * ρ₀ k * C k / (pMin₀ + π k) :=
                div_le_div_of_nonneg_left (hmC k).le hpos_k hle_k
      by_contra hlt; push Not at hlt
      exact absurd (hAnti hpInf_star hle hlt) (by linarith)
  refine ⟨⟨pInf, αInf, ρInf⟩, ⟨hEq, hpInf_neg_pi, hSup_pi, hMin_le, hpInf_mem.2⟩, ?_⟩
  rintro ⟨p', α', ρ'⟩ ⟨⟨hρ', _, hsum', hmass', hpres'⟩, _⟩
  have hp'_neg_pi : ∀ k, -π k < p' := fun k ↦ by
    have h1 := hpres' k
    have h2 := mul_pos (hC k) (hρ' k)
    linarith
  have hp'_star : pStar < p' := by
    rw [hpStar_eq]; exact hp'_neg_pi kStar
  have hρ'_eq : ∀ k, ρ' k = (p' + π k) / C k := fun k ↦ by
    have h1 := hpres' k
    field_simp [(hC k).ne']; linarith
  have hg_p' : isoPressResidual K C π α₀ ρ₀ p' = 0 := by
    rw [isoPressResidual_eq_zero_iff C π α₀ ρ₀ p' hC hp'_neg_pi]
    calc ∑ k : Fin K, α₀ k * ρ₀ k / ((p' + π k) / C k)
        = ∑ k : Fin K, α' k := Finset.sum_congr rfl fun k _ ↦ by
          rw [← hρ'_eq k, ← hmass' k, mul_div_cancel_right₀ _ (hρ' k).ne']
      _ = 1 := hsum'
  have hp'_eq : p' = pInf := by
    rcases lt_trichotomy p' pInf with hlt | heq | hgt
    · exact absurd (hAnti hp'_star hpInf_star hlt) (by linarith)
    · exact heq
    · exact absurd (hAnti hpInf_star hp'_star hgt) (by linarith)
  subst hp'_eq
  have hρ'_fun : ρ' = ρInf := funext hρ'_eq
  subst hρ'_fun
  have hα'_fun : α' = αInf := funext fun k ↦ by
    simp only [αInf]; rw [← hmass' k, mul_div_cancel_right₀ _ (hρInf_pos k).ne']
  subst hα'_fun
  rfl

/-- Closed-form isothermal pressure equilibrium when all minimal pressures coincide
($\pi_k = \pi_0$). -/
theorem isothermalPressureEquilibrium_case1 (K : ℕ) (hK : 2 ≤ K)
    (C π α₀ ρ₀ : Fin K → ℝ) (π₀ : ℝ) (hπ : ∀ k, π k = π₀)
    (hα₀ : IsSaturated α₀) (hC : ∀ k, 0 < C k) (hp₀ : ∀ k, 0 < C k * ρ₀ k) :
    let S := ∑ k : Fin K, α₀ k * ρ₀ k * C k
    let ρInf : Fin K → ℝ := fun j ↦ S / C j
    let αInf : Fin K → ℝ := fun j ↦ (α₀ j * ρ₀ j) / (S / C j)
    let pInf : ℝ := S - π₀
    IsIsothermalPressureEquilibrium K C π α₀ ρ₀ pInf αInf ρInf ∧
      (∀ j, ρInf j = (∑ k : Fin K, α₀ k * ((C k * ρ₀ k - π k) + π₀)) / C j) := by
  intro S ρInf αInf pInf
  have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [isSaturated_iff] at hα₀
  have hρ₀ : ∀ k, 0 < ρ₀ k := fun k ↦ pos_of_mul_pos_right (hp₀ k) (hC k).le
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ mul_pos (mul_pos (hα₀.2 k).1 (hρ₀ k)) (hC k)) hK_ne
  have hρ_pos : ∀ j, 0 < ρInf j := fun j ↦ div_pos hS_pos (hC j)
  have hα_pos : ∀ j, 0 < αInf j :=
    fun j ↦ div_pos (mul_pos (hα₀.2 j).1 (hρ₀ j)) (hρ_pos j)
  have hα_sum : ∑ j, αInf j = 1 := by
    calc ∑ j : Fin K, (α₀ j * ρ₀ j) / (S / C j)
        = (∑ j : Fin K, α₀ j * ρ₀ j * C j) / S := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [(hC j).ne', hS_pos.ne']
      _ = 1 := div_self hS_pos.ne'
  have hα_lt : ∀ j, αInf j < 1 := by
    intro j
    have hj_ex : ∃ i : Fin K, i ≠ j := by
      by_cases hj0 : j.val = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have hval : (1 : ℕ) = j.val := congr_arg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hj0 (congr_arg Fin.val h).symm⟩
    obtain ⟨i, hi⟩ := hj_ex
    have h2 := Finset.add_le_sum (fun k _ ↦ (hα_pos k).le) (Finset.mem_univ j)
      (Finset.mem_univ i) hi.symm
    linarith [hα_pos i]
  refine ⟨⟨hρ_pos, fun j ↦ ⟨hα_pos j, hα_lt j⟩, hα_sum, ?_, ?_⟩, ?_⟩
  · intro j; exact div_mul_cancel₀ _ (hρ_pos j).ne'
  · intro j; simp only [ρInf, pInf, hπ j]; field_simp [(hC j).ne']
  · intro j; simp only [ρInf, S]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hπ k]; ring

/-- Closed-form isothermal pressure equilibrium for two components with $\pi_0 = 0$ and
$\pi_1 \ne 0$. -/
theorem isothermalPressureEquilibrium_case2 (C π α₀ ρ₀ : Fin 2 → ℝ)
    (hπ₀ : π 0 = 0) (hπ₁ : π 1 ≠ 0)
    (hα₀ : IsSaturated α₀) (hC : ∀ k, 0 < C k) (hp₀ : ∀ k, 0 < C k * ρ₀ k) :
    let X₁ := (-π 1 + ∑ k : Fin 2, α₀ k * ρ₀ k * C k) / C 0
    let X₂ := -(π 1 / C 0) * (α₀ 0 * ρ₀ 0)
    let ρ₀Inf := X₁ / 2 + Real.sqrt (X₁ ^ 2 / 4 - X₂)
    let ρ₁Inf := (C 0 / C 1) * ρ₀Inf + π 1 / C 1
    let ρInf : Fin 2 → ℝ := ![ρ₀Inf, ρ₁Inf]
    let αInf : Fin 2 → ℝ := ![(α₀ 0 * ρ₀ 0) / ρ₀Inf, (α₀ 1 * ρ₀ 1) / ρ₁Inf]
    let pInf : ℝ := C 0 * ρ₀Inf
    IsIsothermalPressureEquilibrium 2 C π α₀ ρ₀ pInf αInf ρInf := by
  set X₁ := (-π 1 + ∑ k : Fin 2, α₀ k * ρ₀ k * C k) / C 0
  set X₂ := -(π 1 / C 0) * (α₀ 0 * ρ₀ 0)
  set ρ₀Inf := X₁ / 2 + Real.sqrt (X₁ ^ 2 / 4 - X₂)
  set ρ₁Inf := (C 0 / C 1) * ρ₀Inf + π 1 / C 1
  let ρInf : Fin 2 → ℝ := ![ρ₀Inf, ρ₁Inf]
  let αInf : Fin 2 → ℝ := ![(α₀ 0 * ρ₀ 0) / ρ₀Inf, (α₀ 1 * ρ₀ 1) / ρ₁Inf]
  let pInf : ℝ := C 0 * ρ₀Inf
  rw [isSaturated_iff] at hα₀
  have hρ₀ : ∀ k, 0 < ρ₀ k := fun k ↦ pos_of_mul_pos_right (hp₀ k) (hC k).le
  set m₀ := α₀ 0 * ρ₀ 0
  set m₁ := α₀ 1 * ρ₀ 1
  have hm₀ : 0 < m₀ := mul_pos (hα₀.2 0).1 (hρ₀ 0)
  have hm₁ : 0 < m₁ := mul_pos (hα₀.2 1).1 (hρ₀ 1)
  have hC₀ : 0 < C 0 := hC 0
  have hC₁ : 0 < C 1 := hC 1
  have hdisc_eq : X₁ ^ 2 / 4 - X₂ =
      ((m₀ * C 0 - m₁ * C 1 + π 1) ^ 2 + 4 * m₀ * m₁ * C 0 * C 1) / (4 * C 0 ^ 2) := by
    simp only [X₁, X₂, Fin.sum_univ_two, Fin.isValue, m₀, m₁]
    field_simp [hC₀.ne']; ring
  have hdisc_pos : 0 < X₁ ^ 2 / 4 - X₂ := by
    rw [hdisc_eq]
    have h4 : 0 < 4 * m₀ * m₁ * C 0 * C 1 := by positivity
    positivity
  have hsq : Real.sqrt (X₁ ^ 2 / 4 - X₂) ^ 2 = X₁ ^ 2 / 4 - X₂ := Real.sq_sqrt hdisc_pos.le
  have hquad : C 0 * ρ₀Inf ^ 2 - (m₀ * C 0 + m₁ * C 1 - π 1) * ρ₀Inf - m₀ * π 1 = 0 := by
    have h1 : ρ₀Inf ^ 2 - X₁ * ρ₀Inf + X₂ = 0 := by
      have h2 : (ρ₀Inf - X₁ / 2) ^ 2 = X₁ ^ 2 / 4 - X₂ := by
        have h3 : ρ₀Inf - X₁ / 2 = Real.sqrt (X₁ ^ 2 / 4 - X₂) := by simp [ρ₀Inf]
        rw [h3, hsq]
      linarith
    have hX₁ : X₁ = (m₀ * C 0 + m₁ * C 1 - π 1) / C 0 := by
      simp only [X₁, Fin.sum_univ_two, Fin.isValue, m₀, m₁]; ring
    have hX₂ : X₂ = -(m₀ * π 1) / C 0 := by simp only [X₂, m₀]; ring
    rw [hX₁, hX₂] at h1
    have hmul := congr_arg (C 0 * ·) h1
    simp only [mul_zero] at hmul
    calc C 0 * ρ₀Inf ^ 2 - (m₀ * C 0 + m₁ * C 1 - π 1) * ρ₀Inf - m₀ * π 1
        = C 0 * (ρ₀Inf ^ 2 - (m₀ * C 0 + m₁ * C 1 - π 1) / C 0 * ρ₀Inf + -(m₀ * π 1) / C 0) := by
          field_simp [hC₀.ne']; ring
      _ = 0 := hmul
  have hρ₀Inf_pos : 0 < ρ₀Inf := by
    rcases lt_or_gt_of_ne hπ₁ with hneg | hpos
    · have hX₁_pos : 0 < X₁ := by
        have hsum : ∑ k : Fin 2, α₀ k * ρ₀ k * C k = m₀ * C 0 + m₁ * C 1 := by
          simp [Fin.sum_univ_two, m₀, m₁]
        dsimp only [X₁]; rw [hsum]
        exact div_pos (by nlinarith) hC₀
      have hsqrt_pos : 0 < Real.sqrt (X₁ ^ 2 / 4 - X₂) := Real.sqrt_pos.2 hdisc_pos
      dsimp only [ρ₀Inf]; linarith
    · have hgt : (X₁ / 2) ^ 2 < X₁ ^ 2 / 4 - X₂ := by
        have hnegX₂ : 0 < -X₂ := by
          dsimp only [X₂]; rw [neg_mul, neg_neg]; exact mul_pos (div_pos hpos hC₀) hm₀
        linarith
      have habs : |X₁ / 2| < Real.sqrt (X₁ ^ 2 / 4 - X₂) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
      dsimp only [ρ₀Inf]; linarith [(abs_lt.1 habs).1]
  have hsum_pos : 0 < C 0 * ρ₀Inf + π 1 := by
    rcases lt_or_gt_of_ne hπ₁ with hneg | hpos
    · have hdisc_alt : ((m₀ * C 0 + m₁ * C 1 + π 1) / (2 * C 0)) ^ 2 < X₁ ^ 2 / 4 - X₂ := by
        rw [hdisc_eq]
        have hdiff : X₁ ^ 2 / 4 - X₂ - ((m₀ * C 0 + m₁ * C 1 + π 1) / (2 * C 0)) ^ 2 =
            -(m₁ * C 1 * π 1) / C 0 ^ 2 := by rw [hdisc_eq]; field_simp [hC₀.ne']; ring
        have hpos_diff : 0 < -(m₁ * C 1 * π 1) / C 0 ^ 2 :=
          div_pos (neg_pos.2 (mul_neg_of_pos_of_neg (mul_pos hm₁ hC₁) hneg)) (sq_pos_of_pos hC₀)
        linarith
      have habs : |(m₀ * C 0 + m₁ * C 1 + π 1) / (2 * C 0)| < Real.sqrt (X₁ ^ 2 / 4 - X₂) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_alt
      have hle := (abs_lt.1 habs).1
      have hX₁_eq : X₁ / 2 = (m₀ * C 0 + m₁ * C 1 - π 1) / (2 * C 0) := by
        simp only [X₁, Fin.sum_univ_two, Fin.isValue, m₀, m₁]; ring
      have hcomb : C 0 * ρ₀Inf + π 1 =
          C 0 * (Real.sqrt (X₁ ^ 2 / 4 - X₂) + (m₀ * C 0 + m₁ * C 1 + π 1) / (2 * C 0)) := by
        dsimp [ρ₀Inf]; rw [hX₁_eq]; field_simp [hC₀.ne']; ring
      rw [hcomb]; exact mul_pos hC₀ (by linarith)
    · linarith [mul_pos hC₀ hρ₀Inf_pos]
  have hρ₁Inf_pos : 0 < ρ₁Inf := by
    calc 0 < (C 0 * ρ₀Inf + π 1) / C 1 := div_pos hsum_pos hC₁
      _ = (C 0 / C 1) * ρ₀Inf + π 1 / C 1 := by ring
  have hρ_pos : ∀ k, 0 < ρInf k := fun k ↦ by fin_cases k <;> simp [ρInf, hρ₀Inf_pos, hρ₁Inf_pos]
  have hα_sum : ∑ k, αInf k = 1 := by
    rw [Fin.sum_univ_two]
    simp only [αInf, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hρ₁_eq : ρ₁Inf = (C 0 * ρ₀Inf + π 1) / C 1 := by simp only [ρ₁Inf]; ring
    have hden : ρ₀Inf * C 0 + π 1 ≠ 0 := by linarith
    rw [hρ₁_eq]
    field_simp [hρ₀Inf_pos.ne', hden, hC₁.ne']
    linear_combination -hquad
  have hα_pos : ∀ k, 0 < αInf k := fun k ↦ by
    fin_cases k <;> simp only [αInf]
    · exact div_pos hm₀ hρ₀Inf_pos
    · exact div_pos hm₁ hρ₁Inf_pos
  have hα_lt : ∀ k, αInf k < 1 := fun k ↦ by
    fin_cases k <;> dsimp
    · linarith [hα_pos 1, (Fin.sum_univ_two αInf).symm.trans hα_sum]
    · linarith [hα_pos 0, (Fin.sum_univ_two αInf).symm.trans hα_sum]
  refine ⟨hρ_pos, fun k ↦ ⟨hα_pos k, hα_lt k⟩, hα_sum, ?_, ?_⟩
  · intro k; fin_cases k <;> dsimp
    · exact div_mul_cancel₀ _ hρ₀Inf_pos.ne'
    · exact div_mul_cancel₀ _ hρ₁Inf_pos.ne'
  · intro k; fin_cases k <;> dsimp
    · rw [hπ₀, sub_zero]
    · field_simp [hC₁.ne']; ring

/-- Closed-form isothermal pressure equilibrium for three components with $\pi_0 = \pi_2 = 0$ and
$\pi_1 \ne 0$. -/
theorem isothermalPressureEquilibrium_case3 (C π α₀ ρ₀ : Fin 3 → ℝ)
    (hπ₀ : π 0 = 0) (hπ₁ : π 1 ≠ 0) (hπ₂ : π 2 = 0)
    (hα₀ : IsSaturated α₀) (hC : ∀ k, 0 < C k) (hp₀ : ∀ k, 0 < C k * ρ₀ k) :
    let X₁ := (-π 1 + ∑ k : Fin 3, α₀ k * ρ₀ k * C k) / C 0
    let X₂ := -(π 1 / C 0 ^ 2) * (α₀ 0 * ρ₀ 0 * C 0 + α₀ 2 * ρ₀ 2 * C 2)
    let ρ₀Inf := X₁ / 2 + Real.sqrt (X₁ ^ 2 / 4 - X₂)
    let ρ₁Inf := (C 0 / C 1) * ρ₀Inf + π 1 / C 1
    let ρ₂Inf := (C 0 / C 2) * ρ₀Inf
    let ρInf : Fin 3 → ℝ := ![ρ₀Inf, ρ₁Inf, ρ₂Inf]
    let αInf : Fin 3 → ℝ :=
      ![(α₀ 0 * ρ₀ 0) / ρ₀Inf, (α₀ 1 * ρ₀ 1) / ρ₁Inf, (α₀ 2 * ρ₀ 2) / ρ₂Inf]
    let pInf : ℝ := C 0 * ρ₀Inf
    IsIsothermalPressureEquilibrium 3 C π α₀ ρ₀ pInf αInf ρInf := by
  intro X₁ X₂ ρ₀Inf_def ρ₁Inf ρ₂Inf ρInf αInf pInf
  obtain ⟨ρ₀Inf, hρ₀_eq⟩ : ∃ r : ℝ, r = ρ₀Inf_def := ⟨_, rfl⟩
  have hρInf_eq : ρInf = ![ρ₀Inf, (C 0 / C 1) * ρ₀Inf + π 1 / C 1, (C 0 / C 2) * ρ₀Inf] := by
    simp only [ρInf, ρ₁Inf, ρ₂Inf, hρ₀_eq]
  have hαInf_eq : αInf =
      ![(α₀ 0 * ρ₀ 0) / ρ₀Inf,
        (α₀ 1 * ρ₀ 1) / ((C 0 / C 1) * ρ₀Inf + π 1 / C 1),
        (α₀ 2 * ρ₀ 2) / ((C 0 / C 2) * ρ₀Inf)] := by
    simp only [αInf, ρ₁Inf, ρ₂Inf, hρ₀_eq]
  have hpInf_eq : pInf = C 0 * ρ₀Inf := by simp only [pInf, hρ₀_eq]
  rw [hρInf_eq, hαInf_eq, hpInf_eq]
  rw [isSaturated_iff] at hα₀
  have hρ₀ : ∀ k, 0 < ρ₀ k := fun k ↦ pos_of_mul_pos_right (hp₀ k) (hC k).le
  set m₀ := α₀ 0 * ρ₀ 0
  set m₁ := α₀ 1 * ρ₀ 1
  set m₂ := α₀ 2 * ρ₀ 2
  have hm₀ : 0 < m₀ := mul_pos (hα₀.2 0).1 (hρ₀ 0)
  have hm₁ : 0 < m₁ := mul_pos (hα₀.2 1).1 (hρ₀ 1)
  have hm₂ : 0 < m₂ := mul_pos (hα₀.2 2).1 (hρ₀ 2)
  have hC₀ : 0 < C 0 := hC 0
  have hC₁ : 0 < C 1 := hC 1
  have hC₂ : 0 < C 2 := hC 2
  set M₀₂ := m₀ * C 0 + m₂ * C 2
  set M₁ := m₁ * C 1
  have hM₀₂ : 0 < M₀₂ := by positivity
  have hM₁ : 0 < M₁ := by positivity
  have hdisc_eq : X₁ ^ 2 / 4 - X₂ =
      ((M₀₂ - M₁ + π 1) ^ 2 + 4 * M₀₂ * M₁) / (4 * C 0 ^ 2) := by
    simp only [X₁, X₂, Fin.sum_univ_three, Fin.isValue, m₀, m₁, m₂, M₀₂, M₁]
    field_simp [hC₀.ne']; ring
  have hdisc_pos : 0 < X₁ ^ 2 / 4 - X₂ := by
    rw [hdisc_eq]
    have h4 : 0 < 4 * M₀₂ * M₁ := by positivity
    positivity
  have hsq : Real.sqrt (X₁ ^ 2 / 4 - X₂) ^ 2 = X₁ ^ 2 / 4 - X₂ := Real.sq_sqrt hdisc_pos.le
  have hquad : C 0 ^ 2 * ρ₀Inf ^ 2 - C 0 * (M₀₂ + M₁ - π 1) * ρ₀Inf - M₀₂ * π 1 = 0 := by
    have h1 : ρ₀Inf ^ 2 - X₁ * ρ₀Inf + X₂ = 0 := by
      have h2 : (ρ₀Inf - X₁ / 2) ^ 2 = X₁ ^ 2 / 4 - X₂ := by
        have h3 : ρ₀Inf - X₁ / 2 = Real.sqrt (X₁ ^ 2 / 4 - X₂) := by
          rw [hρ₀_eq]; simp [ρ₀Inf_def]
        rw [h3, hsq]
      linarith
    have hX₁ : X₁ = (M₀₂ + M₁ - π 1) / C 0 := by
      simp only [X₁, Fin.sum_univ_three, Fin.isValue, m₀, m₁, m₂, M₀₂, M₁]; ring
    have hX₂ : X₂ = -(M₀₂ * π 1) / C 0 ^ 2 := by simp only [X₂, M₀₂]; ring
    rw [hX₁, hX₂] at h1
    have hmul := congr_arg (C 0 ^ 2 * ·) h1
    simp only [mul_zero] at hmul
    calc C 0 ^ 2 * ρ₀Inf ^ 2 - C 0 * (M₀₂ + M₁ - π 1) * ρ₀Inf - M₀₂ * π 1
        = C 0 ^ 2 * (ρ₀Inf ^ 2 - (M₀₂ + M₁ - π 1) / C 0 * ρ₀Inf + -(M₀₂ * π 1) / C 0 ^ 2) := by
          field_simp [hC₀.ne']; ring
      _ = 0 := hmul
  have hρ₀Inf_pos : 0 < ρ₀Inf := by
    rcases lt_or_gt_of_ne hπ₁ with hneg | hpos
    · have hX₁_pos : 0 < X₁ := by
        have hsum : ∑ k : Fin 3, α₀ k * ρ₀ k * C k = M₀₂ + M₁ := by
          simp only [Fin.sum_univ_three, Fin.isValue, m₀, m₁, m₂, M₀₂, M₁]; ring
        dsimp only [X₁]; rw [hsum]
        exact div_pos (by linarith) hC₀
      have hsqrt_pos : 0 < Real.sqrt (X₁ ^ 2 / 4 - X₂) := Real.sqrt_pos.2 hdisc_pos
      rw [hρ₀_eq]; dsimp only [ρ₀Inf_def]; linarith
    · have hgt : (X₁ / 2) ^ 2 < X₁ ^ 2 / 4 - X₂ := by
        have hnegX₂ : 0 < -X₂ := by
          have hX₂_eq : X₂ = -(π 1 / C 0 ^ 2) * M₀₂ := rfl
          rw [hX₂_eq, neg_mul, neg_neg]; exact mul_pos (div_pos hpos (sq_pos_of_pos hC₀)) hM₀₂
        linarith
      have habs : |X₁ / 2| < Real.sqrt (X₁ ^ 2 / 4 - X₂) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
      rw [hρ₀_eq]; dsimp only [ρ₀Inf_def]; linarith [(abs_lt.1 habs).1]
  have hsum_pos : 0 < C 0 * ρ₀Inf + π 1 := by
    rcases lt_or_gt_of_ne hπ₁ with hneg | hpos
    · have hdisc_alt : ((M₀₂ + M₁ + π 1) / (2 * C 0)) ^ 2 < X₁ ^ 2 / 4 - X₂ := by
        rw [hdisc_eq]
        have hdiff : X₁ ^ 2 / 4 - X₂ - ((M₀₂ + M₁ + π 1) / (2 * C 0)) ^ 2 =
            -(M₁ * π 1) / C 0 ^ 2 := by rw [hdisc_eq]; field_simp [hC₀.ne']; ring
        have hpos_diff : 0 < -(M₁ * π 1) / C 0 ^ 2 :=
          div_pos (neg_pos.2 (mul_neg_of_pos_of_neg hM₁ hneg)) (sq_pos_of_pos hC₀)
        linarith
      have habs : |(M₀₂ + M₁ + π 1) / (2 * C 0)| < Real.sqrt (X₁ ^ 2 / 4 - X₂) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_alt
      have hle := (abs_lt.1 habs).1
      have hX₁_eq : X₁ / 2 = (M₀₂ + M₁ - π 1) / (2 * C 0) := by
        simp only [X₁, Fin.sum_univ_three, Fin.isValue, m₀, m₁, m₂, M₀₂, M₁]; ring
      have hcomb : C 0 * ρ₀Inf + π 1 =
          C 0 * (Real.sqrt (X₁ ^ 2 / 4 - X₂) + (M₀₂ + M₁ + π 1) / (2 * C 0)) := by
        rw [hρ₀_eq]; simp only [ρ₀Inf_def]; rw [hX₁_eq]; field_simp [hC₀.ne']; ring
      rw [hcomb]; exact mul_pos hC₀ (by linarith)
    · linarith [mul_pos hC₀ hρ₀Inf_pos]
  have hρ₁Inf_pos : 0 < (C 0 / C 1) * ρ₀Inf + π 1 / C 1 := by
    calc 0 < (C 0 * ρ₀Inf + π 1) / C 1 := div_pos hsum_pos hC₁
      _ = (C 0 / C 1) * ρ₀Inf + π 1 / C 1 := by ring
  have hρ₂Inf_pos : 0 < (C 0 / C 2) * ρ₀Inf := mul_pos (div_pos hC₀ hC₂) hρ₀Inf_pos
  have hρ_pos : ∀ k, 0 < (![ρ₀Inf, (C 0 / C 1) * ρ₀Inf + π 1 / C 1, (C 0 / C 2) * ρ₀Inf] k) :=
    fun k ↦ by fin_cases k <;> simp [hρ₀Inf_pos, hρ₁Inf_pos, hρ₂Inf_pos]
  have hα_sum : ∑ k : Fin 3,
      ![m₀ / ρ₀Inf, m₁ / ((C 0 / C 1) * ρ₀Inf + π 1 / C 1), m₂ / ((C 0 / C 2) * ρ₀Inf)] k = 1 := by
    rw [Fin.sum_univ_three]; dsimp
    have hρ₁_eq : (C 0 / C 1) * ρ₀Inf + π 1 / C 1 = (C 0 * ρ₀Inf + π 1) / C 1 := by ring
    have hden : ρ₀Inf * C 0 + π 1 ≠ 0 := by linarith
    rw [hρ₁_eq]
    field_simp [hρ₀Inf_pos.ne', hden, hC₀.ne', hC₁.ne', hC₂.ne']
    have h1 : (m₀ * C 0 + m₂ * C 2) * (C 0 * ρ₀Inf + π 1) + ρ₀Inf * C 0 * (m₁ * C 1) =
        ρ₀Inf * C 0 * (C 0 * ρ₀Inf + π 1) := by
      change M₀₂ * (C 0 * ρ₀Inf + π 1) + ρ₀Inf * C 0 * M₁ = ρ₀Inf * C 0 * (C 0 * ρ₀Inf + π 1)
      linarith [hquad]
    linear_combination h1
  have hα_pos : ∀ k : Fin 3,
      0 < ![m₀ / ρ₀Inf, m₁ / ((C 0 / C 1) * ρ₀Inf + π 1 / C 1), m₂ / ((C 0 / C 2) * ρ₀Inf)] k :=
    fun k ↦ by
      fin_cases k <;> dsimp
      · exact div_pos hm₀ hρ₀Inf_pos
      · exact div_pos hm₁ hρ₁Inf_pos
      · exact div_pos hm₂ hρ₂Inf_pos
  have hα_lt : ∀ k : Fin 3,
      ![m₀ / ρ₀Inf, m₁ / ((C 0 / C 1) * ρ₀Inf + π 1 / C 1), m₂ / ((C 0 / C 2) * ρ₀Inf)] k < 1 := by
    have hsum' := hα_sum
    rw [Fin.sum_univ_three] at hsum'; dsimp at hsum'
    have h0 := hα_pos 0; have h1 := hα_pos 1; have h2 := hα_pos 2
    dsimp at h0 h1 h2
    intro k; fin_cases k <;> dsimp <;> linarith
  refine ⟨hρ_pos, fun k ↦ ⟨hα_pos k, hα_lt k⟩, hα_sum, ?_, ?_⟩
  · intro k; fin_cases k <;> dsimp
    · exact div_mul_cancel₀ _ hρ₀Inf_pos.ne'
    · exact div_mul_cancel₀ _ hρ₁Inf_pos.ne'
    · exact div_mul_cancel₀ _ hρ₂Inf_pos.ne'
  · intro k; fin_cases k <;> dsimp
    · rw [hπ₀, sub_zero]
    · field_simp [hC₁.ne']; ring
    · rw [hπ₂, sub_zero]; field_simp [hC₂.ne']

/-- Counterexample showing that for three components with $\pi_1 = \pi_2 = 10$, $\pi_3 = 0$,
$C_k = 1$, $\alpha_k^0 = 1/3$, and $p_k^0 = 1$, a unique admissible equilibrium exists and its
densities satisfy $\rho_3^\infty = p^\infty \ne p^\infty + 10 = (C_1 / C_3) \rho_1^\infty$. -/
theorem case3_proof_density_formula_ne_of_pi1_eq_pi2 :
    let π : Fin 3 → ℝ := ![10, 10, 0]
    let C : Fin 3 → ℝ := ![1, 1, 1]
    let α₀ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let ρ₀ : Fin 3 → ℝ := ![11, 11, 1]
    π 0 = π 1 ∧ π 1 ≠ π 2 ∧
      (∀ k, C k * ρ₀ k - π k = 1) ∧
      (∃! sol : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ),
        IsIsothermalPressureEquilibrium 3 C π α₀ ρ₀ sol.1 sol.2.1 sol.2.2) ∧
      (∀ pInf αInf ρInf, IsIsothermalPressureEquilibrium 3 C π α₀ ρ₀ pInf αInf ρInf →
        ρInf 2 = pInf ∧ (C 0 / C 2) * ρInf 0 = pInf + 10 ∧
          ρInf 2 ≠ (C 0 / C 2) * ρInf 0) := by
  intro π C α₀ ρ₀
  have hα₀ : IsSaturated α₀ := by
    rw [isSaturated_iff]
    refine ⟨by simp [α₀, Fin.sum_univ_three]; norm_num, fun k ↦ ?_⟩
    fin_cases k <;> simp [α₀] <;> norm_num
  have hC : ∀ k, 0 < C k := fun k ↦ by fin_cases k <;> simp [C]
  have hp₀ : ∀ k, 0 < C k * ρ₀ k := fun k ↦ by fin_cases k <;> simp [C, ρ₀]
  obtain ⟨sol, hsol_spec, hsol_uniq⟩ :=
    existsUnique_isothermalPressureEquilibrium 3 (by decide) C π α₀ ρ₀ hα₀ hC hp₀
  refine ⟨by simp [π], by simp [π], fun k ↦ by fin_cases k <;> simp [C, ρ₀, π] <;> norm_num,
    ⟨sol, hsol_spec.1, fun y hy ↦ hsol_uniq y ⟨hy, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro k; have := mul_pos (hC k) (hy.1 k); linarith [hy.2.2.2.2 k]
  · have h0 : π 0 ≤ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ π :=
      Finset.le_sup' π (Finset.mem_univ 0)
    have := mul_pos (hC 0) (hy.1 0)
    linarith [hy.2.2.2.2 0]
  · by_contra hlt; push Not at hlt
    have hle : ∀ k : Fin 3, y.1 < C k * ρ₀ k - π k := fun k ↦ lt_of_lt_of_le hlt
      (Finset.inf'_le (fun j ↦ C j * ρ₀ j - π j) (Finset.mem_univ k))
    have hα_lt : ∀ k : Fin 3, α₀ k < y.2.1 k := by
      intro k
      have hρ_lt : y.2.2 k < ρ₀ k := by
        have h1 := hy.2.2.2.2 k
        have h2 := hle k
        have hCk := hC k
        nlinarith
      have hmul := hy.2.2.2.1 k
      by_contra hle; push Not at hle
      exact absurd (mul_lt_mul' hle hρ_lt (hy.1 k).le (hα₀.2 k).1) (by linarith [hmul])
    have hsum_lt : ∑ k : Fin 3, α₀ k < ∑ k : Fin 3, y.2.1 k :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun k _ ↦ hα_lt k
    linarith [hα₀.1, hy.2.2.1]
  · by_contra hgt; push Not at hgt
    have hge : ∀ k : Fin 3, C k * ρ₀ k - π k < y.1 := fun k ↦ lt_of_le_of_lt
      (Finset.le_sup' (fun j ↦ C j * ρ₀ j - π j) (Finset.mem_univ k)) hgt
    have hα_gt : ∀ k : Fin 3, y.2.1 k < α₀ k := by
      intro k
      have hρ_gt : ρ₀ k < y.2.2 k := by
        have h1 := hy.2.2.2.2 k
        have h2 := hge k
        have hCk := hC k
        nlinarith
      have hmul := hy.2.2.2.1 k
      have hρ₀k : 0 < ρ₀ k := pos_of_mul_pos_right (hp₀ k) (hC k).le
      by_contra hle; push Not at hle
      exact absurd (mul_lt_mul' hle hρ_gt hρ₀k.le (hy.2.1 k).1) (by linarith [hmul])
    have hsum_lt : ∑ k : Fin 3, y.2.1 k < ∑ k : Fin 3, α₀ k :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun k _ ↦ hα_gt k
    linarith [hα₀.1, hy.2.2.1]
  · intro pInf αInf ρInf hEq
    have h2 : ρInf 2 = pInf := by simpa [C, π] using hEq.2.2.2.2 2
    have h0 : (C 0 / C 2) * ρInf 0 = pInf + 10 := by
      have := hEq.2.2.2.2 0
      simp only [C, π] at this ⊢; norm_num at this ⊢
      linarith
    refine ⟨h2, h0, ?_⟩
    rw [h2, h0]; linarith

end IsothermalPressureRelaxation

end Papers.arxiv_2407_06919
