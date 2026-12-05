module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2405_00730.Embeddings

import Mathlib.Data.EReal.Operations
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Functionals, Constraint Sets, and Potential Classes

This module defines the variational quantities and standing potential hypotheses of Section 2,
Section 3, and Section 5 of *Two-step minimization approach to an $L^\infty$-constrained
variational problem with a generalized potential* (`arXiv:2405.00730`): the energy `energy`,
Rayleigh quotient `rayleigh`, infimum `mVal`, minimizers `minimizersSet`, the Sobolev-type
inequality characterization, the potential class `InLInftyPlusSignedMeasure`, the constraint set
`constraintSet`, first-step minimum `firstStepMin`, and the standing hypotheses
`IsBoundedPositive` and `IsSplitPotential`.

## Main declarations

* `Papers.«arxiv-2405.00730».energy`, `Papers.«arxiv-2405.00730».rayleigh`,
  `Papers.«arxiv-2405.00730».mVal`, `Papers.«arxiv-2405.00730».minimizersSet`.
* `Papers.«arxiv-2405.00730».sobolevIneq_iff_zero_lt_mVal`,
  `Papers.«arxiv-2405.00730».sobolevIneq_bestConstant`.
* `Papers.«arxiv-2405.00730».InLInftyPlusSignedMeasure`,
  `Papers.«arxiv-2405.00730».lp_mem_inLInftyPlusSignedMeasure`.
* `Papers.«arxiv-2405.00730».constraintSet`, `Papers.«arxiv-2405.00730».firstStepMin`.
* `Papers.«arxiv-2405.00730».IsBoundedPositive`, `Papers.«arxiv-2405.00730».IsSplitPotential`.

## Source correspondence

* Section 2 (`\label{sec:3.1}`, `\eqref{mV}`, `\eqref{sti}`), Section 3 (`\eqref{bddV}`), and
  Section 5 (`\eqref{V01}`) of `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

/-- Energy functional $I(u; V) := \|u'\|_{L^2(\mathbb{R})}^2 + V(u, u)$ for $u \in H^1(\mathbb{R})$
and $V \in X$. -/
def energy (u : H1R) (V : PotentialSpace) : ℝ :=
  ‖h1DerivL u‖ ^ 2 + V.val u u

theorem energy_def (u : H1R) (V : PotentialSpace) :
    energy u V = ‖h1DerivL u‖ ^ 2 + V.val u u := by
  rw [energy]

@[simp]
theorem energy_zero_left (V : PotentialSpace) : energy 0 V = 0 := by
  simp [energy]

@[simp]
theorem energy_neg_left (u : H1R) (V : PotentialSpace) : energy (-u) V = energy u V := by
  simp [energy]

@[simp]
theorem energy_smul_left (c : ℝ) (u : H1R) (V : PotentialSpace) :
    energy (c • u) V = c ^ 2 * energy u V := by
  simp only [energy, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem energy_add_potential (u : H1R) (V W : PotentialSpace) :
    energy u (V + W) = energy u V + W.val u u := by
  simp only [energy, PotentialSpace.add_apply]; ring

/-- Rayleigh-type quotient $R(u; V) := I(u; V) / \|u\|_\infty^2$. -/
def rayleigh (u : H1R) (V : PotentialSpace) : ℝ :=
  energy u V / (realLineSupNorm u) ^ 2

theorem rayleigh_def (u : H1R) (V : PotentialSpace) :
    rayleigh u V = energy u V / (realLineSupNorm u) ^ 2 := by
  rw [rayleigh]

@[simp]
theorem rayleigh_neg_left (u : H1R) (V : PotentialSpace) : rayleigh (-u) V = rayleigh u V := by
  simp [rayleigh]

theorem rayleigh_smul_left {c : ℝ} (hc : c ≠ 0) (u : H1R) (V : PotentialSpace) :
    rayleigh (c • u) V = rayleigh u V := by
  simp only [rayleigh, energy_smul_left, realLineSupNorm_smul, mul_pow, sq_abs]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]

theorem rayleigh_eq_energy_of_norm_eq_one {u : H1R} (hu : realLineSupNorm u = 1)
    (V : PotentialSpace) : rayleigh u V = energy u V := by
  simp [rayleigh, hu]

/-- The infimum $m(V) := \inf_{u \in H^1(\mathbb{R}), u \neq 0} R(u; V) \in [-\infty, \infty)$. -/
def mVal (V : PotentialSpace) : EReal :=
  sInf ((fun u : H1R ↦ (rayleigh u V : EReal)) '' {u : H1R | u ≠ 0})

theorem mVal_def (V : PotentialSpace) :
    mVal V = sInf ((fun u : H1R ↦ (rayleigh u V : EReal)) '' {u : H1R | u ≠ 0}) := by
  rw [mVal]

theorem mVal_le_rayleigh (V : PotentialSpace) {u : H1R} (hu : u ≠ 0) :
    mVal V ≤ (rayleigh u V : EReal) :=
  sInf_le ⟨u, hu, rfl⟩

theorem le_mVal_iff (V : PotentialSpace) {a : EReal} :
    a ≤ mVal V ↔ ∀ u : H1R, u ≠ 0 → a ≤ (rayleigh u V : EReal) := by
  rw [mVal_def, le_sInf_iff]
  constructor
  · intro h u hu; exact h _ ⟨u, hu, rfl⟩
  · rintro h _ ⟨u, hu, rfl⟩; exact h u hu

theorem mVal_ne_top (V : PotentialSpace) : mVal V ≠ ⊤ := by
  have hu : realLineExp 0 1 zero_lt_one ≠ 0 := realLineExp_ne_zero 0 1 zero_lt_one
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (mVal_le_rayleigh V hu)

theorem mVal_lt_top (V : PotentialSpace) : mVal V < ⊤ :=
  (mVal_ne_top V).lt_top

/-- Set of minimizers $M(V) := \{u \in H^1(\mathbb{R}) \setminus \{0\} \mid m(V) = R(u; V)\}$. -/
def minimizersSet (V : PotentialSpace) : Set H1R :=
  {u : H1R | u ≠ 0 ∧ (rayleigh u V : EReal) = mVal V}

@[simp]
theorem mem_minimizersSet_iff {V : PotentialSpace} {u : H1R} :
    u ∈ minimizersSet V ↔ u ≠ 0 ∧ (rayleigh u V : EReal) = mVal V := Iff.rfl

private lemma inv_sq_le_mVal_of_sobolevIneq {V : PotentialSpace} {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ u : H1R, realLineSupNorm u ≤ C * Real.sqrt (energy u V)) :
    (((C ^ 2)⁻¹ : ℝ) : EReal) ≤ mVal V := by
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC_pos
  rw [le_mVal_iff]
  intro u hu
  rw [EReal.coe_le_coe_iff]
  have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
  have hbound := hC u
  have hsqrt_pos : 0 < Real.sqrt (energy u V) := by
    by_contra hle
    rw [not_lt] at hle
    have h0 : Real.sqrt (energy u V) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at hbound
    linarith
  have hE_pos : 0 < energy u V := Real.sqrt_pos.mp hsqrt_pos
  have hsq : (realLineSupNorm u) ^ 2 ≤ C ^ 2 * energy u V := by
    calc (realLineSupNorm u) ^ 2
        ≤ (C * Real.sqrt (energy u V)) ^ 2 :=
          pow_le_pow_left₀ (realLineSupNorm_nonneg u) hbound 2
      _ = C ^ 2 * energy u V := by rw [mul_pow, Real.sq_sqrt hE_pos.le]
  rw [rayleigh_def, le_div_iff₀ (sq_pos_of_pos hsup_pos)]
  calc (C ^ 2)⁻¹ * (realLineSupNorm u) ^ 2
      ≤ (C ^ 2)⁻¹ * (C ^ 2 * energy u V) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hC2_pos.le)
    _ = energy u V := inv_mul_cancel_left₀ hC2_pos.ne' _

private lemma sobolevIneq_of_zero_lt_mVal {V : PotentialSpace} (hm : 0 < mVal V) :
    ∀ u : H1R, realLineSupNorm u ≤ (Real.sqrt (mVal V).toReal)⁻¹ * Real.sqrt (energy u V) := by
  have hm_ne_bot : mVal V ≠ ⊥ := ne_of_gt (bot_lt_of_lt hm)
  have hm_ne_top : mVal V ≠ ⊤ := mVal_ne_top V
  set m₀ : ℝ := (mVal V).toReal
  have hm_coe : (m₀ : EReal) = mVal V := EReal.coe_toReal hm_ne_top hm_ne_bot
  have hm₀_pos : 0 < m₀ := by rwa [← hm_coe, EReal.coe_pos] at hm
  intro u
  by_cases hu : u = 0
  · subst hu; simp only [realLineSupNorm_zero]; positivity
  · have hle : mVal V ≤ (rayleigh u V : EReal) := mVal_le_rayleigh V hu
    rw [← hm_coe, EReal.coe_le_coe_iff, rayleigh_def] at hle
    have hsup_pos : 0 < realLineSupNorm u := (realLineSupNorm_pos_iff u).mpr hu
    have hmul : m₀ * (realLineSupNorm u) ^ 2 ≤ energy u V :=
      (le_div_iff₀ (sq_pos_of_pos hsup_pos)).mp hle
    have hsq : (realLineSupNorm u) ^ 2 ≤ ((Real.sqrt m₀)⁻¹ * Real.sqrt (energy u V)) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hm₀_pos.le,
        Real.sq_sqrt (le_trans (by positivity) hmul), inv_mul_eq_div, le_div_iff₀ hm₀_pos,
        mul_comm]
      exact hmul
    exact (sq_le_sq₀ (realLineSupNorm_nonneg u) (by positivity)).mp hsq

/-- Characterization of the Sobolev-type inequality \eqref{sti}:
$0 < m(V)$ if and only if there exists $C > 0$ such that
$\|u\|_\infty \le C I(u; V)^{1/2}$ for all $u \in H^1(\mathbb{R})$. -/
theorem sobolevIneq_iff_zero_lt_mVal (V : PotentialSpace) :
    0 < mVal V ↔ ∃ C : ℝ, 0 < C ∧ ∀ u : H1R, realLineSupNorm u ≤ C * Real.sqrt (energy u V) := by
  constructor
  · intro hm
    have hm_ne_bot : mVal V ≠ ⊥ := ne_of_gt (bot_lt_of_lt hm)
    have hm_ne_top : mVal V ≠ ⊤ := mVal_ne_top V
    have hm₀_pos : 0 < (mVal V).toReal := by
      rwa [← EReal.coe_toReal hm_ne_top hm_ne_bot, EReal.coe_pos] at hm
    exact ⟨(Real.sqrt (mVal V).toReal)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hm₀_pos),
      sobolevIneq_of_zero_lt_mVal hm⟩
  · rintro ⟨C, hC_pos, hC⟩
    have hm_ge := inv_sq_le_mVal_of_sobolevIneq hC_pos hC
    exact lt_of_lt_of_le (EReal.coe_pos.mpr (inv_pos.mpr (sq_pos_of_pos hC_pos))) hm_ge

/-- When $0 < m(V)$, $C = m(V)^{-1/2}$ is the best constant in the Sobolev-type inequality
\eqref{sti}. -/
theorem sobolevIneq_bestConstant {V : PotentialSpace} (hm : 0 < mVal V) :
    (∀ u : H1R, realLineSupNorm u ≤ (Real.sqrt (mVal V).toReal)⁻¹ * Real.sqrt (energy u V)) ∧
      ∀ C : ℝ, 0 < C → (∀ u : H1R, realLineSupNorm u ≤ C * Real.sqrt (energy u V)) →
        (Real.sqrt (mVal V).toReal)⁻¹ ≤ C := by
  have hm_ne_bot : mVal V ≠ ⊥ := ne_of_gt (bot_lt_of_lt hm)
  have hm_ne_top : mVal V ≠ ⊤ := mVal_ne_top V
  set m₀ : ℝ := (mVal V).toReal
  have hm_coe : (m₀ : EReal) = mVal V := EReal.coe_toReal hm_ne_top hm_ne_bot
  have hm₀_pos : 0 < m₀ := by rwa [← hm_coe, EReal.coe_pos] at hm
  refine ⟨sobolevIneq_of_zero_lt_mVal hm, fun C hC_pos hC ↦ ?_⟩
  have hm_le : (C ^ 2)⁻¹ ≤ m₀ := by
    rw [← EReal.coe_le_coe_iff, hm_coe]
    exact inv_sq_le_mVal_of_sobolevIneq hC_pos hC
  have hsqrt : C⁻¹ ≤ Real.sqrt m₀ := by
    simpa only [Real.sqrt_inv, Real.sqrt_sq hC_pos.le] using Real.sqrt_le_sqrt hm_le
  rwa [inv_le_comm₀ (Real.sqrt_pos.mpr hm₀_pos) hC_pos]

/-- The generalized potential class $L^\infty(\mathbb{R}) + \mathcal{M}_1(\mathbb{R}) \subset X$. -/
def InLInftyPlusSignedMeasure (V : PotentialSpace) : Prop :=
  ∃ (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (V₁ : SignedMeasureBV),
    V = ofLp ⊤ V₀ + ofSignedMeasure V₁

theorem inLInftyPlusSignedMeasure_def (V : PotentialSpace) :
    InLInftyPlusSignedMeasure V ↔
      ∃ (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (V₁ : SignedMeasureBV),
        V = ofLp ⊤ V₀ + ofSignedMeasure V₁ :=
  Iff.rfl

/-- Inclusion $L^p(\mathbb{R}) \subset L^\infty(\mathbb{R}) + \mathcal{M}_1(\mathbb{R})$ for
every $1 \le p \le \infty$. -/
theorem lp_mem_inLInftyPlusSignedMeasure (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (V : Lp ℝ p (volume : Measure ℝ)) :
    InLInftyPlusSignedMeasure (ofLp p V) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact ⟨V, 0, by simp⟩
  · have hp_ge : 1 ≤ p := Fact.out
    have hp_real : 1 ≤ p.toReal := ENNReal.toReal_mono hp_top hp_ge
    let f : ℝ → ℝ := (Lp.aestronglyMeasurable V).mk (V : ℝ → ℝ)
    have hf_meas : Measurable f := (Lp.aestronglyMeasurable V).stronglyMeasurable_mk.measurable
    have hf_ae : (V : ℝ → ℝ) =ᵐ[volume] f := (Lp.aestronglyMeasurable V).ae_eq_mk
    let A : Set ℝ := {x : ℝ | 1 < |f x|}
    have hA_meas : MeasurableSet A := by
      have : A = {x : ℝ | (1 : ℝ) < ‖f x‖} := by simp [A, Real.norm_eq_abs]
      rw [this]
      exact measurableSet_lt measurable_const hf_meas.norm
    let v₀ : ℝ → ℝ := Aᶜ.indicator f
    let v₁ : ℝ → ℝ := A.indicator f
    have hv₀_meas : AEStronglyMeasurable v₀ volume :=
      (hf_meas.indicator hA_meas.compl).aestronglyMeasurable
    have hv₀_bd : ∀ x : ℝ, ‖v₀ x‖ ≤ 1 := fun x ↦ by
      by_cases hx : x ∈ A
      · simp [v₀, hx]
      · have hle : |f x| ≤ 1 := not_lt.mp hx
        simpa [v₀, hx, Real.norm_eq_abs] using hle
    have hv₀_mem : MemLp v₀ ⊤ volume :=
      memLp_top_of_bound hv₀_meas 1 (Eventually.of_forall hv₀_bd)
    have hf_mem : MemLp f p volume := (Lp.memLp V).ae_eq hf_ae
    have hf_rpow_int : Integrable (fun x ↦ |f x| ^ p.toReal) volume := by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp_ge).ne'
      simpa only [Real.norm_eq_abs] using hf_mem.integrable_norm_rpow hp0 hp_top
    have hv₁_int : Integrable v₁ volume := by
      refine hf_rpow_int.mono' (hf_meas.indicator hA_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [v₁]
      by_cases hx : x ∈ A
      · have hgt : 1 < |f x| := hx
        rw [Real.norm_eq_abs, indicator_of_mem hx]
        calc |f x| = |f x| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ |f x| ^ p.toReal := Real.rpow_le_rpow_of_exponent_le hgt.le hp_real
      · rw [Real.norm_eq_abs, indicator_of_notMem hx, _root_.abs_zero]
        positivity
    let V₀ : Lp ℝ ⊤ (volume : Measure ℝ) := hv₀_mem.toLp v₀
    let V₁_lp : Lp ℝ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.mpr hv₁_int).toLp v₁
    refine ⟨V₀, lpOneToSignedMeasure V₁_lp, ?_⟩
    rw [← ofLp_one_eq_ofSignedMeasure V₁_lp]
    apply PotentialSpace.ext
    intro u v
    simp only [PotentialSpace.add_apply, ofLp_apply]
    have h1 := integrable_lp_mul_realLineEval V₀ u v
    have h2 := integrable_lp_mul_realLineEval V₁_lp u v
    rw [← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, hv₀_mem.coeFn_toLp,
      (memLp_one_iff_integrable.mpr hv₁_int).coeFn_toLp] with x hfx hv₀x hv₁x
    rw [hv₀x, hv₁x, hfx, ← add_mul, ← add_mul]
    congr 2
    by_cases hx : x ∈ A <;> simp [v₀, v₁, hx]

/-- Constraint set $K_a := \{u \in H^1(\mathbb{R}) \mid u(a) = \|u\|_\infty = 1\}$ for
$a \in \mathbb{R}$. -/
def constraintSet (a : ℝ) : Set H1R :=
  {u : H1R | realLineEval u a = 1 ∧ realLineSupNorm u = 1}

@[simp]
theorem mem_constraintSet_iff {a : ℝ} {u : H1R} :
    u ∈ constraintSet a ↔ realLineEval u a = 1 ∧ realLineSupNorm u = 1 :=
  Iff.rfl

/-- First-step minimum value $F(a; V) := \inf_{u \in K_a} I(u; V) \in [-\infty, \infty)$. -/
def firstStepMin (a : ℝ) (V : PotentialSpace) : EReal :=
  sInf ((fun u : H1R ↦ (energy u V : EReal)) '' constraintSet a)

theorem firstStepMin_def (a : ℝ) (V : PotentialSpace) :
    firstStepMin a V = sInf ((fun u : H1R ↦ (energy u V : EReal)) '' constraintSet a) := by
  rw [firstStepMin]

theorem firstStepMin_le_energy {a : ℝ} {u : H1R} (hu : u ∈ constraintSet a)
    (V : PotentialSpace) : firstStepMin a V ≤ (energy u V : EReal) :=
  sInf_le ⟨u, hu, rfl⟩

theorem le_firstStepMin_iff {a : ℝ} {V : PotentialSpace} {r : EReal} :
    r ≤ firstStepMin a V ↔ ∀ u ∈ constraintSet a, r ≤ (energy u V : EReal) := by
  rw [firstStepMin_def, le_sInf_iff]
  constructor
  · intro h u hu; exact h _ ⟨u, hu, rfl⟩
  · rintro h _ ⟨u, hu, rfl⟩; exact h u hu

theorem realLineExp_mem_constraintSet (a c : ℝ) (hc : 0 < c) :
    realLineExp a c hc ∈ constraintSet a := by
  refine ⟨?_, realLineSupNorm_realLineExp a c hc⟩
  simp [realLineEval_realLineExp]

theorem firstStepMin_ne_top (a : ℝ) (V : PotentialSpace) : firstStepMin a V ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _)
    (firstStepMin_le_energy (realLineExp_mem_constraintSet a 1 zero_lt_one) V)

/-- Standing condition \eqref{bddV}: bounded positive potential $V_0 \in L^\infty(\mathbb{R})$ with
$0 < \mathrm{ess\,inf}_{\mathbb{R}} V_0$. -/
def IsBoundedPositive (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) : Prop :=
  0 < essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ)

@[simp]
theorem isBoundedPositive_iff {V₀ : Lp ℝ ⊤ (volume : Measure ℝ)} :
    IsBoundedPositive V₀ ↔ 0 < essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) :=
  Iff.rfl

lemma essInf_le_essSup_of_memLp_top (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) :
    essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) ≤ essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ) := by
  have hae_bd : ∀ᵐ x ∂(volume : Measure ℝ), |(V₀ : ℝ → ℝ) x| ≤ ‖V₀‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top V₀] with x hx
    rwa [← Real.norm_eq_abs]
  have hbd_lo : IsBoundedUnder (· ≥ ·) (ae (volume : Measure ℝ)) (V₀ : ℝ → ℝ) :=
    ⟨-‖V₀‖, eventually_map.mpr (hae_bd.mono fun x hx ↦ (abs_le.mp hx).1)⟩
  have hbd_hi : IsBoundedUnder (· ≤ ·) (ae (volume : Measure ℝ)) (V₀ : ℝ → ℝ) :=
    ⟨‖V₀‖, eventually_map.mpr (hae_bd.mono fun x hx ↦ (abs_le.mp hx).2)⟩
  have hlo : ∀ᵐ x ∂(volume : Measure ℝ),
      essInf (V₀ : ℝ → ℝ) (volume : Measure ℝ) ≤ (V₀ : ℝ → ℝ) x :=
    ae_essInf_le hbd_lo
  have hhi : ∀ᵐ x ∂(volume : Measure ℝ),
      (V₀ : ℝ → ℝ) x ≤ essSup (V₀ : ℝ → ℝ) (volume : Measure ℝ) :=
    ae_le_essSup hbd_hi
  obtain ⟨x, hx1, hx2⟩ := (hlo.and hhi).exists
  exact hx1.trans hx2

/-- Standing condition \eqref{V01}: $V = V_0 + V_1$ with bounded positive
$V_0 \in L^\infty(\mathbb{R})$ and $V_1 \in \mathcal{M}_1(\mathbb{R})$. -/
def IsSplitPotential (V : PotentialSpace) : Prop :=
  ∃ (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (V₁ : SignedMeasureBV),
    IsBoundedPositive V₀ ∧ V = ofLp ⊤ V₀ + ofSignedMeasure V₁

@[simp]
theorem isSplitPotential_iff {V : PotentialSpace} :
    IsSplitPotential V ↔
      ∃ (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (V₁ : SignedMeasureBV),
        IsBoundedPositive V₀ ∧ V = ofLp ⊤ V₀ + ofSignedMeasure V₁ :=
  Iff.rfl

end Papers.arxiv_2405_00730
