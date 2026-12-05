module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyue Zheng, Mingyao Cui, Zidong Wu,
   Linglong Dai, "Near-Field Wideband Beam Training Based on Distance-Dependent Beam Split",
   arXiv:2406.07989 (v1), https://arxiv.org/abs/2406.07989. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07989.Defs
public import Papers.arxiv_2406_07989.BeamSplit
public import Papers.arxiv_2406_07989.FresnelTaylor
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Positivity

/-!
# Multi-Pilot On-Grid Search, Off-Grid Beam Training, and Achievable Rate

This module formalizes the multi-pilot on-grid beam training search (Section III-B3), the
auxiliary beam pair-assisted and matched-filter off-grid estimation algorithms (Section IV-A2 and
Section IV-B), and the wideband OFDM achievable average rate and Perfect-CSI upper bound
(Section V-B) from `rainbow.tex` (`arXiv:2406.07989v1`), verified
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07989.pilotSubcarrierGain`,
  `Papers.arxiv_2406_07989.pilotSubcarrierGain_mem_Icc`,
  `Papers.arxiv_2406_07989.pilotSubcarrierGain_eq_hadamard_norm`,
  `Papers.arxiv_2406_07989.pilotSubcarrierGain_at_focus_eq_one`,
  `Papers.arxiv_2406_07989.multiPilotGainVec`,
  `Papers.arxiv_2406_07989.onGridEstimate`:
  per-pilot/per-subcarrier array gain, Hadamard beamformer norm identity, unit peak at focused
  locations, stacked `M × K` array-gain vector in `EuclideanSpace ℝ (Fin M × Fin K)`, and on-grid
  focused coordinate recovery.
* `Papers.arxiv_2406_07989.selectAuxNeighbor`,
  `Papers.arxiv_2406_07989.gain_selectAuxNeighbor_eq_max`,
  `Papers.arxiv_2406_07989.onGainEllipse`,
  `Papers.arxiv_2406_07989.auxEllipseSystem`,
  `Papers.arxiv_2406_07989.auxEllipse_radical_axis`,
  `Papers.arxiv_2406_07989.auxEllipse_reflection_dichotomy`,
  `Papers.arxiv_2406_07989.auxEllipse_unique_on_open_halfplane`:
  auxiliary neighbor subcarrier selection, equal-amplitude gain ellipses, radical-axis linear
  reduction, reflection dichotomy across the inter-focus line, and half-plane uniqueness.
* `Papers.arxiv_2406_07989.auxEllipseResidual`,
  `Papers.arxiv_2406_07989.auxJacobianDet`,
  `Papers.arxiv_2406_07989.auxNewtonStep`,
  `Papers.arxiv_2406_07989.auxNewtonStep_sub_root_mul_det`,
  `Papers.arxiv_2406_07989.norm_auxNewtonStep_sub_le`:
  explicit 2D Newton step for the auxiliary beam-pair ellipse system, exact algebraic quadratic
  error identity, and explicit `O(‖p - pStar‖²)` quadratic convergence bound.
* `Papers.arxiv_2406_07989.matchedFilterScore`,
  `Papers.arxiv_2406_07989.matchedFilterScore_le_self_of_norm_le`,
  `Papers.arxiv_2406_07989.matchedFilterScore_eq_self_iff_of_norm_eq`,
  `Papers.arxiv_2406_07989.normalizedMatchedFilterScore`,
  `Papers.arxiv_2406_07989.normalizedMatchedFilterScore_le_norm`,
  `Papers.arxiv_2406_07989.normalizedMatchedFilterScore_smul_self`:
  inner-product and scale-invariant normalized matched-filter similarity scores and Cauchy–Schwarz
  optimality.
* `Papers.arxiv_2406_07989.achievableRate`,
  `Papers.arxiv_2406_07989.perfectCSIRate`,
  `Papers.arxiv_2406_07989.achievableRate_losChannel`,
  `Papers.arxiv_2406_07989.achievableRate_nonneg`,
  `Papers.arxiv_2406_07989.achievableRate_le_perfectCSIRate`,
  `Papers.arxiv_2406_07989.achievableRate_matched_eq_perfectCSIRate`:
  wideband OFDM achievable spectral efficiency, LoS channel reduction, Perfect-CSI upper bound,
  and tightness under unit-norm matched-filter beamforming.

## Source correspondence

* `rainbow.tex` (`arXiv:2406.07989v1`):
  - Section III-B3 (`rainbow.tex:706–715`, Eq. (31)): `pilotSubcarrierGain`, `multiPilotGainVec`,
    `onGridEstimate`, `exists_max_multiPilotGainVec`.
  - Section IV-A2 (`rainbow.tex:831–845`, Eq. (34)): `selectAuxNeighbor`, `onGainEllipse`,
    `auxEllipseSystem`, `auxEllipse_radical_axis`, `auxEllipse_reflection_dichotomy`,
    `auxEllipse_unique_on_open_halfplane`, `auxEllipseResidual`, `auxJacobianDet`,
    `auxNewtonStep`, `auxNewtonStep_sub_root_mul_det`, `norm_auxNewtonStep_sub_le`.
  - Section IV-B (`rainbow.tex:847–876`, Eqs. (35)–(37)): `pilotSubcarrierGain_eq_hadamard_norm`,
    `matchedFilterScore`, `matchedFilterScore_eq_sum`, `matchedFilterScore_le_self_of_norm_le`,
    `normalizedMatchedFilterScore`, `normalizedMatchedFilterScore_le_norm`,
    `normalizedMatchedFilterScore_smul_self`.
  - Section V-B (`rainbow.tex:928–966`, Eq. (33)): `achievableRate`, `perfectCSIRate`,
    `achievableRate_losChannel`, `achievableRate_nonneg`, `achievableRate_le_perfectCSIRate`,
    `achievableRate_matched_eq_perfectCSIRate`.

## Formalization Notes

* In `rainbow.tex:838–840` (Eq. (34)), a single curvature pair `(σ₁, σ₂)` is written for both
  subcarriers `f_a` and `f_b`, whereas in `rainbow.tex:823–824` both `σ₁` and `σ₂` scale with
  `f²`. Both the general frequency-dependent system (`auxEllipseSystem`, `auxEllipseResidual`,
  `auxJacobianDet`, `auxNewtonStep`) and the congruent neighbor-subcarrier reduction
  (`σ₁a = σ₁b = σ₁`, `σ₂a = σ₂b = σ₂` in `auxEllipse_radical_axis` and
  `auxEllipse_reflection_dichotomy`) are formalized below.
* In `rainbow.tex:871` (Eq. (37)), the unnormalized inner product `r_{l,s} = g^T g_{l,s}` favors
  templates with larger `ℓ₂` norm unless norms are controlled; both bounded-norm optimality of
  `matchedFilterScore` and scale-invariant Cauchy–Schwarz optimality of
  `normalizedMatchedFilterScore` are formalized.
* In `rainbow.tex:931–932` (Eq. (33)), `‖h_m^T w_m‖²` denotes the squared modulus of the scalar
  combiner output (modeled via `inner ℂ (h m) (w m)` on `EuclideanSpace ℂ` so unit-norm conjugate
  beamforming achieves `‖h m‖²`), and `rainbow.tex:932` writes `b_m(θ_0, r_0)` for the unit-norm
  LoS array response `sphericalArrayResponse` from `rainbow.tex:187, 199`.
-/

public section

noncomputable section

open Complex Real Finset

namespace Papers.arxiv_2406_07989

/-! ### Multi-Pilot On-Grid Beam Training -/

/-- Array gain at frequency `f` under time-delay parameters `(θt, αt)` and phase-shifter
parameters `(θp, αp)` for a user at angle-ring coordinates `(θ, α)`. -/
def pilotSubcarrierGain (N : ℕ) (c fc f θt θp αt αp θ α : ℝ) : ℝ :=
  arrayGain N (antennaSpacing c fc)
    (wavenumber c f * θ - wavenumber c f * θt - wavenumber c fc * θp)
    (wavenumber c f * α - wavenumber c f * αt - wavenumber c fc * αp)

/-- Definitional equality for `pilotSubcarrierGain`. -/
theorem pilotSubcarrierGain_def (N : ℕ) (c fc f θt θp αt αp θ α : ℝ) :
    pilotSubcarrierGain N c fc f θt θp αt αp θ α =
      arrayGain N (antennaSpacing c fc)
        (wavenumber c f * θ - wavenumber c f * θt - wavenumber c fc * θp)
        (wavenumber c f * α - wavenumber c f * αt - wavenumber c fc * αp) := by rfl

/-- Every per-pilot subcarrier array gain lies in `[0, 1]`. -/
theorem pilotSubcarrierGain_mem_Icc (N : ℕ) (c fc f θt θp αt αp θ α : ℝ) :
    pilotSubcarrierGain N c fc f θt θp αt αp θ α ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pilotSubcarrierGain_def]
  exact ⟨arrayGain_nonneg _ _ _ _, arrayGain_le_one _ _ _ _⟩

/-- `pilotSubcarrierGain` equals the modulus of the TD-PS Hadamard combiner applied to the
Fresnel near-field array response vector. -/
theorem pilotSubcarrierGain_eq_hadamard_norm (N : ℕ) (c fc f θt θp αt αp θ α : ℝ) :
    pilotSubcarrierGain N c fc f θt θp αt αp θ α =
      ‖(Matrix.transpose (Matrix.hadamard
          (toColVector (tdBeamformer N (antennaSpacing c fc) (wavenumber c f) θt αt))
          (toColVector (psPhaseShift N (antennaSpacing c fc) (wavenumber c fc) θp αp))) *
        toColVector (fresnelArrayResponse N (antennaSpacing c fc) (wavenumber c f) θ α)) 0 0‖ := by
  rw [pilotSubcarrierGain_def, norm_tdpsTranspose_fresnelArrayResponse]

/-- At the focused angle-ring location `(tdpsFocusAngle, tdpsFocusRing)`, `pilotSubcarrierGain`
attains its unit global maximum `1`. -/
theorem pilotSubcarrierGain_at_focus_eq_one (N : ℕ) {c fc f : ℝ} (θt θp αt αp : ℝ) (p q : ℤ)
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hf : f ≠ 0) :
    pilotSubcarrierGain N c fc f θt θp αt αp
      (tdpsFocusAngle fc f θt θp p)
      (tdpsFocusRing fc f (antennaSpacing c fc) αt αp q) = 1 := by
  rw [pilotSubcarrierGain_def]
  exact arrayGain_at_tdpsFocus_eq_one N p q hc hfc hf

/-- Stacked `M × K` array-gain vector across `M` OFDM subcarriers and `K` sequential pilots in
`EuclideanSpace ℝ (Fin M × Fin K)`. -/
def multiPilotGainVec (N M K : ℕ) (c fc B : ℝ) (θtSeq : Fin K → ℝ) (θp αt αp θ α : ℝ) :
    EuclideanSpace ℝ (Fin M × Fin K) :=
  (WithLp.equiv 2 (Fin M × Fin K → ℝ)).symm fun mk ↦
    pilotSubcarrierGain N c fc (subcarrierFreq fc B M mk.1.1) (θtSeq mk.2) θp αt αp θ α

/-- Definitional equality for `multiPilotGainVec`. -/
theorem multiPilotGainVec_def (N M K : ℕ) (c fc B : ℝ) (θtSeq : Fin K → ℝ) (θp αt αp θ α : ℝ) :
    multiPilotGainVec N M K c fc B θtSeq θp αt αp θ α =
      (WithLp.equiv 2 (Fin M × Fin K → ℝ)).symm fun mk ↦
        pilotSubcarrierGain N c fc (subcarrierFreq fc B M mk.1.1) (θtSeq mk.2) θp αt αp θ α := by
  rfl

/-- Coordinate evaluation of `multiPilotGainVec` at subcarrier-pilot pair `mk`. -/
@[simp, grind =] theorem multiPilotGainVec_apply (N M K : ℕ) (c fc B : ℝ)
    (θtSeq : Fin K → ℝ) (θp αt αp θ α : ℝ) (mk : Fin M × Fin K) :
    multiPilotGainVec N M K c fc B θtSeq θp αt αp θ α mk =
      pilotSubcarrierGain N c fc (subcarrierFreq fc B M mk.1.1) (θtSeq mk.2) θp αt αp θ α := by
  rfl

/-- On-grid focused physical angle-ring estimate `(θ̂, α̂)` associated with selected
subcarrier-pilot index `mk : Fin M × Fin K` and integer wrap indices `(p, q)`. -/
def onGridEstimate {M K : ℕ} (c fc B : ℝ) (θtSeq : Fin K → ℝ) (θp αt αp : ℝ)
    (mk : Fin M × Fin K) (p q : ℤ) : ℝ × ℝ :=
  let f := subcarrierFreq fc B M mk.1.1
  (tdpsFocusAngle fc f (θtSeq mk.2) θp p,
    tdpsFocusRing fc f (antennaSpacing c fc) αt αp q)

/-- Definitional equality for `onGridEstimate`. -/
theorem onGridEstimate_def {M K : ℕ} (c fc B : ℝ) (θtSeq : Fin K → ℝ) (θp αt αp : ℝ)
    (mk : Fin M × Fin K) (p q : ℤ) :
    onGridEstimate c fc B θtSeq θp αt αp mk p q =
      (tdpsFocusAngle fc (subcarrierFreq fc B M mk.1.1) (θtSeq mk.2) θp p,
        tdpsFocusRing fc (subcarrierFreq fc B M mk.1.1) (antennaSpacing c fc) αt αp q) := by
  rfl

/-- Existence of a strongest subcarrier-pilot index maximizing `multiPilotGainVec` when `0 < M`
and `0 < K`. -/
theorem exists_max_multiPilotGainVec (N : ℕ) {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (c fc B : ℝ) (θtSeq : Fin K → ℝ) (θp αt αp θ α : ℝ) :
    ∃ mkHat : Fin M × Fin K, ∀ mk : Fin M × Fin K,
      multiPilotGainVec N M K c fc B θtSeq θp αt αp θ α mk ≤
        multiPilotGainVec N M K c fc B θtSeq θp αt αp θ α mkHat := by
  have hne : (Finset.univ : Finset (Fin M × Fin K)).Nonempty :=
    ⟨(⟨0, hM⟩, ⟨0, hK⟩), Finset.mem_univ _⟩
  obtain ⟨mkHat, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun mk ↦ multiPilotGainVec N M K c fc B θtSeq θp αt αp θ α mk) hne
  exact ⟨mkHat, fun mk ↦ hmax mk (Finset.mem_univ mk)⟩

/-- If a user lies at the focused location `onGridEstimate` of `mk₀`, then `multiPilotGainVec`
attains its global maximum `1` at `mk₀` (and hence at any maximizing index `mkHat`). -/
theorem multiPilotGainVec_at_onGridEstimate_eq_one (N : ℕ) {M K : ℕ} {c fc B : ℝ}
    (θtSeq : Fin K → ℝ) (θp αt αp : ℝ) (mk₀ : Fin M × Fin K) (p q : ℤ)
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hf : subcarrierFreq fc B M mk₀.1.1 ≠ 0) :
    let loc := onGridEstimate c fc B θtSeq θp αt αp mk₀ p q
    multiPilotGainVec N M K c fc B θtSeq θp αt αp loc.1 loc.2 mk₀ = 1 := by
  dsimp only
  rw [onGridEstimate_def, multiPilotGainVec_apply]
  exact pilotSubcarrierGain_at_focus_eq_one N (θtSeq mk₀.2) θp αt αp p q hc hfc hf

/-! ### Auxiliary Beam Pair-Assisted Method: Ellipse Intersection and Half-Plane Uniqueness -/

/-- Auxiliary subcarrier selector choosing whichever immediate neighbor `a - 1` or `a + 1` of
peak interior subcarrier `a : Fin M` has larger received array gain. -/
def selectAuxNeighbor {M : ℕ} (g : Fin M → ℝ) (a : Fin M)
    (ha0 : 0 < a.1) (ha1 : a.1 + 1 < M) : Fin M :=
  if g ⟨a.1 - 1, by omega⟩ ≤ g ⟨a.1 + 1, ha1⟩ then ⟨a.1 + 1, ha1⟩ else ⟨a.1 - 1, by omega⟩

/-- Definitional equality for `selectAuxNeighbor`. -/
theorem selectAuxNeighbor_def {M : ℕ} (g : Fin M → ℝ) (a : Fin M)
    (ha0 : 0 < a.1) (ha1 : a.1 + 1 < M) :
    selectAuxNeighbor g a ha0 ha1 =
      if g ⟨a.1 - 1, by omega⟩ ≤ g ⟨a.1 + 1, ha1⟩ then
        ⟨a.1 + 1, ha1⟩
      else
        ⟨a.1 - 1, by omega⟩ := by rfl

/-- The selected auxiliary neighbor achieves the maximum gain among `a - 1` and `a + 1`. -/
theorem gain_selectAuxNeighbor_eq_max {M : ℕ} (g : Fin M → ℝ) (a : Fin M)
    (ha0 : 0 < a.1) (ha1 : a.1 + 1 < M) :
    g (selectAuxNeighbor g a ha0 ha1) =
      max (g ⟨a.1 - 1, by omega⟩) (g ⟨a.1 + 1, ha1⟩) := by
  rw [selectAuxNeighbor_def]
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

/-- The selected auxiliary neighbor index is strictly distinct from the primary peak index `a`. -/
theorem selectAuxNeighbor_ne_self {M : ℕ} (g : Fin M → ℝ) (a : Fin M)
    (ha0 : 0 < a.1) (ha1 : a.1 + 1 < M) :
    selectAuxNeighbor g a ha0 ha1 ≠ a := by
  rw [selectAuxNeighbor_def]
  split_ifs <;> intro heq <;> exact absurd (congrArg Fin.val heq) (by dsimp; omega)

/-- Equal-amplitude quadratic array-gain contour around focused location `(θ₀, α₀)` at gain level
`G` with principal curvatures `(σ₁, σ₂)`. -/
def onGainEllipse (σ₁ σ₂ θ₀ α₀ G θ α : ℝ) : Prop :=
  σ₁ * (θ₀ - θ) ^ 2 + σ₂ * (α₀ - α) ^ 2 = 1 - G

/-- Characterization of `onGainEllipse`. -/
@[simp, grind =] theorem onGainEllipse_iff (σ₁ σ₂ θ₀ α₀ G θ α : ℝ) :
    onGainEllipse σ₁ σ₂ θ₀ α₀ G θ α ↔
      σ₁ * (θ₀ - θ) ^ 2 + σ₂ * (α₀ - α) ^ 2 = 1 - G := Iff.rfl

/-- Coupled equal-amplitude ellipse system for primary beam `(θa, αa, Ga)` and auxiliary neighbor
beam `(θb, αb, Gb)`. -/
def auxEllipseSystem (σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb θ α : ℝ) : Prop :=
  onGainEllipse σ₁a σ₂a θa αa Ga θ α ∧ onGainEllipse σ₁b σ₂b θb αb Gb θ α

/-- Unexpanded conjunction form of `auxEllipseSystem`. -/
theorem auxEllipseSystem_def (σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb θ α : ℝ) :
    auxEllipseSystem σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb θ α ↔
      onGainEllipse σ₁a σ₂a θa αa Ga θ α ∧ onGainEllipse σ₁b σ₂b θb αb Gb θ α := Iff.rfl

/-- Characterization of `auxEllipseSystem` in `simp`-normal expanded equation form. -/
@[simp, grind =] theorem auxEllipseSystem_iff
    (σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb θ α : ℝ) :
    auxEllipseSystem σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb θ α ↔
      σ₁a * (θa - θ) ^ 2 + σ₂a * (αa - α) ^ 2 = 1 - Ga ∧
        σ₁b * (θb - θ) ^ 2 + σ₂b * (αb - α) ^ 2 = 1 - Gb := Iff.rfl

/-- Radical-axis linear reduction for congruent neighbor ellipses: subtracting the two quadratic
ellipse equations cancels `θ²` and `α²`, confining every intersection point to a line. -/
theorem auxEllipse_radical_axis {σ₁ σ₂ θa αa Ga θb αb Gb θ α : ℝ}
    (h : auxEllipseSystem σ₁ σ₂ θa αa Ga σ₁ σ₂ θb αb Gb θ α) :
    2 * σ₁ * (θb - θa) * θ + 2 * σ₂ * (αb - αa) * α =
      (Gb - Ga) + σ₁ * (θb ^ 2 - θa ^ 2) + σ₂ * (αb ^ 2 - αa ^ 2) := by
  rw [auxEllipseSystem_iff] at h
  linear_combination h.1 - h.2

private lemma weighted_sq_eq_zero_iff {σ₁ σ₂ x y : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    σ₁ * x ^ 2 + σ₂ * y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hx2 : σ₁ * x ^ 2 = 0 :=
      le_antisymm (by linarith [mul_nonneg hσ₂.le (sq_nonneg y)])
        (mul_nonneg hσ₁.le (sq_nonneg x))
    have hy2 : σ₂ * y ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp hx2).resolve_left hσ₁.ne'),
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hy2).resolve_left hσ₂.ne')⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Reflection dichotomy for two congruent positive-definite gain ellipses with distinct centers:
any two intersection points `(θ₁, α₁)` and `(θ₂, α₂)` either have opposite signed cross-products
relative to the inter-focus vector `(θb - θa, αb - αa)` or coincide. -/
theorem auxEllipse_reflection_dichotomy {σ₁ σ₂ θa αa Ga θb αb Gb θ₁ α₁ θ₂ α₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hab : (θa, αa) ≠ (θb, αb))
    (h₁ : auxEllipseSystem σ₁ σ₂ θa αa Ga σ₁ σ₂ θb αb Gb θ₁ α₁)
    (h₂ : auxEllipseSystem σ₁ σ₂ θa αa Ga σ₁ σ₂ θb αb Gb θ₂ α₂) :
    (θ₂ - θa) * (αb - αa) - (θb - θa) * (α₂ - αa) =
        -((θ₁ - θa) * (αb - αa) - (θb - θa) * (α₁ - αa)) ∨
      (θ₁, α₁) = (θ₂, α₂) := by
  have hr₁ := auxEllipse_radical_axis h₁
  have hr₂ := auxEllipse_radical_axis h₂
  rw [auxEllipseSystem_iff] at h₁ h₂
  set u₁ : ℝ := θb - θa
  set u₂ : ℝ := αb - αa
  set v₁x : ℝ := θ₁ - θa
  set v₁y : ℝ := α₁ - αa
  set v₂x : ℝ := θ₂ - θa
  set v₂y : ℝ := α₂ - αa
  have hnorm : σ₁ * v₁x ^ 2 + σ₂ * v₁y ^ 2 = σ₁ * v₂x ^ 2 + σ₂ * v₂y ^ 2 := by
    dsimp only [v₁x, v₁y, v₂x, v₂y]
    linear_combination h₁.1 - h₂.1
  have hdot : σ₁ * u₁ * v₁x + σ₂ * u₂ * v₁y = σ₁ * u₁ * v₂x + σ₂ * u₂ * v₂y := by
    dsimp only [u₁, u₂, v₁x, v₁y, v₂x, v₂y]
    linear_combination (hr₁ - hr₂) / 2
  have hlagrange : ∀ x y : ℝ,
      (σ₁ * u₁ ^ 2 + σ₂ * u₂ ^ 2) * (σ₁ * x ^ 2 + σ₂ * y ^ 2) -
          (σ₁ * u₁ * x + σ₂ * u₂ * y) ^ 2 =
        σ₁ * σ₂ * (x * u₂ - u₁ * y) ^ 2 := fun x y ↦ by ring
  have hcross_sq : (v₂x * u₂ - u₁ * v₂y) ^ 2 = (v₁x * u₂ - u₁ * v₁y) ^ 2 := by
    have hprod : σ₁ * σ₂ * (v₂x * u₂ - u₁ * v₂y) ^ 2 =
        σ₁ * σ₂ * (v₁x * u₂ - u₁ * v₁y) ^ 2 := by
      rw [← hlagrange v₂x v₂y, ← hlagrange v₁x v₁y, hnorm, hdot]
    exact mul_left_cancel₀ (mul_pos hσ₁ hσ₂).ne' hprod
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq with hsame | hneg
  · right
    set wx : ℝ := θ₁ - θ₂
    set wy : ℝ := α₁ - α₂
    have hw_dot : σ₁ * u₁ * wx + σ₂ * u₂ * wy = 0 := by
      dsimp only [wx, wy]
      dsimp only [v₁x, v₁y, v₂x, v₂y] at hdot
      linear_combination hdot
    have hw_cross : wx * u₂ - u₁ * wy = 0 := by
      dsimp only [wx, wy]
      dsimp only [v₁x, v₁y, v₂x, v₂y] at hsame
      linear_combination -hsame
    have hu_ne : σ₁ * u₁ ^ 2 + σ₂ * u₂ ^ 2 ≠ 0 := by
      intro hu0
      obtain ⟨hu₁0, hu₂0⟩ := (weighted_sq_eq_zero_iff hσ₁ hσ₂).mp hu0
      exact hab (Prod.ext (by dsimp only [u₁] at hu₁0; linarith)
        (by dsimp only [u₂] at hu₂0; linarith))
    have hw_prod : (σ₁ * u₁ ^ 2 + σ₂ * u₂ ^ 2) * (σ₁ * wx ^ 2 + σ₂ * wy ^ 2) = 0 := by
      have hl := hlagrange wx wy
      rw [hw_dot, hw_cross] at hl
      linarith
    have hw_norm : σ₁ * wx ^ 2 + σ₂ * wy ^ 2 = 0 :=
      (mul_eq_zero.mp hw_prod).resolve_left hu_ne
    obtain ⟨hwx0, hwy0⟩ := (weighted_sq_eq_zero_iff hσ₁ hσ₂).mp hw_norm
    exact Prod.ext (by dsimp only [wx] at hwx0; linarith)
      (by dsimp only [wy] at hwy0; linarith)
  · left
    exact hneg

/-- Uniqueness of the congruent auxiliary-ellipse intersection on either open half-plane bounded
by the line through `(θa, αa)` and `(θb, αb)`. -/
theorem auxEllipse_unique_on_open_halfplane {σ₁ σ₂ θa αa Ga θb αb Gb θ₁ α₁ θ₂ α₂ : ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hab : (θa, αa) ≠ (θb, αb))
    (h₁ : auxEllipseSystem σ₁ σ₂ θa αa Ga σ₁ σ₂ θb αb Gb θ₁ α₁)
    (h₂ : auxEllipseSystem σ₁ σ₂ θa αa Ga σ₁ σ₂ θb αb Gb θ₂ α₂)
    (hp₁ : 0 < (θ₁ - θa) * (αb - αa) - (θb - θa) * (α₁ - αa))
    (hp₂ : 0 < (θ₂ - θa) * (αb - αa) - (θb - θa) * (α₂ - αa)) :
    (θ₁, α₁) = (θ₂, α₂) := by
  rcases auxEllipse_reflection_dichotomy hσ₁ hσ₂ hab h₁ h₂ with hneg | heq
  · linarith
  · exact heq

/-! ### 2D Newton Iteration and Explicit Quadratic Convergence -/

/-- Nonlinear residual map `F(θ, α) ∈ ℝ × ℝ` whose zero locus is `auxEllipseSystem`. -/
def auxEllipseResidual (σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (σ₁a * (θa - p.1) ^ 2 + σ₂a * (αa - p.2) ^ 2 - (1 - Ga),
    σ₁b * (θb - p.1) ^ 2 + σ₂b * (αb - p.2) ^ 2 - (1 - Gb))

/-- Definitional equality for `auxEllipseResidual`. -/
theorem auxEllipseResidual_def (σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb : ℝ) (p : ℝ × ℝ) :
    auxEllipseResidual σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p =
      (σ₁a * (θa - p.1) ^ 2 + σ₂a * (αa - p.2) ^ 2 - (1 - Ga),
        σ₁b * (θb - p.1) ^ 2 + σ₂b * (αb - p.2) ^ 2 - (1 - Gb)) := by rfl

/-- `auxEllipseResidual` vanishes at `p` if and only if `p` satisfies `auxEllipseSystem`. -/
theorem auxEllipseResidual_eq_zero_iff
    (σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb : ℝ) (p : ℝ × ℝ) :
    auxEllipseResidual σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p = (0, 0) ↔
      auxEllipseSystem σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p.1 p.2 := by
  rw [auxEllipseResidual_def, Prod.mk.injEq, sub_eq_zero, sub_eq_zero, auxEllipseSystem_iff]

/-- Determinant of the `2 × 2` Jacobian matrix of `auxEllipseResidual` at `p = (θ, α)`. -/
def auxJacobianDet (σ₁a σ₂a θa αa σ₁b σ₂b θb αb : ℝ) (p : ℝ × ℝ) : ℝ :=
  4 * (σ₁a * σ₂b * (p.1 - θa) * (p.2 - αb) - σ₁b * σ₂a * (p.1 - θb) * (p.2 - αa))

/-- Definitional equality for `auxJacobianDet`. -/
theorem auxJacobianDet_def (σ₁a σ₂a θa αa σ₁b σ₂b θb αb : ℝ) (p : ℝ × ℝ) :
    auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p =
      4 * (σ₁a * σ₂b * (p.1 - θa) * (p.2 - αb) - σ₁b * σ₂a * (p.1 - θb) * (p.2 - αa)) := by rfl

/-- Factorization of `auxJacobianDet` in the congruent-curvature regime `σ₁a = σ₁b = σ₁`,
`σ₂a = σ₂b = σ₂`. -/
theorem auxJacobianDet_congruent (σ₁ σ₂ θa αa θb αb : ℝ) (p : ℝ × ℝ) :
    auxJacobianDet σ₁ σ₂ θa αa σ₁ σ₂ θb αb p =
      4 * σ₁ * σ₂ * ((p.1 - θa) * (p.2 - αb) - (p.1 - θb) * (p.2 - αa)) := by
  rw [auxJacobianDet_def]
  ring

/-- Non-vanishing of the congruent Jacobian determinant strictly off the line joining the two
beam centers `(θa, αa)` and `(θb, αb)`. -/
theorem auxJacobianDet_congruent_ne_zero {σ₁ σ₂ θa αa θb αb : ℝ} {p : ℝ × ℝ}
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hcross : (p.1 - θa) * (αb - αa) - (θb - θa) * (p.2 - αa) ≠ 0) :
    auxJacobianDet σ₁ σ₂ θa αa σ₁ σ₂ θb αb p ≠ 0 := by
  rw [auxJacobianDet_congruent]
  have hrel : (p.1 - θa) * (p.2 - αb) - (p.1 - θb) * (p.2 - αa) =
      -((p.1 - θa) * (αb - αa) - (θb - θa) * (p.2 - αa)) := by ring
  rw [hrel]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ₁.ne') hσ₂.ne')
    (neg_ne_zero.mpr hcross)

/-- Explicit 2D Newton iteration step `p - J(p)⁻¹ F(p)` for solving `auxEllipseResidual = 0` via
Cramer's rule. -/
def auxNewtonStep (σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let r := auxEllipseResidual σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p
  let det := auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p
  (p.1 - (2 * σ₂b * (p.2 - αb) * r.1 - 2 * σ₂a * (p.2 - αa) * r.2) / det,
    p.2 - (-2 * σ₁b * (p.1 - θb) * r.1 + 2 * σ₁a * (p.1 - θa) * r.2) / det)

/-- Definitional equality for `auxNewtonStep`. -/
theorem auxNewtonStep_def (σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb : ℝ) (p : ℝ × ℝ) :
    auxNewtonStep σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p =
      let r := auxEllipseResidual σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p
      let det := auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p
      (p.1 - (2 * σ₂b * (p.2 - αb) * r.1 - 2 * σ₂a * (p.2 - αa) * r.2) / det,
        p.2 - (-2 * σ₁b * (p.1 - θb) * r.1 + 2 * σ₁a * (p.1 - θa) * r.2) / det) := by rfl

/-- Exact algebraic quadratic error identity for a 2D Newton step on `auxEllipseResidual`: for
any root `pStar` and any iterate `p` with nonzero Jacobian determinant `det`, `det • (p⁺ - pStar)`
is a pure homogeneous quadratic form in `p - pStar`. -/
theorem auxNewtonStep_sub_root_mul_det
    {σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb : ℝ} {p pStar : ℝ × ℝ}
    (hroot : auxEllipseResidual σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb pStar = (0, 0))
    (hdet : auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p ≠ 0) :
    let det := auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p
    let qa := σ₁a * (p.1 - pStar.1) ^ 2 + σ₂a * (p.2 - pStar.2) ^ 2
    let qb := σ₁b * (p.1 - pStar.1) ^ 2 + σ₂b * (p.2 - pStar.2) ^ 2
    det • (auxNewtonStep σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p - pStar) =
      (2 * σ₂b * (p.2 - αb) * qa - 2 * σ₂a * (p.2 - αa) * qb,
        -2 * σ₁b * (p.1 - θb) * qa + 2 * σ₁a * (p.1 - θa) * qb) := by
  dsimp only
  rw [auxEllipseResidual_eq_zero_iff, auxEllipseSystem_iff] at hroot
  obtain ⟨ha, hb⟩ := hroot
  have hcancel : ∀ a num b : ℝ,
      auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p *
          (a - num / auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p - b) =
        auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p * (a - b) - num := fun a num b ↦ by
    calc auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p *
            (a - num / auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p - b)
        = auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p * (a - b) -
            auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p *
              (num / auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p) := by ring
      _ = auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p * (a - b) - num := by
            rw [mul_div_cancel₀ _ hdet]
  rw [auxNewtonStep_def, auxEllipseResidual_def]
  ext
  · simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    rw [hcancel, auxJacobianDet_def, ← ha, ← hb]
    ring
  · simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    rw [hcancel, auxJacobianDet_def, ← ha, ← hb]
    ring

/-- Explicit quadratic error bound for `auxNewtonStep`: whenever `0 < δ ≤ |auxJacobianDet ... p|`,
the post-step error `‖auxNewtonStep ... p - pStar‖` is bounded by an explicit multiple of
`‖p - pStar‖ ^ 2 / δ`. -/
theorem norm_auxNewtonStep_sub_le
    {σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb δ : ℝ} {p pStar : ℝ × ℝ}
    (hroot : auxEllipseResidual σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb pStar = (0, 0))
    (hδ : 0 < δ) (hdet : δ ≤ |auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p|) :
    ‖auxNewtonStep σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p - pStar‖ ≤
      (4 * max (|σ₁a| + |σ₂a|) (|σ₁b| + |σ₂b|) *
        max (|σ₂b * (p.2 - αb)| + |σ₂a * (p.2 - αa)|)
          (|σ₁b * (p.1 - θb)| + |σ₁a * (p.1 - θa)|) / δ) *
        ‖p - pStar‖ ^ 2 := by
  set det := auxJacobianDet σ₁a σ₂a θa αa σ₁b σ₂b θb αb p
  have hdet_ne : det ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hdet)
  have hid := auxNewtonStep_sub_root_mul_det hroot hdet_ne
  dsimp only at hid
  set qa := σ₁a * (p.1 - pStar.1) ^ 2 + σ₂a * (p.2 - pStar.2) ^ 2
  set qb := σ₁b * (p.1 - pStar.1) ^ 2 + σ₂b * (p.2 - pStar.2) ^ 2
  set Mσ := max (|σ₁a| + |σ₂a|) (|σ₁b| + |σ₂b|)
  set MJ := max (|σ₂b * (p.2 - αb)| + |σ₂a * (p.2 - αa)|)
    (|σ₁b * (p.1 - θb)| + |σ₁a * (p.1 - θa)|)
  have hMσ_nn : 0 ≤ Mσ := le_trans (by positivity) (le_max_left _ _)
  have hMJ_nn : 0 ≤ MJ := le_trans (by positivity) (le_max_left _ _)
  have hdx_sq : (p.1 - pStar.1) ^ 2 ≤ ‖p - pStar‖ ^ 2 := by
    have h1 : |p.1 - pStar.1| ≤ ‖p - pStar‖ := by
      simpa only [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (p - pStar)
    exact (sq_abs (p.1 - pStar.1)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2)
  have hdy_sq : (p.2 - pStar.2) ^ 2 ≤ ‖p - pStar‖ ^ 2 := by
    have h2 : |p.2 - pStar.2| ≤ ‖p - pStar‖ := by
      simpa only [Prod.snd_sub, Real.norm_eq_abs] using norm_snd_le (p - pStar)
    exact (sq_abs (p.2 - pStar.2)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h2 2)
  have habs_sq (s d : ℝ) : |s * d ^ 2| = |s| * d ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg d)]
  have habs2 (x y : ℝ) : |2 * (x * y)| = 2 * |x| * |y| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
  have hq_bd (s₁ s₂ : ℝ) (hs : |s₁| + |s₂| ≤ Mσ) :
      |s₁ * (p.1 - pStar.1) ^ 2 + s₂ * (p.2 - pStar.2) ^ 2| ≤ Mσ * ‖p - pStar‖ ^ 2 := by
    calc |s₁ * (p.1 - pStar.1) ^ 2 + s₂ * (p.2 - pStar.2) ^ 2|
        ≤ |s₁ * (p.1 - pStar.1) ^ 2| + |s₂ * (p.2 - pStar.2) ^ 2| := abs_add_le _ _
      _ = |s₁| * (p.1 - pStar.1) ^ 2 + |s₂| * (p.2 - pStar.2) ^ 2 := by rw [habs_sq, habs_sq]
      _ ≤ |s₁| * ‖p - pStar‖ ^ 2 + |s₂| * ‖p - pStar‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hdx_sq (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hdy_sq (abs_nonneg _))
      _ = (|s₁| + |s₂|) * ‖p - pStar‖ ^ 2 := by ring
      _ ≤ Mσ * ‖p - pStar‖ ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have hqa_le : |qa| ≤ Mσ * ‖p - pStar‖ ^ 2 := hq_bd σ₁a σ₂a (le_max_left _ _)
  have hqb_le : |qb| ≤ Mσ * ‖p - pStar‖ ^ 2 := hq_bd σ₁b σ₂b (le_max_right _ _)
  have hc_bd (x y : ℝ) (hxy : |x| + |y| ≤ MJ) :
      |2 * (x * qa) + 2 * (y * qb)| ≤ 4 * Mσ * MJ * ‖p - pStar‖ ^ 2 := by
    calc |2 * (x * qa) + 2 * (y * qb)|
        ≤ |2 * (x * qa)| + |2 * (y * qb)| := abs_add_le _ _
      _ = 2 * |x| * |qa| + 2 * |y| * |qb| := by rw [habs2, habs2]
      _ ≤ 2 * |x| * (Mσ * ‖p - pStar‖ ^ 2) + 2 * |y| * (Mσ * ‖p - pStar‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hqa_le (by positivity))
            (mul_le_mul_of_nonneg_left hqb_le (by positivity))
      _ = 2 * Mσ * (|x| + |y|) * ‖p - pStar‖ ^ 2 := by ring
      _ ≤ 2 * Mσ * MJ * ‖p - pStar‖ ^ 2 := by gcongr
      _ ≤ 4 * Mσ * MJ * ‖p - pStar‖ ^ 2 := by
          linarith [mul_nonneg (mul_nonneg hMσ_nn hMJ_nn) (sq_nonneg ‖p - pStar‖)]
  have hc1 : |2 * σ₂b * (p.2 - αb) * qa - 2 * σ₂a * (p.2 - αa) * qb| ≤
      4 * Mσ * MJ * ‖p - pStar‖ ^ 2 := by
    have heq : 2 * σ₂b * (p.2 - αb) * qa - 2 * σ₂a * (p.2 - αa) * qb =
        2 * ((σ₂b * (p.2 - αb)) * qa) + 2 * ((-(σ₂a * (p.2 - αa))) * qb) := by ring
    rw [heq]
    exact hc_bd _ _ (by rw [abs_neg]; exact le_max_left _ _)
  have hc2 : |-2 * σ₁b * (p.1 - θb) * qa + 2 * σ₁a * (p.1 - θa) * qb| ≤
      4 * Mσ * MJ * ‖p - pStar‖ ^ 2 := by
    have heq : -2 * σ₁b * (p.1 - θb) * qa + 2 * σ₁a * (p.1 - θa) * qb =
        2 * ((-(σ₁b * (p.1 - θb))) * qa) + 2 * ((σ₁a * (p.1 - θa)) * qb) := by ring
    rw [heq]
    exact hc_bd _ _ (by rw [abs_neg]; exact le_max_right _ _)
  set e := auxNewtonStep σ₁a σ₂a θa αa Ga σ₁b σ₂b θb αb Gb p - pStar
  have hnorm_rhs : ‖det • e‖ ≤ 4 * Mσ * MJ * ‖p - pStar‖ ^ 2 := by
    rw [hid, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hc1 hc2
  rw [norm_smul, Real.norm_eq_abs] at hnorm_rhs
  have hmul : δ * ‖e‖ ≤ 4 * Mσ * MJ * ‖p - pStar‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hdet (norm_nonneg e)).trans hnorm_rhs
  rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
  exact hmul

/-! ### Matched-Filter Off-Grid Beam Training -/

/-- Matched-filter similarity score `⟨g, template⟩` between a user's received array-gain vector
`g` and a sampled offline grid template `template` in `EuclideanSpace ℝ ι`. -/
def matchedFilterScore {ι : Type*} [Fintype ι] (g template : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ g template

/-- Definitional equality for `matchedFilterScore`. -/
theorem matchedFilterScore_def {ι : Type*} [Fintype ι] (g template : EuclideanSpace ℝ ι) :
    matchedFilterScore g template = inner ℝ g template := by rfl

/-- Coordinate sum representation `matchedFilterScore g template = ∑ i, g i * template i`. -/
theorem matchedFilterScore_eq_sum {ι : Type*} [Fintype ι] (g template : EuclideanSpace ℝ ι) :
    matchedFilterScore g template = ∑ i : ι, g i * template i := by
  rw [matchedFilterScore_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Bounded-norm optimality of `matchedFilterScore`: among all templates with `‖template‖ ≤ ‖g‖`,
the self-template `template = g` maximizes `matchedFilterScore g template`. -/
theorem matchedFilterScore_le_self_of_norm_le {ι : Type*} [Fintype ι]
    (g template : EuclideanSpace ℝ ι) (hnorm : ‖template‖ ≤ ‖g‖) :
    matchedFilterScore g template ≤ matchedFilterScore g g := by
  rw [matchedFilterScore_def, matchedFilterScore_def, real_inner_self_eq_norm_mul_norm]
  exact (real_inner_le_norm g template).trans
    (mul_le_mul_of_nonneg_left hnorm (norm_nonneg g))

/-- Strict uniqueness on the sphere `‖template‖ = ‖g‖`: `matchedFilterScore g template` equals
`matchedFilterScore g g` if and only if `template = g`. -/
theorem matchedFilterScore_eq_self_iff_of_norm_eq {ι : Type*} [Fintype ι]
    {g template : EuclideanSpace ℝ ι} (hnorm : ‖template‖ = ‖g‖) :
    matchedFilterScore g template = matchedFilterScore g g ↔ template = g := by
  constructor
  · intro hscore
    rw [matchedFilterScore_def, matchedFilterScore_def, real_inner_self_eq_norm_sq] at hscore
    have hsub : ‖template - g‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_comm g template, hscore, hnorm]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
  · rintro rfl
    rfl

/-- Scale-invariant normalized matched-filter score `⟨g, template⟩ / ‖template‖`. -/
def normalizedMatchedFilterScore {ι : Type*} [Fintype ι] (g template : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ g template / ‖template‖

/-- Definitional equality for `normalizedMatchedFilterScore`. -/
theorem normalizedMatchedFilterScore_def {ι : Type*} [Fintype ι]
    (g template : EuclideanSpace ℝ ι) :
    normalizedMatchedFilterScore g template = inner ℝ g template / ‖template‖ := by rfl

/-- Cauchy–Schwarz upper bound `normalizedMatchedFilterScore g template ≤ ‖g‖`. -/
theorem normalizedMatchedFilterScore_le_norm {ι : Type*} [Fintype ι]
    (g template : EuclideanSpace ℝ ι) :
    normalizedMatchedFilterScore g template ≤ ‖g‖ := by
  rw [normalizedMatchedFilterScore_def]
  rcases eq_or_ne template 0 with rfl | ht
  · simp [norm_nonneg g]
  · have hpos : 0 < ‖template‖ := norm_pos_iff.mpr ht
    exact (div_le_iff₀ hpos).mpr (real_inner_le_norm g template)

/-- Scale-invariant attainment: for `0 ≤ c` and `template₀ ≠ 0`, the received vector
`g = c • template₀` achieves the Cauchy–Schwarz upper bound `‖c • template₀‖` at `template₀`. -/
theorem normalizedMatchedFilterScore_smul_self {ι : Type*} [Fintype ι]
    {c : ℝ} {template₀ : EuclideanSpace ℝ ι} (hc : 0 ≤ c) (ht : template₀ ≠ 0) :
    normalizedMatchedFilterScore (c • template₀) template₀ = ‖c • template₀‖ := by
  have hpos : 0 < ‖template₀‖ := norm_pos_iff.mpr ht
  rw [normalizedMatchedFilterScore_def, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  field_simp [hpos.ne']

/-- Exact equality characterization for `normalizedMatchedFilterScore`: for nonzero `g` and
`template`, `normalizedMatchedFilterScore g template = ‖g‖` iff `g` is the positive scalar
multiple `(‖g‖ / ‖template‖) • template`. -/
theorem normalizedMatchedFilterScore_eq_norm_iff {ι : Type*} [Fintype ι]
    {g template : EuclideanSpace ℝ ι} (hg : g ≠ 0) (ht : template ≠ 0) :
    normalizedMatchedFilterScore g template = ‖g‖ ↔
      (‖g‖ / ‖template‖) • template = g := by
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have ht_pos : 0 < ‖template‖ := norm_pos_iff.mpr ht
  set u : EuclideanSpace ℝ ι := (‖g‖ / ‖template‖) • template
  have hu_norm : ‖u‖ = ‖g‖ := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hg_pos ht_pos),
      div_mul_cancel₀ _ ht_pos.ne']
  rw [← matchedFilterScore_eq_self_iff_of_norm_eq hu_norm, matchedFilterScore_def,
    matchedFilterScore_def, real_inner_self_eq_norm_sq, normalizedMatchedFilterScore_def]
  dsimp only [u]
  rw [real_inner_smul_right]
  constructor <;> intro h
  · calc (‖g‖ / ‖template‖) * inner ℝ g template
        = ‖g‖ * (inner ℝ g template / ‖template‖) := by ring
      _ = ‖g‖ * ‖g‖ := by rw [h]
      _ = ‖g‖ ^ 2 := (sq ‖g‖).symm
  · apply mul_left_cancel₀ hg_pos.ne'
    calc ‖g‖ * (inner ℝ g template / ‖template‖)
        = (‖g‖ / ‖template‖) * inner ℝ g template := by ring
      _ = ‖g‖ ^ 2 := h
      _ = ‖g‖ * ‖g‖ := sq ‖g‖

/-- Existence of a best-matching offline grid location `(lHat, sHat) : Fin L × Fin S` maximizing
`matchedFilterScore` over an `L × S` angle-distance dictionary when `0 < L` and `0 < S`. -/
theorem exists_max_grid_matchedFilterScore {ι : Type*} [Fintype ι] {L S : ℕ}
    (hL : 0 < L) (hS : 0 < S) (g : EuclideanSpace ℝ ι)
    (dict : Fin L → Fin S → EuclideanSpace ℝ ι) :
    ∃ lsHat : Fin L × Fin S, ∀ ls : Fin L × Fin S,
      matchedFilterScore g (dict ls.1 ls.2) ≤ matchedFilterScore g (dict lsHat.1 lsHat.2) := by
  have hne : (Finset.univ : Finset (Fin L × Fin S)).Nonempty :=
    ⟨(⟨0, hL⟩, ⟨0, hS⟩), Finset.mem_univ _⟩
  obtain ⟨lsHat, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ls : Fin L × Fin S ↦ matchedFilterScore g (dict ls.1 ls.2)) hne
  exact ⟨lsHat, fun ls ↦ hmax ls (Finset.mem_univ ls)⟩

/-! ### Achievable Average Rate and Perfect-CSI Upper Bound -/

/-- Wideband OFDM achievable average rate across `M` subcarriers under transmit power `Pt`, noise
variance `σSq`, channel vectors `h`, and beamforming vectors `w`. -/
def achievableRate {N M : ℕ} (Pt σSq : ℝ)
    (h w : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ m : Fin M, Real.logb 2 (1 + (Pt / σSq) * ‖inner ℂ (h m) (w m)‖ ^ 2)

/-- Definitional equality for `achievableRate`. -/
theorem achievableRate_def {N M : ℕ} (Pt σSq : ℝ)
    (h w : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) :
    achievableRate Pt σSq h w =
      (1 / (M : ℝ)) *
        ∑ m : Fin M, Real.logb 2 (1 + (Pt / σSq) * ‖inner ℂ (h m) (w m)‖ ^ 2) := by rfl

/-- Perfect-CSI benchmark average rate across `M` subcarriers when full channel vectors `h m` are
known at the transmitter. -/
def perfectCSIRate {N M : ℕ} (Pt σSq : ℝ)
    (h : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ m : Fin M, Real.logb 2 (1 + (Pt / σSq) * ‖h m‖ ^ 2)

/-- Definitional equality for `perfectCSIRate`. -/
theorem perfectCSIRate_def {N M : ℕ} (Pt σSq : ℝ)
    (h : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) :
    perfectCSIRate Pt σSq h =
      (1 / (M : ℝ)) *
        ∑ m : Fin M, Real.logb 2 (1 + (Pt / σSq) * ‖h m‖ ^ 2) := by rfl

/-- Reduction of `achievableRate` on the LoS near-field channel `losChannel` in terms of the per-
subcarrier SNR factor `Pt * N_t * β_m² / σSq` and the unit-norm `sphericalArrayResponse`. -/
theorem achievableRate_losChannel {N M : ℕ} (Pt σSq c d r₀ θ₀ : ℝ) (f : Fin M → ℝ)
    (w : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) :
    achievableRate Pt σSq (fun m ↦ losChannel N c (f m) d r₀ θ₀) w =
      (1 / (M : ℝ)) * ∑ m : Fin M, Real.logb 2
        (1 + (Pt * (antennaCount N : ℝ) * pathGain c (f m) r₀ ^ 2 / σSq) *
          ‖inner ℂ (sphericalArrayResponse N d (wavenumber c (f m)) r₀ θ₀) (w m)‖ ^ 2) := by
  rw [achievableRate_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [losChannel_def, inner_smul_left, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-Complex.I * ((wavenumber c (f m) * r₀ : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((wavenumber c (f m) * r₀ : ℝ) : ℂ) =
      ((-(wavenumber c (f m) * r₀) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, mul_one, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (antennaCount_cast_pos N).le]
  congr 1
  ring

/-- Nonnegativity of `achievableRate` for `0 ≤ Pt` and `0 < σSq`. -/
theorem achievableRate_nonneg {N M : ℕ} {Pt σSq : ℝ} (hPt : 0 ≤ Pt) (hσ : 0 < σSq)
    (h w : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) :
    0 ≤ achievableRate Pt σSq h w := by
  rw [achievableRate_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun m _ ↦ ?_)
  refine Real.logb_nonneg one_lt_two ?_
  have hsnr : 0 ≤ (Pt / σSq) * ‖inner ℂ (h m) (w m)‖ ^ 2 := by positivity
  linarith

/-- Perfect-CSI upper bound: for any unit-power-constrained beamformers (`∀ m, ‖w m‖ ≤ 1`),
`achievableRate Pt σSq h w ≤ perfectCSIRate Pt σSq h`. -/
theorem achievableRate_le_perfectCSIRate {N M : ℕ} {Pt σSq : ℝ} (hPt : 0 ≤ Pt) (hσ : 0 < σSq)
    (h w : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1))) (hw : ∀ m, ‖w m‖ ≤ 1) :
    achievableRate Pt σSq h w ≤ perfectCSIRate Pt σSq h := by
  rw [achievableRate_def, perfectCSIRate_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_)
    (one_div_nonneg.mpr (Nat.cast_nonneg M))
  have hcs : ‖inner ℂ (h m) (w m)‖ ≤ ‖h m‖ := by
    calc ‖inner ℂ (h m) (w m)‖
        ≤ ‖h m‖ * ‖w m‖ := norm_inner_le_norm (h m) (w m)
      _ ≤ ‖h m‖ * 1 := mul_le_mul_of_nonneg_left (hw m) (norm_nonneg (h m))
      _ = ‖h m‖ := mul_one _
  have hsq : ‖inner ℂ (h m) (w m)‖ ^ 2 ≤ ‖h m‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hpos : 0 < 1 + (Pt / σSq) * ‖inner ℂ (h m) (w m)‖ ^ 2 := by positivity
  exact Real.logb_le_logb_of_le one_lt_two hpos
    (add_le_add_right (mul_le_mul_of_nonneg_left hsq (div_nonneg hPt hσ.le)) 1)

/-- Tightness of the Perfect-CSI bound under normalized matched-filter precoding: when
`∀ m, h m ≠ 0` and `w m = ((1 / ‖h m‖ : ℝ) : ℂ) • h m`, every `w m` has unit norm and
`achievableRate Pt σSq h w = perfectCSIRate Pt σSq h`. -/
theorem achievableRate_matched_eq_perfectCSIRate {N M : ℕ} (Pt σSq : ℝ)
    (h w : Fin M → EuclideanSpace ℂ (Fin (2 * N + 1)))
    (hh : ∀ m, h m ≠ 0)
    (hw : ∀ m, w m = ((1 / ‖h m‖ : ℝ) : ℂ) • h m) :
    (∀ m, ‖w m‖ = 1) ∧ achievableRate Pt σSq h w = perfectCSIRate Pt σSq h := by
  have hnorm : ∀ m, ‖w m‖ = 1 := fun m ↦ by
    have hpos : 0 < ‖h m‖ := norm_pos_iff.mpr (hh m)
    rw [hw m, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos),
      one_div_mul_cancel hpos.ne']
  refine ⟨hnorm, ?_⟩
  rw [achievableRate_def, perfectCSIRate_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpos : 0 < ‖h m‖ := norm_pos_iff.mpr (hh m)
  have hinner : ‖inner ℂ (h m) (w m)‖ = ‖h m‖ := by
    rw [hw m, inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hpos), inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, sq_abs]
    field_simp [hpos.ne']
  rw [hinner]

end Papers.arxiv_2406_07989
