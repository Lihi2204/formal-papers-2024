module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ales Wodecki, Jakub Marecek, Vyacheslav
   Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura, "Spectral Methods for Quantum
   Optimal Control: Artificial Boundary Conditions", arXiv:2403.14436 (v1),
   https://arxiv.org/abs/2403.14436v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_14436.ControlSets
public import TauCeti.Analysis.PDE.Schrodinger.Basic

import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Global Duhamel Mild Solutions for Controlled Schrödinger Potentials

Formalization of the global mild-solution existence and uniqueness theory referenced in Section 2.1
of `main.tex` (`arXiv:2403.14436v1`) under standard Lean axioms,
proving via Bielecki-weighted Picard contraction on `TauCeti.schrodingerPropagator` that every
control potential trajectory $V \in C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ — and in particular
every potential in $C_{\mathrm{hom}}^{\widehat{x}_l, \widehat{x}_r}$ or
$C^{\widehat{x}_l, \widehat{x}_r}$ — admits a unique global Duhamel mild solution in
$C(\mathbb{R}_0^+, L^2(\mathbb{R}))$.

## Main declarations

- `Papers.arxiv_2403_14436.mulPotentialL2`,
  `Papers.arxiv_2403_14436.coeFn_mulPotentialL2`,
  `Papers.arxiv_2403_14436.norm_mulPotentialL2_le`,
  `Papers.arxiv_2403_14436.continuous_mulPotentialL2`
- `Papers.arxiv_2403_14436.IsMildSchrodingerSol`,
  `Papers.arxiv_2403_14436.isMildSchrodingerSol_iff`,
  `Papers.arxiv_2403_14436.IsMildSchrodingerSol.apply_zero`
- `Papers.arxiv_2403_14436.existsUnique_mildSchrodingerSol`,
  `Papers.arxiv_2403_14436.existsUnique_mildSchrodingerSol_of_mem_homogeneousControlSet`,
  `Papers.arxiv_2403_14436.existsUnique_mildSchrodingerSol_of_mem_exteriorConstantControlSet`

## Source correspondence

- `main.tex` (`arXiv:2403.14436v1`), Section 2.1:
  - `\label{control_1}` and existence in $C(\mathbb{R}_0^+, L^2(\mathbb{R}))$:
    `mulPotentialL2`, `IsMildSchrodingerSol`, `existsUnique_mildSchrodingerSol`,
    `existsUnique_mildSchrodingerSol_of_mem_homogeneousControlSet`,
    `existsUnique_mildSchrodingerSol_of_mem_exteriorConstantControlSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_14436

open Filter MeasureTheory Set Topology

/-- Pointwise multiplication of a spatial potential $V \in L^\infty(\mathbb{R})$ with a
wavefunction $\psi \in L^2(\mathbb{R}, \mathbb{C})$, representing $x \mapsto V(x)\psi(x)$ in
$L^2(\mathbb{R}, \mathbb{C})$. -/
noncomputable def mulPotentialL2 (V : SpatialLInfSpace) (ψ : SpatialL2Space) : SpatialL2Space :=
  V • ψ

/-- Almost-everywhere pointwise formula for `mulPotentialL2`. -/
theorem coeFn_mulPotentialL2 (V : SpatialLInfSpace) (ψ : SpatialL2Space) :
    (mulPotentialL2 V ψ : ℝ → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ ((V : ℝ → ℝ) x : ℂ) * (ψ : ℝ → ℂ) x := by
  rw [mulPotentialL2]
  filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := 2) V ψ] with x hx
  exact hx.trans Complex.real_smul

/-- Submultiplicative $L^\infty$-$L^2$ norm estimate for `mulPotentialL2`. -/
theorem norm_mulPotentialL2_le (V : SpatialLInfSpace) (ψ : SpatialL2Space) :
    ‖mulPotentialL2 V ψ‖ ≤ ‖V‖ * ‖ψ‖ := by
  rw [mulPotentialL2]
  exact MeasureTheory.Lp.norm_smul_le V ψ

/-- Left zero law for `mulPotentialL2`. -/
@[simp, grind =]
theorem mulPotentialL2_zero_left (ψ : SpatialL2Space) : mulPotentialL2 0 ψ = 0 :=
  norm_le_zero_iff.mp (by simpa using norm_mulPotentialL2_le 0 ψ)

/-- Right zero law for `mulPotentialL2`. -/
@[simp, grind =]
theorem mulPotentialL2_zero_right (V : SpatialLInfSpace) : mulPotentialL2 V 0 = 0 :=
  norm_le_zero_iff.mp (by simpa using norm_mulPotentialL2_le V 0)

/-- Right subtraction law for `mulPotentialL2`. -/
theorem mulPotentialL2_sub_right (V : SpatialLInfSpace) (ψ₁ ψ₂ : SpatialL2Space) :
    mulPotentialL2 V (ψ₁ - ψ₂) = mulPotentialL2 V ψ₁ - mulPotentialL2 V ψ₂ := by
  rw [mulPotentialL2, mulPotentialL2, mulPotentialL2, sub_eq_add_neg,
    MeasureTheory.Lp.add_smul, MeasureTheory.Lp.smul_neg, ← sub_eq_add_neg]

/-- Joint continuity of `mulPotentialL2` on $L^\infty(\mathbb{R}) \times L^2(\mathbb{R})$. -/
theorem continuous_mulPotentialL2 :
    Continuous (fun p : SpatialLInfSpace × SpatialL2Space ↦ mulPotentialL2 p.1 p.2) := by
  have hb : IsBoundedBilinearMap ℝ
      (fun p : SpatialLInfSpace × SpatialL2Space ↦ mulPotentialL2 p.1 p.2) :=
    { add_left := fun V₁ V₂ ψ ↦ by simp only [mulPotentialL2, MeasureTheory.Lp.smul_add]
      smul_left := fun r V ψ ↦ by simp only [mulPotentialL2, MeasureTheory.Lp.smul_assoc]
      add_right := fun V ψ₁ ψ₂ ↦ by simp only [mulPotentialL2, MeasureTheory.Lp.add_smul]
      smul_right := fun r V ψ ↦ by
        simp only [mulPotentialL2, (MeasureTheory.Lp.smul_comm r V ψ).symm]
      bound := ⟨1, zero_lt_one, fun V ψ ↦ by simpa using norm_mulPotentialL2_le V ψ⟩ }
  exact hb.continuous

/-- Duhamel mild-solution predicate in $C(\mathbb{R}_0^+, L^2(\mathbb{R}))$ for the controlled
time-dependent Schrödinger equation driven by $V \in C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ with
initial wavefunction $\psi_{\mathrm{ini}} \in L^2(\mathbb{R})$. -/
def IsMildSchrodingerSol
    (V : ControlPotentialSpace) (ψ_ini : SpatialL2Space) (ψ : WaveTrajectorySpace) : Prop :=
  ∀ t : Set.Ici (0 : ℝ),
    ψ t = TauCeti.schrodingerPropagator ℂ t.1 ψ_ini -
      Complex.I • ∫ τ in (0 : ℝ)..t.1,
        TauCeti.schrodingerPropagator ℂ (t.1 - τ)
          (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
            (ψ ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩))

/-- Unfolded characterization of `IsMildSchrodingerSol`. -/
@[simp, grind =]
theorem isMildSchrodingerSol_iff
    (V : ControlPotentialSpace) (ψ_ini : SpatialL2Space) (ψ : WaveTrajectorySpace) :
    IsMildSchrodingerSol V ψ_ini ψ ↔
      ∀ t : Set.Ici (0 : ℝ),
        ψ t = TauCeti.schrodingerPropagator ℂ t.1 ψ_ini -
          Complex.I • ∫ τ in (0 : ℝ)..t.1,
            TauCeti.schrodingerPropagator ℂ (t.1 - τ)
              (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
                (ψ ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)) := by
  rfl

/-- Every Duhamel mild solution evaluates to $\psi_{\mathrm{ini}}$ at $t = 0$. -/
theorem IsMildSchrodingerSol.apply_zero
    {V : ControlPotentialSpace} {ψ_ini : SpatialL2Space} {ψ : WaveTrajectorySpace}
    (hψ : IsMildSchrodingerSol V ψ_ini ψ) :
    ψ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = ψ_ini := by
  rw [isMildSchrodingerSol_iff] at hψ
  rw [hψ ⟨0, Set.mem_Ici.mpr le_rfl⟩, intervalIntegral.integral_same, smul_zero, sub_zero,
    TauCeti.schrodingerPropagator_def, TauCeti.phasePropagator_zero, ContinuousLinearMap.id_apply]

private noncomputable def clampIcc {T : ℝ} (hT : 0 ≤ T)
    (u : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) (τ : ℝ) : SpatialL2Space :=
  u ⟨max 0 (min T τ), ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩⟩

private lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T)
    (u : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) :
    Continuous (clampIcc hT u) :=
  u.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _)

private lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T)
    (u : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) T) :
    clampIcc hT u τ = u ⟨τ, hτ⟩ := by
  simp [clampIcc, min_eq_right hτ.2, max_eq_right hτ.1]

private noncomputable def picardMapOn {T : ℝ} (hT : 0 ≤ T)
    (V : ControlPotentialSpace) (ψ_ini : SpatialL2Space)
    (u : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) :
    ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space where
  toFun t :=
    TauCeti.schrodingerPropagator ℂ t.1 ψ_ini -
      Complex.I • ∫ τ in (0 : ℝ)..t.1,
        TauCeti.schrodingerPropagator ℂ (t.1 - τ)
          (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩) (clampIcc hT u τ))
  continuous_toFun := by
    let U := TauCeti.phaseGroup ℝ ℂ TauCeti.laplacianSymbol
    let S := U.toSemigroup
    let g : ℝ → SpatialL2Space := fun τ ↦
      mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩) (clampIcc hT u τ)
    let f : ℝ → SpatialL2Space := fun τ ↦ -(Complex.I • g τ)
    have hg_cont : Continuous g :=
      continuous_mulPotentialL2.comp
        ((V.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)).prodMk
          (continuous_clampIcc hT u))
    have hf_cont : Continuous f := (hg_cont.const_smul Complex.I).neg
    have hduhamel_cont : Continuous ((Set.Icc (0 : ℝ) T).domRestrict (S.duhamel f ψ_ini)) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((S.continuousOn_duhamel hf_cont.continuousOn ψ_ini).mono Set.Icc_subset_Ici_self)
    have heq : (Set.Icc (0 : ℝ) T).domRestrict (S.duhamel f ψ_ini) =
        fun t : Set.Icc (0 : ℝ) T ↦
          TauCeti.schrodingerPropagator ℂ t.1 ψ_ini -
            Complex.I • ∫ τ in (0 : ℝ)..t.1,
              TauCeti.schrodingerPropagator ℂ (t.1 - τ) (g τ) := by
      ext1 t
      rw [Set.domRestrict_apply, S.duhamel_eq_add_intervalIntegral f ψ_ini t.2.1]
      have hfirst : S.realOperator t.1 ψ_ini = TauCeti.schrodingerPropagator ℂ t.1 ψ_ini := by
        rw [U.toSemigroup_realOperator_of_nonneg t.2.1, TauCeti.phaseGroup_apply,
          TauCeti.schrodingerPropagator_def]
      have hint_eq : (∫ τ in (0 : ℝ)..t.1, S.realOperator (t.1 - τ) (f τ)) =
          ∫ τ in (0 : ℝ)..t.1, -(Complex.I • TauCeti.schrodingerPropagator ℂ (t.1 - τ) (g τ)) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [Set.uIcc_of_le t.2.1] at hτ
        rw [U.toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hτ.2), TauCeti.phaseGroup_apply,
          TauCeti.schrodingerPropagator_def, map_neg, map_smul]
      rw [hfirst, hint_eq, intervalIntegral.integral_neg, intervalIntegral.integral_smul,
        sub_eq_add_neg]
    exact heq ▸ hduhamel_cont

private lemma intervalIntegrable_picard {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : 0 ≤ t)
    (V : ControlPotentialSpace) (w : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) :
    IntervalIntegrable (fun τ : ℝ ↦ TauCeti.schrodingerPropagator ℂ (t - τ)
      (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩) (clampIcc hT w τ)))
      MeasureTheory.volume 0 t := by
  let U := TauCeti.phaseGroup ℝ ℂ TauCeti.laplacianSymbol
  let S := U.toSemigroup
  let g : ℝ → SpatialL2Space := fun τ ↦
    mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩) (clampIcc hT w τ)
  have hg_cont : Continuous g :=
    continuous_mulPotentialL2.comp
      ((V.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)).prodMk
        (continuous_clampIcc hT w))
  have hcont_S : ContinuousOn (fun τ : ℝ ↦ S.realOperator (t - τ) (g τ)) (Set.uIcc 0 t) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      hg_cont.continuousOn
  refine (hcont_S.congr fun τ hτ ↦ ?_).intervalIntegrable
  rw [Set.uIcc_of_le ht] at hτ
  rw [U.toSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hτ.2), TauCeti.phaseGroup_apply,
    TauCeti.schrodingerPropagator_def]

private noncomputable def bieleckiDist (T γ : ℝ)
    (u v : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) T, Real.exp (-γ * t.1) * ‖u t - v t‖

private lemma bieleckiDist_bddAbove {T γ : ℝ} (hγ : 0 ≤ γ)
    (u v : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T ↦ Real.exp (-γ * t.1) * ‖u t - v t‖) := by
  refine ⟨dist u v, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hexp : Real.exp (-γ * t.1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [t.2.1]
  calc Real.exp (-γ * t.1) * ‖u t - v t‖
    _ ≤ 1 * dist (u t) (v t) := by
      rw [dist_eq_norm]
      exact mul_le_mul hexp le_rfl (norm_nonneg _) zero_le_one
    _ = dist (u t) (v t) := one_mul _
    _ ≤ dist u v := ContinuousMap.dist_apply_le_dist t

private lemma bieleckiDist_nonneg {T γ : ℝ} (hT : 0 ≤ T)
    (u v : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) :
    0 ≤ bieleckiDist T γ u v := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hcont : Continuous (fun s : ℝ ↦
      Real.exp (-γ * s) * ‖clampIcc hT u s - clampIcc hT v s‖) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_clampIcc hT u).sub (continuous_clampIcc hT v)).norm
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hcont.continuousOn
  have hbdd :
      BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T ↦ Real.exp (-γ * t.1) * ‖u t - v t‖) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h := hB t.1 t.2
    rw [clampIcc_of_mem hT u t.2, clampIcc_of_mem hT v t.2] at h
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using h)
  exact le_trans (by positivity) (le_ciSup hbdd t₀)

private lemma bieleckiDist_le_dist {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ)
    (u v : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) :
    bieleckiDist T γ u v ≤ dist u v := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  refine ciSup_le fun t ↦ ?_
  have hexp : Real.exp (-γ * t.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
  calc Real.exp (-γ * t.1) * ‖u t - v t‖
    _ ≤ 1 * dist (u t) (v t) := by
      rw [dist_eq_norm]
      exact mul_le_mul hexp le_rfl (norm_nonneg _) zero_le_one
    _ ≤ dist u v := by simpa using ContinuousMap.dist_apply_le_dist t

private lemma dist_le_exp_mul_bieleckiDist {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ)
    (u v : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space) :
    dist u v ≤ Real.exp (γ * T) * bieleckiDist T γ u v := by
  refine (ContinuousMap.dist_le (mul_nonneg (Real.exp_nonneg _)
    (bieleckiDist_nonneg hT u v))).mpr fun t ↦ ?_
  rw [dist_eq_norm]
  have hle := le_ciSup (bieleckiDist_bddAbove hγ u v) t
  have h1 : ‖u t - v t‖ = Real.exp (γ * t.1) * (Real.exp (-γ * t.1) * ‖u t - v t‖) := by
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hexp : Real.exp (γ * t.1) ≤ Real.exp (γ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hγ)
  calc ‖u t - v t‖
    _ = Real.exp (γ * t.1) * (Real.exp (-γ * t.1) * ‖u t - v t‖) := h1
    _ ≤ Real.exp (γ * T) * bieleckiDist T γ u v :=
      mul_le_mul hexp hle (by positivity) (Real.exp_nonneg _)

private lemma existsUnique_picardMapOn_fixedPt {T : ℝ} (hT : 0 ≤ T)
    (V : ControlPotentialSpace) (ψ_ini : SpatialL2Space) :
    ∃! u : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space,
      picardMapOn hT V ψ_ini u = u := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  have hV_cont : ContinuousOn (fun s : ℝ ↦ ‖V ⟨max s 0, le_max_right _ _⟩‖) (Set.Icc 0 T) :=
    (V.continuous.comp
      (Continuous.subtype_mk (continuous_id.max continuous_const) _)).norm.continuousOn
  obtain ⟨M_raw, hM_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
  let M : ℝ := max M_raw 0 + 1
  have hM_pos : 0 < M := by positivity
  let γ : ℝ := 2 * M
  have hγ_pos : 0 < γ := by positivity
  have hV_le : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖V ⟨max τ 0, le_max_right _ _⟩‖ ≤ M := fun τ hτ ↦ by
    have h := hM_raw τ hτ
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_trans (le_max_left _ _) (by linarith))
  let Φ := picardMapOn hT V ψ_ini
  have hcontract : ∀ u v : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space,
      bieleckiDist T γ (Φ u) (Φ v) ≤ (1 / 2 : ℝ) * bieleckiDist T γ u v := by
    intro u v
    have hw_nonneg : 0 ≤ bieleckiDist T γ u v := bieleckiDist_nonneg hT u v
    refine ciSup_le fun t ↦ ?_
    have hdiff_eq : Φ u t - Φ v t =
        -Complex.I • ∫ τ in (0 : ℝ)..t.1,
          TauCeti.schrodingerPropagator ℂ (t.1 - τ)
            (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
              (clampIcc hT (u - v) τ)) := by
      have hiu := intervalIntegrable_picard hT t.2.1 V u
      have hiv := intervalIntegrable_picard hT t.2.1 V v
      have hsub_int : (∫ τ in (0 : ℝ)..t.1,
            TauCeti.schrodingerPropagator ℂ (t.1 - τ)
              (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
                (clampIcc hT u τ))) -
          (∫ τ in (0 : ℝ)..t.1,
            TauCeti.schrodingerPropagator ℂ (t.1 - τ)
              (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
                (clampIcc hT v τ))) =
          ∫ τ in (0 : ℝ)..t.1,
            TauCeti.schrodingerPropagator ℂ (t.1 - τ)
              (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
                (clampIcc hT (u - v) τ)) := by
        rw [← intervalIntegral.integral_sub hiu hiv]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [← map_sub, ← mulPotentialL2_sub_right]
        rfl
      change (TauCeti.schrodingerPropagator ℂ t.1 ψ_ini -
            Complex.I • ∫ τ in (0 : ℝ)..t.1,
              TauCeti.schrodingerPropagator ℂ (t.1 - τ)
                (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
                   (clampIcc hT u τ))) -
          (TauCeti.schrodingerPropagator ℂ t.1 ψ_ini -
            Complex.I • ∫ τ in (0 : ℝ)..t.1,
              TauCeti.schrodingerPropagator ℂ (t.1 - τ)
                (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
                  (clampIcc hT v τ))) = _
      rw [sub_sub_sub_cancel_left, ← smul_sub, neg_smul, ← smul_neg, ← neg_sub, hsub_int]
    have hnorm_smul : ‖Φ u t - Φ v t‖ =
        ‖∫ τ in (0 : ℝ)..t.1,
          TauCeti.schrodingerPropagator ℂ (t.1 - τ)
            (mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
              (clampIcc hT (u - v) τ))‖ := by
      rw [hdiff_eq, norm_smul, norm_neg, Complex.norm_I, one_mul]
    let C : ℝ := M * bieleckiDist T γ u v
    have hC_nonneg : 0 ≤ C := mul_nonneg hM_pos.le hw_nonneg
    have hexp_int : IntervalIntegrable (fun τ : ℝ ↦ C * Real.exp (γ * τ))
        MeasureTheory.volume 0 t.1 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
        C).intervalIntegrable 0 t.1
    have hnorm_le : ‖Φ u t - Φ v t‖ ≤ ∫ τ in (0 : ℝ)..t.1, C * Real.exp (γ * τ) := by
      rw [hnorm_smul]
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1
        (Filter.Eventually.of_forall fun τ hτ ↦ ?_) hexp_int
      have hτ_mem : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans t.2.2⟩
      rw [TauCeti.schrodingerPropagator_def, TauCeti.norm_phasePropagator_apply]
      calc ‖mulPotentialL2 (V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩)
            (clampIcc hT (u - v) τ)‖
        _ ≤ ‖V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩‖ * ‖clampIcc hT (u - v) τ‖ :=
          norm_mulPotentialL2_le _ _
        _ = ‖V ⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩‖ *
              ‖u ⟨τ, hτ_mem⟩ - v ⟨τ, hτ_mem⟩‖ := by
          rw [clampIcc_of_mem hT (u - v) hτ_mem, ContinuousMap.sub_apply]
        _ ≤ M * (Real.exp (γ * τ) * bieleckiDist T γ u v) := by
          refine mul_le_mul (hV_le τ hτ_mem) ?_ (norm_nonneg _) hM_pos.le
          have hci := le_ciSup (bieleckiDist_bddAbove hγ_pos.le u v) ⟨τ, hτ_mem⟩
          calc ‖u ⟨τ, hτ_mem⟩ - v ⟨τ, hτ_mem⟩‖
            _ = Real.exp (γ * τ) * (Real.exp (-γ * τ) * ‖u ⟨τ, hτ_mem⟩ - v ⟨τ, hτ_mem⟩‖) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
            _ ≤ Real.exp (γ * τ) * bieleckiDist T γ u v :=
              mul_le_mul_of_nonneg_left hci (Real.exp_nonneg _)
        _ = C * Real.exp (γ * τ) := by dsimp [C]; ring
    have hint_eval : (∫ τ in (0 : ℝ)..t.1, C * Real.exp (γ * τ)) ≤
        (C / γ) * Real.exp (γ * t.1) := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t.1,
          HasDerivAt (fun τ : ℝ ↦ (C / γ) * Real.exp (γ * τ)) (C * Real.exp (γ * x)) x := by
        intro x _
        refine (((hasDerivAt_id x).const_mul γ).exp.const_mul (C / γ)).congr_deriv ?_
        dsimp
        field_simp [hγ_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hexp_int]
      have h0 : 0 ≤ (C / γ) * Real.exp (γ * 0) := by positivity
      linarith
    have hratio : C / γ = (1 / 2 : ℝ) * bieleckiDist T γ u v := by
      dsimp [C, γ]
      field_simp [hM_pos.ne']
    calc Real.exp (-γ * t.1) * ‖Φ u t - Φ v t‖
      _ ≤ Real.exp (-γ * t.1) * ((C / γ) * Real.exp (γ * t.1)) :=
        mul_le_mul_of_nonneg_left (hnorm_le.trans hint_eval) (Real.exp_nonneg _)
      _ = C / γ := by
        rw [mul_comm (C / γ), ← mul_assoc, ← Real.exp_add]
        simp
      _ = (1 / 2 : ℝ) * bieleckiDist T γ u v := hratio
  have hiter : ∀ (n : ℕ) (u v : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space),
      bieleckiDist T γ (Φ^[n] u) (Φ^[n] v) ≤ (1 / 2 : ℝ) ^ n * bieleckiDist T γ u v := by
    intro n
    induction n with
    | zero => intro u v; simp
    | succ n ih =>
      intro u v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hcontract _ _).trans
        (mul_le_mul_of_nonneg_left (ih u v) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  let u₀ : ContinuousMap (Set.Icc (0 : ℝ) T) SpatialL2Space := ContinuousMap.const _ ψ_ini
  have hcauchy : CauchySeq (fun n ↦ Φ^[n] u₀) := by
    refine cauchySeq_of_le_geometric (1 / 2)
      (Real.exp (γ * T) * bieleckiDist T γ u₀ (Φ u₀)) (by norm_num) fun n ↦ ?_
    calc dist (Φ^[n] u₀) (Φ^[n + 1] u₀)
      _ ≤ Real.exp (γ * T) * bieleckiDist T γ (Φ^[n] u₀) (Φ^[n] (Φ u₀)) := by
        rw [Function.iterate_succ_apply]
        exact dist_le_exp_mul_bieleckiDist hT hγ_pos.le _ _
      _ ≤ Real.exp (γ * T) * ((1 / 2 : ℝ) ^ n * bieleckiDist T γ u₀ (Φ u₀)) :=
        mul_le_mul_of_nonneg_left (hiter n u₀ (Φ u₀)) (Real.exp_nonneg _)
      _ = Real.exp (γ * T) * bieleckiDist T γ u₀ (Φ u₀) * (1 / 2 : ℝ) ^ n := by ring
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΦ_cont : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun w ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    let K : ℝ := Real.exp (γ * T) + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, div_pos hε hK, fun {w'} hw' ↦ ?_⟩
    calc dist (Φ w') (Φ w)
      _ ≤ Real.exp (γ * T) * bieleckiDist T γ (Φ w') (Φ w) :=
        dist_le_exp_mul_bieleckiDist hT hγ_pos.le _ _
      _ ≤ K * dist w' w := by
        have h1 := (hcontract w' w).trans
          (mul_le_mul_of_nonneg_left (bieleckiDist_le_dist hT hγ_pos.le w' w)
            (by norm_num : (0 : ℝ) ≤ 1 / 2))
        have h2 : Real.exp (γ * T) * ((1 / 2 : ℝ) * dist w' w) ≤ K * dist w' w := by
          dsimp [K]
          nlinarith [dist_nonneg (x := w') (y := w), Real.exp_pos (γ * T)]
        exact (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans h2
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hw' hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hu_fixed : Φ u = u := by
    have h1 : Filter.Tendsto (fun n ↦ Φ^[n + 1] u₀) Filter.atTop (nhds u) :=
      (Filter.tendsto_add_atTop_iff_nat 1).2 hu_lim
    have h2 : Filter.Tendsto (fun n ↦ Φ^[n + 1] u₀) Filter.atTop (nhds (Φ u)) := by
      have hcomp := (hΦ_cont.tendsto u).comp hu_lim
      refine hcomp.congr fun n ↦ ?_
      rw [Function.comp_apply, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h2 h1
  refine ⟨u, hu_fixed, fun v hv ↦ ?_⟩
  have hbw := hcontract v u
  have hv' : Φ v = v := hv
  rw [hv', hu_fixed] at hbw
  have hbw0 : bieleckiDist T γ v u = 0 :=
    le_antisymm (by linarith) (bieleckiDist_nonneg hT v u)
  have hd0 : dist v u ≤ 0 := by
    simpa [hbw0] using dist_le_exp_mul_bieleckiDist hT hγ_pos.le v u
  exact dist_le_zero.1 hd0

private lemma picardFixedPt_restrict_eq {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    (V : ControlPotentialSpace) (ψ_ini : SpatialL2Space) :
    ∀ t : Set.Icc (0 : ℝ) T₁,
      (existsUnique_picardMapOn_fixedPt (hT₁.trans hT₁₂) V ψ_ini).choose
        ⟨t.1, t.2.1, t.2.2.trans hT₁₂⟩ =
      (existsUnique_picardMapOn_fixedPt hT₁ V ψ_ini).choose t := by
  let u₂ := (existsUnique_picardMapOn_fixedPt (hT₁.trans hT₁₂) V ψ_ini).choose
  have hu₂ : picardMapOn (hT₁.trans hT₁₂) V ψ_ini u₂ = u₂ :=
    (existsUnique_picardMapOn_fixedPt (hT₁.trans hT₁₂) V ψ_ini).choose_spec.1
  let u₂_rest : ContinuousMap (Set.Icc (0 : ℝ) T₁) SpatialL2Space :=
    { toFun := fun t ↦ u₂ ⟨t.1, t.2.1, t.2.2.trans hT₁₂⟩
      continuous_toFun := u₂.continuous.comp (Continuous.subtype_mk continuous_subtype_val _) }
  have hrest_fixed : picardMapOn hT₁ V ψ_ini u₂_rest = u₂_rest := by
    apply ContinuousMap.ext
    intro t
    have ht₂ := ContinuousMap.congr_fun hu₂ ⟨t.1, t.2.1, t.2.2.trans hT₁₂⟩
    dsimp [u₂_rest, picardMapOn] at ht₂ ⊢
    rw [← ht₂]
    congr 1
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hτ
    have hτ₁ : τ ∈ Set.Icc (0 : ℝ) T₁ := ⟨hτ.1, hτ.2.trans t.2.2⟩
    have hτ₂ : τ ∈ Set.Icc (0 : ℝ) T₂ := ⟨hτ.1, hτ₁.2.trans hT₁₂⟩
    rw [clampIcc_of_mem hT₁ u₂_rest hτ₁, clampIcc_of_mem (hT₁.trans hT₁₂) u₂ hτ₂]
    rfl
  have heq :=
    (existsUnique_picardMapOn_fixedPt hT₁ V ψ_ini).choose_spec.2 u₂_rest hrest_fixed
  exact fun t ↦ ContinuousMap.congr_fun heq t

/-- Global existence and uniqueness of a Duhamel mild solution in
$C(\mathbb{R}_0^+, L^2(\mathbb{R}))$ for every control potential
$V \in C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ and initial state
$\psi_{\mathrm{ini}} \in L^2(\mathbb{R})$. -/
theorem existsUnique_mildSchrodingerSol
    (V : ControlPotentialSpace) (ψ_ini : SpatialL2Space) :
    ∃! ψ : WaveTrajectorySpace, IsMildSchrodingerSol V ψ_ini ψ := by
  let ψ_fun : Set.Ici (0 : ℝ) → SpatialL2Space := fun t ↦
    (existsUnique_picardMapOn_fixedPt (by linarith [Set.mem_Ici.mp t.2] : 0 ≤ t.1 + 1)
      V ψ_ini).choose ⟨t.1, Set.mem_Ici.mp t.2, by linarith⟩
  have hψ_eq_on : ∀ (T : ℝ) (hT : 0 ≤ T) (t : Set.Ici (0 : ℝ)) (htT : t.1 ≤ T),
      ψ_fun t =
        (existsUnique_picardMapOn_fixedPt hT V ψ_ini).choose
          ⟨t.1, Set.mem_Ici.mp t.2, htT⟩ := by
    intro T hT t htT
    have ht0 : 0 ≤ t.1 := Set.mem_Ici.mp t.2
    have h1 := picardFixedPt_restrict_eq (by linarith : 0 ≤ t.1 + 1)
      (le_max_left (t.1 + 1) T) V ψ_ini ⟨t.1, ht0, by linarith⟩
    have h2 := picardFixedPt_restrict_eq hT (le_max_right (t.1 + 1) T) V ψ_ini ⟨t.1, ht0, htT⟩
    exact h1.symm.trans h2
  have hψ_cont : Continuous ψ_fun := by
    refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
    let T : ℝ := t₀.1 + 1
    have hT : 0 ≤ T := by linarith [Set.mem_Ici.mp t₀.2]
    let g : Set.Ici (0 : ℝ) → SpatialL2Space := fun t ↦
      (existsUnique_picardMapOn_fixedPt hT V ψ_ini).choose
        ⟨min t.1 T, le_min (Set.mem_Ici.mp t.2) hT, min_le_right _ _⟩
    have hg_cont : Continuous g :=
      (existsUnique_picardMapOn_fixedPt hT V ψ_ini).choose.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _)
    refine hg_cont.continuousAt.congr ?_
    have hopen : IsOpen {t : Set.Ici (0 : ℝ) | t.1 < T} :=
      isOpen_Iio.preimage continuous_subtype_val
    filter_upwards [hopen.mem_nhds (by dsimp [T]; linarith)] with t ht
    have ht_le : t.1 ≤ T := le_of_lt ht
    dsimp [g]
    simp only [min_eq_left ht_le]
    exact (hψ_eq_on T hT t ht_le).symm
  let ψ : WaveTrajectorySpace := ⟨ψ_fun, hψ_cont⟩
  have hψ_sol : IsMildSchrodingerSol V ψ_ini ψ := by
    rw [isMildSchrodingerSol_iff]
    intro t
    have ht0 : 0 ≤ t.1 := Set.mem_Ici.mp t.2
    let T : ℝ := t.1 + 1
    have hT : 0 ≤ T := by linarith
    let u_T := (existsUnique_picardMapOn_fixedPt hT V ψ_ini).choose
    have hu_T : picardMapOn hT V ψ_ini u_T = u_T :=
      (existsUnique_picardMapOn_fixedPt hT V ψ_ini).choose_spec.1
    have ht_eq : ψ t = u_T ⟨t.1, ht0, by dsimp [T]; linarith⟩ :=
      hψ_eq_on T hT t (by dsimp [T]; linarith)
    rw [ht_eq, ← ContinuousMap.congr_fun hu_T ⟨t.1, ht0, by dsimp [T]; linarith⟩]
    dsimp [picardMapOn]
    congr 1
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht0] at hτ
    have hτT : τ ∈ Set.Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans (by dsimp [T]; linarith)⟩
    rw [clampIcc_of_mem hT u_T hτT]
    have hmax : (⟨max τ 0, Set.mem_Ici.mpr (le_max_right _ _)⟩ : Set.Ici (0 : ℝ)) = ⟨τ, hτ.1⟩ := by
      ext
      exact max_eq_left hτ.1
    rw [hmax]
    congr 2
    exact (hψ_eq_on T hT ⟨τ, hτ.1⟩ hτT.2).symm
  refine ⟨ψ, hψ_sol, fun φ hφ ↦ ?_⟩
  dsimp only at hφ
  rw [isMildSchrodingerSol_iff] at hφ
  apply ContinuousMap.ext
  intro t
  have ht0 : 0 ≤ t.1 := Set.mem_Ici.mp t.2
  let φ_T : ContinuousMap (Set.Icc (0 : ℝ) t.1) SpatialL2Space :=
    { toFun := fun s ↦ φ ⟨s.1, s.2.1⟩
      continuous_toFun := φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _) }
  have hφ_fixed : picardMapOn ht0 V ψ_ini φ_T = φ_T := by
    apply ContinuousMap.ext
    intro s
    have hs := hφ ⟨s.1, s.2.1⟩
    dsimp [φ_T, picardMapOn]
    rw [hs]
    congr 1
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le s.2.1] at hτ
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) t.1 := ⟨hτ.1, hτ.2.trans s.2.2⟩
    rw [clampIcc_of_mem ht0 φ_T hτ_mem]
    have hmax : (⟨max τ 0, le_max_right _ _⟩ : Set.Ici (0 : ℝ)) = ⟨τ, hτ.1⟩ := by
      ext
      exact max_eq_left hτ.1
    rw [hmax]
    rfl
  have hφ_eq := (existsUnique_picardMapOn_fixedPt ht0 V ψ_ini).choose_spec.2 φ_T hφ_fixed
  have h1 : φ t = φ_T ⟨t.1, ht0, le_rfl⟩ := rfl
  rw [h1, hφ_eq, ← hψ_eq_on t.1 ht0 t le_rfl]
  rfl

/-- Every control $V \in C_{\mathrm{hom}}^{x_l, x_r}$ admits a unique global Duhamel mild solution
$\psi \in C(\mathbb{R}_0^+, L^2(\mathbb{R}))$, and its potential multiplication term vanishes
almost everywhere on $(-\infty, x_l) \cup (x_r, +\infty)$ for every $t \ge 0$. -/
theorem existsUnique_mildSchrodingerSol_of_mem_homogeneousControlSet
    {x_l x_r : ℝ} {V : ControlPotentialSpace} (hV : V ∈ homogeneousControlSet x_l x_r)
    (ψ_ini : SpatialL2Space) :
    ∃! ψ : WaveTrajectorySpace, IsMildSchrodingerSol V ψ_ini ψ ∧
      ∀ t : Set.Ici (0 : ℝ),
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l ∪ Set.Ioi x_r)),
          (mulPotentialL2 (V t) (ψ t) : ℝ → ℂ) x = 0 := by
  obtain ⟨ψ, hψ_sol, hψ_uniq⟩ := existsUnique_mildSchrodingerSol V ψ_ini
  have hzero : ∀ (φ : WaveTrajectorySpace) (t : Set.Ici (0 : ℝ)),
      ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l ∪ Set.Ioi x_r)),
        (mulPotentialL2 (V t) (φ t) : ℝ → ℂ) x = 0 := by
    intro φ t
    have hmul := MeasureTheory.ae_restrict_of_ae (μ := MeasureTheory.volume)
      (s := Set.Iio x_l ∪ Set.Ioi x_r) (coeFn_mulPotentialL2 (V t) (φ t))
    filter_upwards [hmul, (mem_homogeneousControlSet_iff x_l x_r V).1 hV t] with x hxm hxV
    rw [hxm, hxV, Complex.ofReal_zero, zero_mul]
  exact ⟨ψ, ⟨hψ_sol, hzero ψ⟩, fun φ ⟨hφ_sol, _⟩ ↦ hψ_uniq φ hφ_sol⟩

/-- Every control $V \in C^{x_l, x_r}$ admits a unique global Duhamel mild solution
$\psi \in C(\mathbb{R}_0^+, L^2(\mathbb{R}))$, and its potential multiplication term reduces to
constant scalar multiplication on $(-\infty, x_l)$ and $(x_r, +\infty)$ for every $t \ge 0$. -/
theorem existsUnique_mildSchrodingerSol_of_mem_exteriorConstantControlSet
    {x_l x_r : ℝ} {V : ControlPotentialSpace} (hV : V ∈ exteriorConstantControlSet x_l x_r)
    (ψ_ini : SpatialL2Space) :
    ∃! ψ : WaveTrajectorySpace, IsMildSchrodingerSol V ψ_ini ψ ∧
      ∀ t : Set.Ici (0 : ℝ),
        (∃ c_l : ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l)),
          (mulPotentialL2 (V t) (ψ t) : ℝ → ℂ) x = (c_l : ℂ) * (ψ t : ℝ → ℂ) x) ∧
        (∃ c_r : ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi x_r)),
          (mulPotentialL2 (V t) (ψ t) : ℝ → ℂ) x = (c_r : ℂ) * (ψ t : ℝ → ℂ) x) := by
  obtain ⟨ψ, hψ_sol, hψ_uniq⟩ := existsUnique_mildSchrodingerSol V ψ_ini
  have hext : ∀ (φ : WaveTrajectorySpace) (t : Set.Ici (0 : ℝ)),
      (∃ c_l : ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l)),
        (mulPotentialL2 (V t) (φ t) : ℝ → ℂ) x = (c_l : ℂ) * (φ t : ℝ → ℂ) x) ∧
      (∃ c_r : ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi x_r)),
        (mulPotentialL2 (V t) (φ t) : ℝ → ℂ) x = (c_r : ℂ) * (φ t : ℝ → ℂ) x) := by
    intro φ t
    obtain ⟨⟨c_l, hc_l⟩, ⟨c_r, hc_r⟩⟩ := (mem_exteriorConstantControlSet_iff x_l x_r V).1 hV t
    refine ⟨⟨c_l, ?_⟩, ⟨c_r, ?_⟩⟩
    · have hmul := MeasureTheory.ae_restrict_of_ae (μ := MeasureTheory.volume)
        (s := Set.Iio x_l) (coeFn_mulPotentialL2 (V t) (φ t))
      filter_upwards [hmul, hc_l] with x hxm hxV
      rw [hxm, hxV]
    · have hmul := MeasureTheory.ae_restrict_of_ae (μ := MeasureTheory.volume)
        (s := Set.Ioi x_r) (coeFn_mulPotentialL2 (V t) (φ t))
      filter_upwards [hmul, hc_r] with x hxm hxV
      rw [hxm, hxV]
  exact ⟨ψ, ⟨hψ_sol, hext ψ⟩, fun φ ⟨hφ_sol, _⟩ ↦ hψ_uniq φ hφ_sol⟩

end Papers.arxiv_2403_14436
