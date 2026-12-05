module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2406_09941.RotatingFrame
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic ODEs, Semi-Lagrangian Backtracing, and Global Flows (`arXiv:2406.09941`)

Formalizes the physical-frame and rotating-frame Vlasov characteristic ODEs, conservation of the
distribution function along characteristic trajectories, semi-Lagrangian backward characteristic
formulas, and global two-parameter Lipschitz flows `physVlasovFlow` and `rotVlasovFlow`.

## Main declarations

- `IsPhysicalVlasovCharOn`, `IsRotatingVlasovCharOn`,
  `isPhysicalVlasovCharOn_zAxis_iff_isRotatingVlasovCharOn`, `const_along_physicalVlasovChar`,
  `const_along_rotatingVlasovChar`.
- `backtracing_value_physical`, `backtracing_value_rotating`, `backtracing_trajectory_physical`,
  `backtracing_trajectory_rotating`.
- `physVlasovAutoField`, `physVlasovLipConst`, `physVlasovFlow`, `rotVlasovFlow`,
  `rotVlasovFlow_comp`, `hasDerivAt_rotVlasovFlow`, `isRotatingVlasovCharOn_rotVlasovFlow`,
  `eq_rotVlasovFlow_of_isRotatingVlasovCharOn`, `rotVlasovFlow_eq_add_integral`,
  `norm_rotVlasovFlow_sub_le`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 2.2
  (`\label{subsec:SemiLagrangianMethod}`, `\label{num:equ:VlasovEquationCharacteristics}`,
  `\label{num:equ:BacktracingValue}`,
  `\label{num:equ:VlasovEquationCharacteristicsRotatingFrame}`, lines 388–470) and Section 3.3
  (`\label{num:equ:RotatingGridFlowMapsSplittings}`, lines 733–783).

-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

private lemma hasDerivAt_comp3 {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H : E₁ × E₂ × ℝ → ℝ} {X : ℝ → E₁} {V : ℝ → E₂} {T : ℝ → ℝ} {dx : E₁} {dv : E₂} {dt s : ℝ}
    (hH : DifferentiableAt ℝ H (X s, V s, T s))
    (hX : HasDerivAt X dx s) (hV : HasDerivAt V dv s) (hT : HasDerivAt T dt s) :
    HasDerivAt (fun r ↦ H (X r, V r, T r))
      (fderiv ℝ (fun y ↦ H (y, V s, T s)) (X s) dx +
        fderiv ℝ (fun w ↦ H (X s, w, T s)) (V s) dv +
        dt * deriv (fun r ↦ H (X s, V s, r)) (T s)) s := by
  have hcomp := hH.hasFDerivAt.comp_hasDerivAt s (hX.prodMk (hV.prodMk hT))
  have hx_hd := hH.hasFDerivAt.comp (X s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (X s) (V s, T s))
  have hvt := hH.hasFDerivAt.comp (V s, T s) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (X s) (V s, T s))
  have hv_hd := hvt.comp (V s) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (V s) (T s))
  have ht_hd := hvt.comp_hasDerivAt (T s)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (V s) (T s)).hasDerivAt
  have hx : fderiv ℝ (fun y ↦ H (y, V s, T s)) (X s) =
      fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inl ℝ E₁ (E₂ × ℝ) := hx_hd.fderiv
  have hv : fderiv ℝ (fun w ↦ H (X s, w, T s)) (V s) =
      (fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inr ℝ E₁ (E₂ × ℝ)).comp
        (ContinuousLinearMap.inl ℝ E₂ ℝ) := hv_hd.fderiv
  have ht : deriv (fun r ↦ H (X s, V s, r)) (T s) =
      (fderiv ℝ H (X s, V s, T s) ∘SL ContinuousLinearMap.inr ℝ E₁ (E₂ × ℝ)) (0, 1) := ht_hd.deriv
  refine hcomp.congr_deriv ?_
  have hsplit : (dx, dv, dt) =
      (dx, (0 : E₂), (0 : ℝ)) + ((0 : E₁), dv, (0 : ℝ)) + dt • ((0 : E₁), (0 : E₂), (1 : ℝ)) := by
    ext <;> simp
  rw [hx, hv, ht, hsplit, map_add, map_add, map_smul, smul_eq_mul]; rfl


/-! ### 4. Characteristic ODEs, semi-Lagrangian backtracing, and global two-time flows -/

/-- Characteristic ODE system for the physical Vlasov equation on `I`:
`X'(t) = V(t)` and `V'(t) = qm • (E(X(t), t) + V(t) × B₀)`. -/
def IsPhysicalVlasovCharOn (qm : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (X V : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, HasDerivAt X (V t) t ∧ HasDerivAt V (qm • (E (X t) t + euclidCross (V t) B₀)) t
theorem isPhysicalVlasovCharOn_def (qm : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (X V : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsPhysicalVlasovCharOn qm B₀ E I X V ↔ ∀ t ∈ I,
      HasDerivAt X (V t) t ∧ HasDerivAt V (qm • (E (X t) t + euclidCross (V t) B₀)) t := Iff.rfl

/-- Characteristic ODE system for the rotating-frame Vlasov equation on `I`:
`X'(t) = D_ω(t)⁻¹ V(t)` and `V'(t) = D_ω(t) (qm • E(X(t), t))`. -/
def IsRotatingVlasovCharOn (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (X V : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, HasDerivAt X ((cyclotronRotEquiv ω t).symm (V t)) t ∧
    HasDerivAt V (cyclotronRotEquiv ω t (qm • E (X t) t)) t
theorem isRotatingVlasovCharOn_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (X V : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsRotatingVlasovCharOn qm ω E I X V ↔ ∀ t ∈ I,
      HasDerivAt X ((cyclotronRotEquiv ω t).symm (V t)) t ∧
      HasDerivAt V (cyclotronRotEquiv ω t (qm • E (X t) t)) t := Iff.rfl

/-- Exact correspondence between physical characteristics `(X t, V t)` in a constant axial
magnetic field `zAxisVec B₀` and rotating `(X t, cyclotronRotEquiv (qm * B₀) t (V t))`. -/
theorem isPhysicalVlasovCharOn_zAxis_iff_isRotatingVlasovCharOn (qm B₀ : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ)
    (X V : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsPhysicalVlasovCharOn qm (zAxisVec B₀) E I X V ↔
      IsRotatingVlasovCharOn qm (qm * B₀) E I X
        (fun t ↦ cyclotronRotEquiv (qm * B₀) t (V t)) := by
  let ω := qm * B₀; refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hX, hV⟩ := h t ht
    refine ⟨by simpa [ω] using hX, (hasDerivAt_cyclotronRotEquiv_comp ω t hV).congr_deriv ?_⟩
    rw [smul_add, ← euclidCross_smul_right, zAxisVec_smul, map_add]; abel
  · obtain ⟨hX, hVRot⟩ := h t ht; refine ⟨by simpa [ω] using hX, ?_⟩
    have hV_eq : V = fun s ↦ (cyclotronRotEquiv ω s).symm (cyclotronRotEquiv ω s (V s)) := by
      funext s; simp
    have hcomp := hasDerivAt_cyclotronRotEquiv_symm_comp ω t hVRot
    rw [hV_eq]; refine hcomp.congr_deriv ?_
    change euclidCross ((cyclotronRotEquiv ω t).symm (cyclotronRotEquiv ω t (V t))) (zAxisVec ω) +
        (cyclotronRotEquiv ω t).symm (cyclotronRotEquiv ω t (qm • E (X t) t)) =
      qm • (E (X t) t +
        euclidCross ((cyclotronRotEquiv ω t).symm (cyclotronRotEquiv ω t (V t))) (zAxisVec B₀))
    simp only [LinearIsometryEquiv.symm_apply_apply]
    rw [smul_add, ← euclidCross_smul_right, zAxisVec_smul]; abel

private lemma const_along_char_aux {I : Set ℝ} {X V : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {dX dV : ℝ → EuclideanSpace ℝ (Fin 3)} (hI : Convex ℝ I)
    (hchar : ∀ s ∈ I, DifferentiableAt ℝ (fun xvt : EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) × ℝ ↦ f xvt.1 xvt.2.1 xvt.2.2) (X s, V s, s) ∧
      HasDerivAt X (dX s) s ∧ HasDerivAt V (dV s) s ∧
      deriv (f (X s) (V s)) s + fderiv ℝ (fun y ↦ f y (V s) s) (X s) (dX s) +
        fderiv ℝ (fun w ↦ f (X s) w s) (V s) (dV s) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f (X t₁) (V t₁) t₁ = f (X t₂) (V t₂) t₂ := by
  have hderiv : ∀ s ∈ I, HasDerivWithinAt (fun r ↦ f (X r) (V r) r) 0 I s := fun s hs ↦ by
    obtain ⟨hdiff, hX, hV, hpde⟩ := hchar s hs
    have hd := hasDerivAt_comp3 (H := fun xvt : EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) × ℝ ↦ f xvt.1 xvt.2.1 xvt.2.2) hdiff hX hV (hasDerivAt_id s)
    refine (hd.congr_deriv ?_).hasDerivWithinAt
    change fderiv ℝ (fun y ↦ f y (V s) s) (X s) (dX s) +
      fderiv ℝ (fun w ↦ f (X s) w s) (V s) (dV s) + 1 * deriv (f (X s) (V s)) s = 0
    linarith [hpde]
  have hmvt := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (C := 0) (fun _ _ ↦ by simp)
    ht₂ ht₁
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt

/-- Any classical solution `f` of `IsSpeciesVlasovOn` in a constant magnetic field `B₀` is
conserved along physical characteristic curves `(X, V)` on any convex time set `I`. -/
theorem const_along_physicalVlasovChar {qm : ℝ} {B₀ : EuclideanSpace ℝ (Fin 3)}
    {E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {X V : ℝ → EuclideanSpace ℝ (Fin 3)} (hI : Convex ℝ I)
    (hf : IsSpeciesVlasovOn qm E (fun _ _ ↦ B₀) I f) (hchar : IsPhysicalVlasovCharOn qm B₀ E I X V)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) : f (X t₁) (V t₁) t₁ = f (X t₂) (V t₂) t₂ :=
  const_along_char_aux hI (fun s hs ↦ ⟨(hf (X s) (V s) s hs).1, (hchar s hs).1, (hchar s hs).2,
    (hf (X s) (V s) s hs).2⟩) ht₁ ht₂

/-- Any classical solution `fRot` of `IsRotatingFrameVlasovOn` is conserved along rotating-frame
characteristic curves `(X, V)` on any convex time set `I`. -/
theorem const_along_rotatingVlasovChar {qm ω : ℝ}
    {E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    {fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {X V : ℝ → EuclideanSpace ℝ (Fin 3)} (hI : Convex ℝ I)
    (hfRot : IsRotatingFrameVlasovOn qm ω E I fRot) (hchar : IsRotatingVlasovCharOn qm ω E I X V)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    fRot (X t₁) (V t₁) t₁ = fRot (X t₂) (V t₂) t₂ :=
  const_along_char_aux hI (fun s hs ↦ ⟨(hfRot (X s) (V s) s hs).1, (hchar s hs).1, (hchar s hs).2,
    (hfRot (X s) (V s) s hs).2⟩) ht₁ ht₂

/-- Semi-Lagrangian backtracing formula in the physical frame: `f(x, v, h) = f₀(X(0), V(0))`. -/
theorem backtracing_value_physical {qm h : ℝ} {B₀ x v : EuclideanSpace ℝ (Fin 3)}
    {E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {X V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : IsSpeciesVlasovOn qm E (fun _ _ ↦ B₀) (uIcc 0 h) f)
    (hchar : IsPhysicalVlasovCharOn qm B₀ E (uIcc 0 h) X V)
    (hinit : ∀ x' v', f x' v' 0 = f₀ x' v') (hX : X h = x) (hV : V h = v) :
    f x v h = f₀ (X 0) (V 0) := by
  rw [← hX, ← hV,
    const_along_physicalVlasovChar (convex_uIcc 0 h) hf hchar right_mem_uIcc left_mem_uIcc, hinit]

/-- Semi-Lagrangian backtracing in the rotating frame: `fRot(x, vTilde, h) = f₀(X(0), V(0))`. -/
theorem backtracing_value_rotating {qm ω h : ℝ} {x vTilde : EuclideanSpace ℝ (Fin 3)}
    {E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {fRot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {f₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {X V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hfRot : IsRotatingFrameVlasovOn qm ω E (uIcc 0 h) fRot)
    (hchar : IsRotatingVlasovCharOn qm ω E (uIcc 0 h) X V)
    (hinit : ∀ x' v', fRot x' v' 0 = f₀ x' v') (hX : X h = x) (hV : V h = vTilde) :
    fRot x vTilde h = f₀ (X 0) (V 0) := by
  rw [← hX, ← hV,
    const_along_rotatingVlasovChar (convex_uIcc 0 h) hfRot hchar right_mem_uIcc left_mem_uIcc,
    hinit]

/-- Integral backtracing equations for physical Vlasov characteristics from `t = h` to `t = 0`. -/
theorem backtracing_trajectory_physical {qm h : ℝ} {B₀ : EuclideanSpace ℝ (Fin 3)}
    {E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {X V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hchar : IsPhysicalVlasovCharOn qm B₀ E (uIcc h 0) X V)
    (hintE : IntervalIntegrable (fun t ↦ E (X t) t) volume h 0) :
    X 0 = X h + ∫ t in h..0, V t ∧
    V 0 = V h + ∫ t in h..0, qm • (E (X t) t + euclidCross (V t) B₀) := by
  have hV_cont : ContinuousOn V (uIcc h 0) := HasDerivAt.continuousOn fun t ht ↦ (hchar t ht).2
  have hcross_int : IntervalIntegrable (fun t ↦ euclidCross (V t) B₀) volume h 0 :=
    (continuous_euclidCross.comp_continuousOn
      (hV_cont.prodMk continuousOn_const)).intervalIntegrable
  have hX_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hchar t ht).1) hV_cont.intervalIntegrable
  have hV_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hchar t ht).2) ((hintE.add hcross_int).smul qm)
  rw [hX_eq, hV_eq]; exact ⟨(add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm⟩

/-- Integral backtracing equations for rotating-frame Vlasov characteristics from `t = h` to `0`. -/
theorem backtracing_trajectory_rotating {qm ω h : ℝ}
    {E : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {X V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hchar : IsRotatingVlasovCharOn qm ω E (uIcc h 0) X V)
    (hcontE : ContinuousOn (fun t ↦ E (X t) t) (uIcc h 0)) :
    X 0 = X h + ∫ t in h..0, (cyclotronRotEquiv ω t).symm (V t) ∧
    V 0 = V h + ∫ t in h..0, cyclotronRotEquiv ω t (qm • E (X t) t) := by
  have hV_cont : ContinuousOn V (uIcc h 0) := HasDerivAt.continuousOn fun t ht ↦ (hchar t ht).2
  have hX_cont := continuousOn_cyclotronRotEquiv_symm_comp ω (uIcc h 0) hV_cont
  have hV_rot_cont := continuousOn_cyclotronRotEquiv_comp ω (uIcc h 0) (hcontE.const_smul qm)
  have hX_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hchar t ht).1) hX_cont.intervalIntegrable
  have hV_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hchar t ht).2) hV_rot_cont.intervalIntegrable
  rw [hX_eq, hV_eq]; exact ⟨(add_sub_cancel _ _).symm, (add_sub_cancel _ _).symm⟩

/-- Autonomous phase-space vector field `(x, v) ↦ (v, qm • E(x) + v × (ω e_z))` governing
physical Vlasov characteristics in an autonomous electric field `E` and axial magnetic field. -/
noncomputable def physVlasovAutoField (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.2, qm • E z.1 + euclidCross z.2 (zAxisVec ω))
theorem physVlasovAutoField_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    physVlasovAutoField qm ω E z = (z.2, qm • E z.1 + euclidCross z.2 (zAxisVec ω)) := rfl

/-- Global Lipschitz constant `max 1 (|qm| * KE + |ω|)` of `physVlasovAutoField`. -/
noncomputable def physVlasovLipConst (qm ω : ℝ) (KE : ℝ≥0) : ℝ≥0 := max 1 (‖qm‖₊ * KE + ‖ω‖₊)
theorem physVlasovLipConst_def (qm ω : ℝ) (KE : ℝ≥0) :
    physVlasovLipConst qm ω KE = max 1 (‖qm‖₊ * KE + ‖ω‖₊) := rfl

/-- Global Lipschitz continuity of `physVlasovAutoField` whenever `E` is `KE`-Lipschitz. -/
theorem lipschitzWith_physVlasovAutoField (qm ω : ℝ)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {KE : ℝ≥0}
    (hE : LipschitzWith KE E) :
    LipschitzWith (physVlasovLipConst qm ω KE) (physVlasovAutoField qm ω E) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  simp only [dist_eq_norm, physVlasovAutoField_def, Prod.fst_sub, Prod.snd_sub, Prod.norm_def,
    physVlasovLipConst_def, NNReal.coe_max, NNReal.coe_one, NNReal.coe_add, NNReal.coe_mul,
    coe_nnNorm, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · calc ‖z₁.2 - z₂.2‖ = 1 * ‖z₁.2 - z₂.2‖ := (one_mul _).symm
      _ ≤ max 1 (|qm| * (KE : ℝ) + |ω|) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ :=
        mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _)
          (le_trans zero_le_one (le_max_left _ _))
  · have hsub : qm • E z₁.1 + euclidCross z₁.2 (zAxisVec ω) -
        (qm • E z₂.1 + euclidCross z₂.2 (zAxisVec ω)) =
        qm • (E z₁.1 - E z₂.1) + euclidCross (z₁.2 - z₂.2) (zAxisVec ω) := by
      rw [smul_sub, euclidCross_sub_left]; abel
    have hE_le : ‖E z₁.1 - E z₂.1‖ ≤ (KE : ℝ) * ‖z₁.1 - z₂.1‖ := by
      simpa only [dist_eq_norm] using hE.dist_le_mul z₁.1 z₂.1
    calc ‖qm • E z₁.1 + euclidCross z₁.2 (zAxisVec ω) -
          (qm • E z₂.1 + euclidCross z₂.2 (zAxisVec ω))‖
        ≤ ‖qm • (E z₁.1 - E z₂.1)‖ + ‖euclidCross (z₁.2 - z₂.2) (zAxisVec ω)‖ := by
          rw [hsub]; exact norm_add_le _ _
      _ ≤ |qm| * ((KE : ℝ) * ‖z₁.1 - z₂.1‖) + |ω| * ‖z₁.2 - z₂.2‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_left hE_le (abs_nonneg qm))
            (norm_euclidCross_zAxisVec_le (z₁.2 - z₂.2) ω)
      _ ≤ (|qm| * (KE : ℝ) + |ω|) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ := by
          have hqmK : 0 ≤ |qm| * (KE : ℝ) := mul_nonneg (abs_nonneg qm) KE.coe_nonneg
          linarith [mul_le_mul_of_nonneg_left (le_max_left ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖) hqmK,
            mul_le_mul_of_nonneg_left (le_max_right ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖) (abs_nonneg ω)]
      _ ≤ max 1 (|qm| * (KE : ℝ) + |ω|) * max ‖z₁.1 - z₂.1‖ ‖z₁.2 - z₂.2‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_max_of_le_left (norm_nonneg _))

/-- Global one-parameter physical Vlasov characteristic flow for a globally Lipschitz autonomous
electric field `E`. -/
noncomputable def physVlasovFlow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0} (hE : LipschitzWith KE E) :
    Flow ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (physVlasovAutoField qm ω E) (lipschitzWith_physVlasovAutoField qm ω hE)
theorem physVlasovFlow_def (qm ω : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {KE : ℝ≥0} (hE : LipschitzWith KE E) :
    physVlasovFlow qm ω E hE = TauCeti.flowOfLipschitz (physVlasovAutoField qm ω E)
      (lipschitzWith_physVlasovAutoField qm ω hE) := rfl

/-- Exact two-time-parameter rotating-frame characteristic flow `φ_{t₁, t₀}` advancing phase-space
states `(x, vTilde)` from initial time `t₀` to final time `t₁`. -/
noncomputable def rotVlasovFlow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  ((physVlasovFlow qm ω E hE (t₁ - t₀) (z.1, (cyclotronRotEquiv ω t₀).symm z.2)).1,
    cyclotronRotEquiv ω t₁
      (physVlasovFlow qm ω E hE (t₁ - t₀) (z.1, (cyclotronRotEquiv ω t₀).symm z.2)).2)
theorem rotVlasovFlow_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVlasovFlow qm ω E hE t₁ t₀ z =
      ((physVlasovFlow qm ω E hE (t₁ - t₀) (z.1, (cyclotronRotEquiv ω t₀).symm z.2)).1,
        cyclotronRotEquiv ω t₁
          (physVlasovFlow qm ω E hE (t₁ - t₀) (z.1, (cyclotronRotEquiv ω t₀).symm z.2)).2) := rfl

@[simp] theorem rotVlasovFlow_self (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVlasovFlow qm ω E hE t₀ t₀ z = z := by ext <;> simp [rotVlasovFlow_def]

/-- `rotVlasovFlow` is independent of the chosen Lipschitz constant `KE` for `E`. -/
theorem rotVlasovFlow_congr (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE KE' : ℝ≥0}
    (hE : LipschitzWith KE E) (hE' : LipschitzWith KE' E) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVlasovFlow qm ω E hE t₁ t₀ z = rotVlasovFlow qm ω E hE' t₁ t₀ z := by
  have hflow : physVlasovFlow qm ω E hE = physVlasovFlow qm ω E hE' := TauCeti.flowOfLipschitz_congr
    (lipschitzWith_physVlasovAutoField qm ω hE) (lipschitzWith_physVlasovAutoField qm ω hE')
  simp only [rotVlasovFlow_def, hflow]

/-- Two-parameter non-autonomous cocycle property `φ_{t₂, t₁}(φ_{t₁, t₀}(z)) = φ_{t₂, t₀}(z)`. -/
theorem rotVlasovFlow_comp (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₂ t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVlasovFlow qm ω E hE t₂ t₁ (rotVlasovFlow qm ω E hE t₁ t₀ z) =
      rotVlasovFlow qm ω E hE t₂ t₀ z := by
  simp only [rotVlasovFlow_def, LinearIsometryEquiv.symm_apply_apply, Prod.mk.eta,
    ← Flow.map_add, sub_add_sub_cancel]

private lemma hasDerivAt_physVlasovFlow_shifted (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (s t₀ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r ↦ physVlasovFlow qm ω E hE (r - t₀) w₀)
      (physVlasovAutoField qm ω E (physVlasovFlow qm ω E hE (s - t₀) w₀)) s := by
  have h0 : HasDerivAt (fun r ↦ physVlasovFlow qm ω E hE r w₀)
      (physVlasovAutoField qm ω E (physVlasovFlow qm ω E hE (s - t₀) w₀)) (s - t₀) := by
    simpa only [physVlasovFlow_def] using
      TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_physVlasovAutoField qm ω hE) w₀ (s - t₀)
  exact (h0.scomp s ((hasDerivAt_id s).sub_const t₀)).congr_deriv (one_smul ℝ _)

/-- Every trajectory `s ↦ rotVlasovFlow qm ω E hE s t₀ z` solves the rotating-frame characteristic
ODE system everywhere in time. -/
theorem hasDerivAt_rotVlasovFlow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (s t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r ↦ rotVlasovFlow qm ω E hE r t₀ z)
      ((cyclotronRotEquiv ω s).symm (rotVlasovFlow qm ω E hE s t₀ z).2,
        cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1)) s := by
  let w₀ := (z.1, (cyclotronRotEquiv ω t₀).symm z.2)
  have hphys := hasDerivAt_physVlasovFlow_shifted qm ω E hE s t₀ w₀
  have hX' : HasDerivAt (fun r ↦ (rotVlasovFlow qm ω E hE r t₀ z).1)
      ((cyclotronRotEquiv ω s).symm (rotVlasovFlow qm ω E hE s t₀ z).2) s :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s hphys).congr_deriv
      (by simp [rotVlasovFlow_def, physVlasovAutoField_def, w₀])
  have hV_raw : HasDerivAt (fun r ↦ (physVlasovFlow qm ω E hE (r - t₀) w₀).2)
      (qm • E (physVlasovFlow qm ω E hE (s - t₀) w₀).1 +
        euclidCross (physVlasovFlow qm ω E hE (s - t₀) w₀).2 (zAxisVec ω)) s :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s hphys
  have hVrot : HasDerivAt
      (fun r ↦ cyclotronRotEquiv ω r (physVlasovFlow qm ω E hE (r - t₀) w₀).2)
      (cyclotronRotEquiv ω s (qm • E (physVlasovFlow qm ω E hE (s - t₀) w₀).1)) s := by
    refine (hasDerivAt_cyclotronRotEquiv_comp ω s hV_raw).congr_deriv ?_; rw [map_add]; abel
  exact hX'.prodMk hVrot

/-- Orbits of `rotVlasovFlow` satisfy `IsRotatingVlasovCharOn` on every time set `I`. -/
theorem isRotatingVlasovCharOn_rotVlasovFlow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (I : Set ℝ) (t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    IsRotatingVlasovCharOn qm ω (fun x _ ↦ E x) I
      (fun s ↦ (rotVlasovFlow qm ω E hE s t₀ z).1)
      (fun s ↦ (rotVlasovFlow qm ω E hE s t₀ z).2) := fun s _ ↦ by
  have hd := hasDerivAt_rotVlasovFlow qm ω E hE s t₀ z
  exact ⟨(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s hd,
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s hd⟩

/-- Uniqueness of rotating-frame characteristics: any solution `(X, V)` of `IsRotatingVlasovCharOn`
on `I ⊇ uIcc t₀ t₁` agrees at `t₁` with `rotVlasovFlow` from `(X t₀, V t₀)`. -/
theorem eq_rotVlasovFlow_of_isRotatingVlasovCharOn (qm ω : ℝ)
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {KE : ℝ≥0}
    (hE : LipschitzWith KE E) {I : Set ℝ} {X V : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hchar : IsRotatingVlasovCharOn qm ω (fun x _ ↦ E x) I X V)
    {t₀ t₁ : ℝ} (hI : uIcc t₀ t₁ ⊆ I) :
    (X t₁, V t₁) = rotVlasovFlow qm ω E hE t₁ t₀ (X t₀, V t₀) := by
  let Vphys : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ (cyclotronRotEquiv ω s).symm (V s)
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun τ ↦ (X (t₀ + τ), Vphys (t₀ + τ))
  have hγ : IsIntegralCurveOn γ (fun _ y ↦ physVlasovAutoField qm ω E y) (uIcc 0 (t₁ - t₀)) := by
    intro τ hτ
    have ht_mem : t₀ + τ ∈ uIcc t₀ t₁ := by
      rcases le_total t₀ t₁ with hle | hge
      · rw [uIcc_of_le (sub_nonneg.mpr hle)] at hτ; rw [uIcc_of_le hle]
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      · rw [uIcc_of_ge (sub_nonpos.mpr hge)] at hτ; rw [uIcc_of_ge hge]
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨hX, hV⟩ := hchar (t₀ + τ) (hI ht_mem)
    have hVphys_s : HasDerivAt Vphys
        (qm • E (X (t₀ + τ)) + euclidCross (Vphys (t₀ + τ)) (zAxisVec ω)) (t₀ + τ) := by
      refine (hasDerivAt_cyclotronRotEquiv_symm_comp ω (t₀ + τ) hV).congr_deriv ?_
      simp only [LinearIsometryEquiv.symm_apply_apply]; abel
    have hshift : HasDerivAt (fun r ↦ t₀ + r) 1 τ := (hasDerivAt_id τ).const_add t₀
    have hXτ := (hX.scomp τ hshift).congr_deriv (one_smul ℝ _)
    have hVτ := (hVphys_s.scomp τ hshift).congr_deriv (one_smul ℝ _)
    exact (hXτ.prodMk hVτ).hasDerivWithinAt
  have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
    (lipschitzWith_physVlasovAutoField qm ω hE) hγ le_rfl
  have h0 : γ 0 = (X t₀, (cyclotronRotEquiv ω t₀).symm (V t₀)) := by simp [γ, Vphys]
  have h1 : γ (t₁ - t₀) = (X t₁, (cyclotronRotEquiv ω t₁).symm (V t₁)) := by
    simp [γ, Vphys, add_sub_cancel]
  have heq' : (X t₁, (cyclotronRotEquiv ω t₁).symm (V t₁)) =
      physVlasovFlow qm ω E hE (t₁ - t₀) (X t₀, (cyclotronRotEquiv ω t₀).symm (V t₀)) := by
    rw [← h1, ← h0, physVlasovFlow_def]; exact heq
  have hfst := congrArg Prod.fst heq'
  have hsnd : V t₁ = cyclotronRotEquiv ω t₁
      (physVlasovFlow qm ω E hE (t₁ - t₀) (X t₀, (cyclotronRotEquiv ω t₀).symm (V t₀))).2 := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      congrArg (fun p ↦ cyclotronRotEquiv ω t₁ p.2) heq'
  exact Prod.ext hfst hsnd

/-- Spatial component of the exact integral formula for `rotVlasovFlow`. -/
theorem rotVlasovFlow_fst_eq_add_integral (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotVlasovFlow qm ω E hE t₁ t₀ z).1 =
      z.1 + ∫ s in t₀..t₁, (cyclotronRotEquiv ω s).symm (rotVlasovFlow qm ω E hE s t₀ z).2 := by
  have hchar := isRotatingVlasovCharOn_rotVlasovFlow qm ω E hE univ t₀ z
  have hV_cont : ContinuousOn (fun s ↦ (rotVlasovFlow qm ω E hE s t₀ z).2) (uIcc t₀ t₁) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hchar s (mem_univ s)).2.continuousAt).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hchar s (mem_univ s)).1)
    (continuousOn_cyclotronRotEquiv_symm_comp ω (uIcc t₀ t₁) hV_cont).intervalIntegrable
  rw [hftc, rotVlasovFlow_self]; exact (add_sub_cancel _ _).symm

/-- Velocity component of the exact integral formula for `rotVlasovFlow`. -/
theorem rotVlasovFlow_snd_eq_add_integral (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotVlasovFlow qm ω E hE t₁ t₀ z).2 =
      z.2 + ∫ s in t₀..t₁, cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1) := by
  have hchar := isRotatingVlasovCharOn_rotVlasovFlow qm ω E hE univ t₀ z
  have hX_cont : Continuous (fun s ↦ (rotVlasovFlow qm ω E hE s t₀ z).1) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hchar s (mem_univ s)).1.continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hchar s (mem_univ s)).2)
    (continuousOn_cyclotronRotEquiv_comp ω (uIcc t₀ t₁)
      ((hE.continuous.comp hX_cont).const_smul qm).continuousOn).intervalIntegrable
  rw [hftc, rotVlasovFlow_self]; exact (add_sub_cancel _ _).symm

/-- Componentwise exact integral equation for the two-time rotating-frame Vlasov flow
`rotVlasovFlow`. -/
theorem rotVlasovFlow_eq_add_integral (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVlasovFlow qm ω E hE t₁ t₀ z =
      (z.1 + ∫ s in t₀..t₁, (cyclotronRotEquiv ω s).symm (rotVlasovFlow qm ω E hE s t₀ z).2,
        z.2 + ∫ s in t₀..t₁,
          cyclotronRotEquiv ω s (qm • E (rotVlasovFlow qm ω E hE s t₀ z).1)) :=
  Prod.ext (rotVlasovFlow_fst_eq_add_integral qm ω E hE t₁ t₀ z)
    (rotVlasovFlow_snd_eq_add_integral qm ω E hE t₁ t₀ z)

/-- Exact Grönwall-Lipschitz stability bound for `rotVlasovFlow`:
`‖φ_{t₁, t₀}(z₁) - φ_{t₁, t₀}(z₂)‖ ≤ exp(L |t₁ - t₀|) ‖z₁ - z₂‖` with zero rotational overhead. -/
theorem norm_rotVlasovFlow_sub_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₁ t₀ : ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖rotVlasovFlow qm ω E hE t₁ t₀ z₁ - rotVlasovFlow qm ω E hE t₁ t₀ z₂‖ ≤
      Real.exp ((physVlasovLipConst qm ω KE : ℝ) * |t₁ - t₀|) * ‖z₁ - z₂‖ := by
  let u₁ := (z₁.1, (cyclotronRotEquiv ω t₀).symm z₁.2)
  let u₂ := (z₂.1, (cyclotronRotEquiv ω t₀).symm z₂.2)
  have hout : ‖rotVlasovFlow qm ω E hE t₁ t₀ z₁ - rotVlasovFlow qm ω E hE t₁ t₀ z₂‖ =
      ‖physVlasovFlow qm ω E hE (t₁ - t₀) u₁ - physVlasovFlow qm ω E hE (t₁ - t₀) u₂‖ := by
    simp only [rotVlasovFlow_def, Prod.fst_sub, Prod.snd_sub, Prod.norm_def, ← map_sub,
      LinearIsometryEquiv.norm_map, u₁, u₂]
  have hin : ‖u₁ - u₂‖ = ‖z₁ - z₂‖ := by
    simp only [u₁, u₂, Prod.fst_sub, Prod.snd_sub, Prod.norm_def, ← map_sub,
      LinearIsometryEquiv.norm_map]
  have hlip := (TauCeti.lipschitzWith_flowOfLipschitz
    (lipschitzWith_physVlasovAutoField qm ω hE) (t₁ - t₀)).dist_le_mul u₁ u₂
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le, ← physVlasovFlow_def,
    hin] at hlip
  rwa [hout]

end Papers.arxiv_2406_09941
