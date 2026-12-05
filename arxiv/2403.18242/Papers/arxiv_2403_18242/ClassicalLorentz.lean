module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Cian Luke
   Martin, Gabriele Tartaglino-Mazzucchelli, "Flows in the Space of Interacting Chiral Boson
   Theories", arXiv:2403.18242 (v3), https://arxiv.org/abs/2403.18242, DOI:
   https://doi.org/10.1103/PhysRevD.110.046005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18242.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Classical Lorentz Invariance for Interacting Chiral Boson Theories

Formalization of Section 2.1 of `arXiv:2403.18242v3`:
1. Single free Floreanini-Jackiw chiral boson: off-shell boost expansion, gauge fixing via FTC,
   and on-shell boost invariance of the EOM.
2. Multiple interacting bosons: boost invariance of the EOMs, integration to
   $\|\nabla_u V\|^2 - \|\nabla_v V\|^2 = \|u\|^2 - \|v\|^2$, reduction to
   `IsLorentzInvariantPDE`, purely chiral/anti-chiral collapse, and ModMax-Born-Infeld.
3. Lorentz-invariant observables, linearized equivalence, and all-orders flows.

Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_18242

open scoped RealInnerProductSpace

/-! ### 1. Single Free Chiral Boson -/

/-- Floreanini-Jackiw Lagrangian density $\frac{1}{2}(\dot{\phi}\phi' - \phi'^2)$. -/
noncomputable def fjLagrangian (φt φx : ℝ) : ℝ := (φt * φx - φx ^ 2) / 2

theorem fjLagrangian_def : fjLagrangian = fun φt φx ↦ (φt * φx - φx ^ 2) / 2 := by
  unfold fjLagrangian; rfl

@[simp]
theorem fjLagrangian_apply (φt φx : ℝ) : fjLagrangian φt φx = (φt * φx - φx ^ 2) / 2 := by
  unfold fjLagrangian; rfl

/-- Exact off-shell expansion of `fjLagrangian` under an infinitesimal Lorentz boost. -/
theorem fjLagrangian_boost_expansion (φt φx ε : ℝ) :
    fjLagrangian (φt + ε * φx) (φx + ε * φt) - fjLagrangian φt φx =
      (ε / 2) * (φt - φx) ^ 2 + (ε ^ 2 / 2) * (φx * φt - φt ^ 2) := by
  simp only [fjLagrangian_apply]; ring

/-- First-order Lorentz boost variation of `fjLagrangian` equals
$\frac{1}{2}(\dot{\phi}-\phi')^2$. -/
theorem fjLagrangian_boost_hasDerivAt (φt φx : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ fjLagrangian (φt + ε * φx) (φx + ε * φt))
      ((φt - φx) ^ 2 / 2) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ φt + ε * φx) φx 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const φx).const_add φt
  have h2 : HasDerivAt (fun ε : ℝ ↦ φx + ε * φt) φt 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const φt).const_add φx
  refine (((h1.fun_mul h2).fun_sub (h2.pow 2)).div_const 2 |>.congr_deriv
    (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ by simp [fjLagrangian_apply])

/-- Under a purely time-dependent shift $\phi(t,\theta) \mapsto \phi(t,\theta) + h(t)$,
`fjLagrangian` shifts by $\partial_\theta(\dot{h}(t)\phi(t,\theta)/2)$. -/
theorem fjLagrangian_timeShift_totalSpatialDeriv {φ : ℝ → ℝ → ℝ} {h : ℝ → ℝ} {t θ : ℝ}
    (hφt : DifferentiableAt ℝ (fun t' ↦ φ t' θ) t)
    (hφx : DifferentiableAt ℝ (φ t) θ) (hh : DifferentiableAt ℝ h t) :
    fjLagrangian (deriv (fun t' ↦ φ t' θ + h t') t) (deriv (fun θ' ↦ φ t θ' + h t) θ) -
        fjLagrangian (deriv (fun t' ↦ φ t' θ) t) (deriv (φ t) θ) =
      deriv h t * deriv (φ t) θ / 2 ∧
    HasDerivAt (fun θ' ↦ deriv h t * φ t θ' / 2) (deriv h t * deriv (φ t) θ / 2) θ := by
  have hdt : deriv (fun t' ↦ φ t' θ + h t') t = deriv (fun t' ↦ φ t' θ) t + deriv h t :=
    deriv_add hφt hh
  have hdx : deriv (fun θ' ↦ φ t θ' + h t) θ = deriv (φ t) θ := by simp
  refine ⟨by rw [hdt, hdx]; simp only [fjLagrangian_apply]; ring, ?_⟩
  simpa [mul_div_assoc] using (hφx.hasDerivAt.const_mul (deriv h t)).div_const 2

/-- The Euler-Lagrange equation $\partial_\theta(\dot{\phi} - \phi') = 0$ implies
$\dot{\phi} - \phi' = f(t)$ depends only on time $t$. -/
theorem fj_el_implies_time_fn {φ : ℝ → ℝ → ℝ}
    (hdiff : ∀ t θ, DifferentiableAt ℝ (fun θ' ↦ deriv (fun t' ↦ φ t' θ') t - deriv (φ t) θ') θ)
    (hel : ∀ t θ, deriv (fun θ' ↦ deriv (fun t' ↦ φ t' θ') t - deriv (φ t) θ') θ = 0) :
    ∃ f : ℝ → ℝ, ∀ t θ, deriv (fun t' ↦ φ t' θ) t - deriv (φ t) θ = f t :=
  ⟨fun t ↦ deriv (fun t' ↦ φ t' 0) t - deriv (φ t) 0, fun t θ ↦
    is_const_of_deriv_eq_zero (fun θ' ↦ hdiff t θ') (hel t) θ 0⟩

/-- Gauge shift $h(t) = \int_0^t f(s)\,ds$ eliminating a time-dependent gauge mode $f(t)$. -/
noncomputable def fjGaugeShift (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, f s

theorem fjGaugeShift_def (f : ℝ → ℝ) (t : ℝ) :
    fjGaugeShift f t = ∫ s in (0 : ℝ)..t, f s := by unfold fjGaugeShift; rfl

/-- Subtracting `fjGaugeShift f t` fixes the gauge $\partial_t\tilde{\phi} - \partial_\theta
\tilde{\phi} = 0$ everywhere. -/
theorem fj_gauge_fixing {φ : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hφt : ∀ t θ, DifferentiableAt ℝ (fun t' ↦ φ t' θ) t)
    (heom : ∀ t θ, deriv (fun t' ↦ φ t' θ) t - deriv (φ t) θ = f t) :
    let φtilde : ℝ → ℝ → ℝ := fun t θ ↦ φ t θ - fjGaugeShift f t
    ∀ t θ, deriv (fun t' ↦ φtilde t' θ) t - deriv (φtilde t) θ = 0 := by
  intro φtilde t θ
  have hh : HasDerivAt (fjGaugeShift f) (f t) t := by
    rw [show fjGaugeShift f = fun x ↦ ∫ s in (0 : ℝ)..x, f s from funext (fjGaugeShift_def f)]
    exact intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hdt : deriv (fun t' ↦ φtilde t' θ) t = deriv (fun t' ↦ φ t' θ) t - f t :=
    ((hφt t θ).hasDerivAt.fun_sub hh).deriv
  have hdx : deriv (φtilde t) θ = deriv (φ t) θ := by simp [φtilde]
  rw [hdt, hdx]; linarith [heom t θ]

/-- Gauge-fixed equation of motion $\mathcal{E}(\dot{\phi}, \phi') = \dot{\phi} - \phi'$. -/
noncomputable def fjEOM (φt φx : ℝ) : ℝ := φt - φx

theorem fjEOM_def : fjEOM = fun φt φx ↦ φt - φx := by unfold fjEOM; rfl

@[simp]
theorem fjEOM_apply (φt φx : ℝ) : fjEOM φt φx = φt - φx := by unfold fjEOM; rfl

/-- Lorentz boost variation of `fjEOM`: $\delta \mathcal{E} = -\varepsilon \mathcal{E}$. -/
theorem fjEOM_boost_hasDerivAt (φt φx : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ fjEOM (φt + ε * φx) (φx + ε * φt)) (-fjEOM φt φx) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ ↦ φt + ε * φx) φx 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const φx).const_add φt
  have h2 : HasDerivAt (fun ε : ℝ ↦ φx + ε * φt) φt 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const φt).const_add φx
  refine ((h1.fun_sub h2).congr_deriv (by simp [fjEOM_apply])).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ by simp [fjEOM_apply])

/-- On-shell ($\mathcal{E} = 0$), the Lorentz boost variation of $\mathcal{E}$ vanishes. -/
theorem fjEOM_boost_onShell {φt φx : ℝ} (h : fjEOM φt φx = 0) :
    deriv (fun ε : ℝ ↦ fjEOM (φt + ε * φx) (φx + ε * φt)) 0 = 0 := by
  rw [(fjEOM_boost_hasDerivAt φt φx).deriv, h, neg_zero]

/-! ### 2. Multiple Interacting Bosons & Lorentz-Invariance PDE -/

section MultipleBosons

variable {N NBar : ℕ}

/-- Chiral spatial-gradient partial derivative $V_i = \partial V / \partial u^i$. -/
noncomputable def gradChiral (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (i : Fin N) : ℝ :=
  fderiv ℝ (fun x ↦ V x v) u (EuclideanSpace.single i 1)

theorem gradChiral_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (i : Fin N) :
    gradChiral V u v i = fderiv ℝ (fun x ↦ V x v) u (EuclideanSpace.single i 1) := by
  unfold gradChiral; rfl

/-- Anti-chiral partial derivative $V_{\bar{j}} = \partial V / \partial v^{\bar{j}}$. -/
noncomputable def gradAnti (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (j : Fin NBar) : ℝ :=
  fderiv ℝ (fun y ↦ V u y) v (EuclideanSpace.single j 1)

theorem gradAnti_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (j : Fin NBar) :
    gradAnti V u v j = fderiv ℝ (fun y ↦ V u y) v (EuclideanSpace.single j 1) := by
  unfold gradAnti; rfl

/-- Second derivative $V_{ij} = \partial_{u^j} \partial_{u^i} V$. -/
noncomputable def hessChiral (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (i j : Fin N) : ℝ :=
  fderiv ℝ (fun x ↦ gradChiral V x v i) u (EuclideanSpace.single j 1)

theorem hessChiral_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (i j : Fin N) :
    hessChiral V u v i j =
      fderiv ℝ (fun x ↦ gradChiral V x v i) u (EuclideanSpace.single j 1) := by
  unfold hessChiral; rfl

/-- Mixed second derivative $V_{i\bar{j}} = \partial_{v^{\bar{j}}} \partial_{u^i} V$. -/
noncomputable def hessMixed (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar))
    (i : Fin N) (jbar : Fin NBar) : ℝ :=
  fderiv ℝ (fun y ↦ gradChiral V u y i) v (EuclideanSpace.single jbar 1)

theorem hessMixed_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar))
    (i : Fin N) (jbar : Fin NBar) :
    hessMixed V u v i jbar =
      fderiv ℝ (fun y ↦ gradChiral V u y i) v (EuclideanSpace.single jbar 1) := by
  unfold hessMixed; rfl

/-- Second derivative $V_{\bar{i}\bar{k}} = \partial_{v^{\bar{k}}} \partial_{v^{\bar{i}}} V$. -/
noncomputable def hessAntiChiral (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (i k : Fin NBar) : ℝ :=
  fderiv ℝ (fun y ↦ gradAnti V u y i) v (EuclideanSpace.single k 1)

theorem hessAntiChiral_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (i k : Fin NBar) :
    hessAntiChiral V u v i k =
      fderiv ℝ (fun y ↦ gradAnti V u y i) v (EuclideanSpace.single k 1) := by
  unfold hessAntiChiral; rfl

/-- Mixed second derivative $V_{\bar{j} i} = \partial_{u^i} \partial_{v^{\bar{j}}} V$. -/
noncomputable def hessMixedAnti (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar))
    (jbar : Fin NBar) (i : Fin N) : ℝ :=
  fderiv ℝ (fun x ↦ gradAnti V x v jbar) u (EuclideanSpace.single i 1)

theorem hessMixedAnti_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar))
    (jbar : Fin NBar) (i : Fin N) :
    hessMixedAnti V u v jbar i =
      fderiv ℝ (fun x ↦ gradAnti V x v jbar) u (EuclideanSpace.single i 1) := by
  unfold hessMixedAnti; rfl

/-- Chiral equation of motion $\mathcal{E}^i = \dot{\phi}^i - \partial V / \partial \phi'^i$. -/
noncomputable def eomChiral (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (udot u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (i : Fin N) : ℝ :=
  udot i - gradChiral V u v i

theorem eomChiral_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (udot u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) (i : Fin N) :
    eomChiral V udot u v i = udot i - gradChiral V u v i := by unfold eomChiral; rfl

/-- Anti-chiral equation of motion
$\overbar{\mathcal{E}}^{\bar{j}} = \dot{\overbar{\phi}}^{\bar{j}} + V_{\bar{j}}$. -/
noncomputable def eomAntiChiral (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (vdot : EuclideanSpace ℝ (Fin NBar)) (u : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin NBar)) (j : Fin NBar) : ℝ :=
  vdot j + gradAnti V u v j

theorem eomAntiChiral_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (vdot : EuclideanSpace ℝ (Fin NBar)) (u : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin NBar)) (j : Fin NBar) :
    eomAntiChiral V vdot u v j = vdot j + gradAnti V u v j := by unfold eomAntiChiral; rfl

private lemma euclideanSpace_sum_single {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) :
    ∑ i : Fin K, x i • EuclideanSpace.single i (1 : ℝ) = x := by
  ext j; simp [Pi.single_apply]

private lemma clm_apply_euclideanSpace {K : ℕ} (L : EuclideanSpace ℝ (Fin K) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin K)) :
    L x = ∑ i : Fin K, x i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← euclideanSpace_sum_single x]
  simp [map_sum, smul_eq_mul]

private lemma fderiv_prod_decomp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₁ × E₂ → ℝ} {a : E₁} {b : E₂}
    (hg : DifferentiableAt ℝ g (a, b)) (da : E₁) (db : E₂) :
    fderiv ℝ g (a, b) (da, db) =
      fderiv ℝ (fun x ↦ g (x, b)) a da + fderiv ℝ (fun y ↦ g (a, y)) b db := by
  have ha := hg.hasFDerivAt.comp a
    ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) b a))
  have hb := hg.hasFDerivAt.comp b
    ((hasFDerivAt_const (𝕜 := ℝ) a b).prodMk (hasFDerivAt_id (𝕜 := ℝ) b))
  change HasFDerivAt (fun x ↦ g (x, b)) _ a at ha
  change HasFDerivAt (fun y ↦ g (a, y)) _ b at hb
  rw [ha.fderiv, hb.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ← map_add]
  congr 1; ext <;> simp

private lemma gradChiral_hasFDerivAt
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (u, v)) (i : Fin N) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) ↦ gradChiral V p.1 p.2 i)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1, 0)).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v))) (u, v) := by
  have hf1 := (hV.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  refine ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1, 0)).hasFDerivAt.comp
    (u, v) hf1.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hV.eventually (by simp)] with p hp
  have hcomp := (hp.differentiableAt two_ne_zero).hasFDerivAt.comp p.1
    ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))
  change HasFDerivAt (fun x' ↦ V x' p.2) _ p.1 at hcomp
  rw [gradChiral_def, hcomp.fderiv]; rfl

private lemma gradAnti_hasFDerivAt
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (u, v)) (j : Fin NBar) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) ↦ gradAnti V p.1 p.2 j)
      ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j 1)).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v))) (u, v) := by
  have hf1 := (hV.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  refine ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single j 1)).hasFDerivAt.comp
    (u, v) hf1.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hV.eventually (by simp)] with p hp
  have hcomp := (hp.differentiableAt two_ne_zero).hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
  change HasFDerivAt (fun y' ↦ V p.1 y') _ p.2 at hcomp
  rw [gradAnti_def, hcomp.fderiv]; rfl

private lemma hess_eq_sndFDeriv
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (u, v)) :
    (∀ i j, hessChiral V u v i j = fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v)
      (EuclideanSpace.single j 1, 0) (EuclideanSpace.single i 1, 0)) ∧
    (∀ i jbar, hessMixed V u v i jbar = fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v)
      (0, EuclideanSpace.single jbar 1) (EuclideanSpace.single i 1, 0)) ∧
    (∀ i k, hessAntiChiral V u v i k = fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v)
      (0, EuclideanSpace.single k 1) (0, EuclideanSpace.single i 1)) ∧
    (∀ jbar i, hessMixedAnti V u v jbar i = fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v)
      (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single jbar 1)) := by
  refine ⟨fun i j ↦ ?_, fun i jbar ↦ ?_, fun i k ↦ ?_, fun jbar i ↦ ?_⟩
  · have hc := (gradChiral_hasFDerivAt hV i).comp u
      ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) v u))
    change HasFDerivAt (fun x ↦ gradChiral V x v i) _ u at hc
    rw [hessChiral_def, hc.fderiv]; rfl
  · have hc := (gradChiral_hasFDerivAt hV i).comp v
      ((hasFDerivAt_const (𝕜 := ℝ) u v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
    change HasFDerivAt (fun y ↦ gradChiral V u y i) _ v at hc
    rw [hessMixed_def, hc.fderiv]; rfl
  · have hc := (gradAnti_hasFDerivAt hV i).comp v
      ((hasFDerivAt_const (𝕜 := ℝ) u v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
    change HasFDerivAt (fun y ↦ gradAnti V u y i) _ v at hc
    rw [hessAntiChiral_def, hc.fderiv]; rfl
  · have hc := (gradAnti_hasFDerivAt hV jbar).comp u
      ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) v u))
    change HasFDerivAt (fun x ↦ gradAnti V x v jbar) _ u at hc
    rw [hessMixedAnti_def, hc.fderiv]; rfl

/-- Infinitesimal Lorentz boost variation of the chiral equation of motion $\mathcal{E}^i$. -/
theorem eomChiral_boost_hasDerivAt
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {udot u : EuclideanSpace ℝ (Fin N)} {vdot v : EuclideanSpace ℝ (Fin NBar)}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (u, v)) (i : Fin N) :
    HasDerivAt
      (fun ε : ℝ ↦ eomChiral V (udot + ε • u) (u + ε • udot) (v + ε • vdot) i)
      (u i - (∑ j : Fin N, hessChiral V u v i j * udot j +
        ∑ jbar : Fin NBar, hessMixed V u v i jbar * vdot jbar)) 0 := by
  have hg := gradChiral_hasFDerivAt hV i
  have h1 : HasDerivAt (fun ε : ℝ ↦ u + ε • udot) udot 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const udot).const_add u
  have h2 : HasDerivAt (fun ε : ℝ ↦ v + ε • vdot) vdot 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vdot).const_add v
  have hg' : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) ↦ gradChiral V p.1 p.2 i)
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) ↦
        gradChiral V p.1 p.2 i) (u, v))
      (u + (0 : ℝ) • udot, v + (0 : ℝ) • vdot) := by
    simpa [hg.fderiv] using hg
  have hgrad : HasDerivAt (fun ε : ℝ ↦ gradChiral V (u + ε • udot) (v + ε • vdot) i)
      (fderiv ℝ (fun p ↦ gradChiral V p.1 p.2 i) (u, v) (udot, vdot)) 0 := by
    simpa [Function.comp_def] using (hg'.comp 0 (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).hasDerivAt
  have hsplit :
      fderiv ℝ (fun p ↦ gradChiral V p.1 p.2 i) (u, v) (udot, vdot) =
        ∑ j : Fin N, hessChiral V u v i j * udot j +
          ∑ jbar : Fin NBar, hessMixed V u v i jbar * vdot jbar := by
    rw [fderiv_prod_decomp hg.differentiableAt udot vdot,
      clm_apply_euclideanSpace (fderiv ℝ (fun x ↦ gradChiral V x v i) u) udot,
      clm_apply_euclideanSpace (fderiv ℝ (fun y ↦ gradChiral V u y i) v) vdot]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_comm]; simp [hessChiral_def, hessMixed_def]
  have hudot : HasDerivAt (fun ε : ℝ ↦ (udot + ε • u) i) (u i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (udot i)
  refine ((hudot.fun_sub hgrad).congr_deriv (by rw [hsplit])).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ by simp [eomChiral_def])

/-- Infinitesimal Lorentz boost variation of the anti-chiral equation of motion
$\overbar{\mathcal{E}}^{\bar{j}}$. -/
theorem eomAntiChiral_boost_hasDerivAt
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {udot u : EuclideanSpace ℝ (Fin N)} {vdot v : EuclideanSpace ℝ (Fin NBar)}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (u, v)) (jbar : Fin NBar) :
    HasDerivAt
      (fun ε : ℝ ↦ eomAntiChiral V (vdot + ε • v) (u + ε • udot) (v + ε • vdot) jbar)
      (v jbar + (∑ i : Fin N, hessMixedAnti V u v jbar i * udot i +
        ∑ kbar : Fin NBar, hessAntiChiral V u v jbar kbar * vdot kbar)) 0 := by
  have hg := gradAnti_hasFDerivAt hV jbar
  have h1 : HasDerivAt (fun ε : ℝ ↦ u + ε • udot) udot 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const udot).const_add u
  have h2 : HasDerivAt (fun ε : ℝ ↦ v + ε • vdot) vdot 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vdot).const_add v
  have hg' : HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) ↦ gradAnti V p.1 p.2 jbar)
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) ↦
        gradAnti V p.1 p.2 jbar) (u, v))
      (u + (0 : ℝ) • udot, v + (0 : ℝ) • vdot) := by
    simpa [hg.fderiv] using hg
  have hgrad : HasDerivAt (fun ε : ℝ ↦ gradAnti V (u + ε • udot) (v + ε • vdot) jbar)
      (fderiv ℝ (fun p ↦ gradAnti V p.1 p.2 jbar) (u, v) (udot, vdot)) 0 := by
    simpa [Function.comp_def] using (hg'.comp 0 (h1.hasFDerivAt.prodMk h2.hasFDerivAt)).hasDerivAt
  have hsplit :
      fderiv ℝ (fun p ↦ gradAnti V p.1 p.2 jbar) (u, v) (udot, vdot) =
        ∑ i : Fin N, hessMixedAnti V u v jbar i * udot i +
          ∑ kbar : Fin NBar, hessAntiChiral V u v jbar kbar * vdot kbar := by
    rw [fderiv_prod_decomp hg.differentiableAt udot vdot,
      clm_apply_euclideanSpace (fderiv ℝ (fun x ↦ gradAnti V x v jbar) u) udot,
      clm_apply_euclideanSpace (fderiv ℝ (fun y ↦ gradAnti V u y jbar) v) vdot]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [mul_comm]; simp [hessMixedAnti_def, hessAntiChiral_def]
  have hvdot : HasDerivAt (fun ε : ℝ ↦ (vdot + ε • v) jbar) (v jbar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v jbar)).const_add (vdot jbar)
  refine ((hvdot.fun_add hgrad).congr_deriv (by rw [hsplit])).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ by simp [eomAntiChiral_def])

/-- Second-order PDE system characterizing on-shell Lorentz boost invariance of the chiral and
anti-chiral equations of motion. -/
def SecondOrderLorentzPDE (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry V) (u, v) ∧
  (∀ i : Fin N, u i + ∑ jbar : Fin NBar, hessMixed V u v i jbar * gradAnti V u v jbar =
    ∑ j : Fin N, hessChiral V u v i j * gradChiral V u v j) ∧
  (∀ jbar : Fin NBar, v jbar + ∑ i : Fin N, hessMixedAnti V u v jbar i * gradChiral V u v i =
    ∑ kbar : Fin NBar, hessAntiChiral V u v jbar kbar * gradAnti V u v kbar)

theorem secondOrderLorentzPDE_def
    (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    SecondOrderLorentzPDE V u v ↔
      ContDiffAt ℝ 2 (Function.uncurry V) (u, v) ∧
      (∀ i : Fin N, u i + ∑ jbar : Fin NBar, hessMixed V u v i jbar * gradAnti V u v jbar =
        ∑ j : Fin N, hessChiral V u v i j * gradChiral V u v j) ∧
      (∀ jbar : Fin NBar, v jbar + ∑ i : Fin N, hessMixedAnti V u v jbar i * gradChiral V u v i =
        ∑ kbar : Fin NBar, hessAntiChiral V u v jbar kbar * gradAnti V u v kbar) := by
  unfold SecondOrderLorentzPDE; rfl

/-- On-shell ($\dot{u}_i = V_i$, $\dot{v}_{\bar{j}} = -V_{\bar{j}}$), vanishing of the
infinitesimal boost variations is equivalent to `SecondOrderLorentzPDE V u v`. -/
theorem eom_boost_onShell_iff_secondOrderPDE
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {udot u : EuclideanSpace ℝ (Fin N)} {vdot v : EuclideanSpace ℝ (Fin NBar)}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (u, v))
    (heomU : ∀ i : Fin N, eomChiral V udot u v i = 0)
    (heomV : ∀ jbar : Fin NBar, eomAntiChiral V vdot u v jbar = 0) :
    ((∀ i : Fin N, deriv (fun ε : ℝ ↦
        eomChiral V (udot + ε • u) (u + ε • udot) (v + ε • vdot) i) 0 = 0) ∧
      (∀ jbar : Fin NBar, deriv (fun ε : ℝ ↦
        eomAntiChiral V (vdot + ε • v) (u + ε • udot) (v + ε • vdot) jbar) 0 = 0)) ↔
      SecondOrderLorentzPDE V u v := by
  have hudot : ∀ j : Fin N, udot j = gradChiral V u v j := fun j ↦
    sub_eq_zero.mp (by simpa [eomChiral_def] using heomU j)
  have hvdot : ∀ jbar : Fin NBar, vdot jbar = -gradAnti V u v jbar := fun jbar ↦
    eq_neg_of_add_eq_zero_left (by simpa [eomAntiChiral_def] using heomV jbar)
  have hU : ∀ i, deriv (fun ε : ℝ ↦ eomChiral V (udot + ε • u) (u + ε • udot) (v + ε • vdot) i)
      0 = u i - (∑ j, hessChiral V u v i j * gradChiral V u v j -
        ∑ jbar, hessMixed V u v i jbar * gradAnti V u v jbar) := fun i ↦ by
    rw [(eomChiral_boost_hasDerivAt hV i).deriv]
    simp [hudot, hvdot, mul_neg, Finset.sum_neg_distrib]; ring
  have hV' : ∀ jbar,
      deriv (fun ε : ℝ ↦ eomAntiChiral V (vdot + ε • v) (u + ε • udot) (v + ε • vdot) jbar) 0 =
        v jbar + (∑ i, hessMixedAnti V u v jbar i * gradChiral V u v i -
          ∑ kbar, hessAntiChiral V u v jbar kbar * gradAnti V u v kbar) := fun jbar ↦ by
    rw [(eomAntiChiral_boost_hasDerivAt hV jbar).deriv]
    simp [hudot, hvdot, mul_neg, Finset.sum_neg_distrib]; ring
  simp_rw [hU, hV', secondOrderLorentzPDE_def, sub_eq_zero]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨hV, fun i ↦ ?_, fun jbar ↦ ?_⟩ <;> first | linarith [ha i] | linarith [hb jbar]
  · rintro ⟨_, ha, hb⟩
    refine ⟨fun i ↦ ?_, fun jbar ↦ ?_⟩ <;> first | linarith [ha i] | linarith [hb jbar]

/-- Integrated Lorentz-invariance potential
$\|\nabla_u V\|^2 - \|\nabla_v V\|^2 - (\|u\|^2 - \|v\|^2)$. -/
noncomputable def lorentzGradSqDiff
    (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) : ℝ :=
  (∑ j : Fin N, gradChiral V u v j ^ 2 - ∑ jbar : Fin NBar, gradAnti V u v jbar ^ 2) -
    (‖u‖ ^ 2 - ‖v‖ ^ 2)

theorem lorentzGradSqDiff_def (V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ)
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin NBar)) :
    lorentzGradSqDiff V u v =
      (∑ j : Fin N, gradChiral V u v j ^ 2 - ∑ jbar : Fin NBar, gradAnti V u v jbar ^ 2) -
        (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
  unfold lorentzGradSqDiff; rfl

private lemma lorentzGradSqDiff_hasFDerivAt
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (u, v)) :
    ∃ L : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) →L[ℝ] ℝ,
      HasFDerivAt (Function.uncurry (lorentzGradSqDiff V)) L (u, v) ∧
      (∀ i : Fin N, L (EuclideanSpace.single i 1, 0) =
        2 * (∑ j : Fin N, hessChiral V u v i j * gradChiral V u v j -
          ∑ jbar : Fin NBar, hessMixed V u v i jbar * gradAnti V u v jbar - u i)) ∧
      (∀ jbar : Fin NBar, L (0, EuclideanSpace.single jbar 1) =
        2 * (v jbar + ∑ i : Fin N, hessMixedAnti V u v jbar i * gradChiral V u v i -
          ∑ kbar : Fin NBar, hessAntiChiral V u v jbar kbar * gradAnti V u v kbar)) := by
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ)
    fun j (_ : j ∈ Finset.univ) ↦ (gradChiral_hasFDerivAt hV j).pow 2
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ)
    fun jbar (_ : jbar ∈ Finset.univ) ↦ (gradAnti_hasFDerivAt hV jbar).pow 2
  have h3' := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.comp (u, v) (hasFDerivAt_fst (𝕜 := ℝ))
  have h4' := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.comp (u, v) (hasFDerivAt_snd (𝕜 := ℝ))
  change HasFDerivAt (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) ↦ ‖p.1‖ ^ 2)
    _ (u, v) at h3'
  change HasFDerivAt (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar) ↦ ‖p.2‖ ^ 2)
    _ (u, v) at h4'
  have htot := ((h1.fun_sub h2).fun_sub (h3'.fun_sub h4')).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ (lorentzGradSqDiff_def V p.1 p.2).symm)
  obtain ⟨hCC, hCM, hAA, hMA⟩ := hess_eq_sndFDeriv hV
  have hsymm := hV.isSymmSndFDerivAt (by norm_num)
  refine ⟨_, htot, fun i ↦ ?_, fun jbar ↦ ?_⟩
  · simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      inner_zero_right, starRingEnd_apply, star_trivial]
    have hs1 : ∀ j, fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v)
        (EuclideanSpace.single i 1, 0) (EuclideanSpace.single j 1, 0) = hessChiral V u v i j :=
      fun j ↦ by rw [hCC, hsymm.eq]
    have hs2 : ∀ jbar, fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v)
        (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single jbar 1) =
        hessMixed V u v i jbar := fun jbar ↦ by rw [hsymm.eq, ← hCM]
    simp_rw [hs1, hs2]
    have ha : ∑ j : Fin N, 2 * gradChiral V u v j * hessChiral V u v i j =
        2 * ∑ j : Fin N, hessChiral V u v i j * gradChiral V u v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hb : ∑ jbar : Fin NBar, 2 * gradAnti V u v jbar * hessMixed V u v i jbar =
        2 * ∑ jbar : Fin NBar, hessMixed V u v i jbar * gradAnti V u v jbar := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun jbar _ ↦ by ring
    rw [ha, hb]; ring
  · simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, innerSL_apply_apply, EuclideanSpace.inner_single_right,
      inner_zero_right, starRingEnd_apply, star_trivial]
    have hs1 : ∀ i, fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v)
        (0, EuclideanSpace.single jbar 1) (EuclideanSpace.single i 1, 0) =
        hessMixedAnti V u v jbar i := fun i ↦ by rw [hsymm.eq, ← hMA]
    have hs2 : ∀ kbar, fderiv ℝ (fderiv ℝ (Function.uncurry V)) (u, v)
        (0, EuclideanSpace.single jbar 1) (0, EuclideanSpace.single kbar 1) =
        hessAntiChiral V u v jbar kbar := fun kbar ↦ by rw [hAA, hsymm.eq]
    simp_rw [hs1, hs2]
    have ha : ∑ i : Fin N, 2 * gradChiral V u v i * hessMixedAnti V u v jbar i =
        2 * ∑ i : Fin N, hessMixedAnti V u v jbar i * gradChiral V u v i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hb : ∑ kbar : Fin NBar, 2 * gradAnti V u v kbar * hessAntiChiral V u v jbar kbar =
        2 * ∑ kbar : Fin NBar, hessAntiChiral V u v jbar kbar * gradAnti V u v kbar := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun kbar _ ↦ by ring
    rw [ha, hb]; ring

/-- Component derivatives of `lorentzGradSqDiff` vanish iff `SecondOrderLorentzPDE V u v`
holds. -/
theorem fderiv_lorentzGradSqDiff_eq_zero_iff
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : ContDiffAt ℝ 2 (Function.uncurry V) (u, v)) :
    fderiv ℝ (Function.uncurry (lorentzGradSqDiff V)) (u, v) = 0 ↔
      SecondOrderLorentzPDE V u v := by
  obtain ⟨L, hL, hfst, hsnd⟩ := lorentzGradSqDiff_hasFDerivAt hV
  rw [hL.fderiv]
  constructor
  · intro hz; refine ⟨hV, fun i ↦ ?_, fun jbar ↦ ?_⟩
    · have := hfst i; rw [hz, zero_apply] at this; linarith
    · have := hsnd jbar; rw [hz, zero_apply] at this; linarith
  · rintro ⟨_, h1, h2⟩
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨dx, dy⟩
    have hdecomp : L (dx, dy) = (L.comp (.inl ℝ _ _)) dx + (L.comp (.inr ℝ _ _)) dy := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, ← map_add]
      congr 1; ext <;> simp
    rw [hdecomp, zero_apply,
      clm_apply_euclideanSpace (L.comp (.inl ℝ _ _)) dx,
      clm_apply_euclideanSpace (L.comp (.inr ℝ _ _)) dy]
    have hz1 : ∀ i, L (EuclideanSpace.single i 1, 0) = 0 := fun i ↦ by
      rw [hfst i]; linarith [h1 i]
    have hz2 : ∀ jbar, L (0, EuclideanSpace.single jbar 1) = 0 := fun jbar ↦ by
      rw [hsnd jbar]; linarith [h2 jbar]
    simp [hz1, hz2]

/-- Integrating the second-order Lorentz-invariance PDE on a connected open domain `U` yields
$\|\nabla_u V\|^2 - \|\nabla_v V\|^2 = \|u\|^2 - \|v\|^2$ given boundary vanishing at `p₀`. -/
theorem lorentz_eq594_of_secondOrderPDE
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar))}
    (hU : IsOpen U) (hUconn : IsPreconnected U)
    (hV : ContDiffOn ℝ 2 (Function.uncurry V) U)
    (hpde : ∀ p ∈ U, SecondOrderLorentzPDE V p.1 p.2)
    {p₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar)}
    (hp₀ : p₀ ∈ U) (hbc : lorentzGradSqDiff V p₀.1 p₀.2 = 0) :
    ∀ p ∈ U,
      ∑ j : Fin N, gradChiral V p.1 p.2 j ^ 2 - ∑ jbar : Fin NBar, gradAnti V p.1 p.2 jbar ^ 2 =
        ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 := by
  have hdiff : DifferentiableOn ℝ (Function.uncurry (lorentzGradSqDiff V)) U := fun p hp ↦
    let ⟨_, hL, _⟩ := lorentzGradSqDiff_hasFDerivAt (hV.contDiffAt (hU.mem_nhds hp))
    hL.differentiableAt.differentiableWithinAt
  have hf0 : U.EqOn (fderiv ℝ (Function.uncurry (lorentzGradSqDiff V))) 0 := fun p hp ↦
    (fderiv_lorentzGradSqDiff_eq_zero_iff (hV.contDiffAt (hU.mem_nhds hp))).mpr (hpde p hp)
  intro p hp
  have hzero : lorentzGradSqDiff V p.1 p.2 = 0 :=
    (hU.is_const_of_fderiv_eq_zero hUconn hdiff hf0 hp hp₀).trans hbc
  rw [lorentzGradSqDiff_def] at hzero; linarith

/-- Conversely, if $\|\nabla_u V\|^2 - \|\nabla_v V\|^2 = \|u\|^2 - \|v\|^2$ on open `U`,
then `SecondOrderLorentzPDE V` holds on `U`. -/
theorem secondOrderPDE_of_lorentz_eq594
    {V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin NBar) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin NBar))}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 2 (Function.uncurry V) U)
    (heq : ∀ p ∈ U,
      ∑ j : Fin N, gradChiral V p.1 p.2 j ^ 2 - ∑ jbar : Fin NBar, gradAnti V p.1 p.2 jbar ^ 2 =
        ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) :
    ∀ p ∈ U, SecondOrderLorentzPDE V p.1 p.2 := by
  intro p hp
  have hW0 : (Function.uncurry (lorentzGradSqDiff V)) =ᶠ[nhds p] 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    simp only [Function.uncurry, lorentzGradSqDiff_def, Pi.zero_apply]; linarith [heq q hq]
  rw [← fderiv_lorentzGradSqDiff_eq_zero_iff (hV.contDiffAt (hU.mem_nhds hp)), hW0.fderiv_eq]
  simp

/-- The free interaction function $V_{\mathrm{free}}(u, v) = \frac{1}{2}(\|u\|^2 + \|v\|^2)$
satisfies `lorentzGradSqDiff V_free u v = 0` everywhere. -/
theorem free_interaction_lorentzGradSqDiff (u : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin NBar)) :
    lorentzGradSqDiff (fun x y ↦ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) u v = 0 := by
  have hu : ∀ i : Fin N, gradChiral (fun x y ↦ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) u v i = u i := fun i ↦ by
    have h1 := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.fun_add
      (hasFDerivAt_const (𝕜 := ℝ) (‖v‖ ^ 2) u)).const_mul (2⁻¹ : ℝ)
    have hd : HasFDerivAt (fun x ↦ (‖x‖ ^ 2 + ‖v‖ ^ 2) / 2) (innerSL ℝ u) u := by
      refine (h1.congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by ring)
      ext dx; simp [two_smul, innerSL_apply_apply]; ring
    rw [gradChiral_def, hd.fderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp
  have hv : ∀ j : Fin NBar,
      gradAnti (fun x y ↦ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) u v j = v j := fun j ↦ by
    have h1 := ((hasFDerivAt_const (𝕜 := ℝ) (‖u‖ ^ 2) v).fun_add
      (hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_mul (2⁻¹ : ℝ)
    have hd : HasFDerivAt (fun y ↦ (‖u‖ ^ 2 + ‖y‖ ^ 2) / 2) (innerSL ℝ v) v := by
      refine (h1.congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by ring)
      ext dy; simp [two_smul, innerSL_apply_apply]; ring
    rw [gradAnti_def, hd.fderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp
  rw [lorentzGradSqDiff_def]; simp_rw [hu, hv, ← EuclideanSpace.real_norm_sq_eq]; ring

private lemma partialS_partialP_fderiv {V : ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : DifferentiableAt ℝ (Function.uncurry V) (s, p)) (ds dp : ℝ) :
    fderiv ℝ (Function.uncurry V) (s, p) (ds, dp) =
      partialS V s p * ds + partialP V s p * dp := by
  rw [fderiv_prod_decomp hV ds dp]
  have h1 : fderiv ℝ (fun x ↦ Function.uncurry V (x, p)) s ds = partialS V s p * ds := by
    rw [partialS_def, ← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]; rfl
  have h2 : fderiv ℝ (fun y ↦ Function.uncurry V (s, y)) p dp = partialP V s p * dp := by
    rw [partialP_def, ← toSpanSingleton_deriv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm]; rfl
  exact congrArg₂ (· + ·) h1 h2

private lemma chiralInvS_hasFDerivAt_fst (u : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin NBar)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ chiralInvS x v) (innerSL ℝ u) u := by
  have h1 := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.fun_add
    (hasFDerivAt_const (𝕜 := ℝ) (‖v‖ ^ 2) u)).const_mul (2⁻¹ : ℝ)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  · ext dx; simp [two_smul, innerSL_apply_apply]; ring
  · dsimp only; rw [chiralInvS_def]; ring

private lemma chiralInvP_hasFDerivAt_fst (u : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin NBar)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ chiralInvP x v) (innerSL ℝ u) u := by
  have h1 := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.fun_sub
    (hasFDerivAt_const (𝕜 := ℝ) (‖v‖ ^ 2) u)).const_mul (2⁻¹ : ℝ)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  · ext dx; simp [two_smul, innerSL_apply_apply]; ring
  · dsimp only; rw [chiralInvP_def]; ring

private lemma chiralInvS_hasFDerivAt_snd (u : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin NBar)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin NBar) ↦ chiralInvS u y) (innerSL ℝ v) v := by
  have h1 := ((hasFDerivAt_const (𝕜 := ℝ) (‖u‖ ^ 2) v).fun_add
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_mul (2⁻¹ : ℝ)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  · ext dy; simp [two_smul, innerSL_apply_apply]; ring
  · dsimp only; rw [chiralInvS_def]; ring

private lemma chiralInvP_hasFDerivAt_snd (u : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin NBar)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin NBar) ↦ chiralInvP u y) (-innerSL ℝ v) v := by
  have h1 := ((hasFDerivAt_const (𝕜 := ℝ) (‖u‖ ^ 2) v).fun_sub
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt).const_mul (2⁻¹ : ℝ)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  · ext dy; simp [two_smul, innerSL_apply_apply]; ring
  · dsimp only; rw [chiralInvP_def]; ring

/-- Chiral gradient of an $O(N) \times O(\overbar{N})$-invariant interaction function:
$V_i = (V_S + V_P) u_i$. -/
theorem gradChiral_inv {V_SP : ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : DifferentiableAt ℝ (Function.uncurry V_SP) (chiralInvS u v, chiralInvP u v))
    (i : Fin N) :
    gradChiral (fun x y ↦ V_SP (chiralInvS x y) (chiralInvP x y)) u v i =
      (partialS V_SP (chiralInvS u v) (chiralInvP u v) +
        partialP V_SP (chiralInvS u v) (chiralInvP u v)) * u i := by
  have hcomp := hV.hasFDerivAt.comp u
    ((chiralInvS_hasFDerivAt_fst u v).prodMk (chiralInvP_hasFDerivAt_fst u v))
  change HasFDerivAt (fun x ↦ V_SP (chiralInvS x v) (chiralInvP x v)) _ u at hcomp
  rw [gradChiral_def, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
  rw [partialS_partialP_fderiv hV]; ring

/-- Anti-chiral gradient of an $O(N) \times O(\overbar{N})$-invariant interaction function:
$V_{\bar{j}} = (V_S - V_P) v_{\bar{j}}$. -/
theorem gradAnti_inv {V_SP : ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : DifferentiableAt ℝ (Function.uncurry V_SP) (chiralInvS u v, chiralInvP u v))
    (j : Fin NBar) :
    gradAnti (fun x y ↦ V_SP (chiralInvS x y) (chiralInvP x y)) u v j =
      (partialS V_SP (chiralInvS u v) (chiralInvP u v) -
        partialP V_SP (chiralInvS u v) (chiralInvP u v)) * v j := by
  have hcomp := hV.hasFDerivAt.comp v
    ((chiralInvS_hasFDerivAt_snd u v).prodMk (chiralInvP_hasFDerivAt_snd u v))
  change HasFDerivAt (fun y ↦ V_SP (chiralInvS u y) (chiralInvP u y)) _ v at hcomp
  rw [gradAnti_def, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial,
    one_mul]
  rw [partialS_partialP_fderiv hV]; ring

/-- For an $O(N) \times O(\overbar{N})$-invariant interaction function $V(S, P)$,
$\|\nabla_u V\|^2 - \|\nabla_v V\|^2 = \|u\|^2 - \|v\|^2$ is equivalent everywhere (even at
$P = 0$) to `IsLorentzInvariantPDE V (chiralInvS u v) (chiralInvP u v)`. -/
theorem lorentzGradSqDiff_inv_iff_pde {V_SP : ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : DifferentiableAt ℝ (Function.uncurry V_SP) (chiralInvS u v, chiralInvP u v)) :
    lorentzGradSqDiff (fun x y ↦ V_SP (chiralInvS x y) (chiralInvP x y)) u v = 0 ↔
      IsLorentzInvariantPDE V_SP (chiralInvS u v) (chiralInvP u v) := by
  have hVs : DifferentiableAt ℝ (fun x ↦ V_SP x (chiralInvP u v)) (chiralInvS u v) := by
    have h := (hV.hasFDerivAt.comp (chiralInvS u v)
      ((hasFDerivAt_id (𝕜 := ℝ) (chiralInvS u v)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (chiralInvP u v) (chiralInvS u v)))).differentiableAt
    exact h
  have hVp : DifferentiableAt ℝ (fun y ↦ V_SP (chiralInvS u v) y) (chiralInvP u v) := by
    have h := (hV.hasFDerivAt.comp (chiralInvP u v)
      ((hasFDerivAt_const (𝕜 := ℝ) (chiralInvS u v) (chiralInvP u v)).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (chiralInvP u v)))).differentiableAt
    exact h
  rw [lorentzGradSqDiff_def, isLorentzInvariantPDE_def]
  simp_rw [gradChiral_inv hV, gradAnti_inv hV, mul_pow, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  constructor
  · intro h; refine ⟨hVs, hVp, ?_⟩
    rw [chiralInvS_def, chiralInvP_def] at h ⊢; linarith
  · rintro ⟨_, _, h⟩
    rw [chiralInvS_def, chiralInvP_def] at h ⊢; linarith

end MultipleBosons

/-- Purely chiral collapse ($\overbar{N} = 0$, $S = P$). -/
theorem purely_chiral_pde_collapse {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf0 : f 0 = 0)
    (hpos : ∀ s ≥ 0, 0 < deriv f s)
    (hpde : ∀ s ≥ 0, IsLorentzInvariantPDE (fun x _ ↦ f x) s s) :
    ∀ s ≥ 0, f s = s := by
  have hderiv1 : ∀ s > 0, deriv f s = 1 := fun s hs ↦ by
    have h := hpde s hs.le
    rw [isLorentzInvariantPDE_def, partialS_def, partialP_def] at h
    rcases h with ⟨_, _, h⟩
    have hp0 : deriv (fun _ : ℝ ↦ f s) s = 0 := deriv_const s (f s)
    simp only [hp0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
      at h
    rcases sq_eq_one_iff.mp (mul_left_cancel₀ hs.ne' (by simpa using h)) with h1 | hm1
    · exact h1
    · linarith [hpos s hs.le]
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · exact hf0
  · have hconst_on : ∀ t ∈ Set.Ioi (0 : ℝ), f t - t = f 1 - 1 := fun t ht ↦
      isOpen_Ioi.is_const_of_fderiv_eq_zero isPreconnected_Ioi
        (hf.sub differentiable_id).differentiableOn (fun x hx ↦ by
          have hd := ((hf x).hasDerivAt.fun_sub (hasDerivAt_id x)).deriv
          have hd' : deriv (fun y ↦ f y - y) x = 0 := by
            change deriv (fun y ↦ f y - id y) x = 0; rw [hd, hderiv1 x hx, sub_self]
          ext; change deriv (fun y ↦ f y - y) x = 0; exact hd') ht (by norm_num)
    have hlim : Filter.Tendsto (fun t : ℝ ↦ f t - t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (f 0 - 0)) := ((hf.continuous.sub continuous_id).continuousWithinAt).tendsto
    have hlim' : Filter.Tendsto (fun t : ℝ ↦ f t - t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (f 1 - 1)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hconst_on t ht).symm)
    have heq0 : f 0 - 0 = f 1 - 1 := tendsto_nhds_unique hlim hlim'
    linarith [hconst_on s hs_pos]

/-- Purely anti-chiral collapse ($N = 0$, $S = -P$). -/
theorem purely_antichiral_pde_collapse {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf0 : f 0 = 0)
    (hpos : ∀ s ≥ 0, 0 < deriv f s)
    (hpde : ∀ s ≥ 0, IsLorentzInvariantPDE (fun x _ ↦ f x) s (-s)) :
    ∀ s ≥ 0, f s = s := by
  refine purely_chiral_pde_collapse hf hf0 hpos fun s hs ↦ ?_
  have h := hpde s hs
  rw [isLorentzInvariantPDE_def, partialS_def, partialP_def] at h ⊢
  rcases h with ⟨hfs, _, heq⟩
  refine ⟨hfs, differentiableAt_const (f s), ?_⟩
  simp only [deriv_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero] at heq ⊢
  linarith

/-- Cleared-denominator duality-invariance PDE for 4d nonlinear electrodynamics:
$L$ has partial derivatives at $(S, P)$ and satisfies
$P(L_S^2 - L_P^2) - 2 S L_S L_P = P$. -/
def isDualityInvariantPDE (L : ℝ → ℝ → ℝ) (s p : ℝ) : Prop :=
  DifferentiableAt ℝ (fun x ↦ L x p) s ∧
  DifferentiableAt ℝ (fun y ↦ L s y) p ∧
  p * (partialS L s p ^ 2 - partialP L s p ^ 2) - 2 * s * partialS L s p * partialP L s p = p

theorem isDualityInvariantPDE_def (L : ℝ → ℝ → ℝ) (s p : ℝ) :
    isDualityInvariantPDE L s p ↔
      DifferentiableAt ℝ (fun x ↦ L x p) s ∧
      DifferentiableAt ℝ (fun y ↦ L s y) p ∧
      p * (partialS L s p ^ 2 - partialP L s p ^ 2) -
        2 * s * partialS L s p * partialP L s p = p := by unfold isDualityInvariantPDE; rfl

theorem isDualityInvariantPDE_iff_div {L : ℝ → ℝ → ℝ} {s p : ℝ} (hp : p ≠ 0) :
    isDualityInvariantPDE L s p ↔
      DifferentiableAt ℝ (fun x ↦ L x p) s ∧
      DifferentiableAt ℝ (fun y ↦ L s y) p ∧
      partialS L s p ^ 2 - 2 * s / p * partialS L s p * partialP L s p -
        partialP L s p ^ 2 = 1 := by
  rw [isDualityInvariantPDE_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h
  · refine mul_left_cancel₀ hp ?_
    calc p * (partialS L s p ^ 2 - 2 * s / p * partialS L s p * partialP L s p -
            partialP L s p ^ 2)
        = p * (partialS L s p ^ 2 - partialP L s p ^ 2) -
            2 * s * partialS L s p * partialP L s p := by field_simp [hp]; ring
      _ = p * 1 := by rw [h, mul_one]
  · calc p * (partialS L s p ^ 2 - partialP L s p ^ 2) - 2 * s * partialS L s p * partialP L s p
        = p * (partialS L s p ^ 2 - 2 * s / p * partialS L s p * partialP L s p -
            partialP L s p ^ 2) := by field_simp [hp]; ring
      _ = p := by rw [h, mul_one]

/-! ### 3. Simplified Stress Tensor Operators & ModMax-Born-Infeld Solution -/

/-- Simplified formula for $\mathcal{O}_{\TT}$ in terms of $V$, $V_S$, $V_P$. -/
theorem opTTbar_chiralStressTensor (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    opTTbar (chiralStressTensor V s p) minkowskiMetric2D =
      V s p * (s * partialS V s p + p * partialP V s p) - (V s p ^ 2 + p ^ 2) / 2 := by
  rw [opTTbar_def, chiralStressTensor_trace_eq, chiralStressTensor_traceSq_eq,
    chiralStressTrace_def, chiralStressTraceSq_def]; ring

/-- Simplified formula for $\mathcal{R}$ in terms of $V$, $V_S$, $V_P$. -/
theorem opRootTT_chiralStressTensor (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    opRootTT (chiralStressTensor V s p) minkowskiMetric2D =
      Real.sqrt ((s * partialS V s p + p * partialP V s p + p) *
        (s * partialS V s p + p * partialP V s p - p)) := by
  rw [opRootTT_def, chiralStressTensor_trace_eq, chiralStressTensor_traceSq_eq,
    chiralStressTrace_def, chiralStressTraceSq_def]
  have halg : V s p ^ 2 - 2 * p ^ 2 + (V s p - 2 * (s * partialS V s p + p * partialP V s p)) ^ 2
      - (-2 * (V s p - s * partialS V s p - p * partialP V s p)) ^ 2 / 2 =
        2 * ((s * partialS V s p + p * partialP V s p + p) *
          (s * partialS V s p + p * partialP V s p - p)) := by ring
  rw [halg, Real.sqrt_mul (by norm_num)]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsq2]

private lemma abs_lt_implies_sq_sub_sq_pos {s p : ℝ} (hsp : |p| < s) : 0 < s ^ 2 - p ^ 2 := by
  have hp2 : p ^ 2 < s ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos ((abs_nonneg p).trans_lt hsp)]; exact hsp)
  linarith

private lemma modMaxA_hasDerivAt_s {γ s p : ℝ} (hsp : |p| < s) :
    HasDerivAt (fun x ↦ Real.cosh γ * x + Real.sinh γ * Real.sqrt (x ^ 2 - p ^ 2))
      (Real.cosh γ + Real.sinh γ * (s / Real.sqrt (s ^ 2 - p ^ 2))) s := by
  have hrpos := abs_lt_implies_sq_sub_sq_pos hsp
  have hrne : Real.sqrt (s ^ 2 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hsub : HasDerivAt (fun x ↦ x ^ 2 - p ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).sub_const (p ^ 2)
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (x ^ 2 - p ^ 2))
      (s / Real.sqrt (s ^ 2 - p ^ 2)) s :=
    (hsub.sqrt hrpos.ne').congr_deriv (by field_simp [hrne])
  exact (((hasDerivAt_id s).const_mul (Real.cosh γ)).fun_add
    (hsqrt.const_mul (Real.sinh γ))).congr_deriv (by simp)

private lemma modMaxA_hasDerivAt_p {γ s p : ℝ} (hsp : |p| < s) :
    HasDerivAt (fun y ↦ Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - y ^ 2))
      (-Real.sinh γ * (p / Real.sqrt (s ^ 2 - p ^ 2))) p := by
  have hrpos := abs_lt_implies_sq_sub_sq_pos hsp
  have hrne : Real.sqrt (s ^ 2 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hsub : HasDerivAt (fun y ↦ s ^ 2 - y ^ 2) (-2 * p) p := by
    simpa [neg_mul] using (hasDerivAt_pow 2 p).const_sub (s ^ 2)
  have hsqrt : HasDerivAt (fun y ↦ Real.sqrt (s ^ 2 - y ^ 2))
      (-(p / Real.sqrt (s ^ 2 - p ^ 2))) p :=
    (hsub.sqrt hrpos.ne').congr_deriv (by field_simp [hrne])
  exact ((hsqrt.const_mul (Real.sinh γ)).const_add (Real.cosh γ * s)).congr_deriv (by ring)

private lemma modMaxA_dot_eq {γ s p : ℝ} (hsp : |p| < s) :
    s * (Real.cosh γ + Real.sinh γ * (s / Real.sqrt (s ^ 2 - p ^ 2))) +
        p * (-Real.sinh γ * (p / Real.sqrt (s ^ 2 - p ^ 2))) =
      Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2) := by
  have hrpos := abs_lt_implies_sq_sub_sq_pos hsp
  have hr2 : Real.sqrt (s ^ 2 - p ^ 2) ^ 2 = s ^ 2 - p ^ 2 := Real.sq_sqrt hrpos.le
  have hrne : Real.sqrt (s ^ 2 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  field_simp [hrne]; ring_nf; rw [hr2]; ring

private lemma modMaxBornInfeldV_hasDerivAt_s {γ lam s p : ℝ} (hsp : |p| < s)
    (hD : 0 < 1 + 2 * lam * (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) +
      lam ^ 2 * p ^ 2) :
    let r := Real.sqrt (s ^ 2 - p ^ 2)
    let a := Real.cosh γ * s + Real.sinh γ * r
    let sqD := Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2)
    HasDerivAt (fun x ↦ modMaxBornInfeldV γ lam x p)
      ((Real.cosh γ + Real.sinh γ * (s / r)) / sqD) s := by
  intro r a sqD
  have ha := modMaxA_hasDerivAt_s (γ := γ) hsp
  by_cases hlam : lam = 0
  · subst hlam
    have hEq : (fun x ↦ modMaxBornInfeldV γ 0 x p) =
        fun x ↦ Real.cosh γ * x + Real.sinh γ * Real.sqrt (x ^ 2 - p ^ 2) :=
      funext fun x ↦ modMaxBornInfeldV_zero_lam γ x p
    rw [hEq]; simpa [sqD, r] using ha
  · have hDfun := ((ha.const_mul (2 * lam)).const_add 1).add_const (lam ^ 2 * p ^ 2)
    have hsqrt := ((hDfun.sqrt hD.ne').sub_const 1).div_const lam
    have hEq : (fun x ↦ modMaxBornInfeldV γ lam x p) = fun x ↦ (Real.sqrt (1 + 2 * lam *
        (Real.cosh γ * x + Real.sinh γ * Real.sqrt (x ^ 2 - p ^ 2)) +
          lam ^ 2 * p ^ 2) - 1) / lam :=
      funext fun x ↦ by simp [modMaxBornInfeldV_def, hlam]
    rw [hEq]
    refine hsqrt.congr_deriv ?_
    have hsqne : sqD ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    change 2 * lam * (Real.cosh γ + Real.sinh γ * (s / r)) / (2 * sqD) / lam = _
    field_simp [hlam, hsqne]

/-- Partial derivative $\partial_S V$ of the ModMax-Born-Infeld interaction function. -/
theorem modMaxBornInfeldV_partialS {γ lam s p : ℝ} (hsp : |p| < s)
    (hD : 0 < 1 + 2 * lam * (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) +
      lam ^ 2 * p ^ 2) :
    let r := Real.sqrt (s ^ 2 - p ^ 2)
    let a := Real.cosh γ * s + Real.sinh γ * r
    let sqD := Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2)
    partialS (modMaxBornInfeldV γ lam) s p = (Real.cosh γ + Real.sinh γ * (s / r)) / sqD := by
  rw [partialS_def]; exact (modMaxBornInfeldV_hasDerivAt_s hsp hD).deriv

private lemma modMaxBornInfeldV_hasDerivAt_p {γ lam s p : ℝ} (hsp : |p| < s)
    (hD : 0 < 1 + 2 * lam * (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) +
      lam ^ 2 * p ^ 2) :
    let r := Real.sqrt (s ^ 2 - p ^ 2)
    let a := Real.cosh γ * s + Real.sinh γ * r
    let sqD := Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2)
    HasDerivAt (fun y ↦ modMaxBornInfeldV γ lam s y)
      ((-Real.sinh γ * (p / r) + lam * p) / sqD) p := by
  intro r a sqD
  have ha := modMaxA_hasDerivAt_p (γ := γ) hsp
  by_cases hlam : lam = 0
  · subst hlam
    have hEq : (fun y ↦ modMaxBornInfeldV γ 0 s y) =
        fun y ↦ Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - y ^ 2) :=
      funext fun y ↦ modMaxBornInfeldV_zero_lam γ s y
    rw [hEq]; simpa [sqD, r] using ha
  · have hDfun := ((ha.const_mul (2 * lam)).const_add 1).fun_add
      ((hasDerivAt_pow 2 p).const_mul (lam ^ 2))
    have hsqrt := ((hDfun.sqrt hD.ne').sub_const 1).div_const lam
    have hEq : (fun y ↦ modMaxBornInfeldV γ lam s y) = fun y ↦ (Real.sqrt (1 + 2 * lam *
        (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - y ^ 2)) +
          lam ^ 2 * y ^ 2) - 1) / lam :=
      funext fun y ↦ by simp [modMaxBornInfeldV_def, hlam]
    rw [hEq]
    refine hsqrt.congr_deriv ?_
    have hsqne : sqD ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    dsimp only [sqD, a, r] at hsqne ⊢
    field_simp [hlam, hsqne]

/-- Partial derivative $\partial_P V$ of the ModMax-Born-Infeld interaction function. -/
theorem modMaxBornInfeldV_partialP {γ lam s p : ℝ} (hsp : |p| < s)
    (hD : 0 < 1 + 2 * lam * (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) +
      lam ^ 2 * p ^ 2) :
    let r := Real.sqrt (s ^ 2 - p ^ 2)
    let a := Real.cosh γ * s + Real.sinh γ * r
    let sqD := Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2)
    partialP (modMaxBornInfeldV γ lam) s p = (-Real.sinh γ * (p / r) + lam * p) / sqD := by
  rw [partialP_def]; exact (modMaxBornInfeldV_hasDerivAt_p hsp hD).deriv

/-- The ModMax-Born-Infeld interaction function satisfies `IsLorentzInvariantPDE` on the regular
locus. -/
theorem modMaxBornInfeldV_isLorentzInvariantPDE {γ lam s p : ℝ} (hsp : |p| < s)
    (hD : 0 < 1 + 2 * lam * (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) +
      lam ^ 2 * p ^ 2) :
    IsLorentzInvariantPDE (modMaxBornInfeldV γ lam) s p := by
  rw [isLorentzInvariantPDE_def]
  refine ⟨(modMaxBornInfeldV_hasDerivAt_s hsp hD).differentiableAt,
    (modMaxBornInfeldV_hasDerivAt_p hsp hD).differentiableAt, ?_⟩
  rw [modMaxBornInfeldV_partialS hsp hD, modMaxBornInfeldV_partialP hsp hD]
  set r := Real.sqrt (s ^ 2 - p ^ 2)
  set a := Real.cosh γ * s + Real.sinh γ * r
  set sqD := Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2)
  have hrpos := abs_lt_implies_sq_sub_sq_pos hsp
  have hr2 : r ^ 2 = s ^ 2 - p ^ 2 := Real.sq_sqrt hrpos.le
  have hsqD2 : sqD ^ 2 = 1 + 2 * lam * a + lam ^ 2 * p ^ 2 := Real.sq_sqrt hD.le
  have hch : Real.cosh γ ^ 2 - Real.sinh γ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq γ
  have hrne : r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  have hsqne : sqD ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hvs : (Real.cosh γ + Real.sinh γ * (s / r)) / sqD =
      (Real.cosh γ * r + Real.sinh γ * s) / (r * sqD) := by field_simp [hrne, hsqne]
  have hvp : (-Real.sinh γ * (p / r) + lam * p) / sqD =
      (-Real.sinh γ * p + lam * p * r) / (r * sqD) := by field_simp [hrne, hsqne]
  rw [hvs, hvp]; field_simp [hrne, hsqne]; rw [hsqD2]
  linear_combination (p * r ^ 2) * hch +
    (p * Real.sinh γ ^ 2 - 2 * lam * p * r * Real.sinh γ) * hr2

/-- The ModMax-Born-Infeld interaction function obeys $\partial_\lambda V = -\mathcal{O}_{\TT}$
for both $\lambda \neq 0$ and $\lambda = 0$. -/
theorem modMaxBornInfeldV_hasDerivAt_lam {γ lam s p : ℝ} (hsp : |p| < s)
    (hD : 0 < 1 + 2 * lam * (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) +
      lam ^ 2 * p ^ 2) :
    HasDerivAt (fun lam' ↦ modMaxBornInfeldV γ lam' s p)
      (-opTTbar (chiralStressTensor (modMaxBornInfeldV γ lam) s p) minkowskiMetric2D) lam := by
  rw [opTTbar_chiralStressTensor, modMaxBornInfeldV_partialS hsp hD,
    modMaxBornInfeldV_partialP hsp hD]
  set r := Real.sqrt (s ^ 2 - p ^ 2)
  set a := Real.cosh γ * s + Real.sinh γ * r
  set sqD := Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2)
  have hsqD2 : sqD ^ 2 = 1 + 2 * lam * a + lam ^ 2 * p ^ 2 := Real.sq_sqrt hD.le
  have hsqne : sqD ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hdot : s * (Real.cosh γ + Real.sinh γ * (s / r)) + p * (-Real.sinh γ * (p / r) + lam * p) =
      a + lam * p ^ 2 := by linear_combination modMaxA_dot_eq (γ := γ) hsp
  by_cases hlam : lam = 0
  · subst hlam
    have htgt : -(modMaxBornInfeldV γ 0 s p * (s * ((Real.cosh γ + Real.sinh γ * (s / r)) / sqD) +
        p * ((-Real.sinh γ * (p / r) + 0 * p) / sqD)) -
        (modMaxBornInfeldV γ 0 s p ^ 2 + p ^ 2) / 2) = (p ^ 2 - a ^ 2) / 2 := by
      have hsq1 : sqD = 1 := by simp [sqD]
      have hdot0 : s * (Real.cosh γ + Real.sinh γ * (s / r)) +
          p * (-Real.sinh γ * (p / r) + 0 * p) = a := by simpa using hdot
      rw [hsq1, div_one, div_one, modMaxBornInfeldV_zero_lam]
      change -(a * (s * (Real.cosh γ + Real.sinh γ * (s / r)) +
        p * (-Real.sinh γ * (p / r) + 0 * p)) - (a ^ 2 + p ^ 2) / 2) = _
      rw [hdot0]; ring
    rw [htgt, hasDerivAt_iff_tendsto_slope_zero]
    have hDc : Continuous (fun l : ℝ ↦ 1 + 2 * l * a + l ^ 2 * p ^ 2) := by fun_prop
    have hAc : Continuous (fun l : ℝ ↦ 1 + l * a) := by fun_prop
    have hDn : ∀ᶠ l in nhds (0 : ℝ), 0 < 1 + 2 * l * a + l ^ 2 * p ^ 2 :=
      hDc.continuousAt.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by norm_num))
    have hAn : ∀ᶠ l in nhds (0 : ℝ), 0 < 1 + l * a :=
      hAc.continuousAt.eventually ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by norm_num))
    have hslope : (fun l : ℝ ↦ l⁻¹ • (modMaxBornInfeldV γ (0 + l) s p -
        modMaxBornInfeldV γ 0 s p)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun l ↦ (p ^ 2 - a ^ 2) / (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) + (1 + l * a)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hDn, nhdsWithin_le_nhds hAn]
        with l hl hDl hAl
      have hl0 : l ≠ 0 := hl
      have hden : 0 < Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) + (1 + l * a) :=
        add_pos (Real.sqrt_pos.mpr hDl) hAl
      have hrat : (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) - (1 + l * a)) *
          (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) + (1 + l * a)) =
            l ^ 2 * (p ^ 2 - a ^ 2) := by
        linear_combination Real.sq_sqrt hDl.le
      rw [zero_add, smul_eq_mul, modMaxBornInfeldV_def, ite_eq_right_iff.mpr fun h ↦ absurd h hl0,
        modMaxBornInfeldV_zero_lam]
      change l⁻¹ * ((Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) - 1) / l - a) = _
      have hdiff : (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) - 1) / l - a =
          (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) - (1 + l * a)) / l := by
        field_simp [hl0]; ring
      rw [hdiff]
      calc l⁻¹ * ((Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) - (1 + l * a)) / l)
          = ((Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) - (1 + l * a)) *
              (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) + (1 + l * a))) /
              (l ^ 2 * (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) + (1 + l * a))) := by
            field_simp [hl0, hden.ne']
        _ = (p ^ 2 - a ^ 2) / (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) + (1 + l * a)) := by
            rw [hrat]; field_simp [hl0, hden.ne']
    have htend : Filter.Tendsto (fun l : ℝ ↦
        (p ^ 2 - a ^ 2) / (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) + (1 + l * a)))
        (nhds (0 : ℝ)) (nhds ((p ^ 2 - a ^ 2) / 2)) := by
      have hcont : ContinuousAt (fun l : ℝ ↦
          (p ^ 2 - a ^ 2) / (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) + (1 + l * a))) 0 :=
        ContinuousAt.div continuousAt_const ((hDc.continuousAt.sqrt).add hAc.continuousAt)
          (by norm_num)
      convert hcont.tendsto using 2; norm_num
    exact (htend.mono_left nhdsWithin_le_nhds).congr' hslope.symm
  · have h1 : HasDerivAt (fun l : ℝ ↦ 1 + 2 * l * a) (2 * a) lam := by
      simpa [mul_assoc] using (((hasDerivAt_id lam).mul_const a).const_mul 2).const_add 1
    have h2 : HasDerivAt (fun l : ℝ ↦ l ^ 2 * p ^ 2) (2 * lam * p ^ 2) lam := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 lam).mul_const (p ^ 2)
    have hdiv := (((h1.fun_add h2).sqrt hD.ne').sub_const 1).fun_div (hasDerivAt_id lam) hlam
    have hnear : (fun l ↦ modMaxBornInfeldV γ l s p) =ᶠ[nhds lam]
        fun l ↦ (Real.sqrt (1 + 2 * l * a + l ^ 2 * p ^ 2) - 1) / id l := by
      filter_upwards [eventually_ne_nhds hlam] with l hl
      simp [modMaxBornInfeldV_def, hl, a, r]
    refine (hdiv.congr_of_eventuallyEq hnear).congr_deriv ?_
    rw [modMaxBornInfeldV_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlam]
    change (((2 * a + 2 * lam * p ^ 2) / (2 * sqD) * lam - (sqD - 1) * 1) / lam ^ 2) =
      -((sqD - 1) / lam * (s * ((Real.cosh γ + Real.sinh γ * (s / r)) / sqD) +
        p * ((-Real.sinh γ * (p / r) + lam * p) / sqD)) - (((sqD - 1) / lam) ^ 2 + p ^ 2) / 2)
    have hsum : s * ((Real.cosh γ + Real.sinh γ * (s / r)) / sqD) +
        p * ((-Real.sinh γ * (p / r) + lam * p) / sqD) = (a + lam * p ^ 2) / sqD := by
      field_simp [hsqne]; linear_combination hdot
    rw [hsum]; field_simp [hlam, hsqne]
    linear_combination -sqD * hsqD2

/-- Repaired $\gamma$-flow equation for ModMax-Born-Infeld: $\partial_\gamma V = +\mathcal{R}$. -/
theorem modMaxBornInfeldV_hasDerivAt_gamma {γ lam s p : ℝ} (hsp : |p| < s)
    (hD : 0 < 1 + 2 * lam * (Real.cosh γ * s + Real.sinh γ * Real.sqrt (s ^ 2 - p ^ 2)) +
      lam ^ 2 * p ^ 2)
    (hgpos : 0 ≤ Real.sinh γ * s + Real.cosh γ * Real.sqrt (s ^ 2 - p ^ 2)) :
    HasDerivAt (fun γ' ↦ modMaxBornInfeldV γ' lam s p)
      (opRootTT (chiralStressTensor (modMaxBornInfeldV γ lam) s p) minkowskiMetric2D) γ := by
  rw [opRootTT_chiralStressTensor, modMaxBornInfeldV_partialS hsp hD,
    modMaxBornInfeldV_partialP hsp hD]
  set r := Real.sqrt (s ^ 2 - p ^ 2)
  set a := Real.cosh γ * s + Real.sinh γ * r
  set da := Real.sinh γ * s + Real.cosh γ * r
  set sqD := Real.sqrt (1 + 2 * lam * a + lam ^ 2 * p ^ 2)
  have hrpos := abs_lt_implies_sq_sub_sq_pos hsp
  have hr2 : r ^ 2 = s ^ 2 - p ^ 2 := Real.sq_sqrt hrpos.le
  have hsqD2 : sqD ^ 2 = 1 + 2 * lam * a + lam ^ 2 * p ^ 2 := Real.sq_sqrt hD.le
  have hsqpos : 0 < sqD := Real.sqrt_pos.mpr hD
  have hsqne : sqD ≠ 0 := hsqpos.ne'
  have hch : Real.cosh γ ^ 2 - Real.sinh γ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq γ
  have hda2 : a ^ 2 - p ^ 2 = da ^ 2 := by
    dsimp [a, da]; linear_combination (s ^ 2 - r ^ 2) * hch - hr2
  have hdot : s * (Real.cosh γ + Real.sinh γ * (s / r)) + p * (-Real.sinh γ * (p / r) + lam * p) =
      a + lam * p ^ 2 := by linear_combination modMaxA_dot_eq (γ := γ) hsp
  have hroot : Real.sqrt ((s * ((Real.cosh γ + Real.sinh γ * (s / r)) / sqD) +
      p * ((-Real.sinh γ * (p / r) + lam * p) / sqD) + p) *
      (s * ((Real.cosh γ + Real.sinh γ * (s / r)) / sqD) +
      p * ((-Real.sinh γ * (p / r) + lam * p) / sqD) - p)) = da / sqD := by
    have hsum : s * ((Real.cosh γ + Real.sinh γ * (s / r)) / sqD) +
        p * ((-Real.sinh γ * (p / r) + lam * p) / sqD) = (a + lam * p ^ 2) / sqD := by
      field_simp [hsqne]; linear_combination hdot
    rw [hsum]
    have hsq : ((a + lam * p ^ 2) / sqD + p) * ((a + lam * p ^ 2) / sqD - p) =
        (da / sqD) ^ 2 := by
      field_simp [hsqne]; linear_combination -(p ^ 2) * hsqD2 + hda2
    rw [hsq, Real.sqrt_sq (div_nonneg hgpos hsqpos.le)]
  rw [hroot]
  have ha_g : HasDerivAt (fun g ↦ Real.cosh g * s + Real.sinh g * r) da γ :=
    ((Real.hasDerivAt_cosh γ).mul_const s).fun_add ((Real.hasDerivAt_sinh γ).mul_const r)
  by_cases hlam : lam = 0
  · subst hlam
    have hsq1 : sqD = 1 := by simp [sqD]
    rw [hsq1, div_one]
    exact ha_g.congr_of_eventuallyEq (Filter.Eventually.of_forall fun g ↦
      modMaxBornInfeldV_zero_lam g s p)
  · have hDfun := ((ha_g.const_mul (2 * lam)).const_add 1).add_const (lam ^ 2 * p ^ 2)
    have hdiv := ((hDfun.sqrt hD.ne').sub_const 1).div_const lam
    have hEq : (fun g ↦ (Real.sqrt (1 + 2 * lam * (Real.cosh g * s + Real.sinh g * r) +
        lam ^ 2 * p ^ 2) - 1) / lam) = fun g ↦ modMaxBornInfeldV g lam s p :=
      funext fun g ↦ by simp [modMaxBornInfeldV_def, hlam, r]
    rw [hEq] at hdiv
    refine hdiv.congr_deriv ?_
    change 2 * lam * da / (2 * sqD) / lam = da / sqD; field_simp [hlam, hsqne]

/-! ### 4. Lorentz-Invariant Observables, Linearized & All-Orders Flows -/

/-- On-shell Lorentz boost derivative of an observable $\mathcal{O}(S, P)$. -/
theorem obs_onShellBoost_hasDerivAt {N NBar : ℕ} {V O : ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : DifferentiableAt ℝ (Function.uncurry V) (chiralInvS u v, chiralInvP u v))
    (hO : DifferentiableAt ℝ (Function.uncurry O) (chiralInvS u v, chiralInvP u v)) :
    let s := chiralInvS u v
    let p := chiralInvP u v
    let Vinv := fun x y ↦ V (chiralInvS x y) (chiralInvP x y)
    let du : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ gradChiral Vinv u v i
    let dv : EuclideanSpace ℝ (Fin NBar) := WithLp.toLp 2 fun j ↦ -gradAnti Vinv u v j
    HasDerivAt (fun ε : ℝ ↦ O (chiralInvS (u + ε • du) (v + ε • dv))
        (chiralInvP (u + ε • du) (v + ε • dv)))
      (2 * (p * (partialS V s p * partialS O s p + partialP V s p * partialP O s p) +
        s * (partialS V s p * partialP O s p + partialP V s p * partialS O s p))) 0 := by
  intro s p Vinv du dv
  have hdu : du = (partialS V s p + partialP V s p) • u := by
    ext i; exact gradChiral_inv hV i
  have hdv : dv = (-(partialS V s p - partialP V s p)) • v := by
    ext j; change -gradAnti Vinv u v j = _; rw [gradAnti_inv hV j]; simp; ring
  have hu : HasDerivAt (fun ε : ℝ ↦ u + ε • du) du 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u
  have hv : HasDerivAt (fun ε : ℝ ↦ v + ε • dv) dv 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add v
  have hiu : ⟪u, du⟫ = (partialS V s p + partialP V s p) * ‖u‖ ^ 2 := by
    rw [hdu, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hiv : ⟪v, dv⟫ = (partialP V s p - partialS V s p) * ‖v‖ ^ 2 := by
    rw [hdv, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hu0 : u + (0 : ℝ) • du = u := by simp
  have hv0 : v + (0 : ℝ) • dv = v := by simp
  have hS : HasDerivAt (fun ε : ℝ ↦ chiralInvS (u + ε • du) (v + ε • dv))
      (2 * (p * partialS V s p + s * partialP V s p)) 0 := by
    refine ((hu.norm_sq.fun_add hv.norm_sq).div_const 2 |>.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ chiralInvS_def _ _)
    rw [hu0, hv0, hiu, hiv]; simp only [s, p, chiralInvS_def, chiralInvP_def]; ring
  have hP : HasDerivAt (fun ε : ℝ ↦ chiralInvP (u + ε • du) (v + ε • dv))
      (2 * (s * partialS V s p + p * partialP V s p)) 0 := by
    refine ((hu.norm_sq.fun_sub hv.norm_sq).div_const 2 |>.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε ↦ chiralInvP_def _ _)
    rw [hu0, hv0, hiu, hiv]; simp only [s, p, chiralInvS_def, chiralInvP_def]; ring
  have hO' : HasFDerivAt (Function.uncurry O)
      (fderiv ℝ (Function.uncurry O) (s, p))
      (chiralInvS (u + (0 : ℝ) • du) (v + (0 : ℝ) • dv),
        chiralInvP (u + (0 : ℝ) • du) (v + (0 : ℝ) • dv)) := by
    simpa [hu0, hv0] using hO.hasFDerivAt
  refine ((hO'.comp 0 (hS.hasFDerivAt.prodMk hP.hasFDerivAt)).hasDerivAt).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [partialS_partialP_fderiv hO]; ring

/-- On-shell boost invariance $\delta \mathcal{O} \simeq 0$ of $\mathcal{O}(S, P)$
is equivalent (for all $u, v$, even at $P = 0$) to `IsLorentzInvariantObsPDE V O s p`. -/
theorem obs_boost_invariant_iff {N NBar : ℕ} {V O : ℝ → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin NBar)}
    (hV : DifferentiableAt ℝ (Function.uncurry V) (chiralInvS u v, chiralInvP u v))
    (hO : DifferentiableAt ℝ (Function.uncurry O) (chiralInvS u v, chiralInvP u v)) :
    let s := chiralInvS u v
    let p := chiralInvP u v
    let Vinv := fun x y ↦ V (chiralInvS x y) (chiralInvP x y)
    let du : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ gradChiral Vinv u v i
    let dv : EuclideanSpace ℝ (Fin NBar) := WithLp.toLp 2 fun j ↦ -gradAnti Vinv u v j
    deriv (fun ε : ℝ ↦ O (chiralInvS (u + ε • du) (v + ε • dv))
        (chiralInvP (u + ε • du) (v + ε • dv))) 0 = 0 ↔
      IsLorentzInvariantObsPDE V O s p := by
  intro s p Vinv du dv
  have hVs : DifferentiableAt ℝ (fun x ↦ V x p) s := by
    have h := hV.hasFDerivAt.comp s
      ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) p s))
    exact h.differentiableAt
  have hVp : DifferentiableAt ℝ (fun y ↦ V s y) p := by
    have h := hV.hasFDerivAt.comp p
      ((hasFDerivAt_const (𝕜 := ℝ) s p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
    exact h.differentiableAt
  have hOs : DifferentiableAt ℝ (fun x ↦ O x p) s := by
    have h := hO.hasFDerivAt.comp s
      ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) p s))
    exact h.differentiableAt
  have hOp : DifferentiableAt ℝ (fun y ↦ O s y) p := by
    have h := hO.hasFDerivAt.comp p
      ((hasFDerivAt_const (𝕜 := ℝ) s p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p))
    exact h.differentiableAt
  rw [(obs_onShellBoost_hasDerivAt hV hO).deriv, isLorentzInvariantObsPDE_def]
  constructor
  · intro h; exact ⟨hVs, hVp, hOs, hOp, by linarith⟩
  · rintro ⟨_, _, _, _, h⟩; linarith

/-- Cleared-denominator Lorentz-invariance PDE residual
$P(V_S^2 + V_P^2) + 2 S V_S V_P - P$. -/
noncomputable def lorentzPDEResidual (V : ℝ → ℝ → ℝ) (s p : ℝ) : ℝ :=
  p * (partialS V s p ^ 2 + partialP V s p ^ 2) + 2 * s * partialS V s p * partialP V s p - p

theorem lorentzPDEResidual_def (V : ℝ → ℝ → ℝ) (s p : ℝ) :
    lorentzPDEResidual V s p =
      p * (partialS V s p ^ 2 + partialP V s p ^ 2) +
        2 * s * partialS V s p * partialP V s p - p := by unfold lorentzPDEResidual; rfl

theorem isLorentzInvariantPDE_iff_residual_eq_zero (V : ℝ → ℝ → ℝ) (s p : ℝ)
    (hVs : DifferentiableAt ℝ (fun x ↦ V x p) s)
    (hVp : DifferentiableAt ℝ (fun y ↦ V s y) p) :
    IsLorentzInvariantPDE V s p ↔ lorentzPDEResidual V s p = 0 := by
  rw [isLorentzInvariantPDE_def, lorentzPDEResidual_def, sub_eq_zero]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hVs, hVp, h⟩⟩

/-- Linearized Lorentz-preserving deformation derivative at $\lambda = 0$ for
$V \mapsto V + \lambda \mathcal{O}$. -/
theorem linearized_flow_hasDerivAt {V O : ℝ → ℝ → ℝ} {s p : ℝ}
    (hVs : DifferentiableAt ℝ (fun x ↦ V x p) s)
    (hVp : DifferentiableAt ℝ (fun y ↦ V s y) p)
    (hOs : DifferentiableAt ℝ (fun x ↦ O x p) s)
    (hOp : DifferentiableAt ℝ (fun y ↦ O s y) p) :
    HasDerivAt (fun lam : ℝ ↦ lorentzPDEResidual (fun x y ↦ V x y + lam * O x y) s p)
      (2 * (p * (partialS V s p * partialS O s p + partialP V s p * partialP O s p) +
        s * (partialS V s p * partialP O s p + partialP V s p * partialS O s p))) 0 := by
  have hS : ∀ lam, partialS (fun x y ↦ V x y + lam * O x y) s p =
      partialS V s p + lam * partialS O s p := fun lam ↦ by
    rw [partialS_def, partialS_def, partialS_def]
    exact (hVs.hasDerivAt.fun_add (hOs.hasDerivAt.const_mul lam)).deriv
  have hP : ∀ lam, partialP (fun x y ↦ V x y + lam * O x y) s p =
      partialP V s p + lam * partialP O s p := fun lam ↦ by
    rw [partialP_def, partialP_def, partialP_def]
    exact (hVp.hasDerivAt.fun_add (hOp.hasDerivAt.const_mul lam)).deriv
  have hSd : HasDerivAt (fun lam ↦ partialS V s p + lam * partialS O s p) (partialS O s p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (partialS O s p)).const_add (partialS V s p)
  have hPd : HasDerivAt (fun lam ↦ partialP V s p + lam * partialP O s p) (partialP O s p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (partialP O s p)).const_add (partialP V s p)
  have htot := ((((hSd.pow 2).fun_add (hPd.pow 2)).const_mul p).fun_add
    ((hSd.fun_mul hPd).const_mul (2 * s))).sub_const p
  refine (htot.congr_deriv (by simp; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun lam ↦ ?_)
  dsimp only; simp only [Pi.pow_apply]; rw [lorentzPDEResidual_def, hS lam, hP lam]; ring

/-- Linearized equivalence: $V + \lambda \mathcal{O}$ preserves `IsLorentzInvariantPDE` to
first order in $\lambda$ iff `IsLorentzInvariantObsPDE V O s p`. -/
theorem linearized_flow_iff {V O : ℝ → ℝ → ℝ} {s p : ℝ}
    (hVs : DifferentiableAt ℝ (fun x ↦ V x p) s)
    (hVp : DifferentiableAt ℝ (fun y ↦ V s y) p)
    (hOs : DifferentiableAt ℝ (fun x ↦ O x p) s)
    (hOp : DifferentiableAt ℝ (fun y ↦ O s y) p) :
    deriv (fun lam : ℝ ↦ lorentzPDEResidual (fun x y ↦ V x y + lam * O x y) s p) 0 = 0 ↔
      IsLorentzInvariantObsPDE V O s p := by
  rw [(linearized_flow_hasDerivAt hVs hVp hOs hOp).deriv, isLorentzInvariantObsPDE_def]
  constructor
  · intro h; exact ⟨hVs, hVp, hOs, hOp, by linarith⟩
  · rintro ⟨_, _, _, _, h⟩; linarith

private lemma schwarz_deriv_comm {G : ℝ → ℝ → ℝ} {a b : ℝ}
    (hG : ContDiffAt ℝ 2 (Function.uncurry G) (a, b)) :
    HasDerivAt (fun x ↦ deriv (fun y ↦ G x y) b)
      (deriv (fun y ↦ deriv (fun x ↦ G x y) a) b) a := by
  have hnear : ∀ᶠ q in nhds (a, b), ContDiffAt ℝ 2 (Function.uncurry G) q :=
    hG.eventually (by simp)
  have hsymm := (hG.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (1, 0)
  have hf1 := (hG.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h1 : (fun x ↦ deriv (fun y ↦ G x y) b) =ᶠ[nhds a]
      fun x ↦ fderiv ℝ (Function.uncurry G) (x, b) (0, 1) := by
    have hx := ((continuous_id.prodMk continuous_const).continuousAt.tendsto (x := a)).eventually
      hnear
    filter_upwards [hx] with x hqx
    have hc := ((hqx.differentiableAt two_ne_zero).hasFDerivAt.comp b
      ((hasFDerivAt_const (𝕜 := ℝ) x b).prodMk (hasFDerivAt_id (𝕜 := ℝ) b))).hasDerivAt
    simpa [Function.comp_def] using hc.deriv
  have h2 : (fun y ↦ deriv (fun x ↦ G x y) a) =ᶠ[nhds b]
      fun y ↦ fderiv ℝ (Function.uncurry G) (a, y) (1, 0) := by
    have hy := ((continuous_const.prodMk continuous_id).continuousAt.tendsto (x := b)).eventually
      hnear
    filter_upwards [hy] with y hqy
    have hc := ((hqy.differentiableAt two_ne_zero).hasFDerivAt.comp a
      ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) y a))).hasDerivAt
    simpa [Function.comp_def] using hc.deriv
  have hd1 := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp a (hf1.hasFDerivAt.comp a
    ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const (𝕜 := ℝ) b a)))).hasDerivAt
  have hd2 := ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp b (hf1.hasFDerivAt.comp b
    ((hasFDerivAt_const (𝕜 := ℝ) a b).prodMk (hasFDerivAt_id (𝕜 := ℝ) b)))).hasDerivAt
  change HasDerivAt (fun x ↦ fderiv ℝ (Function.uncurry G) (x, b) (0, 1)) _ a at hd1
  change HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry G) (a, y) (1, 0)) _ b at hd2
  have hrhs : deriv (fun y ↦ deriv (fun x ↦ G x y) a) b =
      fderiv ℝ (fderiv ℝ (Function.uncurry G)) (a, b) (0, 1) (1, 0) := by
    rw [h2.deriv_eq]; simpa using hd2.deriv
  rw [hrhs, hsymm]
  exact (hd1.congr_of_eventuallyEq h1).congr_deriv (by simp)

/-- Exact $\lambda$-derivative of the Lorentz-invariance PDE residual along a $C^2$ family
$V(\lambda, S, P)$. -/
theorem all_orders_residual_hasDerivAt {V : ℝ → ℝ → ℝ → ℝ} {lam s p : ℝ}
    (hV : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ V q.1 q.2.1 q.2.2) (lam, s, p)) :
    let Vdot : ℝ → ℝ → ℝ := fun x y ↦ deriv (fun l ↦ V l x y) lam
    HasDerivAt (fun l ↦ lorentzPDEResidual (V l) s p)
      (2 * (p * (partialS (V lam) s p * partialS Vdot s p +
          partialP (V lam) s p * partialP Vdot s p) +
        s * (partialS (V lam) s p * partialP Vdot s p +
          partialP (V lam) s p * partialS Vdot s p))) lam := by
  have hS_cd : ContDiffAt ℝ 2 (Function.uncurry (fun l x ↦ V l x p)) (lam, s) :=
    hV.comp (lam, s) ((contDiffAt_fst).prodMk ((contDiffAt_snd).prodMk contDiffAt_const))
  have hP_cd : ContDiffAt ℝ 2 (Function.uncurry (fun l y ↦ V l s y)) (lam, p) :=
    hV.comp (lam, p) ((contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have hS : HasDerivAt (fun l ↦ partialS (V l) s p)
      (partialS (fun x y ↦ deriv (fun l ↦ V l x y) lam) s p) lam := by
    simpa [partialS_def] using schwarz_deriv_comm hS_cd
  have hP : HasDerivAt (fun l ↦ partialP (V l) s p)
      (partialP (fun x y ↦ deriv (fun l ↦ V l x y) lam) s p) lam := by
    simpa [partialP_def] using schwarz_deriv_comm hP_cd
  have htot := ((((hS.pow 2).fun_add (hP.pow 2)).const_mul p).fun_add
    ((hS.fun_mul hP).const_mul (2 * s))).sub_const p
  refine (htot.congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun l ↦ ?_)
  dsimp only; simp only [Pi.pow_apply]; rw [lorentzPDEResidual_def]; ring

/-- All-orders Lorentz-preserving flow theorem: a $C^2$ family $V(\lambda, S, P)$ preserves
`IsLorentzInvariantPDE` for all $\lambda \in \mathbb{R}$ iff $V(0)$ satisfies
`IsLorentzInvariantPDE` and $\partial_\lambda V$ satisfies `IsLorentzInvariantObsPDE` with
respect to $V(\lambda)$ for all $\lambda$. -/
theorem all_orders_flow_iff {V : ℝ → ℝ → ℝ → ℝ} {s p : ℝ}
    (hV : ∀ lam : ℝ, ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ V q.1 q.2.1 q.2.2) (lam, s, p)) :
    (∀ lam : ℝ, IsLorentzInvariantPDE (V lam) s p) ↔
      (IsLorentzInvariantPDE (V 0) s p ∧
        ∀ lam : ℝ, IsLorentzInvariantObsPDE (V lam)
          (fun x y ↦ deriv (fun l ↦ V l x y) lam) s p) := by
  let R : ℝ → ℝ := fun l ↦ lorentzPDEResidual (V l) s p
  have hVs : ∀ lam : ℝ, DifferentiableAt ℝ (fun x ↦ V lam x p) s := fun lam ↦ by
    have h := ((hV lam).differentiableAt two_ne_zero).hasFDerivAt.comp s
      ((hasFDerivAt_const (𝕜 := ℝ) lam s).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) p s)))
    exact h.differentiableAt
  have hVp : ∀ lam : ℝ, DifferentiableAt ℝ (fun y ↦ V lam s y) p := fun lam ↦ by
    have h := ((hV lam).differentiableAt two_ne_zero).hasFDerivAt.comp p
      ((hasFDerivAt_const (𝕜 := ℝ) lam p).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) s p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)))
    exact h.differentiableAt
  have hVdots : ∀ lam : ℝ, DifferentiableAt ℝ (fun x ↦ deriv (fun l ↦ V l x p) lam) s :=
    fun lam ↦ (schwarz_deriv_comm (G := fun x l ↦ V l x p)
      ((hV lam).comp (s, lam)
        (contDiffAt_snd.prodMk (contDiffAt_fst.prodMk contDiffAt_const)))).differentiableAt
  have hVdotp : ∀ lam : ℝ, DifferentiableAt ℝ (fun y ↦ deriv (fun l ↦ V l s y) lam) p :=
    fun lam ↦ (schwarz_deriv_comm (G := fun y l ↦ V l s y)
      ((hV lam).comp (p, lam)
        (contDiffAt_snd.prodMk (contDiffAt_const.prodMk contDiffAt_fst)))).differentiableAt
  have hRderiv : ∀ lam : ℝ,
      HasDerivAt R (2 * (p * (partialS (V lam) s p *
          partialS (fun x y ↦ deriv (fun l ↦ V l x y) lam) s p +
          partialP (V lam) s p * partialP (fun x y ↦ deriv (fun l ↦ V l x y) lam) s p) +
        s * (partialS (V lam) s p * partialP (fun x y ↦ deriv (fun l ↦ V l x y) lam) s p +
          partialP (V lam) s p * partialS (fun x y ↦ deriv (fun l ↦ V l x y) lam) s p)))
        lam := fun lam ↦ all_orders_residual_hasDerivAt (hV lam)
  have hRdiff : Differentiable ℝ R := fun lam ↦ (hRderiv lam).differentiableAt
  constructor
  · intro hpde; refine ⟨hpde 0, fun lam ↦ ?_⟩
    have hR0 : R = 0 := funext fun l ↦
      (isLorentzInvariantPDE_iff_residual_eq_zero (V l) s p (hVs l) (hVp l)).mp (hpde l)
    have hd0 : deriv R lam = 0 := by rw [hR0]; simp
    rw [(hRderiv lam).deriv] at hd0
    rw [isLorentzInvariantObsPDE_def]
    exact ⟨hVs lam, hVp lam, hVdots lam, hVdotp lam, by linarith⟩
  · rintro ⟨hpde0, hobs⟩ lam
    have hconst : R lam = R 0 := by
      refine is_const_of_deriv_eq_zero hRdiff (fun l ↦ ?_) lam 0
      rw [(hRderiv l).deriv]
      have ho := hobs l
      rw [isLorentzInvariantObsPDE_def] at ho
      linarith [ho.2.2.2.2]
    rw [isLorentzInvariantPDE_iff_residual_eq_zero (V lam) s p (hVs lam) (hVp lam)]
    change R lam = 0
    rw [hconst]
    exact (isLorentzInvariantPDE_iff_residual_eq_zero (V 0) s p (hVs 0) (hVp 0)).mp hpde0

end Papers.arxiv_2403_18242
