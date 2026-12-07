module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v2), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01302.Defs
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# $\mathrm{SL}(2, \mathbb{R})$ Gauge Theory, Holonomies, and Prototypical Hyperbolic Geometries

Formalization of §2.1–2.3 of Blau and Youmans (`arXiv:2410.01302v2`) under standard Lean axioms.

## Main declarations

- §2.1 Cartan connection, $\mathrm{SO}(2)$ coframe rotations, flatness-torsion-curvature
  equivalence, and Fefferman–Graham gauge: `coframeRotate`, `coframeRotate_def`,
  `cartanConn_gaugeTransform_coframeRot`, `coframeMetric_coframeRotate`,
  `cartanConn_curvature_eq`, `cartanConn_curvature_eq_zero_iff`, `coframeMetric_fg_eq_iff`,
  `torsion_fg_iff`, `spinCurv_fg_iff`, `fgGeneralVielbein2_diffeq`,
  `cartanConn_fgGeneral_curvature_zero`, `cartanConn_fg_eq_fgConn`, `fgConn_curvature_eq_zero`,
  `a0Conn_curvature_eq_zero`, `coframeMetric_fg_eq_fgMetricTensor`.
- §2.2 Gauge factorization, holonomy conjugacy, and constant-$L_0$ conjugacy classes:
  `fgConn_eq_a0Conn_gaugeTransform`, `isConj_holonomyRho_holonomyA0`, `holonomyA0_basepoint_conj`,
  `pureGauge_gaugeTransform_eq`, `pureGauge_gaugeTransform_holonomy`, `holonomyA0_const_pos`,
  `holonomyA0_degenerate`, `holonomyA0_elliptic_apply`, `holonomyA0_elliptic`,
  `isConj_holonomyA0_elliptic_zero_two`, `holonomyA0_hyperbolic_apply`, `holonomyA0_hyperbolic`,
  `holonomyA0_zero_eq`, `tendsto_eq221_nhdsWithin_zero`, `tendsto_holonomyA0_const_zero`,
  `holonomyA0_zero_ne_parabolicLowerModel_one`, `isConj_holonomyA0_zero_parabolicLowerModel_one`.
- §2.3 Shifted polar forms, cusp limit, and prototypical uniformisation coordinate pullbacks:
  `fgMetricGφφ_shift_cone`, `fgMetricGφφ_shift_degenerate`, `fgMetricGφφ_shift_disc`,
  `fgMetricGφφ_shift_elliptic`, `fgMetricGφφ_shift_funnel`, `standardFunnelMetricGφφ_neg`,
  `standardFunnelMetricGφφ_zero`, `standardFunnelMetricGφφ_gt_throat`,
  `fgMetricGφφ_zero_eq_standardCusp`, `tendsto_fgMetricGφφ_zero`, `discPullbackMetric`,
  `uhpPullbackMetric`, `coneDiscMap`, `funnelUHPMap`, `cuspUHPMap`, and their domain,
  monodromy, and pullback-metric theorems.

## Source correspondence

- `main.tex` §2.1 (`sub:cartan`, lines 547–720): eqs. (2.1)–(2.14).
- `main.tex` §2.2 (`sec:holonomy1`, lines 721–905): eqs. (2.15)–(2.26).
- `main.tex` §2.3 (`sec:examples`, lines 907–1187): eqs. (2.27)–(2.39).

## Formalization notes

- **Eqs. (2.25)–(2.26) (`main.tex` lines 889–904)**: For $L_{+,0} = 0$, the authors drop a factor
  of $2\pi$ when passing from eq. (2.21) to $M_+ = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$
  and $M_- = \begin{pmatrix} 1 & 0 \\ -1 & 1 \end{pmatrix}$. Both direct evaluation of
  `holonomyA0 (fun _ ↦ 0) contDiff_const` and the $L_0 \to 0^+$ limit of eq. (2.21) yield
  `Matrix.SpecialLinearGroup.parabolicLowerModel (2 * Real.pi)`, which is not equal to
  `Matrix.SpecialLinearGroup.parabolicLowerModel 1` (`holonomyA0_zero_ne_parabolicLowerModel_one`)
  but lies in the same $\mathrm{SL}(2, \mathbb{R})$ conjugacy class
  (`isConj_holonomyA0_zero_parabolicLowerModel_one`); similarly orientation reversal yields
  `parabolicLowerModel (-(2 * Real.pi))`, conjugate to `parabolicLowerModel (-1)`.
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open scoped ContDiff MatrixGroups Matrix.Norms.Operator Topology
private lemma hasDerivAt_rho {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} {f' : V} {p : ℝ × ℝ}
    (hf : HasDerivAt (fun ρ ↦ f (ρ, p.2)) f' p.1) : partialRho f p = f' := by
  rw [partialRho_def, hf.deriv]
private lemma hasDerivAt_phi {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} {f' : V} {p : ℝ × ℝ}
    (hf : HasDerivAt (fun φ ↦ f (p.1, φ)) f' p.2) : partialPhi f p = f' := by
  rw [partialPhi_def, hf.deriv]
private lemma hasDerivAt_mat2 {a b c d : ℝ → ℝ} {a' b' c' d' : ℝ} {x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun s ↦ !![a s, b s; c s, d s]) !![a', b'; c', d'] x := by
  have hfun : (fun s ↦ !![a s, b s; c s, d s]) = fun s ↦
      (a s • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) + b s • !![0, 1; 0, 0]) +
      (c s • !![0, 0; 1, 0] + d s • !![0, 0; 0, 1]) := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp
  rw [hfun]
  refine (((ha.smul_const _).fun_add (hb.smul_const _)).fun_add
    ((hc.smul_const _).fun_add (hd.smul_const _))).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma hasDerivAt_matrix_of_entries {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {M' : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (h00 : HasDerivAt (fun s ↦ M s 0 0) (M' 0 0) x)
    (h01 : HasDerivAt (fun s ↦ M s 0 1) (M' 0 1) x)
    (h10 : HasDerivAt (fun s ↦ M s 1 0) (M' 1 0) x)
    (h11 : HasDerivAt (fun s ↦ M s 1 1) (M' 1 1) x) :
    HasDerivAt M M' x := by
  have hM : M = fun s ↦ !![M s 0 0, M s 0 1; M s 1 0, M s 1 1] := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp
  have hM' : M' = !![M' 0 0, M' 0 1; M' 1 0, M' 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hM, hM']
  exact hasDerivAt_mat2 h00 h01 h10 h11
private lemma hasDerivAt_of_differentiableAt_comp_fst {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (p : ℝ × ℝ) : HasDerivAt (fun ρ ↦ f (ρ, p.2)) (partialRho f p) p.1 := by
  rw [partialRho_def]
  exact ((hf (p.1, p.2)).comp p.1
    ((differentiable_id.prodMk (differentiable_const p.2)).differentiableAt)).hasDerivAt
private lemma hasDerivAt_of_differentiableAt_comp_snd {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (p : ℝ × ℝ) : HasDerivAt (fun φ ↦ f (p.1, φ)) (partialPhi f p) p.2 := by
  rw [partialPhi_def]
  exact ((hf (p.1, p.2)).comp p.2
    (((differentiable_const p.1).prodMk differentiable_id).differentiableAt)).hasDerivAt

/-! ### §2.1 2d Gravity and `SL(2, ℝ)` Gauge Theory in the Fefferman–Graham Gauge -/

/-- $\mathrm{SO}(2)$ coframe rotation $(e^1, e^2) \mapsto (\cos\Lambda\, e^1 - \sin\Lambda\, e^2,
\sin\Lambda\, e^1 + \cos\Lambda\, e^2)$ from eq. (2.3). -/
noncomputable def coframeRotate (Λ : ℝ × ℝ → ℝ) (e1 e2 : OneForm) : OneForm × OneForm :=
  (⟨fun p ↦ Real.cos (Λ p) * e1.rhoPart p - Real.sin (Λ p) * e2.rhoPart p,
    fun p ↦ Real.cos (Λ p) * e1.phiPart p - Real.sin (Λ p) * e2.phiPart p⟩,
   ⟨fun p ↦ Real.sin (Λ p) * e1.rhoPart p + Real.cos (Λ p) * e2.rhoPart p,
    fun p ↦ Real.sin (Λ p) * e1.phiPart p + Real.cos (Λ p) * e2.phiPart p⟩)

/-- Definition of `coframeRotate`. -/
theorem coframeRotate_def (Λ : ℝ × ℝ → ℝ) (e1 e2 : OneForm) :
    coframeRotate Λ e1 e2 =
      (⟨fun p ↦ Real.cos (Λ p) * e1.rhoPart p - Real.sin (Λ p) * e2.rhoPart p,
        fun p ↦ Real.cos (Λ p) * e1.phiPart p - Real.sin (Λ p) * e2.phiPart p⟩,
       ⟨fun p ↦ Real.sin (Λ p) * e1.rhoPart p + Real.cos (Λ p) * e2.rhoPart p,
        fun p ↦ Real.sin (Λ p) * e1.phiPart p + Real.cos (Λ p) * e2.phiPart p⟩) := by rfl
@[simp] theorem coframeRotate_fst_rhoPart (Λ : ℝ × ℝ → ℝ) (e1 e2 : OneForm) (p : ℝ × ℝ) :
    (coframeRotate Λ e1 e2).1.rhoPart p =
      Real.cos (Λ p) * e1.rhoPart p - Real.sin (Λ p) * e2.rhoPart p := by rfl
@[simp] theorem coframeRotate_fst_phiPart (Λ : ℝ × ℝ → ℝ) (e1 e2 : OneForm) (p : ℝ × ℝ) :
    (coframeRotate Λ e1 e2).1.phiPart p =
      Real.cos (Λ p) * e1.phiPart p - Real.sin (Λ p) * e2.phiPart p := by rfl
@[simp] theorem coframeRotate_snd_rhoPart (Λ : ℝ × ℝ → ℝ) (e1 e2 : OneForm) (p : ℝ × ℝ) :
    (coframeRotate Λ e1 e2).2.rhoPart p =
      Real.sin (Λ p) * e1.rhoPart p + Real.cos (Λ p) * e2.rhoPart p := by rfl
@[simp] theorem coframeRotate_snd_phiPart (Λ : ℝ × ℝ → ℝ) (e1 e2 : OneForm) (p : ℝ × ℝ) :
    (coframeRotate Λ e1 e2).2.phiPart p =
      Real.sin (Λ p) * e1.phiPart p + Real.cos (Λ p) * e2.phiPart p := by rfl

/-- The coframe metric $ds^2 = e^1 \otimes e^1 + e^2 \otimes e^2$ is invariant under
$\mathrm{SO}(2)$ coframe rotations `coframeRotate`. -/
theorem coframeMetric_coframeRotate (Λ : ℝ × ℝ → ℝ) (e1 e2 : OneForm) (p : ℝ × ℝ) :
    coframeMetric (coframeRotate Λ e1 e2).1 (coframeRotate Λ e1 e2).2 p =
      coframeMetric e1 e2 p := by
  have htrig := Real.cos_sq_add_sin_sq (Λ p)
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (e1.rhoPart p ^ 2 + e2.rhoPart p ^ 2) * htrig
  · linear_combination (e1.rhoPart p * e1.phiPart p + e2.rhoPart p * e2.phiPart p) * htrig
  · linear_combination (e1.phiPart p * e1.rhoPart p + e2.phiPart p * e2.rhoPart p) * htrig
  · linear_combination (e1.phiPart p ^ 2 + e2.phiPart p ^ 2) * htrig
private lemma hasDerivAt_coframeRot_comp {θ : ℝ → ℝ} {θ' x : ℝ}
    (hθ : HasDerivAt θ θ' x) :
    HasDerivAt (fun s ↦ (Matrix.SpecialLinearGroup.rotation (θ s / 2) :
        Matrix (Fin 2) (Fin 2) ℝ))
      !![-Real.sin (θ x / 2) * (θ' / 2), Real.cos (θ x / 2) * (θ' / 2);
         -(Real.cos (θ x / 2) * (θ' / 2)), -Real.sin (θ x / 2) * (θ' / 2)] x := by
  have hhalf : HasDerivAt (fun s ↦ θ s / 2) (θ' / 2) x := hθ.div_const 2
  have hc := hhalf.cos
  have hs := hhalf.sin
  refine hasDerivAt_matrix_of_entries ?_ ?_ ?_ ?_
  · simpa [Matrix.SpecialLinearGroup.coe_rotation] using hc
  · simpa [Matrix.SpecialLinearGroup.coe_rotation] using hs
  · simpa [Matrix.SpecialLinearGroup.coe_rotation] using hs.fun_neg
  · simpa [Matrix.SpecialLinearGroup.coe_rotation] using hc
private lemma conj_rotation_cartan (θ a b c : ℝ) :
    (Matrix.SpecialLinearGroup.rotation (-(θ / 2)) : Matrix (Fin 2) (Fin 2) ℝ) *
        ((1 / 2 : ℝ) • !![a, b + c; b - c, -a]) *
        (Matrix.SpecialLinearGroup.rotation (θ / 2) : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / 2 : ℝ) • !![Real.cos θ * a - Real.sin θ * b,
          Real.sin θ * a + Real.cos θ * b + c;
        Real.sin θ * a + Real.cos θ * b - c,
        -(Real.cos θ * a - Real.sin θ * b)] := by
  have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (θ / 2)
  have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have htrig := Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_rotation, Matrix.mul_apply, Fin.sum_univ_two,
      hcos2, hsin2]
  · linear_combination -(1 / 2 * a) * htrig
  · linear_combination (1 / 2 * (c - b)) * htrig
  · linear_combination -(1 / 2 * (b + c)) * htrig
  · linear_combination (1 / 2 * a) * htrig
private lemma rotation_inv_mul_deriv_rotation (θ θ' : ℝ) :
    (Matrix.SpecialLinearGroup.rotation (-(θ / 2)) : Matrix (Fin 2) (Fin 2) ℝ) *
        !![-Real.sin (θ / 2) * (θ' / 2), Real.cos (θ / 2) * (θ' / 2);
           -(Real.cos (θ / 2) * (θ' / 2)), -Real.sin (θ / 2) * (θ' / 2)] =
      (1 / 2 : ℝ) • !![0, θ'; -θ', 0] := by
  have htrig := Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_rotation, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination (1 / 2 * θ') * htrig
  · linear_combination -(1 / 2 * θ') * htrig
  · ring

/-- Gauge transformation of the Cartan connection under `coframeRot Λ` rotates `(e1, e2)` by
`coframeRotate Λ e1 e2` and shifts the spin connection to `spin + OneForm.exact Λ` (eqs.
(2.2)–(2.3)). -/
theorem cartanConn_gaugeTransform_coframeRot {Λ : ℝ × ℝ → ℝ} (hΛ : Differentiable ℝ Λ)
    (e1 e2 spin : OneForm) :
    (cartanConn e1 e2 spin).gaugeTransform (coframeRot Λ) =
      cartanConn (coframeRotate Λ e1 e2).1 (coframeRotate Λ e1 e2).2
        (spin + OneForm.exact Λ) := by
  have hrot : (fun q ↦ (coframeRot Λ q : Matrix (Fin 2) (Fin 2) ℝ)) = fun q ↦
      (Matrix.SpecialLinearGroup.rotation (Λ q / 2) : Matrix (Fin 2) (Fin 2) ℝ) :=
    funext fun q ↦ by rw [coframeRot_def]
  ext p i j
  · rw [ConnForm.gaugeTransform_rhoPart, hrot, hasDerivAt_rho (hasDerivAt_coframeRot_comp
      (hasDerivAt_of_differentiableAt_comp_fst hΛ p)), coframeRot_def,
      Matrix.SpecialLinearGroup.rotation_inv,
      show (cartanConn e1 e2 spin).rhoPart p =
        (1 / 2 : ℝ) • !![e1.rhoPart p, e2.rhoPart p + spin.rhoPart p;
          e2.rhoPart p - spin.rhoPart p, -e1.rhoPart p] from by
        ext r s; fin_cases r <;> fin_cases s <;> simp,
      conj_rotation_cartan, rotation_inv_mul_deriv_rotation]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [ConnForm.gaugeTransform_phiPart, hrot, hasDerivAt_phi (hasDerivAt_coframeRot_comp
      (hasDerivAt_of_differentiableAt_comp_snd hΛ p)), coframeRot_def,
      Matrix.SpecialLinearGroup.rotation_inv,
      show (cartanConn e1 e2 spin).phiPart p =
        (1 / 2 : ℝ) • !![e1.phiPart p, e2.phiPart p + spin.phiPart p;
          e2.phiPart p - spin.phiPart p, -e1.phiPart p] from by
        ext r s; fin_cases r <;> fin_cases s <;> simp,
      conj_rotation_cartan, rotation_inv_mul_deriv_rotation]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit curvature matrix of the Cartan connection `cartanConn e1 e2 spin` in terms of
`torsion1`, `torsion2`, and `spinCurv` (eq. (2.4)). -/
theorem cartanConn_curvature_eq (e1 e2 spin : OneForm) (p : ℝ × ℝ)
    (he1ρ : DifferentiableAt ℝ (fun φ ↦ e1.rhoPart (p.1, φ)) p.2)
    (he1φ : DifferentiableAt ℝ (fun ρ ↦ e1.phiPart (ρ, p.2)) p.1)
    (he2ρ : DifferentiableAt ℝ (fun φ ↦ e2.rhoPart (p.1, φ)) p.2)
    (he2φ : DifferentiableAt ℝ (fun ρ ↦ e2.phiPart (ρ, p.2)) p.1)
    (hsρ : DifferentiableAt ℝ (fun φ ↦ spin.rhoPart (p.1, φ)) p.2)
    (hsφ : DifferentiableAt ℝ (fun ρ ↦ spin.phiPart (ρ, p.2)) p.1) :
    (cartanConn e1 e2 spin).curvature p =
      (1 / 2 : ℝ) • !![torsion1 e1 e2 spin p, torsion2 e1 e2 spin p + spinCurv e1 e2 spin p;
        torsion2 e1 e2 spin p - spinCurv e1 e2 spin p, -torsion1 e1 e2 spin p] := by
  have hdφ : partialRho (cartanConn e1 e2 spin).phiPart p =
      (1 / 2 : ℝ) • !![partialRho e1.phiPart p,
          partialRho e2.phiPart p + partialRho spin.phiPart p;
        partialRho e2.phiPart p - partialRho spin.phiPart p, -partialRho e1.phiPart p] := by
    refine hasDerivAt_rho (hasDerivAt_matrix_of_entries ?_ ?_ ?_ ?_)
    · simpa [cartanConn_phiPart_00, partialRho_def] using he1φ.hasDerivAt.const_mul (1 / 2 : ℝ)
    · simpa [cartanConn_phiPart_01, partialRho_def] using
        (he2φ.hasDerivAt.fun_add hsφ.hasDerivAt).const_mul (1 / 2 : ℝ)
    · simpa [cartanConn_phiPart_10, partialRho_def] using
        (he2φ.hasDerivAt.fun_sub hsφ.hasDerivAt).const_mul (1 / 2 : ℝ)
    · simpa [cartanConn_phiPart_11, partialRho_def] using
        he1φ.hasDerivAt.fun_neg.const_mul (1 / 2 : ℝ)
  have hdρ : partialPhi (cartanConn e1 e2 spin).rhoPart p =
      (1 / 2 : ℝ) • !![partialPhi e1.rhoPart p,
          partialPhi e2.rhoPart p + partialPhi spin.rhoPart p;
        partialPhi e2.rhoPart p - partialPhi spin.rhoPart p, -partialPhi e1.rhoPart p] := by
    refine hasDerivAt_phi (hasDerivAt_matrix_of_entries ?_ ?_ ?_ ?_)
    · simpa [cartanConn_rhoPart_00, partialPhi_def] using he1ρ.hasDerivAt.const_mul (1 / 2 : ℝ)
    · simpa [cartanConn_rhoPart_01, partialPhi_def] using
        (he2ρ.hasDerivAt.fun_add hsρ.hasDerivAt).const_mul (1 / 2 : ℝ)
    · simpa [cartanConn_rhoPart_10, partialPhi_def] using
        (he2ρ.hasDerivAt.fun_sub hsρ.hasDerivAt).const_mul (1 / 2 : ℝ)
    · simpa [cartanConn_rhoPart_11, partialPhi_def] using
        he1ρ.hasDerivAt.fun_neg.const_mul (1 / 2 : ℝ)
  rw [ConnForm.curvature_def, hdφ, hdρ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torsion1_def, torsion2_def, spinCurv_def, OneForm.extDeriv2_def, OneForm.wedge2_def,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Flatness of the Cartan connection is equivalent to vanishing torsion and constant negative
curvature $R = -2$ (`spinCurv = 0`) (eq. (2.4)). -/
theorem cartanConn_curvature_eq_zero_iff (e1 e2 spin : OneForm) (p : ℝ × ℝ)
    (he1ρ : DifferentiableAt ℝ (fun φ ↦ e1.rhoPart (p.1, φ)) p.2)
    (he1φ : DifferentiableAt ℝ (fun ρ ↦ e1.phiPart (ρ, p.2)) p.1)
    (he2ρ : DifferentiableAt ℝ (fun φ ↦ e2.rhoPart (p.1, φ)) p.2)
    (he2φ : DifferentiableAt ℝ (fun ρ ↦ e2.phiPart (ρ, p.2)) p.1)
    (hsρ : DifferentiableAt ℝ (fun φ ↦ spin.rhoPart (p.1, φ)) p.2)
    (hsφ : DifferentiableAt ℝ (fun ρ ↦ spin.phiPart (ρ, p.2)) p.1) :
    (cartanConn e1 e2 spin).curvature p = 0 ↔
      torsion1 e1 e2 spin p = 0 ∧ torsion2 e1 e2 spin p = 0 ∧ spinCurv e1 e2 spin p = 0 := by
  rw [cartanConn_curvature_eq e1 e2 spin p he1ρ he1φ he2ρ he2φ hsρ hsφ]
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) h
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.zero_apply] at h00 h01 h10
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, hs⟩; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, hs]

/-- Under $e^1_\rho = 1$, the Fefferman–Graham metric gauge conditions $g_{\rho\rho} = 1$ and
$g_{\rho\varphi} = 0$ are equivalent to $e^2_\rho = 0$ and $e^1_\varphi = 0$
(eqs. (2.5)–(2.7)). -/
theorem coframeMetric_fg_eq_iff (e1 e2 : OneForm) (p : ℝ × ℝ) (he1 : e1.rhoPart p = 1) :
    (coframeMetric e1 e2 p 0 0 = 1 ∧ coframeMetric e1 e2 p 0 1 = 0) ↔
      (e2.rhoPart p = 0 ∧ e1.phiPart p = 0) := by
  simp only [coframeMetric_00, coframeMetric_01, he1, one_pow, one_mul]
  constructor
  · rintro ⟨h00, h01⟩
    have h2 : e2.rhoPart p = 0 := sq_eq_zero_iff.mp (by linarith)
    exact ⟨h2, by rw [h2, zero_mul, add_zero] at h01; exact h01⟩
  · rintro ⟨h2, h1⟩; simp [h2, h1]

/-- First torsion component in the Fefferman–Graham coframe gauge (eq. (2.8)). -/
theorem torsion1_fg_eq (e2φ : ℝ × ℝ → ℝ) (spin : OneForm) (p : ℝ × ℝ) :
    torsion1 fgVielbein1 ⟨fun _ ↦ 0, e2φ⟩ spin p = spin.rhoPart p * e2φ p := by
  have hr : partialRho fgVielbein1.phiPart p = 0 := by
    simp [partialRho_def, funext fgVielbein1_phiPart]
  have hp : partialPhi fgVielbein1.rhoPart p = 0 := by
    simp [partialPhi_def, funext fgVielbein1_rhoPart]
  simp [torsion1_def, OneForm.extDeriv2_def, OneForm.wedge2_def, hr, hp]

/-- Second torsion component in the Fefferman–Graham coframe gauge (eq. (2.8)). -/
theorem torsion2_fg_eq (e2φ : ℝ × ℝ → ℝ) (spin : OneForm) (p : ℝ × ℝ) :
    torsion2 fgVielbein1 ⟨fun _ ↦ 0, e2φ⟩ spin p = partialRho e2φ p + spin.phiPart p := by
  simp [torsion2_def, OneForm.extDeriv2_def, OneForm.wedge2_def, partialPhi_def]

/-- Vanishing of torsion in the Fefferman–Graham coframe gauge when $\omega = -\partial_\rho
e^2_\varphi\, d\varphi$ (eq. (2.8)). -/
theorem torsion_fg_of_eq (e2φ : ℝ × ℝ → ℝ) (spin : OneForm) (p : ℝ × ℝ)
    (hρ : spin.rhoPart p = 0) (hφ : spin.phiPart p = -partialRho e2φ p) :
    torsion1 fgVielbein1 ⟨fun _ ↦ 0, e2φ⟩ spin p = 0 ∧
      torsion2 fgVielbein1 ⟨fun _ ↦ 0, e2φ⟩ spin p = 0 := by
  rw [torsion1_fg_eq, torsion2_fg_eq, hρ, hφ]; simp

/-- In the non-degenerate Fefferman–Graham coframe gauge ($e^2_\varphi \neq 0$), zero torsion
uniquely determines the spin connection $\omega = -\partial_\rho e^2_\varphi\, d\varphi$ (eq.
(2.8)). -/
theorem torsion_fg_iff (e2φ : ℝ × ℝ → ℝ) (spin : OneForm) (p : ℝ × ℝ) (he2 : e2φ p ≠ 0) :
    (torsion1 fgVielbein1 ⟨fun _ ↦ 0, e2φ⟩ spin p = 0 ∧
        torsion2 fgVielbein1 ⟨fun _ ↦ 0, e2φ⟩ spin p = 0) ↔
      (spin.rhoPart p = 0 ∧ spin.phiPart p = -partialRho e2φ p) := by
  rw [torsion1_fg_eq, torsion2_fg_eq, mul_eq_zero, or_iff_left he2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- Given the torsion-free FG spin connection $\omega = -\partial_\rho e^2_\varphi\, d\varphi$,
constant curvature $R = -2$ (`spinCurv = 0`) is equivalent to $\partial_\rho^2 e^2_\varphi =
e^2_\varphi$ (eq. (2.9)). -/
theorem spinCurv_fg_iff (e2φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    spinCurv fgVielbein1 ⟨fun _ ↦ 0, e2φ⟩ ⟨fun _ ↦ 0, fun q ↦ -partialRho e2φ q⟩ p = 0 ↔
      partialRho (partialRho e2φ) p = e2φ p := by
  have hneg : partialRho (fun q ↦ -partialRho e2φ q) p = -partialRho (partialRho e2φ) p := by
    simp only [partialRho_def, deriv.fun_neg]
  simp only [spinCurv_def, OneForm.extDeriv2_def, OneForm.wedge2_def, fgVielbein1_rhoPart,
    fgVielbein1_phiPart, partialPhi_def, deriv_const, sub_zero, one_mul, zero_mul, hneg]
  constructor <;> intro h <;> linarith
private lemma hasDerivAt_exp_comb (a b x : ℝ) :
    HasDerivAt (fun ρ ↦ a * Real.exp ρ + b * Real.exp (-ρ))
      (a * Real.exp x - b * Real.exp (-x)) x := by
  have h1 := (Real.hasDerivAt_exp x).const_mul a
  have h2 := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg).const_mul b
  exact (h1.fun_add h2).congr_deriv (by ring)
private lemma partialRho_fgGeneralVielbein2 (u L : ℝ → ℝ) (q : ℝ × ℝ) :
    partialRho (fgGeneralVielbein2 u L).phiPart q =
      u q.2 * Real.exp q.1 + L q.2 * Real.exp (-q.1) := by
  refine hasDerivAt_rho ?_
  rw [show (fun ρ ↦ (fgGeneralVielbein2 u L).phiPart (ρ, q.2)) =
    fun ρ ↦ u q.2 * Real.exp ρ + (-L q.2) * Real.exp (-ρ) from
    funext fun ρ ↦ by simp [fgGeneralVielbein2_phiPart, sub_eq_add_neg]]
  simpa [neg_mul, sub_neg_eq_add] using hasDerivAt_exp_comb (u q.2) (-L q.2) q.1

/-- The general FG solution `fgGeneralVielbein2 u L` and `fgGeneralSpinConn u L` satisfies
$\partial_\rho^2 e^2_\varphi = e^2_\varphi$ and $\omega_\varphi = -\partial_\rho e^2_\varphi$
(eq. (2.10)). -/
theorem fgGeneralVielbein2_diffeq (u L : ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (partialRho (fgGeneralVielbein2 u L).phiPart) p =
        (fgGeneralVielbein2 u L).phiPart p ∧
      (fgGeneralSpinConn u L).phiPart p =
        -partialRho (fgGeneralVielbein2 u L).phiPart p := by
  have hdd : partialRho (partialRho (fgGeneralVielbein2 u L).phiPart) p =
      u p.2 * Real.exp p.1 - L p.2 * Real.exp (-p.1) := by
    rw [show partialRho (fgGeneralVielbein2 u L).phiPart =
      fun q ↦ u q.2 * Real.exp q.1 + L q.2 * Real.exp (-q.1) from
      funext (partialRho_fgGeneralVielbein2 u L)]
    exact hasDerivAt_rho (hasDerivAt_exp_comb (u p.2) (L p.2) p.1)
  exact ⟨by simp [hdd, fgGeneralVielbein2_phiPart],
    by simp [partialRho_fgGeneralVielbein2, fgGeneralSpinConn_phiPart]⟩
private lemma linear_second_order_exp_unique {f : ℝ → ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f))
    (hode : ∀ x : ℝ, deriv (deriv f) x = f x) :
    ∃ a b : ℝ, ∀ x : ℝ, f x = a * Real.exp x - b * Real.exp (-x) := by
  have hd_sub : ∀ x : ℝ, deriv (fun s ↦ (f s - deriv f s) * Real.exp s) x = 0 := fun x ↦ by
    have h1 : HasDerivAt (fun s ↦ f s - deriv f s) (deriv f x - deriv (deriv f) x) x :=
      (hf1 x).hasDerivAt.sub (hf2 x).hasDerivAt
    rw [(h1.fun_mul (Real.hasDerivAt_exp x)).deriv, hode x]; ring
  have hd_add : ∀ x : ℝ, deriv (fun s ↦ (f s + deriv f s) * Real.exp (-s)) x = 0 := fun x ↦ by
    have h1 : HasDerivAt (fun s ↦ f s + deriv f s) (deriv f x + deriv (deriv f) x) x :=
      (hf1 x).hasDerivAt.add (hf2 x).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg).congr_deriv (by ring)
    rw [(h1.fun_mul h2).deriv, hode x]; ring
  refine ⟨(f 0 + deriv f 0) / 2, -(f 0 - deriv f 0) / 2, fun x ↦ ?_⟩
  have hsub_c : (f x - deriv f x) * Real.exp x = f 0 - deriv f 0 := by
    simpa using is_const_of_deriv_eq_zero ((hf1.sub hf2).mul Real.differentiable_exp) hd_sub x 0
  have hadd_c : (f x + deriv f x) * Real.exp (-x) = f 0 + deriv f 0 := by
    simpa using is_const_of_deriv_eq_zero
      ((hf1.add hf2).mul (Real.differentiable_exp.comp differentiable_neg)) hd_add x 0
  have hsub : f x - deriv f x = (f 0 - deriv f 0) * Real.exp (-x) := by
    rw [← hsub_c, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hadd : f x + deriv f x = (f 0 + deriv f 0) * Real.exp x := by
    rw [← hadd_c, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- Uniqueness of the general Fefferman–Graham solution (eq. (2.10)): every function
$e^2_\varphi(\rho, \varphi)$ that is twice differentiable in $\rho$ and satisfies
$\partial_\rho^2 e^2_\varphi = e^2_\varphi$ has the form
$e^2_\varphi(\rho, \varphi) = u(\varphi) e^\rho - L(\varphi) e^{-\rho}$. -/
theorem fgGeneralVielbein2_unique (e2φ : ℝ × ℝ → ℝ)
    (hd1 : ∀ φ : ℝ, Differentiable ℝ (fun ρ ↦ e2φ (ρ, φ)))
    (hd2 : ∀ φ : ℝ, Differentiable ℝ (deriv (fun ρ ↦ e2φ (ρ, φ))))
    (hode : ∀ p : ℝ × ℝ, partialRho (partialRho e2φ) p = e2φ p) :
    ∃ u L : ℝ → ℝ, ∀ p : ℝ × ℝ, e2φ p = (fgGeneralVielbein2 u L).phiPart p := by
  have hex : ∀ φ : ℝ, ∃ uφ Lφ : ℝ,
      ∀ ρ : ℝ, e2φ (ρ, φ) = uφ * Real.exp ρ - Lφ * Real.exp (-ρ) := fun φ ↦
    linear_second_order_exp_unique (hd1 φ) (hd2 φ) fun ρ ↦ by
      simpa [partialRho_def] using hode (ρ, φ)
  choose u L huL using hex
  exact ⟨u, L, fun p ↦ by simp [fgGeneralVielbein2_phiPart, huL p.2 p.1]⟩

/-- The general Fefferman–Graham Cartan connection has vanishing torsion, constant curvature
$-2$ (`spinCurv = 0`), and vanishing $\mathrm{SL}(2, \mathbb{R})$ curvature (eq. (2.11)). -/
theorem cartanConn_fgGeneral_curvature_zero (u L : ℝ → ℝ) (p : ℝ × ℝ) :
    (cartanConn fgVielbein1 (fgGeneralVielbein2 u L)
      (fgGeneralSpinConn u L)).curvature p = 0 := by
  have hexp : Differentiable ℝ (fun ρ ↦ u p.2 * Real.exp ρ) := Real.differentiable_exp.const_mul _
  have hexpm : Differentiable ℝ (fun ρ ↦ L p.2 * Real.exp (-ρ)) :=
    (Real.differentiable_exp.comp differentiable_neg).const_mul _
  rw [cartanConn_curvature_eq_zero_iff _ _ _ p
    (by simp only [fgVielbein1_rhoPart]; exact differentiableAt_const _)
    (by simp only [fgVielbein1_phiPart]; exact differentiableAt_const _)
    (by simp only [fgGeneralVielbein2_rhoPart]; exact differentiableAt_const _)
    (by simpa [fgGeneralVielbein2_phiPart] using (hexp.fun_sub hexpm).differentiableAt)
    (by simp only [fgGeneralSpinConn_rhoPart]; exact differentiableAt_const _)
    (by simpa [fgGeneralSpinConn_phiPart] using (hexp.fun_add hexpm).fun_neg.differentiableAt)]
  have heq : fgGeneralVielbein2 u L = ⟨fun _ ↦ 0, (fgGeneralVielbein2 u L).phiPart⟩ :=
    OneForm.ext (funext fun _ ↦ by simp) rfl
  have hspin : fgGeneralSpinConn u L =
      ⟨fun _ ↦ 0, fun q ↦ -partialRho (fgGeneralVielbein2 u L).phiPart q⟩ :=
    OneForm.ext (funext fun _ ↦ by simp) (funext fun q ↦ (fgGeneralVielbein2_diffeq u L q).2)
  have htor := torsion_fg_of_eq (fgGeneralVielbein2 u L).phiPart (fgGeneralSpinConn u L) p
    (by simp) (fgGeneralVielbein2_diffeq u L p).2
  rw [heq]; refine ⟨htor.1, htor.2, ?_⟩
  rw [hspin, spinCurv_fg_iff]; exact (fgGeneralVielbein2_diffeq u L p).1

/-- For $u = 1$, the Cartan connection of `(fgVielbein1, fgVielbein2 L, fgSpinConn L)` equals
`fgConn L` (eq. (2.12)). -/
theorem cartanConn_fg_eq_fgConn (L : ℝ → ℝ) :
    cartanConn fgVielbein1 (fgVielbein2 L) (fgSpinConn L) = fgConn L := by
  ext p i j <;> fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The Fefferman–Graham connection `fgConn L` is flat for every $L : \mathbb{R} \to \mathbb{R}$
(eq. (2.12)). -/
theorem fgConn_curvature_eq_zero (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).curvature p = 0 := by
  have hv : fgVielbein2 L = fgGeneralVielbein2 (fun _ ↦ 1) L := by ext p <;> simp
  have hs : fgSpinConn L = fgGeneralSpinConn (fun _ ↦ 1) L := by ext p <;> simp
  rw [← cartanConn_fg_eq_fgConn L, hv, hs]
  exact cartanConn_fgGeneral_curvature_zero (fun _ ↦ 1) L p

/-- The reduced $\rho$-independent connection `a0Conn L` is flat for every
$L : \mathbb{R} \to \mathbb{R}$ (eq. (2.17)). -/
theorem a0Conn_curvature_eq_zero (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (a0Conn L).curvature p = 0 := by
  have hd : partialRho (a0Conn L).phiPart p = 0 := by
    refine hasDerivAt_rho (hasDerivAt_matrix_of_entries ?_ ?_ ?_ ?_)
    all_goals simp [hasDerivAt_const]
  have h0 : partialPhi (a0Conn L).rhoPart p = 0 := by
    rw [partialPhi_def, show (fun φ ↦ (a0Conn L).rhoPart (p.1, φ)) = fun _ ↦ 0 by
      ext φ i j; simp, deriv_const]
  rw [ConnForm.curvature_def, hd, h0]; simp

/-- The coframe metric induced by `(fgVielbein1, fgVielbein2 L)` equals `fgMetricTensor L`
(eqs. (2.13)–(2.14)). -/
theorem coframeMetric_fg_eq_fgMetricTensor (L : ℝ → ℝ) (p : ℝ × ℝ) :
    coframeMetric fgVielbein1 (fgVielbein2 L) p = fgMetricTensor L p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fgMetricGφφ_def]

/-! ### §2.2 `SL(2, ℝ)` Holonomy of a Hyperbolic Metric -/
private lemma mat2_eq_iff {A B : Matrix (Fin 2) (Fin 2) ℝ} :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h00, h01, h10, h11⟩ ↦ ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [*]
private lemma sl2_eq_iff {A B : SL(2, ℝ)} :
    A = B ↔ (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  rw [Matrix.SpecialLinearGroup.ext_iff]
  exact ⟨fun h ↦ ⟨h 0 0, h 0 1, h 1 0, h 1 1⟩, fun ⟨h00, h01, h10, h11⟩ i j ↦ by
    fin_cases i <;> fin_cases j <;> assumption⟩
private lemma neg_one_sl2_pow_or (n : ℕ) :
    ((-1 : SL(2, ℝ)) ^ n = 1 ∧ (-1 : ℝ) ^ n = 1) ∨
      ((-1 : SL(2, ℝ)) ^ n = -1 ∧ (-1 : ℝ) ^ n = -1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · left; exact ⟨by rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow],
      by rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow]⟩
  · right; exact ⟨by rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one],
      by rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]⟩
private lemma partialRho_fgScaleMat (p : ℝ × ℝ) :
    partialRho (fun q ↦ (fgScaleMat q.1 : Matrix (Fin 2) (Fin 2) ℝ)) p =
      !![(1 / 2 : ℝ) * Real.exp (p.1 / 2), 0;
        0, -(1 / 2 : ℝ) * Real.exp (-(p.1 / 2))] := by
  refine hasDerivAt_rho (hasDerivAt_matrix_of_entries ?_ ?_ ?_ ?_)
  · simpa [fgScaleMat_00, mul_comm] using ((hasDerivAt_id' p.1).div_const 2).exp
  · simp [hasDerivAt_const]
  · simp [hasDerivAt_const]
  · simpa [fgScaleMat_11, mul_comm, neg_mul] using
      (((hasDerivAt_id' p.1).div_const 2).fun_neg).exp

/-- Gauge factorization $A(L) = s(\rho)^{-1} A_0(L) s(\rho) + s(\rho)^{-1} ds(\rho)$ of the
Fefferman–Graham connection in terms of `a0Conn L` and `fgScaleMat` (eq. (2.18)). -/
theorem fgConn_eq_a0Conn_gaugeTransform (L : ℝ → ℝ) :
    fgConn L = (a0Conn L).gaugeTransform (fun p ↦ fgScaleMat p.1) := by
  refine ConnForm.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · rw [ConnForm.gaugeTransform_rhoPart, partialRho_fgScaleMat, fgScaleMat_inv, mat2_eq_iff]
    simp only [a0Conn_rhoPart, zero_add, fgConn_rhoPart_00, fgConn_rhoPart_01,
      fgConn_rhoPart_10, fgConn_rhoPart_11, Matrix.mul_apply, Fin.sum_univ_two, fgScaleMat_00,
      fgScaleMat_01, fgScaleMat_10, fgScaleMat_11, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
    refine ⟨?_, trivial, trivial, ?_⟩
    · rw [mul_left_comm, ← Real.exp_add, show -p.1 / 2 + p.1 / 2 = 0 by ring, Real.exp_zero]; ring
    · rw [show -p.1 / 2 = -(p.1 / 2) by ring, mul_left_comm, ← Real.exp_add, neg_neg,
        add_neg_cancel, Real.exp_zero]; ring
  · have hphi : partialPhi (fun q ↦ (fgScaleMat q.1 : Matrix (Fin 2) (Fin 2) ℝ)) p = 0 := by
      rw [partialPhi_def]; exact deriv_const p.2 (fgScaleMat p.1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [ConnForm.gaugeTransform_phiPart, hphi, fgScaleMat_inv, mat2_eq_iff]
    simp only [add_zero, fgConn_phiPart_00, fgConn_phiPart_01, fgConn_phiPart_10,
      fgConn_phiPart_11, Matrix.mul_apply, Fin.sum_univ_two, fgScaleMat_00, fgScaleMat_01,
      fgScaleMat_10, fgScaleMat_11, a0Conn_phiPart_00, a0Conn_phiPart_01, a0Conn_phiPart_10,
      a0Conn_phiPart_11, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    refine ⟨trivial, ?_, ?_, trivial⟩
    · rw [show -p.1 / 2 = -(p.1 / 2) by ring, mul_right_comm, ← Real.exp_add,
        show -(p.1 / 2) + -(p.1 / 2) = -p.1 by ring]; ring
    · rw [show -p.1 / 2 = -(p.1 / 2) by ring, ← Real.exp_add, neg_neg,
        show p.1 / 2 + p.1 / 2 = p.1 by ring]

/-- The constant-$\rho$ holonomy `holonomyRho L hL ρ` is conjugate in $\mathrm{SL}(2, \mathbb{R})$
to `holonomyA0 L hL` (eq. (2.19)). -/
theorem isConj_holonomyRho_holonomyA0 (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (ρ : ℝ) :
    IsConj (holonomyRho L hL ρ) (holonomyA0 L hL) := by
  refine isConj_iff.mpr ⟨fgScaleMat ρ, ?_⟩; simp [holonomyRho_def, mul_assoc]

/-- Left-quotient monodromy $W(\varphi_0 + 2\pi) W(\varphi_0)^{-1}$ of the canonical Hill basis
equals `holonomyA0 L hL` whenever $L$ is $2\pi$-periodic. -/
theorem wronskianMatrix_canonical_add_two_pi_mul_inv {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (φ₀ : ℝ) :
    ODE.wronskianMatrix (ODE.canonicalHillBasis L hL) (φ₀ + 2 * Real.pi) *
        (ODE.wronskianMatrix (ODE.canonicalHillBasis L hL) φ₀)⁻¹ =
      holonomyA0 L hL := by
  rw [ODE.wronskianMatrix_add_period (ODE.canonicalHillBasis L hL) hper φ₀,
    mul_inv_cancel_right, holonomyA0_def]

/-- Changing the angular basepoint from $0$ to $\varphi_0$ conjugates the right-linear holonomy
$W(\varphi_0)^{-1} W(\varphi_0 + 2\pi)$ to `holonomyA0 L hL`. -/
theorem holonomyA0_basepoint_conj {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (φ₀ : ℝ) :
    IsConj ((ODE.wronskianMatrix (ODE.canonicalHillBasis L hL) φ₀)⁻¹ *
        ODE.wronskianMatrix (ODE.canonicalHillBasis L hL) (φ₀ + 2 * Real.pi))
      (holonomyA0 L hL) := by
  rw [ODE.wronskianMatrix_add_period (ODE.canonicalHillBasis L hL) hper φ₀, ← holonomyA0_def]
  exact isConj_iff.mpr ⟨ODE.wronskianMatrix (ODE.canonicalHillBasis L hL) φ₀, by simp [mul_assoc]⟩

/-- Changing the angular basepoint of `hillGaugeField Ψ` from $0$ to $\varphi_0$ yields a holonomy
conjugate to `holonomyA0 L hL` (eq. (2.15)). -/
theorem isConj_hillGaugeField_holonomy {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) (Ψ : ODE.HillBasis L) (ρ φ₀ : ℝ) :
    IsConj ((hillGaugeField Ψ (ρ, φ₀))⁻¹ * hillGaugeField Ψ (ρ, φ₀ + 2 * Real.pi))
      (holonomyA0 L hL) := by
  have h1 : (hillGaugeField Ψ (ρ, φ₀))⁻¹ * hillGaugeField Ψ (ρ, φ₀ + 2 * Real.pi) =
      (ODE.wronskianMatrix Ψ φ₀ * fgScaleMat ρ)⁻¹ *
        (Ψ.monodromyMatrix (2 * Real.pi) * (ODE.wronskianMatrix Ψ φ₀ * fgScaleMat ρ)) := by
    simp only [hillGaugeField_def, ODE.wronskianMatrix_add_period Ψ hper φ₀, mul_assoc]
  rw [h1, holonomyA0_def]
  have hc1 : IsConj ((ODE.wronskianMatrix Ψ φ₀ * fgScaleMat ρ)⁻¹ *
        (Ψ.monodromyMatrix (2 * Real.pi) * (ODE.wronskianMatrix Ψ φ₀ * fgScaleMat ρ)))
      (Ψ.monodromyMatrix (2 * Real.pi)) :=
    isConj_iff.mpr ⟨ODE.wronskianMatrix Ψ φ₀ * fgScaleMat ρ, by simp [mul_assoc]⟩
  exact hc1.trans (ODE.HillBasis.isConj_monodromyMatrix Ψ (ODE.canonicalHillBasis L hL)
    (2 * Real.pi))
private lemma sl2_mul_pureGauge_deriv {u v : ℝ → SL(2, ℝ)}
    (hu : Differentiable ℝ fun t ↦ (u t : Matrix (Fin 2) (Fin 2) ℝ))
    (hv : Differentiable ℝ fun t ↦ (v t : Matrix (Fin 2) (Fin 2) ℝ)) (t : ℝ) :
    (((u t * v t)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
        deriv (fun s ↦ ((u s * v s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) t =
      (((v t)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((((u t)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
            deriv (fun s ↦ (u s : Matrix (Fin 2) (Fin 2) ℝ)) t) *
          (v t : Matrix (Fin 2) (Fin 2) ℝ) +
        (((v t)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          deriv (fun s ↦ (v s : Matrix (Fin 2) (Fin 2) ℝ)) t := by
  have hd : deriv (fun s ↦ ((u s * v s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) t =
      deriv (fun s ↦ (u s : Matrix (Fin 2) (Fin 2) ℝ)) t * (v t : Matrix (Fin 2) (Fin 2) ℝ) +
        (u t : Matrix (Fin 2) (Fin 2) ℝ) *
          deriv (fun s ↦ (v s : Matrix (Fin 2) (Fin 2) ℝ)) t := by
    rw [show (fun s ↦ ((u s * v s : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun s ↦ (u s : Matrix (Fin 2) (Fin 2) ℝ) * (v s : Matrix (Fin 2) (Fin 2) ℝ) by
        ext s i j; simp]
    exact ((hu.differentiableAt (x := t)).hasDerivAt.mul
      (hv.differentiableAt (x := t)).hasDerivAt).deriv
  have huu : (((u t)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (u t : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [hd, _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, mul_add]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (((u t)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    (u t : Matrix (Fin 2) (Fin 2) ℝ), huu, Matrix.one_mul]

/-- Under a differentiable gauge transformation $h : \mathbb{R}^2 \to \mathrm{SL}(2, \mathbb{R})$,
the pure-gauge Maurer–Cartan connection `ConnForm.pureGauge g` transforms to
`ConnForm.pureGauge (fun p ↦ g p * h p)`. -/
theorem pureGauge_gaugeTransform_eq {g h : ℝ × ℝ → SL(2, ℝ)}
    (hg : Differentiable ℝ (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)))
    (hh : Differentiable ℝ (fun q ↦ (h q : Matrix (Fin 2) (Fin 2) ℝ))) :
    (ConnForm.pureGauge g).gaugeTransform h = ConnForm.pureGauge (fun p ↦ g p * h p) := by
  ext p i j
  · simp only [ConnForm.gaugeTransform_rhoPart, ConnForm.pureGauge_rhoPart, partialRho_def]
    exact congrFun (congrFun (sl2_mul_pureGauge_deriv
      (u := fun ρ ↦ g (ρ, p.2)) (v := fun ρ ↦ h (ρ, p.2))
      (hg.comp (differentiable_id.prodMk (differentiable_const p.2)))
      (hh.comp (differentiable_id.prodMk (differentiable_const p.2))) p.1).symm i) j
  · simp only [ConnForm.gaugeTransform_phiPart, ConnForm.pureGauge_phiPart, partialPhi_def]
    exact congrFun (congrFun (sl2_mul_pureGauge_deriv
      (u := fun φ ↦ g (p.1, φ)) (v := fun φ ↦ h (p.1, φ))
      (hg.comp ((differentiable_const p.1).prodMk differentiable_id))
      (hh.comp ((differentiable_const p.1).prodMk differentiable_id)) p.2).symm i) j

/-- Under a $2\pi$-periodic gauge transformation $h(\rho, \varphi + 2\pi) = h(\rho, \varphi)$,
the pure-gauge holonomy transforms by conjugation by $h(\rho, 0)$ (eq. (2.16)). -/
theorem pureGauge_gaugeTransform_holonomy (g h : ℝ × ℝ → SL(2, ℝ))
    (hper : ∀ p : ℝ × ℝ, h (p.1, p.2 + 2 * Real.pi) = h p) (ρ : ℝ) :
    (g (ρ, 0) * h (ρ, 0))⁻¹ * (g (ρ, 2 * Real.pi) * h (ρ, 2 * Real.pi)) =
      (h (ρ, 0))⁻¹ * ((g (ρ, 0))⁻¹ * g (ρ, 2 * Real.pi)) * h (ρ, 0) := by
  have hp : h (ρ, 2 * Real.pi) = h (ρ, 0) := by simpa using hper (ρ, 0)
  rw [hp, _root_.mul_inv_rev]; simp [mul_assoc]
private lemma holonomyA0_eq_wronskianMatrix_two_pi {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (Ψ : ODE.HillBasis L) (hψ₁ : Ψ.ψ₁ 0 = 1) (hd₁ : deriv Ψ.ψ₁ 0 = 0)
    (hψ₂ : Ψ.ψ₂ 0 = 0) (hd₂ : deriv Ψ.ψ₂ 0 = 1) :
    holonomyA0 L hL = ODE.wronskianMatrix Ψ (2 * Real.pi) := by
  have h0 : ODE.wronskianMatrix Ψ 0 = 1 := by
    rw [sl2_eq_iff]
    simp [ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_zero_one,
      ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one, hψ₁, hd₁, hψ₂, hd₂]
  have hcanon : ODE.canonicalHillBasis L hL = (1 : SL(2, ℝ)) • Ψ := by
    rw [ODE.eq_smul_iff_eq_wronskianMatrix_mul_inv,
      ODE.wronskianMatrix_canonicalHillBasis_zero, h0, inv_one, mul_one]
  rw [holonomyA0_def, hcanon, one_smul, ODE.HillBasis.monodromyMatrix_def, h0, inv_one, mul_one]
private lemma holonomyA0_const_eq {a b : ℝ} (hab : a = b) :
    holonomyA0 (fun _ ↦ a) contDiff_const = holonomyA0 (fun _ ↦ b) contDiff_const := by
  subst hab; rfl
private lemma deriv_cos_mul (c x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x :=
  (((hasDerivAt_id' x).const_mul c).cos).congr_deriv (by ring)
private lemma deriv_sin_mul_div (c x : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun t ↦ Real.sin (c * t) / c) (Real.cos (c * x)) x :=
  ((((hasDerivAt_id' x).const_mul c).sin).div_const c).congr_deriv (by field_simp [hc])
private noncomputable def cosSinHillBasis (c : ℝ) (hc : c ≠ 0) :
    ODE.HillBasis (fun _ ↦ c ^ 2) where
  ψ₁ x := Real.cos (c * x)
  ψ₂ x := Real.sin (c * x) / c
  contDiff_ψ₁ := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  contDiff_ψ₂ := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const c
  hill_ψ₁ x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t ↦ Real.cos (c * t)) = fun t ↦ -c * Real.sin (c * t) from
        funext fun t ↦ (deriv_cos_mul c t).deriv,
      ((((hasDerivAt_id' x).const_mul c).sin).const_mul (-c)).deriv]
    ring
  hill_ψ₂ x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t ↦ Real.sin (c * t) / c) = fun t ↦ Real.cos (c * t) from
        funext fun t ↦ (deriv_sin_mul_div c t hc).deriv, (deriv_cos_mul c x).deriv]
    field_simp [hc]; ring
  wronskian_eq_one x := by
    rw [(deriv_cos_mul c x).deriv, (deriv_sin_mul_div c x hc).deriv]
    have htrig := Real.cos_sq_add_sin_sq (c * x); field_simp [hc]; linarith

/-- Explicit constant-$L_0 = c^2 > 0$ holonomy matrix (eq. (2.21)). -/
theorem holonomyA0_const_pos {c : ℝ} (hc : c ≠ 0) :
    (holonomyA0 (fun _ ↦ c ^ 2) contDiff_const : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos (2 * Real.pi * c), -c * Real.sin (2 * Real.pi * c);
         (1 / c) * Real.sin (2 * Real.pi * c), Real.cos (2 * Real.pi * c)] := by
  let Ψ := cosSinHillBasis c hc
  have hd1 (x : ℝ) : deriv (fun t ↦ Real.cos (c * t)) x = -c * Real.sin (c * x) :=
    (deriv_cos_mul c x).deriv
  have hd2 (x : ℝ) : deriv (fun t ↦ Real.sin (c * t) / c) x = Real.cos (c * x) :=
    (deriv_sin_mul_div c x hc).deriv
  have hhol := holonomyA0_eq_wronskianMatrix_two_pi contDiff_const Ψ
    (by simp [Ψ, cosSinHillBasis]) (by simp [Ψ, cosSinHillBasis, hd1])
    (by simp [Ψ, cosSinHillBasis]) (by simp [Ψ, cosSinHillBasis, hd2])
  rw [hhol, mat2_eq_iff]
  simp only [ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_zero_one,
    ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Ψ, cosSinHillBasis, hd1, hd2,
    mul_comm c (2 * Real.pi)]
  exact ⟨trivial, trivial, by ring, trivial⟩

/-- Degenerate holonomy $\mathrm{Hol}(A_0(L_{0,n})) = (-1)^n \mathbb{I}$ for $L_{0,n} = n^2 / 4$
with $n \ge 1$ (eq. (2.22)). -/
theorem holonomyA0_degenerate {n : ℕ} (hn : 1 ≤ n) :
    holonomyA0 (fun _ ↦ (n : ℝ) ^ 2 / 4) contDiff_const = (-1 : SL(2, ℝ)) ^ n := by
  have hc : (n : ℝ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  have hmat := holonomyA0_const_pos hc
  rw [mat2_eq_iff] at hmat
  rw [holonomyA0_const_eq (by ring : (n : ℝ) ^ 2 / 4 = ((n : ℝ) / 2) ^ 2), sl2_eq_iff]
  have harg : 2 * Real.pi * ((n : ℝ) / 2) = (n : ℝ) * Real.pi := by ring
  rcases neg_one_sl2_pow_or n with ⟨hp, hr⟩ | ⟨hp, hr⟩ <;>
    simp [hp, hmat.1, hmat.2.1, hmat.2.2.1, hmat.2.2.2, harg, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi, hr]

/-- `holonomyA0` at $L_{0,n} = n^2 / 4$ ($n \ge 1$) is degenerate in
$\mathrm{SL}(2, \mathbb{R})$. -/
theorem isDegenerateSL2_holonomyA0_degenerate {n : ℕ} (hn : 1 ≤ n) :
    Matrix.SpecialLinearGroup.IsDegenerateSL2
      (holonomyA0 (fun _ ↦ (n : ℝ) ^ 2 / 4) contDiff_const) := by
  rw [holonomyA0_degenerate hn, Matrix.SpecialLinearGroup.isDegenerateSL2_iff]
  rcases neg_one_sl2_pow_or n with ⟨hp, _⟩ | ⟨hp, _⟩ <;> simp [hp]

/-- Explicit elliptic holonomy matrix for $L_{\alpha, n_0} = (\alpha + n_0)^2 / 4$ with
$\alpha \in (0, 1)$ and $n_0 \in \mathbb{N}$ (eq. (2.23)). -/
theorem holonomyA0_elliptic_apply {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n₀ : ℕ) :
    (holonomyA0 (fun _ ↦ (α + n₀) ^ 2 / 4) contDiff_const : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos (Real.pi * (α + n₀)),
          -((α + n₀) / 2) * Real.sin (Real.pi * (α + n₀));
         (2 / (α + n₀)) * Real.sin (Real.pi * (α + n₀)),
         Real.cos (Real.pi * (α + n₀))] := by
  have hne : α + (n₀ : ℝ) ≠ 0 := by linarith [hα.1, (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  have hc_pos : 0 < (α + n₀) / 2 := by linarith [hα.1, (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  rw [holonomyA0_const_eq (by ring : (α + n₀) ^ 2 / 4 = ((α + n₀) / 2) ^ 2),
    holonomyA0_const_pos hc_pos.ne',
    show 2 * Real.pi * ((α + n₀) / 2) = Real.pi * (α + n₀) by ring,
    show 1 / ((α + n₀) / 2) = 2 / (α + n₀) by field_simp [hne]]

/-- Elliptic conjugacy $\mathrm{Hol}(A_0(L_{\alpha, n_0})) \sim (-1)^{n_0} M_\alpha$ for
$\alpha \in (0, 1)$ and $n_0 \in \mathbb{N}$ (eq. (2.23)). -/
theorem holonomyA0_elliptic {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n₀ : ℕ) :
    IsConj (holonomyA0 (fun _ ↦ (α + n₀) ^ 2 / 4) contDiff_const)
      ((-1 : SL(2, ℝ)) ^ n₀ * Matrix.SpecialLinearGroup.ellipticModel α) := by
  have hne : α + (n₀ : ℝ) ≠ 0 := by linarith [hα.1, (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  let c : ℝ := (α + n₀) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith [hα.1, (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
  let s : ℝ := Real.sqrt c
  have hs : s ≠ 0 := Real.sqrt_ne_zero'.mpr hc_pos
  have hsq : s ^ 2 = c := Real.sq_sqrt hc_pos.le
  let S : SL(2, ℝ) := ⟨!![s⁻¹, 0; 0, s], by rw [Matrix.det_fin_two]; simp [inv_mul_cancel₀ hs]⟩
  refine isConj_iff.mpr ⟨S, ?_⟩
  rw [← Matrix.SpecialLinearGroup.ellipticModel_add_natCast, mul_inv_eq_iff_eq_mul, sl2_eq_iff,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    holonomyA0_elliptic_apply hα n₀]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [neg_mul, Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
    Matrix.cons_val_one, zero_mul, add_zero, zero_add, mul_zero,
    Matrix.SpecialLinearGroup.ellipticModel_apply_zero_zero,
    Matrix.SpecialLinearGroup.ellipticModel_apply_zero_one,
    Matrix.SpecialLinearGroup.ellipticModel_apply_one_zero,
    Matrix.SpecialLinearGroup.ellipticModel_apply_one_one, S]
  all_goals first
    | (field_simp [hs, hne]; done)
    | (field_simp [hs, hne]; rw [hsq]; dsimp [c]; ring)

/-- `holonomyA0` at $L_{\alpha, n_0} = (\alpha + n_0)^2 / 4$ ($\alpha \in (0, 1)$) is elliptic in
$\mathrm{SL}(2, \mathbb{R})$. -/
theorem isEllipticSL2_holonomyA0_elliptic {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n₀ : ℕ) :
    Matrix.SpecialLinearGroup.IsEllipticSL2
      (holonomyA0 (fun _ ↦ (α + n₀) ^ 2 / 4) contDiff_const) := by
  rw [Matrix.SpecialLinearGroup.isEllipticSL2_iff_of_isConj (holonomyA0_elliptic hα n₀),
    Matrix.SpecialLinearGroup.isEllipticSL2_iff]
  have hcos : |Real.cos (Real.pi * α)| < 1 := by
    have h0 : (0 : ℝ) < Real.pi * α := mul_pos Real.pi_pos hα.1
    have hpi : Real.pi * α < Real.pi := by nlinarith [Real.pi_pos, hα.2]
    have hlo : Real.cos Real.pi < Real.cos (Real.pi * α) :=
      Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
    have hhi : Real.cos (Real.pi * α) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
    rw [Real.cos_pi] at hlo; rw [Real.cos_zero] at hhi; exact abs_lt.mpr ⟨hlo, hhi⟩
  rcases neg_one_sl2_pow_or n₀ with ⟨hp, _⟩ | ⟨hp, _⟩
  · rw [hp, one_mul, Matrix.SpecialLinearGroup.trace_ellipticModel, abs_mul, abs_of_pos two_pos]
    linarith
  · rw [hp, neg_one_mul, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, abs_neg,
      Matrix.SpecialLinearGroup.trace_ellipticModel, abs_mul, abs_of_pos two_pos]
    linarith

/-- For the same $\alpha \in (0, 1)$, $L_{\alpha, 0}$ and $L_{\alpha, 2}$ produce conjugate
holonomy matrices in $\mathrm{SL}(2, \mathbb{R})$ (both conjugate to `ellipticModel α`). -/
theorem isConj_holonomyA0_elliptic_zero_two {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsConj (holonomyA0 (fun _ ↦ (α + (0 : ℕ)) ^ 2 / 4) contDiff_const)
      (holonomyA0 (fun _ ↦ (α + (2 : ℕ)) ^ 2 / 4) contDiff_const) := by
  have h0 := holonomyA0_elliptic hα 0; have h2 := holonomyA0_elliptic hα 2
  simp only [pow_zero, one_mul, show (-1 : SL(2, ℝ)) ^ 2 = 1 by norm_num] at h0 h2
  exact h0.trans h2.symm
private lemma deriv_cosh_half (ℓ x : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (ℓ * t / 2)) ((ℓ / 2) * Real.sinh (ℓ * x / 2)) x :=
  ((((hasDerivAt_id' x).const_mul ℓ).div_const 2).cosh).congr_deriv (by ring)
private lemma deriv_sinh_half (ℓ x : ℝ) (hℓ : ℓ ≠ 0) :
    HasDerivAt (fun t ↦ (2 / ℓ) * Real.sinh (ℓ * t / 2)) (Real.cosh (ℓ * x / 2)) x :=
  (((((hasDerivAt_id' x).const_mul ℓ).div_const 2).sinh).const_mul (2 / ℓ)).congr_deriv
    (by field_simp [hℓ])
private noncomputable def coshSinhHillBasis (ℓ : ℝ) (hℓ : ℓ ≠ 0) :
    ODE.HillBasis (fun _ ↦ -(ℓ ^ 2 / 4)) where
  ψ₁ x := Real.cosh (ℓ * x / 2)
  ψ₂ x := (2 / ℓ) * Real.sinh (ℓ * x / 2)
  contDiff_ψ₁ := Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const 2)
  contDiff_ψ₂ :=
    contDiff_const.mul (Real.contDiff_sinh.comp ((contDiff_const.mul contDiff_id).div_const 2))
  hill_ψ₁ x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t ↦ Real.cosh (ℓ * t / 2)) = fun t ↦ (ℓ / 2) * Real.sinh (ℓ * t / 2) from
        funext fun t ↦ (deriv_cosh_half ℓ t).deriv,
      (((((hasDerivAt_id' x).const_mul ℓ).div_const 2).sinh).const_mul (ℓ / 2)).deriv]
    ring
  hill_ψ₂ x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t ↦ (2 / ℓ) * Real.sinh (ℓ * t / 2)) = fun t ↦ Real.cosh (ℓ * t / 2) from
        funext fun t ↦ (deriv_sinh_half ℓ t hℓ).deriv, (deriv_cosh_half ℓ x).deriv]
    field_simp [hℓ]; ring
  wronskian_eq_one x := by
    rw [(deriv_cosh_half ℓ x).deriv, (deriv_sinh_half ℓ x hℓ).deriv]
    have hhyp := Real.cosh_sq_sub_sinh_sq (ℓ * x / 2); field_simp [hℓ]; linarith

/-- Explicit constant-$L_{\ell,0} = -\ell^2 / 4 < 0$ holonomy matrix (eq. (2.24)). -/
theorem holonomyA0_hyperbolic_apply {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    (holonomyA0 (fun _ ↦ -(ℓ ^ 2 / 4)) contDiff_const : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cosh (Real.pi * ℓ), (ℓ / 2) * Real.sinh (Real.pi * ℓ);
         (2 / ℓ) * Real.sinh (Real.pi * ℓ), Real.cosh (Real.pi * ℓ)] := by
  let Ψ := coshSinhHillBasis ℓ hℓ
  have hd1 (x : ℝ) : deriv (fun t ↦ Real.cosh (ℓ * t / 2)) x = (ℓ / 2) * Real.sinh (ℓ * x / 2) :=
    (deriv_cosh_half ℓ x).deriv
  have hd2 (x : ℝ) : deriv (fun t ↦ (2 / ℓ) * Real.sinh (ℓ * t / 2)) x = Real.cosh (ℓ * x / 2) :=
    (deriv_sinh_half ℓ x hℓ).deriv
  have hhol := holonomyA0_eq_wronskianMatrix_two_pi contDiff_const Ψ
    (by simp [Ψ, coshSinhHillBasis]) (by simp [Ψ, coshSinhHillBasis, hd1])
    (by simp [Ψ, coshSinhHillBasis]) (by simp [Ψ, coshSinhHillBasis, hd2])
  rw [hhol, mat2_eq_iff]
  simp only [ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_zero_one,
    ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Ψ, coshSinhHillBasis, hd1, hd2,
    show ℓ * (2 * Real.pi) / 2 = Real.pi * ℓ by ring]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- Hyperbolic conjugacy $\mathrm{Hol}(A_0(L_{\ell,0})) \sim M_\ell$ for $\ell > 0$
(eq. (2.24)). -/
theorem holonomyA0_hyperbolic {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsConj (holonomyA0 (fun _ ↦ -(ℓ ^ 2 / 4)) contDiff_const)
      (Matrix.SpecialLinearGroup.hyperbolicModel ℓ) := by
  let s : ℝ := Real.sqrt ℓ
  have hs : s ≠ 0 := Real.sqrt_ne_zero'.mpr hℓ
  have hsq : s ^ 2 = ℓ := Real.sq_sqrt hℓ.le
  let S : SL(2, ℝ) := ⟨!![s / 2, s / 2; -s⁻¹, s⁻¹], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp [hs]; linarith [hsq]⟩
  refine isConj_iff.mpr ⟨S⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul, sl2_eq_iff,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    holonomyA0_hyperbolic_apply hℓ.ne']
  have hsub := Real.cosh_sub_sinh (Real.pi * ℓ)
  have hadd := Real.cosh_add_sinh (Real.pi * ℓ)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
    Matrix.cons_val_one, mul_neg, neg_mul, add_zero, zero_add, mul_zero,
    Matrix.SpecialLinearGroup.hyperbolicModel_apply_zero_zero,
    Matrix.SpecialLinearGroup.hyperbolicModel_apply_zero_one,
    Matrix.SpecialLinearGroup.hyperbolicModel_apply_one_zero,
    Matrix.SpecialLinearGroup.hyperbolicModel_apply_one_one, S]
  all_goals try rw [← hsub]
  all_goals try rw [← hadd]
  all_goals field_simp [hs]; rw [hsq]; ring

/-- `holonomyA0` at $L_{\ell,0} = -\ell^2 / 4$ ($\ell > 0$) is hyperbolic in
$\mathrm{SL}(2, \mathbb{R})$. -/
theorem isHyperbolicSL2_holonomyA0_hyperbolic {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Matrix.SpecialLinearGroup.IsHyperbolicSL2
      (holonomyA0 (fun _ ↦ -(ℓ ^ 2 / 4)) contDiff_const) := by
  rw [Matrix.SpecialLinearGroup.isHyperbolicSL2_iff_of_isConj (holonomyA0_hyperbolic hℓ),
    Matrix.SpecialLinearGroup.isHyperbolicSL2_iff,
    Matrix.SpecialLinearGroup.trace_hyperbolicModel]
  have hgt : 1 < Real.cosh (Real.pi * ℓ) := Real.one_lt_cosh.mpr (mul_pos Real.pi_pos hℓ).ne'
  rw [abs_of_pos (by linarith)]; linarith

/-- Exact parabolic holonomy at $L_{+,0} = 0$: `holonomyA0 (fun _ ↦ 0) contDiff_const` equals
`parabolicLowerModel (2 * Real.pi)`. -/
theorem holonomyA0_zero_eq :
    holonomyA0 (fun _ ↦ 0) contDiff_const =
      Matrix.SpecialLinearGroup.parabolicLowerModel (2 * Real.pi) := by
  have hd1 : deriv (fun x ↦ ODE.freeHillBasis.ψ₁ x) 0 = 0 := by
    rw [show (fun x ↦ ODE.freeHillBasis.ψ₁ x) = fun _ ↦ 1 from funext ODE.freeHillBasis_ψ₁,
      deriv_const]
  have hd2 : deriv (fun x ↦ ODE.freeHillBasis.ψ₂ x) 0 = 1 := by
    rw [show (fun x ↦ ODE.freeHillBasis.ψ₂ x) = id from funext ODE.freeHillBasis_ψ₂, deriv_id]
  have hhol := holonomyA0_eq_wronskianMatrix_two_pi contDiff_const ODE.freeHillBasis
    (ODE.freeHillBasis_ψ₁ 0) hd1 (ODE.freeHillBasis_ψ₂ 0) hd2
  have h0 : ODE.wronskianMatrix ODE.freeHillBasis 0 = 1 := by
    rw [sl2_eq_iff]
    simp [ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_zero_one,
      ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one,
      ODE.freeHillBasis_ψ₁, ODE.freeHillBasis_ψ₂, hd1, hd2]
  have hm := ODE.monodromyMatrix_freeHillBasis_apply (2 * Real.pi)
  rw [hhol, show ODE.wronskianMatrix ODE.freeHillBasis (2 * Real.pi) =
      ODE.freeHillBasis.monodromyMatrix (2 * Real.pi) by
      rw [ODE.HillBasis.monodromyMatrix_def, h0, inv_one, mul_one], sl2_eq_iff]
  simp [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
private lemma tendsto_sqrt_nhdsWithin_zero : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
private lemma tendsto_two_pi_sqrt :
    Tendsto (fun t : ℝ ↦ 2 * Real.pi * Real.sqrt t) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using tendsto_const_nhds.mul tendsto_sqrt_nhdsWithin_zero) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact mul_ne_zero Real.two_pi_pos.ne' (Real.sqrt_ne_zero'.mpr ht)
private lemma tendsto_sqrt_div_of_deriv {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf : HasDerivAt f 1 0) :
    Tendsto (fun t : ℝ ↦ (1 / Real.sqrt t) * f (2 * Real.pi * Real.sqrt t))
      (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
  have hq : Tendsto (fun u : ℝ ↦ f u / u) (𝓝[≠] 0) (𝓝 1) := by
    simpa [hf0, smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hm : Tendsto (fun t : ℝ ↦ 2 * Real.pi * (f (2 * Real.pi * Real.sqrt t) /
      (2 * Real.pi * Real.sqrt t))) (𝓝[>] 0) (𝓝 (2 * Real.pi)) := by
    simpa using tendsto_const_nhds.mul (hq.comp tendsto_two_pi_sqrt)
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsq : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr ht
  field_simp [hsq]

/-- As $L_0 \to 0^+$, the constant-$L_0$ holonomy formula of eq. (2.21) converges entrywise to
`parabolicLowerModel (2 * Real.pi)` (correcting the missing $2\pi$ factor in eq. (2.25)). -/
theorem tendsto_eq221_nhdsWithin_zero :
    Tendsto (fun L₀ : ℝ ↦
        !![Real.cos (2 * Real.pi * Real.sqrt L₀),
           -Real.sqrt L₀ * Real.sin (2 * Real.pi * Real.sqrt L₀);
           (1 / Real.sqrt L₀) * Real.sin (2 * Real.pi * Real.sqrt L₀),
           Real.cos (2 * Real.pi * Real.sqrt L₀)])
      (𝓝[>] 0) (𝓝 (Matrix.SpecialLinearGroup.parabolicLowerModel (2 * Real.pi) :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
  have harg := tendsto_two_pi_sqrt.mono_right nhdsWithin_le_nhds
  have hcos : Tendsto (fun L₀ : ℝ ↦ Real.cos (2 * Real.pi * Real.sqrt L₀)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp harg
  have h01 : Tendsto (fun L₀ : ℝ ↦ -Real.sqrt L₀ * Real.sin (2 * Real.pi * Real.sqrt L₀))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.sin_zero] using
      tendsto_sqrt_nhdsWithin_zero.neg.mul ((Real.continuous_sin.tendsto 0).comp harg)
  have h10 := tendsto_sqrt_div_of_deriv Real.sin_zero (by simpa using Real.hasDerivAt_sin 0)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa using hcos
  · simpa [neg_mul] using h01
  · simpa [one_div] using h10
  · simpa using hcos
private lemma tendsto_hyp_mat_nhdsWithin_zero :
    Tendsto (fun t : ℝ ↦
        !![Real.cosh (2 * Real.pi * Real.sqrt t),
           Real.sqrt t * Real.sinh (2 * Real.pi * Real.sqrt t);
           (1 / Real.sqrt t) * Real.sinh (2 * Real.pi * Real.sqrt t),
           Real.cosh (2 * Real.pi * Real.sqrt t)])
      (𝓝[>] 0) (𝓝 (Matrix.SpecialLinearGroup.parabolicLowerModel (2 * Real.pi) :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
  have harg := tendsto_two_pi_sqrt.mono_right nhdsWithin_le_nhds
  have hcosh : Tendsto (fun t : ℝ ↦ Real.cosh (2 * Real.pi * Real.sqrt t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, Real.cosh_zero] using (Real.continuous_cosh.tendsto 0).comp harg
  have h01 : Tendsto (fun t : ℝ ↦ Real.sqrt t * Real.sinh (2 * Real.pi * Real.sqrt t))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.sinh_zero] using
      tendsto_sqrt_nhdsWithin_zero.mul ((Real.continuous_sinh.tendsto 0).comp harg)
  have h10 := tendsto_sqrt_div_of_deriv Real.sinh_zero (by simpa using Real.hasDerivAt_sinh 0)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa using hcosh
  · simpa using h01
  · simpa [one_div] using h10
  · simpa using hcosh

/-- Two-sided convergence of `holonomyA0 (fun _ ↦ L₀) contDiff_const` as $L_0 \to 0$ to
`parabolicLowerModel (2 * Real.pi)`. -/
theorem tendsto_holonomyA0_const_zero :
    Tendsto (fun L₀ : ℝ ↦
        (holonomyA0 (fun _ ↦ L₀) contDiff_const : Matrix (Fin 2) (Fin 2) ℝ))
      (𝓝 0) (𝓝 (Matrix.SpecialLinearGroup.parabolicLowerModel (2 * Real.pi) :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hpos : Tendsto (fun L₀ : ℝ ↦
      (holonomyA0 (fun _ ↦ L₀) contDiff_const : Matrix (Fin 2) (Fin 2) ℝ))
      (𝓝[>] 0) (𝓝 (Matrix.SpecialLinearGroup.parabolicLowerModel (2 * Real.pi) :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine tendsto_eq221_nhdsWithin_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L₀ (hL₀ : 0 < L₀)
    rw [holonomyA0_const_eq (Real.sq_sqrt hL₀.le).symm,
      holonomyA0_const_pos (Real.sqrt_ne_zero'.mpr hL₀)]
  have hneg : Tendsto (fun L₀ : ℝ ↦
      (holonomyA0 (fun _ ↦ L₀) contDiff_const : Matrix (Fin 2) (Fin 2) ℝ))
      (𝓝[<] 0) (𝓝 (Matrix.SpecialLinearGroup.parabolicLowerModel (2 * Real.pi) :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hneg_map : Tendsto (fun L₀ : ℝ ↦ -L₀) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with L₀ (hL₀ : L₀ < 0); exact neg_pos.mpr hL₀
    refine (tendsto_hyp_mat_nhdsWithin_zero.comp hneg_map).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with L₀ (hL₀ : L₀ < 0)
    have hsq : L₀ = -((2 * Real.sqrt (-L₀)) ^ 2 / 4) := by
      have := Real.sq_sqrt (neg_pos.mpr hL₀).le; linarith
    have hs : Real.sqrt (-L₀) ≠ 0 := Real.sqrt_ne_zero'.mpr (neg_pos.mpr hL₀)
    rw [holonomyA0_const_eq hsq, holonomyA0_hyperbolic_apply (mul_ne_zero two_ne_zero hs),
      mat2_eq_iff, show Real.pi * (2 * Real.sqrt (-L₀)) = 2 * Real.pi * Real.sqrt (-L₀) by ring]
    simp only [Function.comp_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨trivial, by ring, by rw [show 2 / (2 * Real.sqrt (-L₀)) = 1 / Real.sqrt (-L₀) by
      field_simp [hs]], trivial⟩
  rw [Filter.tendsto_iff_eventually]; intro p hp
  filter_upwards [eventually_nhdsWithin_iff.mp (hpos.eventually hp),
    eventually_nhdsWithin_iff.mp (hneg.eventually hp)] with L₀ h1 h2
  rcases lt_trichotomy L₀ 0 with hlt | rfl | hgt
  · exact h2 hlt
  · simpa [holonomyA0_zero_eq] using mem_of_mem_nhds hp
  · exact h1 hgt

/-- Refutation of the literal eq. (2.25) equality $\mathrm{Hol}(A_0(0)) = M_+$: the off-diagonal
entry is $2\pi \neq 1$. -/
theorem holonomyA0_zero_ne_parabolicLowerModel_one :
    holonomyA0 (fun _ ↦ 0) contDiff_const ≠ Matrix.SpecialLinearGroup.parabolicLowerModel 1 := by
  intro h
  have h10 := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) h
  rw [holonomyA0_zero_eq] at h10
  simp only [Matrix.SpecialLinearGroup.parabolicLowerModel_apply_one_zero] at h10
  linarith [Real.two_le_pi]

/-- Sharp repair of eq. (2.25): `holonomyA0 (fun _ ↦ 0) contDiff_const` is conjugate in
$\mathrm{SL}(2, \mathbb{R})$ to `parabolicLowerModel 1`. -/
theorem isConj_holonomyA0_zero_parabolicLowerModel_one :
    IsConj (holonomyA0 (fun _ ↦ 0) contDiff_const)
      (Matrix.SpecialLinearGroup.parabolicLowerModel 1) := by
  rw [holonomyA0_zero_eq]
  exact Matrix.SpecialLinearGroup.isConj_parabolicLowerModel_one_of_pos Real.two_pi_pos

/-- `holonomyA0` at $L_{+,0} = 0$ is parabolic in $\mathrm{SL}(2, \mathbb{R})$. -/
theorem isParabolicSL2_holonomyA0_zero :
    Matrix.SpecialLinearGroup.IsParabolicSL2 (holonomyA0 (fun _ ↦ 0) contDiff_const) := by
  rw [holonomyA0_zero_eq, Matrix.SpecialLinearGroup.isParabolicSL2_iff]
  refine ⟨by simp, ?_, ?_⟩
  · intro h; have h10 := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) h; simp at h10
  · intro h; have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h; simp at h00; norm_num at h00

/-- Orientation reversal $\varphi \mapsto -\varphi$ on the pure-gauge parabolic connection (eq.
(2.26)) reverses the lower-triangular entry of $A_0(0)$. -/
theorem pureGauge_parabolicMinus_eq :
    ConnForm.pureGauge (fun q : ℝ × ℝ ↦ Matrix.SpecialLinearGroup.parabolicLowerModel (-q.2)) =
      ⟨fun _ ↦ 0, fun p ↦ -(a0Conn (fun _ ↦ 0)).phiPart (p.1, -p.2)⟩ := by
  ext p i j
  · have hd : partialRho (fun q : ℝ × ℝ ↦
        (Matrix.SpecialLinearGroup.parabolicLowerModel (-q.2) :
          Matrix (Fin 2) (Fin 2) ℝ)) p = 0 := by
      rw [partialRho_def]
      exact deriv_const p.1 (Matrix.SpecialLinearGroup.parabolicLowerModel (-p.2) :
        Matrix (Fin 2) (Fin 2) ℝ)
    rw [ConnForm.pureGauge_rhoPart, hd]; simp
  · have hd : partialPhi (fun q : ℝ × ℝ ↦
        (Matrix.SpecialLinearGroup.parabolicLowerModel (-q.2) : Matrix (Fin 2) (Fin 2) ℝ)) p =
        !![0, 0; -1, 0] := by
      refine hasDerivAt_phi (hasDerivAt_matrix_of_entries ?_ ?_ ?_ ?_)
      · simp [hasDerivAt_const]
      · simp [hasDerivAt_const]
      · simpa using (hasDerivAt_id' p.2).fun_neg
      · simp [hasDerivAt_const]
    rw [ConnForm.pureGauge_phiPart, hd, Matrix.SpecialLinearGroup.parabolicLowerModel_inv]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The orientation-reversed parabolic holonomy equals `parabolicLowerModel (-(2 * Real.pi))`
and is conjugate to `parabolicLowerModel (-1)` (eq. (2.26)). -/
theorem holonomy_parabolicMinus_conj :
    (Matrix.SpecialLinearGroup.parabolicLowerModel (-0))⁻¹ *
        Matrix.SpecialLinearGroup.parabolicLowerModel (-(2 * Real.pi)) =
      Matrix.SpecialLinearGroup.parabolicLowerModel (-(2 * Real.pi)) ∧
    IsConj (Matrix.SpecialLinearGroup.parabolicLowerModel (-(2 * Real.pi)))
      (Matrix.SpecialLinearGroup.parabolicLowerModel (-1)) :=
  ⟨by simp, Matrix.SpecialLinearGroup.isConj_parabolicLowerModel_neg_one_of_neg
    (by linarith [Real.pi_pos])⟩

/-! ### §2.3 Holonomy and Geometry: Hyperbolic Discs, Cones, Funnels and Cusps -/

/-- Shifting $\rho = \rho_0 + \log(c / 2)$ puts the positive-$L_0 = c^2 / 4$ FG metric into
standard cone form $g_{\varphi\varphi} = c^2 \sinh^2 \rho_0$ (eqs. (2.29), (2.31)). -/
theorem fgMetricGφφ_shift_cone {c : ℝ} (hc : 0 < c) (ρ₀ φ : ℝ) :
    fgMetricGφφ (fun _ ↦ c ^ 2 / 4) (ρ₀ + Real.log (c / 2)) φ =
      standardConeMetricGφφ c ρ₀ := by
  rw [fgMetricGφφ_def, standardConeMetricGφφ_def, Real.exp_neg, Real.exp_add,
    Real.exp_log (by positivity), Real.sinh_eq, Real.exp_neg ρ₀]
  field_simp [hc.ne', Real.exp_ne_zero ρ₀]; ring

/-- For $L_{0,n} = n^2 / 4$ ($n \ge 1$), shifting $\rho = \rho_0 + \log(n / 2)$ gives the $n$-fold
covering metric $n^2 \sinh^2 \rho_0$ (eqs. (2.28), (2.30)). -/
theorem fgMetricGφφ_shift_degenerate {n : ℕ} (hn : 1 ≤ n) (ρ₀ φ : ℝ) :
    fgMetricGφφ (fun _ ↦ (n : ℝ) ^ 2 / 4) (ρ₀ + Real.log ((n : ℝ) / 2)) φ =
      (n : ℝ) ^ 2 * Real.sinh ρ₀ ^ 2 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  simpa [standardConeMetricGφφ_def] using fgMetricGφφ_shift_cone hpos ρ₀ φ

/-- For $L_{0,1} = 1 / 4$, shifting $\rho = \rho_0 + \log(1 / 2)$ gives the standard hyperbolic
disc metric $\sinh^2 \rho_0$ (eq. (2.29)). -/
theorem fgMetricGφφ_shift_disc (ρ₀ φ : ℝ) :
    fgMetricGφφ (fun _ ↦ 1 / 4) (ρ₀ + Real.log (1 / 2)) φ = Real.sinh ρ₀ ^ 2 := by
  simpa using fgMetricGφφ_shift_degenerate (n := 1) le_rfl ρ₀ φ

/-- For $L_{\alpha, n_0} = (\alpha + n_0)^2 / 4$ ($\alpha \in (0, 1)$, $n_0 \in \mathbb{N}$),
shifting $\rho = \rho_0 + \log((\alpha + n_0) / 2)$ gives `standardConeMetricGφφ (α + n₀) ρ₀`
(eq. (2.31)). -/
theorem fgMetricGφφ_shift_elliptic {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n₀ : ℕ) (ρ₀ φ : ℝ) :
    fgMetricGφφ (fun _ ↦ (α + n₀) ^ 2 / 4) (ρ₀ + Real.log ((α + n₀) / 2)) φ =
      standardConeMetricGφφ (α + n₀) ρ₀ :=
  fgMetricGφφ_shift_cone (by linarith [hα.1, (Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]) ρ₀ φ

/-- Shifting $\rho = \rho_0 + \log(\ell / 2)$ puts the negative-$L_{\ell,0} = -\ell^2 / 4$ FG
metric into standard funnel/cylinder form $\ell^2 \cosh^2 \rho_0$ (eq. (2.33)). -/
theorem fgMetricGφφ_shift_funnel {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ₀ φ : ℝ) :
    fgMetricGφφ (fun _ ↦ -(ℓ ^ 2 / 4)) (ρ₀ + Real.log (ℓ / 2)) φ =
      standardFunnelMetricGφφ ℓ ρ₀ := by
  rw [fgMetricGφφ_def, standardFunnelMetricGφφ_def, Real.exp_neg, Real.exp_add,
    Real.exp_log (by positivity), Real.cosh_eq, Real.exp_neg ρ₀]
  field_simp [hℓ.ne', Real.exp_ne_zero ρ₀]; ring

/-- Reflection symmetry $\rho_0 \leftrightarrow -\rho_0$ of the standard funnel metric. -/
theorem standardFunnelMetricGφφ_neg (ℓ ρ₀ : ℝ) :
    standardFunnelMetricGφφ ℓ (-ρ₀) = standardFunnelMetricGφφ ℓ ρ₀ := by
  simp [standardFunnelMetricGφφ_def, Real.cosh_neg]

/-- Throat value $g_{\varphi\varphi}(0) = \ell^2$ of the standard funnel metric. -/
theorem standardFunnelMetricGφφ_zero (ℓ : ℝ) : standardFunnelMetricGφφ ℓ 0 = ℓ ^ 2 := by
  simp [standardFunnelMetricGφφ_def]

/-- Strict global minimum at the throat $\rho_0 = 0$: for $\ell \neq 0$ and $\rho_0 \neq 0$,
`standardFunnelMetricGφφ ℓ 0 < standardFunnelMetricGφφ ℓ ρ₀`. -/
theorem standardFunnelMetricGφφ_gt_throat {ℓ : ℝ} (hℓ : ℓ ≠ 0) {ρ₀ : ℝ} (hρ : ρ₀ ≠ 0) :
    standardFunnelMetricGφφ ℓ 0 < standardFunnelMetricGφφ ℓ ρ₀ := by
  rw [standardFunnelMetricGφφ_zero, standardFunnelMetricGφφ_def]
  have hcosh : 1 < Real.cosh ρ₀ := Real.one_lt_cosh.mpr hρ
  have hsq : 1 < Real.cosh ρ₀ ^ 2 := by nlinarith
  nlinarith [sq_pos_of_ne_zero hℓ]

/-- At $L_{+,0} = 0$, the FG metric equals the standard cusp metric $e^{2\rho_0}$ (eq. (2.34)). -/
theorem fgMetricGφφ_zero_eq_standardCusp (ρ₀ φ : ℝ) :
    fgMetricGφφ (fun _ ↦ 0) ρ₀ φ = standardCuspMetricGφφ ρ₀ := by
  rw [fgMetricGφφ_def, standardCuspMetricGφφ_def, zero_mul, sub_zero, ← Real.exp_nat_mul]; ring_nf

/-- Cusp limit $\lim_{L_0 \to 0} g_{\varphi\varphi}(L_0; \rho_0, \varphi) = e^{2\rho_0}$ (eq.
(2.35)). -/
theorem tendsto_fgMetricGφφ_zero (ρ₀ φ : ℝ) :
    Tendsto (fun L₀ : ℝ ↦ fgMetricGφφ (fun _ ↦ L₀) ρ₀ φ) (𝓝 0)
      (𝓝 (standardCuspMetricGφφ ρ₀)) := by
  rw [← fgMetricGφφ_zero_eq_standardCusp ρ₀ φ]
  have hcont : Continuous (fun L₀ : ℝ ↦ (Real.exp ρ₀ - L₀ * Real.exp (-ρ₀)) ^ 2) :=
    (continuous_const.sub (continuous_id.mul continuous_const)).pow 2
  simpa [fgMetricGφφ_def] using hcont.tendsto 0
private lemma mul_conj_add_I_unit (x₁ y₁ x₂ y₂ : ℝ) (e : ℂ) (he : ‖e‖ = 1) :
    ((((x₁ : ℂ) + Complex.I * (y₁ : ℂ)) * e) *
        starRingEnd ℂ (((x₂ : ℂ) + Complex.I * (y₂ : ℂ)) * e)).re = x₁ * x₂ + y₁ * y₂ := by
  have he1 : e * starRingEnd ℂ e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he, one_pow, Complex.ofReal_one]
  have hcalc : (((x₁ : ℂ) + Complex.I * (y₁ : ℂ)) * e) *
      starRingEnd ℂ (((x₂ : ℂ) + Complex.I * (y₂ : ℂ)) * e) =
      (((x₁ : ℂ) + Complex.I * (y₁ : ℂ)) * starRingEnd ℂ ((x₂ : ℂ) + Complex.I * (y₂ : ℂ))) *
        (e * starRingEnd ℂ e) := by
    rw [map_mul]; ring_nf
  rw [hcalc, he1, mul_one]; simp [Complex.mul_re]
private lemma mul_conj_re_of_add_I (x₁ y₁ x₂ y₂ : ℝ) :
    (((x₁ : ℂ) + Complex.I * (y₁ : ℂ)) *
        starRingEnd ℂ ((x₂ : ℂ) + Complex.I * (y₂ : ℂ))).re = x₁ * x₂ + y₁ * y₂ := by
  simp [Complex.mul_re]
private lemma ofReal_mul_add_I_im (r x y : ℝ) :
    ((r : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ))).im = r * y := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    add_zero]

/-- Pullback of the Poincaré unit-disc metric $ds^2_{\mathbb{D}} =
\frac{4\,dw\,d\bar{w}}{(1 - \|w\|^2)^2}$ along a map $w : \mathbb{R}^2 \to \mathbb{C}$ (eq.
(2.37)). -/
noncomputable def discPullbackMetric (w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    let di := match i with | 0 => partialRho w p | 1 => partialPhi w p
    let dj := match j with | 0 => partialRho w p | 1 => partialPhi w p
    4 * (di * starRingEnd ℂ dj).re / (1 - ‖w p‖ ^ 2) ^ 2

theorem discPullbackMetric_def (w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    discPullbackMetric w p = Matrix.of fun i j : Fin 2 ↦
      let di := match i with | 0 => partialRho w p | 1 => partialPhi w p
      let dj := match j with | 0 => partialRho w p | 1 => partialPhi w p
      4 * (di * starRingEnd ℂ dj).re / (1 - ‖w p‖ ^ 2) ^ 2 := by rfl
@[simp] theorem discPullbackMetric_00 (w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    discPullbackMetric w p 0 0 =
      4 * (partialRho w p * starRingEnd ℂ (partialRho w p)).re / (1 - ‖w p‖ ^ 2) ^ 2 := by rfl
@[simp] theorem discPullbackMetric_01 (w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    discPullbackMetric w p 0 1 =
      4 * (partialRho w p * starRingEnd ℂ (partialPhi w p)).re / (1 - ‖w p‖ ^ 2) ^ 2 := by rfl
@[simp] theorem discPullbackMetric_10 (w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    discPullbackMetric w p 1 0 =
      4 * (partialPhi w p * starRingEnd ℂ (partialRho w p)).re / (1 - ‖w p‖ ^ 2) ^ 2 := by rfl
@[simp] theorem discPullbackMetric_11 (w : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    discPullbackMetric w p 1 1 =
      4 * (partialPhi w p * starRingEnd ℂ (partialPhi w p)).re / (1 - ‖w p‖ ^ 2) ^ 2 := by rfl

/-- Pullback of the Poincaré upper half-plane metric $ds^2_{\mathbb{H}} =
\frac{dz\,d\bar{z}}{(\mathrm{Im}\,z)^2}$ along a map $z : \mathbb{R}^2 \to \mathbb{C}$ (eq.
(2.39)). -/
noncomputable def uhpPullbackMetric (z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    let di := match i with | 0 => partialRho z p | 1 => partialPhi z p
    let dj := match j with | 0 => partialRho z p | 1 => partialPhi z p
    (di * starRingEnd ℂ dj).re / (z p).im ^ 2

theorem uhpPullbackMetric_def (z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uhpPullbackMetric z p = Matrix.of fun i j : Fin 2 ↦
      let di := match i with | 0 => partialRho z p | 1 => partialPhi z p
      let dj := match j with | 0 => partialRho z p | 1 => partialPhi z p
      (di * starRingEnd ℂ dj).re / (z p).im ^ 2 := by rfl
@[simp] theorem uhpPullbackMetric_00 (z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uhpPullbackMetric z p 0 0 =
      (partialRho z p * starRingEnd ℂ (partialRho z p)).re / (z p).im ^ 2 := by rfl
@[simp] theorem uhpPullbackMetric_01 (z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uhpPullbackMetric z p 0 1 =
      (partialRho z p * starRingEnd ℂ (partialPhi z p)).re / (z p).im ^ 2 := by rfl
@[simp] theorem uhpPullbackMetric_10 (z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uhpPullbackMetric z p 1 0 =
      (partialPhi z p * starRingEnd ℂ (partialRho z p)).re / (z p).im ^ 2 := by rfl
@[simp] theorem uhpPullbackMetric_11 (z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    uhpPullbackMetric z p 1 1 =
      (partialPhi z p * starRingEnd ℂ (partialPhi z p)).re / (z p).im ^ 2 := by rfl

/-- Uniformisation map $w_\gamma(\rho_0, \varphi_0) = \tanh(\rho_0 / 2) e^{i\gamma \varphi_0}$
from polar coordinates to the unit disc (eqs. (2.36), (2.38)). -/
noncomputable def coneDiscMap (γ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.tanh (p.1 / 2) : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (p.2 : ℂ))

theorem coneDiscMap_def (γ : ℝ) (p : ℝ × ℝ) :
    coneDiscMap γ p = (Real.tanh (p.1 / 2) : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (p.2 : ℂ)) :=
  by rfl
@[simp] theorem coneDiscMap_apply (γ : ℝ) (p : ℝ × ℝ) :
    coneDiscMap γ p = (Real.tanh (p.1 / 2) : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (p.2 : ℂ)) :=
  by rfl

/-- `coneDiscMap γ p` maps into the open unit disc $\|w_\gamma(\rho_0, \varphi_0)\| < 1$. -/
theorem norm_coneDiscMap_lt_one (γ : ℝ) (p : ℝ × ℝ) : ‖coneDiscMap γ p‖ < 1 := by
  have hexp : ‖Complex.exp (Complex.I * (γ : ℂ) * (p.2 : ℂ))‖ = 1 := by
    rw [show Complex.I * (γ : ℂ) * (p.2 : ℂ) = ((γ * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [coneDiscMap_apply, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_tanh_lt_one (p.1 / 2)

/-- Angular monodromy $w_\gamma(\rho_0, \varphi_0 + 2\pi) = e^{2\pi i \gamma}
w_\gamma(\rho_0, \varphi_0)$ (eq. (2.38)). -/
theorem coneDiscMap_add_two_pi (γ : ℝ) (p : ℝ × ℝ) :
    coneDiscMap γ (p.1, p.2 + 2 * Real.pi) =
      Complex.exp (2 * Real.pi * Complex.I * γ) * coneDiscMap γ p := by
  simp only [coneDiscMap_apply]
  rw [show Complex.I * (γ : ℂ) * ((p.2 + 2 * Real.pi : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I * γ) + (Complex.I * (γ : ℂ) * (p.2 : ℂ)) by push_cast; ring,
    Complex.exp_add]
  ring

/-- For integer winding $\gamma = n \in \mathbb{N}$, `coneDiscMap` is $2\pi$-periodic. -/
theorem coneDiscMap_nat_periodic (n : ℕ) (p : ℝ × ℝ) :
    coneDiscMap (n : ℝ) (p.1, p.2 + 2 * Real.pi) = coneDiscMap (n : ℝ) p := by
  rw [coneDiscMap_add_two_pi]
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = 1 := by
    rw [show 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hexp, one_mul]

/-- The pullback of the Poincaré disc metric along `coneDiscMap γ` equals the standard cone
metric $d\rho_0^2 + \gamma^2 \sinh^2 \rho_0\, d\varphi_0^2$ (eqs. (2.37)–(2.38)). -/
theorem discPullbackMetric_coneDiscMap (γ : ℝ) (p : ℝ × ℝ) :
    discPullbackMetric (coneDiscMap γ) p = !![1, 0; 0, standardConeMetricGφφ γ p.1] := by
  let e : ℂ := Complex.exp (Complex.I * (γ : ℂ) * (p.2 : ℂ))
  have he : ‖e‖ = 1 := by
    dsimp [e]
    rw [show Complex.I * (γ : ℂ) * (p.2 : ℂ) = ((γ * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hrho : partialRho (coneDiscMap γ) p =
      (((1 / (2 * Real.cosh (p.1 / 2) ^ 2) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) * e := by
    refine hasDerivAt_rho ?_; simp only [coneDiscMap_apply]
    have ht := (Real.hasDerivAt_tanh (p.1 / 2)).scomp p.1 ((hasDerivAt_id' p.1).div_const 2)
    rw [show (Real.tanh ∘ fun ρ : ℝ ↦ ρ / 2) = fun ρ ↦ Real.tanh (ρ / 2) from rfl] at ht
    have ht' : HasDerivAt (fun ρ : ℝ ↦ Real.tanh (ρ / 2))
        (1 / (2 * Real.cosh (p.1 / 2) ^ 2)) p.1 :=
      ht.congr_deriv (by simp only [smul_eq_mul, one_div]; ring)
    exact (ht'.ofReal_comp.mul_const e).congr_deriv (by simp only [mul_zero, add_zero,
      Complex.ofReal_zero])
  have hphi : partialPhi (coneDiscMap γ) p =
      (((0 : ℝ) : ℂ) + Complex.I * ((γ * Real.tanh (p.1 / 2) : ℝ) : ℂ)) * e := by
    refine hasDerivAt_phi ?_; simp only [coneDiscMap_apply]
    have hid : HasDerivAt (fun φ : ℝ ↦ Complex.I * (γ : ℂ) * (φ : ℂ))
        (Complex.I * (γ : ℂ)) p.2 := by
      simpa using ((hasDerivAt_id' p.2).ofReal_comp).const_mul (Complex.I * (γ : ℂ))
    exact (((Complex.hasDerivAt_exp _).scomp p.2 hid).const_mul
      (Real.tanh (p.1 / 2) : ℂ)).congr_deriv (by push_cast; simp only [smul_eq_mul]; ring)
  have hnorm_w : ‖coneDiscMap γ p‖ ^ 2 = Real.tanh (p.1 / 2) ^ 2 := by
    rw [coneDiscMap_apply, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc_ne : Real.cosh (p.1 / 2) ≠ 0 := (Real.cosh_pos (p.1 / 2)).ne'
  have hcosh_sub : 1 - Real.tanh (p.1 / 2) ^ 2 = (Real.cosh (p.1 / 2) ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hhyp := Real.cosh_sq_sub_sinh_sq (p.1 / 2); field_simp [hc_ne]; linarith
  have hsinh2 : Real.sinh p.1 = 2 * Real.sinh (p.1 / 2) * Real.cosh (p.1 / 2) := by
    simpa [two_mul] using Real.sinh_two_mul (p.1 / 2)
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [discPullbackMetric_00, discPullbackMetric_01, discPullbackMetric_10,
      discPullbackMetric_11, hrho, hphi, hnorm_w, hcosh_sub, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, standardConeMetricGφφ_def, hsinh2] <;>
    rw [mul_conj_add_I_unit _ _ _ _ e he]
  · field_simp [hc_ne]; ring
  · ring
  · ring
  · rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_ne]; ring

/-- Uniformisation map $z_\ell(\rho_0, \varphi_0) = e^{\ell \varphi_0}
\frac{e^{\rho_0} + i}{e^{\rho_0} - i}$ from polar coordinates to the upper half-plane (eq.
(2.39)). -/
noncomputable def funnelUHPMap (ℓ : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp (ℓ * p.2) : ℂ) * (((Real.exp p.1 : ℂ) + Complex.I) / ((Real.exp p.1 : ℂ) - Complex.I))

theorem funnelUHPMap_def (ℓ : ℝ) (p : ℝ × ℝ) :
    funnelUHPMap ℓ p = (Real.exp (ℓ * p.2) : ℂ) *
      (((Real.exp p.1 : ℂ) + Complex.I) / ((Real.exp p.1 : ℂ) - Complex.I)) := by rfl
@[simp] theorem funnelUHPMap_apply (ℓ : ℝ) (p : ℝ × ℝ) :
    funnelUHPMap ℓ p = (Real.exp (ℓ * p.2) : ℂ) *
      (((Real.exp p.1 : ℂ) + Complex.I) / ((Real.exp p.1 : ℂ) - Complex.I)) := by rfl

/-- Explicit real-imaginary decomposition
$z_\ell(\rho_0, \varphi_0) = e^{\ell \varphi_0}(\tanh \rho_0 + i / \cosh \rho_0)$. -/
theorem funnelUHPMap_eq (ℓ : ℝ) (p : ℝ × ℝ) :
    funnelUHPMap ℓ p = (Real.exp (ℓ * p.2) : ℂ) *
      ((Real.tanh p.1 : ℂ) + Complex.I * (((Real.cosh p.1)⁻¹ : ℝ) : ℂ)) := by
  let e : ℝ := Real.exp p.1
  have he : e ≠ 0 := Real.exp_ne_zero p.1
  have hden : ((e : ℂ) - Complex.I) ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  have hre : Real.tanh p.1 = (e - e⁻¹) / (e + e⁻¹) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    change (e - e⁻¹) / 2 / ((e + e⁻¹) / 2) = _; field_simp [he]
  have him : (Real.cosh p.1)⁻¹ = 2 / (e + e⁻¹) := by
    rw [Real.cosh_eq, Real.exp_neg]; change ((e + e⁻¹) / 2)⁻¹ = _; field_simp [he]
  have hpos : (e + e⁻¹ : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < e + e⁻¹).ne'
  have hpos2 : ((e : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast (by positivity : 0 < e ^ 2 + 1).ne'
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast he
  rw [funnelUHPMap_apply]; congr 1
  change ((e : ℂ) + Complex.I) / ((e : ℂ) - Complex.I) = _
  rw [hre, him, div_eq_iff hden]; push_cast; field_simp [hec, hpos, hpos2]
  ring_nf; simp only [Complex.I_sq]; ring

/-- `funnelUHPMap ℓ p` takes values in the open upper half-plane $0 < \mathrm{Im}(z_\ell)$. -/
theorem funnelUHPMap_im_pos (ℓ : ℝ) (p : ℝ × ℝ) : 0 < (funnelUHPMap ℓ p).im := by
  rw [funnelUHPMap_eq, ofReal_mul_add_I_im]
  exact mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.cosh_pos _))

/-- Angular monodromy $z_\ell(\rho_0, \varphi_0 + 2\pi) = e^{2\pi \ell} z_\ell(\rho_0, \varphi_0)$
(eq. (2.39)). -/
theorem funnelUHPMap_add_two_pi (ℓ : ℝ) (p : ℝ × ℝ) :
    funnelUHPMap ℓ (p.1, p.2 + 2 * Real.pi) =
      (Real.exp (2 * Real.pi * ℓ) : ℂ) * funnelUHPMap ℓ p := by
  simp only [funnelUHPMap_apply]
  rw [show ℓ * (p.2 + 2 * Real.pi) = 2 * Real.pi * ℓ + ℓ * p.2 by ring, Real.exp_add]
  push_cast; ring

/-- The pullback of the Poincaré upper half-plane metric along `funnelUHPMap ℓ` equals the
standard funnel metric $d\rho_0^2 + \ell^2 \cosh^2 \rho_0\, d\varphi_0^2$ (eq. (2.39)). -/
theorem uhpPullbackMetric_funnelUHPMap (ℓ : ℝ) (p : ℝ × ℝ) :
    uhpPullbackMetric (funnelUHPMap ℓ) p = !![1, 0; 0, standardFunnelMetricGφφ ℓ p.1] := by
  have hfun : funnelUHPMap ℓ = fun q ↦ (Real.exp (ℓ * q.2) : ℂ) *
      ((Real.tanh q.1 : ℂ) + Complex.I * (((Real.cosh q.1)⁻¹ : ℝ) : ℂ)) :=
    funext (funnelUHPMap_eq ℓ)
  have hc_ne : Real.cosh p.1 ≠ 0 := (Real.cosh_pos p.1).ne'
  let r : ℝ := Real.exp (ℓ * p.2)
  have he_ne : r ≠ 0 := Real.exp_ne_zero _
  have hrho : partialRho (funnelUHPMap ℓ) p =
      ((r / Real.cosh p.1 ^ 2 : ℝ) : ℂ) +
        Complex.I * ((-(r * Real.sinh p.1 / Real.cosh p.1 ^ 2) : ℝ) : ℂ) := by
    rw [hfun]; refine hasDerivAt_rho ?_
    have h1 : HasDerivAt (fun ρ : ℝ ↦ (Real.tanh ρ : ℂ)) ((1 / Real.cosh p.1 ^ 2 : ℝ) : ℂ) p.1 :=
      (Real.hasDerivAt_tanh p.1).ofReal_comp
    have h2 : HasDerivAt (fun ρ : ℝ ↦ Complex.I * (((Real.cosh ρ)⁻¹ : ℝ) : ℂ))
        (Complex.I * ((-Real.sinh p.1 / Real.cosh p.1 ^ 2 : ℝ) : ℂ)) p.1 :=
      ((Real.hasDerivAt_cosh p.1).fun_inv hc_ne).ofReal_comp.const_mul Complex.I
    refine ((h1.fun_add h2).const_mul (r : ℂ)).congr_deriv ?_; push_cast; ring
  have hphi : partialPhi (funnelUHPMap ℓ) p =
      ((ℓ * r * Real.tanh p.1 : ℝ) : ℂ) + Complex.I * ((ℓ * r / Real.cosh p.1 : ℝ) : ℂ) := by
    rw [hfun]; refine hasDerivAt_phi ?_
    have hexp : HasDerivAt (fun φ : ℝ ↦ Real.exp (ℓ * φ)) (ℓ * r) p.2 :=
      (((hasDerivAt_id' p.2).const_mul ℓ).exp).congr_deriv (by ring)
    refine (hexp.ofReal_comp.mul_const
      ((Real.tanh p.1 : ℂ) + Complex.I * (((Real.cosh p.1)⁻¹ : ℝ) : ℂ))).congr_deriv ?_
    push_cast; ring
  have him : (funnelUHPMap ℓ p).im = r / Real.cosh p.1 := by
    rw [funnelUHPMap_eq, ofReal_mul_add_I_im]; ring
  have hhyp := Real.cosh_sq_sub_sinh_sq p.1
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [uhpPullbackMetric_00, uhpPullbackMetric_01, uhpPullbackMetric_10,
      uhpPullbackMetric_11, hrho, hphi, him, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, standardFunnelMetricGφφ_def] <;>
    rw [mul_conj_re_of_add_I]
  · field_simp [hc_ne, he_ne]; nlinarith [hhyp]
  · rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_ne, he_ne]; ring
  · rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_ne, he_ne]; ring
  · rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_ne, he_ne]; nlinarith [hhyp]

/-- Uniformisation map $z_0(\rho_0, \varphi_0) = \frac{1}{2\pi}(\varphi_0 + i e^{-\rho_0})$
from polar coordinates to the upper half-plane (eq. (2.40)). -/
noncomputable def cuspUHPMap (p : ℝ × ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((p.2 : ℂ) + Complex.I * (Real.exp (-p.1) : ℂ))

theorem cuspUHPMap_def (p : ℝ × ℝ) :
    cuspUHPMap p =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((p.2 : ℂ) + Complex.I * (Real.exp (-p.1) : ℂ)) := by rfl
@[simp] theorem cuspUHPMap_apply (p : ℝ × ℝ) :
    cuspUHPMap p =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((p.2 : ℂ) + Complex.I * (Real.exp (-p.1) : ℂ)) := by rfl

/-- `cuspUHPMap p` takes values in the open upper half-plane $0 < \mathrm{Im}(z_0)$. -/
theorem cuspUHPMap_im_pos (p : ℝ × ℝ) : 0 < (cuspUHPMap p).im := by
  rw [cuspUHPMap_apply, ofReal_mul_add_I_im]
  exact mul_pos (inv_pos.mpr Real.two_pi_pos) (Real.exp_pos _)

/-- Angular monodromy $z_0(\rho_0, \varphi_0 + 2\pi) = z_0(\rho_0, \varphi_0) + 1$
(eq. (2.40)). -/
theorem cuspUHPMap_add_two_pi (p : ℝ × ℝ) :
    cuspUHPMap (p.1, p.2 + 2 * Real.pi) = cuspUHPMap p + 1 := by
  simp only [cuspUHPMap_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]; ring

/-- The pullback of the Poincaré upper half-plane metric along `cuspUHPMap` equals the standard
cusp metric $d\rho_0^2 + e^{2\rho_0}\, d\varphi_0^2$ (eq. (2.40)). -/
theorem uhpPullbackMetric_cuspUHPMap (p : ℝ × ℝ) :
    uhpPullbackMetric cuspUHPMap p = !![1, 0; 0, standardCuspMetricGφφ p.1] := by
  let k : ℝ := (2 * Real.pi)⁻¹
  let e : ℝ := Real.exp (-p.1)
  have hk : k ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have he : e ≠ 0 := Real.exp_ne_zero _
  have hrho : partialRho cuspUHPMap p = ((0 : ℝ) : ℂ) + Complex.I * ((-(k * e) : ℝ) : ℂ) := by
    refine hasDerivAt_rho ?_; simp only [cuspUHPMap_apply]
    have hexp : HasDerivAt (fun ρ : ℝ ↦ Real.exp (-ρ)) (-e) p.1 :=
      (hasDerivAt_id' p.1).fun_neg.exp.congr_deriv (by ring)
    refine (((hexp.ofReal_comp.const_mul Complex.I).const_add (p.2 : ℂ)).const_mul
      (k : ℂ)).congr_deriv ?_
    push_cast; ring
  have hphi : partialPhi cuspUHPMap p = ((k : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
    refine hasDerivAt_phi ?_; simp only [cuspUHPMap_apply]
    refine ((((hasDerivAt_id' p.2).ofReal_comp).add_const (Complex.I * (e : ℂ))).const_mul
      (k : ℂ)).congr_deriv ?_
    push_cast; ring
  have him : (cuspUHPMap p).im = k * e := by rw [cuspUHPMap_apply, ofReal_mul_add_I_im]
  have he2 : e ^ 2 = (Real.exp (2 * p.1))⁻¹ := by
    dsimp [e]; rw [Real.exp_neg, inv_pow, ← Real.exp_nat_mul]; ring_nf
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [uhpPullbackMetric_00, uhpPullbackMetric_01, uhpPullbackMetric_10,
      uhpPullbackMetric_11, hrho, hphi, him, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, standardCuspMetricGφφ_def] <;>
    rw [mul_conj_re_of_add_I]
  · field_simp [hk, he]; ring
  · ring
  · ring
  · rw [mul_pow, he2]; field_simp [hk, Real.exp_ne_zero _]; ring

end Papers.arxiv_2410_01302
