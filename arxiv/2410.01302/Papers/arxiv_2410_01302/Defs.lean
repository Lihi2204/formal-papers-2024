module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HillMonodromy
public import PaperLib.Dynamics.Circle.VirasoroCoadjoint
public import PaperLib.LinearAlgebra.Matrix.SpecialLinearConjugacy
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Core Definitions for $\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry, and Virasoro

Shared definitions for the formalization of Blau and Youmans (`arXiv:2410.01302v1`) under
standard Lean axioms: coordinate 1-forms, $\mathfrak{sl}(2,\mathbb{R})$ Cartan and
Fefferman–Graham connections, curvature and torsion, holonomies, Fefferman–Graham cylinder
metrics, Killing and Barnich–Troessaert gauge generators, Hill gauge fields, upper half-plane and
Poincaré disc uniformisation maps, and $\mathbb{RP}^1$-valued prepotentials.

## Main declarations

- `OneForm`, `ConnForm`, `cartanConn`, `torsion1`, `torsion2`, `spinCurv`, `coframeMetric`,
  `coframeRot`, `fgScaleMat`, `fgVielbein1`, `fgVielbein2`, `fgSpinConn`, `fgConn`, `a0Conn`,
  `fgMetricGφφ` (`fgMetricGφφ_def`), `fgMetricTensor`, `holonomyA0`, `holonomyRho`,
  `standardConeMetricGφφ_def`, `standardFunnelMetricGφφ_def`, `standardCuspMetricGφφ_def`.
- `CylVecField`, `metricLieDeriv`, `virasoroInf`, `virasoroAct`, `fgKillVec`, `fgKillBTBracket`,
  `fgGaugeGen`, `fgGaugeBTBracket`, `coframeRotAngle`, `so2InfMat`.
- `hillGaugeField`, `uniformisationMap`, `uhpReflection`, `cayleyToDisc`,
  `discUniformisationMap`, `hillPrepotentialReal`, `hillPrepotentialProj`, `fgBulkGaugeRel`.

## Source correspondence

- `main.tex` §2.1–2.2 (`sub:cartan`, `sec:holonomy1`), §2.4–2.5 (`sub:diffbc`, `sec:Fred`),
  §3.1–3.6 (`sec:Hill_and_gauge_theory`–`sec:gbulk`), §4.2 (`sec:degenerate_monodromy_geometry`),
  and Appendix A.1–A.5 (`app:vir`).

## Formalization notes

See `Papers/arxiv_2410_01302/README.md` (`## Formalization Notes`). None in the shared core
definitions themselves.
-/

public section

open Filter Function Matrix Set
open scoped ContDiff MatrixGroups Matrix.Norms.Operator UpperHalfPlane

namespace Papers.arxiv_2410_01302

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

@[simp] private lemma mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := rfl
@[simp] private lemma mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := rfl
@[simp] private lemma mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := rfl
@[simp] private lemma mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := rfl

/-! ### 1. Coordinate Partial Derivatives, 1-Forms, and Connections on `ℝ × ℝ` -/

/-- Partial derivative along the radial FG coordinate $\rho$ at $(\rho, \varphi) \in \mathbb{R}^2$.
-/
noncomputable def partialRho {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  deriv (fun ρ ↦ f (ρ, p.2)) p.1

/-- Partial derivative along the angular FG coordinate $\varphi$ at
$(\rho, \varphi) \in \mathbb{R}^2$. -/
noncomputable def partialPhi {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  deriv (fun φ ↦ f (p.1, φ)) p.2

lemma partialRho_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × ℝ → V) (p : ℝ × ℝ) :
    partialRho f p = deriv (fun ρ ↦ f (ρ, p.2)) p.1 := by rfl

lemma partialPhi_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ℝ × ℝ → V) (p : ℝ × ℝ) :
    partialPhi f p = deriv (fun φ ↦ f (p.1, φ)) p.2 := by rfl

/-- Real-valued differential 1-form $\alpha_\rho\, d\rho + \alpha_\varphi\, d\varphi$ on the
$(\rho, \varphi)$ cylinder cover $\mathbb{R}^2$. -/
@[ext] structure OneForm where
  /-- Component multiplying $d\rho$. -/
  rhoPart : ℝ × ℝ → ℝ
  /-- Component multiplying $d\varphi$. -/
  phiPart : ℝ × ℝ → ℝ

namespace OneForm

instance instZero : Zero OneForm where
  zero := ⟨0, 0⟩

instance instAdd : Add OneForm where
  add α β := ⟨α.rhoPart + β.rhoPart, α.phiPart + β.phiPart⟩

instance instNeg : Neg OneForm where
  neg α := ⟨-α.rhoPart, -α.phiPart⟩

instance instSub : Sub OneForm where
  sub α β := ⟨α.rhoPart - β.rhoPart, α.phiPart - β.phiPart⟩

instance instSMul : SMul ℝ OneForm where
  smul c α := ⟨c • α.rhoPart, c • α.phiPart⟩

@[simp, grind =] theorem zero_rhoPart : (0 : OneForm).rhoPart = 0 := by rfl
@[simp, grind =] theorem zero_phiPart : (0 : OneForm).phiPart = 0 := by rfl
@[simp, grind =] theorem add_rhoPart (α β : OneForm) :
    (α + β).rhoPart = α.rhoPart + β.rhoPart := by rfl
@[simp, grind =] theorem add_phiPart (α β : OneForm) :
    (α + β).phiPart = α.phiPart + β.phiPart := by rfl
@[simp, grind =] theorem neg_rhoPart (α : OneForm) : (-α).rhoPart = -α.rhoPart := by rfl
@[simp, grind =] theorem neg_phiPart (α : OneForm) : (-α).phiPart = -α.phiPart := by rfl
@[simp, grind =] theorem sub_rhoPart (α β : OneForm) :
    (α - β).rhoPart = α.rhoPart - β.rhoPart := by rfl
@[simp, grind =] theorem sub_phiPart (α β : OneForm) :
    (α - β).phiPart = α.phiPart - β.phiPart := by rfl
@[simp, grind =] theorem smul_rhoPart (c : ℝ) (α : OneForm) :
    (c • α).rhoPart = c • α.rhoPart := by rfl
@[simp, grind =] theorem smul_phiPart (c : ℝ) (α : OneForm) :
    (c • α).phiPart = c • α.phiPart := by rfl

/-- Exact 1-form $df = (\partial_\rho f)\,d\rho + (\partial_\varphi f)\,d\varphi$ of a scalar
function $f : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def exact (f : ℝ × ℝ → ℝ) : OneForm where
  rhoPart := partialRho f
  phiPart := partialPhi f

@[simp, grind =] theorem exact_rhoPart (f : ℝ × ℝ → ℝ) : (exact f).rhoPart = partialRho f := by rfl
@[simp, grind =] theorem exact_phiPart (f : ℝ × ℝ → ℝ) : (exact f).phiPart = partialPhi f := by rfl

/-- Coefficient of $d\rho \wedge d\varphi$ in the exterior derivative $d\alpha$. -/
noncomputable def extDeriv2 (α : OneForm) (p : ℝ × ℝ) : ℝ :=
  partialRho α.phiPart p - partialPhi α.rhoPart p

theorem extDeriv2_def (α : OneForm) (p : ℝ × ℝ) :
    α.extDeriv2 p = partialRho α.phiPart p - partialPhi α.rhoPart p := by rfl

/-- Coefficient of $d\rho \wedge d\varphi$ in the wedge product $\alpha \wedge \beta$. -/
def wedge2 (α β : OneForm) (p : ℝ × ℝ) : ℝ :=
  α.rhoPart p * β.phiPart p - α.phiPart p * β.rhoPart p

theorem wedge2_def (α β : OneForm) (p : ℝ × ℝ) :
    α.wedge2 β p = α.rhoPart p * β.phiPart p - α.phiPart p * β.rhoPart p := by rfl

end OneForm

/-- Matrix-valued 1-form $A = A_\rho\, d\rho + A_\varphi\, d\varphi$ on $\mathbb{R}^2$. -/
@[ext] structure ConnForm where
  /-- Matrix coefficient of $d\rho$. -/
  rhoPart : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ
  /-- Matrix coefficient of $d\varphi$. -/
  phiPart : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ

namespace ConnForm

instance instZero : Zero ConnForm where
  zero := ⟨0, 0⟩

instance instAdd : Add ConnForm where
  add A B := ⟨A.rhoPart + B.rhoPart, A.phiPart + B.phiPart⟩

instance instNeg : Neg ConnForm where
  neg A := ⟨-A.rhoPart, -A.phiPart⟩

instance instSub : Sub ConnForm where
  sub A B := ⟨A.rhoPart - B.rhoPart, A.phiPart - B.phiPart⟩

instance instSMul : SMul ℝ ConnForm where
  smul c A := ⟨c • A.rhoPart, c • A.phiPart⟩

@[simp, grind =] theorem zero_rhoPart : (0 : ConnForm).rhoPart = 0 := by rfl
@[simp, grind =] theorem zero_phiPart : (0 : ConnForm).phiPart = 0 := by rfl
@[simp, grind =] theorem add_rhoPart (A B : ConnForm) :
    (A + B).rhoPart = A.rhoPart + B.rhoPart := by rfl
@[simp, grind =] theorem add_phiPart (A B : ConnForm) :
    (A + B).phiPart = A.phiPart + B.phiPart := by rfl
@[simp, grind =] theorem neg_rhoPart (A : ConnForm) : (-A).rhoPart = -A.rhoPart := by rfl
@[simp, grind =] theorem neg_phiPart (A : ConnForm) : (-A).phiPart = -A.phiPart := by rfl
@[simp, grind =] theorem sub_rhoPart (A B : ConnForm) :
    (A - B).rhoPart = A.rhoPart - B.rhoPart := by rfl
@[simp, grind =] theorem sub_phiPart (A B : ConnForm) :
    (A - B).phiPart = A.phiPart - B.phiPart := by rfl
@[simp, grind =] theorem smul_rhoPart (c : ℝ) (A : ConnForm) :
    (c • A).rhoPart = c • A.rhoPart := by rfl
@[simp, grind =] theorem smul_phiPart (c : ℝ) (A : ConnForm) :
    (c • A).phiPart = c • A.phiPart := by rfl

/-- Coefficient of $d\rho \wedge d\varphi$ in the curvature 2-form $F_A = dA + \frac12 [A, A]$. -/
noncomputable def curvature (A : ConnForm) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  partialRho A.phiPart p - partialPhi A.rhoPart p +
    (A.rhoPart p * A.phiPart p - A.phiPart p * A.rhoPart p)

theorem curvature_def (A : ConnForm) (p : ℝ × ℝ) :
    A.curvature p = partialRho A.phiPart p - partialPhi A.rhoPart p +
      (A.rhoPart p * A.phiPart p - A.phiPart p * A.rhoPart p) := by rfl

/-- Covariant exterior derivative $d_A X = dX + [A, X]$ of a matrix-valued field $X$. -/
noncomputable def covariantDeriv (A : ConnForm)
    (X : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ConnForm where
  rhoPart p := partialRho X p + (A.rhoPart p * X p - X p * A.rhoPart p)
  phiPart p := partialPhi X p + (A.phiPart p * X p - X p * A.phiPart p)

@[simp, grind =] theorem covariantDeriv_rhoPart (A : ConnForm)
    (X : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    (A.covariantDeriv X).rhoPart p =
      partialRho X p + (A.rhoPart p * X p - X p * A.rhoPart p) := by rfl

@[simp, grind =] theorem covariantDeriv_phiPart (A : ConnForm)
    (X : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    (A.covariantDeriv X).phiPart p =
      partialPhi X p + (A.phiPart p * X p - X p * A.phiPart p) := by rfl

/-- Gauge transformation $A^g = g^{-1} A g + g^{-1} dg$ for a map $g : \mathbb{R}^2 \to
\mathrm{SL}(2, \mathbb{R})$. -/
noncomputable def gaugeTransform (A : ConnForm) (g : ℝ × ℝ → SL(2, ℝ)) : ConnForm where
  rhoPart p := ((g p)⁻¹ : SL(2, ℝ)) * A.rhoPart p * (g p : Matrix (Fin 2) (Fin 2) ℝ) +
    ((g p)⁻¹ : SL(2, ℝ)) * partialRho (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)) p
  phiPart p := ((g p)⁻¹ : SL(2, ℝ)) * A.phiPart p * (g p : Matrix (Fin 2) (Fin 2) ℝ) +
    ((g p)⁻¹ : SL(2, ℝ)) * partialPhi (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)) p

@[simp, grind =] theorem gaugeTransform_rhoPart (A : ConnForm) (g : ℝ × ℝ → SL(2, ℝ))
    (p : ℝ × ℝ) :
    (A.gaugeTransform g).rhoPart p =
      ((g p)⁻¹ : SL(2, ℝ)) * A.rhoPart p * (g p : Matrix (Fin 2) (Fin 2) ℝ) +
      ((g p)⁻¹ : SL(2, ℝ)) * partialRho (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)) p := by rfl

@[simp, grind =] theorem gaugeTransform_phiPart (A : ConnForm) (g : ℝ × ℝ → SL(2, ℝ))
    (p : ℝ × ℝ) :
    (A.gaugeTransform g).phiPart p =
      ((g p)⁻¹ : SL(2, ℝ)) * A.phiPart p * (g p : Matrix (Fin 2) (Fin 2) ℝ) +
      ((g p)⁻¹ : SL(2, ℝ)) * partialPhi (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)) p := by rfl

/-- Pure-gauge Maurer–Cartan connection $g^{-1} dg$ of $g : \mathbb{R}^2 \to
\mathrm{SL}(2, \mathbb{R})$. -/
noncomputable def pureGauge (g : ℝ × ℝ → SL(2, ℝ)) : ConnForm where
  rhoPart p := ((g p)⁻¹ : SL(2, ℝ)) * partialRho (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)) p
  phiPart p := ((g p)⁻¹ : SL(2, ℝ)) * partialPhi (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)) p

@[simp, grind =] theorem pureGauge_rhoPart (g : ℝ × ℝ → SL(2, ℝ)) (p : ℝ × ℝ) :
    (pureGauge g).rhoPart p =
      ((g p)⁻¹ : SL(2, ℝ)) * partialRho (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)) p := by rfl

@[simp, grind =] theorem pureGauge_phiPart (g : ℝ × ℝ → SL(2, ℝ)) (p : ℝ × ℝ) :
    (pureGauge g).phiPart p =
      ((g p)⁻¹ : SL(2, ℝ)) * partialPhi (fun q ↦ (g q : Matrix (Fin 2) (Fin 2) ℝ)) p := by rfl

end ConnForm

/-! ### 2. Cartan Connection, Torsion, Fefferman–Graham Gauge, and Holonomies -/

/-- $\mathfrak{sl}(2, \mathbb{R})$ Cartan connection
$A = \frac{1}{2} \begin{pmatrix} e^1 & e^2 + \omega \\ e^2 - \omega & -e^1 \end{pmatrix}$
associated with coframe 1-forms $(e^1, e^2)$ and spin connection $\omega$. -/
noncomputable def cartanConn (e1 e2 spin : OneForm) : ConnForm where
  rhoPart p := (1 / 2 : ℝ) • mat2 (e1.rhoPart p) (e2.rhoPart p + spin.rhoPart p)
    (e2.rhoPart p - spin.rhoPart p) (-e1.rhoPart p)
  phiPart p := (1 / 2 : ℝ) • mat2 (e1.phiPart p) (e2.phiPart p + spin.phiPart p)
    (e2.phiPart p - spin.phiPart p) (-e1.phiPart p)

@[simp] theorem cartanConn_rhoPart_00 (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    (cartanConn e1 e2 spin).rhoPart p 0 0 = (1 / 2 : ℝ) * e1.rhoPart p := by rfl
@[simp] theorem cartanConn_rhoPart_01 (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    (cartanConn e1 e2 spin).rhoPart p 0 1 =
      (1 / 2 : ℝ) * (e2.rhoPart p + spin.rhoPart p) := by rfl
@[simp] theorem cartanConn_rhoPart_10 (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    (cartanConn e1 e2 spin).rhoPart p 1 0 =
      (1 / 2 : ℝ) * (e2.rhoPart p - spin.rhoPart p) := by rfl
@[simp] theorem cartanConn_rhoPart_11 (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    (cartanConn e1 e2 spin).rhoPart p 1 1 = (1 / 2 : ℝ) * (-e1.rhoPart p) := by rfl

@[simp] theorem cartanConn_phiPart_00 (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    (cartanConn e1 e2 spin).phiPart p 0 0 = (1 / 2 : ℝ) * e1.phiPart p := by rfl
@[simp] theorem cartanConn_phiPart_01 (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    (cartanConn e1 e2 spin).phiPart p 0 1 =
      (1 / 2 : ℝ) * (e2.phiPart p + spin.phiPart p) := by rfl
@[simp] theorem cartanConn_phiPart_10 (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    (cartanConn e1 e2 spin).phiPart p 1 0 =
      (1 / 2 : ℝ) * (e2.phiPart p - spin.phiPart p) := by rfl
@[simp] theorem cartanConn_phiPart_11 (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    (cartanConn e1 e2 spin).phiPart p 1 1 = (1 / 2 : ℝ) * (-e1.phiPart p) := by rfl

/-- First torsion component $T^1_{\rho\varphi} = (de^1 + \omega \wedge e^2)_{\rho\varphi}$. -/
noncomputable def torsion1 (e1 e2 spin : OneForm) (p : ℝ × ℝ) : ℝ :=
  e1.extDeriv2 p + spin.wedge2 e2 p

/-- Second torsion component $T^2_{\rho\varphi} = (de^2 - \omega \wedge e^1)_{\rho\varphi}$. -/
noncomputable def torsion2 (e1 e2 spin : OneForm) (p : ℝ × ℝ) : ℝ :=
  e2.extDeriv2 p - spin.wedge2 e1 p

/-- Constant-curvature component $(d\omega + e^1 \wedge e^2)_{\rho\varphi}$. -/
noncomputable def spinCurv (e1 e2 spin : OneForm) (p : ℝ × ℝ) : ℝ :=
  spin.extDeriv2 p + e1.wedge2 e2 p

theorem torsion1_def (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    torsion1 e1 e2 spin p = e1.extDeriv2 p + spin.wedge2 e2 p := by rfl

theorem torsion2_def (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    torsion2 e1 e2 spin p = e2.extDeriv2 p - spin.wedge2 e1 p := by rfl

theorem spinCurv_def (e1 e2 spin : OneForm) (p : ℝ × ℝ) :
    spinCurv e1 e2 spin p = spin.extDeriv2 p + e1.wedge2 e2 p := by rfl

/-- Metric tensor $g_{\mu\nu} = e^1_\mu e^1_\nu + e^2_\mu e^2_\nu$ induced by $(e^1, e^2)$. -/
def coframeMetric (e1 e2 : OneForm) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (e1.rhoPart p ^ 2 + e2.rhoPart p ^ 2)
    (e1.rhoPart p * e1.phiPart p + e2.rhoPart p * e2.phiPart p)
    (e1.phiPart p * e1.rhoPart p + e2.phiPart p * e2.rhoPart p)
    (e1.phiPart p ^ 2 + e2.phiPart p ^ 2)

@[simp] theorem coframeMetric_00 (e1 e2 : OneForm) (p : ℝ × ℝ) :
    coframeMetric e1 e2 p 0 0 = e1.rhoPart p ^ 2 + e2.rhoPart p ^ 2 := by rfl
@[simp] theorem coframeMetric_01 (e1 e2 : OneForm) (p : ℝ × ℝ) :
    coframeMetric e1 e2 p 0 1 =
      e1.rhoPart p * e1.phiPart p + e2.rhoPart p * e2.phiPart p := by rfl
@[simp] theorem coframeMetric_10 (e1 e2 : OneForm) (p : ℝ × ℝ) :
    coframeMetric e1 e2 p 1 0 =
      e1.phiPart p * e1.rhoPart p + e2.phiPart p * e2.rhoPart p := by rfl
@[simp] theorem coframeMetric_11 (e1 e2 : OneForm) (p : ℝ × ℝ) :
    coframeMetric e1 e2 p 1 1 = e1.phiPart p ^ 2 + e2.phiPart p ^ 2 := by rfl

/-- $\mathrm{SO}(2) \subset \mathrm{SL}(2, \mathbb{R})$ local coframe rotation matrix
$g(\Lambda) = \mathrm{rotation}(\Lambda/2)$ from eq. (2.3). -/
noncomputable def coframeRot (Λ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.rotation (Λ p / 2)

theorem coframeRot_def (Λ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coframeRot Λ p = Matrix.SpecialLinearGroup.rotation (Λ p / 2) := by rfl

/-- Radial scaling element $s(\rho) = \mathrm{diag}(e^{\rho/2}, e^{-\rho/2}) \in
\mathrm{SL}(2, \mathbb{R})$ from eq. (2.17). -/
noncomputable def fgScaleMat (ρ : ℝ) : SL(2, ℝ) :=
  ⟨mat2 (Real.exp (ρ / 2)) 0 0 (Real.exp (-(ρ / 2))), by
    rw [Matrix.det_fin_two]; simp [← Real.exp_add]⟩

@[simp] theorem fgScaleMat_00 (ρ : ℝ) : fgScaleMat ρ 0 0 = Real.exp (ρ / 2) := by rfl
@[simp] theorem fgScaleMat_01 (ρ : ℝ) : fgScaleMat ρ 0 1 = 0 := by rfl
@[simp] theorem fgScaleMat_10 (ρ : ℝ) : fgScaleMat ρ 1 0 = 0 := by rfl
@[simp] theorem fgScaleMat_11 (ρ : ℝ) : fgScaleMat ρ 1 1 = Real.exp (-(ρ / 2)) := by rfl

@[simp] theorem fgScaleMat_zero : fgScaleMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem fgScaleMat_add (ρ₁ ρ₂ : ℝ) :
    fgScaleMat (ρ₁ + ρ₂) = fgScaleMat ρ₁ * fgScaleMat ρ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, add_div, Real.exp_add, neg_add_rev, add_comm]

theorem fgScaleMat_inv (ρ : ℝ) : (fgScaleMat ρ)⁻¹ = fgScaleMat (-ρ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← fgScaleMat_add, add_neg_cancel, fgScaleMat_zero]

/-- Radial FG coframe 1-form $e^1 = d\rho$. -/
def fgVielbein1 : OneForm where
  rhoPart _ := 1
  phiPart _ := 0

@[simp] theorem fgVielbein1_rhoPart (p : ℝ × ℝ) : fgVielbein1.rhoPart p = 1 := by rfl
@[simp] theorem fgVielbein1_phiPart (p : ℝ × ℝ) : fgVielbein1.phiPart p = 0 := by rfl

/-- General FG angular coframe 1-form
$e^2 = (u(\varphi) e^\rho - L(\varphi) e^{-\rho}) d\varphi$. -/
noncomputable def fgGeneralVielbein2 (u L : ℝ → ℝ) : OneForm where
  rhoPart _ := 0
  phiPart p := u p.2 * Real.exp p.1 - L p.2 * Real.exp (-p.1)

/-- General FG spin connection $\omega = -(u(\varphi) e^\rho + L(\varphi) e^{-\rho}) d\varphi$. -/
noncomputable def fgGeneralSpinConn (u L : ℝ → ℝ) : OneForm where
  rhoPart _ := 0
  phiPart p := -(u p.2 * Real.exp p.1 + L p.2 * Real.exp (-p.1))

@[simp] theorem fgGeneralVielbein2_rhoPart (u L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgGeneralVielbein2 u L).rhoPart p = 0 := by rfl
@[simp] theorem fgGeneralVielbein2_phiPart (u L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgGeneralVielbein2 u L).phiPart p =
      u p.2 * Real.exp p.1 - L p.2 * Real.exp (-p.1) := by rfl
@[simp] theorem fgGeneralSpinConn_rhoPart (u L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgGeneralSpinConn u L).rhoPart p = 0 := by rfl
@[simp] theorem fgGeneralSpinConn_phiPart (u L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgGeneralSpinConn u L).phiPart p =
      -(u p.2 * Real.exp p.1 + L p.2 * Real.exp (-p.1)) := by rfl

/-- Angular FG coframe 1-form $e^2 = (e^\rho - L(\varphi) e^{-\rho}) d\varphi$ (with $u = 1$). -/
noncomputable def fgVielbein2 (L : ℝ → ℝ) : OneForm := fgGeneralVielbein2 (fun _ ↦ 1) L

/-- FG spin connection $\omega = -(e^\rho + L(\varphi) e^{-\rho}) d\varphi$ (with $u = 1$). -/
noncomputable def fgSpinConn (L : ℝ → ℝ) : OneForm := fgGeneralSpinConn (fun _ ↦ 1) L

@[simp] theorem fgVielbein2_rhoPart (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgVielbein2 L).rhoPart p = 0 := by rfl
@[simp] theorem fgVielbein2_phiPart (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgVielbein2 L).phiPart p = Real.exp p.1 - L p.2 * Real.exp (-p.1) := by
  simp [fgVielbein2]
@[simp] theorem fgSpinConn_rhoPart (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgSpinConn L).rhoPart p = 0 := by rfl
@[simp] theorem fgSpinConn_phiPart (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgSpinConn L).phiPart p = -(Real.exp p.1 + L p.2 * Real.exp (-p.1)) := by
  simp [fgSpinConn]

/-- Flat Fefferman–Graham $\mathfrak{sl}(2, \mathbb{R})$ connection
$A(L) = \begin{pmatrix} d\rho / 2 & -L(\varphi)e^{-\rho}d\varphi \\
e^\rho d\varphi & -d\rho / 2 \end{pmatrix}$. -/
noncomputable def fgConn (L : ℝ → ℝ) : ConnForm where
  rhoPart _ := mat2 (1 / 2) 0 0 (-1 / 2)
  phiPart p := mat2 0 (-L p.2 * Real.exp (-p.1)) (Real.exp p.1) 0

@[simp] theorem fgConn_rhoPart_00 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).rhoPart p 0 0 = 1 / 2 := by rfl
@[simp] theorem fgConn_rhoPart_01 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).rhoPart p 0 1 = 0 := by rfl
@[simp] theorem fgConn_rhoPart_10 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).rhoPart p 1 0 = 0 := by rfl
@[simp] theorem fgConn_rhoPart_11 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).rhoPart p 1 1 = -1 / 2 := by rfl

@[simp] theorem fgConn_phiPart_00 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).phiPart p 0 0 = 0 := by rfl
@[simp] theorem fgConn_phiPart_01 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).phiPart p 0 1 = -L p.2 * Real.exp (-p.1) := by rfl
@[simp] theorem fgConn_phiPart_10 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).phiPart p 1 0 = Real.exp p.1 := by rfl
@[simp] theorem fgConn_phiPart_11 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgConn L).phiPart p 1 1 = 0 := by rfl

/-- Reduced $\rho$-independent connection $A_0(L) = \begin{pmatrix} 0 & -L(\varphi) \\
1 & 0 \end{pmatrix} d\varphi$. -/
def a0Conn (L : ℝ → ℝ) : ConnForm where
  rhoPart _ := 0
  phiPart p := mat2 0 (-L p.2) 1 0

@[simp] theorem a0Conn_rhoPart (L : ℝ → ℝ) (p : ℝ × ℝ) : (a0Conn L).rhoPart p = 0 := by rfl
@[simp] theorem a0Conn_phiPart_00 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (a0Conn L).phiPart p 0 0 = 0 := by rfl
@[simp] theorem a0Conn_phiPart_01 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (a0Conn L).phiPart p 0 1 = -L p.2 := by rfl
@[simp] theorem a0Conn_phiPart_10 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (a0Conn L).phiPart p 1 0 = 1 := by rfl
@[simp] theorem a0Conn_phiPart_11 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    (a0Conn L).phiPart p 1 1 = 0 := by rfl

/-- Metric component $g_{\varphi\varphi}(\rho, \varphi) = (e^\rho - L(\varphi)e^{-\rho})^2$ in
the Fefferman–Graham gauge (eq. (2.13)). -/
noncomputable def fgMetricGφφ (L : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  (Real.exp ρ - L φ * Real.exp (-ρ)) ^ 2

theorem fgMetricGφφ_def (L : ℝ → ℝ) (ρ φ : ℝ) :
    fgMetricGφφ L ρ φ = (Real.exp ρ - L φ * Real.exp (-ρ)) ^ 2 := by rfl

/-- Fefferman–Graham metric tensor $ds^2(L) = d\rho^2 + g_{\varphi\varphi}(\rho, \varphi)\,
d\varphi^2$. -/
noncomputable def fgMetricTensor (L : ℝ → ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 1 0 0 (fgMetricGφφ L p.1 p.2)

@[simp] theorem fgMetricTensor_00 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    fgMetricTensor L p 0 0 = 1 := by rfl
@[simp] theorem fgMetricTensor_01 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    fgMetricTensor L p 0 1 = 0 := by rfl
@[simp] theorem fgMetricTensor_10 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    fgMetricTensor L p 1 0 = 0 := by rfl
@[simp] theorem fgMetricTensor_11 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    fgMetricTensor L p 1 1 = fgMetricGφφ L p.1 p.2 := by rfl

/-- Holonomy $\mathrm{Hol}(A_0(L)) \in \mathrm{SL}(2, \mathbb{R})$ around $S^1 = [0, 2\pi]$
(eq. (2.19)). -/
noncomputable def holonomyA0 (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) : SL(2, ℝ) :=
  (ODE.canonicalHillBasis L hL).monodromyMatrix (2 * Real.pi)

/-- Constant-$\rho$ holonomy $\mathrm{Hol}_\rho(A(L)) = s(\rho)^{-1} \mathrm{Hol}(A_0(L))
s(\rho) \in \mathrm{SL}(2, \mathbb{R})$ (eq. (2.19)). -/
noncomputable def holonomyRho (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (ρ : ℝ) : SL(2, ℝ) :=
  (fgScaleMat ρ)⁻¹ * holonomyA0 L hL * fgScaleMat ρ

theorem holonomyA0_def (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) :
    holonomyA0 L hL = (ODE.canonicalHillBasis L hL).monodromyMatrix (2 * Real.pi) := by rfl

theorem holonomyRho_def (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (ρ : ℝ) :
    holonomyRho L hL ρ = (fgScaleMat ρ)⁻¹ * holonomyA0 L hL * fgScaleMat ρ := by rfl

/-- Angular component $c^2 \sinh^2 \rho_0$ of the shifted disc/cone metric (eqs. (2.29), (2.31)). -/
noncomputable def standardConeMetricGφφ (c ρ₀ : ℝ) : ℝ :=
  c ^ 2 * Real.sinh ρ₀ ^ 2

/-- Angular component $\ell^2 \cosh^2 \rho_0$ of the shifted funnel/cylinder metric (eq. (2.33)). -/
noncomputable def standardFunnelMetricGφφ (ℓ ρ₀ : ℝ) : ℝ :=
  ℓ ^ 2 * Real.cosh ρ₀ ^ 2

/-- Angular component $e^{2\rho_0}$ of the standard cusp metric (eq. (2.34)). -/
noncomputable def standardCuspMetricGφφ (ρ₀ : ℝ) : ℝ :=
  Real.exp (2 * ρ₀)

theorem standardConeMetricGφφ_def (c ρ₀ : ℝ) :
    standardConeMetricGφφ c ρ₀ = c ^ 2 * Real.sinh ρ₀ ^ 2 := by rfl

theorem standardFunnelMetricGφφ_def (ℓ ρ₀ : ℝ) :
    standardFunnelMetricGφφ ℓ ρ₀ = ℓ ^ 2 * Real.cosh ρ₀ ^ 2 := by rfl

theorem standardCuspMetricGφφ_def (ρ₀ : ℝ) :
    standardCuspMetricGφφ ρ₀ = Real.exp (2 * ρ₀) := by rfl

/-! ### 3. Cylinder Vector Fields, Lie Derivatives, Virasoro Generators, and BT Brackets -/

/-- Smooth vector field $\xi = \xi^\rho \partial_\rho + \xi^\varphi \partial_\varphi$ on
the $(\rho, \varphi)$ cylinder cover $\mathbb{R}^2$. -/
@[ext] structure CylVecField where
  /-- Component multiplying $\partial_\rho$. -/
  rhoPart : ℝ × ℝ → ℝ
  /-- Component multiplying $\partial_\varphi$. -/
  phiPart : ℝ × ℝ → ℝ

namespace CylVecField

instance instZero : Zero CylVecField where
  zero := ⟨0, 0⟩

instance instAdd : Add CylVecField where
  add ξ η := ⟨ξ.rhoPart + η.rhoPart, ξ.phiPart + η.phiPart⟩

instance instNeg : Neg CylVecField where
  neg ξ := ⟨-ξ.rhoPart, -ξ.phiPart⟩

instance instSub : Sub CylVecField where
  sub ξ η := ⟨ξ.rhoPart - η.rhoPart, ξ.phiPart - η.phiPart⟩

instance instSMul : SMul ℝ CylVecField where
  smul c ξ := ⟨c • ξ.rhoPart, c • ξ.phiPart⟩

@[simp, grind =] theorem zero_rhoPart : (0 : CylVecField).rhoPart = 0 := by rfl
@[simp, grind =] theorem zero_phiPart : (0 : CylVecField).phiPart = 0 := by rfl
@[simp, grind =] theorem add_rhoPart (ξ η : CylVecField) :
    (ξ + η).rhoPart = ξ.rhoPart + η.rhoPart := by rfl
@[simp, grind =] theorem add_phiPart (ξ η : CylVecField) :
    (ξ + η).phiPart = ξ.phiPart + η.phiPart := by rfl
@[simp, grind =] theorem neg_rhoPart (ξ : CylVecField) : (-ξ).rhoPart = -ξ.rhoPart := by rfl
@[simp, grind =] theorem neg_phiPart (ξ : CylVecField) : (-ξ).phiPart = -ξ.phiPart := by rfl
@[simp, grind =] theorem sub_rhoPart (ξ η : CylVecField) :
    (ξ - η).rhoPart = ξ.rhoPart - η.rhoPart := by rfl
@[simp, grind =] theorem sub_phiPart (ξ η : CylVecField) :
    (ξ - η).phiPart = ξ.phiPart - η.phiPart := by rfl
@[simp, grind =] theorem smul_rhoPart (c : ℝ) (ξ : CylVecField) :
    (c • ξ).rhoPart = c • ξ.rhoPart := by rfl
@[simp, grind =] theorem smul_phiPart (c : ℝ) (ξ : CylVecField) :
    (c • ξ).phiPart = c • ξ.phiPart := by rfl

/-- Coordinate Lie bracket $[\xi, \eta]$ of vector fields on $\mathbb{R}^2$. -/
noncomputable def lieBracket (ξ η : CylVecField) : CylVecField where
  rhoPart p := ξ.rhoPart p * partialRho η.rhoPart p + ξ.phiPart p * partialPhi η.rhoPart p -
    (η.rhoPart p * partialRho ξ.rhoPart p + η.phiPart p * partialPhi ξ.rhoPart p)
  phiPart p := ξ.rhoPart p * partialRho η.phiPart p + ξ.phiPart p * partialPhi η.phiPart p -
    (η.rhoPart p * partialRho ξ.phiPart p + η.phiPart p * partialPhi ξ.phiPart p)

@[simp, grind =] theorem lieBracket_rhoPart (ξ η : CylVecField) (p : ℝ × ℝ) :
    (lieBracket ξ η).rhoPart p =
      ξ.rhoPart p * partialRho η.rhoPart p + ξ.phiPart p * partialPhi η.rhoPart p -
      (η.rhoPart p * partialRho ξ.rhoPart p + η.phiPart p * partialPhi ξ.rhoPart p) := by rfl

@[simp, grind =] theorem lieBracket_phiPart (ξ η : CylVecField) (p : ℝ × ℝ) :
    (lieBracket ξ η).phiPart p =
      ξ.rhoPart p * partialRho η.phiPart p + ξ.phiPart p * partialPhi η.phiPart p -
      (η.rhoPart p * partialRho ξ.phiPart p + η.phiPart p * partialPhi ξ.phiPart p) := by rfl

/-- Interior contraction $\iota_\xi A = \xi^\rho A_\rho + \xi^\varphi A_\varphi$ of a vector
field with a matrix-valued 1-form. -/
def interiorConn (ξ : CylVecField) (A : ConnForm) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ξ.rhoPart p • A.rhoPart p + ξ.phiPart p • A.phiPart p

theorem interiorConn_def (ξ : CylVecField) (A : ConnForm) (p : ℝ × ℝ) :
    ξ.interiorConn A p = ξ.rhoPart p • A.rhoPart p + ξ.phiPart p • A.phiPart p := by rfl

/-- Coordinate Lie derivative $\mathcal{L}_\xi A$ of a matrix-valued 1-form $A$. -/
noncomputable def lieDerivConn (ξ : CylVecField) (A : ConnForm) : ConnForm where
  rhoPart p := ξ.rhoPart p • partialRho A.rhoPart p + ξ.phiPart p • partialPhi A.rhoPart p +
    (partialRho ξ.rhoPart p • A.rhoPart p + partialRho ξ.phiPart p • A.phiPart p)
  phiPart p := ξ.rhoPart p • partialRho A.phiPart p + ξ.phiPart p • partialPhi A.phiPart p +
    (partialPhi ξ.rhoPart p • A.rhoPart p + partialPhi ξ.phiPart p • A.phiPart p)

@[simp, grind =] theorem lieDerivConn_rhoPart (ξ : CylVecField) (A : ConnForm) (p : ℝ × ℝ) :
    (ξ.lieDerivConn A).rhoPart p =
      ξ.rhoPart p • partialRho A.rhoPart p + ξ.phiPart p • partialPhi A.rhoPart p +
      (partialRho ξ.rhoPart p • A.rhoPart p + partialRho ξ.phiPart p • A.phiPart p) := by rfl

@[simp, grind =] theorem lieDerivConn_phiPart (ξ : CylVecField) (A : ConnForm) (p : ℝ × ℝ) :
    (ξ.lieDerivConn A).phiPart p =
      ξ.rhoPart p • partialRho A.phiPart p + ξ.phiPart p • partialPhi A.phiPart p +
      (partialPhi ξ.rhoPart p • A.rhoPart p + partialPhi ξ.phiPart p • A.phiPart p) := by rfl

end CylVecField

private noncomputable def coordPart (f : ℝ × ℝ → ℝ) (i : Fin 2) (p : ℝ × ℝ) : ℝ :=
  match i with | 0 => partialRho f p | 1 => partialPhi f p

private def vecComp (ξ : CylVecField) (i : Fin 2) (p : ℝ × ℝ) : ℝ :=
  match i with | 0 => ξ.rhoPart p | 1 => ξ.phiPart p

/-- Lie derivative $(\mathcal{L}_\xi g)_{\mu\nu}$ of a 2-tensor $g_{\mu\nu}$ along $\xi$. -/
noncomputable def metricLieDeriv (ξ : CylVecField)
    (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    ξ.rhoPart p * partialRho (fun q ↦ g q i j) p +
      ξ.phiPart p * partialPhi (fun q ↦ g q i j) p +
      ∑ k : Fin 2, (coordPart (vecComp ξ k) i p * g p k j +
        coordPart (vecComp ξ k) j p * g p i k)

@[simp] theorem metricLieDeriv_00 (ξ : CylVecField)
    (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    metricLieDeriv ξ g p 0 0 =
      ξ.rhoPart p * partialRho (fun q ↦ g q 0 0) p +
        ξ.phiPart p * partialPhi (fun q ↦ g q 0 0) p +
        2 * (partialRho ξ.rhoPart p * g p 0 0) +
        partialRho ξ.phiPart p * (g p 1 0 + g p 0 1) := by
  have h0 : vecComp ξ 0 = ξ.rhoPart := rfl
  have h1 : vecComp ξ 1 = ξ.phiPart := rfl
  dsimp [metricLieDeriv]; rw [Fin.sum_univ_two]; rw [h0, h1]; simp only [coordPart]; ring

@[simp] theorem metricLieDeriv_01 (ξ : CylVecField)
    (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    metricLieDeriv ξ g p 0 1 =
      ξ.rhoPart p * partialRho (fun q ↦ g q 0 1) p +
        ξ.phiPart p * partialPhi (fun q ↦ g q 0 1) p +
        (partialRho ξ.rhoPart p * g p 0 1 + partialPhi ξ.rhoPart p * g p 0 0) +
        (partialRho ξ.phiPart p * g p 1 1 + partialPhi ξ.phiPart p * g p 0 1) := by
  have h0 : vecComp ξ 0 = ξ.rhoPart := rfl
  have h1 : vecComp ξ 1 = ξ.phiPart := rfl
  dsimp [metricLieDeriv]; rw [Fin.sum_univ_two]; rw [h0, h1]; simp only [coordPart]; ring

@[simp] theorem metricLieDeriv_10 (ξ : CylVecField)
    (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    metricLieDeriv ξ g p 1 0 =
      ξ.rhoPart p * partialRho (fun q ↦ g q 1 0) p +
        ξ.phiPart p * partialPhi (fun q ↦ g q 1 0) p +
        (partialPhi ξ.rhoPart p * g p 0 0 + partialRho ξ.rhoPart p * g p 1 0) +
        (partialPhi ξ.phiPart p * g p 1 0 + partialRho ξ.phiPart p * g p 1 1) := by
  have h0 : vecComp ξ 0 = ξ.rhoPart := rfl
  have h1 : vecComp ξ 1 = ξ.phiPart := rfl
  dsimp [metricLieDeriv]; rw [Fin.sum_univ_two]; rw [h0, h1]; simp only [coordPart]; ring

@[simp] theorem metricLieDeriv_11 (ξ : CylVecField)
    (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    metricLieDeriv ξ g p 1 1 =
      ξ.rhoPart p * partialRho (fun q ↦ g q 1 1) p +
        ξ.phiPart p * partialPhi (fun q ↦ g q 1 1) p +
        2 * (partialPhi ξ.phiPart p * g p 1 1) +
        partialPhi ξ.rhoPart p * (g p 0 1 + g p 1 0) := by
  have h0 : vecComp ξ 0 = ξ.rhoPart := rfl
  have h1 : vecComp ξ 1 = ξ.phiPart := rfl
  dsimp [metricLieDeriv]; rw [Fin.sum_univ_two]; rw [h0, h1]; simp only [coordPart]; ring

/-- Infinitesimal Virasoro coadjoint action at $t = 6$ ($c = 1/2$):
$\delta_v L = 2 v' L + v L' + \frac12 v'''$ (eqs. (2.38), (A.2)). -/
noncomputable def virasoroInf (v L : ℝ → ℝ) (φ : ℝ) : ℝ :=
  Dynamics.virasoroInfCoadjoint (1 / 2) v L φ

theorem virasoroInf_def (v L : ℝ → ℝ) :
    virasoroInf v L = Dynamics.virasoroInfCoadjoint (1 / 2) v L := by rfl

@[simp, grind =] theorem virasoroInf_apply (v L : ℝ → ℝ) (φ : ℝ) :
    virasoroInf v L φ = 2 * deriv v φ * L φ + v φ * deriv L φ + (1 / 2 : ℝ) * iteratedDeriv 3 v φ :=
  Dynamics.virasoroInfCoadjoint_apply (1 / 2) v L φ

/-- Finite Virasoro coadjoint action at $t = 6$ ($c = 1/2$):
$L^f(\varphi) = f'(\varphi)^2 L(f(\varphi)) + \frac12 \mathrm{Sch}(f)(\varphi)$ (eq. (A.3)). -/
noncomputable def virasoroAct (f : Dynamics.CircleDiffLift (2 * Real.pi)) (L : ℝ → ℝ)
    (φ : ℝ) : ℝ :=
  Dynamics.virasoroCoadjointAction (1 / 2) f L φ

theorem virasoroAct_def (f : Dynamics.CircleDiffLift (2 * Real.pi)) (L : ℝ → ℝ) :
    virasoroAct f L = Dynamics.virasoroCoadjointAction (1 / 2) f L := by rfl

@[simp, grind =] theorem virasoroAct_apply (f : Dynamics.CircleDiffLift (2 * Real.pi))
    (L : ℝ → ℝ) (φ : ℝ) :
    virasoroAct f L φ = deriv f φ ^ 2 * L (f φ) + (1 / 2 : ℝ) * Dynamics.schwarzian f φ :=
  Dynamics.virasoroCoadjointAction_apply (1 / 2) f L φ

/-- Residual asymptotic FG Killing/diffeomorphism extension vector field
$\xi_v(L) = -v'\,\partial_\rho + (v - \frac{v''}{2(e^{2\rho} - L)})\partial_\varphi$
(eq. (2.37)). -/
noncomputable def fgKillVec (L v : ℝ → ℝ) : CylVecField where
  rhoPart p := -deriv v p.2
  phiPart p := v p.2 - iteratedDeriv 2 v p.2 / (2 * (Real.exp (2 * p.1) - L p.2))

@[simp] theorem fgKillVec_rhoPart (L v : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgKillVec L v).rhoPart p = -deriv v p.2 := by rfl

@[simp] theorem fgKillVec_phiPart (L v : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgKillVec L v).phiPart p =
      v p.2 - iteratedDeriv 2 v p.2 / (2 * (Real.exp (2 * p.1) - L p.2)) := by rfl

/-- Metric-dependence variation $\delta_{\xi_v(L)} \xi_w(L)$ of $\xi_w(L)$ (eq. (2.44)). -/
noncomputable def fgKillVecVariation (L v w : ℝ → ℝ) : CylVecField where
  rhoPart _ := 0
  phiPart p := -(iteratedDeriv 2 w p.2 * virasoroInf v L p.2) /
    (2 * (Real.exp (2 * p.1) - L p.2) ^ 2)

@[simp] theorem fgKillVecVariation_rhoPart (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgKillVecVariation L v w).rhoPart p = 0 := by rfl

@[simp] theorem fgKillVecVariation_phiPart (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    (fgKillVecVariation L v w).phiPart p =
      -(iteratedDeriv 2 w p.2 * virasoroInf v L p.2) /
        (2 * (Real.exp (2 * p.1) - L p.2) ^ 2) := by rfl

/-- Barnich–Troessaert bracket $[\![\xi_v(L), \xi_w(L)]\!]$ (eq. (2.43)). -/
noncomputable def fgKillBTBracket (L v w : ℝ → ℝ) : CylVecField :=
  CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w) -
    fgKillVecVariation L v w + fgKillVecVariation L w v

theorem fgKillBTBracket_def (L v w : ℝ → ℝ) :
    fgKillBTBracket L v w = CylVecField.lieBracket (fgKillVec L v) (fgKillVec L w) -
      fgKillVecVariation L v w + fgKillVecVariation L w v := by rfl

/-- Residual FG gauge generator
$X_v(L) = \begin{pmatrix} -v'/2 & -\frac{1}{2} e^{-\rho}(v'' + 2Lv) \\
v e^\rho & v'/2 \end{pmatrix}$ (eq. (2.46)). -/
noncomputable def fgGaugeGen (L v : ℝ → ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (-(deriv v p.2) / 2)
    (-(1 / 2 : ℝ) * Real.exp (-p.1) * (iteratedDeriv 2 v p.2 + 2 * L p.2 * v p.2))
    (v p.2 * Real.exp p.1) (deriv v p.2 / 2)

@[simp] theorem fgGaugeGen_00 (L v : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeGen L v p 0 0 = -(deriv v p.2) / 2 := by rfl
@[simp] theorem fgGaugeGen_01 (L v : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeGen L v p 0 1 =
      -(1 / 2 : ℝ) * Real.exp (-p.1) * (iteratedDeriv 2 v p.2 + 2 * L p.2 * v p.2) := by rfl
@[simp] theorem fgGaugeGen_10 (L v : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeGen L v p 1 0 = v p.2 * Real.exp p.1 := by rfl
@[simp] theorem fgGaugeGen_11 (L v : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeGen L v p 1 1 = deriv v p.2 / 2 := by rfl

/-- Connection-dependence variation $\delta_{X_v(L)} X_w(L)$ (eq. (2.49)). -/
noncomputable def fgGaugeGenVariation (L v w : ℝ → ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 0 (-(Real.exp (-p.1)) * w p.2 * virasoroInf v L p.2) 0 0

@[simp] theorem fgGaugeGenVariation_00 (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeGenVariation L v w p 0 0 = 0 := by rfl
@[simp] theorem fgGaugeGenVariation_01 (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeGenVariation L v w p 0 1 = -(Real.exp (-p.1)) * w p.2 * virasoroInf v L p.2 := by rfl
@[simp] theorem fgGaugeGenVariation_10 (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeGenVariation L v w p 1 0 = 0 := by rfl
@[simp] theorem fgGaugeGenVariation_11 (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeGenVariation L v w p 1 1 = 0 := by rfl

/-- Barnich–Troessaert bracket $[\![X_v(L), X_w(L)]\!]$ of gauge generators (eq. (2.48)). -/
noncomputable def fgGaugeBTBracket (L v w : ℝ → ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (fgGaugeGen L v p * fgGaugeGen L w p - fgGaugeGen L w p * fgGaugeGen L v p) -
    fgGaugeGenVariation L v w p + fgGaugeGenVariation L w v p

theorem fgGaugeBTBracket_def (L v w : ℝ → ℝ) (p : ℝ × ℝ) :
    fgGaugeBTBracket L v w p =
      (fgGaugeGen L v p * fgGaugeGen L w p - fgGaugeGen L w p * fgGaugeGen L v p) -
        fgGaugeGenVariation L v w p + fgGaugeGenVariation L w v p := by rfl

/-- Infinitesimal coframe $\mathrm{SO}(2)$ rotation angle
$\theta_v(\rho, \varphi) = \frac{v''(\varphi)}{2(e^\rho - L(\varphi)e^{-\rho})}$ (eq. (2.52)). -/
noncomputable def coframeRotAngle (L v : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 v p.2 / (2 * (Real.exp p.1 - L p.2 * Real.exp (-p.1)))

theorem coframeRotAngle_def (L v : ℝ → ℝ) (p : ℝ × ℝ) :
    coframeRotAngle L v p =
      iteratedDeriv 2 v p.2 / (2 * (Real.exp p.1 - L p.2 * Real.exp (-p.1))) := by rfl

/-- Infinitesimal $\mathfrak{so}(2)$ generator $\begin{pmatrix} 0 & -\theta \\
\theta & 0 \end{pmatrix}$ (eq. (2.52)). -/
def so2InfMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := mat2 0 (-θ) θ 0

@[simp] theorem so2InfMat_00 (θ : ℝ) : so2InfMat θ 0 0 = 0 := by rfl
@[simp] theorem so2InfMat_01 (θ : ℝ) : so2InfMat θ 0 1 = -θ := by rfl
@[simp] theorem so2InfMat_10 (θ : ℝ) : so2InfMat θ 1 0 = θ := by rfl
@[simp] theorem so2InfMat_11 (θ : ℝ) : so2InfMat θ 1 1 = 0 := by rfl

/-! ### 4. Hill Gauge Field, Uniformisation Maps, Cayley Transform, and Prepotentials -/

/-- $\mathrm{SL}(2, \mathbb{R})$-valued bulk gauge field $g_\Psi(\rho, \varphi) = W_\Psi(\varphi)
s(\rho)$ (eqs. (3.14)–(3.16)). -/
noncomputable def hillGaugeField {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) : SL(2, ℝ) :=
  ODE.wronskianMatrix Ψ p.2 * fgScaleMat p.1

theorem hillGaugeField_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    hillGaugeField Ψ p = ODE.wronskianMatrix Ψ p.2 * fgScaleMat p.1 := by rfl

@[simp] theorem hillGaugeField_00 {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    hillGaugeField Ψ p 0 0 = Real.exp (p.1 / 2) * Ψ.ψ₁ p.2 := by
  simp [hillGaugeField, Matrix.mul_apply, mul_comm]

@[simp] theorem hillGaugeField_01 {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    hillGaugeField Ψ p 0 1 = Real.exp (-(p.1 / 2)) * deriv Ψ.ψ₁ p.2 := by
  simp [hillGaugeField, Matrix.mul_apply, mul_comm]

@[simp] theorem hillGaugeField_10 {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    hillGaugeField Ψ p 1 0 = Real.exp (p.1 / 2) * Ψ.ψ₂ p.2 := by
  simp [hillGaugeField, Matrix.mul_apply, mul_comm]

@[simp] theorem hillGaugeField_11 {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    hillGaugeField Ψ p 1 1 = Real.exp (-(p.1 / 2)) * deriv Ψ.ψ₂ p.2 := by
  simp [hillGaugeField, Matrix.mul_apply, mul_comm]

/-- Uniformisation map $z_L(\rho, \varphi) = g_\Psi(\rho, \varphi) \cdot i \in \mathbb{H}$
using the paper's fractional linear action $M \cdot z = \frac{c + dz}{a + bz}$ (eq. (3.29)). -/
noncomputable def uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    UpperHalfPlane :=
  Matrix.SpecialLinearGroup.swapConj (hillGaugeField Ψ p) • UpperHalfPlane.I

theorem uniformisationMap_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    uniformisationMap Ψ p =
      Matrix.SpecialLinearGroup.swapConj (hillGaugeField Ψ p) • UpperHalfPlane.I := by rfl

/-- Orientation-reversing reflection $P(z) = -\bar{z}$ on $\mathbb{H}$ (eq. (3.27)). -/
noncomputable def uhpReflection (z : UpperHalfPlane) : UpperHalfPlane := UpperHalfPlane.J • z

theorem uhpReflection_def (z : UpperHalfPlane) : uhpReflection z = UpperHalfPlane.J • z := by rfl

@[simp] theorem uhpReflection_re (z : UpperHalfPlane) :
    (uhpReflection z).re = -z.re := UpperHalfPlane.J_smul_re z

@[simp] theorem uhpReflection_im (z : UpperHalfPlane) :
    (uhpReflection z).im = z.im := UpperHalfPlane.J_smul_im z

/-- Paper Cayley transformation $C(z) = \frac{i - z}{i + z} \in \mathbb{D}$ (eq. (4.17)). -/
noncomputable def cayleyToDisc (z : UpperHalfPlane) : Complex.UnitDisc :=
  -UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I z

theorem cayleyToDisc_def (z : UpperHalfPlane) :
    cayleyToDisc z = -UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I z := by rfl

@[simp] theorem coe_cayleyToDisc (z : UpperHalfPlane) :
    (cayleyToDisc z : ℂ) = (Complex.I - z) / (Complex.I + z) := by
  simp [cayleyToDisc, UpperHalfPlane.discCoordinate_def]
  ring

/-- Poincaré disc uniformisation coordinate $w_L(\rho, \varphi) = C(z_L(\rho, \varphi)) \in
\mathbb{D}$ (eq. (4.18)). -/
noncomputable def discUniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    Complex.UnitDisc :=
  cayleyToDisc (uniformisationMap Ψ p)

theorem discUniformisationMap_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (p : ℝ × ℝ) :
    discUniformisationMap Ψ p = cayleyToDisc (uniformisationMap Ψ p) := by rfl

/-- Real-valued Hill prepotential $F_\Psi(\varphi) = \psi_2(\varphi) / \psi_1(\varphi)$ away
from zeros of $\psi_1$ (eqs. (3.4), (A.14)). -/
noncomputable def hillPrepotentialReal {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) : ℝ :=
  Ψ.ψ₂ φ / Ψ.ψ₁ φ

theorem hillPrepotentialReal_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    hillPrepotentialReal Ψ φ = Ψ.ψ₂ φ / Ψ.ψ₁ φ := by rfl

/-- Projective-line-valued Hill prepotential $F_\Psi : \mathbb{R} \to \mathbb{RP}^1 \simeq
\mathrm{OnePoint}\,\mathbb{R}$ (eq. (A.29)). -/
noncomputable def hillPrepotentialProj {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) : OnePoint ℝ :=
  if Ψ.ψ₁ φ = 0 then OnePoint.infty else ↑(Ψ.ψ₂ φ / Ψ.ψ₁ φ)

theorem hillPrepotentialProj_def {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    hillPrepotentialProj Ψ φ =
      if Ψ.ψ₁ φ = 0 then OnePoint.infty else ↑(Ψ.ψ₂ φ / Ψ.ψ₁ φ) := by rfl

/-- Gauge transformation $h_{L_0 L_1}(\rho, \varphi) = g_{\Psi_0}(\rho, \varphi)^{-1}
g_{\Psi_1}(\rho, \varphi)$ relating $A(L_0)$ and $A(L_1)$ (eqs. (3.55), (5.16)). -/
noncomputable def fgBulkGaugeRel {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) (p : ℝ × ℝ) : SL(2, ℝ) :=
  (hillGaugeField Ψ₀ p)⁻¹ * hillGaugeField Ψ₁ p

theorem fgBulkGaugeRel_def {L₀ L₁ : ℝ → ℝ} (Ψ₀ : ODE.HillBasis L₀)
    (Ψ₁ : ODE.HillBasis L₁) (p : ℝ × ℝ) :
    fgBulkGaugeRel Ψ₀ Ψ₁ p = (hillGaugeField Ψ₀ p)⁻¹ * hillGaugeField Ψ₁ p := by rfl

end Papers.arxiv_2410_01302
