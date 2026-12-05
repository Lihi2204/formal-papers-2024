module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Rachid Assel, Mouez Dimassi,
   "Spectral analysis and best decay rate of the wave propagator on the tadpole graph",
   arXiv:2404.18295 (v1), https://arxiv.org/abs/2404.18295. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Papers.arxiv_2404_18295.CharMatrix
public import Papers.arxiv_2404_18295.WeylSequence
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-! # Point Spectrum $\sigma_p(\mathcal{A}_\alpha)$, Eigenfunctions, and Simplicity
Sec. 3.3 (`main.tex` L589–739) of `arXiv:2404.18295v1`:
- Explicit eigenfunctions `(3.4)` on $\Sigma_p$ and `(3.6)–(3.7)` on $\Sigma_{p,\alpha}$.
- Theorem 3.5 (`\label{th1}`): $\sigma_p(\mathcal{A}_\alpha) = \Sigma_p \cup \Sigma_{p,\alpha}$ and
  $i\mathbb{R} \cup \sigma_p(\mathcal{A}_\alpha) \subset \sigma(\mathcal{A}_\alpha)$ for
  $\alpha \ge 0$.
- Geometric simplicity on $\Sigma_p \cup \Sigma_{p,\alpha}$ and absence of higher Jordan chains
  on $\Sigma_{p,\alpha}$ via the explicit biorthogonal adjoint eigenfunction of
  $\mathcal{A}_\alpha^* = -\mathcal{A}_{-\alpha}$.
Uses standard Lean axioms. Source discrepancies: None. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped InnerProductSpace Distributions Topology

/-! ### 1. $H^1(R_2)$ `HasDerivAt` Constructors and Complex Trig/Exp Derivatives -/

private theorem hasDerivAt_ofReal' (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const (1 : ℂ)

private theorem hasDerivAt_cexp_mul' (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (w * s)) (w * Complex.exp (w * t)) t :=
  ((Complex.hasDerivAt_exp (w * t)).comp t ((hasDerivAt_ofReal' t).const_mul w)).congr_deriv
    (by ring)

private theorem hasDerivAt_csin_mul (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.sin (w * s)) (w * Complex.cos (w * t)) t := by
  have h := (Complex.hasDerivAt_sin (w * t)).scomp t ((hasDerivAt_ofReal' t).const_mul w)
  simpa [Function.comp_def] using h

private theorem hasDerivAt_ccos_mul (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.cos (w * s)) (-(w * Complex.sin (w * t))) t := by
  have h := (Complex.hasDerivAt_cos (w * t)).scomp t ((hasDerivAt_ofReal' t).const_mul w)
  simpa [Function.comp_def] using h

private theorem h1r2_contRep_zero {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (0 : H1R2 L).contRep x = 0 :=
  ((0 : H1R2 L).contRep_unique hL continuousOn_const
    (by rw [EdgeHm.val_zero]; exact Lp.coeFn_zero ℂ 2 _) hx).symm

private theorem memLp_continuous_Ioo {L : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo 0 L)) := by
  have : Fact (volume (Ioo (0 : ℝ) L) < ⊤) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ hC _ (Ioo_subset_Icc_self hx))

private def h1r2OfHasDerivAt {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) : H1R2 L :=
  DotH1R2.toH1R2 hL (DotH1R2.ofHasDerivAt hf hd hf')

private theorem h1r2OfHasDerivAt_contRep {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (h1r2OfHasDerivAt hL hf hd hf').contRep x = f x := by
  rw [h1r2OfHasDerivAt, DotH1R2.toH1R2_contRep]
  exact DotH1R2.ofHasDerivAt_contRep hL hf hd hf' hx

private theorem h1r2OfHasDerivAt_traceZero {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    (h1r2OfHasDerivAt hL hf hd hf').traceZero = f 0 := by
  rw [H1R2.traceZero_eq_contRep_zero]
  exact h1r2OfHasDerivAt_contRep hL hf hd hf' (left_mem_Icc.2 hL.le)

private theorem h1r2OfHasDerivAt_traceL {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    (h1r2OfHasDerivAt hL hf hd hf').traceL = f L := by
  rw [H1R2.traceL_eq_contRep_L]
  exact h1r2OfHasDerivAt_contRep hL hf hd hf' (right_mem_Icc.2 hL.le)

private theorem h1r2OfHasDerivAt_deriv {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    H1R2.derivL L (h1r2OfHasDerivAt hL hf hd hf') = hf'.toLp f' := by
  rw [H1R2.derivL_apply, h1r2OfHasDerivAt, DotH1R2.toH1R2_deriv, DotH1R2.ofHasDerivAt_deriv]

private theorem h1r2OfHasDerivAt_coeFn_val {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    ((H1R2.valL L (h1r2OfHasDerivAt hL hf hd hf') : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      f := by
  rw [H1R2.valL_apply]
  refine ((h1r2OfHasDerivAt hL hf hd hf').ae_eq_contRep hL).trans ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
  exact h1r2OfHasDerivAt_contRep hL hf hd hf' (Ioo_subset_Icc_self hx)

private theorem h1r1_t0_zero' : (0 : H1R1).traceZero = 0 := by
  change DotH1R1.traceZero (H1R1.toDotH1 0) = 0; rw [map_zero, map_zero]
private theorem h1r1_t0_add' (a b : H1R1) : (a + b).traceZero = a.traceZero + b.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r1_t0_sub' (a b : H1R1) : (a - b).traceZero = a.traceZero - b.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (a - b)) = _; rw [map_sub, map_sub]; rfl
private theorem h1r1_t0_smul' (c : ℂ) (a : H1R1) : (c • a).traceZero = c * a.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (c • a)) = _; rw [map_smul, map_smul]; rfl
private theorem h1r2_t0_add' {L : ℝ} (a b : H1R2 L) :
    (a + b).traceZero = a.traceZero + b.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r2_t0_sub' {L : ℝ} (a b : H1R2 L) :
    (a - b).traceZero = a.traceZero - b.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (a - b)) = _; rw [map_sub, map_sub]; rfl
private theorem h1r2_tL_add' {L : ℝ} (a b : H1R2 L) :
    (a + b).traceL = a.traceL + b.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r2_tL_sub' {L : ℝ} (a b : H1R2 L) :
    (a - b).traceL = a.traceL - b.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (a - b)) = _; rw [map_sub, map_sub]; rfl

private theorem h1r2_contRep_add {L : ℝ} (hL : 0 < L) (a b : H1R2 L) {x : ℝ}
    (hx : x ∈ Icc 0 L) : (a + b).contRep x = a.contRep x + b.contRep x := by
  refine ((a + b).contRep_unique hL ((a.continuousOn_contRep hL).add (b.continuousOn_contRep hL))
    ?_ hx).symm
  rw [EdgeHm.val_add]
  exact (Lp.coeFn_add (E := ℂ) (p := 2) a.val b.val).trans
    ((a.ae_eq_contRep hL).add (b.ae_eq_contRep hL))

private theorem h1r2_contRep_sub {L : ℝ} (hL : 0 < L) (a b : H1R2 L) {x : ℝ}
    (hx : x ∈ Icc 0 L) : (a - b).contRep x = a.contRep x - b.contRep x := by
  refine ((a - b).contRep_unique hL ((a.continuousOn_contRep hL).sub (b.continuousOn_contRep hL))
    ?_ hx).symm
  rw [EdgeHm.val_sub]
  exact (Lp.coeFn_sub (E := ℂ) (p := 2) a.val b.val).trans
    ((a.ae_eq_contRep hL).sub (b.ae_eq_contRep hL))

private theorem h1r2_contRep_smul {L : ℝ} (hL : 0 < L) (c : ℂ) (a : H1R2 L) {x : ℝ}
    (hx : x ∈ Icc 0 L) : (c • a).contRep x = c * a.contRep x := by
  refine ((c • a).contRep_unique hL ((a.continuousOn_contRep hL).const_smul c) ?_ hx).symm
  rw [EdgeHm.val_smul]
  exact (Lp.coeFn_smul (E := ℂ) (p := 2) c a.val).trans ((a.ae_eq_contRep hL).const_smul c)

private theorem toL2L_edge1' {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge1 = H1R1.valL x.edge1 :=
  (H1Graph.toL2L_edge1 x).trans (H1R1.valL_apply x.edge1).symm
private theorem toL2L_edge2' {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge2 = H1R2.valL L x.edge2 :=
  (H1Graph.toL2L_edge2 x).trans (H1R2.valL_apply x.edge2).symm
private theorem derivL2L_edge1' {L : ℝ} (x : H1Graph L) :
    (H1Graph.derivL2L L x).edge1 = H1R1.derivL x.edge1 :=
  (H1Graph.derivL2L_edge1 x).trans (H1R1.derivL_apply x.edge1).symm
private theorem derivL2L_edge2' {L : ℝ} (x : H1Graph L) :
    (H1Graph.derivL2L L x).edge2 = H1R2.derivL L x.edge2 :=
  (H1Graph.derivL2L_edge2 x).trans (H1R2.derivL_apply x.edge2).symm

/-! ### 2. Explicit Embedded Eigenvectors on $\Sigma_p$ `(3.4)` -/

/-- Embedded eigenfunction profile $u_{2,n}(x) = \sin\!\left(\frac{2\pi n}{L} x\right)$
from `(3.4)` (`\label{U10}`). -/
def eigenvectorSigmaPFun (L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.sin (((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * x)

private theorem sigmaP_sin_L {L : ℝ} (hL : 0 < L) (n : ℤ) :
    Complex.sin (((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * L) = 0 := by
  have hkL : ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * L = ((2 * n : ℤ) : ℂ) * Real.pi := by
    push_cast; field_simp [hL.ne']
  rw [hkL, Complex.sin_int_mul_pi]

private theorem sigmaP_cos_L {L : ℝ} (hL : 0 < L) (n : ℤ) :
    Complex.cos (((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * L) = 1 := by
  have hkL : ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * L = (n : ℂ) * (2 * Real.pi) := by
    push_cast; field_simp [hL.ne']
  rw [hkL, Complex.cos_int_mul_two_pi]

private def sigmaPU2 (L : ℝ) (hL : 0 < L) (n : ℤ) : H1R2 L :=
  h1r2OfHasDerivAt hL
    (Continuous.continuousOn (by fun_prop))
    (fun x _ ↦ hasDerivAt_csin_mul ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) x)
    (memLp_continuous_Ioo (by fun_prop))

private theorem sigmaPU2_contRep {L : ℝ} (hL : 0 < L) (n : ℤ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    (sigmaPU2 L hL n).contRep x = eigenvectorSigmaPFun L n x :=
  h1r2OfHasDerivAt_contRep hL _ _ _ hx

private theorem sigmaPU2_traceZero {L : ℝ} (hL : 0 < L) (n : ℤ) :
    (sigmaPU2 L hL n).traceZero = 0 := by
  rw [sigmaPU2, h1r2OfHasDerivAt_traceZero]; simp

private theorem sigmaPU2_traceL {L : ℝ} (hL : 0 < L) (n : ℤ) :
    (sigmaPU2 L hL n).traceL = 0 := by
  rw [sigmaPU2, h1r2OfHasDerivAt_traceL]; exact sigmaP_sin_L hL n

private def sigmaPU2' (L : ℝ) (hL : 0 < L) (n : ℤ) : H1R2 L :=
  h1r2OfHasDerivAt hL
    (f' := fun x ↦ -(((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) ^ 2) *
      Complex.sin (((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * x))
    (Continuous.continuousOn (by fun_prop))
    (fun x _ ↦ ((hasDerivAt_ccos_mul ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) x).const_mul
      ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ)).congr_deriv (by ring))
    (memLp_continuous_Ioo (by fun_prop))

private theorem sigmaPU2_deriv_eq {L : ℝ} (hL : 0 < L) (n : ℤ) :
    (sigmaPU2 L hL n).deriv = (sigmaPU2' L hL n).val := by
  rw [← H1R2.derivL_apply, ← H1R2.valL_apply, sigmaPU2, h1r2OfHasDerivAt_deriv, sigmaPU2']
  exact Lp.ext <| (MemLp.coeFn_toLp _).trans (h1r2OfHasDerivAt_coeFn_val ..).symm

private theorem sigmaPU2'_traceZero {L : ℝ} (hL : 0 < L) (n : ℤ) :
    (sigmaPU2' L hL n).traceZero = ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) := by
  rw [sigmaPU2', h1r2OfHasDerivAt_traceZero]; simp

private theorem sigmaPU2'_traceL {L : ℝ} (hL : 0 < L) (n : ℤ) :
    (sigmaPU2' L hL n).traceL = ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) := by
  rw [sigmaPU2', h1r2OfHasDerivAt_traceL]; rw [sigmaP_cos_L hL n, mul_one]

private theorem sigmaPU2'_deriv_ae {L : ℝ} (hL : 0 < L) (n : ℤ) :
    ((H1R2.derivL L (sigmaPU2' L hL n) : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ zP L n * (zP L n * eigenvectorSigmaPFun L n x) := by
  rw [sigmaPU2', h1r2OfHasDerivAt_deriv]
  refine (MemLp.coeFn_toLp _).trans ?_
  filter_upwards with x
  rw [← mul_assoc, ← sq, zP_sq L n, eigenvectorSigmaPFun]

private def sigmaPUH (L : ℝ) (hL : 0 < L) (n : ℤ) : H1Graph L :=
  H1Graph.mk 0 (sigmaPU2 L hL n)
    (h1r1_t0_zero'.trans (sigmaPU2_traceZero hL n).symm)
    (h1r1_t0_zero'.trans (sigmaPU2_traceL hL n).symm)

private theorem sigmaPUH_edge1 (L : ℝ) (hL : 0 < L) (n : ℤ) :
    (sigmaPUH L hL n).edge1 = 0 := by
  unfold sigmaPUH; exact H1Graph.edge1_mk ..

private theorem sigmaPUH_edge2 (L : ℝ) (hL : 0 < L) (n : ℤ) :
    (sigmaPUH L hL n).edge2 = sigmaPU2 L hL n := by
  unfold sigmaPUH; exact H1Graph.edge2_mk ..

private theorem sigmaPUH_trace (L : ℝ) (hL : 0 < L) (n : ℤ) :
    (sigmaPUH L hL n).trace = 0 := by
  unfold sigmaPUH; rw [H1Graph.trace_mk, h1r1_t0_zero']

/-- Explicit embedded eigenvector $U_n = ((0, \sin(\frac{2\pi n}{L} x)),
z_n (0, \sin(\frac{2\pi n}{L} x))) \in \mathcal{D}(\mathcal{A}_\alpha)$ from `(3.4)`. -/
def eigenvectorSigmaP (α L : ℝ) [Fact (0 < L)] (n : ℤ) : (tadpoleOp α L).domain :=
  let hL : 0 < L := Fact.out
  let uH := sigmaPUH L hL n
  let u2' := sigmaPU2' L hL n
  let vH : H1Graph L := zP L n • uH
  have h1 : (0 : H1R1).val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge1 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge1, sigmaPUH_edge1,
      EdgeHm.deriv_zero, EdgeHm.val_zero]
  have h2 : u2'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge2 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge2, sigmaPUH_edge2]
    exact (sigmaPU2_deriv_eq hL n).symm
  have hTrans : TransmissionCond α (0 : H1R1) u2' vH := by
    rw [transmissionCond_iff, h1r1_t0_zero', sigmaPU2'_traceZero, sigmaPU2'_traceL]
    have hv : vH.trace = 0 := by
      dsimp only [vH, uH]; rw [H1Graph.trace_smul, sigmaPUH_trace, smul_zero]
    rw [hv, mul_zero]; ring
  ⟨EnergySpace.mk (H1Graph.toHatH1 L uH) (H1Graph.toL2L L vH),
    (mem_tadpoleOp_domain_iff).2 ⟨vH, 0, u2', rfl, h1, h2, hTrans⟩⟩

theorem eigenvectorSigmaP_coe (α L : ℝ) [Fact (0 < L)] (n : ℤ) :
    (eigenvectorSigmaP α L n : EnergySpace L) = (eigenvectorSigmaP 0 L n : EnergySpace L) := by
  dsimp only [eigenvectorSigmaP]

theorem eigenvectorSigmaP_ne_zero (α L : ℝ) [Fact (0 < L)] {n : ℤ} (hn : n ≠ 0) :
    (eigenvectorSigmaP α L n : EnergySpace L) ≠ 0 := by
  intro h0
  have hL : 0 < L := Fact.out
  have hsec := congrArg EnergySpace.second h0
  dsimp only [eigenvectorSigmaP] at hsec
  rw [EnergySpace.second_mk, EnergySpace.second_zero, ← map_zero (H1Graph.toL2L L)] at hsec
  have hv0 := H1Graph.toL2L_injective L hsec
  have he2 : (zP L n • sigmaPUH L hL n).edge2 = 0 := by rw [hv0, H1Graph.edge2_zero]
  let x₀ : ℝ := L / (4 * |(n : ℝ)|)
  have hx₀ : x₀ ∈ Icc 0 L := by
    have hnpos : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    refine ⟨div_nonneg hL.le (by positivity), (div_le_iff₀ (by positivity)).2 ?_⟩
    nlinarith
  have hval : (zP L n • sigmaPUH L hL n).edge2.contRep x₀ = 0 := by
    rw [he2, h1r2_contRep_zero hL hx₀]
  have hval2 : (zP L n • sigmaPUH L hL n).edge2.contRep x₀ =
      zP L n * eigenvectorSigmaPFun L n x₀ := by
    rw [H1Graph.edge2_smul, sigmaPUH_edge2, h1r2_contRep_smul hL _ _ hx₀,
      sigmaPU2_contRep hL n hx₀]
  have harg : ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * (x₀ : ℂ) =
      ((Real.pi / 2 * (if 0 < n then (1 : ℝ) else -1) : ℝ) : ℂ) := by
    dsimp only [x₀]
    have hn_c : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hL_c : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
    split_ifs with hp
    · rw [abs_of_pos (Int.cast_pos.2 hp)]; push_cast; field_simp [hn_c, hL_c]; ring
    · rw [abs_of_neg (Int.cast_lt_zero.2 (lt_of_le_of_ne (not_lt.1 hp) hn))]
      push_cast; field_simp [hn_c, hL_c]; ring
  have hsin : eigenvectorSigmaPFun L n x₀ ≠ 0 := by
    rw [eigenvectorSigmaPFun, harg, ← Complex.ofReal_sin]
    split_ifs <;> simp [Real.sin_pi_div_two]
  exact mul_ne_zero (zP_ne_zero hL hn) hsin (hval2.symm.trans hval)

theorem tadpoleOp_eigenvectorSigmaP (α L : ℝ) [Fact (0 < L)] (n : ℤ) :
    tadpoleOp α L (eigenvectorSigmaP α L n) =
      zP L n • (eigenvectorSigmaP α L n : EnergySpace L) := by
  have hL : 0 < L := Fact.out
  let uH := sigmaPUH L hL n
  let u2' := sigmaPU2' L hL n
  let vH : H1Graph L := zP L n • uH
  have h1 : (0 : H1R1).val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge1 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge1, sigmaPUH_edge1,
      EdgeHm.deriv_zero, EdgeHm.val_zero]
  have h2 : u2'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge2 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge2, sigmaPUH_edge2]
    exact (sigmaPU2_deriv_eq hL n).symm
  dsimp only [eigenvectorSigmaP]
  rw [tadpoleOp_apply_eq _ rfl h1 h2]
  refine EnergySpace.ext ?_ ?_
  · rw [EnergySpace.first_mk, EnergySpace.first_smul, EnergySpace.first_mk, map_smul]
  · rw [EnergySpace.second_mk, EnergySpace.second_smul, EnergySpace.second_mk, map_smul]
    refine L2Graph.ext ?_ ?_
    · rw [L2Graph.edge1_mk, L2Graph.edge1_smul, L2Graph.edge1_smul, toL2L_edge1',
        sigmaPUH_edge1, map_zero, map_zero, smul_zero, smul_zero]
    · rw [L2Graph.edge2_mk, L2Graph.edge2_smul, L2Graph.edge2_smul, toL2L_edge2',
        sigmaPUH_edge2, H1R2.valL_apply]
      refine Lp.ext <| (sigmaPU2'_deriv_ae hL n).trans ?_
      refine EventuallyEq.trans ?_ ((Lp.coeFn_smul (E := ℂ) (p := 2) (zP L n) _).trans
        (((Lp.coeFn_smul (E := ℂ) (p := 2) (zP L n) _).trans
          ((sigmaPU2 L hL n).ae_eq_contRep hL |>.const_smul (zP L n))).const_smul
          (zP L n))).symm
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [sigmaPU2_contRep hL n (Ioo_subset_Icc_self hx), eigenvectorSigmaPFun]

/-! ### 3. Explicit Discrete Eigenvectors on $\Sigma_{p,\alpha}$ `(3.6)–(3.7)` -/

/-- Discrete eigenfunction profile on $R_1$: $u_{1,n}(x) = e^{z_n(\alpha) x}$
from `(3.6)` (`\label{E4}`). -/
def eigenvectorSigmaPAlphaFun1 (α L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (zPAlpha α L n * x)

theorem eigenvectorSigmaPAlphaFun1_def (α L : ℝ) (n : ℤ) (x : ℝ) :
    eigenvectorSigmaPAlphaFun1 α L n x = Complex.exp (zPAlpha α L n * x) := by
  unfold eigenvectorSigmaPAlphaFun1; rfl

/-- Discrete eigenfunction profile on $R_2$:
$u_{2,n}(x) = \frac{3-\alpha}{4}e^{-z_n(\alpha)x} + \frac{1+\alpha}{4}e^{z_n(\alpha)x}$
(`(3.7)`, `\label{E6}`). -/
def eigenvectorSigmaPAlphaFun2 (α L : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  ((3 - (α : ℂ)) / 4) * Complex.exp (-zPAlpha α L n * x) +
    ((1 + (α : ℂ)) / 4) * Complex.exp (zPAlpha α L n * x)

theorem eigenvectorSigmaPAlphaFun2_def (α L : ℝ) (n : ℤ) (x : ℝ) :
    eigenvectorSigmaPAlphaFun2 α L n x =
      ((3 - (α : ℂ)) / 4) * Complex.exp (-zPAlpha α L n * x) +
        ((1 + (α : ℂ)) / 4) * Complex.exp (zPAlpha α L n * x) := by
  unfold eigenvectorSigmaPAlphaFun2; rfl

private theorem hasDerivAt_expCombo (z a b : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a * Complex.exp (-z * x) + b * Complex.exp (z * x))
      (z * (b * Complex.exp (z * t) - a * Complex.exp (-z * t))) t :=
  (((hasDerivAt_cexp_mul' (-z) t).const_mul a).fun_add
    ((hasDerivAt_cexp_mul' z t).const_mul b)).congr_deriv (by ring)

private theorem hasDerivAt_expCombo_deriv (z a b : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ z * (b * Complex.exp (z * x) - a * Complex.exp (-z * x)))
      (z ^ 2 * (a * Complex.exp (-z * t) + b * Complex.exp (z * t))) t :=
  ((((hasDerivAt_cexp_mul' z t).const_mul b).fun_sub
    ((hasDerivAt_cexp_mul' (-z) t).const_mul a)).const_mul z).congr_deriv (by ring)

private def expComboH1R2 {L : ℝ} (hL : 0 < L) (z a b : ℂ) : H1R2 L :=
  h1r2OfHasDerivAt hL (Continuous.continuousOn (by fun_prop))
    (fun x _ ↦ hasDerivAt_expCombo z a b x) (memLp_continuous_Ioo (by fun_prop))

private def expComboDerivH1R2 {L : ℝ} (hL : 0 < L) (z a b : ℂ) : H1R2 L :=
  h1r2OfHasDerivAt hL (Continuous.continuousOn (by fun_prop))
    (fun x _ ↦ hasDerivAt_expCombo_deriv z a b x) (memLp_continuous_Ioo (by fun_prop))

private theorem expComboH1R2_contRep {L : ℝ} (hL : 0 < L) (z a b : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    (expComboH1R2 hL z a b).contRep x = a * Complex.exp (-z * x) + b * Complex.exp (z * x) :=
  h1r2OfHasDerivAt_contRep hL _ _ _ hx

private theorem expComboH1R2_traceZero {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expComboH1R2 hL z a b).traceZero = a + b := by
  rw [expComboH1R2, h1r2OfHasDerivAt_traceZero]; simp

private theorem expComboH1R2_traceL {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expComboH1R2 hL z a b).traceL = a * Complex.exp (-z * L) + b * Complex.exp (z * L) :=
  h1r2OfHasDerivAt_traceL hL _ _ _

private theorem expComboH1R2_deriv_eq {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expComboH1R2 hL z a b).deriv = (expComboDerivH1R2 hL z a b).val := by
  rw [← H1R2.derivL_apply, ← H1R2.valL_apply, expComboH1R2, h1r2OfHasDerivAt_deriv,
    expComboDerivH1R2]
  exact Lp.ext <| (MemLp.coeFn_toLp _).trans (h1r2OfHasDerivAt_coeFn_val ..).symm

private theorem expComboDerivH1R2_contRep {L : ℝ} (hL : 0 < L) (z a b : ℂ) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    (expComboDerivH1R2 hL z a b).contRep x =
      z * (b * Complex.exp (z * x) - a * Complex.exp (-z * x)) :=
  h1r2OfHasDerivAt_contRep hL _ _ _ hx

private theorem expComboDerivH1R2_traceZero {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expComboDerivH1R2 hL z a b).traceZero = z * (b - a) := by
  rw [expComboDerivH1R2, h1r2OfHasDerivAt_traceZero]; simp

private theorem expComboDerivH1R2_traceL {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expComboDerivH1R2 hL z a b).traceL =
      z * (b * Complex.exp (z * L) - a * Complex.exp (-z * L)) :=
  h1r2OfHasDerivAt_traceL hL _ _ _

private theorem expComboDerivH1R2_deriv_ae {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    ((H1R2.derivL L (expComboDerivH1R2 hL z a b) : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ z * (z * (a * Complex.exp (-z * x) + b * Complex.exp (z * x))) := by
  rw [expComboDerivH1R2, h1r2OfHasDerivAt_deriv]
  refine (MemLp.coeFn_toLp _).trans ?_
  filter_upwards with x; ring

private theorem h1r1_exp_derivL (w : ℂ) (hw : w.re < 0) :
    H1R1.derivL (H1R1.exp w hw) = w • H1R1.valL (H1R1.exp w hw) :=
  (H1R1.derivL_apply _).trans <| (H1R1.exp_deriv w hw).trans <|
    congrArg (w • ·) (H1R1.valL_apply _).symm

private def sigmaPAlphaUH (α L : ℝ) (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) : H1Graph L :=
  let z := zPAlpha α L n
  let a : ℂ := (3 - (α : ℂ)) / 4
  let b : ℂ := (1 + (α : ℂ)) / 4
  let u1 := H1R1.exp z (zPAlpha_re_neg hL hα n)
  let u2 := expComboH1R2 hL z a b
  have hexp : Complex.exp (z * L) = (3 - (α : ℂ)) / (1 + (α : ℂ)) :=
    exp_zPAlpha_mul_L hL hα n
  have h1a : 1 + (α : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hα.1] : 1 + α ≠ 0)
  have h3a : 3 - (α : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hα.2.symm
  have hexp_neg : Complex.exp (-z * L) = (1 + (α : ℂ)) / (3 - (α : ℂ)) := by
    rw [neg_mul, Complex.exp_neg, hexp, inv_div]
  have hu20 : u2.traceZero = 1 := by
    rw [show u2 = expComboH1R2 hL z a b from rfl, expComboH1R2_traceZero]; dsimp only [a, b]; ring
  have hu2L : u2.traceL = 1 := by
    rw [show u2 = expComboH1R2 hL z a b from rfl, expComboH1R2_traceL, hexp, hexp_neg]
    dsimp only [a, b]; field_simp; ring
  H1Graph.mk u1 u2 (by rw [H1R1.exp_traceZero, hu20]) (by rw [H1R1.exp_traceZero, hu2L])

private theorem sigmaPAlphaUH_edge1 (α L : ℝ) (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (sigmaPAlphaUH α L hL hα n).edge1 =
      H1R1.exp (zPAlpha α L n) (zPAlpha_re_neg hL hα n) := by
  unfold sigmaPAlphaUH; exact H1Graph.edge1_mk ..

private theorem sigmaPAlphaUH_edge2 (α L : ℝ) (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (sigmaPAlphaUH α L hL hα n).edge2 =
      expComboH1R2 hL (zPAlpha α L n) ((3 - (α : ℂ)) / 4) ((1 + (α : ℂ)) / 4) := by
  unfold sigmaPAlphaUH; exact H1Graph.edge2_mk ..

private theorem sigmaPAlphaUH_trace (α L : ℝ) (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (sigmaPAlphaUH α L hL hα n).trace = 1 := by
  unfold sigmaPAlphaUH; rw [H1Graph.trace_mk, H1R1.exp_traceZero]

/-- Explicit discrete eigenvector $U_n(\alpha) \in \mathcal{D}(\mathcal{A}_\alpha)$
associated to $z_n(\alpha) \in \Sigma_{p,\alpha}$ from `(3.6)–(3.7)`. -/
def eigenvectorSigmaPAlpha (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (tadpoleOp α L).domain :=
  let hL : 0 < L := Fact.out
  let z := zPAlpha α L n
  let a : ℂ := (3 - (α : ℂ)) / 4
  let b : ℂ := (1 + (α : ℂ)) / 4
  let uH := sigmaPAlphaUH α L hL hα n
  let u1' : H1R1 := z • H1R1.exp z (zPAlpha_re_neg hL hα n)
  let u2' := expComboDerivH1R2 hL z a b
  let vH : H1Graph L := z • uH
  have h1 : u1'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge1 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge1, sigmaPAlphaUH_edge1,
      H1R1.exp_deriv, EdgeHm.val_smul]
  have h2 : u2'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge2 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge2, sigmaPAlphaUH_edge2]
    exact (expComboH1R2_deriv_eq hL z a b).symm
  have hTrans : TransmissionCond α u1' u2' vH := by
    have hexp : Complex.exp (z * L) = (3 - (α : ℂ)) / (1 + (α : ℂ)) :=
      exp_zPAlpha_mul_L hL hα n
    have h1a : 1 + (α : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hα.1] : 1 + α ≠ 0)
    have h3a : 3 - (α : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hα.2.symm
    have hexp_neg : Complex.exp (-z * L) = (1 + (α : ℂ)) / (3 - (α : ℂ)) := by
      rw [neg_mul, Complex.exp_neg, hexp, inv_div]
    rw [transmissionCond_iff, show u1' = z • H1R1.exp z _ from rfl, h1r1_t0_smul',
      H1R1.exp_traceZero, mul_one, show vH = z • uH from rfl, H1Graph.trace_smul,
      sigmaPAlphaUH_trace, smul_eq_mul, mul_one,
      show u2' = expComboDerivH1R2 hL z a b from rfl, expComboDerivH1R2_traceZero,
      expComboDerivH1R2_traceL, hexp, hexp_neg]
    dsimp only [a, b]; field_simp; ring
  ⟨EnergySpace.mk (H1Graph.toHatH1 L uH) (H1Graph.toL2L L vH),
    (mem_tadpoleOp_domain_iff).2 ⟨vH, u1', u2', rfl, h1, h2, hTrans⟩⟩

theorem eigenvectorSigmaPAlpha_ne_zero (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    (eigenvectorSigmaPAlpha α L hα n : EnergySpace L) ≠ 0 := by
  intro h0
  have hL : 0 < L := Fact.out
  have hsec := congrArg EnergySpace.second h0
  dsimp only [eigenvectorSigmaPAlpha] at hsec
  rw [EnergySpace.second_mk, EnergySpace.second_zero, ← map_zero (H1Graph.toL2L L)] at hsec
  have hv0 := H1Graph.toL2L_injective L hsec
  have htr := congrArg H1Graph.trace hv0
  rw [H1Graph.trace_smul, sigmaPAlphaUH_trace, H1Graph.trace_zero, smul_eq_mul, mul_one] at htr
  exact zPAlpha_ne_zero hL hα n htr

theorem eigenvectorSigmaPAlpha_edge1_val_ae (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    (((eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge1 : L2R1) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioi 0)] fun x ↦
        zPAlpha α L n * eigenvectorSigmaPAlphaFun1 α L n x := by
  have hL : 0 < L := Fact.out
  dsimp only [eigenvectorSigmaPAlpha]
  rw [EnergySpace.second_mk, H1Graph.toL2L_edge1, H1Graph.edge1_smul, sigmaPAlphaUH_edge1,
    EdgeHm.val_smul]
  refine (Lp.coeFn_smul (E := ℂ) (p := 2) (zPAlpha α L n) _).trans ?_
  refine (H1R1.coeFn_exp_val (zPAlpha α L n) (zPAlpha_re_neg hL hα n)).mono fun x hx ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, eigenvectorSigmaPAlphaFun1]
  exact congrArg (zPAlpha α L n * ·) hx

theorem eigenvectorSigmaPAlpha_edge1_deriv_eq (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    (HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα n : EnergySpace L).first).edge1 =
      (eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge1 := by
  dsimp only [eigenvectorSigmaPAlpha]
  rw [EnergySpace.first_mk, EnergySpace.second_mk, H1Graph.derivLM_toHatH1,
    H1Graph.derivL2L_edge1, H1Graph.toL2L_edge1, H1Graph.edge1_smul, sigmaPAlphaUH_edge1,
    EdgeHm.val_smul, H1R1.exp_deriv]

theorem eigenvectorSigmaPAlpha_edge2_val_ae (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    (((eigenvectorSigmaPAlpha α L hα n : EnergySpace L).second.edge2 : L2R2 L) : ℝ → ℂ)
      =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦
        zPAlpha α L n * eigenvectorSigmaPAlphaFun2 α L n x := by
  have hL : 0 < L := Fact.out
  dsimp only [eigenvectorSigmaPAlpha]
  rw [EnergySpace.second_mk, H1Graph.toL2L_edge2, H1Graph.edge2_smul, sigmaPAlphaUH_edge2,
    EdgeHm.val_smul]
  refine (Lp.coeFn_smul (E := ℂ) (p := 2) (zPAlpha α L n) _).trans ?_
  have hrep : ((expComboH1R2 hL (zPAlpha α L n) ((3 - (α : ℂ)) / 4)
      ((1 + (α : ℂ)) / 4)).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      eigenvectorSigmaPAlphaFun2 α L n := by
    refine ((expComboH1R2 hL (zPAlpha α L n) ((3 - (α : ℂ)) / 4)
      ((1 + (α : ℂ)) / 4)).ae_eq_contRep hL).trans ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    exact expComboH1R2_contRep hL _ _ _ (Ioo_subset_Icc_self hx)
  refine hrep.mono fun x hx ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  exact congrArg (zPAlpha α L n * ·) hx

theorem eigenvectorSigmaPAlpha_edge2_deriv_ae (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    (((HatH1Graph.derivLM L (eigenvectorSigmaPAlpha α L hα n : EnergySpace L).first).edge2 :
        L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦
      zPAlpha α L n * (((1 + (α : ℂ)) / 4) * Complex.exp (zPAlpha α L n * x) -
        ((3 - (α : ℂ)) / 4) * Complex.exp (-zPAlpha α L n * x)) := by
  have hL : 0 < L := Fact.out
  dsimp only [eigenvectorSigmaPAlpha]
  rw [EnergySpace.first_mk, H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge2, sigmaPAlphaUH_edge2,
    expComboH1R2_deriv_eq]
  refine ((expComboDerivH1R2 hL (zPAlpha α L n) ((3 - (α : ℂ)) / 4)
    ((1 + (α : ℂ)) / 4)).ae_eq_contRep hL).trans ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
  exact expComboDerivH1R2_contRep hL _ _ _ (Ioo_subset_Icc_self hx)

theorem tadpoleOp_eigenvectorSigmaPAlpha (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    tadpoleOp α L (eigenvectorSigmaPAlpha α L hα n) =
      zPAlpha α L n • (eigenvectorSigmaPAlpha α L hα n : EnergySpace L) := by
  have hL : 0 < L := Fact.out
  let z := zPAlpha α L n
  let a : ℂ := (3 - (α : ℂ)) / 4
  let b : ℂ := (1 + (α : ℂ)) / 4
  let uH := sigmaPAlphaUH α L hL hα n
  let u1' : H1R1 := z • H1R1.exp z (zPAlpha_re_neg hL hα n)
  let u2' := expComboDerivH1R2 hL z a b
  let vH : H1Graph L := z • uH
  have h1 : u1'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge1 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge1, sigmaPAlphaUH_edge1,
      H1R1.exp_deriv, EdgeHm.val_smul]
  have h2 : u2'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge2 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge2, sigmaPAlphaUH_edge2]
    exact (expComboH1R2_deriv_eq hL z a b).symm
  dsimp only [eigenvectorSigmaPAlpha]
  rw [tadpoleOp_apply_eq _ rfl h1 h2]
  refine EnergySpace.ext ?_ ?_
  · rw [EnergySpace.first_mk, EnergySpace.first_smul, EnergySpace.first_mk, map_smul]
  · rw [EnergySpace.second_mk, EnergySpace.second_smul, EnergySpace.second_mk, map_smul]
    refine L2Graph.ext ?_ ?_
    · rw [L2Graph.edge1_mk, L2Graph.edge1_smul, map_smul, L2Graph.edge1_smul, toL2L_edge1',
        sigmaPAlphaUH_edge1]
      rw [h1r1_exp_derivL z _]
    · rw [L2Graph.edge2_mk, L2Graph.edge2_smul, map_smul, L2Graph.edge2_smul, toL2L_edge2',
        sigmaPAlphaUH_edge2, H1R2.valL_apply]
      refine Lp.ext <| (expComboDerivH1R2_deriv_ae hL z a b).trans ?_
      have hzeq : zPAlpha α L n = z := rfl
      rw [hzeq]
      refine EventuallyEq.trans ?_ ((Lp.coeFn_smul (E := ℂ) (p := 2) z _).trans
        (((Lp.coeFn_smul (E := ℂ) (p := 2) z _).trans
          ((expComboH1R2 hL z a b).ae_eq_contRep hL |>.const_smul z)).const_smul z)).symm
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [expComboH1R2_contRep hL z a b (Ioo_subset_Icc_self hx)]

/-! ### 4. Theorem 3.5 (`\label{th1}`) and Geometric Simplicity -/

private theorem eigen_zero_eq_zero {α L : ℝ} [Fact (0 < L)] (U : (tadpoleOp α L).domain)
    (hEig : tadpoleOp α L U = 0) : (U : EnergySpace L) = 0 := by
  have hL : 0 < L := Fact.out
  obtain ⟨vH, u1', u2', hv, hu1, hu2, _, hAU⟩ := tadpoleOp_exists U
  rw [hEig] at hAU
  have hf := congrArg EnergySpace.first hAU
  rw [EnergySpace.first_zero, EnergySpace.first_mk, eq_comm] at hf
  have hv0 : vH = 0 := H1Graph.toHatH1_injective hL (hf.trans (map_zero _).symm)
  have hs := congrArg EnergySpace.second hAU
  rw [EnergySpace.second_zero, EnergySpace.second_mk, eq_comm] at hs
  have hu1d : u1'.deriv = 0 := by rw [← H1R1.derivL_apply]; exact congrArg L2Graph.edge1 hs
  have hu2d : u2'.deriv = 0 := by rw [← H1R2.derivL_apply]; exact congrArg L2Graph.edge2 hs
  have hu1z : u1' = 0 :=
    h1r1_eq_zero_of_deriv_eq_smul_re_nonneg u1' (μ := (0 : ℂ)) (by simp) (by simp [hu1d])
  have hu2c : ∀ x ∈ Icc 0 L, u2'.contRep x = u2'.traceZero := fun x hx ↦ by
    simpa using h1r2_eq_traceZero_mul_exp hL u2' 0 (by simp [hu2d]) x hx
  have hint : ∫ t in (0 : ℝ)..L, (u2'.val : ℝ → ℂ) t = 0 := by
    rw [hu2]
    exact (mem_zeroMeanL2GraphSubmodule_iff hL).1 (by
      rw [← HatH1Graph.derivLIE_apply]
      exact (HatH1Graph.derivLIE L (U : EnergySpace L).first).2)
  have hint2 : ∫ t in (0 : ℝ)..L, (u2'.val : ℝ → ℂ) t = L * u2'.traceZero := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_congr_ae (g := fun _ ↦ u2'.traceZero) measurableSet_Ioo
      (((ae_restrict_iff' measurableSet_Ioo).1 (u2'.ae_eq_contRep hL)).mono fun x hx hmem ↦ by
        rw [hx hmem, hu2c x (Ioo_subset_Icc_self hmem)])).trans ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hL.le,
      Complex.real_smul]
  have ht0 : u2'.traceZero = 0 :=
    (mul_eq_zero.1 (hint2.symm.trans hint)).resolve_left (Complex.ofReal_ne_zero.2 hL.ne')
  have hu2z : u2' = 0 := h1r2_eq_zero_of_traceZero_zero hL u2' 0 (by simp [hu2d]) ht0
  have hfir : (U : EnergySpace L).first = 0 := by
    apply (HatH1Graph.derivLIE L).injective; apply Subtype.ext
    rw [HatH1Graph.derivLIE_apply, map_zero, ZeroMemClass.coe_zero]
    refine L2Graph.ext ?_ ?_
    · rw [← hu1, hu1z, EdgeHm.val_zero, L2Graph.edge1_zero]; rfl
    · rw [← hu2, hu2z, EdgeHm.val_zero, L2Graph.edge2_zero]; rfl
  have hsec : (U : EnergySpace L).second = 0 := by rw [← hv, hv0, map_zero]
  exact EnergySpace.ext hfir hsec

private theorem eigen_boundary_decomp {α L : ℝ} (hL : 0 < L) {z : ℂ}
    {U : (tadpoleOp α L).domain} (hEig : tadpoleOp α L U = z • (U : EnergySpace L)) :
    ∃ (vH : H1Graph L) (u1' : H1R1) (u2' : H1R2 L),
      H1Graph.toL2L L vH = (U : EnergySpace L).second ∧
      H1Graph.toHatH1 L vH = z • (U : EnergySpace L).first ∧
      u1'.val = (HatH1Graph.derivLM L (U : EnergySpace L).first).edge1 ∧
      u2'.val = (HatH1Graph.derivLM L (U : EnergySpace L).first).edge2 ∧
      TransmissionCond α u1' u2' vH ∧
      (vH.edge1 + u1').deriv = z • (vH.edge1 + u1').val ∧
      (vH.edge1 - u1').deriv = (-z) • (vH.edge1 - u1').val ∧
      (let c₁ : ℂ := (1 / 2 : ℂ) * (vH.edge2 + u2').traceZero
       let c₀ : ℂ := (1 / 2 : ℂ) * (vH.edge2 - u2').traceZero
       (∀ x ∈ Icc 0 L, vH.edge2.contRep x = c₁ * Complex.exp (z * x) +
         c₀ * Complex.exp (-z * x)) ∧
       vH.trace = c₀ + c₁ ∧
       vH.trace = c₀ * Complex.exp (-z * L) + c₁ * Complex.exp (z * L) ∧
       u2'.traceZero = c₁ - c₀ ∧
       u2'.traceL = c₁ * Complex.exp (z * L) - c₀ * Complex.exp (-z * L)) := by
  obtain ⟨vH, u1', u2', hv, hu1, hu2, hT, hAU⟩ := tadpoleOp_exists U
  rw [hEig] at hAU
  have hHat : H1Graph.toHatH1 L vH = z • (U : EnergySpace L).first := by
    have h := congrArg EnergySpace.first hAU
    rw [EnergySpace.first_smul, EnergySpace.first_mk] at h
    exact h.symm
  have hDeriv := congrArg (HatH1Graph.derivLM L) hHat
  rw [H1Graph.derivLM_toHatH1, map_smul] at hDeriv
  have hL2 : L2Graph.mk (H1R1.derivL u1') (H1R2.derivL L u2') = z • H1Graph.toL2L L vH := by
    have h := congrArg EnergySpace.second hAU
    rw [EnergySpace.second_smul, EnergySpace.second_mk, ← hv] at h
    exact h.symm
  have hv1d : vH.edge1.deriv = z • u1'.val := by
    have h := congrArg L2Graph.edge1 hDeriv
    rw [derivL2L_edge1', L2Graph.edge1_smul, ← hu1, H1R1.derivL_apply] at h
    exact h
  have hv2d : vH.edge2.deriv = z • u2'.val := by
    have h := congrArg L2Graph.edge2 hDeriv
    rw [derivL2L_edge2', L2Graph.edge2_smul, ← hu2, H1R2.derivL_apply] at h
    exact h
  have hu1d : u1'.deriv = z • vH.edge1.val := by
    have h := congrArg L2Graph.edge1 hL2
    rw [L2Graph.edge1_mk, L2Graph.edge1_smul, H1R1.derivL_apply, toL2L_edge1',
      H1R1.valL_apply] at h
    exact h
  have hu2d : u2'.deriv = z • vH.edge2.val := by
    have h := congrArg L2Graph.edge2 hL2
    rw [L2Graph.edge2_mk, L2Graph.edge2_smul, H1R2.derivL_apply, toL2L_edge2',
      H1R2.valL_apply] at h
    exact h
  refine ⟨vH, u1', u2', hv, hHat, hu1, hu2, hT, ?_, ?_, ?_⟩
  · rw [EdgeHm.deriv_add, EdgeHm.val_add, hv1d, hu1d, smul_add, add_comm]
  · rw [EdgeHm.deriv_sub, EdgeHm.val_sub, hv1d, hu1d, neg_smul, smul_sub]; abel
  · let wp := vH.edge2 + u2'
    let wm := vH.edge2 - u2'
    have hwpd : wp.deriv = z • wp.val := by
      rw [EdgeHm.deriv_add, EdgeHm.val_add, hv2d, hu2d, smul_add, add_comm]
    have hwmd : wm.deriv = (-z) • wm.val := by
      rw [EdgeHm.deriv_sub, EdgeHm.val_sub, hv2d, hu2d, neg_smul, smul_sub]; abel
    have hwp_rep := h1r2_eq_traceZero_mul_exp hL wp z hwpd
    have hwm_rep := h1r2_eq_traceZero_mul_exp hL wm (-z) hwmd
    have hc_rep : ∀ x ∈ Icc 0 L, (vH.edge2).contRep x =
        ((1 / 2 : ℂ) * wp.traceZero) * Complex.exp (z * x) +
          ((1 / 2 : ℂ) * wm.traceZero) * Complex.exp (-z * x) := fun x hx ↦ by
      have hsum : wp.contRep x + wm.contRep x = 2 * vH.edge2.contRep x := by
        dsimp only [wp, wm]
        rw [h1r2_contRep_add hL _ _ hx, h1r2_contRep_sub hL _ _ hx]; ring
      linear_combination (hsum.symm.trans (by rw [hwp_rep x hx, hwm_rep x hx])) / 2
    refine ⟨hc_rep, ?_, ?_, ?_, ?_⟩
    · have h0 := h1r2_t0_add' vH.edge2 u2'
      have h1 := h1r2_t0_sub' vH.edge2 u2'
      rw [vH.trace_eq_edge2_traceZero]
      linear_combination -(h0 + h1) / 2
    · have h0 := h1r2_tL_add' vH.edge2 u2'
      have h1 := h1r2_tL_sub' vH.edge2 u2'
      have hw0 := hwp_rep L (right_mem_Icc.2 hL.le)
      have hw1 := hwm_rep L (right_mem_Icc.2 hL.le)
      rw [← H1R2.traceL_eq_contRep_L] at hw0 hw1
      rw [vH.trace_eq_edge2_traceL]
      linear_combination -(h0 + h1) / 2 + (hw0 + hw1) / 2
    · have h0 := h1r2_t0_add' vH.edge2 u2'
      have h1 := h1r2_t0_sub' vH.edge2 u2'
      linear_combination -(h0 - h1) / 2
    · have h0 := h1r2_tL_add' vH.edge2 u2'
      have h1 := h1r2_tL_sub' vH.edge2 u2'
      have hw0 := hwp_rep L (right_mem_Icc.2 hL.le)
      have hw1 := hwm_rep L (right_mem_Icc.2 hL.le)
      rw [← H1R2.traceL_eq_contRep_L] at hw0 hw1
      linear_combination -(h0 - h1) / 2 + (hw0 - hw1) / 2

private theorem energySpace_zero_of_decomp {α L : ℝ} {z : ℂ} (hz : z ≠ 0)
    {U : (tadpoleOp α L).domain} {vH : H1Graph L}
    (hv : H1Graph.toL2L L vH = (U : EnergySpace L).second)
    (hHat : H1Graph.toHatH1 L vH = z • (U : EnergySpace L).first)
    (hv1 : vH.edge1 = 0) (hv2 : vH.edge2 = 0) : (U : EnergySpace L) = 0 := by
  have hv0 : vH = 0 := H1Graph.ext (hv1.trans H1Graph.edge1_zero.symm)
    (hv2.trans H1Graph.edge2_zero.symm)
  have hsec : (U : EnergySpace L).second = 0 := by rw [← hv, hv0, map_zero]
  have hfir : (U : EnergySpace L).first = 0 := by
    have hsm : z • (U : EnergySpace L).first = 0 := by rw [← hHat, hv0, map_zero]
    exact smul_eq_zero.1 hsm |>.resolve_left hz
  exact EnergySpace.ext hfir hsec

private theorem energySpace_eq_smul_of_decomp {α L : ℝ} {z d : ℂ} (hz : z ≠ 0)
    {U : (tadpoleOp α L).domain} {vH uH₀ : H1Graph L}
    (hv : H1Graph.toL2L L vH = (U : EnergySpace L).second)
    (hHat : H1Graph.toHatH1 L vH = z • (U : EnergySpace L).first)
    (hv_eq : vH = d • (z • uH₀)) :
    (U : EnergySpace L) =
      d • EnergySpace.mk (H1Graph.toHatH1 L uH₀) (H1Graph.toL2L L (z • uH₀)) := by
  refine EnergySpace.ext ?_ ?_
  · rw [EnergySpace.first_smul, EnergySpace.first_mk]
    have hsm : z • (U : EnergySpace L).first = z • (d • H1Graph.toHatH1 L uH₀) := by
      rw [← hHat, hv_eq, map_smul, map_smul, smul_comm]
    exact (inv_smul_smul₀ hz _).symm.trans (congrArg (z⁻¹ • ·) hsm) |>.trans (inv_smul_smul₀ hz _)
  · rw [EnergySpace.second_smul, EnergySpace.second_mk, ← hv, hv_eq, map_smul]

/-- **Theorem 3.5 (`\label{th1}`)**: For $\alpha \ge 0$, the point spectrum of $\mathcal{A}_\alpha$
equals $\Sigma_p \cup \Sigma_{p,\alpha}$. -/
theorem pointSpectrum_eq {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) :
    (tadpoleOp α L).pointSpectrum = sigmaP L ∪ sigmaPAlpha α L := by
  have hL : 0 < L := Fact.out
  ext z; rw [LinearPMap.mem_pointSpectrum_iff, Set.mem_union, mem_sigmaP_iff]
  constructor
  · rintro ⟨U, hU0, hEig⟩
    by_cases hz : z = 0
    · subst hz; rw [zero_smul] at hEig; exact absurd (eigen_zero_eq_zero U hEig) hU0
    obtain ⟨vH, u1', u2', hv, hHat, _, _, hT, hwp1, hwm1, hrep, hv0, hvL, hu0, huL⟩ :=
      eigen_boundary_decomp hL hEig
    let c₁ : ℂ := (1 / 2 : ℂ) * (vH.edge2 + u2').traceZero
    let c₀ : ℂ := (1 / 2 : ℂ) * (vH.edge2 - u2').traceZero
    have hexp_inv : Complex.exp (z * L) * Complex.exp (-z * L) = 1 := by
      rw [← Complex.exp_add]; simp
    have hcoeff_zero : ∀ hc1 : c₁ = 0, ∀ hc0 : c₀ = 0, ∀ hvt : vH.trace = 0,
        ∀ htr1 : u1'.traceZero = -vH.trace ∨ u1'.traceZero = vH.trace,
        ∀ h1z : vH.edge1 + u1' = 0 ∨ vH.edge1 - u1' = 0, False := by
      intro hc1 hc0 hvt htr1 h1z
      have hu1t0 : u1'.traceZero = 0 := by
        rcases htr1 with h | h
        · rw [h, hvt, neg_zero]
        · rw [h, hvt]
      have hv1 : vH.edge1 = 0 := by
        rcases h1z with hwp0 | hwm0
        · have hwmt : (vH.edge1 - u1').traceZero = 0 := by
            rw [h1r1_t0_sub', hu1t0, ← vH.trace_eq_edge1_traceZero, hvt, sub_zero]
          have hwm_zero : vH.edge1 - u1' = 0 := by
            refine EdgeHm.ext_one <| Lp.ext <| (vH.edge1 - u1').ae_eq_contRep.trans ?_
            rw [EdgeHm.val_zero]
            refine EventuallyEq.trans ?_ (Lp.coeFn_zero (E := ℂ) (p := 2) _).symm
            exact (ae_restrict_mem isOpen_Ioi.measurableSet).mono fun x hx ↦ by
              rw [h1r1_eq_traceZero_mul_exp _ (-z) hwm1 x hx.le, hwmt, zero_mul]
              simp only [Pi.zero_apply]
          have h2v : (2 : ℂ) • vH.edge1 = 0 := by
            calc (2 : ℂ) • vH.edge1 = vH.edge1 + vH.edge1 := two_smul ℂ vH.edge1
              _ = (vH.edge1 + u1') + (vH.edge1 - u1') := by abel
              _ = 0 + 0 := by rw [hwp0, hwm_zero]
              _ = 0 := add_zero 0
          exact (smul_eq_zero.1 h2v).resolve_left two_ne_zero
        · have hwpt : (vH.edge1 + u1').traceZero = 0 := by
            rw [h1r1_t0_add', hu1t0, ← vH.trace_eq_edge1_traceZero, hvt, add_zero]
          have hwp_zero : vH.edge1 + u1' = 0 := by
            refine EdgeHm.ext_one <| Lp.ext <| (vH.edge1 + u1').ae_eq_contRep.trans ?_
            rw [EdgeHm.val_zero]
            refine EventuallyEq.trans ?_ (Lp.coeFn_zero (E := ℂ) (p := 2) _).symm
            exact (ae_restrict_mem isOpen_Ioi.measurableSet).mono fun x hx ↦ by
              rw [h1r1_eq_traceZero_mul_exp _ z hwp1 x hx.le, hwpt, zero_mul]
              simp only [Pi.zero_apply]
          have h2v : (2 : ℂ) • vH.edge1 = 0 := by
            calc (2 : ℂ) • vH.edge1 = vH.edge1 + vH.edge1 := two_smul ℂ vH.edge1
              _ = (vH.edge1 + u1') + (vH.edge1 - u1') := by abel
              _ = 0 + 0 := by rw [hwp_zero, hwm0]
              _ = 0 := add_zero 0
          exact (smul_eq_zero.1 h2v).resolve_left two_ne_zero
      have hv2 : vH.edge2 = 0 := by
        refine EdgeHm.ext_one <| Lp.ext <| (vH.edge2.ae_eq_contRep hL).trans ?_
        rw [EdgeHm.val_zero]
        refine EventuallyEq.trans ?_ (Lp.coeFn_zero (E := ℂ) (p := 2) _).symm
        exact (ae_restrict_mem isOpen_Ioo.measurableSet).mono fun x hx ↦ by
          dsimp only [c₀, c₁] at hc0 hc1
          rw [hrep x (Ioo_subset_Icc_self hx), hc0, hc1, zero_mul, zero_mul, add_zero]
          simp only [Pi.zero_apply]
      exact hU0 (energySpace_zero_of_decomp hz hv hHat hv1 hv2)
    by_cases hzre : 0 ≤ z.re
    · left
      have hwp0 : vH.edge1 + u1' = 0 := h1r1_eq_zero_of_deriv_eq_smul_re_nonneg _ hzre hwp1
      have htr1 : u1'.traceZero = -vH.trace := by
        have ht := congrArg H1R1.traceZero hwp0
        rw [h1r1_t0_add', h1r1_t0_zero', ← vH.trace_eq_edge1_traceZero] at ht
        exact eq_neg_of_add_eq_zero_right ht
      rw [← mem_sigmaP_iff, ← det_charMatrixPos_eq_zero_iff hL hα hzre hz, det_charMatrixPos]
      by_contra hdet
      rw [neg_eq_zero, mul_eq_zero, mul_eq_zero, not_or, not_or] at hdet
      obtain ⟨⟨_, hne1⟩, hne2⟩ := hdet
      have hrel0 : (Complex.exp (z * L) - 1) * (c₀ - c₁ * Complex.exp (z * L)) = 0 := by
        dsimp only [c₀, c₁]
        linear_combination -(Complex.exp (z * L)) * (hv0 - hvL) +
          ((1 / 2 : ℂ) * (vH.edge2 - u2').traceZero) * hexp_inv
      have hc0_eq : c₀ = c₁ * Complex.exp (z * L) :=
        sub_eq_zero.1 ((mul_eq_zero.1 hrel0).resolve_left hne1)
      have hT_eq : c₁ * (((α : ℂ) + 3) * Complex.exp (z * L) - (1 - (α : ℂ))) = 0 := by
        rw [transmissionCond_iff, htr1, hu0, huL] at hT
        dsimp only [c₀, c₁] at hc0_eq ⊢
        linear_combination -(hT + ((1 + (α : ℂ)) * hv0) +
          (2 + (α : ℂ) - Complex.exp (-z * L)) * hc0_eq) +
          ((1 / 2 : ℂ) * (vH.edge2 + u2').traceZero) * hexp_inv
      have hc1 : c₁ = 0 := (mul_eq_zero.1 hT_eq).resolve_right hne2
      have hc0 : c₀ = 0 := by rw [hc0_eq, hc1, zero_mul]
      have hvt : vH.trace = 0 := by dsimp only [c₀, c₁] at hc0 hc1; rw [hv0, hc0, hc1, add_zero]
      exact hcoeff_zero hc1 hc0 hvt (Or.inl htr1) (Or.inl hwp0)
    · right
      have hzlt : z.re < 0 := not_le.1 hzre
      have hwm0 : vH.edge1 - u1' = 0 :=
        h1r1_eq_zero_of_deriv_eq_smul_re_nonneg _ (by simpa using hzlt.le) hwm1
      have htr1 : u1'.traceZero = vH.trace := by
        have ht := congrArg H1R1.traceZero hwm0
        rw [h1r1_t0_sub', h1r1_t0_zero', ← vH.trace_eq_edge1_traceZero] at ht
        exact (sub_eq_zero.1 ht).symm
      rw [← det_charMatrixNeg_eq_zero_iff hL hα hzlt, det_charMatrixNeg]
      by_contra hdet
      rw [mul_eq_zero, mul_eq_zero, not_or, not_or] at hdet
      obtain ⟨⟨_, hne1⟩, hne2⟩ := hdet
      have hrel0 : (Complex.exp (z * L) - 1) * (c₀ - c₁ * Complex.exp (z * L)) = 0 := by
        dsimp only [c₀, c₁]
        linear_combination -(Complex.exp (z * L)) * (hv0 - hvL) +
          ((1 / 2 : ℂ) * (vH.edge2 - u2').traceZero) * hexp_inv
      have hc0_eq : c₀ = c₁ * Complex.exp (z * L) :=
        sub_eq_zero.1 ((mul_eq_zero.1 hrel0).resolve_left hne1)
      have hT_eq : c₁ * (((α : ℂ) + 1) * Complex.exp (z * L) - (3 - (α : ℂ))) = 0 := by
        rw [transmissionCond_iff, htr1, hu0, huL] at hT
        dsimp only [c₀, c₁] at hc0_eq ⊢
        linear_combination -(hT - ((1 - (α : ℂ)) * hv0) +
          ((α : ℂ) - Complex.exp (-z * L)) * hc0_eq) +
          ((1 / 2 : ℂ) * (vH.edge2 + u2').traceZero) * hexp_inv
      have hc1 : c₁ = 0 := (mul_eq_zero.1 hT_eq).resolve_right hne2
      have hc0 : c₀ = 0 := by rw [hc0_eq, hc1, zero_mul]
      have hvt : vH.trace = 0 := by dsimp only [c₀, c₁] at hc0 hc1; rw [hv0, hc0, hc1, add_zero]
      exact hcoeff_zero hc1 hc0 hvt (Or.inr htr1) (Or.inr hwm0)
  · rintro (⟨n, hn, rfl⟩ | hmem)
    · exact ⟨eigenvectorSigmaP α L n, eigenvectorSigmaP_ne_zero α L hn,
        tadpoleOp_eigenvectorSigmaP α L n⟩
    · rw [mem_sigmaPAlpha_iff] at hmem
      obtain ⟨h1, n, rfl⟩ := hmem
      exact ⟨eigenvectorSigmaPAlpha α L h1 n, eigenvectorSigmaPAlpha_ne_zero α L h1 n,
        tadpoleOp_eigenvectorSigmaPAlpha α L h1 n⟩

/-- **Theorem 3.5 (`\label{th1}`)**: $i\mathbb{R} \cup \sigma_p(\mathcal{A}_\alpha) \subset
\sigma(\mathcal{A}_\alpha)$ for $\alpha \ge 0$. -/
theorem imAxis_union_pointSpectrum_subset_spectrum (α L : ℝ) [Fact (0 < L)] :
    (Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I) ∪ (tadpoleOp α L).pointSpectrum ⊆
      (tadpoleOp α L).spectrum := by
  rintro z (⟨lam, rfl⟩ | hz)
  · exact imAxis_subset_spectrum α L lam
  · exact (tadpoleOp α L).pointSpectrum_subset_spectrum hz

/-- **Geometric simplicity on $\Sigma_p$**: for $\alpha \ge 0$ and $n \in \mathbb{Z}^*$, every
$z_n$-eigenvector is a scalar multiple of `eigenvectorSigmaP α L n`. -/
theorem eigenvector_eq_smul_sigmaP {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {n : ℤ} (hn : n ≠ 0)
    {U : (tadpoleOp α L).domain} (hEig : tadpoleOp α L U = zP L n • (U : EnergySpace L)) :
    ∃ c : ℂ, (U : EnergySpace L) = c • (eigenvectorSigmaP α L n : EnergySpace L) := by
  have hL : 0 < L := Fact.out
  let z := zP L n
  have hz : z ≠ 0 := zP_ne_zero hL hn
  obtain ⟨vH, u1', u2', hv, hHat, _, _, hT, hwp1, hwm1, hrep, hv0, _, hu0, huL⟩ :=
    eigen_boundary_decomp hL hEig
  let c₁ : ℂ := (1 / 2 : ℂ) * (vH.edge2 + u2').traceZero
  let c₀ : ℂ := (1 / 2 : ℂ) * (vH.edge2 - u2').traceZero
  have hzre : 0 ≤ z.re := by simp [z]
  have hwp0 : vH.edge1 + u1' = 0 := h1r1_eq_zero_of_deriv_eq_smul_re_nonneg _ hzre hwp1
  have htr1 : u1'.traceZero = -vH.trace := by
    have ht := congrArg H1R1.traceZero hwp0
    rw [h1r1_t0_add', h1r1_t0_zero', ← vH.trace_eq_edge1_traceZero] at ht
    exact eq_neg_of_add_eq_zero_right ht
  have hexp : Complex.exp (z * L) = 1 := exp_zP_mul_L hL n
  have hexp_neg : Complex.exp (-z * L) = 1 := by
    rw [neg_mul, Complex.exp_neg, hexp, inv_one]
  have hvt : vH.trace = 0 := by
    rw [transmissionCond_iff, htr1, hu0, huL, hexp, hexp_neg] at hT
    have ha : (1 + (α : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : 1 + α ≠ 0)
    have hmul : (1 + (α : ℂ)) * vH.trace = 0 := by linear_combination -hT
    exact mul_eq_zero.1 hmul |>.resolve_left ha
  have hc01 : c₀ = -c₁ := by dsimp only [c₀, c₁]; linear_combination -hv0 + hvt
  let d : ℂ := (2 * Complex.I * c₁) / z
  refine ⟨d, ?_⟩
  have hv_eq : vH = d • (z • sigmaPUH L hL n) := by
    refine H1Graph.ext ?_ ?_
    · have hwmt : (vH.edge1 - u1').traceZero = 0 := by
        rw [h1r1_t0_sub', htr1, ← vH.trace_eq_edge1_traceZero, hvt]; ring
      have hwm0 : vH.edge1 - u1' = 0 := by
        refine EdgeHm.ext_one <| Lp.ext <| (vH.edge1 - u1').ae_eq_contRep.trans ?_
        rw [EdgeHm.val_zero]
        refine EventuallyEq.trans ?_ (Lp.coeFn_zero (E := ℂ) (p := 2) _).symm
        exact (ae_restrict_mem isOpen_Ioi.measurableSet).mono fun x hx ↦ by
          rw [h1r1_eq_traceZero_mul_exp _ (-z) hwm1 x hx.le, hwmt, zero_mul]
          simp only [Pi.zero_apply]
      have hv1_2 : (2 : ℂ) • vH.edge1 = 0 := by
        calc (2 : ℂ) • vH.edge1 = vH.edge1 + vH.edge1 := two_smul ℂ vH.edge1
          _ = (vH.edge1 + u1') + (vH.edge1 - u1') := by abel
          _ = 0 + 0 := by rw [hwp0, hwm0]
          _ = 0 := add_zero 0
      have hv1 : vH.edge1 = 0 := (smul_eq_zero.1 hv1_2).resolve_left two_ne_zero
      rw [hv1, H1Graph.edge1_smul, H1Graph.edge1_smul, sigmaPUH_edge1, smul_zero, smul_zero]
    · refine EdgeHm.ext_one <| Lp.ext <| (vH.edge2.ae_eq_contRep hL).trans ?_
      rw [H1Graph.edge2_smul, H1Graph.edge2_smul, sigmaPUH_edge2, EdgeHm.val_smul, EdgeHm.val_smul]
      refine EventuallyEq.trans ?_ ((Lp.coeFn_smul (E := ℂ) (p := 2) d _).trans <|
        ((Lp.coeFn_smul (E := ℂ) (p := 2) z _).trans
          (((sigmaPU2 L hL n).ae_eq_contRep hL).const_smul z)).const_smul d).symm
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hrep x (Ioo_subset_Icc_self hx), sigmaPU2_contRep hL n (Ioo_subset_Icc_self hx)]
      dsimp only [c₀, c₁] at hc01 ⊢
      have hsin : eigenvectorSigmaPFun L n x =
          (Complex.exp (z * x) - Complex.exp (-z * x)) / (2 * Complex.I) := by
        rw [eigenvectorSigmaPFun, Complex.sin]
        have he1 : (((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * ↑x) * Complex.I = z * ↑x := by
          rw [show z = zP L n from rfl, zP_def]; ring
        have he2 : -(((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * ↑x) * Complex.I = -(z * ↑x) := by
          linear_combination -he1
        rw [he1, he2, neg_mul]
        field_simp [Complex.I_ne_zero]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hzn : zP L n = z := rfl
      rw [hsin, hc01, hzn]
      dsimp only [d, c₀, c₁]; field_simp [hz, Complex.I_ne_zero]; ring
  exact energySpace_eq_smul_of_decomp hz hv hHat hv_eq

/-- **Geometric simplicity on $\Sigma_{p,\alpha}$**: for $\alpha > 1$, $\alpha \neq 3$, every
$z_n(\alpha)$-eigenvector is a scalar multiple of `eigenvectorSigmaPAlpha α L hα n`. -/
theorem eigenvector_eq_smul_sigmaPAlpha {α L : ℝ} [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n : ℤ)
    {U : (tadpoleOp α L).domain}
    (hEig : tadpoleOp α L U = zPAlpha α L n • (U : EnergySpace L)) :
    ∃ c : ℂ, (U : EnergySpace L) = c • (eigenvectorSigmaPAlpha α L hα n : EnergySpace L) := by
  have hL : 0 < L := Fact.out
  let z := zPAlpha α L n
  have hzlt : z.re < 0 := zPAlpha_re_neg hL hα n
  have hz : z ≠ 0 := zPAlpha_ne_zero hL hα n
  obtain ⟨vH, u1', u2', hv, hHat, hu1, _, _, _, hwm1, hrep, hv0, hvL, _, _⟩ :=
    eigen_boundary_decomp hL hEig
  let c₁ : ℂ := (1 / 2 : ℂ) * (vH.edge2 + u2').traceZero
  let c₀ : ℂ := (1 / 2 : ℂ) * (vH.edge2 - u2').traceZero
  have hwm0 : vH.edge1 - u1' = 0 :=
    h1r1_eq_zero_of_deriv_eq_smul_re_nonneg _ (by simpa using hzlt.le) hwm1
  have hu1_eq : u1' = vH.edge1 := (sub_eq_zero.1 hwm0).symm
  have hDeriv := congrArg (HatH1Graph.derivLM L) hHat
  rw [H1Graph.derivLM_toHatH1, map_smul] at hDeriv
  have hv1d : vH.edge1.deriv = z • vH.edge1.val := by
    have he1 := congrArg L2Graph.edge1 hDeriv
    rw [derivL2L_edge1', L2Graph.edge1_smul, ← hu1, H1R1.derivL_apply, hu1_eq] at he1
    exact he1
  have hv1_rep := h1r1_eq_traceZero_mul_exp vH.edge1 z hv1d
  have hexp : Complex.exp (z * L) = (3 - (α : ℂ)) / (1 + (α : ℂ)) :=
    exp_zPAlpha_mul_L hL hα n
  have h1a : 1 + (α : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hα.1] : 1 + α ≠ 0)
  have h3a : 3 - (α : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hα.2.symm
  have hexp_neg : Complex.exp (-z * L) = (1 + (α : ℂ)) / (3 - (α : ℂ)) := by
    rw [neg_mul, Complex.exp_neg, hexp, inv_div]
  have hlin : c₁ * (Complex.exp (z * L) - Complex.exp (-z * L)) =
      vH.trace * (1 - Complex.exp (-z * L)) := by
    dsimp only [c₁] at hv0 hvL ⊢
    linear_combination Complex.exp (-z * L) * hv0 - hvL
  rw [hexp, hexp_neg] at hlin
  have h2a_ne : (2 - 2 * (α : ℂ)) ≠ 0 := by
    have : 2 - 2 * α ≠ 0 := by linarith [hα.1]
    exact_mod_cast this
  have hmul_zero : (2 - 2 * (α : ℂ)) * (4 * c₁ - (1 + (α : ℂ)) * vH.trace) = 0 := by
    have hmul := congrArg ((1 + (α : ℂ)) * (3 - (α : ℂ)) * ·) hlin
    field_simp [h1a, h3a] at hmul
    dsimp only [c₁]
    linear_combination hmul
  have hc1_eq : c₁ = ((1 + (α : ℂ)) / 4) * vH.trace := by
    have hsub := (mul_eq_zero.1 hmul_zero).resolve_left h2a_ne
    linear_combination hsub / 4
  have hc0_eq : c₀ = ((3 - (α : ℂ)) / 4) * vH.trace := by
    dsimp only [c₀, c₁] at hv0 hc1_eq ⊢
    linear_combination -hv0 - hc1_eq
  let d : ℂ := vH.trace / z
  refine ⟨d, ?_⟩
  have hv_eq : vH = d • (z • sigmaPAlphaUH α L hL hα n) := by
    refine H1Graph.ext ?_ ?_
    · refine EdgeHm.ext_one <| Lp.ext <| vH.edge1.ae_eq_contRep.trans ?_
      rw [H1Graph.edge1_smul, H1Graph.edge1_smul, sigmaPAlphaUH_edge1, EdgeHm.val_smul,
        EdgeHm.val_smul]
      refine EventuallyEq.trans ?_ ((Lp.coeFn_smul (E := ℂ) (p := 2) d _).trans <|
        ((Lp.coeFn_smul (E := ℂ) (p := 2) z _).trans
          ((H1R1.exp (zPAlpha α L n) (zPAlpha_re_neg hL hα n)).ae_eq_contRep.const_smul
            z)).const_smul d).symm
      filter_upwards [ae_restrict_mem isOpen_Ioi.measurableSet] with x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hv1_rep x hx.le, ← vH.trace_eq_edge1_traceZero, H1R1.exp_contRep _ _ hx.le,
        show zPAlpha α L n = z from rfl]
      dsimp only [d]; field_simp [hz]
    · refine EdgeHm.ext_one <| Lp.ext <| (vH.edge2.ae_eq_contRep hL).trans ?_
      rw [H1Graph.edge2_smul, H1Graph.edge2_smul, sigmaPAlphaUH_edge2, EdgeHm.val_smul,
        EdgeHm.val_smul]
      refine EventuallyEq.trans ?_ ((Lp.coeFn_smul (E := ℂ) (p := 2) d _).trans <|
        ((Lp.coeFn_smul (E := ℂ) (p := 2) z _).trans
          ((expComboH1R2 hL (zPAlpha α L n) ((3 - (α : ℂ)) / 4)
            ((1 + (α : ℂ)) / 4)).ae_eq_contRep hL |>.const_smul z)).const_smul d).symm
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hrep x (Ioo_subset_Icc_self hx), expComboH1R2_contRep hL (zPAlpha α L n)
        ((3 - (α : ℂ)) / 4) ((1 + (α : ℂ)) / 4) (Ioo_subset_Icc_self hx),
        show zPAlpha α L n = z from rfl]
      dsimp only [c₀, c₁] at hc0_eq hc1_eq ⊢
      rw [hc0_eq, hc1_eq]
      dsimp only [d]; field_simp [hz]; ring
  exact energySpace_eq_smul_of_decomp hz hv hHat hv_eq

/-! ### 5. Algebraic Simplicity on $\Sigma_{p,\alpha}$ (Absence of Jordan Chains) -/

private def adjointSigmaPAlphaUH (α L : ℝ) (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    H1Graph L :=
  let zs := starRingEnd ℂ (zPAlpha α L n)
  let a : ℂ := (3 - (α : ℂ)) / 4
  let b : ℂ := (1 + (α : ℂ)) / 4
  let hzs_re : zs.re < 0 := by simpa only [zs, Complex.conj_re] using zPAlpha_re_neg hL hα n
  let u1 := H1R1.exp zs hzs_re
  let u2 := expComboH1R2 hL zs a b
  have hexp : Complex.exp (zs * L) = (3 - (α : ℂ)) / (1 + (α : ℂ)) := by
    have hconj : zs * (L : ℂ) = starRingEnd ℂ (zPAlpha α L n * L) := by simp [zs]
    rw [hconj, Complex.exp_conj, exp_zPAlpha_mul_L hL hα n]
    simp only [map_div₀, map_sub, map_add, map_one, map_ofNat, Complex.conj_ofReal]
  have h1a : 1 + (α : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hα.1] : 1 + α ≠ 0)
  have h3a : 3 - (α : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hα.2.symm
  have hexp_neg : Complex.exp (-zs * L) = (1 + (α : ℂ)) / (3 - (α : ℂ)) := by
    rw [neg_mul, Complex.exp_neg, hexp, inv_div]
  have hu20 : u2.traceZero = 1 := by
    rw [show u2 = expComboH1R2 hL zs a b from rfl, expComboH1R2_traceZero]; dsimp only [a, b]; ring
  have hu2L : u2.traceL = 1 := by
    rw [show u2 = expComboH1R2 hL zs a b from rfl, expComboH1R2_traceL, hexp, hexp_neg]
    dsimp only [a, b]; field_simp; ring
  H1Graph.mk u1 u2 (by rw [H1R1.exp_traceZero, hu20]) (by rw [H1R1.exp_traceZero, hu2L])

private theorem adjointSigmaPAlphaUH_edge1 (α L : ℝ) (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    (adjointSigmaPAlphaUH α L hL hα n).edge1 =
      H1R1.exp (starRingEnd ℂ (zPAlpha α L n))
        (by simpa only [Complex.conj_re] using zPAlpha_re_neg hL hα n) := by
  unfold adjointSigmaPAlphaUH; exact H1Graph.edge1_mk ..

private theorem adjointSigmaPAlphaUH_edge2 (α L : ℝ) (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    (adjointSigmaPAlphaUH α L hL hα n).edge2 =
      expComboH1R2 hL (starRingEnd ℂ (zPAlpha α L n)) ((3 - (α : ℂ)) / 4)
        ((1 + (α : ℂ)) / 4) := by
  unfold adjointSigmaPAlphaUH; exact H1Graph.edge2_mk ..

private theorem adjointSigmaPAlphaUH_trace (α L : ℝ) (hL : 0 < L) (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) :
    (adjointSigmaPAlphaUH α L hL hα n).trace = 1 := by
  unfold adjointSigmaPAlphaUH; rw [H1Graph.trace_mk, H1R1.exp_traceZero]

/-- Adjoint eigenvector $\Phi_n^* \in \mathcal{D}(\mathcal{A}_\alpha^*)$ with
$\mathcal{A}_\alpha^* \Phi_n^* = \overline{z_n(\alpha)} \Phi_n^*$. -/
private def adjointEigenvectorSigmaPAlpha (α L : ℝ) [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3)
    (n : ℤ) : (tadpoleOp (-α) L).domain :=
  let hL : 0 < L := Fact.out
  let zs := starRingEnd ℂ (zPAlpha α L n)
  let a : ℂ := (3 - (α : ℂ)) / 4
  let b : ℂ := (1 + (α : ℂ)) / 4
  let hzs_re : zs.re < 0 := by simpa only [zs, Complex.conj_re] using zPAlpha_re_neg hL hα n
  let uH := adjointSigmaPAlphaUH α L hL hα n
  let u1' : H1R1 := zs • H1R1.exp zs hzs_re
  let u2' := expComboDerivH1R2 hL zs a b
  let vH : H1Graph L := (-zs) • uH
  have h1 : u1'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge1 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge1, adjointSigmaPAlphaUH_edge1,
      H1R1.exp_deriv, EdgeHm.val_smul]
  have h2 : u2'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge2 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge2, adjointSigmaPAlphaUH_edge2]
    exact (expComboH1R2_deriv_eq hL zs a b).symm
  have hTrans : TransmissionCond (-α) u1' u2' vH := by
    have hexp : Complex.exp (zs * L) = (3 - (α : ℂ)) / (1 + (α : ℂ)) := by
      have hconj : zs * (L : ℂ) = starRingEnd ℂ (zPAlpha α L n * L) := by simp [zs]
      rw [hconj, Complex.exp_conj, exp_zPAlpha_mul_L hL hα n]
      simp only [map_div₀, map_sub, map_add, map_one, map_ofNat, Complex.conj_ofReal]
    have h1a : 1 + (α : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hα.1] : 1 + α ≠ 0)
    have h3a : 3 - (α : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hα.2.symm
    have hexp_neg : Complex.exp (-zs * L) = (1 + (α : ℂ)) / (3 - (α : ℂ)) := by
      rw [neg_mul, Complex.exp_neg, hexp, inv_div]
    rw [transmissionCond_iff, show u1' = zs • H1R1.exp zs hzs_re from rfl, h1r1_t0_smul',
      H1R1.exp_traceZero, mul_one, show vH = (-zs) • uH from rfl, H1Graph.trace_smul,
      adjointSigmaPAlphaUH_trace, smul_eq_mul, mul_one,
      show u2' = expComboDerivH1R2 hL zs a b from rfl, expComboDerivH1R2_traceZero,
      expComboDerivH1R2_traceL, hexp, hexp_neg, Complex.ofReal_neg]
    dsimp only [a, b]; field_simp; ring
  ⟨EnergySpace.mk (H1Graph.toHatH1 L uH) (H1Graph.toL2L L vH),
    (mem_tadpoleOp_domain_iff).2 ⟨vH, u1', u2', rfl, h1, h2, hTrans⟩⟩

private theorem tadpoleOp_adjointEigenvectorSigmaPAlpha (α L : ℝ) [Fact (0 < L)]
    (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    tadpoleOp (-α) L (adjointEigenvectorSigmaPAlpha α L hα n) =
      (-starRingEnd ℂ (zPAlpha α L n)) •
        (adjointEigenvectorSigmaPAlpha α L hα n : EnergySpace L) := by
  have hL : 0 < L := Fact.out
  let zs := starRingEnd ℂ (zPAlpha α L n)
  let a : ℂ := (3 - (α : ℂ)) / 4
  let b : ℂ := (1 + (α : ℂ)) / 4
  let hzs_re : zs.re < 0 := by simpa only [zs, Complex.conj_re] using zPAlpha_re_neg hL hα n
  let uH := adjointSigmaPAlphaUH α L hL hα n
  let u1' : H1R1 := zs • H1R1.exp zs hzs_re
  let u2' := expComboDerivH1R2 hL zs a b
  let vH : H1Graph L := (-zs) • uH
  have h1 : u1'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge1 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge1, adjointSigmaPAlphaUH_edge1,
      H1R1.exp_deriv, EdgeHm.val_smul]
  have h2 : u2'.val = (HatH1Graph.derivLM L (H1Graph.toHatH1 L uH)).edge2 := by
    rw [H1Graph.derivLM_toHatH1, H1Graph.derivL2L_edge2, adjointSigmaPAlphaUH_edge2]
    exact (expComboH1R2_deriv_eq hL zs a b).symm
  dsimp only [adjointEigenvectorSigmaPAlpha]
  rw [tadpoleOp_apply_eq _ rfl h1 h2]
  refine EnergySpace.ext ?_ ?_
  · rw [EnergySpace.first_mk, EnergySpace.first_smul, EnergySpace.first_mk, map_smul]
  · rw [EnergySpace.second_mk, EnergySpace.second_smul, EnergySpace.second_mk, map_smul]
    refine L2Graph.ext ?_ ?_
    · rw [L2Graph.edge1_mk, L2Graph.edge1_smul, map_smul, L2Graph.edge1_smul, toL2L_edge1',
        adjointSigmaPAlphaUH_edge1]
      have hzeq : starRingEnd ℂ (zPAlpha α L n) = zs := rfl
      rw [h1r1_exp_derivL zs hzs_re]
      simp only [smul_smul]
      exact congrArg (· • H1R1.valL (H1R1.exp zs hzs_re)) (by rw [hzeq, neg_mul_neg])
    · rw [L2Graph.edge2_mk, L2Graph.edge2_smul, map_smul, L2Graph.edge2_smul, toL2L_edge2',
        adjointSigmaPAlphaUH_edge2, H1R2.valL_apply]
      refine Lp.ext <| (expComboDerivH1R2_deriv_ae hL zs a b).trans ?_
      have hzeq : starRingEnd ℂ (zPAlpha α L n) = zs := rfl
      rw [hzeq]
      refine EventuallyEq.trans ?_ ((Lp.coeFn_smul (E := ℂ) (p := 2) (-zs) _).trans
        (((Lp.coeFn_smul (E := ℂ) (p := 2) (-zs) _).trans
          ((expComboH1R2 hL zs a b).ae_eq_contRep hL |>.const_smul (-zs))).const_smul
          (-zs))).symm
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [expComboH1R2_contRep hL zs a b (Ioo_subset_Icc_self hx)]; ring

private theorem inner_eigenvector_adjointEigenvector (α L : ℝ) [Fact (0 < L)]
    (hα : 1 < α ∧ α ≠ 3) (n : ℤ) :
    ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L),
      (adjointEigenvectorSigmaPAlpha α L hα n : EnergySpace L)⟫_ℂ =
      -((3 - (α : ℂ)) * (1 + (α : ℂ)) * (L : ℂ) / 4) * (starRingEnd ℂ (zPAlpha α L n)) ^ 2 := by
  have hL : 0 < L := Fact.out
  let z := zPAlpha α L n
  let zs := starRingEnd ℂ z
  let a : ℂ := (3 - (α : ℂ)) / 4
  let b : ℂ := (1 + (α : ℂ)) / 4
  have hzs_re : zs.re < 0 := by simpa only [zs, Complex.conj_re] using zPAlpha_re_neg hL hα n
  let uH := sigmaPAlphaUH α L hL hα n
  let uHs := adjointSigmaPAlphaUH α L hL hα n
  have hsplit : ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L),
      (adjointEigenvectorSigmaPAlpha α L hα n : EnergySpace L)⟫_ℂ =
      (⟪H1R1.derivL uH.edge1, H1R1.derivL uHs.edge1⟫_ℂ +
        ⟪H1R2.derivL L uH.edge2, H1R2.derivL L uHs.edge2⟫_ℂ) +
      (⟪H1R1.valL (z • uH).edge1, H1R1.valL ((-zs) • uHs).edge1⟫_ℂ +
        ⟪H1R2.valL L (z • uH).edge2, H1R2.valL L ((-zs) • uHs).edge2⟫_ℂ) := by
    dsimp only [eigenvectorSigmaPAlpha, adjointEigenvectorSigmaPAlpha]
    rw [EnergySpace.inner_eq, EnergySpace.first_mk, EnergySpace.first_mk,
      EnergySpace.second_mk, EnergySpace.second_mk, HatH1Graph.inner_eq,
      H1Graph.derivLM_toHatH1, H1Graph.derivLM_toHatH1, L2Graph.inner_eq, L2Graph.inner_eq,
      derivL2L_edge1', derivL2L_edge2', derivL2L_edge1', derivL2L_edge2',
      toL2L_edge1', toL2L_edge2', toL2L_edge1', toL2L_edge2']
  have hR1 : ⟪H1R1.derivL uH.edge1, H1R1.derivL uHs.edge1⟫_ℂ +
      ⟪H1R1.valL (z • uH).edge1, H1R1.valL ((-zs) • uHs).edge1⟫_ℂ = 0 := by
    have h1d : H1R1.derivL uH.edge1 = z • H1R1.valL uH.edge1 := by
      rw [H1R1.derivL_apply, H1R1.valL_apply, show uH = sigmaPAlphaUH α L hL hα n from rfl,
        sigmaPAlphaUH_edge1]
      exact H1R1.exp_deriv z _
    have h1ds : H1R1.derivL uHs.edge1 = zs • H1R1.valL uHs.edge1 := by
      rw [H1R1.derivL_apply, H1R1.valL_apply, show uHs = adjointSigmaPAlphaUH α L hL hα n from rfl,
        adjointSigmaPAlphaUH_edge1]
      exact H1R1.exp_deriv zs _
    have h2d : H1R1.valL (z • uH).edge1 = z • H1R1.valL uH.edge1 := by
      rw [H1Graph.edge1_smul, map_smul]
    have h2ds : H1R1.valL ((-zs) • uHs).edge1 = (-zs) • H1R1.valL uHs.edge1 := by
      rw [H1Graph.edge1_smul, map_smul]
    rw [h1d, h1ds, h2d, h2ds, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right]
    have hconj : starRingEnd ℂ z = zs := rfl
    rw [hconj]; ring
  have hd_val : (H1R2.valL L uH.edge2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ a * Complex.exp (-z * x) + b * Complex.exp (z * x) := by
    rw [H1R2.valL_apply]
    refine (uH.edge2.ae_eq_contRep hL).trans ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    rw [show uH = sigmaPAlphaUH α L hL hα n from rfl, sigmaPAlphaUH_edge2,
      expComboH1R2_contRep hL z a b (Ioo_subset_Icc_self hx)]
  have hds_val : (H1R2.valL L uHs.edge2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ a * Complex.exp (-zs * x) + b * Complex.exp (zs * x) := by
    rw [H1R2.valL_apply]
    refine (uHs.edge2.ae_eq_contRep hL).trans ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    rw [show uHs = adjointSigmaPAlphaUH α L hL hα n from rfl, adjointSigmaPAlphaUH_edge2,
      expComboH1R2_contRep hL zs a b (Ioo_subset_Icc_self hx)]
  have hd_der : (H1R2.derivL L uH.edge2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ z * (b * Complex.exp (z * x) - a * Complex.exp (-z * x)) := by
    have heq : H1R2.derivL L uH.edge2 = H1R2.valL L (expComboDerivH1R2 hL z a b) := by
      rw [H1R2.derivL_apply, H1R2.valL_apply, show uH = sigmaPAlphaUH α L hL hα n from rfl,
        sigmaPAlphaUH_edge2]
      exact expComboH1R2_deriv_eq hL z a b
    rw [heq, H1R2.valL_apply]
    refine ((expComboDerivH1R2 hL z a b).ae_eq_contRep hL).trans ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    exact expComboDerivH1R2_contRep hL z a b (Ioo_subset_Icc_self hx)
  have hds_der : (H1R2.derivL L uHs.edge2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ zs * (b * Complex.exp (zs * x) - a * Complex.exp (-zs * x)) := by
    have heq : H1R2.derivL L uHs.edge2 = H1R2.valL L (expComboDerivH1R2 hL zs a b) := by
      rw [H1R2.derivL_apply, H1R2.valL_apply, show uHs = adjointSigmaPAlphaUH α L hL hα n from rfl,
        adjointSigmaPAlphaUH_edge2]
      exact expComboH1R2_deriv_eq hL zs a b
    rw [heq, H1R2.valL_apply]
    refine ((expComboDerivH1R2 hL zs a b).ae_eq_contRep hL).trans ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    exact expComboDerivH1R2_contRep hL zs a b (Ioo_subset_Icc_self hx)
  have ha_conj : starRingEnd ℂ a = a := by
    dsimp only [a]; rw [show ((3 - (α : ℂ)) / 4) = (((3 - α) / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]
  have hb_conj : starRingEnd ℂ b = b := by
    dsimp only [b]; rw [show ((1 + (α : ℂ)) / 4) = (((1 + α) / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]
  have hi1 := L2.integrable_inner (𝕜 := ℂ) (H1R2.derivL L uH.edge2) (H1R2.derivL L uHs.edge2)
  have hi2 := L2.integrable_inner (𝕜 := ℂ) (H1R2.valL L (z • uH).edge2)
    (H1R2.valL L ((-zs) • uHs).edge2)
  have hR2_sum : ⟪H1R2.derivL L uH.edge2, H1R2.derivL L uHs.edge2⟫_ℂ +
      ⟪H1R2.valL L (z • uH).edge2, H1R2.valL L ((-zs) • uHs).edge2⟫_ℂ =
      -((3 - (α : ℂ)) * (1 + (α : ℂ)) * (L : ℂ) / 4) * zs ^ 2 := by
    rw [L2.inner_def, L2.inner_def, ← integral_add hi1 hi2]
    have hd_v2 : (H1R2.valL L (z • uH).edge2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ z * (a * Complex.exp (-z * x) + b * Complex.exp (z * x)) := by
      rw [H1Graph.edge2_smul, map_smul]
      exact (Lp.coeFn_smul (E := ℂ) (p := 2) z _).trans (hd_val.mono fun _ hx ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hx])
    have hds_v2 : (H1R2.valL L ((-zs) • uHs).edge2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ (-zs) * (a * Complex.exp (-zs * x) + b * Complex.exp (zs * x)) := by
      rw [H1Graph.edge2_smul, map_smul]
      exact (Lp.coeFn_smul (E := ℂ) (p := 2) (-zs) _).trans (hds_val.mono fun _ hx ↦ by
        dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hx])
    have hcongr : ∫ x in Ioo 0 L, (⟪(H1R2.derivL L uH.edge2 : ℝ → ℂ) x,
          (H1R2.derivL L uHs.edge2 : ℝ → ℂ) x⟫_ℂ +
        ⟪(H1R2.valL L (z • uH).edge2 : ℝ → ℂ) x,
          (H1R2.valL L ((-zs) • uHs).edge2 : ℝ → ℂ) x⟫_ℂ) =
        ∫ _ in Ioo 0 L, (-4 * a * b * zs ^ 2) := by
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hd_der,
        (ae_restrict_iff' measurableSet_Ioo).1 hds_der,
        (ae_restrict_iff' measurableSet_Ioo).1 hd_v2,
        (ae_restrict_iff' measurableSet_Ioo).1 hds_v2] with x h1 h2 h3 h4 hx
      rw [h1 hx, h2 hx, h3 hx, h4 hx, RCLike.inner_apply, RCLike.inner_apply]
      have hconj_z : starRingEnd ℂ z = zs := rfl
      simp only [map_mul, map_sub, map_add, ha_conj, hb_conj, ← Complex.exp_conj, map_neg,
        Complex.conj_ofReal, hconj_z]
      have hexp1 : Complex.exp (zs * (x : ℂ)) * Complex.exp (-zs * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (-4 * a * b * zs ^ 2) * hexp1
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hL.le, Complex.real_smul]
    dsimp only [a, b]; ring
  linear_combination hsplit + hR1 + hR2_sum

/-- Biorthogonal pairing $\langle \Phi_n, \Phi_n^* \rangle_{\mathcal{H}} \ne 0$, proving
algebraic simplicity (no Jordan chains of length $\ge 2$) on $\Sigma_{p,\alpha}$. -/
theorem no_jordan_chain_sigmaPAlpha {α L : ℝ} [Fact (0 < L)] (hα : 1 < α ∧ α ≠ 3) (n : ℤ)
    {U W : (tadpoleOp α L).domain}
    (hU : tadpoleOp α L U - zPAlpha α L n • (U : EnergySpace L) = (W : EnergySpace L))
    (hW : tadpoleOp α L W = zPAlpha α L n • (W : EnergySpace L)) :
    (W : EnergySpace L) = 0 := by
  have hL : 0 < L := Fact.out
  obtain ⟨c, hc⟩ := eigenvector_eq_smul_sigmaPAlpha hα n hW
  let Φs := adjointEigenvectorSigmaPAlpha α L hα n
  have hgraph : ((Φs : EnergySpace L),
      starRingEnd ℂ (zPAlpha α L n) • (Φs : EnergySpace L)) ∈ (tadpoleOp α L).adjoint.graph := by
    rw [tadpoleOp_adjoint_eq, LinearPMap.mem_graph_iff]
    refine ⟨Φs, rfl, ?_⟩
    change -(tadpoleOp (-α) L Φs) = _
    rw [tadpoleOp_adjointEigenvectorSigmaPAlpha, neg_smul, neg_neg]
  obtain ⟨Φs', hΦs'_eq, hΦs'_adj⟩ := (LinearPMap.mem_graph_iff _).1 hgraph
  dsimp only at hΦs'_eq hΦs'_adj
  have hfa : ⟪(Φs : EnergySpace L), tadpoleOp α L U⟫_ℂ =
      zPAlpha α L n * ⟪(Φs : EnergySpace L), (U : EnergySpace L)⟫_ℂ := by
    rw [← hΦs'_eq, ← LinearPMap.adjoint_isFormalAdjoint dense_tadpoleOpDomain Φs' U, hΦs'_adj,
      inner_smul_left, starRingEnd_self_apply, hΦs'_eq]
  have horth : ⟪(Φs : EnergySpace L), (W : EnergySpace L)⟫_ℂ = 0 := by
    rw [← hU, inner_sub_right, hfa, inner_smul_right, sub_self]
  rw [hc, inner_smul_right, ← inner_conj_symm] at horth
  have hpair : ⟪(eigenvectorSigmaPAlpha α L hα n : EnergySpace L),
      (Φs : EnergySpace L)⟫_ℂ ≠ 0 := by
    rw [inner_eigenvector_adjointEigenvector]
    have h3a : (3 - (α : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hα.2.symm
    have h1a : (1 + (α : ℂ)) ≠ 0 := by exact_mod_cast (by linarith [hα.1] : 1 + α ≠ 0)
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
    have hzs : starRingEnd ℂ (zPAlpha α L n) ≠ 0 :=
      (map_ne_zero _).2 (zPAlpha_ne_zero hL hα n)
    refine mul_ne_zero (neg_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero h3a h1a) hLc)
      (by norm_num))) (pow_ne_zero 2 hzs)
  have hc0 : c = 0 := (mul_eq_zero.1 horth).resolve_right ((map_ne_zero _).2 hpair)
  rw [hc, hc0, zero_smul]

end Papers.arxiv_2404_18295
