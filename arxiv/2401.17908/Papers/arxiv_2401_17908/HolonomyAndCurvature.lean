module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, "Duality of quantum
   geometries", arXiv:2401.17908 (v1), https://arxiv.org/abs/2401.17908. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17908.VectorPotential
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PaperLib.Analysis.Calculus.PeanoTaylor.Basic

/-!
# Force Field Tensor, Holonomy Operators, Curvature, and Dual Field Operators

This module formalizes composed infinitesimal coordinate parallel transport, holonomy operators
`H_{pq}` and the antisymmetric force field tensor `F_{pq}`, their commutator gap relation,
covariant derivatives of the vector potential, vanishing holonomy for product-form connections,
second-order Peano expansions of open-rectangle and closed-loop holonomy, the curvature
commutator relation, and the dual vector potential and dual holonomy conjugation formulas from
Jan Naudts, *Duality of quantum geometries* (`arXiv:2401.17908v1`). All results are proved under
standard Lean axioms.

## Main declarations

- `composedTransportDiff`, `holonomyOp`, `forceFieldTensor`,
  `holonomyOp_eq_forceField_sub_commutator`, `forceFieldTensor_eq_commutator_of_holonomyOp_eq_zero`,
  `holonomyOp_antisymm`, `covDerivCoord_vectorPotential`, `holonomyOp_eq_zero_of_isProductForm`.
- `composedTransportDiff_expansion`, `closedLoopTransport`, `closedLoopTransport_expansion`.
- `curvatureOp`, `curvatureOp_mul_I_hbar_of_gap`, `curvatureOp_mul_I_hbar`,
  `curvatureOp_eq_zero_of_holonomyOp_eq_zero`.
- `dual_vectorPotential_rel`, `dualConnection_vectorPotential_rel`,
  `composedTransportDiff_dual_of_isUnitary`, `dual_holonomyOp_conj`,
  `holonomyOp_dual_eq_zero_iff`, `dualConnection_holonomyOp_conj`.

## Source correspondence

Corresponds to `alpha_arxiv_v3.tex` (`arXiv:2401.17908v1`):
- Force field and holonomy operators: `sect:forcefield`, `field:force:twopaths`, `qg:H:def`,
  `field:aft:gap`, `field:force:antisymm`, `field:qvp:nablaAp`, `force:prop:prodvan`.
- Infinitesimal holonomy expansion: `sect:infhol`, `infhol:prop:exp`, `qg:H:exp`, `infholclosloop`.
- Curvature commutator: `field:curv:prop`.
- Dual field operators: `dualop:prop:rel`, `i:fields:dualAdef`, `inf:prop:duallyflat`.

## Formalization Notes

In `infhol:prop:exp` (`qg:H:exp`) and `infholclosloop`, the factor `-(i / ℏ)` from dividing
`qg:H:def` by `i ℏ` is omitted and the remainder is written `o(s) + o(t)`. Here
`composedTransportDiff_expansion` and `closedLoopTransport_expansion` establish the exact
second-order Peano expansions with coefficient `-(i / ℏ)` and remainder `o(‖(s, t)‖²)`; see
`README.md#formalization-notes` and `HolonomyWitness.lean`.
-/

@[expose] public section

open Asymptotics Filter Topology

namespace Papers.arxiv_2401_17908

/-! ### 1. Private Calculus and Algebraic Helpers -/

section Helpers
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma neg_I_div_mul_I_mul' {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    -(Complex.I / (ℏ : ℂ)) * (Complex.I * (ℏ : ℂ)) = 1 := by
  field_simp [Complex.ofReal_ne_zero.mpr hℏ]; simp [Complex.I_sq]

private lemma I_mul_mul_neg_I_div' {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    (Complex.I * (ℏ : ℂ)) * (-(Complex.I / (ℏ : ℂ))) = 1 := by
  rw [mul_comm, neg_I_div_mul_I_mul' hℏ]

private lemma I_div_mul_I_div {ℏ : ℝ} :
    (Complex.I / (ℏ : ℂ)) * (Complex.I / (ℏ : ℂ)) = -((1 : ℂ) / ((ℏ : ℂ) ^ 2)) := by
  rw [div_mul_div_comm, Complex.I_mul_I, ← pow_two, neg_div]

private lemma hasDerivAt_mul_of_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {g f : ℝ → A} {f' : A} (hg : ContinuousAt g 0) (hf : HasDerivAt f f' 0) (hf0 : f 0 = 0) :
    HasDerivAt (fun t : ℝ ↦ g t * f t) (g 0 * f') 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine ((hg.tendsto.mono_left nhdsWithin_le_nhds).mul hf).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [slope, vsub_eq_sub, sub_zero, hf0, mul_zero, mul_smul_comm]

private lemma hasDerivAt_left {G : ℝ × ℝ → F} {s t : ℝ} (hG : DifferentiableAt ℝ G (s, t)) :
    HasDerivAt (fun u : ℝ ↦ G (u, t)) (fderiv ℝ G (s, t) (1, 0)) s :=
  hG.hasFDerivAt.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s t))

private lemma deriv_left_eq_fderiv {G : ℝ × ℝ → F} {s t : ℝ} (hG : DifferentiableAt ℝ G (s, t)) :
    deriv (fun u : ℝ ↦ G (u, t)) s = fderiv ℝ G (s, t) (1, 0) := (hasDerivAt_left hG).deriv

private lemma deriv_right_eq_fderiv {G : ℝ × ℝ → F} {s t : ℝ} (hG : DifferentiableAt ℝ G (s, t)) :
    deriv (fun v : ℝ ↦ G (s, v)) t = fderiv ℝ G (s, t) (0, 1) :=
  (hG.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t))).deriv

private lemma diffAt_fderiv_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hf
    (by rfl)).differentiableAt_fderiv le_rfl

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x u : E) :
    HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
  simpa using (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const u)

private lemma continuousAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x u : E) :
    ContinuousAt (fun t : ℝ ↦ x + t • u) 0 := (hasDerivAt_line x u).continuousAt

private lemma hasDerivAt_fderiv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (u v : E) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • u) v) (fderiv ℝ (fderiv ℝ f) x u v) 0 := by
  have hev : HasFDerivAt (fun y : E ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) x)) (x + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hf.hasFDerivAt
  exact hev.comp_hasDerivAt 0 (hasDerivAt_line x u)

private lemma eventually_diffAt_fst {G : ℝ × ℝ → F} (hG : ContDiffAt ℝ 2 G (0, 0)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (s, 0) :=
  (continuousAt_id.prodMk continuousAt_const).eventually
    ((hG.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp))

private lemma eventually_diffAt_snd {G : ℝ × ℝ → F} (hG : ContDiffAt ℝ 2 G (0, 0)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (0, t) :=
  (continuousAt_const.prodMk continuousAt_id).eventually
    ((hG.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp))

private lemma hasDerivAt_deriv_right_of_contDiffAt {G : ℝ × ℝ → F} (hG : ContDiffAt ℝ 2 G (0, 0)) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G (s, t)) 0)
      (fderiv ℝ (fderiv ℝ G) (0, 0) (1, 0) (0, 1)) 0 := by
  have hcongr : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G (s, t)) 0) =ᶠ[𝓝 (0 : ℝ)]
      (fun s : ℝ ↦ fderiv ℝ G ((0, 0) + s • ((1 : ℝ), (0 : ℝ))) (0, 1)) :=
    (eventually_diffAt_fst hG).mono fun s hs ↦ by
      dsimp only
      rw [show ((0 : ℝ), (0 : ℝ)) + s • ((1 : ℝ), (0 : ℝ)) = (s, 0) from by ext <;> simp,
        deriv_right_eq_fderiv hs]
  exact (hasDerivAt_fderiv_line (diffAt_fderiv_of_contDiffAt hG) (1, 0)
    (0, 1)).congr_of_eventuallyEq hcongr

private lemma hasDerivAt_deriv_left_of_contDiffAt {G : ℝ × ℝ → F} (hG : ContDiffAt ℝ 2 G (0, 0)) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ G (s, t)) 0)
      (fderiv ℝ (fderiv ℝ G) (0, 0) (0, 1) (1, 0)) 0 := by
  have hcongr : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ G (s, t)) 0) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ fderiv ℝ G ((0, 0) + t • ((0 : ℝ), (1 : ℝ))) (1, 0)) :=
    (eventually_diffAt_snd hG).mono fun t ht ↦ by
      dsimp only
      rw [show ((0 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) = (0, t) from by ext <;> simp,
        deriv_left_eq_fderiv ht]
  exact (hasDerivAt_fderiv_line (diffAt_fderiv_of_contDiffAt hG) (0, 1)
    (1, 0)).congr_of_eventuallyEq hcongr

private lemma deriv_deriv_comm {G : ℝ × ℝ → F} (hG : ContDiffAt ℝ 2 G (0, 0)) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G (s, t)) 0) 0 =
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ G (s, t)) 0) 0 := by
  rw [(hasDerivAt_deriv_right_of_contDiffAt hG).deriv,
    (hasDerivAt_deriv_left_of_contDiffAt hG).deriv]
  exact (hG.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma contDiffAt_axes_zero_isLittleO {G : ℝ × ℝ → F} (hG : ContDiffAt ℝ 2 G (0, 0))
    (hleft : ∀ᶠ t in 𝓝 (0 : ℝ), G (0, t) = 0) (hright : ∀ᶠ s in 𝓝 (0 : ℝ), G (s, 0) = 0) :
    (fun st : ℝ × ℝ ↦ G st - (st.1 * st.2) • deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G (s, t)) 0) 0)
      =o[𝓝 (0, 0)] (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2) := by
  have htaylor := (PaperLib.PeanoTaylor.ContDiffAt.iteratedDifferentiableAt hG
    (by rfl)).taylor_isLittleO (by norm_num : 1 ≤ 2)
  have hfd_diff := diffAt_fderiv_of_contDiffAt hG
  have h10 : fderiv ℝ G (0, 0) (1, 0) = 0 := by
    rw [← deriv_left_eq_fderiv (hG.differentiableAt (by simp)),
      Filter.EventuallyEq.deriv_eq hright, deriv_const]
  have h01 : fderiv ℝ G (0, 0) (0, 1) = 0 := by
    rw [← deriv_right_eq_fderiv (hG.differentiableAt (by simp)),
      Filter.EventuallyEq.deriv_eq hleft, deriv_const]
  have hfd0 : fderiv ℝ G (0, 0) = 0 := ContinuousLinearMap.ext fun p ↦ by
    rw [show p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp,
      map_add, map_smul, map_smul, h10, h01]; simp
  have h11 : fderiv ℝ (fderiv ℝ G) (0, 0) (1, 0) (1, 0) = 0 := by
    have hfd_s : (fun s : ℝ ↦ fderiv ℝ G ((0, 0) + s • ((1 : ℝ), (0 : ℝ))) (1, 0)) =ᶠ[𝓝 0]
        fun _ ↦ (0 : F) := by
      filter_upwards [eventually_diffAt_fst hG, eventually_eventually_nhds.mpr hright] with s h1 h2
      rw [show ((0 : ℝ), (0 : ℝ)) + s • ((1 : ℝ), (0 : ℝ)) = (s, 0) from by ext <;> simp,
        ← deriv_left_eq_fderiv h1, Filter.EventuallyEq.deriv_eq h2, deriv_const]
    rw [← (hasDerivAt_fderiv_line hfd_diff (1, 0) (1, 0)).deriv, hfd_s.deriv_eq, deriv_const]
  have h22 : fderiv ℝ (fderiv ℝ G) (0, 0) (0, 1) (0, 1) = 0 := by
    have hfd_t : (fun t : ℝ ↦ fderiv ℝ G ((0, 0) + t • ((0 : ℝ), (1 : ℝ))) (0, 1)) =ᶠ[𝓝 0]
        fun _ ↦ (0 : F) := by
      filter_upwards [eventually_diffAt_snd hG, eventually_eventually_nhds.mpr hleft] with t h1 h2
      rw [show ((0 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) = (0, t) from by ext <;> simp,
        ← deriv_right_eq_fderiv h1, Filter.EventuallyEq.deriv_eq h2, deriv_const]
    rw [← (hasDerivAt_fderiv_line hfd_diff (0, 1) (0, 1)).deriv, hfd_t.deriv_eq, deriv_const]
  have hsymm := (hG.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hsub0 : ∀ st : ℝ × ℝ, st - ((0 : ℝ), (0 : ℝ)) = st := fun st ↦ by ext <;> simp
  have hpoly : ∀ st : ℝ × ℝ, PaperLib.PeanoTaylor.peanoTaylorPoly G 2 (0, 0) st =
      (st.1 * st.2) • deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G (s, t)) 0) 0 := fun st ↦ by
    rw [PaperLib.PeanoTaylor.peanoTaylorPoly_two, hleft.self_of_nhds, hfd0, zero_apply, add_zero,
      zero_add, hsub0 st, (hasDerivAt_deriv_right_of_contDiffAt hG).deriv]
    conv_lhs =>
      rw [show st = st.1 • ((1 : ℝ), (0 : ℝ)) + st.2 • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp]
    simp only [map_add, map_smul, add_apply, smul_apply, h11, h22, hsymm, smul_zero, zero_add,
      add_zero, smul_smul]
    rw [mul_comm st.2 st.1, ← add_smul, smul_smul,
      show (2 : ℝ)⁻¹ * (st.1 * st.2 + st.1 * st.2) = st.1 * st.2 from by ring]
  simpa only [hsub0, hpoly] using htaylor

private lemma hasDerivAt_coordDeriv_line {n : ℕ} {X : EuclideanSpace ℝ (Fin n) → F}
    {θ : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X θ) (p q : Fin n) :
    HasDerivAt (fun t : ℝ ↦ coordDeriv X q (θ + t • coordVec n p))
      (fderiv ℝ (fderiv ℝ X) θ (coordVec n p) (coordVec n q)) 0 := by
  have hdiff_ev : ∀ᶠ φ in 𝓝 θ, DifferentiableAt ℝ X φ :=
    (hX.eventually (by simp)).mono fun φ hφ ↦ hφ.differentiableAt (by simp)
  have hdt : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ X (θ + t • coordVec n p) :=
    (continuousAt_line θ (coordVec n p)).eventually
      (by simpa only [zero_smul, add_zero] using hdiff_ev)
  have hcongr : (fun t : ℝ ↦ coordDeriv X q (θ + t • coordVec n p)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ fderiv ℝ X (θ + t • coordVec n p) (coordVec n q)) :=
    hdt.mono fun t ht ↦ coordDeriv_eq_fderiv ht.hasFDerivAt q
  exact (hasDerivAt_fderiv_line (diffAt_fderiv_of_contDiffAt hX) (coordVec n p)
    (coordVec n q)).congr_of_eventuallyEq hcongr

private lemma coordDeriv_comm {n : ℕ} {X : EuclideanSpace ℝ (Fin n) → F}
    {θ : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X θ) (p q : Fin n) :
    coordDeriv (coordDeriv X q) p θ = coordDeriv (coordDeriv X p) q θ := by
  rw [coordDeriv_def, (hasDerivAt_coordDeriv_line hX p q).deriv,
    coordDeriv_def, (hasDerivAt_coordDeriv_line hX q p).deriv]
  exact (hX.isSymmSndFDerivAt (by simp)).eq (coordVec n p) (coordVec n q)

private lemma mem_domain_nhds_prod {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} {M : QuantumManifold H n} {θ : EuclideanSpace ℝ (Fin n)}
    (hθ : θ ∈ M.domain) (p q : Fin n) :
    ∀ᶠ st : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      θ + st.2 • coordVec n q ∈ M.domain ∧ θ + st.1 • coordVec n p ∈ M.domain ∧
        θ + st.1 • coordVec n p + st.2 • coordVec n q ∈ M.domain := by
  have hc1 : ContinuousAt (fun st : ℝ × ℝ ↦ θ + st.2 • coordVec n q) (0, 0) :=
    continuousAt_const.add (continuousAt_snd.smul continuousAt_const)
  have hc2 : ContinuousAt (fun st : ℝ × ℝ ↦ θ + st.1 • coordVec n p) (0, 0) :=
    continuousAt_const.add (continuousAt_fst.smul continuousAt_const)
  have hc3 :
      ContinuousAt (fun st : ℝ × ℝ ↦ θ + st.1 • coordVec n p + st.2 • coordVec n q) (0, 0) :=
    hc2.add (continuousAt_snd.smul continuousAt_const)
  have ho : ∀ᶠ φ in 𝓝 θ, φ ∈ M.domain := M.isOpen_domain.mem_nhds hθ
  filter_upwards [hc1.eventually (by simpa only [zero_smul, add_zero] using ho),
    hc2.eventually (by simpa only [zero_smul, add_zero] using ho),
    hc3.eventually (by simpa only [zero_smul, add_zero] using ho)] with st ha hb hc
  exact ⟨ha, hb, hc⟩

end Helpers

/-! ### 2. Section 9: Composed Infinitesimal Transport, Holonomy, and Force Field Tensor -/

section ForceField
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ} {M : QuantumManifold H n}
local notation "Euc" => EuclideanSpace ℝ (Fin n)
local notation "Op" => H →L[ℂ] H

/-- Difference of parallel transport along the two infinitesimal coordinate paths from `θ` to
`θ + s • e_p + t • e_q`. -/
noncomputable def composedTransportDiff (C : QuantumConnection M) (θ : Euc) (p q : Fin n)
    (s t : ℝ) : Op :=
  @dite _ (θ ∈ M.domain ∧ θ + t • coordVec n q ∈ M.domain ∧ θ + s • coordVec n p ∈ M.domain)
    (Classical.propDecidable _)
    (fun h ↦ C.transport (coordPath M h.2.1 p) s 0 * C.transport (coordPath M h.1 q) t 0 -
      C.transport (coordPath M h.2.2 q) t 0 * C.transport (coordPath M h.1 p) s 0) (fun _ ↦ 0)

/-- Definitional unfolding of `composedTransportDiff`. -/
theorem composedTransportDiff_def (C : QuantumConnection M) (θ : Euc) (p q : Fin n) (s t : ℝ) :
    composedTransportDiff C θ p q s t =
      @dite _ (θ ∈ M.domain ∧ θ + t • coordVec n q ∈ M.domain ∧ θ + s • coordVec n p ∈ M.domain)
        (Classical.propDecidable _)
        (fun h ↦ C.transport (coordPath M h.2.1 p) s 0 * C.transport (coordPath M h.1 q) t 0 -
          C.transport (coordPath M h.2.2 q) t 0 * C.transport (coordPath M h.1 p) s 0)
        (fun _ ↦ 0) := rfl

/-- Evaluation of `composedTransportDiff` when all intermediate endpoints belong to `M.domain`. -/
theorem composedTransportDiff_of_mem (C : QuantumConnection M) {θ : Euc} (p q : Fin n) {s t : ℝ}
    (hθ : θ ∈ M.domain) (ht : θ + t • coordVec n q ∈ M.domain)
    (hs : θ + s • coordVec n p ∈ M.domain) :
    composedTransportDiff C θ p q s t =
      C.transport (coordPath M ht p) s 0 * C.transport (coordPath M hθ q) t 0 -
        C.transport (coordPath M hs q) t 0 * C.transport (coordPath M hθ p) s 0 := by
  rw [composedTransportDiff_def]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hθ, ht, hs⟩)

/-- Along `s = 0`, `composedTransportDiff` vanishes identically. -/
@[simp] theorem composedTransportDiff_zero_left (C : QuantumConnection M) (θ : Euc) (p q : Fin n)
    (t : ℝ) : composedTransportDiff C θ p q 0 t = 0 := by
  rw [composedTransportDiff_def]; split_ifs with h
  · rw [C.transport_self _ (zero_mem_coordPath_dom M h.2.1 p),
      C.transport_self _ (zero_mem_coordPath_dom M h.1 p), one_mul, mul_one,
      show coordPath M h.2.2 q = coordPath M h.1 q from by simp only [zero_smul, add_zero],
      sub_self]
  · rfl

/-- Along `t = 0`, `composedTransportDiff` vanishes identically. -/
@[simp] theorem composedTransportDiff_zero_right (C : QuantumConnection M) (θ : Euc) (p q : Fin n)
    (s : ℝ) : composedTransportDiff C θ p q s 0 = 0 := by
  rw [composedTransportDiff_def]; split_ifs with h
  · rw [C.transport_self _ (zero_mem_coordPath_dom M h.1 q),
      C.transport_self _ (zero_mem_coordPath_dom M h.2.2 q), one_mul, mul_one,
      show coordPath M h.2.1 p = coordPath M h.1 p from by simp only [zero_smul, add_zero],
      sub_self]
  · rfl

/-- Swapping `(p, s)` and `(q, t)` negates `composedTransportDiff`. -/
theorem composedTransportDiff_antisymm (C : QuantumConnection M) (θ : Euc) (p q : Fin n)
    (s t : ℝ) : composedTransportDiff C θ p q s t = -composedTransportDiff C θ q p t s := by
  by_cases h : θ ∈ M.domain ∧ θ + t • coordVec n q ∈ M.domain ∧ θ + s • coordVec n p ∈ M.domain
  · rw [composedTransportDiff_of_mem C p q h.1 h.2.1 h.2.2,
      composedTransportDiff_of_mem C q p h.1 h.2.2 h.2.1, neg_sub]
  · have h' : ¬ (θ ∈ M.domain ∧ θ + s • coordVec n p ∈ M.domain ∧
        θ + t • coordVec n q ∈ M.domain) := fun hh ↦ h ⟨hh.1, hh.2.2, hh.2.1⟩
    simp only [composedTransportDiff_def, h, h', ↓reduceDIte, neg_zero]

/-- Holonomy operator `H_{pq}(θ)` defined via the mixed derivative of `composedTransportDiff`. -/
noncomputable def holonomyOp (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n) (θ : Euc) : Op :=
  (Complex.I * ℏ) • deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) 0

/-- Definitional unfolding of `holonomyOp`. -/
theorem holonomyOp_def (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n) (θ : Euc) :
    holonomyOp C ℏ p q θ = (Complex.I * ℏ) •
      deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) 0 := rfl

/-- Antisymmetric force field tensor `F_{pq}(θ) = ∂_q A_p(θ) - ∂_p A_q(θ)`. -/
noncomputable def forceFieldTensor (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n)
    (θ : Euc) : Op :=
  coordDeriv (vectorPotential C ℏ p) q θ - coordDeriv (vectorPotential C ℏ q) p θ

/-- Definitional unfolding of `forceFieldTensor`. -/
theorem forceFieldTensor_def (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n) (θ : Euc) :
    forceFieldTensor C ℏ p q θ =
      coordDeriv (vectorPotential C ℏ p) q θ - coordDeriv (vectorPotential C ℏ q) p θ := rfl

/-- Antisymmetry of `forceFieldTensor`: `F_{pq}(θ) = -F_{qp}(θ)`. -/
theorem forceFieldTensor_antisymm (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n) (θ : Euc) :
    forceFieldTensor C ℏ p q θ = -forceFieldTensor C ℏ q p θ := by
  simp only [forceFieldTensor_def, neg_sub]

/-- Diagonal components of `forceFieldTensor` vanish: `F_{pp}(θ) = 0`. -/
@[simp] theorem forceFieldTensor_self (C : QuantumConnection M) (ℏ : ℝ) (p : Fin n) (θ : Euc) :
    forceFieldTensor C ℏ p p θ = 0 := by simp only [forceFieldTensor_def, sub_self]

private lemma leg_vectorPotential_diff_and_mixed (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p q : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hcd : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦
      @dite _ (θ + st.2 • coordVec n q ∈ M.domain) (Classical.propDecidable _)
        (fun ht ↦ C.transport (coordPath M ht p) st.1 0 * C.transport (coordPath M hθ q) st.2 0)
        (fun _ ↦ 0)) (0, 0)) :
    DifferentiableAt ℝ (fun t : ℝ ↦ vectorPotential C ℏ p (θ + t • coordVec n q)) 0 ∧
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        @dite _ (θ + t • coordVec n q ∈ M.domain) (Classical.propDecidable _)
          (fun ht ↦ C.transport (coordPath M ht p) s 0 * C.transport (coordPath M hθ q) t 0)
          (fun _ ↦ 0)) 0) 0 =
        (-(Complex.I / ℏ)) • coordDeriv (vectorPotential C ℏ p) q θ -
          ((1 : ℂ) / ((ℏ : ℂ) ^ 2)) • (vectorPotential C ℏ p θ * vectorPotential C ℏ q θ) := by
  let G : ℝ × ℝ → Op := fun st ↦
    @dite _ (θ + st.2 • coordVec n q ∈ M.domain) (Classical.propDecidable _)
      (fun ht ↦ C.transport (coordPath M ht p) st.1 0 * C.transport (coordPath M hθ q) st.2 0)
      (fun _ ↦ 0)
  have ho : ∀ᶠ φ in 𝓝 θ, φ ∈ M.domain := M.isOpen_domain.mem_nhds hθ
  have hmem_t : ∀ᶠ t in 𝓝 (0 : ℝ), θ + t • coordVec n q ∈ M.domain :=
    (continuousAt_line θ (coordVec n q)).eventually (by simpa only [zero_smul, add_zero] using ho)
  have hG0t : (fun t : ℝ ↦ C.transport (coordPath M hθ q) t 0) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ G (0, t)) := hmem_t.mono fun t ht ↦ by
    dsimp only [G]
    simp only [ht, ↓reduceDIte, C.transport_self _ (zero_mem_coordPath_dom M ht p), one_mul]
  have hAq : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ q) t 0) 0 :=
    ((hcd.differentiableAt (by simp)).comp 0
      ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)).congr_of_eventuallyEq hG0t
  have hAq_rev := (hasDerivAt_coordTransport_second C hℏ q hθ hAq).differentiableAt
  have hdiff_t : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (0, t) := eventually_diffAt_snd hcd
  have hAp_eq : (fun t : ℝ ↦ vectorPotential C ℏ p (θ + t • coordVec n q)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ (Complex.I * ℏ) • (fderiv ℝ G ((0, 0) + t • ((0 : ℝ), (1 : ℝ))) (1, 0) *
        C.transport (coordPath M hθ q) 0 t)) := by
    filter_upwards [hmem_t, hdiff_t] with t ht hdt
    have hp : ((0 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) = (0, t) := by ext <;> simp
    have hfac : (fun s : ℝ ↦ C.transport (coordPath M ht p) s 0) =
        fun s : ℝ ↦ G (s, t) * C.transport (coordPath M hθ q) 0 t := funext fun s ↦ by
      have hGt : G (s, t) =
          C.transport (coordPath M ht p) s 0 * C.transport (coordPath M hθ q) t 0 := by
        dsimp only [G]; simp only [ht, ↓reduceDIte]
      rw [hGt, mul_assoc, C.transport_mul_symm _ (show t ∈ (coordPath M hθ q).dom from ht)
        (zero_mem_coordPath_dom M hθ q), mul_one]
    rw [vectorPotential_of_mem C ℏ p ht, hfac, ((hasDerivAt_left hdt).mul_const _).deriv, hp]
  have hAp_q : DifferentiableAt ℝ (fun t : ℝ ↦ vectorPotential C ℏ p (θ + t • coordVec n q)) 0 :=
    (((hasDerivAt_fderiv_line (diffAt_fderiv_of_contDiffAt hcd) (0, 1)
      (1, 0)).fun_mul hAq_rev.hasDerivAt).const_smul
      (Complex.I * (ℏ : ℂ))).differentiableAt.congr_of_eventuallyEq hAp_eq
  refine ⟨hAp_q, ?_⟩
  have hinner : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ G (s, t)) 0) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ (-(Complex.I / ℏ)) •
        (vectorPotential C ℏ p (θ + t • coordVec n q) * C.transport (coordPath M hθ q) t 0)) := by
    filter_upwards [hmem_t, hdiff_t, hAp_eq] with t ht hdt hAp_t
    rw [deriv_left_eq_fderiv hdt, hAp_t,
      show ((0 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) = (0, t) from by ext <;> simp,
      smul_mul_assoc, smul_smul, neg_I_div_mul_I_mul' hℏ, one_smul, mul_assoc,
      C.transport_mul_symm _ (zero_mem_coordPath_dom M hθ q)
        (show t ∈ (coordPath M hθ q).dom from ht), mul_one]
  have hprod : HasDerivAt
      (fun t : ℝ ↦
        vectorPotential C ℏ p (θ + t • coordVec n q) * C.transport (coordPath M hθ q) t 0)
      (coordDeriv (vectorPotential C ℏ p) q θ * C.transport (coordPath M hθ q) 0 0 +
        vectorPotential C ℏ p (θ + (0 : ℝ) • coordVec n q) *
          ((-(Complex.I / ℏ)) • vectorPotential C ℏ q θ)) 0 :=
    hAp_q.hasDerivAt.fun_mul (hasDerivAt_coordTransport_first C hℏ q hθ hAq)
  have houter : HasDerivAt (fun t : ℝ ↦ (-(Complex.I / (ℏ : ℂ))) •
        (vectorPotential C ℏ p (θ + t • coordVec n q) * C.transport (coordPath M hθ q) t 0))
      ((-(Complex.I / (ℏ : ℂ))) •
        (coordDeriv (vectorPotential C ℏ p) q θ * C.transport (coordPath M hθ q) 0 0 +
          vectorPotential C ℏ p (θ + (0 : ℝ) • coordVec n q) *
            ((-(Complex.I / ℏ)) • vectorPotential C ℏ q θ))) 0 :=
    hprod.const_smul (-(Complex.I / (ℏ : ℂ)))
  change deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ G (s, t)) 0) 0 = _
  rw [hinner.deriv_eq, houter.deriv, C.transport_self _ (zero_mem_coordPath_dom M hθ q), mul_one,
    zero_smul, add_zero, smul_add, mul_smul_comm, smul_smul, neg_mul_neg, I_div_mul_I_div]
  simp only [neg_smul]; abel

/-- Holonomy gap relation: `H_{pq}(θ) = F_{pq}(θ) - (i / ℏ) [A_p(θ), A_q(θ)]`. -/
theorem holonomyOp_eq_forceField_sub_commutator (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p q : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hcd1 : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦
      @dite _ (θ + st.2 • coordVec n q ∈ M.domain) (Classical.propDecidable _)
        (fun ht ↦ C.transport (coordPath M ht p) st.1 0 * C.transport (coordPath M hθ q) st.2 0)
        (fun _ ↦ 0)) (0, 0))
    (hcd2 : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦
      @dite _ (θ + st.1 • coordVec n p ∈ M.domain) (Classical.propDecidable _)
        (fun hs ↦ C.transport (coordPath M hs q) st.2 0 * C.transport (coordPath M hθ p) st.1 0)
        (fun _ ↦ 0)) (0, 0)) :
    holonomyOp C ℏ p q θ = forceFieldTensor C ℏ p q θ -
      (Complex.I / ℏ) • commutator (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ) := by
  let G1 : ℝ × ℝ → Op := fun st ↦
    @dite _ (θ + st.2 • coordVec n q ∈ M.domain) (Classical.propDecidable _)
      (fun ht ↦ C.transport (coordPath M ht p) st.1 0 * C.transport (coordPath M hθ q) st.2 0)
      (fun _ ↦ 0)
  let G2 : ℝ × ℝ → Op := fun st ↦
    @dite _ (θ + st.1 • coordVec n p ∈ M.domain) (Classical.propDecidable _)
      (fun hs ↦ C.transport (coordPath M hs q) st.2 0 * C.transport (coordPath M hθ p) st.1 0)
      (fun _ ↦ 0)
  have hD_eq : (fun st : ℝ × ℝ ↦ composedTransportDiff C θ p q st.1 st.2) =ᶠ[𝓝 (0, 0)]
      (fun st : ℝ × ℝ ↦ G1 st - G2 st) := (mem_domain_nhds_prod hθ p q).mono fun st hst ↦ by
    dsimp only [G1, G2]; rw [composedTransportDiff_of_mem C p q hθ hst.1 hst.2.1]
    simp only [hst.1, hst.2.1, ↓reduceDIte]
  rw [nhds_prod_eq] at hD_eq
  have hdiff_s : ∀ {G : ℝ × ℝ → Op}, ContDiffAt ℝ 2 G (0, 0) →
      ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ ↦ G (s, t)) 0 := fun hG ↦
    (eventually_diffAt_fst hG).mono fun s hds ↦
      hds.comp 0 ((differentiableAt_const s).prodMk differentiableAt_id)
  have hinner_sub : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G1 (s, t)) 0 - deriv (fun t : ℝ ↦ G2 (s, t)) 0) := by
    filter_upwards [hD_eq.curry, hdiff_s hcd1, hdiff_s hcd2] with s hs h1 h2
    exact (Filter.EventuallyEq.deriv_eq hs).trans (h1.hasDerivAt.fun_sub h2.hasDerivAt).deriv
  have h1_val : deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G1 (s, t)) 0) 0 =
      (-(Complex.I / ℏ)) • coordDeriv (vectorPotential C ℏ p) q θ -
        ((1 : ℂ) / ((ℏ : ℂ) ^ 2)) • (vectorPotential C ℏ p θ * vectorPotential C ℏ q θ) := by
    rw [deriv_deriv_comm hcd1]; exact (leg_vectorPotential_diff_and_mixed C hℏ p q hθ hcd1).2
  have h2_val : deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ G2 (s, t)) 0) 0 =
      (-(Complex.I / ℏ)) • coordDeriv (vectorPotential C ℏ q) p θ -
        ((1 : ℂ) / ((ℏ : ℂ) ^ 2)) • (vectorPotential C ℏ q θ * vectorPotential C ℏ p θ) :=
    (leg_vectorPotential_diff_and_mixed C hℏ q p hθ
      (hcd2.comp (0, 0) (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffAt)).2
  rw [holonomyOp_def, hinner_sub.deriv_eq,
    ((hasDerivAt_deriv_right_of_contDiffAt hcd1).fun_sub
      (hasDerivAt_deriv_right_of_contDiffAt hcd2)).deriv,
    ← (hasDerivAt_deriv_right_of_contDiffAt hcd1).deriv,
    ← (hasDerivAt_deriv_right_of_contDiffAt hcd2).deriv,
    h1_val, h2_val, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    I_mul_mul_neg_I_div' hℏ, one_smul, one_smul,
    show (Complex.I * (ℏ : ℂ)) * ((1 : ℂ) / ((ℏ : ℂ) ^ 2)) = Complex.I / (ℏ : ℂ) from by
      field_simp [Complex.ofReal_ne_zero.mpr hℏ],
    forceFieldTensor_def, commutator_def, smul_sub]; abel

/-- When `H_{pq}(θ) = 0` under the gap relation, `F_{pq}(θ) = (i / ℏ) [A_p(θ), A_q(θ)]`. -/
theorem forceFieldTensor_eq_commutator_of_holonomyOp_eq_zero (C : QuantumConnection M) {ℏ : ℝ}
    (p q : Fin n) {θ : Euc}
    (hgap : holonomyOp C ℏ p q θ = forceFieldTensor C ℏ p q θ -
      (Complex.I / ℏ) • commutator (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ))
    (hH : holonomyOp C ℏ p q θ = 0) :
    forceFieldTensor C ℏ p q θ =
      (Complex.I / ℏ) • commutator (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ) := by
  rw [hH] at hgap; exact sub_eq_zero.mp hgap.symm

/-- Antisymmetry of `holonomyOp`: `H_{pq}(θ) = -H_{qp}(θ)` when `composedTransportDiff` is `C^2`
near `(0, 0)`. -/
theorem holonomyOp_antisymm (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n) (θ : Euc)
    (hcd : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦ composedTransportDiff C θ q p st.1 st.2) (0, 0)) :
    holonomyOp C ℏ p q θ = -holonomyOp C ℏ q p θ := by
  have heq : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) =
      fun s : ℝ ↦ -deriv (fun t : ℝ ↦ composedTransportDiff C θ q p t s) 0 := funext fun s ↦ by
    rw [show (fun t : ℝ ↦ composedTransportDiff C θ p q s t) =
      fun t : ℝ ↦ -composedTransportDiff C θ q p t s from
        funext fun t ↦ composedTransportDiff_antisymm C θ p q s t, deriv.fun_neg]
  rw [holonomyOp_def, holonomyOp_def, heq, deriv.fun_neg, smul_neg, deriv_deriv_comm hcd]

/-- Algebraic form of `[∇_q A_p]_θ = ∂_p A_q(θ) - H_{qp}(θ)` from the gap relation. -/
theorem covDerivCoord_vectorPotential_of_gap (C : QuantumConnection M) (ℏ : ℝ) (q p : Fin n)
    (θ : Euc) (hgap : holonomyOp C ℏ q p θ = forceFieldTensor C ℏ q p θ -
      (Complex.I / ℏ) • commutator (vectorPotential C ℏ q θ) (vectorPotential C ℏ p θ)) :
    covDerivCoord C ℏ q (vectorPotential C ℏ p) θ =
      coordDeriv (vectorPotential C ℏ q) p θ - holonomyOp C ℏ q p θ := by
  rw [covDerivCoord_def, hgap, forceFieldTensor_def]; abel

/-- Analytic form of `[∇_q A_p]_θ = ∂_p A_q(θ) - H_{qp}(θ)`. -/
theorem covDerivCoord_vectorPotential (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (q p : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hcd1 : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦
      @dite _ (θ + st.2 • coordVec n p ∈ M.domain) (Classical.propDecidable _)
        (fun ht ↦ C.transport (coordPath M ht q) st.1 0 * C.transport (coordPath M hθ p) st.2 0)
        (fun _ ↦ 0)) (0, 0))
    (hcd2 : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦
      @dite _ (θ + st.1 • coordVec n q ∈ M.domain) (Classical.propDecidable _)
        (fun hs ↦ C.transport (coordPath M hs p) st.2 0 * C.transport (coordPath M hθ q) st.1 0)
        (fun _ ↦ 0)) (0, 0)) :
    covDerivCoord C ℏ q (vectorPotential C ℏ p) θ =
      coordDeriv (vectorPotential C ℏ q) p θ - holonomyOp C ℏ q p θ :=
  covDerivCoord_vectorPotential_of_gap C ℏ q p θ
    (holonomyOp_eq_forceField_sub_commutator C hℏ q p hθ hcd1 hcd2)

/-- For a product-form connection, `composedTransportDiff` vanishes identically near `(0, 0)`. -/
theorem composedTransportDiff_eventuallyEq_zero_of_isProductForm (C : QuantumConnection M)
    {V : Euc → Op} (hP : IsProductForm C V) {θ : Euc} (hθ : θ ∈ M.domain) (p q : Fin n) :
    (fun st : ℝ × ℝ ↦ composedTransportDiff C θ p q st.1 st.2) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] 0 := by
  filter_upwards [mem_domain_nhds_prod hθ p q] with st hst
  have hcomm : θ + st.2 • coordVec n q + st.1 • coordVec n p =
      θ + st.1 • coordVec n p + st.2 • coordVec n q := by abel
  have hp1 : st.1 ∈ (coordPath M hst.1 p).dom := by
    change θ + st.2 • coordVec n q + st.1 • coordVec n p ∈ M.domain; rw [hcomm]; exact hst.2.2
  rw [composedTransportDiff_of_mem C p q hθ hst.1 hst.2.1,
    hP.2 _ hp1 (zero_mem_coordPath_dom M hst.1 p),
    hP.2 _ (show st.2 ∈ (coordPath M hθ q).dom from hst.1) (zero_mem_coordPath_dom M hθ q),
    hP.2 _ (show st.2 ∈ (coordPath M hst.2.1 q).dom from hst.2.2)
      (zero_mem_coordPath_dom M hst.2.1 q),
    hP.2 _ (show st.1 ∈ (coordPath M hθ p).dom from hst.2.1) (zero_mem_coordPath_dom M hθ p)]
  simp only [coordPath_apply, zero_smul, add_zero]
  rw [mul_assoc, ← mul_assoc (Ring.inverse (V (θ + st.2 • coordVec n q))),
    Ring.inverse_mul_cancel _ (hP.1 hst.1), one_mul,
    mul_assoc, ← mul_assoc (Ring.inverse (V (θ + st.1 • coordVec n p))),
    Ring.inverse_mul_cancel _ (hP.1 hst.2.1), one_mul, hcomm, sub_self]; rfl

/-- If a quantum connection is of the product form, then every holonomy operator `H_{pq}(θ)`
vanishes identically on `M.domain`. -/
theorem holonomyOp_eq_zero_of_isProductForm (C : QuantumConnection M) (ℏ : ℝ)
    {V : Euc → Op} (hP : IsProductForm C V) {θ : Euc} (hθ : θ ∈ M.domain) (p q : Fin n) :
    holonomyOp C ℏ p q θ = 0 := by
  have hev : (fun st : ℝ × ℝ ↦ composedTransportDiff C θ p q st.1 st.2) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
      fun _ ↦ (0 : Op) := composedTransportDiff_eventuallyEq_zero_of_isProductForm C hP hθ p q
  rw [nhds_prod_eq] at hev
  have hinner : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) =ᶠ[𝓝 0]
      fun _ ↦ (0 : Op) := hev.curry.mono fun s hs ↦
    (Filter.EventuallyEq.deriv_eq hs).trans (deriv_const 0 (0 : Op))
  rw [holonomyOp_def, hinner.deriv_eq, deriv_const, smul_zero]

/-! ### 3. Section 10: Infinitesimal Holonomy and Closed-Loop Expansion -/

/-- Second-order Peano expansion of `composedTransportDiff` with exact factor `-(i / ℏ)` and
remainder `o(‖(s, t)‖²)`. -/
theorem composedTransportDiff_expansion (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p q : Fin n) (θ : Euc)
    (hcd : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦ composedTransportDiff C θ p q st.1 st.2) (0, 0)) :
    (fun st : ℝ × ℝ ↦ composedTransportDiff C θ p q st.1 st.2 -
        ((-(Complex.I / (ℏ : ℂ))) * (st.1 : ℂ) * (st.2 : ℂ)) • holonomyOp C ℏ p q θ)
      =o[𝓝 ((0 : ℝ), (0 : ℝ))] (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2) := by
  have hbase := contDiffAt_axes_zero_isLittleO hcd
    (Eventually.of_forall fun t ↦ composedTransportDiff_zero_left C θ p q t)
    (Eventually.of_forall fun s ↦ composedTransportDiff_zero_right C θ p q s)
  have hcoeff : ∀ st : ℝ × ℝ,
      ((-(Complex.I / (ℏ : ℂ))) * (st.1 : ℂ) * (st.2 : ℂ)) • holonomyOp C ℏ p q θ =
        (st.1 * st.2) •
          deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) 0 := by
    intro st
    have hc : (-(Complex.I / (ℏ : ℂ)) * (st.1 : ℂ) * (st.2 : ℂ)) * (Complex.I * (ℏ : ℂ)) =
        ((st.1 * st.2 : ℝ) : ℂ) := by
      rw [show (-(Complex.I / (ℏ : ℂ)) * (st.1 : ℂ) * (st.2 : ℂ)) * (Complex.I * (ℏ : ℂ)) =
        (-(Complex.I / (ℏ : ℂ)) * (Complex.I * (ℏ : ℂ))) * ((st.1 : ℂ) * (st.2 : ℂ)) by ring,
        neg_I_div_mul_I_mul' hℏ, one_mul, Complex.ofReal_mul]
    rw [holonomyOp_def, smul_smul, hc, Complex.coe_smul]
  simpa only [hcoeff] using hbase

/-- Parallel transport around the closed coordinate rectangle
`θ → θ + t e_q → θ + s e_p + t e_q → θ + s e_p → θ`. -/
noncomputable def closedLoopTransport (C : QuantumConnection M) (θ : Euc) (p q : Fin n)
    (s t : ℝ) : Op :=
  @dite _ (θ ∈ M.domain ∧ θ + t • coordVec n q ∈ M.domain ∧ θ + s • coordVec n p ∈ M.domain)
    (Classical.propDecidable _)
    (fun h ↦ C.transport (coordPath M h.1 p) 0 s * C.transport (coordPath M h.2.2 q) 0 t *
      C.transport (coordPath M h.2.1 p) s 0 * C.transport (coordPath M h.1 q) t 0) (fun _ ↦ 1)

/-- Definitional unfolding of `closedLoopTransport`. -/
theorem closedLoopTransport_def (C : QuantumConnection M) (θ : Euc) (p q : Fin n) (s t : ℝ) :
    closedLoopTransport C θ p q s t =
      @dite _ (θ ∈ M.domain ∧ θ + t • coordVec n q ∈ M.domain ∧ θ + s • coordVec n p ∈ M.domain)
        (Classical.propDecidable _)
        (fun h ↦ C.transport (coordPath M h.1 p) 0 s * C.transport (coordPath M h.2.2 q) 0 t *
          C.transport (coordPath M h.2.1 p) s 0 * C.transport (coordPath M h.1 q) t 0)
        (fun _ ↦ 1) := rfl

/-- Evaluation of `closedLoopTransport` when all intermediate endpoints belong to `M.domain`. -/
theorem closedLoopTransport_of_mem (C : QuantumConnection M) {θ : Euc} (p q : Fin n) {s t : ℝ}
    (hθ : θ ∈ M.domain) (ht : θ + t • coordVec n q ∈ M.domain)
    (hs : θ + s • coordVec n p ∈ M.domain) :
    closedLoopTransport C θ p q s t =
      C.transport (coordPath M hθ p) 0 s * C.transport (coordPath M hs q) 0 t *
        C.transport (coordPath M ht p) s 0 * C.transport (coordPath M hθ q) t 0 := by
  rw [closedLoopTransport_def]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hθ, ht, hs⟩)

/-- Closed-loop parallel transport expansion:
`closedLoopTransport C θ p q s t = 1 - (i / ℏ) s t H_{pq}(θ) + o(‖(s, t)‖²)`. -/
theorem closedLoopTransport_expansion (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p q : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hcd : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦ composedTransportDiff C θ p q st.1 st.2) (0, 0))
    (hcont_p : ContinuousAt (fun s : ℝ ↦ C.transport (coordPath M hθ p) 0 s) 0)
    (hcont_q : ContinuousAt (fun st : ℝ × ℝ ↦
      @dite _ (θ + st.1 • coordVec n p ∈ M.domain) (Classical.propDecidable _)
        (fun hs ↦ C.transport (coordPath M hs q) 0 st.2) (fun _ ↦ 1)) (0, 0)) :
    (fun st : ℝ × ℝ ↦ closedLoopTransport C θ p q st.1 st.2 -
        (1 + ((-(Complex.I / (ℏ : ℂ))) * (st.1 : ℂ) * (st.2 : ℂ)) • holonomyOp C ℏ p q θ))
      =o[𝓝 ((0 : ℝ), (0 : ℝ))] (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2) := by
  let R : ℝ × ℝ → Op := fun st ↦ C.transport (coordPath M hθ p) 0 st.1 *
    @dite _ (θ + st.1 • coordVec n p ∈ M.domain) (Classical.propDecidable _)
      (fun hs ↦ C.transport (coordPath M hs q) 0 st.2) (fun _ ↦ 1)
  have hR0 : R (0, 0) = 1 := by
    have h0p : θ + (0 : ℝ) • coordVec n p ∈ M.domain := by simpa only [zero_smul, add_zero] using hθ
    dsimp only [R]; simp only [h0p, ↓reduceDIte,
      C.transport_self _ (zero_mem_coordPath_dom M hθ p),
      C.transport_self _ (zero_mem_coordPath_dom M h0p q), one_mul]
  have hcp : ContinuousAt (fun st : ℝ × ℝ ↦ C.transport (coordPath M hθ p) 0 st.1) (0, 0) :=
    ContinuousAt.comp' (g := fun s : ℝ ↦ C.transport (coordPath M hθ p) 0 s) hcont_p
      continuousAt_fst
  have hR_cont : ContinuousAt R (0, 0) := hcp.mul hcont_q
  let L : ℝ × ℝ → Op := fun st ↦
    ((-(Complex.I / (ℏ : ℂ))) * (st.1 : ℂ) * (st.2 : ℂ)) • holonomyOp C ℏ p q θ
  have hsplit : (fun st : ℝ × ℝ ↦ closedLoopTransport C θ p q st.1 st.2 - (1 + L st))
      =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (fun st : ℝ × ℝ ↦
        R st * (composedTransportDiff C θ p q st.1 st.2 - L st) + (R st - 1) * L st) := by
    filter_upwards [mem_domain_nhds_prod hθ p q] with st hst
    have hloop : closedLoopTransport C θ p q st.1 st.2 - 1 =
        R st * composedTransportDiff C θ p q st.1 st.2 := by
      rw [closedLoopTransport_of_mem C p q hθ hst.1 hst.2.1,
        composedTransportDiff_of_mem C p q hθ hst.1 hst.2.1]
      dsimp only [R]; simp only [hst.2.1, ↓reduceDIte, mul_sub]
      have hcancel : C.transport (coordPath M hθ p) 0 st.1 *
          C.transport (coordPath M hst.2.1 q) 0 st.2 *
            (C.transport (coordPath M hst.2.1 q) st.2 0 *
              C.transport (coordPath M hθ p) st.1 0) = 1 := by
        rw [mul_assoc, ← mul_assoc (C.transport (coordPath M hst.2.1 q) 0 st.2),
          C.transport_mul_symm _ (zero_mem_coordPath_dom M hst.2.1 q)
            (show st.2 ∈ (coordPath M hst.2.1 q).dom from hst.2.2), one_mul,
          C.transport_mul_symm _ (zero_mem_coordPath_dom M hθ p)
            (show st.1 ∈ (coordPath M hθ p).dom from hst.2.1)]
      rw [hcancel, ← mul_assoc]
    calc closedLoopTransport C θ p q st.1 st.2 - (1 + L st)
        = R st * composedTransportDiff C θ p q st.1 st.2 - L st := by rw [← hloop]; abel
      _ = R st * (composedTransportDiff C θ p q st.1 st.2 - L st) + (R st - 1) * L st := by
        rw [mul_sub, sub_mul, one_mul]; abel
  have h1 : (fun st : ℝ × ℝ ↦ R st * (composedTransportDiff C θ p q st.1 st.2 - L st))
      =o[𝓝 ((0 : ℝ), (0 : ℝ))] (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2) := by
    simpa only [one_mul] using
      (hR_cont.isBigO_one ℝ).mul_isLittleO (composedTransportDiff_expansion C hℏ p q θ hcd)
  have hR1_o :
      (fun st : ℝ × ℝ ↦ R st - 1) =o[𝓝 ((0 : ℝ), (0 : ℝ))] (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := by
    rw [isLittleO_one_iff]
    simpa only [hR0, sub_self] using hR_cont.tendsto.sub (tendsto_const_nhds (x := (1 : Op)))
  have hL_O : L =O[𝓝 ((0 : ℝ), (0 : ℝ))] (fun st : ℝ × ℝ ↦ ‖st‖ ^ 2) := by
    refine IsBigO.of_bound (‖-(Complex.I / (ℏ : ℂ))‖ * ‖holonomyOp C ℏ p q θ‖)
      (Eventually.of_forall fun st ↦ ?_)
    simp only [L, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (sq_nonneg ‖st‖)]
    have hprod : |st.1| * |st.2| ≤ ‖st‖ ^ 2 := by
      rw [sq]; exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_fst_le st)
        (by simpa [Real.norm_eq_abs] using norm_snd_le st) (abs_nonneg _) (norm_nonneg _)
    calc ‖-(Complex.I / (ℏ : ℂ))‖ * |st.1| * |st.2| * ‖holonomyOp C ℏ p q θ‖
        = (‖-(Complex.I / (ℏ : ℂ))‖ * ‖holonomyOp C ℏ p q θ‖) * (|st.1| * |st.2|) := by ring
      _ ≤ (‖-(Complex.I / (ℏ : ℂ))‖ * ‖holonomyOp C ℏ p q θ‖) * ‖st‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
  exact (h1.add (by simpa only [one_mul] using hR1_o.mul_isBigO hL_O)).congr'
    hsplit.symm EventuallyEq.rfl

/-! ### 4. Section 11: Operator-Valued Curvature Tensor -/

/-- Operator-valued curvature tensor `R_{pq} X = (∇_p ∇_q - ∇_q ∇_p) X`. -/
noncomputable def curvatureOp (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n) (X : Euc → Op)
    (θ : Euc) : Op :=
  covDerivCoord C ℏ p (covDerivCoord C ℏ q X) θ - covDerivCoord C ℏ q (covDerivCoord C ℏ p X) θ

/-- Definitional unfolding of `curvatureOp`. -/
theorem curvatureOp_def (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n) (X : Euc → Op)
    (θ : Euc) : curvatureOp C ℏ p q X θ = covDerivCoord C ℏ p (covDerivCoord C ℏ q X) θ -
      covDerivCoord C ℏ q (covDerivCoord C ℏ p X) θ := rfl

private lemma covDerivCoord_covDerivCoord_eq (C : QuantumConnection M) (ℏ : ℝ) (p q : Fin n)
    {X : Euc → Op} {θ : Euc}
    (hX_cd : DifferentiableAt ℝ (fun t : ℝ ↦ coordDeriv X q (θ + t • coordVec n p)) 0)
    (hX_p : DifferentiableAt ℝ (fun t : ℝ ↦ X (θ + t • coordVec n p)) 0)
    (hAq_p : DifferentiableAt ℝ (fun t : ℝ ↦ vectorPotential C ℏ q (θ + t • coordVec n p)) 0) :
    covDerivCoord C ℏ p (covDerivCoord C ℏ q X) θ =
      coordDeriv (coordDeriv X q) p θ +
        (Complex.I / ℏ) • commutator (coordDeriv (vectorPotential C ℏ q) p θ) (X θ) +
        (Complex.I / ℏ) • commutator (vectorPotential C ℏ q θ) (coordDeriv X p θ) +
        (Complex.I / ℏ) • commutator (vectorPotential C ℏ p θ) (coordDeriv X q θ) -
        ((1 : ℂ) / ((ℏ : ℂ) ^ 2)) •
          commutator (vectorPotential C ℏ p θ) (commutator (vectorPotential C ℏ q θ) (X θ)) := by
  let fAX : Euc → Op := fun φ ↦ vectorPotential C ℏ q φ * X φ
  let fXA : Euc → Op := fun φ ↦ X φ * vectorPotential C ℏ q φ
  have hAX := (hAq_p.hasDerivAt.fun_mul hX_p.hasDerivAt).differentiableAt
  have hXA := (hX_p.hasDerivAt.fun_mul hAq_p.hasDerivAt).differentiableAt
  have hcomm_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ commutator (vectorPotential C ℏ q (θ + t • coordVec n p))
        (X (θ + t • coordVec n p))) 0 := (hAX.hasDerivAt.fun_sub hXA.hasDerivAt).differentiableAt
  have hcomm_cd : coordDeriv (fun φ ↦ commutator (vectorPotential C ℏ q φ) (X φ)) p θ =
      commutator (coordDeriv (vectorPotential C ℏ q) p θ) (X θ) +
        commutator (vectorPotential C ℏ q θ) (coordDeriv X p θ) := by
    have hsub := coordDeriv_sub (f := fAX) (g := fXA) hAX hXA
    rw [show (fun φ ↦ fAX φ - fXA φ) = fun φ ↦ commutator (vectorPotential C ℏ q φ) (X φ) from rfl,
      coordDeriv_mul hAq_p hX_p, coordDeriv_mul hX_p hAq_p] at hsub
    rw [hsub, commutator_def, commutator_def]; abel
  rw [covDerivCoord_def, show covDerivCoord C ℏ q X = fun φ ↦
      coordDeriv X q φ + (Complex.I / ℏ) • commutator (vectorPotential C ℏ q φ) (X φ) from rfl,
    coordDeriv_add hX_cd (hcomm_diff.hasDerivAt.const_smul (Complex.I / (ℏ : ℂ))).differentiableAt,
    coordDeriv_smul _ hcomm_diff, hcomm_cd, commutator_add_right, commutator_smul_right, smul_add,
    smul_add, smul_smul, I_div_mul_I_div, neg_smul]; abel

/-- Curvature commutation relation assuming the holonomy gap identity:
`i ℏ (∇_p ∇_q - ∇_q ∇_p) X = [H_{pq}, X]`. -/
theorem curvatureOp_mul_I_hbar_of_gap (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p q : Fin n) {X : Euc → Op} {θ : Euc} (hX : ContDiffAt ℝ 2 X θ)
    (hAq_p : DifferentiableAt ℝ (fun t : ℝ ↦ vectorPotential C ℏ q (θ + t • coordVec n p)) 0)
    (hAp_q : DifferentiableAt ℝ (fun t : ℝ ↦ vectorPotential C ℏ p (θ + t • coordVec n q)) 0)
    (hgap : holonomyOp C ℏ p q θ = forceFieldTensor C ℏ p q θ -
      (Complex.I / ℏ) • commutator (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ)) :
    (Complex.I * ℏ) • curvatureOp C ℏ p q X θ = commutator (holonomyOp C ℏ p q θ) (X θ) := by
  have hdiff_ev := (hX.eventually (by simp)).mono fun φ hφ ↦ hφ.differentiableAt (by simp)
  have hX_dir : ∀ r : Fin n, DifferentiableAt ℝ (fun t : ℝ ↦ X (θ + t • coordVec n r)) 0 := fun r ↦
    ((by simpa only [zero_smul, add_zero] using (hX.differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt X (fderiv ℝ X θ) (θ + (0 : ℝ) • coordVec n r)).comp_hasDerivAt 0
      (hasDerivAt_line θ (coordVec n r))).differentiableAt
  have hX_cd : ∀ r s : Fin n,
      DifferentiableAt ℝ (fun t : ℝ ↦ coordDeriv X s (θ + t • coordVec n r)) 0 :=
    fun r s ↦ (hasDerivAt_coordDeriv_line hX r s).differentiableAt
  have hF_sub : commutator (coordDeriv (vectorPotential C ℏ q) p θ) (X θ) -
      commutator (coordDeriv (vectorPotential C ℏ p) q θ) (X θ) =
      -commutator (forceFieldTensor C ℏ p q θ) (X θ) := by
    simp only [forceFieldTensor_def, commutator_def, sub_mul, mul_sub]; abel
  have hstep : curvatureOp C ℏ p q X θ =
      (Complex.I / ℏ) • (-commutator (forceFieldTensor C ℏ p q θ) (X θ)) -
        ((1 : ℂ) / ((ℏ : ℂ) ^ 2)) •
          commutator (commutator (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ)) (X θ) := by
    rw [curvatureOp_def, covDerivCoord_covDerivCoord_eq C ℏ p q (hX_cd p q) (hX_dir p) hAq_p,
      covDerivCoord_covDerivCoord_eq C ℏ q p (hX_cd q p) (hX_dir q) hAp_q,
      coordDeriv_comm hX p q, ← hF_sub, ← commutator_jacobi, smul_sub, smul_sub]; abel
  have hcurv : curvatureOp C ℏ p q X θ =
      (-(Complex.I / ℏ)) • commutator (holonomyOp C ℏ p q θ) (X θ) := by
    rw [hstep, hgap, show forceFieldTensor C ℏ p q θ -
        (Complex.I / ℏ) • commutator (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ) =
        forceFieldTensor C ℏ p q θ +
          (-(Complex.I / ℏ)) • commutator (vectorPotential C ℏ p θ) (vectorPotential C ℏ q θ)
        from by rw [neg_smul, sub_eq_add_neg],
      commutator_add_left, commutator_smul_left, smul_add, smul_smul, neg_mul_neg, I_div_mul_I_div,
      neg_smul, smul_neg, neg_smul, sub_eq_add_neg]
  rw [hcurv, smul_smul, I_mul_mul_neg_I_div' hℏ, one_smul]

/-- Curvature commutation relation combined with the holonomy gap formula:
`i ℏ (∇_p ∇_q - ∇_q ∇_p) X = [H_{pq}, X]`. -/
theorem curvatureOp_mul_I_hbar (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p q : Fin n) {X : Euc → Op} {θ : Euc} (hθ : θ ∈ M.domain) (hX : ContDiffAt ℝ 2 X θ)
    (hcd1 : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦
      @dite _ (θ + st.2 • coordVec n q ∈ M.domain) (Classical.propDecidable _)
        (fun ht ↦ C.transport (coordPath M ht p) st.1 0 * C.transport (coordPath M hθ q) st.2 0)
        (fun _ ↦ 0)) (0, 0))
    (hcd2 : ContDiffAt ℝ 2 (fun st : ℝ × ℝ ↦
      @dite _ (θ + st.1 • coordVec n p ∈ M.domain) (Classical.propDecidable _)
        (fun hs ↦ C.transport (coordPath M hs q) st.2 0 * C.transport (coordPath M hθ p) st.1 0)
        (fun _ ↦ 0)) (0, 0)) :
    (Complex.I * ℏ) • curvatureOp C ℏ p q X θ = commutator (holonomyOp C ℏ p q θ) (X θ) :=
  curvatureOp_mul_I_hbar_of_gap C hℏ p q hX
    (leg_vectorPotential_diff_and_mixed C hℏ q p hθ
      (hcd2.comp (0, 0) (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffAt)).1
    (leg_vectorPotential_diff_and_mixed C hℏ p q hθ hcd1).1
    (holonomyOp_eq_forceField_sub_commutator C hℏ p q hθ hcd1 hcd2)

/-- Vanishing of the holonomy operator implies vanishing curvature. -/
theorem curvatureOp_eq_zero_of_holonomyOp_eq_zero (C : QuantumConnection M) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (p q : Fin n) {X : Euc → Op} {θ : Euc}
    (hcurv : (Complex.I * ℏ) • curvatureOp C ℏ p q X θ = commutator (holonomyOp C ℏ p q θ) (X θ))
    (hH : holonomyOp C ℏ p q θ = 0) : curvatureOp C ℏ p q X θ = 0 := by
  have h0 : (Complex.I * ℏ) • curvatureOp C ℏ p q X θ = 0 := by
    rw [hcurv, hH, commutator_def, zero_mul, mul_zero, sub_self]
  simpa only [smul_smul, neg_I_div_mul_I_mul' hℏ, one_smul, smul_zero] using
    congrArg (fun Y : Op ↦ (-(Complex.I / (ℏ : ℂ))) • Y) h0

/-! ### 5. Section 12: The Dual Field Operators -/

/-- Relation between the vector potential `A_p` of `C` and the vector potential `A^★_p` of any
dual connection `C'`: `T_θ A^★_p T_θ⁻¹ - T_θ⁻¹ A_p† T_θ = -i ℏ T_θ⁻¹ (∂_p T_θ²) T_θ⁻¹`. -/
theorem dual_vectorPotential_rel (C C' : QuantumConnection M) (hdual : IsDualConnection C C')
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) (p : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hC : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0)
    (hC' : DifferentiableAt ℝ (fun t : ℝ ↦ C'.transport (coordPath M hθ p) t 0) 0)
    (hT2 : DifferentiableAt ℝ (fun t : ℝ ↦ (M.metricOp (θ + t • coordVec n p)) ^ 2) 0) :
    M.metricOp θ * vectorPotential C' ℏ p θ * CFC.rpow (M.metricOp θ) (-1) -
        CFC.rpow (M.metricOp θ) (-1) * (vectorPotential C ℏ p θ).adjoint * M.metricOp θ =
      (-(Complex.I * ℏ)) • (CFC.rpow (M.metricOp θ) (-1) *
        coordDeriv (fun φ ↦ (M.metricOp φ) ^ 2) p θ * CFC.rpow (M.metricOp θ) (-1)) := by
  let γ := coordPath M hθ p
  have h0 : (0 : ℝ) ∈ γ.dom := zero_mem_coordPath_dom M hθ p
  have hrel : (fun t : ℝ ↦ (M.metricOp (θ + t • coordVec n p)) ^ 2 * C'.transport γ t 0) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ (C.transport γ 0 t).adjoint * (M.metricOp θ) ^ 2) := by
    filter_upwards [γ.isOpen_dom.mem_nhds h0] with t ht
    rw [show θ + t • coordVec n p = γ t from rfl, isDualConnection_transport_eq C C' hdual γ ht h0,
      dualTransportRaw_def, ← mul_assoc, ← mul_assoc,
      sq_mul_rpow_neg_two (M.isStrictlyPositive_metricOp (γ.mapsTo ht)), one_mul]
    simp only [γ, coordPath_apply, zero_smul, add_zero]
  have hlhs : HasDerivAt (fun t : ℝ ↦ (M.metricOp (θ + t • coordVec n p)) ^ 2 * C'.transport γ t 0)
      (coordDeriv (fun φ ↦ (M.metricOp φ) ^ 2) p θ * C'.transport γ 0 0 +
        (M.metricOp (θ + (0 : ℝ) • coordVec n p)) ^ 2 *
          ((-(Complex.I / (ℏ : ℂ))) • vectorPotential C' ℏ p θ)) 0 :=
    hT2.hasDerivAt.fun_mul (hasDerivAt_coordTransport_first C' hℏ p hθ hC')
  have hadj : HasDerivAt (fun t : ℝ ↦ (C.transport γ 0 t).adjoint)
      ((-(Complex.I / (ℏ : ℂ))) • (vectorPotential C ℏ p θ).adjoint) 0 := by
    have hs : star ((Complex.I / (ℏ : ℂ)) • vectorPotential C ℏ p θ) =
        (-(Complex.I / (ℏ : ℂ))) • (vectorPotential C ℏ p θ).adjoint := by
      rw [star_smul, ContinuousLinearMap.star_eq_adjoint, RCLike.star_def, map_div₀, Complex.conj_I,
        Complex.conj_ofReal, neg_div]
    simpa only [ContinuousLinearMap.star_eq_adjoint, hs] using
      (hasDerivAt_coordTransport_second C hℏ p hθ hC).star
  have heq := (hlhs.congr_of_eventuallyEq hrel.symm).unique (hadj.mul_const ((M.metricOp θ) ^ 2))
  rw [C'.transport_self γ h0, mul_one, zero_smul, add_zero, neg_smul, mul_neg, mul_smul_comm,
    neg_smul, neg_mul, smul_mul_assoc] at heq
  have hmid : (Complex.I / (ℏ : ℂ)) • ((M.metricOp θ) ^ 2 * vectorPotential C' ℏ p θ -
        (vectorPotential C ℏ p θ).adjoint * (M.metricOp θ) ^ 2) =
      coordDeriv (fun φ ↦ (M.metricOp φ) ^ 2) p θ := by
    rw [smul_sub]
    have hsub := congrArg (fun Z : Op ↦
      Z + (Complex.I / (ℏ : ℂ)) • ((M.metricOp θ) ^ 2 * vectorPotential C' ℏ p θ)) heq
    simpa only [add_assoc, neg_add_cancel, add_zero, neg_add_eq_sub] using hsub.symm
  have hsp := M.isStrictlyPositive_metricOp hθ
  have hTm : CFC.rpow (M.metricOp θ) (-1) * (M.metricOp θ) ^ 2 = M.metricOp θ := by
    rw [pow_two, ← mul_assoc, rpow_neg_one_mul hsp, one_mul]
  have hmT : (M.metricOp θ) ^ 2 * CFC.rpow (M.metricOp θ) (-1) = M.metricOp θ := by
    rw [pow_two, mul_assoc, mul_rpow_neg_one hsp, mul_one]
  have hconj := congrArg (fun Z : Op ↦
    (-(Complex.I * (ℏ : ℂ))) • (CFC.rpow (M.metricOp θ) (-1) * Z * CFC.rpow (M.metricOp θ) (-1)))
    hmid
  rw [mul_smul_comm, smul_mul_assoc, smul_smul,
    show (-(Complex.I * (ℏ : ℂ))) * (Complex.I / (ℏ : ℂ)) = 1 from by
      field_simp [Complex.ofReal_ne_zero.mpr hℏ]; simp [Complex.I_sq],
    one_smul, mul_sub, sub_mul, ← mul_assoc (CFC.rpow (M.metricOp θ) (-1)) ((M.metricOp θ) ^ 2),
    hTm, mul_assoc (CFC.rpow (M.metricOp θ) (-1)), mul_assoc (vectorPotential C ℏ p θ).adjoint, hmT,
    ← mul_assoc (CFC.rpow (M.metricOp θ) (-1))] at hconj
  exact hconj

/-- Specialization of the dual vector potential relation to `dualConnection C hmod`. -/
theorem dualConnection_vectorPotential_rel (C : QuantumConnection M)
    (hmod : ∀ ⦃θ⦄, θ ∈ M.domain → ∀ ⦃X⦄, X ∈ M.algebra θ →
      CFC.rpow (M.metricOp θ) (-2) * star X * (M.metricOp θ) ^ 2 ∈ M.algebra θ)
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) (p : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hC : DifferentiableAt ℝ (fun t : ℝ ↦ C.transport (coordPath M hθ p) t 0) 0)
    (hC' : DifferentiableAt ℝ
      (fun t : ℝ ↦ (dualConnection C hmod).transport (coordPath M hθ p) t 0) 0)
    (hT2 : DifferentiableAt ℝ (fun t : ℝ ↦ (M.metricOp (θ + t • coordVec n p)) ^ 2) 0) :
    M.metricOp θ * vectorPotential (dualConnection C hmod) ℏ p θ * CFC.rpow (M.metricOp θ) (-1) -
        CFC.rpow (M.metricOp θ) (-1) * (vectorPotential C ℏ p θ).adjoint * M.metricOp θ =
      (-(Complex.I * ℏ)) • (CFC.rpow (M.metricOp θ) (-1) *
        coordDeriv (fun φ ↦ (M.metricOp φ) ^ 2) p θ * CFC.rpow (M.metricOp θ) (-1)) :=
  dual_vectorPotential_rel C (dualConnection C hmod) (isDualConnection_dualConnection C hmod)
    hℏ p hθ hC hC' hT2

/-- Exact neighborhood identity relating `composedTransportDiff` of a dual connection `C'` and
a unitary connection `C`:
`D^★(s, t) = T_{θ + s e_p + t e_q}^{-2} * D(s, t) * T_θ²`. -/
theorem composedTransportDiff_dual_of_isUnitary (C C' : QuantumConnection M)
    (hU : IsUnitaryConnection C) (hdual : IsDualConnection C C') {θ : Euc} (hθ : θ ∈ M.domain)
    (p q : Fin n) {s t : ℝ} (ht : θ + t • coordVec n q ∈ M.domain)
    (hs : θ + s • coordVec n p ∈ M.domain)
    (hst : θ + s • coordVec n p + t • coordVec n q ∈ M.domain) :
    composedTransportDiff C' θ p q s t =
      CFC.rpow (M.metricOp (θ + s • coordVec n p + t • coordVec n q)) (-2) *
        composedTransportDiff C θ p q s t * (M.metricOp θ) ^ 2 := by
  have hcomm : θ + t • coordVec n q + s • coordVec n p =
      θ + s • coordVec n p + t • coordVec n q := by abel
  have hp1 : s ∈ (coordPath M ht p).dom := by
    change θ + t • coordVec n q + s • coordVec n p ∈ M.domain; rw [hcomm]; exact hst
  have hleg : ∀ (γ1 : ParamPath M) (u : ℝ) (hu : u ∈ γ1.dom) (h01 : (0 : ℝ) ∈ γ1.dom)
      (γ2 : ParamPath M) (v : ℝ) (hv : v ∈ γ2.dom) (h02 : (0 : ℝ) ∈ γ2.dom),
      γ1 0 = γ2 v → C'.transport γ1 u 0 * C'.transport γ2 v 0 =
        CFC.rpow (M.metricOp (γ1 u)) (-2) * (C.transport γ1 u 0 * C.transport γ2 v 0) *
          (M.metricOp (γ2 0)) ^ 2 := by
    intro γ1 u hu h01 γ2 v hv h02 hmid
    rw [isDualConnection_transport_eq C C' hdual γ1 hu h01,
      isDualConnection_transport_eq C C' hdual γ2 hv h02,
      dualTransportRaw_of_isUnitary C hU γ1 hu h01,
      dualTransportRaw_of_isUnitary C hU γ2 hv h02, hmid, mul_assoc, mul_assoc,
      ← mul_assoc ((M.metricOp (γ2 v)) ^ 2), ← mul_assoc ((M.metricOp (γ2 v)) ^ 2),
      sq_mul_rpow_neg_two (M.isStrictlyPositive_metricOp (γ2.mapsTo hv)), one_mul]
    simp only [mul_assoc]
  rw [composedTransportDiff_of_mem C' p q hθ ht hs, composedTransportDiff_of_mem C p q hθ ht hs,
    hleg _ s hp1 (zero_mem_coordPath_dom M ht p) _ t ht (zero_mem_coordPath_dom M hθ q)
      (by simp [coordPath_apply]),
    hleg _ t hst (zero_mem_coordPath_dom M hs q) _ s hs (zero_mem_coordPath_dom M hθ p)
      (by simp [coordPath_apply])]
  simp only [coordPath_apply, zero_smul, add_zero, hcomm, mul_sub, sub_mul]

/-- Dual holonomy conjugation for a unitary connection `C` and any dual connection `C'`:
`T_θ H^★_{pq}(θ) T_θ⁻¹ = T_θ⁻¹ H_{pq}(θ) T_θ`. -/
theorem dual_holonomyOp_conj (C C' : QuantumConnection M) (hU : IsUnitaryConnection C)
    (hdual : IsDualConnection C C') (ℏ : ℝ) (p q : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hT_cont : ∀ᶠ φ in 𝓝 θ, ContinuousAt (fun ψ ↦ CFC.rpow (M.metricOp ψ) (-2)) φ)
    (hD_t : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0)
    (hD_st : DifferentiableAt ℝ
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) 0) :
    M.metricOp θ * holonomyOp C' ℏ p q θ * CFC.rpow (M.metricOp θ) (-1) =
      CFC.rpow (M.metricOp θ) (-1) * holonomyOp C ℏ p q θ * M.metricOp θ := by
  let gT : Euc → Op := fun ψ ↦ CFC.rpow (M.metricOp ψ) (-2)
  have hrel : ∀ᶠ st : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), composedTransportDiff C' θ p q st.1 st.2 =
      gT (θ + st.1 • coordVec n p + st.2 • coordVec n q) *
        composedTransportDiff C θ p q st.1 st.2 * (M.metricOp θ) ^ 2 :=
    (mem_domain_nhds_prod hθ p q).mono fun st hst ↦
      composedTransportDiff_dual_of_isUnitary C C' hU hdual hθ p q hst.1 hst.2.1 hst.2.2
  rw [nhds_prod_eq] at hrel
  have hc_s := continuousAt_line θ (coordVec n p)
  have hT_cont_s : ∀ᶠ s in 𝓝 (0 : ℝ),
      ContinuousAt (fun t : ℝ ↦ gT (θ + s • coordVec n p + t • coordVec n q)) 0 :=
    (hc_s.eventually (by simpa only [zero_smul, add_zero] using hT_cont)).mono fun s hs ↦
      ContinuousAt.comp' (g := gT) (by simpa only [zero_smul, add_zero] using hs)
        (continuousAt_line (θ + s • coordVec n p) (coordVec n q))
  have hinner : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C' θ p q s t) 0) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ gT (θ + s • coordVec n p) *
        deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0 * (M.metricOp θ) ^ 2) := by
    filter_upwards [hrel.curry, hT_cont_s, hD_t] with s hrel_s hcs hds
    simpa only [zero_smul, add_zero] using (((hasDerivAt_mul_of_eq_zero hcs hds.hasDerivAt
      (composedTransportDiff_zero_right C θ p q s)).mul_const
      ((M.metricOp θ) ^ 2)).congr_of_eventuallyEq hrel_s).deriv
  have hT_cont0 : ContinuousAt (fun s : ℝ ↦ gT (θ + s • coordVec n p)) 0 :=
    ContinuousAt.comp' (g := gT) (by simpa only [zero_smul, add_zero] using hT_cont.self_of_nhds)
      hc_s
  have hD_st0 : deriv (fun t : ℝ ↦ composedTransportDiff C θ p q 0 t) 0 = 0 := by
    rw [show (fun t : ℝ ↦ composedTransportDiff C θ p q 0 t) = fun _ ↦ (0 : Op) from
      funext fun t ↦ composedTransportDiff_zero_left C θ p q t, deriv_const]
  have houter_eq : deriv (fun s : ℝ ↦ gT (θ + s • coordVec n p) *
      deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0 * (M.metricOp θ) ^ 2) 0 =
      CFC.rpow (M.metricOp θ) (-2) *
        deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) 0 *
        (M.metricOp θ) ^ 2 := by
    simpa only [gT, zero_smul, add_zero] using
      ((hasDerivAt_mul_of_eq_zero hT_cont0 hD_st.hasDerivAt hD_st0).mul_const
        ((M.metricOp θ) ^ 2)).deriv
  have hH_dual : holonomyOp C' ℏ p q θ =
      CFC.rpow (M.metricOp θ) (-2) * holonomyOp C ℏ p q θ * (M.metricOp θ) ^ 2 := by
    rw [holonomyOp_def, holonomyOp_def, hinner.deriv_eq, houter_eq, mul_smul_comm, smul_mul_assoc]
  have hsp := M.isStrictlyPositive_metricOp hθ
  have hL : M.metricOp θ * CFC.rpow (M.metricOp θ) (-2) = CFC.rpow (M.metricOp θ) (-1) := by
    nth_rw 1 [← rpow_one_eq_self hsp]; rw [rpow_mul_rpow hsp]; norm_num
  have hR : (M.metricOp θ) ^ 2 * CFC.rpow (M.metricOp θ) (-1) = M.metricOp θ := by
    rw [pow_two, mul_assoc, mul_rpow_neg_one hsp, mul_one]
  rw [hH_dual, ← mul_assoc (M.metricOp θ), ← mul_assoc (M.metricOp θ), hL,
    mul_assoc _ ((M.metricOp θ) ^ 2) (CFC.rpow (M.metricOp θ) (-1)), hR]

/-- For a unitary connection `C` and any dual connection `C'`, `H^★_{pq}(θ) = 0 ↔ H_{pq}(θ) = 0`. -/
theorem holonomyOp_dual_eq_zero_iff (C C' : QuantumConnection M) (hU : IsUnitaryConnection C)
    (hdual : IsDualConnection C C') (ℏ : ℝ) (p q : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hT_cont : ∀ᶠ φ in 𝓝 θ, ContinuousAt (fun ψ ↦ CFC.rpow (M.metricOp ψ) (-2)) φ)
    (hD_t : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0)
    (hD_st : DifferentiableAt ℝ
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) 0) :
    holonomyOp C' ℏ p q θ = 0 ↔ holonomyOp C ℏ p q θ = 0 := by
  have hconj := dual_holonomyOp_conj C C' hU hdual ℏ p q hθ hT_cont hD_t hD_st
  have hsp := M.isStrictlyPositive_metricOp hθ
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [h0, mul_zero, zero_mul] at hconj
    simpa only [mul_zero, zero_mul, ← mul_assoc (M.metricOp θ), mul_rpow_neg_one hsp, one_mul,
      mul_assoc _ (M.metricOp θ), mul_rpow_neg_one hsp, mul_one] using
      congrArg (fun Z : Op ↦ M.metricOp θ * Z * CFC.rpow (M.metricOp θ) (-1)) hconj.symm
  · rw [h0, mul_zero, zero_mul] at hconj
    simpa only [mul_zero, zero_mul, ← mul_assoc (CFC.rpow (M.metricOp θ) (-1)),
      rpow_neg_one_mul hsp, one_mul, mul_assoc _ (CFC.rpow (M.metricOp θ) (-1)),
      rpow_neg_one_mul hsp, mul_one] using
      congrArg (fun Z : Op ↦ CFC.rpow (M.metricOp θ) (-1) * Z * M.metricOp θ) hconj

/-- Specialization of dual holonomy conjugation to `dualConnection C hmod`. -/
theorem dualConnection_holonomyOp_conj (C : QuantumConnection M) (hU : IsUnitaryConnection C)
    (hmod : ∀ ⦃θ⦄, θ ∈ M.domain → ∀ ⦃X⦄, X ∈ M.algebra θ →
      CFC.rpow (M.metricOp θ) (-2) * star X * (M.metricOp θ) ^ 2 ∈ M.algebra θ)
    (ℏ : ℝ) (p q : Fin n) {θ : Euc} (hθ : θ ∈ M.domain)
    (hT_cont : ∀ᶠ φ in 𝓝 θ, ContinuousAt (fun ψ ↦ CFC.rpow (M.metricOp ψ) (-2)) φ)
    (hD_t : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0)
    (hD_st : DifferentiableAt ℝ
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦ composedTransportDiff C θ p q s t) 0) 0) :
    M.metricOp θ * holonomyOp (dualConnection C hmod) ℏ p q θ * CFC.rpow (M.metricOp θ) (-1) =
      CFC.rpow (M.metricOp θ) (-1) * holonomyOp C ℏ p q θ * M.metricOp θ :=
  dual_holonomyOp_conj C (dualConnection C hmod) hU (isDualConnection_dualConnection C hmod)
    ℏ p q hθ hT_cont hD_t hD_st

end ForceField

end Papers.arxiv_2401_17908
