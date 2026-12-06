module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumalya Joardar, Atibur Rahaman, "Twisted
   edge Laplacians on finite graphs from a K\"{a}hler structure", arXiv:2407.11400,
   https://arxiv.org/abs/2407.11400v1, DOI: https://doi.org/10.1016/j.geomphys.2025.105719.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11400.TwistedEdgeLaplacian
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm
public import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Twisted Holomorphic Dolbeault-Dirac Spectral Triple and Connes Distance

This module formalizes Section 5 of Joardar and
Rahaman (*Twisted Edge Laplacians on finite graphs from a Kähler structure*, `arXiv:2407.11400v1`)
under standard Lean axioms:

- `vertexRep`, `vertexRep_twistedDolbeaultEquiv`, `dolbeaultSpectralTriple`,
  `isCompact_dolbeaultSpectralTriple`: the finite-dimensional compact spectral triple
  $(C(V), \mathcal{H}, \mathcal{D})$ with $\mathcal{D} = \bar{\partial}_{\mathcal{E}} +
  \bar{\partial}_{\mathcal{E}}^\dagger$.
- `dolbeaultLipSeminorm`, `connesDist`, `connesDist_eq_sSup`, `vertexState`,
  `vertexState_mem_stateSpace`, `vertexState_mem_extremePoints_stateSpace`,
  `extremePoints_stateSpace_eq`: Connes' extended Lip-seminorm, the Monge-Kantorovich Connes
  distance and explicit supremum formula, and the vertex pure states of $C(V)$.
- `edgeOpToHilbert_baseDelBar_eq_id`, `commutator_dolbeaultSpectralTriple_eq_zero_potential`,
  `commutator_dolbeaultSpectralTriple_fst`, `commutator_dolbeaultSpectralTriple_snd`,
  `norm_commutator_dolbeaultSpectralTriple_le_one_iff`, `connesDist_indep_potential`: explicit
  operator formula for $[\mathcal{D}, \pi(f)]$ and independence of the potential $\zeta$.
- `connesDist_vertexState_succ`, `connesDist_vertexState_le_half`,
  `connesDist_vertexState_lt_top`: repaired `\label{connes-distance}` (requiring $2 \le n$ and
  nonempty outgoing edge sets $\forall \mu, \exists \nu, (\mu, \nu) \in E$) and `\label{diameter}`
  (requiring nonempty outgoing edge sets), plus explicit counterexamples for $n = 1$ and missing
  outgoing edges and a non-vacuity witness on the directed $3$-gon.
-/

public section

namespace Papers.arxiv_2407_11400

open MulOpposite QuantumKahler TauCeti
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexOrder

noncomputable section

/-! ### 1. Left `C(V)`-Representation and Twisted Dolbeault-Dirac Spectral Triple -/

private def edgeMult0CLM (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ) :
    EdgeHilbert n E →L[ℂ] EdgeHilbert n E :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (fun e : ↥E ↦ a e.1.1 * x e)
     map_add' := fun x y ↦ by
       ext e
       change a e.1.1 * (x e + y e) = a e.1.1 * x e + a e.1.1 * y e
       rw [mul_add]
     map_smul' := fun c x ↦ by
       ext e
       rw [RingHom.id_apply]
       change a e.1.1 * (c * x e) = c * (a e.1.1 * x e)
       ring } : EdgeHilbert n E →ₗ[ℂ] EdgeHilbert n E).toContinuousLinearMap

private lemma edgeMult0CLM_apply (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ)
    (x : EdgeHilbert n E) (e : ↥E) :
    edgeMult0CLM n E a x e = a e.1.1 * x e :=
  rfl

private def edgeMult1CLM (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ) :
    EdgeHilbert n E →L[ℂ] EdgeHilbert n E :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (fun e : ↥E ↦ a (e.1.1 + 1) * x e)
     map_add' := fun x y ↦ by
       ext e
       change a (e.1.1 + 1) * (x e + y e) = a (e.1.1 + 1) * x e + a (e.1.1 + 1) * y e
       rw [mul_add]
     map_smul' := fun c x ↦ by
       ext e
       rw [RingHom.id_apply]
       change a (e.1.1 + 1) * (c * x e) = c * (a (e.1.1 + 1) * x e)
       ring } : EdgeHilbert n E →ₗ[ℂ] EdgeHilbert n E).toContinuousLinearMap

private lemma edgeMult1CLM_apply (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ)
    (x : EdgeHilbert n E) (e : ↥E) :
    edgeMult1CLM n E a x e = a (e.1.1 + 1) * x e :=
  rfl

private lemma star_edgeMult0CLM (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ) :
    star (edgeMult0CLM n E a) = edgeMult0CLM n E (star a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, edgeMult0CLM_apply, star_mul']
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

private lemma star_edgeMult1CLM (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ) :
    star (edgeMult1CLM n E a) = edgeMult1CLM n E (star a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, edgeMult1CLM_apply, star_mul']
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

private def vertexRepCLM (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ) :
    TwistedDolbeaultHilbert n E →L[ℂ] TwistedDolbeaultHilbert n E :=
  ({ toFun := fun x ↦ WithLp.toLp 2 (edgeMult0CLM n E a x.ofLp.1, edgeMult1CLM n E a x.ofLp.2)
     map_add' := fun x y ↦ (WithLp.ext_iff 2).mpr (Prod.ext
       (by change edgeMult0CLM n E a (x.ofLp.1 + y.ofLp.1) = _; rw [map_add]; rfl)
       (by change edgeMult1CLM n E a (x.ofLp.2 + y.ofLp.2) = _; rw [map_add]; rfl))
     map_smul' := fun c x ↦ (WithLp.ext_iff 2).mpr (Prod.ext
       (by change edgeMult0CLM n E a (c • x.ofLp.1) = _; rw [map_smul]; rfl)
       (by change edgeMult1CLM n E a (c • x.ofLp.2) = _; rw [map_smul]; rfl)) } :
    TwistedDolbeaultHilbert n E →ₗ[ℂ] TwistedDolbeaultHilbert n E).toContinuousLinearMap

private lemma vertexRepCLM_fst (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ)
    (x : TwistedDolbeaultHilbert n E) (e : ↥E) :
    (vertexRepCLM n E a x).ofLp.1 e = a e.1.1 * x.ofLp.1 e :=
  rfl

private lemma vertexRepCLM_snd (n : ℕ) (E : Finset (ZMod n × ZMod n)) (a : ZMod n → ℂ)
    (x : TwistedDolbeaultHilbert n E) (e : ↥E) :
    (vertexRepCLM n E a x).ofLp.2 e = a (e.1.1 + 1) * x.ofLp.2 e :=
  rfl

/-- The faithful left `*`-representation `π : C(V) →⋆ₐ[ℂ] B(H)` acting on
`TwistedDolbeaultHilbert n E` via the left `C(V)`-module actions on `EdgeModule` and
`Polygon01Form ⊗_{C(V)} EdgeModule`. -/
def vertexRep (n : ℕ) (E : Finset (ZMod n × ZMod n)) :
    (ZMod n → ℂ) →⋆ₐ[ℂ] (TwistedDolbeaultHilbert n E →L[ℂ] TwistedDolbeaultHilbert n E) where
  toFun := vertexRepCLM n E
  map_one' := by
    refine ContinuousLinearMap.ext fun x ↦ (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · ext e
      change (vertexRepCLM n E 1 x).ofLp.1 e = x.ofLp.1 e
      rw [vertexRepCLM_fst]; simp
    · ext e
      change (vertexRepCLM n E 1 x).ofLp.2 e = x.ofLp.2 e
      rw [vertexRepCLM_snd]; simp
  map_mul' a b := by
    refine ContinuousLinearMap.ext fun x ↦ (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · ext e
      change (vertexRepCLM n E (a * b) x).ofLp.1 e =
        (vertexRepCLM n E a (vertexRepCLM n E b x)).ofLp.1 e
      rw [vertexRepCLM_fst, vertexRepCLM_fst, vertexRepCLM_fst, Pi.mul_apply, mul_assoc]
    · ext e
      change (vertexRepCLM n E (a * b) x).ofLp.2 e =
        (vertexRepCLM n E a (vertexRepCLM n E b x)).ofLp.2 e
      rw [vertexRepCLM_snd, vertexRepCLM_snd, vertexRepCLM_snd, Pi.mul_apply, mul_assoc]
  map_zero' := by
    refine ContinuousLinearMap.ext fun x ↦ (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · ext e
      change (vertexRepCLM n E 0 x).ofLp.1 e = (0 : EdgeHilbert n E) e
      rw [vertexRepCLM_fst]; simp
    · ext e
      change (vertexRepCLM n E 0 x).ofLp.2 e = (0 : EdgeHilbert n E) e
      rw [vertexRepCLM_snd]; simp
  map_add' a b := by
    refine ContinuousLinearMap.ext fun x ↦ (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · ext e
      change (vertexRepCLM n E (a + b) x).ofLp.1 e =
        (vertexRepCLM n E a x).ofLp.1 e + (vertexRepCLM n E b x).ofLp.1 e
      rw [vertexRepCLM_fst, vertexRepCLM_fst, vertexRepCLM_fst, Pi.add_apply, add_mul]
    · ext e
      change (vertexRepCLM n E (a + b) x).ofLp.2 e =
        (vertexRepCLM n E a x).ofLp.2 e + (vertexRepCLM n E b x).ofLp.2 e
      rw [vertexRepCLM_snd, vertexRepCLM_snd, vertexRepCLM_snd, Pi.add_apply, add_mul]
  commutes' c := by
    refine ContinuousLinearMap.ext fun x ↦ (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
    · ext e
      change (vertexRepCLM n E (algebraMap ℂ (ZMod n → ℂ) c) x).ofLp.1 e =
        (algebraMap ℂ
          (TwistedDolbeaultHilbert n E →L[ℂ] TwistedDolbeaultHilbert n E) c x).ofLp.1 e
      rw [vertexRepCLM_fst, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp
    · ext e
      change (vertexRepCLM n E (algebraMap ℂ (ZMod n → ℂ) c) x).ofLp.2 e =
        (algebraMap ℂ
          (TwistedDolbeaultHilbert n E →L[ℂ] TwistedDolbeaultHilbert n E) c x).ofLp.2 e
      rw [vertexRepCLM_snd, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    have h1 : ⟪(vertexRepCLM n E a x).ofLp.1, y.ofLp.1⟫_ℂ =
        ⟪x.ofLp.1, (vertexRepCLM n E (star a) y).ofLp.1⟫_ℂ := by
      change ⟪edgeMult0CLM n E a x.ofLp.1, y.ofLp.1⟫_ℂ =
        ⟪x.ofLp.1, edgeMult0CLM n E (star a) y.ofLp.1⟫_ℂ
      rw [← star_edgeMult0CLM, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    have h2 : ⟪(vertexRepCLM n E a x).ofLp.2, y.ofLp.2⟫_ℂ =
        ⟪x.ofLp.2, (vertexRepCLM n E (star a) y).ofLp.2⟫_ℂ := by
      change ⟪edgeMult1CLM n E a x.ofLp.2, y.ofLp.2⟫_ℂ =
        ⟪x.ofLp.2, edgeMult1CLM n E (star a) y.ofLp.2⟫_ℂ
      rw [← star_edgeMult1CLM, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    exact congrArg₂ (· + ·) h1.symm h2.symm

/-- First component of the left `C(V)`-action `vertexRep n E a x`. -/
theorem vertexRep_fst (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (a : ZMod n → ℂ) (x : TwistedDolbeaultHilbert n E) (e : ↥E) :
    (vertexRep n E a x).ofLp.1 e = a e.1.1 * x.ofLp.1 e := by
  change (vertexRepCLM n E a x).ofLp.1 e = _
  exact vertexRepCLM_fst n E a x e

/-- Second component of the left `C(V)`-action `vertexRep n E a x`. -/
theorem vertexRep_snd (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (a : ZMod n → ℂ) (x : TwistedDolbeaultHilbert n E) (e : ↥E) :
    (vertexRep n E a x).ofLp.2 e = a (e.1.1 + 1) * x.ofLp.2 e := by
  change (vertexRepCLM n E a x).ofLp.2 e = _
  exact vertexRepCLM_snd n E a x e

@[simp] theorem WithLp_fst_vertexRep (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (a : ZMod n → ℂ) (x : TwistedDolbeaultHilbert n E) (e : ↥E) :
    (WithLp.fst (vertexRep n E a x)) e = a e.1.1 * (WithLp.fst x) e :=
  vertexRep_fst n E a x e

@[simp] theorem WithLp_snd_vertexRep (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (a : ZMod n → ℂ) (x : TwistedDolbeaultHilbert n E) (e : ↥E) :
    (WithLp.snd (vertexRep n E a x)) e = a (e.1.1 + 1) * (WithLp.snd x) e :=
  vertexRep_snd n E a x e

/-- `vertexRep` intertwines `twistedDolbeaultEquiv` with the algebraic left `C(V)`-module actions
on `EdgeModule` and `Polygon01Form ⊗_{C(V)} EdgeModule`. -/
theorem vertexRep_twistedDolbeaultEquiv (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (a : ZMod n → ℂ) (ξ : EdgeModule (ZMod n) E)
    (y : BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    vertexRep n E a (twistedDolbeaultEquiv n E (ξ, y)) =
      twistedDolbeaultEquiv n E (a • ξ, a • y) := by
  refine (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
  · ext e
    rw [vertexRep_fst, twistedDolbeaultEquiv_fst, twistedDolbeaultEquiv_fst,
      edgeHilbertEquiv_apply, edgeHilbertEquiv_apply, EdgeModule.smul_vertex_apply]
    ring
  · ext e
    rw [vertexRep_snd, twistedDolbeaultEquiv_snd, twistedDolbeaultEquiv_snd,
      form01EdgeHilbertEquiv_apply, form01EdgeHilbertEquiv_apply, form01EdgeEquiv_smul_left]
    ring

/-- The twisted holomorphic Dolbeault-Dirac spectral triple `(C(V), H, D)` over `ZMod n → ℂ`. -/
def dolbeaultSpectralTriple (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    TauCeti.SpectralTriple (ZMod n → ℂ) (TwistedDolbeaultHilbert n E) :=
  TauCeti.SpectralTriple.ofFiniteDimensional (vertexRep n E).toNonUnitalStarAlgHom
    (dolbeaultDiracCLM n E ζ) (isSelfAdjoint_dolbeaultDiracCLM n E ζ)

theorem dolbeaultSpectralTriple_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    dolbeaultSpectralTriple n E ζ =
      TauCeti.SpectralTriple.ofFiniteDimensional (vertexRep n E).toNonUnitalStarAlgHom
        (dolbeaultDiracCLM n E ζ) (isSelfAdjoint_dolbeaultDiracCLM n E ζ) := by
  change TauCeti.SpectralTriple.ofFiniteDimensional _ _ _ = _
  rfl

@[simp] theorem dolbeaultSpectralTriple_rep (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    (dolbeaultSpectralTriple n E ζ).rep = (vertexRep n E).toNonUnitalStarAlgHom := by
  rw [dolbeaultSpectralTriple_def, TauCeti.SpectralTriple.ofFiniteDimensional_rep]

@[simp] theorem dolbeaultSpectralTriple_dirac (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    (dolbeaultSpectralTriple n E ζ).dirac =
      ((dolbeaultDiracCLM n E ζ :
        TwistedDolbeaultHilbert n E →ₗ[ℂ] TwistedDolbeaultHilbert n E).toPMap ⊤) := by
  rw [dolbeaultSpectralTriple_def, TauCeti.SpectralTriple.ofFiniteDimensional_dirac]

/-- Because `TwistedDolbeaultHilbert n E` is finite dimensional, `dolbeaultSpectralTriple`
automatically has compact resolvent. -/
theorem isCompact_dolbeaultSpectralTriple (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    (dolbeaultSpectralTriple n E ζ).IsCompact := by
  rw [dolbeaultSpectralTriple_def]
  exact TauCeti.SpectralTriple.isCompact_ofFiniteDimensional (vertexRep n E).toNonUnitalStarAlgHom
    (dolbeaultDiracCLM n E ζ) (isSelfAdjoint_dolbeaultDiracCLM n E ζ)

/-! ### 2. Connes Lip-Seminorm, Connes Distance, and Vertex Pure States -/

/-- Connes' extended Lip-seminorm `L_{D, π}(f) = ‖[D, π(f)]‖` induced by
`dolbeaultSpectralTriple`. -/
def dolbeaultLipSeminorm (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    CStarAlgebra.ExtendedLipSeminorm (ZMod n → ℂ) where
  toFun := TauCeti.connesLipENorm (dolbeaultSpectralTriple n E ζ).rep
    (dolbeaultSpectralTriple n E ζ).dirac (dolbeaultSpectralTriple n E ζ).dense_domain
  map_zero' := TauCeti.connesLipENorm_zero _ _ _
  map_add_le' := TauCeti.connesLipENorm_add_le _ _ _
  map_smul_eq_mul' c a := by
    simpa [eNorm_eq_nnNorm] using TauCeti.connesLipENorm_smul
      (dolbeaultSpectralTriple n E ζ).rep (dolbeaultSpectralTriple n E ζ).dirac
      (dolbeaultSpectralTriple n E ζ).dense_domain c a
  map_star' := TauCeti.connesLipENorm_star _ (dolbeaultSpectralTriple n E ζ).isSelfAdjoint_dirac

theorem dolbeaultLipSeminorm_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) :
    dolbeaultLipSeminorm n E ζ f =
      TauCeti.connesLipENorm (dolbeaultSpectralTriple n E ζ).rep
        (dolbeaultSpectralTriple n E ζ).dirac (dolbeaultSpectralTriple n E ζ).dense_domain f := by
  change TauCeti.connesLipENorm _ _ _ f = _
  rfl

@[simp] theorem dolbeaultLipSeminorm_apply (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) :
    dolbeaultLipSeminorm n E ζ f =
      (‖(dolbeaultSpectralTriple n E ζ).commutator f‖₊ : ℝ≥0∞) := by
  rw [dolbeaultLipSeminorm_def,
    TauCeti.connesLipENorm_of_isOperatorLipschitz _ _ _
      ((dolbeaultSpectralTriple n E ζ).isOperatorLipschitz_rep f),
    ← TauCeti.SpectralTriple.commutator_def]

/-- Connes' Monge-Kantorovich extended distance `d(φ, ψ) = sup { |φ(f) - ψ(f)| : ‖[D, f]‖ ≤ 1 }`
on `WeakDual ℂ (ZMod n → ℂ)`. -/
def connesDist (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (φ ψ : WeakDual ℂ (ZMod n → ℂ)) : ℝ≥0∞ :=
  (dolbeaultLipSeminorm n E ζ).mongeKantorovichEDist φ ψ

theorem connesDist_def (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (φ ψ : WeakDual ℂ (ZMod n → ℂ)) :
    connesDist n E ζ φ ψ = (dolbeaultLipSeminorm n E ζ).mongeKantorovichEDist φ ψ := by
  change (dolbeaultLipSeminorm n E ζ).mongeKantorovichEDist φ ψ = _
  rfl

/-- Explicit supremum formula (`main.tex:651`)
`d(φ, ψ) = sSup { ‖φ f - ψ f‖₊ | ‖[D, π(f)]‖ ≤ 1 }`. -/
theorem connesDist_eq_sSup (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (φ ψ : WeakDual ℂ (ZMod n → ℂ)) :
    connesDist n E ζ φ ψ =
      sSup ((fun f : ZMod n → ℂ ↦ (‖φ f - ψ f‖₊ : ℝ≥0∞)) ''
        {f : ZMod n → ℂ | ‖(dolbeaultSpectralTriple n E ζ).commutator f‖ ≤ 1}) := by
  rw [connesDist_def, CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_def]
  congr 1
  ext x
  simp only [Set.mem_image, CStarAlgebra.ExtendedLipSeminorm.mem_closedUnitBall_iff,
    dolbeaultLipSeminorm_apply, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnNorm,
    NNReal.coe_one, Set.mem_ofPred_eq]

/-- Evaluation pure state `ev_μ : f ↦ f(μ)` on `C(V) = (ZMod n → ℂ)` at vertex `μ : ZMod n`. -/
def vertexState (n : ℕ) (μ : ZMod n) : WeakDual ℂ (ZMod n → ℂ) :=
  StrongDual.toWeakDual (ContinuousLinearMap.proj μ)

/-- Evaluation of `vertexState n μ` at `f : ZMod n → ℂ` returns `f μ`. -/
@[simp] theorem vertexState_apply (n : ℕ) (μ : ZMod n) (f : ZMod n → ℂ) :
    vertexState n μ f = f μ := by
  change (ContinuousLinearMap.proj μ : (ZMod n → ℂ) →L[ℂ] ℂ) f = _
  rfl

/-- Every vertex evaluation `vertexState n μ` belongs to `TauCeti.stateSpace (ZMod n → ℂ)`. -/
theorem vertexState_mem_stateSpace (n : ℕ) [NeZero n] (μ : ZMod n) :
    vertexState n μ ∈ TauCeti.stateSpace (ZMod n → ℂ) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  exact ⟨fun a ha ↦ by simpa [vertexState_apply] using ha μ, by simp⟩

/-- Every vertex evaluation `vertexState n μ` is a pure state (an extreme point of
`TauCeti.stateSpace (ZMod n → ℂ)`). -/
theorem vertexState_mem_extremePoints_stateSpace (n : ℕ) [NeZero n] (μ : ZMod n) :
    vertexState n μ ∈ Set.extremePoints ℝ (TauCeti.stateSpace (ZMod n → ℂ)) := by
  refine mem_extremePoints_iff_left.mpr
    ⟨vertexState_mem_stateSpace n μ, fun φ hφ ψ hψ hmem ↦ ?_⟩
  rcases hmem with ⟨a, b, ha, hb, hab, hcomb⟩
  have hunit_re : ∀ (χ : WeakDual ℂ (ZMod n → ℂ)) (ν : ZMod n),
      χ ∈ TauCeti.stateSpace (ZMod n → ℂ) →
      (χ (vertexDelta n ν)).im = 0 ∧ 0 ≤ (χ (vertexDelta n ν)).re ∧
        (χ (vertexDelta n ν)).re ≤ 1 := fun χ ν hχ ↦ by
    have h0 : (0 : ZMod n → ℂ) ≤ vertexDelta n ν := fun ρ ↦ by
      rw [vertexDelta_apply]
      split_ifs <;> simp
    have h1 : vertexDelta n ν ≤ 1 := fun ρ ↦ by
      rw [vertexDelta_apply, Pi.one_apply]
      split_ifs <;> simp
    have hpos := Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hχ h0)
    have hsub := Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hχ (sub_nonneg.mpr h1))
    rw [Complex.zero_re, Complex.zero_im] at hpos
    rw [map_sub, TauCeti.map_one_of_mem_stateSpace hχ, Complex.zero_re, Complex.sub_re,
      Complex.one_re, sub_nonneg] at hsub
    exact ⟨hpos.2.symm, hpos.1, hsub.1⟩
  have hφμ := hunit_re φ μ hφ
  have hψμ := hunit_re ψ μ hψ
  have hμ_comb : a * (φ (vertexDelta n μ)).re + b * (ψ (vertexDelta n μ)).re = 1 := by
    have hev := congrArg (fun χ : WeakDual ℂ (ZMod n → ℂ) ↦ (χ (vertexDelta n μ)).re) hcomb
    change (a • φ (vertexDelta n μ) + b • ψ (vertexDelta n μ)).re =
      (vertexState n μ (vertexDelta n μ)).re at hev
    simpa [vertexState_apply, Complex.real_smul] using hev
  have hφμ_re : (φ (vertexDelta n μ)).re = 1 := by nlinarith
  have hφμ_eq : φ (vertexDelta n μ) = 1 := Complex.ext hφμ_re hφμ.1
  have hφ_ne : ∀ ν : ZMod n, ν ≠ μ → φ (vertexDelta n ν) = 0 := fun ν hν ↦ by
    have hle : vertexDelta n μ + vertexDelta n ν ≤ 1 := fun ρ ↦ by
      rw [Pi.add_apply, vertexDelta_apply, vertexDelta_apply, Pi.one_apply]
      by_cases hρμ : ρ = μ
      · subst hρμ; simp [hν.symm]
      · by_cases hρν : ρ = ν <;> simp [hρμ, hρν, hν]
    have hsub :=
      (Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ (sub_nonneg.mpr hle))).1
    rw [map_sub, map_add, TauCeti.map_one_of_mem_stateSpace hφ, hφμ_eq, Complex.zero_re,
      Complex.sub_re, Complex.one_re, Complex.add_re, Complex.one_re] at hsub
    have hν := hunit_re φ ν hφ
    exact Complex.ext (by rw [Complex.zero_re]; linarith) hν.1
  refine DFunLike.ext _ _ fun f ↦ ?_
  have hf : f = ∑ ν : ZMod n, f ν • vertexDelta n ν := by
    ext ρ
    simp [Finset.sum_apply, vertexDelta_apply]
  conv_lhs => rw [hf]
  rw [map_sum, vertexState_apply]
  have hterm : ∀ ν : ZMod n, φ (f ν • vertexDelta n ν) = if ν = μ then f μ else 0 := fun ν ↦ by
    rw [_root_.map_smul, smul_eq_mul]
    by_cases hν : ν = μ
    · subst hν; simp [hφμ_eq]
    · simp [hν, hφ_ne ν hν]
  simp_rw [hterm]
  simp

private lemma weakDual_sum_apply {A : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    {ι : Type*} (s : Finset ι) (g : ι → WeakDual ℂ A) (f : A) :
    (∑ i ∈ s, g i) f = ∑ i ∈ s, g i f := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a) f + (∑ i ∈ s, g i) f = _
    rw [ih]

/-- The pure states of `C(V) = (ZMod n → ℂ)` are exactly the vertex evaluation states
`vertexState n μ`. -/
theorem extremePoints_stateSpace_eq (n : ℕ) [NeZero n] :
    Set.extremePoints ℝ (TauCeti.stateSpace (ZMod n → ℂ)) = {vertexState n μ | μ : ZMod n} := by
  ext φ
  refine ⟨fun hφ ↦ ?_, ?_⟩
  · have hmem : φ ∈ TauCeti.stateSpace (ZMod n → ℂ) := hφ.1
    let c : ZMod n → ℝ := fun ν ↦ (φ (vertexDelta n ν)).re
    have hc_nonneg : ∀ ν : ZMod n, 0 ≤ c ν := fun ν ↦ by
      have h0 : (0 : ZMod n → ℂ) ≤ vertexDelta n ν := fun ρ ↦ by
        rw [vertexDelta_apply]; split_ifs <;> simp
      exact (Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hmem h0)).1
    have hδ_im : ∀ ν : ZMod n, (φ (vertexDelta n ν)).im = 0 := fun ν ↦ by
      have h0 : (0 : ZMod n → ℂ) ≤ vertexDelta n ν := fun ρ ↦ by
        rw [vertexDelta_apply]; split_ifs <;> simp
      exact (Complex.le_def.mp (TauCeti.map_nonneg_of_mem_stateSpace hmem h0)).2.symm
    have hδ_eq : ∀ ν : ZMod n, φ (vertexDelta n ν) = (c ν : ℂ) := fun ν ↦
      Complex.ext rfl (hδ_im ν)
    have hsum1 : ∑ ν : ZMod n, vertexDelta n ν = 1 := by
      ext ρ; simp [Finset.sum_apply, vertexDelta_apply]
    have hc_sum : ∑ ν : ZMod n, c ν = 1 := by
      have h1 := congrArg Complex.re (congrArg φ hsum1)
      rw [TauCeti.map_one_of_mem_stateSpace hmem, map_sum, Complex.re_sum, Complex.one_re] at h1
      exact h1
    have hφ_comb : φ = ∑ ν : ZMod n, c ν • vertexState n ν := by
      refine DFunLike.ext _ _ fun f ↦ ?_
      have hf : f = ∑ ν : ZMod n, f ν • vertexDelta n ν := by
        ext ρ; simp [Finset.sum_apply, vertexDelta_apply]
      conv_lhs => rw [hf]
      rw [map_sum, weakDual_sum_apply]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [_root_.map_smul, smul_eq_mul, hδ_eq]
      change f ν * (c ν : ℂ) = c ν • vertexState n ν f
      rw [Complex.real_smul, vertexState_apply, mul_comm]
    have hex : ∃ μ : ZMod n, 0 < c μ := by
      by_contra! hle
      have hc0 : ∀ ν : ZMod n, c ν = 0 := fun ν ↦ le_antisymm (hle ν) (hc_nonneg ν)
      simp [hc0] at hc_sum
    obtain ⟨μ, hμ_pos⟩ := hex
    by_cases hμ_one : c μ = 1
    · have hc_zero : ∀ ν : ZMod n, ν ≠ μ → c ν = 0 := fun ν hν ↦ by
        have hs : c μ + ∑ ρ ∈ Finset.univ.erase μ, c ρ = 1 := by
          rw [Finset.add_sum_erase Finset.univ c (Finset.mem_univ μ)]
          exact hc_sum
        have hs0 : ∑ ρ ∈ Finset.univ.erase μ, c ρ = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun ρ _ ↦ hc_nonneg ρ).mp hs0 ν
          (Finset.mem_erase.mpr ⟨hν, Finset.mem_univ ν⟩)
      refine ⟨μ, ?_⟩
      rw [hφ_comb, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ), hμ_one, one_smul]
      have hzero : ∑ ν ∈ Finset.univ.erase μ, c ν • vertexState n ν = 0 :=
        Finset.sum_eq_zero fun ν hν ↦ by rw [hc_zero ν (Finset.mem_erase.mp hν).1, zero_smul]
      rw [hzero, add_zero]
    · have hμ_le : c μ ≤ 1 := by
        rw [← hc_sum]
        exact Finset.single_le_sum (fun ν _ ↦ hc_nonneg ν) (Finset.mem_univ μ)
      have hμ_lt : c μ < 1 := lt_of_le_of_ne hμ_le hμ_one
      have hrem_pos : 0 < 1 - c μ := sub_pos.mpr hμ_lt
      let ψ : WeakDual ℂ (ZMod n → ℂ) :=
        (1 - c μ)⁻¹ • ∑ ν ∈ Finset.univ.erase μ, c ν • vertexState n ν
      have hψ_mem : ψ ∈ TauCeti.stateSpace (ZMod n → ℂ) := by
        have hadd := Finset.sum_erase_add Finset.univ c (Finset.mem_univ μ)
        rw [hc_sum] at hadd
        have hsub : ∑ ν ∈ Finset.univ.erase μ, c ν = 1 - c μ := eq_sub_of_add_eq hadd
        have hsum_w : ∑ ν ∈ Finset.univ.erase μ, (1 - c μ)⁻¹ * c ν = 1 := by
          rw [← Finset.mul_sum, hsub, inv_mul_cancel₀ hrem_pos.ne']
        have hψ_eq : ψ = (Finset.univ.erase μ).centerMass (fun ν ↦ (1 - c μ)⁻¹ * c ν)
            (vertexState n) := by
          rw [Finset.centerMass, hsum_w, inv_one, one_smul]
          simp only [ψ, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [smul_smul]
        rw [hψ_eq]
        exact TauCeti.convex_stateSpace.centerMass_mem
          (fun ν _ ↦ mul_nonneg (inv_nonneg.mpr hrem_pos.le) (hc_nonneg ν))
          (by rw [hsum_w]; exact zero_lt_one)
          (fun ν _ ↦ vertexState_mem_stateSpace n ν)
      have hcomb : φ ∈ openSegment ℝ (vertexState n μ) ψ := by
        refine ⟨c μ, 1 - c μ, hμ_pos, hrem_pos, by ring, ?_⟩
        rw [hφ_comb, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
        congr 1
        simp only [ψ, smul_smul, mul_inv_cancel₀ hrem_pos.ne', one_smul]
      exact ⟨μ, (mem_extremePoints_iff_left.mp hφ).2 (vertexState n μ)
        (vertexState_mem_stateSpace n μ) ψ hψ_mem hcomb⟩
  · rintro ⟨μ, rfl⟩
    exact vertexState_mem_extremePoints_stateSpace n μ

/-! ### 3. Explicit Commutator `[D, π(f)]` and `ζ`-Independence -/

/-- Under the identification `form01EdgeHilbertEquiv` and `edgeHilbertEquiv`, the base
`(0, 1)`-connection `∇_0` acts as the identity operator on `EdgeHilbert n E`. -/
theorem edgeOpToHilbert_baseDelBar_eq_id (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n)) :
    edgeOpToHilbert n E (baseDelBarConnection n E).toLinearMap =
      ContinuousLinearMap.id ℂ (EdgeHilbert n E) := by
  ext x e
  rw [edgeOpToHilbert_apply, form01EdgeHilbertEquiv_apply, ContinuousLinearMap.id_apply]
  change (Real.sqrt n : ℂ)⁻¹ *
      form01EdgeEquiv n E (baseDelBarConnection n E ((edgeHilbertEquiv n E).symm x)) e = x e
  rw [baseDelBarConnection_apply, form01EdgeEquiv_tmul, coe_polygonTheta_deg01, one_mul,
    edgeHilbertEquiv_symm_apply]
  have hsqrt : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]

private lemma edgeOpToHilbert_add (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (T₁ T₂ : EdgeModule (ZMod n) E →ₗ[ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    edgeOpToHilbert n E (T₁ + T₂) = edgeOpToHilbert n E T₁ + edgeOpToHilbert n E T₂ := by
  ext x e
  simp only [edgeOpToHilbert_apply, add_apply, LinearMap.add_apply,
    map_add, PiLp.add_apply, form01EdgeHilbertEquiv_apply]

private lemma edgeOpToHilbert_potential_mult0 (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) :
    edgeOpToHilbert n E (ζ.restrictScalars ℂ) ∘L edgeMult0CLM n E f =
      edgeMult1CLM n E f ∘L edgeOpToHilbert n E (ζ.restrictScalars ℂ) := by
  ext x e
  have hsymm : (edgeHilbertEquiv n E).symm (edgeMult0CLM n E f x) =
      f • (edgeHilbertEquiv n E).symm x := by
    apply EdgeModule.ext_apply
    intro e'
    rw [edgeHilbertEquiv_symm_apply, edgeMult0CLM_apply, EdgeModule.smul_vertex_apply,
      edgeHilbertEquiv_symm_apply]
    ring
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, edgeOpToHilbert_apply,
    edgeOpToHilbert_apply, edgeMult1CLM_apply, hsymm, LinearMap.restrictScalars_apply, ζ.map_smul,
    form01EdgeHilbertEquiv_apply, form01EdgeEquiv_smul_left, form01EdgeHilbertEquiv_apply,
    LinearMap.restrictScalars_apply]
  ring

private lemma adjoint_edgeOpToHilbert_potential_mult1 (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) :
    ContinuousLinearMap.adjoint (edgeOpToHilbert n E (ζ.restrictScalars ℂ)) ∘L
      edgeMult1CLM n E f =
      edgeMult0CLM n E f ∘L
        ContinuousLinearMap.adjoint (edgeOpToHilbert n E (ζ.restrictScalars ℂ)) := by
  have hstar := congrArg Star.star (edgeOpToHilbert_potential_mult0 n E ζ (star f))
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, star_mul, star_mul,
    star_edgeMult0CLM, star_edgeMult1CLM, star_star, ContinuousLinearMap.star_eq_adjoint] at hstar
  exact hstar.symm

private lemma dolbeaultDiracCLM_fst_eq (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : TwistedDolbeaultHilbert n E) :
    (dolbeaultDiracCLM n E ζ x).ofLp.1 =
      x.ofLp.2 +
        (ContinuousLinearMap.adjoint (edgeOpToHilbert n E (ζ.restrictScalars ℂ))) x.ofLp.2 := by
  have hconn : (edgeDelBarConnection n E ζ).toLinearMap =
      (baseDelBarConnection n E).toLinearMap + ζ.restrictScalars ℂ := by
    ext ξ; simp
  rw [dolbeaultDiracCLM_fst, hconn, edgeOpToHilbert_add, edgeOpToHilbert_baseDelBar_eq_id,
    map_add, ContinuousLinearMap.adjoint_id, add_apply, ContinuousLinearMap.id_apply]

private lemma dolbeaultDiracCLM_snd_eq (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (x : TwistedDolbeaultHilbert n E) :
    (dolbeaultDiracCLM n E ζ x).ofLp.2 =
      x.ofLp.1 + edgeOpToHilbert n E (ζ.restrictScalars ℂ) x.ofLp.1 := by
  have hconn : (edgeDelBarConnection n E ζ).toLinearMap =
      (baseDelBarConnection n E).toLinearMap + ζ.restrictScalars ℂ := by
    ext ξ; simp
  rw [dolbeaultDiracCLM_snd, hconn, edgeOpToHilbert_add, edgeOpToHilbert_baseDelBar_eq_id,
    add_apply, ContinuousLinearMap.id_apply]

private lemma vertexRep_ofLp_fst (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (a : ZMod n → ℂ) (x : TwistedDolbeaultHilbert n E) :
    (vertexRep n E a x).ofLp.1 = edgeMult0CLM n E a x.ofLp.1 := by
  ext e
  rw [vertexRep_fst, edgeMult0CLM_apply]

private lemma vertexRep_ofLp_snd (n : ℕ) (E : Finset (ZMod n × ZMod n))
    (a : ZMod n → ℂ) (x : TwistedDolbeaultHilbert n E) :
    (vertexRep n E a x).ofLp.2 = edgeMult1CLM n E a x.ofLp.2 := by
  ext e
  rw [vertexRep_snd, edgeMult1CLM_apply]

/-- First component of `[D, π(f)] x`: `((f (s(e) + 1) - f s(e)) * x₂ e)`. -/
theorem commutator_dolbeaultSpectralTriple_fst (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) (x : TwistedDolbeaultHilbert n E) (e : ↥E) :
    ((dolbeaultSpectralTriple n E ζ).commutator f x).ofLp.1 e =
      (f (e.1.1 + 1) - f e.1.1) * x.ofLp.2 e := by
  let xd : (dolbeaultSpectralTriple n E ζ).dirac.domain := ⟨x, by simp⟩
  have hcomm := congrArg (fun v : TwistedDolbeaultHilbert n E ↦ v.ofLp.1 e)
    ((dolbeaultSpectralTriple n E ζ).apply_commutator_domain f xd)
  change ((dolbeaultSpectralTriple n E ζ).commutator f x).ofLp.1 e =
      (dolbeaultDiracCLM n E ζ (vertexRep n E f x) -
        vertexRep n E f (dolbeaultDiracCLM n E ζ x)).ofLp.1 e at hcomm
  rw [hcomm, WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply, vertexRep_ofLp_fst,
    dolbeaultDiracCLM_fst_eq, dolbeaultDiracCLM_fst_eq, vertexRep_ofLp_snd, map_add,
    show (ContinuousLinearMap.adjoint (edgeOpToHilbert n E (ζ.restrictScalars ℂ)))
        (edgeMult1CLM n E f x.ofLp.2) =
      edgeMult0CLM n E f
        ((ContinuousLinearMap.adjoint (edgeOpToHilbert n E (ζ.restrictScalars ℂ))) x.ofLp.2) from
      DFunLike.congr_fun (adjoint_edgeOpToHilbert_potential_mult1 n E ζ f) x.ofLp.2]
  simp only [PiLp.add_apply, edgeMult1CLM_apply, edgeMult0CLM_apply]
  ring

/-- Second component of `[D, π(f)] x`: `((f s(e) - f (s(e) + 1)) * x₁ e)`. -/
theorem commutator_dolbeaultSpectralTriple_snd (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) (x : TwistedDolbeaultHilbert n E) (e : ↥E) :
    ((dolbeaultSpectralTriple n E ζ).commutator f x).ofLp.2 e =
      (f e.1.1 - f (e.1.1 + 1)) * x.ofLp.1 e := by
  let xd : (dolbeaultSpectralTriple n E ζ).dirac.domain := ⟨x, by simp⟩
  have hcomm := congrArg (fun v : TwistedDolbeaultHilbert n E ↦ v.ofLp.2 e)
    ((dolbeaultSpectralTriple n E ζ).apply_commutator_domain f xd)
  change ((dolbeaultSpectralTriple n E ζ).commutator f x).ofLp.2 e =
      (dolbeaultDiracCLM n E ζ (vertexRep n E f x) -
        vertexRep n E f (dolbeaultDiracCLM n E ζ x)).ofLp.2 e at hcomm
  rw [hcomm, WithLp.ofLp_sub, Prod.snd_sub, PiLp.sub_apply, vertexRep_ofLp_snd,
    dolbeaultDiracCLM_snd_eq, dolbeaultDiracCLM_snd_eq, vertexRep_ofLp_fst, map_add,
    show edgeOpToHilbert n E (ζ.restrictScalars ℂ) (edgeMult0CLM n E f x.ofLp.1) =
      edgeMult1CLM n E f (edgeOpToHilbert n E (ζ.restrictScalars ℂ) x.ofLp.1) from
      DFunLike.congr_fun (edgeOpToHilbert_potential_mult0 n E ζ f) x.ofLp.1]
  simp only [PiLp.add_apply, edgeMult0CLM_apply, edgeMult1CLM_apply]
  ring

/-- Because `ζ` is left `C(V)`-linear, `[D, π(f)]` is independent of the choice of
potential `ζ`. -/
theorem commutator_dolbeaultSpectralTriple_eq_zero_potential (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) :
    (dolbeaultSpectralTriple n E ζ).commutator f =
      (dolbeaultSpectralTriple n E 0).commutator f := by
  refine ContinuousLinearMap.ext fun x ↦ (WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_)
  · ext e
    rw [commutator_dolbeaultSpectralTriple_fst, commutator_dolbeaultSpectralTriple_fst]
  · ext e
    rw [commutator_dolbeaultSpectralTriple_snd, commutator_dolbeaultSpectralTriple_snd]

/-- Exact operator-norm Lip-ball characterization:
`‖[D, π(f)]‖ ≤ 1 ↔ ∀ e ∈ E, ‖f(s(e)) - f(s(e) + 1)‖ ≤ 1`. -/
theorem norm_commutator_dolbeaultSpectralTriple_le_one_iff (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) :
    ‖(dolbeaultSpectralTriple n E ζ).commutator f‖ ≤ 1 ↔
      ∀ e : ↥E, ‖f e.1.1 - f (e.1.1 + 1)‖ ≤ 1 := by
  let C := (dolbeaultSpectralTriple n E ζ).commutator f
  constructor
  · intro hC e
    let u : EdgeHilbert n E := EuclideanSpace.single e (1 : ℂ)
    let x : TwistedDolbeaultHilbert n E := WithLp.toLp 2 (u, 0)
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖u‖ ^ 2 + ‖(0 : EdgeHilbert n E)‖ ^ 2 = 1 ^ 2
        rw [norm_zero, zero_pow two_ne_zero, add_zero]
        dsimp only [u]
        rw [PiLp.norm_single]
        simp
      exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq
    have hCx_norm : ‖C x‖ = ‖f e.1.1 - f (e.1.1 + 1)‖ := by
      have h1 : (C x).ofLp.1 = 0 := by
        ext e'
        rw [commutator_dolbeaultSpectralTriple_fst]
        change (f (e'.1.1 + 1) - f e'.1.1) * (0 : EdgeHilbert n E) e' = 0
        simp
      have h2 : (C x).ofLp.2 = EuclideanSpace.single e (f e.1.1 - f (e.1.1 + 1)) := by
        ext e'
        rw [commutator_dolbeaultSpectralTriple_snd]
        change (f e'.1.1 - f (e'.1.1 + 1)) * u e' = _
        by_cases he' : e' = e
        · subst he'; simp [u]
        · simp [u, he']
      have hsq : ‖C x‖ ^ 2 = ‖f e.1.1 - f (e.1.1 + 1)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(C x).ofLp.1‖ ^ 2 + ‖(C x).ofLp.2‖ ^ 2 = _
        rw [h1, h2, norm_zero, zero_pow two_ne_zero, zero_add, EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single e (fun e' _ he' ↦ by simp [he'])
          (fun h ↦ (h (Finset.mem_univ e)).elim)]
        simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc ‖f e.1.1 - f (e.1.1 + 1)‖ = ‖C x‖ := hCx_norm.symm
      _ ≤ ‖C‖ * ‖x‖ := C.le_opNorm x
      _ = ‖C‖ := by rw [hx_norm, mul_one]
      _ ≤ 1 := hC
  · intro hf
    refine C.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖C x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change ∑ e : ↥E, ‖(C x).ofLp.1 e‖ ^ 2 + ∑ e : ↥E, ‖(C x).ofLp.2 e‖ ^ 2 ≤
        ∑ e : ↥E, ‖x.ofLp.1 e‖ ^ 2 + ∑ e : ↥E, ‖x.ofLp.2 e‖ ^ 2
      have h1 : ∑ e : ↥E, ‖(C x).ofLp.1 e‖ ^ 2 ≤ ∑ e : ↥E, ‖x.ofLp.2 e‖ ^ 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [commutator_dolbeaultSpectralTriple_fst, norm_mul, mul_pow,
          show ‖f (e.1.1 + 1) - f e.1.1‖ = ‖f e.1.1 - f (e.1.1 + 1)‖ by rw [norm_sub_rev]]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (sq_le_one_iff₀ (norm_nonneg _) |>.mpr (hf e))
      have h2 : ∑ e : ↥E, ‖(C x).ofLp.2 e‖ ^ 2 ≤ ∑ e : ↥E, ‖x.ofLp.1 e‖ ^ 2 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [commutator_dolbeaultSpectralTriple_snd, norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (sq_le_one_iff₀ (norm_nonneg _) |>.mpr (hf e))
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Characterization of the closed Lip-unit ball of `dolbeaultLipSeminorm n E ζ`. -/
theorem dolbeaultLipSeminorm_le_one_iff (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (f : ZMod n → ℂ) :
    dolbeaultLipSeminorm n E ζ f ≤ 1 ↔ ∀ e : ↥E, ‖f e.1.1 - f (e.1.1 + 1)‖ ≤ 1 := by
  rw [dolbeaultLipSeminorm_apply, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
    NNReal.coe_one, coe_nnNorm]
  exact norm_commutator_dolbeaultSpectralTriple_le_one_iff n E ζ f

/-- `dolbeaultLipSeminorm` does not depend on the choice of left `C(V)`-linear potential `ζ`. -/
theorem dolbeaultLipSeminorm_indep_potential (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E)) :
    dolbeaultLipSeminorm n E ζ = dolbeaultLipSeminorm n E 0 := by
  ext f
  rw [dolbeaultLipSeminorm_apply, dolbeaultLipSeminorm_apply,
    commutator_dolbeaultSpectralTriple_eq_zero_potential]

/-- Connes' distance `connesDist n E ζ` is independent of the choice of left `C(V)`-linear
potential `ζ`. -/
theorem connesDist_indep_potential (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (φ ψ : WeakDual ℂ (ZMod n → ℂ)) :
    connesDist n E ζ φ ψ = connesDist n E 0 φ ψ := by
  rw [connesDist_def, connesDist_def, dolbeaultLipSeminorm_indep_potential]

/-! ### 4. Connes Distance Between Adjacent Vertices, Diameter Bound, and Counterexamples -/

private lemma connesDist_vertexState_succ_le_one (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (hout : ∀ μ : ZMod n, ∃ ν : ZMod n, (μ, ν) ∈ E) (μ : ZMod n) :
    connesDist n E ζ (vertexState n μ) (vertexState n (μ + 1)) ≤ 1 := by
  rw [connesDist_def, CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_def]
  refine sSup_le ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  rw [CStarAlgebra.ExtendedLipSeminorm.mem_closedUnitBall_iff,
    dolbeaultLipSeminorm_le_one_iff] at hf
  obtain ⟨ν, hν⟩ := hout μ
  have hle := hf ⟨(μ, ν), hν⟩
  rw [vertexState_apply, vertexState_apply, ← ENNReal.coe_one, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm]
  exact hle

/-- Repaired Lemma `\label{connes-distance}`: assuming `2 ≤ n` and every vertex has at least one
outgoing edge in `E`, `connesDist n E ζ (vertexState n μ) (vertexState n (μ + 1)) = 1` for every
`μ : ZMod n` (independent of `ζ`). -/
theorem connesDist_vertexState_succ (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (hn : 2 ≤ n) (hout : ∀ μ : ZMod n, ∃ ν : ZMod n, (μ, ν) ∈ E) (μ : ZMod n) :
    connesDist n E ζ (vertexState n μ) (vertexState n (μ + 1)) = 1 := by
  refine le_antisymm (connesDist_vertexState_succ_le_one n E ζ hout μ) ?_
  have hnt : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have hne : μ + 1 ≠ μ := fun h ↦ h10 (add_eq_left.mp h)
  let g : ZMod n → ℂ := vertexDelta n μ
  have hg_mem : g ∈ (dolbeaultLipSeminorm n E ζ).closedUnitBall := by
    rw [CStarAlgebra.ExtendedLipSeminorm.mem_closedUnitBall_iff, dolbeaultLipSeminorm_le_one_iff]
    intro e
    by_cases he1 : e.1.1 = μ
    · have he2 : e.1.1 + 1 ≠ μ := he1 ▸ hne
      simp [g, he1]
    · by_cases he2 : e.1.1 + 1 = μ
      · simp [g, he1, he2]
      · simp [g, he1, he2]
  have hval : (‖vertexState n μ g - vertexState n (μ + 1) g‖₊ : ℝ≥0∞) = 1 := by
    rw [vertexState_apply, vertexState_apply]
    simp [g, hne]
  rw [← hval, connesDist_def]
  exact CStarAlgebra.ExtendedLipSeminorm.nnnorm_sub_apply_le_mongeKantorovichEDist hg_mem

private lemma connesDist_vertexState_add_nat_le (n : ℕ) [NeZero n]
    (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (hout : ∀ μ : ZMod n, ∃ ν : ZMod n, (μ, ν) ∈ E) (μ : ZMod n) (k : ℕ) :
    connesDist n E ζ (vertexState n μ) (vertexState n (μ + k)) ≤ (k : ℝ≥0∞) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, add_zero, connesDist_def,
      CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_self]
    exact bot_le
  | succ k ih =>
    have hstep := connesDist_vertexState_succ_le_one n E ζ hout (μ + (k : ZMod n))
    have htri := (dolbeaultLipSeminorm n E ζ).mongeKantorovichEDist_triangle
      (vertexState n μ) (vertexState n (μ + (k : ZMod n)))
      (vertexState n (μ + (k : ZMod n) + 1))
    rw [← connesDist_def, ← connesDist_def, ← connesDist_def] at htri
    calc connesDist n E ζ (vertexState n μ) (vertexState n (μ + ((k + 1 : ℕ) : ZMod n)))
      _ = connesDist n E ζ (vertexState n μ) (vertexState n (μ + (k : ZMod n) + 1)) := by
          push_cast; rw [add_assoc]
      _ ≤ connesDist n E ζ (vertexState n μ) (vertexState n (μ + (k : ZMod n))) +
            connesDist n E ζ (vertexState n (μ + (k : ZMod n)))
              (vertexState n (μ + (k : ZMod n) + 1)) := htri
      _ ≤ (k : ℝ≥0∞) + 1 := add_le_add ih hstep
      _ = ((k + 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl

/-- Repaired Corollary `\label{diameter}`: assuming every vertex has at least one outgoing edge
in `E`, the Connes distance between any two vertex pure states is at most `⌊n / 2⌋`. -/
theorem connesDist_vertexState_le_half (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (hout : ∀ μ : ZMod n, ∃ ν : ZMod n, (μ, ν) ∈ E) (μ ν : ZMod n) :
    connesDist n E ζ (vertexState n μ) (vertexState n ν) ≤ ((n / 2 : ℕ) : ℝ≥0∞) := by
  let k : ℕ := (ν - μ).val
  have hk_lt : k < n := ZMod.val_lt (ν - μ)
  have hμk : μ + (k : ZMod n) = ν := by
    rw [show (k : ZMod n) = ν - μ from ZMod.natCast_zmod_val (ν - μ), add_sub_cancel]
  by_cases hk_half : k ≤ n / 2
  · rw [← hμk]
    exact (connesDist_vertexState_add_nat_le n E ζ hout μ k).trans (Nat.cast_le.mpr hk_half)
  · let m : ℕ := n - k
    have hm_half : m ≤ n / 2 := by omega
    have hνm : ν + (m : ZMod n) = μ := by
      have hkm : ((k + m : ℕ) : ZMod n) = 0 := by
        rw [show k + m = n by omega, ZMod.natCast_self]
      calc ν + (m : ZMod n) = μ + (k : ZMod n) + (m : ZMod n) := by rw [hμk]
        _ = μ + ((k + m : ℕ) : ZMod n) := by push_cast; ring
        _ = μ := by rw [hkm, add_zero]
    rw [connesDist_def, CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_comm,
      ← connesDist_def, ← hνm]
    exact (connesDist_vertexState_add_nat_le n E ζ hout ν m).trans (Nat.cast_le.mpr hm_half)

/-- Finite diameter of `V` under `connesDist n E ζ` when every vertex has an outgoing edge. -/
theorem connesDist_vertexState_lt_top (n : ℕ) [NeZero n] (E : Finset (ZMod n × ZMod n))
    (ζ : EdgeModule (ZMod n) E →ₗ[ZMod n → ℂ]
      BalancedTensorProduct ℂ (ZMod n → ℂ) (Polygon01Form n) (EdgeModule (ZMod n) E))
    (hout : ∀ μ : ZMod n, ∃ ν : ZMod n, (μ, ν) ∈ E) (μ ν : ZMod n) :
    connesDist n E ζ (vertexState n μ) (vertexState n ν) < ⊤ :=
  lt_of_le_of_lt (connesDist_vertexState_le_half n E ζ hout μ ν) (ENNReal.natCast_lt_top (n / 2))

/-- Erratum counterexample (`n = 1`): on the directed `1`-gon `E = {(0, 0)}`, every vertex has an
outgoing edge (`hout` holds), yet `connesDist 1 E 0 (vertexState 1 0) (vertexState 1 (0 + 1)) = 0`
rather than `1`. -/
theorem connesDist_vertexState_succ_n_eq_one_counterexample :
    let E : Finset (ZMod 1 × ZMod 1) := {(0, 0)}
    (∀ μ : ZMod 1, ∃ ν : ZMod 1, (μ, ν) ∈ E) ∧
      connesDist 1 E 0 (vertexState 1 0) (vertexState 1 (0 + 1)) = 0 ∧
      connesDist 1 E 0 (vertexState 1 0) (vertexState 1 (0 + 1)) ≠ 1 := by
  dsimp only
  refine ⟨fun μ ↦ ⟨0, by rw [Subsingleton.elim μ 0]; simp⟩, ?_, ?_⟩
  · rw [show (0 + 1 : ZMod 1) = 0 from Subsingleton.elim _ _, connesDist_def,
      CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_self]
  · rw [show (0 + 1 : ZMod 1) = 0 from Subsingleton.elim _ _, connesDist_def,
      CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_self]
    exact zero_ne_one

/-- Erratum counterexample (missing outgoing edge): on `n = 3` with the connected directed path
`E = {(1, 2), (2, 0)}` (where vertex `0` has no outgoing edge),
`connesDist 3 E 0 (vertexState 3 0) (vertexState 3 (0 + 1)) = 2`, refuting both the literal
`d(μ, μ + 1) = 1` claim in `\label{connes-distance}` and `d(μ, ν) ≤ ⌊3 / 2⌋ = 1` in
`\label{diameter}` when `hout` is omitted. -/
theorem connesDist_and_diameter_missing_outDeg_counterexample :
    let E : Finset (ZMod 3 × ZMod 3) := {(1, 2), (2, 0)}
    (1, 2) ∈ E ∧ (2, 0) ∈ E ∧ (∀ ν : ZMod 3, (0, ν) ∉ E) ∧
      connesDist 3 E 0 (vertexState 3 0) (vertexState 3 (0 + 1)) = 2 ∧
      connesDist 3 E 0 (vertexState 3 0) (vertexState 3 (0 + 1)) ≠ 1 ∧
      ¬ (connesDist 3 E 0 (vertexState 3 0) (vertexState 3 (0 + 1)) ≤ ((3 / 2 : ℕ) : ℝ≥0∞)) := by
  dsimp only
  let E : Finset (ZMod 3 × ZMod 3) := {(1, 2), (2, 0)}
  have h12 : (1, 2) ∈ E := by simp [E]
  have h20 : (2, 0) ∈ E := by simp [E]
  have h0out : ∀ ν : ZMod 3, (0, ν) ∉ E := fun ν hmem ↦ by
    simp only [E, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h01, _⟩ | ⟨h02, _⟩
    · exact (by decide : (0 : ZMod 3) ≠ 1) h01
    · exact (by decide : (0 : ZMod 3) ≠ 2) h02
  have hdist : connesDist 3 E 0 (vertexState 3 0) (vertexState 3 (0 + 1)) = 2 := by
    refine le_antisymm ?_ ?_
    · rw [connesDist_def, CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_def]
      refine sSup_le ?_
      rintro _ ⟨f, hf, rfl⟩
      dsimp only
      rw [CStarAlgebra.ExtendedLipSeminorm.mem_closedUnitBall_iff,
        dolbeaultLipSeminorm_le_one_iff] at hf
      have hf12 : ‖f 1 - f 2‖ ≤ 1 := by
        simpa [show (1 + 1 : ZMod 3) = 2 from rfl] using hf ⟨(1, 2), h12⟩
      have hf20 : ‖f 2 - f 0‖ ≤ 1 := by
        simpa [show (2 + 1 : ZMod 3) = 0 from rfl] using hf ⟨(2, 0), h20⟩
      have h01 : ‖f 0 - f (0 + 1)‖ ≤ 2 := by
        rw [zero_add, show f 0 - f 1 = (f 0 - f 2) + (f 2 - f 1) by ring]
        calc ‖(f 0 - f 2) + (f 2 - f 1)‖ ≤ ‖f 0 - f 2‖ + ‖f 2 - f 1‖ := norm_add_le _ _
          _ = ‖f 2 - f 0‖ + ‖f 1 - f 2‖ := by
              rw [norm_sub_rev (f 0) (f 2), norm_sub_rev (f 2) (f 1)]
          _ ≤ 1 + 1 := add_le_add hf20 hf12
          _ = 2 := by norm_num
      rw [vertexState_apply, vertexState_apply, ← ENNReal.coe_two, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_two]
      exact h01
    · let g : ZMod 3 → ℂ := fun μ ↦ if μ = 1 then 2 else if μ = 2 then 1 else 0
      have hg_mem : g ∈ (dolbeaultLipSeminorm 3 E 0).closedUnitBall := by
        rw [CStarAlgebra.ExtendedLipSeminorm.mem_closedUnitBall_iff,
          dolbeaultLipSeminorm_le_one_iff]
        intro e
        have he : e.1 = (1, 2) ∨ e.1 = (2, 0) := by
          rcases Finset.mem_insert.mp e.2 with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_singleton.mp h)
        rcases he with h | h
        · rw [h]
          have h21' : (2 : ZMod 3) ≠ 1 := by decide
          simp [g, h21', show (1 + 1 : ZMod 3) = 2 from rfl]
          norm_num
        · rw [h]
          have h21' : (2 : ZMod 3) ≠ 1 := by decide
          have h01' : (0 : ZMod 3) ≠ 1 := by decide
          have h02' : (0 : ZMod 3) ≠ 2 := by decide
          simp [g, h21', h01', h02', show (2 + 1 : ZMod 3) = 0 from rfl]
      have hval : (‖vertexState 3 0 g - vertexState 3 (0 + 1) g‖₊ : ℝ≥0∞) = 2 := by
        rw [vertexState_apply, vertexState_apply, zero_add]
        have h01' : (0 : ZMod 3) ≠ 1 := by decide
        have h02' : (0 : ZMod 3) ≠ 2 := by decide
        have hval_c : g 0 - g 1 = (-2 : ℂ) := by simp [g, h01', h02']
        rw [hval_c, ← ENNReal.coe_two, ENNReal.coe_inj]
        ext
        simp
      rw [← hval, connesDist_def]
      exact CStarAlgebra.ExtendedLipSeminorm.nnnorm_sub_apply_le_mongeKantorovichEDist hg_mem
  refine ⟨h12, h20, h0out, hdist, ?_, ?_⟩
  · rw [hdist]; norm_num
  · rw [hdist, show (3 / 2 : ℕ) = 1 from rfl, Nat.cast_one]
    norm_num

/-- Non-vacuity witness on the directed `3`-gon `E = {(0, 1), (1, 2), (2, 0)}`: the spectral
triple is compact, every vertex has an outgoing edge, `connesDist` equals `1` on adjacent
vertices, and the diameter is bounded by `⌊3 / 2⌋ = 1` for every potential `ζ`. -/
theorem dolbeaultSpectralTriple_directedThreeGon_nonvacuous :
    let E : Finset (ZMod 3 × ZMod 3) := {(0, 1), (1, 2), (2, 0)}
    2 ≤ 3 ∧ (∀ μ : ZMod 3, ∃ ν : ZMod 3, (μ, ν) ∈ E) ∧
      ∀ (ζ : EdgeModule (ZMod 3) E →ₗ[ZMod 3 → ℂ]
          BalancedTensorProduct ℂ (ZMod 3 → ℂ) (Polygon01Form 3) (EdgeModule (ZMod 3) E)),
        (dolbeaultSpectralTriple 3 E ζ).IsCompact ∧
        (∀ μ : ZMod 3, connesDist 3 E ζ (vertexState 3 μ) (vertexState 3 (μ + 1)) = 1) ∧
        (∀ μ ν : ZMod 3,
          connesDist 3 E ζ (vertexState 3 μ) (vertexState 3 ν) ≤ ((3 / 2 : ℕ) : ℝ≥0∞)) := by
  dsimp only
  let E : Finset (ZMod 3 × ZMod 3) := {(0, 1), (1, 2), (2, 0)}
  have hout : ∀ μ : ZMod 3, ∃ ν : ZMod 3, (μ, ν) ∈ E := by
    intro μ
    fin_cases μ
    · exact ⟨1, by simp only [E]; decide⟩
    · exact ⟨2, by simp only [E]; decide⟩
    · exact ⟨0, by simp only [E]; decide⟩
  refine ⟨by decide, hout, fun ζ ↦
    ⟨isCompact_dolbeaultSpectralTriple 3 E ζ,
      fun μ ↦ connesDist_vertexState_succ 3 E ζ (by decide) hout μ,
      fun μ ν ↦ connesDist_vertexState_le_half 3 E ζ hout μ ν⟩⟩

end

end Papers.arxiv_2407_11400
