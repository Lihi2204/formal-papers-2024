module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Grabowska, Paweł Korzeb, Kuba
   Krawczyk, "Tulczyjew triple on the Atiyah algebroid with connection", arXiv:2401.01700 (v1),
   https://arxiv.org/abs/2401.01700. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01700.TangentBundleTrivializations
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Cotangent-Level Iterated Bundle Trivializations (`T^*(TP)` and `T^*(T^*P)`)

Formalizes Sections 4.6–4.7 and 4.9 (`main.tex` lines 497–544 and 587–604) of
Grabowska–Korzeb–Krawczyk, *Tulczyjew triple on the Atiyah algebroid with connection*
(`arXiv:2401.01700v1`):

* Annihilator quotient isomorphism `(T^*_p P × T^*_v(TB)) / Ann ≃ₗ[ℝ] T^*_v(TB) × 𝔤^*`
  (`main.tex` L502–526).
* `i_{T^*TP} : T^*(TP) ≃ P ×_B T^*(TB) × 𝔤 × 𝔤^* × 𝔤^*` (`TrivCotangentTangent`,
  `\eqref{eq:triv_T*TP}`) and duality pairing (`\eqref{eq:triv_ev_T*TP}`, `main.tex` L542).
* `i_{T^*T^*P} : T^*(T^*P) ≃ P ×_B T^*(T^*B) × 𝔤^* × 𝔤^* × 𝔤` (`TrivDoubleCotangent`,
  `\eqref{eq:triv_T*T*P}`) and duality pairing (`\eqref{eq:triv_pairing_T*T*P}`, `main.tex` L602).
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite Set TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2401_01700

section BaseVars

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG]

/-- Trivialized cotangent-tangent bundle `P ×_B T^*(TB) × 𝔤 × 𝔤^* × 𝔤^*`
(`\eqref{eq:triv_T*TP}`). -/
@[ext]
structure TrivCotangentTangent
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] where
  /-- Base point `p ∈ P`. -/
  point : ManifoldTotalSpace G P
  /-- Base cotangent-tangent covector `ρ ∈ T^*(TB)` over `π(p)`. -/
  cotang : CotangentBundle IB.tangent (TangentBundle IB B)
  /-- Compatibility of base points in `B`: `τ_B(π_{TB}(ρ)) = π(p)`. -/
  base_eq : cotang.1.1 = principalProj G P point
  /-- Lie algebra factor `X ∈ 𝔤` (`π_{TP}`-fiber). -/
  alg : GroupLieAlgebra IG G
  /-- First coadjoint algebra factor `A ∈ 𝔤^*` (blue `𝔤^*`, pairing with `Y`). -/
  coad₁ : StrongDual ℝ (GroupLieAlgebra IG G)
  /-- Second coadjoint algebra factor `B ∈ 𝔤^*` (red `𝔤^*`, pairing with `Z`). -/
  coad₂ : StrongDual ℝ (GroupLieAlgebra IG G)

/-- Trivialized double cotangent bundle `P ×_B T^*(T^*B) × 𝔤^* × 𝔤^* × 𝔤`
(`\eqref{eq:triv_T*T*P}`). -/
@[ext]
structure TrivDoubleCotangent
    (IB : ModelWithCorners ℝ EB HB) (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] where
  /-- Base point `p ∈ P`. -/
  point : ManifoldTotalSpace G P
  /-- Base double cotangent covector `f ∈ T^*(T^*B)` over `π(p)`. -/
  cotcot : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B)
  /-- Compatibility of base points in `B`: `π_B(π_{T^*B}(f)) = π(p)`. -/
  base_eq : cotcot.1.1 = principalProj G P point
  /-- First coadjoint algebra factor `A ∈ 𝔤^*` (`π_{T^*P}`-fiber). -/
  coad₁ : StrongDual ℝ (GroupLieAlgebra IG G)
  /-- Second coadjoint algebra factor `B ∈ 𝔤^*` (blue `𝔤^*`, pairing with `Y`). -/
  coad₂ : StrongDual ℝ (GroupLieAlgebra IG G)
  /-- Lie algebra factor `X ∈ 𝔤` (black `𝔤`, pairing with `C ∈ 𝔤^*`). -/
  alg : GroupLieAlgebra IG G

section Common

variable
  {IB : ModelWithCorners ℝ EB HB}
  {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Section 4.6–4.7: Annihilator quotient, `i_{T^*TP}`, and pairing `\eqref{eq:triv_ev_T*TP}` -/

/-- The fibered tangent space `(TP ×_{TB} T(TB))_q` at `q = (p, v)` with `π(p) = τ_B(v)`,
consisting of pairs `(w_P, V)` with `dπ_p(w_P) = dτ_B(V)` (`main.tex` L504, L513). -/
def fiberedTangentSubmodule (p : ManifoldTotalSpace G P)
    (v : TangentBundle IB B) (hv : v.1 = principalProj G P p) :
    Submodule ℝ (TangentSpace (IB.prod IG) p × TangentSpace IB.tangent v) :=
  LinearMap.ker
    (((mfderiv (IB.prod IG) IB (principalProj G P) p).comp
        (ContinuousLinearMap.fst ℝ (TangentSpace (IB.prod IG) p) (TangentSpace IB.tangent v))) -
      ((hv ▸ mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B) v :
          TangentSpace IB.tangent v →L[ℝ] TangentSpace IB (principalProj G P p)).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace (IB.prod IG) p)
          (TangentSpace IB.tangent v)))).toLinearMap

/-- Annihilator `((TP ×_{TB} T(TB))_q)° ⊆ (T_p P →L[ℝ] ℝ) × (T_v(TB) →L[ℝ] ℝ)` (`main.tex`
L504, L517). -/
def fiberedTangentAnnihilator (p : ManifoldTotalSpace G P)
    (v : TangentBundle IB B) (hv : v.1 = principalProj G P p) :
    Submodule ℝ ((TangentSpace (IB.prod IG) p →L[ℝ] ℝ) × (TangentSpace IB.tangent v →L[ℝ] ℝ)) where
  carrier := {ψ | ∀ w ∈ fiberedTangentSubmodule p v hv, ψ.1 w.1 + ψ.2 w.2 = 0}
  add_mem' {ψ₁ ψ₂} ha hb w hw := by
    have h1 := ha w hw; have h2 := hb w hw
    change (ψ₁.1 w.1 + ψ₂.1 w.1) + (ψ₁.2 w.2 + ψ₂.2 w.2) = 0; linarith
  zero_mem' _ _ := by simp
  smul_mem' c {ψ} ha w hw := by
    have h1 := ha w hw
    change c * ψ.1 w.1 + c * ψ.2 w.2 = 0; rw [← mul_add, h1, mul_zero]

/-- Quotient isomorphism `(T^*_p P × T^*_v(TB)) / (TP ×_{TB} T(TB))° ≃ₗ[ℝ] T^*_v(TB) × 𝔤^*`
(`main.tex` L502–526), picking the canonical representative with `T^*_p B` part equal to `0`. -/
def PrincipalConnection.annihilatorQuotientEquiv (conn : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (v : TangentBundle IB B) (hv : v.1 = principalProj G P p) :
    (((TangentSpace (IB.prod IG) p →L[ℝ] ℝ) × (TangentSpace IB.tangent v →L[ℝ] ℝ)) ⧸
        (fiberedTangentAnnihilator (IB := IB) (IG := IG) (G := G) (P := P) p v hv)) ≃ₗ[ℝ]
      ((TangentSpace IB.tangent v →L[ℝ] ℝ) × StrongDual ℝ (GroupLieAlgebra IG G)) :=
  let liftT : TangentSpace IB.tangent v →L[ℝ] TangentSpace (IB.prod IG) p :=
    (conn.horizontalLift p).comp ((hv ▸ (mfderiv IB.tangent IB
      (Bundle.TotalSpace.proj : TangentBundle IB B → B) v) :
      TangentSpace IB.tangent v →L[ℝ] TangentSpace IB (principalProj G P p)))
  let Φ : ((TangentSpace (IB.prod IG) p →L[ℝ] ℝ) × (TangentSpace IB.tangent v →L[ℝ] ℝ)) →ₗ[ℝ]
      ((TangentSpace IB.tangent v →L[ℝ] ℝ) × StrongDual ℝ (GroupLieAlgebra IG G)) :=
    { toFun := fun ψ ↦ (ψ.1.comp liftT + ψ.2, ψ.1.comp (rightFundamentalCLM IB IG G P p))
      map_add' := fun ψ₁ ψ₂ ↦ Prod.ext (ContinuousLinearMap.ext fun u ↦ by
        change (ψ₁.1 (liftT u) + ψ₂.1 (liftT u)) + (ψ₁.2 u + ψ₂.2 u) =
          (ψ₁.1 (liftT u) + ψ₁.2 u) + (ψ₂.1 (liftT u) + ψ₂.2 u); ring)
        (ContinuousLinearMap.ext fun _ ↦ rfl)
      map_smul' := fun c ψ ↦ Prod.ext (ContinuousLinearMap.ext fun u ↦ by
        change c * ψ.1 (liftT u) + c * ψ.2 u = c * (ψ.1 (liftT u) + ψ.2 u); ring)
        (ContinuousLinearMap.ext fun _ ↦ rfl) }
  have hker : LinearMap.ker Φ =
      fiberedTangentAnnihilator (IB := IB) (IG := IG) (G := G) (P := P) p v hv := by
    ext ψ; rw [LinearMap.mem_ker]; constructor
    · intro h w hw
      have hw' : mfderiv (IB.prod IG) IB (principalProj G P) p w.1 =
          (hv ▸ mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B) v :
            TangentSpace IB.tangent v →L[ℝ] TangentSpace IB (principalProj G P p)) w.2 := by
        rw [fiberedTangentSubmodule, LinearMap.mem_ker] at hw; exact sub_eq_zero.mp hw
      have hdec := conn.eq_horizontalLift_add_fundamental p w.1
      rw [hw'] at hdec
      have h1w := DFunLike.congr_fun (congrArg Prod.fst h) w.2
      have h2w := DFunLike.congr_fun (congrArg Prod.snd h) (conn.evalLinear p w.1)
      change ψ.1 (liftT w.2) + ψ.2 w.2 = 0 at h1w
      change ψ.1 (rightFundamentalCLM IB IG G P p (conn.evalLinear p w.1)) = 0 at h2w
      rw [rightFundamentalCLM_apply] at h2w
      have hsplit : ψ.1 w.1 = ψ.1 (liftT w.2) +
          ψ.1 (rightFundamentalVectorField (IB.prod IG) (conn.evalLinear p w.1) p) := by
        conv_lhs => rw [hdec]
        rw [map_add]; rfl
      linarith
    · intro hψ
      refine Prod.ext (ContinuousLinearMap.ext fun u ↦ ?_) (ContinuousLinearMap.ext fun X ↦ ?_)
      · have hu : (liftT u, u) ∈ fiberedTangentSubmodule p v hv := by
          rw [fiberedTangentSubmodule, LinearMap.mem_ker]
          change mfderiv (IB.prod IG) IB (principalProj G P) p (liftT u) -
            (hv ▸ mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B) v :
              TangentSpace IB.tangent v →L[ℝ] TangentSpace IB (principalProj G P p)) u = 0
          dsimp only [liftT]
          rw [ContinuousLinearMap.comp_apply, conn.mfderiv_principalProj_horizontalLift, sub_self]
        exact hψ (liftT u, u) hu
      · have hX : (rightFundamentalCLM IB IG G P p X, 0) ∈ fiberedTangentSubmodule p v hv := by
          rw [fiberedTangentSubmodule, LinearMap.mem_ker]
          change mfderiv (IB.prod IG) IB (principalProj G P) p (rightFundamentalCLM IB IG G P p X) -
            (hv ▸ mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B) v :
              TangentSpace IB.tangent v →L[ℝ] TangentSpace IB (principalProj G P p)) 0 = 0
          rw [rightFundamentalCLM_apply, mfderiv_principalProj_rightFundamentalVectorField,
            map_zero,
            sub_zero]
        have h0 := hψ (rightFundamentalCLM IB IG G P p X, 0) hX
        change ψ.1 (rightFundamentalCLM IB IG G P p X) + ψ.2 0 = 0 at h0
        rw [map_zero, add_zero] at h0; exact h0
  have hsurj : Function.Surjective Φ := by
    rintro ⟨ρ, A⟩
    refine ⟨(A.comp (conn.evalLinear p), ρ), Prod.ext (ContinuousLinearMap.ext fun u ↦ ?_)
      (ContinuousLinearMap.ext fun X ↦ ?_)⟩
    · change A (conn.evalLinear p (conn.horizontalLift p _)) + ρ u = ρ u
      rw [conn.evalLinear_horizontalLift, map_zero, zero_add]
    · change A (conn.evalLinear p (rightFundamentalCLM IB IG G P p X)) = A X
      rw [rightFundamentalCLM_apply, conn.evalLinear_fundamental]
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj)

/-- Abstract dual splitting for a 3-factor continuous linear equivalence
`V ≃L[ℝ] W₁ × (W₂ × W₃)`. -/
private def dualSplitThree {V W₁ W₂ W₃ : Type*}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace W₁] [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₂] [AddCommGroup W₂] [Module ℝ W₂]
    [TopologicalSpace W₃] [AddCommGroup W₃] [Module ℝ W₃]
    (e : V ≃L[ℝ] W₁ × (W₂ × W₃)) :
    (V →L[ℝ] ℝ) ≃ (W₁ →L[ℝ] ℝ) × (W₂ →L[ℝ] ℝ) × (W₃ →L[ℝ] ℝ) where
  toFun ψ :=
    ((ψ.comp e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inl ℝ W₁ (W₂ × W₃)),
     (ψ.comp e.symm.toContinuousLinearMap).comp
       ((ContinuousLinearMap.inr ℝ W₁ (W₂ × W₃)).comp (ContinuousLinearMap.inl ℝ W₂ W₃)),
     (ψ.comp e.symm.toContinuousLinearMap).comp
       ((ContinuousLinearMap.inr ℝ W₁ (W₂ × W₃)).comp (ContinuousLinearMap.inr ℝ W₂ W₃)))
  invFun t := (t.1.coprod (t.2.1.coprod t.2.2)).comp e.toContinuousLinearMap
  left_inv ψ := by
    ext v
    have hsplit : ((e v).1, (0, 0)) + ((0, ((e v).2.1, 0)) + (0, (0, (e v).2.2))) = e v := by
      rcases e v with ⟨_, ⟨_, _⟩⟩; simp
    change ψ (e.symm ((e v).1, (0, 0))) +
      (ψ (e.symm (0, ((e v).2.1, 0))) + ψ (e.symm (0, (0, (e v).2.2)))) = ψ v
    rw [← map_add, ← map_add, ← map_add, ← map_add, hsplit, e.symm_apply_apply]
  right_inv t := by
    rcases t with ⟨f₁, f₂, f₃⟩
    refine Prod.ext (ContinuousLinearMap.ext fun w₁ ↦ ?_)
      (Prod.ext (ContinuousLinearMap.ext fun w₂ ↦ ?_) (ContinuousLinearMap.ext fun w₃ ↦ ?_))
    · change (f₁.coprod (f₂.coprod f₃)) (e (e.symm (w₁, (0, 0)))) = f₁ w₁
      rw [e.apply_symm_apply]; simp
    · change (f₁.coprod (f₂.coprod f₃)) (e (e.symm (0, (w₂, 0)))) = f₂ w₂
      rw [e.apply_symm_apply]; simp
    · change (f₁.coprod (f₂.coprod f₃)) (e (e.symm (0, (0, w₃)))) = f₃ w₃
      rw [e.apply_symm_apply]; simp

private theorem dualSplitThree_symm_apply_symm {V W₁ W₂ W₃ : Type*}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace W₁] [AddCommGroup W₁] [Module ℝ W₁]
    [TopologicalSpace W₂] [AddCommGroup W₂] [Module ℝ W₂]
    [TopologicalSpace W₃] [AddCommGroup W₃] [Module ℝ W₃]
    (e : V ≃L[ℝ] W₁ × (W₂ × W₃))
    (f₁ : W₁ →L[ℝ] ℝ) (f₂ : W₂ →L[ℝ] ℝ) (f₃ : W₃ →L[ℝ] ℝ)
    (w₁ : W₁) (w₂ : W₂) (w₃ : W₃) :
    (dualSplitThree e).symm (f₁, f₂, f₃) (e.symm (w₁, (w₂, w₃))) = f₁ w₁ + f₂ w₂ + f₃ w₃ := by
  change (f₁.coprod (f₂.coprod f₃)) (e (e.symm (w₁, (w₂, w₃)))) = f₁ w₁ + f₂ w₂ + f₃ w₃
  rw [e.apply_symm_apply, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply,
    add_assoc]

private theorem totalSpace_ext_eqRec {α F : Type*} {E : α → Type*} {a b : α} (h : a = b)
    {x : E a} {y : E b} (hxy : x = h ▸ y) : (⟨a, x⟩ : TotalSpace F E) = ⟨b, y⟩ := by
  subst h; cases hxy; rfl

private theorem cotangentBundle_dualSplitThree_left_inv
    {X EX HX Y EY HY W₂ W₃ W₃' : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
    [TopologicalSpace W₂] [AddCommGroup W₂] [Module ℝ W₂]
    [TopologicalSpace W₃] [AddCommGroup W₃] [Module ℝ W₃]
    (fproj : X → Y)
    (e : ∀ x : X, TangentSpace IX x ≃L[ℝ] TangentSpace IY (fproj x) × (W₂ × W₃))
    (bidual : (W₃ →L[ℝ] ℝ) ≃ W₃')
    {x₁ x₂ : X} (hx : x₁ = x₂) (hpf : fproj x₁ = fproj x₂)
    (α : TangentSpace IX x₂ →L[ℝ] ℝ) :
    let t := dualSplitThree (e x₂) α
    (⟨x₁, (dualSplitThree (e x₁)).symm (hpf ▸ t.1, t.2.1, bidual.symm (bidual t.2.2))⟩ :
      CotangentBundle IX X) = ⟨x₂, α⟩ := by
  subst hx
  simp only [bidual.symm_apply_apply]
  exact CotangentBundle.ext rfl fun v ↦
    DFunLike.congr_fun ((dualSplitThree (e x₁)).symm_apply_apply α) v

/-- Trivialization `i_{T^*TP} : T^*(TP) ≃ P ×_B T^*(TB) × 𝔤 × 𝔤^* × 𝔤^*` (`\eqref{eq:triv_T*TP}`),
dualizing `i_{TTP}` over `i_{TP}`. -/
def PrincipalConnection.trivTStarTP (conn : PrincipalConnection IB IG G P) :
    CotangentBundle (IB.prod IG).tangent (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) ≃
      TrivCotangentTangent IB IG G P where
  toFun ψ :=
    let t := dualSplitThree (conn.trivTTPFiberCLE ψ.1) ψ.2
    { point := ψ.1.1
      cotang := ⟨tangentMap (IB.prod IG) IB (principalProj G P) ψ.1, t.1⟩
      base_eq := rfl
      alg := conn.evalLinear ψ.1.1 ψ.1.2
      coad₁ := t.2.1
      coad₂ := t.2.2 }
  invFun q :=
    let z := conn.trivTP.symm ⟨q.point, q.base_eq ▸ q.cotang.1.2, q.alg⟩
    let hz : tangentMap (IB.prod IG) IB (principalProj G P) z = q.cotang.1 :=
      TotalSpace.ext q.base_eq.symm (heq_of_eq (by
        have h := conn.mfderiv_principalProj_trivTP_symm ⟨q.point, q.base_eq ▸ q.cotang.1.2, q.alg⟩
        rcases q with ⟨p, ⟨⟨b, vB⟩, ρ⟩, hbase, X, A, B'⟩
        dsimp only at hbase ⊢; subst hbase; exact h))
    ⟨z, (dualSplitThree (conn.trivTTPFiberCLE z)).symm (hz ▸ q.cotang.2, q.coad₁, q.coad₂)⟩
  left_inv ψ :=
    cotangentBundle_dualSplitThree_left_inv
      (tangentMap (IB.prod IG) IB (principalProj G P))
      (fun z ↦ conn.trivTTPFiberCLE z) (Equiv.refl _) (conn.trivTP.symm_apply_apply ψ.1)
      (congrArg (tangentMap (IB.prod IG) IB (principalProj G P))
        (conn.trivTP.symm_apply_apply ψ.1)) ψ.2
  right_inv q := by
    rcases q with ⟨p, ⟨⟨b, vB⟩, ρ⟩, hbase, X, A, B'⟩
    dsimp only at hbase; subst hbase
    set z := conn.trivTP.symm ⟨p, vB, X⟩
    have hz_v : mfderiv (IB.prod IG) IB (principalProj G P) z.1 z.2 = vB :=
      conn.mfderiv_principalProj_trivTP_symm ⟨p, vB, X⟩
    have hz : tangentMap (IB.prod IG) IB (principalProj G P) z = ⟨principalProj G P p, vB⟩ :=
      TotalSpace.ext rfl (heq_of_eq hz_v)
    have hz_X : conn.evalLinear z.1 z.2 = X := conn.evalLinear_trivTP_symm ⟨p, vB, X⟩
    have hsplit := (dualSplitThree (conn.trivTTPFiberCLE z)).apply_symm_apply (hz ▸ ρ, A, B')
    refine TrivCotangentTangent.ext rfl
      (totalSpace_ext_eqRec hz (congrArg Prod.fst hsplit))
      hz_X (congrArg (fun t ↦ t.2.1) hsplit) (congrArg (fun t ↦ t.2.2) hsplit)

@[simp]
theorem PrincipalConnection.trivTStarTP_point (conn : PrincipalConnection IB IG G P)
    (ψ : CotangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTStarTP ψ).point = ψ.1.1 := by rfl

@[simp]
theorem PrincipalConnection.trivTStarTP_cotang_fst (conn : PrincipalConnection IB IG G P)
    (ψ : CotangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTStarTP ψ).cotang.1 = tangentMap (IB.prod IG) IB (principalProj G P) ψ.1 := by rfl

@[simp]
theorem PrincipalConnection.trivTStarTP_alg (conn : PrincipalConnection IB IG G P)
    (ψ : CotangentBundle (IB.prod IG).tangent
      (TangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTStarTP ψ).alg = conn.evalLinear ψ.1.1 ψ.1.2 := by rfl

@[simp]
theorem PrincipalConnection.trivTStarTP_symm_proj (conn : PrincipalConnection IB IG G P)
    (q : TrivCotangentTangent IB IG G P) :
    (conn.trivTStarTP.symm q).1 = conn.trivTP.symm ⟨q.point, q.base_eq ▸ q.cotang.1.2, q.alg⟩ := by
  rfl

/-- Trivialized pairing between `T^*(TP)` and `T(TP)` (`\eqref{eq:triv_ev_T*TP}`, `main.tex` L542):
`⟨i_{T^*TP}⁻¹(p, ρ, X, A, B), i_{TTP}⁻¹(p, V, X, Y, Z)⟩ = ρ(V) + A(Y) + B(Z)`. -/
theorem PrincipalConnection.trivTStarTP_pairing (conn : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P) (vB : TangentSpace IB (principalProj G P p))
    (ρ : TangentSpace IB.tangent (⟨principalProj G P p, vB⟩ : TangentBundle IB B) →L[ℝ] ℝ)
    (V : TangentSpace IB.tangent (⟨principalProj G P p, vB⟩ : TangentBundle IB B))
    (X Y Z : GroupLieAlgebra IG G) (A B' : StrongDual ℝ (GroupLieAlgebra IG G)) :
    (conn.trivTStarTP.symm
        { point := p, cotang := ⟨⟨principalProj G P p, vB⟩, ρ⟩, base_eq := rfl,
          alg := X, coad₁ := A, coad₂ := B' }).2
      (conn.trivTTP.symm
        { point := p, ttang := ⟨⟨principalProj G P p, vB⟩, V⟩, base_eq := rfl,
          alg₁ := X, alg₂ := Y, alg₃ := Z }).2 =
      ρ V + A Y + B' Z := by
  set z := conn.trivTP.symm ⟨p, vB, X⟩
  have hz : tangentMap (IB.prod IG) IB (principalProj G P) z = ⟨principalProj G P p, vB⟩ :=
    TotalSpace.ext rfl (heq_of_eq (conn.mfderiv_principalProj_trivTP_symm ⟨p, vB, X⟩))
  have h1 := dualSplitThree_symm_apply_symm (conn.trivTTPFiberCLE z)
    (hz ▸ ρ) A B' (hz ▸ V) Y Z
  have hcast : ∀ (z₁ z₂ : TangentBundle IB B) (h : z₁ = z₂)
      (f : TangentSpace IB.tangent z₂ →L[ℝ] ℝ) (u : TangentSpace IB.tangent z₂),
      (h ▸ f) (h ▸ u) = f u := by rintro z₁ _ rfl f u; rfl
  have hV : (hz ▸ V : TangentSpace IB.tangent (tangentMap (IB.prod IG) IB (principalProj G P) z)) =
      (V : EB × EB) := by
    have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (h : z₁ = z₂) (u : TangentSpace IB.tangent z₂),
        ((h ▸ u : TangentSpace IB.tangent z₁) : EB × EB) = (u : EB × EB) := by
      rintro z₁ _ rfl u; rfl
    exact hgen _ _ hz V
  rw [hcast _ _ hz ρ V] at h1
  rw [trivTTP_symm_snd]
  change (dualSplitThree (conn.trivTTPFiberCLE z)).symm (hz ▸ ρ, A, B')
      ((conn.trivTTPFiberCLE z).symm (V, (Y, Z))) = ρ V + A Y + B' Z
  simpa only [hV] using h1

/-! ### Section 4.9: Trivialization `i_{T^*T^*P}` and pairing `\eqref{eq:triv_pairing_T*T*P}` -/

/-- Canonical finite-dimensional bidual equivalence `(𝔤^*)^* ≃L[ℝ] 𝔤`, used in `i_{T^*T^*P}`
(`\eqref{eq:triv_T*T*P}`). -/
def PrincipalConnection.strongDualBidualEquiv [FiniteDimensional ℝ EG]
    (_ : PrincipalConnection IB IG G P) :
    StrongDual ℝ (StrongDual ℝ (GroupLieAlgebra IG G)) ≃L[ℝ] GroupLieAlgebra IG G :=
  (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := EG))
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional).toContinuousLinearEquiv.symm

@[simp]
theorem PrincipalConnection.strongDualBidualEquiv_symm_apply [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (X : GroupLieAlgebra IG G)
    (C : StrongDual ℝ (GroupLieAlgebra IG G)) :
    conn.strongDualBidualEquiv.symm X C = C X := by rfl

@[simp]
theorem PrincipalConnection.apply_strongDualBidualEquiv [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (Φ : StrongDual ℝ (StrongDual ℝ (GroupLieAlgebra IG G)))
    (C : StrongDual ℝ (GroupLieAlgebra IG G)) :
    C (conn.strongDualBidualEquiv Φ) = Φ C :=
  DFunLike.congr_fun (conn.strongDualBidualEquiv.symm_apply_apply Φ) C

/-- Trivialization `i_{T^*T^*P} : T^*(T^*P) ≃ P ×_B T^*(T^*B) × 𝔤^* × 𝔤^* × 𝔤`
(`\eqref{eq:triv_T*T*P}`), dualizing `i_{TT^*P}` over `i_{T^*P}` using `(𝔤^*)^* ≃ 𝔤`. -/
def PrincipalConnection.trivTStarTStarP [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) :
    CotangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P)) ≃
      TrivDoubleCotangent IB IG G P where
  toFun θ :=
    let t := dualSplitThree (conn.trivTTStarPFiberCLE θ.1) θ.2
    { point := θ.1.1
      cotcot := ⟨conn.cotangentHorProj θ.1, t.1⟩
      base_eq := by rw [cotangentHorProj_apply]
      coad₁ := θ.1.2.comp (rightFundamentalCLM IB IG G P θ.1.1)
      coad₂ := t.2.1
      alg := conn.strongDualBidualEquiv t.2.2 }
  invFun q :=
    let α := conn.trivTStarP.symm ⟨q.point, q.base_eq ▸ q.cotcot.1.2, q.coad₁⟩
    let hα : conn.cotangentHorProj α = q.cotcot.1 := by
      rw [cotangentHorProj_apply]
      exact TotalSpace.ext q.base_eq.symm (heq_of_eq (by
        have h := conn.trivTStarP_symm_comp_horizontalLift
          ⟨q.point, q.base_eq ▸ q.cotcot.1.2, q.coad₁⟩
        rcases q with ⟨p, ⟨⟨b, φ0⟩, f⟩, hbase, A, B', X⟩
        dsimp only at hbase ⊢; subst hbase; exact h))
    ⟨α, (dualSplitThree (conn.trivTTStarPFiberCLE α)).symm
      (hα ▸ q.cotcot.2, q.coad₂, conn.strongDualBidualEquiv.symm q.alg)⟩
  left_inv θ := by
    let q : TrivDoubleCotangent IB IG G P :=
      let t := dualSplitThree (conn.trivTTStarPFiberCLE θ.1) θ.2
      { point := θ.1.1
        cotcot := ⟨conn.cotangentHorProj θ.1, t.1⟩
        base_eq := by rw [cotangentHorProj_apply]
        coad₁ := θ.1.2.comp (rightFundamentalCLM IB IG G P θ.1.1)
        coad₂ := t.2.1
        alg := conn.strongDualBidualEquiv t.2.2 }
    have hq_cov : (q.base_eq ▸ q.cotcot.1.2 :
        TangentSpace IB (principalProj G P θ.1.1) →L[ℝ] ℝ) =
        θ.1.2.comp (conn.horizontalLift θ.1.1) := by
      have hgen : ∀ (c : CotangentBundle IB B)
          (hc : c = ⟨principalProj G P θ.1.1, θ.1.2.comp (conn.horizontalLift θ.1.1)⟩)
          (hb : c.1 = principalProj G P θ.1.1),
          (hb ▸ c.2 : TangentSpace IB (principalProj G P θ.1.1) →L[ℝ] ℝ) =
            θ.1.2.comp (conn.horizontalLift θ.1.1) := by
        rintro _ rfl hb; cases hb; rfl
      exact hgen (conn.cotangentHorProj θ.1) (conn.cotangentHorProj_apply θ.1) q.base_eq
    have hx : conn.trivTStarP.symm ⟨q.point, q.base_eq ▸ q.cotcot.1.2, q.coad₁⟩ = θ.1 := by
      change conn.trivTStarP.symm ⟨θ.1.1, q.base_eq ▸ q.cotcot.1.2,
        θ.1.2.comp (rightFundamentalCLM IB IG G P θ.1.1)⟩ = θ.1
      rw [hq_cov]
      exact conn.trivTStarP.symm_apply_apply θ.1
    exact cotangentBundle_dualSplitThree_left_inv conn.cotangentHorProj
      (fun α ↦ conn.trivTTStarPFiberCLE α) conn.strongDualBidualEquiv.toEquiv
      hx (congrArg conn.cotangentHorProj hx) θ.2
  right_inv q := by
    rcases q with ⟨p, ⟨⟨b, φ0⟩, f⟩, hbase, A, B', X⟩
    dsimp only at hbase; subst hbase
    let α := conn.trivTStarP.symm ⟨p, φ0, A⟩
    have hα_φ : α.2.comp (conn.horizontalLift p) = φ0 :=
      conn.trivTStarP_symm_comp_horizontalLift ⟨p, φ0, A⟩
    have hα : conn.cotangentHorProj α = ⟨principalProj G P p, φ0⟩ := by
      rw [cotangentHorProj_apply]; exact TotalSpace.ext rfl (heq_of_eq hα_φ)
    have hα_A : α.2.comp (rightFundamentalCLM IB IG G P p) = A :=
      conn.trivTStarP_symm_comp_rightFundamentalCLM ⟨p, φ0, A⟩
    have hsplit := (dualSplitThree (conn.trivTTStarPFiberCLE α)).apply_symm_apply
      (hα ▸ f, B', conn.strongDualBidualEquiv.symm X)
    exact TrivDoubleCotangent.ext rfl
      (totalSpace_ext_eqRec hα (congrArg Prod.fst hsplit))
      hα_A (congrArg (fun t ↦ t.2.1) hsplit)
      ((congrArg conn.strongDualBidualEquiv (congrArg (fun t ↦ t.2.2) hsplit)).trans
        (conn.strongDualBidualEquiv.apply_symm_apply X))

@[simp]
theorem PrincipalConnection.trivTStarTStarP_point [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (θ : CotangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTStarTStarP θ).point = θ.1.1 := by rfl

@[simp]
theorem PrincipalConnection.trivTStarTStarP_cotcot_fst [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (θ : CotangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTStarTStarP θ).cotcot.1 = conn.cotangentHorProj θ.1 := by rfl

@[simp]
theorem PrincipalConnection.trivTStarTStarP_coad₁ [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (θ : CotangentBundle ((IB.prod IG).prod 𝓘(ℝ, (EB × EG) →L[ℝ] ℝ))
      (CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P))) :
    (conn.trivTStarTStarP θ).coad₁ = θ.1.2.comp (rightFundamentalCLM IB IG G P θ.1.1) := by rfl

@[simp]
theorem PrincipalConnection.trivTStarTStarP_symm_proj [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P) (q : TrivDoubleCotangent IB IG G P) :
    (conn.trivTStarTStarP.symm q).1 =
      conn.trivTStarP.symm ⟨q.point, q.base_eq ▸ q.cotcot.1.2, q.coad₁⟩ := by rfl

/-- Trivialized pairing between `T^*(T^*P)` and `T(T^*P)` (`\eqref{eq:triv_pairing_T*T*P}`,
`main.tex` L602):
`⟨i_{T^*T^*P}⁻¹(p, f, A, B, X), i_{TT^*P}⁻¹(p, φ, A, Y, C)⟩ = f(φ) + B(Y) + C(X)`. -/
theorem PrincipalConnection.trivTStarTStarP_pairing [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (p : ManifoldTotalSpace G P)
    (φ0 : TangentSpace IB (principalProj G P p) →L[ℝ] ℝ)
    (f : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ))
      (⟨principalProj G P p, φ0⟩ : CotangentBundle IB B) →L[ℝ] ℝ)
    (φ : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ))
      (⟨principalProj G P p, φ0⟩ : CotangentBundle IB B))
    (A B' C : StrongDual ℝ (GroupLieAlgebra IG G))
    (X Y : GroupLieAlgebra IG G) :
    (conn.trivTStarTStarP.symm
        { point := p, cotcot := ⟨⟨principalProj G P p, φ0⟩, f⟩, base_eq := rfl,
          coad₁ := A, coad₂ := B', alg := X }).2
      (conn.trivTTStarP.symm
        { point := p, ttcot := ⟨⟨principalProj G P p, φ0⟩, φ⟩, base_eq := rfl,
          coad := A, alg := Y, coadDot := C }).2 =
      f φ + B' Y + C X := by
  set α := conn.trivTStarP.symm ⟨p, φ0, A⟩
  have hα : conn.cotangentHorProj α = ⟨principalProj G P p, φ0⟩ := by
    rw [cotangentHorProj_apply]
    exact TotalSpace.ext rfl (heq_of_eq (conn.trivTStarP_symm_comp_horizontalLift ⟨p, φ0, A⟩))
  have h1 := dualSplitThree_symm_apply_symm (conn.trivTTStarPFiberCLE α)
    (hα ▸ f) B' (conn.strongDualBidualEquiv.symm X) (hα ▸ φ) Y C
  have hcast : ∀ (c₁ c₂ : CotangentBundle IB B) (h : c₁ = c₂)
      (g : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) c₂ →L[ℝ] ℝ)
      (u : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) c₂),
      (h ▸ g) (h ▸ u) = g u := by rintro c₁ _ rfl g u; rfl
  have hφ : (hα ▸ φ : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (conn.cotangentHorProj α)) =
      (φ : EB × (EB →L[ℝ] ℝ)) := by
    have hgen : ∀ (c₁ c₂ : CotangentBundle IB B) (h : c₁ = c₂)
        (u : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) c₂),
        ((h ▸ u : TangentSpace (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) c₁) : EB × (EB →L[ℝ] ℝ)) =
          (u : EB × (EB →L[ℝ] ℝ)) := by rintro c₁ _ rfl u; rfl
    exact hgen _ _ hα φ
  rw [hcast _ _ hα f φ] at h1
  rw [trivTTStarP_symm_snd]
  change (dualSplitThree (conn.trivTTStarPFiberCLE α)).symm
      (hα ▸ f, B', conn.strongDualBidualEquiv.symm X)
      ((conn.trivTTStarPFiberCLE α).symm (φ, (Y, C))) = f φ + B' Y + C X
  simpa only [hφ, strongDualBidualEquiv_symm_apply] using h1

end Common

end BaseVars

end Papers.arxiv_2401_01700
