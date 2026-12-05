module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.ConeAdjunction
public import Papers.arxiv_2412_10963.DecalageCat
public import Papers.arxiv_2412_10963.EventSpaceContextuality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Simplicial Distributions on Cone Scenarios: Join Decomposition and Explicit Formulas

Formalizes the décalage commutation and cone join decomposition for simplicial distributions on cone
scenarios $(CX, \Delta_{\mathbb{Z}_m})$ from Section 4.2 of `arXiv:2412.10963v1`:

1. **Commutation of $D$ and $\mathrm{Dec}^0$ (`distDecalageIso`)** and the connected cone–décalage
   convex equivalence `connectedConeDistEquiv` inducing the commutative diagram (`eq:Pro 2.23`)
   between $\Theta_{X, \mathrm{Dec}^0(Y)}$ and $\Theta_{CX, Y}$.
2. **Cone join decomposition (`pro:ThetaCXX`, `eq:TheataConeeeeee`)**: the convex equivalence
   `coneSDistEquiv` $\mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m}) \cong
   \bigstar_{j \in \mathbb{Z}_m} \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$, the component embeddings
   $\beta^{(j)}$ (`coneBeta`), and base restriction ($i^* \circ \beta^{(j)} = \mathrm{id}$).
3. **Explicit component formulas (`eq:Decompositionn`, `pjlambdajformula`)**: explicit formulas for
   weights $\lambda_j = \sum_b p_{(c, x)}(j, b)$ and normalized components $p^{(j)}_x(b)$.

## Main declarations

- `Papers.arxiv_2412_10963.distDecalageIso`,
  `Papers.arxiv_2412_10963.connectedConeDistEquiv`,
  `Papers.arxiv_2412_10963.thetaMap_coneSSet_comm`: $D(\mathrm{Dec}^0(Y)) \cong
  \mathrm{Dec}^0(D(Y))$ and Proposition 2.23 diagram (`eq:Pro 2.23`).
- `Papers.arxiv_2412_10963.coneSDistEquiv`,
  `Papers.arxiv_2412_10963.coneHomStdSimplexJoinEquiv`,
  `Papers.arxiv_2412_10963.coneBeta`,
  `Papers.arxiv_2412_10963.thetaMap_coneBeta_comm`: cone join decomposition
  (`pro:ThetaCXX`, `eq:TheataConeeeeee`).
- `Papers.arxiv_2412_10963.coneSDistEquiv_comp_weight`,
  `Papers.arxiv_2412_10963.coneSDistEquiv_comp_get_prob`,
  `Papers.arxiv_2412_10963.coneSDistEquiv_prob_conePairSimplex_cases`: explicit weight and
  normalized component formulas (`eq:Decompositionn`, `pjlambdajformula`).

## Source correspondence

- Section 4.2 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite Convexity

private lemma opp_simplex_cases {P : SimplexCategoryᵒᵖ → Prop}
    (h : ∀ n : ℕ, P (op ⦋n⦌)) (q : SimplexCategoryᵒᵖ) : P q := by
  induction q using Opposite.rec with
  | op q => induction q using SimplexCategory.rec with | _ n => exact h n

private noncomputable def stdSimplexEquivOfEquiv {α β : Type*} (e : α ≃ β) :
    ConvexEquiv (StdSimplex ℝ α) (StdSimplex ℝ β) where
  toFun := StdSimplex.affineMap e
  invFun := StdSimplex.affineMap e.symm
  left_inv P := by
    change (P.map e).map e.symm = P
    rw [StdSimplex.map_map]; have h : (fun x ↦ e.symm (e x)) = id := funext e.left_inv
    rw [h, StdSimplex.map_id]
  right_inv Q := by
    change (Q.map e.symm).map e = Q
    rw [StdSimplex.map_map]; have h : (fun x ↦ e (e.symm x)) = id := funext e.right_inv
    rw [h, StdSimplex.map_id]
  isAffineMap_toFun := (StdSimplex.affineMap (R := ℝ) (e : α → β)).isAffineMap

private lemma stdSimplexEquivOfEquiv_apply {α β : Type*} (e : α ≃ β) (P : StdSimplex ℝ α) :
    stdSimplexEquivOfEquiv e P = P.map e := rfl

private lemma stdSimplexEquivOfEquiv_symm_apply {α β : Type*} (e : α ≃ β) (Q : StdSimplex ℝ β) :
    (stdSimplexEquivOfEquiv e).symm Q = Q.map e.symm := by
  apply (stdSimplexEquivOfEquiv e).toEquiv.injective
  change (stdSimplexEquivOfEquiv e) ((stdSimplexEquivOfEquiv e).symm Q) =
    (stdSimplexEquivOfEquiv e) (Q.map e.symm)
  rw [ConvexEquiv.apply_symm_apply', stdSimplexEquivOfEquiv_apply, StdSimplex.map_map]
  have h : (fun x ↦ e (e.symm x)) = id := funext e.right_inv
  rw [h, StdSimplex.map_id]

private lemma stdSimplexEquivOfEquiv_symm_single {α β : Type*} (e : α ≃ β) (b : β) :
    (stdSimplexEquivOfEquiv e).symm (StdSimplex.single b) = StdSimplex.single (e.symm b) := by
  rw [stdSimplexEquivOfEquiv_symm_apply, StdSimplex.map_single]

/-! ### 1. Commutation $D(\mathrm{Dec}^0(Y)) \cong \mathrm{Dec}^0(D(Y))$ and
Proposition 2.23 Diagram -/

/-- Natural isomorphism $D(\mathrm{Dec}^0(Y)) \cong \mathrm{Dec}^0(D(Y))$ for any simplicial set
$Y$. -/
noncomputable def distDecalageIso (Y : SSet.{0}) :
    distFunctor.obj ((SimplicialObject.decalage (Type 0)).obj Y) ≅
      (SimplicialObject.decalage (Type 0)).obj (distFunctor.obj Y) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

@[simp, grind =]
theorem distDecalageIso_hom_app_apply (Y : SSet.{0}) (k : SimplexCategoryᵒᵖ)
    (P : (distFunctor.obj ((SimplicialObject.decalage (Type 0)).obj Y)).obj k) :
    (distDecalageIso Y).hom.app k P = P := by rfl

@[simp, grind =]
theorem distDecalageIso_inv_app_apply (Y : SSet.{0}) (k : SimplexCategoryᵒᵖ)
    (P : ((SimplicialObject.decalage (Type 0)).obj (distFunctor.obj Y)).obj k) :
    (distDecalageIso Y).inv.app k P = P := by rfl

theorem distDecalageIso_hom_comp_decalageForget (Y : SSet.{0}) :
    (distDecalageIso Y).hom ≫ (SimplicialObject.decalageForget (Type 0)).app (distFunctor.obj Y) =
      distFunctor.map ((SimplicialObject.decalageForget (Type 0)).app Y) := by
  refine SSet.hom_ext (opp_simplex_cases fun n ↦ ConcreteCategory.hom_ext _ _ fun P ↦ ?_)
  change ((SimplicialObject.decalageForget (Type 0)).app (distFunctor.obj Y)).app (op ⦋n⦌) P =
    P.map (((SimplicialObject.decalageForget (Type 0)).app Y).app (op ⦋n⦌))
  rw [SimplicialObject.decalageForget_app_app_op_mk,
    SimplicialObject.decalageForget_app_app_op_mk]
  rfl

/-- For connected $X$, the cone–décalage bijection induces a convex isomorphism
$\mathrm{sDist}(X, \mathrm{Dec}^0(Y)) \cong \mathrm{sDist}(CX, Y)$ (`eq:Pro 2.23`). -/
noncomputable def connectedConeDistEquiv {X : SSet.{0}} (hX : IsConnectedSSet X)
    (Y : SSet.{0}) :
    ConvexEquiv (sDist X ((SimplicialObject.decalage (Type 0)).obj Y))
      (sDist (coneSSet X) Y) where
  toFun p := connectedConeHomEquiv hX (distFunctor.obj Y) (p ≫ (distDecalageIso Y).hom)
  invFun q := (connectedConeHomEquiv hX (distFunctor.obj Y)).symm q ≫ (distDecalageIso Y).inv
  left_inv p := by
    dsimp only
    rw [Equiv.symm_apply_apply, Category.assoc, (distDecalageIso Y).hom_inv_id, Category.comp_id]
  right_inv q := by
    dsimp only
    rw [Category.assoc, (distDecalageIso Y).inv_hom_id, Category.comp_id, Equiv.apply_symm_apply]
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        apply (connectedConeHomEquiv hX (distFunctor.obj Y)).symm.injective
        rw [Equiv.symm_apply_apply]
        refine SSet.hom_ext (opp_simplex_cases fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
        have hlhs : (ConvexSpace.sConvexComb w).app (op ⦋n⦌) x =
            Convexity.iConvexComb (X := StdSimplex ℝ (Y _⦋n + 1⦌)) w (fun p ↦ p.app (op ⦋n⦌) x) :=
          sDist.sConvexComb_app w (op ⦋n⦌) x
        have hrhs : ((connectedConeHomEquiv hX (distFunctor.obj Y)).symm
              (ConvexSpace.sConvexComb (w.map fun p ↦
                connectedConeHomEquiv hX (distFunctor.obj Y) (p ≫ (distDecalageIso Y).hom)))).app
              (op ⦋n⦌) x =
            Convexity.iConvexComb (X := StdSimplex ℝ (Y _⦋n + 1⦌)) w
              (fun p ↦ (connectedConeHomEquiv hX (distFunctor.obj Y)
                (p ≫ (distDecalageIso Y).hom)).app (op ⦋n + 1⦌) (conePairSimplex x)) := by
          rw [connectedConeHomEquiv_symm_app, sDist.sConvexComb_app, Convexity.iConvexComb_map]
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, distDecalageIso_hom_app_apply, hlhs,
          hrhs]
        refine congrArg (Convexity.iConvexComb (X := StdSimplex ℝ (Y _⦋n + 1⦌)) w)
          (funext fun p ↦ ?_)
        dsimp only
        rw [connectedConeHomEquiv_conePairSimplex, NatTrans.comp_app, ConcreteCategory.comp_apply,
          distDecalageIso_hom_app_apply] }

theorem connectedConeDistEquiv_apply {X : SSet.{0}} (hX : IsConnectedSSet X) (Y : SSet.{0})
    (p : sDist X ((SimplicialObject.decalage (Type 0)).obj Y)) :
    connectedConeDistEquiv hX Y p =
      connectedConeHomEquiv hX (distFunctor.obj Y) (p ≫ (distDecalageIso Y).hom) := by
  rfl

@[simp, grind =]
theorem connectedConeDistEquiv_symm_apply {X : SSet.{0}} (hX : IsConnectedSSet X) (Y : SSet.{0})
    (q : sDist (coneSSet X) Y) :
    (connectedConeDistEquiv hX Y).symm q =
      (connectedConeHomEquiv hX (distFunctor.obj Y)).symm q ≫ (distDecalageIso Y).inv := by
  apply (connectedConeDistEquiv hX Y).toEquiv.injective
  change (connectedConeDistEquiv hX Y) ((connectedConeDistEquiv hX Y).symm q) =
    (connectedConeDistEquiv hX Y)
      ((connectedConeHomEquiv hX (distFunctor.obj Y)).symm q ≫ (distDecalageIso Y).inv)
  rw [ConvexEquiv.apply_symm_apply', connectedConeDistEquiv_apply, Category.assoc,
    (distDecalageIso Y).inv_hom_id, Category.comp_id, Equiv.apply_symm_apply]

@[simp, grind =]
theorem connectedConeDistEquiv_conePairSimplex {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y : SSet.{0}} (p : sDist X ((SimplicialObject.decalage (Type 0)).obj Y))
    {n : ℕ} (x : X _⦋n⦌) :
    (connectedConeDistEquiv hX Y p).app (op ⦋n + 1⦌) (conePairSimplex x) =
      p.app (op ⦋n⦌) x := by
  rw [connectedConeDistEquiv_apply, connectedConeHomEquiv_conePairSimplex, NatTrans.comp_app,
    ConcreteCategory.comp_apply, distDecalageIso_hom_app_apply]

@[simp, grind =]
theorem connectedConeDistEquiv_prob_conePairSimplex {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y : SSet.{0}} (p : sDist X ((SimplicialObject.decalage (Type 0)).obj Y))
    {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n + 1⦌) :
    (connectedConeDistEquiv hX Y p).prob (conePairSimplex x) y =
      p.prob x (y : (SimplicialObject.decalage (Type 0)).obj Y _⦋n⦌) := by
  refine (sDist.prob_def (connectedConeDistEquiv hX Y p) (conePairSimplex x) y).trans ?_
  refine (congrArg (fun d : StdSimplex ℝ (Y _⦋n + 1⦌) ↦ d.weights y)
    (connectedConeDistEquiv_conePairSimplex hX p x)).trans ?_
  exact (sDist.prob_def p x (y : (SimplicialObject.decalage (Type 0)).obj Y _⦋n⦌)).symm

@[grind =]
theorem connectedConeDistEquiv_symm_app {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y : SSet.{0}} (q : sDist (coneSSet X) Y) {n : ℕ} (x : X _⦋n⦌) :
    ((connectedConeDistEquiv hX Y).symm q).app (op ⦋n⦌) x =
      q.app (op ⦋n + 1⦌) (conePairSimplex x) := by
  rw [connectedConeDistEquiv_symm_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    distDecalageIso_inv_app_apply, connectedConeHomEquiv_symm_app]

@[grind =]
theorem connectedConeDistEquiv_symm_prob {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y : SSet.{0}} (q : sDist (coneSSet X) Y) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n + 1⦌) :
    ((connectedConeDistEquiv hX Y).symm q).prob x
        (y : (SimplicialObject.decalage (Type 0)).obj Y _⦋n⦌) =
      q.prob (conePairSimplex x) y := by
  refine (sDist.prob_def ((connectedConeDistEquiv hX Y).symm q) x
    (y : (SimplicialObject.decalage (Type 0)).obj Y _⦋n⦌)).trans ?_
  refine (congrArg (fun d : StdSimplex ℝ (Y _⦋n + 1⦌) ↦ d.weights y)
    (connectedConeDistEquiv_symm_app hX q x)).trans ?_
  exact (sDist.prob_def q (conePairSimplex x) y).symm

theorem connectedConeDistEquiv_detDist {X : SSet.{0}} (hX : IsConnectedSSet X) {Y : SSet.{0}}
    (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) :
    connectedConeDistEquiv hX Y (detDist φ) = detDist (connectedConeHomEquiv hX Y φ) := by
  apply (connectedConeDistEquiv hX Y).symm.toEquiv.injective
  change (connectedConeDistEquiv hX Y).symm (connectedConeDistEquiv hX Y (detDist φ)) =
    (connectedConeDistEquiv hX Y).symm (detDist (connectedConeHomEquiv hX Y φ))
  rw [ConvexEquiv.symm_apply_apply]
  apply sDist.ext; intro n x
  have hrhs := connectedConeDistEquiv_symm_app hX (detDist (connectedConeHomEquiv hX Y φ)) x
  rw [detDist_app, connectedConeHomEquiv_conePairSimplex] at hrhs
  exact (detDist_app φ (op ⦋n⦌) x).trans hrhs.symm

theorem pullbackMeas_coneIncl_connectedConeDistEquiv {X : SSet.{0}} (hX : IsConnectedSSet X)
    {Y : SSet.{0}} (p : sDist X ((SimplicialObject.decalage (Type 0)).obj Y)) :
    pullbackMeas (coneIncl X) Y (connectedConeDistEquiv hX Y p) =
      pushforwardOut ((SimplicialObject.decalageForget (Type 0)).app Y) p := by
  rw [pullbackMeas_apply, pushforwardOut_apply, connectedConeDistEquiv_apply,
    coneIncl_comp_connectedConeHomEquiv, Category.assoc, distDecalageIso_hom_comp_decalageForget]

/-- Convex equivalence $D(\mathbf{sSet}(X, \mathrm{Dec}^0(Y))) \cong D(\mathbf{sSet}(CX, Y))$
induced by `connectedConeHomEquiv`. -/
noncomputable def connectedConeHomStdSimplexEquiv {X : SSet.{0}} (hX : IsConnectedSSet X)
    (Y : SSet.{0}) :
    ConvexEquiv (StdSimplex ℝ (X ⟶ (SimplicialObject.decalage (Type 0)).obj Y))
      (StdSimplex ℝ (coneSSet X ⟶ Y)) :=
  stdSimplexEquivOfEquiv (connectedConeHomEquiv hX Y)

private lemma connectedConeHomStdSimplexEquiv_single {X : SSet.{0}} (hX : IsConnectedSSet X)
    (Y : SSet.{0}) (φ : X ⟶ (SimplicialObject.decalage (Type 0)).obj Y) :
    connectedConeHomStdSimplexEquiv hX Y (StdSimplex.single φ) =
      StdSimplex.single (connectedConeHomEquiv hX Y φ) := by
  change (StdSimplex.single (R := ℝ) φ).map (connectedConeHomEquiv hX Y) = _
  rw [StdSimplex.map_single]

/-- Commutative diagram in $\mathbf{Conv}$:
$\mathrm{connectedConeDistEquiv} \circ \Theta_{X, \mathrm{Dec}^0(Y)} =
\Theta_{CX, Y} \circ D(\mathrm{connectedConeHomEquiv})$. -/
theorem thetaMap_coneSSet_comm {X : SSet.{0}} (hX : IsConnectedSSet X) (Y : SSet.{0}) :
    (connectedConeDistEquiv hX Y).toAffineMap.comp
        (thetaMap X ((SimplicialObject.decalage (Type 0)).obj Y)) =
      (thetaMap (coneSSet X) Y).comp (connectedConeHomStdSimplexEquiv hX Y).toAffineMap := by
  apply StdSimplex.affineMap_ext; intro φ
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply, ConvexEquiv.toAffineMap_apply, thetaMap_single,
    connectedConeDistEquiv_detDist, connectedConeHomStdSimplexEquiv_single, thetaMap_single]

/-! ### 2. Outcome Isomorphism Push-Forwards and Cone Join Decomposition -/

private noncomputable def pushforwardOutEquiv {X Y Y' : SSet.{0}} (e : Y ≅ Y') :
    ConvexEquiv (sDist X Y) (sDist X Y') where
  toFun := pushforwardOut e.hom
  invFun := pushforwardOut e.inv
  left_inv p := by
    rw [pushforwardOut_apply, pushforwardOut_apply, Category.assoc,
      ← distFunctor.map_comp, e.hom_inv_id, distFunctor.map_id, Category.comp_id]
  right_inv q := by
    rw [pushforwardOut_apply, pushforwardOut_apply, Category.assoc,
      ← distFunctor.map_comp, e.inv_hom_id, distFunctor.map_id, Category.comp_id]
  isAffineMap_toFun := (pushforwardOut e.hom).isAffineMap

private lemma pushforwardOutEquiv_apply {X Y Y' : SSet.{0}} (e : Y ≅ Y') (p : sDist X Y) :
    pushforwardOutEquiv (X := X) e p = pushforwardOut e.hom p := rfl

private lemma pushforwardOutEquiv_symm_apply {X Y Y' : SSet.{0}} (e : Y ≅ Y')
    (q : sDist X Y') :
    (pushforwardOutEquiv (X := X) e).symm q = pushforwardOut e.inv q := by
  apply (pushforwardOutEquiv (X := X) e).toEquiv.injective
  change (pushforwardOutEquiv (X := X) e) ((pushforwardOutEquiv (X := X) e).symm q) =
    (pushforwardOutEquiv (X := X) e) (pushforwardOut e.inv q)
  rw [ConvexEquiv.apply_symm_apply', pushforwardOutEquiv_apply, pushforwardOut_apply,
    pushforwardOut_apply, Category.assoc, ← distFunctor.map_comp, e.inv_hom_id,
    distFunctor.map_id, Category.comp_id]

private noncomputable def homOutStdSimplexEquiv (X : SSet.{0}) {Y Y' : SSet.{0}} (e : Y ≅ Y') :
    ConvexEquiv (StdSimplex ℝ (X ⟶ Y)) (StdSimplex ℝ (X ⟶ Y')) :=
  stdSimplexEquivOfEquiv
    { toFun := fun φ ↦ φ ≫ e.hom
      invFun := fun ψ ↦ ψ ≫ e.inv
      left_inv := fun φ ↦ by dsimp only; rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      right_inv := fun ψ ↦ by dsimp only; rw [Category.assoc, e.inv_hom_id, Category.comp_id] }

private lemma homOutStdSimplexEquiv_symm_single (X : SSet.{0}) {Y Y' : SSet.{0}} (e : Y ≅ Y')
    (ψ : X ⟶ Y') :
    (homOutStdSimplexEquiv X e).symm (StdSimplex.single ψ) = StdSimplex.single (ψ ≫ e.inv) :=
  stdSimplexEquivOfEquiv_symm_single _ ψ

private lemma pushforwardOutEquiv_comp_thetaMap (X : SSet.{0}) {Y Y' : SSet.{0}} (e : Y ≅ Y') :
    (pushforwardOutEquiv (X := X) e).toAffineMap.comp (thetaMap X Y) =
      (thetaMap X Y').comp (homOutStdSimplexEquiv X e).toAffineMap := by
  apply StdSimplex.affineMap_ext; intro φ
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexEquiv.toAffineMap_apply,
    thetaMap_single, pushforwardOutEquiv_apply, pushforwardOut_detDist]
  change _ = thetaMap X Y' ((StdSimplex.single φ).map (fun ψ : X ⟶ Y ↦ ψ ≫ e.hom))
  rw [StdSimplex.map_single, thetaMap_single]

/-- Canonical convex isomorphism $\mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m}) \cong
\bigstar_{j \in \mathbb{Z}_m} \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ for connected $X$
(`pro:ThetaCXX`, `eq:Introstar`). -/
noncomputable def coneSDistEquiv (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] :
    ConvexEquiv (sDist (coneSSet X) (deltaZMod m))
      (ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m)) :=
  ((connectedConeDistEquiv hX (deltaZMod m)).symm.trans
    (pushforwardOutEquiv (X := X) (decalageDeltaZModIso m))).trans
    (sDistSigmaEquiv (fun _ : ZMod m ↦ deltaZMod m) hX)

/-- Canonical convex isomorphism $D(\mathbf{sSet}(CX, \Delta_{\mathbb{Z}_m})) \cong
\bigstar_{j \in \mathbb{Z}_m} D(\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m}))$ for connected $X$
(`pro:ThetaCXX`). -/
noncomputable def coneHomStdSimplexJoinEquiv (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] :
    ConvexEquiv (StdSimplex ℝ (coneSSet X ⟶ deltaZMod m))
      (ConvexJoin fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m)) :=
  ((connectedConeHomStdSimplexEquiv hX (deltaZMod m)).symm.trans
    (homOutStdSimplexEquiv X (decalageDeltaZModIso m))).trans
    (homStdSimplexJoinEquiv X (fun _ : ZMod m ↦ deltaZMod m) hX)

/-- Component embedding $\beta^{(j)} \colon \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m}) \to
\mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$, placing $j \in \mathbb{Z}_m$
at the cone vertex and $p_x$ on the remaining coordinates over $(c, x)$. -/
noncomputable def coneBeta (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (j : ZMod m) :
    ConvexSpace.AffineMap ℝ (sDist X (deltaZMod m)) (sDist (coneSSet X) (deltaZMod m)) :=
  (coneSDistEquiv X hX m).symm.toAffineMap.comp
    (ConvexJoin.kappa (fun _ : ZMod m ↦ sDist X (deltaZMod m)) j)

@[simp, grind =]
theorem coneSDistEquiv_symm_kappa (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (j : ZMod m) (p : sDist X (deltaZMod m)) :
    (coneSDistEquiv X hX m).symm
        (ConvexJoin.kappa (fun _ : ZMod m ↦ sDist X (deltaZMod m)) j p) =
      coneBeta X hX m j p := by
  rw [coneBeta, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply]

theorem coneSDistEquiv_symm_toAffineMap (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] :
    (coneSDistEquiv X hX m).symm.toAffineMap = ConvexJoin.desc (coneBeta X hX m) := by
  rw [ConvexJoin.desc_unique]; intro j
  apply ConvexSpace.AffineMap.ext; funext p
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexEquiv.toAffineMap_apply,
    coneSDistEquiv_symm_kappa, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexJoin.desc_kappa_apply]

theorem coneBeta_eq (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (j : ZMod m) (p : sDist X (deltaZMod m)) :
    coneBeta X hX m j p =
      connectedConeDistEquiv hX (deltaZMod m)
        (pushforwardOut ((sigmaSSetIncl (fun _ : ZMod m ↦ deltaZMod m) j) ≫
          (decalageDeltaZModIso m).inv) p) := by
  rw [← coneSDistEquiv_symm_kappa, coneSDistEquiv, convexEquiv_trans_symm_apply,
    convexEquiv_trans_symm_apply, ConvexEquiv.symm_symm, sDistSigmaEquiv_symm_kappa,
    pushforwardOutEquiv_symm_apply]
  apply congrArg (connectedConeDistEquiv hX (deltaZMod m))
  rw [pushforwardOut_apply, pushforwardOut_apply, pushforwardOut_apply, distFunctor.map_comp,
    Category.assoc]

@[simp, grind =]
theorem coneBeta_prob_conePairSimplex (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (j : ZMod m) (p : sDist X (deltaZMod m))
    {n : ℕ} (x : X _⦋n⦌) (a : (deltaZMod m) _⦋n + 1⦌) :
    (coneBeta X hX m j p).prob (conePairSimplex x) a =
      if a 0 = j then p.prob x (fun t ↦ a t.succ) else 0 := by
  rw [coneBeta_eq, connectedConeDistEquiv_prob_conePairSimplex]
  let g := (sigmaSSetIncl (fun _ : ZMod m ↦ deltaZMod m) j) ≫ (decalageDeltaZModIso m).inv
  have hp : (pushforwardOut g p).prob x
        (a : (SimplicialObject.decalage (Type 0)).obj (deltaZMod m) _⦋n⦌) =
      ((p.app (op ⦋n⦌) x).map (g.app (op ⦋n⦌))).weights a := by
    refine (sDist.prob_def (pushforwardOut g p) x
      (a : (SimplicialObject.decalage (Type 0)).obj (deltaZMod m) _⦋n⦌)).trans ?_
    exact congrArg (fun d : StdSimplex ℝ ((deltaZMod m) _⦋n + 1⦌) ↦ d.weights a)
      (pushforwardOut_app g p (op ⦋n⦌) x)
  rw [hp]
  let f : (deltaZMod m) _⦋n⦌ → (deltaZMod m) _⦋n + 1⦌ := g.app (op ⦋n⦌)
  have hf : ∀ b : (deltaZMod m) _⦋n⦌, f b = Fin.cases (motive := fun _ ↦ ZMod m) j b := by
    intro b
    dsimp only [f, g]
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, sigmaSSetIncl_app_apply]
    exact (decalageDeltaZModIso_inv_app_apply m n j b).trans rfl
  have hinj : Function.Injective f := fun b₁ b₂ h ↦ funext fun t ↦ by
    have h' := congrFun h t.succ
    rw [hf, hf] at h'
    exact h'
  split_ifs with ha0
  · let b : (deltaZMod m) _⦋n⦌ := fun t ↦ a t.succ
    have hfa : f b = a := funext fun t ↦ by
      cases t using Fin.cases with
      | zero => exact (congrFun (hf b) 0).trans ha0.symm
      | succ u => exact congrFun (hf b) u.succ
    conv_lhs => rw [← hfa]
    exact (StdSimplex.weights_map_apply_of_injective hinj (p.app (op ⦋n⦌) x) b).trans
      (sDist.prob_def p x b).symm
  · refine (StdSimplex.mem_range_map_iff f _).1 ⟨p.app (op ⦋n⦌) x, rfl⟩ a ?_
    rintro ⟨b, hb⟩
    have h0 := congrFun hb 0
    rw [hf] at h0
    exact ha0 h0.symm

/-- Restricting $\beta^{(j)}(p) \in \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ along the base
inclusion $i \colon X \hookrightarrow CX$ recovers $p$. -/
theorem pullbackMeas_coneIncl_coneBeta (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (j : ZMod m) (p : sDist X (deltaZMod m)) :
    pullbackMeas (coneIncl X) (deltaZMod m) (coneBeta X hX m j p) = p := by
  rw [coneBeta_eq, pullbackMeas_coneIncl_connectedConeDistEquiv, pushforwardOut_apply,
    pushforwardOut_apply, Category.assoc, ← distFunctor.map_comp]
  have hid : ((sigmaSSetIncl (fun _ : ZMod m ↦ deltaZMod m) j) ≫ (decalageDeltaZModIso m).inv) ≫
      (SimplicialObject.decalageForget (Type 0)).app (deltaZMod m) = 𝟙 (deltaZMod m) := by
    refine SSet.hom_ext (opp_simplex_cases fun n ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
      ConcreteCategory.comp_apply, sigmaSSetIncl_app_apply, NatTrans.id_app,
      ConcreteCategory.id_apply]
    have h1 := decalageDeltaZModIso_inv_app_apply m n j b
    rw [h1]
    exact (congrArg (fun k : ((SimplicialObject.decalage (Type 0)).obj (deltaZMod m)) _⦋n⦌ ⟶
        (deltaZMod m) _⦋n⦌ ↦ k (Fin.cases j b))
      (SimplicialObject.decalageForget_app_app_op_mk (deltaZMod m) n)).trans
      (funext fun _ ↦ rfl)
  rw [hid, distFunctor.map_id, Category.comp_id]

theorem pullbackMeas_coneIncl_comp_coneSDistEquiv_symm (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] :
    (pullbackMeas (coneIncl X) (deltaZMod m)).comp (coneSDistEquiv X hX m).symm.toAffineMap =
      ConvexJoin.desc
        (fun _ : ZMod m ↦ ConvexSpace.AffineMap.id (R := ℝ) (sDist X (deltaZMod m))) := by
  rw [ConvexJoin.desc_unique]; intro j
  apply ConvexSpace.AffineMap.ext; funext p
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexEquiv.toAffineMap_apply,
    coneSDistEquiv_symm_kappa, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexJoin.desc_kappa_apply, ConvexSpace.AffineMap.id_apply]
  exact pullbackMeas_coneIncl_coneBeta X hX m j p

theorem pullbackMeas_coneIncl_hom_comp_coneHomStdSimplexJoinEquiv_symm (X : SSet.{0})
    (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    (StdSimplex.affineMap (fun φ : coneSSet X ⟶ deltaZMod m ↦ coneIncl X ≫ φ)).comp
        (coneHomStdSimplexJoinEquiv X hX m).symm.toAffineMap =
      ConvexJoin.desc
        (fun _ : ZMod m ↦ ConvexSpace.AffineMap.id (R := ℝ) (StdSimplex ℝ (X ⟶ deltaZMod m))) := by
  rw [ConvexJoin.desc_unique]; intro j
  apply StdSimplex.affineMap_ext; intro φ
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexJoin.desc_kappa_apply, ConvexSpace.AffineMap.id_apply,
    StdSimplex.coe_affineMap, coneHomStdSimplexJoinEquiv, convexEquiv_trans_symm_apply,
    convexEquiv_trans_symm_apply, ConvexEquiv.symm_symm, homStdSimplexJoinEquiv_symm_kappa,
    StdSimplex.map_single, homOutStdSimplexEquiv_symm_single,
    connectedConeHomStdSimplexEquiv_single]
  change (StdSimplex.single _).map (fun ψ : coneSSet X ⟶ deltaZMod m ↦ coneIncl X ≫ ψ) = _
  rw [StdSimplex.map_single]
  congr 1
  rw [coneIncl_comp_connectedConeHomEquiv]
  refine SSet.hom_ext (opp_simplex_cases fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    sigmaSSetIncl_app_apply]
  have h1 := decalageDeltaZModIso_inv_app_apply m n j (φ.app (op ⦋n⦌) x)
  rw [h1]
  exact (congrArg (fun k : ((SimplicialObject.decalage (Type 0)).obj (deltaZMod m)) _⦋n⦌ ⟶
      (deltaZMod m) _⦋n⦌ ↦ k (Fin.cases j (φ.app (op ⦋n⦌) x)))
    (SimplicialObject.decalageForget_app_app_op_mk (deltaZMod m) n)).trans
    (funext fun _ ↦ rfl)

/-- Proposition: commutative diagram in
$\mathbf{Conv}$ relating $\Theta_{CX, \Delta_{\mathbb{Z}_m}}$ and
$\bigstar_{j \in \mathbb{Z}_m} \Theta_{X, \Delta_{\mathbb{Z}_m}}$. -/
theorem thetaMap_coneBeta_comm (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    (coneSDistEquiv X hX m).symm.toAffineMap.comp
        (ConvexJoin.map fun _ : ZMod m ↦ thetaMap X (deltaZMod m)) =
      (thetaMap (coneSSet X) (deltaZMod m)).comp
        (coneHomStdSimplexJoinEquiv X hX m).symm.toAffineMap := by
  let eHom₁ := connectedConeHomStdSimplexEquiv hX (deltaZMod m)
  let eDist₁ := connectedConeDistEquiv hX (deltaZMod m)
  let eHom₂ := homOutStdSimplexEquiv X (decalageDeltaZModIso m)
  let eDist₂ := pushforwardOutEquiv (X := X) (decalageDeltaZModIso m)
  let eHom₃ := homStdSimplexJoinEquiv X (fun _ : ZMod m ↦ deltaZMod m) hX
  let eDist₃ := sDistSigmaEquiv (fun _ : ZMod m ↦ deltaZMod m) hX
  apply ConvexSpace.AffineMap.ext; funext z
  have h3 := DFunLike.congr_fun (thetaMap_comp_homJoin X (fun _ : ZMod m ↦ deltaZMod m) hX) z
  have h2 := DFunLike.congr_fun
    (pushforwardOutEquiv_comp_thetaMap X (decalageDeltaZModIso m)) (eHom₂.symm (eHom₃.symm z))
  have h1 := DFunLike.congr_fun (thetaMap_coneSSet_comm hX (deltaZMod m))
    (eHom₂.symm (eHom₃.symm z))
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply] at h1 h2 h3 ⊢
  have h1' : eDist₁.symm (thetaMap (coneSSet X) (deltaZMod m)
      (eHom₁ (eHom₂.symm (eHom₃.symm z)))) =
      thetaMap X ((SimplicialObject.decalage (Type 0)).obj (deltaZMod m))
        (eHom₂.symm (eHom₃.symm z)) := by
    rw [← h1, ConvexEquiv.symm_apply_apply]
  have h2' : thetaMap X ((SimplicialObject.decalage (Type 0)).obj (deltaZMod m))
      (eHom₂.symm (eHom₃.symm z)) =
      eDist₂.symm (thetaMap X (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) (eHom₃.symm z)) := by
    apply eDist₂.toEquiv.injective
    change eDist₂ (thetaMap X ((SimplicialObject.decalage (Type 0)).obj (deltaZMod m))
      (eHom₂.symm (eHom₃.symm z))) =
      eDist₂ (eDist₂.symm (thetaMap X (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) (eHom₃.symm z)))
    rw [h2, ConvexEquiv.apply_symm_apply', ConvexEquiv.apply_symm_apply']
  have hsymm_eq : eHom₁ (eHom₂.symm (eHom₃.symm z)) =
      (coneHomStdSimplexJoinEquiv X hX m).symm z := by
    rw [coneHomStdSimplexJoinEquiv, convexEquiv_trans_symm_apply, convexEquiv_trans_symm_apply,
      ConvexEquiv.symm_symm]
  have hdist_eq : (coneSDistEquiv X hX m).symm
      (ConvexJoin.map (fun _ : ZMod m ↦ thetaMap X (deltaZMod m)) z) =
      eDist₁ (eDist₂.symm (eDist₃.symm
        (ConvexJoin.map (fun _ : ZMod m ↦ thetaMap X (deltaZMod m)) z))) := by
    rw [coneSDistEquiv, convexEquiv_trans_symm_apply, convexEquiv_trans_symm_apply,
      ConvexEquiv.symm_symm]
  rw [hdist_eq, h3, ← h2', ← h1', ConvexEquiv.apply_symm_apply', hsymm_eq]

theorem coneSDistEquiv_comp_thetaMap (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] :
    (coneSDistEquiv X hX m).toAffineMap.comp (thetaMap (coneSSet X) (deltaZMod m)) =
      (ConvexJoin.map fun _ : ZMod m ↦ thetaMap X (deltaZMod m)).comp
        (coneHomStdSimplexJoinEquiv X hX m).toAffineMap := by
  apply ConvexSpace.AffineMap.ext; funext P
  have h := congrArg (coneSDistEquiv X hX m)
    (DFunLike.congr_fun (thetaMap_coneBeta_comm X hX m) (coneHomStdSimplexJoinEquiv X hX m P))
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply, ConvexEquiv.apply_symm_apply',
    ConvexEquiv.symm_apply_apply] at h ⊢
  exact h.symm

/-! ### 3. Explicit Decomposition Formulas -/

private lemma coneSDistEquiv_prob_aux {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) (p : sDist (coneSSet X) (deltaZMod m)) {n : ℕ} (x : X _⦋n⦌)
    (j : ZMod m) (b : (deltaZMod m) _⦋n⦌) :
    (pushforwardOut (decalageDeltaZModIso m).hom
        ((connectedConeDistEquiv hX (deltaZMod m)).symm p)).prob x
          (⟨j, b⟩ : (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) _⦋n⦌) =
      p.prob (conePairSimplex x) (Fin.cases (motive := fun _ ↦ ZMod m) j b) := by
  let q₁ := (connectedConeDistEquiv hX (deltaZMod m)).symm p
  have h0 : (pushforwardOut (decalageDeltaZModIso m).hom q₁).prob x
        (⟨j, b⟩ : (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) _⦋n⦌) =
      ((q₁.app (op ⦋n⦌) x).map ((decalageDeltaZModIso m).hom.app (op ⦋n⦌))).weights
        (⟨j, b⟩ : (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) _⦋n⦌) := by
    refine (sDist.prob_def (pushforwardOut (decalageDeltaZModIso m).hom q₁) x
      (⟨j, b⟩ : (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) _⦋n⦌)).trans ?_
    exact congrArg (fun d : StdSimplex ℝ ((sigmaSSet fun _ : ZMod m ↦ deltaZMod m) _⦋n⦌) ↦
        d.weights ⟨j, b⟩)
      (pushforwardOut_app (decalageDeltaZModIso m).hom q₁ (op ⦋n⦌) x)
  rw [h0]
  have hinj : Function.Injective ((decalageDeltaZModIso m).hom.app (op ⦋n⦌)) :=
    Function.LeftInverse.injective (g := (decalageDeltaZModIso m).inv.app (op ⦋n⦌)) fun a ↦
      congrArg (fun k : (SimplicialObject.decalage (Type 0)).obj (deltaZMod m) ⟶
        (SimplicialObject.decalage (Type 0)).obj (deltaZMod m) ↦ k.app (op ⦋n⦌) a)
        (decalageDeltaZModIso m).hom_inv_id
  let a := (decalageDeltaZModIso m).inv.app (op ⦋n⦌)
    (⟨j, b⟩ : (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) _⦋n⦌)
  have heq : ((decalageDeltaZModIso m).hom.app (op ⦋n⦌)) a =
      (⟨j, b⟩ : (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) _⦋n⦌) :=
    congrArg (fun k : (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) ⟶
        (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) ↦ k.app (op ⦋n⦌) ⟨j, b⟩)
      (decalageDeltaZModIso m).inv_hom_id
  have ha : (a : (deltaZMod m) _⦋n + 1⦌) = Fin.cases (motive := fun _ ↦ ZMod m) j b :=
    (decalageDeltaZModIso_inv_app_apply m n j b).trans rfl
  rw [← heq, StdSimplex.weights_map_apply_of_injective hinj]
  exact (sDist.prob_def q₁ x a).symm.trans
    (by simpa only [ha] using connectedConeDistEquiv_symm_prob hX p x a)

private lemma coneSDistEquiv_eq_sDistSigmaEquiv {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (coneSSet X) (deltaZMod m)) :
    coneSDistEquiv X hX m p =
      sDistSigmaEquiv (fun _ : ZMod m ↦ deltaZMod m) hX
        (pushforwardOut (decalageDeltaZModIso m).hom
          ((connectedConeDistEquiv hX (deltaZMod m)).symm p)) := by
  rw [coneSDistEquiv, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply, pushforwardOutEquiv_apply]

/-- Weight formula: for any simplex $x \in X_n$, the $j$-th weight
of $p \in \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m})$ is
$\lambda_j = \sum_{b \in \mathbb{Z}_m^{n+1}} p_{(c, x)}(j, b)$. -/
theorem coneSDistEquiv_comp_weight (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (coneSSet X) (deltaZMod m)) (j : ZMod m)
    {n : ℕ} (x : X _⦋n⦌) :
    ((coneSDistEquiv X hX m p).comp j).weight =
      ∑ b : (deltaZMod m) _⦋n⦌,
        p.prob (conePairSimplex x) (Fin.cases (motive := fun _ ↦ ZMod m) j b) := by
  classical
  let q := pushforwardOut (decalageDeltaZModIso m).hom
    ((connectedConeDistEquiv hX (deltaZMod m)).symm p)
  rw [coneSDistEquiv_eq_sDistSigmaEquiv hX m p,
    sDistSigmaEquiv_comp_weight_eq_outSummandMass _ hX q j x, outSummandMass_def,
    @Finsupp.sum_fintype ((sigmaSSet (fun _ : ZMod m ↦ deltaZMod m)) _⦋n⦌) ℝ ℝ _ _
      Sigma.instFintype _ _ (fun _ ↦ by simp)]
  change ∑ y : Σ _ : ZMod m, (deltaZMod m) _⦋n⦌,
      (if (y : (sigmaSSet (fun _ : ZMod m ↦ deltaZMod m)) _⦋n⦌) ∈
          (SSet.Subcomplex.range (sigmaSSetIncl (fun _ : ZMod m ↦ deltaZMod m) j)).obj (op ⦋n⦌)
        then (q.app (op ⦋n⦌) x).weights y else 0) = _
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hmem : (⟨j, b⟩ : (sigmaSSet (fun _ : ZMod m ↦ deltaZMod m)) _⦋n⦌) ∈
        (SSet.Subcomplex.range (sigmaSSetIncl (fun _ : ZMod m ↦ deltaZMod m) j)).obj (op ⦋n⦌) :=
      (mem_range_sigmaSSetIncl_iff _ j _).2 rfl
    rw [ite_eq_left_iff.2 fun hn ↦ absurd hmem hn]
    exact (sDist.prob_def q x (⟨j, b⟩ : (sigmaSSet fun _ : ZMod m ↦ deltaZMod m) _⦋n⦌)).symm.trans
      (coneSDistEquiv_prob_aux hX m p x j b)
  · intro i _ hij
    exact Finset.sum_eq_zero fun b _ ↦ by
      have hmem : ¬ ((⟨i, b⟩ : (sigmaSSet (fun _ : ZMod m ↦ deltaZMod m)) _⦋n⦌) ∈
          (SSet.Subcomplex.range (sigmaSSetIncl (fun _ : ZMod m ↦ deltaZMod m) j)).obj
            (op ⦋n⦌)) := fun hm ↦
        hij ((mem_range_sigmaSSetIncl_iff (fun _ : ZMod m ↦ deltaZMod m) j
          (⟨i, b⟩ : (sigmaSSet (fun _ : ZMod m ↦ deltaZMod m)) _⦋n⦌)).1 hm)
      rw [ite_eq_right_iff.2 fun hm ↦ absurd hm hmem]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Filtered sum form of `coneSDistEquiv_comp_weight`:
$\lambda_j = \sum_{a \in (\Delta_{\mathbb{Z}_m})_{n+1},\; a_0 = j} p_{(c, x)}(a)$. -/
theorem coneSDistEquiv_comp_weight_filter (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (coneSSet X) (deltaZMod m)) (j : ZMod m)
    {n : ℕ} (x : X _⦋n⦌) :
    ((coneSDistEquiv X hX m p).comp j).weight =
      ∑ a : (deltaZMod m) _⦋n + 1⦌ with a 0 = j, p.prob (conePairSimplex x) a := by
  rw [coneSDistEquiv_comp_weight X hX m p j x]
  let f : (deltaZMod m) _⦋n⦌ → (deltaZMod m) _⦋n + 1⦌ :=
    fun b ↦ Fin.cases (motive := fun _ ↦ ZMod m) j b
  refine Finset.sum_nbij f (fun b _ ↦ Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, by
        change Fin.cases (motive := fun _ ↦ ZMod m) j b (0 : Fin (n + 2)) = j
        exact Fin.cases_zero⟩))
    (fun b₁ _ b₂ _ h ↦ funext fun t ↦ congrFun h t.succ) (fun a ha ↦ ?_)
    (fun _ _ ↦ rfl)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  refine ⟨fun t ↦ a t.succ, Finset.mem_univ _, funext fun t ↦ ?_⟩
  cases t using Fin.cases with
  | zero =>
    dsimp only [f]
    exact Fin.cases_zero.trans ha.symm
  | succ _ => rfl

/-- Normalized component formula: whenever $\lambda_j \ne 0$,
$p^{(j)}_x(b) = p_{(c, x)}(j, b) / \lambda_j$. -/
@[simp, grind =]
theorem coneSDistEquiv_comp_get_prob (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (coneSSet X) (deltaZMod m)) (j : ZMod m)
    (h : ((coneSDistEquiv X hX m p).comp j).weight ≠ 0) {n : ℕ} (x : X _⦋n⦌)
    (b : (deltaZMod m) _⦋n⦌) :
    (((coneSDistEquiv X hX m p).comp j).get h).prob x b =
      p.prob (conePairSimplex x) (Fin.cases (motive := fun _ ↦ ZMod m) j b) /
        ((coneSDistEquiv X hX m p).comp j).weight := by
  let q := pushforwardOut (decalageDeltaZModIso m).hom
    ((connectedConeDistEquiv hX (deltaZMod m)).symm p)
  have htrans : coneSDistEquiv X hX m p =
      sDistSigmaEquiv (fun _ : ZMod m ↦ deltaZMod m) hX q :=
    coneSDistEquiv_eq_sDistSigmaEquiv hX m p
  have hq : ((sDistSigmaEquiv (fun _ : ZMod m ↦ deltaZMod m) hX q).comp j).weight ≠ 0 := by
    rwa [← htrans]
  have h1 := sDistSigmaEquiv_comp_get_prob (fun _ : ZMod m ↦ deltaZMod m) hX q j hq x b
  rw [coneSDistEquiv_prob_aux hX m p x j b] at h1
  simpa [htrans] using h1

/-- Product reconstruction formula for `p.prob (conePairSimplex x) (Fin.cases j b)` across both
active ($\lambda_j \ne 0$) and inactive ($\lambda_j = 0$) components. -/
theorem coneSDistEquiv_prob_conePairSimplex_cases (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : sDist (coneSSet X) (deltaZMod m)) (j : ZMod m)
    {n : ℕ} (x : X _⦋n⦌) (b : (deltaZMod m) _⦋n⦌) :
    p.prob (conePairSimplex x) (Fin.cases (motive := fun _ ↦ ZMod m) j b) =
      match ((coneSDistEquiv X hX m p).comp j).val with
      | none => 0
      | some q => ((coneSDistEquiv X hX m p).comp j).weight * q.prob x b := by
  by_cases hw : ((coneSDistEquiv X hX m p).comp j).weight = 0
  · rw [((coneSDistEquiv X hX m p).comp j).weight_eq_zero_iff.1 hw]
    have hsum : ∑ b' : (deltaZMod m) _⦋n⦌,
        p.prob (conePairSimplex x) (Fin.cases (motive := fun _ ↦ ZMod m) j b') = 0 := by
      rw [← coneSDistEquiv_comp_weight X hX m p j x, hw]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ p.prob_nonneg _ _).1 hsum b
      (Finset.mem_univ b)
  · rw [((coneSDistEquiv X hX m p).comp j).val_eq_some_get hw]
    dsimp only
    rw [coneSDistEquiv_comp_get_prob X hX m p j hw x b, mul_div_cancel₀ _ hw]

end Papers.arxiv_2412_10963
