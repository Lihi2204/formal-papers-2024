module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Papers.arxiv_2412_10963.Defs
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Contextuality, Bell Inequalities, Vertices, Vertex Support, and Connectedness

Formalizes Sections 2.2, 2.3, and the simplicial-line / connectedness notions from Section 3.2 of
`arXiv:2412.10963v1`:

1. **Contextuality and $\Theta$ maps**: $\Theta_{X,Y}$ (`thetaMap`), $\Theta_f$ (`thetaBundleMap`),
   noncontextuality and contextuality for simplicial scenarios and bundle scenarios, the
   adjunction-transpose universal characterization (`thetaMap_unique_of_comp_single`,
   `thetaBundleMap_unique_of_comp_single`), and the convex equivalence
   $\mathrm{sDist}(X, Y) \cong \mathrm{sDist}(f_{X,Y})$ (`sDistProjBundleEquiv`) preserving and
   reflecting contextuality (`isNoncontextual_iff_projBundle`).
2. **Bell inequalities**: Bell inequality predicates (`IsBellInequality`) and complete
   scenario-characterizing Bell inequality families (`IsBellInequalitySystem`).
3. **Subcomplex restriction, vertices, vertex support, and closed vertex sets**: subcomplex
   restriction (`restrictSDist`), extremal points (`IsVertex`), vertex invariance under
   `ConvexEquiv`, deterministic distributions as the unique noncontextual vertices
   (`isVertex_detDist`, `isNoncontextual_and_isVertex_iff_exists_detDist`), support inclusion
   preorder $\preceq$ (`SupportLe`), vertex support (`Vsupp`), convex hull (`convHull`), closed
   sets of vertices (`IsClosedVertexSet`), and the equivalence of the two defining conditions for
   closed finite sets of vertices (`isClosedVertexSet_iff_vsupp_uniform`).
4. **Lines, connected simplicial sets, and finitely generated simplicial sets**: `IsLineChain`,
   `IsConnectedSSet`, and `IsFinitelyGeneratedSSet`.

## Main declarations

- `Papers.arxiv_2412_10963.thetaMap`, `Papers.arxiv_2412_10963.thetaBundleMap`,
  `Papers.arxiv_2412_10963.IsNoncontextual`, `Papers.arxiv_2412_10963.IsContextual`,
  `Papers.arxiv_2412_10963.IsBundleNoncontextual`,
  `Papers.arxiv_2412_10963.IsBundleContextual`: contextuality maps and predicates.
- `Papers.arxiv_2412_10963.sDistProjBundleEquiv`,
  `Papers.arxiv_2412_10963.isNoncontextual_iff_projBundle`: embedding of simplicial scenarios
  into bundle scenarios via $f_{X,Y} \colon X \times Y \to X$.
- `Papers.arxiv_2412_10963.IsBellInequality`,
  `Papers.arxiv_2412_10963.IsBellInequalitySystem`: Bell inequalities and complete families.
- `Papers.arxiv_2412_10963.IsVertex`, `Papers.arxiv_2412_10963.SupportLe`,
  `Papers.arxiv_2412_10963.Vsupp`, `Papers.arxiv_2412_10963.convHull`,
  `Papers.arxiv_2412_10963.IsClosedVertexSet`,
  `Papers.arxiv_2412_10963.isClosedVertexSet_iff_vsupp_uniform`: vertices, vertex support,
  convex hull, and closed vertex sets.
- `Papers.arxiv_2412_10963.IsLineChain`, `Papers.arxiv_2412_10963.IsConnectedSSet`,
  `Papers.arxiv_2412_10963.IsFinitelyGeneratedSSet`: lines, connectedness, and finite
  generation.

## Source correspondence

- Section 2.2 of
  `main.tex` (`arXiv:2412.10963v1`).
- Section 2.3 of
  `main.tex` (`arXiv:2412.10963v1`).
- Section 3.2 of `main.tex`
  (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-! ### 1. Contextuality, $\Theta_{X,Y}$, $\Theta_f$, and Transpose Universal Property -/

/-- The natural affine map $\Theta_{X,Y} \colon D(\mathbf{sSet}(X, Y)) \to \mathrm{sDist}(X, Y)$
obtained as the free convex-space transpose of $\varphi \mapsto \delta^\varphi$. -/
noncomputable def thetaMap (X Y : SSet.{0}) :
    Convexity.ConvexSpace.AffineMap ℝ (Convexity.StdSimplex ℝ (X ⟶ Y)) (sDist X Y) :=
  Convexity.StdSimplex.affineMapMk detDist

theorem thetaMap_def (X Y : SSet.{0}) :
    thetaMap X Y = Convexity.StdSimplex.affineMapMk detDist := by rfl

@[simp, grind =]
theorem thetaMap_single (X Y : SSet.{0}) (φ : X ⟶ Y) :
    thetaMap X Y (Convexity.StdSimplex.single φ) = detDist φ :=
  Convexity.StdSimplex.affineMapMk_single detDist φ

@[simp, grind =]
theorem thetaMap_app (X Y : SSet.{0}) (P : Convexity.StdSimplex ℝ (X ⟶ Y))
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (thetaMap X Y P).app m x = P.map (fun φ ↦ φ.app m x) := by
  rw [thetaMap_def, Convexity.StdSimplex.affineMapMk_apply, sDist.iConvexComb_app]
  have hdet : (fun i : X ⟶ Y ↦ (detDist i).app m x) =
      fun φ : X ⟶ Y ↦ Convexity.StdSimplex.single (R := ℝ) (φ.app m x) := by
    funext φ
    exact detDist_app φ m x
  rw [hdet]
  exact (Convexity.iConvexComb_map P (fun φ : X ⟶ Y ↦ φ.app m x)
    (Convexity.StdSimplex.single (R := ℝ))).symm.trans
    (Convexity.StdSimplex.iConvexComb_single _)

/-- Evaluation formula $\Theta_{X,Y}(P)_x(y) = D(\varphi \mapsto \varphi_x)(P)(y)$ for the
probability assigned by $\Theta_{X,Y}(P)$ at $x \in X_n$ and $y \in Y_n$. -/
@[simp, grind =]
theorem thetaMap_prob (X Y : SSet.{0}) (P : Convexity.StdSimplex ℝ (X ⟶ Y))
    {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (thetaMap X Y P).prob x y = (P.map (fun φ ↦ φ.app (op ⦋n⦌) x)).weights y := by
  rw [sDist.prob_def, thetaMap_app]

/-- Finite-sum formula $\Theta_{X,Y}(P)_x(y) = \sum_{\varphi_x = y} P(\varphi)$ when the hom-set
$\mathbf{sSet}(X, Y)$ is finite. -/
theorem thetaMap_prob_fintype (X Y : SSet.{0}) [Fintype (X ⟶ Y)]
    (P : Convexity.StdSimplex ℝ (X ⟶ Y)) {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌)
    [DecidableEq (Y _⦋n⦌)] :
    (thetaMap X Y P).prob x y = ∑ φ : X ⟶ Y with φ.app (op ⦋n⦌) x = y, P.weights φ := by
  rw [thetaMap_prob, Convexity.StdSimplex.weights_map_apply]

/-- Naturality of $\Theta_{X,Y}$ with respect to outcome-space maps $\alpha \colon Y \to Y'$. -/
theorem pushforwardOut_comp_thetaMap {X Y Y' : SSet.{0}} (α : Y ⟶ Y') :
    (pushforwardOut α).comp (thetaMap X Y) =
      (thetaMap X Y').comp (Convexity.StdSimplex.affineMap (fun φ : X ⟶ Y ↦ φ ≫ α)) := by
  apply Convexity.StdSimplex.affineMap_ext
  intro φ
  change pushforwardOut α (thetaMap X Y (Convexity.StdSimplex.single φ)) =
    thetaMap X Y' ((Convexity.StdSimplex.single φ).map (fun ψ : X ⟶ Y ↦ ψ ≫ α))
  rw [thetaMap_single, pushforwardOut_detDist, Convexity.StdSimplex.map_single, thetaMap_single]

/-- Naturality of $\Theta_{X,Y}$ with respect to measurement-space maps $g \colon X \to X'$. -/
theorem pullbackMeas_comp_thetaMap {X X' : SSet.{0}} (g : X ⟶ X') (Y : SSet.{0}) :
    (pullbackMeas g Y).comp (thetaMap X' Y) =
      (thetaMap X Y).comp (Convexity.StdSimplex.affineMap (fun φ : X' ⟶ Y ↦ g ≫ φ)) := by
  apply Convexity.StdSimplex.affineMap_ext
  intro φ
  change pullbackMeas g Y (thetaMap X' Y (Convexity.StdSimplex.single φ)) =
    thetaMap X Y ((Convexity.StdSimplex.single φ).map (fun ψ : X' ⟶ Y ↦ g ≫ ψ))
  rw [thetaMap_single, pullbackMeas_detDist, Convexity.StdSimplex.map_single, thetaMap_single]

/-- Universal adjunction-transpose characterization of $\Theta_{X,Y}$: it is the unique affine map
$D(\mathbf{sSet}(X, Y)) \to \mathrm{sDist}(X, Y)$ whose composition with the unit
$\delta_{\mathbf{sSet}(X,Y)}$ equals $(\delta_Y)_* \colon \varphi \mapsto \delta^\varphi$. -/
theorem thetaMap_unique_of_comp_single (X Y : SSet.{0})
    (Ψ : Convexity.ConvexSpace.AffineMap ℝ (Convexity.StdSimplex ℝ (X ⟶ Y)) (sDist X Y)) :
    (∀ φ : X ⟶ Y, Ψ (Convexity.StdSimplex.single φ) = detDist φ) ↔ Ψ = thetaMap X Y := by
  constructor
  · intro h
    apply Convexity.StdSimplex.affineMap_ext
    intro φ
    rw [h φ, thetaMap_single]
  · rintro rfl φ
    exact thetaMap_single X Y φ

/-- A simplicial distribution $p \in \mathrm{sDist}(X, Y)$ is noncontextual if it lies in the
image of $\Theta_{X,Y} \colon D(\mathbf{sSet}(X, Y)) \to \mathrm{sDist}(X, Y)$. -/
def IsNoncontextual {X Y : SSet.{0}} (p : sDist X Y) : Prop :=
  p ∈ Set.range (thetaMap X Y)

theorem isNoncontextual_def {X Y : SSet.{0}} (p : sDist X Y) :
    IsNoncontextual p = (p ∈ Set.range (thetaMap X Y)) := by rfl

@[simp, grind =]
theorem isNoncontextual_iff {X Y : SSet.{0}} (p : sDist X Y) :
    IsNoncontextual p ↔ ∃ P : Convexity.StdSimplex ℝ (X ⟶ Y), thetaMap X Y P = p := by
  rfl

/-- Every deterministic distribution $\delta^\varphi$ is noncontextual. -/
theorem isNoncontextual_detDist {X Y : SSet.{0}} (φ : X ⟶ Y) :
    IsNoncontextual (detDist φ) :=
  ⟨Convexity.StdSimplex.single φ, thetaMap_single X Y φ⟩

/-- A simplicial distribution $p \in \mathrm{sDist}(X, Y)$ is contextual if it does not lie in the
image of $\Theta_{X,Y}$. -/
def IsContextual {X Y : SSet.{0}} (p : sDist X Y) : Prop :=
  ¬ IsNoncontextual p

theorem isContextual_def {X Y : SSet.{0}} (p : sDist X Y) :
    IsContextual p = ¬ IsNoncontextual p := by rfl

@[simp, grind =]
theorem isContextual_iff {X Y : SSet.{0}} (p : sDist X Y) :
    IsContextual p ↔ ¬ IsNoncontextual p := by rfl

/-- The natural affine map $\Theta_f \colon D(\mathrm{sSect}(f)) \to \mathrm{sDist}(f)$ for a
bundle scenario $f \colon E \to X$, obtained as the free convex-space transpose of
$\varphi \mapsto \delta^\varphi$. -/
noncomputable def thetaBundleMap {E X : SSet.{0}} (f : E ⟶ X) :
    Convexity.ConvexSpace.AffineMap ℝ (Convexity.StdSimplex ℝ (sSect f)) (sDistBundle f) :=
  Convexity.StdSimplex.affineMapMk detBundleDist

theorem thetaBundleMap_def {E X : SSet.{0}} (f : E ⟶ X) :
    thetaBundleMap f = Convexity.StdSimplex.affineMapMk detBundleDist := by rfl

@[simp, grind =]
theorem thetaBundleMap_single {E X : SSet.{0}} (f : E ⟶ X) (φ : sSect f) :
    thetaBundleMap f (Convexity.StdSimplex.single φ) = detBundleDist φ :=
  Convexity.StdSimplex.affineMapMk_single detBundleDist φ

@[simp, grind =]
theorem thetaBundleMap_app {E X : SSet.{0}} (f : E ⟶ X)
    (P : Convexity.StdSimplex ℝ (sSect f)) (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (thetaBundleMap f P).val.app m x = P.map (fun φ ↦ φ.val.app m x) := by
  rw [thetaBundleMap_def, Convexity.StdSimplex.affineMapMk_apply, sDistBundle.coe_iConvexComb,
    sDist.iConvexComb_app]
  have hdet : (fun i : sSect f ↦ (detBundleDist i).val.app m x) =
      fun φ : sSect f ↦ Convexity.StdSimplex.single (R := ℝ) (φ.val.app m x) := by
    funext φ
    rw [coe_detBundleDist, detDist_app]
  rw [hdet]
  exact (Convexity.iConvexComb_map P (fun φ : sSect f ↦ φ.val.app m x)
    (Convexity.StdSimplex.single (R := ℝ))).symm.trans
    (Convexity.StdSimplex.iConvexComb_single _)

/-- Naturality of $\Theta_f$ along a morphism $\alpha \colon f \to g$ of bundle scenarios. -/
theorem pushforwardBundle_comp_thetaBundleMap {E E' X : SSet.{0}} {f : E ⟶ X} {g : E' ⟶ X}
    (α : E ⟶ E') (hα : α ≫ g = f) :
    (pushforwardBundle α hα).comp (thetaBundleMap f) =
      (thetaBundleMap g).comp (Convexity.StdSimplex.affineMap (pushforwardSect α hα)) := by
  apply Convexity.StdSimplex.affineMap_ext
  intro φ
  simp [Convexity.ConvexSpace.AffineMap.comp, Convexity.StdSimplex.coe_affineMap]

/-- Universal adjunction-transpose characterization of $\Theta_f$: it is the unique affine map
$D(\mathrm{sSect}(f)) \to \mathrm{sDist}(f)$ whose composition with the unit
$\delta_{\mathrm{sSect}(f)}$ equals $\varphi \mapsto \delta^\varphi$. -/
theorem thetaBundleMap_unique_of_comp_single {E X : SSet.{0}} (f : E ⟶ X)
    (Ψ : Convexity.ConvexSpace.AffineMap ℝ (Convexity.StdSimplex ℝ (sSect f)) (sDistBundle f)) :
    (∀ φ : sSect f, Ψ (Convexity.StdSimplex.single φ) = detBundleDist φ) ↔
      Ψ = thetaBundleMap f := by
  constructor
  · intro h
    apply Convexity.StdSimplex.affineMap_ext
    intro φ
    rw [h φ, thetaBundleMap_single]
  · rintro rfl φ
    exact thetaBundleMap_single f φ

/-- A bundle distribution $p \in \mathrm{sDist}(f)$ is noncontextual if it lies in the image of
$\Theta_f \colon D(\mathrm{sSect}(f)) \to \mathrm{sDist}(f)$. -/
def IsBundleNoncontextual {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) : Prop :=
  p ∈ Set.range (thetaBundleMap f)

theorem isBundleNoncontextual_def {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) :
    IsBundleNoncontextual p = (p ∈ Set.range (thetaBundleMap f)) := by rfl

@[simp, grind =]
theorem isBundleNoncontextual_iff {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) :
    IsBundleNoncontextual p ↔ ∃ P : Convexity.StdSimplex ℝ (sSect f), thetaBundleMap f P = p := by
  rfl

/-- A bundle distribution $p \in \mathrm{sDist}(f)$ is contextual if it does not lie in the image
of $\Theta_f$. -/
def IsBundleContextual {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) : Prop :=
  ¬ IsBundleNoncontextual p

theorem isBundleContextual_def {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) :
    IsBundleContextual p = ¬ IsBundleNoncontextual p := by rfl

@[simp, grind =]
theorem isBundleContextual_iff {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) :
    IsBundleContextual p ↔ ¬ IsBundleNoncontextual p := by rfl

/-! ### 2. Embedding Simplicial Scenarios into Bundle Scenarios -/

/-- Equivalence between simplicial maps $\varphi \colon X \to Y$ and sections of the projection
bundle $f_{X,Y} \colon X \times Y \to X$. -/
def sSectProjBundleEquiv (X Y : SSet.{0}) : (X ⟶ Y) ≃ sSect (projBundle X Y) where
  toFun φ := ⟨lift (𝟙 X) φ, lift_fst (𝟙 X) φ⟩
  invFun s := s.val ≫ snd X Y
  left_inv φ := lift_snd (𝟙 X) φ
  right_inv s := by
    apply sSect.ext
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact s.property.symm
    · rw [lift_snd]

/-- Pair constructor `(x, y)` typed directly in `(X ⊗ Y).obj m` for `implicit`-transparency
rewriting on Cartesian monoidal products in `SSet.{0}`. -/
def projPair (X Y : SSet.{0}) {m : SimplexCategoryᵒᵖ} (x : X.obj m) (y : Y.obj m) :
    (X ⊗ Y).obj m :=
  (x, y)

@[grind =]
theorem projPair_fst (X Y : SSet.{0}) {m : SimplexCategoryᵒᵖ} (x : X.obj m) (y : Y.obj m) :
    (fst X Y).app m (projPair X Y x y) = x := by
  rfl

@[grind =]
theorem projPair_snd (X Y : SSet.{0}) {m : SimplexCategoryᵒᵖ} (x : X.obj m) (y : Y.obj m) :
    (snd X Y).app m (projPair X Y x y) = y := by
  rfl

@[grind =]
theorem projPair_map (X Y : SSet.{0}) {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n)
    (x : X.obj m) (y : Y.obj m) :
    (X ⊗ Y).map g (projPair X Y x y) = projPair X Y (X.map g x) (Y.map g y) := by
  rfl

/-- Underlying forward map $\mathrm{sDist}(X, Y) \to \mathrm{sDist}(f_{X,Y})$ sending $p$ to
$p'_x = D(y \mapsto (x, y))(p_x)$. -/
private noncomputable def toProjBundleDist (X Y : SSet.{0}) (p : sDist X Y) :
    sDistBundle (projBundle X Y) :=
  ⟨{ app := fun m ↦ ↾fun x ↦ (p.app m x).map (projPair X Y x)
     naturality := fun m n g ↦ by
       refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
       have h1 : (p.app n (X.map g x)).map (projPair X Y (X.map g x)) =
           ((p.app m x).map (Y.map g)).map (projPair X Y (X.map g x)) := by
         rw [p.app_map g x]
       have h2 : ((p.app m x).map (Y.map g)).map (projPair X Y (X.map g x)) =
           ((p.app m x).map (projPair X Y x)).map ((X ⊗ Y).map g) := by
         rw [Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map]
         rfl
       exact h1.trans h2 },
   by
     rw [mem_sDistBundle_iff]
     intro n x e he
     have hmem : e ∈ Set.range (projPair X Y (m := op ⦋n⦌) x) := by
       by_contra hnot
       exact he ((Convexity.StdSimplex.mem_range_map_iff (projPair X Y (m := op ⦋n⦌) x)
         ((p.app (op ⦋n⦌) x).map (projPair X Y x))).1 ⟨p.app (op ⦋n⦌) x, rfl⟩ e hnot)
     rcases hmem with ⟨_, rfl⟩
     rfl⟩

private theorem toProjBundleDist_val_app (X Y : SSet.{0}) (p : sDist X Y)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (toProjBundleDist X Y p).val.app m x = (p.app m x).map (projPair X Y x) := by
  rfl

/-- Canonical isomorphism $\mathrm{sDist}(X, Y) \cong \mathrm{sDist}(f_{X,Y})$ in $\mathbf{Conv}$
identifying $p \colon X \to D(Y)$ with $p' \colon X \to D(X \times Y)$ defined by
$p'_x = D(y \mapsto (x, y))(p_x)$. -/
noncomputable def sDistProjBundleEquiv (X Y : SSet.{0}) :
    ConvexEquiv (sDist X Y) (sDistBundle (projBundle X Y)) where
  toFun := toProjBundleDist X Y
  invFun q := pushforwardOut (snd X Y) q.val
  left_inv p := by
    apply sDist.ext
    intro n x
    rw [pushforwardOut_app, toProjBundleDist_val_app]
    exact (Convexity.StdSimplex.map_map (p.app (op ⦋n⦌) x)
      (projPair X Y (m := op ⦋n⦌) x)
      ((snd X Y).app (op ⦋n⦌))).trans (Convexity.StdSimplex.map_id _)
  right_inv q := by
    apply sDistBundle.ext
    intro n x
    rw [toProjBundleDist_val_app, pushforwardOut_app, Convexity.StdSimplex.map_map]
    ext ⟨x', y⟩
    simp only [Convexity.StdSimplex.weights_map]
    have hcongr : Finsupp.mapDomain
        (fun z : (X ⊗ Y) _⦋n⦌ ↦ projPair X Y (m := op ⦋n⦌) x ((snd X Y).app (op ⦋n⦌) z))
        (q.val.app (op ⦋n⦌) x).weights =
        Finsupp.mapDomain (id : (X ⊗ Y) _⦋n⦌ → (X ⊗ Y) _⦋n⦌)
          (q.val.app (op ⦋n⦌) x).weights := by
      refine Finsupp.mapDomain_congr fun ⟨x'', y''⟩ hmem ↦ ?_
      have hx'' : x'' = x :=
        q.app_eq_of_weights_ne_zero (Finsupp.mem_support_iff.1 hmem)
      subst hx''
      rfl
    rw [Finsupp.mapDomain_id] at hcongr
    exact DFunLike.congr_fun hcongr (x', y)
  isAffineMap_toFun :=
    { map_sConvexComb := fun w ↦ by
        apply sDistBundle.ext
        intro n x
        rw [sDistBundle.coe_sConvexComb, toProjBundleDist_val_app, sDist.sConvexComb_app,
          sDist.iConvexComb_app, Convexity.map_iConvexComb, Convexity.iConvexComb_map]
        rfl }

@[grind =]
theorem sSectProjBundleEquiv_val_app (X Y : SSet.{0}) (φ : X ⟶ Y)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (sSectProjBundleEquiv X Y φ).val.app m x = projPair X Y x (φ.app m x) := by
  rfl

@[grind =]
theorem sDistProjBundleEquiv_val_app (X Y : SSet.{0}) (p : sDist X Y)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (sDistProjBundleEquiv X Y p).val.app m x = (p.app m x).map (projPair X Y x) := by
  rfl

@[simp]
theorem sDistProjBundleEquiv_prob_self (X Y : SSet.{0}) (p : sDist X Y)
    {n : ℕ} (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    (sDistProjBundleEquiv X Y p).prob x (projPair X Y x y) = p.prob x y := by
  rw [sDistBundle.prob_def, sDist.prob_def, sDistProjBundleEquiv_val_app]
  exact Convexity.StdSimplex.weights_map_apply_of_injective
    (fun _ _ h ↦ (Prod.mk.inj h).2) (p.app (op ⦋n⦌) x) y

theorem sDistProjBundleEquiv_comp_thetaMap (X Y : SSet.{0}) :
    (sDistProjBundleEquiv X Y).toAffineMap.comp (thetaMap X Y) =
      (thetaBundleMap (projBundle X Y)).comp
        (Convexity.StdSimplex.affineMap (sSectProjBundleEquiv X Y)) := by
  apply Convexity.StdSimplex.affineMap_ext
  intro φ
  apply sDistBundle.ext
  intro n x
  simp only [Convexity.ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply, Convexity.StdSimplex.coe_affineMap,
    sDistProjBundleEquiv_val_app, thetaMap_single,
    Convexity.StdSimplex.map_single, thetaBundleMap_single, coe_detBundleDist,
    detDist_app, sSectProjBundleEquiv_val_app]
  rw [detDist_app, Convexity.StdSimplex.map_single]

/-- Under the isomorphism $\mathrm{sDist}(X, Y) \cong \mathrm{sDist}(f_{X,Y})$, noncontextuality on
$(X, Y)$ coincides with bundle noncontextuality on $f_{X,Y}$. -/
theorem isNoncontextual_iff_projBundle {X Y : SSet.{0}} (p : sDist X Y) :
    IsNoncontextual p ↔ IsBundleNoncontextual (sDistProjBundleEquiv X Y p) := by
  constructor
  · rintro ⟨P, rfl⟩
    refine ⟨P.map (sSectProjBundleEquiv X Y), ?_⟩
    have h := DFunLike.congr_fun (sDistProjBundleEquiv_comp_thetaMap X Y) P
    simpa [Convexity.ConvexSpace.AffineMap.comp, Convexity.StdSimplex.coe_affineMap] using h.symm
  · rintro ⟨Q, hQ⟩
    refine ⟨Q.map (sSectProjBundleEquiv X Y).symm, ?_⟩
    apply (sDistProjBundleEquiv X Y).toEquiv.injective
    have h := DFunLike.congr_fun (sDistProjBundleEquiv_comp_thetaMap X Y)
      (Q.map (sSectProjBundleEquiv X Y).symm)
    simp only [Convexity.ConvexSpace.AffineMap.comp, Convexity.ConvexSpace.AffineMap.coe_mk,
      Function.comp_apply, ConvexEquiv.toAffineMap_apply, Convexity.StdSimplex.coe_affineMap,
      Convexity.StdSimplex.map_map] at h
    have hid : (fun x ↦ sSectProjBundleEquiv X Y ((sSectProjBundleEquiv X Y).symm x)) = id :=
      funext (sSectProjBundleEquiv X Y).right_inv
    rw [hid, Convexity.StdSimplex.map_id] at h
    exact h.trans hQ

/-- Under $\mathrm{sDist}(X, Y) \cong \mathrm{sDist}(f_{X,Y})$, contextuality on $(X, Y)$ coincides
with bundle contextuality on $f_{X,Y}$. -/
theorem isContextual_iff_projBundle {X Y : SSet.{0}} (p : sDist X Y) :
    IsContextual p ↔ IsBundleContextual (sDistProjBundleEquiv X Y p) :=
  not_congr (isNoncontextual_iff_projBundle p)

/-! ### 3. Bell Inequality Predicates -/

/-- An inequality $B_1 p_{x_1}(y_1) + \dots + B_k p_{x_k}(y_k) \le R$ is a *Bell inequality* for
$(X, Y)$ if it holds for every noncontextual distribution, is saturated by some noncontextual
distribution, and is violated by some contextual distribution. -/
def IsBellInequality {X Y : SSet.{0}} (I : BellInequality X Y) : Prop :=
  (∀ p : sDist X Y, IsNoncontextual p → I.Holds p) ∧
    (∃ p : sDist X Y, IsNoncontextual p ∧ I.Saturated p) ∧
    (∃ p : sDist X Y, IsContextual p ∧ ¬ I.Holds p)

theorem isBellInequality_def {X Y : SSet.{0}} (I : BellInequality X Y) :
    IsBellInequality I =
      ((∀ p : sDist X Y, IsNoncontextual p → I.Holds p) ∧
        (∃ p : sDist X Y, IsNoncontextual p ∧ I.Saturated p) ∧
        (∃ p : sDist X Y, IsContextual p ∧ ¬ I.Holds p)) := by rfl

/-- Every Bell inequality has at least one term (`terms ≠ []`), since an empty sum cannot be both
saturated on a distribution and violated on another distribution. -/
theorem IsBellInequality.terms_ne_nil {X Y : SSet.{0}} {I : BellInequality X Y}
    (hI : IsBellInequality I) : I.terms ≠ [] := by
  intro hnil
  rcases hI with ⟨_, ⟨p₀, _, hp₀⟩, ⟨p₁, _, hp₁⟩⟩
  rw [BellInequality.saturated_iff, BellInequality.lhs_def, hnil] at hp₀
  rw [BellInequality.holds_iff, BellInequality.lhs_def, hnil, ← hp₀] at hp₁
  exact hp₁ le_rfl

/-- A family $\{I_r\}_{r \in \iota}$ of inequalities forms *the Bell inequalities of the scenario*
$(X, Y)$ if each $I_r$ is a Bell inequality and joint satisfaction of $\{I_r\}_{r \in \iota}$
characterizes noncontextuality on $(X, Y)$. -/
def IsBellInequalitySystem {X Y : SSet.{0}} {ι : Type*} (I : ι → BellInequality X Y) : Prop :=
  (∀ r : ι, IsBellInequality (I r)) ∧
    ∀ p : sDist X Y, IsNoncontextual p ↔ ∀ r : ι, (I r).Holds p

@[simp, grind =]
theorem isBellInequalitySystem_iff {X Y : SSet.{0}} {ι : Type*} (I : ι → BellInequality X Y) :
    IsBellInequalitySystem I ↔
      (∀ r : ι, IsBellInequality (I r)) ∧
        ∀ p : sDist X Y, IsNoncontextual p ↔ ∀ r : ι, (I r).Holds p := by rfl

/-! ### 4. Subcomplex Restriction, Vertices, Vertex Support, and Closed Vertex Sets -/

/-- Restriction $p|_A \in \mathrm{sDist}(A, Y)$ of a simplicial distribution
$p \in \mathrm{sDist}(X, Y)$ to a simplicial subset (`SSet.Subcomplex`) $A \subseteq X$, bundled as
an affine map. -/
noncomputable def restrictSDist {X Y : SSet.{0}} (A : X.Subcomplex) :
    Convexity.ConvexSpace.AffineMap ℝ (sDist X Y) (sDist A Y) :=
  pullbackMeas A.ι Y

@[grind =]
theorem restrictSDist_apply {X Y : SSet.{0}} (A : X.Subcomplex) (p : sDist X Y) :
    restrictSDist A p = A.ι ≫ p := by
  rw [restrictSDist, pullbackMeas_apply]

@[simp, grind =]
theorem restrictSDist_prob {X Y : SSet.{0}} (A : X.Subcomplex) (p : sDist X Y)
    {n : ℕ} (x : (A : SSet.{0}) _⦋n⦌) (y : Y _⦋n⦌) :
    (restrictSDist A p).prob x y = p.prob x.1 y := by
  rw [restrictSDist_apply, sDist.prob_def, sDist.prob_def]
  rfl

/-- An element $a$ of a real convex space $A$ is a vertex (extremal point) if whenever
$a = t b + (1 - t) c$ with $b, c \in A$ and $0 < t < 1$, we have $b = c$. -/
def IsVertex {A : Type*} [Convexity.ConvexSpace ℝ A] (a : A) : Prop :=
  ∀ (b c : A) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
    a = Convexity.convexCombPair t (1 - t) ht0.le (sub_nonneg.2 ht1.le) (add_sub_cancel _ _) b c →
      b = c

theorem isVertex_def {A : Type*} [Convexity.ConvexSpace ℝ A] (a : A) :
    IsVertex a =
      ∀ (b c : A) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
        a = Convexity.convexCombPair t (1 - t) ht0.le (sub_nonneg.2 ht1.le)
            (add_sub_cancel _ _) b c → b = c := by rfl

theorem isVertex_iff {A : Type*} [Convexity.ConvexSpace ℝ A] (a : A) :
    IsVertex a ↔
      ∀ (b c : A) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
        a = Convexity.convexCombPair t (1 - t) ht0.le (sub_nonneg.2 ht1.le)
            (add_sub_cancel _ _) b c → b = c := by rfl

/-- Any injective affine map $f \colon A \to B$ of convex spaces reflects vertices: if $f(a)$ is a
vertex in $B$, then $a$ is a vertex in $A$. -/
theorem IsVertex.of_injective_affineMap {A B : Type*}
    [Convexity.ConvexSpace ℝ A] [Convexity.ConvexSpace ℝ B]
    (f : Convexity.ConvexSpace.AffineMap ℝ A B) (hf : Function.Injective f) {a : A}
    (hfa : IsVertex (f a)) : IsVertex a := by
  intro b c t ht0 ht1 ha
  apply hf
  refine hfa (f b) (f c) t ht0 ht1 ?_
  rw [ha, Convexity.convexCombPair_def, Convexity.convexCombPair_def,
    f.isAffineMap.map_iConvexComb]
  refine Convexity.iConvexComb_congr fun i _ ↦ ?_
  fin_cases i <;> rfl

/-- An isomorphism of real convex spaces preserves and reflects vertices. -/
@[simp]
theorem ConvexEquiv.isVertex_iff {A B : Type*}
    [Convexity.ConvexSpace ℝ A] [Convexity.ConvexSpace ℝ B]
    (e : ConvexEquiv A B) (a : A) :
    IsVertex (e a) ↔ IsVertex a := by
  have hinj : Function.Injective e.toAffineMap := by
    rw [ConvexEquiv.coe_toAffineMap]
    exact e.toEquiv.injective
  have hinj_symm : Function.Injective e.symm.toAffineMap := by
    rw [ConvexEquiv.coe_toAffineMap]
    exact e.symm.toEquiv.injective
  constructor
  · intro ha
    exact IsVertex.of_injective_affineMap e.toAffineMap hinj
      (by rwa [ConvexEquiv.toAffineMap_apply])
  · intro ha
    have hsymm := IsVertex.of_injective_affineMap e.symm.toAffineMap hinj_symm (a := e a)
    rw [ConvexEquiv.toAffineMap_apply, e.symm_apply_apply] at hsymm
    exact hsymm ha

/-- Every Dirac point mass $\delta^x$ in `StdSimplex ℝ α` is a vertex. -/
theorem isVertex_stdSimplex_single {α : Type*} (x : α) :
    IsVertex (Convexity.StdSimplex.single (R := ℝ) x) := by
  classical
  intro b c t ht0 ht1 h
  have hw : ∀ y : α, (Convexity.StdSimplex.single (R := ℝ) x).weights y =
      t * b.weights y + (1 - t) * c.weights y := fun y ↦ by
    have hy := congrArg (fun d : Convexity.StdSimplex ℝ α ↦ d.weights y) h
    simpa [Convexity.StdSimplex.weights_convexCombPair] using hy
  have hwx := hw x
  rw [Convexity.StdSimplex.weights_single, Finsupp.single_eq_same] at hwx
  have hbx : b.weights x = 1 := by
    by_contra hlt
    have hlt' : b.weights x < 1 := lt_of_le_of_ne (b.weights_apply_le_one x) hlt
    have hcx : c.weights x ≤ 1 := c.weights_apply_le_one x
    have hsum : t * b.weights x + (1 - t) * c.weights x < t * 1 + (1 - t) * 1 :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt' ht0)
        (mul_le_mul_of_nonneg_left hcx (sub_nonneg.2 ht1.le))
    linarith
  have hcx : c.weights x = 1 := by
    have hsub : 0 < 1 - t := sub_pos.2 ht1
    nlinarith
  have hsingle_of_one : ∀ d : Convexity.StdSimplex ℝ α, d.weights x = 1 →
      d = Convexity.StdSimplex.single x := by
    intro d hdx
    rw [← Convexity.StdSimplex.support_weights_eq_singleton]
    ext y
    simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
    constructor
    · intro hy
      by_contra hyx
      have hle : d.weights x + d.weights y ≤ 1 := by
        have htot := d.total
        rw [Finsupp.sum] at htot
        have hxmem : x ∈ d.weights.support := Finsupp.mem_support_iff.2 (by linarith)
        have hymem : y ∈ d.weights.support := Finsupp.mem_support_iff.2 hy
        have hsub : ({x, y} : Finset α) ⊆ d.weights.support := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hpair : ∑ z ∈ ({x, y} : Finset α), d.weights z ≤
            ∑ z ∈ d.weights.support, d.weights z :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ ↦ d.weights_nonneg z)
        rw [Finset.sum_pair (Ne.symm hyx), htot] at hpair
        exact hpair
      have hypos : 0 < d.weights y := lt_of_le_of_ne (d.weights_nonneg y) (Ne.symm hy)
      linarith
    · rintro rfl
      linarith
  exact (hsingle_of_one b hbx).trans (hsingle_of_one c hcx).symm

/-- Every deterministic distribution $\delta^\varphi$ is a vertex in $\mathrm{sDist}(X, Y)$. -/
theorem isVertex_detDist {X Y : SSet.{0}} (φ : X ⟶ Y) :
    IsVertex (detDist φ) := by
  intro b c t ht0 ht1 h
  apply sDist.ext
  intro n x
  have hx := congrArg (fun p : sDist X Y ↦ p.app (op ⦋n⦌) x) h
  rw [detDist_app, sDist.convexCombPair_app] at hx
  exact isVertex_stdSimplex_single (φ.app (op ⦋n⦌) x) _ _ t ht0 ht1 hx

/-- Deterministic distributions are the unique noncontextual vertices in $\mathrm{sDist}(X, Y)$. -/
theorem isNoncontextual_and_isVertex_iff_exists_detDist {X Y : SSet.{0}} (p : sDist X Y) :
    (IsNoncontextual p ∧ IsVertex p) ↔ ∃ φ : X ⟶ Y, p = detDist φ := by
  classical
  constructor
  · rintro ⟨⟨P, rfl⟩, hvp⟩
    obtain ⟨φ₀, hφ₀⟩ := P.support_weights_nonempty
    set t : ℝ := P.weights φ₀
    have ht0 : 0 < t :=
      lt_of_le_of_ne (P.weights_nonneg φ₀) (Ne.symm (Finsupp.mem_support_iff.1 hφ₀))
    by_cases ht1_eq : t = 1
    · have hP : P = Convexity.StdSimplex.single φ₀ := by
        rw [← Convexity.StdSimplex.support_weights_eq_singleton]
        ext ψ
        simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
        constructor
        · intro hψ
          by_contra hne
          have htot := P.total
          rw [Finsupp.sum] at htot
          have hψmem : ψ ∈ P.weights.support := Finsupp.mem_support_iff.2 hψ
          have hsub : ({φ₀, ψ} : Finset (X ⟶ Y)) ⊆ P.weights.support := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hpair : ∑ z ∈ ({φ₀, ψ} : Finset (X ⟶ Y)), P.weights z ≤
              ∑ z ∈ P.weights.support, P.weights z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ ↦ P.weights_nonneg z)
          rw [Finset.sum_pair (Ne.symm hne), htot] at hpair
          have hψpos : 0 < P.weights ψ := lt_of_le_of_ne (P.weights_nonneg ψ) (Ne.symm hψ)
          linarith
        · rintro rfl
          exact Finsupp.mem_support_iff.1 hφ₀
      exact ⟨φ₀, by rw [hP, thetaMap_single]⟩
    · have ht1 : t < 1 := lt_of_le_of_ne (P.weights_apply_le_one φ₀) ht1_eq
      have h1mt : 0 < 1 - t := sub_pos.2 ht1
      have herase_sum : (P.weights.erase φ₀).sum (fun _ r ↦ r) = 1 - t := by
        have hadd := Finsupp.single_add_erase φ₀ P.weights
        have hsum : (Finsupp.single φ₀ (P.weights φ₀) + P.weights.erase φ₀).sum (fun _ r ↦ r) =
            t + (P.weights.erase φ₀).sum (fun _ r ↦ r) := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
        rw [hadd, P.total] at hsum
        linarith
      let Q : Convexity.StdSimplex ℝ (X ⟶ Y) :=
        { weights := (1 - t)⁻¹ • P.weights.erase φ₀
          nonneg := fun ψ ↦ by
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            by_cases hψ : ψ = φ₀
            · subst hψ; simp
            · rw [Finsupp.erase_ne hψ]
              exact mul_nonneg (inv_nonneg.2 h1mt.le) (P.weights_nonneg ψ)
          total := by
            rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
            have hmul : ((P.weights.erase φ₀).sum fun _ r ↦ (1 - t)⁻¹ • r) =
                (1 - t)⁻¹ * (P.weights.erase φ₀).sum (fun _ r ↦ r) := by
              simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
            rw [hmul, herase_sum, inv_mul_cancel₀ h1mt.ne'] }
      have hP_decomp : P = Convexity.convexCombPair t (1 - t) ht0.le h1mt.le
          (add_sub_cancel _ _) (Convexity.StdSimplex.single φ₀) Q := by
        ext ψ
        rw [Convexity.StdSimplex.weights_convexCombPair]
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Convexity.StdSimplex.weights_single, Q]
        by_cases hψ : ψ = φ₀
        · subst hψ
          simp [t]
        · rw [Finsupp.single_eq_of_ne hψ, Finsupp.erase_ne hψ, mul_zero, zero_add,
            ← mul_assoc, mul_inv_cancel₀ h1mt.ne', one_mul]
      have hp_eq : thetaMap X Y P = Convexity.convexCombPair t (1 - t) ht0.le h1mt.le
          (add_sub_cancel _ _) (detDist φ₀) (thetaMap X Y Q) := by
        conv_lhs => rw [hP_decomp]
        rw [Convexity.convexCombPair_def, (thetaMap X Y).isAffineMap.map_iConvexComb,
          Convexity.convexCombPair_def]
        refine Convexity.iConvexComb_congr fun i _ ↦ ?_
        fin_cases i
        · exact thetaMap_single X Y φ₀
        · rfl
      have heq := hvp _ _ t ht0 ht1 hp_eq
      obtain ⟨ψ, hψQ⟩ := Q.support_weights_nonempty
      have hψ_ne : ψ ≠ φ₀ := by
        intro hψ
        subst hψ
        have hzero : Q.weights ψ = 0 := by simp [Q]
        exact Finsupp.mem_support_iff.1 hψQ hzero
      have hφψ : ψ = φ₀ := by
        apply SSet.hom_ext
        intro m
        induction m using Opposite.rec with
        | op m =>
          induction m using SimplexCategory.rec with
          | _ n =>
            ext x
            have hprob := congrArg (fun d : sDist X Y ↦ d.prob x (ψ.app (op ⦋n⦌) x)) heq
            rw [detDist_prob, thetaMap_prob] at hprob
            by_contra hne
            have hne' : φ₀.app (op ⦋n⦌) x ≠ ψ.app (op ⦋n⦌) x := Ne.symm hne
            simp only [hne', ↓reduceIte] at hprob
            have hpos : 0 < (Q.map (fun φ : X ⟶ Y ↦ φ.app (op ⦋n⦌) x)).weights
                (ψ.app (op ⦋n⦌) x) := by
              rw [Convexity.StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
                Finsupp.sum]
              have hle : Q.weights ψ ≤ ∑ φ ∈ Q.weights.support,
                  Finsupp.single (φ.app (op ⦋n⦌) x) (Q.weights φ) (ψ.app (op ⦋n⦌) x) := by
                have hsingle := Finset.single_le_sum
                  (f := fun φ : X ⟶ Y ↦
                    Finsupp.single (φ.app (op ⦋n⦌) x) (Q.weights φ) (ψ.app (op ⦋n⦌) x))
                  (fun φ _ ↦ by
                    rw [Finsupp.single_apply]
                    split_ifs
                    · exact Q.weights_nonneg φ
                    · exact le_rfl)
                  hψQ
                simpa using hsingle
              exact lt_of_lt_of_le
                (lt_of_le_of_ne (Q.weights_nonneg ψ) (Ne.symm (Finsupp.mem_support_iff.1 hψQ)))
                hle
            linarith
      exact (hψ_ne hφψ).elim
  · rintro ⟨φ, rfl⟩
    exact ⟨isNoncontextual_detDist φ, isVertex_detDist φ⟩

/-- The support inclusion preorder $q \preceq p$ on simplicial distributions
$q, p \in \mathrm{sDist}(X, Y)$, holding when $q_x(y) \ne 0 \implies p_x(y) \ne 0$ for all
$n \ge 0$, $x \in X_n$, and $y \in Y_n$. -/
def SupportLe {X Y : SSet.{0}} (q p : sDist X Y) : Prop :=
  ∀ (n : ℕ) (x : X _⦋n⦌) (y : Y _⦋n⦌),
    (q.app (op ⦋n⦌) x).weights y ≠ 0 → (p.app (op ⦋n⦌) x).weights y ≠ 0

theorem supportLe_def {X Y : SSet.{0}} (q p : sDist X Y) :
    SupportLe q p =
      ∀ (n : ℕ) (x : X _⦋n⦌) (y : Y _⦋n⦌),
        (q.app (op ⦋n⦌) x).weights y ≠ 0 → (p.app (op ⦋n⦌) x).weights y ≠ 0 := by rfl

@[simp, grind =]
theorem supportLe_iff {X Y : SSet.{0}} (q p : sDist X Y) :
    SupportLe q p ↔
      ∀ (n : ℕ) (x : X _⦋n⦌) (y : Y _⦋n⦌),
        (q.app (op ⦋n⦌) x).weights y ≠ 0 → (p.app (op ⦋n⦌) x).weights y ≠ 0 := by rfl

theorem SupportLe.refl {X Y : SSet.{0}} (p : sDist X Y) : SupportLe p p :=
  fun _ _ _ h ↦ h

theorem SupportLe.trans {X Y : SSet.{0}} {p q r : sDist X Y}
    (hpq : SupportLe p q) (hqr : SupportLe q r) : SupportLe p r :=
  fun n x y h ↦ hqr n x y (hpq n x y h)

/-- The vertex support $\mathrm{Vsupp}(p)$ of a simplicial distribution
$p \in \mathrm{sDist}(X, Y)$ is the set of vertices $q \in \mathrm{sDist}(X, Y)$ satisfying
$q \preceq p$. -/
def Vsupp {X Y : SSet.{0}} (p : sDist X Y) : Set (sDist X Y) :=
  {q : sDist X Y | IsVertex q ∧ SupportLe q p}

theorem vsupp_def {X Y : SSet.{0}} (p : sDist X Y) :
    Vsupp p = {q : sDist X Y | IsVertex q ∧ SupportLe q p} := by rfl

@[simp, grind =]
theorem mem_vsupp_iff {X Y : SSet.{0}} {p q : sDist X Y} :
    q ∈ Vsupp p ↔ IsVertex q ∧ SupportLe q p := by rfl

theorem vsupp_mono {X Y : SSet.{0}} {p q : sDist X Y} (hpq : SupportLe p q) :
    Vsupp p ⊆ Vsupp q :=
  fun _ ⟨hv, hle⟩ ↦ ⟨hv, hle.trans hpq⟩

/-- The convex hull $\mathrm{conv}(S)$ of a subset $S$ of a real convex space $A$, defined as the
set of all formal convex combinations of elements of $S$. -/
noncomputable def convHull {A : Type*} [Convexity.ConvexSpace ℝ A] (S : Set A) : Set A :=
  Set.range (fun w : Convexity.StdSimplex ℝ S ↦ Convexity.iConvexComb w Subtype.val)

theorem convHull_def {A : Type*} [Convexity.ConvexSpace ℝ A] (S : Set A) :
    convHull S =
      Set.range (fun w : Convexity.StdSimplex ℝ S ↦ Convexity.iConvexComb w Subtype.val) := by
  rfl

@[simp, grind =]
theorem mem_convHull_iff {A : Type*} [Convexity.ConvexSpace ℝ A] (S : Set A) (a : A) :
    a ∈ convHull S ↔ ∃ w : Convexity.StdSimplex ℝ S, Convexity.iConvexComb w Subtype.val = a := by
  rfl

theorem subset_convHull {A : Type*} [Convexity.ConvexSpace ℝ A] (S : Set A) :
    S ⊆ convHull S :=
  fun a ha ↦ ⟨Convexity.StdSimplex.single ⟨a, ha⟩,
    Convexity.iConvexComb_single ⟨a, ha⟩ Subtype.val⟩

theorem convHull_mono {A : Type*} [Convexity.ConvexSpace ℝ A] {S T : Set A} (hST : S ⊆ T) :
    convHull S ⊆ convHull T := by
  rintro a ⟨w, rfl⟩
  refine ⟨w.map (Set.inclusion hST), ?_⟩
  exact Convexity.iConvexComb_map w (Set.inclusion hST) Subtype.val

/-- Uniform distribution on a nonempty finite index type $\iota$. -/
noncomputable def uniformStdSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    Convexity.StdSimplex ℝ ι where
  weights := Finsupp.onFinset Finset.univ (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := by
    change 0 ≤ (Fintype.card ι : ℝ)⁻¹
    positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ = 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    exact mul_inv_cancel₀ hpos.ne'

@[simp, grind =]
theorem uniformStdSimplex_weights_apply {ι : Type*} [Fintype ι] [Nonempty ι] (i : ι) :
    (uniformStdSimplex ι).weights i = (Fintype.card ι : ℝ)⁻¹ := by
  rfl

/-- A family $q \colon \iota \to \mathrm{sDist}(X, Y)$ of simplicial distributions forms a
closed set of vertices if each $q_i$ is a vertex and the vertex support of every convex
combination $\sum_i w_i q_i$ is contained in $\{q_i \mid i \in \iota\}$. -/
def IsClosedVertexSet {X Y : SSet.{0}} {ι : Type*} (q : ι → sDist X Y) : Prop :=
  (∀ i, IsVertex (q i)) ∧
    ∀ w : Convexity.StdSimplex ℝ ι, Vsupp (Convexity.iConvexComb w q) ⊆ Set.range q

theorem isClosedVertexSet_def {X Y : SSet.{0}} {ι : Type*} (q : ι → sDist X Y) :
    IsClosedVertexSet q =
      ((∀ i, IsVertex (q i)) ∧
        ∀ w : Convexity.StdSimplex ℝ ι, Vsupp (Convexity.iConvexComb w q) ⊆ Set.range q) := by
  rfl

@[simp, grind =]
theorem isClosedVertexSet_iff {X Y : SSet.{0}} {ι : Type*} (q : ι → sDist X Y) :
    IsClosedVertexSet q ↔
      (∀ i, IsVertex (q i)) ∧
        ∀ w : Convexity.StdSimplex ℝ ι, Vsupp (Convexity.iConvexComb w q) ⊆ Set.range q := by
  rfl

/-- Equivalence of the two characterizations of closed vertex sets: for a nonempty finite family
$\{q^{(1)}, \dots, q^{(k)}\}$ of vertices,
$\mathrm{Vsupp}(\sum_i w_i q^{(i)}) \subseteq \{q^{(1)}, \dots, q^{(k)}\}$ holds for all convex
weights $w$ if and only if
$\mathrm{Vsupp}\left(\frac{1}{k} \sum_i q^{(i)}\right) = \{q^{(1)}, \dots, q^{(k)}\}$. -/
theorem isClosedVertexSet_iff_vsupp_uniform {X Y : SSet.{0}} {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : ι → sDist X Y) (hq : ∀ i, IsVertex (q i)) :
    IsClosedVertexSet q ↔
      Vsupp (Convexity.iConvexComb (uniformStdSimplex ι) q) = Set.range q := by
  have hrange_sub : Set.range q ⊆ Vsupp (Convexity.iConvexComb (uniformStdSimplex ι) q) := by
    rintro _ ⟨i₀, rfl⟩
    refine ⟨hq i₀, fun n x y hne ↦ ?_⟩
    have hpos : 0 < ((q i₀).app (op ⦋n⦌) x).weights y :=
      lt_of_le_of_ne (((q i₀).app (op ⦋n⦌) x).weights_nonneg y) (Ne.symm hne)
    have hunif : 0 < (uniformStdSimplex ι).weights i₀ := by
      rw [uniformStdSimplex_weights_apply]
      have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
      positivity
    have hle : (uniformStdSimplex ι).weights i₀ * ((q i₀).app (op ⦋n⦌) x).weights y ≤
        ((Convexity.iConvexComb (uniformStdSimplex ι) q).app (op ⦋n⦌) x).weights y := by
      rw [sDist.weights_iConvexComb_app,
        Finsupp.sum_fintype _ _ (fun i ↦ zero_mul _)]
      exact Finset.single_le_sum
        (fun i _ ↦ mul_nonneg ((uniformStdSimplex ι).weights_nonneg i)
          (((q i).app (op ⦋n⦌) x).weights_nonneg y))
        (Finset.mem_univ i₀)
    exact ne_of_gt (lt_of_lt_of_le (mul_pos hunif hpos) hle)
  constructor
  · intro hclosed
    exact Set.Subset.antisymm (hclosed.2 (uniformStdSimplex ι)) hrange_sub
  · intro heq
    refine ⟨hq, fun w ↦ ?_⟩
    rw [← heq]
    apply vsupp_mono
    intro n x y hne
    have hsum : w.weights.sum (fun i r ↦ r * ((q i).app (op ⦋n⦌) x).weights y) ≠ 0 := by
      rwa [← sDist.weights_iConvexComb_app]
    obtain ⟨i₀, _, hi₀_ne⟩ : ∃ i₀ ∈ w.weights.support,
        w.weights i₀ * ((q i₀).app (op ⦋n⦌) x).weights y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsum (Finset.sum_eq_zero hall)
    have hq_ne : ((q i₀).app (op ⦋n⦌) x).weights y ≠ 0 := right_ne_zero_of_mul hi₀_ne
    exact (hrange_sub ⟨i₀, rfl⟩).2 n x y hq_ne

/-! ### 5. Lines, Connected Simplicial Sets, and Finitely Generated Simplicial Sets -/

/-- A sequence of pairwise distinct $1$-simplices $\sigma_0, \dots, \sigma_{k-1} \in X_1$ with
orientations $i_0, \dots, i_{k-1} \in \{0, 1\}$ forms a line chain in $X$ if
$d_{i_r}(\sigma_r) = d_{1 - i_{r+1}}(\sigma_{r+1})$ for all $0 \le r < k - 1$. -/
def IsLineChain (X : SSet.{0}) {k : ℕ} (σ : Fin k → X _⦋1⦌) (dir : Fin k → Fin 2) : Prop :=
  Function.Injective σ ∧
    ∀ (r : Fin k) (hr : r.val + 1 < k),
      X.δ (dir r) (σ r) = X.δ (1 - dir ⟨r.val + 1, hr⟩) (σ ⟨r.val + 1, hr⟩)

theorem isLineChain_def (X : SSet.{0}) {k : ℕ} (σ : Fin k → X _⦋1⦌) (dir : Fin k → Fin 2) :
    IsLineChain X σ dir =
      (Function.Injective σ ∧
        ∀ (r : Fin k) (hr : r.val + 1 < k),
          X.δ (dir r) (σ r) = X.δ (1 - dir ⟨r.val + 1, hr⟩) (σ ⟨r.val + 1, hr⟩)) := by rfl

@[simp, grind =]
theorem isLineChain_iff (X : SSet.{0}) {k : ℕ} (σ : Fin k → X _⦋1⦌) (dir : Fin k → Fin 2) :
    IsLineChain X σ dir ↔
      Function.Injective σ ∧
        ∀ (r : Fin k) (hr : r.val + 1 < k),
          X.δ (dir r) (σ r) = X.δ (1 - dir ⟨r.val + 1, hr⟩) (σ ⟨r.val + 1, hr⟩) := by rfl

/-- A simplicial set $X$ is connected if $X_0$ is nonempty and any two vertices $u, v \in X_0$
are either equal or joined by a line chain $(\sigma, \mathrm{dir})$ in $X_1$ from $u$ to $v$. -/
def IsConnectedSSet (X : SSet.{0}) : Prop :=
  Nonempty (X _⦋0⦌) ∧
    ∀ u v : X _⦋0⦌,
      u = v ∨
        ∃ (k : ℕ) (hk : 0 < k) (σ : Fin k → X _⦋1⦌) (dir : Fin k → Fin 2),
          IsLineChain X σ dir ∧
            u = X.δ (1 - dir ⟨0, hk⟩) (σ ⟨0, hk⟩) ∧
            v = X.δ (dir ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
              (σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)

theorem isConnectedSSet_def (X : SSet.{0}) :
    IsConnectedSSet X =
      (Nonempty (X _⦋0⦌) ∧
        ∀ u v : X _⦋0⦌,
          u = v ∨
            ∃ (k : ℕ) (hk : 0 < k) (σ : Fin k → X _⦋1⦌) (dir : Fin k → Fin 2),
              IsLineChain X σ dir ∧
                u = X.δ (1 - dir ⟨0, hk⟩) (σ ⟨0, hk⟩) ∧
                v = X.δ (dir ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
                  (σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)) := by rfl

@[simp, grind =]
theorem isConnectedSSet_iff (X : SSet.{0}) :
    IsConnectedSSet X ↔
      Nonempty (X _⦋0⦌) ∧
        ∀ u v : X _⦋0⦌,
          u = v ∨
            ∃ (k : ℕ) (hk : 0 < k) (σ : Fin k → X _⦋1⦌) (dir : Fin k → Fin 2),
              IsLineChain X σ dir ∧
                u = X.δ (1 - dir ⟨0, hk⟩) (σ ⟨0, hk⟩) ∧
                v = X.δ (dir ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
                  (σ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) := by rfl

/-- A simplicial set $X$ is finitely generated if there exists a finite set $G$ of simplices of
$X$ such that every simplex $x \in X_n$ is obtained from some $g \in G$ by a simplicial operator
$\theta \colon [n] \to [g.1]$. -/
def IsFinitelyGeneratedSSet (X : SSet.{0}) : Prop :=
  ∃ G : Finset (Σ d : ℕ, X _⦋d⦌),
    ∀ (n : ℕ) (x : X _⦋n⦌),
      ∃ g ∈ G, ∃ θ : ⦋n⦌ ⟶ ⦋g.1⦌, X.map θ.op g.2 = x

theorem isFinitelyGeneratedSSet_def (X : SSet.{0}) :
    IsFinitelyGeneratedSSet X =
      ∃ G : Finset (Σ d : ℕ, X _⦋d⦌),
        ∀ (n : ℕ) (x : X _⦋n⦌),
          ∃ g ∈ G, ∃ θ : ⦋n⦌ ⟶ ⦋g.1⦌, X.map θ.op g.2 = x := by rfl

@[simp, grind =]
theorem isFinitelyGeneratedSSet_iff (X : SSet.{0}) :
    IsFinitelyGeneratedSSet X ↔
      ∃ G : Finset (Σ d : ℕ, X _⦋d⦌),
        ∀ (n : ℕ) (x : X _⦋n⦌),
          ∃ g ∈ G, ∃ θ : ⦋n⦌ ⟶ ⦋g.1⦌, X.map θ.op g.2 = x := by rfl

end Papers.arxiv_2412_10963
