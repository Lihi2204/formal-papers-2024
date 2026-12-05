module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.EventSpaceDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Counterexample, Vertices, and Contextuality under Disjoint Union

Formalizes the disconnected counterexample on $\Delta^0 \sqcup \Delta^0$, vertex decomposition
(`isVertex_sDistBundle_sigma_iff`, `isVertex_sDist_sigma_iff`), section/map decomposition
(`sSectSigmaEquiv`, `homSigmaEquiv`, `sectStdSimplexJoinEquiv`, `homStdSimplexJoinEquiv`),
naturality of $\Theta_f$ and $\Theta_{X,Y}$, and the componentwise characterizations of
noncontextuality (`isBundleNoncontextual_sigma_iff`, `isNoncontextual_sigma_iff`) from
Sections 3.2–3.3 of `arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.not_isConnectedSSet_two_points`,
  `Papers.arxiv_2412_10963.disconnectedCounterexample_not_surjective`: counterexample on
  $\Delta^0 \sqcup \Delta^0$.
- `Papers.arxiv_2412_10963.isVertex_sDistBundle_sigma_iff`,
  `Papers.arxiv_2412_10963.isVertex_sDist_sigma_iff`: vertex decomposition on disjoint unions.
- `Papers.arxiv_2412_10963.sSectSigmaEquiv`, `Papers.arxiv_2412_10963.homSigmaEquiv`,
  `Papers.arxiv_2412_10963.thetaBundleMap_comp_sectJoin`,
  `Papers.arxiv_2412_10963.isBundleNoncontextual_sigma_iff`,
  `Papers.arxiv_2412_10963.thetaMap_comp_homJoin`,
  `Papers.arxiv_2412_10963.isNoncontextual_sigma_iff`: sections, naturality, and
  noncontextuality on disjoint unions.

## Source correspondence

- Sections 3.2–3.3 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Convexity

/-! #### Disconnected Counterexample (lines 1746–1765) -/

/-- The measurement space $X = \Delta^0 \sqcup \Delta^0$ is not connected. -/
theorem not_isConnectedSSet_two_points :
    ¬ IsConnectedSSet (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0}))) := by
  intro hX
  have hconn := (isConnectedSSet_iff_isConnected _).1 hX
  let u₀ : (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0}))) _⦋0⦌ :=
    ⟨0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)⟩
  let u₁ : (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0}))) _⦋0⦌ :=
    ⟨1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)⟩
  let φ : SSet.π₀ (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0}))) → Fin 2 :=
    SSet.π₀.lift (fun u ↦ u.1) (fun a b e ↦
      (congrArg Sigma.fst e.src_eq.symm).trans (congrArg Sigma.fst e.tgt_eq.symm).symm)
  exact absurd (congrArg φ (Subsingleton.elim (SSet.π₀.mk u₀) (SSet.π₀.mk u₁))) (by decide)

/-- Explicit counterexample distribution on $(\Delta^0 \sqcup \Delta^0, \Delta_{\mathbb{Z}_m}
\sqcup \Delta_{\mathbb{Z}_m})$ placing all weight on the $i$-th outcome summand over the
$i$-th measurement vertex. -/
noncomputable def disconnectedCounterexampleDist (m : ℕ) :
    sDist (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})))
      (sigmaSSet (fun _ : Fin 2 ↦ deltaZMod m)) :=
  detDist
    { app := fun _ ↦ ↾fun ⟨i, _⟩ ↦ ⟨i, fun _ ↦ (0 : ZMod m)⟩
      naturality := fun _ _ _ ↦ rfl }

private lemma desc_pushforwardOut_prob_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (z : ConvexJoin fun j ↦ sDist X (Y j))
    {n : ℕ} (x : X _⦋n⦌) (j : ι) (y : (Y j) _⦋n⦌) :
    (ConvexJoin.desc (fun i ↦ pushforwardOut (sigmaSSetIncl Y i)) z).prob x
        ((sigmaSSetIncl Y j).app (op ⦋n⦌) y) ≤
      (z.comp j).weight := by
  classical
  rw [sDist.prob_def, ConvexJoin.desc_apply, sDist.weights_iConvexComb_app,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  calc
    ∑ s : {i : ι // (z.comp i).val.isSome},
        (z.activeSimplex.weights s) *
          ((pushforwardOut (sigmaSSetIncl Y s.1) ((z.comp s.1).val.get s.2)).app
            (op ⦋n⦌) x).weights ((sigmaSSetIncl Y j).app (op ⦋n⦌) y)
        ≤ ∑ s : {i : ι // (z.comp i).val.isSome},
            if _ : s.1 = j then (z.comp s.1).weight else 0 := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [ConvexJoin.activeSimplex_weights_apply, pushforwardOut_app]
          split_ifs with hsj
          · subst hsj
            rw [StdSimplex.weights_map_apply_of_injective
              (sigmaSSetIncl_app_injective Y s.1 (op ⦋n⦌))]
            exact mul_le_of_le_one_right (z.comp s.1).weight_nonneg
              (sDist.prob_def _ x y ▸ ((z.comp s.1).val.get s.2).prob_le_one x y)
          · have h0 : ((((z.comp s.1).val.get s.2).app (op ⦋n⦌) x).map
                ((sigmaSSetIncl Y s.1).app (op ⦋n⦌))).weights
                  ((sigmaSSetIncl Y j).app (op ⦋n⦌) y) = 0 :=
              (StdSimplex.mem_range_map_iff _ _).1 ⟨_, rfl⟩ _ fun ⟨y', hy'⟩ ↦ by
                rw [sigmaSSetIncl_app_apply, sigmaSSetIncl_app_apply] at hy'
                exact hsj (congrArg Sigma.fst hy')
            rw [h0, mul_zero]
    _ ≤ (z.comp j).weight := by
          rw [sum_active_dite_eq z j (fun i _ _ ↦ (z.comp i).weight)]
          split_ifs
          · exact le_rfl
          · exact (z.comp j).weight_nonneg

/-- Over the disconnected space $X = \Delta^0 \sqcup \Delta^0$, the coproduct map
$\alpha^{(0)}_* \star \alpha^{(1)}_*$ is not surjective (`lines 1746–1765`). -/
theorem disconnectedCounterexample_not_surjective (m : ℕ) :
    ¬ Function.Surjective
      (ConvexJoin.desc
        (fun j : Fin 2 ↦ pushforwardOut (sigmaSSetIncl (fun _ : Fin 2 ↦ deltaZMod m) j) :
          ∀ _j : Fin 2, ConvexSpace.AffineMap ℝ
            (sDist (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0}))) (deltaZMod m))
            (sDist (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0})))
              (sigmaSSet (fun _ : Fin 2 ↦ deltaZMod m))))) := by
  classical
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj (disconnectedCounterexampleDist m)
  let u₀ : (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0}))) _⦋0⦌ :=
    ⟨0, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)⟩
  let u₁ : (sigmaSSet (fun _ : Fin 2 ↦ (Δ[0] : SSet.{0}))) _⦋0⦌ :=
    ⟨1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)⟩
  let y₀ : (deltaZMod m) _⦋0⦌ := fun _ ↦ 0
  have hp0 : (disconnectedCounterexampleDist m).prob u₀
      ((sigmaSSetIncl (fun _ : Fin 2 ↦ deltaZMod m) 0).app (op ⦋0⦌) y₀) = 1 := by
    rw [disconnectedCounterexampleDist, detDist_prob, sigmaSSetIncl_app_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hp1 : (disconnectedCounterexampleDist m).prob u₁
      ((sigmaSSetIncl (fun _ : Fin 2 ↦ deltaZMod m) 1).app (op ⦋0⦌) y₀) = 1 := by
    rw [disconnectedCounterexampleDist, detDist_prob, sigmaSSetIncl_app_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hw0 : 1 ≤ (z.comp 0).weight :=
    hp0 ▸ hz ▸ desc_pushforwardOut_prob_le (fun _ : Fin 2 ↦ deltaZMod m) z u₀ 0 y₀
  have hw1 : 1 ≤ (z.comp 1).weight :=
    hp1 ▸ hz ▸ desc_pushforwardOut_prob_le (fun _ : Fin 2 ↦ deltaZMod m) z u₁ 1 y₀
  have hsum : (z.comp 0).weight + (z.comp 1).weight = 1 := by
    simpa [Fin.sum_univ_two] using z.sum_weights
  linarith

/-! ### 3. Vertices and Contextuality under Disjoint Union -/

/-- Vertices of $\mathrm{sDist}(f)$ on a disjoint union $E = \bigsqcup_{j} F_j$ over connected
$X$ are push-forwards of vertices of the summand components (`pro:vertexalphaq`). -/
theorem isVertex_sDistBundle_sigma_iff {ι : Type} [Finite ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (p : sDistBundle f) :
    IsVertex p ↔
      ∃ (j : ι) (q : sDistBundle (sigmaSSetIncl F j ≫ f)),
        IsVertex q ∧ p = pushforwardBundle (sigmaSSetIncl F j) rfl q := by
  have := Fintype.ofFinite ι; classical
  rw [← (sDistBundleSigmaEquiv hX f).isVertex_iff, isVertex_convexJoin_iff]
  constructor
  · rintro ⟨j, q, hq, hpk⟩
    refine ⟨j, q, hq, ?_⟩
    simpa using congrArg (sDistBundleSigmaEquiv hX f).symm hpk
  · rintro ⟨j, q, hq, rfl⟩
    exact ⟨j, q, hq, by
      rw [← sDistBundleSigmaEquiv_symm_kappa hX f j q, ConvexEquiv.apply_symm_apply']⟩

/-- Vertices of $\mathrm{sDist}(X, \bigsqcup_j Y_j)$ over connected $X$ are push-forwards of
vertices of $\mathrm{sDist}(X, Y_j)$ (`cor:conn2`). -/
theorem isVertex_sDist_sigma_iff {ι : Type} [Finite ι]
    {X : SSet.{0}} {Y : ι → SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) :
    IsVertex p ↔
      ∃ (j : ι) (q : sDist X (Y j)),
        IsVertex q ∧ p = pushforwardOut (sigmaSSetIncl Y j) q := by
  have := Fintype.ofFinite ι; classical
  rw [← (sDistSigmaEquiv Y hX).isVertex_iff, isVertex_convexJoin_iff]
  constructor
  · rintro ⟨j, q, hq, hpk⟩
    refine ⟨j, q, hq, ?_⟩
    simpa using congrArg (sDistSigmaEquiv Y hX).symm hpk
  · rintro ⟨j, q, hq, rfl⟩
    exact ⟨j, q, hq, by rw [← sDistSigmaEquiv_symm_kappa Y hX j q, ConvexEquiv.apply_symm_apply']⟩

/-! #### Decomposition of Sections and Simplicial Maps (`lem:sectDecom`) -/

private def castSSetObj {ι : Type} (Y : ι → SSet.{0}) {i j : ι} (h : i = j)
    (m : SimplexCategoryᵒᵖ) (y : (Y i).obj m) : (Y j).obj m :=
  h ▸ y

private lemma sigma_mk_castSSetObj {ι : Type} (Y : ι → SSet.{0}) {i j : ι} (h : i = j)
    (m : SimplexCategoryᵒᵖ) (y : (Y i).obj m) :
    (⟨j, castSSetObj Y h m y⟩ : (sigmaSSet Y).obj m) = ⟨i, y⟩ := by
  subst h; rfl

private lemma sigma_ext_eq {α : Type*} {P : α → Type*} {a b : α} {x : P a} {y : P b}
    (h : a = b) (hxy : h ▸ x = y) : (⟨a, x⟩ : Σ i, P i) = ⟨b, y⟩ := by
  subst h; cases hxy; rfl

private lemma app_cast {ι : Type} {X : SSet.{0}} {Y : ι → SSet.{0}} {i j : ι} (h : i = j)
    (ψ : X ⟶ Y i) (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (⟨j, (h ▸ ψ).app m x⟩ : (sigmaSSet Y).obj m) = ⟨i, ψ.app m x⟩ := by
  subst h; rfl

private lemma sSect_app_cast {ι : Type} {X : SSet.{0}} {F : ι → SSet.{0}}
    {f : sigmaSSet F ⟶ X} {i j : ι} (h : i = j)
    (ψ : sSect (sigmaSSetIncl F i ≫ f)) (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (⟨j, (h ▸ ψ).val.app m x⟩ : (sigmaSSet F).obj m) = ⟨i, ψ.val.app m x⟩ := by
  subst h; rfl

private lemma hom_sigmaSSet_fst_eq {ι : Type} {X : SSet.{0}} {Y : ι → SSet.{0}}
    (hX : IsConnectedSSet X) (φ : X ⟶ sigmaSSet Y)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) :
    (φ.app m x).1 =
      (φ.app (op ⦋0⦌) (Classical.choice ((isConnectedSSet_iff X).1 hX).1)).1 := by
  have hconn : X.IsConnected := (isConnectedSSet_iff_isConnected X).1 hX
  let x₀ := Classical.choice ((isConnectedSSet_iff X).1 hX).1
  let f₀ : SSet.π₀ X → ι := SSet.π₀.lift (fun u : X _⦋0⦌ ↦ (φ.app (op ⦋0⦌) u).1)
    (fun u v e ↦ by
      have h1 := congrArg Sigma.fst
        (NatTrans.naturality_apply φ (SimplexCategory.δ (1 : Fin 2)).op e.edge)
      have h0 := congrArg Sigma.fst
        (NatTrans.naturality_apply φ (SimplexCategory.δ (0 : Fin 2)).op e.edge)
      calc (φ.app (op ⦋0⦌) u).1
          = (φ.app (op ⦋0⦌) (X.δ 1 e.edge)).1 :=
            congrArg (fun z ↦ (φ.app (op ⦋0⦌) z).1) e.src_eq.symm
        _ = (φ.app (op ⦋1⦌) e.edge).1 := h1
        _ = (φ.app (op ⦋0⦌) (X.δ 0 e.edge)).1 := h0.symm
        _ = (φ.app (op ⦋0⦌) v).1 := congrArg (fun z ↦ (φ.app (op ⦋0⦌) z).1) e.tgt_eq)
  induction m using Opposite.rec with
  | op m =>
    induction m using SimplexCategory.rec with
    | _ n =>
      let u : X _⦋0⦌ := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x
      have hnat := congrArg Sigma.fst
        (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x)
      have hmap : ((sigmaSSet Y).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
          (φ.app (op ⦋n⦌) x)).1 = (φ.app (op ⦋n⦌) x).1 := rfl
      exact (hmap.symm.trans hnat.symm).trans
        (congrArg f₀ (Subsingleton.elim (SSet.π₀.mk u) (SSet.π₀.mk x₀)))

private noncomputable def homSigmaPullback {ι : Type} {X : SSet.{0}} (Y : ι → SSet.{0})
    (hX : IsConnectedSSet X) (φ : X ⟶ sigmaSSet Y) :
    X ⟶ Y (φ.app (op ⦋0⦌) (Classical.choice ((isConnectedSSet_iff X).1 hX).1)).1 where
  app m := ↾fun x ↦ castSSetObj Y (hom_sigmaSSet_fst_eq hX φ m x) m (φ.app m x).2
  naturality m₁ m₂ g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    change castSSetObj Y (hom_sigmaSSet_fst_eq hX φ m₂ (X.map g x)) m₂
        (φ.app m₂ (X.map g x)).2 =
      (Y _).map g (castSSetObj Y (hom_sigmaSSet_fst_eq hX φ m₁ x) m₁ (φ.app m₁ x).2)
    have hmk : (⟨(φ.app (op ⦋0⦌) (Classical.choice ((isConnectedSSet_iff X).1 hX).1)).1,
        castSSetObj Y (hom_sigmaSSet_fst_eq hX φ m₂ (X.map g x)) m₂
          (φ.app m₂ (X.map g x)).2⟩ : (sigmaSSet Y).obj m₂) =
      ⟨(φ.app (op ⦋0⦌) (Classical.choice ((isConnectedSSet_iff X).1 hX).1)).1,
        (Y _).map g (castSSetObj Y (hom_sigmaSSet_fst_eq hX φ m₁ x) m₁ (φ.app m₁ x).2)⟩ := by
      rw [← sigmaSSet_map_apply, sigma_mk_castSSetObj, sigma_mk_castSSetObj,
        NatTrans.naturality_apply φ g x]
      rfl
    exact eq_of_heq (Sigma.mk.inj hmk).2

/-- When $X$ is connected, every simplicial map $X \to \bigsqcup_j Y_j$ factors uniquely
through a single component $Y_j$. -/
noncomputable def homSigmaEquiv {ι : Type} {X : SSet.{0}} (Y : ι → SSet.{0})
    (hX : IsConnectedSSet X) :
    (Σ j : ι, X ⟶ Y j) ≃ (X ⟶ sigmaSSet Y) where
  toFun s := s.2 ≫ sigmaSSetIncl Y s.1
  invFun φ := ⟨_, homSigmaPullback Y hX φ⟩
  left_inv := by
    rintro ⟨j, ψ⟩
    have hj : ((ψ ≫ sigmaSSetIncl Y j).app (op ⦋0⦌)
        (Classical.choice ((isConnectedSSet_iff X).1 hX).1)).1 = j := by
      change ((sigmaSSetIncl Y j).app (op ⦋0⦌) (ψ.app (op ⦋0⦌) _)).1 = j
      rw [sigmaSSetIncl_app_apply]
    refine sigma_ext_eq hj ?_
    apply SSet.hom_ext; intro m; refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    have hmk : (⟨j, (hj ▸ homSigmaPullback Y hX (ψ ≫ sigmaSSetIncl Y j)).app m x⟩ :
        (sigmaSSet Y).obj m) = ⟨j, ψ.app m x⟩ := by
      rw [app_cast hj _ m x]
      change ⟨_, castSSetObj Y (hom_sigmaSSet_fst_eq hX _ m x) m
          ((ψ ≫ sigmaSSetIncl Y j).app m x).2⟩ = (⟨j, ψ.app m x⟩ : (sigmaSSet Y).obj m)
      rw [sigma_mk_castSSetObj]
      change (sigmaSSetIncl Y j).app m (ψ.app m x) = ⟨j, ψ.app m x⟩
      rw [sigmaSSetIncl_app_apply]
    exact eq_of_heq (Sigma.mk.inj hmk).2
  right_inv φ := by
    apply SSet.hom_ext; intro m; refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    change (sigmaSSetIncl Y _).app m ((homSigmaPullback Y hX φ).app m x) = φ.app m x
    rw [sigmaSSetIncl_app_apply]
    exact sigma_mk_castSSetObj Y (hom_sigmaSSet_fst_eq hX φ m x) m _

@[simp]
theorem homSigmaEquiv_apply {ι : Type} {X : SSet.{0}} (Y : ι → SSet.{0})
    (hX : IsConnectedSSet X) (j : ι) (ψ : X ⟶ Y j) :
    homSigmaEquiv Y hX ⟨j, ψ⟩ = ψ ≫ sigmaSSetIncl Y j := by
  rw [homSigmaEquiv]; rfl

/-- When $X$ is connected, sections of $f \colon \bigsqcup_j F_j \to X$ decompose as the
disjoint union of sections of the component bundles $f|_{F_j}$ (`lem:sectDecom`). -/
noncomputable def sSectSigmaEquiv {ι : Type} {X : SSet.{0}} {F : ι → SSet.{0}}
    (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    (Σ j : ι, sSect (sigmaSSetIncl F j ≫ f)) ≃ sSect f where
  toFun s := ⟨s.2.val ≫ sigmaSSetIncl F s.1, by rw [Category.assoc]; exact s.2.property⟩
  invFun φ :=
    ⟨((homSigmaEquiv F hX).symm φ.val).1,
      ⟨((homSigmaEquiv F hX).symm φ.val).2, by
        have hcomp : ((homSigmaEquiv F hX).symm φ.val).2 ≫
            sigmaSSetIncl F ((homSigmaEquiv F hX).symm φ.val).1 = φ.val := by
          change homSigmaEquiv F hX ((homSigmaEquiv F hX).symm φ.val) = φ.val
          exact (homSigmaEquiv F hX).apply_symm_apply φ.val
        rw [← Category.assoc, hcomp, φ.property]⟩⟩
  left_inv := by
    rintro ⟨j, ψ, hψ⟩
    have h0 : (homSigmaEquiv F hX).symm (ψ ≫ sigmaSSetIncl F j) = ⟨j, ψ⟩ := by
      have h' := (homSigmaEquiv F hX).symm_apply_apply ⟨j, ψ⟩
      rwa [homSigmaEquiv_apply] at h'
    have hfst : ∀ (s : Σ i : ι, X ⟶ F i)
        (hs : s.2 ≫ sigmaSSetIncl F s.1 ≫ f = 𝟙 X) (j : ι) (ψ : X ⟶ F j)
        (hψ : ψ ≫ sigmaSSetIncl F j ≫ f = 𝟙 X),
        s = ⟨j, ψ⟩ → (⟨s.1, ⟨s.2, hs⟩⟩ : Σ i : ι, sSect (sigmaSSetIncl F i ≫ f)) =
          ⟨j, ⟨ψ, hψ⟩⟩ := by
      rintro ⟨i, φ⟩ hφ j ψ hψ h
      cases h
      rfl
    exact hfst ((homSigmaEquiv F hX).symm (ψ ≫ sigmaSSetIncl F j)) _ j ψ hψ h0
  right_inv φ := by
    apply sSect.ext
    change homSigmaEquiv F hX ((homSigmaEquiv F hX).symm φ.val) = φ.val
    exact (homSigmaEquiv F hX).apply_symm_apply φ.val

@[simp]
theorem sSectSigmaEquiv_apply {ι : Type} {X : SSet.{0}} {F : ι → SSet.{0}}
    (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) (j : ι)
    (ψ : sSect (sigmaSSetIncl F j ≫ f)) :
    sSectSigmaEquiv hX f ⟨j, ψ⟩ = pushforwardSect (sigmaSSetIncl F j) rfl ψ := by
  rw [sSectSigmaEquiv]; apply sSect.ext; rw [coe_pushforwardSect]; rfl

private noncomputable def stdSimplexConvexEquiv {α β : Type*} (e : α ≃ β) :
    ConvexEquiv (StdSimplex ℝ α) (StdSimplex ℝ β) where
  toFun := StdSimplex.affineMap e
  invFun := StdSimplex.affineMap e.symm
  left_inv P := stdSimplex_map_comp_eq_self e e.symm e.left_inv P
  right_inv Q := stdSimplex_map_comp_eq_self e.symm e e.right_inv Q
  isAffineMap_toFun := (StdSimplex.affineMap (R := ℝ) (e : α → β)).isAffineMap

private lemma stdSimplexConvexEquiv_symm_apply {α β : Type*} (e : α ≃ β)
    (Q : StdSimplex ℝ β) :
    (stdSimplexConvexEquiv e).symm Q = Q.map e.symm := by
  have h : (stdSimplexConvexEquiv e) (Q.map e.symm) = Q := by
    change (Q.map e.symm).map e = Q
    exact stdSimplex_map_comp_eq_self e.symm e e.right_inv Q
  calc (stdSimplexConvexEquiv e).symm Q
      = (stdSimplexConvexEquiv e).symm ((stdSimplexConvexEquiv e) (Q.map e.symm)) :=
        congrArg _ h.symm
    _ = Q.map e.symm := ConvexEquiv.symm_apply_apply _ _

/-- Convex equivalence $D(\mathrm{sSect}(f)) \cong \bigstar_j D(\mathrm{sSect}(f|_{F_j}))$
(`lem:sectDecom`), inverse to $\bigstar_j D(\alpha^{(j)}_*)$. -/
noncomputable def sectStdSimplexJoinEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    ConvexEquiv (StdSimplex ℝ (sSect f))
      (ConvexJoin fun j ↦ StdSimplex ℝ (sSect (sigmaSSetIncl F j ≫ f))) :=
  (stdSimplexConvexEquiv (sSectSigmaEquiv hX f).symm).trans (sigmaStdSimplexEquiv _)

theorem sectStdSimplexJoinEquiv_symm_toAffineMap {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    (sectStdSimplexJoinEquiv hX f).symm.toAffineMap =
      ConvexJoin.desc fun j ↦ StdSimplex.affineMap (pushforwardSect (sigmaSSetIncl F j) rfl) := by
  rw [ConvexJoin.desc_unique]; intro j; apply StdSimplex.affineMap_ext; intro ψ
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexJoin.desc_kappa_apply,
    StdSimplex.coe_affineMap, sectStdSimplexJoinEquiv, convexEquiv_trans_symm_apply,
    sigmaStdSimplexEquiv_symm_kappa, stdSimplexConvexEquiv_symm_apply, Equiv.symm_symm,
    StdSimplex.map_map, StdSimplex.map_single, StdSimplex.map_single]
  exact congrArg StdSimplex.single (sSectSigmaEquiv_apply hX f j ψ)

@[simp]
theorem sectStdSimplexJoinEquiv_symm_kappa {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (j : ι) (P : StdSimplex ℝ (sSect (sigmaSSetIncl F j ≫ f))) :
    (sectStdSimplexJoinEquiv hX f).symm (ConvexJoin.kappa _ j P) =
      P.map (pushforwardSect (sigmaSSetIncl F j) rfl) := by
  rw [← ConvexEquiv.toAffineMap_apply, sectStdSimplexJoinEquiv_symm_toAffineMap,
    ConvexJoin.desc_kappa_apply, StdSimplex.coe_affineMap]

/-- Convex equivalence $D(\mathbf{sSet}(X, \bigsqcup_j Y_j)) \cong
\bigstar_j D(\mathbf{sSet}(X, Y_j))$ when $X$ is connected (`cor:ThethaYj`). -/
noncomputable def homStdSimplexJoinEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : SSet.{0}) (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) :
    ConvexEquiv (StdSimplex ℝ (X ⟶ sigmaSSet Y))
      (ConvexJoin fun j ↦ StdSimplex ℝ (X ⟶ Y j)) :=
  (stdSimplexConvexEquiv (homSigmaEquiv Y hX).symm).trans (sigmaStdSimplexEquiv _)

theorem homStdSimplexJoinEquiv_symm_toAffineMap {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : SSet.{0}) (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) :
    (homStdSimplexJoinEquiv X Y hX).symm.toAffineMap =
      ConvexJoin.desc fun j ↦ StdSimplex.affineMap (fun ψ : X ⟶ Y j ↦ ψ ≫ sigmaSSetIncl Y j) := by
  rw [ConvexJoin.desc_unique]; intro j; apply StdSimplex.affineMap_ext; intro ψ
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexJoin.desc_kappa_apply,
    StdSimplex.coe_affineMap, homStdSimplexJoinEquiv, convexEquiv_trans_symm_apply,
    sigmaStdSimplexEquiv_symm_kappa, stdSimplexConvexEquiv_symm_apply, Equiv.symm_symm,
    StdSimplex.map_map, StdSimplex.map_single, StdSimplex.map_single]
  exact congrArg StdSimplex.single (homSigmaEquiv_apply Y hX j ψ)

@[simp]
theorem homStdSimplexJoinEquiv_symm_kappa {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : SSet.{0}) (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (j : ι) (P : StdSimplex ℝ (X ⟶ Y j)) :
    (homStdSimplexJoinEquiv X Y hX).symm (ConvexJoin.kappa _ j P) =
      P.map (fun ψ : X ⟶ Y j ↦ ψ ≫ sigmaSSetIncl Y j) := by
  rw [← ConvexEquiv.toAffineMap_apply, homStdSimplexJoinEquiv_symm_toAffineMap,
    ConvexJoin.desc_kappa_apply, StdSimplex.coe_affineMap]

/-! #### Naturality of $\Theta_f$ and Noncontextuality on Disjoint Unions -/

/-- Naturality diagram for $\Theta_f$ on a disjoint union $E = \bigsqcup_j F_j$ over connected $X$
(`theoremprop:Thm1`). -/
theorem thetaBundleMap_comp_sectJoin {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    (sDistBundleSigmaEquiv hX f).symm.toAffineMap.comp
        (ConvexJoin.map fun j ↦ thetaBundleMap (sigmaSSetIncl F j ≫ f)) =
      (thetaBundleMap f).comp (sectStdSimplexJoinEquiv hX f).symm.toAffineMap := by
  rw [ConvexJoin.desc_unique]; intro j; apply StdSimplex.affineMap_ext; intro ψ
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexEquiv.toAffineMap_apply,
    ConvexEquiv.toAffineMap_apply, ConvexJoin.map_kappa_apply, sDistBundleSigmaEquiv_symm_kappa,
    sectStdSimplexJoinEquiv_symm_kappa, StdSimplex.map_single, thetaBundleMap_single,
    thetaBundleMap_single, pushforwardBundle_detBundleDist]

theorem thetaBundleMap_comp_pushforwardSectJoin {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    (ConvexJoin.desc fun j ↦ pushforwardBundle (sigmaSSetIncl F j) rfl).comp
        (ConvexJoin.map fun j ↦ thetaBundleMap (sigmaSSetIncl F j ≫ f)) =
      (thetaBundleMap f).comp
        (ConvexJoin.desc fun j ↦
          StdSimplex.affineMap (pushforwardSect (sigmaSSetIncl F j) rfl)) := by
  rw [← sDistBundleSigmaEquiv_symm_toAffineMap hX f,
    ← sectStdSimplexJoinEquiv_symm_toAffineMap hX f]
  exact thetaBundleMap_comp_sectJoin hX f

theorem sDistBundleSigmaEquiv_comp_thetaBundleMap {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    (sDistBundleSigmaEquiv hX f).toAffineMap.comp (thetaBundleMap f) =
      (ConvexJoin.map fun j ↦ thetaBundleMap (sigmaSSetIncl F j ≫ f)).comp
        (sectStdSimplexJoinEquiv hX f).toAffineMap := by
  apply ConvexSpace.AffineMap.ext; funext P
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexEquiv.toAffineMap_apply]
  have h := congrArg (sDistBundleSigmaEquiv hX f)
    (DFunLike.congr_fun (thetaBundleMap_comp_sectJoin hX f) (sectStdSimplexJoinEquiv hX f P))
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply, ConvexEquiv.apply_symm_apply',
    ConvexEquiv.symm_apply_apply] at h
  exact h.symm

/-- An element $y \in \bigstar_i B_i$ lies in the image of $\bigstar_i g_i$ if and only if every
active component $b_i$ lies in the image of $g_i$. -/
theorem mem_range_convexJoin_map_iff {ι : Type*} [Fintype ι]
    {A : ι → Type*} {B : ι → Type*} [∀ i, ConvexSpace ℝ (A i)] [∀ i, ConvexSpace ℝ (B i)]
    (g : ∀ i : ι, ConvexSpace.AffineMap ℝ (A i) (B i)) (y : ConvexJoin B) :
    y ∈ Set.range (ConvexJoin.map g) ↔
      ∀ (i : ι) (b : B i), (y.comp i).val = some b → b ∈ Set.range (g i) := by
  constructor
  · rintro ⟨x, rfl⟩ i b hb
    rw [ConvexJoin.comp_map_apply, PointedConvex.map_val] at hb
    rcases Option.map_eq_some_iff.1 hb with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  · intro h
    refine ⟨{ comp := fun i ↦ PointedConvex.ofOption (y.comp i).weight
                (y.comp i).weight_nonneg (y.comp i).weight_le_one (fun hw ↦
                  Classical.choose (h i ((y.comp i).get hw) ((y.comp i).val_eq_some_get hw)))
              sum_weights := by simp [PointedConvex.ofOption_weight, y.sum_weights] }, ?_⟩
    apply ConvexJoin.ext; funext i
    refine PointedConvex.ext
      (by rw [ConvexJoin.comp_map_apply, PointedConvex.map_weight, PointedConvex.ofOption_weight])
      ?_
    rw [ConvexJoin.comp_map_apply, PointedConvex.map_val]
    by_cases hw : (y.comp i).weight = 0
    · rw [PointedConvex.ofOption_val_of_eq_zero _ _ _ hw, Option.map_none,
        (y.comp i).weight_eq_zero_iff.1 hw]
    · rw [PointedConvex.ofOption_val_of_ne_zero _ _ _ hw, Option.map_some,
        Classical.choose_spec (h i ((y.comp i).get hw) ((y.comp i).val_eq_some_get hw)),
        (y.comp i).val_eq_some_get hw]

private lemma mem_range_comp_equiv_iff {A A' B B' : Type*}
    [ConvexSpace ℝ A] [ConvexSpace ℝ A'] [ConvexSpace ℝ B] [ConvexSpace ℝ B']
    (eA : ConvexEquiv A A') (eB : ConvexEquiv B B')
    (f : ConvexSpace.AffineMap ℝ A B) (g : ConvexSpace.AffineMap ℝ A' B')
    (hcomm : eB.toAffineMap.comp f = g.comp eA.toAffineMap) (b : B) :
    b ∈ Set.range f ↔ eB b ∈ Set.range g := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨eA a, by simpa [ConvexEquiv.toAffineMap_apply] using (DFunLike.congr_fun hcomm a).symm⟩
  · rintro ⟨a', ha'⟩
    refine ⟨eA.symm a', eB.toEquiv.injective ?_⟩
    have h := DFunLike.congr_fun hcomm (eA.symm a')
    simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
      ConvexEquiv.toAffineMap_apply, ConvexEquiv.apply_symm_apply'] at h
    exact h.trans ha'

/-- Bundle noncontextuality is preserved and reflected by push-forward along any bundle
isomorphism $\alpha \colon E \xrightarrow{\sim} E'$. -/
theorem isBundleNoncontextual_pushforwardBundle_of_isIso {E E' X : SSet.{0}} {f : E ⟶ X}
    {g : E' ⟶ X} (α : E ⟶ E') [IsIso α] (hα : α ≫ g = f) (p : sDistBundle f) :
    IsBundleNoncontextual (pushforwardBundle α hα p) ↔ IsBundleNoncontextual p := by
  rw [isBundleNoncontextual_iff, isBundleNoncontextual_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    let hα' : inv α ≫ f = g := by rw [IsIso.inv_comp_eq, hα]
    refine ⟨Q.map (pushforwardSect (inv α) hα'), ?_⟩
    have hcomp := DFunLike.congr_fun (pushforwardBundle_comp_thetaBundleMap (inv α) hα') Q
    rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
      Function.comp_apply, StdSimplex.coe_affineMap, hQ] at hcomp
    rw [← hcomp, pushforwardBundle_comp]
    apply sDistBundle.ext; intro n x
    rw [coe_pushforwardBundle, pushforwardOut_app, IsIso.hom_inv_id α]
    exact StdSimplex.map_id _
  · rintro ⟨P, rfl⟩
    refine ⟨P.map (pushforwardSect α hα), ?_⟩
    have hcomp := DFunLike.congr_fun (pushforwardBundle_comp_thetaBundleMap α hα) P
    simpa [ConvexSpace.AffineMap.comp_apply, StdSimplex.coe_affineMap] using hcomp.symm

/-- Componentwise characterization of noncontextuality for bundle scenarios on a disjoint union
(`cor:conn1`): $p \in \mathrm{sDist}(f)$ is noncontextual if and only if each active component
of `sDistBundleSigmaEquiv hX f p` is noncontextual. -/
theorem isBundleNoncontextual_sigma_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (p : sDistBundle f) :
    IsBundleNoncontextual p ↔
      ∀ (j : ι) (q : sDistBundle (sigmaSSetIncl F j ≫ f)),
        ((sDistBundleSigmaEquiv hX f p).comp j).val = some q → IsBundleNoncontextual q := by
  rw [isBundleNoncontextual_def,
    mem_range_comp_equiv_iff (sectStdSimplexJoinEquiv hX f) (sDistBundleSigmaEquiv hX f)
      (thetaBundleMap f) (ConvexJoin.map fun j ↦ thetaBundleMap (sigmaSSetIncl F j ≫ f))
      (sDistBundleSigmaEquiv_comp_thetaBundleMap hX f),
    mem_range_convexJoin_map_iff]
  simp_rw [← isBundleNoncontextual_def]

theorem isBundleNoncontextual_sigma_iff_bundleSummandRestrict {ι : Type} [Finite ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X)
    (f : sigmaSSet F ⟶ X) (p : sDistBundle f) :
    IsBundleNoncontextual p ↔
      ∀ (j : ι)
        (hpos : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0),
        IsBundleNoncontextual
          (bundleSummandRestrict hX p (SSet.Subcomplex.range (sigmaSSetIncl F j))
            (isSummand_sigmaSSetIncl F j) hpos) := by
  have := Fintype.ofFinite ι; classical
  rw [isBundleNoncontextual_sigma_iff hX]
  constructor
  · intro h j hpos
    have hq := h j _ (sDistBundleSigmaEquiv_comp_val_eq_some hX f p j hpos)
    rwa [← pushforwardBundle_toRange_bundleSigmaComponentRestrict F f hX p j hpos,
      isBundleNoncontextual_pushforwardBundle_of_isIso]
  · intro h j q hq
    rcases (sDistBundleSigmaEquiv_comp_val_eq_some_iff hX f p j q).1 hq with ⟨hpos, rfl⟩
    rw [← isBundleNoncontextual_pushforwardBundle_of_isIso
      (SSet.Subcomplex.toRange (sigmaSSetIncl F j))
      (by rw [← Category.assoc, SSet.Subcomplex.toRange_ι])]
    rw [pushforwardBundle_toRange_bundleSigmaComponentRestrict]
    exact h j hpos

/-- Naturality diagram for $\Theta_{X,Y}$ on a disjoint union $Y = \bigsqcup_j Y_j$ over connected
$X$ (`cor:ThethaYj`). -/
theorem thetaMap_comp_homJoin {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : SSet.{0}) (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) :
    (sDistSigmaEquiv Y hX).symm.toAffineMap.comp (ConvexJoin.map fun j ↦ thetaMap X (Y j)) =
      (thetaMap X (sigmaSSet Y)).comp (homStdSimplexJoinEquiv X Y hX).symm.toAffineMap := by
  rw [ConvexJoin.desc_unique]; intro j; apply StdSimplex.affineMap_ext; intro ψ
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexEquiv.toAffineMap_apply,
    ConvexEquiv.toAffineMap_apply, ConvexJoin.map_kappa_apply, sDistSigmaEquiv_symm_kappa,
    homStdSimplexJoinEquiv_symm_kappa, StdSimplex.map_single, thetaMap_single, thetaMap_single,
    pushforwardOut_detDist]

theorem sDistSigmaEquiv_comp_thetaMap {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : SSet.{0}) (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) :
    (sDistSigmaEquiv Y hX).toAffineMap.comp (thetaMap X (sigmaSSet Y)) =
      (ConvexJoin.map fun j ↦ thetaMap X (Y j)).comp
        (homStdSimplexJoinEquiv X Y hX).toAffineMap := by
  apply ConvexSpace.AffineMap.ext; funext P
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexEquiv.toAffineMap_apply]
  have h := congrArg (sDistSigmaEquiv Y hX)
    (DFunLike.congr_fun (thetaMap_comp_homJoin X Y hX) (homStdSimplexJoinEquiv X Y hX P))
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply, ConvexEquiv.apply_symm_apply',
    ConvexEquiv.symm_apply_apply] at h
  exact h.symm

/-- Noncontextuality is preserved and reflected by push-forward along any isomorphism
$\alpha \colon Y \xrightarrow{\sim} Y'$ of outcome spaces. -/
theorem isNoncontextual_pushforwardOut_of_isIso {X Y Y' : SSet.{0}} (α : Y ⟶ Y') [IsIso α]
    (p : sDist X Y) :
    IsNoncontextual (pushforwardOut α p) ↔ IsNoncontextual p := by
  rw [isNoncontextual_iff, isNoncontextual_iff]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q.map (fun ψ : X ⟶ Y' ↦ ψ ≫ inv α), ?_⟩
    have hcomp := DFunLike.congr_fun (pushforwardOut_comp_thetaMap (X := X) (inv α)) Q
    rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
      Function.comp_apply, StdSimplex.coe_affineMap, hQ] at hcomp
    rw [← hcomp]
    apply sDist.ext; intro n x
    rw [pushforwardOut_app, pushforwardOut_app, StdSimplex.map_map]
    have hinv : (fun y ↦ (inv α).app (op ⦋n⦌) (α.app (op ⦋n⦌) y)) = id :=
      funext fun y ↦ congrArg (fun k : Y ⟶ Y ↦ k.app (op ⦋n⦌) y) (IsIso.hom_inv_id α)
    rw [hinv, StdSimplex.map_id]
  · rintro ⟨P, rfl⟩
    refine ⟨P.map (fun ψ : X ⟶ Y ↦ ψ ≫ α), ?_⟩
    have hcomp := DFunLike.congr_fun (pushforwardOut_comp_thetaMap (X := X) α) P
    simpa [ConvexSpace.AffineMap.comp_apply, StdSimplex.coe_affineMap] using hcomp.symm

/-- Componentwise characterization of noncontextuality for simplicial scenarios on a disjoint
union: $p \in \mathrm{sDist}(X, \bigsqcup_j Y_j)$ is noncontextual if and only if each active
component of `sDistSigmaEquiv Y hX p` is noncontextual. -/
theorem isNoncontextual_sigma_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) :
    IsNoncontextual p ↔
      ∀ (j : ι) (q : sDist X (Y j)),
        ((sDistSigmaEquiv Y hX p).comp j).val = some q → IsNoncontextual q := by
  rw [isNoncontextual_def,
    mem_range_comp_equiv_iff (homStdSimplexJoinEquiv X Y hX) (sDistSigmaEquiv Y hX)
      (thetaMap X (sigmaSSet Y)) (ConvexJoin.map fun j ↦ thetaMap X (Y j))
      (sDistSigmaEquiv_comp_thetaMap X Y hX),
    mem_range_convexJoin_map_iff]
  simp_rw [← isNoncontextual_def]

theorem isNoncontextual_sigma_iff_sDistSummandRestrict {ι : Type} [Finite ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) :
    IsNoncontextual p ↔
      ∀ (j : ι)
        (hpos : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0),
        IsNoncontextual
          (sDistSummandRestrict hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j))
            (isSummand_sigmaSSetIncl Y j) hpos) := by
  have := Fintype.ofFinite ι; classical
  rw [isNoncontextual_sigma_iff Y hX]
  constructor
  · intro h j hpos
    have hq := h j _ (sDistSigmaEquiv_comp_val_eq_some Y hX p j hpos)
    rwa [← pushforwardOut_toRange_sDistSigmaComponentRestrict Y hX p j hpos,
      isNoncontextual_pushforwardOut_of_isIso]
  · intro h j q hq
    rcases (sDistSigmaEquiv_comp_val_eq_some_iff Y hX p j q).1 hq with ⟨hpos, rfl⟩
    rw [← isNoncontextual_pushforwardOut_of_isIso (SSet.Subcomplex.toRange (sigmaSSetIncl Y j)),
      pushforwardOut_toRange_sDistSigmaComponentRestrict]
    exact h j hpos

end Papers.arxiv_2412_10963
