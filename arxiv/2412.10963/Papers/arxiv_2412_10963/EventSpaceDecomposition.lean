module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.SummandMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Event and Outcome Disjoint-Union Decomposition

Formalizes the convex equivalences $\mathrm{sDist}(f) \cong \bigstar_j \mathrm{sDist}(f|_{F_j})$
(`sDistBundleSigmaEquiv`) and $\mathrm{sDist}(X, \bigsqcup_j Y_j) \cong
\bigstar_j \mathrm{sDist}(X, Y_j)$ (`sDistSigmaEquiv`) over connected $X$, together with
projection-bundle compatibility (`sDistSigmaEquiv_projBundle`) from Section 3.2 of
`arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.sDistBundleSigmaEquiv`, `Papers.arxiv_2412_10963.sDistSigmaEquiv`:
  disjoint-union convex-join decompositions for bundle and simplicial scenarios.
- `Papers.arxiv_2412_10963.bundleSigmaComponentRestrict`,
  `Papers.arxiv_2412_10963.sDistSigmaComponentRestrict`: normalized component restrictions.
- `Papers.arxiv_2412_10963.sDistSigmaEquiv_projBundle`: compatibility with
  `sDistProjBundleEquiv`.

## Source correspondence

- Section 3.2 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Convexity

/-! ### 2. Event/Outcome Disjoint Union Decomposition (`pro:ConneDecom`, `cor:ConneDecomXY`) -/

lemma stdSimplex_map_comp_eq_self {α β : Type*} (f : α → β) (g : β → α)
    (h : ∀ x, g (f x) = x) (P : StdSimplex ℝ α) : (P.map f).map g = P := by
  rw [StdSimplex.map_map, show (fun x ↦ g (f x)) = id from funext h, StdSimplex.map_id]

private lemma stdSimplex_map_natTrans_comp_eq_id {A B : SSet.{0}} (α : A ⟶ B) (β : B ⟶ A)
    (h : α ≫ β = 𝟙 A) (m : SimplexCategoryᵒᵖ) (P : StdSimplex ℝ (A.obj m)) :
    (P.map (α.app m)).map (β.app m) = P :=
  stdSimplex_map_comp_eq_self (α.app m) (β.app m)
    (fun y ↦ congrArg (fun k : A ⟶ A ↦ k.app m y) h) P

lemma pushforwardBundle_comp {E E' E'' X : SSet.{0}} {f : E ⟶ X} {g : E' ⟶ X}
    {h : E'' ⟶ X} (α : E ⟶ E') (hα : α ≫ g = f) (β : E' ⟶ E'') (hβ : β ≫ h = g)
    (p : sDistBundle f) :
    pushforwardBundle β hβ (pushforwardBundle α hα p) =
      pushforwardBundle (α ≫ β) (by rw [Category.assoc, hβ, hα]) p := by
  apply sDistBundle.ext; intro n x
  rw [coe_pushforwardBundle, pushforwardOut_app, coe_pushforwardBundle, pushforwardOut_app,
    coe_pushforwardBundle, pushforwardOut_app, StdSimplex.map_map]
  rfl

private noncomputable def pushforwardBundleIsoEquiv {E E' X : SSet.{0}} {f : E ⟶ X}
    {g : E' ⟶ X} (e : E ≅ E') (he : e.hom ≫ g = f) :
    ConvexEquiv (sDistBundle f) (sDistBundle g) where
  toFun := pushforwardBundle e.hom he
  invFun := pushforwardBundle e.inv (by rw [Iso.inv_comp_eq, he])
  left_inv p := by
    apply sDistBundle.ext; intro n x
    rw [coe_pushforwardBundle, pushforwardOut_app, coe_pushforwardBundle, pushforwardOut_app]
    exact stdSimplex_map_natTrans_comp_eq_id e.hom e.inv e.hom_inv_id _ _
  right_inv q := by
    apply sDistBundle.ext; intro n x
    rw [coe_pushforwardBundle, pushforwardOut_app, coe_pushforwardBundle, pushforwardOut_app]
    exact stdSimplex_map_natTrans_comp_eq_id e.inv e.hom e.inv_hom_id _ _
  isAffineMap_toFun := (pushforwardBundle e.hom he).isAffineMap

private noncomputable def pushforwardBundleEqEquiv {E X : SSet.{0}} {f g : E ⟶ X} (h : f = g) :
    ConvexEquiv (sDistBundle f) (sDistBundle g) where
  toFun := pushforwardBundle (𝟙 E) (by rw [Category.id_comp, h])
  invFun := pushforwardBundle (𝟙 E) (by rw [Category.id_comp, h.symm])
  left_inv p := by
    apply sDistBundle.ext; intro n x
    rw [coe_pushforwardBundle, pushforwardOut_app, coe_pushforwardBundle, pushforwardOut_app]
    exact stdSimplex_map_comp_eq_self _ _ (fun _ ↦ rfl) _
  right_inv q := by
    apply sDistBundle.ext; intro n x
    rw [coe_pushforwardBundle, pushforwardOut_app, coe_pushforwardBundle, pushforwardOut_app]
    exact stdSimplex_map_comp_eq_self _ _ (fun _ ↦ rfl) _
  isAffineMap_toFun := (pushforwardBundle (𝟙 E) (by rw [Category.id_comp, h])).isAffineMap

lemma sigmaSSetIncl_app_injective {ι : Type} (Y : ι → SSet.{0}) (j : ι)
    (m : SimplexCategoryᵒᵖ) : Function.Injective ((sigmaSSetIncl Y j).app m) := fun _ _ h ↦ by
  rw [sigmaSSetIncl_app_apply, sigmaSSetIncl_app_apply] at h
  exact eq_of_heq (Sigma.mk.inj h).2

private lemma map_inv_toRange_sigmaSSetIncl_weights {ι : Type} (Y : ι → SSet.{0}) (j : ι)
    (m : SimplexCategoryᵒᵖ)
    (P : StdSimplex ℝ ((SSet.Subcomplex.range (sigmaSSetIncl Y j)).obj m))
    (y : (Y j).obj m) :
    (P.map ((inv (SSet.Subcomplex.toRange (sigmaSSetIncl Y j))).app m)).weights y =
      P.weights ((SSet.Subcomplex.toRange (sigmaSSetIncl Y j)).app m y) := by
  have hself : (inv (SSet.Subcomplex.toRange (sigmaSSetIncl Y j))).app m
      ((SSet.Subcomplex.toRange (sigmaSSetIncl Y j)).app m y) = y :=
    congrArg (fun k : Y j ⟶ Y j ↦ k.app m y)
      (IsIso.hom_inv_id (SSet.Subcomplex.toRange (sigmaSSetIncl Y j)))
  have hinj : Function.Injective ((inv (SSet.Subcomplex.toRange (sigmaSSetIncl Y j))).app m) :=
    fun a b h ↦ by
      have ha := congrArg (fun k ↦ k.app m a)
        (IsIso.inv_hom_id (SSet.Subcomplex.toRange (sigmaSSetIncl Y j)))
      have hb := congrArg (fun k ↦ k.app m b)
        (IsIso.inv_hom_id (SSet.Subcomplex.toRange (sigmaSSetIncl Y j)))
      change (SSet.Subcomplex.toRange (sigmaSSetIncl Y j)).app m
        ((inv (SSet.Subcomplex.toRange (sigmaSSetIncl Y j))).app m a) = a at ha
      change (SSet.Subcomplex.toRange (sigmaSSetIncl Y j)).app m
        ((inv (SSet.Subcomplex.toRange (sigmaSSetIncl Y j))).app m b) = b at hb
      rw [← ha, ← hb, h]
  conv_lhs => rw [← hself]
  exact StdSimplex.weights_map_apply_of_injective hinj P _

/-- Normalized pullback of a bundle distribution $p \in \mathrm{sDist}(f)$ to the $j$-th
summand $F_j$ of $\bigsqcup_{i} F_i$ along `sigmaSSetIncl F j`, when $\lambda(p, F_j) \ne 0$. -/
noncomputable def bundleSigmaComponentRestrict {ι : Type} {X : SSet.{0}}
    (F : ι → SSet.{0}) (f : sigmaSSet F ⟶ X) (hX : IsConnectedSSet X)
    (p : sDistBundle f) (j : ι)
    (hpos : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0) :
    sDistBundle (sigmaSSetIncl F j ≫ f) :=
  pushforwardBundle (inv (SSet.Subcomplex.toRange (sigmaSSetIncl F j)))
    (by rw [IsIso.inv_comp_eq, ← Category.assoc, SSet.Subcomplex.toRange_ι])
    (bundleSummandRestrict hX p (SSet.Subcomplex.range (sigmaSSetIncl F j))
      (isSummand_sigmaSSetIncl F j) hpos)

@[simp, grind =]
theorem bundleSigmaComponentRestrict_prob {ι : Type} {X : SSet.{0}}
    (F : ι → SSet.{0}) (f : sigmaSSet F ⟶ X) (hX : IsConnectedSSet X)
    (p : sDistBundle f) (j : ι)
    (hpos : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0)
    {n : ℕ} (x : X _⦋n⦌) (y : (F j) _⦋n⦌) :
    (bundleSigmaComponentRestrict F f hX p j hpos).prob x y =
      p.prob x ⟨j, y⟩ / bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) := by
  rw [sDistBundle.prob_def, bundleSigmaComponentRestrict, coe_pushforwardBundle,
    pushforwardOut_app, map_inv_toRange_sigmaSSetIncl_weights, ← sDistBundle.prob_def,
    bundleSummandRestrict_prob, SSet.Subcomplex.toRange_app_val, sigmaSSetIncl_app_apply]

theorem pushforwardBundle_toRange_bundleSigmaComponentRestrict {ι : Type} {X : SSet.{0}}
    (F : ι → SSet.{0}) (f : sigmaSSet F ⟶ X) (hX : IsConnectedSSet X)
    (p : sDistBundle f) (j : ι)
    (hpos : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0) :
    pushforwardBundle (SSet.Subcomplex.toRange (sigmaSSetIncl F j))
        (by rw [← Category.assoc, SSet.Subcomplex.toRange_ι])
        (bundleSigmaComponentRestrict F f hX p j hpos) =
      bundleSummandRestrict hX p (SSet.Subcomplex.range (sigmaSSetIncl F j))
        (isSummand_sigmaSSetIncl F j) hpos := by
  apply sDistBundle.ext; intro n x
  rw [bundleSigmaComponentRestrict, coe_pushforwardBundle, pushforwardOut_app,
    coe_pushforwardBundle, pushforwardOut_app]
  exact stdSimplex_map_natTrans_comp_eq_id _ _
    (IsIso.inv_hom_id (SSet.Subcomplex.toRange (sigmaSSetIncl F j))) _ _

private noncomputable def bundleSigmaForwardFun {ι : Type} [Fintype ι] {X : SSet.{0}}
    {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) (p : sDistBundle f) :
    ConvexJoin fun j ↦ sDistBundle (sigmaSSetIncl F j ≫ f) where
  comp j :=
    PointedConvex.ofOption
      (bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)))
      (bundleSummandLambda_nonneg hX p _) (bundleSummandLambda_le_one hX p _)
      (fun hpos ↦ bundleSigmaComponentRestrict F f hX p j hpos)
  sum_weights := by
    classical
    obtain ⟨x₀⟩ := ((isConnectedSSet_iff X).1 hX).1
    have hterm : ∀ j : ι,
        (PointedConvex.ofOption
          (bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)))
          (bundleSummandLambda_nonneg hX p _) (bundleSummandLambda_le_one hX p _)
          (fun hpos ↦ bundleSigmaComponentRestrict F f hX p j hpos)).weight =
        summandMass p (SSet.Subcomplex.range (sigmaSSetIncl F j)) x₀ := fun j ↦ by
      rw [PointedConvex.ofOption_weight]
      exact bundleSummandLambda_eq_summandMass hX p (isSummand_sigmaSSetIncl F j) x₀
    simp_rw [hterm, summandMass_def, Finsupp.sum]
    rw [Finset.sum_comm]
    calc
      ∑ y ∈ (p.val.app (op ⦋0⦌) x₀).weights.support, ∑ j : ι,
          (if y ∈ (SSet.Subcomplex.range (sigmaSSetIncl F j)).obj (op ⦋0⦌)
            then (p.val.app (op ⦋0⦌) x₀).weights y else 0)
          = ∑ y ∈ (p.val.app (op ⦋0⦌) x₀).weights.support,
              (p.val.app (op ⦋0⦌) x₀).weights y :=
            Finset.sum_congr rfl fun y _ ↦ by simp_rw [mem_range_sigmaSSetIncl_iff]; simp
      _ = 1 := (p.val.app (op ⦋0⦌) x₀).total

lemma sum_active_dite_eq {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    (z : ConvexJoin A) (j : ι) (f : ∀ i : ι, (z.comp i).val.isSome → i = j → ℝ) :
    (∑ s : {i : ι // (z.comp i).val.isSome}, if h : s.1 = j then f s.1 s.2 h else 0) =
      if hj : (z.comp j).val.isSome then f j hj rfl else 0 := by
  split_ifs with hj
  · rw [Finset.sum_eq_single (a := (⟨j, hj⟩ : {i : ι // (z.comp i).val.isSome}))]
    · simp
    · intro s _ hne; split_ifs with h
      · exact absurd (Subtype.ext h) hne
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun s _ ↦ by
      split_ifs with h
      · exact absurd (h ▸ s.2) hj
      · rfl

private lemma desc_pushforwardBundle_prob {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (f : sigmaSSet F ⟶ X)
    (z : ConvexJoin fun j ↦ sDistBundle (sigmaSSetIncl F j ≫ f))
    {n : ℕ} (x : X _⦋n⦌) (j : ι) (y : (F j) _⦋n⦌) :
    (ConvexJoin.desc (fun i ↦ pushforwardBundle (sigmaSSetIncl F i) rfl) z).prob x
        ((sigmaSSetIncl F j).app (op ⦋n⦌) y) =
      if h : (z.comp j).val.isSome then (z.comp j).weight * ((z.comp j).val.get h).prob x y
      else 0 := by
  classical
  rw [sDistBundle.prob_def, ConvexJoin.desc_apply, sDistBundle.coe_iConvexComb,
    sDist.weights_iConvexComb_app, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hcomp : ∀ s : {i : ι // (z.comp i).val.isSome},
      (z.activeSimplex.weights s) *
        ((pushforwardBundle (sigmaSSetIncl F s.1) rfl ((z.comp s.1).val.get s.2)).val.app
          (op ⦋n⦌) x).weights ((sigmaSSetIncl F j).app (op ⦋n⦌) y) =
        if h : s.1 = j then (z.comp s.1).weight * ((z.comp s.1).val.get s.2).prob x (h ▸ y)
        else 0 := fun s ↦ by
    rw [ConvexJoin.activeSimplex_weights_apply, coe_pushforwardBundle, pushforwardOut_app]
    by_cases h : s.1 = j
    · subst h; simp only [↓reduceDIte]
      rw [StdSimplex.weights_map_apply_of_injective
        (sigmaSSetIncl_app_injective F s.1 (op ⦋n⦌)), sDistBundle.prob_def]
    · simp only [h, ↓reduceDIte]
      have h0 : ((((z.comp s.1).val.get s.2).val.app (op ⦋n⦌) x).map
          ((sigmaSSetIncl F s.1).app (op ⦋n⦌))).weights ((sigmaSSetIncl F j).app (op ⦋n⦌) y) = 0 :=
        (StdSimplex.mem_range_map_iff _ _).1 ⟨_, rfl⟩ _ fun ⟨y', hy'⟩ ↦ by
          rw [sigmaSSetIncl_app_apply, sigmaSSetIncl_app_apply] at hy'
          exact h (congrArg Sigma.fst hy')
      rw [h0, mul_zero]
  simp_rw [hcomp]
  exact sum_active_dite_eq z j
    (fun i hi h ↦ (z.comp i).weight * ((z.comp i).val.get hi).prob x (h ▸ y))

private lemma summandMass_desc_pushforwardBundle {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (f : sigmaSSet F ⟶ X)
    (z : ConvexJoin fun j ↦ sDistBundle (sigmaSSetIncl F j ≫ f))
    {n : ℕ} (x : X _⦋n⦌) (j : ι) :
    summandMass (ConvexJoin.desc (fun i ↦ pushforwardBundle (sigmaSSetIncl F i) rfl) z)
        (SSet.Subcomplex.range (sigmaSSetIncl F j)) x = (z.comp j).weight := by
  classical
  rw [summandMass_def, ConvexJoin.desc_apply, sDistBundle.coe_iConvexComb, sDist.iConvexComb_app,
    sum_ite_weights_iConvexComb, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hterm : ∀ s : {i : ι // (z.comp i).val.isSome},
      (z.activeSimplex.weights s) *
        ((pushforwardBundle (sigmaSSetIncl F s.1) rfl ((z.comp s.1).val.get s.2)).val.app
          (op ⦋n⦌) x).weights.sum (fun y r ↦
            if y ∈ (SSet.Subcomplex.range (sigmaSSetIncl F j)).obj (op ⦋n⦌) then r else 0) =
        if _ : s.1 = j then (z.comp s.1).weight else 0 := fun s ↦ by
    rw [ConvexJoin.activeSimplex_weights_apply, coe_pushforwardBundle, pushforwardOut_app,
      StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
    have hmem : ∀ a : (F s.1) _⦋n⦌,
        (sigmaSSetIncl F s.1).app (op ⦋n⦌) a ∈
          (SSet.Subcomplex.range (sigmaSSetIncl F j)).obj (op ⦋n⦌) ↔ s.1 = j := fun a ↦ by
      rw [mem_range_sigmaSSetIncl_iff, sigmaSSetIncl_app_apply]
    simp_rw [hmem]
    by_cases h : s.1 = j
    · simp [h, ((z.comp s.1).val.get s.2).val.app (op ⦋n⦌) x |>.total]
    · simp [h]
  simp_rw [hterm]
  rw [sum_active_dite_eq z j (fun i _ _ ↦ (z.comp i).weight)]
  split_ifs with hj
  · rfl
  · symm; by_contra hne; exact hj ((z.comp j).weight_ne_zero_iff.1 hne)

private noncomputable def sDistBundleSigmaEquivSymm {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    ConvexEquiv (ConvexJoin fun j ↦ sDistBundle (sigmaSSetIncl F j ≫ f)) (sDistBundle f) where
  toFun := ConvexJoin.desc fun j ↦ pushforwardBundle (sigmaSSetIncl F j) rfl
  invFun := bundleSigmaForwardFun hX f
  left_inv z := by
    obtain ⟨x₀⟩ := ((isConnectedSSet_iff X).1 hX).1
    apply ConvexJoin.ext; funext j
    have hlam : bundleSummandLambda hX
        (ConvexJoin.desc (fun i ↦ pushforwardBundle (sigmaSSetIncl F i) rfl) z)
        (SSet.Subcomplex.range (sigmaSSetIncl F j)) = (z.comp j).weight :=
      (bundleSummandLambda_eq_summandMass hX _ (isSummand_sigmaSSetIncl F j) x₀).trans
        (summandMass_desc_pushforwardBundle f z x₀ j)
    have hwt : ((bundleSigmaForwardFun hX f
        (ConvexJoin.desc (fun i ↦ pushforwardBundle (sigmaSSetIncl F i) rfl) z)).comp j).weight =
        (z.comp j).weight := by
      rw [bundleSigmaForwardFun, PointedConvex.ofOption_weight]; exact hlam
    refine PointedConvex.ext hwt ?_
    by_cases hw : (z.comp j).weight = 0
    · have hlam0 : bundleSummandLambda hX
          (ConvexJoin.desc (fun i ↦ pushforwardBundle (sigmaSSetIncl F i) rfl) z)
          (SSet.Subcomplex.range (sigmaSSetIncl F j)) = 0 := hlam.trans hw
      rw [bundleSigmaForwardFun, PointedConvex.ofOption_val_of_eq_zero _ _ _ hlam0,
        (z.comp j).weight_eq_zero_iff.1 hw]
    · have hlam_ne : bundleSummandLambda hX
          (ConvexJoin.desc (fun i ↦ pushforwardBundle (sigmaSSetIncl F i) rfl) z)
          (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0 := hlam.symm ▸ hw
      have hj : (z.comp j).val.isSome := (z.comp j).weight_ne_zero_iff.1 hw
      rw [bundleSigmaForwardFun, PointedConvex.ofOption_val_of_ne_zero _ _ _ hlam_ne,
        ← Option.some_get hj]
      congr 1; apply sDistBundle.ext; intro n x; ext y
      rw [← sDistBundle.prob_def, ← sDistBundle.prob_def, bundleSigmaComponentRestrict_prob,
        ← sigmaSSetIncl_app_apply F j (op ⦋n⦌) y, desc_pushforwardBundle_prob]
      split_ifs
      rw [hlam, mul_div_cancel_left₀ _ hw]
  right_inv p := by
    apply sDistBundle.ext; intro n x; ext z; rcases z with ⟨j, y⟩
    have hpt : (⟨j, y⟩ : (sigmaSSet F) _⦋n⦌) = (sigmaSSetIncl F j).app (op ⦋n⦌) y :=
      (sigmaSSetIncl_app_apply F j (op ⦋n⦌) y).symm
    conv_lhs => rw [hpt, ← sDistBundle.prob_def]
    rw [desc_pushforwardBundle_prob]
    split_ifs with hw
    · have hne : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0 := by
        simpa [bundleSigmaForwardFun] using
          ((bundleSigmaForwardFun hX f p).comp j).weight_ne_zero_iff.2 hw
      have hget : ((bundleSigmaForwardFun hX f p).comp j).val.get hw =
          bundleSigmaComponentRestrict F f hX p j hne := by
        apply Option.some.inj; rw [Option.some_get]
        exact PointedConvex.ofOption_val_of_ne_zero _ _ _ hne
      have hwt_eq : ((bundleSigmaForwardFun hX f p).comp j).weight =
          bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) := by
        simp [bundleSigmaForwardFun]
      rw [hget, bundleSigmaComponentRestrict_prob, hwt_eq, mul_div_cancel₀ _ hne]
      have hpr := sDistBundle.prob_def p x ((sigmaSSetIncl F j).app (op ⦋n⦌) y)
      rw [sigmaSSetIncl_app_apply] at hpr
      exact hpr.symm ▸ (sDistBundle.prob_def p x ((⟨j, y⟩ : (sigmaSSet F) _⦋n⦌)))
    · have h0 : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) = 0 := by
        by_contra hne
        exact hw (((bundleSigmaForwardFun hX f p).comp j).weight_ne_zero_iff.1
          (by simpa [bundleSigmaForwardFun] using hne))
      have hmass : summandMass p (SSet.Subcomplex.range (sigmaSSetIncl F j)) x = 0 :=
        (bundleSummandLambda_eq_summandMass hX p (isSummand_sigmaSSetIncl F j) x).symm.trans h0
      classical
      rw [summandMass_def, Finsupp.sum] at hmass
      by_cases hy : (⟨j, y⟩ : (sigmaSSet F) _⦋n⦌) ∈ (p.val.app (op ⦋n⦌) x).weights.support
      · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
          split_ifs
          · exact (p.val.app (op ⦋n⦌) x).weights_nonneg z
          · exact le_rfl).1 hmass _ hy
        rw [ite_eq_left_iff.mpr
          fun hn ↦ False.elim (hn ((mem_range_sigmaSSetIncl_iff F j ⟨j, y⟩).2 rfl))] at hzero
        exact hzero.symm
      · exact (Finsupp.notMem_support_iff.1 hy).symm
  isAffineMap_toFun :=
    (ConvexJoin.desc fun j ↦ pushforwardBundle (sigmaSSetIncl F j) rfl).isAffineMap

/-- Disjoint-union decomposition for bundle scenarios (`pro:ConneDecom`): when $X$ is connected
and $E = \bigsqcup_{j \in \iota} F_j$, the map
$p \mapsto (\langle \lambda(p, F_j), p|_{F_j} \rangle)_{j \in \iota}$ gives a convex equivalence
$\mathrm{sDist}(f) \xrightarrow{\sim} \bigstar_{j \in \iota} \mathrm{sDist}(f|_{F_j})$ inverse
to $\bigstar_j \alpha^{(j)}_*$. -/
noncomputable def sDistBundleSigmaEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    ConvexEquiv (sDistBundle f) (ConvexJoin fun j ↦ sDistBundle (sigmaSSetIncl F j ≫ f)) :=
  (sDistBundleSigmaEquivSymm hX f).symm

private lemma sDistBundleSigmaEquiv_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (p : sDistBundle f) :
    sDistBundleSigmaEquiv hX f p = bundleSigmaForwardFun hX f p := by
  apply (sDistBundleSigmaEquivSymm hX f).toEquiv.injective
  change (sDistBundleSigmaEquivSymm hX f) ((sDistBundleSigmaEquivSymm hX f).symm p) =
    (sDistBundleSigmaEquivSymm hX f) (bundleSigmaForwardFun hX f p)
  rw [ConvexEquiv.apply_symm_apply']
  exact ((sDistBundleSigmaEquivSymm hX f).right_inv p).symm

theorem sDistBundleSigmaEquiv_symm_toAffineMap {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X) :
    (sDistBundleSigmaEquiv hX f).symm.toAffineMap =
      ConvexJoin.desc fun j ↦ pushforwardBundle (sigmaSSetIncl F j) rfl := by
  apply ConvexSpace.AffineMap.ext; funext z
  rw [ConvexEquiv.toAffineMap_apply, sDistBundleSigmaEquiv, ConvexEquiv.symm_symm]; rfl

@[simp, grind =]
theorem sDistBundleSigmaEquiv_symm_kappa {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (j : ι) (q : sDistBundle (sigmaSSetIncl F j ≫ f)) :
    (sDistBundleSigmaEquiv hX f).symm (ConvexJoin.kappa _ j q) =
      pushforwardBundle (sigmaSSetIncl F j) rfl q := by
  rw [← ConvexEquiv.toAffineMap_apply, sDistBundleSigmaEquiv_symm_toAffineMap,
    ConvexJoin.desc_kappa_apply]

@[simp, grind =]
theorem sDistBundleSigmaEquiv_comp_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (p : sDistBundle f) (j : ι) :
    ((sDistBundleSigmaEquiv hX f p).comp j).weight =
      bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) := by
  rw [sDistBundleSigmaEquiv_apply, bundleSigmaForwardFun, PointedConvex.ofOption_weight]

theorem sDistBundleSigmaEquiv_comp_weight_eq_summandMass {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (p : sDistBundle f) (j : ι) {n : ℕ} (x : X _⦋n⦌) :
    ((sDistBundleSigmaEquiv hX f p).comp j).weight =
      summandMass p (SSet.Subcomplex.range (sigmaSSetIncl F j)) x :=
  (sDistBundleSigmaEquiv_comp_weight hX f p j).trans
    (bundleSummandLambda_eq_summandMass hX p (isSummand_sigmaSSetIncl F j) x)

@[simp]
theorem sDistBundleSigmaEquiv_comp_val_eq_some {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (p : sDistBundle f) (j : ι)
    (h : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0) :
    ((sDistBundleSigmaEquiv hX f p).comp j).val =
      some (bundleSigmaComponentRestrict F f hX p j h) := by
  rw [sDistBundleSigmaEquiv_apply, bundleSigmaForwardFun, PointedConvex.ofOption_val_of_ne_zero]

theorem sDistBundleSigmaEquiv_comp_val_eq_some_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (p : sDistBundle f) (j : ι) (q : sDistBundle (sigmaSSetIncl F j ≫ f)) :
    ((sDistBundleSigmaEquiv hX f p).comp j).val = some q ↔
      ∃ h : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0,
        q = bundleSigmaComponentRestrict F f hX p j h := by
  constructor
  · intro hq
    have hne : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0 := by
      rw [← sDistBundleSigmaEquiv_comp_weight hX f p j, PointedConvex.weight_ne_zero_iff, hq]; rfl
    exact ⟨hne, Option.some.inj (hq.symm.trans
      (sDistBundleSigmaEquiv_comp_val_eq_some hX f p j hne))⟩
  · rintro ⟨h, rfl⟩; exact sDistBundleSigmaEquiv_comp_val_eq_some hX f p j h

@[simp, grind =]
theorem sDistBundleSigmaEquiv_comp_get_prob {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} {F : ι → SSet.{0}} (hX : IsConnectedSSet X) (f : sigmaSSet F ⟶ X)
    (p : sDistBundle f) (j : ι)
    (h : ((sDistBundleSigmaEquiv hX f p).comp j).weight ≠ 0)
    {n : ℕ} (x : X _⦋n⦌) (y : (F j) _⦋n⦌) :
    (((sDistBundleSigmaEquiv hX f p).comp j).get h).prob x y =
      p.prob x ⟨j, y⟩ / ((sDistBundleSigmaEquiv hX f p).comp j).weight := by
  have hne : bundleSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl F j)) ≠ 0 := by
    simpa using h
  have hget : ((sDistBundleSigmaEquiv hX f p).comp j).get h =
      bundleSigmaComponentRestrict F f hX p j hne := by
    apply Option.some.inj
    rw [← PointedConvex.val_eq_some_get _ h, sDistBundleSigmaEquiv_comp_val_eq_some hX f p j hne]
  rw [hget, bundleSigmaComponentRestrict_prob, sDistBundleSigmaEquiv_comp_weight]

/-! #### Simplicial-Scenario Decomposition (`cor:ConneDecomXY`) and Compatibility -/

/-- Canonical distributivity isomorphism $X \times \bigsqcup_{j \in \iota} Y_j \cong
\bigsqcup_{j \in \iota} (X \times Y_j)$ in `SSet.{0}`. -/
def prodSigmaIso {ι : Type} (X : SSet.{0}) (Y : ι → SSet.{0}) :
    (X ⊗ sigmaSSet Y) ≅ sigmaSSet (fun j ↦ X ⊗ Y j) where
  hom := { app := fun _ ↦ ↾fun ⟨x, ⟨j, y⟩⟩ ↦ ⟨j, (x, y)⟩, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ ↾fun ⟨j, (x, y)⟩ ↦ (x, ⟨j, y⟩), naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro m; exact ConcreteCategory.hom_ext _ _ fun ⟨x, ⟨j, y⟩⟩ ↦ rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro m; exact ConcreteCategory.hom_ext _ _ fun ⟨j, (x, y)⟩ ↦ rfl

/-- Bundle projection $\bigsqcup_{j \in \iota} (X \times Y_j) \to X$ induced by
`projBundle X (Y j)`. -/
def sigmaProjBundle {ι : Type} (X : SSet.{0}) (Y : ι → SSet.{0}) :
    sigmaSSet (fun j ↦ X ⊗ Y j) ⟶ X where
  app m := ↾fun ⟨j, z⟩ ↦ (projBundle X (Y j)).app m z
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun ⟨j, z⟩ ↦
    NatTrans.naturality_apply (projBundle X (Y j)) g z

theorem prodSigmaIso_hom_sigmaProjBundle {ι : Type} (X : SSet.{0}) (Y : ι → SSet.{0}) :
    (prodSigmaIso X Y).hom ≫ sigmaProjBundle X Y = projBundle X (sigmaSSet Y) := by
  apply SSet.hom_ext; intro m; exact ConcreteCategory.hom_ext _ _ fun ⟨x, ⟨j, y⟩⟩ ↦ rfl

theorem sigmaSSetIncl_comp_sigmaProjBundle {ι : Type} (X : SSet.{0}) (Y : ι → SSet.{0})
    (j : ι) :
    sigmaSSetIncl (fun k ↦ X ⊗ Y k) j ≫ sigmaProjBundle X Y = projBundle X (Y j) := by
  apply SSet.hom_ext; intro m; refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  change (sigmaProjBundle X Y).app m ((sigmaSSetIncl (fun k ↦ X ⊗ Y k) j).app m z) = _
  rw [sigmaSSetIncl_app_apply]; rfl

/-- Normalized restriction $p|_{Y_j} \in \mathrm{sDist}(X, Y_j)$ of a simplicial distribution
$p \in \mathrm{sDist}(X, \bigsqcup_i Y_i)$ when $\lambda(p, Y_j) \ne 0$. -/
noncomputable def sDistSigmaComponentRestrict {ι : Type} {X : SSet.{0}}
    (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) (p : sDist X (sigmaSSet Y)) (j : ι)
    (hpos : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0) :
    sDist X (Y j) :=
  pushforwardOut (inv (SSet.Subcomplex.toRange (sigmaSSetIncl Y j)))
    (sDistSummandRestrict hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j))
      (isSummand_sigmaSSetIncl Y j) hpos)

theorem sDistSigmaComponentRestrict_def {ι : Type} {X : SSet.{0}}
    (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) (p : sDist X (sigmaSSet Y)) (j : ι)
    (hpos : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0) :
    sDistSigmaComponentRestrict Y hX p j hpos =
      pushforwardOut (inv (SSet.Subcomplex.toRange (sigmaSSetIncl Y j)))
        (sDistSummandRestrict hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j))
          (isSummand_sigmaSSetIncl Y j) hpos) := by rfl

@[simp, grind =]
theorem sDistSigmaComponentRestrict_prob {ι : Type} {X : SSet.{0}}
    (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) (p : sDist X (sigmaSSet Y)) (j : ι)
    (hpos : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0)
    {n : ℕ} (x : X _⦋n⦌) (y : (Y j) _⦋n⦌) :
    (sDistSigmaComponentRestrict Y hX p j hpos).prob x y =
      p.prob x ⟨j, y⟩ / sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) := by
  rw [sDist.prob_def, sDistSigmaComponentRestrict, pushforwardOut_app,
    map_inv_toRange_sigmaSSetIncl_weights, ← sDist.prob_def, sDistSummandRestrict_prob,
    SSet.Subcomplex.toRange_app_val, sigmaSSetIncl_app_apply]

theorem pushforwardOut_toRange_sDistSigmaComponentRestrict {ι : Type} {X : SSet.{0}}
    (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) (p : sDist X (sigmaSSet Y)) (j : ι)
    (hpos : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0) :
    pushforwardOut (SSet.Subcomplex.toRange (sigmaSSetIncl Y j))
        (sDistSigmaComponentRestrict Y hX p j hpos) =
      sDistSummandRestrict hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j))
        (isSummand_sigmaSSetIncl Y j) hpos := by
  apply sDist.ext; intro n x
  rw [sDistSigmaComponentRestrict, pushforwardOut_app, pushforwardOut_app]
  exact stdSimplex_map_natTrans_comp_eq_id _ _
    (IsIso.inv_hom_id (SSet.Subcomplex.toRange (sigmaSSetIncl Y j))) _ _

/-- Disjoint-union decomposition for simplicial scenarios (`cor:ConneDecomXY`): when $X$ is
connected and $Y = \bigsqcup_{j \in \iota} Y_j$, the map
$p \mapsto (\langle \lambda(p, Y_j), p|_{Y_j} \rangle)_{j \in \iota}$ gives a convex equivalence
$\mathrm{sDist}(X, Y) \xrightarrow{\sim} \bigstar_{j \in \iota} \mathrm{sDist}(X, Y_j)$ inverse
to $\bigstar_j \alpha^{(j)}_*$. -/
noncomputable def sDistSigmaEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) :
    ConvexEquiv (sDist X (sigmaSSet Y)) (ConvexJoin fun j ↦ sDist X (Y j)) :=
  (sDistProjBundleEquiv X (sigmaSSet Y)).trans
    ((pushforwardBundleIsoEquiv (prodSigmaIso X Y) (prodSigmaIso_hom_sigmaProjBundle X Y)).trans
      ((sDistBundleSigmaEquiv hX (sigmaProjBundle X Y)).trans
        (ConvexJoin.congr fun j ↦
          (pushforwardBundleEqEquiv (sigmaSSetIncl_comp_sigmaProjBundle X Y j)).trans
            (sDistProjBundleEquiv X (Y j)).symm)))

lemma convexEquiv_trans_symm_apply {A B C : Type*}
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] [ConvexSpace ℝ C]
    (e₁ : ConvexEquiv A B) (e₂ : ConvexEquiv B C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := by
  have h : (e₁.trans e₂) (e₁.symm (e₂.symm c)) = c := by
    rw [ConvexEquiv.trans_apply, ConvexEquiv.apply_symm_apply', ConvexEquiv.apply_symm_apply']
  calc (e₁.trans e₂).symm c
      = (e₁.trans e₂).symm ((e₁.trans e₂) (e₁.symm (e₂.symm c))) := congrArg _ h.symm
    _ = e₁.symm (e₂.symm c) := ConvexEquiv.symm_apply_apply _ _

private lemma pushforwardBundleEqEquiv_symm_apply {E X : SSet.{0}} {f g : E ⟶ X} (h : f = g)
    (q : sDistBundle g) :
    (pushforwardBundleEqEquiv h).symm q =
      pushforwardBundle (𝟙 E) (by rw [Category.id_comp, h.symm]) q := by
  have h1 : (pushforwardBundleEqEquiv h)
      (pushforwardBundle (𝟙 E) (by rw [Category.id_comp, h.symm]) q) = q := by
    change pushforwardBundle (𝟙 E) _ (pushforwardBundle (𝟙 E) _ q) = q
    apply sDistBundle.ext; intro n x
    rw [coe_pushforwardBundle, pushforwardOut_app, coe_pushforwardBundle, pushforwardOut_app]
    exact stdSimplex_map_comp_eq_self _ _ (fun _ ↦ rfl) _
  calc (pushforwardBundleEqEquiv h).symm q
      = (pushforwardBundleEqEquiv h).symm ((pushforwardBundleEqEquiv h) _) :=
        congrArg _ h1.symm
    _ = _ := ConvexEquiv.symm_apply_apply _ _

theorem sDistSigmaEquiv_symm_toAffineMap {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X) :
    (sDistSigmaEquiv Y hX).symm.toAffineMap =
      ConvexJoin.desc fun j ↦ pushforwardOut (sigmaSSetIncl Y j) := by
  rw [ConvexJoin.desc_unique]; intro j
  apply ConvexSpace.AffineMap.ext; funext q
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexJoin.desc_kappa_apply]
  let e1 := sDistProjBundleEquiv X (sigmaSSet Y)
  let e2 := pushforwardBundleIsoEquiv (prodSigmaIso X Y) (prodSigmaIso_hom_sigmaProjBundle X Y)
  apply e1.toEquiv.injective; apply e2.toEquiv.injective
  have hlhs : e2 (e1 ((sDistSigmaEquiv Y hX).symm (ConvexJoin.kappa _ j q))) =
      pushforwardBundle (sigmaSSetIncl (fun k ↦ X ⊗ Y k) j) rfl
        (pushforwardBundle (𝟙 (X ⊗ Y j))
          (by rw [Category.id_comp, (sigmaSSetIncl_comp_sigmaProjBundle X Y j).symm])
          (sDistProjBundleEquiv X (Y j) q)) := by
    rw [sDistSigmaEquiv, convexEquiv_trans_symm_apply, convexEquiv_trans_symm_apply,
      convexEquiv_trans_symm_apply, ConvexEquiv.apply_symm_apply', ConvexEquiv.apply_symm_apply',
      ConvexJoin.congr_symm, ConvexJoin.congr_kappa, convexEquiv_trans_symm_apply,
      ConvexEquiv.symm_symm, sDistBundleSigmaEquiv_symm_kappa,
      pushforwardBundleEqEquiv_symm_apply]
  change e2 (e1 ((sDistSigmaEquiv Y hX).symm (ConvexJoin.kappa _ j q))) =
    e2 (e1 (pushforwardOut (sigmaSSetIncl Y j) q))
  have he2 : ∀ z, e2 z = pushforwardBundle (prodSigmaIso X Y).hom
      (prodSigmaIso_hom_sigmaProjBundle X Y) z := fun _ ↦ rfl
  rw [hlhs, he2]; apply sDistBundle.ext; intro n x
  dsimp only [e1, e2]
  rw [coe_pushforwardBundle, pushforwardOut_app, coe_pushforwardBundle, pushforwardOut_app,
    coe_pushforwardBundle, pushforwardOut_app, sDistProjBundleEquiv_val_app,
    sDistProjBundleEquiv_val_app, pushforwardOut_app,
    StdSimplex.map_map, StdSimplex.map_map, StdSimplex.map_map, StdSimplex.map_map]
  congr 1; funext y
  have hpair1 : projPair X (Y j) x y = (x, y) :=
    Prod.ext (projPair_fst X (Y j) x y) (projPair_snd X (Y j) x y)
  have hpair2 : projPair X (sigmaSSet Y) x ((sigmaSSetIncl Y j).app (op ⦋n⦌) y) =
      (x, ⟨j, y⟩) :=
    Prod.ext (projPair_fst X (sigmaSSet Y) x _)
      ((projPair_snd X (sigmaSSet Y) x _).trans (sigmaSSetIncl_app_apply Y j (op ⦋n⦌) y))
  rw [sigmaSSetIncl_app_apply, hpair1, hpair2]; rfl

@[simp, grind =]
theorem sDistSigmaEquiv_symm_kappa {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (j : ι) (q : sDist X (Y j)) :
    (sDistSigmaEquiv Y hX).symm (ConvexJoin.kappa _ j q) =
      pushforwardOut (sigmaSSetIncl Y j) q := by
  rw [← ConvexEquiv.toAffineMap_apply, sDistSigmaEquiv_symm_toAffineMap,
    ConvexJoin.desc_kappa_apply]

private lemma summandMass_prodSigma {ι : Type} {X : SSet.{0}} (Y : ι → SSet.{0})
    (p : sDist X (sigmaSSet Y)) (j : ι) {n : ℕ} (x : X _⦋n⦌) :
    summandMass (pushforwardBundle (prodSigmaIso X Y).hom (prodSigmaIso_hom_sigmaProjBundle X Y)
        (sDistProjBundleEquiv X (sigmaSSet Y) p))
        (SSet.Subcomplex.range (sigmaSSetIncl (fun k ↦ X ⊗ Y k) j)) x =
      outSummandMass p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) x := by
  classical
  rw [summandMass_def, outSummandMass_def, coe_pushforwardBundle, pushforwardOut_app,
    sDistProjBundleEquiv_val_app, StdSimplex.map_map, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ r₁ r₂ ↦ by split_ifs <;> ring)]
  refine Finsupp.sum_congr fun y _ ↦ ite_congr_prop _ ?_
  have hpair : projPair X (sigmaSSet Y) x y = (x, y) :=
    Prod.ext (projPair_fst X (sigmaSSet Y) x y) (projPair_snd X (sigmaSSet Y) x y)
  rw [mem_range_sigmaSSetIncl_iff, mem_range_sigmaSSetIncl_iff, hpair]
  rcases y with ⟨k, y'⟩; rfl

@[simp, grind =]
theorem sDistSigmaEquiv_comp_weight {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) (j : ι) :
    ((sDistSigmaEquiv Y hX p).comp j).weight =
      sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) := by
  obtain ⟨x₀⟩ := ((isConnectedSSet_iff X).1 hX).1
  rw [sDistSigmaEquiv, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply,
    ConvexJoin.comp_congr_apply, PointedConvex.map_weight,
    sDistBundleSigmaEquiv_comp_weight_eq_summandMass _ _ _ _ x₀]
  exact (summandMass_prodSigma Y p j x₀).trans
    (sDistSummandLambda_eq_outSummandMass hX p (isSummand_sigmaSSetIncl Y j) x₀).symm

theorem sDistSigmaEquiv_comp_weight_eq_outSummandMass {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) (j : ι) {n : ℕ} (x : X _⦋n⦌) :
    ((sDistSigmaEquiv Y hX p).comp j).weight =
      outSummandMass p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) x :=
  (sDistSigmaEquiv_comp_weight Y hX p j).trans
    (sDistSummandLambda_eq_outSummandMass hX p (isSummand_sigmaSSetIncl Y j) x)

@[simp]
theorem sDistSigmaEquiv_comp_val_eq_some {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) (j : ι)
    (h : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0) :
    ((sDistSigmaEquiv Y hX p).comp j).val =
      some (sDistSigmaComponentRestrict Y hX p j h) := by
  let p' := pushforwardBundle (prodSigmaIso X Y).hom (prodSigmaIso_hom_sigmaProjBundle X Y)
    (sDistProjBundleEquiv X (sigmaSSet Y) p)
  have hwt : bundleSummandLambda hX p'
      (SSet.Subcomplex.range (sigmaSSetIncl (fun k ↦ X ⊗ Y k) j)) =
      sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) := by
    rw [← sDistBundleSigmaEquiv_comp_weight, ← sDistSigmaEquiv_comp_weight Y hX p j,
      sDistSigmaEquiv, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply,
      ConvexJoin.comp_congr_apply, PointedConvex.map_weight]
    rfl
  have h' : bundleSummandLambda hX p'
      (SSet.Subcomplex.range (sigmaSSetIncl (fun k ↦ X ⊗ Y k) j)) ≠ 0 := hwt.symm ▸ h
  rw [sDistSigmaEquiv, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply,
    ConvexJoin.comp_congr_apply, PointedConvex.map_val]
  change Option.map _ ((sDistBundleSigmaEquiv hX (sigmaProjBundle X Y) p').comp j).val = _
  rw [sDistBundleSigmaEquiv_comp_val_eq_some hX (sigmaProjBundle X Y) p' j h', Option.map_some]
  congr 1
  apply (sDistProjBundleEquiv X (Y j)).toEquiv.injective
  rw [ConvexEquiv.toAffineMap_apply]
  change (sDistProjBundleEquiv X (Y j)) (((pushforwardBundleEqEquiv
      (sigmaSSetIncl_comp_sigmaProjBundle X Y j)).trans (sDistProjBundleEquiv X (Y j)).symm)
        (bundleSigmaComponentRestrict (fun k ↦ X ⊗ Y k) (sigmaProjBundle X Y) hX p' j h')) =
    (sDistProjBundleEquiv X (Y j)) (sDistSigmaComponentRestrict Y hX p j h)
  rw [ConvexEquiv.trans_apply, ConvexEquiv.apply_symm_apply']
  apply sDistBundle.ext; intro n x; ext z
  rw [← sDistBundle.prob_def, ← sDistBundle.prob_def]
  have heq_prob : (pushforwardBundleEqEquiv (sigmaSSetIncl_comp_sigmaProjBundle X Y j)
      (bundleSigmaComponentRestrict (fun k ↦ X ⊗ Y k) (sigmaProjBundle X Y) hX p' j h')).prob x
        z =
      (bundleSigmaComponentRestrict (fun k ↦ X ⊗ Y k) (sigmaProjBundle X Y) hX p' j h').prob x
        z := by
    rw [sDistBundle.prob_def]
    change (((pushforwardBundle (𝟙 (X ⊗ Y j)) _
      (bundleSigmaComponentRestrict (fun k ↦ X ⊗ Y k) (sigmaProjBundle X Y) hX p' j h')).val.app
        (op ⦋n⦌) x).weights z) = _
    rw [coe_pushforwardBundle, pushforwardOut_app]
    change (((bundleSigmaComponentRestrict _ _ hX p' j h').val.app (op ⦋n⦌) x).map id).weights
      z = _
    rw [StdSimplex.map_id, sDistBundle.prob_def]
  rw [heq_prob, bundleSigmaComponentRestrict_prob, hwt]
  set x' := (fst X (Y j)).app (op ⦋n⦌) z
  set y' := (snd X (Y j)).app (op ⦋n⦌) z
  have hz : z = (x', y') := Prod.ext rfl rfl
  let y_s : (sigmaSSet Y) _⦋n⦌ := (sigmaSSetIncl Y j).app (op ⦋n⦌) y'
  have hy_s : y_s = ⟨j, y'⟩ := sigmaSSetIncl_app_apply Y j (op ⦋n⦌) y'
  have hpp_s : projPair X (sigmaSSet Y) x' y_s = (x', ⟨j, y'⟩) :=
    Prod.ext (projPair_fst X (sigmaSSet Y) x' y_s)
      ((projPair_snd X (sigmaSSet Y) x' y_s).trans hy_s)
  have hpp_j : projPair X (Y j) x' y' = (x', y') :=
    Prod.ext (projPair_fst X (Y j) x' y') (projPair_snd X (Y j) x' y')
  have hinj : Function.Injective ((prodSigmaIso X Y).hom.app (op ⦋n⦌)) :=
    Function.LeftInverse.injective (g := (prodSigmaIso X Y).inv.app (op ⦋n⦌)) fun w ↦
      congrArg (fun k : (X ⊗ sigmaSSet Y) ⟶ (X ⊗ sigmaSSet Y) ↦ k.app (op ⦋n⦌) w)
        (prodSigmaIso X Y).hom_inv_id
  have hpt : (⟨j, z⟩ : (sigmaSSet (fun k ↦ X ⊗ Y k)) _⦋n⦌) =
      (prodSigmaIso X Y).hom.app (op ⦋n⦌) (projPair X (sigmaSSet Y) x' y_s) := by
    rw [hpp_s]; exact congrArg (Sigma.mk j) hz
  have hp'_eq : p'.prob x ((sigmaSSetIncl (fun k ↦ X ⊗ Y k) j).app (op ⦋n⦌) z) =
      (sDistProjBundleEquiv X (sigmaSSet Y) p).prob x (projPair X (sigmaSSet Y) x' y_s) := by
    rw [sDistBundle.prob_def, sDistBundle.prob_def, sigmaSSetIncl_app_apply, hpt]
    change (((pushforwardBundle (prodSigmaIso X Y).hom (prodSigmaIso_hom_sigmaProjBundle X Y)
        (sDistProjBundleEquiv X (sigmaSSet Y) p)).val.app (op ⦋n⦌) x).weights _) = _
    rw [coe_pushforwardBundle, pushforwardOut_app, StdSimplex.weights_map_apply_of_injective hinj]
  have hp'_mk : p'.prob x ⟨j, z⟩ =
      (sDistProjBundleEquiv X (sigmaSSet Y) p).prob x (projPair X (sigmaSSet Y) x' y_s) := by
    rw [← sigmaSSetIncl_app_apply (fun k ↦ X ⊗ Y k) j (op ⦋n⦌) z]; exact hp'_eq
  by_cases hxx : x' = x
  · subst hxx
    rw [hp'_mk, sDistProjBundleEquiv_prob_self, hz, ← hpp_j, sDistProjBundleEquiv_prob_self,
      sDistSigmaComponentRestrict_prob, hy_s]
  · have hlhs0 : p'.prob x ⟨j, z⟩ = 0 := by
      rw [hp'_mk]; by_contra hne; rw [sDistBundle.prob_def] at hne
      have hxapp := (sDistProjBundleEquiv X (sigmaSSet Y) p).app_eq_of_weights_ne_zero hne
      rw [projBundle_app_apply, hpp_s] at hxapp
      exact hxx hxapp
    have hrhs0 : (sDistProjBundleEquiv X (Y j)
        (sDistSigmaComponentRestrict Y hX p j h)).prob x z = 0 := by
      by_contra hne; rw [sDistBundle.prob_def] at hne
      have hxapp := (sDistProjBundleEquiv X (Y j) _).app_eq_of_weights_ne_zero hne
      rw [projBundle_app_apply] at hxapp
      exact hxx hxapp
    rw [hlhs0, zero_div, hrhs0]

theorem sDistSigmaEquiv_comp_val_eq_some_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) (j : ι) (q : sDist X (Y j)) :
    ((sDistSigmaEquiv Y hX p).comp j).val = some q ↔
      ∃ h : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0,
        q = sDistSigmaComponentRestrict Y hX p j h := by
  constructor
  · intro hq
    have hne : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0 := by
      rw [← sDistSigmaEquiv_comp_weight Y hX p j, PointedConvex.weight_ne_zero_iff, hq]; rfl
    exact ⟨hne, Option.some.inj (hq.symm.trans (sDistSigmaEquiv_comp_val_eq_some Y hX p j hne))⟩
  · rintro ⟨h, rfl⟩; exact sDistSigmaEquiv_comp_val_eq_some Y hX p j h

@[simp, grind =]
theorem sDistSigmaEquiv_comp_get_prob {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) (j : ι)
    (h : ((sDistSigmaEquiv Y hX p).comp j).weight ≠ 0)
    {n : ℕ} (x : X _⦋n⦌) (y : (Y j) _⦋n⦌) :
    (((sDistSigmaEquiv Y hX p).comp j).get h).prob x y =
      p.prob x ⟨j, y⟩ / ((sDistSigmaEquiv Y hX p).comp j).weight := by
  have hne : sDistSummandLambda hX p (SSet.Subcomplex.range (sigmaSSetIncl Y j)) ≠ 0 := by
    simpa using h
  have hget : ((sDistSigmaEquiv Y hX p).comp j).get h =
      sDistSigmaComponentRestrict Y hX p j hne := by
    apply Option.some.inj
    rw [← PointedConvex.val_eq_some_get _ h, sDistSigmaEquiv_comp_val_eq_some Y hX p j hne]
  rw [hget, sDistSigmaComponentRestrict_prob, sDistSigmaEquiv_comp_weight]

private lemma pointedConvex_map_map {A B C : Type*}
    [ConvexSpace ℝ A] [ConvexSpace ℝ B] [ConvexSpace ℝ C]
    (g : ConvexSpace.AffineMap ℝ B C) (f : ConvexSpace.AffineMap ℝ A B) (x : PointedConvex A) :
    PointedConvex.map g (PointedConvex.map f x) = PointedConvex.map (g.comp f) x := by
  rw [PointedConvex.map_comp]; rfl

/-- Compatibility between `sDistSigmaEquiv` and `sDistBundleSigmaEquiv` via
`sDistProjBundleEquiv` and `prodSigmaIso` (`cor:ConneDecomXY` and lines 1728–1732). -/
theorem sDistSigmaEquiv_projBundle {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : SSet.{0}} (Y : ι → SSet.{0}) (hX : IsConnectedSSet X)
    (p : sDist X (sigmaSSet Y)) :
    sDistBundleSigmaEquiv hX (sigmaProjBundle X Y)
        (pushforwardBundle (prodSigmaIso X Y).hom (prodSigmaIso_hom_sigmaProjBundle X Y)
          (sDistProjBundleEquiv X (sigmaSSet Y) p)) =
      ConvexJoin.map
        (fun j ↦ pushforwardBundle (𝟙 _)
          (by rw [Category.id_comp]; exact sigmaSSetIncl_comp_sigmaProjBundle X Y j))
        (ConvexJoin.map (fun j ↦ (sDistProjBundleEquiv X (Y j)).toAffineMap)
          (sDistSigmaEquiv Y hX p)) := by
  rw [sDistSigmaEquiv, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply, ConvexEquiv.trans_apply]
  apply ConvexJoin.ext; funext j
  simp only [ConvexJoin.comp_map_apply, ConvexJoin.comp_congr_apply]
  rw [pointedConvex_map_map, pointedConvex_map_map]
  suffices hId :
      ((pushforwardBundle (𝟙 (X ⊗ Y j))
          (by rw [Category.id_comp]; exact sigmaSSetIncl_comp_sigmaProjBundle X Y j)).comp
        (sDistProjBundleEquiv X (Y j)).toAffineMap).comp
        ((pushforwardBundleEqEquiv (sigmaSSetIncl_comp_sigmaProjBundle X Y j)).trans
          (sDistProjBundleEquiv X (Y j)).symm).toAffineMap =
        ConvexSpace.AffineMap.id (R := ℝ) _ by
    rw [hId, PointedConvex.map_id, ConvexSpace.AffineMap.id_apply]; rfl
  apply ConvexSpace.AffineMap.ext; funext q
  rw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexSpace.AffineMap.comp_apply,
    Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexEquiv.toAffineMap_apply,
    ConvexEquiv.trans_apply, ConvexEquiv.apply_symm_apply', ConvexSpace.AffineMap.id_apply]
  change pushforwardBundle (𝟙 (X ⊗ Y j)) _
    (pushforwardBundle (𝟙 (X ⊗ Y j)) _ q) = q
  apply sDistBundle.ext; intro n x
  rw [coe_pushforwardBundle, pushforwardOut_app, coe_pushforwardBundle, pushforwardOut_app]
  exact stdSimplex_map_comp_eq_self _ _ (fun _ ↦ rfl) _

end Papers.arxiv_2412_10963
