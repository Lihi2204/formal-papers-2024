module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.MonoidAndVertexUnion
public import Papers.arxiv_2412_10963.ConvexJoin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Summand Mass Invariance and Normalized Restrictions

Formalizes summands $F \subseteq E$ (`IsSummand`), face and degeneracy invariance of summand
probability mass (`summandMass_δ`, `summandMass_σ`), constancy over connected measurement spaces
(`summandMass_eq_of_isConnectedSSet`), the scalar $\lambda(p, F) \in [0, 1]$
(`bundleSummandLambda`, `sDistSummandLambda`), normalized restriction $p|_F$
(`bundleSummandRestrict`, `sDistSummandRestrict`), and compatibility under `sDistProjBundleEquiv`
from Section 3.2 of `arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.IsSummand`, `Papers.arxiv_2412_10963.isSummand_sigmaSSetIncl`:
  summand subcomplexes and disjoint-union summands.
- `Papers.arxiv_2412_10963.summandMass`, `Papers.arxiv_2412_10963.bundleSummandLambda`,
  `Papers.arxiv_2412_10963.bundleSummandRestrict`: bundle summand mass and normalized restriction.
- `Papers.arxiv_2412_10963.outSummandMass`, `Papers.arxiv_2412_10963.sDistSummandLambda`,
  `Papers.arxiv_2412_10963.sDistSummandRestrict`,
  `Papers.arxiv_2412_10963.sDistProjBundleEquiv_sDistSummandRestrict`: outcome summand mass,
  normalized restriction, and projection-bundle compatibility.

## Source correspondence

- Section 3.2 of `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Convexity

/-! ### 1. Summands and Invariance of Summand Mass -/

/-- A subcomplex $F \subseteq E$ is a summand of $E$ if there exists a complementary subcomplex
$F' \subseteq E$ such that $E = F \sqcup F'$, expressed as `IsCompl F F'`. -/
def IsSummand {E : SSet.{0}} (F : E.Subcomplex) : Prop :=
  ∃ F' : E.Subcomplex, IsCompl F F'

theorem isSummand_def {E : SSet.{0}} (F : E.Subcomplex) :
    IsSummand F = ∃ F' : E.Subcomplex, IsCompl F F' := by rfl

@[simp, grind =]
theorem isSummand_iff {E : SSet.{0}} (F : E.Subcomplex) :
    IsSummand F ↔ ∃ F' : E.Subcomplex, IsCompl F F' := by rfl

theorem isSummand_top (E : SSet.{0}) : IsSummand (⊤ : E.Subcomplex) := ⟨⊥, isCompl_top_bot⟩

theorem isSummand_bot (E : SSet.{0}) : IsSummand (⊥ : E.Subcomplex) := ⟨⊤, isCompl_bot_top⟩

/-- A summand $F \subseteq E$ is closed under both forward images and preimages along all
simplicial structure maps of $E$. -/
theorem IsSummand.mem_map_iff {E : SSet.{0}} {F : E.Subcomplex} (hF : IsSummand F)
    {m₁ m₂ : SimplexCategoryᵒᵖ} (g : m₁ ⟶ m₂) (y : E.obj m₁) :
    E.map g y ∈ F.obj m₂ ↔ y ∈ F.obj m₁ := by
  rcases hF with ⟨F', hcomp⟩
  refine ⟨fun hy ↦ ?_, fun hy ↦ F.map g hy⟩
  have htop : y ∈ (F ⊔ F').obj m₁ := by rw [hcomp.codisjoint.eq_top]; trivial
  rcases htop with hyF | hyF'
  · exact hyF
  · have hbot : E.map g y ∈ (F ⊓ F').obj m₂ := ⟨hy, F'.map g hyF'⟩
    rw [hcomp.disjoint.eq_bot] at hbot
    exact False.elim hbot

theorem IsSummand.mem_δ_iff {E : SSet.{0}} {F : E.Subcomplex} (hF : IsSummand F)
    {n : ℕ} (i : Fin (n + 2)) (y : E _⦋n + 1⦌) :
    E.δ i y ∈ F.obj (op ⦋n⦌) ↔ y ∈ F.obj (op ⦋n + 1⦌) :=
  hF.mem_map_iff (SimplexCategory.δ i).op y

theorem IsSummand.mem_σ_iff {E : SSet.{0}} {F : E.Subcomplex} (hF : IsSummand F)
    {n : ℕ} (i : Fin (n + 1)) (y : E _⦋n⦌) :
    E.σ i y ∈ F.obj (op ⦋n + 1⦌) ↔ y ∈ F.obj (op ⦋n⦌) :=
  hF.mem_map_iff (SimplexCategory.σ i).op y

/-- The preimage of a summand along any morphism of simplicial sets is a summand. -/
theorem IsSummand.preimage {E Y : SSet.{0}} {Z : Y.Subcomplex} (hZ : IsSummand Z) (g : E ⟶ Y) :
    IsSummand (Z.preimage g) := by
  rcases hZ with ⟨Z', hcomp⟩
  refine ⟨Z'.preimage g, IsCompl.of_eq ?_ ?_⟩
  · rw [← SSet.Subcomplex.preimage_min, hcomp.inf_eq_bot]; ext; simp
  · rw [← SSet.Subcomplex.preimage_max, hcomp.sup_eq_top]; ext; simp

theorem mem_range_sigmaSSetIncl_iff {ι : Type} (Y : ι → SSet.{0}) (j : ι)
    {m : SimplexCategoryᵒᵖ} (z : (sigmaSSet Y).obj m) :
    z ∈ (SSet.Subcomplex.range (sigmaSSetIncl Y j)).obj m ↔ z.1 = j := by
  simp only [Subfunctor.range_obj, Set.mem_range, sigmaSSetIncl_app_apply]
  exact ⟨fun ⟨_, hy⟩ ↦ (congrArg Sigma.fst hy).symm,
    fun h ↦ by rcases z with ⟨i, y⟩; cases h; exact ⟨y, rfl⟩⟩

/-- Each component `Subcomplex.range (sigmaSSetIncl Y j)` of an indexed disjoint union
`sigmaSSet Y` is a summand of `sigmaSSet Y`. -/
theorem isSummand_sigmaSSetIncl {ι : Type} (Y : ι → SSet.{0}) (j : ι) :
    IsSummand (SSet.Subcomplex.range (sigmaSSetIncl Y j)) := by
  let F' : (sigmaSSet Y).Subcomplex := { obj := fun _ ↦ {z | z.1 ≠ j}, map := fun _ _ h ↦ h }
  refine ⟨F', IsCompl.of_eq ?_ ?_⟩
  · ext m z
    simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_range_sigmaSSetIncl_iff,
      Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h hne ↦ hne h
  · ext m z
    simp only [Subfunctor.max_obj, Set.mem_union, mem_range_sigmaSSetIncl_iff,
      Subfunctor.top_obj, Set.mem_univ, iff_true]
    exact em (z.1 = j)

/-- Every canonical inclusion `sigmaSSetIncl Y j : Y j ⟶ sigmaSSet Y` is a monomorphism. -/
instance instMonoSigmaSSetIncl {ι : Type} (Y : ι → SSet.{0}) (j : ι) :
    Mono (sigmaSSetIncl Y j) where
  right_cancellation {Z} f g h := by
    apply SSet.hom_ext; intro m
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    have hz := congrArg (fun k : Z ⟶ sigmaSSet Y ↦ k.app m z) h
    change (sigmaSSetIncl Y j).app m (f.app m z) = (sigmaSSetIncl Y j).app m (g.app m z) at hz
    rw [sigmaSSetIncl_app_apply, sigmaSSetIncl_app_apply] at hz
    exact eq_of_heq (Sigma.mk.inj hz).2

/-! #### Summand Mass and Connectedness Invariance (`lem:pdx`, `lem:sum=sum`) -/

/-- The total probability mass $\sum_{y \in F_n} p_x(y)$ assigned by a bundle distribution
$p \in \mathrm{sDist}(f)$ to simplices in a subcomplex $F \subseteq E$ over $x \in X_n$. -/
noncomputable def summandMass {E X : SSet.{0}} {f : E ⟶ X}
    (p : sDistBundle f) (F : E.Subcomplex) {n : ℕ} (x : X _⦋n⦌) : ℝ :=
  (p.val.app (op ⦋n⦌) x).weights.sum
    (fun y r ↦ @ite ℝ (y ∈ F.obj (op ⦋n⦌)) (Classical.propDecidable _) r 0)

theorem summandMass_def {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) (F : E.Subcomplex)
    {n : ℕ} (x : X _⦋n⦌) [DecidablePred (· ∈ F.obj (op ⦋n⦌))] :
    summandMass p F x =
      (p.val.app (op ⦋n⦌) x).weights.sum (fun y r ↦ if y ∈ F.obj (op ⦋n⦌) then r else 0) := by
  rw [summandMass]
  refine Finsupp.sum_congr fun y _ ↦ ?_
  by_cases hy : y ∈ F.obj (op ⦋n⦌) <;> simp [hy]

theorem summandMass_nonneg {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) (F : E.Subcomplex)
    {n : ℕ} (x : X _⦋n⦌) : 0 ≤ summandMass p F x := by
  classical
  rw [summandMass_def]
  exact Finsupp.sum_nonneg fun y _ ↦ by
    by_cases hy : y ∈ F.obj (op ⦋n⦌) <;> simp [hy, (p.val.app (op ⦋n⦌) x).weights_nonneg y]

theorem summandMass_le_one {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f) (F : E.Subcomplex)
    {n : ℕ} (x : X _⦋n⦌) : summandMass p F x ≤ 1 := by
  classical
  rw [summandMass_def, ← (p.val.app (op ⦋n⦌) x).total]
  exact Finset.sum_le_sum fun y _ ↦ by
    by_cases hy : y ∈ F.obj (op ⦋n⦌) <;> simp [hy, (p.val.app (op ⦋n⦌) x).weights_nonneg y]

lemma ite_congr_prop {P Q : Prop} [Decidable P] [Decidable Q] (r : ℝ) (h : P ↔ Q) :
    (if P then r else 0) = (if Q then r else 0) := by
  by_cases hp : P
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hp).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn (h.1 hp)).elim)]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ (hp hn).elim),
      ite_eq_right_iff.mpr (fun hn ↦ (hp (h.2 hn)).elim)]

@[simp]
theorem summandMass_top {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f)
    {n : ℕ} (x : X _⦋n⦌) : summandMass p ⊤ x = 1 := by
  classical
  rw [summandMass_def]
  simp [(p.val.app (op ⦋n⦌) x).total]

@[simp]
theorem summandMass_bot {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f)
    {n : ℕ} (x : X _⦋n⦌) : summandMass p ⊥ x = 0 := by
  classical
  rw [summandMass_def]
  simp

/-- Invariance of summand mass under arbitrary simplicial operators (`lem:pdx`). -/
theorem summandMass_map {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f)
    {F : E.Subcomplex} (hF : IsSummand F) {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    summandMass p F (X.map θ.op x) = summandMass p F x := by
  classical
  rw [summandMass_def, summandMass_def, p.val.app_map θ.op x, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ r₁ r₂ ↦ by split_ifs <;> ring)]
  exact Finsupp.sum_congr fun y _ ↦ ite_congr_prop _ (hF.mem_map_iff θ.op y)

/-- Face invariance of summand mass (`lem:pdx`, part 1):
$\sum_{y \in F_{n-1}} p_{d_i(x)}(y) = \sum_{y \in F_n} p_x(y)$. -/
theorem summandMass_δ {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f)
    {F : E.Subcomplex} (hF : IsSummand F) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    summandMass p F (X.δ i x) = summandMass p F x :=
  summandMass_map p hF (SimplexCategory.δ i) x

/-- Degeneracy invariance of summand mass (`lem:pdx`, part 2):
$\sum_{y \in F_{n+1}} p_{s_i(x)}(y) = \sum_{y \in F_n} p_x(y)$. -/
theorem summandMass_σ {E X : SSet.{0}} {f : E ⟶ X} (p : sDistBundle f)
    {F : E.Subcomplex} (hF : IsSummand F) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    summandMass p F (X.σ i x) = summandMass p F x :=
  summandMass_map p hF (SimplexCategory.σ i) x

/-- Constancy of summand mass over a connected measurement space (`lem:sum=sum`): when $X$ is
connected and $F$ is a summand of $E$, $\sum_{y \in F_n} p_x(y) = \sum_{y \in F_k} p_{x'}(y)$
for all $x \in X_n$ and $x' \in X_k$. -/
theorem summandMass_eq_of_isConnectedSSet {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) {F : E.Subcomplex} (hF : IsSummand F)
    {n k : ℕ} (x : X _⦋n⦌) (x' : X _⦋k⦌) :
    summandMass p F x = summandMass p F x' := by
  have hconn : X.IsConnected := (isConnectedSSet_iff_isConnected X).1 hX
  let φ : SSet.π₀ X → ℝ := SSet.π₀.lift (fun u : X _⦋0⦌ ↦ summandMass p F u)
    (fun u v e ↦ calc
      summandMass p F u = summandMass p F (X.δ 1 e.edge) := congrArg (summandMass p F) e.src_eq.symm
      _ = summandMass p F e.edge := summandMass_δ p hF 1 e.edge
      _ = summandMass p F (X.δ 0 e.edge) := (summandMass_δ p hF 0 e.edge).symm
      _ = summandMass p F v := congrArg (summandMass p F) e.tgt_eq)
  let u : X _⦋0⦌ := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op x
  let v : X _⦋0⦌ := X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ 0).op x'
  calc
    summandMass p F x = summandMass p F u := (summandMass_map p hF _ x).symm
    _ = φ (SSet.π₀.mk u) := rfl
    _ = φ (SSet.π₀.mk v) := congrArg φ (Subsingleton.elim _ _)
    _ = summandMass p F v := rfl
    _ = summandMass p F x' := summandMass_map p hF _ x'

lemma sum_ite_weights_iConvexComb {S E : Type*}
    (w : StdSimplex ℝ S) (h : S → StdSimplex ℝ E) (P : E → Prop) [DecidablePred P] :
    (iConvexComb w h).weights.sum (fun y r ↦ if P y then r else 0) =
      w.weights.sum (fun s c ↦ c * (h s).weights.sum (fun y r ↦ if P y then r else 0)) := by
  classical
  have hwt : ∀ y : E, (iConvexComb w h).weights y =
      ∑ s ∈ w.weights.support, w.weights s * (h s).weights y := fun y ↦ by
    rw [iConvexComb, StdSimplex.weights_sConvexComb, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun d ↦ zero_smul ℝ d.weights)
        (fun d r₁ r₂ ↦ add_smul r₁ r₂ d.weights),
      Finsupp.sum_apply, Finsupp.sum]
    simp [smul_eq_mul]
  let K : Finset E := w.weights.support.biUnion (fun s ↦ (h s).weights.support)
  have hsupp : (iConvexComb w h).weights.support ⊆ K := by
    intro y hy; rw [Finsupp.mem_support_iff, hwt y] at hy; by_contra hnot; apply hy
    exact Finset.sum_eq_zero fun s hs ↦ by
      have hs0 : (h s).weights y = 0 := by
        by_contra hne; exact hnot (Finset.mem_biUnion.2 ⟨s, hs, Finsupp.mem_support_iff.2 hne⟩)
      simp [hs0]
  rw [Finsupp.sum, Finset.sum_subset hsupp (fun y _ hy ↦ by
    simp [Finsupp.notMem_support_iff.1 hy])]
  simp_rw [hwt]
  have hite : ∀ y : E, (if P y then ∑ s ∈ w.weights.support, w.weights s * (h s).weights y else 0) =
      ∑ s ∈ w.weights.support, if P y then w.weights s * (h s).weights y else 0 := fun y ↦ by
    by_cases hy : P y <;> simp [hy]
  simp_rw [hite]
  rw [Finset.sum_comm, Finsupp.sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finsupp.sum, Finset.mul_sum]
  calc
    ∑ y ∈ K, (if P y then w.weights s * (h s).weights y else 0)
        = ∑ y ∈ K, w.weights s * (if P y then (h s).weights y else 0) :=
          Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    _ = ∑ y ∈ (h s).weights.support, w.weights s * (if P y then (h s).weights y else 0) :=
          (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun t ↦ (h t).weights.support) hs)
            (fun y _ hy ↦ by simp [Finsupp.notMem_support_iff.1 hy])).symm

theorem summandMass_sConvexComb {E X : SSet.{0}} {f : E ⟶ X}
    (w : StdSimplex ℝ (sDistBundle f)) (F : E.Subcomplex) {n : ℕ} (x : X _⦋n⦌) :
    summandMass (ConvexSpace.sConvexComb w) F x =
      w.weights.sum (fun p r ↦ r * summandMass p F x) := by
  classical
  rw [summandMass_def, sDistBundle.coe_sConvexComb, sDist.iConvexComb_app,
    sum_ite_weights_iConvexComb]
  exact Finsupp.sum_congr fun p _ ↦ by rw [summandMass_def]

/-! #### Scalar $\lambda(p, F)$ and Normalized Restriction $p|_F$ (`def:lambdpF`) -/

/-- The constant summand mass $\lambda(p, F) \in [0, 1]$ attached to a bundle distribution
$p \in \mathrm{sDist}(f)$ over a connected measurement space $X$ and a subcomplex $F \subseteq E$
(`def:lambdpF`). -/
noncomputable def bundleSummandLambda {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex) : ℝ :=
  summandMass p F (Classical.choice ((isConnectedSSet_iff X).1 hX).1)

theorem bundleSummandLambda_eq_summandMass {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) {F : E.Subcomplex} (hF : IsSummand F)
    {n : ℕ} (x : X _⦋n⦌) :
    bundleSummandLambda hX p F = summandMass p F x :=
  summandMass_eq_of_isConnectedSSet hX p hF _ x

theorem bundleSummandLambda_nonneg {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex) :
    0 ≤ bundleSummandLambda hX p F :=
  summandMass_nonneg p F _

theorem bundleSummandLambda_le_one {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex) :
    bundleSummandLambda hX p F ≤ 1 :=
  summandMass_le_one p F _

theorem bundleSummandLambda_mem_Icc {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex) :
    bundleSummandLambda hX p F ∈ Set.Icc 0 1 :=
  ⟨bundleSummandLambda_nonneg hX p F, bundleSummandLambda_le_one hX p F⟩

theorem bundleSummandLambda_pos_iff {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex) :
    0 < bundleSummandLambda hX p F ↔ bundleSummandLambda hX p F ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (bundleSummandLambda_nonneg hX p F) (Ne.symm h)⟩

theorem bundleSummandLambda_sConvexComb {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (w : StdSimplex ℝ (sDistBundle f)) (F : E.Subcomplex) :
    bundleSummandLambda hX (ConvexSpace.sConvexComb w) F =
      w.weights.sum (fun p r ↦ r * bundleSummandLambda hX p F) :=
  summandMass_sConvexComb w F _

private noncomputable def comapSubcomplex {E : SSet.{0}} (F : E.Subcomplex)
    (m : SimplexCategoryᵒᵖ) (w : E.obj m →₀ ℝ) : F.obj m →₀ ℝ :=
  w.comapDomain Subtype.val Subtype.coe_injective.injOn

private lemma comapSubcomplex_apply {E : SSet.{0}} (F : E.Subcomplex)
    (m : SimplexCategoryᵒᵖ) (w : E.obj m →₀ ℝ) (y : F.obj m) :
    comapSubcomplex F m w y = w y.1 :=
  Finsupp.comapDomain_apply _ _ _ y

private lemma sum_comapSubcomplex {E : SSet.{0}} (F : E.Subcomplex)
    (m : SimplexCategoryᵒᵖ) (w : E.obj m →₀ ℝ) :
    (comapSubcomplex F m w).sum (fun _ r ↦ r) =
      w.sum (fun y r ↦ @ite ℝ (y ∈ F.obj m) (Classical.propDecidable _) r 0) := by
  classical
  have hrhs : w.sum (fun y r ↦ @ite ℝ (y ∈ F.obj m) (Classical.propDecidable _) r 0) =
      ∑ y ∈ w.support.filter (fun y ↦ y ∈ F.obj m), w y := by rw [Finsupp.sum, Finset.sum_filter]
  rw [hrhs, Finsupp.sum]
  refine Finset.sum_nbij Subtype.val
    (fun y hy ↦ Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2
      (by rwa [Finsupp.mem_support_iff, comapSubcomplex_apply] at hy), y.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.1 hy).2⟩, Finsupp.mem_support_iff.2 (by
      rw [comapSubcomplex_apply]; exact Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hy).1),
      rfl⟩)
    (fun y _ ↦ comapSubcomplex_apply F m w y)

private lemma comapSubcomplex_mapDomain {E : SSet.{0}} {F : E.Subcomplex} (hF : IsSummand F)
    {m₁ m₂ : SimplexCategoryᵒᵖ} (g : m₁ ⟶ m₂) (w : E.obj m₁ →₀ ℝ) :
    comapSubcomplex F m₂ (w.mapDomain (E.map g)) =
      (comapSubcomplex F m₁ w).mapDomain ((F : SSet.{0}).map g) := by
  classical
  ext y
  rw [comapSubcomplex_apply, Finsupp.mapDomain, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_apply, Finsupp.sum, Finsupp.sum]
  simp only [Finsupp.single_apply]
  have hfilter : ∑ z ∈ w.support, (if E.map g z = y.1 then w z else 0) =
      ∑ z ∈ w.support.filter (fun z ↦ z ∈ F.obj m₁), (if E.map g z = y.1 then w z else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not w.support (fun z ↦ z ∈ F.obj m₁)]
    have h0 : ∑ z ∈ w.support.filter (fun z ↦ ¬ z ∈ F.obj m₁),
        (if E.map g z = y.1 then w z else 0) = 0 := Finset.sum_eq_zero fun z hz ↦ by
      have hne : E.map g z ≠ y.1 := fun heq ↦
        (Finset.mem_filter.1 hz).2 ((hF.mem_map_iff g z).1 (heq ▸ y.2))
      simp [hne]
    rw [h0, add_zero]
  rw [hfilter]; symm
  refine Finset.sum_nbij Subtype.val
    (fun z hz ↦ Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2
      (by rwa [Finsupp.mem_support_iff, comapSubcomplex_apply] at hz), z.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.1 hz).2⟩, Finsupp.mem_support_iff.2 (by
      rw [comapSubcomplex_apply]; exact Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hz).1),
      rfl⟩)
    (fun z _ ↦ by
      rw [comapSubcomplex_apply]
      change (if (⟨E.map g z.1, F.map g z.2⟩ : F.obj m₂) = y then w z.1 else 0) =
        if E.map g z.1 = y.1 then w z.1 else 0
      simp only [Subtype.ext_iff])

private noncomputable def comapSubcomplexSDist {X E : SSet.{0}} (p : sDist X E)
    (F : E.Subcomplex) (hF : IsSummand F) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam_ne : lam ≠ 0)
    (hmass : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m),
      (p.app m x).weights.sum (fun y r ↦ @ite ℝ (y ∈ F.obj m) (Classical.propDecidable _) r 0) =
        lam) : sDist X F where
  app m := ↾fun x ↦
    { weights := lam⁻¹ • comapSubcomplex F m (p.app m x).weights
      nonneg := fun y ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [comapSubcomplex_apply]
        exact mul_nonneg (inv_nonneg.2 hlam0) ((p.app m x).weights_nonneg y.1)
      total := by
        rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
        have hmul : (comapSubcomplex F m (p.app m x).weights).sum (fun _ r ↦ lam⁻¹ • r) =
            lam⁻¹ * (comapSubcomplex F m (p.app m x).weights).sum (fun _ r ↦ r) := by
          simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]
        change (comapSubcomplex F m (p.app m x).weights).sum (fun _ r ↦ lam⁻¹ • r) = 1
        rw [hmul, sum_comapSubcomplex, hmass m x, inv_mul_cancel₀ hlam_ne] }
  naturality m₁ m₂ g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    ext y
    change lam⁻¹ * comapSubcomplex F m₂ (p.app m₂ (X.map g x)).weights y =
      (lam⁻¹ • comapSubcomplex F m₁ (p.app m₁ x).weights).mapDomain ((F : SSet.{0}).map g) y
    rw [Finsupp.mapDomain_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      p.app_map g x, StdSimplex.weights_map, comapSubcomplex_mapDomain hF g]

/-- Normalized restriction $p|_F \in \mathrm{sDist}(f|_F)$ of a bundle distribution
$p \in \mathrm{sDist}(f)$ to a summand $F \subseteq E$ when $\lambda(p, F) \ne 0$
(`def:lambdpF`). -/
noncomputable def bundleSummandRestrict {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex)
    (hF : IsSummand F) (hpos : bundleSummandLambda hX p F ≠ 0) :
    sDistBundle (F.ι ≫ f) :=
  ⟨comapSubcomplexSDist p.val F hF (bundleSummandLambda hX p F)
      (bundleSummandLambda_nonneg hX p F) hpos (fun m x ↦ by
        induction m using Opposite.rec with
        | op m =>
          induction m using SimplexCategory.rec with
          | _ n => exact (bundleSummandLambda_eq_summandMass hX p hF x).symm),
   by
     rw [mem_sDistBundle_iff]; intro n x y hy
     change (bundleSummandLambda hX p F)⁻¹ *
       comapSubcomplex F (op ⦋n⦌) (p.val.app (op ⦋n⦌) x).weights y ≠ 0 at hy
     rw [comapSubcomplex_apply] at hy
     exact p.app_eq_of_weights_ne_zero (right_ne_zero_of_mul hy)⟩

@[simp, grind =]
theorem bundleSummandRestrict_prob {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex)
    (hF : IsSummand F) (hpos : bundleSummandLambda hX p F ≠ 0)
    {n : ℕ} (x : X _⦋n⦌) (y : (F : SSet.{0}) _⦋n⦌) :
    (bundleSummandRestrict hX p F hF hpos).prob x y =
      p.prob x y.1 / bundleSummandLambda hX p F := by
  rw [sDistBundle.prob_def, sDistBundle.prob_def]
  change (bundleSummandLambda hX p F)⁻¹ *
      comapSubcomplex F (op ⦋n⦌) (p.val.app (op ⦋n⦌) x).weights y = _
  rw [comapSubcomplex_apply, div_eq_inv_mul]

theorem bundleSummandRestrict_app_weights {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex)
    (hF : IsSummand F) (hpos : bundleSummandLambda hX p F ≠ 0)
    (m : SimplexCategoryᵒᵖ) (x : X.obj m) (y : F.obj m) :
    ((bundleSummandRestrict hX p F hF hpos).val.app m x).weights y =
      (p.val.app m x).weights y.1 / bundleSummandLambda hX p F := by
  change (bundleSummandLambda hX p F)⁻¹ * comapSubcomplex F m (p.val.app m x).weights y = _
  rw [comapSubcomplex_apply, div_eq_inv_mul]

theorem pushforwardBundle_bundleSummandRestrict_prob {E X : SSet.{0}} {f : E ⟶ X}
    (hX : IsConnectedSSet X) (p : sDistBundle f) (F : E.Subcomplex)
    (hF : IsSummand F) (hpos : bundleSummandLambda hX p F ≠ 0)
    {n : ℕ} (x : X _⦋n⦌) (y : E _⦋n⦌) [Decidable (y ∈ F.obj (op ⦋n⦌))] :
    (pushforwardBundle F.ι rfl (bundleSummandRestrict hX p F hF hpos)).prob x y =
      if y ∈ F.obj (op ⦋n⦌) then p.prob x y / bundleSummandLambda hX p F else 0 := by
  rw [sDistBundle.prob_def, coe_pushforwardBundle, pushforwardOut_app]
  by_cases hy : y ∈ F.obj (op ⦋n⦌)
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim)]
    calc
      (((bundleSummandRestrict hX p F hF hpos).val.app (op ⦋n⦌) x).map
          (Subtype.val : F.obj (op ⦋n⦌) → E _⦋n⦌)).weights (⟨y, hy⟩ : F.obj (op ⦋n⦌)).1
          = ((bundleSummandRestrict hX p F hF hpos).val.app (op ⦋n⦌) x).weights ⟨y, hy⟩ :=
          StdSimplex.weights_map_apply_of_injective Subtype.coe_injective _ _
      _ = p.prob x y / bundleSummandLambda hX p F := by
          rw [← sDistBundle.prob_def, bundleSummandRestrict_prob]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]
    exact (StdSimplex.mem_range_map_iff (Subtype.val : F.obj (op ⦋n⦌) → E _⦋n⦌) _).1
      ⟨_, rfl⟩ y (fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2))

/-! #### Outcome Summands for `sDist X Y` and Compatibility (`def:lambdaXY`) -/

/-- The total probability mass $\sum_{y \in Z_n} p_x(y)$ assigned by a simplicial distribution
$p \in \mathrm{sDist}(X, Y)$ to simplices in a subcomplex $Z \subseteq Y$ over $x \in X_n$. -/
noncomputable def outSummandMass {X Y : SSet.{0}} (p : sDist X Y)
    (Z : Y.Subcomplex) {n : ℕ} (x : X _⦋n⦌) : ℝ :=
  (p.app (op ⦋n⦌) x).weights.sum
    (fun y r ↦ @ite ℝ (y ∈ Z.obj (op ⦋n⦌)) (Classical.propDecidable _) r 0)

theorem outSummandMass_def {X Y : SSet.{0}} (p : sDist X Y) (Z : Y.Subcomplex)
    {n : ℕ} (x : X _⦋n⦌) [DecidablePred (· ∈ Z.obj (op ⦋n⦌))] :
    outSummandMass p Z x =
      (p.app (op ⦋n⦌) x).weights.sum (fun y r ↦ if y ∈ Z.obj (op ⦋n⦌) then r else 0) := by
  rw [outSummandMass]
  refine Finsupp.sum_congr fun y _ ↦ ?_
  by_cases hy : y ∈ Z.obj (op ⦋n⦌) <;> simp [hy]

/-- Compatibility of `outSummandMass` with the projection-bundle embedding
`sDistProjBundleEquiv`: $\sum_{y \in Z_n} p_x(y) = \sum_{e \in (X \times Z)_n} p'_x(e)$. -/
theorem outSummandMass_eq_summandMass_projBundle {X Y : SSet.{0}} (p : sDist X Y)
    (Z : Y.Subcomplex) {n : ℕ} (x : X _⦋n⦌) :
    outSummandMass p Z x =
      summandMass (sDistProjBundleEquiv X Y p) (Z.preimage (snd X Y)) x := by
  classical
  rw [outSummandMass_def, summandMass_def, sDistProjBundleEquiv_val_app, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ r₁ r₂ ↦ by split_ifs <;> ring)]
  refine Finsupp.sum_congr fun y _ ↦ ite_congr_prop _ ?_
  change _ ↔ (snd X Y).app (op ⦋n⦌) (projPair X Y x y) ∈ Z.obj (op ⦋n⦌)
  rw [projPair_snd]

theorem outSummandMass_nonneg {X Y : SSet.{0}} (p : sDist X Y) (Z : Y.Subcomplex)
    {n : ℕ} (x : X _⦋n⦌) : 0 ≤ outSummandMass p Z x := by
  rw [outSummandMass_eq_summandMass_projBundle]; exact summandMass_nonneg _ _ x

theorem outSummandMass_le_one {X Y : SSet.{0}} (p : sDist X Y) (Z : Y.Subcomplex)
    {n : ℕ} (x : X _⦋n⦌) : outSummandMass p Z x ≤ 1 := by
  rw [outSummandMass_eq_summandMass_projBundle]; exact summandMass_le_one _ _ x

@[simp]
theorem outSummandMass_top {X Y : SSet.{0}} (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) :
    outSummandMass p ⊤ x = 1 := by
  rw [outSummandMass_eq_summandMass_projBundle,
    show (⊤ : Y.Subcomplex).preimage (snd X Y) = ⊤ by ext; simp, summandMass_top]

@[simp]
theorem outSummandMass_bot {X Y : SSet.{0}} (p : sDist X Y) {n : ℕ} (x : X _⦋n⦌) :
    outSummandMass p ⊥ x = 0 := by
  rw [outSummandMass_eq_summandMass_projBundle,
    show (⊥ : Y.Subcomplex).preimage (snd X Y) = ⊥ by ext; rfl, summandMass_bot]

theorem outSummandMass_map {X Y : SSet.{0}} (p : sDist X Y)
    {Z : Y.Subcomplex} (hZ : IsSummand Z) {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    outSummandMass p Z (X.map θ.op x) = outSummandMass p Z x := by
  rw [outSummandMass_eq_summandMass_projBundle, outSummandMass_eq_summandMass_projBundle]
  exact summandMass_map (sDistProjBundleEquiv X Y p) (hZ.preimage (snd X Y)) θ x

theorem outSummandMass_δ {X Y : SSet.{0}} (p : sDist X Y)
    {Z : Y.Subcomplex} (hZ : IsSummand Z) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    outSummandMass p Z (X.δ i x) = outSummandMass p Z x :=
  outSummandMass_map p hZ (SimplexCategory.δ i) x

theorem outSummandMass_σ {X Y : SSet.{0}} (p : sDist X Y)
    {Z : Y.Subcomplex} (hZ : IsSummand Z) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    outSummandMass p Z (X.σ i x) = outSummandMass p Z x :=
  outSummandMass_map p hZ (SimplexCategory.σ i) x

theorem outSummandMass_eq_of_isConnectedSSet {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) {Z : Y.Subcomplex} (hZ : IsSummand Z) {n k : ℕ}
    (x : X _⦋n⦌) (x' : X _⦋k⦌) :
    outSummandMass p Z x = outSummandMass p Z x' := by
  rw [outSummandMass_eq_summandMass_projBundle, outSummandMass_eq_summandMass_projBundle]
  exact summandMass_eq_of_isConnectedSSet hX _ (hZ.preimage (snd X Y)) x x'

/-- The constant outcome-summand mass $\lambda(p, Z) \in [0, 1]$ attached to a distribution
$p \in \mathrm{sDist}(X, Y)$ over a connected measurement space $X$ and a subcomplex
$Z \subseteq Y$ (`def:lambdaXY`). -/
noncomputable def sDistSummandLambda {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) : ℝ :=
  outSummandMass p Z (Classical.choice ((isConnectedSSet_iff X).1 hX).1)

theorem sDistSummandLambda_eq_outSummandMass {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) {Z : Y.Subcomplex} (hZ : IsSummand Z) {n : ℕ} (x : X _⦋n⦌) :
    sDistSummandLambda hX p Z = outSummandMass p Z x :=
  outSummandMass_eq_of_isConnectedSSet hX p hZ _ x

theorem sDistSummandLambda_eq_bundleSummandLambda {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) :
    sDistSummandLambda hX p Z =
      bundleSummandLambda hX (sDistProjBundleEquiv X Y p) (Z.preimage (snd X Y)) :=
  outSummandMass_eq_summandMass_projBundle p Z _

theorem sDistSummandLambda_nonneg {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) : 0 ≤ sDistSummandLambda hX p Z :=
  outSummandMass_nonneg p Z _

theorem sDistSummandLambda_le_one {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) : sDistSummandLambda hX p Z ≤ 1 :=
  outSummandMass_le_one p Z _

theorem sDistSummandLambda_mem_Icc {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) : sDistSummandLambda hX p Z ∈ Set.Icc 0 1 :=
  ⟨sDistSummandLambda_nonneg hX p Z, sDistSummandLambda_le_one hX p Z⟩

theorem sDistSummandLambda_pos_iff {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) :
    0 < sDistSummandLambda hX p Z ↔ sDistSummandLambda hX p Z ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (sDistSummandLambda_nonneg hX p Z) (Ne.symm h)⟩

/-- Normalized restriction $p|_Z \in \mathrm{sDist}(X, Z)$ of a simplicial distribution
$p \in \mathrm{sDist}(X, Y)$ to an outcome summand $Z \subseteq Y$ when $\lambda(p, Z) \ne 0$
(`def:lambdaXY`). -/
noncomputable def sDistSummandRestrict {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) (hZ : IsSummand Z)
    (hpos : sDistSummandLambda hX p Z ≠ 0) : sDist X Z :=
  comapSubcomplexSDist p Z hZ (sDistSummandLambda hX p Z)
    (sDistSummandLambda_nonneg hX p Z) hpos (fun m x ↦ by
      induction m using Opposite.rec with
      | op m =>
        induction m using SimplexCategory.rec with
        | _ n => exact (sDistSummandLambda_eq_outSummandMass hX p hZ x).symm)

@[simp, grind =]
theorem sDistSummandRestrict_prob {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) (hZ : IsSummand Z)
    (hpos : sDistSummandLambda hX p Z ≠ 0) {n : ℕ} (x : X _⦋n⦌) (y : (Z : SSet.{0}) _⦋n⦌) :
    (sDistSummandRestrict hX p Z hZ hpos).prob x y =
      p.prob x y.1 / sDistSummandLambda hX p Z := by
  rw [sDist.prob_def, sDist.prob_def]
  change (sDistSummandLambda hX p Z)⁻¹ *
      comapSubcomplex Z (op ⦋n⦌) (p.app (op ⦋n⦌) x).weights y = _
  rw [comapSubcomplex_apply, div_eq_inv_mul]

/-- Canonical isomorphism between $X \times Z$ and the preimage subcomplex $Z.\mathrm{preimage}\
(\mathrm{snd}_{X,Y}) \subseteq X \times Y$. -/
def prodSubcomplexIso (X : SSet.{0}) {Y : SSet.{0}} (Z : Y.Subcomplex) :
    (X ⊗ (Z : SSet.{0})) ≅ (Z.preimage (snd X Y) : SSet.{0}) where
  hom := { app := fun _ ↦ ↾fun ⟨x, y⟩ ↦ ⟨(x, y.1), y.2⟩, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ ↾fun ⟨⟨x, y⟩, hy⟩ ↦ (x, ⟨y, hy⟩), naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro m; exact ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ ↦ rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro m; exact ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, hy⟩ ↦ rfl

theorem projBundle_prodSubcomplexIso (X : SSet.{0}) {Y : SSet.{0}} (Z : Y.Subcomplex) :
    (prodSubcomplexIso X Z).hom ≫ (Z.preimage (snd X Y)).ι ≫ projBundle X Y =
      projBundle X Z := by
  apply SSet.hom_ext; intro m; exact ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ ↦ rfl

/-- Compatibility $(p|_Z)' = p'|_{X \times Z}$ between normalized restriction of `sDist` and
normalized restriction of `sDistBundle` under `sDistProjBundleEquiv` (lines 1728–1732). -/
theorem sDistProjBundleEquiv_sDistSummandRestrict {X Y : SSet.{0}} (hX : IsConnectedSSet X)
    (p : sDist X Y) (Z : Y.Subcomplex) (hZ : IsSummand Z)
    (hpos : sDistSummandLambda hX p Z ≠ 0) :
    pushforwardBundle (prodSubcomplexIso X Z).hom (projBundle_prodSubcomplexIso X Z)
        (sDistProjBundleEquiv X Z (sDistSummandRestrict hX p Z hZ hpos)) =
      bundleSummandRestrict hX (sDistProjBundleEquiv X Y p) (Z.preimage (snd X Y))
        (hZ.preimage (snd X Y))
        ((sDistSummandLambda_eq_bundleSummandLambda hX p Z).symm.trans_ne hpos) := by
  apply sDistBundle.ext; intro n x; ext z
  rw [coe_pushforwardBundle, pushforwardOut_app, sDistProjBundleEquiv_val_app, StdSimplex.map_map]
  let g : (Z : SSet.{0}) _⦋n⦌ → (Z.preimage (snd X Y) : SSet.{0}) _⦋n⦌ := fun z₀ ↦
    (prodSubcomplexIso X Z).hom.app (op ⦋n⦌) (projPair X (Z : SSet.{0}) x z₀)
  have hg_eq : ∀ z₀ : Z.obj (op ⦋n⦌), g z₀ = ⟨projPair X Y x z₀.1, by
      change (snd X Y).app (op ⦋n⦌) (projPair X Y x z₀.1) ∈ Z.obj (op ⦋n⦌)
      rw [projPair_snd]; exact z₀.2⟩ := fun z₀ ↦ Subtype.ext (Prod.ext
    (by change ((prodSubcomplexIso X Z).hom.app (op ⦋n⦌)
          (projPair X (Z : SSet.{0}) x z₀)).1.1 = (fst X Y).app (op ⦋n⦌) (projPair X Y x z₀.1)
        rw [projPair_fst]; exact projPair_fst X (Z : SSet.{0}) x z₀)
    (by change ((prodSubcomplexIso X Z).hom.app (op ⦋n⦌)
          (projPair X (Z : SSet.{0}) x z₀)).1.2 = (snd X Y).app (op ⦋n⦌) (projPair X Y x z₀.1)
        rw [projPair_snd]; exact congrArg Subtype.val (projPair_snd X (Z : SSet.{0}) x z₀)))
  have hg_inj : Function.Injective g := fun z₁ z₂ hz ↦ by
    have hval := congrArg (fun u : (Z.preimage (snd X Y) : SSet.{0}) _⦋n⦌ ↦
      (snd X Y).app (op ⦋n⦌) u.1) hz
    rw [hg_eq z₁, hg_eq z₂, projPair_snd, projPair_snd] at hval
    exact Subtype.ext hval
  change (((sDistSummandRestrict hX p Z hZ hpos).app (op ⦋n⦌) x).map g).weights z = _
  rw [← sDistBundle.prob_def, bundleSummandRestrict_prob,
    ← sDistSummandLambda_eq_bundleSummandLambda]
  set x' := (fst X Y).app (op ⦋n⦌) z.1
  set y := (snd X Y).app (op ⦋n⦌) z.1
  have hz1 : z.1 = projPair X Y x' y :=
    Prod.ext (projPair_fst X Y x' y).symm (projPair_snd X Y x' y).symm
  by_cases hxx : x' = x
  · have hyZ : y ∈ Z.obj (op ⦋n⦌) := z.2
    have hpt : z = g ⟨y, hyZ⟩ := Subtype.ext (by rw [hg_eq ⟨y, hyZ⟩, hz1, hxx])
    rw [hpt, StdSimplex.weights_map_apply_of_injective hg_inj, ← sDist.prob_def,
      sDistSummandRestrict_prob, hg_eq ⟨y, hyZ⟩, sDistProjBundleEquiv_prob_self]
  · have hnot : z ∉ Set.range g := fun ⟨z₀, hz₀⟩ ↦ by
      have hfst := congrArg (fun u : (Z.preimage (snd X Y) : SSet.{0}) _⦋n⦌ ↦
        (fst X Y).app (op ⦋n⦌) u.1) hz₀
      rw [hg_eq z₀, projPair_fst] at hfst
      exact hxx hfst.symm
    have hlhs : (((sDistSummandRestrict hX p Z hZ hpos).app (op ⦋n⦌) x).map g).weights z = 0 :=
      (StdSimplex.mem_range_map_iff g _).1 ⟨_, rfl⟩ _ hnot
    have hrhs0 : (sDistProjBundleEquiv X Y p).prob x z.1 = 0 := by
      by_contra hne; rw [sDistBundle.prob_def] at hne
      exact hxx ((sDistProjBundleEquiv X Y p).app_eq_of_weights_ne_zero hne)
    rw [hlhs, hrhs0, zero_div]

end Papers.arxiv_2412_10963
