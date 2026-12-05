module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Qingzhu Luo, "Cartesian
   closed and stable subconstructs of [0,1]-Cat", arXiv:2401.01071,
   https://arxiv.org/abs/2401.01071. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.Order.CompleteLatticeIntervals
public import Papers.arxiv_2401_01071.YonedaMonoidal

import Mathlib.Data.Fintype.Basic

/-!
# Cartesian Closed Subcategories of $\mathbf{YCCat}$

This module formalizes the power enrichment $d_\Pi$ on Yoneda continuous $[0, 1]$-functors between
Yoneda complete $M$-categories, eventually $\alpha$-monotone nets and their antitone meet-tail and
way-below Cauchy properties, Yoneda completeness of $([(X, r) \to (Y, s)], d_\Pi)$, Yoneda
continuity of evaluation and exponential transposition, and the cartesian closed structures on
$M\text{-}\mathbf{YCCat}$, $K\text{-}\mathbf{YCCat}$, symmetric $K\text{-}\mathbf{YCCat}$,
$\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K^2}$,
$\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K_\Delta}$, and the Łukasiewicz examples
$M\text{-}\mathbf{YCCat}$ and $\mathrm{L}_3\text{-}\mathbf{YCCat}$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01071.ycPowerHomVal`, `Papers.arxiv_2401_01071.ycPowerRealCat`,
  `Papers.arxiv_2401_01071.ycPowerHomVal_le_ycHomVal`,
  `Papers.arxiv_2401_01071.isForwardCauchy_ycHomRealCat_of_ycPowerRealCat`,
  `Papers.arxiv_2401_01071.kYCCatProp`, `Papers.arxiv_2401_01071.KYCCat`,
  `Papers.arxiv_2401_01071.MYCCat`.
- `Papers.arxiv_2401_01071.IsEventuallyAlphaMonotone`,
  `Papers.arxiv_2401_01071.exists_inf_homVal_antitone_of_isEventuallyAlphaMonotone`,
  `Papers.arxiv_2401_01071.isEventuallyAlphaMonotone_of_wayBelow_in_M`.
- `Papers.arxiv_2401_01071.isYonedaLimit_ycPowerRealCat_of_pointwise`,
  `Papers.arxiv_2401_01071.isYonedaComplete_ycPowerRealCat`,
  `Papers.arxiv_2401_01071.MYCCat.isYonedaComplete_ycPowerRealCat`.
- `Papers.arxiv_2401_01071.ycPowerEvFunctor`,
  `Papers.arxiv_2401_01071.isYonedaContinuous_ycPowerEvFunctor`,
  `Papers.arxiv_2401_01071.ycPowerTransposeFunctor`,
  `Papers.arxiv_2401_01071.isYonedaContinuous_ycPowerTransposeFunctor`.
- `Papers.arxiv_2401_01071.myccatCartesianMonoidalCategory`,
  `Papers.arxiv_2401_01071.instCartesianMonoidalCategoryMYCCat`,
  `Papers.arxiv_2401_01071.myccatMonoidalClosed`,
  `Papers.arxiv_2401_01071.instMonoidalClosedMYCCat`,
  `Papers.arxiv_2401_01071.kyccatCartesianMonoidalCategory`,
  `Papers.arxiv_2401_01071.kyccatMonoidalClosed`,
  `Papers.arxiv_2401_01071.symKYCCatProp`, `Papers.arxiv_2401_01071.SymKYCCat`,
  `Papers.arxiv_2401_01071.symKYCCatCartesianMonoidalCategory`,
  `Papers.arxiv_2401_01071.symKYCCatMonoidalClosed`,
  `Papers.arxiv_2401_01071.YCRealCatSub`,
  `Papers.arxiv_2401_01071.ycRealCatSubProdCartesianMonoidalCategory`,
  `Papers.arxiv_2401_01071.ycRealCatSubProdMonoidalClosed`,
  `Papers.arxiv_2401_01071.ycRealCatSubDiagCartesianMonoidalCategory`,
  `Papers.arxiv_2401_01071.ycRealCatSubDiagMonoidalClosed`,
  `Papers.arxiv_2401_01071.LukasiewiczThreeYCCat`,
  `Papers.arxiv_2401_01071.lukasiewiczMYCCatMonoidalClosed`,
  `Papers.arxiv_2401_01071.lukasiewiczThreeYCCatMonoidalClosed`,
  `Papers.arxiv_2401_01071.exampleOrdinalMYCCatMonoidalClosed`.

## Source correspondence

From `main.tex` (`arXiv:2401.01071`, `v1`):

- $M\text{-}\mathbf{YCCat}$, $K\text{-}\mathbf{YCCat}$, and Proposition 5.6 (lines 864–878):
  `ycPowerHomVal`, `ycPowerHomVal_trans`, `ycPowerRealCat`, `kYCCatProp`, `KYCCat`, `MYCCat`,
  `ycPowerHomVal_le_ycHomVal`, `isForwardCauchy_ycHomRealCat_of_ycPowerRealCat`,
  `MYCCat.isForwardCauchy_ycHom_of_ycPower`.
- Definition 5.7 & Lemma 5.8 (`\label{al-mon}`, lines 879–894): `IsEventuallyAlphaMonotone`,
  `ycApply_idem_left_eq_inf`, `exists_inf_homVal_antitone_of_isEventuallyAlphaMonotone`.
- Proposition 5.9 (`\label{approx}`, lines 898–911, proved in `SquareIdempotentSubquantale.lean` as
  `sSup_idem_wayBelow_top_squareIdemSublattice` and `sSup_idemSet_wayBelow_top_eq_one`) & Lemma 5.10
  (`\label{Cau is al-mon}`, lines 913–920): `isEventuallyAlphaMonotone_of_wayBelow_in_M`.
- Theorem 5.11 (`\label{exp in Kcat}`, lines 926–975): `isYonedaLimit_ycPowerRealCat_of_pointwise`,
  `isYonedaComplete_ycPowerRealCat`, `MYCCat.isYonedaComplete_ycPowerRealCat`.
- Proposition 5.13 (`\label{evmap}`, lines 985–990) & Proposition 5.14 (`\label{transp}`,
  lines 993–999): `ycPowerEvFunctor`, `isYonedaContinuous_ycPowerEvFunctor`,
  `MYCCat.isYonedaContinuous_ycPowerEvFunctor`, `ycPowerTransposeFunctor`,
  `isYonedaContinuous_ycPowerTransposeFunctor`, `MYCCat.isYonedaContinuous_ycPowerTransposeFunctor`.
- Theorem 5.15 (`\label{YocomK is ccc}`, lines 1002–1005): `myccatCartesianMonoidalCategory`,
  `instCartesianMonoidalCategoryMYCCat`, `myccatMonoidalClosed`, `instMonoidalClosedMYCCat`.
- Corollary 5.16(1)–(2), Example 5.17, and cartesian closed intersections
  $\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K^2}$ and
  $\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K_\Delta}$ (lines 1015–1036):
  `kyccatCartesianMonoidalCategory`, `kyccatMonoidalClosed`, `symKYCCatProp`, `SymKYCCat`,
  `ycPowerHomVal_symm`, `symKYCCatCartesianMonoidalCategory`, `symKYCCatMonoidalClosed`,
  `ycSuitableSubset_prod_and_diagSet_subset`, `ycRealCatSubProp`, `YCRealCatSub`,
  `ycRealCatSubProp_prod_eq`, `ycRealCatSubProp_diagSet_eq`,
  `ycRealCatSubProdCartesianMonoidalCategory`, `ycRealCatSubProdMonoidalClosed`,
  `ycRealCatSubDiagCartesianMonoidalCategory`, `ycRealCatSubDiagMonoidalClosed`,
  `LukasiewiczThreeYCCat`, `lukasiewiczMYCCatCartesianMonoidalCategory`,
  `lukasiewiczMYCCatMonoidalClosed`, `lukasiewiczThreeYCCatCartesianMonoidalCategory`,
  `lukasiewiczThreeYCCatMonoidalClosed`, `exampleOrdinalMYCCatCartesianMonoidalCategory`,
  `exampleOrdinalMYCCatMonoidalClosed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open CategoryTheory MonoidalCategory unitInterval

@[simp] private lemma ycUnitInterval_bot_eq_zero : (⊥ : I) = 0 := rfl
@[simp] private lemma ycUnitInterval_top_eq_one : (⊤ : I) = 1 := rfl

section PowerEnrichmentAndSubcategories

universe u v

/-- Explicit piecewise Gödel-implication formula for Heyting implication $x \Rightarrow y$ on the
real unit interval $[0, 1]$. -/
lemma ycHimp_unitInterval_eq (x y : I) :
    x ⇨ y = if x ≤ y then 1 else y := by
  split_ifs with hxy
  · exact himp_eq_top_iff.mpr hxy
  · refine le_antisymm ?_ le_himp
    rcases inf_le_iff.mp (himp_inf_le (a := x) (b := y)) with hle | hxy'
    · exact hle
    · exact False.elim (hxy hxy')

/-- For any complete subquantale $K \subseteq [0, 1]$, if $y \in K$ then $x \Rightarrow y \in K$
for every $x \in [0, 1]$. -/
lemma ycHimp_mem_of_mem {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    (x : I) {y : I} (hy : y ∈ K) : x ⇨ y ∈ K := by
  rw [ycHimp_unitInterval_eq]
  split_ifs
  · exact hK.toCompleteSublattice.top_mem
  · exact hy

private lemma ycIInf_mem_of_isCompleteSubquantale {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) {ι : Sort*} {f : ι → I} (hf : ∀ i, f i ∈ K) :
    (⨅ i, f i) ∈ K := by
  rw [iInf]
  exact hK.2.1 (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- Power enrichment hom-value
$d_\Pi(f, g) = \bigwedge_{x, y \in X} \bigl(r(x, y) \Rightarrow s(f(x), g(y))\bigr)$ between
$[0, 1]$-functors $f, g : A \longrightarrow B$. -/
noncomputable def ycPowerHomVal {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) : I :=
  ⨅ (x : A.carrier) (y : A.carrier), A.homVal x y ⇨ B.homVal (f x) (g y)

/-- Definitional expansion of `ycPowerHomVal`. -/
lemma ycPowerHomVal_def {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) :
    ycPowerHomVal f g =
      ⨅ (x : A.carrier) (y : A.carrier), A.homVal x y ⇨ B.homVal (f x) (g y) := rfl

/-- Pointwise bound $d_\Pi(f, g) \le r(x, y) \Rightarrow s(f(x), g(y))$. -/
lemma ycPowerHomVal_le_himp {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B)
    (x y : A.carrier) :
    ycPowerHomVal f g ≤ A.homVal x y ⇨ B.homVal (f x) (g y) :=
  (iInf_le (fun u : A.carrier ↦ ⨅ v : A.carrier, A.homVal u v ⇨ B.homVal (f u) (g v)) x).trans
    (iInf_le (fun v : A.carrier ↦ A.homVal x v ⇨ B.homVal (f x) (g v)) y)

/-- Adjunction bound $d_\Pi(f, g) \wedge r(x, y) \le s(f(x), g(y))$. -/
lemma ycPowerHomVal_inf_homVal_le {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B)
    (x y : A.carrier) :
    ycPowerHomVal f g ⊓ A.homVal x y ≤ B.homVal (f x) (g y) :=
  le_himp_iff.mp (ycPowerHomVal_le_himp f g x y)

/-- Reflexivity $d_\Pi(f, f) = 1$ for every $[0, 1]$-functor $f : A \longrightarrow B$. -/
@[simp, grind =] lemma ycPowerHomVal_self {T : TNorm} {A B : RealCat.{u} T} (f : A ⟶ B) :
    ycPowerHomVal f f = 1 :=
  le_antisymm le_one' (le_iInf fun x ↦ le_iInf fun y ↦
    (himp_eq_top_iff.mpr (RealCat.hom_map_le f x y)).ge)

/-- Comparison inequality $d_\Pi(f, g) \le d_\otimes(f, g)$ between the power enrichment and the
tensor-hom enrichment on $[0, 1]$-functors $f, g : A \longrightarrow B$. -/
theorem ycPowerHomVal_le_ycHomVal {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) :
    ycPowerHomVal f g ≤ ycHomVal f g := by
  refine le_iInf fun x ↦ ?_
  have h := ycPowerHomVal_inf_homVal_le f g x x
  rwa [A.refl, ycUnitInterval_top_eq_one.symm, inf_top_eq] at h

/-- Whenever $K$ is a complete subquantale of $([0, 1], T, 1)$ and $B$ is a $K$-category, every
value $d_\Pi(f, g)$ belongs to $K$. -/
lemma ycPowerHomVal_mem {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K)
    {A B : RealCat.{u} T} (hB : KCat.{u} T K B) (f g : A ⟶ B) :
    ycPowerHomVal f g ∈ K :=
  ycIInf_mem_of_isCompleteSubquantale hK fun x ↦
    ycIInf_mem_of_isCompleteSubquantale hK fun y ↦
      ycHimp_mem_of_mem hK (A.homVal x y) (hB (f x) (g y))

private lemma ycSquareIdem_exists_mid {T : TNorm} (hT : IsContinuousTNorm T)
    (A : RealCat.{u} T) {u v : I} (hu : u ∈ squareIdemSet T) (hv : v ∈ squareIdemSet T)
    (x y : A.carrier) :
    ∃ z : A.carrier, T v u ⊓ A.homVal x y ≤ T (v ⊓ A.homVal z y) (u ⊓ A.homVal x z) := by
  by_cases hidem : ∃ p ∈ idemSet T, p ∈ Set.uIcc u v
  · rcases hidem with ⟨p, hp, hp_mem⟩
    rcases le_total u v with huv | hvu
    · rw [Set.uIcc_of_le huv] at hp_mem
      refine ⟨y, ?_⟩
      rw [A.refl, ← ycUnitInterval_top_eq_one, inf_top_eq]
      have hvu_eq : T v u = u := by
        rw [T.comm]
        exact apply_eq_left_of_mem_idemSet_between hT hp hp_mem.1 hp_mem.2
      have hinf_eq : T v (u ⊓ A.homVal x y) = u ⊓ A.homVal x y := by
        rw [T.comm]
        exact apply_eq_left_of_mem_idemSet_between hT hp (inf_le_left.trans hp_mem.1) hp_mem.2
      rw [hvu_eq, hinf_eq]
    · rw [Set.uIcc_of_ge hvu] at hp_mem
      refine ⟨x, ?_⟩
      rw [A.refl, ← ycUnitInterval_top_eq_one, inf_top_eq]
      have hvu_eq : T v u = v :=
        apply_eq_left_of_mem_idemSet_between hT hp hp_mem.1 hp_mem.2
      have hinf_eq : T (v ⊓ A.homVal x y) u = v ⊓ A.homVal x y :=
        apply_eq_left_of_mem_idemSet_between hT hp (inf_le_left.trans hp_mem.1) hp_mem.2
      rw [hvu_eq, hinf_eq]
  · push Not at hidem
    obtain ⟨blk, huB, hvB⟩ := exists_archimedeanBlock_of_no_idem_between hT hidem
    have hvu_eq : T v u = blk.fst :=
      mul_eq_fst_of_mem_archimedeanBlock_of_mem_squareIdemSet hvB huB hv hu
    refine ⟨y, ?_⟩
    rw [A.refl, ← ycUnitInterval_top_eq_one, inf_top_eq, hvu_eq]
    rcases le_total blk.fst (A.homVal x y) with hpr | hrp
    · rw [inf_eq_left.mpr hpr]
      exact blk.fst_mem_idemSet.symm.trans_le (T.mono hvB.1.le (le_inf huB.1.le hpr))
    · rw [inf_eq_right.mpr hrp, inf_eq_right.mpr (hrp.trans huB.1.le), T.comm]
      exact (apply_eq_left_of_mem_idemSet_between hT blk.fst_mem_idemSet hrp hvB.1.le).ge

/-- Transitivity of $d_\Pi$ on $[0, 1]$-functors $A \longrightarrow B$ whenever $T$ is a continuous
t-norm and $B$ is an $M$-category. -/
theorem ycPowerHomVal_trans {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B) (f g h : A ⟶ B) :
    T (ycPowerHomVal g h) (ycPowerHomVal f g) ≤ ycPowerHomVal f h := by
  have hu : ycPowerHomVal f g ∈ squareIdemSet T :=
    ycPowerHomVal_mem (isCompleteSubquantale_squareIdemSet hT) hB f g
  have hv : ycPowerHomVal g h ∈ squareIdemSet T :=
    ycPowerHomVal_mem (isCompleteSubquantale_squareIdemSet hT) hB g h
  refine le_iInf fun x ↦ le_iInf fun y ↦ le_himp_iff.mpr ?_
  obtain ⟨z, hz⟩ := ycSquareIdem_exists_mid hT A hu hv x y
  exact hz.trans ((T.mono (ycPowerHomVal_inf_homVal_le g h z y)
    (ycPowerHomVal_inf_homVal_le f g x z)).trans (B.trans (f x) (g z) (h y)))

/-- The power $[0, 1]$-category $([(X, r) \to (Y, s)], d_\Pi)$ of all Yoneda continuous
$[0, 1]$-functors from $A$ to an $M$-category $B$. -/
noncomputable def ycPowerRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (hB : KCat.{u} T (squareIdemSet T) B) : RealCat.{u} T where
  carrier := { f : A ⟶ B // IsYonedaContinuous f }
  homVal f g := ycPowerHomVal f.1 g.1
  refl' f := ycPowerHomVal_self f.1
  trans' f g h := ycPowerHomVal_trans hT hB f.1 g.1 h.1

/-- Carrier of `ycPowerRealCat`. -/
@[simp, grind =] lemma ycPowerRealCat_carrier {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (hB : KCat.{u} T (squareIdemSet T) B) :
    (ycPowerRealCat hT A B hB).carrier = { f : A ⟶ B // IsYonedaContinuous f } := rfl

/-- Hom-value of `ycPowerRealCat`. -/
@[simp, grind =] lemma ycPowerRealCat_homVal {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (hB : KCat.{u} T (squareIdemSet T) B)
    (f g : { f : A ⟶ B // IsYonedaContinuous f }) :
    (ycPowerRealCat hT A B hB).homVal f g = ycPowerHomVal f.1 g.1 := rfl

/-- Whenever $(K, T, 1)$ is a complete subquantale of $(M, T, 1)$ and $B$ is a $K$-category,
`ycPowerRealCat` is also a $K$-category. -/
theorem kCat_ycPowerRealCat {T : TNorm} (hT : IsContinuousTNorm T) {K : Set I}
    (hK : IsCompleteSubquantale T K) (hKM : K ⊆ squareIdemSet T)
    (A B : RealCat.{u} T) (hKB : KCat.{u} T K B) :
    KCat.{u} T K (ycPowerRealCat hT A B (fun x y ↦ hKM (hKB x y))) :=
  fun f g ↦ ycPowerHomVal_mem hK hKB f.1 g.1

/-- In particular, `ycPowerRealCat hT A B hB` is an $M$-category. -/
theorem mCat_ycPowerRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (hB : KCat.{u} T (squareIdemSet T) B) :
    KCat.{u} T (squareIdemSet T) (ycPowerRealCat hT A B hB) :=
  kCat_ycPowerRealCat hT (isCompleteSubquantale_squareIdemSet hT) Set.Subset.rfl A B hB

/-- Identity-on-objects $[0, 1]$-functor $([(X, r) \to (Y, s)], d_\Pi) \longrightarrow
([(X, r) \to (Y, s)], d_\otimes)$. -/
noncomputable def ycPowerToHomFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (hB : KCat.{u} T (squareIdemSet T) B) :
    ycPowerRealCat hT A B hB ⟶ ycHomRealCat A B where
  toFun f := f
  map_le' f g := ycPowerHomVal_le_ycHomVal f.1 g.1

/-- Every forward Cauchy net in $([(X, r) \to (Y, s)], d_\Pi)$ is also forward Cauchy in
$([(X, r) \to (Y, s)], d_\otimes)$. -/
theorem isForwardCauchy_ycHomRealCat_of_ycPowerRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B)
    {D : Type v} [Preorder D] {F : D → (ycPowerRealCat hT A B hB).carrier}
    (hF : IsForwardCauchy (ycPowerRealCat hT A B hB) F) :
    IsForwardCauchy (ycHomRealCat A B) F :=
  RealFunctor.isForwardCauchy_comp (ycPowerToHomFunctor hT A B hB) hF

/-- Object property cutting out $K\text{-}\mathbf{YCCat}$ inside $\mathbf{YCCat}$: Yoneda complete
$[0, 1]$-categories whose hom-values lie in $K$. -/
def kYCCatProp (T : TNorm) (K : Set I) : ObjectProperty (YCCat.{u} T) :=
  fun X ↦ KCat.{u} T K X.obj

/-- Unfolding characterization of `kYCCatProp`. -/
@[simp, grind =] lemma kYCCatProp_iff {T : TNorm} {K : Set I} {X : YCCat.{u} T} :
    kYCCatProp.{u} T K X ↔ KCat.{u} T K X.obj := Iff.rfl

/-- Category $K\text{-}\mathbf{YCCat}$ of Yoneda complete $K$-categories and Yoneda continuous
$[0, 1]$-functors. -/
abbrev KYCCat (T : TNorm) (K : Set I) : Type (u + 1) :=
  (kYCCatProp.{u} T K).FullSubcategory

/-- Category $M\text{-}\mathbf{YCCat}$ of Yoneda complete $M$-categories and Yoneda continuous
$[0, 1]$-functors, where $M = \mathrm{squareIdemSet}(T)$. -/
abbrev MYCCat (T : TNorm) : Type (u + 1) :=
  KYCCat.{u} T (squareIdemSet T)

/-- Bundled form on $M\text{-}\mathbf{YCCat}$: any forward Cauchy net in
$([X \to Y], d_\Pi)$ for $X, Y \in M\text{-}\mathbf{YCCat}$ is forward Cauchy in
$([X \to Y], d_\otimes)$. -/
theorem MYCCat.isForwardCauchy_ycHom_of_ycPower {T : TNorm} (hT : IsContinuousTNorm T)
    (X Y : MYCCat.{u} T) {D : Type v} [Preorder D]
    {F : D → (ycPowerRealCat hT X.obj.obj Y.obj.obj Y.property).carrier}
    (hF : IsForwardCauchy (ycPowerRealCat hT X.obj.obj Y.obj.obj Y.property) F) :
    IsForwardCauchy (ycHomRealCat X.obj.obj Y.obj.obj) F :=
  isForwardCauchy_ycHomRealCat_of_ycPowerRealCat hT Y.property hF

end PowerEnrichmentAndSubcategories

section EventuallyAlphaMonotoneNets

universe u v

/-- A net $x : D \to X$ in a $[0, 1]$-category $(X, r)$ is *eventually $\alpha$-monotone* if there
is some $i_0 \in D$ such that $\alpha \le r(x_i, x_j)$ for all $i_0 \le i \le j$. -/
def IsEventuallyAlphaMonotone {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (α : I) (x : D → A.carrier) : Prop :=
  ∃ i₀ : D, ∀ ⦃i j : D⦄, i₀ ≤ i → i ≤ j → α ≤ A.homVal (x i) (x j)

/-- Definitional expansion of `IsEventuallyAlphaMonotone`. -/
lemma isEventuallyAlphaMonotone_def {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (α : I) (x : D → A.carrier) :
    IsEventuallyAlphaMonotone A α x =
      (∃ i₀ : D, ∀ ⦃i j : D⦄, i₀ ≤ i → i ≤ j → α ≤ A.homVal (x i) (x j)) := rfl

/-- Unfolding characterization of `IsEventuallyAlphaMonotone`. -/
@[simp, grind =] lemma isEventuallyAlphaMonotone_iff {T : TNorm} {A : RealCat.{u} T}
    {D : Type v} [Preorder D] {α : I} {x : D → A.carrier} :
    IsEventuallyAlphaMonotone A α x ↔
      ∃ i₀ : D, ∀ ⦃i j : D⦄, i₀ ≤ i → i ≤ j → α ≤ A.homVal (x i) (x j) := Iff.rfl

/-- Every $[0, 1]$-functor preserves eventual $\alpha$-monotonicity of nets. -/
lemma RealFunctor.isEventuallyAlphaMonotone_comp {T : TNorm} {A B : RealCat.{u} T} (f : A ⟶ B)
    {D : Type v} [Preorder D] {α : I} {x : D → A.carrier}
    (hx : IsEventuallyAlphaMonotone A α x) :
    IsEventuallyAlphaMonotone B α (fun i ↦ f (x i)) := by
  obtain ⟨i₀, hi₀⟩ := hx
  exact ⟨i₀, fun _ _ h₁ h₂ ↦ (hi₀ h₁ h₂).trans (RealCat.hom_map_le f _ _)⟩

/-- For a continuous t-norm $T$ and an idempotent element $\alpha \in \mathbf{Idm}_T$, left
multiplication by $\alpha$ coincides with binary meet: $T(\alpha, b) = \alpha \wedge b$. -/
lemma ycApply_idem_left_eq_inf {T : TNorm} (hT : IsContinuousTNorm T) {α : I}
    (hα : α ∈ idemSet T) (b : I) : T α b = α ⊓ b := by
  rcases le_total α b with hαb | hbα
  · rw [inf_eq_left.mpr hαb]
    exact apply_eq_left_of_mem_idemSet_between hT hα le_rfl hαb
  · rw [inf_eq_right.mpr hbα]
    exact apply_idem_eq_right_of_le hT hα hbα

private lemma ycInf_homVal_le_of_alpha_le {T : TNorm} (hT : IsContinuousTNorm T)
    (A : RealCat.{u} T) {α : I} (hα : α ∈ idemSet T) {u v : A.carrier}
    (huv : α ≤ A.homVal u v) (z : A.carrier) :
    α ⊓ A.homVal v z ≤ α ⊓ A.homVal u z := by
  refine le_inf inf_le_left ?_
  calc
    α ⊓ A.homVal v z
      = T α (A.homVal v z) := (ycApply_idem_left_eq_inf hT hα _).symm
    _ ≤ T (A.homVal u v) (A.homVal v z) := T.mono huv le_rfl
    _ ≤ A.homVal u z := A.trans_left u v z

/-- If $x_\bullet$ is an eventually $\alpha$-monotone net in $(X, r)$ for an idempotent element
$\alpha \in \mathbf{Idm}_T$ of a continuous t-norm $T$, then there is some $i_0 \in D$ such that
$\alpha \wedge r(x_j, z) \le \alpha \wedge r(x_i, z)$ for all $i_0 \le i \le j$ and $z \in X$. -/
theorem exists_inf_homVal_antitone_of_isEventuallyAlphaMonotone {T : TNorm}
    (hT : IsContinuousTNorm T) (A : RealCat.{u} T) {D : Type v} [Preorder D]
    {α : I} (hα : α ∈ idemSet T) {x : D → A.carrier}
    (hx : IsEventuallyAlphaMonotone A α x) :
    ∃ i₀ : D, ∀ ⦃i j : D⦄, i₀ ≤ i → i ≤ j → ∀ z : A.carrier,
      α ⊓ A.homVal (x j) z ≤ α ⊓ A.homVal (x i) z := by
  obtain ⟨i₀, hi₀⟩ := hx
  exact ⟨i₀, fun _ _ h₁ h₂ z ↦ ycInf_homVal_le_of_alpha_le hT A hα (hi₀ h₁ h₂) z⟩

/-- Every forward Cauchy net $x_\bullet$ over a nonempty directed index set $D$ in an $M$-category
$(X, r)$ is eventually $\alpha$-monotone for every $\alpha \ll \top$ in the square-idempotent
complete sublattice $M$. -/
theorem isEventuallyAlphaMonotone_of_wayBelow_in_M {T : TNorm} (hT : IsContinuousTNorm T)
    {A : RealCat.{u} T} (hA : KCat.{u} T (squareIdemSet T) A)
    {D : Type v} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    {x : D → A.carrier} (hx : IsForwardCauchy A x)
    (α : squareIdemSublattice T hT) (hα : Order.WayBelow α ⊤) :
    IsEventuallyAlphaMonotone A (α : I) x := by
  let hKM := isCompleteSubquantale_squareIdemSet hT
  have htail_mem (i : D) : cauchyTail A x i ∈ squareIdemSublattice T hT :=
    ycIInf_mem_of_isCompleteSubquantale hKM fun j ↦
      ycIInf_mem_of_isCompleteSubquantale hKM fun _ ↦
        ycIInf_mem_of_isCompleteSubquantale hKM fun k ↦
          ycIInf_mem_of_isCompleteSubquantale hKM fun _ ↦ hA (x j) (x k)
  let t : D → squareIdemSublattice T hT := fun i ↦ ⟨cauchyTail A x i, htail_mem i⟩
  let S : Set (squareIdemSublattice T hT) := Set.range t
  have hSne : S.Nonempty := Set.range_nonempty t
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩
    obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge i₁ i₂
    exact ⟨t m, ⟨m, rfl⟩, monotone_cauchyTail A x hm₁, monotone_cauchyTail A x hm₂⟩
  have htop : (⊤ : squareIdemSublattice T hT) ≤ sSup S := by
    rw [← Subtype.coe_le_coe, CompleteSublattice.coe_top, CompleteSublattice.coe_sSup]
    change (1 : I) ≤ sSup ((↑) '' Set.range t)
    rw [← Set.range_comp, show ((↑) ∘ t : D → I) = cauchyTail A x from rfl, ← iSup,
      isForwardCauchy_iff_iSup_cauchyTail.mp hx]
  obtain ⟨_, ⟨i₀, rfl⟩, hle⟩ := (Order.wayBelow_iff_sSup.mp hα) hSne hSdir htop
  exact ⟨i₀, fun _ _ hi₀ hij ↦ (Subtype.coe_le_coe.mpr hle).trans (cauchyTail_le A x hi₀ hij)⟩

end EventuallyAlphaMonotoneNets

section YonedaCompletenessOfPowerCategory

universe u v

private lemma ycInf_biInf_ge {D : Type v} [Preorder D] (i : D) (α : I) (v : D → I) :
    α ⊓ (⨅ (j : D) (_ : i ≤ j), v j) = ⨅ (j : D) (_ : i ≤ j), (α ⊓ v j) :=
  le_antisymm
    (le_iInf₂ fun j hij ↦ inf_le_inf_left α (iInf₂_le j hij))
    (le_inf ((iInf₂_le i le_rfl).trans inf_le_left)
      (le_iInf₂ fun j hij ↦ (iInf₂_le j hij).trans inf_le_right))

private lemma ycISup_iInf_eq_iInf_of_tail_antitone {D : Type v} [Preorder D] [IsDirectedOrder D]
    (i₀ : D) {u : D → I} (hanti : ∀ ⦃i j : D⦄, i₀ ≤ i → i ≤ j → u j ≤ u i) :
    (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), u j) = ⨅ (j : D) (_ : i₀ ≤ j), u j := by
  refine le_antisymm (iSup_le fun i ↦ le_iInf₂ fun j hij₀ ↦ ?_)
    (le_iSup (fun i : D ↦ ⨅ (j : D) (_ : i ≤ j), u j) i₀)
  obtain ⟨m, him, _⟩ := exists_ge_ge i i₀
  obtain ⟨n, hmn, hjn⟩ := exists_ge_ge m j
  exact (iInf₂_le n (him.trans hmn)).trans (hanti hij₀ hjn)

private lemma ycInf_iSup_iInf_eq_inf_iInf_of_tail_antitone {D : Type v} [Preorder D]
    [IsDirectedOrder D] (i₀ : D) {α : I} {v : D → I}
    (hanti : ∀ ⦃i j : D⦄, i₀ ≤ i → i ≤ j → α ⊓ v j ≤ α ⊓ v i) :
    α ⊓ (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), v j) = α ⊓ (⨅ (j : D) (_ : i₀ ≤ j), v j) := by
  calc
    α ⊓ (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), v j)
      = ⨆ i : D, α ⊓ (⨅ (j : D) (_ : i ≤ j), v j) := inf_iSup_eq α _
    _ = ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), (α ⊓ v j) :=
          iSup_congr fun i ↦ ycInf_biInf_ge i α v
    _ = ⨅ (j : D) (_ : i₀ ≤ j), (α ⊓ v j) :=
          ycISup_iInf_eq_iInf_of_tail_antitone i₀ hanti
    _ = α ⊓ (⨅ (j : D) (_ : i₀ ≤ j), v j) := (ycInf_biInf_ge i₀ α v).symm

private lemma ycInf_iInf_himp {T : TNorm} (A : RealCat.{u} T) [Nonempty A.carrier] (α : I)
    (w : A.carrier → A.carrier → I) :
    α ⊓ (⨅ (x : A.carrier) (y : A.carrier), A.homVal x y ⇨ w x y) =
      ⨅ (x : A.carrier) (y : A.carrier), A.homVal x y ⇨ (α ⊓ w x y) := by
  obtain ⟨x₀⟩ := ‹Nonempty A.carrier›
  apply eq_of_forall_le_iff
  intro z
  simp only [le_inf_iff, le_iInf_iff, le_himp_iff]
  refine ⟨fun ⟨hzα, hzw⟩ x y ↦ ⟨inf_le_left.trans hzα, hzw x y⟩, fun h ↦ ⟨?_, fun x y ↦ (h x y).2⟩⟩
  have hx₀ := (h x₀ x₀).1
  rwa [A.refl, ← ycUnitInterval_top_eq_one, inf_top_eq] at hx₀

private lemma ycIInf_himp_biInf_ge {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (i₀ : D) (w : D → A.carrier → A.carrier → I) :
    (⨅ (x : A.carrier) (y : A.carrier),
        A.homVal x y ⇨ ⨅ (j : D) (_ : i₀ ≤ j), w j x y) =
      ⨅ (j : D) (_ : i₀ ≤ j), ⨅ (x : A.carrier) (y : A.carrier), A.homVal x y ⇨ w j x y := by
  apply eq_of_forall_le_iff
  intro z
  simp only [le_iInf_iff, le_himp_iff]
  exact ⟨fun h j hj x y ↦ h x y j hj, fun h x y j hj ↦ h j hj x y⟩

/-- Any Yoneda continuous $[0, 1]$-functor $G$ whose values are pointwise Yoneda limits of a
forward Cauchy net $F_\bullet$ in $([(X, r) \to (Y, s)], d_\Pi)$ is a Yoneda limit of $F_\bullet$
in $([(X, r) \to (Y, s)], d_\Pi)$. -/
theorem isYonedaLimit_ycPowerRealCat_of_pointwise {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B)
    {D : Type v} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    {F : D → (ycPowerRealCat hT A B hB).carrier}
    (hF : IsForwardCauchy (ycPowerRealCat hT A B hB) F)
    (G : (ycPowerRealCat hT A B hB).carrier)
    (hlim : ∀ x : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 x) (G.1 x)) :
    IsYonedaLimit (ycPowerRealCat hT A B hB) F G := by
  let P := ycPowerRealCat hT A B hB
  intro g
  let g' : P.carrier := g
  change ycPowerHomVal G.1 g'.1 = ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), ycPowerHomVal (F j).1 g'.1
  by_cases hAemp : Nonempty A.carrier
  · let W : Set I := { α : I | α ∈ idemSet T ∧
        ∃ hα : α ∈ squareIdemSublattice T hT,
          Order.WayBelow (⟨α, hα⟩ : squareIdemSublattice T hT) ⊤ }
    have h_alpha : ∀ α ∈ W,
        α ⊓ ycPowerHomVal G.1 g'.1 =
          α ⊓ (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), ycPowerHomVal (F j).1 g'.1) := by
      rintro α ⟨hα_idem, hαM, hα_wb⟩
      obtain ⟨i₀, hi₀⟩ := isEventuallyAlphaMonotone_of_wayBelow_in_M hT
        (mCat_ycPowerRealCat hT A B hB) hF ⟨α, hαM⟩ hα_wb
      have hantiPow : ∀ ⦃i j : D⦄, i₀ ≤ i → i ≤ j →
          α ⊓ ycPowerHomVal (F j).1 g'.1 ≤ α ⊓ ycPowerHomVal (F i).1 g'.1 :=
        fun _ _ h₁ h₂ ↦ ycInf_homVal_le_of_alpha_le hT P hα_idem (hi₀ h₁ h₂) g'
      have hantiB (x y : A.carrier) : ∀ ⦃i j : D⦄, i₀ ≤ i → i ≤ j →
          α ⊓ B.homVal ((F j).1 x) (g'.1 y) ≤ α ⊓ B.homVal ((F i).1 x) (g'.1 y) :=
        fun i j h₁ h₂ ↦ ycInf_homVal_le_of_alpha_le hT B hα_idem
          ((hi₀ h₁ h₂).trans ((ycPowerHomVal_le_ycHomVal (F i).1 (F j).1).trans
            (ycHomVal_le (F i).1 (F j).1 x))) (g'.1 y)
      have hcolPow :
          α ⊓ (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), ycPowerHomVal (F j).1 g'.1) =
            α ⊓ (⨅ (j : D) (_ : i₀ ≤ j), ycPowerHomVal (F j).1 g'.1) :=
        ycInf_iSup_iInf_eq_inf_iInf_of_tail_antitone i₀ hantiPow
      have hcolB (x y : A.carrier) :
          α ⊓ B.homVal (G.1 x) (g'.1 y) =
            α ⊓ (⨅ (j : D) (_ : i₀ ≤ j), B.homVal ((F j).1 x) (g'.1 y)) := by
        rw [(hlim x) (g'.1 y)]
        exact ycInf_iSup_iInf_eq_inf_iInf_of_tail_antitone i₀ (hantiB x y)
      calc
        α ⊓ ycPowerHomVal G.1 g'.1
          = ⨅ (x : A.carrier) (y : A.carrier),
              A.homVal x y ⇨ (α ⊓ B.homVal (G.1 x) (g'.1 y)) :=
              ycInf_iInf_himp A α _
        _ = ⨅ (x : A.carrier) (y : A.carrier),
              A.homVal x y ⇨ (α ⊓ ⨅ (j : D) (_ : i₀ ≤ j), B.homVal ((F j).1 x) (g'.1 y)) := by
              refine iInf_congr fun x ↦ iInf_congr fun y ↦ ?_
              rw [hcolB x y]
        _ = α ⊓ ⨅ (x : A.carrier) (y : A.carrier),
              A.homVal x y ⇨ ⨅ (j : D) (_ : i₀ ≤ j), B.homVal ((F j).1 x) (g'.1 y) :=
              (ycInf_iInf_himp A α _).symm
        _ = α ⊓ ⨅ (j : D) (_ : i₀ ≤ j), ycPowerHomVal (F j).1 g'.1 := by
              rw [ycIInf_himp_biInf_ge A i₀]; rfl
        _ = α ⊓ (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), ycPowerHomVal (F j).1 g'.1) := hcolPow.symm
    let L : I := ycPowerHomVal G.1 g'.1
    let R : I := ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), ycPowerHomVal (F j).1 g'.1
    calc
      L = ⊤ ⊓ L := (top_inf_eq L).symm
      _ = sSup W ⊓ L := by rw [ycUnitInterval_top_eq_one, sSup_idemSet_wayBelow_top_eq_one T hT]
      _ = ⨆ α ∈ W, α ⊓ L := sSup_inf_eq
      _ = ⨆ α ∈ W, α ⊓ R := iSup_congr fun α ↦ iSup_congr fun hα ↦ h_alpha α hα
      _ = sSup W ⊓ R := sSup_inf_eq.symm
      _ = ⊤ ⊓ R := by rw [← sSup_idemSet_wayBelow_top_eq_one T hT, ycUnitInterval_top_eq_one]
      _ = R := top_inf_eq R
  · have : IsEmpty A.carrier := not_nonempty_iff.mp hAemp
    have hconst (f₁ f₂ : A ⟶ B) : ycPowerHomVal f₁ f₂ = 1 :=
      le_antisymm le_one' (le_iInf fun x ↦ isEmptyElim x)
    rw [hconst]
    simp only [hconst]
    obtain ⟨i₀⟩ := ‹Nonempty D›
    exact (le_antisymm le_one' (le_iSup_of_le i₀ (le_iInf₂ fun _ _ ↦ le_rfl))).symm

/-- Whenever $T$ is a continuous t-norm and $B$ is a Yoneda complete $M$-category, the power
$M$-category $([(X, r) \to (Y, s)], d_\Pi)$ is Yoneda complete. -/
theorem isYonedaComplete_ycPowerRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B) (hYB : IsYonedaComplete B) :
    IsYonedaComplete (ycPowerRealCat hT A B hB) := by
  intro D _ _ _ F hF
  have hF_hom : IsForwardCauchy (ycHomRealCat A B) F :=
    isForwardCauchy_ycHomRealCat_of_ycPowerRealCat hT hB hF
  let fn : A.carrier → B.carrier := fun x ↦
    yonedaLim hYB (fun i ↦ (F i).1 x) (isForwardCauchy_apply_of_ycHomRealCat hF_hom x)
  have hlim : ∀ x : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 x) (fn x) := fun x ↦
    isYonedaLimit_yonedaLim hYB (fun i ↦ (F i).1 x)
      (isForwardCauchy_apply_of_ycHomRealCat hF_hom x)
  let G : (ycPowerRealCat hT A B hB).carrier :=
    ⟨pointwiseYonedaLimFunctor hT hF_hom hlim,
      isYonedaContinuous_pointwiseYonedaLimFunctor hT hF_hom hlim⟩
  exact ⟨G, isYonedaLimit_ycPowerRealCat_of_pointwise hT hB hF G hlim⟩

/-- Bundled $M\text{-}\mathbf{YCCat}$ form: for any two Yoneda complete $M$-categories $X$ and $Y$,
the power $M$-category $([X \to Y], d_\Pi)$ is Yoneda complete. -/
theorem MYCCat.isYonedaComplete_ycPowerRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    (X Y : MYCCat.{u} T) :
    IsYonedaComplete (ycPowerRealCat hT X.obj.obj Y.obj.obj Y.property) :=
  Papers.arxiv_2401_01071.isYonedaComplete_ycPowerRealCat hT Y.property Y.obj.isComplete

/-- Converse pointwise projection of Yoneda limits in `ycPowerRealCat`: if $H$ is any Yoneda limit
of a forward Cauchy net $F_\bullet$ in $([(X, r) \to (Y, s)], d_\Pi)$ with $B$ Yoneda complete, then
for every $x \in X$, $H(x)$ is a Yoneda limit of $i \mapsto F_i(x)$ in $B$. -/
theorem isYonedaLimit_apply_of_ycPowerRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B) (hYB : IsYonedaComplete B)
    {D : Type u} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    {F : D → (ycPowerRealCat hT A B hB).carrier}
    (hF : IsForwardCauchy (ycPowerRealCat hT A B hB) F)
    {H : (ycPowerRealCat hT A B hB).carrier}
    (hH : IsYonedaLimit (ycPowerRealCat hT A B hB) F H) (x : A.carrier) :
    IsYonedaLimit B (fun i ↦ (F i).1 x) (H.1 x) := by
  have hF_hom : IsForwardCauchy (ycHomRealCat A B) F :=
    isForwardCauchy_ycHomRealCat_of_ycPowerRealCat hT hB hF
  let fn : A.carrier → B.carrier := fun z ↦
    yonedaLim hYB (fun i ↦ (F i).1 z) (isForwardCauchy_apply_of_ycHomRealCat hF_hom z)
  have hlim : ∀ z : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 z) (fn z) := fun z ↦
    isYonedaLimit_yonedaLim hYB (fun i ↦ (F i).1 z)
      (isForwardCauchy_apply_of_ycHomRealCat hF_hom z)
  let G' : (ycPowerRealCat hT A B hB).carrier :=
    ⟨pointwiseYonedaLimFunctor hT hF_hom hlim,
      isYonedaContinuous_pointwiseYonedaLimFunctor hT hF_hom hlim⟩
  have hG' : IsYonedaLimit (ycPowerRealCat hT A B hB) F G' :=
    isYonedaLimit_ycPowerRealCat_of_pointwise hT hB hF G' hlim
  have h1 : (1 : I) ≤ B.homVal (H.1 x) (G'.1 x) :=
    (hH.homVal_eq_one hG' : ycPowerHomVal H.1 G'.1 = 1) ▸
      (ycPowerHomVal_le_ycHomVal H.1 G'.1).trans (ycHomVal_le H.1 G'.1 x)
  have h2 : (1 : I) ≤ B.homVal (G'.1 x) (H.1 x) :=
    (hG'.homVal_eq_one hH : ycPowerHomVal G'.1 H.1 = 1) ▸
      (ycPowerHomVal_le_ycHomVal G'.1 H.1).trans (ycHomVal_le G'.1 H.1 x)
  exact (hlim x).of_homVal_eq_one (le_antisymm le_one' h2) (le_antisymm le_one' h1)

end YonedaCompletenessOfPowerCategory

section EvaluationAndTranspose

universe u

/-- Evaluation $[0, 1]$-functor $\mathrm{ev} : (X, r) \times ([(X, r) \to (Y, s)], d_\Pi)
\longrightarrow (Y, s)$ given by $\mathrm{ev}(x, f) = f(x)$. -/
noncomputable def ycPowerEvFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (hB : KCat.{u} T (squareIdemSet T) B) :
    ycProdRealCat A (ycPowerRealCat hT A B hB) ⟶ B where
  toFun p := p.2.1 p.1
  map_le' p q := by
    change A.homVal p.1 q.1 ⊓ ycPowerHomVal p.2.1 q.2.1 ≤ B.homVal (p.2.1 p.1) (q.2.1 q.1)
    rw [inf_comm]
    exact ycPowerHomVal_inf_homVal_le p.2.1 q.2.1 p.1 q.1

/-- Evaluation application rule for `ycPowerEvFunctor`. -/
@[grind =] lemma ycPowerEvFunctor_apply {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (hB : KCat.{u} T (squareIdemSet T) B)
    (p : A.carrier × { f : A ⟶ B // IsYonedaContinuous f }) :
    ycPowerEvFunctor hT A B hB p = p.2.1 p.1 := rfl

/-- When $A$ is Yoneda complete and $B$ is a Yoneda complete $M$-category, the evaluation
$[0, 1]$-functor $\mathrm{ev} : (X, r) \times ([(X, r) \to (Y, s)], d_\Pi) \longrightarrow (Y, s)$
is Yoneda continuous. -/
theorem isYonedaContinuous_ycPowerEvFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B)
    (hYA : IsYonedaComplete A) (hYB : IsYonedaComplete B) :
    IsYonedaContinuous (ycPowerEvFunctor hT A B hB) :=
  (isYonedaContinuous_ycProd_iff hT hYA (isYonedaComplete_ycPowerRealCat hT hB hYB) _).mpr
    ⟨fun f ↦ f.2,
      fun x _ _ _ _ _ hF _ hH ↦ isYonedaLimit_apply_of_ycPowerRealCat hT hB hYB hF hH x⟩

/-- Bundled $M\text{-}\mathbf{YCCat}$ form of Yoneda continuity of evaluation $\mathrm{ev}$. -/
theorem MYCCat.isYonedaContinuous_ycPowerEvFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    (X Y : MYCCat.{u} T) :
    IsYonedaContinuous (ycPowerEvFunctor hT X.obj.obj Y.obj.obj Y.property) :=
  Papers.arxiv_2401_01071.isYonedaContinuous_ycPowerEvFunctor hT Y.property
    X.obj.isComplete Y.obj.isComplete

/-- Exponential transpose $[0, 1]$-functor $\hat{f} : (Z, t) \longrightarrow
([(X, r) \to (Y, s)], d_\Pi)$ of a Yoneda continuous $[0, 1]$-functor
$f : (X, r) \times (Z, t) \longrightarrow (Y, s)$, sending $z \mapsto f(-, z)$. -/
noncomputable def ycPowerTransposeFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    {A B Z : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B)
    (f : ycProdRealCat A Z ⟶ B) (hf : IsYonedaContinuous f) :
    Z ⟶ ycPowerRealCat hT A B hB where
  toFun z := ⟨ycProdInlAt A Z z ≫ f, (isYonedaContinuous_ycProdInlAt hT A Z z).comp hf⟩
  map_le' z₁ z₂ := le_iInf fun x ↦ le_iInf fun y ↦ le_himp_iff.mpr (by
    rw [inf_comm]
    exact RealCat.hom_map_le f (x, z₁) (y, z₂))

/-- Pointwise evaluation rule for `ycPowerTransposeFunctor`. -/
@[grind =] lemma ycPowerTransposeFunctor_apply {T : TNorm} (hT : IsContinuousTNorm T)
    {A B Z : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B)
    (f : ycProdRealCat A Z ⟶ B) (hf : IsYonedaContinuous f) (z : Z.carrier) (x : A.carrier) :
    (ycPowerTransposeFunctor hT hB f hf z).1 x = f (x, z) := rfl

/-- The exponential transpose $\hat{f} : (Z, t) \longrightarrow ([(X, r) \to (Y, s)], d_\Pi)$ of
any Yoneda continuous $[0, 1]$-functor $f : (X, r) \times (Z, t) \longrightarrow (Y, s)$ into an
$M$-category $B$ is Yoneda continuous. -/
theorem isYonedaContinuous_ycPowerTransposeFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    {A B Z : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B)
    (f : ycProdRealCat A Z ⟶ B) (hf : IsYonedaContinuous f) :
    IsYonedaContinuous (ycPowerTransposeFunctor hT hB f hf) :=
  fun _ _ _ _ z hz a ha ↦
    isYonedaLimit_ycPowerRealCat_of_pointwise hT hB
      (RealFunctor.isForwardCauchy_comp (ycPowerTransposeFunctor hT hB f hf) hz)
      (ycPowerTransposeFunctor hT hB f hf a)
      (fun x ↦ ((isYonedaContinuous_ycProdInrAt hT A Z x).comp hf) z hz a ha)

/-- Bundled $M\text{-}\mathbf{YCCat}$ form of Yoneda continuity of exponential transposition
$\hat{f}$. -/
theorem MYCCat.isYonedaContinuous_ycPowerTransposeFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    (X Y Z : MYCCat.{u} T) (f : ycProdRealCat X.obj.obj Z.obj.obj ⟶ Y.obj.obj)
    (hf : IsYonedaContinuous f) :
    IsYonedaContinuous (ycPowerTransposeFunctor hT Y.property f hf) :=
  Papers.arxiv_2401_01071.isYonedaContinuous_ycPowerTransposeFunctor hT Y.property f hf

end EvaluationAndTranspose

section CartesianClosedSubcategories

universe u

/-- Restriction of a `CartesianMonoidalCategory` structure to any monoidal full subcategory
`P.FullSubcategory`. -/
@[instance_reducible]
noncomputable def ycFullSubcategoryCartesianMonoidalCategory
    {C : Type (u + 1)} [Category.{u} C] [CartesianMonoidalCategory C]
    (P : ObjectProperty C) [P.IsMonoidal] :
    CartesianMonoidalCategory P.FullSubcategory where
  toMonoidalCategory := ObjectProperty.fullMonoidalSubcategory P
  isTerminalTensorUnit := Limits.IsTerminal.ofUniqueHom
    (fun X ↦ ObjectProperty.homMk (CartesianMonoidalCategory.toUnit X.1))
    (fun _ _ ↦ by ext1; apply CartesianMonoidalCategory.toUnit_unique)
  fst X Y := ObjectProperty.homMk (CartesianMonoidalCategory.fst X.1 Y.1)
  snd X Y := ObjectProperty.homMk (CartesianMonoidalCategory.snd X.1 Y.1)
  tensorProductIsBinaryProduct X Y :=
    Limits.BinaryFan.IsLimit.mk _
      (fun f g ↦ ObjectProperty.homMk (CartesianMonoidalCategory.lift f.hom g.hom))
      (fun f g ↦ by ext1; exact CartesianMonoidalCategory.lift_fst f.hom g.hom)
      (fun f g ↦ by ext1; exact CartesianMonoidalCategory.lift_snd f.hom g.hom)
      (fun f g m hf hg ↦ by
        ext1
        exact CartesianMonoidalCategory.hom_ext _ _
          (by simpa using congrArg P.ι.map hf)
          (by simpa using congrArg P.ι.map hg))
  fst_def X Y := by ext1; exact CartesianMonoidalCategory.fst_def X.1 Y.1
  snd_def X Y := by ext1; exact CartesianMonoidalCategory.snd_def X.1 Y.1

/-- Criterion for `P : ObjectProperty (YCCat T)` to be closed under the terminal object and binary
cartesian products in `YCCat T`. -/
lemma ycIsMonoidal_of_unit_and_prod {T : TNorm} (hT : IsContinuousTNorm T)
    (P : ObjectProperty (YCCat.{u} T))
    (hUnit : P ⟨ycTerminalRealCat.{u} T, isYonedaComplete_ycTerminalRealCat T⟩)
    (hProd : ∀ {X Y : YCCat.{u} T}, P X → P Y → P (yccatProdObj hT X Y)) :
    let : CartesianMonoidalCategory (YCCat.{u} T) := yccatCartesianMonoidalCategory.{u} hT
    P.IsMonoidal :=
  let : CartesianMonoidalCategory (YCCat.{u} T) := yccatCartesianMonoidalCategory.{u} hT
  { prop_unit := hUnit
    prop_tensor := fun _ _ hX hY ↦ hProd hX hY }

/-- Power object $([X \to Y], d_\Pi)$ bundled as an object of `YCCat.{u} T` when $Y$ is an
$M$-category. -/
noncomputable def ycPowerObjInYCCat {T : TNorm} (hT : IsContinuousTNorm T)
    (X Y : YCCat.{u} T) (hMY : KCat.{u} T (squareIdemSet T) Y.obj) : YCCat.{u} T :=
  ⟨ycPowerRealCat hT X.obj Y.obj hMY, isYonedaComplete_ycPowerRealCat hT hMY Y.isComplete⟩

/-- Covariant postcomposition morphism $([X \to Y_1], d_\Pi) \longrightarrow ([X \to Y_2], d_\Pi)$
in `YCCat.{u} T` along a morphism $k : Y_1 \longrightarrow Y_2$. -/
noncomputable def ycPowerPostcompHom {T : TNorm} (hT : IsContinuousTNorm T)
    (X : YCCat.{u} T) {Y₁ Y₂ : YCCat.{u} T}
    (hMY₁ : KCat.{u} T (squareIdemSet T) Y₁.obj)
    (hMY₂ : KCat.{u} T (squareIdemSet T) Y₂.obj)
    (k : Y₁ ⟶ Y₂) :
    ycPowerObjInYCCat hT X Y₁ hMY₁ ⟶ ycPowerObjInYCCat hT X Y₂ hMY₂ where
  hom :=
    { toFun := fun g ↦ ⟨g.1 ≫ k.hom, g.2.comp k.isContinuous⟩
      map_le' := fun g₁ g₂ ↦ le_iInf fun x ↦ le_iInf fun y ↦ le_himp_iff.mpr
        ((ycPowerHomVal_inf_homVal_le g₁.1 g₂.1 x y).trans
          (RealCat.hom_map_le k.hom (g₁.1 x) (g₂.1 y))) }
  isContinuous := fun _ _ _ _ _ hF G hG ↦
    isYonedaLimit_ycPowerRealCat_of_pointwise hT hMY₂
      (RealFunctor.isForwardCauchy_comp _ hF)
      ⟨G.1 ≫ k.hom, G.2.comp k.isContinuous⟩
      (fun x ↦ k.isContinuous _
        (isForwardCauchy_apply_of_ycHomRealCat
          (isForwardCauchy_ycHomRealCat_of_ycPowerRealCat hT hMY₁ hF) x)
        (G.1 x)
        (isYonedaLimit_apply_of_ycPowerRealCat hT hMY₁ Y₁.isComplete hF hG x))

/-- Internal hom functor $([X \to -], d_\Pi)$ on any full subcategory `P.FullSubcategory` of
`YCCat.{u} T` contained in $M\text{-}\mathbf{YCCat}$ and closed under `ycPowerObjInYCCat`. -/
noncomputable def ycSubcategoryIHomFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    (P : ObjectProperty (YCCat.{u} T))
    (hPM : P ≤ kYCCatProp.{u} T (squareIdemSet T))
    (hPow : ∀ {X Y : YCCat.{u} T}, P X → ∀ hY : P Y,
      P (ycPowerObjInYCCat hT X Y (hPM Y hY)))
    (X : P.FullSubcategory) :
    P.FullSubcategory ⥤ P.FullSubcategory where
  obj Y := ⟨ycPowerObjInYCCat hT X.obj Y.obj (hPM Y.obj Y.property), hPow X.property Y.property⟩
  map {Y₁ Y₂} k := ObjectProperty.homMk
    (ycPowerPostcompHom hT X.obj (hPM Y₁.obj Y₁.property) (hPM Y₂.obj Y₂.property) k.hom)
  map_id _ := by
    ext1; apply YCCat.hom_ext; intro g; apply Subtype.ext; apply RealCat.hom_ext; intro x; rfl
  map_comp _ _ := by
    ext1; apply YCCat.hom_ext; intro g; apply Subtype.ext; apply RealCat.hom_ext; intro x; rfl

/-- General `MonoidalClosed` constructor for any full subcategory `P.FullSubcategory` of
`YCCat.{u} T` contained in $M\text{-}\mathbf{YCCat}$ and closed under finite products and
$([X \to Y], d_\Pi)$. -/
@[instance_reducible]
noncomputable def ycFullSubcategoryMonoidalClosed {T : TNorm} (hT : IsContinuousTNorm T)
    (P : ObjectProperty (YCCat.{u} T))
    (hPM : P ≤ kYCCatProp.{u} T (squareIdemSet T))
    (hUnit : P ⟨ycTerminalRealCat.{u} T, isYonedaComplete_ycTerminalRealCat T⟩)
    (hProd : ∀ {X Y : YCCat.{u} T}, P X → P Y → P (yccatProdObj hT X Y))
    (hPow : ∀ {X Y : YCCat.{u} T}, P X → ∀ hY : P Y,
      P (ycPowerObjInYCCat hT X Y (hPM Y hY))) :
    let : CartesianMonoidalCategory (YCCat.{u} T) := yccatCartesianMonoidalCategory.{u} hT
    let : P.IsMonoidal := ycIsMonoidal_of_unit_and_prod hT P hUnit hProd
    MonoidalClosed P.FullSubcategory :=
  let : CartesianMonoidalCategory (YCCat.{u} T) := yccatCartesianMonoidalCategory.{u} hT
  let : P.IsMonoidal := ycIsMonoidal_of_unit_and_prod hT P hUnit hProd
  { closed := fun X ↦
      let ihomF := ycSubcategoryIHomFunctor hT P hPM hPow X
      let evHom (Y : P.FullSubcategory) : X ⊗ ihomF.obj Y ⟶ Y :=
        ObjectProperty.homMk
          ⟨ycPowerEvFunctor hT X.obj.obj Y.obj.obj (hPM Y.obj Y.property),
            isYonedaContinuous_ycPowerEvFunctor hT (hPM Y.obj Y.property)
              X.obj.isComplete Y.obj.isComplete⟩
      let curryHom {Z Y : P.FullSubcategory} (f : X ⊗ Z ⟶ Y) : Z ⟶ ihomF.obj Y :=
        ObjectProperty.homMk
          ⟨ycPowerTransposeFunctor hT (hPM Y.obj Y.property) f.hom.hom f.hom.isContinuous,
            isYonedaContinuous_ycPowerTransposeFunctor hT (hPM Y.obj Y.property)
              f.hom.hom f.hom.isContinuous⟩
      { rightAdj := ihomF
        adj := Adjunction.mkOfHomEquiv
          { homEquiv := fun Z Y ↦
              { toFun := fun f ↦ curryHom f
                invFun := fun g ↦ (X ◁ g) ≫ evHom Y
                left_inv := fun _ ↦ by ext1; apply YCCat.hom_ext; intro p; rfl
                right_inv := fun _ ↦ by
                  ext1; apply YCCat.hom_ext; intro z; apply Subtype.ext
                  apply RealCat.hom_ext; intro x; rfl }
            homEquiv_naturality_left_symm := fun _ _ ↦ by ext1; apply YCCat.hom_ext; intro p; rfl
            homEquiv_naturality_right := fun _ _ ↦ by
              ext1; apply YCCat.hom_ext; intro z; apply Subtype.ext
              apply RealCat.hom_ext; intro x; rfl } } }

/-- Chosen finite products (`CartesianMonoidalCategory`) on $K\text{-}\mathbf{YCCat}$ for any
continuous t-norm $T$ and any complete subquantale $(K, T, 1)$ of $([0, 1], T, 1)$. -/
@[instance_reducible]
noncomputable def kyccatCartesianMonoidalCategory {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) :
    CartesianMonoidalCategory (KYCCat.{u} T K) :=
  let : CartesianMonoidalCategory (YCCat.{u} T) := yccatCartesianMonoidalCategory.{u} hT
  let : (kYCCatProp.{u} T K).IsMonoidal :=
    ycIsMonoidal_of_unit_and_prod hT (kYCCatProp.{u} T K)
      (fun _ _ ↦ hK.toCompleteSublattice.top_mem)
      (fun hX hY p q ↦ hK.toCompleteSublattice.infClosed (hX p.1 q.1) (hY p.2 q.2))
  ycFullSubcategoryCartesianMonoidalCategory (kYCCatProp.{u} T K)

/-- Cartesian closed structure (`MonoidalClosed` over `kyccatCartesianMonoidalCategory`) on
$K\text{-}\mathbf{YCCat}$ whenever $(K, T, 1)$ is a complete subquantale contained in $M$. -/
@[instance_reducible]
noncomputable def kyccatMonoidalClosed {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) (hKM : K ⊆ squareIdemSet T) :
    let : MonoidalCategory (KYCCat.{u} T K) :=
      (kyccatCartesianMonoidalCategory.{u} hT hK).toMonoidalCategory
    MonoidalClosed (KYCCat.{u} T K) :=
  ycFullSubcategoryMonoidalClosed hT (kYCCatProp.{u} T K)
    (fun _ hX x y ↦ hKM (hX x y))
    (fun _ _ ↦ hK.toCompleteSublattice.top_mem)
    (fun hX hY p q ↦ hK.toCompleteSublattice.infClosed (hX p.1 q.1) (hY p.2 q.2))
    (fun _ hY f g ↦ ycPowerHomVal_mem hK hY f.1 g.1)

/-- Chosen finite products (`CartesianMonoidalCategory`) on $M\text{-}\mathbf{YCCat}$ for a
continuous t-norm $T$. -/
@[instance_reducible]
noncomputable def myccatCartesianMonoidalCategory {T : TNorm} (hT : IsContinuousTNorm T) :
    CartesianMonoidalCategory (MYCCat.{u} T) :=
  kyccatCartesianMonoidalCategory.{u} hT (isCompleteSubquantale_squareIdemSet hT)

/-- Typeclass instance of `CartesianMonoidalCategory (MYCCat.{u} T)` when
`Fact (IsContinuousTNorm T)` is available. -/
noncomputable instance instCartesianMonoidalCategoryMYCCat (T : TNorm)
    [hT : Fact (IsContinuousTNorm T)] : CartesianMonoidalCategory (MYCCat.{u} T) :=
  myccatCartesianMonoidalCategory.{u} hT.out

/-- Cartesian closed structure (`MonoidalClosed`) on $M\text{-}\mathbf{YCCat}$ for any continuous
t-norm $T$. -/
@[instance_reducible]
noncomputable def myccatMonoidalClosed {T : TNorm} (hT : IsContinuousTNorm T) :
    let : MonoidalCategory (MYCCat.{u} T) :=
      (myccatCartesianMonoidalCategory.{u} hT).toMonoidalCategory
    MonoidalClosed (MYCCat.{u} T) :=
  kyccatMonoidalClosed.{u} hT (isCompleteSubquantale_squareIdemSet hT) Set.Subset.rfl

/-- Typeclass instance of `MonoidalClosed (MYCCat.{u} T)` when `Fact (IsContinuousTNorm T)` is
available, witnessing that $M\text{-}\mathbf{YCCat}$ is cartesian closed. -/
noncomputable instance instMonoidalClosedMYCCat (T : TNorm)
    [hT : Fact (IsContinuousTNorm T)] : MonoidalClosed (MYCCat.{u} T) :=
  myccatMonoidalClosed.{u} hT.out

/-- Symmetry of $d_\Pi(f, g) = d_\Pi(g, f)$ whenever both $(X, r)$ and $(Y, s)$ are symmetric
$[0, 1]$-categories. -/
theorem ycPowerHomVal_symm {T : TNorm} {A B : RealCat.{u} T}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (f g : A ⟶ B) :
    ycPowerHomVal f g = ycPowerHomVal g f := by
  calc
    ycPowerHomVal f g
      = ⨅ (x : A.carrier) (y : A.carrier), A.homVal x y ⇨ B.homVal (f x) (g y) := rfl
    _ = ⨅ (x : A.carrier) (y : A.carrier), A.homVal y x ⇨ B.homVal (g y) (f x) := by
          refine iInf_congr fun x ↦ iInf_congr fun y ↦ ?_
          rw [hA x y, hB (f x) (g y)]
    _ = ⨅ (y : A.carrier) (x : A.carrier), A.homVal y x ⇨ B.homVal (g y) (f x) := iInf_comm
    _ = ycPowerHomVal g f := rfl

/-- When $A$ and $B$ are symmetric $[0, 1]$-categories and $B$ is an $M$-category, the power
$[0, 1]$-category $([(X, r) \to (Y, s)], d_\Pi)$ is symmetric. -/
theorem isSymmetric_ycPowerRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hB : KCat.{u} T (squareIdemSet T) B)
    (hAsym : A.IsSymmetric) (hBsym : B.IsSymmetric) :
    (ycPowerRealCat hT A B hB).IsSymmetric :=
  fun f g ↦ ycPowerHomVal_symm hAsym hBsym f.1 g.1

/-- Object property cutting out symmetric Yoneda complete $K$-categories inside $\mathbf{YCCat}$. -/
def symKYCCatProp (T : TNorm) (K : Set I) : ObjectProperty (YCCat.{u} T) :=
  fun X ↦ KCat.{u} T K X.obj ∧ X.obj.IsSymmetric

/-- Unfolding characterization of `symKYCCatProp`. -/
@[simp, grind =] lemma symKYCCatProp_iff {T : TNorm} {K : Set I} {X : YCCat.{u} T} :
    symKYCCatProp.{u} T K X ↔ KCat.{u} T K X.obj ∧ X.obj.IsSymmetric := Iff.rfl

/-- Category of all symmetric Yoneda complete $K$-categories and Yoneda continuous
$[0, 1]$-functors. -/
abbrev SymKYCCat (T : TNorm) (K : Set I) : Type (u + 1) :=
  (symKYCCatProp.{u} T K).FullSubcategory

/-- Chosen finite products (`CartesianMonoidalCategory`) on `SymKYCCat.{u} T K` for any continuous
t-norm $T$ and complete subquantale $K$. -/
@[instance_reducible]
noncomputable def symKYCCatCartesianMonoidalCategory {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) :
    CartesianMonoidalCategory (SymKYCCat.{u} T K) :=
  let : CartesianMonoidalCategory (YCCat.{u} T) := yccatCartesianMonoidalCategory.{u} hT
  let : (symKYCCatProp.{u} T K).IsMonoidal :=
    ycIsMonoidal_of_unit_and_prod hT (symKYCCatProp.{u} T K)
      ⟨fun _ _ ↦ hK.toCompleteSublattice.top_mem, fun _ _ ↦ rfl⟩
      (fun ⟨hXK, hXS⟩ ⟨hYK, hYS⟩ ↦
        ⟨fun p q ↦ hK.toCompleteSublattice.infClosed (hXK p.1 q.1) (hYK p.2 q.2),
          fun p q ↦ congrArg₂ (· ⊓ ·) (hXS p.1 q.1) (hYS p.2 q.2)⟩)
  ycFullSubcategoryCartesianMonoidalCategory (symKYCCatProp.{u} T K)

/-- Cartesian closed structure (`MonoidalClosed`) on `SymKYCCat.{u} T K` whenever $(K, T, 1)$ is a
complete subquantale contained in $M$. -/
@[instance_reducible]
noncomputable def symKYCCatMonoidalClosed {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) (hKM : K ⊆ squareIdemSet T) :
    let : MonoidalCategory (SymKYCCat.{u} T K) :=
      (symKYCCatCartesianMonoidalCategory.{u} hT hK).toMonoidalCategory
    MonoidalClosed (SymKYCCat.{u} T K) :=
  ycFullSubcategoryMonoidalClosed hT (symKYCCatProp.{u} T K)
    (fun _ hX x y ↦ hKM (hX.1 x y))
    ⟨fun _ _ ↦ hK.toCompleteSublattice.top_mem, fun _ _ ↦ rfl⟩
    (fun ⟨hXK, hXS⟩ ⟨hYK, hYS⟩ ↦
      ⟨fun p q ↦ hK.toCompleteSublattice.infClosed (hXK p.1 q.1) (hYK p.2 q.2),
        fun p q ↦ congrArg₂ (· ⊓ ·) (hXS p.1 q.1) (hYS p.2 q.2)⟩)
    (fun ⟨_, hXS⟩ ⟨hYK, hYS⟩ ↦
      ⟨fun f g ↦ ycPowerHomVal_mem hK hYK f.1 g.1,
        isSymmetric_ycPowerRealCat hT (fun x y ↦ hKM (hYK x y)) hXS hYS⟩)

/-- If $(K, T, 1)$ is a complete subquantale contained in $M$, then both $K^2$ and $K_\Delta$ are
suitable subsets of $[0, 1]^2$ contained in $M^2$. -/
theorem ycSuitableSubset_prod_and_diagSet_subset {T : TNorm} {K : Set I}
    (hK : IsCompleteSubquantale T K) (hKM : K ⊆ squareIdemSet T) :
    IsSuitableSubset T (K ×ˢ K) ∧ K ×ˢ K ⊆ squareIdemSet T ×ˢ squareIdemSet T ∧
      IsSuitableSubset T (diagSet K) ∧ diagSet K ⊆ squareIdemSet T ×ˢ squareIdemSet T :=
  ⟨isSuitableSubset_prod hK, Set.prod_mono hKM hKM,
    isSuitableSubset_diagSet hK, fun _ ⟨heq, hp⟩ ↦ ⟨hKM hp, heq ▸ hKM hp⟩⟩

/-- Object property $\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_S$ inside `YCCat.{u} T` cut out
by $S \subseteq [0, 1]^2$. -/
def ycRealCatSubProp (T : TNorm) (S : Set (I × I)) : ObjectProperty (YCCat.{u} T) :=
  fun X ↦ realCatSubconstruct.{u} T S X.obj

/-- Unfolding characterization of `ycRealCatSubProp`. -/
@[simp, grind =] lemma ycRealCatSubProp_iff {T : TNorm} {S : Set (I × I)} {X : YCCat.{u} T} :
    ycRealCatSubProp.{u} T S X ↔ realCatSubconstruct.{u} T S X.obj := Iff.rfl

/-- Bundled full subcategory $\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_S$. -/
abbrev YCRealCatSub (T : TNorm) (S : Set (I × I)) : Type (u + 1) :=
  (ycRealCatSubProp.{u} T S).FullSubcategory

/-- Identification $\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K^2} = K\text{-}\mathbf{YCCat}$
at the level of object properties on `YCCat`. -/
@[simp] theorem ycRealCatSubProp_prod_eq (T : TNorm) (K : Set I) :
    ycRealCatSubProp.{u} T (K ×ˢ K) = kYCCatProp.{u} T K := by
  ext X
  exact ⟨fun h x y ↦ (h x y).1, fun h x y ↦ ⟨h x y, h y x⟩⟩

/-- Identification $\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K_\Delta} =
\mathrm{SymKYCCat}(T, K)$ at the level of object properties on `YCCat`. -/
@[simp] theorem ycRealCatSubProp_diagSet_eq (T : TNorm) (K : Set I) :
    ycRealCatSubProp.{u} T (diagSet K) = symKYCCatProp.{u} T K := by
  ext X
  exact realCatSubconstruct_diagSet_iff X.obj

/-- Chosen finite products (`CartesianMonoidalCategory`) on
$\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K^2}$. -/
@[instance_reducible]
noncomputable def ycRealCatSubProdCartesianMonoidalCategory {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) :
    CartesianMonoidalCategory (YCRealCatSub.{u} T (K ×ˢ K)) :=
  let : CartesianMonoidalCategory (YCCat.{u} T) := yccatCartesianMonoidalCategory.{u} hT
  let : (ycRealCatSubProp.{u} T (K ×ˢ K)).IsMonoidal :=
    ycIsMonoidal_of_unit_and_prod hT (ycRealCatSubProp.{u} T (K ×ˢ K))
      (fun _ _ ↦ ⟨hK.toCompleteSublattice.top_mem, hK.toCompleteSublattice.top_mem⟩)
      (fun hX hY p q ↦
        ⟨hK.toCompleteSublattice.infClosed (hX p.1 q.1).1 (hY p.2 q.2).1,
          hK.toCompleteSublattice.infClosed (hX q.1 p.1).1 (hY q.2 p.2).1⟩)
  ycFullSubcategoryCartesianMonoidalCategory (ycRealCatSubProp.{u} T (K ×ˢ K))

/-- Cartesian closed structure (`MonoidalClosed`) on
$\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K^2}$ whenever $(K, T, 1)$ is a complete
subquantale contained in $M$. -/
@[instance_reducible]
noncomputable def ycRealCatSubProdMonoidalClosed {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) (hKM : K ⊆ squareIdemSet T) :
    let : MonoidalCategory (YCRealCatSub.{u} T (K ×ˢ K)) :=
      (ycRealCatSubProdCartesianMonoidalCategory.{u} hT hK).toMonoidalCategory
    MonoidalClosed (YCRealCatSub.{u} T (K ×ˢ K)) :=
  ycFullSubcategoryMonoidalClosed hT (ycRealCatSubProp.{u} T (K ×ˢ K))
    (fun _ hX x y ↦ hKM (hX x y).1)
    (fun _ _ ↦ ⟨hK.toCompleteSublattice.top_mem, hK.toCompleteSublattice.top_mem⟩)
    (fun hX hY p q ↦
      ⟨hK.toCompleteSublattice.infClosed (hX p.1 q.1).1 (hY p.2 q.2).1,
        hK.toCompleteSublattice.infClosed (hX q.1 p.1).1 (hY q.2 p.2).1⟩)
    (fun _ hY f g ↦
      ⟨ycPowerHomVal_mem hK (fun x y ↦ (hY x y).1) f.1 g.1,
        ycPowerHomVal_mem hK (fun x y ↦ (hY x y).1) g.1 f.1⟩)

/-- Chosen finite products (`CartesianMonoidalCategory`) on
$\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K_\Delta}$. -/
@[instance_reducible]
noncomputable def ycRealCatSubDiagCartesianMonoidalCategory {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) :
    CartesianMonoidalCategory (YCRealCatSub.{u} T (diagSet K)) :=
  let : CartesianMonoidalCategory (YCCat.{u} T) := yccatCartesianMonoidalCategory.{u} hT
  let : (ycRealCatSubProp.{u} T (diagSet K)).IsMonoidal :=
    ycIsMonoidal_of_unit_and_prod hT (ycRealCatSubProp.{u} T (diagSet K))
      (fun _ _ ↦ ⟨rfl, hK.toCompleteSublattice.top_mem⟩)
      (fun hX hY p q ↦
        ⟨congrArg₂ (· ⊓ ·) (hX p.1 q.1).1 (hY p.2 q.2).1,
          hK.toCompleteSublattice.infClosed (hX p.1 q.1).2 (hY p.2 q.2).2⟩)
  ycFullSubcategoryCartesianMonoidalCategory (ycRealCatSubProp.{u} T (diagSet K))

/-- Cartesian closed structure (`MonoidalClosed`) on
$\mathbf{YCCat} \cap [0, 1]\text{-}\mathbf{Cat}_{K_\Delta}$ whenever $(K, T, 1)$ is a complete
subquantale contained in $M$. -/
@[instance_reducible]
noncomputable def ycRealCatSubDiagMonoidalClosed {T : TNorm} (hT : IsContinuousTNorm T)
    {K : Set I} (hK : IsCompleteSubquantale T K) (hKM : K ⊆ squareIdemSet T) :
    let : MonoidalCategory (YCRealCatSub.{u} T (diagSet K)) :=
      (ycRealCatSubDiagCartesianMonoidalCategory.{u} hT hK).toMonoidalCategory
    MonoidalClosed (YCRealCatSub.{u} T (diagSet K)) :=
  ycFullSubcategoryMonoidalClosed hT (ycRealCatSubProp.{u} T (diagSet K))
    (fun _ hX x y ↦ hKM (hX x y).2)
    (fun _ _ ↦ ⟨rfl, hK.toCompleteSublattice.top_mem⟩)
    (fun hX hY p q ↦
      ⟨congrArg₂ (· ⊓ ·) (hX p.1 q.1).1 (hY p.2 q.2).1,
        hK.toCompleteSublattice.infClosed (hX p.1 q.1).2 (hY p.2 q.2).2⟩)
    (fun hX hY f g ↦
      ⟨ycPowerHomVal_symm (fun x y ↦ (hX x y).1) (fun x y ↦ (hY x y).1) f.1 g.1,
        ycPowerHomVal_mem hK (fun x y ↦ (hY x y).2) f.1 g.1⟩)

end CartesianClosedSubcategories

section LukasiewiczAndOrdinalExamples

universe u

/-- Category $\mathrm{L}_3\text{-}\mathbf{YCCat}$ of Yoneda complete $\{0, 1/2, 1\}$-categories over
the Łukasiewicz triangular norm and Yoneda continuous $[0, 1]$-functors. -/
abbrev LukasiewiczThreeYCCat : Type (u + 1) :=
  KYCCat.{u} TNorm.lukasiewicz lukasiewiczThreeSet

/-- Chosen finite products (`CartesianMonoidalCategory`) on $M\text{-}\mathbf{YCCat}$ for the
Łukasiewicz t-norm, where $M = [0, 1/2] \cup \{1\}$. -/
@[instance_reducible]
noncomputable def lukasiewiczMYCCatCartesianMonoidalCategory :
    CartesianMonoidalCategory (MYCCat.{u} TNorm.lukasiewicz) :=
  myccatCartesianMonoidalCategory.{u} isContinuousTNorm_lukasiewicz

/-- Cartesian closed structure (`MonoidalClosed`) on $M\text{-}\mathbf{YCCat}$ for the Łukasiewicz
t-norm, where $M = [0, 1/2] \cup \{1\}$. -/
@[instance_reducible]
noncomputable def lukasiewiczMYCCatMonoidalClosed :
    let : MonoidalCategory (MYCCat.{u} TNorm.lukasiewicz) :=
      lukasiewiczMYCCatCartesianMonoidalCategory.{u}.toMonoidalCategory
    MonoidalClosed (MYCCat.{u} TNorm.lukasiewicz) :=
  myccatMonoidalClosed.{u} isContinuousTNorm_lukasiewicz

/-- Chosen finite products (`CartesianMonoidalCategory`) on $\mathrm{L}_3\text{-}\mathbf{YCCat}$
(Liu–Zhao, for $\mathrm{L}_3 = \{0, 1/2, 1\} \subseteq M$). -/
@[instance_reducible]
noncomputable def lukasiewiczThreeYCCatCartesianMonoidalCategory :
    CartesianMonoidalCategory LukasiewiczThreeYCCat.{u} :=
  kyccatCartesianMonoidalCategory.{u} isContinuousTNorm_lukasiewicz
    isCompleteSubquantale_lukasiewiczThreeSet

/-- Cartesian closed structure (`MonoidalClosed`) on $\mathrm{L}_3\text{-}\mathbf{YCCat}$ for the
Łukasiewicz t-norm. -/
@[instance_reducible]
noncomputable def lukasiewiczThreeYCCatMonoidalClosed :
    let : MonoidalCategory LukasiewiczThreeYCCat.{u} :=
      lukasiewiczThreeYCCatCartesianMonoidalCategory.{u}.toMonoidalCategory
    MonoidalClosed LukasiewiczThreeYCCat.{u} :=
  kyccatMonoidalClosed.{u} isContinuousTNorm_lukasiewicz
    isCompleteSubquantale_lukasiewiczThreeSet lukasiewiczThreeSet_subset_squareIdemSet

/-- Explicit witness $3/4 \in M \setminus \mathbf{Idm}_T$ for `exampleOrdinalTNorm`, demonstrating
that the square-idempotent quantale $(M, T, 1)$ need not have idempotent multiplication (hence need
not be a frame) even though $M\text{-}\mathbf{YCCat}$ is cartesian closed. -/
lemma ycThreeQuarters_mem_squareIdemSet_not_idemSet_exampleOrdinalTNorm :
    (⟨3 / 4, by norm_num⟩ : I) ∈ squareIdemSet exampleOrdinalTNorm ∧
      (⟨3 / 4, by norm_num⟩ : I) ∉ idemSet exampleOrdinalTNorm := by
  refine ⟨?_, ?_⟩
  · rw [squareIdemSet_exampleOrdinalTNorm]
    exact Or.inl ⟨Subtype.coe_le_coe.mp (by norm_num), le_rfl⟩
  · rw [idemSet_exampleOrdinalTNorm]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h) <;>
      { have hv := congrArg Subtype.val h; norm_num [Set.Icc.coe_zero, Set.Icc.coe_one] at hv }

/-- Chosen finite products (`CartesianMonoidalCategory`) on $M\text{-}\mathbf{YCCat}$ for the
two-block ordinal-sum t-norm `exampleOrdinalTNorm` with $M = [1/2, 3/4] \cup \{0, 1\}$. -/
@[instance_reducible]
noncomputable def exampleOrdinalMYCCatCartesianMonoidalCategory :
    CartesianMonoidalCategory (MYCCat.{u} exampleOrdinalTNorm) :=
  myccatCartesianMonoidalCategory.{u} isContinuousTNorm_exampleOrdinalTNorm

/-- Cartesian closed structure (`MonoidalClosed`) on $M\text{-}\mathbf{YCCat}$ for the non-frame
two-block ordinal-sum t-norm `exampleOrdinalTNorm`. -/
@[instance_reducible]
noncomputable def exampleOrdinalMYCCatMonoidalClosed :
    let : MonoidalCategory (MYCCat.{u} exampleOrdinalTNorm) :=
      exampleOrdinalMYCCatCartesianMonoidalCategory.{u}.toMonoidalCategory
    MonoidalClosed (MYCCat.{u} exampleOrdinalTNorm) :=
  myccatMonoidalClosed.{u} isContinuousTNorm_exampleOrdinalTNorm

/-- Concrete non-crisp two-point object in $\mathrm{L}_3\text{-}\mathbf{YCCat}$ with off-diagonal
hom-values $1/2$, witnessing non-degenerate inhabitation of $\mathrm{L}_3\text{-}\mathbf{YCCat}$ and
$M\text{-}\mathbf{YCCat}$ for the Łukasiewicz t-norm. -/
noncomputable def ycTwoPointHalfLukasiewiczObj : LukasiewiczThreeYCCat.{u} :=
  ⟨⟨twoPointRealCat.{u} TNorm.lukasiewicz ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩, by
      have : Finite (twoPointRealCat.{u} TNorm.lukasiewicz
          ⟨1 / 2, by norm_num⟩ ⟨1 / 2, by norm_num⟩).carrier :=
        inferInstanceAs (Finite (ULift.{u} (Fin 2)))
      exact isYonedaComplete_of_finite isContinuousTNorm_lukasiewicz _⟩,
    fun ⟨x⟩ ⟨y⟩ ↦ by
      fin_cases x <;> fin_cases y
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)⟩

/-- Concrete non-crisp, non-idempotent two-point object in
$M\text{-}\mathbf{YCCat}(\mathrm{exampleOrdinalTNorm})$ with off-diagonal hom-values $3/4 \in M
\setminus \mathbf{Idm}_T$. -/
noncomputable def ycTwoPointThreeQuartersExampleOrdinalObj : MYCCat.{u} exampleOrdinalTNorm :=
  ⟨⟨twoPointRealCat.{u} exampleOrdinalTNorm ⟨3 / 4, by norm_num⟩ ⟨3 / 4, by norm_num⟩, by
      have : Finite (twoPointRealCat.{u} exampleOrdinalTNorm
          ⟨3 / 4, by norm_num⟩ ⟨3 / 4, by norm_num⟩).carrier :=
        inferInstanceAs (Finite (ULift.{u} (Fin 2)))
      exact isYonedaComplete_of_finite isContinuousTNorm_exampleOrdinalTNorm _⟩,
    fun ⟨x⟩ ⟨y⟩ ↦ by
      fin_cases x <;> fin_cases y
      · exact one_mem_squareIdemSet exampleOrdinalTNorm
      · exact ycThreeQuarters_mem_squareIdemSet_not_idemSet_exampleOrdinalTNorm.1
      · exact ycThreeQuarters_mem_squareIdemSet_not_idemSet_exampleOrdinalTNorm.1
      · exact one_mem_squareIdemSet exampleOrdinalTNorm⟩

end LukasiewiczAndOrdinalExamples

end Papers.arxiv_2401_01071
