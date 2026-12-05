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
public import Papers.arxiv_2401_01071.YonedaComplete

import Mathlib.Order.CompleteLatticeIntervals

/-!
# Products, Tensor Products, and Monoidal Closed Structure on $\mathbf{YCCat}$

This module formalizes pointwise Yoneda limits of Yoneda continuous $[0, 1]$-functors, separate
versus joint Yoneda continuity on tensor and cartesian products, finite products on
$\mathbf{YCCat}$, and the monoidal closed structure on $(\mathbf{YCCat}, \otimes, \mathbb{1})$ and
on $(\mathbf{A} \cap \mathbf{YCCat}, \otimes, \mathbb{1})$ for stable subconstructs $\mathbf{A}$
of $[0, 1]\text{-}\mathbf{Cat}$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01071.ycHomVal`, `Papers.arxiv_2401_01071.ycHomRealCat`,
  `Papers.arxiv_2401_01071.ycEvalAt`,
  `Papers.arxiv_2401_01071.pointwiseYonedaLimFunctor`,
  `Papers.arxiv_2401_01071.isYonedaContinuous_pointwiseYonedaLimFunctor`,
  `Papers.arxiv_2401_01071.isYonedaLimit_ycHomRealCat_of_pointwise`,
  `Papers.arxiv_2401_01071.isYonedaComplete_ycHomRealCat`.
- `Papers.arxiv_2401_01071.ycTerminalRealCat`,
  `Papers.arxiv_2401_01071.ycTensorRealCat`,
  `Papers.arxiv_2401_01071.isYonedaLimit_ycTensorRealCat`,
  `Papers.arxiv_2401_01071.isYonedaComplete_ycTensorRealCat`,
  `Papers.arxiv_2401_01071.ycProdRealCat`,
  `Papers.arxiv_2401_01071.isYonedaLimit_ycProdRealCat`,
  `Papers.arxiv_2401_01071.isYonedaComplete_ycProdRealCat`,
  `Papers.arxiv_2401_01071.IsSeparatelyYonedaContinuous`,
  `Papers.arxiv_2401_01071.isYonedaContinuous_ycProd_iff`,
  `Papers.arxiv_2401_01071.YCCat.isYonedaContinuous_prod_iff`,
  `Papers.arxiv_2401_01071.isYonedaContinuous_ycTensor_iff`.
- `Papers.arxiv_2401_01071.instCartesianMonoidalCategoryYCCat`,
  `Papers.arxiv_2401_01071.TensorYCCat`,
  `Papers.arxiv_2401_01071.instMonoidalCategoryTensorYCCat`,
  `Papers.arxiv_2401_01071.instMonoidalClosedTensorYCCat`,
  `Papers.arxiv_2401_01071.ycInterSubconstruct`,
  `Papers.arxiv_2401_01071.isMonoidal_ycInterSubconstruct`,
  `Papers.arxiv_2401_01071.isMonoidalClosed_ycInterSubconstruct`,
  `Papers.arxiv_2401_01071.monoidalClosed_ycInterSubconstruct`.

## Source correspondence

From `main.tex` (`arXiv:2401.01071`, `v1`):

- Pointwise limit of Yoneda continuous $[0, 1]$-functors (lines 876–878, citing Lai–Zhang 2006) &
  Proposition 5.3 (lines 842–846): `ycHomRealCat`, `pointwiseYonedaLimFunctor`,
  `isYonedaContinuous_pointwiseYonedaLimFunctor`, `isYonedaLimit_ycHomRealCat_of_pointwise`,
  `isYonedaComplete_ycHomRealCat`, `ycTensorRealCat`, `isYonedaComplete_ycTensorRealCat`,
  `TensorYCCat`, `instMonoidalCategoryTensorYCCat`, `instMonoidalClosedTensorYCCat`.
- Proposition 5.4 (lines 848–854): `ycInterSubconstruct`,
  `isMonoidal_ycInterSubconstruct`, `isMonoidalClosed_ycInterSubconstruct`,
  `monoidalClosed_ycInterSubconstruct`.
- Proposition 5.5 (`\label{product}`, lines 856–858) & Proposition 5.12 (`\label{separate}`,
  lines 977–982): `ycProdRealCat`, `isYonedaComplete_ycProdRealCat`,
  `IsSeparatelyYonedaContinuous`, `isYonedaContinuous_ycProd_iff`,
  `YCCat.isYonedaContinuous_prod_iff`, `instCartesianMonoidalCategoryYCCat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open CategoryTheory MonoidalCategory unitInterval

section PointwiseLimitsAndFunctionSpace

universe u v

/-- Pointwise enrichment hom-value $d_\otimes(f, g) = \bigwedge_{x \in X} s(f(x), g(x))$ between
$[0, 1]$-functors $f, g : A \longrightarrow B$. -/
noncomputable def ycHomVal {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) : I :=
  ⨅ x : A.carrier, B.homVal (f x) (g x)

/-- Definitional expansion of `ycHomVal`. -/
lemma ycHomVal_def {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) :
    ycHomVal f g = ⨅ x : A.carrier, B.homVal (f x) (g x) := rfl

/-- Pointwise bound $d_\otimes(f, g) \le s(f(x), g(x))$. -/
lemma ycHomVal_le {T : TNorm} {A B : RealCat.{u} T} (f g : A ⟶ B) (x : A.carrier) :
    ycHomVal f g ≤ B.homVal (f x) (g x) :=
  iInf_le (fun z : A.carrier ↦ B.homVal (f z) (g z)) x

/-- The $[0, 1]$-category $([(X, r) \to (Y, s)], d_\otimes)$ of all Yoneda continuous
$[0, 1]$-functors from $A$ to $B$. -/
noncomputable def ycHomRealCat {T : TNorm} (A B : RealCat.{u} T) : RealCat.{u} T where
  carrier := { f : A ⟶ B // IsYonedaContinuous f }
  homVal f g := ycHomVal f.1 g.1
  refl' f := le_antisymm le_one' (le_iInf fun x ↦ (B.refl (f.1 x)).ge)
  trans' f g h := le_iInf fun x ↦
    (T.mono (ycHomVal_le g.1 h.1 x) (ycHomVal_le f.1 g.1 x)).trans
      (B.trans (f.1 x) (g.1 x) (h.1 x))

@[simp, grind =] lemma ycHomRealCat_carrier {T : TNorm} (A B : RealCat.{u} T) :
    (ycHomRealCat A B).carrier = { f : A ⟶ B // IsYonedaContinuous f } := rfl
@[simp, grind =] lemma ycHomRealCat_homVal {T : TNorm} (A B : RealCat.{u} T)
    (f g : { f : A ⟶ B // IsYonedaContinuous f }) :
    (ycHomRealCat A B).homVal f g = ycHomVal f.1 g.1 := rfl

/-- Evaluation at $x \in A$ as a $[0, 1]$-functor $([(X, r) \to (Y, s)], d_\otimes) \longrightarrow
(Y, s)$. -/
noncomputable def ycEvalAt {T : TNorm} (A B : RealCat.{u} T) (x : A.carrier) :
    ycHomRealCat A B ⟶ B where
  toFun f := f.1 x
  map_le' f g := ycHomVal_le f.1 g.1 x

/-- If $F : D \to [(X, r) \to (Y, s)]$ is forward Cauchy in `ycHomRealCat A B`, then for each
$x \in A$ the pointwise net $i \mapsto F_i(x)$ is forward Cauchy in $B$. -/
lemma isForwardCauchy_apply_of_ycHomRealCat {T : TNorm} {A B : RealCat.{u} T}
    {D : Type v} [Preorder D] {F : D → (ycHomRealCat A B).carrier}
    (hF : IsForwardCauchy (ycHomRealCat A B) F) (x : A.carrier) :
    IsForwardCauchy B (fun i ↦ (F i).1 x) :=
  RealFunctor.isForwardCauchy_comp (ycEvalAt A B x) hF

private lemma cauchyTail_ycHom_le_homVal_lim {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {F : D → { f : A ⟶ B // IsYonedaContinuous f }}
    {fn : A.carrier → B.carrier}
    (hlim : ∀ x : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 x) (fn x))
    {i j : D} (hij : i ≤ j) (x : A.carrier) :
    cauchyTail (ycHomRealCat A B) F i ≤ B.homVal ((F j).1 x) (fn x) := by
  calc
    cauchyTail (ycHomRealCat A B) F i
      ≤ ⨅ (k : D) (_ : j ≤ k), B.homVal ((F j).1 x) ((F k).1 x) :=
        le_iInf₂ fun k hjk ↦
          (cauchyTail_le (ycHomRealCat A B) F hij hjk).trans (ycHomVal_le (F j).1 (F k).1 x)
    _ ≤ ⨆ m : D, ⨅ (k : D) (_ : m ≤ k), B.homVal ((F j).1 x) ((F k).1 x) :=
        le_iSup (fun m : D ↦ ⨅ (k : D) (_ : m ≤ k), B.homVal ((F j).1 x) ((F k).1 x)) j
    _ ≤ B.homVal ((F j).1 x) (fn x) := (hlim x).iSup_iInf_homVal_le hT ((F j).1 x)

/-- Pointwise Yoneda limit of a forward Cauchy net in $([(X, r) \to (Y, s)], d_\otimes)$ is a
$[0, 1]$-functor $A \longrightarrow B$ (Lai–Zhang). -/
def pointwiseYonedaLimFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {F : D → { f : A ⟶ B // IsYonedaContinuous f }}
    (hF : IsForwardCauchy (ycHomRealCat A B) F)
    {fn : A.carrier → B.carrier}
    (hlim : ∀ x : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 x) (fn x)) :
    A ⟶ B where
  toFun := fn
  map_le' x₁ x₂ := by
    rw [(hlim x₁) (fn x₂)]
    have hstep : ∀ i : D,
        T (cauchyTail (ycHomRealCat A B) F i) (A.homVal x₁ x₂) ≤
          ⨅ (j : D) (_ : i ≤ j), B.homVal ((F j).1 x₁) (fn x₂) := by
      intro i
      refine le_iInf₂ fun j hij ↦ ?_
      have hleK : ∀ k : D, j ≤ k →
          T (cauchyTail (ycHomRealCat A B) F i) (A.homVal x₁ x₂) ≤
            B.homVal ((F j).1 x₁) ((F k).1 x₂) := by
        intro k hjk
        have hc : cauchyTail (ycHomRealCat A B) F i ≤ B.homVal ((F j).1 x₂) ((F k).1 x₂) :=
          (cauchyTail_le (ycHomRealCat A B) F hij hjk).trans (ycHomVal_le (F j).1 (F k).1 x₂)
        exact (T.mono hc (RealCat.hom_map_le (F j).1 x₁ x₂)).trans
          (B.trans ((F j).1 x₁) ((F j).1 x₂) ((F k).1 x₂))
      calc
        T (cauchyTail (ycHomRealCat A B) F i) (A.homVal x₁ x₂)
          ≤ ⨅ (k : D) (_ : j ≤ k), B.homVal ((F j).1 x₁) ((F k).1 x₂) := le_iInf₂ hleK
        _ ≤ ⨆ m : D, ⨅ (k : D) (_ : m ≤ k), B.homVal ((F j).1 x₁) ((F k).1 x₂) :=
            le_iSup (fun m : D ↦ ⨅ (k : D) (_ : m ≤ k), B.homVal ((F j).1 x₁) ((F k).1 x₂)) j
        _ ≤ B.homVal ((F j).1 x₁) (fn x₂) := (hlim x₂).iSup_iInf_homVal_le hT ((F j).1 x₁)
    have hF' : (⨆ i : D, cauchyTail (ycHomRealCat A B) F i) = 1 := hF
    calc
      A.homVal x₁ x₂
        = T 1 (A.homVal x₁ x₂) := (T.one_left _).symm
      _ = T (⨆ i : D, cauchyTail (ycHomRealCat A B) F i) (A.homVal x₁ x₂) := by rw [← hF']
      _ = ⨆ i : D, T (cauchyTail (ycHomRealCat A B) F i) (A.homVal x₁ x₂) := hT.iSup_mul _ _
      _ ≤ ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), B.homVal ((F j).1 x₁) (fn x₂) := iSup_mono hstep

@[simp, grind =] lemma pointwiseYonedaLimFunctor_apply {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {F : D → { f : A ⟶ B // IsYonedaContinuous f }}
    (hF : IsForwardCauchy (ycHomRealCat A B) F)
    {fn : A.carrier → B.carrier}
    (hlim : ∀ x : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 x) (fn x))
    (x : A.carrier) :
    pointwiseYonedaLimFunctor hT hF hlim x = fn x := rfl

/-- Pointwise Yoneda limit of a forward Cauchy net of Yoneda continuous $[0, 1]$-functors in
$([(X, r) \to (Y, s)], d_\otimes)$ is itself Yoneda continuous (Lai–Zhang). -/
theorem isYonedaContinuous_pointwiseYonedaLimFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {F : D → { f : A ⟶ B // IsYonedaContinuous f }}
    (hF : IsForwardCauchy (ycHomRealCat A B) F)
    {fn : A.carrier → B.carrier}
    (hlim : ∀ x : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 x) (fn x)) :
    IsYonedaContinuous (pointwiseYonedaLimFunctor hT hF hlim) := by
  let fLim : A ⟶ B := pointwiseYonedaLimFunctor hT hF hlim
  intro E _ _ _ x hx a ha y
  apply le_antisymm
  · exact RealFunctor.homVal_le_iSup_iInf_map hT fLim ha y
  · let R : I := ⨆ α : E, ⨅ (β : E) (_ : α ≤ β), B.homVal (fn (x β)) y
    change R ≤ B.homVal (fn a) y
    have hstep : ∀ i : D,
        T R (cauchyTail (ycHomRealCat A B) F i) ≤ B.homVal (fn a) y := by
      intro i
      rw [(hlim a) y]
      refine (le_iInf₂ fun j hij ↦ ?_).trans
        (le_iSup (fun m : D ↦ ⨅ (j : D) (_ : m ≤ j), B.homVal ((F j).1 a) y) i)
      rw [((F j).2 x hx a ha) y, hT.iSup_mul]
      refine iSup_mono fun α ↦ le_iInf₂ fun β hαβ ↦ ?_
      have hc : cauchyTail (ycHomRealCat A B) F i ≤ B.homVal ((F j).1 (x β)) (fn (x β)) :=
        cauchyTail_ycHom_le_homVal_lim hT hlim hij (x β)
      exact (T.mono (iInf₂_le β hαβ) hc).trans (B.trans ((F j).1 (x β)) (fn (x β)) y)
    have hF' : (⨆ i : D, cauchyTail (ycHomRealCat A B) F i) = 1 := hF
    calc
      R = T R 1 := (T.one_right R).symm
      _ = T R (⨆ i : D, cauchyTail (ycHomRealCat A B) F i) := by rw [← hF']
      _ = ⨆ i : D, T R (cauchyTail (ycHomRealCat A B) F i) := hT.mul_iSup _ _
      _ ≤ B.homVal (fn a) y := iSup_le hstep

/-- Any Yoneda continuous $[0, 1]$-functor $G$ whose values are pointwise Yoneda limits of a
forward Cauchy net $F_\bullet$ in $([(X, r) \to (Y, s)], d_\otimes)$ is a Yoneda limit of
$F_\bullet$ in $([(X, r) \to (Y, s)], d_\otimes)$. -/
theorem isYonedaLimit_ycHomRealCat_of_pointwise {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {F : D → { f : A ⟶ B // IsYonedaContinuous f }}
    (hF : IsForwardCauchy (ycHomRealCat A B) F)
    (G : { f : A ⟶ B // IsYonedaContinuous f })
    (hlim : ∀ x : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 x) (G.1 x)) :
    IsYonedaLimit (ycHomRealCat A B) F G := by
  intro H
  let H' : { f : A ⟶ B // IsYonedaContinuous f } := H
  change ycHomVal G.1 H'.1 = ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), ycHomVal (F j).1 H'.1
  apply le_antisymm
  · have hstep : ∀ i : D,
        T (ycHomVal G.1 H'.1) (cauchyTail (ycHomRealCat A B) F i) ≤
          ⨅ (j : D) (_ : i ≤ j), ycHomVal (F j).1 H'.1 := by
      intro i
      refine le_iInf₂ fun j hij ↦ le_iInf fun x ↦ ?_
      have hc : cauchyTail (ycHomRealCat A B) F i ≤ B.homVal ((F j).1 x) (G.1 x) :=
        cauchyTail_ycHom_le_homVal_lim hT hlim hij x
      exact (T.mono (ycHomVal_le G.1 H'.1 x) hc).trans
        (B.trans ((F j).1 x) (G.1 x) (H'.1 x))
    have hF' : (⨆ i : D, cauchyTail (ycHomRealCat A B) F i) = 1 := hF
    calc
      ycHomVal G.1 H'.1
        = T (ycHomVal G.1 H'.1) 1 := (T.one_right _).symm
      _ = T (ycHomVal G.1 H'.1) (⨆ i : D, cauchyTail (ycHomRealCat A B) F i) := by rw [← hF']
      _ = ⨆ i : D, T (ycHomVal G.1 H'.1) (cauchyTail (ycHomRealCat A B) F i) := hT.mul_iSup _ _
      _ ≤ ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), ycHomVal (F j).1 H'.1 := iSup_mono hstep
  · refine iSup_le fun i ↦ le_iInf fun x ↦ ?_
    rw [(hlim x) (H'.1 x)]
    exact (le_iInf₂ fun j hij ↦ (iInf₂_le j hij).trans (ycHomVal_le (F j).1 H'.1 x)).trans
      (le_iSup (fun m : D ↦ ⨅ (j : D) (_ : m ≤ j), B.homVal ((F j).1 x) (H'.1 x)) i)

/-- Whenever $B$ is Yoneda complete and $T$ is continuous, the function space
$([(X, r) \to (Y, s)], d_\otimes)$ is Yoneda complete. -/
theorem isYonedaComplete_ycHomRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hB : IsYonedaComplete B) :
    IsYonedaComplete (ycHomRealCat A B) := by
  intro D _ _ _ F hF
  let fn : A.carrier → B.carrier := fun x ↦
    yonedaLim hB (fun i ↦ (F i).1 x) (isForwardCauchy_apply_of_ycHomRealCat hF x)
  have hlim : ∀ x : A.carrier, IsYonedaLimit B (fun i ↦ (F i).1 x) (fn x) := fun x ↦
    isYonedaLimit_yonedaLim hB (fun i ↦ (F i).1 x) (isForwardCauchy_apply_of_ycHomRealCat hF x)
  exact ⟨⟨pointwiseYonedaLimFunctor hT hF hlim,
      isYonedaContinuous_pointwiseYonedaLimFunctor hT hF hlim⟩,
    isYonedaLimit_ycHomRealCat_of_pointwise hT hF _ hlim⟩

end PointwiseLimitsAndFunctionSpace

section ProductsAndSeparateContinuity

universe u v

private lemma iSup_tnorm_monotone_eq_one {T' : TNorm} (hT' : IsContinuousTNorm T')
    {D : Type v} [Preorder D] [IsDirectedOrder D]
    {c d : D → I} (hc : Monotone c) (hd : Monotone d)
    (hc1 : (⨆ m : D, c m) = 1) (hd1 : (⨆ m : D, d m) = 1) :
    (⨆ m : D, T' (c m) (d m)) = 1 := by
  refine le_antisymm le_one' ?_
  calc
    (1 : I) = T' 1 1 := (T'.one_left 1).symm
    _ = T' (⨆ m₁ : D, c m₁) (⨆ m₂ : D, d m₂) := by rw [hc1, hd1]
    _ = ⨆ m₁ : D, ⨆ m₂ : D, T' (c m₁) (d m₂) := by
          rw [hT'.iSup_mul]; exact iSup_congr fun m₁ ↦ hT'.mul_iSup (c m₁) d
    _ ≤ ⨆ m : D, T' (c m) (d m) := by
          refine iSup_le fun m₁ ↦ iSup_le fun m₂ ↦ ?_
          obtain ⟨m, hm₁, hm₂⟩ := exists_ge_ge m₁ m₂
          exact le_iSup_of_le m (T'.mono (hc hm₁) (hd hm₂))

/-- Terminal/unit $[0, 1]$-category $\mathbb{1}$ on `PUnit.{u + 1}` with $r(\cdot, \cdot) = 1$. -/
def ycTerminalRealCat (T : TNorm) : RealCat.{u} T where
  carrier := PUnit.{u + 1}
  homVal _ _ := 1
  refl' _ := rfl
  trans' _ _ _ := le_one'

/-- The unit $[0, 1]$-category $\mathbb{1}$ is Yoneda complete. -/
theorem isYonedaComplete_ycTerminalRealCat (T : TNorm) :
    IsYonedaComplete (ycTerminalRealCat.{u} T) :=
  fun _ _ hne _ _ _ ↦ ⟨PUnit.unit, fun _ ↦ by
    obtain ⟨i₀⟩ := hne
    exact (le_antisymm le_one' (le_iSup_of_le i₀ (le_iInf₂ fun _ _ ↦ le_rfl))).symm⟩

/-- Tensor product $(X, r) \otimes (Y, s)$ of two $[0, 1]$-categories. -/
def ycTensorRealCat {T : TNorm} (A B : RealCat.{u} T) : RealCat.{u} T where
  carrier := A.carrier × B.carrier
  homVal p q := T (A.homVal p.1 q.1) (B.homVal p.2 q.2)
  refl' p := by rw [A.refl, B.refl, T.one_left]
  trans' p q r := by
    calc
      T (T (A.homVal q.1 r.1) (B.homVal q.2 r.2)) (T (A.homVal p.1 q.1) (B.homVal p.2 q.2))
        = T (T (A.homVal q.1 r.1) (A.homVal p.1 q.1))
            (T (B.homVal q.2 r.2) (B.homVal p.2 q.2)) := by
            rw [T.assoc, ← T.assoc (B.homVal q.2 r.2),
              T.comm (B.homVal q.2 r.2) (A.homVal p.1 q.1), T.assoc, ← T.assoc]
      _ ≤ T (A.homVal p.1 r.1) (B.homVal p.2 r.2) :=
          T.mono (A.trans p.1 q.1 r.1) (B.trans p.2 q.2 r.2)

@[simp, grind =] lemma ycTensorRealCat_carrier {T : TNorm} (A B : RealCat.{u} T) :
    (ycTensorRealCat A B).carrier = (A.carrier × B.carrier) := rfl
@[simp, grind =] lemma ycTensorRealCat_homVal {T : TNorm} (A B : RealCat.{u} T)
    (p q : A.carrier × B.carrier) :
    (ycTensorRealCat A B).homVal p q = T (A.homVal p.1 q.1) (B.homVal p.2 q.2) := rfl

/-- First projection $[0, 1]$-functor $(X, r) \otimes (Y, s) \longrightarrow (X, r)$. -/
def ycTensorFst {T : TNorm} (A B : RealCat.{u} T) : ycTensorRealCat A B ⟶ A where
  toFun := Prod.fst
  map_le' p q := T.le_left (A.homVal p.1 q.1) (B.homVal p.2 q.2)

/-- Second projection $[0, 1]$-functor $(X, r) \otimes (Y, s) \longrightarrow (Y, s)$. -/
def ycTensorSnd {T : TNorm} (A B : RealCat.{u} T) : ycTensorRealCat A B ⟶ B where
  toFun := Prod.snd
  map_le' p q := T.le_right (A.homVal p.1 q.1) (B.homVal p.2 q.2)

private lemma prodOp_yonedaLimit {T M : TNorm} (hT : IsContinuousTNorm T)
    (hM : IsContinuousTNorm M)
    (hinter : ∀ c d u v : I, T (M c d) (M u v) ≤ M (T c u) (T d v))
    {A B : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {x : D → A.carrier} {y : D → B.carrier}
    (hx : IsForwardCauchy A x) (hy : IsForwardCauchy B y)
    {a : A.carrier} {b : B.carrier}
    (ha : IsYonedaLimit A x a) (hb : IsYonedaLimit B y b) (z₁ : A.carrier) (z₂ : B.carrier) :
    M (A.homVal a z₁) (B.homVal b z₂) =
      ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), M (A.homVal (x j) z₁) (B.homVal (y j) z₂) := by
  apply le_antisymm
  · rw [ha z₁, hb z₂, hM.iSup_mul]
    refine iSup_le fun i₁ ↦ ?_
    rw [hM.mul_iSup]
    refine iSup_le fun i₂ ↦ ?_
    obtain ⟨m, hi₁m, hi₂m⟩ := exists_ge_ge i₁ i₂
    exact (le_iInf₂ fun n hmn ↦ M.mono (iInf₂_le n (hi₁m.trans hmn))
      (iInf₂_le n (hi₂m.trans hmn))).trans
      (le_iSup (fun i : D ↦ ⨅ (n : D) (_ : i ≤ n), M (A.homVal (x n) z₁) (B.homVal (y n) z₂)) m)
  · refine iSup_le fun i ↦ ?_
    let w : I := ⨅ (n : D) (_ : i ≤ n), M (A.homVal (x n) z₁) (B.homVal (y n) z₂)
    have hstep : ∀ m : D,
        T (M (cauchyTail A x m) (cauchyTail B y m)) w ≤ M (A.homVal a z₁) (B.homVal b z₂) := by
      intro m
      have hinf : T (M (cauchyTail A x m) (cauchyTail B y m)) w ≤
          M (⨅ (j₁ : D) (_ : m ≤ j₁), A.homVal (x j₁) z₁)
            (⨅ (j₂ : D) (_ : m ≤ j₂), B.homVal (y j₂) z₂) := by
        rw [tnorm_biInf_ge_left hM, le_iInf₂_iff]; intro j₁ hj₁
        rw [tnorm_biInf_ge_right hM (A.homVal (x j₁) z₁), le_iInf₂_iff]; intro j₂ hj₂
        obtain ⟨k, hik, hj₁k⟩ := exists_ge_ge i j₁
        obtain ⟨n, hkn, hj₂n⟩ := exists_ge_ge k j₂
        have hc₁ : T (cauchyTail A x m) (A.homVal (x n) z₁) ≤ A.homVal (x j₁) z₁ := by
          rw [T.comm]
          exact (T.mono le_rfl (cauchyTail_le A x hj₁ (hj₁k.trans hkn))).trans
            (A.trans (x j₁) (x n) z₁)
        have hd₂ : T (cauchyTail B y m) (B.homVal (y n) z₂) ≤ B.homVal (y j₂) z₂ := by
          rw [T.comm]
          exact (T.mono le_rfl (cauchyTail_le B y hj₂ hj₂n)).trans (B.trans (y j₂) (y n) z₂)
        exact (T.mono le_rfl (iInf₂_le n (hik.trans hkn))).trans
          ((hinter _ _ _ _).trans (M.mono hc₁ hd₂))
      rw [ha z₁, hb z₂]
      exact hinf.trans (M.mono
        (le_iSup (fun m₁ : D ↦ ⨅ (j₁ : D) (_ : m₁ ≤ j₁), A.homVal (x j₁) z₁) m)
        (le_iSup (fun m₂ : D ↦ ⨅ (j₂ : D) (_ : m₂ ≤ j₂), B.homVal (y j₂) z₂) m))
    have hcd := iSup_tnorm_monotone_eq_one hM
      (monotone_cauchyTail A x) (monotone_cauchyTail B y) hx hy
    calc
      w = T 1 w := (T.one_left w).symm
      _ = T (⨆ m : D, M (cauchyTail A x m) (cauchyTail B y m)) w := by rw [← hcd]
      _ = ⨆ m : D, T (M (cauchyTail A x m) (cauchyTail B y m)) w := hT.iSup_mul _ w
      _ ≤ M (A.homVal a z₁) (B.homVal b z₂) := iSup_le hstep

/-- Componentwise Yoneda limits $(a, b)$ yield a Yoneda limit in $(X, r) \otimes (Y, s)$. -/
theorem isYonedaLimit_ycTensorRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {x : D → A.carrier} {y : D → B.carrier}
    (hx : IsForwardCauchy A x) (hy : IsForwardCauchy B y)
    {a : A.carrier} {b : B.carrier}
    (ha : IsYonedaLimit A x a) (hb : IsYonedaLimit B y b) :
    IsYonedaLimit (ycTensorRealCat A B) (fun i ↦ (x i, y i)) (a, b) := by
  rintro ⟨z₁, z₂⟩
  exact prodOp_yonedaLimit hT hT (fun c d u v ↦ by
    rw [T.assoc, ← T.assoc d, T.comm d u, T.assoc, ← T.assoc]) hx hy ha hb z₁ z₂

/-- Tensor product $(X, r) \otimes (Y, s)$ of two Yoneda complete $[0, 1]$-categories is Yoneda
complete. -/
theorem isYonedaComplete_ycTensorRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hA : IsYonedaComplete A) (hB : IsYonedaComplete B) :
    IsYonedaComplete (ycTensorRealCat A B) := fun _ _ _ _ p hp ↦
  let hx := RealFunctor.isForwardCauchy_comp (ycTensorFst A B) hp
  let hy := RealFunctor.isForwardCauchy_comp (ycTensorSnd A B) hp
  let ⟨a, ha⟩ := hA (fun i ↦ (p i).1) hx; let ⟨b, hb⟩ := hB (fun i ↦ (p i).2) hy
  ⟨(a, b), isYonedaLimit_ycTensorRealCat hT hx hy ha hb⟩

/-- Both $(X, r) \otimes (Y, s)$ and $([(X, r) \to (Y, s)], d_\otimes)$ are Yoneda complete
whenever $(X, r)$ and $(Y, s)$ are Yoneda complete. -/
theorem isYonedaComplete_tensor_and_ycHom {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hA : IsYonedaComplete A) (hB : IsYonedaComplete B) :
    IsYonedaComplete (ycTensorRealCat A B) ∧ IsYonedaComplete (ycHomRealCat A B) :=
  ⟨isYonedaComplete_ycTensorRealCat hT hA hB, isYonedaComplete_ycHomRealCat hT hB⟩

/-- Cartesian product $(X \times Y, r \times s)$ of two $[0, 1]$-categories, with
$(r \times s)((x_1, y_1), (x_2, y_2)) = r(x_1, x_2) \wedge s(y_1, y_2)$. -/
def ycProdRealCat {T : TNorm} (A B : RealCat.{u} T) : RealCat.{u} T where
  carrier := A.carrier × B.carrier
  homVal p q := A.homVal p.1 q.1 ⊓ B.homVal p.2 q.2
  refl' p := by rw [A.refl, B.refl, inf_idem]
  trans' p q r := le_inf
    ((T.mono inf_le_left inf_le_left).trans (A.trans p.1 q.1 r.1))
    ((T.mono inf_le_right inf_le_right).trans (B.trans p.2 q.2 r.2))

@[simp, grind =] lemma ycProdRealCat_carrier {T : TNorm} (A B : RealCat.{u} T) :
    (ycProdRealCat A B).carrier = (A.carrier × B.carrier) := rfl
@[simp, grind =] lemma ycProdRealCat_homVal {T : TNorm} (A B : RealCat.{u} T)
    (p q : A.carrier × B.carrier) :
    (ycProdRealCat A B).homVal p q = (A.homVal p.1 q.1 ⊓ B.homVal p.2 q.2) := rfl

/-- First projection $[0, 1]$-functor $(X \times Y, r \times s) \longrightarrow (X, r)$. -/
def ycProdFst {T : TNorm} (A B : RealCat.{u} T) : ycProdRealCat A B ⟶ A :=
  ⟨Prod.fst, fun _ _ ↦ inf_le_left⟩

/-- Second projection $[0, 1]$-functor $(X \times Y, r \times s) \longrightarrow (Y, s)$. -/
def ycProdSnd {T : TNorm} (A B : RealCat.{u} T) : ycProdRealCat A B ⟶ B :=
  ⟨Prod.snd, fun _ _ ↦ inf_le_right⟩

/-- Componentwise Yoneda limits $(a, b)$ yield a Yoneda limit in $(X \times Y, r \times s)$. -/
theorem isYonedaLimit_ycProdRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {x : D → A.carrier} {y : D → B.carrier}
    (hx : IsForwardCauchy A x) (hy : IsForwardCauchy B y)
    {a : A.carrier} {b : B.carrier}
    (ha : IsYonedaLimit A x a) (hb : IsYonedaLimit B y b) :
    IsYonedaLimit (ycProdRealCat A B) (fun i ↦ (x i, y i)) (a, b) := by
  rintro ⟨z₁, z₂⟩
  change A.homVal a z₁ ⊓ B.homVal b z₂ =
    ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), (A.homVal (x j) z₁ ⊓ B.homVal (y j) z₂)
  have hlim := prodOp_yonedaLimit hT isContinuousTNorm_godel
    (fun c d u v ↦ by
      simp only [TNorm.godel_apply]
      exact le_min (T.mono (min_le_left c d) (min_le_left u v))
        (T.mono (min_le_right c d) (min_le_right u v)))
    hx hy ha hb z₁ z₂
  simpa only [TNorm.godel_apply] using hlim

/-- Cartesian product $(X \times Y, r \times s)$ of two Yoneda complete $[0, 1]$-categories is
Yoneda complete (Lai–Zhang). -/
theorem isYonedaComplete_ycProdRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (hA : IsYonedaComplete A) (hB : IsYonedaComplete B) :
    IsYonedaComplete (ycProdRealCat A B) := fun _ _ _ _ p hp ↦
  let hx := RealFunctor.isForwardCauchy_comp (ycProdFst A B) hp
  let hy := RealFunctor.isForwardCauchy_comp (ycProdSnd A B) hp
  let ⟨a, ha⟩ := hA (fun i ↦ (p i).1) hx; let ⟨b, hb⟩ := hB (fun i ↦ (p i).2) hy
  ⟨(a, b), isYonedaLimit_ycProdRealCat hT hx hy ha hb⟩

/-- Left slice inclusion $x \mapsto (x, b)$ into $(X \times Y, r \times s)$. -/
def ycProdInlAt {T : TNorm} (A B : RealCat.{u} T) (b : B.carrier) : A ⟶ ycProdRealCat A B :=
  ⟨fun x ↦ (x, b), fun _ _ ↦ le_inf le_rfl (le_one'.trans (B.refl b).symm.le)⟩

/-- Right slice inclusion $y \mapsto (a, y)$ into $(X \times Y, r \times s)$. -/
def ycProdInrAt {T : TNorm} (A B : RealCat.{u} T) (a : A.carrier) : B ⟶ ycProdRealCat A B :=
  ⟨fun y ↦ (a, y), fun _ _ ↦ le_inf (le_one'.trans (A.refl a).symm.le) le_rfl⟩

/-- Left slice inclusion $x \mapsto (x, b)$ into $(X, r) \otimes (Y, s)$. -/
def ycTensorInlAt {T : TNorm} (A B : RealCat.{u} T) (b : B.carrier) : A ⟶ ycTensorRealCat A B :=
  ⟨fun x ↦ (x, b), fun x₁ x₂ ↦ by
    change A.homVal x₁ x₂ ≤ T (A.homVal x₁ x₂) (B.homVal b b); rw [B.refl, T.one_right]⟩

/-- Right slice inclusion $y \mapsto (a, y)$ into $(X, r) \otimes (Y, s)$. -/
def ycTensorInrAt {T : TNorm} (A B : RealCat.{u} T) (a : A.carrier) : B ⟶ ycTensorRealCat A B :=
  ⟨fun y ↦ (a, y), fun y₁ y₂ ↦ by
    change B.homVal y₁ y₂ ≤ T (A.homVal a a) (B.homVal y₁ y₂); rw [A.refl, T.one_left]⟩

lemma isYonedaContinuous_ycProdInlAt {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (b : B.carrier) : IsYonedaContinuous (ycProdInlAt A B b) :=
  fun _ _ _ _ _ hx _ ha ↦
    isYonedaLimit_ycProdRealCat hT hx (isForwardCauchy_const B b) ha (isYonedaLimit_const B b)

lemma isYonedaContinuous_ycProdInrAt {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (a : A.carrier) : IsYonedaContinuous (ycProdInrAt A B a) :=
  fun _ _ _ _ _ hy _ hb ↦
    isYonedaLimit_ycProdRealCat hT (isForwardCauchy_const A a) hy (isYonedaLimit_const A a) hb

lemma isYonedaContinuous_ycTensorInlAt {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (b : B.carrier) : IsYonedaContinuous (ycTensorInlAt A B b) :=
  fun _ _ _ _ _ hx _ ha ↦
    isYonedaLimit_ycTensorRealCat hT hx (isForwardCauchy_const B b) ha (isYonedaLimit_const B b)

lemma isYonedaContinuous_ycTensorInrAt {T : TNorm} (hT : IsContinuousTNorm T)
    (A B : RealCat.{u} T) (a : A.carrier) : IsYonedaContinuous (ycTensorInrAt A B a) :=
  fun _ _ _ _ _ hy _ hb ↦
    isYonedaLimit_ycTensorRealCat hT (isForwardCauchy_const A a) hy (isYonedaLimit_const A a) hb

/-- A $[0, 1]$-functor $f : (X \times Y, r \times s) \longrightarrow (Z, t)$ is *separately Yoneda
continuous* if $f(-, b)$ and $f(a, -)$ are Yoneda continuous for every $a \in X$ and $b \in Y$. -/
def IsSeparatelyYonedaContinuous {T : TNorm} {A B C : RealCat.{u} T}
    (f : ycProdRealCat A B ⟶ C) : Prop :=
  (∀ b : B.carrier, IsYonedaContinuous (ycProdInlAt A B b ≫ f)) ∧
    (∀ a : A.carrier, IsYonedaContinuous (ycProdInrAt A B a ≫ f))

/-- Definitional expansion of `IsSeparatelyYonedaContinuous`. -/
lemma isSeparatelyYonedaContinuous_def {T : TNorm} {A B C : RealCat.{u} T}
    (f : ycProdRealCat A B ⟶ C) :
    IsSeparatelyYonedaContinuous f =
      ((∀ b : B.carrier, IsYonedaContinuous (ycProdInlAt A B b ≫ f)) ∧
        (∀ a : A.carrier, IsYonedaContinuous (ycProdInrAt A B a ≫ f))) := rfl

/-- Unfolding characterization of `IsSeparatelyYonedaContinuous`. -/
@[simp, grind =] lemma isSeparatelyYonedaContinuous_iff {T : TNorm} {A B C : RealCat.{u} T}
    {f : ycProdRealCat A B ⟶ C} :
    IsSeparatelyYonedaContinuous f ↔
      (∀ b : B.carrier, IsYonedaContinuous (ycProdInlAt A B b ≫ f)) ∧
        (∀ a : A.carrier, IsYonedaContinuous (ycProdInrAt A B a ≫ f)) := Iff.rfl

private lemma prodOp_yonedaContinuous_of_sep {T M : TNorm} (hT : IsContinuousTNorm T)
    (hM : IsContinuousTNorm M) {A B C P : RealCat.{u} T}
    (heqC : P.carrier = (A.carrier × B.carrier))
    (hhom : ∀ p q : A.carrier × B.carrier,
      P.homVal (heqC.symm ▸ p) (heqC.symm ▸ q) = M (A.homVal p.1 q.1) (B.homVal p.2 q.2))
    (hLimP : ∀ ⦃D : Type u⦄ [Preorder D] [Nonempty D] [IsDirectedOrder D]
      {x : D → A.carrier} {y : D → B.carrier},
      IsForwardCauchy A x → IsForwardCauchy B y → {a : A.carrier} → {b : B.carrier} →
      IsYonedaLimit A x a → IsYonedaLimit B y b →
      IsYonedaLimit P (fun i ↦ heqC.symm ▸ (x i, y i)) (heqC.symm ▸ (a, b)))
    (hA : IsYonedaComplete A) (hB : IsYonedaComplete B)
    (inl : B.carrier → (A ⟶ P)) (inr : A.carrier → (B ⟶ P))
    (hinl : ∀ x b, inl b x = (heqC.symm ▸ (x, b)))
    (hinr : ∀ a y, inr a y = (heqC.symm ▸ (a, y)))
    (f : P ⟶ C)
    (hleft : ∀ b, IsYonedaContinuous (inl b ≫ f))
    (hright : ∀ a, IsYonedaContinuous (inr a ≫ f)) :
    IsYonedaContinuous f := by
  cases P with | mk Pc Ph Pr Pt =>
  dsimp at heqC; subst heqC
  let fn : A.carrier × B.carrier → C.carrier := f
  intro D _ _ _ p hp ⟨a, b⟩ hab z
  let x : D → A.carrier := fun i ↦ (p i).1
  let y : D → B.carrier := fun i ↦ (p i).2
  have hx : IsForwardCauchy A x := RealFunctor.isForwardCauchy_comp
    (⟨Prod.fst, fun u v ↦ (hhom u v).trans_le (M.le_left _ _)⟩ :
      (⟨A.carrier × B.carrier, Ph, Pr, Pt⟩ : RealCat.{u} T) ⟶ A) hp
  have hy : IsForwardCauchy B y := RealFunctor.isForwardCauchy_comp
    (⟨Prod.snd, fun u v ↦ (hhom u v).trans_le (M.le_right _ _)⟩ :
      (⟨A.carrier × B.carrier, Ph, Pr, Pt⟩ : RealCat.{u} T) ⟶ B) hp
  obtain ⟨a', ha'⟩ := hA x hx; obtain ⟨b', hb'⟩ := hB y hy
  have hab' := hLimP hx hy ha' hb'
  have h1 : M (A.homVal a a') (B.homVal b b') = 1 := (hhom (a, b) (a', b')).symm.trans
    (hab.homVal_eq_one hab')
  have h2 : M (A.homVal a' a) (B.homVal b' b) = 1 := (hhom (a', b') (a, b)).symm.trans
    (hab'.homVal_eq_one hab)
  have ha : IsYonedaLimit A x a := ha'.of_homVal_eq_one
    (le_antisymm le_one' (h2 ▸ M.le_left _ _)) (le_antisymm le_one' (h1 ▸ M.le_left _ _))
  have hb : IsYonedaLimit B y b := hb'.of_homVal_eq_one
    (le_antisymm le_one' (h2 ▸ M.le_right _ _)) (le_antisymm le_one' (h1 ▸ M.le_right _ _))
  refine le_antisymm (RealFunctor.homVal_le_iSup_iInf_map hT f hab z) (iSup_le fun i ↦ ?_)
  let w : I := ⨅ (n : D) (_ : i ≤ n), C.homVal (fn (p n)) z
  change w ≤ C.homVal (fn (a, b)) z
  have hstep : ∀ m : D,
      T w (M (cauchyTail A x m) (cauchyTail B y m)) ≤ C.homVal (fn (a, b)) z := by
    intro m
    have hl : C.homVal (fn (a, b)) z =
        ⨆ m₁ : D, ⨅ (j₁ : D) (_ : m₁ ≤ j₁), C.homVal (fn (x j₁, b)) z := by
      have hlb := (hleft b x hx a ha) z
      change C.homVal (f (inl b a)) z =
        ⨆ m₁ : D, ⨅ (j₁ : D) (_ : m₁ ≤ j₁), C.homVal (f (inl b (x j₁))) z at hlb
      simpa only [hinl] using hlb
    rw [hl]
    refine (le_iInf₂ fun j₁ hj₁ ↦ ?_).trans
      (le_iSup (fun m₁ : D ↦ ⨅ (j₁ : D) (_ : m₁ ≤ j₁), C.homVal (fn (x j₁, b)) z) m)
    have hr : C.homVal (fn (x j₁, b)) z =
        ⨆ m₂ : D, ⨅ (j₂ : D) (_ : m₂ ≤ j₂), C.homVal (fn (x j₁, y j₂)) z := by
      have hrb := (hright (x j₁) y hy b hb) z
      change C.homVal (f (inr (x j₁) b)) z =
        ⨆ m₂ : D, ⨅ (j₂ : D) (_ : m₂ ≤ j₂), C.homVal (f (inr (x j₁) (y j₂))) z at hrb
      simpa only [hinr] using hrb
    rw [hr]
    refine (le_iInf₂ fun j₂ hj₂ ↦ ?_).trans
      (le_iSup (fun m₂ : D ↦ ⨅ (j₂ : D) (_ : m₂ ≤ j₂), C.homVal (fn (x j₁, y j₂)) z) m)
    obtain ⟨k, hik, hj₁k⟩ := exists_ge_ge i j₁
    obtain ⟨n, hkn, hj₂n⟩ := exists_ge_ge k j₂
    have hc : M (cauchyTail A x m) (cauchyTail B y m) ≤
        C.homVal (fn (x j₁, y j₂)) (fn (p n)) :=
      (M.mono (cauchyTail_le A x hj₁ (hj₁k.trans hkn)) (cauchyTail_le B y hj₂ hj₂n)).trans
        ((hhom (x j₁, y j₂) (p n)).symm.trans_le (RealCat.hom_map_le f (x j₁, y j₂) (p n)))
    exact (T.mono (iInf₂_le n (hik.trans hkn)) hc).trans (C.trans (fn (x j₁, y j₂)) (fn (p n)) z)
  have hcd := iSup_tnorm_monotone_eq_one hM
    (monotone_cauchyTail A x) (monotone_cauchyTail B y) hx hy
  calc
    w = T w 1 := (T.one_right w).symm
    _ = T w (⨆ m : D, M (cauchyTail A x m) (cauchyTail B y m)) := by rw [← hcd]
    _ = ⨆ m : D, T w (M (cauchyTail A x m) (cauchyTail B y m)) := hT.mul_iSup w _
    _ ≤ C.homVal (fn (a, b)) z := iSup_le hstep

/-- Separate versus joint Yoneda continuity on cartesian products: for Yoneda complete $A$ and
$B$, a $[0, 1]$-functor $f : (X \times Y, r \times s) \longrightarrow (Z, t)$ is Yoneda
continuous iff it is separately Yoneda continuous. -/
theorem isYonedaContinuous_ycProd_iff {T : TNorm} (hT : IsContinuousTNorm T)
    {A B C : RealCat.{u} T} (hA : IsYonedaComplete A) (hB : IsYonedaComplete B)
    (f : ycProdRealCat A B ⟶ C) :
    IsYonedaContinuous f ↔ IsSeparatelyYonedaContinuous f :=
  ⟨fun hf ↦ ⟨fun b ↦ (isYonedaContinuous_ycProdInlAt hT A B b).comp hf,
      fun a ↦ (isYonedaContinuous_ycProdInrAt hT A B a).comp hf⟩,
    fun ⟨hl, hr⟩ ↦ prodOp_yonedaContinuous_of_sep hT isContinuousTNorm_godel rfl
      (fun _ _ ↦ (TNorm.godel_apply _ _).symm)
      (fun _ _ _ _ _ _ hx hy _ _ ha hb ↦ isYonedaLimit_ycProdRealCat hT hx hy ha hb)
      hA hB (ycProdInlAt A B) (ycProdInrAt A B) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) f hl hr⟩

/-- Bundled `YCCat` form of separate versus joint Yoneda continuity on cartesian products: for
Yoneda complete $[0, 1]$-categories $X, Y, Z$, a $[0, 1]$-functor $X \times Y \longrightarrow Z$
is Yoneda continuous iff it is separately Yoneda continuous. -/
theorem YCCat.isYonedaContinuous_prod_iff {T : TNorm} (hT : IsContinuousTNorm T)
    (X Y Z : YCCat.{u} T) (f : ycProdRealCat X.obj Y.obj ⟶ Z.obj) :
    IsYonedaContinuous f ↔ IsSeparatelyYonedaContinuous f :=
  isYonedaContinuous_ycProd_iff hT X.isComplete Y.isComplete f

/-- Separate versus joint Yoneda continuity on tensor products $(X, r) \otimes (Y, s)$
(Lai–Zhang). -/
theorem isYonedaContinuous_ycTensor_iff {T : TNorm} (hT : IsContinuousTNorm T)
    {A B C : RealCat.{u} T} (hA : IsYonedaComplete A) (hB : IsYonedaComplete B)
    (f : ycTensorRealCat A B ⟶ C) :
    IsYonedaContinuous f ↔
      ((∀ b : B.carrier, IsYonedaContinuous (ycTensorInlAt A B b ≫ f)) ∧
        (∀ a : A.carrier, IsYonedaContinuous (ycTensorInrAt A B a ≫ f))) :=
  ⟨fun hf ↦ ⟨fun b ↦ (isYonedaContinuous_ycTensorInlAt hT A B b).comp hf,
      fun a ↦ (isYonedaContinuous_ycTensorInrAt hT A B a).comp hf⟩,
    fun ⟨hl, hr⟩ ↦ prodOp_yonedaContinuous_of_sep hT hT rfl (fun _ _ ↦ rfl)
      (fun _ _ _ _ _ _ hx hy _ _ ha hb ↦ isYonedaLimit_ycTensorRealCat hT hx hy ha hb)
      hA hB (ycTensorInlAt A B) (ycTensorInrAt A B) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) f hl hr⟩

end ProductsAndSeparateContinuity

section MonoidalAndCartesian

universe u

/-- Terminal morphism $X \longrightarrow \mathbb{1}$ in `YCCat.{u} T`. -/
def yccatToTerminal {T : TNorm} (X : YCCat.{u} T) :
    X ⟶ ⟨ycTerminalRealCat.{u} T, isYonedaComplete_ycTerminalRealCat T⟩ :=
  ⟨⟨fun _ ↦ PUnit.unit, fun _ _ ↦ le_one'⟩, isYonedaContinuous_const _ _ PUnit.unit⟩

/-- Binary product object $(X \times Y, r \times s)$ in `YCCat.{u} T`. -/
def yccatProdObj {T : TNorm} (hT : IsContinuousTNorm T) (X Y : YCCat.{u} T) : YCCat.{u} T :=
  ⟨ycProdRealCat X.obj Y.obj, isYonedaComplete_ycProdRealCat hT X.isComplete Y.isComplete⟩

/-- First projection $X \times Y \longrightarrow X$ in `YCCat.{u} T`. -/
def yccatProdFst {T : TNorm} (hT : IsContinuousTNorm T) (X Y : YCCat.{u} T) :
    yccatProdObj hT X Y ⟶ X :=
  ⟨ycProdFst X.obj Y.obj, (isYonedaContinuous_ycProd_iff hT X.isComplete Y.isComplete _).mpr
    ⟨fun _ ↦ isYonedaContinuous_id X.obj, fun a ↦ isYonedaContinuous_const Y.obj X.obj a⟩⟩

/-- Second projection $X \times Y \longrightarrow Y$ in `YCCat.{u} T`. -/
def yccatProdSnd {T : TNorm} (hT : IsContinuousTNorm T) (X Y : YCCat.{u} T) :
    yccatProdObj hT X Y ⟶ Y :=
  ⟨ycProdSnd X.obj Y.obj, (isYonedaContinuous_ycProd_iff hT X.isComplete Y.isComplete _).mpr
    ⟨fun b ↦ isYonedaContinuous_const X.obj Y.obj b, fun _ ↦ isYonedaContinuous_id Y.obj⟩⟩

/-- Product pairing $\langle f, g \rangle : Z \longrightarrow X \times Y$ in `YCCat.{u} T`. -/
def yccatProdLift {T : TNorm} (hT : IsContinuousTNorm T) {Z X Y : YCCat.{u} T}
    (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ yccatProdObj hT X Y where
  hom := ⟨fun z ↦ (f.hom z, g.hom z),
    fun z₁ z₂ ↦ le_inf (RealCat.hom_map_le f.hom z₁ z₂) (RealCat.hom_map_le g.hom z₁ z₂)⟩
  isContinuous := fun _ _ _ _ z hz c hc ↦
    isYonedaLimit_ycProdRealCat hT (RealFunctor.isForwardCauchy_comp f.hom hz)
      (RealFunctor.isForwardCauchy_comp g.hom hz) (f.isContinuous z hz c hc)
      (g.isContinuous z hz c hc)

/-- Chosen finite products (`CartesianMonoidalCategory`) on `YCCat.{u} T` for a continuous t-norm
$T$ (combining Propositions 5.5 and 5.9). -/
@[instance_reducible]
noncomputable def yccatCartesianMonoidalCategory {T : TNorm} (hT : IsContinuousTNorm T) :
    CartesianMonoidalCategory (YCCat.{u} T) :=
  let unitObj : YCCat.{u} T := ⟨ycTerminalRealCat.{u} T, isYonedaComplete_ycTerminalRealCat T⟩
  let tHom {X₁ Y₁ X₂ Y₂ : YCCat.{u} T} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
      yccatProdObj hT X₁ X₂ ⟶ yccatProdObj hT Y₁ Y₂ :=
    yccatProdLift hT (yccatProdFst hT X₁ X₂ ≫ f) (yccatProdSnd hT X₁ X₂ ≫ g)
  let mStruct : MonoidalCategoryStruct (YCCat.{u} T) :=
    { tensorObj := yccatProdObj hT
      whiskerLeft := fun X _ _ g ↦ tHom (𝟙 X) g
      whiskerRight := fun f Y ↦ tHom f (𝟙 Y)
      tensorHom := fun f g ↦ tHom f g
      tensorUnit := unitObj
      associator := fun X Y Z ↦
        { hom := yccatProdLift hT (yccatProdFst hT _ Z ≫ yccatProdFst hT X Y)
            (yccatProdLift hT (yccatProdFst hT _ Z ≫ yccatProdSnd hT X Y) (yccatProdSnd hT _ Z))
          inv := yccatProdLift hT
            (yccatProdLift hT (yccatProdFst hT X _) (yccatProdSnd hT X _ ≫ yccatProdFst hT Y Z))
            (yccatProdSnd hT X _ ≫ yccatProdSnd hT Y Z)
          hom_inv_id := by ext p; rfl
          inv_hom_id := by ext p; rfl }
      leftUnitor := fun X ↦
        { hom := yccatProdSnd hT unitObj X
          inv := yccatProdLift hT (yccatToTerminal X) (𝟙 X)
          hom_inv_id := by ext p; cases p.1; rfl
          inv_hom_id := by ext x; rfl }
      rightUnitor := fun X ↦
        { hom := yccatProdFst hT X unitObj
          inv := yccatProdLift hT (𝟙 X) (yccatToTerminal X)
          hom_inv_id := by ext p; cases p.2; rfl
          inv_hom_id := by ext x; rfl } }
  let : MonoidalCategoryStruct (YCCat.{u} T) := mStruct
  { toMonoidalCategory := MonoidalCategory.ofTensorHom
      (id_tensorHom_id := fun _ _ ↦ by ext p; rfl)
      (tensorHom_comp_tensorHom := fun _ _ _ _ ↦ by ext p; rfl)
      (associator_naturality := fun _ _ _ ↦ by ext p; rfl)
      (leftUnitor_naturality := fun _ ↦ by ext p; rfl)
      (rightUnitor_naturality := fun _ ↦ by ext p; rfl)
      (pentagon := fun _ _ _ _ ↦ by ext p; rfl)
      (triangle := fun _ _ ↦ by ext p; rfl)
    isTerminalTensorUnit := Limits.IsTerminal.ofUniqueHom yccatToTerminal
      (fun _ _ ↦ by ext x; rfl)
    fst := yccatProdFst hT
    snd := yccatProdSnd hT
    fst_def := fun _ _ ↦ by ext p; rfl
    snd_def := fun _ _ ↦ by ext p; rfl
    tensorProductIsBinaryProduct := fun X Y ↦ Limits.BinaryFan.IsLimit.mk _
      (fun f g ↦ yccatProdLift hT f g) (fun _ _ ↦ by ext z; rfl) (fun _ _ ↦ by ext z; rfl)
      (fun f g m hf hg ↦ by
        ext z; exact Prod.ext (congrArg (fun k : _ ⟶ X ↦ k.hom z) hf)
          (congrArg (fun k : _ ⟶ Y ↦ k.hom z) hg)) }

/-- Typeclass instance of `CartesianMonoidalCategory (YCCat.{u} T)` when `Fact (IsContinuousTNorm
T)` is available. -/
noncomputable instance instCartesianMonoidalCategoryYCCat (T : TNorm)
    [hT : Fact (IsContinuousTNorm T)] : CartesianMonoidalCategory (YCCat.{u} T) :=
  yccatCartesianMonoidalCategory hT.out

/-- Type wrapper equipping $\mathbf{YCCat}$ with the tensor monoidal structure $(\mathbf{YCCat},
\otimes, \mathbb{1})$ without conflicting with the cartesian monoidal structure on `YCCat`. -/
structure TensorYCCat (T : TNorm) where
  /-- Underlying Yoneda complete $[0, 1]$-category. -/
  val : YCCat.{u} T

namespace TensorYCCat

variable {T : TNorm}

/-- Category instance on `TensorYCCat.{u} T` induced from `YCCat.{u} T`. -/
instance instCategory (T : TNorm) : Category.{u} (TensorYCCat.{u} T) where
  Hom X Y := X.val ⟶ Y.val
  id X := 𝟙 X.val
  comp f g := f ≫ g

@[ext] lemma hom_ext {X Y : TensorYCCat.{u} T} {f g : X ⟶ Y}
    (h : ∀ x : X.val.obj.carrier, f.hom x = g.hom x) : f = g :=
  YCCat.hom_ext h

end TensorYCCat

/-- Tensor product of morphisms in `YCCat.{u} T`. -/
def ycTensorMap {T : TNorm} (hT : IsContinuousTNorm T) {X₁ Y₁ X₂ Y₂ : YCCat.{u} T}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨ycTensorRealCat X₁.obj X₂.obj, isYonedaComplete_ycTensorRealCat hT X₁.isComplete
      X₂.isComplete⟩ : YCCat.{u} T) ⟶
      ⟨ycTensorRealCat Y₁.obj Y₂.obj, isYonedaComplete_ycTensorRealCat hT Y₁.isComplete
        Y₂.isComplete⟩ where
  hom := ⟨fun p ↦ (f.hom p.1, g.hom p.2),
    fun p q ↦ T.mono (RealCat.hom_map_le f.hom p.1 q.1) (RealCat.hom_map_le g.hom p.2 q.2)⟩
  isContinuous := (isYonedaContinuous_ycTensor_iff hT X₁.isComplete X₂.isComplete _).mpr
    ⟨fun x₂ ↦ f.isContinuous.comp (isYonedaContinuous_ycTensorInlAt hT Y₁.obj Y₂.obj (g.hom x₂)),
      fun x₁ ↦ g.isContinuous.comp (isYonedaContinuous_ycTensorInrAt hT Y₁.obj Y₂.obj (f.hom x₁))⟩

/-- Monoidal category structure $(\mathbf{YCCat}, \otimes, \mathbb{1})$ on `TensorYCCat.{u} T` for a
continuous t-norm $T$. -/
@[instance_reducible]
noncomputable def tensorYCCatMonoidalCategory {T : TNorm} (hT : IsContinuousTNorm T) :
    MonoidalCategory (TensorYCCat.{u} T) :=
  let unitObj : TensorYCCat.{u} T :=
    ⟨⟨ycTerminalRealCat.{u} T, isYonedaComplete_ycTerminalRealCat T⟩⟩
  let tObj (X Y : TensorYCCat.{u} T) : TensorYCCat.{u} T :=
    ⟨⟨ycTensorRealCat X.val.obj Y.val.obj,
      isYonedaComplete_ycTensorRealCat hT X.val.isComplete Y.val.isComplete⟩⟩
  let mStruct : MonoidalCategoryStruct (TensorYCCat.{u} T) :=
    { tensorObj := tObj
      whiskerLeft := fun X _ _ g ↦ ycTensorMap hT (𝟙 X.val) g
      whiskerRight := fun f Y ↦ ycTensorMap hT f (𝟙 Y.val)
      tensorHom := fun f g ↦ ycTensorMap hT f g
      tensorUnit := unitObj
      associator := fun X Y Z ↦
        { hom := ⟨⟨fun p ↦ (p.1.1, (p.1.2, p.2)), fun p q ↦ (T.assoc _ _ _).le⟩,
            (isYonedaContinuous_ycTensor_iff hT (tObj X Y).val.isComplete Z.val.isComplete _).mpr
              ⟨fun z ↦ (isYonedaContinuous_ycTensor_iff hT X.val.isComplete Y.val.isComplete _).mpr
                ⟨fun y ↦ isYonedaContinuous_ycTensorInlAt hT X.val.obj (tObj Y Z).val.obj (y, z),
                  fun x ↦ (isYonedaContinuous_ycTensorInlAt hT Y.val.obj Z.val.obj z).comp
                    (isYonedaContinuous_ycTensorInrAt hT X.val.obj (tObj Y Z).val.obj x)⟩,
                fun (xy : X.val.obj.carrier × Y.val.obj.carrier) ↦
                  (isYonedaContinuous_ycTensorInrAt hT Y.val.obj Z.val.obj xy.2).comp
                    (isYonedaContinuous_ycTensorInrAt hT X.val.obj (tObj Y Z).val.obj xy.1)⟩⟩
          inv := ⟨⟨fun p ↦ ((p.1, p.2.1), p.2.2), fun p q ↦ (T.assoc _ _ _).symm.le⟩,
            (isYonedaContinuous_ycTensor_iff hT X.val.isComplete (tObj Y Z).val.isComplete _).mpr
              ⟨fun (yz : Y.val.obj.carrier × Z.val.obj.carrier) ↦
                  (isYonedaContinuous_ycTensorInlAt hT X.val.obj Y.val.obj yz.1).comp
                    (isYonedaContinuous_ycTensorInlAt hT (tObj X Y).val.obj Z.val.obj yz.2),
                fun x ↦ (isYonedaContinuous_ycTensor_iff hT Y.val.isComplete Z.val.isComplete _).mpr
                  ⟨fun z ↦ (isYonedaContinuous_ycTensorInrAt hT X.val.obj Y.val.obj x).comp
                    (isYonedaContinuous_ycTensorInlAt hT (tObj X Y).val.obj Z.val.obj z),
                    fun y ↦ isYonedaContinuous_ycTensorInrAt hT (tObj X Y).val.obj Z.val.obj
                      (x, y)⟩⟩⟩
          hom_inv_id := by ext p; rfl
          inv_hom_id := by ext p; rfl }
      leftUnitor := fun X ↦
        { hom := ⟨⟨Prod.snd, fun p q ↦ by
              change T 1 (X.val.obj.homVal p.2 q.2) ≤ _; rw [T.one_left]⟩,
            (isYonedaContinuous_ycTensor_iff hT unitObj.val.isComplete X.val.isComplete _).mpr
              ⟨fun x ↦ isYonedaContinuous_const _ _ x, fun _ ↦ isYonedaContinuous_id X.val.obj⟩⟩
          inv := ⟨ycTensorInrAt unitObj.val.obj X.val.obj PUnit.unit,
            isYonedaContinuous_ycTensorInrAt hT unitObj.val.obj X.val.obj PUnit.unit⟩
          hom_inv_id := by ext p; cases p.1; rfl
          inv_hom_id := by ext x; rfl }
      rightUnitor := fun X ↦
        { hom := ⟨⟨Prod.fst, fun p q ↦ by
              change T (X.val.obj.homVal p.1 q.1) 1 ≤ _; rw [T.one_right]⟩,
            (isYonedaContinuous_ycTensor_iff hT X.val.isComplete unitObj.val.isComplete _).mpr
              ⟨fun _ ↦ isYonedaContinuous_id X.val.obj, fun x ↦ isYonedaContinuous_const _ _ x⟩⟩
          inv := ⟨ycTensorInlAt X.val.obj unitObj.val.obj PUnit.unit,
            isYonedaContinuous_ycTensorInlAt hT X.val.obj unitObj.val.obj PUnit.unit⟩
          hom_inv_id := by ext p; cases p.2; rfl
          inv_hom_id := by ext x; rfl } }
  let : MonoidalCategoryStruct (TensorYCCat.{u} T) := mStruct
  { toMonoidalCategoryStruct := mStruct
    tensorHom_def := fun f g ↦ by ext p; rfl
    id_tensorHom_id := fun _ _ ↦ by ext p; rfl
    tensorHom_comp_tensorHom := fun _ _ _ _ ↦ by ext p; rfl
    whiskerLeft_id := fun _ _ ↦ by ext p; rfl
    id_whiskerRight := fun _ _ ↦ by ext p; rfl
    associator_naturality := fun _ _ _ ↦ by ext p; rfl
    leftUnitor_naturality := fun _ ↦ by ext p; rfl
    rightUnitor_naturality := fun _ ↦ by ext p; rfl
    pentagon := fun _ _ _ _ ↦ by ext p; rfl
    triangle := fun _ _ ↦ by ext p; rfl }

/-- Typeclass instance of `MonoidalCategory (TensorYCCat.{u} T)` when `Fact (IsContinuousTNorm T)`.
-/
noncomputable instance instMonoidalCategoryTensorYCCat (T : TNorm)
    [hT : Fact (IsContinuousTNorm T)] : MonoidalCategory (TensorYCCat.{u} T) :=
  tensorYCCatMonoidalCategory hT.out

/-- Internal hom functor $([(X, r) \to -], d_\otimes)$ on `TensorYCCat.{u} T`. -/
noncomputable def tensorYCCatIHomFunctor {T : TNorm} (hT : IsContinuousTNorm T)
    (X : TensorYCCat.{u} T) : TensorYCCat.{u} T ⥤ TensorYCCat.{u} T where
  obj Y := ⟨⟨ycHomRealCat X.val.obj Y.val.obj, isYonedaComplete_ycHomRealCat hT Y.val.isComplete⟩⟩
  map {Y₁ Y₂} h :=
    { hom := ⟨fun g ↦ ⟨g.1 ≫ h.hom, g.2.comp h.isContinuous⟩, fun g₁ g₂ ↦ le_iInf fun x ↦
        (ycHomVal_le g₁.1 g₂.1 x).trans (RealCat.hom_map_le h.hom (g₁.1 x) (g₂.1 x))⟩
      isContinuous := fun _ _ _ _ F hF G hG ↦
        isYonedaLimit_ycHomRealCat_of_pointwise hT
          (RealFunctor.isForwardCauchy_comp _ hF) ⟨G.1 ≫ h.hom, G.2.comp h.isContinuous⟩ fun x ↦ by
            let fn : X.val.obj.carrier → Y₁.val.obj.carrier := fun z ↦
              yonedaLim Y₁.val.isComplete (fun i ↦ (F i).1 z)
                (isForwardCauchy_apply_of_ycHomRealCat hF z)
            have hlim : ∀ z, IsYonedaLimit Y₁.val.obj (fun i ↦ (F i).1 z) (fn z) := fun z ↦
              isYonedaLimit_yonedaLim Y₁.val.isComplete _ _
            let G' : (ycHomRealCat X.val.obj Y₁.val.obj).carrier :=
              ⟨pointwiseYonedaLimFunctor hT hF hlim,
                isYonedaContinuous_pointwiseYonedaLimFunctor hT hF hlim⟩
            have hG' : IsYonedaLimit (ycHomRealCat X.val.obj Y₁.val.obj) F G' :=
              isYonedaLimit_ycHomRealCat_of_pointwise hT hF G' hlim
            have h1 := ycHomVal_le G.1 G'.1 x
            have h2 := ycHomVal_le G'.1 G.1 x
            rw [show ycHomVal G.1 G'.1 = 1 from hG.homVal_eq_one hG'] at h1
            rw [show ycHomVal G'.1 G.1 = 1 from hG'.homVal_eq_one hG] at h2
            have hGx : IsYonedaLimit Y₁.val.obj (fun i ↦ (F i).1 x) (G.1 x) :=
              (hlim x).of_homVal_eq_one (le_antisymm le_one' h2) (le_antisymm le_one' h1)
            exact h.isContinuous _ (isForwardCauchy_apply_of_ycHomRealCat hF x) (G.1 x) hGx }

/-- Evaluation morphism $\mathrm{ev} : X \otimes [(X, r) \to (Y, s)] \longrightarrow Y$ in
`TensorYCCat.{u} T`. -/
noncomputable def tensorYCCatEv {T : TNorm} (hT : IsContinuousTNorm T)
    (X Y : TensorYCCat.{u} T) :
    (⟨⟨ycTensorRealCat X.val.obj (ycHomRealCat X.val.obj Y.val.obj),
      isYonedaComplete_ycTensorRealCat hT X.val.isComplete
        (isYonedaComplete_ycHomRealCat hT Y.val.isComplete)⟩⟩ : TensorYCCat.{u} T) ⟶ Y where
  hom := ⟨fun p ↦ p.2.1 p.1, fun p q ↦ by
    change T (X.val.obj.homVal p.1 q.1) (ycHomVal p.2.1 q.2.1) ≤ Y.val.obj.homVal _ _
    rw [T.comm]
    exact (T.mono (ycHomVal_le p.2.1 q.2.1 q.1) (RealCat.hom_map_le p.2.1 p.1 q.1)).trans
      (Y.val.obj.trans (p.2.1 p.1) (p.2.1 q.1) (q.2.1 q.1))⟩
  isContinuous := (isYonedaContinuous_ycTensor_iff hT X.val.isComplete
      (isYonedaComplete_ycHomRealCat hT Y.val.isComplete) _).mpr
    ⟨fun g ↦ g.2, fun x _ _ _ _ F hF G hG ↦ by
      let fn : X.val.obj.carrier → Y.val.obj.carrier := fun z ↦
        yonedaLim Y.val.isComplete (fun i ↦ (F i).1 z)
          (isForwardCauchy_apply_of_ycHomRealCat hF z)
      have hlim : ∀ z, IsYonedaLimit Y.val.obj (fun i ↦ (F i).1 z) (fn z) := fun z ↦
        isYonedaLimit_yonedaLim Y.val.isComplete _ _
      let G' : (ycHomRealCat X.val.obj Y.val.obj).carrier :=
        ⟨pointwiseYonedaLimFunctor hT hF hlim,
          isYonedaContinuous_pointwiseYonedaLimFunctor hT hF hlim⟩
      have hG' : IsYonedaLimit (ycHomRealCat X.val.obj Y.val.obj) F G' :=
        isYonedaLimit_ycHomRealCat_of_pointwise hT hF G' hlim
      have h1 : (1 : I) ≤ Y.val.obj.homVal (G.1 x) (G'.1 x) :=
        (hG.homVal_eq_one hG' : ycHomVal G.1 G'.1 = 1) ▸ ycHomVal_le G.1 G'.1 x
      have h2 : (1 : I) ≤ Y.val.obj.homVal (G'.1 x) (G.1 x) :=
        (hG'.homVal_eq_one hG : ycHomVal G'.1 G.1 = 1) ▸ ycHomVal_le G'.1 G.1 x
      exact (hlim x).of_homVal_eq_one (le_antisymm le_one' h2) (le_antisymm le_one' h1)⟩

/-- Currying morphism $Z \longrightarrow [(X, r) \to (Y, s)]$ in `TensorYCCat.{u} T`. -/
noncomputable def tensorYCCatCurry {T : TNorm} (hT : IsContinuousTNorm T)
    {X Z Y : TensorYCCat.{u} T}
    (f : (⟨⟨ycTensorRealCat X.val.obj Z.val.obj,
      isYonedaComplete_ycTensorRealCat hT X.val.isComplete Z.val.isComplete⟩⟩ :
        TensorYCCat.{u} T) ⟶ Y) :
    Z ⟶ (tensorYCCatIHomFunctor hT X).obj Y where
  hom := ⟨fun z ↦ ⟨ycTensorInlAt X.val.obj Z.val.obj z ≫ f.hom,
      (isYonedaContinuous_ycTensorInlAt hT X.val.obj Z.val.obj z).comp f.isContinuous⟩,
    fun z₁ z₂ ↦ le_iInf fun x ↦ by
      have h1 : Z.val.obj.homVal z₁ z₂ =
          T (X.val.obj.homVal x x) (Z.val.obj.homVal z₁ z₂) := by
        rw [X.val.obj.refl, T.one_left]
      exact h1.trans_le (RealCat.hom_map_le f.hom (x, z₁) (x, z₂))⟩
  isContinuous := fun _ _ _ _ z hz c hc ↦
    isYonedaLimit_ycHomRealCat_of_pointwise hT
      (RealFunctor.isForwardCauchy_comp _ hz) _ fun x ↦
        ((isYonedaContinuous_ycTensorInrAt hT X.val.obj Z.val.obj x).comp f.isContinuous)
          z hz c hc

/-- Monoidal closed structure on $(\mathbf{YCCat}, \otimes, \mathbb{1})$ (`TensorYCCat.{u} T`) for a
continuous t-norm $T$. -/
@[instance_reducible]
noncomputable def tensorYCCatMonoidalClosed {T : TNorm} (hT : IsContinuousTNorm T) :
    let : MonoidalCategory (TensorYCCat.{u} T) := tensorYCCatMonoidalCategory.{u} hT
    MonoidalClosed (TensorYCCat.{u} T) :=
  let : MonoidalCategory (TensorYCCat.{u} T) := tensorYCCatMonoidalCategory.{u} hT
  { closed := fun X ↦
      { rightAdj := tensorYCCatIHomFunctor hT X
        adj := Adjunction.mkOfHomEquiv
          { homEquiv := fun Z Y ↦
              { toFun := fun f ↦ tensorYCCatCurry hT f
                invFun := fun g ↦ (X ◁ g) ≫ tensorYCCatEv hT X Y
                left_inv := fun _ ↦ by ext p; rfl
                right_inv := fun _ ↦ by ext z; apply Subtype.ext; ext x; rfl }
            homEquiv_naturality_left_symm := fun _ _ ↦ by ext p; rfl
            homEquiv_naturality_right := fun _ _ ↦ by ext z; apply Subtype.ext; ext x; rfl } } }

/-- Typeclass instance of `MonoidalClosed (TensorYCCat.{u} T)` when
`Fact (IsContinuousTNorm T)`. -/
noncomputable instance instMonoidalClosedTensorYCCat (T : TNorm)
    [hT : Fact (IsContinuousTNorm T)] : MonoidalClosed (TensorYCCat.{u} T) :=
  tensorYCCatMonoidalClosed hT.out

/-- Object property $\mathbf{A} \cap \mathbf{YCCat}$ inside `TensorYCCat.{u} T` cut out by an object
property $P$ of `RealCat.{u} T`. -/
def ycInterSubconstruct {T : TNorm} (P : ObjectProperty (RealCat.{u} T)) :
    ObjectProperty (TensorYCCat.{u} T) :=
  fun X ↦ P X.val.obj

@[simp, grind =] lemma ycInterSubconstruct_iff {T : TNorm} {P : ObjectProperty (RealCat.{u} T)}
    {X : TensorYCCat.{u} T} :
    ycInterSubconstruct P X ↔ P X.val.obj := Iff.rfl

/-- For any stable subconstruct $\mathbf{A}$ of $[0, 1]\text{-}\mathbf{Cat}$, $\mathbf{A} \cap
\mathbf{YCCat}$ is closed under $\mathbb{1}$ and $\otimes$ (`ObjectProperty.IsMonoidal`). -/
theorem isMonoidal_ycInterSubconstruct {T : TNorm} (hT : IsContinuousTNorm T)
    {P : ObjectProperty (RealCat.{u} T)} (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    let : Fact (IsContinuousTNorm T) := ⟨hT⟩
    (ycInterSubconstruct P).IsMonoidal := by
  let : Fact (IsContinuousTNorm T) := ⟨hT⟩
  have hS := isSuitableSubset_subconstructTwoPointSet hP
  have heq := eq_realCatSubconstruct_subconstructTwoPointSet hP
  refine { prop_unit := ?_, prop_tensor := fun X₁ X₂ h₁ h₂ ↦ ?_ }
  · have hu : P (ycTerminalRealCat T) := by rw [heq]; exact fun _ _ ↦ hS.top_mem
    exact hu
  · have ht : P (ycTensorRealCat X₁.val.obj X₂.val.obj) := by
      rw [heq] at h₁ h₂ ⊢
      exact fun p q ↦ hS.tnorm_mem (h₁ p.1 q.1) (h₂ p.2 q.2)
    exact ht

/-- For any stable subconstruct $\mathbf{A}$ of $[0, 1]\text{-}\mathbf{Cat}$, $\mathbf{A} \cap
\mathbf{YCCat}$ is closed under internal homs $([(X, r) \to (Y, s)], d_\otimes)$
(`ObjectProperty.IsMonoidalClosed`). -/
theorem isMonoidalClosed_ycInterSubconstruct {T : TNorm} (hT : IsContinuousTNorm T)
    {P : ObjectProperty (RealCat.{u} T)} (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    let : Fact (IsContinuousTNorm T) := ⟨hT⟩
    (ycInterSubconstruct P).IsMonoidalClosed := by
  let : Fact (IsContinuousTNorm T) := ⟨hT⟩
  refine { prop_ihom := fun X Y _ hY ↦ ?_ }
  have hS := isSuitableSubset_subconstructTwoPointSet hP
  have heq := eq_realCatSubconstruct_subconstructTwoPointSet hP
  have hHom : P (ycHomRealCat X.val.obj Y.val.obj) := by
    rw [heq] at hY ⊢
    intro f g
    have hpair : (ycHomVal f.1 g.1, ycHomVal g.1 f.1) =
        ⨅ x : X.val.obj.carrier, (Y.val.obj.homVal (f.1 x) (g.1 x),
          Y.val.obj.homVal (g.1 x) (f.1 x)) :=
      Prod.ext
        (Prod.fst_iInf (fun x : X.val.obj.carrier ↦
          (Y.val.obj.homVal (f.1 x) (g.1 x), Y.val.obj.homVal (g.1 x) (f.1 x)))).symm
        (Prod.snd_iInf (fun x : X.val.obj.carrier ↦
          (Y.val.obj.homVal (f.1 x) (g.1 x), Y.val.obj.homVal (g.1 x) (f.1 x)))).symm
    change (ycHomVal f.1 g.1, ycHomVal g.1 f.1) ∈ subconstructTwoPointSet P
    rw [hpair]
    exact hS.iInf_mem fun x ↦ hY (f.1 x) (g.1 x)
  exact hHom

/-- For any continuous t-norm $T$ and any stable subconstruct $\mathbf{A}$ of
$[0, 1]\text{-}\mathbf{Cat}$, the full subcategory $(\mathbf{A} \cap \mathbf{YCCat}, \otimes,
\mathbb{1})$ is monoidal closed. -/
@[instance_reducible]
noncomputable def monoidalClosed_ycInterSubconstruct {T : TNorm} (hT : IsContinuousTNorm T)
    {P : ObjectProperty (RealCat.{u} T)} (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    let : Fact (IsContinuousTNorm T) := ⟨hT⟩
    let : (ycInterSubconstruct P).IsMonoidal := isMonoidal_ycInterSubconstruct hT hP
    MonoidalClosed (ycInterSubconstruct P).FullSubcategory := by
  let : Fact (IsContinuousTNorm T) := ⟨hT⟩
  let : (ycInterSubconstruct P).IsMonoidal := isMonoidal_ycInterSubconstruct hT hP
  have : (ycInterSubconstruct P).IsMonoidalClosed := isMonoidalClosed_ycInterSubconstruct hT hP
  exact inferInstance

end MonoidalAndCartesian

end Papers.arxiv_2401_01071
