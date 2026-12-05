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

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Order.ScottContinuity
public import Papers.arxiv_2401_01071.StableSubconstructs

import Mathlib.Data.Fintype.Basic
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Order.OrderClosed

/-!
# Yoneda Completeness, Yoneda Continuity, and Canonical Examples in $\mathbf{YCCat}$

This module formalizes forward Cauchy nets, Yoneda limits, Yoneda completeness, Yoneda continuous
$[0, 1]$-functors, the category $\mathbf{YCCat}$, and canonical examples of Yoneda complete
$[0, 1]$-categories (finite $[0, 1]$-categories, directed-complete preorders and Scott continuous
maps, and $([0, 1], R_T)$) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01071.IsForwardCauchy`, `Papers.arxiv_2401_01071.cauchyTail`,
  `Papers.arxiv_2401_01071.IsYonedaLimit`, `Papers.arxiv_2401_01071.IsYonedaComplete`,
  `Papers.arxiv_2401_01071.yonedaLim`, `Papers.arxiv_2401_01071.IsYonedaContinuous`,
  `Papers.arxiv_2401_01071.YCCat`, `Papers.arxiv_2401_01071.yccatToRealCat`.
- `Papers.arxiv_2401_01071.isYonedaComplete_of_finite`,
  `Papers.arxiv_2401_01071.isYonedaComplete_preorderRealCat_iff`,
  `Papers.arxiv_2401_01071.isYonedaContinuous_preorderRealCat_iff_scottContinuous`,
  `Papers.arxiv_2401_01071.unitIntervalResidRealCat`,
  `Papers.arxiv_2401_01071.isYonedaComplete_unitIntervalResidRealCat`.

## Source correspondence

From `main.tex` (`arXiv:2401.01071`, `v1`):

- Definition 5.1 & $\mathbf{YCCat}$ (lines 822–830): `cauchyTail`, `IsForwardCauchy`,
  `IsYonedaLimit`, `IsYonedaComplete`, `yonedaLim`, `RealFunctor.isForwardCauchy_comp`,
  `IsYonedaContinuous`, `YCCat`, `yccatToRealCat`.
- Example 5.2(1)–(3) (lines 832–840): `exists_yonedaLimit_of_finite`,
  `isYonedaComplete_of_finite`, `isYonedaComplete_preorderRealCat_iff`,
  `isYonedaContinuous_preorderRealCat_iff_scottContinuous`, `unitIntervalResidRealCat`,
  `isYonedaComplete_unitIntervalResidRealCat`, `uliftUnitIntervalResidRealCat`,
  `isYonedaComplete_uliftUnitIntervalResidRealCat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open CategoryTheory unitInterval

@[simp] private lemma unitInterval_bot_eq_zero : (⊥ : I) = 0 := rfl
@[simp] private lemma unitInterval_top_eq_one : (⊤ : I) = 1 := rfl

section ContinuousTNormInfHelpers

/-- For a continuous t-norm $T$, right translation $x \mapsto T(x, y)$ distributes over nonempty
infima in $[0, 1]$. -/
theorem IsContinuousTNorm.sInf_mul_of_nonempty {T : TNorm} (hT : IsContinuousTNorm T)
    {S : Set I} (hne : S.Nonempty) (y : I) :
    T (sInf S) y = ⨅ x ∈ S, T x y := by
  apply le_antisymm
  · exact le_iInf₂ fun x hx ↦ T.mono (sInf_le hx) le_rfl
  · let r : I := ⨅ x ∈ S, T x y
    have hcl : IsClosed { z : I | r ≤ T z y } :=
      isClosed_le continuous_const (hT.continuous_left y)
    exact closure_minimal (fun x hx ↦ by change r ≤ T x y; exact iInf₂_le x hx) hcl
      ((isGLB_sInf S).mem_closure hne)

/-- For a continuous t-norm $T$, left translation $y \mapsto T(x, y)$ distributes over nonempty
infima in $[0, 1]$. -/
theorem IsContinuousTNorm.mul_sInf_of_nonempty {T : TNorm} (hT : IsContinuousTNorm T)
    (x : I) {S : Set I} (hne : S.Nonempty) :
    T x (sInf S) = ⨅ y ∈ S, T x y := by
  rw [T.comm, hT.sInf_mul_of_nonempty hne x]; simp only [T.comm x]

/-- Indexed nonempty infimum preservation on the left for a continuous t-norm $T$. -/
theorem IsContinuousTNorm.iInf_mul_of_nonempty {T : TNorm} (hT : IsContinuousTNorm T)
    {ι : Sort*} [Nonempty ι] (f : ι → I) (y : I) :
    T (⨅ i, f i) y = ⨅ i, T (f i) y := by
  rw [iInf, hT.sInf_mul_of_nonempty (Set.range_nonempty f) y, iInf_range]

/-- Indexed nonempty infimum preservation on the right for a continuous t-norm $T$. -/
theorem IsContinuousTNorm.mul_iInf_of_nonempty {T : TNorm} (hT : IsContinuousTNorm T)
    {ι : Sort*} [Nonempty ι] (x : I) (f : ι → I) :
    T x (⨅ i, f i) = ⨅ i, T x (f i) := by
  rw [T.comm, hT.iInf_mul_of_nonempty f x]; simp only [T.comm x]

/-- Tail infimum distribution on the left for a continuous t-norm $T$. -/
lemma tnorm_biInf_ge_left {T : TNorm} (hT : IsContinuousTNorm T)
    {D : Type*} [Preorder D] (m : D) (f : D → I) (y : I) :
    T (⨅ (j : D) (_ : m ≤ j), f j) y = ⨅ (j : D) (_ : m ≤ j), T (f j) y := by
  have : Nonempty { j : D // m ≤ j } := ⟨⟨m, le_rfl⟩⟩
  calc
    T (⨅ (j : D) (_ : m ≤ j), f j) y
      = T (⨅ j : { j : D // m ≤ j }, f j.1) y := by rw [iInf_subtype]
    _ = ⨅ j : { j : D // m ≤ j }, T (f j.1) y := hT.iInf_mul_of_nonempty _ y
    _ = ⨅ (j : D) (_ : m ≤ j), T (f j) y := by rw [iInf_subtype]

/-- Tail infimum distribution on the right for a continuous t-norm $T$. -/
lemma tnorm_biInf_ge_right {T : TNorm} (hT : IsContinuousTNorm T)
    {D : Type*} [Preorder D] (x : I) (m : D) (f : D → I) :
    T x (⨅ (j : D) (_ : m ≤ j), f j) = ⨅ (j : D) (_ : m ≤ j), T x (f j) := by
  rw [T.comm, tnorm_biInf_ge_left hT m f x]; simp only [T.comm x]

end ContinuousTNormInfHelpers

section YonedaDefinitions

universe u v

/-- Forward Cauchy tail $\bigwedge_{i \le j \le k} r(x_j, x_k)$ of a net $x_\bullet$ in $(X, r)$ at
index $i$. -/
noncomputable def cauchyTail {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (x : D → A.carrier) (i : D) : I :=
  ⨅ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), A.homVal (x j) (x k)

/-- Definitional expansion of `cauchyTail`. -/
lemma cauchyTail_def {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (x : D → A.carrier) (i : D) :
    cauchyTail A x i = ⨅ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), A.homVal (x j) (x k) := rfl

/-- Pointwise bound `cauchyTail A x i ≤ r(x_j, x_k)` whenever $i \le j \le k$. -/
lemma cauchyTail_le {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (x : D → A.carrier) {i j k : D} (hij : i ≤ j) (hjk : j ≤ k) :
    cauchyTail A x i ≤ A.homVal (x j) (x k) :=
  iInf₂_le_of_le j hij (iInf₂_le k hjk)

/-- Monotonicity of `cauchyTail A x` in the index $i$. -/
lemma monotone_cauchyTail {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (x : D → A.carrier) : Monotone (cauchyTail A x) :=
  fun _ _ h₁₂ ↦ le_iInf₂ fun _ hij ↦ le_iInf₂ fun _ hjk ↦ cauchyTail_le A x (h₁₂.trans hij) hjk

/-- A net $x : D \to X$ in a $[0, 1]$-category $(X, r)$ is *forward Cauchy* if
$\bigvee_{i \in D} \bigwedge_{i \le j \le k} r(x_j, x_k) = 1$. -/
def IsForwardCauchy {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (x : D → A.carrier) : Prop :=
  (⨆ i : D, ⨅ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), A.homVal (x j) (x k)) = 1

/-- Definitional expansion of `IsForwardCauchy`. -/
lemma isForwardCauchy_def {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (x : D → A.carrier) :
    IsForwardCauchy A x =
      ((⨆ i : D, ⨅ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), A.homVal (x j) (x k)) = 1) := rfl

/-- Unfolding characterization of `IsForwardCauchy`. -/
@[simp, grind =] lemma isForwardCauchy_iff {T : TNorm} {A : RealCat.{u} T} {D : Type v}
    [Preorder D] {x : D → A.carrier} :
    IsForwardCauchy A x ↔
      (⨆ i : D, ⨅ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), A.homVal (x j) (x k)) = 1 := Iff.rfl

/-- Reformulation of `IsForwardCauchy` via `cauchyTail`. -/
lemma isForwardCauchy_iff_iSup_cauchyTail {T : TNorm} {A : RealCat.{u} T} {D : Type v}
    [Preorder D] {x : D → A.carrier} :
    IsForwardCauchy A x ↔ (⨆ i : D, cauchyTail A x i) = 1 := Iff.rfl

/-- Every constant net on a nonempty preordered index set is forward Cauchy. -/
lemma isForwardCauchy_const {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D] [Nonempty D]
    (a : A.carrier) : IsForwardCauchy A (fun _ : D ↦ a) := by
  rw [isForwardCauchy_iff_iSup_cauchyTail]
  refine le_antisymm le_one' ?_
  obtain ⟨i₀⟩ := ‹Nonempty D›
  refine le_iSup_of_le i₀ (le_iInf₂ fun _ _ ↦ le_iInf₂ fun _ _ ↦ ?_)
  rw [A.refl]

/-- Any $[0, 1]$-functor $f : A \longrightarrow B$ maps forward Cauchy nets in $A$ to forward Cauchy
nets in $B$. -/
theorem RealFunctor.isForwardCauchy_comp {T : TNorm} {A B : RealCat.{u} T} (f : A ⟶ B)
    {D : Type v} [Preorder D] {x : D → A.carrier} (hx : IsForwardCauchy A x) :
    IsForwardCauchy B (fun i ↦ f (x i)) := by
  rw [isForwardCauchy_iff_iSup_cauchyTail] at hx ⊢
  refine le_antisymm le_one' ?_
  rw [← hx]
  exact iSup_mono fun i ↦ le_iInf₂ fun j hij ↦ le_iInf₂ fun k hjk ↦
    (cauchyTail_le A x hij hjk).trans (RealCat.hom_map_le f (x j) (x k))

/-- An element $a \in X$ is a *Yoneda limit* of a net $x : D \to X$ in $(X, r)$ if
$r(a, z) = \bigvee_{i \in D} \bigwedge_{i \le j} r(x_j, z)$ for all $z \in X$. -/
def IsYonedaLimit {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (x : D → A.carrier) (a : A.carrier) : Prop :=
  ∀ z : A.carrier, A.homVal a z = ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), A.homVal (x j) z

/-- Definitional expansion of `IsYonedaLimit`. -/
lemma isYonedaLimit_def {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D]
    (x : D → A.carrier) (a : A.carrier) :
    IsYonedaLimit A x a =
      ∀ z : A.carrier, A.homVal a z = ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), A.homVal (x j) z := rfl

/-- Unfolding characterization of `IsYonedaLimit`. -/
@[simp, grind =] lemma isYonedaLimit_iff {T : TNorm} {A : RealCat.{u} T} {D : Type v} [Preorder D]
    {x : D → A.carrier} {a : A.carrier} :
    IsYonedaLimit A x a ↔
      ∀ z : A.carrier, A.homVal a z = ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), A.homVal (x j) z := Iff.rfl

/-- Every constant net on a nonempty preordered index set has its constant value as Yoneda limit. -/
lemma isYonedaLimit_const {T : TNorm} (A : RealCat.{u} T) {D : Type v} [Preorder D] [Nonempty D]
    (a : A.carrier) : IsYonedaLimit A (fun _ : D ↦ a) a := by
  intro z
  apply le_antisymm
  · obtain ⟨i₀⟩ := ‹Nonempty D›
    exact le_iSup_of_le i₀ (le_iInf₂ fun _ _ ↦ le_rfl)
  · exact iSup_le fun i ↦ iInf₂_le i le_rfl

/-- Evaluating `IsYonedaLimit A x a` at $z = a$ yields $\bigvee_i \bigwedge_{j \ge i} r(x_j, a) =
1$. -/
lemma IsYonedaLimit.iSup_iInf_self {T : TNorm} {A : RealCat.{u} T} {D : Type v} [Preorder D]
    {x : D → A.carrier} {a : A.carrier} (ha : IsYonedaLimit A x a) :
    (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), A.homVal (x j) a) = 1 := by
  rw [← ha a, A.refl]

/-- Two Yoneda limits of the same net satisfy $r(a, b) = 1$ and $r(b, a) = 1$. -/
lemma IsYonedaLimit.homVal_eq_one {T : TNorm} {A : RealCat.{u} T} {D : Type v} [Preorder D]
    {x : D → A.carrier} {a b : A.carrier}
    (ha : IsYonedaLimit A x a) (hb : IsYonedaLimit A x b) :
    A.homVal a b = 1 := by
  rw [ha b, ← hb b, A.refl]

/-- Transporting `IsYonedaLimit` across mutually isomorphic objects ($r(a, b) = r(b, a) = 1$). -/
lemma IsYonedaLimit.of_homVal_eq_one {T : TNorm} {A : RealCat.{u} T} {D : Type v} [Preorder D]
    {x : D → A.carrier} {a b : A.carrier} (ha : IsYonedaLimit A x a)
    (hab : A.homVal a b = 1) (hba : A.homVal b a = 1) :
    IsYonedaLimit A x b := by
  intro z
  rw [← ha z]
  apply le_antisymm
  · have htr := A.trans a b z; rw [hab, T.one_right] at htr; exact htr
  · have htr := A.trans b a z; rw [hba, T.one_right] at htr; exact htr

/-- Left-hom lower bound for any Yoneda limit over a directed index set:
$\bigvee_i \bigwedge_{j \ge i} r(z, x_j) \le r(z, a)$. -/
theorem IsYonedaLimit.iSup_iInf_homVal_le {T : TNorm} (hT : IsContinuousTNorm T)
    {A : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {x : D → A.carrier} {a : A.carrier} (ha : IsYonedaLimit A x a) (z : A.carrier) :
    (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), A.homVal z (x j)) ≤ A.homVal z a := by
  refine iSup_le fun i₀ ↦ ?_
  let b : I := ⨅ (j : D) (_ : i₀ ≤ j), A.homVal z (x j)
  have hstep : ∀ i₁ : D, T (⨅ (j : D) (_ : i₁ ≤ j), A.homVal (x j) a) b ≤ A.homVal z a := by
    intro i₁
    obtain ⟨m, hi₀m, hi₁m⟩ := exists_ge_ge i₀ i₁
    have hb : b ≤ A.homVal z (x m) := iInf₂_le m hi₀m
    have hc : (⨅ (j : D) (_ : i₁ ≤ j), A.homVal (x j) a) ≤ A.homVal (x m) a := iInf₂_le m hi₁m
    exact (T.mono hc hb).trans (A.trans z (x m) a)
  calc
    b = T 1 b := (T.one_left b).symm
    _ = T (⨆ i₁ : D, ⨅ (j : D) (_ : i₁ ≤ j), A.homVal (x j) a) b := by rw [ha.iSup_iInf_self]
    _ = ⨆ i₁ : D, T (⨅ (j : D) (_ : i₁ ≤ j), A.homVal (x j) a) b := hT.iSup_mul _ b
    _ ≤ A.homVal z a := iSup_le hstep

/-- Consequently, if $x_\bullet$ is forward Cauchy with Yoneda limit $a$, then for every $i$ and
$j \ge i$ we have $\mathrm{cauchyTail}(x_\bullet, i) \le r(x_j, a)$. -/
lemma IsYonedaLimit.cauchyTail_le_homVal {T : TNorm} (hT : IsContinuousTNorm T)
    {A : RealCat.{u} T} {D : Type v} [Preorder D] [IsDirectedOrder D]
    {x : D → A.carrier} {a : A.carrier} (ha : IsYonedaLimit A x a) {i j : D} (hij : i ≤ j) :
    cauchyTail A x i ≤ A.homVal (x j) a := by
  calc
    cauchyTail A x i
      ≤ ⨅ (k : D) (_ : j ≤ k), A.homVal (x j) (x k) :=
        le_iInf₂ fun k hjk ↦ cauchyTail_le A x hij hjk
    _ ≤ ⨆ m : D, ⨅ (k : D) (_ : m ≤ k), A.homVal (x j) (x k) :=
        le_iSup (fun m : D ↦ ⨅ (k : D) (_ : m ≤ k), A.homVal (x j) (x k)) j
    _ ≤ A.homVal (x j) a := ha.iSup_iInf_homVal_le hT (x j)

/-- Every $[0, 1]$-functor $g : A \longrightarrow B$ automatically satisfies the lower inequality
$s(g(a), y) \le \bigvee_i \bigwedge_{j \ge i} s(g(x_j), y)$ on any Yoneda limit $a = \lim x_i$. -/
lemma RealFunctor.homVal_le_iSup_iInf_map {T : TNorm} (hT : IsContinuousTNorm T)
    {A B : RealCat.{u} T} (g : A ⟶ B) {D : Type v} [Preorder D]
    {x : D → A.carrier} {a : A.carrier} (ha : IsYonedaLimit A x a) (y : B.carrier) :
    B.homVal (g a) y ≤ ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), B.homVal (g (x j)) y := by
  have hstep : ∀ i : D,
      T (B.homVal (g a) y) (⨅ (j : D) (_ : i ≤ j), A.homVal (x j) a) ≤
        ⨅ (j : D) (_ : i ≤ j), B.homVal (g (x j)) y := fun i ↦
    le_iInf₂ fun j hij ↦
      (T.mono le_rfl ((iInf₂_le j hij).trans (RealCat.hom_map_le g (x j) a))).trans
        (B.trans (g (x j)) (g a) y)
  calc
    B.homVal (g a) y
      = T (B.homVal (g a) y) 1 := (T.one_right _).symm
    _ = T (B.homVal (g a) y) (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), A.homVal (x j) a) := by
          rw [ha.iSup_iInf_self]
    _ = ⨆ i : D, T (B.homVal (g a) y) (⨅ (j : D) (_ : i ≤ j), A.homVal (x j) a) :=
          hT.mul_iSup _ _
    _ ≤ ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), B.homVal (g (x j)) y := iSup_mono hstep

/-- A $[0, 1]$-category $(X, r)$ in `RealCat.{u} T` is *Yoneda complete* if every forward Cauchy net
indexed by a nonempty directed preorder $D : \mathrm{Type}\ u$ admits a Yoneda limit in $X$. -/
def IsYonedaComplete {T : TNorm} (A : RealCat.{u} T) : Prop :=
  ∀ ⦃D : Type u⦄ [Preorder D] [Nonempty D] [IsDirectedOrder D] (x : D → A.carrier),
    IsForwardCauchy A x → ∃ a : A.carrier, IsYonedaLimit A x a

/-- Definitional expansion of `IsYonedaComplete`. -/
lemma isYonedaComplete_def {T : TNorm} (A : RealCat.{u} T) :
    IsYonedaComplete A =
      ∀ ⦃D : Type u⦄ [Preorder D] [Nonempty D] [IsDirectedOrder D] (x : D → A.carrier),
        IsForwardCauchy A x → ∃ a : A.carrier, IsYonedaLimit A x a := rfl

/-- Unfolding characterization of `IsYonedaComplete`. -/
@[simp, grind =] lemma isYonedaComplete_iff {T : TNorm} {A : RealCat.{u} T} :
    IsYonedaComplete A ↔
      ∀ ⦃D : Type u⦄ [Preorder D] [Nonempty D] [IsDirectedOrder D] (x : D → A.carrier),
        IsForwardCauchy A x → ∃ a : A.carrier, IsYonedaLimit A x a := Iff.rfl

/-- Chosen Yoneda limit $\lim x_\lambda$ of a forward Cauchy net in a Yoneda complete
$[0, 1]$-category. -/
noncomputable def yonedaLim {T : TNorm} {A : RealCat.{u} T} (hA : IsYonedaComplete A)
    {D : Type u} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    (x : D → A.carrier) (hx : IsForwardCauchy A x) : A.carrier :=
  (hA x hx).choose

/-- `yonedaLim hA x hx` is a Yoneda limit of `x`. -/
lemma isYonedaLimit_yonedaLim {T : TNorm} {A : RealCat.{u} T} (hA : IsYonedaComplete A)
    {D : Type u} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    (x : D → A.carrier) (hx : IsForwardCauchy A x) :
    IsYonedaLimit A x (yonedaLim hA x hx) :=
  (hA x hx).choose_spec

/-- A $[0, 1]$-functor $f : A \longrightarrow B$ is *Yoneda continuous* if it preserves Yoneda
limits of all forward Cauchy nets indexed by nonempty directed preorders $D : \mathrm{Type}\ u$. -/
def IsYonedaContinuous {T : TNorm} {A B : RealCat.{u} T} (f : A ⟶ B) : Prop :=
  ∀ ⦃D : Type u⦄ [Preorder D] [Nonempty D] [IsDirectedOrder D] (x : D → A.carrier),
    IsForwardCauchy A x → ∀ a : A.carrier, IsYonedaLimit A x a →
      IsYonedaLimit B (fun i ↦ f (x i)) (f a)

/-- Definitional expansion of `IsYonedaContinuous`. -/
lemma isYonedaContinuous_def {T : TNorm} {A B : RealCat.{u} T} (f : A ⟶ B) :
    IsYonedaContinuous f =
      ∀ ⦃D : Type u⦄ [Preorder D] [Nonempty D] [IsDirectedOrder D] (x : D → A.carrier),
        IsForwardCauchy A x → ∀ a : A.carrier, IsYonedaLimit A x a →
          IsYonedaLimit B (fun i ↦ f (x i)) (f a) := rfl

/-- Unfolding characterization of `IsYonedaContinuous`. -/
@[simp, grind =] lemma isYonedaContinuous_iff {T : TNorm} {A B : RealCat.{u} T} {f : A ⟶ B} :
    IsYonedaContinuous f ↔
      ∀ ⦃D : Type u⦄ [Preorder D] [Nonempty D] [IsDirectedOrder D] (x : D → A.carrier),
        IsForwardCauchy A x → ∀ a : A.carrier, IsYonedaLimit A x a →
          IsYonedaLimit B (fun i ↦ f (x i)) (f a) := Iff.rfl

/-- The identity $[0, 1]$-functor is Yoneda continuous. -/
lemma isYonedaContinuous_id {T : TNorm} (A : RealCat.{u} T) :
    IsYonedaContinuous (𝟙 A) :=
  fun _ _ _ _ _ _ _ ha ↦ ha

/-- Composition of Yoneda continuous $[0, 1]$-functors is Yoneda continuous. -/
lemma IsYonedaContinuous.comp {T : TNorm} {A B C : RealCat.{u} T}
    {f : A ⟶ B} {g : B ⟶ C} (hf : IsYonedaContinuous f) (hg : IsYonedaContinuous g) :
    IsYonedaContinuous (f ≫ g) :=
  fun _ _ _ _ x hx a ha ↦ hg (fun i ↦ f (x i)) (RealFunctor.isForwardCauchy_comp f hx) (f a)
    (hf x hx a ha)

/-- Every constant $[0, 1]$-functor is Yoneda continuous. -/
lemma isYonedaContinuous_const {T : TNorm} (A B : RealCat.{u} T) (b : B.carrier) :
    IsYonedaContinuous (⟨fun _ : A.carrier ↦ b, fun _ _ ↦ by rw [B.refl]; exact le_one'⟩ : A ⟶ B) :=
  fun _ _ _ _ _ _ _ _ ↦ isYonedaLimit_const B b

/-- Bundled category $\mathbf{YCCat}$ of Yoneda complete $[0, 1]$-categories and Yoneda continuous
$[0, 1]$-functors. -/
structure YCCat (T : TNorm) where
  /-- Underlying $[0, 1]$-category. -/
  obj : RealCat.{u} T
  /-- Witness that the underlying $[0, 1]$-category is Yoneda complete. -/
  isComplete : IsYonedaComplete obj

namespace YCCat

variable {T : TNorm}

/-- A morphism in `YCCat T` is a Yoneda continuous $[0, 1]$-functor. -/
@[ext]
structure Hom (X Y : YCCat.{u} T) where
  /-- Underlying $[0, 1]$-functor. -/
  hom : X.obj ⟶ Y.obj
  /-- Witness of Yoneda continuity. -/
  isContinuous : IsYonedaContinuous hom

/-- Category instance on `YCCat.{u} T`. -/
instance instCategory (T : TNorm) : Category.{u} (YCCat.{u} T) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, isYonedaContinuous_id X.obj⟩
  comp f g := ⟨f.hom ≫ g.hom, f.isContinuous.comp g.isContinuous⟩

@[simp, grind =] lemma id_hom (X : YCCat.{u} T) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl
@[simp, grind =] lemma comp_hom {X Y Z : YCCat.{u} T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

@[ext] lemma hom_ext {X Y : YCCat.{u} T} {f g : X ⟶ Y}
    (h : ∀ x : X.obj.carrier, f.hom x = g.hom x) : f = g :=
  Hom.ext (RealCat.hom_ext h)

end YCCat

/-- Faithful forgetful functor $\mathbf{YCCat} \to [0, 1]\text{-}\mathbf{Cat}$. -/
def yccatToRealCat (T : TNorm) : YCCat.{u} T ⥤ RealCat.{u} T where
  obj X := X.obj
  map f := f.hom

@[simp, grind =] lemma yccatToRealCat_obj (T : TNorm) (X : YCCat.{u} T) :
    (yccatToRealCat.{u} T).obj X = X.obj := rfl
@[simp, grind =] lemma yccatToRealCat_map {T : TNorm} {X Y : YCCat.{u} T} (f : X ⟶ Y) :
    (yccatToRealCat.{u} T).map f = f.hom := rfl

instance instFaithfulYCCatToRealCat (T : TNorm) : (yccatToRealCat.{u} T).Faithful :=
  ⟨fun h ↦ YCCat.Hom.ext h⟩

end YonedaDefinitions

section YonedaExamples

universe u v

private lemma exists_upperBound_finset_of_isDirectedOrder {D : Type v}
    [Preorder D] [Nonempty D] [IsDirectedOrder D] (s : Finset D) :
    ∃ m : D, ∀ d ∈ s, d ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨m₀⟩ := ‹Nonempty D›
    exact ⟨m₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert a s _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨k, hak, hmk⟩ := exists_ge_ge a m
    refine ⟨k, fun d hd ↦ ?_⟩
    rcases Finset.mem_insert.mp hd with rfl | hds
    · exact hak
    · exact (hm d hds).trans hmk

private lemma exists_cofinal_const_of_finite {X : Type u} [Finite X] {D : Type v}
    [Preorder D] [Nonempty D] [IsDirectedOrder D] (x : D → X) :
    ∃ a : X, ∀ i : D, ∃ j : D, i ≤ j ∧ x j = a := by
  classical
  cases nonempty_fintype X
  by_contra! h
  choose idx hidx using h
  obtain ⟨m, hm⟩ := exists_upperBound_finset_of_isDirectedOrder (Finset.univ.image idx)
  exact hidx (x m) m (hm (idx (x m)) (Finset.mem_image_of_mem idx (Finset.mem_univ _))) rfl

/-- Every forward Cauchy net in a finite $[0, 1]$-category over a continuous t-norm admits a Yoneda
limit (indexed over an arbitrary directed universe $D : \mathrm{Type}\ v$). -/
theorem exists_yonedaLimit_of_finite {T : TNorm} (hT : IsContinuousTNorm T)
    (A : RealCat.{u} T) [Finite A.carrier] {D : Type v}
    [Preorder D] [Nonempty D] [IsDirectedOrder D]
    {x : D → A.carrier} (hx : IsForwardCauchy A x) :
    ∃ a : A.carrier, IsYonedaLimit A x a := by
  obtain ⟨a, ha⟩ := exists_cofinal_const_of_finite x
  refine ⟨a, fun z ↦ le_antisymm ?_ ?_⟩
  · have hstep : ∀ i : D,
        T (A.homVal a z) (cauchyTail A x i) ≤ ⨅ (j : D) (_ : i ≤ j), A.homVal (x j) z := by
      intro i
      refine le_iInf₂ fun j hij ↦ ?_
      obtain ⟨k, hjk, hxk⟩ := ha j
      have hc : cauchyTail A x i ≤ A.homVal (x j) a := hxk ▸ cauchyTail_le A x hij hjk
      exact (T.mono le_rfl hc).trans (A.trans (x j) a z)
    calc
      A.homVal a z
        = T (A.homVal a z) 1 := (T.one_right _).symm
      _ = T (A.homVal a z) (⨆ i : D, cauchyTail A x i) := by
            rw [← isForwardCauchy_iff_iSup_cauchyTail.mp hx]
      _ = ⨆ i : D, T (A.homVal a z) (cauchyTail A x i) := hT.mul_iSup _ _
      _ ≤ ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), A.homVal (x j) z := iSup_mono hstep
  · refine iSup_le fun i ↦ ?_
    obtain ⟨j, hij, hxj⟩ := ha i
    exact (iInf₂_le j hij).trans (hxj ▸ le_rfl)

/-- Every finite $[0, 1]$-category over a continuous t-norm is Yoneda complete. -/
theorem isYonedaComplete_of_finite {T : TNorm} (hT : IsContinuousTNorm T)
    (A : RealCat.{u} T) [Finite A.carrier] :
    IsYonedaComplete A :=
  fun _ _ _ _ _ hx ↦ exists_yonedaLimit_of_finite hT A hx

private lemma exists_eventually_monotone_of_isForwardCauchy_preorder {T : TNorm}
    {X : Type u} [Preorder X] {D : Type v} [Preorder D] [Nonempty D]
    {x : D → X} (hx : IsForwardCauchy (preorderRealCat.{u} T X) x) :
    ∃ i₀ : D, ∀ ⦃j k : D⦄, i₀ ≤ j → j ≤ k → x j ≤ x k := by
  by_contra! h
  have hc0 : ∀ i : D, cauchyTail (preorderRealCat.{u} T X) x i = 0 := by
    intro i
    obtain ⟨j, k, hij, hjk, hnot⟩ := h i
    refine le_antisymm ?_ nonneg'
    exact (cauchyTail_le (preorderRealCat.{u} T X) x hij hjk).trans
      (preorderHomVal_eq_zero_iff.mpr hnot).le
  have h1 : (⨆ i : D, cauchyTail (preorderRealCat.{u} T X) x i) = 0 := by
    simp only [hc0, iSup_const]
  have hx' : (⨆ i : D, cauchyTail (preorderRealCat.{u} T X) x i) = 1 := hx
  exact zero_ne_one (h1.symm.trans hx')

private lemma isYonedaLimit_preorderRealCat_iff_isLUB_tail {T : TNorm} {X : Type u} [Preorder X]
    {D : Type v} [Preorder D] [Nonempty D] [IsDirectedOrder D]
    {x : D → X} {i₀ : D} (hmono : ∀ ⦃j k : D⦄, i₀ ≤ j → j ≤ k → x j ≤ x k) {a : X} :
    IsYonedaLimit (preorderRealCat.{u} T X) x a ↔
      IsLUB { w : X | ∃ j : D, i₀ ≤ j ∧ x j = w } a := by
  constructor
  · intro ha
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, hij, rfl⟩
      have h1 : (⨆ i : D, ⨅ (k : D) (_ : i ≤ k), preorderHomVal X (x k) a) = 1 :=
        ha.iSup_iInf_self
      by_contra hnot
      have hall : ∀ i : D, (⨅ (k : D) (_ : i ≤ k), preorderHomVal X (x k) a) = 0 := by
        intro i
        obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
        have hxm : ¬ x m ≤ a := fun hma ↦ hnot ((hmono hij hjm).trans hma)
        exact le_antisymm
          ((iInf₂_le m him).trans (preorderHomVal_eq_zero_iff.mpr hxm).le) nonneg'
      simp only [hall, iSup_const] at h1
      exact zero_ne_one h1
    · intro z hz
      have h1 : (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), preorderHomVal X (x j) z) = 1 := by
        refine le_antisymm le_one' (le_iSup_of_le i₀ (le_iInf₂ fun j hij ↦ ?_))
        exact (preorderHomVal_eq_one_iff.mpr (hz ⟨j, hij, rfl⟩)).ge
      have haz : preorderHomVal X a z = 1 := (ha z).trans h1
      exact preorderHomVal_eq_one_iff.mp haz
  · intro hlub z
    let z' : X := z
    change preorderHomVal X a z' = ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), preorderHomVal X (x j) z'
    by_cases haz : a ≤ z'
    · rw [preorderHomVal_eq_one_iff.mpr haz]
      exact (le_antisymm le_one' (le_iSup_of_le i₀ (le_iInf₂ fun j hij ↦
        (preorderHomVal_eq_one_iff.mpr ((hlub.1 ⟨j, hij, rfl⟩).trans haz)).ge))).symm
    · rw [preorderHomVal_eq_zero_iff.mpr haz]
      refine (le_antisymm (iSup_le fun i ↦ ?_) nonneg').symm
      obtain ⟨m, hi₀m, him⟩ := exists_ge_ge i₀ i
      have hnot : ¬ ∀ k : D, m ≤ k → x k ≤ z' := by
        intro hall
        refine haz (hlub.2 ?_)
        rintro _ ⟨j, hij, rfl⟩
        obtain ⟨k, hmk, hjk⟩ := exists_ge_ge m j
        exact (hmono hij hjk).trans (hall k hmk)
      push Not at hnot
      obtain ⟨k, hmk, hxk⟩ := hnot
      exact (iInf₂_le k (him.trans hmk)).trans (preorderHomVal_eq_zero_iff.mpr hxk).le

/-- A crisp preorder $(X, r_\le)$ is Yoneda complete as a $[0, 1]$-category if and only if $(X,
\le)$ is a directed-complete preorder (`Order.IsDirectedComplete X`). -/
theorem isYonedaComplete_preorderRealCat_iff (T : TNorm) (X : Type u) [Preorder X] :
    IsYonedaComplete (preorderRealCat.{u} T X) ↔ Order.IsDirectedComplete X := by
  constructor
  · refine fun hYC ↦ ⟨fun d hne hdir ↦ ?_⟩
    have : Nonempty d := hne.to_subtype
    have : IsDirectedOrder d := hdir.isDirectedOrder
    let x : d → (preorderRealCat.{u} T X).carrier := Subtype.val
    have hx : IsForwardCauchy (preorderRealCat.{u} T X) x := by
      change (⨆ i : d, cauchyTail (preorderRealCat.{u} T X) (fun j : d ↦ j.1) i) = 1
      obtain ⟨i₀⟩ := ‹Nonempty d›
      refine le_antisymm le_one' (le_iSup_of_le i₀ (le_iInf₂ fun j _ ↦ le_iInf₂ fun k hjk ↦ ?_))
      exact (preorderHomVal_eq_one_iff.mpr hjk).ge
    obtain ⟨a, ha⟩ := hYC x hx
    let a' : X := a
    obtain ⟨i₀⟩ := ‹Nonempty d›
    have hlub := (isYonedaLimit_preorderRealCat_iff_isLUB_tail (T := T) (X := X)
      (x := fun j : d ↦ j.1) (a := a') (i₀ := i₀) (fun _ _ _ hjk ↦ hjk)).mp ha
    refine ⟨a', ⟨fun w hw ↦ ?_, fun z hz ↦ hlub.2 ?_⟩⟩
    · obtain ⟨m, hi₀m, hwm⟩ := exists_ge_ge i₀ ⟨w, hw⟩
      exact (Subtype.mk_le_mk.mp hwm).trans (hlub.1 ⟨m, hi₀m, rfl⟩)
    · rintro _ ⟨j, _, rfl⟩
      exact hz j.2
  · intro hDC D _ _ _ x hx
    let x' : D → X := x
    obtain ⟨i₀, hmono⟩ := exists_eventually_monotone_of_isForwardCauchy_preorder (x := x') hx
    let S : Set X := { w : X | ∃ j : D, i₀ ≤ j ∧ x' j = w }
    have hSne : S.Nonempty := ⟨x' i₀, i₀, le_rfl, rfl⟩
    have hSdir : DirectedOn (· ≤ ·) S := by
      rintro _ ⟨j₁, hj₁, rfl⟩ _ ⟨j₂, hj₂, rfl⟩
      obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge j₁ j₂
      exact ⟨x' k, ⟨k, hj₁.trans hk₁, rfl⟩, hmono hj₁ hk₁, hmono hj₂ hk₂⟩
    obtain ⟨a, ha⟩ := hDC.exists_isLUB hSne hSdir
    exact ⟨a, (isYonedaLimit_preorderRealCat_iff_isLUB_tail (T := T) (x := x') hmono).mpr ha⟩

/-- A $[0, 1]$-functor between crisp preorders $(X, r_\le) \to (Y, r_\le)$ is Yoneda continuous if
and only if its underlying function is Scott continuous. -/
theorem isYonedaContinuous_preorderRealCat_iff_scottContinuous {T : TNorm}
    {X Y : Type u} [Preorder X] [Preorder Y]
    (f : preorderRealCat.{u} T X ⟶ preorderRealCat.{u} T Y) :
    IsYonedaContinuous f ↔ ScottContinuous (show X → Y from RealFunctor.toFun f) := by
  let fn : X → Y := RealFunctor.toFun f
  have hfmono : Monotone fn := fun x₁ x₂ hx ↦ by
    have hle : preorderHomVal X x₁ x₂ ≤ preorderHomVal Y (fn x₁) (fn x₂) :=
      RealCat.hom_map_le f x₁ x₂
    rw [preorderHomVal_eq_one_iff.mpr hx] at hle
    exact preorderHomVal_eq_one_iff.mp (le_antisymm le_one' hle)
  constructor
  · intro hfYC d hne hdir a ha
    have : Nonempty d := hne.to_subtype
    have : IsDirectedOrder d := hdir.isDirectedOrder
    let x : d → (preorderRealCat.{u} T X).carrier := Subtype.val
    have hx : IsForwardCauchy (preorderRealCat.{u} T X) x := by
      change (⨆ i : d, cauchyTail (preorderRealCat.{u} T X) (fun j : d ↦ j.1) i) = 1
      obtain ⟨i₀⟩ := ‹Nonempty d›
      refine le_antisymm le_one' (le_iSup_of_le i₀ (le_iInf₂ fun _ _ ↦ le_iInf₂ fun _ hjk ↦ ?_))
      exact (preorderHomVal_eq_one_iff.mpr hjk).ge
    obtain ⟨i₀⟩ := ‹Nonempty d›
    have haLim : IsYonedaLimit (preorderRealCat.{u} T X) x a := by
      refine (isYonedaLimit_preorderRealCat_iff_isLUB_tail (T := T) (X := X)
        (x := fun j : d ↦ j.1) (a := a) (i₀ := i₀) (fun _ _ _ h ↦ h)).mpr ⟨?_, ?_⟩
      · rintro _ ⟨j, _, rfl⟩; exact ha.1 j.2
      · intro z hz
        refine ha.2 fun w hw ↦ ?_
        obtain ⟨m, hi₀m, hwm⟩ := exists_ge_ge i₀ ⟨w, hw⟩
        exact (Subtype.mk_le_mk.mp hwm).trans (hz ⟨m, hi₀m, rfl⟩)
    have hfaLim := hfYC x hx a haLim
    have hlubY := (isYonedaLimit_preorderRealCat_iff_isLUB_tail (T := T) (X := Y)
      (x := fun i : d ↦ fn i.1) (a := fn a) (i₀ := i₀)
      (fun _ _ _ hjk ↦ hfmono hjk)).mp hfaLim
    refine ⟨?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; exact hfmono (ha.1 hw)
    · intro z hz
      refine hlubY.2 ?_
      rintro _ ⟨j, _, rfl⟩
      exact hz ⟨j.1, j.2, rfl⟩
  · intro hfScott D _ _ _ x hx a ha
    let x' : D → X := x
    let a' : X := a
    obtain ⟨i₀, hmono⟩ := exists_eventually_monotone_of_isForwardCauchy_preorder (x := x') hx
    have hlub := (isYonedaLimit_preorderRealCat_iff_isLUB_tail (T := T) (X := X)
      (x := x') (a := a') hmono).mp ha
    let S : Set X := { w : X | ∃ j : D, i₀ ≤ j ∧ x' j = w }
    have hSne : S.Nonempty := ⟨x' i₀, i₀, le_rfl, rfl⟩
    have hSdir : DirectedOn (· ≤ ·) S := by
      rintro _ ⟨j₁, hj₁, rfl⟩ _ ⟨j₂, hj₂, rfl⟩
      obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge j₁ j₂
      exact ⟨x' k, ⟨k, hj₁.trans hk₁, rfl⟩, hmono hj₁ hk₁, hmono hj₂ hk₂⟩
    have himg : fn '' S = { w : Y | ∃ j : D, i₀ ≤ j ∧ fn (x' j) = w } := by
      ext w; constructor
      · rintro ⟨_, ⟨j, hij, rfl⟩, rfl⟩; exact ⟨j, hij, rfl⟩
      · rintro ⟨j, hij, rfl⟩; exact ⟨x' j, ⟨j, hij, rfl⟩, rfl⟩
    have hlubY : IsLUB { w : Y | ∃ j : D, i₀ ≤ j ∧ fn (x' j) = w } (fn a') :=
      himg ▸ hfScott hSne hSdir hlub
    exact (isYonedaLimit_preorderRealCat_iff_isLUB_tail (T := T) (X := Y)
      (x := fun j : D ↦ fn (x' j)) (a := fn a')
      (fun _ _ hij hjk ↦ hfmono (hmono hij hjk))).mpr hlubY

/-- Characterization of Yoneda completeness for $\mathbb{2}$-categories ($K = \{0, 1\}$): a
$\mathbb{2}$-category $A$ is Yoneda complete iff its coreflected preorder `CoreflectPreord A` is
directed-complete. -/
theorem isYonedaComplete_of_kCat_zero_one_iff {T : TNorm} {A : RealCat.{u} T}
    (hA : KCat.{u} T ({0, 1} : Set I) A) :
    IsYonedaComplete A ↔ Order.IsDirectedComplete (CoreflectPreord A) := by
  have heq : preorderRealCat.{u} T (CoreflectPreord A) = A :=
    eq_preordToRealCat_coreflect_of_preordSubconstruct
      ((kCat_zero_one_eq_preordSubconstruct T ▸ hA : preordSubconstruct.{u} T A))
  exact ⟨fun h ↦ (isYonedaComplete_preorderRealCat_iff T (CoreflectPreord A)).mp (heq.symm ▸ h),
    fun h ↦ heq ▸ (isYonedaComplete_preorderRealCat_iff T (CoreflectPreord A)).mpr h⟩

/-- The $[0, 1]$-category $([0, 1], R_T)$ on the unit interval equipped with the residuum
$d(x, y) = \sup \{z \in [0, 1] \mid T(x, z) \le y\}$ of a continuous t-norm $T$. -/
noncomputable def unitIntervalResidRealCat (T : TNorm) (hT : IsContinuousTNorm T) :
    RealCat.{0} T where
  carrier := I
  homVal x y := T.resid x y
  refl' x := hT.isResiduated.resid_self x
  trans' x y z := by
    rw [T.le_resid_iff hT]
    calc
      T (T (T.resid y z) (T.resid x y)) x
        = T (T.resid y z) (T (T.resid x y) x) := T.assoc _ _ _
      _ ≤ T (T.resid y z) y := T.mono le_rfl (T.resid_mul_le hT x y)
      _ ≤ z := T.resid_mul_le hT y z

@[simp, grind =] lemma unitIntervalResidRealCat_carrier (T : TNorm) (hT : IsContinuousTNorm T) :
    (unitIntervalResidRealCat T hT).carrier = I := rfl
@[simp, grind =] lemma unitIntervalResidRealCat_homVal (T : TNorm) (hT : IsContinuousTNorm T)
    (x y : I) : (unitIntervalResidRealCat T hT).homVal x y = T.resid x y := rfl

private lemma resid_antitone_left {T : TNorm} (hT : IsContinuousTNorm T) {u v : I} (huv : u ≤ v)
    (z : I) : T.resid v z ≤ T.resid u z := by
  rw [T.le_resid_iff hT]
  exact (T.mono le_rfl huv).trans (T.resid_mul_le hT v z)

private lemma resid_iSup_left {T : TNorm} (hT : IsContinuousTNorm T) {ι : Sort*}
    (b : ι → I) (z : I) :
    T.resid (⨆ i, b i) z = ⨅ i, T.resid (b i) z := by
  apply eq_of_forall_le_iff
  intro w
  rw [T.le_resid_iff hT, hT.mul_iSup, iSup_le_iff, le_iInf_iff]
  exact forall_congr' fun i ↦ (T.le_resid_iff hT (b i) z w).symm

/-- Every forward Cauchy net $x : D \to [0, 1]$ in $([0, 1], R_T)$ over any directed
preorder $D : \mathrm{Type}\ v$ converges to $\bigvee_{i \in D} \bigwedge_{j \ge i} x_j$. -/
theorem isYonedaLimit_unitIntervalResidRealCat {T : TNorm} (hT : IsContinuousTNorm T)
    {D : Type v} [Preorder D] [IsDirectedOrder D]
    {x : D → I} (hx : IsForwardCauchy (unitIntervalResidRealCat T hT) x) :
    IsYonedaLimit (unitIntervalResidRealCat T hT) x
      ((⨆ i : D, ⨅ (j : D) (_ : i ≤ j), x j : I)) := by
  let b : D → I := fun i ↦ ⨅ (j : D) (_ : i ≤ j), x j
  let a : I := ⨆ i : D, b i
  intro z
  let z' : I := z
  change T.resid a z' = ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), T.resid (x j) z'
  apply le_antisymm
  · have hstep : ∀ i : D,
        T (T.resid a z') (cauchyTail (unitIntervalResidRealCat T hT) x i) ≤
          ⨅ (j : D) (_ : i ≤ j), T.resid (x j) z' := by
      intro i
      refine le_iInf₂ fun j hij ↦ ?_
      have hcb : T (cauchyTail (unitIntervalResidRealCat T hT) x i) (x j) ≤ a := by
        refine (le_iInf₂ fun k hjk ↦ ?_).trans (le_iSup b j)
        exact (T.le_resid_iff hT (x j) (x k) _).mp
          (cauchyTail_le (unitIntervalResidRealCat T hT) x hij hjk)
      rw [T.le_resid_iff hT]
      calc
        T (T (T.resid a z') (cauchyTail (unitIntervalResidRealCat T hT) x i)) (x j)
          = T (T.resid a z') (T (cauchyTail (unitIntervalResidRealCat T hT) x i) (x j)) :=
              T.assoc _ _ _
        _ ≤ T (T.resid a z') a := T.mono le_rfl hcb
        _ ≤ z' := T.resid_mul_le hT a z'
    have hx' : (⨆ i : D, cauchyTail (unitIntervalResidRealCat T hT) x i) = 1 := hx
    calc
      T.resid a z'
        = T (T.resid a z') 1 := (T.one_right _).symm
      _ = T (T.resid a z') (⨆ i : D, cauchyTail (unitIntervalResidRealCat T hT) x i) := by
            rw [← hx']
      _ = ⨆ i : D, T (T.resid a z') (cauchyTail (unitIntervalResidRealCat T hT) x i) :=
            hT.mul_iSup _ _
      _ ≤ ⨆ i : D, ⨅ (j : D) (_ : i ≤ j), T.resid (x j) z' := iSup_mono hstep
  · change (⨆ i : D, ⨅ (j : D) (_ : i ≤ j), T.resid (x j) z') ≤ T.resid (⨆ i : D, b i) z'
    rw [resid_iSup_left hT]
    refine iSup_le fun i₀ ↦ le_iInf fun i₁ ↦ ?_
    obtain ⟨m, hi₀m, hi₁m⟩ := exists_ge_ge i₀ i₁
    have hbm : b i₁ ≤ x m := iInf₂_le m hi₁m
    exact (iInf₂_le m hi₀m).trans (resid_antitone_left hT hbm z')

/-- $([0, 1], R_T)$ is Yoneda complete for every continuous triangular norm $T$ (following Wagner's
residuum example). -/
theorem isYonedaComplete_unitIntervalResidRealCat {T : TNorm} (hT : IsContinuousTNorm T) :
    IsYonedaComplete (unitIntervalResidRealCat T hT) :=
  fun _ _ _ _ x hx ↦ ⟨((⨆ i, ⨅ (j) (_ : i ≤ j), (x j : I)) : I),
    isYonedaLimit_unitIntervalResidRealCat (x := fun i ↦ (x i : I)) hT hx⟩

/-- Universe-lifted copy of $([0, 1], R_T)$ in `RealCat.{u} T`. -/
noncomputable def uliftUnitIntervalResidRealCat (T : TNorm) (hT : IsContinuousTNorm T) :
    RealCat.{u} T where
  carrier := ULift.{u} I
  homVal x y := T.resid x.down y.down
  refl' x := hT.isResiduated.resid_self x.down
  trans' x y z := (unitIntervalResidRealCat T hT).trans x.down y.down z.down

/-- Universe-lifted $([0, 1], R_T)$ in `RealCat.{u} T` is Yoneda complete. -/
theorem isYonedaComplete_uliftUnitIntervalResidRealCat {T : TNorm} (hT : IsContinuousTNorm T) :
    IsYonedaComplete (uliftUnitIntervalResidRealCat.{u} T hT) := by
  intro D _ _ _ x hx
  let x' : D → I := fun i ↦ (x i : ULift.{u} I).down
  have hx' : IsForwardCauchy (unitIntervalResidRealCat T hT) x' := hx
  exact ⟨(⟨⨆ i : D, ⨅ (j : D) (_ : i ≤ j), x' j⟩ : ULift.{u} I), fun z ↦
    isYonedaLimit_unitIntervalResidRealCat hT hx' (z : ULift.{u} I).down⟩

end YonedaExamples

end Papers.arxiv_2401_01071
