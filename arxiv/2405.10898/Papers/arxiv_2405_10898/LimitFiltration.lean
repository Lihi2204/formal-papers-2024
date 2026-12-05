module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Némethi, Willem Veys, "Filtrations
   associated with singularities", arXiv:2405.10898, https://arxiv.org/abs/2405.10898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10898.Preliminaries
public import TauCeti.RingTheory.RegularLocalRing.Basic

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Regular

/-!
# Multi-Index Filtrations and Limit Stabilization Along Iterated Embedded Blowups

This module formalizes Section 2 (`\label{result}`) of Némethi and Veys on multi-index filtrations
associated with a reduced Weil divisor $(S, o) \subset (X, o)$ on a normal singularity of
dimension $\ge 2$, the iterated blowup tower $X_m \to \dots \to X_0 \to X$ along the centers
$C_i = E_{i, m} \cap \widetilde{S_{j(i)}}$, and the stabilization theorem
$\lim_{m \to \infty} \mathcal{F}_{I, m} = \mathcal{G}_I$.

## Main declarations

* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower`: iterated blowup tower
  $X_m \to \dots \to X_0 \to X$ of an embedded resolution of $(S, o) \subset (X, o)$ along the
  codimension-two regular centers $\{C_i\}_{i \in I}$, recording the 2-dimensional regular local
  rings $\mathcal{O}_{X_m, \eta_{C_i}}$, the transversal local parameters $(x_{m, i}, y_{m, i})$
  cutting out $E_{i, m}$ and $\widetilde{S_{j(i)}}$, and the blowup transition maps
  $y_{k, i} \mapsto x_{k+1, i} y_{k+1, i}$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.excVal`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.centerVal`: divisorial valuations
  $\mathrm{val}_{E_{i, m}}(f)$ on $\mathcal{O}_{X, o}$ and divisorial semivaluations
  $\mathrm{val}_{C_i}(\bar{f})$ on $\mathcal{O}_{S, o} = \mathcal{O}_{X, o} / \mathcal{I}_S$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationGBar`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationG`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationF`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.limitFiltration`: the decreasing multi-index
  filtrations $\overline{\mathcal{G}_I}$, $\mathcal{G}_I$, $\mathcal{F}_{I, m}$, and
  $\lim_m \mathcal{F}_{I, m}$, together with their $\mathbb{Z}^I$-indexed extensions.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.centerVal_eq_intersectionMult`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.intersectionMult_pullback_independent`:
  Lemma 2.4 (`\label{lemma}`), identifying $\mathrm{val}_{C_i}(\bar{f})$ with
  $\mathrm{mult}_{C_i}(\mathrm{div}(\pi_m^* f), \widetilde{S_{j(i)}})$ independently of $m$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationF_le_filtrationG`: the inclusion
  $\mathcal{F}_{I, m}(\ell) \subseteq \mathcal{G}_I(\ell)$ for every $m$ and $\ell$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationG_le_filtrationF_sup`: Claim 2.5
  (`\label{claim}`), proving $\mathcal{G}_I(\ell) \subseteq \mathcal{F}_{I, M}(\ell)$ for
  $M = \max_{i \in I} \ell_i$.
* `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.filtrationF_stabilizes`,
  `Papers.«arxiv-2405.10898».EmbeddedResolutionTower.limitFiltration_eq_filtrationG`: Theorem 2.3
  (`\label{th:1}`), proving $\mathcal{F}_{I, m}(\ell) = \mathcal{F}_{I, M}(\ell)$ for all
  $m \ge M$ and $\lim_m \mathcal{F}_{I, m} = \mathcal{G}_I$.
* `Papers.«arxiv-2405.10898».affinePlaneTower`: concrete scheme-theoretic instantiation on
  $\mathbb{A}^2_{\mathbb{Q}}$ with a coordinate axis divisor and its iterated blowups,
  establishing joint non-vacuity of `EmbeddedResolutionTower`.

## Source correspondence

* `main.tex` (`arXiv:2405.10898`, Section `\label{result}`):
  * Subsection 2.1 (Setup): `EmbeddedResolutionTower`, `affinePlaneTower`.
  * Subsection 2.2 (The filtrations): `excVal`, `centerVal`, `filtrationGBar`, `filtrationG`,
    `filtrationF`, `filtrationF_mono`.
  * Subsection 2.3 (Limit filtrations): `centerVal_eq_intersectionMult` (`\label{lemma}`),
    `filtrationF_le_filtrationG`, `filtrationG_le_filtrationF_sup` (`\label{claim}`),
    `filtrationF_stabilizes` (`\label{th:1}` (1)), `limitFiltration_eq_filtrationG`
    (`\label{th:1}` (2)).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2405_10898

universe u

section LocalAlgebraHelpers

/-- In a Noetherian local domain `A`, any nonzero element `g` factors as `g = h ^ a * f` with
`f ∉ Ideal.span {h}` for any nonzero nonunit `h ∈ maximalIdeal A`. -/
private lemma exists_pow_mul_notMem_span {A : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsLocalRing A] {h : A} (hhm : h ∈ maximalIdeal A)
    {g : A} (hg0 : g ≠ 0) :
    ∃ (a : ℕ) (f : A), f ∉ Ideal.span {h} ∧ g = h ^ a * f := by
  have hwf : WellFounded (fun I J : Ideal A ↦ J < I) := wellFounded_gt
  have aux : ∀ (I : Ideal A) (x : A), Ideal.span {x} = I → x ≠ 0 →
      ∃ (a : ℕ) (f : A), f ∉ Ideal.span {h} ∧ x = h ^ a * f := by
    intro I
    induction I using hwf.induction with
    | h I ih =>
      intro x hxI hx0
      by_cases hxh : x ∈ Ideal.span {h}
      · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hxh
        have hy0 : y ≠ 0 := right_ne_zero_of_mul hx0
        have hlt : Ideal.span {h * y} < Ideal.span {y} := by
          refine lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr
            (Ideal.mem_span_singleton.mpr ⟨h, mul_comm h y⟩)) fun heq ↦ ?_
          have hymem : y ∈ Ideal.span {h * y} := heq ▸ Ideal.mem_span_singleton_self y
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hymem
          have h1 : h * c = 1 := mul_left_cancel₀ hy0 (by
            calc y * (h * c) = h * y * c := by ring
              _ = y := hc.symm
              _ = y * 1 := (mul_one y).symm)
          exact Ideal.IsPrime.ne_top inferInstance
            (Ideal.eq_top_of_isUnit_mem (maximalIdeal A) hhm ⟨⟨h, c, h1, mul_comm h c ▸ h1⟩, rfl⟩)
        obtain ⟨a, f, hf, rfl⟩ := ih (Ideal.span {y}) (hxI ▸ hlt) y rfl hy0
        exact ⟨a + 1, f, hf, by ring⟩
      · exact ⟨0, x, hxh, by simp⟩
  exact aux (Ideal.span {g}) g rfl hg0

/-- In a 2-dimensional regular local ring `A` with parameters `x, y` generating `maximalIdeal A`
(`x, y ∉ maximalIdeal A ^ 2`), if `g = x ^ a * f` with `f ∉ Ideal.span {x}`, then
`intersectionMult y g = ↑a + intersectionMult y f`. -/
private lemma intersectionMult_strictParam_pow_mul {A : Type*} [CommRing A] [IsRegularLocalRing A]
    (hd : ringKrullDim A = 2) {x y f g : A}
    (hxy : Ideal.span {x, y} = maximalIdeal A)
    (hy2 : y ∉ maximalIdeal A ^ 2)
    (a : ℕ) (hg : g = x ^ a * f) :
    intersectionMult y g = ↑a + intersectionMult y f := by
  rw [hg, intersectionMult_mul_right_of_notMem_sq hd hy2]
  have hpow : ∀ n : ℕ, intersectionMult y (x ^ n) = n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, intersectionMult_def]
      have htop : Ideal.span {y, (1 : A)} = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
      rw [htop]
      let _ : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
      simp
    | succ k ih =>
      rw [pow_succ, intersectionMult_mul_right_of_notMem_sq hd hy2, ih, intersectionMult_comm y x,
        intersectionMult_span_parameters_eq_one hxy, Nat.cast_succ, add_comm]
  rw [hpow a]

end LocalAlgebraHelpers

/-! ### 2.1 Iterated Embedded Resolution Tower -/

/-- **Iterated blowup tower of an embedded resolution** (`arXiv:2405.10898`, Section 2.1):
given an integral locally Noetherian scheme `X`, a base point `o : X`, an ideal
`I_S : Ideal (X.presheaf.stalk o)` defining the reduced Weil divisor `(S, o) ⊂ (X, o)`, and a
finite index set `I` indexing the codimension-two irreducible intersections
$C_i = E_{i, m} \cap \widetilde{S_{j(i)}}$, an `EmbeddedResolutionTower` records the sequence of
regular models $X_m \xrightarrow{\pi_m} X$ ($m \in \mathbb{N}$), the generic points
$\eta_{C_i}(m) \in X_m$ of $C_i$, the prime divisors
$E_{i, m} \in \mathrm{CodimensionOnePoint}(X_m)$,
the transversal regular parameters $(x_{m, i}, y_{m, i})$ cutting out $E_{i, m}$ and
$\widetilde{S_{j(i)}}$ at $\eta_{C_i}(m)$, the invariance of the strict transform
$\widetilde{S_{j(i)}}$ under blowing up $C_i$, and the blowup transition maps
$y_{k, i} \mapsto x_{k+1, i} y_{k+1, i}$. -/
structure EmbeddedResolutionTower {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (o : X) (I_S : Ideal (X.presheaf.stalk o)) (I : Type*) [Fintype I] where
  /-- The sequence of birational models $X_0, X_1, \dots, X_m, \dots$. -/
  model : ℕ → Scheme.{u}
  /-- Each model $X_m$ is integral. -/
  instIntegral : ∀ m, IsIntegral (model m)
  /-- Each model $X_m$ is locally Noetherian. -/
  instNoetherian : ∀ m, IsLocallyNoetherian (model m)
  /-- The structure morphism $\pi_m : X_m \longrightarrow X$. -/
  proj : ∀ m, model m ⟶ X
  /-- Generic point $\eta_{C_i}(m) \in X_m$ of $C_i = E_{i, m} \cap \widetilde{S_{j(i)}}$. -/
  centerPoint : ∀ (m : ℕ), I → model m
  /-- Each $\eta_{C_i}(m)$ lies over the base point $o \in X$. -/
  proj_centerPoint : ∀ (m : ℕ) (i : I), proj m (centerPoint m i) = o
  /-- Exceptional prime divisor $E_{i, m} \in \mathrm{CodimensionOnePoint}(X_m)$ at step $m$. -/
  excDivisor : ∀ (m : ℕ), I → CodimensionOnePoint (model m)
  /-- $C_i$ is contained in $E_{i, m}$, i.e. $\eta_{E_{i, m}} \rightsquigarrow \eta_{C_i}(m)$. -/
  excDivisor_specializes : ∀ (m : ℕ) (i : I), (excDivisor m i).1 ⤳ centerPoint m i
  /-- Each stalk $\mathcal{O}_{X_m, \eta_{C_i}(m)}$ is a regular local ring. -/
  instRegularLocal : ∀ (m : ℕ) (i : I),
    IsRegularLocalRing ((model m).presheaf.stalk (centerPoint m i))
  /-- Each stalk $\mathcal{O}_{X_m, \eta_{C_i}(m)}$ has Krull dimension $2$. -/
  dim_centerStalk_eq_two : ∀ (m : ℕ) (i : I),
    ringKrullDim ((model m).presheaf.stalk (centerPoint m i)) = 2
  /-- Local equation $x_{m, i}$ of $E_{i, m}$ in $\mathcal{O}_{X_m, \eta_{C_i}(m)}$. -/
  excParam : ∀ (m : ℕ) (i : I), (model m).presheaf.stalk (centerPoint m i)
  /-- Local equation $y_{m, i}$ of $\widetilde{S_{j(i)}}$ in $\mathcal{O}_{X_m, \eta_{C_i}(m)}$. -/
  strictParam : ∀ (m : ℕ) (i : I), (model m).presheaf.stalk (centerPoint m i)
  /-- Transversal intersection along $C_i$: $(x_{m, i}, y_{m, i}) = \mathfrak{m}$. -/
  span_params_eq_maximalIdeal : ∀ (m : ℕ) (i : I),
    Ideal.span {excParam m i, strictParam m i} =
      maximalIdeal ((model m).presheaf.stalk (centerPoint m i))
  /-- $x_{m, i}$ is a regular parameter ($x_{m, i} \notin \mathfrak{m}^2$). -/
  excParam_notMem_sq : ∀ (m : ℕ) (i : I),
    excParam m i ∉ maximalIdeal ((model m).presheaf.stalk (centerPoint m i)) ^ 2
  /-- $y_{m, i}$ is a regular parameter ($y_{m, i} \notin \mathfrak{m}^2$). -/
  strictParam_notMem_sq : ∀ (m : ℕ) (i : I),
    strictParam m i ∉ maximalIdeal ((model m).presheaf.stalk (centerPoint m i)) ^ 2
  /-- Contraction of $\mathfrak{m}_{X_m, E_{i, m}}$ to $\mathcal{O}_{X_m, \eta_{C_i}(m)}$
  is $(x_{m, i})$. -/
  excDivisor_comap_eq : ∀ (m : ℕ) (i : I),
    (maximalIdeal ((model m).presheaf.stalk (excDivisor m i).1)).comap
      ((model m).presheaf.stalkSpecializes (excDivisor_specializes m i)).hom =
      Ideal.span {excParam m i}
  /-- Pullbacks of elements in $I_S$ vanish along $\widetilde{S_{j(i)}}$. -/
  pullback_ideal_le : ∀ (m : ℕ) (i : I),
    I_S.map (((X.presheaf.stalkCongr (Inseparable.of_eq (proj_centerPoint m i).symm)).hom ≫
      (proj m).stalkMap (centerPoint m i)).hom) ≤
      Ideal.span {strictParam m i}
  /-- Blowing up $C_i \subset \widetilde{S_{j(i)}}$ preserves $\widetilde{S_{j(i)}}$ at $C_i$. -/
  strictTransform_res_equiv : ∀ (m : ℕ) (i : I),
    (((model 0).presheaf.stalk (centerPoint 0 i)) ⧸ Ideal.span {strictParam 0 i}) ≃+*
      (((model m).presheaf.stalk (centerPoint m i)) ⧸ Ideal.span {strictParam m i})
  /-- Compatibility of `strictTransform_res_equiv` with the pullback from $\mathcal{O}_{S, o}$. -/
  strictTransform_res_equiv_comp : ∀ (m : ℕ) (i : I),
    (strictTransform_res_equiv m i).toRingHom.comp
      (Ideal.quotientMap (Ideal.span {strictParam 0 i})
        ((X.presheaf.stalkCongr (Inseparable.of_eq (proj_centerPoint 0 i).symm)).hom ≫
          (proj 0).stalkMap (centerPoint 0 i)).hom
        (Ideal.map_le_iff_le_comap.mp (pullback_ideal_le 0 i))) =
      Ideal.quotientMap (Ideal.span {strictParam m i})
        ((X.presheaf.stalkCongr (Inseparable.of_eq (proj_centerPoint m i).symm)).hom ≫
          (proj m).stalkMap (centerPoint m i)).hom
        (Ideal.map_le_iff_le_comap.mp (pullback_ideal_le m i))
  /-- Local blowup transition map
  $\mathcal{O}_{X_k, \eta_{C_i}(k)} \to \mathcal{O}_{X_{k+1}, \eta_{C_i}(k+1)}$
  along the strict transform $\widetilde{S_{j(i)}}$. -/
  blowupTransition : ∀ (k : ℕ) (i : I),
    ((model k).presheaf.stalk (centerPoint k i)) →+*
      ((model (k + 1)).presheaf.stalk (centerPoint (k + 1) i))
  /-- Commutativity of `blowupTransition` with the pullbacks from $\mathcal{O}_{X, o}$. -/
  blowupTransition_comp : ∀ (k : ℕ) (i : I),
    (blowupTransition k i).comp
      (((X.presheaf.stalkCongr (Inseparable.of_eq (proj_centerPoint k i).symm)).hom ≫
        (proj k).stalkMap (centerPoint k i)).hom) =
      (((X.presheaf.stalkCongr (Inseparable.of_eq (proj_centerPoint (k + 1) i).symm)).hom ≫
        (proj (k + 1)).stalkMap (centerPoint (k + 1) i)).hom)
  /-- Under blowing up $C_i$, $x_{k, i}$ maps to the new exceptional parameter $x_{k+1, i}$. -/
  blowupTransition_excParam : ∀ (k : ℕ) (i : I),
    blowupTransition k i (excParam k i) = excParam (k + 1) i
  /-- Under blowing up $C_i$, $y_{k, i}$ factors as $x_{k+1, i} y_{k+1, i}$. -/
  blowupTransition_strictParam : ∀ (k : ℕ) (i : I),
    blowupTransition k i (strictParam k i) = excParam (k + 1) i * strictParam (k + 1) i

attribute [instance] EmbeddedResolutionTower.instIntegral EmbeddedResolutionTower.instNoetherian
  EmbeddedResolutionTower.instRegularLocal

namespace EmbeddedResolutionTower

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {o : X} {I_S : Ideal (X.presheaf.stalk o)} {I : Type*} [Fintype I]
  (T : EmbeddedResolutionTower o I_S I)

/-- The pullback ring homomorphism
$\pi_m^\# : \mathcal{O}_{X, o} \to \mathcal{O}_{X_m, \eta_{C_i}(m)}$. -/
noncomputable def pullbackHom (m : ℕ) (i : I) :
    X.presheaf.stalk o →+* (T.model m).presheaf.stalk (T.centerPoint m i) :=
  ((X.presheaf.stalkCongr (Inseparable.of_eq (T.proj_centerPoint m i).symm)).hom ≫
    (T.proj m).stalkMap (T.centerPoint m i)).hom

/-- The induced pullback ring homomorphism
$\mathcal{O}_{S, o} = \mathcal{O}_{X, o} / I_S \to
\mathcal{O}_{X_m, \eta_{C_i}(m)} / (y_{m, i})$. -/
noncomputable def quotientPullbackHom (m : ℕ) (i : I) :
    (X.presheaf.stalk o ⧸ I_S) →+*
      (((T.model m).presheaf.stalk (T.centerPoint m i)) ⧸ Ideal.span {T.strictParam m i}) :=
  Ideal.quotientMap (Ideal.span {T.strictParam m i}) (T.pullbackHom m i)
    (Ideal.map_le_iff_le_comap.mp (T.pullback_ideal_le m i))

/-- The local parameter `excParam m i` lies in the maximal ideal
of $\mathcal{O}_{X_m, \eta_{C_i}(m)}$. -/
lemma excParam_mem_maximalIdeal (m : ℕ) (i : I) :
    T.excParam m i ∈ maximalIdeal ((T.model m).presheaf.stalk (T.centerPoint m i)) := by
  rw [← T.span_params_eq_maximalIdeal m i]
  exact Ideal.subset_span (by simp)

/-- The local parameter `strictParam m i` lies in the maximal ideal
of $\mathcal{O}_{X_m, \eta_{C_i}(m)}$. -/
lemma strictParam_mem_maximalIdeal (m : ℕ) (i : I) :
    T.strictParam m i ∈ maximalIdeal ((T.model m).presheaf.stalk (T.centerPoint m i)) := by
  rw [← T.span_params_eq_maximalIdeal m i]
  exact Ideal.subset_span (by simp)

/-- The local parameter `excParam m i` is nonzero. -/
lemma excParam_ne_zero (m : ℕ) (i : I) : T.excParam m i ≠ 0 := by
  intro h0
  apply T.excParam_notMem_sq m i
  rw [h0]
  exact Ideal.zero_mem _

/-- The local parameter `strictParam m i` is nonzero. -/
lemma strictParam_ne_zero (m : ℕ) (i : I) : T.strictParam m i ≠ 0 := by
  intro h0
  apply T.strictParam_notMem_sq m i
  rw [h0]
  exact Ideal.zero_mem _

/-- The divisorial valuation $\mathrm{val}_{E_{i, m}}(f) \in \mathbb{N}\infty$ of
$f \in \mathcal{O}_{X, o}$ along $E_{i, m}$. -/
noncomputable def excVal (m : ℕ) (i : I) (f : X.presheaf.stalk o) : ℕ∞ :=
  stalkDivisorialVal (T.excDivisor m i) (T.excDivisor_specializes m i) (T.pullbackHom m i f)

/-- The divisorial semivaluation $\mathrm{val}_{C_i}(\bar{f}) \in \mathbb{N}\infty$ of
$\bar{f} \in \mathcal{O}_{S, o} = \mathcal{O}_{X, o} / I_S$ along $C_i$. -/
noncomputable def centerVal (i : I) (fbar : X.presheaf.stalk o ⧸ I_S) : ℕ∞ :=
  Ring.ord (((T.model 0).presheaf.stalk (T.centerPoint 0 i)) ⧸ Ideal.span {T.strictParam 0 i})
    (T.quotientPullbackHom 0 i fbar)

/-! ### 2.2 Multi-Index Filtrations -/

/-- Ultrametric inequality for `T.centerVal i` along $C_i$. -/
theorem centerVal_add_ge (i : I) (a b : X.presheaf.stalk o ⧸ I_S) (n : ℕ)
    (ha : (n : ℕ∞) ≤ T.centerVal i a) (hb : (n : ℕ∞) ≤ T.centerVal i b) :
    (n : ℕ∞) ≤ T.centerVal i (a + b) := by
  rw [centerVal, map_add]
  set A := (T.model 0).presheaf.stalk (T.centerPoint 0 i)
  set J := Ideal.span {T.strictParam 0 i}
  have hJp : J.IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq
      (T.strictParam_mem_maximalIdeal 0 i) (T.strictParam_notMem_sq 0 i)
  let _ : IsDomain (A ⧸ J) := Ideal.Quotient.isDomain J
  let _ : IsLocalRing (A ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  set ϖ : A ⧸ J := Ideal.Quotient.mk J (T.excParam 0 i)
  have hmaxQ : Ideal.span {ϖ} = maximalIdeal (A ⧸ J) := by
    have hsurj : Function.Surjective (Ideal.Quotient.mk J) := Ideal.Quotient.mk_surjective
    rw [← IsLocalRing.map_maximalIdeal_of_surjective _ hsurj,
      ← T.span_params_eq_maximalIdeal 0 i, Ideal.map_span, Set.image_pair]
    have hy0 : Ideal.Quotient.mk J (T.strictParam 0 i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [hy0]
    ext z
    simp [ϖ, Ideal.mem_span_singleton]
  have hϖm : ϖ ∈ maximalIdeal (A ⧸ J) := hmaxQ ▸ Ideal.mem_span_singleton_self ϖ
  have hϖ_ord : Ring.ord (A ⧸ J) ϖ = 1 := by
    rw [Ring.ord, hmaxQ]
    exact Ideal.length_quotient_eq_one (maximalIdeal (A ⧸ J))
  have hϖ_pow_ord : ∀ k : ℕ, Ring.ord (A ⧸ J) (ϖ ^ k) = k := by
    intro k
    by_cases hϖ0 : ϖ = 0
    · exfalso
      have htop : maximalIdeal (A ⧸ J) = ⊥ := by
        rw [← hmaxQ, hϖ0, Ideal.span_singleton_eq_bot.mpr rfl]
      have hd1 : ringKrullDim (A ⧸ J) = 1 :=
        ringKrullDim_quotient_span_singleton_eq_one (T.dim_centerStalk_eq_two 0 i)
          (T.strictParam_mem_maximalIdeal 0 i)
          (mem_nonZeroDivisors_of_ne_zero (T.strictParam_ne_zero 0 i))
      have hfield : IsField (A ⧸ J) := IsLocalRing.isField_iff_maximalIdeal_eq.mpr htop
      let _ : Field (A ⧸ J) := hfield.toField
      have hd0 : ringKrullDim (A ⧸ J) ≤ 0 :=
        Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 0 (A ⧸ J))
      rw [hd1] at hd0
      exact absurd hd0 (by decide)
    rw [Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hϖ0), hϖ_ord, nsmul_eq_mul, mul_one]
  have hdvd_of_le : ∀ u : A ⧸ J, (n : ℕ∞) ≤ Ring.ord (A ⧸ J) u → ϖ ^ n ∣ u := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; exact dvd_zero _
    obtain ⟨k, g, hg_not, rfl⟩ := exists_pow_mul_notMem_span hϖm hu0
    have hg_unit : IsUnit g := by
      rw [IsLocalRing.notMem_maximalIdeal.symm, ← hmaxQ]
      exact hg_not
    rw [Ring.ord_mul_of_isUnit_right hg_unit, hϖ_pow_ord] at hu
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (ENat.natCast_le_natCast.mp hu)) g
  have hdvd_sum : ϖ ^ n ∣
      T.quotientPullbackHom 0 i a + T.quotientPullbackHom 0 i b :=
    dvd_add (hdvd_of_le _ ha) (hdvd_of_le _ hb)
  exact le_trans (by rw [← hϖ_pow_ord]) (Ring.ord_le_ord_of_dvd hdvd_sum)

/-- The decreasing multi-index filtration $\overline{\mathcal{G}_I}(\ell)$ on
$\mathcal{O}_{S, o} = \mathcal{O}_{X, o} / I_S$ for $\ell : I \to \mathbb{N}$. -/
noncomputable def filtrationGBar (ℓ : I → ℕ) : Ideal (X.presheaf.stalk o ⧸ I_S) where
  carrier := { fbar | ∀ i : I, (ℓ i : ℕ∞) ≤ T.centerVal i fbar }
  add_mem' ha hb i := T.centerVal_add_ge i _ _ (ℓ i) (ha i) (hb i)
  zero_mem' i := by
    rw [centerVal, map_zero, Ring.ord_zero]
    set A := (T.model 0).presheaf.stalk (T.centerPoint 0 i)
    set J := Ideal.span {T.strictParam 0 i}
    have hJp : J.IsPrime :=
      TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq
        (T.strictParam_mem_maximalIdeal 0 i) (T.strictParam_notMem_sq 0 i)
    let _ : IsDomain (A ⧸ J) := Ideal.Quotient.isDomain J
    let _ : IsLocalRing (A ⧸ J) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have hd1 : ringKrullDim (A ⧸ J) = 1 :=
      ringKrullDim_quotient_span_singleton_eq_one (T.dim_centerStalk_eq_two 0 i)
        (T.strictParam_mem_maximalIdeal 0 i)
        (mem_nonZeroDivisors_of_ne_zero (T.strictParam_ne_zero 0 i))
    have hpos : (0 : WithBot ℕ∞) < ringKrullDim (A ⧸ J) := by
      rw [hd1]; exact zero_lt_one
    rw [TauCeti.length_self_eq_top_of_ringKrullDim_pos hpos]
    exact le_top
  smul_mem' c {a} ha i := by
    rw [smul_eq_mul, centerVal, map_mul]
    exact le_trans (ha i) (Ring.ord_le_ord_mul _ _)

/-- The lifted decreasing multi-index filtration $\mathcal{G}_I(\ell)$ on $\mathcal{O}_{X, o}$
for $\ell : I \to \mathbb{N}$. -/
noncomputable def filtrationG (ℓ : I → ℕ) : Ideal (X.presheaf.stalk o) :=
  (T.filtrationGBar ℓ).comap (Ideal.Quotient.mk I_S)

/-- Characterization of `excVal m i f ≥ k` by divisibility by `T.excParam m i ^ k`. -/
theorem excParam_pow_dvd_iff_le_excVal (m : ℕ) (i : I) (f : X.presheaf.stalk o) (k : ℕ) :
    T.excParam m i ^ k ∣ T.pullbackHom m i f ↔ (k : ℕ∞) ≤ T.excVal m i f := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases hc0 : c = 0
    · have hf0 : T.pullbackHom m i f = 0 := by rw [hc, hc0, mul_zero]
      rw [excVal, hf0, stalkDivisorialVal_zero]
      exact le_top
    by_cases hcmem : c ∈ Ideal.span {T.excParam m i}
    · obtain ⟨q, g, hg_not, hc_eq⟩ :=
        exists_pow_mul_notMem_span (T.excParam_mem_maximalIdeal m i) hc0
      have hval := stalkDivisorialVal_eq_of_eq_pow_mul (g := T.pullbackHom m i f)
        (T.excDivisor m i) (T.excDivisor_specializes m i) (T.excDivisor_comap_eq m i)
        hg_not (k + q) (by rw [hc, hc_eq, ← mul_assoc, ← pow_add])
      change T.excVal m i f = ↑(k + q) at hval
      rw [hval]
      exact ENat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
    · have hval := stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor m i)
        (T.excDivisor_specializes m i) (T.excDivisor_comap_eq m i) hcmem k hc
      change T.excVal m i f = ↑k at hval
      rw [hval]
  · intro hk
    by_cases hf0 : T.pullbackHom m i f = 0
    · rw [hf0]; exact dvd_zero _
    obtain ⟨a, g, hg_not, hfac⟩ :=
      exists_pow_mul_notMem_span (T.excParam_mem_maximalIdeal m i) hf0
    have hval := stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor m i)
      (T.excDivisor_specializes m i) (T.excDivisor_comap_eq m i) hg_not a hfac
    change T.excVal m i f = ↑a at hval
    rw [hval] at hk
    rw [hfac]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (ENat.natCast_le_natCast.mp hk)) g

/-- The decreasing multi-index filtration $\mathcal{F}_{I, m}(\ell)$ on $\mathcal{O}_{X, o}$
associated with $X_m$ for $m \in \mathbb{N}$ and $\ell : I \to \mathbb{N}$. -/
noncomputable def filtrationF (m : ℕ) (ℓ : I → ℕ) : Ideal (X.presheaf.stalk o) where
  carrier := { f | ∀ i : I, (ℓ i : ℕ∞) ≤ T.excVal m i f }
  add_mem' {a b} ha hb i := by
    rw [← T.excParam_pow_dvd_iff_le_excVal, map_add]
    exact dvd_add ((T.excParam_pow_dvd_iff_le_excVal m i a (ℓ i)).mpr (ha i))
      ((T.excParam_pow_dvd_iff_le_excVal m i b (ℓ i)).mpr (hb i))
  zero_mem' i := by
    rw [excVal, map_zero, stalkDivisorialVal_zero]
    exact le_top
  smul_mem' c {a} ha i := by
    rw [smul_eq_mul, ← T.excParam_pow_dvd_iff_le_excVal, map_mul]
    exact dvd_mul_of_dvd_right ((T.excParam_pow_dvd_iff_le_excVal m i a (ℓ i)).mpr (ha i)) _

/-- The **limit filtration**
$(\lim_m \mathcal{F}_{I, m})(\ell) := \bigcup_{m \ge 0} \mathcal{F}_{I, m}(\ell)$
on $\mathcal{O}_{X, o}$ (`arXiv:2405.10898`, Theorem 2.3). -/
noncomputable def limitFiltration (ℓ : I → ℕ) : Ideal (X.presheaf.stalk o) :=
  ⨆ m : ℕ, T.filtrationF m ℓ

/-! ### 2.3 Lemma 2.4, Claim 2.5, and Theorem 2.3 -/

/-- **Lemma 2.4** (`\label{lemma}` of `arXiv:2405.10898`): for every $m \in \mathbb{N}$, $i \in I$,
and $f \in \mathcal{O}_{X, o}$,
$$\mathrm{val}_{C_i}(\bar{f}) =
  \mathrm{mult}_{C_i}(\mathrm{div}(\pi_m^* f), \widetilde{S_{j(i)}}).$$
In particular, the intersection multiplicity on the right-hand side is independent of $m$. -/
theorem centerVal_eq_intersectionMult (m : ℕ) (i : I) (f : X.presheaf.stalk o) :
    T.centerVal i (Ideal.Quotient.mk I_S f) =
      intersectionMult (T.pullbackHom m i f) (T.strictParam m i) := by
  rw [centerVal]
  set e := T.strictTransform_res_equiv m i
  set u₀ := T.quotientPullbackHom 0 i (Ideal.Quotient.mk I_S f)
  set uₘ := T.quotientPullbackHom m i (Ideal.Quotient.mk I_S f)
  have heq_quot : uₘ = e u₀ :=
    (DFunLike.congr_fun (T.strictTransform_res_equiv_comp m i) (Ideal.Quotient.mk I_S f)).symm
  have hord_eq :
      Ring.ord (((T.model 0).presheaf.stalk (T.centerPoint 0 i)) ⧸ Ideal.span {T.strictParam 0 i})
        u₀ =
      Ring.ord (((T.model m).presheaf.stalk (T.centerPoint m i)) ⧸ Ideal.span {T.strictParam m i})
        uₘ := by
    rw [heq_quot, Ring.ord, Ring.ord]
    let _ : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
    have hmap : Ideal.map e.toRingHom (Ideal.span {u₀}) = Ideal.span {e u₀} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    let L₀ :
        (((T.model 0).presheaf.stalk (T.centerPoint 0 i)) ⧸ Ideal.span {T.strictParam 0 i}) →ₛₗ[
          e.toRingHom]
        (((T.model m).presheaf.stalk (T.centerPoint m i)) ⧸ Ideal.span {T.strictParam m i}) :=
      { toFun := e
        map_add' := e.map_add
        map_smul' := fun r x ↦ e.map_mul r x }
    let fSemi :
        ((((T.model 0).presheaf.stalk (T.centerPoint 0 i)) ⧸ Ideal.span {T.strictParam 0 i}) ⧸
          Ideal.span {u₀}) →ₛₗ[e.toRingHom]
        ((((T.model m).presheaf.stalk (T.centerPoint m i)) ⧸ Ideal.span {T.strictParam m i}) ⧸
          Ideal.span {e u₀}) :=
      Submodule.mapQ (Ideal.span {u₀}) (Ideal.span {e u₀}) L₀
        (fun x hx ↦ hmap ▸ Ideal.mem_map_of_mem e.toRingHom hx)
    refine LinearMap.length_eq_of_bijective fSemi ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · induction x using Submodule.Quotient.induction_on with
      | H x =>
        induction y using Submodule.Quotient.induction_on with
        | H y =>
          change Ideal.Quotient.mk (Ideal.span {e u₀}) (e x) =
            Ideal.Quotient.mk (Ideal.span {e u₀}) (e y) at hxy
          rw [Ideal.Quotient.eq, ← map_sub, ← hmap] at hxy
          obtain ⟨z, hz, hze⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hxy
          have hsub : x - y = z := e.injective hze.symm
          exact (Submodule.Quotient.eq _).mpr (hsub.symm ▸ hz)
    · induction y using Submodule.Quotient.induction_on with
      | H y =>
        refine ⟨Ideal.Quotient.mk _ (e.symm y), ?_⟩
        change Ideal.Quotient.mk _ (e (e.symm y)) = Ideal.Quotient.mk _ y
        rw [e.apply_symm_apply]
  have hcomp_m : uₘ = Ideal.Quotient.mk (Ideal.span {T.strictParam m i}) (T.pullbackHom m i f) :=
    rfl
  rw [hord_eq, hcomp_m, ord_eq_length_quotient_span_pair, ← intersectionMult_def,
    intersectionMult_comm]

/-- Independence of $\mathrm{mult}_{C_i}(\mathrm{div}(\pi_m^* f), \widetilde{S_{j(i)}})$ from the
resolution stage $m \in \mathbb{N}$ (`\label{lemma}`). -/
theorem intersectionMult_pullback_independent (m₁ m₂ : ℕ) (i : I) (f : X.presheaf.stalk o) :
    intersectionMult (T.pullbackHom m₁ i f) (T.strictParam m₁ i) =
      intersectionMult (T.pullbackHom m₂ i f) (T.strictParam m₂ i) := by
  rw [← T.centerVal_eq_intersectionMult m₁ i f, ← T.centerVal_eq_intersectionMult m₂ i f]

/-- **Divisor decomposition identity** (`arXiv:2405.10898`, Section 2.3): writing
$\pi_m^\#(f) = x_{m, i}^a \tilde{\alpha}$ in $\mathcal{O}_{X_m, \eta_{C_i}}$ with
$\tilde{\alpha} \notin (x_{m, i})$, we have $a = \mathrm{val}_{E_{i, m}}(f)$ and
$$\mathrm{val}_{C_i}(\bar{f}) = \mathrm{val}_{E_{i, m}}(f) +
  \mathrm{mult}_{C_i}(\mathrm{div}(\tilde{f}), \widetilde{S_{j(i)}}).$$ -/
theorem centerVal_eq_excVal_add_strictTransformMult (m : ℕ) (i : I) {f : X.presheaf.stalk o}
    {a : ℕ} {f_strict : (T.model m).presheaf.stalk (T.centerPoint m i)}
    (hf_strict : f_strict ∉ Ideal.span {T.excParam m i})
    (hfac : T.pullbackHom m i f = T.excParam m i ^ a * f_strict) :
    T.excVal m i f = a ∧
      T.centerVal i (Ideal.Quotient.mk I_S f) =
        T.excVal m i f + intersectionMult (T.strictParam m i) f_strict := by
  have hexc : T.excVal m i f = a :=
    stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor m i) (T.excDivisor_specializes m i)
      (T.excDivisor_comap_eq m i) hf_strict a hfac
  refine ⟨hexc, ?_⟩
  rw [T.centerVal_eq_intersectionMult m i f, intersectionMult_comm,
    intersectionMult_strictParam_pow_mul (T.dim_centerStalk_eq_two m i)
      (T.span_params_eq_maximalIdeal m i) (T.strictParam_notMem_sq m i) a hfac, hexc]

/-- For every $m \in \mathbb{N}$, $i \in I$, and $f \in \mathcal{O}_{X, o}$,
$\mathrm{val}_{E_{i, m}}(f) \le \mathrm{val}_{C_i}(\bar{f})$. -/
theorem excVal_le_centerVal (m : ℕ) (i : I) (f : X.presheaf.stalk o) :
    T.excVal m i f ≤ T.centerVal i (Ideal.Quotient.mk I_S f) := by
  by_cases hf : T.pullbackHom m i f = 0
  · have h1 : T.excVal m i f = ⊤ := by
      rw [excVal, hf, stalkDivisorialVal_zero]
    have h2 : T.centerVal i (Ideal.Quotient.mk I_S f) = ⊤ := by
      rw [T.centerVal_eq_intersectionMult m i f, hf, intersectionMult_comm,
        intersectionMult_eq_top_iff_of_prime (T.dim_centerStalk_eq_two m i)
          (T.strictParam_ne_zero m i)
          (TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq
            (T.strictParam_mem_maximalIdeal m i) (T.strictParam_notMem_sq m i))]
      exact dvd_zero _
    rw [h1, h2]
  · obtain ⟨a, f_strict, hf_strict, hfac⟩ :=
      exists_pow_mul_notMem_span (T.excParam_mem_maximalIdeal m i) hf
    obtain ⟨_, heq⟩ := T.centerVal_eq_excVal_add_strictTransformMult m i hf_strict hfac
    rw [heq]
    exact le_self_add

/-- **Inclusion $\mathcal{F}_{I, m}(\ell) \subseteq \mathcal{G}_I(\ell)$** (`arXiv:2405.10898`,
Section 2.3): for every $m \in \mathbb{N}$ and $\ell : I \to \mathbb{N}$,
$\mathcal{F}_{I, m}(\ell) \le \mathcal{G}_I(\ell)$. -/
theorem filtrationF_le_filtrationG (m : ℕ) (ℓ : I → ℕ) :
    T.filtrationF m ℓ ≤ T.filtrationG ℓ := by
  intro f hf i
  exact le_trans (hf i) (T.excVal_le_centerVal m i f)

/-- Helper: if `x_k ^ a ∣ pullbackHom k i f` in $\mathcal{O}_{X_k, \eta_{C_i}(k)}$, then
`x_{k+1} ^ a ∣ pullbackHom (k + 1) i f` in $\mathcal{O}_{X_{k+1}, \eta_{C_i}(k+1)}$, and if
additionally the quotient lies in $\mathfrak{m}_{X_k, \eta_{C_i}(k)}$, then
`x_{k+1} ^ (a + 1) ∣ pullbackHom (k + 1) i f`. -/
private lemma blowup_divisibility_step (k : ℕ) (i : I) (f : X.presheaf.stalk o) (a : ℕ)
    (g : (T.model k).presheaf.stalk (T.centerPoint k i))
    (hfac : T.pullbackHom k i f = T.excParam k i ^ a * g) :
    (∃ g' : (T.model (k + 1)).presheaf.stalk (T.centerPoint (k + 1) i),
      T.pullbackHom (k + 1) i f = T.excParam (k + 1) i ^ a * g') ∧
    (g ∈ maximalIdeal ((T.model k).presheaf.stalk (T.centerPoint k i)) →
      ∃ g'' : (T.model (k + 1)).presheaf.stalk (T.centerPoint (k + 1) i),
        T.pullbackHom (k + 1) i f = T.excParam (k + 1) i ^ (a + 1) * g'') := by
  have hpull : T.pullbackHom (k + 1) i f =
      T.excParam (k + 1) i ^ a * T.blowupTransition k i g := by
    have hc := DFunLike.congr_fun (T.blowupTransition_comp k i) f
    change T.blowupTransition k i (T.pullbackHom k i f) = T.pullbackHom (k + 1) i f at hc
    rw [← hc, hfac, map_mul, map_pow, T.blowupTransition_excParam k i]
  refine ⟨⟨T.blowupTransition k i g, hpull⟩, fun hgm ↦ ?_⟩
  rw [← T.span_params_eq_maximalIdeal k i, Ideal.mem_span_pair] at hgm
  obtain ⟨u, v, huv⟩ := hgm
  have hg_img : T.blowupTransition k i g =
      T.excParam (k + 1) i *
        (T.blowupTransition k i u + T.blowupTransition k i v * T.strictParam (k + 1) i) := by
    rw [← huv, map_add, map_mul, map_mul, T.blowupTransition_excParam k i,
      T.blowupTransition_strictParam k i]
    ring
  refine ⟨T.blowupTransition k i u + T.blowupTransition k i v * T.strictParam (k + 1) i, ?_⟩
  rw [hpull, hg_img, pow_succ]
  ring

/-- **Monotonicity of divisorial valuations along the blowup tower**:
$\mathrm{val}_{E_{i, k}}(f) \le \mathrm{val}_{E_{i, k+1}}(f)$ for all $k \in \mathbb{N}$. -/
theorem excVal_succ_ge (k : ℕ) (i : I) (f : X.presheaf.stalk o) :
    T.excVal k i f ≤ T.excVal (k + 1) i f := by
  by_cases hf : T.pullbackHom k i f = 0
  · have h1 : T.pullbackHom (k + 1) i f = 0 := by
      have hc := DFunLike.congr_fun (T.blowupTransition_comp k i) f
      change T.blowupTransition k i (T.pullbackHom k i f) = T.pullbackHom (k + 1) i f at hc
      rw [← hc, hf, map_zero]
    simp [excVal, hf, h1]
  by_cases hf1 : T.pullbackHom (k + 1) i f = 0
  · simp [excVal, hf1]
  obtain ⟨a, g, hg_not, hfac⟩ :=
    exists_pow_mul_notMem_span (T.excParam_mem_maximalIdeal k i) hf
  have hexc_k : T.excVal k i f = a :=
    stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor k i) (T.excDivisor_specializes k i)
      (T.excDivisor_comap_eq k i) hg_not a hfac
  obtain ⟨⟨g', hfac'⟩, _⟩ := T.blowup_divisibility_step k i f a g hfac
  have hg'0 : g' ≠ 0 := by
    intro hg'0; apply hf1; rw [hfac', hg'0, mul_zero]
  obtain ⟨b, g'', hg''_not, rfl⟩ :=
    exists_pow_mul_notMem_span (T.excParam_mem_maximalIdeal (k + 1) i) hg'0
  have hexc_k1 : T.excVal (k + 1) i f = a + b :=
    stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor (k + 1) i)
      (T.excDivisor_specializes (k + 1) i) (T.excDivisor_comap_eq (k + 1) i) hg''_not (a + b)
      (by rw [hfac', ← mul_assoc, ← pow_add])
  rw [hexc_k, hexc_k1]
  exact ENat.natCast_le_natCast.mpr (Nat.le_add_right a b)

/-- **Monotonicity of the filtrations $\mathcal{F}_{I, m}$** (`arXiv:2405.10898`, Section 2.2):
$\mathcal{F}_{I, m}(\ell) \le \mathcal{F}_{I, m'}(\ell)$ for all $m \le m'$. -/
theorem filtrationF_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (ℓ : I → ℕ) :
    T.filtrationF m₁ ℓ ≤ T.filtrationF m₂ ℓ := by
  induction hm with
  | refl => exact le_rfl
  | @step m hm ih =>
    intro f hf i
    exact le_trans (ih hf i) (T.excVal_succ_ge m i f)

/-- **Claim 2.5** (`\label{claim}` of `arXiv:2405.10898`): for each $\ell : I \to \mathbb{N}$,
setting $M := \max_{i \in I} \ell_i$ (`Finset.univ.sup ℓ`), we have
$$\mathcal{G}_I(\ell) \subseteq \mathcal{F}_{I, M}(\ell).$$ -/
theorem filtrationG_le_filtrationF_sup (ℓ : I → ℕ) :
    T.filtrationG ℓ ≤ T.filtrationF (Finset.univ.sup ℓ) ℓ := by
  set M := Finset.univ.sup ℓ
  intro f hf i
  have hℓM : ℓ i ≤ M := Finset.le_sup (Finset.mem_univ i)
  by_cases hfM : T.pullbackHom M i f = 0
  · simp [excVal, hfM]
  obtain ⟨a_M, g_M, hgM_not, hfac_M⟩ :=
    exists_pow_mul_notMem_span (T.excParam_mem_maximalIdeal M i) hfM
  by_cases hgM_mem : g_M ∈ maximalIdeal ((T.model M).presheaf.stalk (T.centerPoint M i))
  · -- Case 1: `div(\tilde{f}) \supset C_i` on `X_M`
    -- (`val_{E_{i, k+1}}(f) \ge val_{E_{i, k}}(f) + 1` for all `k < M`).
    have hstep_all : ∀ k < M,
        T.excVal (k + 1) i f ≥ T.excVal k i f + 1 := by
      intro k hkM
      have hfk : T.pullbackHom k i f ≠ 0 := by
        intro hfk0
        apply hfM
        have hlift : ∀ d : ℕ, T.pullbackHom (k + d) i f = 0 := by
          intro d
          induction d with
          | zero => simpa using hfk0
          | succ d ihd =>
            have hc := DFunLike.congr_fun (T.blowupTransition_comp (k + d) i) f
            change T.blowupTransition (k + d) i (T.pullbackHom (k + d) i f) =
              T.pullbackHom (k + d + 1) i f at hc
            rw [← Nat.add_assoc, ← hc, ihd, map_zero]
        have heqM : k + (M - k) = M := Nat.add_sub_of_le (le_of_lt hkM)
        rw [← heqM]
        exact hlift (M - k)
      obtain ⟨a_k, g_k, hgk_not, hfac_k⟩ :=
        exists_pow_mul_notMem_span (T.excParam_mem_maximalIdeal k i) hfk
      have hexc_k : T.excVal k i f = a_k :=
        stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor k i) (T.excDivisor_specializes k i)
          (T.excDivisor_comap_eq k i) hgk_not a_k hfac_k
      have hgk_mem : g_k ∈ maximalIdeal ((T.model k).presheaf.stalk (T.centerPoint k i)) := by
        by_contra hgk_unit
        have hu_k : IsUnit g_k := IsLocalRing.notMem_maximalIdeal.mp hgk_unit
        have hunit_lift : ∀ n : ℕ, k ≤ n → ∃ u : ((T.model n).presheaf.stalk
            (T.centerPoint n i))ˣ,
            T.pullbackHom n i f = T.excParam n i ^ a_k * (u : _) := by
          intro n hkn
          induction hkn with
          | refl => exact ⟨hu_k.unit, hfac_k⟩
          | @step n hkn ihn =>
            obtain ⟨un, hun⟩ := ihn
            have hc := DFunLike.congr_fun (T.blowupTransition_comp n i) f
            change T.blowupTransition n i (T.pullbackHom n i f) =
              T.pullbackHom (n + 1) i f at hc
            refine ⟨(un.isUnit.map (T.blowupTransition n i)).unit, ?_⟩
            rw [← hc, hun, map_mul, map_pow, T.blowupTransition_excParam n i]
            rfl
        obtain ⟨uM, huM⟩ := hunit_lift M (le_of_lt hkM)
        have huM_not : ↑uM ∉ Ideal.span {T.excParam M i} := by
          intro hmem
          have hleM : Ideal.span {T.excParam M i} ≤
              maximalIdeal ((T.model M).presheaf.stalk (T.centerPoint M i)) :=
            (Ideal.span_singleton_le_iff_mem _).mpr (T.excParam_mem_maximalIdeal M i)
          exact Ideal.IsPrime.ne_top inferInstance
            (Ideal.eq_top_of_isUnit_mem _ (hleM hmem) uM.isUnit)
        have hexcM1 : T.excVal M i f = a_M :=
          stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor M i) (T.excDivisor_specializes M i)
            (T.excDivisor_comap_eq M i) hgM_not a_M hfac_M
        have hexcM2 : T.excVal M i f = a_k :=
          stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor M i) (T.excDivisor_specializes M i)
            (T.excDivisor_comap_eq M i) huM_not a_k huM
        have ha_eq : a_M = a_k := ENat.natCast_inj.mp (hexcM1.symm.trans hexcM2)
        rw [hfac_M, ha_eq] at huM
        have hgM_unit : g_M = (uM : _) :=
          mul_left_cancel₀ (pow_ne_zero a_k (T.excParam_ne_zero M i)) huM
        exact Ideal.IsPrime.ne_top inferInstance
          (Ideal.eq_top_of_isUnit_mem (maximalIdeal _) hgM_mem (hgM_unit ▸ uM.isUnit))
      obtain ⟨_, hstep⟩ := T.blowup_divisibility_step k i f a_k g_k hfac_k
      obtain ⟨g_k1, hfac_k1⟩ := hstep hgk_mem
      have hfk1 : T.pullbackHom (k + 1) i f ≠ 0 := by
        intro hfk10
        apply hfM
        have hlift : ∀ d : ℕ, T.pullbackHom (k + 1 + d) i f = 0 := by
          intro d
          induction d with
          | zero => simpa using hfk10
          | succ d ihd =>
            have hc := DFunLike.congr_fun (T.blowupTransition_comp (k + 1 + d) i) f
            change T.blowupTransition (k + 1 + d) i (T.pullbackHom (k + 1 + d) i f) =
              T.pullbackHom (k + 1 + d + 1) i f at hc
            rw [← Nat.add_assoc, ← hc, ihd, map_zero]
        have heqM : k + 1 + (M - (k + 1)) = M := Nat.add_sub_of_le hkM
        rw [← heqM]
        exact hlift (M - (k + 1))
      have hgk1_ne : g_k1 ≠ 0 := by
        intro h0; apply hfk1; rw [hfac_k1, h0, mul_zero]
      obtain ⟨b, g_k1', hgk1'_not, rfl⟩ :=
        exists_pow_mul_notMem_span (T.excParam_mem_maximalIdeal (k + 1) i) hgk1_ne
      have hexc_k1 : T.excVal (k + 1) i f = a_k + 1 + b :=
        stalkDivisorialVal_eq_of_eq_pow_mul (T.excDivisor (k + 1) i)
          (T.excDivisor_specializes (k + 1) i) (T.excDivisor_comap_eq (k + 1) i) hgk1'_not
          (a_k + 1 + b) (by rw [hfac_k1, ← mul_assoc, ← pow_add])
      rw [hexc_k, hexc_k1, ← Nat.cast_one, ← Nat.cast_add]
      exact ENat.natCast_le_natCast.mpr (Nat.le_add_right _ _)
    have hge_M : ∀ k ≤ M, (k : ℕ∞) ≤ T.excVal k i f := by
      intro k hkM
      induction k with
      | zero => exact bot_le
      | succ k ihk =>
        have h1 := ihk (Nat.le_of_succ_le hkM)
        have h2 := hstep_all k hkM
        rw [Nat.cast_succ]
        exact le_trans (add_le_add h1 le_rfl) h2
    exact le_trans (ENat.natCast_le_natCast.mpr hℓM) (hge_M M le_rfl)
  · -- Case 2: `div(\tilde{f}) \not\supset C_i` on `X_M`, so `g_M` is a unit,
    -- `mult_{C_i}(div(\tilde{f}), \widetilde{S_{j(i)}}) = 0`, and `val_{E_{i, M}}(f) \ge \ell_i`.
    have huM : IsUnit g_M := IsLocalRing.notMem_maximalIdeal.mp hgM_mem
    obtain ⟨_, heq⟩ := T.centerVal_eq_excVal_add_strictTransformMult M i hgM_not hfac_M
    have hmult0 : intersectionMult (T.strictParam M i) g_M = 0 := by
      rw [intersectionMult_def, Ideal.span_insert, Ideal.span_singleton_eq_top.mpr huM, sup_top_eq]
      let _ : Subsingleton
          (((T.model M).presheaf.stalk (T.centerPoint M i)) ⧸ (⊤ : _root_.Ideal _)) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      simp
    rw [hmult0, add_zero] at heq
    rw [← heq]
    exact hf i

/-- **Theorem 2.3 (1)** (`\label{th:1}` of `arXiv:2405.10898`): for each $\ell : I \to \mathbb{N}$,
setting $M := \max_{i \in I} \ell_i$ (`Finset.univ.sup ℓ`), we have
$$\mathcal{F}_{I, m}(\ell) = \mathcal{F}_{I, M}(\ell) \quad \text{for all } m \ge M.$$ -/
theorem filtrationF_stabilizes (ℓ : I → ℕ) {m : ℕ} (hm : Finset.univ.sup ℓ ≤ m) :
    T.filtrationF m ℓ = T.filtrationF (Finset.univ.sup ℓ) ℓ := by
  apply le_antisymm
  · exact le_trans (T.filtrationF_le_filtrationG m ℓ) (T.filtrationG_le_filtrationF_sup ℓ)
  · exact T.filtrationF_mono hm ℓ

/-- **Theorem 2.3 (2)** (`\label{th:1}` of `arXiv:2405.10898`): the limit filtration
$\lim_{m \to \infty} \mathcal{F}_{I, m}$ coincides with $\mathcal{G}_I$:
$$\lim_m \mathcal{F}_{I, m} = \mathcal{G}_I.$$ -/
theorem limitFiltration_eq_filtrationG :
    T.limitFiltration = T.filtrationG := by
  ext ℓ f
  rw [limitFiltration, Submodule.mem_iSup_of_directed]
  · constructor
    · rintro ⟨m, hm⟩
      exact T.filtrationF_le_filtrationG m ℓ hm
    · intro hf
      exact ⟨Finset.univ.sup ℓ, T.filtrationG_le_filtrationF_sup ℓ hf⟩
  · intro m₁ m₂
    exact ⟨max m₁ m₂, T.filtrationF_mono (le_max_left m₁ m₂) ℓ,
      T.filtrationF_mono (le_max_right m₁ m₂) ℓ⟩

end EmbeddedResolutionTower

end Papers.arxiv_2405_10898
