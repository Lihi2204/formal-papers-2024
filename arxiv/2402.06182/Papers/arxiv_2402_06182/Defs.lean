module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaimi, "On the distances between
   Pisot numbers generating the same number field", arXiv:2402.06182,
   https://arxiv.org/abs/2402.06182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.Pisot.Basic

import PaperLib.NumberTheory.AlgebraicIntegers.TrigonometricLehmer
import PaperLib.NumberTheory.Cyclotomic.CosineOrbits
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Core Definitions for Distances Between Pisot Numbers Generating a Number Field

This module defines the fundamental sets and predicates from Section 1 of Toufik Zaïmi,
*On the distances between Pisot numbers generating the same number field* (`arXiv:2402.06182v1`):
- `pisotFieldSet K` ($\wp_K$): Pisot numbers in $K \subset \mathbb{R}$ generating $K$ over
  $\mathbb{Q}$.
- `diffSet K` ($D_K$): positive differences $\theta_1 - \theta_2$ between elements of $\wp_K$.
- `smallConjSet K` ($E_K$): positive algebraic integers $\beta \in \mathcal{O}_K$ with all other
  complex Galois conjugates having modulus in $(0, 2)$.
- `IsSalemTrace` and `salemTraceSet K` ($T_K = E_K \cap (2, \infty)$): Salem trace numbers.
- `IsRootOfUnityTrace` and `rootOfUnityTraceSet K` ($U_K$): positive algebraic integers of the
  form $2\cos(2k\pi/n)$ ($n \ge 4$, $1 \le k \le n - 1$, $\gcd(k, n) = 1$) in $K$.

It also proves bounded-degree and bounded-interval finiteness
(`finite_monic_int_poly_root_norm_le`, `finite_isPisot_natDegree_le_Iic`,
`finite_isPisot_natDegree_eq_Iic`, `finite_smallConjSet_Iic`, `finite_pisotFieldSet_Iic`,
`finite_diffSet_Iic`, `rootOfUnityTraceSet_finite`), the degree and conjugate-set formulas for
root-of-unity trace numbers (`IsRootOfUnityTrace.natDegree_minpoly`,
`IsRootOfUnityTrace.rootSet_minpoly_eq`), the primitive-element characterization of Pisot
generators, the containment `diffSet K ⊆ smallConjSet K`, and the baseline evaluation for
$K = \mathbb{Q}$.

## Main declarations

- `Papers.«arxiv-2402.06182».identityEmbedding`, `Papers.«arxiv-2402.06182».pisotFieldSet`,
  `Papers.«arxiv-2402.06182».diffSet`, `Papers.«arxiv-2402.06182».smallConjSet`,
  `Papers.«arxiv-2402.06182».IsSalemTrace`, `Papers.«arxiv-2402.06182».salemTraceSet`,
  `Papers.«arxiv-2402.06182».IsRootOfUnityTrace`,
  `Papers.«arxiv-2402.06182».rootOfUnityTraceSet`.
- `Papers.«arxiv-2402.06182».IsRootOfUnityTrace.natDegree_minpoly`,
  `Papers.«arxiv-2402.06182».IsRootOfUnityTrace.rootSet_minpoly_eq`,
  `Papers.«arxiv-2402.06182».finite_monic_int_poly_root_norm_le`,
  `Papers.«arxiv-2402.06182».finite_isPisot_natDegree_le_Iic`,
  `Papers.«arxiv-2402.06182».finite_isPisot_natDegree_eq_Iic`.

## Source correspondence

- `main.tex` (`arXiv:2402.06182v1`, Section 1, lines 75--226):
  standing definitions of $\wp_K$, $D_K$, $E_K$, Salem trace numbers, root-of-unity trace numbers
  $U_K$, $T_K$, bounded-degree finiteness for algebraic integers and Pisot numbers, degree and
  conjugates of root-of-unity trace numbers, inclusion (1), and the $\mathbb{Q}$ example.
-/

namespace Papers.arxiv_2402_06182

open Polynomial NumberField
open scoped IntermediateField

@[expose] public section

section BasicDefs

/-- The distinguished complex embedding `K →+* ℂ` induced by the real structure `Algebra K ℝ`,
called the identity of `K` in `main.tex`. -/
noncomputable def identityEmbedding (K : Type*) [Field K] [Algebra K ℝ] : K →+* ℂ :=
  Complex.ofRealHom.comp (algebraMap K ℝ)

/-- Definitional unfolding of `identityEmbedding`. -/
lemma identityEmbedding_def (K : Type*) [Field K] [Algebra K ℝ] :
    identityEmbedding K = Complex.ofRealHom.comp (algebraMap K ℝ) := rfl

/-- Evaluation of `identityEmbedding` on `x : K`. -/
@[simp] lemma identityEmbedding_apply (K : Type*) [Field K] [Algebra K ℝ] (x : K) :
    identityEmbedding K x = ((algebraMap K ℝ x : ℝ) : ℂ) := rfl

/-- `pisotFieldSet K` ($\wp_K$) is the set of Pisot numbers lying in `K` (via `algebraMap K ℝ`)
that generate `K` over `ℚ`. -/
def pisotFieldSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] : Set ℝ :=
  {θ : ℝ | TauCeti.IsPisot θ ∧ ∃ a : K, algebraMap K ℝ a = θ ∧ Algebra.adjoin ℚ {a} = ⊤}

/-- Definitional unfolding of `pisotFieldSet`. -/
lemma pisotFieldSet_def (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    pisotFieldSet K =
      {θ : ℝ | TauCeti.IsPisot θ ∧ ∃ a : K, algebraMap K ℝ a = θ ∧ Algebra.adjoin ℚ {a} = ⊤} :=
  rfl

/-- Membership characterization for `pisotFieldSet K`. -/
@[simp] theorem mem_pisotFieldSet_iff {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {θ : ℝ} :
    θ ∈ pisotFieldSet K ↔
      TauCeti.IsPisot θ ∧ ∃ a : K, algebraMap K ℝ a = θ ∧ Algebra.adjoin ℚ {a} = ⊤ := Iff.rfl

/-- `diffSet K` ($D_K$) is the set of positive differences `θ₁ - θ₂` between elements of
`pisotFieldSet K`. -/
def diffSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] : Set ℝ :=
  {x : ℝ | ∃ θ₁ ∈ pisotFieldSet K, ∃ θ₂ ∈ pisotFieldSet K, θ₂ < θ₁ ∧ x = θ₁ - θ₂}

/-- Definitional unfolding of `diffSet`. -/
lemma diffSet_def (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    diffSet K =
      {x : ℝ | ∃ θ₁ ∈ pisotFieldSet K, ∃ θ₂ ∈ pisotFieldSet K, θ₂ < θ₁ ∧ x = θ₁ - θ₂} := rfl

/-- Membership characterization for `diffSet K`. -/
@[simp] theorem mem_diffSet_iff {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] {x : ℝ} :
    x ∈ diffSet K ↔
      ∃ θ₁ ∈ pisotFieldSet K, ∃ θ₂ ∈ pisotFieldSet K, θ₂ < θ₁ ∧ x = θ₁ - θ₂ := Iff.rfl

/-- `smallConjSet K` ($E_K$) is the set of positive algebraic integers `β` in `K` all of whose
complex Galois conjugates other than `identityEmbedding K` satisfy `0 < ‖σ a‖ < 2`. -/
def smallConjSet (K : Type*) [Field K] [Algebra K ℝ] : Set ℝ :=
  {β : ℝ | 0 < β ∧ ∃ a : 𝓞 K, algebraMap K ℝ (a : K) = β ∧
    ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → 0 < ‖σ (a : K)‖ ∧ ‖σ (a : K)‖ < 2}

/-- Definitional unfolding of `smallConjSet`. -/
lemma smallConjSet_def (K : Type*) [Field K] [Algebra K ℝ] :
    smallConjSet K =
      {β : ℝ | 0 < β ∧ ∃ a : 𝓞 K, algebraMap K ℝ (a : K) = β ∧
        ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → 0 < ‖σ (a : K)‖ ∧ ‖σ (a : K)‖ < 2} := rfl

/-- Membership characterization for `smallConjSet K`. -/
@[simp] theorem mem_smallConjSet_iff {K : Type*} [Field K] [Algebra K ℝ] {β : ℝ} :
    β ∈ smallConjSet K ↔
      0 < β ∧ ∃ a : 𝓞 K, algebraMap K ℝ (a : K) = β ∧
        ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → 0 < ‖σ (a : K)‖ ∧ ‖σ (a : K)‖ < 2 := Iff.rfl

/-- A real number `β` is a *Salem trace number* if it is an algebraic integer with `2 < β`,
degree `≥ 2`, and all other complex conjugates real and strictly inside `(-2, 2)`. -/
def IsSalemTrace (β : ℝ) : Prop :=
  IsIntegral ℤ β ∧ 2 < β ∧ 2 ≤ (minpoly ℚ β).natDegree ∧
    ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → γ.im = 0 ∧ |γ.re| < 2

/-- Definitional unfolding of `IsSalemTrace`. -/
lemma isSalemTrace_def {β : ℝ} :
    IsSalemTrace β ↔
      IsIntegral ℤ β ∧ 2 < β ∧ 2 ≤ (minpoly ℚ β).natDegree ∧
        ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → γ.im = 0 ∧ |γ.re| < 2 := Iff.rfl

/-- Equivalent `Set.Ioo (-2) 2` formulation of `IsSalemTrace`. -/
theorem isSalemTrace_iff_Ioo {β : ℝ} :
    IsSalemTrace β ↔
      IsIntegral ℤ β ∧ 2 < β ∧ 2 ≤ (minpoly ℚ β).natDegree ∧
        ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ ≠ (β : ℂ) → ∃ y ∈ Set.Ioo (-2 : ℝ) 2, γ = (y : ℂ) := by
  rw [isSalemTrace_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h γ hγ hne ↦ ?_, fun h γ hγ hne ↦ ?_⟩
  · obtain ⟨him, hre⟩ := h γ hγ hne
    refine ⟨γ.re, abs_lt.mp hre, Complex.ext rfl (by simpa using him)⟩
  · obtain ⟨y, hy, rfl⟩ := h γ hγ hne
    exact ⟨by simp, by simpa [abs_lt] using hy⟩

/-- `salemTraceSet K` ($T_K$) is `smallConjSet K ∩ Set.Ioi 2`. -/
def salemTraceSet (K : Type*) [Field K] [Algebra K ℝ] : Set ℝ :=
  smallConjSet K ∩ Set.Ioi 2

/-- Definitional unfolding of `salemTraceSet`. -/
lemma salemTraceSet_def (K : Type*) [Field K] [Algebra K ℝ] :
    salemTraceSet K = smallConjSet K ∩ Set.Ioi 2 := rfl

/-- Membership characterization for `salemTraceSet K`. -/
@[simp] theorem mem_salemTraceSet_iff {K : Type*} [Field K] [Algebra K ℝ] {β : ℝ} :
    β ∈ salemTraceSet K ↔ β ∈ smallConjSet K ∧ 2 < β := Iff.rfl

/-- A real number `u` is a *root-of-unity trace number* if `0 < u` and `u = 2 * cos (2πk / n)`
for integers `n ≥ 4`, `1 ≤ k ≤ n - 1` with `gcd k n = 1`. -/
def IsRootOfUnityTrace (u : ℝ) : Prop :=
  0 < u ∧ ∃ n k : ℕ, 4 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 1 ∧ Nat.Coprime k n ∧
    u = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)

/-- Definitional unfolding of `IsRootOfUnityTrace`. -/
lemma isRootOfUnityTrace_def {u : ℝ} :
    IsRootOfUnityTrace u ↔
      0 < u ∧ ∃ n k : ℕ, 4 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 1 ∧ Nat.Coprime k n ∧
        u = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n) := Iff.rfl

/-- `rootOfUnityTraceSet K` ($U_K$) is the set of root-of-unity trace numbers lying in `K`. -/
def rootOfUnityTraceSet (K : Type*) [Field K] [Algebra K ℝ] : Set ℝ :=
  {u : ℝ | IsRootOfUnityTrace u ∧ ∃ a : K, algebraMap K ℝ a = u}

/-- Definitional unfolding of `rootOfUnityTraceSet`. -/
lemma rootOfUnityTraceSet_def (K : Type*) [Field K] [Algebra K ℝ] :
    rootOfUnityTraceSet K = {u : ℝ | IsRootOfUnityTrace u ∧ ∃ a : K, algebraMap K ℝ a = u} := rfl

/-- Membership characterization for `rootOfUnityTraceSet K`. -/
@[simp] theorem mem_rootOfUnityTraceSet_iff {K : Type*} [Field K] [Algebra K ℝ] {u : ℝ} :
    u ∈ rootOfUnityTraceSet K ↔ IsRootOfUnityTrace u ∧ ∃ a : K, algebraMap K ℝ a = u := Iff.rfl

end BasicDefs

end

public section

section BasicProperties

private lemma minpoly_rat_algebraMap_real {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (a : K) :
    minpoly ℚ (algebraMap K ℝ a) = minpoly ℚ a :=
  minpoly.algHom_eq ((Algebra.ofId K ℝ).restrictScalars ℚ) (RingHom.injective _) a

/-- Every element of `pisotFieldSet K` is strictly greater than `1`. -/
theorem one_lt_of_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] {θ : ℝ}
    (hθ : θ ∈ pisotFieldSet K) : 1 < θ :=
  hθ.1.one_lt

/-- Every element of `pisotFieldSet K` is strictly positive. -/
theorem pos_of_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] {θ : ℝ}
    (hθ : θ ∈ pisotFieldSet K) : 0 < θ :=
  zero_lt_one.trans (one_lt_of_mem_pisotFieldSet hθ)

/-- Every element of `pisotFieldSet K` is integral over `ℤ`. -/
theorem isIntegral_of_mem_pisotFieldSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {θ : ℝ} (hθ : θ ∈ pisotFieldSet K) : IsIntegral ℤ θ :=
  hθ.1.isIntegral

/-- Every element of `diffSet K` is strictly positive. -/
theorem pos_of_mem_diffSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] {x : ℝ}
    (hx : x ∈ diffSet K) : 0 < x := by
  rcases hx with ⟨θ₁, _, θ₂, _, hlt, rfl⟩
  linarith

/-- Every element of `diffSet K` is integral over `ℤ`. -/
theorem isIntegral_of_mem_diffSet {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] {x : ℝ}
    (hx : x ∈ diffSet K) : IsIntegral ℤ x := by
  rcases hx with ⟨θ₁, h₁, θ₂, h₂, _, rfl⟩
  exact (isIntegral_of_mem_pisotFieldSet h₁).sub (isIntegral_of_mem_pisotFieldSet h₂)

private lemma adjoin_eq_top_of_unique_embedding {K : Type*} [Field K] [NumberField K]
    (a : K) (ι : K →+* ℂ) (huniq : ∀ σ : K →+* ℂ, σ a = ι a → σ = ι) :
    Algebra.adjoin ℚ {a} = ⊤ := by
  let E : IntermediateField ℚ K := ℚ⟮a⟯
  let _ : Algebra K ℂ := ι.toAlgebra
  let _ : Algebra E ℂ := (ι.comp E.val.toRingHom).toAlgebra
  have _ : IsScalarTower E K ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Subsingleton (K →ₐ[E] ℂ) := by
    refine ⟨fun σ₁ σ₂ ↦ ?_⟩
    have h₁ : σ₁.toRingHom = ι := huniq σ₁.toRingHom <| by
      change σ₁ (algebraMap E K ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩) =
        algebraMap E ℂ ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
      exact σ₁.commutes ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
    have h₂ : σ₂.toRingHom = ι := huniq σ₂.toRingHom <| by
      change σ₂ (algebraMap E K ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩) =
        algebraMap E ℂ ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
      exact σ₂.commutes ⟨a, IntermediateField.mem_adjoin_simple_self ℚ a⟩
    exact AlgHom.ext fun x ↦ RingHom.congr_fun (h₁.trans h₂.symm) x
  have hcard : Fintype.card (K →ₐ[E] ℂ) = Module.finrank E K :=
    AlgHom.card E K ℂ
  have hfr : Module.finrank E K = 1 :=
    hcard.symm.trans (Nat.le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
      (Nat.pos_of_ne_zero (by rw [hcard]; exact Module.finrank_pos.ne')))
  have hadj_if : E = ⊤ := IntermediateField.finrank_eq_one_iff_eq_top.mp hfr
  exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic a)).mp hadj_if

/-- An algebraic integer `a : 𝓞 K` whose real image exceeds `1` and all of whose other complex
conjugates lie in the open unit disk automatically generates `K` over `ℚ` and belongs to
`pisotFieldSet K`. -/
theorem primitive_of_pisot_embedding {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (a : 𝓞 K) (hgt : 1 < algebraMap K ℝ (a : K))
    (holt : ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ (a : K)‖ < 1) :
    Algebra.adjoin ℚ {(a : K)} = ⊤ ∧ algebraMap K ℝ (a : K) ∈ pisotFieldSet K := by
  have hadj : Algebra.adjoin ℚ {(a : K)} = ⊤ := by
    refine adjoin_eq_top_of_unique_embedding (a : K) (identityEmbedding K) fun σ heq ↦ ?_
    by_contra hne
    have hnorm := holt σ hne
    rw [heq, identityEmbedding_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hgt)] at hnorm
    linarith
  have hisot : TauCeti.IsPisot (algebraMap K ℝ (a : K)) := by
    rw [TauCeti.isPisot_iff_rootSet_minpoly_rat]
    refine ⟨hgt, a.isIntegral_coe.map ((Algebra.ofId K ℝ).restrictScalars ℤ), fun z hz hne ↦ ?_⟩
    rw [minpoly_rat_algebraMap_real,
      ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ (a : K)] at hz
    obtain ⟨σ, rfl⟩ := hz
    have hσne : σ ≠ identityEmbedding K := fun h ↦ by
      apply hne
      dsimp only
      rw [h, identityEmbedding_apply]
    exact holt σ hσne
  exact ⟨hadj, hisot, (a : K), rfl, hadj⟩

/-- Equivalence characterization of `pisotFieldSet K` via `𝓞 K` and complex embeddings. -/
theorem algebraMap_mem_pisotFieldSet_iff {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (a : K) :
    algebraMap K ℝ a ∈ pisotFieldSet K ↔
      IsIntegral ℤ a ∧ 1 < algebraMap K ℝ a ∧
        ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ a‖ < 1 := by
  constructor
  · rintro ⟨hp, b, hba, hadj⟩
    have hba_eq : b = a := (RingHom.injective (algebraMap K ℝ)) hba
    subst hba_eq
    have hint : IsIntegral ℤ b := by
      rw [← isIntegral_algebraMap_iff (B := ℝ)]
      exact hp.isIntegral
    refine ⟨hint, hp.one_lt, fun σ hσne ↦ ?_⟩
    rw [TauCeti.isPisot_iff_rootSet_minpoly_rat] at hp
    have hmem : σ b ∈ (minpoly ℚ (algebraMap K ℝ b)).rootSet ℂ := by
      rw [minpoly_rat_algebraMap_real,
        ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ b]
      exact ⟨σ, rfl⟩
    have hne_val : σ b ≠ (algebraMap K ℝ b : ℂ) := by
      intro heq
      apply hσne
      have hsub : ∀ x ∈ Algebra.adjoin ℚ {b}, σ x = identityEmbedding K x := fun x hx ↦ by
        induction hx using Algebra.adjoin_induction with
        | mem y hy =>
          rw [Set.mem_singleton_iff.mp hy, heq, identityEmbedding_apply]
        | algebraMap r =>
          simp
        | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
        | mul _ _ _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
      exact RingHom.ext fun x ↦ hsub x (hadj.symm ▸ Algebra.mem_top)
    exact hp.2.2 (σ b) hmem hne_val
  · rintro ⟨hint, hgt, holt⟩
    exact (primitive_of_pisot_embedding ⟨a, hint⟩ hgt holt).2

/-- Degree characterization of `pisotFieldSet K`. -/
theorem mem_pisotFieldSet_iff_natDegree {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    {θ : ℝ} :
    θ ∈ pisotFieldSet K ↔
      TauCeti.IsPisot θ ∧ (∃ a : K, algebraMap K ℝ a = θ) ∧
        (minpoly ℚ θ).natDegree = Module.finrank ℚ K := by
  constructor
  · rintro ⟨hp, a, rfl, hadj⟩
    refine ⟨hp, ⟨a, rfl⟩, ?_⟩
    have hadj_if : ℚ⟮a⟯ = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a)).mpr hadj
    have hint : IsIntegral ℚ a :=
      (isIntegral_algebraMap_iff (A := K) (B := ℝ)).mp hp.isIntegral.tower_top
    rw [minpoly_rat_algebraMap_real, ← IntermediateField.adjoin.finrank hint, hadj_if,
      IntermediateField.finrank_top']
  · rintro ⟨hp, ⟨a, rfl⟩, hdeg⟩
    refine ⟨hp, a, rfl, ?_⟩
    have hint : IsIntegral ℚ a :=
      (isIntegral_algebraMap_iff (A := K) (B := ℝ)).mp hp.isIntegral.tower_top
    have hfr : Module.finrank ℚ ℚ⟮a⟯ = Module.finrank ℚ K := by
      rw [IntermediateField.adjoin.finrank hint, ← minpoly_rat_algebraMap_real, hdeg]
    have htop : ℚ⟮a⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top <| by
      rw [IntermediateField.finrank_top', hfr]
    exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic a)).mp htop

/-- Simplified membership criterion for `smallConjSet K` omitting the automatic `0 < ‖σ a‖`
positivity condition. -/
theorem mem_smallConjSet_iff_norm_lt_two {K : Type*} [Field K] [Algebra K ℝ] {β : ℝ} :
    β ∈ smallConjSet K ↔
      0 < β ∧ ∃ a : 𝓞 K, algebraMap K ℝ (a : K) = β ∧
        ∀ σ : K →+* ℂ, σ ≠ identityEmbedding K → ‖σ (a : K)‖ < 2 := by
  refine ⟨fun ⟨hpos, a, ha, hσ⟩ ↦ ⟨hpos, a, ha, fun σ hne ↦ (hσ σ hne).2⟩, ?_⟩
  rintro ⟨hpos, a, ha, hσ⟩
  have ha0 : (a : K) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at ha
    linarith
  exact ⟨hpos, a, ha, fun σ hne ↦ ⟨norm_pos_iff.mpr ((map_ne_zero σ).mpr ha0), hσ σ hne⟩⟩

/-- Real-embedding characterization of `smallConjSet K` when `K` is totally real. -/
theorem mem_smallConjSet_iff_totallyReal {K : Type*} [Field K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] {β : ℝ} :
    β ∈ smallConjSet K ↔
      0 < β ∧ ∃ a : 𝓞 K, algebraMap K ℝ (a : K) = β ∧
        ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ → σ (a : K) ∈ Set.Ioo (-2 : ℝ) 2 := by
  rw [mem_smallConjSet_iff_norm_lt_two]
  refine and_congr_right fun _ ↦ exists_congr fun a ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h σ hσne
    have hσc : Complex.ofRealHom.comp σ ≠ identityEmbedding K := fun h ↦ by
      apply hσne
      ext x
      exact Complex.ofReal_injective (RingHom.congr_fun h x)
    have hlt := h (Complex.ofRealHom.comp σ) hσc
    simpa [abs_lt] using hlt
  · intro h φ hφne
    have hreal : ComplexEmbedding.IsReal φ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
    let σ : K →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
    have hσ_eq : Complex.ofRealHom.comp σ = φ := by
      ext x
      simp [σ]
    have hσne : σ ≠ algebraMap K ℝ := fun h_eq ↦ by
      apply hφne
      rw [← hσ_eq, h_eq, identityEmbedding_def]
    have hIoo := h σ hσne
    have hφx : φ (a : K) = ((σ (a : K) : ℝ) : ℂ) := by
      rw [← hσ_eq]; rfl
    rw [hφx, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hIoo

/-- Inclusion (1): `diffSet K ⊆ smallConjSet K`. -/
theorem diffSet_subset_smallConjSet (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    diffSet K ⊆ smallConjSet K := by
  rintro x ⟨θ₁, h₁, θ₂, h₂, hlt, rfl⟩
  rw [mem_smallConjSet_iff_norm_lt_two]
  refine ⟨sub_pos.mpr hlt, ?_⟩
  obtain ⟨_, a₁, rfl, _⟩ := id h₁
  obtain ⟨_, a₂, rfl, _⟩ := id h₂
  have h₁' := (algebraMap_mem_pisotFieldSet_iff a₁).mp h₁
  have h₂' := (algebraMap_mem_pisotFieldSet_iff a₂).mp h₂
  let o₁ : 𝓞 K := ⟨a₁, h₁'.1⟩
  let o₂ : 𝓞 K := ⟨a₂, h₂'.1⟩
  have hsub : ((o₁ - o₂ : 𝓞 K) : K) = a₁ - a₂ := rfl
  refine ⟨o₁ - o₂, by rw [hsub, map_sub], fun σ hσne ↦ ?_⟩
  have hlt₁ := h₁'.2.2 σ hσne
  have hlt₂ := h₂'.2.2 σ hσne
  calc ‖σ ((o₁ - o₂ : 𝓞 K) : K)‖
      = ‖σ a₁ - σ a₂‖ := by rw [hsub, map_sub]
    _ ≤ ‖σ a₁‖ + ‖σ a₂‖ := norm_sub_le _ _
    _ < 1 + 1 := add_lt_add hlt₁ hlt₂
    _ = 2 := by norm_num

/-- Every bounded subset `smallConjSet K ∩ Set.Iic B` is finite. -/
theorem finite_smallConjSet_Iic {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] (B : ℝ) :
    (smallConjSet K ∩ Set.Iic B).Finite := by
  let S : Set K := {a : K | IsIntegral ℤ a ∧ ∀ φ : K →+* ℂ, ‖φ a‖ ≤ max B 2}
  have hS : S.Finite := NumberField.Embeddings.finite_of_norm_le (K := K) (A := ℂ) (max B 2)
  refine (hS.image (algebraMap K ℝ)).subset ?_
  rintro β ⟨⟨hpos, a, rfl, hσ⟩, hle⟩
  refine ⟨(a : K), ⟨a.isIntegral_coe, fun φ ↦ ?_⟩, rfl⟩
  by_cases hφ : φ = identityEmbedding K
  · rw [hφ, identityEmbedding_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact hle.trans (le_max_left B 2)
  · exact (hσ φ hφ).2.le.trans (le_max_right B 2)

/-- Every bounded subset `pisotFieldSet K ∩ Set.Iic B` is finite. -/
theorem finite_pisotFieldSet_Iic {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] (B : ℝ) :
    (pisotFieldSet K ∩ Set.Iic B).Finite := by
  let S : Set K := {a : K | IsIntegral ℤ a ∧ ∀ φ : K →+* ℂ, ‖φ a‖ ≤ max B 1}
  have hS : S.Finite := NumberField.Embeddings.finite_of_norm_le (K := K) (A := ℂ) (max B 1)
  refine (hS.image (algebraMap K ℝ)).subset ?_
  rintro θ ⟨hθ, hle⟩
  obtain ⟨_, a, rfl, _⟩ := id hθ
  have hθ' := (algebraMap_mem_pisotFieldSet_iff a).mp hθ
  refine ⟨a, ⟨hθ'.1, fun φ ↦ ?_⟩, rfl⟩
  by_cases hφ : φ = identityEmbedding K
  · rw [hφ, identityEmbedding_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans hθ'.2.1)]
    exact hle.trans (le_max_left B 1)
  · exact (hθ'.2.2 φ hφ).le.trans (le_max_right B 1)

/-- Every bounded subset `diffSet K ∩ Set.Iic B` is finite. -/
theorem finite_diffSet_Iic {K : Type*} [Field K] [NumberField K] [Algebra K ℝ] (B : ℝ) :
    (diffSet K ∩ Set.Iic B).Finite :=
  (finite_smallConjSet_Iic B).subset (Set.inter_subset_inter_left _ (diffSet_subset_smallConjSet K))

/-- A totally real algebraic integer `β > 2` in a totally real field `K` of degree `d ≥ 2` with
conjugates in `(-2, 2)` is a Salem trace number of degree `d`. -/
theorem IsSalemTrace.of_real_field {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    {a : 𝓞 K} (hgt : 2 < algebraMap K ℝ (a : K))
    (hσ : ∀ σ : K →+* ℝ, σ ≠ algebraMap K ℝ → |σ (a : K)| < 2) :
    IsSalemTrace (algebraMap K ℝ (a : K)) ∧ Algebra.adjoin ℚ {(a : K)} = ⊤ := by
  have hadj : Algebra.adjoin ℚ {(a : K)} = ⊤ := by
    refine adjoin_eq_top_of_unique_embedding (a : K) (identityEmbedding K) fun φ heq ↦ ?_
    have hreal : ComplexEmbedding.IsReal φ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
    let σR : K →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
    have hσ_eq : Complex.ofRealHom.comp σR = φ := by ext x; simp [σR]
    have hσR_eq : σR = algebraMap K ℝ := by
      by_contra hne
      have habs := hσ σR hne
      have hcomm : σR (a : K) = algebraMap K ℝ (a : K) := Complex.ofReal_injective <| by
        simpa [σR] using heq
      rw [hcomm, abs_of_pos (by linarith)] at habs
      linarith
    rw [← hσ_eq, hσR_eq, identityEmbedding_def]
  have hint : IsIntegral ℤ (algebraMap K ℝ (a : K)) :=
    a.isIntegral_coe.map ((Algebra.ofId K ℝ).restrictScalars ℤ)
  have hadj_if : ℚ⟮(a : K)⟯ = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (a : K))).mpr hadj
  have hdeg : (minpoly ℚ (algebraMap K ℝ (a : K))).natDegree = Module.finrank ℚ K := by
    rw [minpoly_rat_algebraMap_real, ← IntermediateField.adjoin.finrank a.isIntegral_coe.tower_top,
      hadj_if, IntermediateField.finrank_top']
  refine ⟨⟨hint, hgt, hdeg ▸ hd, fun γ hγ hne ↦ ?_⟩, hadj⟩
  rw [minpoly_rat_algebraMap_real,
    ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ (a : K)] at hγ
  obtain ⟨φ, rfl⟩ := hγ
  have hreal : ComplexEmbedding.IsReal φ := NumberField.IsTotallyReal.complexEmbedding_isReal φ
  let σ : K →+* ℝ := ComplexEmbedding.IsReal.embedding hreal
  have hσ_eq : Complex.ofRealHom.comp σ = φ := by ext x; simp [σ]
  have hσne : σ ≠ algebraMap K ℝ := fun h ↦ by
    apply hne
    rw [← hσ_eq, h]
    rfl
  have hφa : φ (a : K) = ((σ (a : K) : ℝ) : ℂ) := by rw [← hσ_eq]; rfl
  dsimp only
  rw [hφa]
  exact ⟨by simp, by simpa using hσ σ hσne⟩

/-- In a totally real field `K` of degree `≥ 2`, `salemTraceSet K` consists precisely of the Salem
trace numbers generating `K` over `ℚ`. -/
theorem mem_salemTraceSet_iff_isSalemTrace {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) {β : ℝ} :
    β ∈ salemTraceSet K ↔
      IsSalemTrace β ∧ ∃ a : K, algebraMap K ℝ a = β ∧ Algebra.adjoin ℚ {a} = ⊤ := by
  constructor
  · rintro ⟨hE, hgt⟩
    rw [mem_smallConjSet_iff_totallyReal] at hE
    obtain ⟨_, a, rfl, hσ⟩ := hE
    have hmain := IsSalemTrace.of_real_field hd hgt fun σ hσne ↦ abs_lt.mpr (hσ σ hσne)
    exact ⟨hmain.1, (a : K), rfl, hmain.2⟩
  · rintro ⟨hs, a, rfl, hadj⟩
    have hint : IsIntegral ℤ a := (isIntegral_algebraMap_iff (B := ℝ)).mp hs.1
    rw [mem_salemTraceSet_iff, mem_smallConjSet_iff_totallyReal]
    refine ⟨⟨by linarith [hs.2.1], ⟨a, hint⟩, rfl, fun σ hσne ↦ ?_⟩, hs.2.1⟩
    have hmem : Complex.ofRealHom (σ a) ∈ (minpoly ℚ (algebraMap K ℝ a)).rootSet ℂ := by
      rw [minpoly_rat_algebraMap_real,
        ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ a]
      exact ⟨Complex.ofRealHom.comp σ, rfl⟩
    have hne : Complex.ofRealHom (σ a) ≠ (algebraMap K ℝ a : ℂ) := by
      intro heq
      apply hσne
      have hsub : ∀ x ∈ Algebra.adjoin ℚ {a}, σ x = algebraMap K ℝ x := fun x hx ↦ by
        induction hx using Algebra.adjoin_induction with
        | mem y hy =>
          rw [Set.mem_singleton_iff.mp hy]
          exact Complex.ofReal_injective heq
        | algebraMap r => simp
        | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
        | mul _ _ _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
      exact RingHom.ext fun x ↦ hsub x (hadj.symm ▸ Algebra.mem_top)
    have hre := (hs.2.2.2 _ hmem hne).2
    change -2 < σ a ∧ σ a < 2
    exact abs_lt.mp hre

/-- Every root-of-unity trace number is integral over `ℤ`. -/
theorem IsRootOfUnityTrace.isIntegral {u : ℝ} (hu : IsRootOfUnityTrace u) : IsIntegral ℤ u := by
  rcases hu with ⟨_, n, k, _, _, _, _, rfl⟩
  have harg : 2 * (k : ℝ) * Real.pi / n = 2 * (((k : ℚ) / n : ℚ) : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg]
  exact Real.isIntegral_two_mul_cos_two_mul_rat_mul_pi ((k : ℚ) / n)

/-- Every root-of-unity trace number lies strictly in `(0, 2)`. -/
theorem IsRootOfUnityTrace.mem_Ioo {u : ℝ} (hu : IsRootOfUnityTrace u) : u ∈ Set.Ioo 0 2 := by
  rcases hu with ⟨hpos, n, k, hn, hk1, hkn, _, rfl⟩
  refine ⟨hpos, ?_⟩
  have hle : 2 * Real.cos (2 * (k : ℝ) * Real.pi / n) ≤ 2 := by
    linarith [Real.cos_le_one (2 * (k : ℝ) * Real.pi / n)]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hcos : Real.cos (2 * (k : ℝ) * Real.pi / n) = 1 := by linarith
  rw [Real.cos_eq_one_iff] at hcos
  obtain ⟨m, hm⟩ := hcos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hrat : (k : ℝ) / n = (m : ℝ) := by
    have hmul : 2 * (k : ℝ) * Real.pi / n = m * (2 * Real.pi) := hm.symm
    field_simp [hpi, hnR] at hmul ⊢
    linarith
  have hm_int : (k : ℚ) / n = m := Rat.cast_injective (α := ℝ) (by push_cast; exact hrat)
  have hdvd : (n : ℤ) ∣ k := by
    refine ⟨m, ?_⟩
    exact_mod_cast (div_eq_iff (by positivity : (n : ℚ) ≠ 0)).mp hm_int |>.trans (mul_comm _ _)
  have hdvdN : n ∣ k := Int.natCast_dvd.mp hdvd
  have hle' := Nat.le_of_dvd hk1 hdvdN
  omega

/-- Every root-of-unity trace number is strictly positive. -/
theorem IsRootOfUnityTrace.pos {u : ℝ} (hu : IsRootOfUnityTrace u) : 0 < u :=
  hu.1

/-- Every root-of-unity trace number is strictly less than `2`. -/
theorem IsRootOfUnityTrace.lt_two {u : ℝ} (hu : IsRootOfUnityTrace u) : u < 2 :=
  hu.mem_Ioo.2

/-- Every complex conjugate of a root-of-unity trace number is real and lies strictly in
`(-2, 2)`. -/
theorem IsRootOfUnityTrace.conjugates_mem_Ioo {u : ℝ} (hu : IsRootOfUnityTrace u) :
    ∀ γ ∈ (minpoly ℚ u).rootSet ℂ, γ.im = 0 ∧ |γ.re| < 2 := by
  have hint := hu.isIntegral
  rcases hu with ⟨hpos, n, k, hn, hk1, hkn, hcop, rfl⟩
  have hn0 : n ≠ 0 := by omega
  have h5 : 5 ≤ n := by
    by_contra! hlt
    have hn4 : n = 4 := by omega
    subst hn4
    have hk_cases : k = 1 ∨ k = 3 := by
      have : k < 4 := by omega
      interval_cases k
      · left; rfl
      · exact absurd hcop (by decide)
      · right; rfl
    rcases hk_cases with rfl | rfl
    · have harg : (2 : ℝ) * ((1 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by ring
      rw [harg, Real.cos_pi_div_two] at hpos
      linarith
    · have harg : (2 : ℝ) * ((3 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 + Real.pi := by
        ring
      rw [harg, Real.cos_add_pi, Real.cos_pi_div_two] at hpos
      linarith
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n)
  have hprim : IsPrimitiveRoot ζ n := by
    have hbase := Complex.isPrimitiveRoot_exp n hn0
    have hpow : ζ = (Complex.exp (2 * Real.pi * Complex.I / n)) ^ k := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hpow]
    exact hbase.pow_of_coprime k hcop
  let L : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
  have _ : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional
      (hprim.isIntegral (Nat.pos_of_ne_zero hn0)).tower_top
  have hζ_mem : ζ ∈ L := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have huC : ((2 * Real.cos (2 * (k : ℝ) * Real.pi / n) : ℝ) : ℂ) = ζ + ζ⁻¹ := by
    have hexp : ζ⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) / n)) := by
      rw [Complex.exp_neg]
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
    push_cast
    rw [Complex.cos]
    have h1 : (2 * (k : ℂ) * Real.pi / n) * Complex.I = 2 * Real.pi * Complex.I * (k : ℂ) / n := by
      ring
    have h2 :
        -(2 * (k : ℂ) * Real.pi / n) * Complex.I = -(2 * Real.pi * Complex.I * (k : ℂ) / n) := by
      ring
    rw [h1, h2]
    ring
  have huL : ((2 * Real.cos (2 * (k : ℝ) * Real.pi / n) : ℝ) : ℂ) ∈ L := by
    rw [huC]
    exact add_mem hζ_mem (inv_mem hζ_mem)
  let uL : L := ⟨_, huL⟩
  have hmin : minpoly ℚ (2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) = minpoly ℚ uL := by
    have h1 := minpoly.algHom_eq ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) Complex.ofReal_injective
      (2 * Real.cos (2 * (k : ℝ) * Real.pi / n))
    have h2 := minpoly.algHom_eq L.val L.val.injective uL
    exact h1.symm.trans h2
  intro γ hγ
  rw [hmin, ← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly ℂ uL] at hγ
  obtain ⟨σ, rfl⟩ := hγ
  have hprim_L : IsPrimitiveRoot (⟨ζ, hζ_mem⟩ : L) n :=
    (IsPrimitiveRoot.map_iff_of_injective (f := L.val.toRingHom) L.val.injective).mp hprim
  have hprim_σ : IsPrimitiveRoot (σ ⟨ζ, hζ_mem⟩) n :=
    (IsPrimitiveRoot.map_iff_of_injective (f := σ.toRingHom) σ.injective).mpr hprim_L
  set w : ℂ := σ ⟨ζ, hζ_mem⟩
  have huL_eq : (uL : L) = ⟨ζ, hζ_mem⟩ + ⟨ζ, hζ_mem⟩⁻¹ := Subtype.ext huC
  have hγ_eq : σ uL = w + w⁻¹ := by
    rw [huL_eq, map_add, map_inv₀]
  have hw_norm : ‖w‖ = 1 := by
    have hpow1 : ‖w‖ ^ n = 1 := by
      rw [← norm_pow, hprim_σ.pow_eq_one, norm_one]
    exact (pow_left_inj₀ (norm_nonneg w) zero_le_one hn0).mp (hpow1.trans (one_pow n).symm)
  have hns : Complex.normSq w = 1 := by
    rw [Complex.normSq_eq_norm_sq, hw_norm, one_pow]
  have hw_inv : w⁻¹ = starRingEnd ℂ w := by
    rw [Complex.inv_def, hns]
    simp
  have hγ_real : σ uL = ((2 * w.re : ℝ) : ℂ) := by
    rw [hγ_eq, hw_inv, Complex.add_conj]
  have hw_re_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hns
  have hw_ne_one : w ≠ 1 := fun h1 ↦ by
    have hdvd := hprim_σ.dvd_of_pow_eq_one 1 (by simp [h1])
    have hle := Nat.le_of_dvd zero_lt_one hdvd
    omega
  have hw_ne_neg_one : w ≠ -1 := fun hm1 ↦ by
    have hdvd := hprim_σ.dvd_of_pow_eq_one 2 (by simp [hm1])
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have hre_lt_one : |w.re| < 1 := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [← sq_le_one_iff_abs_le_one]
      nlinarith [sq_nonneg w.im]
    · intro heq
      have him0 : w.im = 0 := by nlinarith [sq_abs w.re, heq]
      rcases eq_or_eq_neg_of_abs_eq heq with h1 | hm1
      · exact hw_ne_one (Complex.ext h1 him0)
      · exact hw_ne_neg_one (Complex.ext hm1 (by simpa using him0))
  dsimp only
  rw [hγ_real]
  exact ⟨by simp, by simpa [abs_mul] using mul_lt_mul_of_pos_left hre_lt_one two_pos⟩

/-- The integer `1 = 2 * cos (2π / 6)` is a root-of-unity trace number. -/
theorem IsRootOfUnityTrace.one : IsRootOfUnityTrace 1 := by
  refine ⟨one_pos, 6, 1, by omega, by omega, by omega, by decide, ?_⟩
  have harg : (2 : ℝ) * ((1 : ℕ) : ℝ) * Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_div_three]
  norm_num

/-- `1` belongs to `rootOfUnityTraceSet K` for every real number field `K`. -/
theorem one_mem_rootOfUnityTraceSet (K : Type*) [Field K] [Algebra K ℝ] :
    (1 : ℝ) ∈ rootOfUnityTraceSet K :=
  ⟨IsRootOfUnityTrace.one, 1, map_one _⟩

/-- `rootOfUnityTraceSet K` is always nonempty. -/
theorem rootOfUnityTraceSet_nonempty (K : Type*) [Field K] [Algebra K ℝ] :
    (rootOfUnityTraceSet K).Nonempty :=
  ⟨1, one_mem_rootOfUnityTraceSet K⟩

/-- Every element of `rootOfUnityTraceSet K` lies strictly in `(0, 2)`. -/
theorem rootOfUnityTraceSet_subset_Ioo (K : Type*) [Field K] [Algebra K ℝ] :
    rootOfUnityTraceSet K ⊆ Set.Ioo 0 2 :=
  fun _ hu ↦ hu.1.mem_Ioo

/-- Every element of `rootOfUnityTraceSet K` belongs to `smallConjSet K ∩ Set.Ioo 0 2`. -/
theorem rootOfUnityTraceSet_subset_smallConjSet (K : Type*) [Field K] [NumberField K]
    [Algebra K ℝ] :
    rootOfUnityTraceSet K ⊆ smallConjSet K ∩ Set.Ioo 0 2 := by
  rintro u ⟨hu, a, rfl⟩
  refine ⟨?_, hu.mem_Ioo⟩
  rw [mem_smallConjSet_iff_norm_lt_two]
  have hint : IsIntegral ℤ a :=
    (isIntegral_algebraMap_iff (A := K) (B := ℝ)).mp hu.isIntegral
  refine ⟨hu.pos, ⟨a, hint⟩, rfl, fun σ _ ↦ ?_⟩
  have hmem : σ a ∈ (minpoly ℚ (algebraMap K ℝ a)).rootSet ℂ := by
    rw [minpoly_rat_algebraMap_real,
      ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ a]
    exact ⟨σ, rfl⟩
  obtain ⟨him, hre⟩ := hu.conjugates_mem_Ioo _ hmem
  have hσ_eq : σ a = ((σ a).re : ℂ) := Complex.ext rfl (by simpa using him)
  change ‖σ a‖ < 2
  rw [hσ_eq, Complex.norm_real, Real.norm_eq_abs]
  exact hre

/-- `rootOfUnityTraceSet K` is finite for every real number field `K`. -/
theorem rootOfUnityTraceSet_finite (K : Type*) [Field K] [NumberField K] [Algebra K ℝ] :
    (rootOfUnityTraceSet K).Finite :=
  (finite_smallConjSet_Iic 2).subset
    ((rootOfUnityTraceSet_subset_smallConjSet K).trans fun _ hx ↦ ⟨hx.1, hx.2.2.le⟩)

section RationalFieldCase

/-- For `K = ℚ`, `pisotFieldSet ℚ` equals `{n : ℝ | ∃ n : ℕ, 2 ≤ n}`. -/
theorem pisotFieldSet_rat :
    pisotFieldSet ℚ = {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = (n : ℝ)} := by
  ext x
  constructor
  · rintro ⟨hp, q, rfl, -⟩
    have hint : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℝ)).mp hp.isIntegral
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hgt : (1 : ℝ) < m := by
      have : ((m : ℤ) : ℚ) = q := hm
      simpa [← this] using hp.one_lt
    have hm2 : (2 : ℤ) ≤ m := by
      have : (1 : ℤ) < m := by exact_mod_cast hgt
      omega
    refine ⟨m.toNat, by omega, ?_⟩
    have hm_nn : 0 ≤ m := by omega
    have hq_eq : (q : ℝ) = (m : ℝ) := by
      rw [← hm]
      norm_cast
    rw [eq_ratCast, hq_eq, ← Int.toNat_of_nonneg hm_nn]
    norm_cast
  · rintro ⟨n, hn, rfl⟩
    refine ⟨TauCeti.isPisot_natCast_iff.mpr hn, (n : ℚ), by simp, ?_⟩
    rw [eq_top_iff]
    intro y _
    exact Subalgebra.algebraMap_mem _ y

/-- For `K = ℚ`, `diffSet ℚ` equals the positive integers `{n : ℝ | ∃ n : ℕ, 1 ≤ n}`. -/
theorem diffSet_rat :
    diffSet ℚ = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ)} := by
  ext x
  rw [mem_diffSet_iff, pisotFieldSet_rat]
  constructor
  · rintro ⟨_, ⟨m, _, rfl⟩, _, ⟨n, _, rfl⟩, hlt, rfl⟩
    have hnm : n < m := by exact_mod_cast hlt
    refine ⟨m - n, by omega, ?_⟩
    push_cast [hnm.le]
    ring
  · rintro ⟨n, hn, rfl⟩
    refine ⟨((n + 2 : ℕ) : ℝ), ⟨n + 2, by omega, rfl⟩, ((2 : ℕ) : ℝ), ⟨2, le_rfl, rfl⟩,
      by exact_mod_cast (by omega : 2 < n + 2), ?_⟩
    push_cast
    ring

/-- For `K = ℚ`, `smallConjSet ℚ` equals `{n : ℝ | ∃ n : ℕ, 1 ≤ n}`. -/
theorem smallConjSet_rat :
    smallConjSet ℚ = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (n : ℝ)} := by
  ext x
  rw [mem_smallConjSet_iff]
  constructor
  · rintro ⟨hpos, a, rfl, -⟩
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp a.isIntegral_coe
    have hmq : ((m : ℤ) : ℚ) = (a : ℚ) := hm
    have hm_pos : (0 : ℤ) < m := by
      have h1 : (0 : ℝ) < (m : ℝ) := by simpa [← hmq] using hpos
      exact_mod_cast h1
    refine ⟨m.toNat, by omega, ?_⟩
    have ha_eq : algebraMap ℚ ℝ (a : ℚ) = ((m : ℤ) : ℝ) := by
      rw [← hmq]
      simp
    rw [ha_eq, ← Int.toNat_of_nonneg hm_pos.le]
    norm_cast
  · rintro ⟨n, hn, rfl⟩
    let a : 𝓞 ℚ := ⟨(n : ℚ), (isIntegral_natCast n : IsIntegral ℤ (n : ℚ))⟩
    have ha : algebraMap ℚ ℝ (a : ℚ) = (n : ℝ) := by
      change ((n : ℚ) : ℝ) = (n : ℝ)
      norm_cast
    refine ⟨by positivity, a, ha, fun σ hne ↦ ?_⟩
    exfalso
    apply hne
    exact Subsingleton.elim σ (identityEmbedding ℚ)

end RationalFieldCase

section RootOfUnityTraceConjugates

private lemma isIntegral_rat_of_mem_cyclotomic {n : ℕ} {y : ℂ}
    (hy : y ∈ Complex.cyclotomicIntermediateField n) : IsIntegral ℚ y := by
  have _ : IsCyclotomicExtension {n} ℚ (Complex.cyclotomicIntermediateField n) :=
    Complex.isCyclotomicExtension_cyclotomicIntermediateField n
  have _ : FiniteDimensional ℚ (Complex.cyclotomicIntermediateField n) :=
    IsCyclotomicExtension.finiteDimensional {n} ℚ _
  have h : IsIntegral ℚ (⟨y, hy⟩ : Complex.cyclotomicIntermediateField n) :=
    Algebra.IsIntegral.isIntegral _
  exact IsIntegral.map (Complex.cyclotomicIntermediateField n).val h

private lemma rootSet_minpoly_eq_cyclotomicGalOrbit {n : ℕ} (hn : n ≠ 0) {y : ℂ}
    (hy : y ∈ Complex.cyclotomicIntermediateField n) :
    (minpoly ℚ y).rootSet ℂ = ↑(Complex.cyclotomicGalOrbit n y) := by
  have hy_int : IsIntegral ℚ y := isIntegral_rat_of_mem_cyclotomic hy
  ext γ
  rw [Finset.mem_coe, Complex.mem_cyclotomicGalOrbit_iff_minpoly_eq hn hy,
    mem_rootSet_of_ne (minpoly.ne_zero hy_int)]
  refine ⟨fun hγ ↦ ?_, fun ⟨_, hmp⟩ ↦ ?_⟩
  · have hmp : minpoly ℚ γ = minpoly ℚ y :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hy_int) hγ
        (minpoly.monic hy_int)).symm
    exact ⟨Complex.mem_cyclotomicIntermediateField_of_minpoly_eq hy hmp, hmp⟩
  · rw [← hmp]
    exact minpoly.aeval ℚ γ

private lemma cyclotomicCos_mem_cyclotomicGalOrbit {n k : ℕ} (hn : n ≠ 0)
    (hcop : Nat.Coprime k n) :
    (Complex.cyclotomicCos n k : ℂ) ∈
      Complex.cyclotomicGalOrbit n (Complex.cyclotomicCos n 1 : ℂ) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot (ζ ^ k) n :=
    (Complex.isPrimitiveRoot_exp n hn).pow_of_coprime k hcop
  have hζk : ζ ^ k ∈ Complex.cyclotomicGalOrbit n ζ :=
    (Complex.mem_cyclotomicGalOrbit_zeta_iff hn).mpr hprim
  have hmem : (ζ ^ k + (ζ ^ k)⁻¹) / 2 ∈
      Complex.cyclotomicGalOrbit n (Complex.cyclotomicCos n 1 : ℂ) := by
    rw [← Complex.image_cos_cyclotomicGalOrbit_zeta hn]
    exact Finset.mem_image_of_mem _ hζk
  have hcos : (Complex.cyclotomicCos n k : ℂ) = (ζ ^ k + (ζ ^ k)⁻¹) / 2 := by
    simpa [ζ, zpow_neg, zpow_natCast] using Complex.ofReal_cyclotomicCos hn (k : ℤ)
  rwa [hcos]

private lemma minpoly_rat_cyclotomicCos_eq {n k : ℕ} (hn : n ≠ 0) (hcop : Nat.Coprime k n) :
    minpoly ℚ (Complex.cyclotomicCos n k : ℂ) = minpoly ℚ (Complex.cyclotomicCos n 1 : ℂ) :=
  ((Complex.mem_cyclotomicGalOrbit_iff_minpoly_eq hn
    (Complex.cyclotomicCos_mem_cyclotomicIntermediateField hn 1)).mp
    (cyclotomicCos_mem_cyclotomicGalOrbit hn hcop)).2

private lemma ofReal_eq_two_mul_cyclotomicCos {u : ℝ} {n k : ℕ}
    (hu_eq : u = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) :
    (u : ℂ) = 2 * (Complex.cyclotomicCos n k : ℂ) := by
  have hcos : Real.cos (2 * (k : ℝ) * Real.pi / n) = Complex.cyclotomicCos n k := by
    rw [Complex.cyclotomicCos_def]
    congr 1
    push_cast
    ring
  rw [hu_eq, hcos]
  push_cast
  ring

/-- For any root-of-unity trace number `u = 2 * cos (2πk / n)` (`n ≥ 4`, `1 ≤ k ≤ n - 1`,
`gcd k n = 1`), the minimal polynomial over `ℚ` has degree `φ(n) / 2` and `2 * deg(u) = φ(n)`. -/
theorem IsRootOfUnityTrace.natDegree_minpoly {u : ℝ} {n k : ℕ}
    (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hcop : Nat.Coprime k n)
    (hu_pos : 0 < u) (hu_eq : u = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) :
    (minpoly ℚ u).natDegree = n.totient / 2 ∧
      2 * (minpoly ℚ u).natDegree = n.totient := by
  have _ : IsRootOfUnityTrace u := ⟨hu_pos, n, k, hn, hk1, hkn, hcop, hu_eq⟩
  have hn0 : n ≠ 0 := by omega
  set c : ℂ := (Complex.cyclotomicCos n 1 : ℂ)
  set ck : ℂ := (Complex.cyclotomicCos n k : ℂ)
  have hc_mem : c ∈ Complex.cyclotomicIntermediateField n :=
    Complex.cyclotomicCos_mem_cyclotomicIntermediateField hn0 1
  have hck_mem : ck ∈ Complex.cyclotomicIntermediateField n :=
    Complex.cyclotomicCos_mem_cyclotomicIntermediateField hn0 (k : ℤ)
  have hc_int : IsIntegral ℚ c := isIntegral_rat_of_mem_cyclotomic hc_mem
  have hck_int : IsIntegral ℚ ck := isIntegral_rat_of_mem_cyclotomic hck_mem
  have huC : (u : ℂ) = ck * algebraMap ℚ ℂ 2 := by
    rw [ofReal_eq_two_mul_cyclotomicCos hu_eq]
    norm_num
    ring
  have hadj : ℚ⟮(u : ℂ)⟯ = ℚ⟮ck⟯ := by
    rw [huC]
    exact IntermediateField.adjoin_simple_mul_algebraMap ck 2 two_ne_zero
  have hu_int : IsIntegral ℚ (u : ℂ) := by
    rw [huC]
    exact hck_int.mul isIntegral_algebraMap
  have hdeg_eq : (minpoly ℚ u).natDegree = (minpoly ℚ c).natDegree := by
    calc (minpoly ℚ u).natDegree
        = (minpoly ℚ (u : ℂ)).natDegree := by rw [minpoly_rat_ofReal]
      _ = Module.finrank ℚ ℚ⟮(u : ℂ)⟯ := (IntermediateField.adjoin.finrank hu_int).symm
      _ = Module.finrank ℚ ℚ⟮ck⟯ := by rw [hadj]
      _ = (minpoly ℚ ck).natDegree := IntermediateField.adjoin.finrank hck_int
      _ = (minpoly ℚ c).natDegree := by rw [minpoly_rat_cyclotomicCos_eq hn0 hcop]
  have hcard : (minpoly ℚ c).natDegree = (Complex.cyclotomicGalOrbit n c).card := by
    have hroots := Polynomial.card_rootSet_eq_natDegree (K := ℂ)
      ((minpoly.irreducible hc_int).separable) (IsAlgClosed.splits _)
    have hcard_eq : Fintype.card ((minpoly ℚ c).rootSet ℂ) =
        Fintype.card (Complex.cyclotomicGalOrbit n c) :=
      Fintype.card_congr <| Equiv.subtypeEquivRight fun γ ↦ by
        rw [rootSet_minpoly_eq_cyclotomicGalOrbit hn0 hc_mem, Finset.mem_coe]
    rw [← hroots, hcard_eq, Fintype.card_coe]
  have htwo : 2 * (minpoly ℚ u).natDegree = n.totient := by
    rw [hdeg_eq, hcard]
    exact Complex.two_mul_card_cyclotomicGalOrbit_cos (by omega : 3 ≤ n)
  exact ⟨by omega, htwo⟩

/-- For any root-of-unity trace number `u = 2 * cos (2πk / n)` (`n ≥ 4`, `1 ≤ k ≤ n - 1`,
`gcd k n = 1`), the complex conjugates of `u` are precisely the numbers `2 * cos (2πl / n)` in
`(-2, 2)` for `1 ≤ l ≤ n / 2` with `gcd l n = 1`. -/
theorem IsRootOfUnityTrace.rootSet_minpoly_eq {u : ℝ} {n k : ℕ}
    (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hcop : Nat.Coprime k n)
    (hu_pos : 0 < u) (hu_eq : u = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n)) :
    (minpoly ℚ u).rootSet ℂ =
      ↑(((Finset.Icc 1 (n / 2)).filter (·.Coprime n)).image
        (fun l : ℕ ↦ ((2 * Real.cos (2 * (l : ℝ) * Real.pi / n) : ℝ) : ℂ))) ∧
      ∀ l ∈ (Finset.Icc 1 (n / 2)).filter (·.Coprime n),
        2 * Real.cos (2 * (l : ℝ) * Real.pi / n) ∈ Set.Ioo (-2 : ℝ) 2 := by
  have _ : IsRootOfUnityTrace u := ⟨hu_pos, n, k, hn, hk1, hkn, hcop, hu_eq⟩
  have hn0 : n ≠ 0 := by omega
  set c : ℂ := (Complex.cyclotomicCos n 1 : ℂ)
  set ck : ℂ := (Complex.cyclotomicCos n k : ℂ)
  have hc_mem : c ∈ Complex.cyclotomicIntermediateField n :=
    Complex.cyclotomicCos_mem_cyclotomicIntermediateField hn0 1
  have hck_mem : ck ∈ Complex.cyclotomicIntermediateField n :=
    Complex.cyclotomicCos_mem_cyclotomicIntermediateField hn0 (k : ℤ)
  have hc_int : IsIntegral ℚ c := isIntegral_rat_of_mem_cyclotomic hc_mem
  have hck_int : IsIntegral ℚ ck := isIntegral_rat_of_mem_cyclotomic hck_mem
  have huC : (u : ℂ) = 2 * ck := ofReal_eq_two_mul_cyclotomicCos hu_eq
  have hu_int : IsIntegral ℚ (u : ℂ) := by
    rw [huC]
    exact (isIntegral_algebraMap (x := (2 : ℚ))).mul hck_int
  have hmp_ck : minpoly ℚ ck = minpoly ℚ c := minpoly_rat_cyclotomicCos_eq hn0 hcop
  have hdvd1 : minpoly ℚ (u : ℂ) ∣ (minpoly ℚ c).comp (C (2⁻¹ : ℚ) * X) := by
    refine minpoly.dvd ℚ (u : ℂ) ?_
    rw [aeval_comp, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_inv, Rat.cast_ofNat, huC,
      show (2⁻¹ : ℂ) * (2 * ck) = ck by ring, ← hmp_ck, minpoly.aeval]
  have hdvd2 : minpoly ℚ c ∣ (minpoly ℚ (u : ℂ)).comp (C (2 : ℚ) * X) := by
    rw [← hmp_ck]
    refine minpoly.dvd ℚ ck ?_
    rw [aeval_comp, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_ofNat, ← huC, minpoly.aeval]
  have hroot_iff : ∀ γ : ℂ,
      γ ∈ (minpoly ℚ u).rootSet ℂ ↔ γ / 2 ∈ Complex.cyclotomicGalOrbit n c := by
    intro γ
    rw [← minpoly_rat_ofReal, ← Finset.mem_coe,
      ← rootSet_minpoly_eq_cyclotomicGalOrbit hn0 hc_mem,
      mem_rootSet_of_ne (minpoly.ne_zero hu_int), mem_rootSet_of_ne (minpoly.ne_zero hc_int)]
    refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
    · have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd1 hγ
      rwa [aeval_comp, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_inv, Rat.cast_ofNat,
        inv_mul_eq_div] at h0
    · have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd2 hγ
      rwa [aeval_comp, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero] at h0
  refine ⟨?_, ?_⟩
  · ext γ
    rw [hroot_iff, ← Complex.image_cos_cyclotomicGalOrbit_zeta hn0,
      Complex.cyclotomicGalOrbit_zeta_eq_image_coprime hn0]
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨w, ⟨a, ⟨⟨ha1, han⟩, ha_cop⟩, rfl⟩, hwg⟩
      have ha_lt : a < n := lt_of_le_of_ne han fun heq ↦ by
        have h1 : n = 1 := by simpa [heq, Nat.Coprime] using ha_cop
        omega
      have hw_cos : ((Complex.exp (2 * Real.pi * Complex.I / n) ^ a +
          (Complex.exp (2 * Real.pi * Complex.I / n) ^ a)⁻¹) / 2) =
          (Complex.cyclotomicCos n a : ℂ) := by
        simpa [zpow_neg, zpow_natCast] using (Complex.ofReal_cyclotomicCos hn0 (a : ℤ)).symm
      have hcos_a : Complex.cyclotomicCos n a = Real.cos (2 * (a : ℝ) * Real.pi / n) := by
        rw [Complex.cyclotomicCos_def]
        congr 1
        push_cast
        ring
      have hγ_a : γ = ((2 * Real.cos (2 * (a : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
        have hdiv : γ / 2 = (Complex.cyclotomicCos n a : ℂ) := hwg.symm.trans hw_cos
        calc γ = 2 * (γ / 2) := by ring
          _ = 2 * (Complex.cyclotomicCos n a : ℂ) := by rw [hdiv]
          _ = ((2 * Real.cos (2 * (a : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
              rw [hcos_a]
              push_cast
              ring
      by_cases hale : a ≤ n / 2
      · exact ⟨a, ⟨⟨ha1, hale⟩, ha_cop⟩, hγ_a.symm⟩
      · refine ⟨n - a, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · refine (Nat.coprime_sub_self_right (Nat.sub_le n a)).mp ?_
          rw [Nat.sub_sub_self han]
          exact ((Nat.coprime_sub_self_right han).mpr ha_cop).symm
        · rw [hγ_a]
          congr 2
          have harg : 2 * ((n - a : ℕ) : ℝ) * Real.pi / n =
              2 * Real.pi - 2 * (a : ℝ) * Real.pi / n := by
            have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
            rw [Nat.cast_sub han]
            field_simp [hnR]
          rw [harg, Real.cos_two_pi_sub]
    · rintro ⟨l, ⟨⟨hl1, hl_half⟩, hl_cop⟩, rfl⟩
      refine ⟨Complex.exp (2 * Real.pi * Complex.I / n) ^ l,
        ⟨l, ⟨⟨hl1, by omega⟩, hl_cop⟩, rfl⟩, ?_⟩
      have hw_cos : ((Complex.exp (2 * Real.pi * Complex.I / n) ^ l +
          (Complex.exp (2 * Real.pi * Complex.I / n) ^ l)⁻¹) / 2) =
          (Complex.cyclotomicCos n l : ℂ) := by
        simpa [zpow_neg, zpow_natCast] using (Complex.ofReal_cyclotomicCos hn0 (l : ℤ)).symm
      have hcos_l : Complex.cyclotomicCos n l = Real.cos (2 * (l : ℝ) * Real.pi / n) := by
        rw [Complex.cyclotomicCos_def]
        congr 1
        push_cast
        ring
      rw [hw_cos, hcos_l]
      push_cast
      ring
  · intro l hl
    have hl_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
    have hl_cop : l.Coprime n := (Finset.mem_filter.mp hl).2
    have h2l_lt : 2 * l < n := by
      by_contra hge
      have h2l_eq : 2 * l = n := by omega
      have hdvd : l ∣ n := ⟨2, by omega⟩
      have hl1 : l = 1 := Nat.dvd_one.mp (hl_cop ▸ Nat.dvd_gcd dvd_rfl hdvd)
      omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have harg_pos : 0 < 2 * (l : ℝ) * Real.pi / n := by
      have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl_icc.1
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      positivity
    have harg_lt : 2 * (l : ℝ) * Real.pi / n < Real.pi := by
      rw [div_lt_iff₀ hn_pos]
      have h2l_real : (2 : ℝ) * l < n := by exact_mod_cast h2l_lt
      nlinarith [Real.pi_pos]
    have hcos_gt : -1 < Real.cos (2 * (l : ℝ) * Real.pi / n) := by
      simpa [Real.cos_pi] using
        Real.cos_lt_cos_of_nonneg_of_le_pi harg_pos.le le_rfl harg_lt
    have hcos_lt : Real.cos (2 * (l : ℝ) * Real.pi / n) < 1 := by
      simpa [Real.cos_zero] using
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl harg_lt.le harg_pos
    exact ⟨by linarith, by linarith⟩

end RootOfUnityTraceConjugates

section BoundedDegreeFiniteness

/-- There are only finitely many monic integer polynomials of degree at most `d` whose complex
roots all have modulus at most `B`. -/
theorem finite_monic_int_poly_root_norm_le (d : ℕ) (B : ℝ) :
    {p : ℤ[X] | p.Monic ∧ p.natDegree ≤ d ∧ ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ B}.Finite := by
  let S : Set ℤ[X] :=
    {p : ℤ[X] | p.Monic ∧ p.natDegree ≤ d ∧ ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ B}
  let C₀ : ℝ := max B 1 ^ d * (d.choose (d / 2) : ℝ)
  let M : ℤ := ⌈C₀⌉
  have hM_bound : ∀ p ∈ S, ∀ i : Fin (d + 1), p.coeff i ∈ Set.Icc (-M) M := by
    rintro p ⟨hmon, hdeg, hroot⟩ i
    have hroots : ∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, ‖z‖ ≤ B := by
      intro z hz
      have hne : p.map (Int.castRingHom ℂ) ≠ 0 := (hmon.map (Int.castRingHom ℂ)).ne_zero
      rw [mem_roots hne, IsRoot, eval_map] at hz
      exact hroot z (by simpa [aeval_def] using hz)
    have hcoeff := coeff_bdd_of_roots_le (Int.castRingHom ℂ) hmon
      (IsAlgClosed.splits _) hdeg hroots i
    have hcoeff_int : |(p.coeff i : ℝ)| ≤ (M : ℝ) := by
      have hnorm : ‖(p.map (Int.castRingHom ℂ)).coeff i‖ = |(p.coeff i : ℝ)| := by
        rw [coeff_map, eq_intCast, Complex.norm_intCast]
      rw [hnorm] at hcoeff
      exact hcoeff.trans (Int.le_ceil C₀)
    have hcoeff_Z : |p.coeff i| ≤ M := by exact_mod_cast hcoeff_int
    exact abs_le.mp hcoeff_Z
  have _ : Finite (Set.Icc (-M) M) := (Set.finite_Icc (-M) M).to_subtype
  let f : S → (Fin (d + 1) → Set.Icc (-M) M) :=
    fun p i ↦ ⟨p.1.coeff i, hM_bound p.1 p.2 i⟩
  have hf : Function.Injective f := by
    intro p q hpq
    ext1
    ext k
    by_cases hk : k < d + 1
    · exact congrArg Subtype.val (congrFun hpq ⟨k, hk⟩)
    · have hp_deg : p.1.natDegree < k := lt_of_le_of_lt p.2.2.1 (by omega)
      have hq_deg : q.1.natDegree < k := lt_of_le_of_lt q.2.2.1 (by omega)
      rw [coeff_eq_zero_of_natDegree_lt hp_deg, coeff_eq_zero_of_natDegree_lt hq_deg]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- For every degree bound `d : ℕ` and upper bound `B : ℝ`, there are only finitely many Pisot
numbers of degree at most `d` in `(-∞, B]`. -/
theorem finite_isPisot_natDegree_le_Iic (d : ℕ) (B : ℝ) :
    {θ : ℝ | TauCeti.IsPisot θ ∧ (minpoly ℚ θ).natDegree ≤ d ∧ θ ≤ B}.Finite := by
  let P : Set ℤ[X] :=
    {p : ℤ[X] | p.Monic ∧ p.natDegree ≤ d ∧ ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ max B 1}
  have hP : P.Finite := finite_monic_int_poly_root_norm_le d (max B 1)
  refine (hP.biUnion fun p _ ↦ (p.aroots ℝ).toFinset.finite_toSet).subset ?_
  rintro θ ⟨hθ, hdeg, hle⟩
  have hpmon : (minpoly ℤ θ).Monic := minpoly.monic hθ.isIntegral
  have hpdeg : (minpoly ℤ θ).natDegree ≤ d := by
    rwa [← hθ.isIntegral.natDegree_minpoly_rat_eq]
  have hproots : ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → ‖z‖ ≤ max B 1 := by
    intro z hz
    have hz_set : z ∈ (minpoly ℚ θ).rootSet ℂ := by
      rw [hθ.isIntegral.rootSet_minpoly_rat_eq, mem_rootSet_of_ne hpmon.ne_zero]
      exact hz
    rcases eq_or_ne z (θ : ℂ) with rfl | hne
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hθ.one_lt)]
      exact hle.trans (le_max_left B 1)
    · exact ((TauCeti.isPisot_iff_rootSet_minpoly_rat.mp hθ).2.2 z hz_set hne).le.trans
        (le_max_right B 1)
  refine Set.mem_biUnion ⟨hpmon, hpdeg, hproots⟩ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_aroots]
  exact ⟨hpmon.ne_zero, minpoly.aeval ℤ θ⟩

/-- For every degree `d : ℕ` and upper bound `B : ℝ`, there are only finitely many Pisot
numbers of degree `d` in `(-∞, B]`. -/
theorem finite_isPisot_natDegree_eq_Iic (d : ℕ) (B : ℝ) :
    {θ : ℝ | TauCeti.IsPisot θ ∧ (minpoly ℚ θ).natDegree = d ∧ θ ≤ B}.Finite :=
  (finite_isPisot_natDegree_le_Iic d B).subset fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.le, h3⟩

end BoundedDegreeFiniteness

end BasicProperties

end

end Papers.arxiv_2402_06182
