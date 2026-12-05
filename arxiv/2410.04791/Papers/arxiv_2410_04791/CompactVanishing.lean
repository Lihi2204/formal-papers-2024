module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.BottChernPositivity
public import Papers.arxiv_2410_04791.CompactManifold

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.DeRham.Wedge
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.LinearAlgebra.Orientation.Basis

/-!
# Pointwise Positivity and Vanishing of Exact Positive $(p,p)$-Forms

Formalization under standard Lean axioms of the pointwise Hermitian-symplectic positivity bounds,
unitary basis decomposition, and the compact vanishing lemma for `d`-exact strongly nonnegative
`(p,p)`-forms from Kexiang Cao and Fangyang Zheng, *Streets-Tian Conjecture on Lie algebras with
codimension $2$ abelian ideals* (`arXiv:2410.04791v1`).

## Main declarations

- `Papers.arxiv_2410_04791.gradedEvenForm_hermitianSymplectic_le`: pointwise positivity
  comparison `0 ≤ Φ ∧ σ^k ≤ Φ ∧ (α + σ + ᾱ)^k` in top degree.
- `Papers.arxiv_2410_04791.pointwise_hermitianSymplectic_wedge_pos`: strict pointwise positivity
  of the top-degree real part of `Φ ∧ (α + σ + ᾱ)^{n - p}` for any nonzero strongly nonnegative
  `(p,p)`-form `Φ` on a finite-dimensional complex vector space.
- `Papers.arxiv_2410_04791.IsComplexExact`, `Papers.arxiv_2410_04791.isComplexExact_zero`,
  `Papers.arxiv_2410_04791.isComplexExact_succ`,
  `Papers.arxiv_2410_04791.isComplexExact_of_mextDeriv`: exactness of smooth complex-valued
  differential forms.
- `Papers.arxiv_2410_04791.eq_zero_of_isStrongNonnegPPForm_of_isComplexExact`,
  `Papers.arxiv_2410_04791.eq_zero_of_isHermitianSymplecticManifold_of_exact`:
  every `d`-exact strongly nonnegative `(p,p)`-form on a compact Hermitian-symplectic manifold
  vanishes identically.

## Source correspondence

From `main.tex` (`arXiv:2410.04791v1`):
- Section 2, Lemma 2 (`\label{lemma1b}`, lines 253–263):
  `gradedEvenForm_hermitianSymplectic_le`, `pointwise_hermitianSymplectic_wedge_pos`,
  `eq_zero_of_isStrongNonnegPPForm_of_isComplexExact`, and
  `eq_zero_of_isHermitianSymplecticManifold_of_exact`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousAlternatingMap FiberBundle Module Set TauCeti
open scoped ContDiff ComplexConjugate InnerProductSpace Manifold RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold

namespace Papers.arxiv_2410_04791

/-! ### Part 1: Pointwise Positivity Algebra for $(p,p)$-Forms -/

section PointwiseAlgebra

private lemma conjForm_castForm {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {k l : ℕ} (h : k = l) (φ : V [⋀^Fin k]→L[ℝ] ℂ) :
    conjForm (castForm h φ) = castForm h (conjForm φ) := by ext; rfl

private lemma conjForm_strongPPAtom {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {p : ℕ} (ψ : V [⋀^Fin p]→L[ℝ] ℂ) :
    conjForm (strongPPAtom ψ) = strongPPAtom ψ := by
  rw [strongPPAtom_def, conjForm_smul, conjForm_castForm, conjForm_wedgeC, conjForm_conjForm]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, castForm_apply]
  rw [wedgeC_comm (conjForm ψ) ψ]
  have hcast : ((v ∘ Fin.cast (two_mul p).symm) ∘ Fin.cast (Nat.add_comm p p)) =
      v ∘ Fin.cast (two_mul p).symm := by ext; rfl
  rw [hcast, smul_eq_mul, smul_eq_mul, ← mul_assoc]; congr 1
  rw [Complex.star_def, map_pow, Complex.conj_I, show p * p = p ^ 2 by ring, ← mul_pow]; simp

private lemma im_eq_zero_of_isStrongNonnegPPForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {J : V →L[ℝ] V} {p : ℕ} {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hφ : IsStrongNonnegPPForm J p φ) (v : Fin (2 * p) → V) : (φ v).im = 0 := by
  rcases hφ with ⟨m, c, ψ, -, -, rfl⟩
  have hconj : conjForm (∑ j : Fin m, c j • strongPPAtom (ψ j)) =
      ∑ j : Fin m, c j • strongPPAtom (ψ j) := by
    rw [conjForm_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [conjForm_real_smul, conjForm_strongPPAtom]
  exact Complex.conj_eq_iff_im.mp (congrArg (fun η : V [⋀^Fin (2 * p)]→L[ℝ] ℂ ↦ η v) hconj)

private lemma alternatingDerivation_castForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (J : V →L[ℝ] V) {k l : ℕ} (h : k = l) (ζ : V [⋀^Fin k]→L[ℝ] ℂ) :
    J.alternatingDerivation (castForm h ζ) = castForm h (J.alternatingDerivation ζ) := by
  subst h; rfl

private lemma curryLeft_alternatingDerivation {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (J : V →L[ℝ] V) {q : ℕ} (ψ : V [⋀^Fin (q + 1)]→L[ℝ] ℂ) (u : V) :
    curryLeftTopological (J.alternatingDerivation ψ) u =
      J.alternatingDerivation (curryLeftTopological ψ u) + curryLeftTopological ψ (J u) := by
  ext w
  simp only [curryLeftTopological_apply_apply, ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.add_apply, Fin.sum_univ_succ, Matrix.vecCons, Fin.update_cons_zero,
    Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update]
  exact add_comm _ _

private lemma apply_interleaveJ_eq_zero_of_alternatingDerivation_eq {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] {J : V →L[ℝ] V} (hJ : ∀ w, J (J w) = -w) :
    ∀ {n : ℕ} {ζ : V [⋀^Fin (2 * n)]→L[ℝ] ℂ} {c : ℂ},
      c ≠ 0 → J.alternatingDerivation ζ = c • ζ → ∀ v : Fin n → V, ζ (interleaveJ J v) = 0
  | 0, ζ, c, hc, hζ, v => by
    have h0 : (J.alternatingDerivation ζ) (interleaveJ J v) = 0 := by
      simp [ContinuousLinearMap.alternatingDerivation_apply]
    rw [hζ, ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc
  | m + 1, ζ, c, hc, hζ, v => by
    let u := v 0
    let v' := Fin.tail v
    let ζ₀ : V [⋀^Fin (2 * m + 1 + 1)]→L[ℝ] ℂ := castForm (by omega) ζ
    have hζ₀ : J.alternatingDerivation ζ₀ = c • ζ₀ := by
      rw [alternatingDerivation_castForm, hζ, castForm_smul]
    let ζ₁ := curryLeftTopological ζ₀ u
    let ζ₂ := curryLeftTopological ζ₁ (J u)
    have hsmul1 : curryLeftTopological (c • ζ₀) u = c • ζ₁ := by
      ext w; simp [ζ₁, curryLeftTopological_apply_apply]
    have hsmul2 : curryLeftTopological (c • ζ₁) (J u) = c • ζ₂ := by
      ext w; simp [ζ₂, curryLeftTopological_apply_apply]
    have hadd_curry (A B : V [⋀^Fin (2 * m + 1)]→L[ℝ] ℂ) :
        curryLeftTopological (A + B) (J u) =
          curryLeftTopological A (J u) + curryLeftTopological B (J u) := by
      ext z; simp [curryLeftTopological_apply_apply]
    have hd1 : c • ζ₁ = J.alternatingDerivation ζ₁ + curryLeftTopological ζ₀ (J u) := by
      rw [← hsmul1, ← hζ₀, curryLeft_alternatingDerivation]
    have hd2 : J.alternatingDerivation ζ₂ = c • ζ₂ := by
      have hstep := congrArg (fun η ↦ curryLeftTopological η (J u)) hd1
      rw [hsmul2, hadd_curry, curryLeft_alternatingDerivation J ζ₁ (J u),
        curryLeftTopological_curryLeftTopological, add_zero, hJ u,
        map_neg (curryLeftTopological ζ₁) u,
        curryLeftTopological_curryLeftTopological, neg_zero, add_zero] at hstep
      exact hstep.symm
    have hih := apply_interleaveJ_eq_zero_of_alternatingDerivation_eq hJ hc hd2 v'
    have heval : ζ (interleaveJ J v) = ζ₂ (interleaveJ J v') := by
      simp only [ζ₂, ζ₁, ζ₀, curryLeftTopological_apply_apply, castForm_apply]
      congr 1; ext ⟨idx, hidx⟩
      rcases idx with _ | (_ | idx)
      · simp [u, interleaveJ_apply]
      · simp [u, interleaveJ_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
      · simp only [Function.comp_apply, Fin.cast_mk, Matrix.vecCons]
        rw [show (⟨idx + 1 + 1, _⟩ : Fin (2 * m + 1 + 1)) =
          ((⟨idx, by omega⟩ : Fin (2 * m)).succ).succ from Fin.ext (by simp),
          Fin.cons_succ, Fin.cons_succ]
        simp only [v', interleaveJ_apply, Fin.tail_def, Fin.val_succ,
          show (idx + 1 + 1) % 2 = idx % 2 by omega]
        split_ifs
        · apply congrArg v; ext; simp; omega
        · apply congrArg (fun r ↦ J (v r)); ext; simp; omega
    rw [heval, hih]

private lemma isOfType_apply_interleaveJ_eq_zero_of_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {J : V →L[ℝ] V} (hJ : ∀ w, J (J w) = -w) {n P Q : ℕ}
    {ζ : V [⋀^Fin (2 * n)]→L[ℝ] ℂ} (hζ : ζ.IsOfType J P Q) (hne : P ≠ Q) (v : Fin n → V) :
    ζ (interleaveJ J v) = 0 := by
  have hc : ((P : ℂ) - Q) * Complex.I ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hne)) Complex.I_ne_zero
  exact apply_interleaveJ_eq_zero_of_alternatingDerivation_eq hJ hc hζ.alternatingDerivation_eq v

private def IsHomogOfType {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (J : V →L[ℝ] V) (d P Q : ℕ) (g : GradedEvenForm V) : Prop :=
  (g.coeff d).IsOfType J P Q ∧ ∀ q, q ≠ d → g.coeff q = 0

private lemma isHomogOfType_single {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {J : V →L[ℝ] V} {d P Q : ℕ} {η : V [⋀^Fin (2 * d)]→L[ℝ] ℂ} (hη : η.IsOfType J P Q) :
    IsHomogOfType J d P Q (GradedEvenForm.single d η) :=
  ⟨by simpa using hη, fun _ hq ↦ GradedEvenForm.single_coeff_of_ne hq.symm η⟩

private lemma IsHomogOfType.eq_single {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {J : V →L[ℝ] V} {d P Q : ℕ} {g : GradedEvenForm V}
    (hg : IsHomogOfType J d P Q g) : g = GradedEvenForm.single d (g.coeff d) := by
  ext q : 1
  by_cases h : d = q
  · subst h; simp
  · rw [GradedEvenForm.single_coeff_of_ne h, hg.2 q (Ne.symm h)]

private lemma IsHomogOfType.mul {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {J : V →L[ℝ] V} {d₁ P₁ Q₁ d₂ P₂ Q₂ : ℕ} {g₁ g₂ : GradedEvenForm V}
    (hg₁ : IsHomogOfType J d₁ P₁ Q₁ g₁) (hg₂ : IsHomogOfType J d₂ P₂ Q₂ g₂) :
    IsHomogOfType J (d₁ + d₂) (P₁ + P₂) (Q₁ + Q₂) (g₁ * g₂) := by
  rw [hg₁.eq_single, hg₂.eq_single, GradedEvenForm.single_mul_single]
  exact isHomogOfType_single ((isOfType_castForm_iff _ _).mpr (isOfType_wedgeC hg₁.1 hg₂.1))

private lemma IsHomogOfType.pow {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {J : V →L[ℝ] V} {d P Q : ℕ} {g : GradedEvenForm V} (hg : IsHomogOfType J d P Q g) :
    ∀ t : ℕ, IsHomogOfType J (t * d) (t * P) (t * Q) (g ^ t)
  | 0 => by simp only [pow_zero, Nat.zero_mul]; exact isHomogOfType_single (isOfType_zero_zero _ _)
  | t + 1 => by
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]; exact (hg.pow t).mul hg

private lemma IsHomogOfType.mul_natCast {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {J : V →L[ℝ] V} {d P Q : ℕ} {g : GradedEvenForm V}
    (hg : IsHomogOfType J d P Q g) (m : ℕ) :
    IsHomogOfType J d P Q (g * (m : GradedEvenForm V)) := by
  have heq : g * (m : GradedEvenForm V) = (m : ℂ) • g := by
    rw [← map_natCast (algebraMap ℂ (GradedEvenForm V)) m, mul_comm, Algebra.smul_def]
  rw [heq]; exact ⟨hg.1.smul (m : ℂ), fun q hq ↦ by simp [hg.2 q hq]⟩

private lemma gradedEvenForm_coeff_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {ι : Type*} (s : Finset ι) (f : ι → GradedEvenForm V) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma strongPPAtom_two_zero_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (α : V [⋀^Fin 2]→L[ℝ] ℂ) :
    strongPPAtom α = castForm (two_mul 2).symm (wedgeC α (conjForm α)) := by
  rw [strongPPAtom_def]
  have hI4 : Complex.I ^ (2 ^ 2) = 1 := by
    rw [show (2 : ℕ) ^ 2 = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  rw [hI4, one_smul]

/-- Pointwise Hermitian-symplectic positivity comparison: for a strongly nonnegative `(p,p)`-form
`φ`, a strongly nonnegative `(1,1)`-form `σℂ`, and a `(2,0)`-form `α`, the degree-`n` component of
`φ ∧ (α + σℂ + ᾱ)^k` dominates `φ ∧ σℂ^k ≥ 0` on every `J`-interleaved frame `interleaveJ J v`. -/
theorem gradedEvenForm_hermitianSymplectic_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {J : V →L[ℝ] V} (hJ : ∀ w, J (J w) = -w) {p k n : ℕ}
    (hpkn : p + k = n) {φ : V [⋀^Fin (2 * p)]→L[ℝ] ℂ} (hφ : IsStrongNonnegPPForm J p φ)
    {σℂ α : V [⋀^Fin 2]→L[ℝ] ℂ} (hσℂ : IsStrongNonnegPPForm J 1 σℂ) (hα : α.IsOfType J 2 0)
    (v : Fin n → V) :
    0 ≤ (((GradedEvenForm.single p φ * (GradedEvenForm.single 1 σℂ) ^ k).coeff n)
        (interleaveJ J v)).re ∧
      (((GradedEvenForm.single p φ * (GradedEvenForm.single 1 σℂ) ^ k).coeff n)
        (interleaveJ J v)).re ≤
      (((GradedEvenForm.single p φ *
        (GradedEvenForm.single 1 (α + σℂ + conjForm α)) ^ k).coeff n)
        (interleaveJ J v)).re := by
  let F := GradedEvenForm.single p φ
  let W := GradedEvenForm.single 1 σℂ
  let A := GradedEvenForm.single 1 α
  let B := GradedEvenForm.single 1 (conjForm α)
  have hF_mem : F ∈ strongNonnegEvenSubsemiring J :=
    (single_mem_strongNonnegEvenSubsemiring_iff J p φ).mpr hφ
  have hW_mem : W ∈ strongNonnegEvenSubsemiring J :=
    (single_mem_strongNonnegEvenSubsemiring_iff J 1 σℂ).mpr hσℂ
  have hAB_mem : A * B ∈ strongNonnegEvenSubsemiring J := by
    rw [GradedEvenForm.single_mul_single]
    change GradedEvenForm.single 2 (castForm (two_mul 2).symm (wedgeC α (conjForm α))) ∈ _
    rw [← strongPPAtom_two_zero_eq]
    exact (single_mem_strongNonnegEvenSubsemiring_iff J 2 _).mpr
      (isStrongNonnegPPForm_strongPPAtom hα)
  have hFW_mem : F * W ^ k ∈ strongNonnegEvenSubsemiring J :=
    mul_mem hF_mem (pow_mem hW_mem k)
  refine ⟨((((mem_strongNonnegEvenSubsemiring_iff J _).mp hFW_mem n).isWeaklyNonnegPPForm
    hJ).2 v).2, ?_⟩
  have hsplit_one : GradedEvenForm.single 1 (α + σℂ + conjForm α) = (A + B) + W := by
    rw [GradedEvenForm.single_add, GradedEvenForm.single_add]; abel
  rw [hsplit_one, add_pow (A + B) W k, Finset.sum_range_succ', pow_zero, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, mul_add, Finset.mul_sum,
    GradedEvenForm.add_coeff, ContinuousAlternatingMap.add_apply, Complex.add_re]
  suffices hsum_nonneg : 0 ≤ ((∑ m ∈ Finset.range k,
      (F * ((A + B) ^ (m + 1) * W ^ (k - (m + 1)) *
        (k.choose (m + 1) : GradedEvenForm V)))).coeff n (interleaveJ J v)).re by linarith
  rw [gradedEvenForm_coeff_sum, ContinuousAlternatingMap.sum_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun m hm ↦ ?_
  have hm1 : m + 1 ≤ k := Finset.mem_range.mp hm
  set t := m + 1
  have hterm_eq : F * ((A + B) ^ t * W ^ (k - t) * (k.choose t : GradedEvenForm V)) =
      ∑ r ∈ Finset.range (t + 1),
        (F * W ^ (k - t) * (A ^ r * B ^ (t - r))) *
          ((t.choose r * k.choose t : ℕ) : GradedEvenForm V) := by
    rw [add_pow A B t, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    push_cast; ring
  rw [hterm_eq, gradedEvenForm_coeff_sum, ContinuousAlternatingMap.sum_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun r hr ↦ ?_
  have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hbal : r = t - r
  · rw [show A ^ r * B ^ (t - r) = (A * B) ^ r by rw [← hbal, mul_pow]]
    have hmem : (F * W ^ (k - t) * (A * B) ^ r) *
        ((t.choose r * k.choose t : ℕ) : GradedEvenForm V) ∈ strongNonnegEvenSubsemiring J :=
      mul_mem (mul_mem (mul_mem hF_mem (pow_mem hW_mem (k - t))) (pow_mem hAB_mem r))
        (natCast_mem (strongNonnegEvenSubsemiring J) _)
    exact ((((mem_strongNonnegEvenSubsemiring_iff J _).mp hmem n).isWeaklyNonnegPPForm hJ).2 v).2
  · have hconj_α : (conjForm α).IsOfType J 0 2 := isOfType_conjForm (p := 2) (q := 0) hα
    have htot := (((isHomogOfType_single hφ.isOfType).mul
      ((isHomogOfType_single (d := 1) hσℂ.isOfType).pow (k - t))).mul
      (((isHomogOfType_single (d := 1) hα).pow r).mul
        ((isHomogOfType_single (d := 1) hconj_α).pow (t - r)))).mul_natCast
      (t.choose r * k.choose t)
    have hdeg_eq : p + (k - t) * 1 + (r * 1 + (t - r) * 1) = n := by omega
    rw [hdeg_eq] at htot
    have hPQ_ne : p + (k - t) * 1 + (r * 2 + (t - r) * 0) ≠
        p + (k - t) * 1 + (r * 0 + (t - r) * 2) := by omega
    rw [isOfType_apply_interleaveJ_eq_zero_of_ne hJ htot.1 hPQ_ne v, Complex.zero_re]

end PointwiseAlgebra

/-! ### Part 2: Unitary Basis Decomposition and Strict Pointwise Positivity -/

section UnitaryDecomposition

private structure HermTangent (Eℂ : Type*) where
  ofVec ::
  toVec : Eℂ

namespace HermTangent

section Instances

variable {Eℂ : Type*} [AddCommGroup Eℂ] [Module ℂ Eℂ]

private instance : Zero (HermTangent Eℂ) := ⟨⟨0⟩⟩
private instance : Add (HermTangent Eℂ) := ⟨fun a b ↦ ⟨a.toVec + b.toVec⟩⟩
private instance : Neg (HermTangent Eℂ) := ⟨fun a ↦ ⟨-a.toVec⟩⟩
private instance : Sub (HermTangent Eℂ) := ⟨fun a b ↦ ⟨a.toVec - b.toVec⟩⟩
private instance : SMul ℂ (HermTangent Eℂ) := ⟨fun c a ↦ ⟨c • a.toVec⟩⟩

private instance : AddCommGroup (HermTangent Eℂ) :=
  { add_assoc := fun a b c ↦ congrArg ofVec (add_assoc a.toVec b.toVec c.toVec)
    zero_add := fun a ↦ congrArg ofVec (zero_add a.toVec)
    add_zero := fun a ↦ congrArg ofVec (add_zero a.toVec)
    nsmul := nsmulRec, zsmul := zsmulRec
    neg_add_cancel := fun a ↦ congrArg ofVec (neg_add_cancel a.toVec)
    add_comm := fun a b ↦ congrArg ofVec (add_comm a.toVec b.toVec)
    sub_eq_add_neg := fun a b ↦ congrArg ofVec (sub_eq_add_neg a.toVec b.toVec) }

private instance : Module ℂ (HermTangent Eℂ) :=
  { one_smul := fun a ↦ congrArg ofVec (one_smul ℂ a.toVec)
    mul_smul := fun c d a ↦ congrArg ofVec (mul_smul c d a.toVec)
    smul_zero := fun c ↦ congrArg ofVec (smul_zero c)
    smul_add := fun c a b ↦ congrArg ofVec (smul_add c a.toVec b.toVec)
    add_smul := fun c d a ↦ congrArg ofVec (add_smul c d a.toVec)
    zero_smul := fun a ↦ congrArg ofVec (zero_smul ℂ a.toVec) }

end Instances

private def linearEquiv (Eℂ : Type*) [AddCommGroup Eℂ] [Module ℂ Eℂ] :
    HermTangent Eℂ ≃ₗ[ℂ] Eℂ where
  toFun := toVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := ofVec
  left_inv _ := rfl
  right_inv _ := rfl

end HermTangent

section UnitaryBasis

variable {Eℂ : Type*} [NormedAddCommGroup Eℂ] [NormedSpace ℂ Eℂ]

private lemma curryLeft_apply_I_p_zero {q : ℕ} {ψ : Eℂ [⋀^Fin (q + 1)]→L[ℝ] ℂ}
    (hψ : ψ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ Eℂ) (q + 1) 0) (u : Eℂ) :
    curryLeftTopological ψ (Complex.I • u) = Complex.I • curryLeftTopological ψ u := by
  set L : Eℂ →L[ℝ] Eℂ := Complex.I • ContinuousLinearMap.id ℝ Eℂ
  have hL (v : Eℂ) : L (L v) = -v := by simp [L, smul_smul]
  have hdu := curryLeft_alternatingDerivation L ψ u
  have hdLu := curryLeft_alternatingDerivation L ψ (L u)
  rw [hψ.alternatingDerivation_eq, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one] at hdu hdLu
  have hsmul (c : ℂ) (v : Eℂ) : curryLeftTopological (c • ψ) v = c • curryLeftTopological ψ v := by
    ext w; simp [curryLeftTopological_apply_apply]
  rw [hsmul] at hdu hdLu; rw [hL u, map_neg (curryLeftTopological ψ) u] at hdLu
  set η : Eℂ [⋀^Fin q]→L[ℝ] ℂ := curryLeftTopological ψ (L u) - Complex.I • curryLeftTopological ψ u
  have hdη : L.alternatingDerivation η = (((q : ℂ) + 2) * Complex.I) • η := by
    have h1 := eq_sub_of_add_eq hdu.symm
    have h2 : L.alternatingDerivation (curryLeftTopological ψ (L u)) =
        (((q : ℂ) + 1) * Complex.I) • curryLeftTopological ψ (L u) + curryLeftTopological ψ u := by
      ext w; have hw := congrArg (fun f ↦ f w) hdLu
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
        ContinuousAlternatingMap.smul_apply] at hw ⊢
      linear_combination -hw
    simp only [η, map_sub, map_smul, h1, h2]; ext w
    simp only [ContinuousAlternatingMap.coe_sub, ContinuousAlternatingMap.coe_add,
      ContinuousAlternatingMap.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (curryLeftTopological ψ u w) * Complex.I_sq
  let g : Polynomial ℂ := ∏ pq ∈ Finset.antidiagonal q,
    (Polynomial.X - Polynomial.C (((pq.1 : ℂ) - pq.2) * Complex.I))
  have hg0 : Polynomial.aeval
      (L.alternatingDerivation : Module.End ℂ (Eℂ [⋀^Fin q]→L[ℝ] ℂ)) g = 0 :=
    L.aeval_alternatingDerivation_eq_zero hL fun a b hab ↦ by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_antidiagonal (a := (a, b)).mpr hab) (by simp)
  have hgeval : (Polynomial.aeval
      (L.alternatingDerivation : Module.End ℂ (Eℂ [⋀^Fin q]→L[ℝ] ℂ)) g) η =
      g.eval (((q : ℂ) + 2) * Complex.I) • η := Module.End.aeval_apply_of_mem_apply_eq_smul hdη
  rw [hg0, LinearMap.zero_apply] at hgeval
  have hne : g.eval (((q : ℂ) + 2) * Complex.I) ≠ 0 := by
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro ⟨a, b⟩ hab; rw [Finset.mem_antidiagonal] at hab
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [show ((q : ℂ) + 2) * Complex.I - ((a : ℂ) - b) * Complex.I =
        (((q + 2 - (a - b) : ℤ) : ℂ) * Complex.I) by push_cast; ring]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) Complex.I_ne_zero
  exact sub_eq_zero.mp ((smul_eq_zero.mp hgeval.symm).resolve_left hne)

private def toComplexAlternatingMap {p : ℕ} {ψ : Eℂ [⋀^Fin p]→L[ℝ] ℂ}
    (hψ : ψ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ Eℂ) p 0) :
    Eℂ [⋀^Fin p]→ₗ[ℂ] ℂ where
  toFun := ψ
  map_update_add' m i x y := ψ.toAlternatingMap.map_update_add m i x y
  map_update_smul' w i z u := by
    rcases p with _ | q
    · exact Fin.elim0 i
    · have hupd0 (v : Fin (q + 1) → Eℂ) (b : Eℂ) :
          Function.update v 0 b = Matrix.vecCons b (Fin.tail v) := by
        ext m; refine Fin.cases ?_ (fun m' ↦ ?_) m
        · simp [Matrix.vecCons]
        · simp [Matrix.vecCons, Fin.tail]
      have hslot0 (v : Fin (q + 1) → Eℂ) (a : Eℂ) :
          ψ (Function.update v 0 (Complex.I • a)) = Complex.I * ψ (Function.update v 0 a) := by
        rw [hupd0, hupd0]
        simpa [curryLeftTopological_apply_apply] using
          congrArg (fun f ↦ f (Fin.tail v)) (curryLeft_apply_I_p_zero hψ a)
      have hI : ψ (Function.update w i (Complex.I • u)) =
          Complex.I * ψ (Function.update w i u) := by
        let τ := Equiv.swap (0 : Fin (q + 1)) i
        have hcomp (b : Eℂ) : Function.update w i b ∘ τ = Function.update (w ∘ τ) 0 b := by
          ext m; simp only [Function.comp_apply, Function.update_apply]
          by_cases hm0 : m = 0
          · subst hm0; simp [τ]
          · have hτm : τ m ≠ i := fun h ↦ hm0 (by simpa [τ] using congrArg τ h)
            simp [hm0, hτm]
        have hp1 := ψ.toAlternatingMap.map_perm (Function.update w i (Complex.I • u)) τ
        have hp2 := ψ.toAlternatingMap.map_perm (Function.update w i u) τ
        change ψ (Function.update w i (Complex.I • u) ∘ τ) =
          Equiv.Perm.sign τ • ψ (Function.update w i (Complex.I • u)) at hp1
        change ψ (Function.update w i u ∘ τ) =
          Equiv.Perm.sign τ • ψ (Function.update w i u) at hp2
        rw [hcomp] at hp1 hp2; rw [hslot0 (w ∘ τ) u, hp2] at hp1
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs] at hp1 <;>
          linear_combination -hp1
      change ψ.toAlternatingMap (Function.update w i (z • u)) =
        z • ψ.toAlternatingMap (Function.update w i u)
      rw [← Complex.re_smul_add_im_smul z u, ψ.toAlternatingMap.map_update_add,
        ψ.toAlternatingMap.map_update_smul, ψ.toAlternatingMap.map_update_smul]
      change z.re • ψ (Function.update w i u) + z.im • ψ (Function.update w i (Complex.I • u)) =
        z • ψ (Function.update w i u)
      rw [hI]; simp only [Complex.real_smul, smul_eq_mul]
      conv_rhs => rw [← Complex.re_add_im z]
      ring
  map_eq_zero_of_eq' m i j h hij := ψ.toAlternatingMap.map_eq_zero_of_eq m h hij

private lemma coe_complexToReal_reindex_eq_interleaveJ {n : ℕ} (c : Module.Basis (Fin n) ℂ Eℂ) :
    ⇑(c.complexToReal.reindex (complexRealIndexEquiv n)) =
      interleaveJ (Complex.I • ContinuousLinearMap.id ℝ Eℂ) c := by
  funext j; obtain ⟨⟨i, r⟩, rfl⟩ := (complexRealIndexEquiv n).surjective j
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.complexToReal_apply]
  fin_cases r
  · have h0 : Complex.basisOneI 0 = (1 : ℂ) := by simp [Complex.basisOneI]
    have hmod : (2 * i.1 + 0) % 2 = 0 := by omega
    have hidx : (⟨(2 * i.1 + 0) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    simp only [Fin.zero_eta, h0, one_smul, interleaveJ_apply, complexRealIndexEquiv_apply_val,
      Fin.val_zero, hmod, ↓reduceIte, hidx]
  · have h1 : Complex.basisOneI 1 = Complex.I := by simp [Complex.basisOneI]
    have hmod : (2 * i.1 + 1) % 2 = 1 := by omega
    have hidx : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    simp only [Fin.mk_one, h1, interleaveJ_apply, complexRealIndexEquiv_apply_val, Fin.val_one,
      hmod, one_ne_zero, ↓reduceIte, _root_.smul_apply, ContinuousLinearMap.id_apply, hidx]

variable [FiniteDimensional ℂ Eℂ]

private def coordOneForm {n : ℕ} (c : Module.Basis (Fin n) ℂ Eℂ) (i : Fin n) :
    Eℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  ContinuousAlternatingMap.ofSubsingleton ℝ Eℂ ℂ (0 : Fin 1)
    (((c.coord i).restrictScalars ℝ).toContinuousLinearMap)

@[simp]
private lemma coordOneForm_apply_single {n : ℕ} (c : Module.Basis (Fin n) ℂ Eℂ) (i : Fin n)
    (u : Eℂ) : coordOneForm c i ![u] = c.coord i u := by
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  simp [coordOneForm]

private lemma isOfType_coordOneForm {n : ℕ} (c : Module.Basis (Fin n) ℂ Eℂ) (i : Fin n) :
    (coordOneForm c i).IsOfType (Complex.I • ContinuousLinearMap.id ℝ Eℂ) 1 0 := by
  rw [ContinuousAlternatingMap.isOfType_one_zero_iff]
  intro u; simp [coordOneForm_apply_single, map_smul]

private lemma exists_unitary_basis_of_alternating (B : Eℂ [⋀^Fin 2]→L[ℝ] ℝ)
    (hinv : ∀ a b : Eℂ, B ![Complex.I • a, Complex.I • b] = B ![a, b])
    (htame : ∀ u : Eℂ, u ≠ 0 → 0 < B ![u, Complex.I • u]) {n : ℕ}
    (hn : Module.finrank ℂ Eℂ = n) :
    ∃ c : Module.Basis (Fin n) ℂ Eℂ, ∀ perm : Equiv.Perm (Fin n),
      Complex.ofRealCLM.compContinuousAlternatingMap B =
        ∑ j : Fin n, (2⁻¹ : ℝ) • strongPPAtom (coordOneForm (c.reindex perm) j) := by
  have hskew (a b : Eℂ) : B ![b, a] = -B ![a, b] := by
    have heq : (![a, b] ∘ Equiv.swap (0 : Fin 2) 1) = ![b, a] := by ext m; fin_cases m <;> rfl
    have h := B.toAlternatingMap.map_perm ![a, b] (Equiv.swap (0 : Fin 2) 1)
    rw [heq, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at h
    simpa using h
  have hneg_r (a b : Eℂ) : B ![a, -b] = -B ![a, b] := by
    have he : ![a, -b] = Function.update ![a, b] 1 (-b) := by ext m; fin_cases m <;> rfl
    rw [he]; conv_rhs => rw [← Function.update_eq_self 1 ![a, b]]
    exact B.toAlternatingMap.map_update_neg ![a, b] 1 b
  have hadd_l (a₁ a₂ b : Eℂ) : B ![a₁ + a₂, b] = B ![a₁, b] + B ![a₂, b] := by
    have he : ![a₁ + a₂, b] = Function.update ![a₁, b] 0 (a₁ + a₂) := by ext m; fin_cases m <;> rfl
    have h1 : ![a₁, b] = Function.update ![a₁, b] 0 a₁ := by ext m; fin_cases m <;> rfl
    have h2 : ![a₂, b] = Function.update ![a₁, b] 0 a₂ := by ext m; fin_cases m <;> rfl
    rw [he]; conv_rhs => rw [h1, h2]
    exact B.toAlternatingMap.map_update_add ![a₁, b] 0 a₁ a₂
  have hsmul_l (t : ℝ) (a b : Eℂ) : B ![t • a, b] = t * B ![a, b] := by
    have he : ![t • a, b] = Function.update ![a, b] 0 (t • a) := by ext m; fin_cases m <;> rfl
    have h1 : ![a, b] = Function.update ![a, b] 0 a := by ext m; fin_cases m <;> rfl
    rw [he]; conv_rhs => rw [h1]
    exact B.toAlternatingMap.map_update_smul ![a, b] 0 t a
  have hJsymm (a b : Eℂ) : B ![a, Complex.I • b] = B ![b, Complex.I • a] := by
    have h1 := hinv a (Complex.I • b)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, hneg_r, hskew b (Complex.I • a), neg_neg] at h1
    exact h1.symm
  have hJleft (a b : Eℂ) : B ![Complex.I • a, b] = -B ![a, Complex.I • b] := by
    rw [hskew b (Complex.I • a), hJsymm b a]
  let core : InnerProductSpace.Core ℂ (HermTangent Eℂ) :=
    { inner := fun u v ↦ (B ![u.toVec, Complex.I • v.toVec] : ℂ) +
        Complex.I * (B ![u.toVec, v.toVec] : ℂ)
      conj_inner_symm := fun u v ↦ by
        change starRingEnd ℂ ((B ![v.toVec, Complex.I • u.toVec] : ℂ) +
          Complex.I * (B ![v.toVec, u.toVec] : ℂ)) = _
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [hJsymm v.toVec u.toVec, hskew u.toVec v.toVec]; push_cast; ring
      re_inner_nonneg := fun u ↦ by
        change 0 ≤ ((B ![u.toVec, Complex.I • u.toVec] : ℂ) +
          Complex.I * (B ![u.toVec, u.toVec] : ℂ)).re
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
        by_cases hu : u.toVec = 0
        · have h0 : B ![0, 0] = 0 :=
            B.toAlternatingMap.map_eq_zero_of_eq ![0, 0] (i := 0) (j := 1) rfl (by decide)
          rw [hu, smul_zero, h0]
        · exact (htame u.toVec hu).le
      definite := fun u hu ↦ by
        have hre : B ![u.toVec, Complex.I • u.toVec] = 0 := by
          have h0 := congrArg Complex.re hu
          simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, Complex.zero_re] using h0
        by_contra hne
        have hv : u.toVec ≠ 0 := fun h0 ↦ hne (by cases u; exact congrArg HermTangent.ofVec h0)
        exact (htame u.toVec hv).ne' hre
      add_left := fun u v w ↦ by
        change (B ![u.toVec + v.toVec, Complex.I • w.toVec] : ℂ) +
          Complex.I * (B ![u.toVec + v.toVec, w.toVec] : ℂ) = _
        rw [hadd_l, hadd_l]; push_cast; ring
      smul_left := fun u v r ↦ by
        change (B ![r • u.toVec, Complex.I • v.toVec] : ℂ) +
          Complex.I * (B ![r • u.toVec, v.toVec] : ℂ) =
          starRingEnd ℂ r * ((B ![u.toVec, Complex.I • v.toVec] : ℂ) +
            Complex.I * (B ![u.toVec, v.toVec] : ℂ))
        rw [← Complex.re_smul_add_im_smul r u.toVec, hadd_l, hadd_l, hsmul_l, hsmul_l,
          hsmul_l, hsmul_l, hinv u.toVec v.toVec, hJleft u.toVec v.toVec]
        have hconj : starRingEnd ℂ r = (r.re : ℂ) - (r.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        rw [hconj]; push_cast
        linear_combination (r.im : ℂ) * (B ![u.toVec, v.toVec] : ℂ) * Complex.I_sq }
  let _ : NormedAddCommGroup (HermTangent Eℂ) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (HermTangent Eℂ) := InnerProductSpace.ofCore core.toCore
  have _ : FiniteDimensional ℂ (HermTangent Eℂ) :=
    Module.Finite.equiv (HermTangent.linearEquiv Eℂ).symm
  have hfin : Module.finrank ℂ (HermTangent Eℂ) = n :=
    (HermTangent.linearEquiv Eℂ).finrank_eq.trans hn
  let eb : OrthonormalBasis (Fin n) ℂ (HermTangent Eℂ) :=
    (stdOrthonormalBasis ℂ (HermTangent Eℂ)).reindex (finCongr hfin)
  let c : Module.Basis (Fin n) ℂ Eℂ := eb.toBasis.map (HermTangent.linearEquiv Eℂ)
  refine ⟨c, fun perm ↦ ?_⟩
  have hcoord (i : Fin n) (u : Eℂ) : c.coord i u = ⟪eb i, HermTangent.ofVec u⟫_ℂ := by
    change (eb.toBasis.map (HermTangent.linearEquiv Eℂ)).repr u i = _
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
    exact eb.repr_apply_apply (HermTangent.ofVec u) i
  have hre_idx : ∑ j : Fin n, (2⁻¹ : ℝ) • strongPPAtom (coordOneForm (c.reindex perm) j) =
      ∑ i : Fin n, (2⁻¹ : ℝ) • strongPPAtom (coordOneForm c i) := by
    have hsum := Equiv.sum_comp perm.symm (fun i ↦ (2⁻¹ : ℝ) • strongPPAtom (coordOneForm c i))
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    congr 2
  rw [hre_idx]; ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Complex.ofRealCLM_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply]
  have hatom (i : Fin n) :
      strongPPAtom (coordOneForm c i) ![v 0, v 1] =
        Complex.I * (c.coord i (v 0) * star (c.coord i (v 1)) -
          c.coord i (v 1) * star (c.coord i (v 0))) := by
    rw [strongPPAtom_def, one_pow, pow_one, ContinuousAlternatingMap.smul_apply, castForm_apply]
    have hvec : (![v 0, v 1] ∘ Fin.cast (two_mul 1).symm) = ![v 0, v 1] := by
      ext m; fin_cases m <;> rfl
    rw [hvec, wedgeC_apply_one_one, conjForm_apply, conjForm_apply, coordOneForm_apply_single,
      coordOneForm_apply_single, smul_eq_mul]
  simp_rw [hatom, Complex.real_smul, ← Finset.mul_sum]
  have hparseval (a b : Eℂ) :
      ∑ i : Fin n, c.coord i a * star (c.coord i b) =
        (B ![b, Complex.I • a] : ℂ) + Complex.I * (B ![b, a] : ℂ) := by
    have hp := eb.sum_inner_mul_inner (HermTangent.ofVec b) (HermTangent.ofVec a)
    have hterm (i : Fin n) : c.coord i a * star (c.coord i b) =
        ⟪HermTangent.ofVec b, eb i⟫_ℂ * ⟪eb i, HermTangent.ofVec a⟫_ℂ := by
      rw [hcoord, hcoord, Complex.star_def, inner_conj_symm, mul_comm]
    simp_rw [hterm]; exact hp
  simp_rw [Finset.sum_sub_distrib, hparseval (v 0) (v 1), hparseval (v 1) (v 0)]
  rw [hJsymm (v 1) (v 0), hskew (v 0) (v 1)]
  push_cast
  linear_combination (B ![v 0, v 1] : ℂ) * Complex.I_sq

private lemma exists_unitary_basis_decomp {M : Type*} [TopologicalSpace M] [ChartedSpace Eℂ M]
    [IsManifold 𝓘(ℂ, Eℂ) ∞ M] {σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M}
    (hσ : σ.IsHermitian Eℂ) {n : ℕ} (hn : Module.finrank ℂ Eℂ = n) (x : M) :
    ∃ c : Module.Basis (Fin n) ℂ Eℂ, ∀ perm : Equiv.Perm (Fin n),
      ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x : Eℂ [⋀^Fin 2]→L[ℝ] ℂ) =
        ∑ j : Fin n, (2⁻¹ : ℝ) • strongPPAtom (coordOneForm (c.reindex perm) j) := by
  let B : Eℂ [⋀^Fin 2]→L[ℝ] ℝ := σ.1 x
  have hinv (a b : Eℂ) : B ![Complex.I • a, Complex.I • b] = B ![a, b] := by
    let aT : TangentSpace 𝓘(ℝ, Eℂ) x := a
    let bT : TangentSpace 𝓘(ℝ, Eℂ) x := b
    have h := SmoothTwoForm.invariant_iff.mp
      (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x aT bT
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
    exact h
  have htame (u : Eℂ) (hu : u ≠ 0) : 0 < B ![u, Complex.I • u] := by
    let uT : TangentSpace 𝓘(ℝ, Eℂ) x := u
    have huT : uT ≠ 0 := hu
    have h := SmoothTwoForm.tames_iff.mp hσ.tames x uT huT
    rw [SmoothBundleForm.eval₂_apply, SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
    exact h
  obtain ⟨c, hc⟩ := exists_unitary_basis_of_alternating B hinv htame hn
  refine ⟨c, fun perm ↦ ?_⟩
  have hB : ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x : Eℂ [⋀^Fin 2]→L[ℝ] ℂ) =
      Complex.ofRealCLM.compContinuousAlternatingMap B := by
    ext v; simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]; rfl
  rw [hB, hc perm]

private lemma isStrongNonnegPPForm_mapCoeff_of_isHermitian {M : Type*} [TopologicalSpace M]
    [ChartedSpace Eℂ M] [IsManifold 𝓘(ℂ, Eℂ) ∞ M] {σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M}
    (hσ : σ.IsHermitian Eℂ) (x : M) :
    IsStrongNonnegPPForm (Complex.I • ContinuousLinearMap.id ℝ Eℂ) 1
      ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x : Eℂ [⋀^Fin 2]→L[ℝ] ℂ) := by
  obtain ⟨c, hc⟩ := exists_unitary_basis_decomp hσ rfl x
  rw [hc (Equiv.refl _)]
  exact ⟨Module.finrank ℂ Eℂ, fun _ ↦ 2⁻¹, fun i ↦ coordOneForm c i,
    fun _ ↦ by norm_num, fun i ↦ isOfType_coordOneForm c i, rfl⟩

omit [FiniteDimensional ℂ Eℂ] in
private lemma exists_perm_apply_first_ne_zero {p k n : ℕ} (hpkn : p + k = n)
    (c₀ : Module.Basis (Fin n) ℂ Eℂ) {ψ : Eℂ [⋀^Fin p]→L[ℝ] ℂ}
    (hψ : ψ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ Eℂ) p 0) (hne : ψ ≠ 0) :
    ∃ perm : Equiv.Perm (Fin n),
      ψ (fun i : Fin p ↦ (c₀.reindex perm) ⟨i.1, by omega⟩) ≠ 0 := by
  let ψC := toComplexAlternatingMap hψ
  obtain ⟨w, hw⟩ : ∃ w : Fin p → Eℂ, ψC w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (ContinuousAlternatingMap.ext hall)
  have hex_g : ∃ g : Fin p → Fin n, ψC (c₀ ∘ g) ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hw_eq : w = fun a ↦ ∑ b : Fin n, c₀.repr (w a) b • c₀ b :=
      funext fun a ↦ (c₀.sum_repr (w a)).symm
    rw [hw_eq] at hw
    have hexp := ψC.toMultilinearMap.map_sum (fun a b ↦ c₀.repr (w a) b • c₀ b)
    change ψC (fun a ↦ ∑ b : Fin n, c₀.repr (w a) b • c₀ b) = _ at hexp
    rw [hexp] at hw
    refine hw (Finset.sum_eq_zero fun g _ ↦ ?_)
    exact (ψC.toMultilinearMap.map_smul_univ (fun a ↦ c₀.repr (w a) (g a)) (c₀ ∘ g)).trans
      (by change _ • ψC (c₀ ∘ g) = 0; rw [hzero g, smul_zero])
  obtain ⟨g, hg_ne⟩ := hex_g
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    by_contra hab_ne
    exact hg_ne (ψC.map_eq_zero_of_eq (c₀ ∘ g) (congrArg c₀ hab) hab_ne)
  classical
  let S : Set (Fin n) := Set.range g
  let e₁ : Fin p ≃ S := Equiv.ofInjective g hg_inj
  have hcardS : Fintype.card S = p := (Fintype.card_congr e₁.symm).trans (Fintype.card_fin p)
  have hcardSc : Fintype.card (Sᶜ : Set (Fin n)) = k := by
    rw [Fintype.card_compl_set, Fintype.card_fin, hcardS]; omega
  let e₂ : Fin k ≃ (Sᶜ : Set (Fin n)) :=
    Fintype.equivOfCardEq ((Fintype.card_fin k).trans hcardSc.symm)
  let perm₀ : Equiv.Perm (Fin n) :=
    (finCongr hpkn.symm).trans (finSumFinEquiv.symm.trans
      ((e₁.sumCongr e₂).trans (Equiv.Set.sumCompl S)))
  refine ⟨perm₀.symm, ?_⟩
  have hmatch : (fun i : Fin p ↦ (c₀.reindex perm₀.symm) ⟨i.1, by omega⟩) = c₀ ∘ g := by
    ext i
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm, Function.comp_apply, perm₀,
      Equiv.trans_apply, finCongr_apply]
    have hcast : Fin.cast hpkn.symm ⟨i.1, by omega⟩ = Fin.castAdd k i := Fin.ext rfl
    rw [hcast, finSumFinEquiv_symm_apply_castAdd]; rfl
  rw [hmatch]; exact hg_ne

private lemma castForm_wedgeC_four_swap {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {k₁ k₂ k₃ k₄ m : ℕ} (φ₁ : V [⋀^Fin k₁]→L[ℝ] ℂ)
    (φ₂ : V [⋀^Fin k₂]→L[ℝ] ℂ) (φ₃ : V [⋀^Fin k₃]→L[ℝ] ℂ) (φ₄ : V [⋀^Fin k₄]→L[ℝ] ℂ)
    (h₁ : (k₁ + k₂) + (k₃ + k₄) = m) (h₂ : (k₁ + k₃) + (k₂ + k₄) = m) :
    castForm h₁ (wedgeC (wedgeC φ₁ φ₂) (wedgeC φ₃ φ₄)) =
      (-1 : ℂ) ^ (k₂ * k₃) • castForm h₂ (wedgeC (wedgeC φ₁ φ₃) (wedgeC φ₂ φ₄)) := by
  have hassoc {a b c : ℕ} (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ)
      (γ : V [⋀^Fin c]→L[ℝ] ℂ) :
      castForm (Nat.add_assoc a b c) (wedgeC (wedgeC α β) γ) = wedgeC α (wedgeC β γ) := by
    ext v; rw [castForm_apply, wedgeC_assoc]; rfl
  have ha {a b c : ℕ} (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ)
      (γ : V [⋀^Fin c]→L[ℝ] ℂ) :
      wedgeC (wedgeC α β) γ = castForm (Nat.add_assoc a b c).symm (wedgeC α (wedgeC β γ)) := by
    rw [← hassoc, castForm_castForm, castForm_refl]
  have hcomm (α : V [⋀^Fin k₂]→L[ℝ] ℂ) (β : V [⋀^Fin k₃]→L[ℝ] ℂ) :
      castForm (Nat.add_comm k₂ k₃) (wedgeC α β) = (-1 : ℂ) ^ (k₂ * k₃) • wedgeC β α := by
    ext v; rw [castForm_apply, wedgeC_comm]; simp [Function.comp_def]
  have hc : wedgeC φ₂ φ₃ = (-1 : ℂ) ^ (k₂ * k₃) • castForm (Nat.add_comm k₃ k₂) (wedgeC φ₃ φ₂) := by
    have h := congrArg (castForm (Nat.add_comm k₃ k₂)) (hcomm φ₂ φ₃)
    rwa [castForm_castForm, castForm_refl, castForm_smul] at h
  have hwl {a a' b : ℕ} (h : a = a') (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
      wedgeC (castForm h α) β = castForm (by omega) (wedgeC α β) := by subst h; simp
  have hwr {a b b' : ℕ} (h : b = b') (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
      wedgeC α (castForm h β) = castForm (by omega) (wedgeC α β) := by subst h; simp
  rw [ha φ₁ φ₂ (wedgeC φ₃ φ₄), castForm_castForm, ← hassoc φ₂ φ₃ φ₄, hwr, castForm_castForm,
    hc, wedgeC_smul_left, wedgeC_smul_right, castForm_smul, hwl, hwr, castForm_castForm,
    ha φ₃ φ₂ φ₄, hwr, castForm_castForm, ← hassoc φ₁ φ₃ _, castForm_castForm]

private lemma wedgeC_strongPPAtom_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {p q : ℕ} (ψ : V [⋀^Fin p]→L[ℝ] ℂ) (η : V [⋀^Fin q]→L[ℝ] ℂ) :
    castForm (by omega) (wedgeC (strongPPAtom ψ) (strongPPAtom η)) = strongPPAtom (wedgeC ψ η) := by
  have hwl {a a' b : ℕ} (h : a = a') (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
      wedgeC (castForm h α) β = castForm (by omega) (wedgeC α β) := by subst h; simp
  have hwr {a b b' : ℕ} (h : b = b') (α : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
      wedgeC α (castForm h β) = castForm (by omega) (wedgeC α β) := by subst h; simp
  simp only [strongPPAtom_def, wedgeC_smul_left, wedgeC_smul_right, castForm_smul, smul_smul,
    conjForm_wedgeC]
  rw [hwl, hwr, castForm_castForm, castForm_castForm,
    castForm_wedgeC_four_swap _ _ _ _ _ (two_mul (p + q)).symm, smul_smul]
  congr 1
  rw [show (-1 : ℂ) ^ (p * q) = Complex.I ^ (2 * p * q) by
    rw [show (-1 : ℂ) = Complex.I ^ 2 from Complex.I_sq.symm, ← pow_mul]; congr 1; ring,
    ← pow_add, ← pow_add]
  congr 1; ring

private lemma wedgeC_coordOneForm_ne_zero {n q : ℕ} (hq : q < n)
    (c : Module.Basis (Fin n) ℂ Eℂ) {η : Eℂ [⋀^Fin q]→L[ℝ] ℂ}
    (hη_ne : η (fun m : Fin q ↦ c ⟨m.1, by omega⟩) ≠ 0) :
    (wedgeC η (coordOneForm c ⟨q, hq⟩)) (fun m : Fin (q + 1) ↦ c ⟨m.1, by omega⟩) ≠ 0 := by
  let φq := coordOneForm c ⟨q, hq⟩
  let u : Fin q → Eℂ := fun m ↦ c ⟨m.1, by omega⟩
  let w : Fin (q + 1) → Eℂ := fun m ↦ c ⟨m.1, by omega⟩
  let w_rot : Fin (q + 1) → Eℂ := Matrix.vecCons (c ⟨q, hq⟩) u
  let f : Fin (q + 1) → Fin (q + 1) :=
    Fin.cases (⟨q, by omega⟩ : Fin (q + 1)) (fun m : Fin q ↦ (⟨m.1, by omega⟩ : Fin (q + 1)))
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' =>
        simp only [f, Fin.cases_zero, Fin.cases_succ, Fin.mk.injEq] at hab; omega
    | succ a' =>
      cases b using Fin.cases with
      | zero =>
        simp only [f, Fin.cases_zero, Fin.cases_succ, Fin.mk.injEq] at hab; omega
      | succ b' =>
        simp only [f, Fin.cases_succ, Fin.mk.injEq] at hab
        exact congrArg Fin.succ (Fin.ext hab)
  let σ_perm : Equiv.Perm (Fin (q + 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hw_perm : w ∘ σ_perm = w_rot := by ext m; refine Fin.cases rfl (fun _ ↦ rfl) m
  have hperm := (wedgeC η φq).toAlternatingMap.map_perm w σ_perm
  change (wedgeC η φq) (w ∘ σ_perm) = Equiv.Perm.sign σ_perm • (wedgeC η φq) w at hperm
  rw [hw_perm] at hperm
  suffices hrot : (wedgeC η φq) w_rot ≠ 0 by
    intro h0; rw [h0, smul_zero] at hperm; exact hrot hperm
  rw [wedgeC_comm η φq w_rot]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  rcases q with _ | r
  · rw [wedgeC_apply_zero_right]
    have hw0 : w_rot ∘ Fin.cast (Nat.add_comm 1 0) = ![c ⟨0, hq⟩] := by ext m; fin_cases m; rfl
    have hu0 : (0 : Fin 0 → Eℂ) = u := funext fun m ↦ Fin.elim0 m
    rw [hw0, coordOneForm_apply_single, c.coord_apply, c.repr_self, Finsupp.single_eq_same,
      one_mul, hu0]
    exact hη_ne
  · let u' : Fin (1 + r) → Eℂ := fun m ↦ c ⟨m.1, by omega⟩
    have hw_eq : w_rot ∘ Fin.cast (Nat.add_comm 1 (r + 1)) = Matrix.vecCons (c ⟨r + 1, hq⟩) u' := by
      ext ⟨_ | idx, hidx⟩ <;> rfl
    rw [hw_eq]
    have h1 : wedgeC φq η (Matrix.vecCons (c ⟨r + 1, hq⟩) u') =
        curryLeftTopological (n := 0 + 1 + r) (wedgeC (k := 0 + 1) (l := r + 1) φq η)
          (c ⟨r + 1, hq⟩) u' := by rw [curryLeftTopological_apply_apply]
    rw [h1, wedgeC_def, curryLeftTopological_pairedWedge (k := 0) (l := r)]
    change (wedgeC (curryLeftTopological φq (c ⟨r + 1, hq⟩)) η)
        (u' ∘ Fin.cast (by omega : 0 + (r + 1) = 1 + r)) +
      (-1 : ℝ) ^ (0 + 1) • (wedgeC φq (curryLeftTopological η (c ⟨r + 1, hq⟩)) u') ≠ 0
    rw [show (-1 : ℝ) ^ (0 + 1) = -1 by norm_num, neg_one_smul, wedgeC_apply_zero_left]
    have hφ_self : (curryLeftTopological φq (c ⟨r + 1, hq⟩)) 0 = 1 := by
      have h0 : Matrix.vecCons (c ⟨r + 1, hq⟩) (0 : Fin 0 → Eℂ) = ![c ⟨r + 1, hq⟩] := by
        ext m; fin_cases m; rfl
      rw [curryLeftTopological_apply_apply, h0, coordOneForm_apply_single, c.coord_apply,
        c.repr_self, Finsupp.single_eq_same]
    have hu'_eq : (u' ∘ Fin.cast (by omega : 0 + (r + 1) = 1 + r)) ∘
        Fin.cast (Nat.zero_add (r + 1)).symm = u := by ext; rfl
    have hsecond_zero : wedgeC φq (curryLeftTopological η (c ⟨r + 1, hq⟩)) u' = 0 := by
      rw [wedgeC_def, ContinuousAlternatingMap.pairedWedge_apply]
      suffices hsum0 : (∑ σ : Equiv.Perm (Fin (1 + r)), Equiv.Perm.sign σ •
          ((ContinuousLinearMap.mul ℝ ℂ) (φq fun a ↦ u' (σ (Fin.castAdd r a)))
            ((curryLeftTopological η (c ⟨r + 1, hq⟩)) fun b ↦ u' (σ (Fin.natAdd 1 b))))) = 0 by
        rw [hsum0, smul_zero]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hφ0 : φq (fun a ↦ u' (σ (Fin.castAdd r a))) = 0 := by
        have hv : (fun a : Fin 1 ↦ u' (σ (Fin.castAdd r a))) = ![u' (σ (Fin.castAdd r 0))] := by
          ext m; fin_cases m; rfl
        rw [hv, coordOneForm_apply_single]; dsimp only [u']
        rw [c.coord_apply, c.repr_self, Finsupp.single_eq_of_ne]
        exact Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by have := (σ (Fin.castAdd r 0)).isLt; omega))
      rw [hφ0]; simp
    rw [hφ_self, hu'_eq, one_mul, hsecond_zero, neg_zero, add_zero]
    exact hη_ne

private lemma strongPPAtom_mul_unitary_pow_pos {n : ℕ} (c : Module.Basis (Fin n) ℂ Eℂ) :
    ∀ (d q : ℕ) (hqd : q + d = n) {η : Eℂ [⋀^Fin q]→L[ℝ] ℂ},
      η.IsOfType (Complex.I • ContinuousLinearMap.id ℝ Eℂ) q 0 →
      η (fun m : Fin q ↦ c ⟨m.1, by omega⟩) ≠ 0 →
      0 < (((GradedEvenForm.single q (strongPPAtom η) *
        (GradedEvenForm.single 1
          (∑ j : Fin n, (2⁻¹ : ℝ) • strongPPAtom (coordOneForm c j))) ^ d).coeff n)
        (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ Eℂ) c)).re
  | 0, q, hqd, η, hη, hη_ne => by
    have hq_eq : q = n := by omega
    subst hq_eq
    set L : Eℂ →L[ℝ] Eℂ := Complex.I • ContinuousLinearMap.id ℝ Eℂ
    have hL (v : Eℂ) : L (L v) = -v := by simp [L, smul_smul]
    rw [pow_zero, mul_one, GradedEvenForm.single_coeff_self,
      strongPPAtom_apply_interleaveJ hL hη c, Complex.ofReal_re]
    have hc_eq : (fun m : Fin q ↦ c ⟨m.1, by omega⟩) = c := funext fun _ ↦ rfl
    rw [hc_eq] at hη_ne
    have hnorm : 0 < ‖η c‖ := norm_pos_iff.mpr hη_ne
    positivity
  | d + 1, q, hqd, η, hη, hη_ne => by
    set L : Eℂ →L[ℝ] Eℂ := Complex.I • ContinuousLinearMap.id ℝ Eℂ
    have hL (v : Eℂ) : L (L v) = -v := by simp [L, smul_smul]
    have hq_lt : q < n := by omega
    let iq : Fin n := ⟨q, hq_lt⟩
    let atom_j (j : Fin n) : Eℂ [⋀^Fin 2]→L[ℝ] ℂ := (2⁻¹ : ℝ) • strongPPAtom (coordOneForm c j)
    let W := GradedEvenForm.single 1 (∑ j : Fin n, atom_j j)
    let W_iq := GradedEvenForm.single 1 (atom_j iq)
    let W_rest := GradedEvenForm.single 1 (∑ j ∈ Finset.univ.erase iq, atom_j j)
    have hW_eq : W = W_iq + W_rest := by
      change GradedEvenForm.single 1 (∑ j : Fin n, atom_j j) = _
      rw [(Finset.add_sum_erase Finset.univ atom_j (Finset.mem_univ iq)).symm,
        GradedEvenForm.single_add]
    have hW_mem : W ∈ strongNonnegEvenSubsemiring L :=
      (single_mem_strongNonnegEvenSubsemiring_iff L 1 _).mpr <|
        IsStrongNonnegPPForm.sum _ fun j _ ↦
          (isStrongNonnegPPForm_strongPPAtom (isOfType_coordOneForm c j)).smul_nonneg (by norm_num)
    have hW_rest_mem : W_rest ∈ strongNonnegEvenSubsemiring L :=
      (single_mem_strongNonnegEvenSubsemiring_iff L 1 _).mpr <|
        IsStrongNonnegPPForm.sum _ fun j _ ↦
          (isStrongNonnegPPForm_strongPPAtom (isOfType_coordOneForm c j)).smul_nonneg (by norm_num)
    have hη_mem : GradedEvenForm.single q (strongPPAtom η) ∈ strongNonnegEvenSubsemiring L :=
      (single_mem_strongNonnegEvenSubsemiring_iff L q _).mpr (isStrongNonnegPPForm_strongPPAtom hη)
    have hexp : GradedEvenForm.single q (strongPPAtom η) * W ^ (d + 1) =
        (GradedEvenForm.single q (strongPPAtom η) * W_iq) * W ^ d +
          GradedEvenForm.single q (strongPPAtom η) * W_rest * W ^ d := by
      rw [pow_succ', hW_eq]; ring
    change 0 < (((GradedEvenForm.single q (strongPPAtom η) * W ^ (d + 1)).coeff n)
      (interleaveJ L c)).re
    rw [hexp, GradedEvenForm.add_coeff, ContinuousAlternatingMap.add_apply, Complex.add_re]
    have hrest_nonneg : 0 ≤ (((GradedEvenForm.single q (strongPPAtom η) * W_rest * W ^ d).coeff n)
        (interleaveJ L c)).re := by
      have hmem := mul_mem (mul_mem hη_mem hW_rest_mem) (pow_mem hW_mem d)
      exact ((((mem_strongNonnegEvenSubsemiring_iff L _).mp hmem n).isWeaklyNonnegPPForm hL).2 c).2
    have hprod_iq : GradedEvenForm.single q (strongPPAtom η) * W_iq =
        ((2⁻¹ : ℝ) : ℂ) • GradedEvenForm.single (q + 1)
          (strongPPAtom (wedgeC η (coordOneForm c iq))) := by
      dsimp only [W_iq, atom_j]
      rw [← Complex.coe_smul, GradedEvenForm.single_smul, mul_smul_comm,
        GradedEvenForm.single_mul_single, wedgeC_strongPPAtom_eq]
    rw [hprod_iq, smul_mul_assoc, GradedEvenForm.smul_coeff, ContinuousAlternatingMap.smul_apply,
      Complex.coe_smul, Complex.smul_re, smul_eq_mul]
    have hih := strongPPAtom_mul_unitary_pow_pos c d (q + 1) (by omega)
      (isOfType_wedgeC hη (isOfType_coordOneForm c iq))
      (wedgeC_coordOneForm_ne_zero hq_lt c hη_ne)
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hih) hrest_nonneg

private lemma pointwise_hermitian_wedge_pos {n p : ℕ} (c : Module.Basis (Fin n) ℂ Eℂ) (hp : p ≤ n)
    {σ : Eℂ [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ a b : Eℂ, σ ![Complex.I • a, Complex.I • b] = σ ![a, b])
    (htame : ∀ u : Eℂ, u ≠ 0 → 0 < σ ![u, Complex.I • u])
    {Φ : Eℂ [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hΦ_pos : IsStrongNonnegPPForm (Complex.I • ContinuousLinearMap.id ℝ Eℂ) p Φ)
    (hΦ_ne : Φ ≠ 0) :
    0 < (((GradedEvenForm.single p Φ *
      (GradedEvenForm.single 1
        (Complex.ofRealCLM.compContinuousAlternatingMap σ)) ^ (n - p)).coeff n)
      (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ Eℂ) c)).re := by
  have hn : Module.finrank ℂ Eℂ = n := by simpa using Module.finrank_eq_card_basis c
  subst hn
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  set L : Eℂ →L[ℝ] Eℂ := Complex.I • ContinuousLinearMap.id ℝ Eℂ
  have hL (v : Eℂ) : L (L v) = -v := by simp [L, smul_smul]
  let k := Module.finrank ℂ Eℂ - p
  have hpkn : p + k = Module.finrank ℂ Eℂ := by omega
  obtain ⟨m, r, ψ, hr_nonneg, hψ_type, hΦ_sum⟩ := hΦ_pos
  have hex_j₀ : ∃ j₀ : Fin m, r j₀ • strongPPAtom (ψ j₀) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hΦ_ne (hΦ_sum.trans (Finset.sum_eq_zero fun j _ ↦ hall j))
  obtain ⟨j₀, hj₀_ne⟩ := hex_j₀
  have hr_pos : 0 < r j₀ := (hr_nonneg j₀).lt_of_ne' fun h0 ↦ hj₀_ne (by rw [h0, zero_smul])
  have hψ_ne : ψ j₀ ≠ 0 := fun h0 ↦ hj₀_ne (by
    rw [h0, strongPPAtom_def, wedgeC_zero_left, castForm_zero, smul_zero, smul_zero])
  obtain ⟨c₀, hc₀⟩ := exists_unitary_basis_of_alternating σ hinv htame rfl
  obtain ⟨perm, hperm_ne⟩ := exists_perm_apply_first_ne_zero hpkn c₀ (hψ_type j₀) hψ_ne
  let c' : Module.Basis (Fin (Module.finrank ℂ Eℂ)) ℂ Eℂ := c₀.reindex perm
  have hpos_c' : 0 < (((GradedEvenForm.single p Φ *
      (GradedEvenForm.single 1
        (Complex.ofRealCLM.compContinuousAlternatingMap σ)) ^ k).coeff (Module.finrank ℂ Eℂ))
      (interleaveJ L c')).re := by
    have hΦ_eq : Φ = r j₀ • strongPPAtom (ψ j₀) +
        ∑ j ∈ Finset.univ.erase j₀, r j • strongPPAtom (ψ j) :=
      hΦ_sum.trans (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)).symm
    rw [hΦ_eq, hc₀ perm]
    let W := GradedEvenForm.single (V := Eℂ) 1
      (∑ j : Fin (Module.finrank ℂ Eℂ), (2⁻¹ : ℝ) • strongPPAtom (coordOneForm c' j))
    have hW_mem : W ∈ strongNonnegEvenSubsemiring L :=
      (single_mem_strongNonnegEvenSubsemiring_iff L 1 _).mpr <|
        IsStrongNonnegPPForm.sum _ fun j _ ↦
          (isStrongNonnegPPForm_strongPPAtom (isOfType_coordOneForm c' j)).smul_nonneg (by norm_num)
    rw [GradedEvenForm.single_add, add_mul, GradedEvenForm.add_coeff,
      ContinuousAlternatingMap.add_apply, Complex.add_re]
    have hrest_nonneg : 0 ≤ (((GradedEvenForm.single (V := Eℂ) p
        (∑ j ∈ Finset.univ.erase j₀, r j • strongPPAtom (ψ j)) * W ^ k).coeff
          (Module.finrank ℂ Eℂ)) (interleaveJ L c')).re := by
      have hmem_rest : GradedEvenForm.single (V := Eℂ) p
          (∑ j ∈ Finset.univ.erase j₀, r j • strongPPAtom (ψ j)) ∈
          strongNonnegEvenSubsemiring L :=
        (single_mem_strongNonnegEvenSubsemiring_iff L p _).mpr <|
          IsStrongNonnegPPForm.sum _ fun j _ ↦
            (isStrongNonnegPPForm_strongPPAtom (hψ_type j)).smul_nonneg (hr_nonneg j)
      have hmem := mul_mem hmem_rest (pow_mem hW_mem k)
      exact ((((mem_strongNonnegEvenSubsemiring_iff L _).mp hmem _).isWeaklyNonnegPPForm
        hL).2 c').2
    rw [← Complex.coe_smul (r j₀), GradedEvenForm.single_smul, smul_mul_assoc,
      GradedEvenForm.smul_coeff, ContinuousAlternatingMap.smul_apply, Complex.coe_smul,
      Complex.smul_re, smul_eq_mul]
    have hmain_pos := strongPPAtom_mul_unitary_pow_pos c' k p hpkn (hψ_type j₀) hperm_ne
    exact add_pos_of_pos_of_nonneg (mul_pos hr_pos hmain_pos) hrest_nonneg
  let f : Eℂ [⋀^Fin (2 * Module.finrank ℂ Eℂ)]→ₗ[ℝ] ℝ :=
    (Complex.reCLM.compContinuousAlternatingMap
      ((GradedEvenForm.single p Φ *
        (GradedEvenForm.single 1
          (Complex.ofRealCLM.compContinuousAlternatingMap σ)) ^ k).coeff
        (Module.finrank ℂ Eℂ))).toAlternatingMap
  let b₀ := c'.complexToReal.reindex (complexRealIndexEquiv (Module.finrank ℂ Eℂ))
  let b := c.complexToReal.reindex (complexRealIndexEquiv (Module.finrank ℂ Eℂ))
  have hb_or : b.orientation = b₀.orientation := by
    rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex,
      ← c.complexOrientation_eq, ← c'.complexOrientation_eq]
  have hfb₀ : 0 < f b₀ := by
    change 0 < (((GradedEvenForm.single p Φ *
      (GradedEvenForm.single 1
        (Complex.ofRealCLM.compContinuousAlternatingMap σ)) ^ k).coeff
      (Module.finrank ℂ Eℂ)) b₀).re
    rw [coe_complexToReal_reindex_eq_interleaveJ c']
    exact hpos_c'
  have hfb : 0 < f b := f.apply_pos_of_orientation_eq hb_or hfb₀
  change 0 < (((GradedEvenForm.single p Φ *
    (GradedEvenForm.single 1
      (Complex.ofRealCLM.compContinuousAlternatingMap σ)) ^ k).coeff
    (Module.finrank ℂ Eℂ)) b).re at hfb
  rw [coe_complexToReal_reindex_eq_interleaveJ c] at hfb
  exact hfb

/-- **Pointwise strict positivity for Hermitian-symplectic wedge powers**: on a finite-dimensional
complex vector space `Eℂ` with complex basis `c : Module.Basis (Fin n) ℂ Eℂ`, if `σ` is a
Hermitian `2`-form, `α` has type `(2,0)`, and `Φ` is a nonzero strongly nonnegative `(p,p)`-form
with `p ≤ n`, then the top-degree real part of `Φ ∧ (α + σ + ᾱ)^(n - p)` evaluated on
`interleaveJ (I • id) c` is strictly positive. -/
theorem pointwise_hermitianSymplectic_wedge_pos
    {n p : ℕ} (c : Module.Basis (Fin n) ℂ Eℂ) (hp : p ≤ n)
    {σ : Eℂ [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ a b : Eℂ, σ ![Complex.I • a, Complex.I • b] = σ ![a, b])
    (htame : ∀ u : Eℂ, u ≠ 0 → 0 < σ ![u, Complex.I • u])
    {α : Eℂ [⋀^Fin 2]→L[ℝ] ℂ}
    (hα : α.IsOfType (Complex.I • ContinuousLinearMap.id ℝ Eℂ) 2 0)
    {Φ : Eℂ [⋀^Fin (2 * p)]→L[ℝ] ℂ}
    (hΦ_pos : IsStrongNonnegPPForm (Complex.I • ContinuousLinearMap.id ℝ Eℂ) p Φ)
    (hΦ_ne : Φ ≠ 0) :
    0 < (((GradedEvenForm.single p Φ *
      (GradedEvenForm.single 1
        (α + Complex.ofRealCLM.compContinuousAlternatingMap σ +
          conjForm α)) ^ (n - p)).coeff n)
      (interleaveJ (Complex.I • ContinuousLinearMap.id ℝ Eℂ) c)).re := by
  set L : Eℂ →L[ℝ] Eℂ := Complex.I • ContinuousLinearMap.id ℝ Eℂ
  have hL (v : Eℂ) : L (L v) = -v := by simp [L, smul_smul]
  have hn : Module.finrank ℂ Eℂ = n := by simpa using Module.finrank_eq_card_basis c
  obtain ⟨c₀, hc₀⟩ := exists_unitary_basis_of_alternating σ hinv htame hn
  have hσℂ : IsStrongNonnegPPForm L 1 (Complex.ofRealCLM.compContinuousAlternatingMap σ) := by
    rw [hc₀ (Equiv.refl _)]
    exact ⟨n, fun _ ↦ 2⁻¹, fun i ↦ coordOneForm c₀ i, fun _ ↦ by norm_num,
      fun i ↦ isOfType_coordOneForm c₀ i, rfl⟩
  exact lt_of_lt_of_le (pointwise_hermitian_wedge_pos c hp hinv htame hΦ_pos hΦ_ne)
    (gradedEvenForm_hermitianSymplectic_le hL (by omega) hΦ_pos hσℂ hα c).2

end UnitaryBasis

end UnitaryDecomposition

/-! ### Part 3: Exact Complex Forms and Vanishing of Exact Positive $(p,p)$-Forms -/

section Lemma1b

variable {Eℂ : Type*} [NormedAddCommGroup Eℂ] [NormedSpace ℂ Eℂ]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Eℂ M] [IsManifold 𝓘(ℂ, Eℂ) ∞ M]

/-- Exactness of a smooth complex-valued `k`-form (`d`-exactness without `ℕ`-subtraction). -/
def IsComplexExact : {k : ℕ} → SmoothForm 𝓘(ℝ, Eℂ) M ℂ k → Prop
  | 0, Ψ => Ψ = 0
  | m + 1, Ψ => ∃ η : SmoothForm 𝓘(ℝ, Eℂ) M ℂ m, mextDerivₗ 𝓘(ℝ, Eℂ) m η = Ψ

/-- Definitional characterization of `IsComplexExact` in degree `0`. -/
theorem isComplexExact_zero (Ψ : SmoothForm 𝓘(ℝ, Eℂ) M ℂ 0) :
    IsComplexExact Ψ ↔ Ψ = 0 := by rfl

/-- Definitional characterization of `IsComplexExact` in positive degree `m + 1`. -/
theorem isComplexExact_succ {m : ℕ} (Ψ : SmoothForm 𝓘(ℝ, Eℂ) M ℂ (m + 1)) :
    IsComplexExact Ψ ↔
      ∃ η : SmoothForm 𝓘(ℝ, Eℂ) M ℂ m, mextDerivₗ 𝓘(ℝ, Eℂ) m η = Ψ := by rfl

/-- The exterior derivative of any smooth `(2q + 1)`-form is complex-exact. -/
theorem isComplexExact_of_mextDeriv {q : ℕ} (η : SmoothForm 𝓘(ℝ, Eℂ) M ℂ (2 * q + 1)) :
    IsComplexExact (mextDerivₗ 𝓘(ℝ, Eℂ) (2 * q + 1) η) :=
  ⟨η, rfl⟩

section CompactHelpers

private lemma isClosed_mapCoeff_re {k : ℕ} {φ : SmoothForm 𝓘(ℝ, Eℂ) M ℂ k} (hφ : φ.IsClosed) :
    (SmoothForm.mapCoeff Complex.reCLM φ).IsClosed := by
  have h1 : mextDerivₗ 𝓘(ℝ, Eℂ) k φ = 0 := by
    rw [Subtype.ext_iff, mextDerivₗ_apply]; exact φ.isClosed_def.mp hφ
  have h2 : mextDerivₗ 𝓘(ℝ, Eℂ) k (SmoothForm.mapCoeff Complex.reCLM φ) = 0 := by
    rw [SmoothForm.mextDerivₗ_mapCoeff, h1, _root_.map_zero]
  rw [(SmoothForm.mapCoeff Complex.reCLM φ).isClosed_def, ← mextDerivₗ_apply, h2]; rfl

private lemma single_one_pow_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (β : V [⋀^Fin 2]→L[ℝ] ℂ) :
    ∀ k : ℕ, ∃ γ : V [⋀^Fin (2 * k)]→L[ℝ] ℂ,
      (GradedEvenForm.single 1 β) ^ k = GradedEvenForm.single k γ ∧
      ((GradedEvenForm.single 1 β) ^ k).coeff k = γ
  | 0 => ⟨constForm 1, rfl, by change (GradedEvenForm.single 0 (constForm 1)).coeff 0 = _; simp⟩
  | k + 1 => by
    obtain ⟨γ, hγ, _⟩ := single_one_pow_eq β k
    refine ⟨castForm (by omega) (wedgeC γ β), ?_, ?_⟩
    · rw [pow_succ, hγ, GradedEvenForm.single_mul_single]
    · rw [pow_succ, hγ, GradedEvenForm.single_mul_single, GradedEvenForm.single_coeff_self]

private lemma ofReal_comp_smoothWedge {a b : ℕ} (φ : SmoothForm 𝓘(ℝ, Eℂ) M ℝ a)
    (ψ : SmoothForm 𝓘(ℝ, Eℂ) M ℝ b) (x : M) :
    Complex.ofRealCLM.compContinuousAlternatingMap ((SmoothForm.wedge φ ψ).1 x) =
      wedgeC (Complex.ofRealCLM.compContinuousAlternatingMap (φ.1 x))
        (Complex.ofRealCLM.compContinuousAlternatingMap (ψ.1 x)) := by
  ext v
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Complex.ofRealCLM_apply, SmoothForm.wedge_apply, wedgeC_def,
    ContinuousAlternatingMap.pairedWedge_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul, Complex.real_smul, Units.smul_def, zsmul_eq_mul]
  push_cast; rfl

private lemma mapCoeff_ofReal_wedgePow_eq (τ : SmoothTwoForm 𝓘(ℝ, Eℂ) M) (x : M) :
    ∀ k : ℕ, Complex.ofRealCLM.compContinuousAlternatingMap ((τ.wedgePow k).1 x) =
      ((GradedEvenForm.single 1 ((SmoothForm.mapCoeff Complex.ofRealCLM τ).1 x)) ^ k).coeff k
  | 0 => by
    ext w
    have hw : w = 0 := funext fun i ↦ Fin.elim0 i
    subst hw
    change Complex.ofRealCLM (((τ.wedgePow 0).1 x) 0) =
      ((1 : GradedEvenForm (TangentSpace 𝓘(ℝ, Eℂ) x)).coeff 0) 0
    have h1 : (1 : GradedEvenForm (TangentSpace 𝓘(ℝ, Eℂ) x)).coeff 0 = constForm 1 := by
      change (GradedEvenForm.single 0 (constForm 1)).coeff 0 = _; simp
    rw [h1, constForm_apply]; simp
  | k + 1 => by
    obtain ⟨γ, hγ, hγ_coeff⟩ := single_one_pow_eq ((SmoothForm.mapCoeff Complex.ofRealCLM τ).1 x) k
    rw [pow_succ, hγ, GradedEvenForm.single_mul_single, GradedEvenForm.single_coeff_self]
    have hcast_id (η : TangentSpace 𝓘(ℝ, Eℂ) x [⋀^Fin (2 * k + 2 * 1)]→L[ℝ] ℂ) :
        castForm (by omega : 2 * k + 2 * 1 = 2 * (k + 1)) η = η := rfl
    have hτx : Complex.ofRealCLM.compContinuousAlternatingMap (τ.1 x) =
        (SmoothForm.mapCoeff Complex.ofRealCLM τ).1 x := by
      ext v; simp [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    rw [hcast_id, ← hγ_coeff, ← mapCoeff_ofReal_wedgePow_eq τ x k, ← hτx, τ.wedgePow_succ k]
    exact ofReal_comp_smoothWedge (τ.wedgePow k) τ x

private lemma wedge_re_wedgePow_apply_eq {p k n : ℕ} (hpkn : p + k = n)
    {Φ : SmoothForm 𝓘(ℝ, Eℂ) M ℂ (2 * p)}
    (hΦ_real : SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.mapCoeff Complex.reCLM Φ) = Φ)
    (τ : SmoothTwoForm 𝓘(ℝ, Eℂ) M) (x : M) (w : Fin (2 * n) → TangentSpace 𝓘(ℝ, Eℂ) x) :
    (SmoothForm.wedge (SmoothForm.mapCoeff Complex.reCLM Φ) (τ.wedgePow k)).1 x
        (w ∘ Fin.cast (by omega : 2 * p + 2 * k = 2 * n)) =
      (((GradedEvenForm.single p (Φ.1 x) *
        (GradedEvenForm.single 1 ((SmoothForm.mapCoeff Complex.ofRealCLM τ).1 x)) ^ k).coeff n)
        w).re := by
  subst hpkn
  let Φℝ := SmoothForm.mapCoeff Complex.reCLM Φ
  let τℂ := (SmoothForm.mapCoeff Complex.ofRealCLM τ).1 x
  obtain ⟨γ, hγ, hγ_coeff⟩ := single_one_pow_eq τℂ k
  have hΦx : Complex.ofRealCLM.compContinuousAlternatingMap (Φℝ.1 x) = Φ.1 x := by
    ext v
    simpa [Φℝ, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] using
      congrArg (fun α : SmoothForm 𝓘(ℝ, Eℂ) M ℂ (2 * p) ↦ α.1 x v) hΦ_real
  have hbridge : Complex.ofRealCLM.compContinuousAlternatingMap
      ((SmoothForm.wedge Φℝ (τ.wedgePow k)).1 x) =
      wedgeC (Φ.1 x) (((GradedEvenForm.single 1 τℂ) ^ k).coeff k) := by
    rw [← hΦx, ← mapCoeff_ofReal_wedgePow_eq τ x k]
    exact ofReal_comp_smoothWedge Φℝ (τ.wedgePow k) x
  rw [hγ, GradedEvenForm.single_mul_single, GradedEvenForm.single_coeff_self, castForm_apply,
    ← hγ_coeff, ← hbridge]
  rfl

variable [FiniteDimensional ℂ Eℂ]

private lemma alternatingMap_eq_zero_of_finrank_lt {m : ℕ} (hm : Module.finrank ℝ Eℂ < m)
    (ζ : Eℂ [⋀^Fin m]→L[ℝ] ℂ) : ζ = 0 := by
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  let b := Module.finBasis ℝ Eℂ
  ext v
  have hv : v = fun a ↦ ∑ j : Fin (Module.finrank ℝ Eℂ), b.repr (v a) j • b j :=
    funext fun a ↦ (b.sum_repr (v a)).symm
  rw [hv]
  have hexp := ζ.toAlternatingMap.toMultilinearMap.map_sum (fun a j ↦ b.repr (v a) j • b j)
  change ζ (fun a ↦ ∑ j : Fin (Module.finrank ℝ Eℂ), b.repr (v a) j • b j) = _ at hexp
  rw [hexp, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hcard : Fintype.card (Fin (Module.finrank ℝ Eℂ)) < Fintype.card (Fin m) := by simpa using hm
  obtain ⟨i, j, hij, hgij⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hz := ζ.toAlternatingMap.map_eq_zero_of_eq (b ∘ g) (congrArg b hgij) hij
  exact (ζ.toAlternatingMap.toMultilinearMap.map_smul_univ
    (fun a ↦ b.repr (v a) (g a)) (b ∘ g)).trans
    (by change _ • ζ.toAlternatingMap (b ∘ g) = 0; rw [hz, smul_zero])

private lemma orientation_complexToReal_reindex_eq {n d : ℕ} (hn : Module.finrank ℂ Eℂ = n)
    (hd : 2 * n = d) (c : Module.Basis (Fin n) ℂ Eℂ) (x : M) :
    have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
    ((c.complexToReal.reindex (complexRealIndexEquiv n)).reindex
        (finCongr hd) : Module.Basis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Eℂ) x)).orientation =
      ((complexManifoldOrientation Eℂ M).reindex
        (finCongr ((congrArg (2 * ·) hn).trans hd))).orientationAt x := by
  subst hn; subst hd
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation]
  change ((c.complexToReal.reindex (complexRealIndexEquiv (Module.finrank ℂ Eℂ))).reindex
      (finCongr rfl)).orientation =
    Orientation.reindex ℝ Eℂ (finCongr rfl) (complexOrientation Eℂ)
  simp only [finCongr_refl, Orientation.reindex_refl, Module.Basis.reindex_refl,
    c.complexOrientation_eq, Module.Basis.orientation_reindex]
  rfl

private lemma apply_nonneg_of_orientation_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {d : ℕ} (f : V [⋀^Fin d]→L[ℝ] ℝ)
    {b₀ b : Module.Basis (Fin d) ℝ V} (hb : b.orientation = b₀.orientation) (h : 0 ≤ f b₀) :
    0 ≤ f b := by
  have key := f.toAlternatingMap.signBasis_mul_apply_eq_abs_det_mul b₀ b
  rw [← hb, Orientation.signBasis_orientation, Units.val_one, Int.cast_one, one_mul] at key
  have key' : f b = |b₀.det b| * f b₀ := key
  rw [key']; exact mul_nonneg (abs_nonneg _) h

private lemma integralTopForm_eq_zero_of_mem_exactForms [CompactSpace M] [T2Space M]
    {d : ℕ} (hd : 1 ≤ d) (o : Manifold.Orientation 𝓘(ℝ, Eℂ) M (Fin d))
    {α : SmoothForm 𝓘(ℝ, Eℂ) M ℝ d} (hα : α ∈ exactForms 𝓘(ℝ, Eℂ) M d) :
    have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
    integralTopForm o α.1 = 0 := by
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [exactForms_succ, LinearMap.mem_range] at hα; obtain ⟨θ, rfl⟩ := hα; rw [mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o (θ.isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

end CompactHelpers

/-- **Vanishing of exact nonnegative `(p,p)`-forms on compact Hermitian-symplectic manifolds**:
if `σ` is a Hermitian-symplectic form on a compact Hausdorff complex manifold `M` and `Φ` is a
`d`-exact strongly nonnegative `(p,p)`-form, then `Φ = 0`. -/
theorem eq_zero_of_isStrongNonnegPPForm_of_isComplexExact
    [FiniteDimensional ℂ Eℂ] [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M} (hσ : IsHermitianSymplecticForm Eℂ σ)
    {p : ℕ} {Φ : SmoothForm 𝓘(ℝ, Eℂ) M ℂ (2 * p)}
    (hΦ_pos : ∀ x : M, IsStrongNonnegPPForm
      ((SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).toEndomorphism x) p (Φ.1 x))
    (hΦ_exact : IsComplexExact Φ) :
    Φ = 0 := by
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  by_cases hM_empty : IsEmpty M
  · ext x; exact hM_empty.elim x
  have : Nonempty M := not_isEmpty_iff.mp hM_empty
  rcases eq_or_ne p 0 with rfl | hp_ne
  · exact (isComplexExact_zero Φ).mp hΦ_exact
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp_ne
  set n := Module.finrank ℂ Eℂ
  have hn : Module.finrank ℂ Eℂ = n := rfl
  have hnR : Module.finrank ℝ Eℂ = 2 * n := _root_.finrank_real_of_complex Eℂ
  by_cases hpn : n < p
  · ext x v
    have hlt : Module.finrank ℝ Eℂ < 2 * p := by omega
    exact congrArg (fun η : Eℂ [⋀^Fin (2 * p)]→L[ℝ] ℂ ↦ η v)
      (alternatingMap_eq_zero_of_finrank_lt hlt (Φ.1 x))
  push Not at hpn
  let k := n - p; have hpkn : p + k = n := by omega
  let d := 2 * p + 2 * k; have hd_eq : 2 * n = d := by omega
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  set L : Eℂ →L[ℝ] Eℂ := Complex.I • ContinuousLinearMap.id ℝ Eℂ
  have hL (v : Eℂ) : L (L v) = -v := by simp [L, smul_smul]
  have hΦ_pos_L (x : M) : IsStrongNonnegPPForm L p (Φ.1 x : Eℂ [⋀^Fin (2 * p)]→L[ℝ] ℂ) := by
    have h := hΦ_pos x; rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at h
    exact h
  let Φℝ : SmoothForm 𝓘(ℝ, Eℂ) M ℝ (2 * p) := SmoothForm.mapCoeff Complex.reCLM Φ
  have hΦ_real : SmoothForm.mapCoeff Complex.ofRealCLM Φℝ = Φ := by
    ext x v
    simp only [Φℝ, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply]
    have him : ((Φ.1 x) v).im = 0 := im_eq_zero_of_isStrongNonnegPPForm (hΦ_pos_L x) v
    exact Complex.ext rfl him.symm
  obtain ⟨α, hα_type, hΩℂ_closed⟩ :=
    (isHermitianSymplecticForm_iff_exists_type_two_zero hσ.isHermitian).mp hσ
  let Ψ := α + SmoothForm.mapCoeff Complex.ofRealCLM σ + conjSmoothForm Eℂ α
  let Ω : SmoothTwoForm 𝓘(ℝ, Eℂ) M := SmoothForm.mapCoeff Complex.reCLM Ψ
  have hΩ_closed : Ω.IsClosed := isClosed_mapCoeff_re hΩℂ_closed
  have hΩ_complex (x : M) : (SmoothForm.mapCoeff Complex.ofRealCLM Ω).1 x =
      α.1 x + (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x + conjForm (α.1 x) := by
    ext v
    simp only [Ω, Ψ, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      Complex.reCLM_apply, Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      conjSmoothForm_apply, conjForm_apply]
    exact Complex.ext (by simp) (by simp)
  have hΦℝ_exact : Φℝ ∈ exactForms 𝓘(ℝ, Eℂ) M (2 * p) := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp1
    obtain ⟨η, hη⟩ := (isComplexExact_succ Φ).mp hΦ_exact
    change SmoothForm.mapCoeff Complex.reCLM Φ ∈ exactForms 𝓘(ℝ, Eℂ) M ((2 * p' + 1) + 1)
    rw [← hη, ← SmoothForm.mextDerivₗ_mapCoeff, exactForms_succ, LinearMap.mem_range]
    exact ⟨SmoothForm.mapCoeff Complex.reCLM η, rfl⟩
  have hΩk_closed : Ω.wedgePow k ∈ closedForms 𝓘(ℝ, Eℂ) M (2 * k) :=
    SmoothForm.wedgePow_mem_closedForms
      ((mem_closedForms 𝓘(ℝ, Eℂ) Ω).mpr (Ω.isClosed_def.mp hΩ_closed)) k
  let Θ : SmoothForm 𝓘(ℝ, Eℂ) M ℝ d := SmoothForm.wedge Φℝ (Ω.wedgePow k)
  let Θσ : SmoothForm 𝓘(ℝ, Eℂ) M ℝ d := SmoothForm.wedge Φℝ (σ.wedgePow k)
  let o : Manifold.Orientation 𝓘(ℝ, Eℂ) M (Fin d) :=
    (complexManifoldOrientation Eℂ M).reindex (finCongr ((congrArg (2 * ·) hn).trans hd_eq))
  have hint_Θ : integralTopForm o Θ.1 = 0 :=
    integralTopForm_eq_zero_of_mem_exactForms hd1 o
      (SmoothForm.wedge_mem_exactForms_of_left_mem hΦℝ_exact hΩk_closed)
  let J := SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
  have hσ_pos_J (x : M) : IsStrongNonnegPPForm (J.toEndomorphism x) 1
      ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x) := by
    rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
    exact isStrongNonnegPPForm_mapCoeff_of_isHermitian hσ.isHermitian x
  let mkBasis (x : M) (c : Module.Basis (Fin n) ℂ Eℂ) :
      Module.Basis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Eℂ) x) :=
    (c.complexToReal.reindex (complexRealIndexEquiv n)).reindex (finCongr hd_eq)
  have hcoe_basis (x : M) (c : Module.Basis (Fin n) ℂ Eℂ) :
      (⇑(mkBasis x c) : Fin d → TangentSpace 𝓘(ℝ, Eℂ) x) =
        interleaveJ (J.toEndomorphism x) (c : Fin n → TangentSpace 𝓘(ℝ, Eℂ) x) ∘
          Fin.cast hd_eq.symm := by
    have h1 : ⇑((c.complexToReal.reindex (complexRealIndexEquiv n)).reindex (finCongr hd_eq)) =
        interleaveJ L c ∘ Fin.cast hd_eq.symm := by
      rw [Module.Basis.coe_reindex, coe_complexToReal_reindex_eq_interleaveJ c]; rfl
    have h2 : interleaveJ (J.toEndomorphism x) (c : Fin n → TangentSpace 𝓘(ℝ, Eℂ) x) =
        interleaveJ L c := by
      rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]; rfl
    rw [h2]; exact h1
  have hpoint_ineq (x : M) (b : Module.Basis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Eℂ) x))
      (hb : b.orientation = o.orientationAt x) :
      0 ≤ Θσ.1 x b ∧ 0 ≤ (Θ - Θσ).1 x b := by
    let c : Module.Basis (Fin n) ℂ Eℂ := Module.finBasisOfFinrankEq ℂ Eℂ hn
    let b₀ : Module.Basis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Eℂ) x) := mkBasis x c
    have hb₀_or : b₀.orientation = o.orientationAt x :=
      orientation_complexToReal_reindex_eq hn hd_eq c x
    let cT : Fin n → TangentSpace 𝓘(ℝ, Eℂ) x := c
    have hineq := gradedEvenForm_hermitianSymplectic_le (J.apply_apply x) hpkn (hΦ_pos x)
      (hσ_pos_J x) (hα_type.apply x) cT
    have hΘσ_b₀ : Θσ.1 x b₀ = (((GradedEvenForm.single p (Φ.1 x) *
        (GradedEvenForm.single 1 ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x)) ^ k).coeff n)
        (interleaveJ (J.toEndomorphism x) cT)).re := by
      change Θσ.1 x (mkBasis x c) = _
      rw [hcoe_basis x c]
      exact wedge_re_wedgePow_apply_eq hpkn hΦ_real σ x (interleaveJ (J.toEndomorphism x) cT)
    have hΘ_b₀ : Θ.1 x b₀ = (((GradedEvenForm.single p (Φ.1 x) *
        (GradedEvenForm.single 1 (α.1 x + (SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x +
          conjForm (α.1 x))) ^ k).coeff n) (interleaveJ (J.toEndomorphism x) cT)).re := by
      change Θ.1 x (mkBasis x c) = _
      rw [hcoe_basis x c, ← hΩ_complex x]
      exact wedge_re_wedgePow_apply_eq hpkn hΦ_real Ω x (interleaveJ (J.toEndomorphism x) cT)
    have hdiff_b₀ : 0 ≤ (Θ - Θσ).1 x b₀ := by
      change 0 ≤ Θ.1 x b₀ - Θσ.1 x b₀; rw [hΘ_b₀, hΘσ_b₀]; exact sub_nonneg.mpr hineq.2
    exact ⟨apply_nonneg_of_orientation_eq (Θσ.1 x) (hb.trans hb₀_or.symm) (hΘσ_b₀ ▸ hineq.1),
      apply_nonneg_of_orientation_eq ((Θ - Θσ).1 x) (hb.trans hb₀_or.symm) hdiff_b₀⟩
  have hint_diff_nonneg : 0 ≤ integralTopForm o (Θ - Θσ).1 :=
    integralTopForm_nonneg o fun x b hb ↦ (hpoint_ineq x b hb).2
  have hint_Θσ_le : integralTopForm o Θσ.1 ≤ 0 := by
    have hΘ_decomp : Θ.1 = Θσ.1 + (Θ - Θσ).1 := by rw [Submodule.coe_sub, add_sub_cancel]
    have hadd := integralTopForm_add_of_compactSpace o
      (Θσ.isSmoothForm.of_le bot_le) ((Θ - Θσ).isSmoothForm.of_le bot_le)
    rw [← hΘ_decomp, hint_Θ] at hadd; linarith
  by_contra hΦ_ne
  have hex_pt : ∃ x₀ : M, (Φ.1 x₀ : Eℂ [⋀^Fin (2 * p)]→L[ℝ] ℂ) ≠ 0 := by
    by_contra hall; push Not at hall; exact hΦ_ne (Subtype.ext (funext hall))
  obtain ⟨x₀, hx₀_ne⟩ := hex_pt
  let c : Module.Basis (Fin n) ℂ Eℂ := Module.finBasisOfFinrankEq ℂ Eℂ hn
  let b₀ : Module.Basis (Fin d) ℝ (TangentSpace 𝓘(ℝ, Eℂ) x₀) := mkBasis x₀ c
  have hb₀_or : b₀.orientation = o.orientationAt x₀ :=
    orientation_complexToReal_reindex_eq hn hd_eq c x₀
  let cT : Fin n → TangentSpace 𝓘(ℝ, Eℂ) x₀ := c
  have hΘσ_pos_x₀ : 0 < Θσ.1 x₀ b₀ := by
    change 0 < Θσ.1 x₀ (mkBasis x₀ c)
    rw [hcoe_basis x₀ c, wedge_re_wedgePow_apply_eq hpkn hΦ_real σ x₀
      (interleaveJ (J.toEndomorphism x₀) cT)]
    let Φ₀ : Eℂ [⋀^Fin (2 * p)]→L[ℝ] ℂ := Φ.1 x₀
    let B₀ : Eℂ [⋀^Fin 2]→L[ℝ] ℝ := σ.1 x₀
    have hinv₀ (a b : Eℂ) : B₀ ![Complex.I • a, Complex.I • b] = B₀ ![a, b] := by
      let aT : TangentSpace 𝓘(ℝ, Eℂ) x₀ := a
      let bT : TangentSpace 𝓘(ℝ, Eℂ) x₀ := b
      have h := SmoothTwoForm.invariant_iff.mp
        (SmoothTwoForm.isRealOneOne_iff.mp hσ.isHermitian.isRealOneOne) x₀ aT bT
      rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply,
        SmoothAlmostComplexStructure.ofComplexManifold_apply,
        SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
      exact h
    have htame₀ (u : Eℂ) (hu : u ≠ 0) : 0 < B₀ ![u, Complex.I • u] := by
      let uT : TangentSpace 𝓘(ℝ, Eℂ) x₀ := u
      have huT : uT ≠ 0 := hu
      have h := SmoothTwoForm.tames_iff.mp hσ.isHermitian.tames x₀ uT huT
      rw [SmoothBundleForm.eval₂_apply, SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
      exact h
    have heq_ec : (((GradedEvenForm.single p (Φ.1 x₀) *
        (GradedEvenForm.single 1 ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x₀)) ^ k).coeff n)
        (interleaveJ (J.toEndomorphism x₀) cT)).re =
      (((GradedEvenForm.single (V := Eℂ) p Φ₀ *
        (GradedEvenForm.single (V := Eℂ) 1
          (Complex.ofRealCLM.compContinuousAlternatingMap B₀)) ^ k).coeff n)
        (interleaveJ L c)).re := by
      have hJ0 : interleaveJ (J.toEndomorphism x₀) cT = interleaveJ L c := by
        rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]; rfl
      have hσ0 : ((SmoothForm.mapCoeff Complex.ofRealCLM σ).1 x₀ : Eℂ [⋀^Fin 2]→L[ℝ] ℂ) =
          Complex.ofRealCLM.compContinuousAlternatingMap B₀ := by
        ext v; simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]; rfl
      rw [hJ0]; exact congrArg (fun η ↦ (((GradedEvenForm.single (V := Eℂ) p Φ₀ *
        (GradedEvenForm.single (V := Eℂ) 1 η) ^ k).coeff n) (interleaveJ L c)).re) hσ0
    rw [heq_ec]
    exact pointwise_hermitian_wedge_pos c hpn hinv₀ htame₀ (hΦ_pos_L x₀) hx₀_ne
  have hint_Θσ_pos : 0 < integralTopForm o Θσ.1 :=
    integralTopForm_pos o (Θσ.isSmoothForm.of_le (by simp)) (isClosed_tsupport _).isCompact
      (fun x b hb ↦ (hpoint_ineq x b hb).1) ⟨x₀, b₀, hb₀_or, hΘσ_pos_x₀⟩
  linarith

/-- Metric-bundled version of `eq_zero_of_isStrongNonnegPPForm_of_isComplexExact`. -/
theorem eq_zero_of_isHermitianSymplecticManifold_of_exact
    [FiniteDimensional ℂ Eℂ] [CompactSpace M] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Eℂ) ∞ Eℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x)]
    (hM : IsHermitianSymplecticManifold Eℂ M)
    {p : ℕ} {Φ : SmoothForm 𝓘(ℝ, Eℂ) M ℂ (2 * p)}
    (hΦ_pos : ∀ x : M, IsStrongNonnegPPForm
      ((SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).toEndomorphism x) p (Φ.1 x))
    (hΦ_exact : IsComplexExact Φ) :
    Φ = 0 :=
  eq_zero_of_isStrongNonnegPPForm_of_isComplexExact hM.2 hΦ_pos hΦ_exact

end Lemma1b

end Papers.arxiv_2410_04791

end
