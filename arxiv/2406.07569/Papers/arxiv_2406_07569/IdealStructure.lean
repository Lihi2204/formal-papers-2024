module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.Prime
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.RingTheory.SimpleRing.Basic
public import Papers.arxiv_2406_07569.LocallyNilpotent
public import TauCeti.Algebra.Lie.UniversalEnveloping.Derivation.Basic
public import TauCeti.RingTheory.Derivation.DifferentialOperator

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases

/-!
# Differential Operators, Ideal Structure, and Simplicity Criteria

This module formalizes Section 1.3 and Section 2 of V. V. Bavula, arXiv:2406.07569v1, under
standard Lean axioms, building on `Papers.arxiv-2406.07569.LocallyNilpotent`:

1. **Differential operators and examples**: identification of $N_\Delta(\mathrm{End}_K(A))$ with
   Grothendieck's $\mathcal{D}(A)$ and its order filtration, subalgebras $A \subseteq R \subseteq
   \mathcal{D}(A)$, the Weyl algebra $A_n$, and $U(\mathfrak{g})$ for nilpotent $\mathfrak{g}$.
2. **Ideal structure and simplicity criteria**: ideal intersection and sandwich-ideal theorems
   for $\Delta$-stable ideals of $N_\Delta(E)$, commutative $A$, subalgebras $A \subseteq R
   \subseteq N_\Delta(E)$, subalgebras $A \subseteq R \subseteq \mathcal{D}(A)$, specialization
   to $\mathcal{D}(A)$, central intersections for $\mathrm{ad}$-locally nilpotent algebras, and
   the $\Xi$-simplicity criterion with its characteristic-zero domain theorem and
   characteristic-`2` counterexample.

## Main declarations

- `Papers.«arxiv-2406.07569».diffOpFiltration`, `Papers.«arxiv-2406.07569».diffOpSubalgebra`,
  `Papers.«arxiv-2406.07569».locNilpotentAlgFiltration_end_eq_diffOpFiltration`,
  `Papers.«arxiv-2406.07569».locNilpotentAlg_end_eq_diffOpSubalgebra`,
  `Papers.«arxiv-2406.07569».weylAlgebra_isLocNilpotentModule`,
  `Papers.«arxiv-2406.07569».uea_isLocNilpotentModule_of_isNilpotent`.
- `Papers.«arxiv-2406.07569».ideal_zero_ne_bot_of_isDeltaStable`,
  `Papers.«arxiv-2406.07569».ideal_zero_ne_bot_of_comm_inner`,
  `Papers.«arxiv-2406.07569».subalgebra_ideal_zero_ne_bot`,
  `Papers.«arxiv-2406.07569».diffOpSubalgebra_ideal_zero_ne_bot`,
  `Papers.«arxiv-2406.07569».isSimpleRing_iff_not_exists_proper_diffOp`,
  `Papers.«arxiv-2406.07569».ideal_meets_center_of_ad_locNilpotent`,
  `Papers.«arxiv-2406.07569».isSimpleRing_adjoin_derivation_iff_isXiSimple`,
  `Papers.«arxiv-2406.07569».isDomain_of_isSimpleRing_adjoin_derivation_charZero`,
  `Papers.«arxiv-2406.07569».charTwo_dualNumbers_adjoin_derivation_isSimpleRing_not_isDomain`.

## Source correspondence

- Source preprint: V. V. Bavula, arXiv:2406.07569v1 (`main.tex` lines 1225–1275, 1355–1424).
- `\label{NDE=CDA}`: `locNilpotentAlgFiltration_end_eq_diffOpFiltration`,
  `locNilpotentAlg_end_eq_diffOpSubalgebra`.
- `\label{B23Dec19}`: `ideal_zero_ne_bot_of_isDeltaStable`,
  `sandwich_ideal_inter_zero_of_isDeltaStable`, `lie_locNilpotentAlgFiltration_one_mem_of_comm`.
- `\label{23Dec19}`: `ideal_zero_ne_bot_of_comm_inner`,
  `not_sandwich_ideal_inter_full_eq_zero_ratPoly`.
- `\label{a23Dec19}`: `subalgebra_locNilpotent`, `subalgebra_ideal_zero_ne_bot`,
  `subalgebra_lie_one_mem_of_comm`.
- `\label{C23Dec19}`: `diffOpSubalgebra_ideal_zero_ne_bot`,
  `diffOpSubalgebra_lie_one_mem_iff_lie_der`.
- `\label{CXA9Jul19}` (1–2): `diffOp_ideal_zero_ne_bot`,
  `isSimpleRing_iff_not_exists_proper_diffOp`.
- `\label{a5Jan20}`: `ideal_meets_center_of_ad_locNilpotent`.
- `\label{aC23Dec19}`: `isSimpleRing_adjoin_derivation_iff_isXiSimple`,
  `isDomain_of_isSimpleRing_adjoin_derivation_charZero`,
  `charTwo_dualNumbers_adjoin_derivation_isSimpleRing_not_isDomain`.

## Formalization notes

- In Theorem `\label{23Dec19}`(1) (`main.tex` line 1253), `$\mathfrak{a}' \cap N_\Delta(E) =
  \mathfrak{a}_0$` omits the subscript `0` on the left; the intended statement is
  `$\mathfrak{a}' \cap N_\Delta(E)_0 = \mathfrak{a}_0$` (witnessed by
  `not_sandwich_ideal_inter_full_eq_zero_ratPoly`).
- In Corollary `\label{aC23Dec19}` (`main.tex` line 1415), `IsDomain A` for Noetherian `A` requires
  characteristic zero; over $\mathbb{F}_2$, $\mathbb{F}_2[X]/(X^2)$ with $\Xi = \{d/dX\}$ is
  Noetherian, $\Xi$-simple, and generates a simple ring, yet is not a domain
  (`charTwo_dualNumbers_adjoin_derivation_isSimpleRing_not_isDomain`).
-/

public section

namespace Papers.arxiv_2406_07569

/-! ### 3. Differential operators (`\label{NDE=CDA}`) and examples -/

section DifferentialOperatorsAndExamples

section DiffOp

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]

/-- Grothendieck's $i$-th differential operator filtration step $\mathcal{D}(A)_i$. -/
abbrev diffOpFiltration (i : ℕ) : Submodule K (Module.End K A) :=
  TauCeti.differentialOperators K A A A i

/-- The algebra of $K$-linear differential operators $\mathcal{D}(A) = \bigcup_{i \ge 0}
\mathcal{D}(A)_i$. -/
@[expose] def diffOpSubalgebra : Subalgebra K (Module.End K A) where
  carrier := {P | ∃ i : ℕ, P ∈ diffOpFiltration K A i}
  mul_mem' := by
    rintro P Q ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, SetLike.mul_mem_graded hi hj⟩
  one_mem' := ⟨0, SetLike.one_mem_graded _⟩
  add_mem' := by
    rintro P Q ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, add_mem
      (TauCeti.differentialOperators_mono (le_max_left i j) hi)
      (TauCeti.differentialOperators_mono (le_max_right i j) hj)⟩
  algebraMap_mem' := fun r ↦
    ⟨0, TauCeti.mem_differentialOperators_zero_iff.mpr fun a x ↦ by
      simp [Algebra.algebraMap_eq_smul_one]⟩

/-- Membership characterization for `diffOpSubalgebra`. -/
@[simp, grind =]
theorem mem_diffOpSubalgebra_iff {P : Module.End K A} :
    P ∈ diffOpSubalgebra K A ↔ ∃ i : ℕ, P ∈ diffOpFiltration K A i := by
  change P ∈ {P | ∃ i : ℕ, P ∈ diffOpFiltration K A i} ↔ _
  rfl

/-- The inner derivations $\Delta = \{\mathrm{ad}_{L_a} \mid a \in A\}$ on $\mathrm{End}_K(A)$.
-/
@[expose] def diffOpInnerSet : Set (Module.End K (Module.End K A)) :=
  Set.range (fun a : A ↦ innerDer (K := K) (Algebra.lmul K A a))

variable {K A}

private lemma innerDer_lmul_eq_neg_smulCommutator (a : A) (P : Module.End K A) :
    innerDer (K := K) (Algebra.lmul K A a) P = - TauCeti.smulCommutator K a P := by
  ext x; simp [innerDer_apply, TauCeti.smulCommutator_apply_apply, smul_eq_mul]

/-- Every member of `diffOpInnerSet K A` is a relative $A$-derivation. -/
lemma isRelDerivation_diffOpInnerSet :
    ∀ δ ∈ diffOpInnerSet K A, IsRelDerivation (Algebra.lmul K A).range δ := by
  rintro _ ⟨a, rfl⟩
  refine isRelDerivation_innerDer_of_commute ?_
  rintro _ ⟨b, rfl⟩
  rw [Commute, SemiconjBy]
  change Algebra.lmul K A a * Algebra.lmul K A b = Algebra.lmul K A b * Algebra.lmul K A a
  rw [← map_mul, ← map_mul, mul_comm]

/-- **Equation (`\label{NDE=CDA}`), filtration level**: $N_\Delta(\mathrm{End}_K(A))_i =
\mathcal{D}(A)_i$. -/
theorem locNilpotentAlgFiltration_end_eq_diffOpFiltration (i : ℕ) :
    locNilpotentAlgFiltration (K := K) (diffOpInnerSet K A) i = diffOpFiltration K A i := by
  induction i with
  | zero =>
    ext P
    rw [mem_locNilpotentAlgFiltration_zero_iff,
      TauCeti.mem_differentialOperators_zero_iff_smulCommutator]
    refine ⟨fun h a ↦ ?_, fun h δ ⟨a, ha⟩ ↦ ?_⟩
    · have h0 := h _ ⟨a, rfl⟩; rwa [innerDer_lmul_eq_neg_smulCommutator, neg_eq_zero] at h0
    · rw [← ha, innerDer_lmul_eq_neg_smulCommutator, h a, neg_zero]
  | succ i ih =>
    ext P
    rw [mem_locNilpotentAlgFiltration_succ_iff, TauCeti.mem_differentialOperators_succ_iff]
    refine ⟨fun h a ↦ ?_, fun h δ ⟨a, ha⟩ ↦ ?_⟩
    · have hm := h _ ⟨a, rfl⟩; rw [ih, innerDer_lmul_eq_neg_smulCommutator] at hm
      exact neg_mem_iff.mp hm
    · rw [← ha, innerDer_lmul_eq_neg_smulCommutator, ih]; exact neg_mem (h a)

/-- **Equation (`\label{NDE=CDA}`)**: $N_\Delta(\mathrm{End}_K(A)) = \mathcal{D}(A)$. -/
theorem locNilpotentAlg_end_eq_diffOpSubalgebra :
    locNilpotentAlg (diffOpInnerSet K A)
      (fun δ hδ ↦ (isRelDerivation_diffOpInnerSet δ hδ).1) = diffOpSubalgebra K A := by
  ext P
  rw [mem_locNilpotentAlg_iff, mem_diffOpSubalgebra_iff]
  simp only [locNilpotentAlgFiltration_end_eq_diffOpFiltration]

/-- $\mathcal{D}(A)_0$ coincides with the range of `Algebra.lmul K A`. -/
theorem diffOpFiltration_zero_eq_range_lmul :
    diffOpFiltration K A 0 = (Algebra.lmul K A).range.toSubmodule := by
  ext P
  rw [TauCeti.mem_differentialOperators_zero_iff]
  refine ⟨fun h ↦ ⟨P 1, LinearMap.ext fun x ↦ ?_⟩, fun ⟨a, ha⟩ b x ↦ ?_⟩
  · simpa [smul_eq_mul, mul_comm] using (h x 1).symm
  · rw [← ha]; simp [smul_eq_mul, mul_left_comm]

/-- For any subalgebra $A \subseteq R \subseteq \mathcal{D}(A)$, $R$ is $\Delta_R$-locally
nilpotent with order filtration $\{R \cap \mathcal{D}(A)_i\}_{i \ge 0}$. -/
theorem subalgebra_diffOp_locNilpotent {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A) :
    let Δ_R : Set (Module.End K R) :=
      {δ | ∃ a : A, δ = innerDer (K := K) (⟨Algebra.lmul K A a, hAR ⟨a, rfl⟩⟩ : R)}
    IsLocNilpotentModule (A := K) (M := R) Δ_R ∧
      ∀ i : ℕ, locNilpotentAlgFiltration (K := K) (E := R) Δ_R i =
        (diffOpFiltration K A i).comap R.val.toLinearMap := by
  intro Δ_R
  have hfilt : ∀ i : ℕ, locNilpotentAlgFiltration (K := K) (E := R) Δ_R i =
      (diffOpFiltration K A i).comap R.val.toLinearMap := by
    intro i
    induction i with
    | zero =>
      ext ⟨P, hP⟩
      rw [mem_locNilpotentAlgFiltration_zero_iff, Submodule.mem_comap, AlgHom.toLinearMap_apply,
        Subalgebra.val_apply, ← locNilpotentAlgFiltration_end_eq_diffOpFiltration 0,
        mem_locNilpotentAlgFiltration_zero_iff]
      exact ⟨fun h δ ⟨a, ha⟩ ↦ ha ▸ congrArg Subtype.val (h _ ⟨a, rfl⟩),
        fun h δ ⟨a, ha⟩ ↦ Subtype.ext (ha ▸ h _ ⟨a, rfl⟩)⟩
    | succ i ih =>
      ext ⟨P, hP⟩
      rw [mem_locNilpotentAlgFiltration_succ_iff, Submodule.mem_comap, AlgHom.toLinearMap_apply,
        Subalgebra.val_apply, ← locNilpotentAlgFiltration_end_eq_diffOpFiltration (i + 1),
        mem_locNilpotentAlgFiltration_succ_iff]
      refine ⟨fun h δ ⟨a, ha⟩ ↦ ?_, fun h δ ⟨a, ha⟩ ↦ ?_⟩
      · have hm := h _ ⟨a, rfl⟩; rw [ih, Submodule.mem_comap] at hm
        rwa [← ha, locNilpotentAlgFiltration_end_eq_diffOpFiltration i]
      · rw [ih, Submodule.mem_comap, AlgHom.toLinearMap_apply, Subalgebra.val_apply, ha,
          innerDer_apply, ← locNilpotentAlgFiltration_end_eq_diffOpFiltration i]
        exact h _ ⟨a, rfl⟩
  refine ⟨?_, hfilt⟩
  rw [isLocNilpotentModule_def, Submodule.eq_top_iff']
  rintro ⟨P, hP⟩
  obtain ⟨i, hi⟩ := (mem_diffOpSubalgebra_iff K A).mp (hRD hP)
  rw [mem_locNilpotentSubmodule_iff]
  refine ⟨i, ?_⟩
  change (⟨P, hP⟩ : R) ∈ locNilpotentAlgFiltration (K := K) (E := R) Δ_R i
  rw [hfilt i, Submodule.mem_comap]
  exact hi

end DiffOp

section WeylExample

/-- Full adjoint derivation set $\{\mathrm{ad}_{X_i}, \mathrm{ad}_{D_i}\}$ on
`WeylAlgebra K (Fin n)`. -/
noncomputable def weylFullDelta (K : Type*) [CommRing K] (n : ℕ) :
    Set (Module.End K (WeylAlgebra K (Fin n))) :=
  Set.range (fun i : Fin n ↦ innerDer (K := K) (WeylAlgebra.X K i)) ∪
    Set.range (fun i : Fin n ↦ innerDer (K := K) (WeylAlgebra.D K i))

/-- Coordinate adjoint set $\{\mathrm{ad}_{X_i} \mid i \in \mathrm{Fin}\; n\}$. -/
noncomputable def weylXDelta (K : Type*) [CommRing K] (n : ℕ) :
    Set (Module.End K (WeylAlgebra K (Fin n))) :=
  Set.range (fun i : Fin n ↦ innerDer (K := K) (WeylAlgebra.X K i))

/-- Differential adjoint set $\{\mathrm{ad}_{D_i} \mid i \in \mathrm{Fin}\; n\}$. -/
noncomputable def weylDDelta (K : Type*) [CommRing K] (n : ℕ) :
    Set (Module.End K (WeylAlgebra K (Fin n))) :=
  Set.range (fun i : Fin n ↦ innerDer (K := K) (WeylAlgebra.D K i))

private lemma isLocNilpotentEnd_innerDer_of_generators {K E : Type*} [CommRing K] [Ring E]
    [Algebra K E] {a : E} (s : Set E) (hs : Algebra.adjoin K s = ⊤)
    (hgen : ∀ g ∈ s, ∃ k : ℕ, (innerDer (K := K) a ^ k) g = 0) :
    IsLocNilpotentEnd (innerDer (K := K) a) := by
  rw [isLocNilpotentEnd_iff_exists_pow]
  intro w
  have hw : w ∈ Algebra.adjoin K s := hs ▸ Algebra.mem_top
  induction hw using Algebra.adjoin_induction with
  | mem g hg => exact hgen g hg
  | algebraMap r => exact ⟨1, by rw [pow_one, innerDer_apply, Algebra.commutes, sub_self]⟩
  | add u v _ _ ihu ihv =>
    obtain ⟨m, hm⟩ := ihu; obtain ⟨n, hn⟩ := ihv
    exact ⟨max m n, by
      rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hm,
        Module.End.pow_map_zero_of_le (le_max_right _ _) hn, add_zero]⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨m, hm⟩ := ihu; obtain ⟨n, hn⟩ := ihv
    refine ⟨m + n, ?_⟩
    rw [derivation_pow_mul (innerDer_leibniz a)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : m ≤ k
    · rw [Module.End.pow_map_zero_of_le hk hm, zero_mul, smul_zero]
    · rw [Module.End.pow_map_zero_of_le (show n ≤ m + n - k by omega) hn, mul_zero, smul_zero]

private lemma innerDer_commute_of_commutator_central {K E : Type*} [CommRing K] [Ring E]
    [Algebra K E] {a b : E} (hab : a * b - b * a ∈ Subalgebra.center K E) :
    Commute (innerDer (K := K) a) (innerDer (K := K) b) := by
  ext w
  simp only [mul_apply_eq_comp, innerDer_apply, mul_sub, sub_mul, mul_assoc]
  have hcomm := (Subalgebra.mem_center_iff.mp hab w).symm
  simp only [sub_mul, mul_sub, mul_assoc] at hcomm
  have hdiff : (a * (b * w) - a * (w * b) - (b * (w * a) - w * (b * a))) -
      (b * (a * w) - b * (w * a) - (a * (w * b) - w * (a * b))) =
      (a * (b * w) - b * (a * w)) - (w * (a * b) - w * (b * a)) := by
    abel
  rw [← sub_eq_zero, hdiff, hcomm, sub_self]

/-- The Weyl algebra `WeylAlgebra K (Fin n)` is $\Delta$-locally nilpotent for each of
`weylFullDelta K n`, `weylXDelta K n`, and `weylDDelta K n`, with constants equal to its center.
-/
theorem weylAlgebra_isLocNilpotentModule (K : Type*) [CommRing K] (n : ℕ) :
    IsLocNilpotentModule (weylFullDelta K n) ∧ IsLocNilpotentModule (weylXDelta K n) ∧
      IsLocNilpotentModule (weylDDelta K n) ∧
      algConstants (weylFullDelta K n)
        (fun _ hδ ↦ by rcases hδ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact innerDer_leibniz _) =
        Subalgebra.center K (WeylAlgebra K (Fin n)) := by
  have hfull_comm : (weylFullDelta K n).Pairwise Commute := by
    rintro δ₁ h₁ δ₂ h₂ -
    rcases h₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases h₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact innerDer_commute_of_commutator_central
        (by rw [WeylAlgebra.X_mul_X, sub_self]; exact zero_mem _)
    · refine innerDer_commute_of_commutator_central ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [show WeylAlgebra.X K i * WeylAlgebra.D K i -
            WeylAlgebra.D K i * WeylAlgebra.X K i = -1 by
          rw [WeylAlgebra.D_mul_X_self]; abel]; exact neg_mem (one_mem _)
      · rw [(WeylAlgebra.commute_D_X_of_ne hij.symm).symm.eq, sub_self]; exact zero_mem _
    · refine innerDer_commute_of_commutator_central ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [WeylAlgebra.D_mul_X_sub_X_mul_D_self]; exact one_mem _
      · rw [WeylAlgebra.D_mul_X_of_ne hij, sub_self]; exact zero_mem _
    · exact innerDer_commute_of_commutator_central
        (by rw [WeylAlgebra.D_mul_D, sub_self]; exact zero_mem _)
  have hnil_X : ∀ i : Fin n, IsLocNilpotentEnd (innerDer (K := K) (WeylAlgebra.X K i)) := fun i ↦
    isLocNilpotentEnd_innerDer_of_generators (WeylAlgebra.generators K (Fin n))
      (WeylAlgebra.adjoin_generators_eq_top K (Fin n)) fun g hg ↦ by
        rcases WeylAlgebra.mem_generators_iff.mp hg with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨1, by rw [pow_one, innerDer_apply, WeylAlgebra.X_mul_X, sub_self]⟩
        · rcases eq_or_ne i j with rfl | hij
          · have h1 : innerDer (K := K) (WeylAlgebra.X K i) (WeylAlgebra.D K i) = -1 := by
              rw [innerDer_apply, WeylAlgebra.D_mul_X_self]; abel
            exact ⟨2, by rw [pow_two, mul_apply_eq_comp, h1, innerDer_apply, mul_neg_one,
              neg_one_mul, sub_self]⟩
          · exact ⟨1, by rw [pow_one, innerDer_apply,
              (WeylAlgebra.commute_D_X_of_ne hij.symm).symm.eq, sub_self]⟩
  have hnil_D : ∀ i : Fin n, IsLocNilpotentEnd (innerDer (K := K) (WeylAlgebra.D K i)) := fun i ↦
    isLocNilpotentEnd_innerDer_of_generators (WeylAlgebra.generators K (Fin n))
      (WeylAlgebra.adjoin_generators_eq_top K (Fin n)) fun g hg ↦ by
        rcases WeylAlgebra.mem_generators_iff.mp hg with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rcases eq_or_ne i j with rfl | hij
          · have h1 : innerDer (K := K) (WeylAlgebra.D K i) (WeylAlgebra.X K i) = 1 := by
              rw [innerDer_apply, WeylAlgebra.D_mul_X_sub_X_mul_D_self]
            exact ⟨2, by rw [pow_two, mul_apply_eq_comp, h1, innerDer_apply, mul_one,
              one_mul, sub_self]⟩
          · exact ⟨1, by rw [pow_one, innerDer_apply, WeylAlgebra.D_mul_X_of_ne hij, sub_self]⟩
        · exact ⟨1, by rw [pow_one, innerDer_apply, WeylAlgebra.D_mul_D, sub_self]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change IsLocNilpotentModule (Set.range (fun i : Fin n ↦ innerDer (WeylAlgebra.X K i)) ∪
        Set.range (fun i : Fin n ↦ innerDer (WeylAlgebra.D K i)))
    rw [isLocNilpotentModule_iff_forall_isLocNilpotentEnd_of_finite
      ((Set.finite_range _).union (Set.finite_range _)) hfull_comm]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> [exact hnil_X i; exact hnil_D i]
  · change IsLocNilpotentModule (Set.range fun i : Fin n ↦ innerDer (WeylAlgebra.X K i))
    rw [isLocNilpotentModule_iff_forall_isLocNilpotentEnd_of_finite (Set.finite_range _)
      (hfull_comm.mono Set.subset_union_left)]
    rintro _ ⟨i, rfl⟩; exact hnil_X i
  · change IsLocNilpotentModule (Set.range fun i : Fin n ↦ innerDer (WeylAlgebra.D K i))
    rw [isLocNilpotentModule_iff_forall_isLocNilpotentEnd_of_finite (Set.finite_range _)
      (hfull_comm.mono Set.subset_union_right)]
    rintro _ ⟨i, rfl⟩; exact hnil_D i
  · ext w
    rw [mem_algConstants_iff, Subalgebra.mem_center_iff]
    refine ⟨fun h b ↦ ?_, fun h δ hδ ↦ ?_⟩
    · have hb : b ∈ Algebra.adjoin K (WeylAlgebra.generators K (Fin n)) :=
        WeylAlgebra.adjoin_generators_eq_top K (Fin n) ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem g hg =>
        rcases WeylAlgebra.mem_generators_iff.mp hg with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact sub_eq_zero.mp (h _ (Set.mem_union_left _ ⟨i, rfl⟩))
        · exact sub_eq_zero.mp (h _ (Set.mem_union_right _ ⟨i, rfl⟩))
      | algebraMap r => exact Algebra.commutes r w
      | add _ _ _ _ hx hy => rw [mul_add, add_mul, hx, hy]
      | mul _ _ _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    · rcases hδ with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact sub_eq_zero.mpr (h (WeylAlgebra.X K i))
      · exact sub_eq_zero.mpr (h (WeylAlgebra.D K i))

end WeylExample

section NilpotentLieExample

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Adjoint derivation set $\{\mathrm{ad}_{\iota(x)} \mid x \in L\}$ on
`UniversalEnvelopingAlgebra K L`. -/
noncomputable def ueaAdDelta (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    Set (Module.End K (UniversalEnvelopingAlgebra K L)) :=
  Set.range (fun x : L ↦ innerDer (K := K) (UniversalEnvelopingAlgebra.ι K x))

private lemma uea_word_prod_ι_mem_lcs (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    ∀ (m : ℕ) (w : List (Module.End K (UniversalEnvelopingAlgebra K L))),
      w.length = m → (∀ δ ∈ w, δ ∈ ueaAdDelta K L) → ∀ y : L,
      ∃ z ∈ LieModule.lowerCentralSeries K L L m,
        w.prod (UniversalEnvelopingAlgebra.ι K y) = UniversalEnvelopingAlgebra.ι K z := by
  intro m
  induction m with
  | zero =>
    intro w hlen _ y
    rw [List.length_eq_zero_iff.mp hlen, List.prod_nil]; exact ⟨y, by simp, rfl⟩
  | succ m ih =>
    intro w hlen hw y
    cases w with
    | nil => simp at hlen
    | cons δ ws =>
      obtain ⟨x, rfl⟩ := hw δ List.mem_cons_self
      obtain ⟨z, hz, hprod⟩ := ih ws (by simpa using hlen)
        (fun γ hγ ↦ hw γ (List.mem_cons_of_mem _ hγ)) y
      refine ⟨⁅x, z⁆, LieModule.lowerCentralSeries_succ K L L m ▸
        LieSubmodule.lie_mem_lie (by trivial) hz, ?_⟩
      rw [List.prod_cons, mul_apply_eq_comp, hprod, innerDer_apply,
        ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie]

/-- The universal enveloping algebra of any nilpotent Lie algebra is $\Delta$-locally nilpotent for
`ueaAdDelta K L`, with constants equal to its center. -/
theorem uea_isLocNilpotentModule_of_isNilpotent (K L : Type*) [CommRing K] [LieRing L]
    [LieAlgebra K L] [LieRing.IsNilpotent L] :
    IsLocNilpotentModule (ueaAdDelta K L) ∧
      algConstants (ueaAdDelta K L) (by rintro _ ⟨_, rfl⟩; exact innerDer_leibniz _) =
        Subalgebra.center K (UniversalEnvelopingAlgebra K L) := by
  have hder : ∀ δ ∈ ueaAdDelta K L, ∀ u v : UniversalEnvelopingAlgebra K L,
      δ (u * v) = δ u * v + u * δ v := by rintro _ ⟨x, rfl⟩; exact innerDer_leibniz _
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent K L L
  have htop : locNilpotentAlg (ueaAdDelta K L) hder = ⊤ := by
    rw [eq_top_iff, ← TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι K L, Algebra.adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    refine mem_locNilpotentAlg_iff.mpr ⟨k, fun T hT ↦ ?_⟩
    obtain ⟨w, hlen, hw, rfl⟩ := mem_endSetPow_iff.mp hT
    obtain ⟨z, hz, hprod⟩ := uea_word_prod_ι_mem_lcs K L (k + 1) w hlen hw y
    have hzk := LieModule.antitone_lowerCentralSeries K L L (Nat.le_succ k) hz
    rw [hk, LieSubmodule.mem_bot] at hzk
    rw [hprod, hzk, map_zero]
  refine ⟨?_, ?_⟩
  · rw [isLocNilpotentModule_def, ← locNilpotentAlg_def (ueaAdDelta K L) hder, htop]; rfl
  · ext u
    rw [mem_algConstants_iff,
      TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι K L]
    refine ⟨fun h x ↦ ?_, fun h δ ⟨x, hx⟩ ↦ ?_⟩
    · rw [LieRing.of_associative_ring_bracket, ← neg_eq_zero]
      have h0 : innerDer (K := K) (UniversalEnvelopingAlgebra.ι K x) u = 0 := h _ ⟨x, rfl⟩
      rw [innerDer_apply] at h0; rw [← h0]; abel
    · rw [← hx, innerDer_apply, ← LieRing.of_associative_ring_bracket, ← neg_eq_zero,
        ← lie_skew, neg_neg]
      exact h x

end NilpotentLieExample

end DifferentialOperatorsAndExamples

/-! ### 4. Ideal structure theorems and corollaries -/

section IdealStructure

variable {K E : Type*} [CommRing K] [Ring E] [Algebra K E]

/-- A two-sided ideal `I` of $N_\Delta(E)$ is $\Delta$-stable (`IsDeltaStableIdeal`). -/
@[expose] def IsDeltaStableIdeal (Δ : Set (Module.End K E))
    (hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y)
    (I : TwoSidedIdeal (locNilpotentAlg Δ hΔ)) : Prop :=
  ∀ δ (hδ : δ ∈ Δ), ∀ x ∈ I, restrictDerToLocNilpotentAlg hΔ δ hδ x ∈ I

/-- For any nonzero $\Delta$-stable two-sided ideal $\mathfrak{a}$ of $N_\Delta(E)$,
$\mathfrak{a}_0 = \mathfrak{a} \cap N_\Delta(E)_0 \neq \bot$. -/
theorem ideal_zero_ne_bot_of_isDeltaStable {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y}
    {a : TwoSidedIdeal (locNilpotentAlg Δ hΔ)} (ha_ne : a ≠ ⊥)
    (ha_st : IsDeltaStableIdeal Δ hΔ a) :
    a.comap (locNilpotentAlgZeroSubalgebra Δ hΔ).val.toRingHom ≠ ⊥ := by
  have hword : ∀ (w : List (Module.End K E)), (∀ δ ∈ w, δ ∈ Δ) →
      ∀ x ∈ a, ∃ hx : w.prod (x : E) ∈ locNilpotentAlg Δ hΔ,
        (⟨w.prod (x : E), hx⟩ : locNilpotentAlg Δ hΔ) ∈ a := by
    intro w hw x hx
    induction w generalizing x with
    | nil => exact ⟨x.2, hx⟩
    | cons δ ws ih =>
      have hδ : δ ∈ Δ := hw δ List.mem_cons_self
      obtain ⟨hx_ws, hmem_ws⟩ := ih (fun γ hγ ↦ hw γ (List.mem_cons_of_mem δ hγ)) x hx
      have hstep := ha_st δ hδ ⟨ws.prod (x : E), hx_ws⟩ hmem_ws
      refine ⟨(restrictDerToLocNilpotentAlg hΔ δ hδ ⟨ws.prod (x : E), hx_ws⟩).2, ?_⟩
      convert hstep using 1
      apply Subtype.ext
      simp [List.prod_cons, mul_apply_eq_comp]
  have hex_x : ∃ x : locNilpotentAlg Δ hΔ, x ∈ a ∧ x ≠ 0 := by
    by_contra! hall
    apply ha_ne
    ext y
    rw [TwoSidedIdeal.mem_bot]
    exact ⟨fun hy ↦ hall y hy, fun hy ↦ hy ▸ a.zero_mem⟩
  obtain ⟨x, hxa, hx0⟩ := hex_x
  let n := sInf {i : ℕ | (x : E) ∈ locNilpotentAlgFiltration (K := K) Δ i}
  have hn_mem : (x : E) ∈ locNilpotentAlgFiltration (K := K) Δ n :=
    Nat.sInf_mem (show {i : ℕ | (x : E) ∈ locNilpotentAlgFiltration (K := K) Δ i}.Nonempty from
      mem_locNilpotentAlg_iff.mp x.2)
  rcases eq_or_ne n 0 with hn0 | hn_pos
  · intro hbot
    have hx_sub : x ∈ locNilpotentAlgZeroSubalgebra Δ hΔ :=
      mem_locNilpotentAlgZeroSubalgebra_iff.mpr (hn0 ▸ hn_mem)
    have hmem : (⟨x, hx_sub⟩ : locNilpotentAlgZeroSubalgebra Δ hΔ) ∈
        a.comap (locNilpotentAlgZeroSubalgebra Δ hΔ).val.toRingHom := hxa
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    exact hx0 (congrArg Subtype.val hmem)
  · have hm_not : (x : E) ∉ locNilpotentAlgFiltration (K := K) Δ (n - 1) := fun hm ↦ by
      have : n ≤ n - 1 := Nat.sInf_le hm; omega
    rw [mem_locNilpotentAlgFiltration_iff] at hm_not
    push Not at hm_not
    obtain ⟨T, hT, hTx⟩ := hm_not
    obtain ⟨w, hlen, hw, rfl⟩ := mem_endSetPow_iff.mp hT
    rw [show n - 1 + 1 = n by omega] at hlen
    obtain ⟨hxw, hmemw⟩ := hword w hw x hxa
    have hN0 : w.prod (x : E) ∈ locNilpotentAlgFiltration (K := K) Δ 0 := by
      rw [mem_locNilpotentAlgFiltration_zero_iff]
      intro δ hδ
      simpa [mul_apply_eq_comp] using hn_mem (δ * w.prod)
        ⟨δ, hδ, w.prod, mem_endSetPow_iff.mpr ⟨w, hlen, hw, rfl⟩, rfl⟩
    intro hbot
    have hmem : (⟨⟨w.prod (x : E), hxw⟩, mem_locNilpotentAlgZeroSubalgebra_iff.mpr hN0⟩ :
        locNilpotentAlgZeroSubalgebra Δ hΔ) ∈
        a.comap (locNilpotentAlgZeroSubalgebra Δ hΔ).val.toRingHom := hmemw
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    exact hTx (congrArg (fun z : locNilpotentAlgZeroSubalgebra Δ hΔ ↦ (z.1 : E)) hmem)

/-- The sandwich ideal $\mathfrak{a}' = N_\Delta(E) \mathfrak{a}_0 N_\Delta(E)$ satisfies
$\mathfrak{a}' \neq \bot$, $\mathfrak{a}' \le \mathfrak{a}$, and
$\mathfrak{a}' \cap N_\Delta(E)_0 = \mathfrak{a}_0$. -/
theorem sandwich_ideal_inter_zero_of_isDeltaStable {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y}
    {a : TwoSidedIdeal (locNilpotentAlg Δ hΔ)} (ha_ne : a ≠ ⊥)
    (ha_st : IsDeltaStableIdeal Δ hΔ a) :
    let N₀ := locNilpotentAlgZeroSubalgebra Δ hΔ
    let a₀ : TwoSidedIdeal N₀ := a.comap N₀.val.toRingHom
    let a' : TwoSidedIdeal (locNilpotentAlg Δ hΔ) := a₀.map N₀.val.toRingHom
    a' ≠ ⊥ ∧ a' ≤ a ∧ a'.comap N₀.val.toRingHom = a₀ := by
  intro N₀ a₀ a'
  have ha₀_ne := ideal_zero_ne_bot_of_isDeltaStable ha_ne ha_st
  have ha'le : a' ≤ a := TwoSidedIdeal.span_le.mpr fun _ ⟨_, hy, h⟩ ↦ h ▸ hy
  have ha0_le : a₀ ≤ a'.comap N₀.val.toRingHom := fun y hy ↦ by
    rw [TwoSidedIdeal.mem_comap]
    exact TwoSidedIdeal.subset_span ⟨y, hy, rfl⟩
  refine ⟨fun hb ↦ ha₀_ne (le_bot_iff.mp fun y hy ↦ ?_), ha'le,
    le_antisymm (fun x hx ↦ ha'le hx) ha0_le⟩
  have h1 := ha0_le hy
  rw [hb, TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot] at h1
  exact (TwoSidedIdeal.mem_bot _).mpr (Subtype.ext h1)

/-- If $N_\Delta(E)_0$ is commutative and $\mathfrak{a}$ is $\Delta$-stable, then
$[N_\Delta(E)_1, \mathfrak{a}_0] \subseteq \mathfrak{a}_0$. -/
theorem lie_locNilpotentAlgFiltration_one_mem_of_comm {Δ : Set (Module.End K E)}
    {hΔ : ∀ δ ∈ Δ, ∀ x y : E, δ (x * y) = δ x * y + x * δ y}
    (hcomm : ∀ x y : locNilpotentAlgZeroSubalgebra Δ hΔ, Commute x y)
    {a : TwoSidedIdeal (locNilpotentAlg Δ hΔ)} (_ : IsDeltaStableIdeal Δ hΔ a)
    {u : locNilpotentAlg Δ hΔ} (hu : u ∈ locNilpotentSubalgFiltration Δ hΔ 1)
    {x : locNilpotentAlgZeroSubalgebra Δ hΔ}
    (hx : x ∈ a.comap (locNilpotentAlgZeroSubalgebra Δ hΔ).val.toRingHom) :
    ∃ hux : u * (x : locNilpotentAlg Δ hΔ) - (x : locNilpotentAlg Δ hΔ) * u ∈
        locNilpotentAlgZeroSubalgebra Δ hΔ,
      (⟨u * (x : locNilpotentAlg Δ hΔ) - (x : locNilpotentAlg Δ hΔ) * u, hux⟩ :
          locNilpotentAlgZeroSubalgebra Δ hΔ) ∈
        a.comap (locNilpotentAlgZeroSubalgebra Δ hΔ).val.toRingHom := by
  have hux : u * (x : locNilpotentAlg Δ hΔ) - (x : locNilpotentAlg Δ hΔ) * u ∈
      locNilpotentAlgZeroSubalgebra Δ hΔ := by
    rw [mem_locNilpotentAlgZeroSubalgebra_iff, mem_locNilpotentAlgFiltration_zero_iff]
    intro δ hδ
    have hδx := apply_eq_zero_of_mem_locNilpotentAlgFiltration_zero
      (mem_locNilpotentAlgZeroSubalgebra_iff.mp x.2) hδ
    have hδu0 := apply_mem_locNilpotentAlgFiltration_of_succ hu hδ
    let du : locNilpotentAlgZeroSubalgebra Δ hΔ :=
      ⟨⟨δ (u : E), mem_locNilpotentAlg_iff.mpr ⟨0, hδu0⟩⟩,
        mem_locNilpotentAlgZeroSubalgebra_iff.mpr hδu0⟩
    have hcom : δ (u : E) * ((x : locNilpotentAlg Δ hΔ) : E) =
        ((x : locNilpotentAlg Δ hΔ) : E) * δ (u : E) :=
      congrArg (fun z : locNilpotentAlgZeroSubalgebra Δ hΔ ↦ (z.1 : E)) (hcomm du x).eq
    change δ ((u : E) * ((x : locNilpotentAlg Δ hΔ) : E) -
      ((x : locNilpotentAlg Δ hΔ) : E) * (u : E)) = 0
    rw [map_sub, hΔ δ hδ (u : E) _, hΔ δ hδ _ (u : E), hδx, mul_zero, zero_mul, add_zero, zero_add,
      hcom, sub_self]
  exact ⟨hux, a.sub_mem (a.mul_mem_left u x.1 hx) (a.mul_mem_right x.1 u hx)⟩

private lemma comap_equiv_ne_bot {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {I : TwoSidedIdeal S} (hI : I ≠ ⊥) : I.comap e.toRingHom ≠ ⊥ := by
  intro hbot
  apply hI
  ext x
  have hmem : e.symm x ∈ I.comap e.toRingHom ↔ x ∈ I := by simp [TwoSidedIdeal.mem_comap]
  rw [← hmem, hbot, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot, e.symm.map_eq_zero_iff]

section CommInner

variable {A : Subalgebra K E} (hA : ∀ x ∈ A, ∀ y ∈ A, Commute x y) (A' : Set E) (hA' : A' ⊆ A)

/-- The set of inner derivations $\Delta = \{\mathrm{ad}_a \mid a \in A'\}$. -/
@[expose] def commInnerSet : Set (Module.End K E) :=
  {δ | ∃ a ∈ A', δ = innerDer (K := K) a}

/-- Every member of `commInnerSet A'` satisfies the Leibniz rule. -/
lemma commInnerSet_leibniz :
    ∀ δ ∈ commInnerSet (K := K) A', ∀ x y : E, δ (x * y) = δ x * y + x * δ y := by
  rintro _ ⟨a, -, rfl⟩; exact innerDer_leibniz a

include hA hA' in
/-- For commutative $A \subseteq E$ and $A' \subseteq A$, $\Delta \subseteq \mathrm{Der}_A(E)$,
$E^\Delta = C_E(A')$, $A \le N_\Delta(E)$, and every two-sided ideal of $N_\Delta(E)$ is
$\Delta$-stable. -/
theorem commInner_setup :
    (∀ δ ∈ commInnerSet (K := K) A', IsRelDerivation A δ) ∧
      algConstants (commInnerSet (K := K) A') (commInnerSet_leibniz A') =
        Subalgebra.centralizer K A' ∧
      A ≤ locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A') ∧
      ∀ a : TwoSidedIdeal (locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A')),
        IsDeltaStableIdeal (commInnerSet (K := K) A') (commInnerSet_leibniz A') a := by
  have hrel : ∀ δ ∈ commInnerSet (K := K) A', IsRelDerivation A δ := by
    rintro _ ⟨a, ha, rfl⟩
    exact isRelDerivation_innerDer_of_commute fun x hx ↦ hA a (hA' ha) x hx
  have hcent : algConstants (commInnerSet (K := K) A') (commInnerSet_leibniz A') =
      Subalgebra.centralizer K A' := by
    ext e
    rw [mem_algConstants_iff, Subalgebra.mem_centralizer_iff]
    refine ⟨fun h a ha ↦ sub_eq_zero.mp (h _ ⟨a, ha, rfl⟩), fun h δ ⟨a, ha, hδ⟩ ↦ ?_⟩
    rw [hδ, innerDer_apply, h a ha, sub_self]
  have hsub := subalgebra_le_locNilpotentAlg hrel
  refine ⟨hrel, hcent, hsub, fun I δ hδ x hx ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := hδ
  have haN := hsub (hA' ha)
  have heq : restrictDerToLocNilpotentAlg (commInnerSet_leibniz A')
      (innerDer (K := K) a) ⟨a, ha, rfl⟩ x = ⟨a, haN⟩ * x - x * ⟨a, haN⟩ := rfl
  rw [heq]
  exact I.sub_mem (I.mul_mem_left ⟨a, haN⟩ x hx) (I.mul_mem_right x ⟨a, haN⟩ hx)

include hA hA' in
/-- For commutative $A \subseteq E$, $A' \subseteq A$, and any nonzero two-sided ideal
$\mathfrak{a}$ of $N_\Delta(E)$, $\mathfrak{a}_0 = \mathfrak{a} \cap N_\Delta(E)_0 \neq \bot$ and
$\mathfrak{a}' \cap N_\Delta(E)_0 = \mathfrak{a}_0$. -/
theorem ideal_zero_ne_bot_of_comm_inner
    {a : TwoSidedIdeal (locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A'))}
    (ha_ne : a ≠ ⊥) :
    let N₀ := locNilpotentAlgZeroSubalgebra (commInnerSet (K := K) A') (commInnerSet_leibniz A')
    let a₀ : TwoSidedIdeal N₀ := a.comap N₀.val.toRingHom
    let a' : TwoSidedIdeal (locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A')) :=
      a₀.map N₀.val.toRingHom
    a₀ ≠ ⊥ ∧ a' ≠ ⊥ ∧ a' ≤ a ∧ a'.comap N₀.val.toRingHom = a₀ := by
  intro N₀ a₀ a'
  have ha_st := (commInner_setup hA A' hA').2.2.2 a
  obtain ⟨h1, h2, h3⟩ := sandwich_ideal_inter_zero_of_isDeltaStable ha_ne ha_st
  exact ⟨ideal_zero_ne_bot_of_isDeltaStable ha_ne ha_st, h1, h2, h3⟩

include hA hA' in
/-- If $N_\Delta(E)_0 = C_E(A')$ is commutative, then
$[N_\Delta(E)_1, \mathfrak{a}_0] \subseteq \mathfrak{a}_0$. -/
theorem comm_inner_lie_one_mem_of_comm
    (hcomm : ∀ x y : locNilpotentAlgZeroSubalgebra (commInnerSet (K := K) A')
      (commInnerSet_leibniz A'), Commute x y)
    {a : TwoSidedIdeal (locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A'))}
    {u : locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A')}
    (hu : u ∈ locNilpotentSubalgFiltration (commInnerSet (K := K) A')
      (commInnerSet_leibniz A') 1)
    {x : locNilpotentAlgZeroSubalgebra (commInnerSet (K := K) A') (commInnerSet_leibniz A')}
    (hx : x ∈ a.comap (locNilpotentAlgZeroSubalgebra (commInnerSet (K := K) A')
      (commInnerSet_leibniz A')).val.toRingHom) :
    ∃ hux : u * (x : locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A')) -
        (x : locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A')) * u ∈
        locNilpotentAlgZeroSubalgebra (commInnerSet (K := K) A') (commInnerSet_leibniz A'),
      (⟨u * (x : locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A')) -
          (x : locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A')) * u,
          hux⟩ :
          locNilpotentAlgZeroSubalgebra (commInnerSet (K := K) A')
            (commInnerSet_leibniz A')) ∈
        a.comap (locNilpotentAlgZeroSubalgebra (commInnerSet (K := K) A')
          (commInnerSet_leibniz A')).val.toRingHom :=
  lie_locNilpotentAlgFiltration_one_mem_of_comm hcomm
    ((commInner_setup hA A' hA').2.2.2 a) hu hx

end CommInner

/-- Inner derivations on `Module.End ℚ (Polynomial ℚ)` used for the sandwich-ideal
counterexample. -/
noncomputable abbrev ratPolyDiffOpDelta :
    Set (Module.End ℚ (Module.End ℚ (Polynomial ℚ))) :=
  diffOpInnerSet ℚ (Polynomial ℚ)

/-- Every derivation in `ratPolyDiffOpDelta` satisfies the Leibniz rule. -/
lemma ratPolyDiffOpDelta_leibniz :
    ∀ δ ∈ ratPolyDiffOpDelta, ∀ x y : Module.End ℚ (Polynomial ℚ),
      δ (x * y) = δ x * y + x * δ y :=
  fun δ hδ ↦ (isRelDerivation_diffOpInnerSet δ hδ).1

/-- Subalgebra $N_\Delta(E)$ for $E = \mathrm{End}_{\mathbb{Q}}(\mathbb{Q}[X])$. -/
noncomputable abbrev ratPolyLocNilpotentAlg :
    Subalgebra ℚ (Module.End ℚ (Polynomial ℚ)) :=
  locNilpotentAlg ratPolyDiffOpDelta ratPolyDiffOpDelta_leibniz

/-- Zero-order subalgebra $N_\Delta(E)_0$ for $E = \mathrm{End}_{\mathbb{Q}}(\mathbb{Q}[X])$. -/
noncomputable abbrev ratPolyLocNilpotentZeroAlg :
    Subalgebra ℚ ratPolyLocNilpotentAlg :=
  locNilpotentAlgZeroSubalgebra ratPolyDiffOpDelta ratPolyDiffOpDelta_leibniz

/-- **Erratum witness for `\label{23Dec19}`(1)**: on $E = \mathrm{End}_{\mathbb{Q}}
(\mathbb{Q}[X])$ with $A = A' = \mathbb{Q}[X]$ and $\mathfrak{a} = \top$,
$\mathfrak{a}' = N_\Delta(E) \mathfrak{a}_0 N_\Delta(E) = \top$ contains $\frac{d}{dX} \notin
N_\Delta(E)_0$. -/
theorem not_sandwich_ideal_inter_full_eq_zero_ratPoly :
    let a : TwoSidedIdeal ratPolyLocNilpotentAlg := ⊤
    let a₀ : TwoSidedIdeal ratPolyLocNilpotentZeroAlg :=
      a.comap ratPolyLocNilpotentZeroAlg.val.toRingHom
    let a' : TwoSidedIdeal ratPolyLocNilpotentAlg :=
      a₀.map ratPolyLocNilpotentZeroAlg.val.toRingHom
    ∃ d : ratPolyLocNilpotentAlg, d ∈ a' ∧ d ∉ ratPolyLocNilpotentZeroAlg := by
  intro a a₀ a'
  let derD : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ) := Polynomial.derivative'
  let der : Module.End ℚ (Polynomial ℚ) := derD.toLinearMap
  have hder_diff : der ∈ diffOpFiltration ℚ (Polynomial ℚ) 1 := derD.mem_differentialOperators_one
  have hder_N : der ∈ ratPolyLocNilpotentAlg := by
    have h1 : der ∈ diffOpSubalgebra ℚ (Polynomial ℚ) :=
      (mem_diffOpSubalgebra_iff ℚ (Polynomial ℚ)).mpr ⟨1, hder_diff⟩
    change der ∈ locNilpotentAlg (diffOpInnerSet ℚ (Polynomial ℚ))
      (fun δ hδ ↦ (isRelDerivation_diffOpInnerSet δ hδ).1)
    rw [locNilpotentAlg_end_eq_diffOpSubalgebra]
    exact h1
  have h1_a' : (1 : ratPolyLocNilpotentAlg) ∈ a' := by
    refine TwoSidedIdeal.subset_span ⟨(1 : ratPolyLocNilpotentZeroAlg), ?_, rfl⟩
    change (1 : ratPolyLocNilpotentZeroAlg) ∈ a.comap ratPolyLocNilpotentZeroAlg.val.toRingHom
    rw [TwoSidedIdeal.mem_comap]
    trivial
  have ha'_top : a' = ⊤ := (TwoSidedIdeal.one_mem_iff a').mp h1_a'
  refine ⟨⟨der, hder_N⟩, ha'_top.symm ▸ trivial, fun hmem ↦ ?_⟩
  rw [mem_locNilpotentAlgZeroSubalgebra_iff] at hmem
  change der ∈ locNilpotentAlgFiltration (K := ℚ) (diffOpInnerSet ℚ (Polynomial ℚ)) 0 at hmem
  rw [locNilpotentAlgFiltration_end_eq_diffOpFiltration 0,
    TauCeti.mem_differentialOperators_zero_iff] at hmem
  have hbad := hmem Polynomial.X 1
  simp [der, derD, Polynomial.derivative'_apply, smul_eq_mul] at hbad

section Corollary21

variable {A : Subalgebra K E} (A' : Set E) (hA' : A' ⊆ A)
  {R : Subalgebra K E} (hAR : A ≤ R)
  (hRN : R ≤ locNilpotentAlg (commInnerSet (K := K) A') (commInnerSet_leibniz A'))

/-- Inner derivation set $\Delta_R$ on a subalgebra $A \subseteq R \subseteq N_\Delta(E)$. -/
@[expose] def subalgInnerSet (A' : Set E) (R : Subalgebra K E) : Set (Module.End K R) :=
  {δ | ∃ a : R, (a : E) ∈ A' ∧ δ = innerDer (K := K) a}

/-- Every member of `subalgInnerSet A' R` satisfies the Leibniz rule. -/
lemma subalgInnerSet_leibniz (A' : Set E) (R : Subalgebra K E) :
    ∀ δ ∈ subalgInnerSet (K := K) A' R, ∀ x y : R, δ (x * y) = δ x * y + x * δ y := by
  rintro _ ⟨a, -, rfl⟩; exact innerDer_leibniz a

include hA' hAR hRN in
/-- Any subalgebra $A \subseteq R \subseteq N_\Delta(E)$ is $\Delta_R$-locally nilpotent with order
filtration $R_i = R \cap N_\Delta(E)_i$. -/
theorem subalgebra_locNilpotent :
    let Δ_R := subalgInnerSet (K := K) A' R
    IsLocNilpotentModule (A := K) Δ_R ∧
      ∀ i : ℕ, locNilpotentAlgFiltration (K := K) Δ_R i =
        (locNilpotentAlgFiltration (K := K) (commInnerSet (K := K) A') i).comap
          R.val.toLinearMap := by
  intro Δ_R
  have hfilt : ∀ i : ℕ, locNilpotentAlgFiltration (K := K) Δ_R i =
      (locNilpotentAlgFiltration (K := K) (commInnerSet (K := K) A') i).comap
        R.val.toLinearMap := by
    intro i
    induction i with
    | zero =>
      ext ⟨r, hr⟩
      rw [mem_locNilpotentAlgFiltration_zero_iff, Submodule.mem_comap, AlgHom.toLinearMap_apply,
        Subalgebra.val_apply, mem_locNilpotentAlgFiltration_zero_iff]
      exact ⟨fun h δ ⟨a, ha, hδ⟩ ↦ hδ ▸ congrArg Subtype.val
        (h _ ⟨⟨a, hAR (hA' ha)⟩, ha, rfl⟩),
        fun h δ ⟨a, ha, hδ⟩ ↦ Subtype.ext (hδ ▸ h _ ⟨(a : E), ha, rfl⟩)⟩
    | succ i ih =>
      ext ⟨r, hr⟩
      rw [mem_locNilpotentAlgFiltration_succ_iff, Submodule.mem_comap, AlgHom.toLinearMap_apply,
        Subalgebra.val_apply, mem_locNilpotentAlgFiltration_succ_iff]
      refine ⟨fun h δ ⟨a, ha, hδ⟩ ↦ ?_, fun h δ ⟨a, ha, hδ⟩ ↦ ?_⟩
      · have hm := h _ ⟨⟨a, hAR (hA' ha)⟩, ha, rfl⟩; rw [ih, Submodule.mem_comap] at hm
        rwa [hδ, innerDer_apply]
      · rw [ih, Submodule.mem_comap, AlgHom.toLinearMap_apply, Subalgebra.val_apply, hδ,
          innerDer_apply]
        exact h _ ⟨(a : E), ha, rfl⟩
  refine ⟨?_, hfilt⟩
  rw [isLocNilpotentModule_def, Submodule.eq_top_iff']
  rintro ⟨r, hr⟩
  obtain ⟨i, hi⟩ := mem_locNilpotentAlg_iff.mp (hRN hr)
  rw [mem_locNilpotentSubmodule_iff]
  refine ⟨i, ?_⟩
  rw [← locNilpotentAlgFiltration_def, hfilt i, Submodule.mem_comap]
  exact hi

include hA' hAR hRN in
/-- For any nonzero two-sided ideal $\mathfrak{a}$ of $R$,
$\mathfrak{a}_0 = \mathfrak{a} \cap R_0 \neq \bot$ and
$R \mathfrak{a}_0 R \cap R_0 = \mathfrak{a}_0$. -/
theorem subalgebra_ideal_zero_ne_bot (a : TwoSidedIdeal R) (ha_ne : a ≠ ⊥) :
    let Δ_R := subalgInnerSet (K := K) A' R
    let R₀ := algConstants Δ_R (subalgInnerSet_leibniz A' R)
    let a₀ : TwoSidedIdeal R₀ := a.comap R₀.val.toRingHom
    let a' : TwoSidedIdeal R := a₀.map R₀.val.toRingHom
    a₀ ≠ ⊥ ∧ a' ≠ ⊥ ∧ a' ≤ a ∧ a'.comap R₀.val.toRingHom = a₀ := by
  intro Δ_R R₀ a₀ a'
  have htop : locNilpotentAlg Δ_R (subalgInnerSet_leibniz A' R) = ⊤ := by
    have hloc := (subalgebra_locNilpotent A' hA' hAR hRN).1
    rw [isLocNilpotentModule_def] at hloc
    rw [eq_top_iff]
    intro r _
    rw [← Subalgebra.mem_toSubmodule, locNilpotentAlg_def, hloc]
    trivial
  let e : locNilpotentAlg Δ_R (subalgInnerSet_leibniz A' R) ≃ₐ[K] R :=
    (Subalgebra.equivOfEq _ _ htop).trans Subalgebra.topEquiv
  let a_N : TwoSidedIdeal (locNilpotentAlg Δ_R (subalgInnerSet_leibniz A' R)) :=
    a.comap e.toRingHom
  have haN_ne : a_N ≠ ⊥ := comap_equiv_ne_bot e.toRingEquiv ha_ne
  have haN_st : IsDeltaStableIdeal Δ_R (subalgInnerSet_leibniz A' R) a_N := by
    rintro _ ⟨c, hc, rfl⟩ x hx
    rw [TwoSidedIdeal.mem_comap] at hx ⊢
    change c * e x - e x * c ∈ a
    exact a.sub_mem (a.mul_mem_left c (e x) hx) (a.mul_mem_right (e x) c hx)
  have h0_ne := ideal_zero_ne_bot_of_isDeltaStable haN_ne haN_st
  have ha₀_ne : a₀ ≠ ⊥ := by
    intro hbot
    apply h0_ne
    ext x
    have hxR₀ : e x.1 ∈ R₀ := by
      rw [mem_algConstants_iff]
      exact mem_locNilpotentAlgFiltration_zero_iff.mp
        (mem_locNilpotentAlgZeroSubalgebra_iff.mp x.2)
    have hmem : x ∈ a_N.comap (locNilpotentAlgZeroSubalgebra Δ_R
        (subalgInnerSet_leibniz A' R)).val.toRingHom ↔
        (⟨e x.1, hxR₀⟩ : R₀) ∈ a₀ := by
      simp only [a_N, a₀, TwoSidedIdeal.mem_comap]; rfl
    rw [hmem, hbot, TwoSidedIdeal.mem_bot, TwoSidedIdeal.mem_bot]
    exact ⟨fun h ↦ Subtype.ext (e.injective (by simpa using congrArg Subtype.val h)),
      fun h ↦ Subtype.ext (by simp [congrArg Subtype.val h])⟩
  have ha'le : a' ≤ a := TwoSidedIdeal.span_le.mpr fun _ ⟨_, hy, h⟩ ↦ h ▸ hy
  have ha0_le : a₀ ≤ a'.comap R₀.val.toRingHom := fun y hy ↦ by
    rw [TwoSidedIdeal.mem_comap]
    exact TwoSidedIdeal.subset_span ⟨y, hy, rfl⟩
  refine ⟨ha₀_ne, fun hb ↦ ha₀_ne (le_bot_iff.mp fun y hy ↦ ?_),
    ha'le, le_antisymm (fun x hx ↦ ha'le hx) ha0_le⟩
  have h1 := ha0_le hy
  rw [hb, TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot] at h1
  exact (TwoSidedIdeal.mem_bot _).mpr (Subtype.ext h1)

/-- If $R_0 = R^{\Delta_R}$ is commutative, then $[R_1, \mathfrak{a}_0] \subseteq \mathfrak{a}_0$.
-/
theorem subalgebra_lie_one_mem_of_comm
    (hcomm : ∀ x y : algConstants (subalgInnerSet (K := K) A' R) (subalgInnerSet_leibniz A' R),
      Commute x y)
    (a : TwoSidedIdeal R)
    {u : R} (hu : u ∈ locNilpotentAlgFiltration (K := K) (subalgInnerSet (K := K) A' R) 1)
    {x : algConstants (subalgInnerSet (K := K) A' R) (subalgInnerSet_leibniz A' R)}
    (hx : x ∈ a.comap (algConstants (subalgInnerSet (K := K) A' R)
      (subalgInnerSet_leibniz A' R)).val.toRingHom) :
    ∃ hux : u * (x : R) - (x : R) * u ∈
        algConstants (subalgInnerSet (K := K) A' R) (subalgInnerSet_leibniz A' R),
      (⟨u * (x : R) - (x : R) * u, hux⟩ :
          algConstants (subalgInnerSet (K := K) A' R) (subalgInnerSet_leibniz A' R)) ∈
        a.comap (algConstants (subalgInnerSet (K := K) A' R)
          (subalgInnerSet_leibniz A' R)).val.toRingHom := by
  have hux : u * (x : R) - (x : R) * u ∈
      algConstants (subalgInnerSet (K := K) A' R) (subalgInnerSet_leibniz A' R) := by
    rw [mem_algConstants_iff]
    intro δ hδ
    have hδx := (mem_algConstants_iff.mp x.2) δ hδ
    have hδu0 := apply_mem_locNilpotentAlgFiltration_of_succ hu hδ
    have hδu_mem : δ u ∈ algConstants (subalgInnerSet (K := K) A' R)
        (subalgInnerSet_leibniz A' R) := by
      rw [← Subalgebra.mem_toSubmodule, ← locNilpotentAlgFiltration_zero_eq_algConstants]
      exact hδu0
    have hcom : δ u * (x : R) = (x : R) * δ u :=
      congrArg Subtype.val (hcomm ⟨δ u, hδu_mem⟩ x).eq
    rw [map_sub, subalgInnerSet_leibniz A' R δ hδ u _, subalgInnerSet_leibniz A' R δ hδ _ u,
      hδx, mul_zero, zero_mul, add_zero, zero_add, hcom, sub_self]
  exact ⟨hux, a.sub_mem (a.mul_mem_left u x.1 hx) (a.mul_mem_right x.1 u hx)⟩

end Corollary21

section DiffOpIdealStructure

variable {A : Type*} [CommRing A] [Algebra K A]

/-- Canonical algebra embedding $A \hookrightarrow R$ for $A \subseteq R \subseteq \mathcal{D}(A)$.
-/
@[expose] def diffOpSubalgebraMap {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) : A →ₐ[K] R :=
  (Algebra.lmul K A).codRestrict R fun a ↦ hAR ⟨a, rfl⟩

/-- Coercion of `diffOpSubalgebraMap`. -/
@[simp]
theorem coe_diffOpSubalgebraMap_apply {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (a : A) :
    (diffOpSubalgebraMap hAR a : Module.End K A) = Algebra.lmul K A a := rfl

/-- `diffOpSubalgebraMap` is injective. -/
theorem diffOpSubalgebraMap_injective {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) : Function.Injective (diffOpSubalgebraMap hAR) :=
  fun _ _ h ↦ Algebra.lmul_injective (congrArg Subtype.val h)

private lemma diffOpSubalg_R0_eq_range {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) :
    algConstants (E := R) (subalgInnerSet (K := K) ((Algebra.lmul K A).range : Set _) R)
      (subalgInnerSet_leibniz ((Algebra.lmul K A).range : Set _) R) =
      (diffOpSubalgebraMap hAR).range := by
  ext ⟨P, hP⟩
  rw [mem_algConstants_iff, AlgHom.mem_range]
  refine ⟨fun h ↦ ⟨P 1, Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩, ?_⟩
  · have h0 := h _ ⟨⟨Algebra.lmul K A x, hAR ⟨x, rfl⟩⟩, ⟨x, rfl⟩, rfl⟩
    have hval := LinearMap.congr_fun (congrArg Subtype.val h0) 1
    change x * P 1 - P (x * 1) = 0 at hval
    rw [mul_one, sub_eq_zero] at hval
    simpa [mul_comm] using hval
  · rintro ⟨a, ha⟩ δ ⟨⟨b0, hb0⟩, hb_mem, rfl⟩
    obtain ⟨b, hb⟩ := hb_mem
    have hb_eq : b0 = Algebra.lmul K A b := hb.symm
    have hPa : P = Algebra.lmul K A a := congrArg Subtype.val ha.symm
    apply Subtype.ext; ext x
    simp [hb_eq, hPa, innerDer_apply, mul_left_comm]

private lemma mem_locNilpotentAlg_commInner_of_diffOp {R : Subalgebra K (Module.End K A)}
    (hRD : R ≤ diffOpSubalgebra K A) {P : Module.End K A} (hP : P ∈ R) :
    P ∈ locNilpotentAlg (commInnerSet (K := K) ((Algebra.lmul K A).range : Set _))
      (commInnerSet_leibniz _) := by
  have hP' : P ∈ diffOpSubalgebra K A := hRD hP
  obtain ⟨i, hi⟩ := (mem_diffOpSubalgebra_iff K A).mp hP'
  rw [← locNilpotentAlgFiltration_end_eq_diffOpFiltration i] at hi
  refine mem_locNilpotentAlg_iff.mpr ⟨i, fun T hT ↦ hi T ?_⟩
  obtain ⟨w, hlen, hw, rfl⟩ := mem_endSetPow_iff.mp hT
  refine mem_endSetPow_iff.mpr ⟨w, hlen, fun δ hδ ↦ ?_, rfl⟩
  obtain ⟨g, ⟨x, rfl⟩, hx⟩ := hw δ hδ
  exact ⟨x, hx.symm⟩

private lemma diffOpSubalgebra_ideal_zero_ne_bot_aux {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {a : TwoSidedIdeal R} (ha_ne : a ≠ ⊥) :
    (a.comap (diffOpSubalgebraMap hAR).toRingHom).asIdeal ≠ ⊥ := by
  let ι := diffOpSubalgebraMap hAR
  let a₀ : Ideal A := (a.comap ι.toRingHom).asIdeal
  have hex : ∃ P : R, P ∈ a ∧ P ≠ 0 := by
    by_contra! hall
    apply ha_ne
    ext P
    rw [TwoSidedIdeal.mem_bot]
    exact ⟨fun hP ↦ hall P hP, fun hP ↦ hP ▸ a.zero_mem⟩
  obtain ⟨P, hPa, hP0⟩ := hex
  let n := sInf {i : ℕ | (P : Module.End K A) ∈ diffOpFiltration K A i}
  have hn_mem : (P : Module.End K A) ∈ diffOpFiltration K A n :=
    Nat.sInf_mem (show {i : ℕ | (P : Module.End K A) ∈ diffOpFiltration K A i}.Nonempty from
      (mem_diffOpSubalgebra_iff K A).mp (hRD P.2))
  rcases eq_or_ne n 0 with hn0 | hn_pos
  · have hP0' : (P : Module.End K A) ∈ diffOpFiltration K A 0 := hn0 ▸ hn_mem
    have h1_mem : (P : Module.End K A) 1 ∈ a₀ := by
      rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
      have hP_eq : ι ((P : Module.End K A) 1) = P := by
        apply Subtype.ext; ext x
        have hz := TauCeti.mem_differentialOperators_zero_iff.mp hP0' x 1
        simpa [ι, smul_eq_mul, mul_comm] using hz.symm
      simpa using (hP_eq.symm ▸ hPa : ι.toRingHom ((P : Module.End K A) 1) ∈ a)
    intro hbot
    have hbot' : (P : Module.End K A) 1 ∈ (⊥ : Ideal A) := hbot ▸ h1_mem
    rw [Submodule.mem_bot] at hbot'
    apply hP0
    apply Subtype.ext; ext x
    have hz := TauCeti.mem_differentialOperators_zero_iff.mp hP0' x 1
    simp only [smul_eq_mul, mul_one] at hz
    rw [hz, hbot', mul_zero]; rfl
  · have hm_not : (P : Module.End K A) ∉ diffOpFiltration K A (n - 1) := fun hm ↦ by
      have : n ≤ n - 1 := Nat.sInf_le hm; omega
    have hnot_all : ¬ ∀ f : Fin n → A,
        (List.ofFn fun j ↦ TauCeti.smulCommutator K (f j)).prod (P : Module.End K A) = 0 := by
      intro hzero
      apply hm_not
      rw [TauCeti.mem_differentialOperators_iff_forall_list_prod]
      intro f
      simpa [show n - 1 + 1 = n by omega] using
        hzero (fun j ↦ f (j.cast (by omega)))
    push Not at hnot_all
    obtain ⟨f, hf⟩ := hnot_all
    have hcomm_iter : ∀ (m : ℕ) (g : Fin m → A) (Q : R), Q ∈ a →
        ∃ Q' : R, Q' ∈ a ∧
          (Q' : Module.End K A) = (List.ofFn fun j ↦ TauCeti.smulCommutator K (g j)).prod
            (Q : Module.End K A) := by
      intro m
      induction m with
      | zero => intro _ Q hQ; exact ⟨Q, hQ, by simp⟩
      | succ m ih =>
        intro g Q hQ
        obtain ⟨Q₁, hQ₁, hQ₁_eq⟩ := ih (fun j ↦ g j.succ) Q hQ
        refine ⟨Q₁ * ι (g 0) - ι (g 0) * Q₁,
          a.sub_mem (a.mul_mem_right Q₁ (ι (g 0)) hQ₁) (a.mul_mem_left (ι (g 0)) Q₁ hQ₁), ?_⟩
        rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ← hQ₁_eq]
        ext y
        simp [ι, TauCeti.smulCommutator_apply_apply, smul_eq_mul]
    obtain ⟨Q', hQ'a, hQ'_eq⟩ := hcomm_iter n f P hPa
    have hQ'0 : (Q' : Module.End K A) ∈ diffOpFiltration K A 0 := by
      rw [TauCeti.mem_differentialOperators_zero_iff_smulCommutator]
      intro c
      rw [hQ'_eq]
      have hcomm_n1 :=
        TauCeti.mem_differentialOperators_iff_forall_list_prod.mp hn_mem
          (Fin.cons c f)
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp] at hcomm_n1
      simpa using hcomm_n1
    have h1_mem : (Q' : Module.End K A) 1 ∈ a₀ := by
      rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
      have hQ'_sub : ι ((Q' : Module.End K A) 1) = Q' := by
        apply Subtype.ext; ext x
        have hz := TauCeti.mem_differentialOperators_zero_iff.mp hQ'0 x 1
        simpa [ι, smul_eq_mul, mul_comm] using hz.symm
      simpa using (hQ'_sub.symm ▸ hQ'a : ι.toRingHom ((Q' : Module.End K A) 1) ∈ a)
    intro hbot
    have hbot' : (Q' : Module.End K A) 1 ∈ (⊥ : Ideal A) := hbot ▸ h1_mem
    rw [Submodule.mem_bot] at hbot'
    apply hf
    rw [← hQ'_eq]
    ext x
    have hz := TauCeti.mem_differentialOperators_zero_iff.mp hQ'0 x 1
    simp only [smul_eq_mul, mul_one] at hz
    rw [hz, hbot', mul_zero]; rfl

/-- For any subalgebra $A \subseteq R \subseteq \mathcal{D}(A)$ and nonzero two-sided ideal
$\mathfrak{a}$ of $R$, $\mathfrak{a}_0 = \mathfrak{a} \cap A$ is nonzero,
$[R_1, \mathfrak{a}_0] \subseteq \mathfrak{a}_0$, and $R \mathfrak{a}_0 R \cap A = \mathfrak{a}_0$.
-/
theorem diffOpSubalgebra_ideal_zero_ne_bot {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {a : TwoSidedIdeal R} (ha_ne : a ≠ ⊥) :
    let ι := diffOpSubalgebraMap hAR
    let a₀ : Ideal A := (a.comap ι.toRingHom).asIdeal
    let a' : TwoSidedIdeal R := a₀.toTwoSided.map ι.toRingHom
    a₀ ≠ ⊥ ∧ a'.comap ι.toRingHom = a₀.toTwoSided ∧
      ∀ P ∈ R, (P : Module.End K A) ∈ diffOpFiltration K A 1 →
        ∀ x ∈ a₀, (P : Module.End K A) x - x * (P : Module.End K A) 1 ∈ a₀ := by
  intro ι a₀ a'
  have ha₀_ne : a₀ ≠ ⊥ := diffOpSubalgebra_ideal_zero_ne_bot_aux hAR hRD ha_ne
  have ha'le : a' ≤ a := TwoSidedIdeal.span_le.mpr fun _ ⟨x, hx, h⟩ ↦ by
    rw [← h]
    have hx1 : x ∈ a₀ := Ideal.mem_toTwoSided.mp hx
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at hx1
    exact hx1
  have ha'_inter : a'.comap ι.toRingHom = a₀.toTwoSided := by
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [TwoSidedIdeal.mem_comap] at hx
      change ι x ∈ a' at hx
      have hxa : ι x ∈ a := ha'le hx
      rw [Ideal.mem_toTwoSided, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
      exact hxa
    · rw [TwoSidedIdeal.mem_comap]
      exact TwoSidedIdeal.subset_span ⟨x, hx, rfl⟩
  refine ⟨ha₀_ne, ha'_inter, fun P hP hP1 x hx ↦ ?_⟩
  let δ := P.derivationOfMemDifferentialOperatorsOne hP1
  have hcomm : (⟨P, hP⟩ : R) * ι x - ι x * ⟨P, hP⟩ = ι (δ x) := by
    apply Subtype.ext; ext y
    have hδx : δ x = P x - x * P 1 := by
      simp [δ, LinearMap.derivationOfMemDifferentialOperatorsOne_apply, smul_eq_mul]
    have hord : P (x * y) - x * P y = (P x - x * P 1) * y := by
      have hz := LinearMap.congr_fun
        (TauCeti.smulCommutator_eq_zero_of_mem_differentialOperators_zero
          (TauCeti.mem_differentialOperators_succ_iff.mp hP1 x) y) 1
      simp only [TauCeti.smulCommutator_apply_apply, smul_eq_mul, mul_one,
        LinearMap.zero_apply, sub_eq_zero] at hz
      have hcomm1 : y * x = x * y := mul_comm y x
      have hmul1 : P (x * y) - x * P y = y * (P x - x * P 1) := by
        simpa [hcomm1, mul_sub] using hz
      rw [hmul1, mul_comm]
    change P (x * y) - x * P y = δ x * y
    rw [hδx, hord]
  have hx_a : ι x ∈ a := by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at hx
    exact hx
  have hmem_a : ι (δ x) ∈ a := by
    rw [← hcomm]
    exact a.sub_mem (a.mul_mem_left ⟨P, hP⟩ (ι x) hx_a) (a.mul_mem_right (ι x) ⟨P, hP⟩ hx_a)
  have hmem_a0 : δ x ∈ a₀ := by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
    exact hmem_a
  have hδx : δ x = P x - x * P 1 := by
    simp [δ, LinearMap.derivationOfMemDifferentialOperatorsOne_apply, smul_eq_mul]
  rwa [← hδx]

/-- Equivalence of $[R_1, \mathfrak{a}_0] \subseteq \mathfrak{a}_0$ and
$[D_R, \mathfrak{a}_0] \subseteq \mathfrak{a}_0$ for a subalgebra
$A \subseteq R \subseteq \mathcal{D}(A)$. -/
theorem diffOpSubalgebra_lie_one_mem_iff_lie_der {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (a₀ : Ideal A) :
    (∀ P ∈ R, (P : Module.End K A) ∈ diffOpFiltration K A 1 →
      ∀ x ∈ a₀, (P : Module.End K A) x - x * (P : Module.End K A) 1 ∈ a₀) ↔
    (∀ δ : Derivation K A A, (δ : Module.End K A) ∈ R → a₀.IsDifferential δ) := by
  refine ⟨fun h δ hδR ↦ Ideal.isDifferential_iff.mpr fun x hx ↦ ?_,
    fun h P hPR hP1 x hx ↦ ?_⟩
  · simpa [Derivation.coeFn_coe] using
      h (δ : Module.End K A) hδR δ.mem_differentialOperators_one x hx
  · let δ := (P : Module.End K A).derivationOfMemDifferentialOperatorsOne hP1
    have hδR : (δ : Module.End K A) ∈ R := by
      have heq : (δ : Module.End K A) = P - Algebra.lmul K A (P 1) := by
        ext y
        simp [δ, LinearMap.derivationOfMemDifferentialOperatorsOne_apply, smul_eq_mul, mul_comm]
      rw [heq]
      exact R.sub_mem hPR (hAR ⟨P 1, rfl⟩)
    have hdiff := Ideal.isDifferential_iff.mp (h δ hδR) hx
    simpa [δ, LinearMap.derivationOfMemDifferentialOperatorsOne_apply, smul_eq_mul, mul_comm]
      using hdiff

/-- `Algebra.lmul K A` lands inside `diffOpSubalgebra K A`. -/
lemma range_lmul_le_diffOpSubalgebra :
    (Algebra.lmul K A).range ≤ diffOpSubalgebra K A := fun _ ⟨a, ha⟩ ↦
  ha ▸ (mem_diffOpSubalgebra_iff K A).mpr ⟨0, TauCeti.mem_differentialOperators_zero_iff.mpr
    fun b x ↦ by simp [smul_eq_mul, mul_left_comm]⟩

/-- For every nonzero two-sided ideal $I$ of $\mathcal{D}(A)$, $I_0 = I \cap A$ is a nonzero
$\mathrm{Der}_K(A)$-stable ideal of $A$ with $\mathcal{D}(A) I_0 \mathcal{D}(A) \cap A = I_0$. -/
theorem diffOp_ideal_zero_ne_bot {I : TwoSidedIdeal (diffOpSubalgebra K A)} (hI : I ≠ ⊥) :
    let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
    let I₀ : Ideal A := (I.comap ι.toRingHom).asIdeal
    I₀ ≠ ⊥ ∧ (∀ δ : Derivation K A A, I₀.IsDifferential δ) ∧
      (I₀.toTwoSided.map ι.toRingHom).comap ι.toRingHom = I₀.toTwoSided := by
  obtain ⟨hne, hinter, hlie⟩ :=
    diffOpSubalgebra_ideal_zero_ne_bot range_lmul_le_diffOpSubalgebra le_rfl hI
  exact ⟨hne, fun δ ↦ (diffOpSubalgebra_lie_one_mem_iff_lie_der
    range_lmul_le_diffOpSubalgebra _).mp hlie δ ((mem_diffOpSubalgebra_iff K A).mpr
      ⟨1, δ.mem_differentialOperators_one⟩), hinter⟩

/-- For a nontrivial commutative $K$-algebra $A$, $\mathcal{D}(A)$ is not simple iff there exists
a nonzero proper $\mathrm{Der}_K(A)$-stable ideal $\mathfrak{a}$ of $A$ with
$\mathcal{D}(A) \mathfrak{a} \mathcal{D}(A) \cap A = \mathfrak{a}$. -/
theorem isSimpleRing_iff_not_exists_proper_diffOp [Nontrivial A] :
    let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
    ¬ IsSimpleRing (diffOpSubalgebra K A) ↔
      ∃ a : Ideal A, a ≠ ⊥ ∧ a ≠ ⊤ ∧ (∀ δ : Derivation K A A, a.IsDifferential δ) ∧
        (a.toTwoSided.map ι.toRingHom).comap ι.toRingHom = a.toTwoSided := by
  intro ι
  have hnt : Nontrivial (diffOpSubalgebra K A) :=
    ⟨⟨ι 0, ι 1, fun h ↦ zero_ne_one
      (diffOpSubalgebraMap_injective range_lmul_le_diffOpSubalgebra h)⟩⟩
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · have hex : ∃ I : TwoSidedIdeal (diffOpSubalgebra K A), I ≠ ⊥ ∧ I ≠ ⊤ := by
      by_contra! hall
      exact hnot (IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr (hall I))
    obtain ⟨I, hI_bot, hI_top⟩ := hex
    obtain ⟨hne, hdiff, hinter⟩ := diffOp_ideal_zero_ne_bot hI_bot
    refine ⟨(I.comap ι.toRingHom).asIdeal, hne, fun htop ↦ hI_top ?_, hdiff, hinter⟩
    rw [← TwoSidedIdeal.one_mem_iff]
    have h1 : (1 : A) ∈ (I.comap ι.toRingHom).asIdeal := htop ▸ Submodule.mem_top
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, map_one] at h1
    exact h1
  · rintro ⟨a, ha_bot, ha_top, -, hinter⟩ hsimple
    let I := a.toTwoSided.map ι.toRingHom
    rcases IsSimpleRing.simple.eq_bot_or_eq_top I with hbot | htop
    · apply ha_bot
      rw [eq_bot_iff]
      intro x hx
      have hmem : x ∈ I.comap ι.toRingHom := by
        rw [hinter]; exact Ideal.mem_toTwoSided.mpr hx
      rw [hbot, TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot] at hmem
      exact Ideal.mem_bot.mpr (diffOpSubalgebraMap_injective range_lmul_le_diffOpSubalgebra
        (by simpa using hmem))
    · apply ha_top
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : A) ∈ I.comap ι.toRingHom := by rw [TwoSidedIdeal.mem_comap, htop]; trivial
      rw [hinter] at h1
      exact Ideal.mem_toTwoSided.mp h1

end DiffOpIdealStructure

end IdealStructure

section Corollary19

/-- If an algebra $A$ is generated by $\{a_i \mid i \in I\}$ and is $\Delta$-locally nilpotent for
$\Delta = \{\mathrm{ad}_{a_i} \mid i \in I\}$, then $A^\Delta = Z(A)$ and every nonzero two-sided
ideal of $A$ meets $Z(A)$ nontrivially. -/
theorem ideal_meets_center_of_ad_locNilpotent {K A ι : Type*} [CommRing K] [Ring A] [Algebra K A]
    (a : ι → A) (hgen : Algebra.adjoin K (Set.range a) = ⊤)
    (hloc : IsLocNilpotentModule (A := K) (Set.range fun i ↦ innerDer (K := K) (a i))) :
    algConstants (Set.range fun i ↦ innerDer (K := K) (a i))
        (fun _ ⟨_, hi⟩ ↦ hi ▸ innerDer_leibniz _) = Subalgebra.center K A ∧
      ∀ J : TwoSidedIdeal A, J ≠ ⊥ →
        J.comap (Subalgebra.center K A).val.toRingHom ≠ ⊥ := by
  let Δ : Set (Module.End K A) := Set.range fun i ↦ innerDer (K := K) (a i)
  have hder : ∀ δ ∈ Δ, ∀ x y : A, δ (x * y) = δ x * y + x * δ y := by
    rintro _ ⟨i, rfl⟩; exact innerDer_leibniz (a i)
  have hconst : algConstants Δ hder = Subalgebra.center K A := by
    ext x
    rw [mem_algConstants_iff, Subalgebra.mem_center_iff]
    refine ⟨fun h b ↦ ?_, fun h δ ⟨i, hi⟩ ↦ hi ▸ sub_eq_zero.mpr (h (a i))⟩
    have hb : b ∈ Algebra.adjoin K (Set.range a) := hgen ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem _ hg => obtain ⟨i, rfl⟩ := hg; exact sub_eq_zero.mp (h _ ⟨i, rfl⟩)
    | algebraMap r => exact Algebra.commutes r x
    | add _ _ _ _ hu hv => rw [mul_add, add_mul, hu, hv]
    | mul _ _ _ _ hu hv => rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
  refine ⟨hconst, fun J hJ ↦ ?_⟩
  have htop : locNilpotentAlg Δ hder = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← Subalgebra.mem_toSubmodule, locNilpotentAlg_def]
    rw [isLocNilpotentModule_def] at hloc
    rw [hloc]
    trivial
  let e : locNilpotentAlg Δ hder ≃ₐ[K] A :=
    (Subalgebra.equivOfEq _ _ htop).trans Subalgebra.topEquiv
  let J_N : TwoSidedIdeal (locNilpotentAlg Δ hder) := J.comap e.toRingHom
  have hJN_ne : J_N ≠ ⊥ := comap_equiv_ne_bot e.toRingEquiv hJ
  have hJN_st : IsDeltaStableIdeal Δ hder J_N := by
    rintro _ ⟨i, rfl⟩ x hx
    rw [TwoSidedIdeal.mem_comap] at hx ⊢
    change a i * e x - e x * a i ∈ J
    exact J.sub_mem (J.mul_mem_left (a i) (e x) hx) (J.mul_mem_right (e x) (a i) hx)
  have h0_ne := ideal_zero_ne_bot_of_isDeltaStable hJN_ne hJN_st
  intro hbot
  apply h0_ne
  ext x
  rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot]
  have hxZ : (x.1 : A) ∈ Subalgebra.center K A := by
    rw [← hconst, ← Subalgebra.mem_toSubmodule, ← locNilpotentAlgFiltration_zero_eq_algConstants]
    exact mem_locNilpotentAlgZeroSubalgebra_iff.mp x.2
  refine ⟨fun hxJ ↦ Subtype.ext (Subtype.ext ?_), fun hx0 ↦ ?_⟩
  · have hmem : (⟨(x.1 : A), hxZ⟩ : Subalgebra.center K A) ∈
        J.comap (Subalgebra.center K A).val.toRingHom := hxJ
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    exact congrArg (fun z : Subalgebra.center K A ↦ (z : A)) hmem
  · have hx0' : ((x : locNilpotentAlg Δ hder) : A) = 0 :=
      congrArg (fun z : locNilpotentAlgZeroSubalgebra Δ hder ↦ ((z : locNilpotentAlg Δ hder) : A))
        hx0
    change e (x : locNilpotentAlg Δ hder) ∈ J
    change ((x : locNilpotentAlg Δ hder) : A) ∈ J
    rw [hx0']
    exact J.zero_mem

end Corollary19

section Corollary22

/-- The subalgebra $R = K\langle A, \Xi \rangle \subseteq \mathcal{D}(A)$ generated by $A$ and
$\Xi \subseteq \mathrm{Der}_K(A)$. -/
def adjoinDerivSubalgebra (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]
    (Ξ : Set (Derivation K A A)) : Subalgebra K (Module.End K A) :=
  Algebra.adjoin K
    ((Algebra.lmul K A).range ∪ {T | ∃ δ ∈ Ξ, (δ : Module.End K A) = T})

section Corollary22Ops

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- `Algebra.lmul K A` embeds into `adjoinDerivSubalgebra K A Ξ`. -/
theorem range_lmul_le_adjoinDerivSubalgebra (Ξ : Set (Derivation K A A)) :
    (Algebra.lmul K A).range ≤ adjoinDerivSubalgebra K A Ξ :=
  fun _ hx ↦ Algebra.subset_adjoin (Set.mem_union_left _ hx)

/-- Every derivation $\delta \in \Xi$ belongs to `adjoinDerivSubalgebra K A Ξ`. -/
theorem derivation_mem_adjoinDerivSubalgebra {Ξ : Set (Derivation K A A)} {δ : Derivation K A A}
    (hδ : δ ∈ Ξ) : (δ : Module.End K A) ∈ adjoinDerivSubalgebra K A Ξ :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨δ, hδ, rfl⟩)

/-- `adjoinDerivSubalgebra K A Ξ` is contained in `diffOpSubalgebra K A`. -/
theorem adjoinDerivSubalgebra_le_diffOpSubalgebra (Ξ : Set (Derivation K A A)) :
    adjoinDerivSubalgebra K A Ξ ≤ diffOpSubalgebra K A := by
  rw [adjoinDerivSubalgebra, Algebra.adjoin_le_iff]
  rintro T (⟨a, rfl⟩ | ⟨δ, -, rfl⟩)
  · exact range_lmul_le_diffOpSubalgebra ⟨a, rfl⟩
  · exact (mem_diffOpSubalgebra_iff K A).mpr ⟨1, δ.mem_differentialOperators_one⟩

/-- An ideal $I \subseteq A$ is $\Xi$-stable (`IsXiStable`) if it is $D$-differential for all
$D \in \Xi$. -/
def IsXiStable (Ξ : Set (Derivation K A A)) (I : Ideal A) : Prop :=
  ∀ δ ∈ Ξ, I.IsDifferential δ

end Corollary22Ops

/-- A commutative $K$-algebra $A$ is $\Xi$-simple (`IsXiSimple K Ξ`) if $A$ is nontrivial and
$\bot, \top$ are its only $\Xi$-stable ideals. -/
def IsXiSimple (K : Type*) {A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (Ξ : Set (Derivation K A A)) : Prop :=
  Nontrivial A ∧ ∀ I : Ideal A, IsXiStable Ξ I → I = ⊥ ∨ I = ⊤

/-- The subalgebra $R = K\langle A, \Xi \rangle \subseteq \mathcal{D}(A)$ is a simple ring if and
only if $A$ is $\Xi$-simple. -/
theorem isSimpleRing_adjoin_derivation_iff_isXiSimple {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (Ξ : Set (Derivation K A A)) :
    IsSimpleRing (adjoinDerivSubalgebra K A Ξ) ↔ IsXiSimple K Ξ := by
  let R := adjoinDerivSubalgebra K A Ξ
  have hAR : (Algebra.lmul K A).range ≤ R := range_lmul_le_adjoinDerivSubalgebra Ξ
  have hRD : R ≤ diffOpSubalgebra K A := adjoinDerivSubalgebra_le_diffOpSubalgebra Ξ
  let ι : A →ₐ[K] R := diffOpSubalgebraMap hAR
  refine ⟨fun hsimple ↦ ?_, fun hxi ↦ ?_⟩
  · have hntR : Nontrivial R := IsSimpleRing.instNontrivial
    refine ⟨⟨⟨0, 1, fun h01 ↦ zero_ne_one (by rw [← map_zero ι, ← map_one ι, h01])⟩⟩,
      fun I hI ↦ ?_⟩
    let J : TwoSidedIdeal R := I.toTwoSided.map ι.toRingHom
    have hR_st : ∀ P ∈ R, ∀ x ∈ I, (P : Module.End K A) x ∈ I := by
      let S : Subalgebra K (Module.End K A) :=
        { carrier := {P : Module.End K A | ∀ x ∈ I, P x ∈ I}
          mul_mem' := fun hP hQ _ hx ↦ hP _ (hQ _ hx)
          one_mem' := fun _ hx ↦ hx
          add_mem' := fun hP hQ _ hx ↦ I.add_mem (hP _ hx) (hQ _ hx)
          zero_mem' := fun _ _ ↦ I.zero_mem
          algebraMap_mem' := fun r x hx ↦ by
            rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
              Algebra.smul_def]
            exact I.mul_mem_left (algebraMap K A r) hx }
      have hle : R ≤ S := by
        change adjoinDerivSubalgebra K A Ξ ≤ S
        rw [adjoinDerivSubalgebra, Algebra.adjoin_le_iff]
        rintro P (⟨a, rfl⟩ | ⟨δ, hδ, rfl⟩) x hx
        · simpa using I.mul_mem_left a hx
        · exact (Ideal.isDifferential_iff.mp (hI δ hδ)) hx
      exact fun P hP ↦ hle hP
    have hJ_maps : ∀ Q ∈ J, ∀ y : A, (Q : Module.End K A) y ∈ I := by
      intro Q hQ
      induction hQ using TwoSidedIdeal.span_induction with
      | mem _ hmem =>
        obtain ⟨a, ha, rfl⟩ := hmem
        intro y
        change a * y ∈ I
        exact I.mul_mem_right y (Ideal.mem_toTwoSided.mp ha)
      | zero => intro _; simp [I.zero_mem]
      | add _ _ _ _ ih1 ih2 => intro y; exact I.add_mem (ih1 y) (ih2 y)
      | neg _ _ ih => intro y; exact I.neg_mem (ih y)
      | left_absorb P _ _ ih => intro y; exact hR_st P.1 P.2 _ (ih y)
      | right_absorb P _ _ ih => intro y; exact ih ((P : Module.End K A) y)
    rcases IsSimpleRing.simple.eq_bot_or_eq_top J with hJ_bot | hJ_top
    · left; rw [eq_bot_iff]; intro a ha
      have haJ : ι a ∈ J :=
        TwoSidedIdeal.subset_span ⟨a, Ideal.mem_toTwoSided.mpr ha, rfl⟩
      rw [hJ_bot, TwoSidedIdeal.mem_bot] at haJ
      exact Ideal.mem_bot.mpr (diffOpSubalgebraMap_injective hAR (by simpa using haJ))
    · right; rw [Ideal.eq_top_iff_one]
      simpa using hJ_maps 1 (hJ_top ▸ TwoSidedIdeal.mem_top _) 1
  · have hntA : Nontrivial A := hxi.1
    have hntR : Nontrivial R :=
      ⟨⟨ι 0, ι 1, fun h ↦ zero_ne_one (diffOpSubalgebraMap_injective hAR h)⟩⟩
    refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI_ne ↦ ?_
    obtain ⟨hne, -, hlie⟩ := diffOpSubalgebra_ideal_zero_ne_bot hAR hRD hI_ne
    let I₀ : Ideal A := (I.comap ι.toRingHom).asIdeal
    have htop : I₀ = ⊤ := (hxi.2 I₀ fun δ hδ ↦
      (diffOpSubalgebra_lie_one_mem_iff_lie_der hAR I₀).mp hlie δ
        (derivation_mem_adjoinDerivSubalgebra hδ)).resolve_left hne
    rw [← TwoSidedIdeal.one_mem_iff]
    have h1 : (1 : A) ∈ I₀ := htop ▸ Submodule.mem_top
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, map_one] at h1
    exact h1

/-- Over a characteristic-zero field $K$, if $R = K\langle A, \Xi \rangle \subseteq \mathcal{D}(A)$
is a simple ring (in particular when $A$ is Noetherian), then $A$ is a domain. -/
theorem isDomain_of_isSimpleRing_adjoin_derivation_charZero {K A : Type*} [Field K] [CharZero K]
    [CommRing A] [Algebra K A] (Ξ : Set (Derivation K A A))
    (hsimple : IsSimpleRing (adjoinDerivSubalgebra K A Ξ)) : IsDomain A := by
  let _ : Algebra ℚ A := (algebraMap K A).comp (algebraMap ℚ K) |>.toAlgebra
  have hxi : IsXiSimple K Ξ := (isSimpleRing_adjoin_derivation_iff_isXiSimple Ξ).mp hsimple
  have hnt : Nontrivial A := hxi.1
  obtain ⟨p, hp_min⟩ := Ideal.nonempty_minimalPrimes (R := A) bot_ne_top
  have hp_bot : p = ⊥ := (hxi.2 p fun δ _ ↦
    (Ideal.isDifferentialPrime_of_mem_minimalPrimes δ hp_min).isDifferential).resolve_right
      hp_min.isPrime.ne_top
  have hbot_prime : (⊥ : Ideal A).IsPrime := hp_bot ▸ hp_min.isPrime
  have _ : NoZeroDivisors A :=
    ⟨fun hab ↦ (hbot_prime.mem_or_mem (Ideal.mem_bot.mpr hab)).imp
      Ideal.mem_bot.mp Ideal.mem_bot.mp⟩
  exact NoZeroDivisors.to_isDomain A

section CharTwoCounterexample

open Polynomial

private lemma zmodTwo_X_notMem_span_X_sq :
    (X : (ZMod 2)[X]) ∉ (Ideal.span {(X ^ 2 : (ZMod 2)[X])} : Ideal (ZMod 2)[X]) := by
  intro hx
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp hx
  have h1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 1) hf
  simp [sq, mul_assoc] at h1

/-- `Ideal.span {X ^ 2}` over `(ZMod 2)[X]` is stable under `derivative'`. -/
lemma zmodTwo_isDifferential_span_X_sq :
    (Ideal.span {(X ^ 2 : (ZMod 2)[X])}).IsDifferential
      (derivative' : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]) := by
  refine Ideal.isDifferential_span_singleton_of_apply_eq_zero ?_
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    change algebraMap (ZMod 2) (ZMod 2)[X] 2 = 0
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  simp [derivative'_apply, h2]

private lemma zmodTwo_quotient_span_X_sq_basis
    (u : (ZMod 2)[X] ⧸ (Ideal.span {(X ^ 2 : (ZMod 2)[X])} : Ideal (ZMod 2)[X])) :
    let I : Ideal (ZMod 2)[X] := Ideal.span {X ^ 2}
    let ε := Ideal.Quotient.mk I X
    ∃ c₀ c₁ : ZMod 2, u = algebraMap (ZMod 2) _ c₀ + algebraMap (ZMod 2) _ c₁ * ε := by
  intro I ε
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction f using Polynomial.induction_on with
  | C c => exact ⟨c, 0, by simp only [map_zero, zero_mul, add_zero]; rfl⟩
  | add p q ihp ihq =>
    obtain ⟨a₀, a₁, hp⟩ := ihp; obtain ⟨b₀, b₁, hq⟩ := ihq
    exact ⟨a₀ + b₀, a₁ + b₁, by rw [map_add, hp, hq]; simp only [map_add]; ring⟩
  | monomial n c _ =>
    refine ⟨0, if n = 0 then c else 0, ?_⟩
    cases n with
    | zero =>
      simp only [↓reduceIte, zero_add, pow_one, map_zero, map_mul]
      change Ideal.Quotient.mk I (C c * X) = algebraMap (ZMod 2) _ c * ε
      rw [map_mul]; rfl
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, map_zero, zero_mul,
        add_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem, show m + 1 + 1 = 2 + m by omega, pow_add,
        ← mul_assoc, mul_comm (C c) (X ^ 2), mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- Positive-characteristic counterexample for `\label{aC23Dec19}`: for $K = \mathbb{F}_2$,
$A = \mathbb{F}_2[X] / (X^2)$, and $\Xi = \{\overline{d/dX}\}$, $A$ is Noetherian, $\Xi$-simple,
and $R = K\langle A, \Xi \rangle = \mathrm{End}_{\mathbb{F}_2}(A)$ is simple, yet $A$ is not a
domain. -/
theorem charTwo_dualNumbers_adjoin_derivation_isSimpleRing_not_isDomain :
    let I : Ideal (ZMod 2)[X] := Ideal.span {X ^ 2}
    let A := (ZMod 2)[X] ⧸ I
    let Dbar : Derivation (ZMod 2) A A :=
      (derivative' : Derivation (ZMod 2) (ZMod 2)[X] (ZMod 2)[X]).quotient I
        zmodTwo_isDifferential_span_X_sq
    let Ξ : Set (Derivation (ZMod 2) A A) := {Dbar}
    let R := adjoinDerivSubalgebra (ZMod 2) A Ξ
    IsNoetherianRing A ∧ IsXiSimple (ZMod 2) Ξ ∧ R = ⊤ ∧ IsSimpleRing R ∧ ¬ IsDomain A := by
  intro I A Dbar Ξ R
  have hnoeth : IsNoetherianRing A :=
    isNoetherianRing_of_surjective (ZMod 2)[X] A (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hnt : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    zmodTwo_X_notMem_span_X_sq (show (X : (ZMod 2)[X]) ∈ I by rw [htop]; trivial)
  let ε : A := Ideal.Quotient.mk I X
  have hDε : Dbar ε = 1 := by
    dsimp [Dbar, ε]; rw [Derivation.quotient_mk]; simp [derivative'_apply]
  have hε0 : ε ≠ 0 := fun h0 ↦ zmodTwo_X_notMem_span_X_sq (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hε2 : ε * ε = 0 := by
    change Ideal.Quotient.mk I X * Ideal.Quotient.mk I X = 0
    rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hxi : IsXiSimple (ZMod 2) Ξ := by
    refine ⟨hnt, fun K hK ↦ or_iff_not_imp_left.mpr fun hKne ↦ ?_⟩
    obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    obtain ⟨c₀, c₁, hu_eq⟩ := zmodTwo_quotient_span_X_sq_basis u
    have hDu_eq : Dbar u = algebraMap (ZMod 2) A c₁ := by
      rw [hu_eq, map_add, Derivation.map_algebraMap, zero_add, ← Algebra.smul_def,
        Dbar.map_smul c₁ ε, hDε, Algebra.algebraMap_eq_smul_one]
    by_cases hc₁ : c₁ = 0
    · have hc₀ : c₀ ≠ 0 := fun hc₀ ↦ hu0 (by simp [hu_eq, hc₀, hc₁])
      exact Ideal.eq_top_of_isUnit_mem K (by simpa [hu_eq, hc₁] using huK)
        ((IsUnit.mk0 c₀ hc₀).map (algebraMap (ZMod 2) A))
    · exact Ideal.eq_top_of_isUnit_mem K (hDu_eq ▸ (hK Dbar rfl).apply_mem huK)
        ((IsUnit.mk0 c₁ hc₁).map (algebraMap (ZMod 2) A))
  have hsimple : IsSimpleRing R := (isSimpleRing_adjoin_derivation_iff_isXiSimple Ξ).mpr hxi
  have hR_top : R = ⊤ := by
    rw [eq_top_iff]
    intro T _
    let Lε : Module.End (ZMod 2) A := Algebra.lmul (ZMod 2) A ε
    let Dlin : Module.End (ZMod 2) A := (Dbar : Module.End (ZMod 2) A)
    have hLε_mem : Lε ∈ R := range_lmul_le_adjoinDerivSubalgebra Ξ ⟨ε, rfl⟩
    have hD_mem : Dlin ∈ R := derivation_mem_adjoinDerivSubalgebra (Set.mem_singleton Dbar)
    obtain ⟨a, b, hT1⟩ := zmodTwo_quotient_span_X_sq_basis (T 1)
    obtain ⟨c, d, hTε⟩ := zmodTwo_quotient_span_X_sq_basis (T ε)
    have hT_eq : T = a • (Dlin * Lε) + b • Lε + c • Dlin + d • (Lε * Dlin) := by
      apply LinearMap.ext
      intro u
      obtain ⟨c₀, c₁, rfl⟩ := zmodTwo_quotient_span_X_sq_basis u
      have halg : ∀ k : ZMod 2, algebraMap (ZMod 2) A k = k • (1 : A) :=
        fun k ↦ Algebra.algebraMap_eq_smul_one k
      have hmul : ∀ (k : ZMod 2) (x : A), algebraMap (ZMod 2) A k * x = k • x :=
        fun k x ↦ (Algebra.smul_def k x).symm
      have hLε1 : Lε 1 = ε := mul_one ε
      have hLεε : Lε ε = 0 := hε2
      have hD1 : Dlin 1 = 0 := Dbar.map_one_eq_zero
      have hLHS : T (algebraMap (ZMod 2) A c₀ + algebraMap (ZMod 2) A c₁ * ε) =
          (c₀ * a + c₁ * c) • (1 : A) + (c₀ * b + c₁ * d) • ε := by
        rw [map_add, halg c₀, map_smul, hmul c₁ ε, map_smul, hT1, hTε,
          halg a, halg c, halg b, halg d]
        simp only [smul_mul_assoc, one_mul]
        module
      have hRHS : (a • (Dlin * Lε) + b • Lε + c • Dlin + d • (Lε * Dlin))
          (algebraMap (ZMod 2) A c₀ + algebraMap (ZMod 2) A c₁ * ε) =
          (c₀ * a + c₁ * c) • (1 : A) + (c₀ * b + c₁ * d) • ε := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp]
        rw [map_add, halg c₀, hmul c₁ ε, map_add, map_add, map_add]
        simp only [map_smul, hLε1, hLεε, hD1, smul_zero, add_zero, zero_add]
        have hDlin_ε : Dlin ε = 1 := hDε
        change a • (c₀ • Dlin ε + Dlin 0) + b • (c₀ • ε) + c • (c₁ • Dlin ε) +
          d • (Lε 0 + c₁ • Lε (Dlin ε)) = _
        rw [map_zero, map_zero, add_zero, zero_add, hDlin_ε, hLε1]
        module
      exact hLHS.trans hRHS.symm
    rw [hT_eq]
    exact R.add_mem (R.add_mem (R.add_mem
      (R.smul_mem (R.mul_mem hD_mem hLε_mem) a) (R.smul_mem hLε_mem b))
      (R.smul_mem hD_mem c)) (R.smul_mem (R.mul_mem hLε_mem hD_mem) d)
  exact ⟨hnoeth, hxi, hR_top, hsimple, fun hdom ↦ hε0 ((mul_eq_zero.mp hε2).elim id id)⟩

end CharTwoCounterexample

end Corollary22

end Papers.arxiv_2406_07569
