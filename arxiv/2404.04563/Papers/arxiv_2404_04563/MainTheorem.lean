module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiya Mori, Shiho Oi, "Multiplicatively
   spectrum-preserving maps on $C^{*}$-algebras", arXiv:2404.04563 (v1),
   https://arxiv.org/abs/2404.04563v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.JordanIsometry
public import PaperLib.Analysis.CStarAlgebra.ThompsonIsometry
public import PaperLib.Analysis.CStarAlgebra.ThompsonMetric
public import Papers.arxiv_2404_04563.SpectralCharacterization

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Multiplicatively Spectrum-Preserving Maps on Unital $C^*$-Algebras

This module formalizes Theorem 1 of Michiya Mori and Shiho Oi,
*Multiplicatively spectrum-preserving maps on $C^*$-algebras* (`arXiv:2404.04563v1`), together with
the converse direction from Størmer's / Molnár's multiplicative spectrum preservation identity
(Equation (1)) and a concrete noncommutative non-vacuity witness on $\mathrm{M}_2(\mathbb{C})$,
under standard Lean axioms.

Given unital $C^*$-algebras $A$ and $B$ and a surjective map $\phi \colon A_{\mathrm{sa}} \to
B_{\mathrm{sa}}$ satisfying $\sigma_{\mathbb{C}}(\phi(a)\phi(b)) = \sigma_{\mathbb{C}}(ab)$ for
all $a, b \in A_{\mathrm{sa}}$, we follow the proof in Section 2 of the paper step by step:

1. Show that $s \coloneqq \phi(1)$ is a central symmetry ($s \in B_{\mathrm{sa}}$,
   $s \in \mathcal{U}(B)$, $s \in Z(B)$) using Lemma 3
   (`forall_isSelfAdjoint_spectrum_mul_subset_real_iff`).
2. Define the normalized map $T(x) \coloneqq s \phi(x)$ on $A_{\mathrm{sa}}$, verify that $T$ is
   surjective, multiplicatively spectrum-preserving, spectrum-preserving, and maps $A_+^{-1}$ onto
   $B_+^{-1}$ with $T(1) = 1$.
3. Deduce $T(x^{-1}) = T(x)^{-1}$ on $A_+^{-1}$ via Jacobson's lemma and positive square roots,
   hence $\sigma_{\mathbb{C}}(T(x)^{-1/2} T(y) T(x)^{-1/2}) = \sigma_{\mathbb{C}}(x^{-1/2} y
   x^{-1/2})$ and that $T|_{A_+^{-1}}$ is a unital surjective Thompson isometry.
4. Show positive homogeneity $T(t x) = t T(x)$ ($t > 0$, $x \in A_+^{-1}$) via Lemma 6
   (`eq_of_forall_isStrictlyPositive_spectrum_mul_eq`).
5. Apply the Hatori–Molnár rigidity theorem
   (`CStarAlgebra.existsUnique_jordanIso_of_surjOn_thompsonIsometry_of_posHom`) to obtain a Jordan
   isomorphism $J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ agreeing with $T$ on $A_+^{-1}$.
6. Extend $T = J$ to all of $A_{\mathrm{sa}}$ using multiplicative spectrum preservation for $J$
   (`selfAdjoint.IsJordanIso.spectrum_mul_eq`) and Lemma 6, concluding $\phi(a) = s J(a)$ for all
   $a \in A_{\mathrm{sa}}$.

## Main declarations

- `Papers.arxiv_2404_04563.exists_centralSymmetry_jordanIso_of_surjective_spectrum_mul_eq`:
  Theorem 1: every surjective multiplicatively spectrum-preserving map
  $\phi \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ between the self-adjoint parts of unital
  $C^*$-algebras factors as $\phi(a) = s J(a)$ for a central symmetry $s \in B_{\mathrm{sa}}$
  ($s \in \mathcal{U}(B) \cap Z(B)$) and a Jordan isomorphism
  $J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$.
- `Papers.arxiv_2404_04563.surjective_spectrum_mul_eq_iff`: complete equivalence combining
  Theorem 1 with Equation (1) (`selfAdjoint.IsJordanIso.spectrum_mul_eq`): a map
  $\phi \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ is surjective and multiplicatively
  spectrum-preserving if and only if there exist a central symmetry $s \in B_{\mathrm{sa}}$ and a
  Jordan isomorphism $J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ such that $\phi(a) = s J(a)$
  for all $a \in A_{\mathrm{sa}}$.
- `Papers.arxiv_2404_04563.cstarMatrixTwo_negTranspose_witness`: non-vacuity check on the
  noncommutative unital $C^*$-algebra $\mathrm{M}_2(\mathbb{C})$ showing that $X \mapsto -X^{\top}$
  satisfies all hypotheses of Theorem 1 with nontrivial central symmetry $s = -I_2$ and
  non-multiplicative Jordan isomorphism $J(X) = X^{\top}$.

## Source correspondence

- `main.tex` (`arXiv:2404.04563v1`):
  - Equation (1) (`\label{jajb}`, lines 95–97): `selfAdjoint.IsJordanIso.spectrum_mul_eq` and
    `Papers.arxiv_2404_04563.surjective_spectrum_mul_eq_iff`.
  - Theorem 1 (`\label{main}`, lines 108–116; proof lines 239–283):
    `Papers.arxiv_2404_04563.exists_centralSymmetry_jordanIso_of_surjective_spectrum_mul_eq`.

## Formalization Notes

None.
-/

public section

open scoped ComplexStarModule
open Ring

namespace Papers.arxiv_2404_04563

section Helpers

/-- If $x$ is self-adjoint in a unital $C^*$-algebra $B$ and $\sigma_{\mathbb{C}}(x) = \{1\}$,
then $x = 1$. -/
private lemma eq_one_of_isSelfAdjoint_spectrum_eq_one {B : Type*} [CStarAlgebra B]
    {x : B} (hx : IsSelfAdjoint x) (hspec : spectrum ℂ x = {1}) : x = 1 := by
  nontriviality B
  have hsub_sa : IsSelfAdjoint (x - 1) := hx.sub (IsSelfAdjoint.one B)
  have hspec0 : ∀ z ∈ spectrum ℂ (x - 1), z = 0 := by
    intro z hz
    have h1 : z + 1 ∈ spectrum ℂ x := by
      have hrew : algebraMap ℂ B (z + 1) - x = algebraMap ℂ B z - (x - 1) := by
        rw [map_add, map_one]; abel
      rw [spectrum.mem_iff, hrew]
      exact hz
    rw [hspec, Set.mem_singleton_iff] at h1
    exact add_right_cancel (h1.trans (zero_add 1).symm)
  have hnorm0 : ‖x - 1‖ = 0 := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (x - 1) hsub_sa with hmem | hmem
    · exact Complex.ofReal_eq_zero.mp (hspec0 _ (spectrum.algebraMap_mem ℂ hmem))
    · exact neg_eq_zero.mp (Complex.ofReal_eq_zero.mp (hspec0 _ (spectrum.algebraMap_mem ℂ hmem)))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- For a self-adjoint element $s$ with $s^2 = 1$, $s_+ + s_- = 1$ in the spectral order. -/
private lemma posPart_add_negPart_eq_one_of_sq_eq_one {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {s : B} (hs : IsSelfAdjoint s) (hs2 : s * s = 1) :
    s⁺ + s⁻ = 1 := by
  have hsum_nonneg : 0 ≤ s⁺ + s⁻ := add_nonneg (CFC.posPart_nonneg s) (CFC.negPart_nonneg s)
  have hsum_sq : (s⁺ + s⁻) * (s⁺ + s⁻) = 1 := by
    have hsub : s⁺ - s⁻ = s := CFC.posPart_sub_negPart s hs
    have h1 : (s⁺ + s⁻) * (s⁺ + s⁻) = (s⁺ - s⁻) * (s⁺ - s⁻) +
        (2 : ℂ) • (s⁺ * s⁻ + s⁻ * s⁺) := by
      rw [two_smul]
      noncomm_ring
    rw [h1, hsub, hs2, CFC.posPart_mul_negPart s, CFC.negPart_mul_posPart s, add_zero, smul_zero,
      add_zero]
  calc s⁺ + s⁻
      = CFC.sqrt ((s⁺ + s⁻) * (s⁺ + s⁻)) := (CFC.sqrt_mul_self (s⁺ + s⁻) hsum_nonneg).symm
    _ = CFC.sqrt 1 := by rw [hsum_sq]
    _ = 1 := CFC.sqrt_one

/-- If $B$ is nontrivial and $\phi : A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ satisfies
$\sigma(\phi(1)^2) = \sigma(1_A^2)$, then $A$ is also nontrivial. -/
private lemma nontrivial_left_of_spectrum_mul_eq {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [Nontrivial B] {ϕ : selfAdjoint A → selfAdjoint B}
    (hspec : ∀ a b : selfAdjoint A,
      spectrum ℂ ((ϕ a : B) * (ϕ b : B)) = spectrum ℂ ((a : A) * (b : A))) :
    Nontrivial A := by
  by_contra hA
  rw [not_nontrivial_iff_subsingleton] at hA
  have hsp := hspec 1 1
  have hspA : spectrum ℂ ((1 : A) * (1 : A)) = ∅ := by
    rw [Subsingleton.elim ((1 : A) * (1 : A)) 0]
    exact spectrum.of_subsingleton 0
  rw [selfAdjoint.val_one, hspA] at hsp
  exact (spectrum.nonempty ((ϕ 1 : B) * (ϕ 1 : B))).ne_empty hsp

/-- For a surjective multiplicatively spectrum-preserving map $\phi : A_{\mathrm{sa}} \to
B_{\mathrm{sa}}$, $s = \phi(1)$ satisfies $s^2 = 1$ and lies in the center of $B$. -/
private lemma phi_one_isCentralSymmetry {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ϕ : selfAdjoint A → selfAdjoint B} (hsurj : Function.Surjective ϕ)
    (hspec : ∀ a b : selfAdjoint A,
      spectrum ℂ ((ϕ a : B) * (ϕ b : B)) = spectrum ℂ ((a : A) * (b : A))) :
    let s : B := (ϕ 1 : B)
    s * s = 1 ∧ s ∈ Subring.center B := by
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  set s : B := (ϕ 1 : B)
  have hs_sa : IsSelfAdjoint s := (ϕ 1).2
  have hs2 : s * s = 1 := by
    nontriviality B
    have : Nontrivial A := nontrivial_left_of_spectrum_mul_eq hspec
    have hs2_sa : IsSelfAdjoint (s * s) := by rw [IsSelfAdjoint, star_mul, hs_sa.star_eq]
    apply eq_one_of_isSelfAdjoint_spectrum_eq_one hs2_sa
    have hsp := hspec 1 1
    simpa [s, spectrum.one_eq] using hsp
  have hreal : ∀ y : B, IsSelfAdjoint y → spectrum ℂ (s * y) ⊆ Set.range Complex.ofReal := by
    intro y hy
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    have hsy : s * y = (ϕ 1 : B) * (ϕ x : B) := by simp [s, hx]
    rw [hsy, hspec 1 x, selfAdjoint.val_one, one_mul]
    intro μ hμ
    exact ⟨μ.re, (x.2.mem_spectrum_eq_re hμ).symm⟩
  have horth : ∀ y : B, s⁺ * y * s⁻ = 0 :=
    (forall_isSelfAdjoint_spectrum_mul_subset_real_iff hs_sa).mp hreal
  have hsum : s⁺ + s⁻ = 1 := posPart_add_negPart_eq_one_of_sq_eq_one hs_sa hs2
  have hsub : s⁺ - s⁻ = s := CFC.posPart_sub_negPart s hs_sa
  have hcomm_sa : ∀ y : B, IsSelfAdjoint y → s * y = y * s := by
    intro y hy
    have h1 : s⁺ * y * s⁻ = 0 := horth y
    have h2 : s⁻ * y * s⁺ = 0 := by
      apply star_eq_zero.mp
      calc star (s⁻ * y * s⁺)
          = s⁺ * y * s⁻ := by
            simp only [star_mul, (CFC.posPart_nonneg s).isSelfAdjoint.star_eq,
              (CFC.negPart_nonneg s).isSelfAdjoint.star_eq, hy.star_eq, mul_assoc]
        _ = 0 := h1
    have hsy_eq : s * y = s⁺ * y * s⁺ - s⁻ * y * s⁻ := by
      calc s * y = (s⁺ - s⁻) * y * (s⁺ + s⁻) := by rw [hsub, hsum, mul_one]
        _ = s⁺ * y * s⁺ + s⁺ * y * s⁻ - s⁻ * y * s⁺ - s⁻ * y * s⁻ := by noncomm_ring
        _ = s⁺ * y * s⁺ - s⁻ * y * s⁻ := by rw [h1, h2, add_zero, sub_zero]
    have hsy_sa : IsSelfAdjoint (s * y) := by
      rw [hsy_eq, IsSelfAdjoint, star_sub, star_mul, star_mul, star_mul, star_mul,
        (CFC.posPart_nonneg s).isSelfAdjoint.star_eq,
        (CFC.negPart_nonneg s).isSelfAdjoint.star_eq, hy.star_eq]
      simp only [mul_assoc]
    calc s * y = star (s * y) := hsy_sa.star_eq.symm
      _ = y * s := by rw [star_mul, hs_sa.star_eq, hy.star_eq]
  refine ⟨hs2, Subring.mem_center_iff.mpr fun y ↦ ?_⟩
  rw [← realPart_add_I_smul_imaginaryPart y, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    hcomm_sa _ (ℜ y).2, hcomm_sa _ (ℑ y).2]

/-- Strictly positive membership characterized via the complex spectrum in a unital $C^*$-algebra.
-/
private lemma isStrictlyPositive_iff_spectrum_subset_pos {C : Type*} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {x : C} (hx : IsSelfAdjoint x) :
    IsStrictlyPositive x ↔ ∀ z ∈ spectrum ℂ x, 0 < z.re := by
  rw [CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos]
  refine ⟨fun ⟨_, hsp⟩ z hz ↦ ?_, fun hre ↦ ⟨hx, fun r hr ↦ ?_⟩⟩
  · have hzeq : z = (z.re : ℂ) := hx.mem_spectrum_eq_re hz
    have hrmem : z.re ∈ spectrum ℝ x :=
      (spectrum.algebraMap_mem_iff (R := ℝ) (S := ℂ) (a := x)).mp (hzeq ▸ hz)
    exact hsp z.re hrmem
  · simpa using hre (r : ℂ) (spectrum.algebraMap_mem ℂ hr)

/-- If two self-adjoint elements of unital $C^*$-algebras have identical real spectra, then their
norms are bounded by each other. -/
private lemma norm_le_of_spectrum_real_eq {C D : Type*} [CStarAlgebra C] [CStarAlgebra D]
    {u : C} {v : D} (hu : IsSelfAdjoint u) (hsp : spectrum ℝ u = spectrum ℝ v) :
    ‖u‖ ≤ ‖v‖ := by
  obtain (_ | _) := subsingleton_or_nontrivial C
  · rw [Subsingleton.elim u 0, norm_zero]
    exact norm_nonneg v
  · have hD_nt : Nontrivial D := by
      by_contra hD
      rw [not_nontrivial_iff_subsingleton] at hD
      have hne : (spectrum ℝ u).Nonempty := by
        rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum u hu with hmem | hmem
        · exact ⟨‖u‖, hmem⟩
        · exact ⟨-‖u‖, hmem⟩
      rw [hsp, Subsingleton.elim v 0, spectrum.of_subsingleton 0] at hne
      exact hne.ne_empty rfl
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum u hu with hmem | hmem
    · rw [hsp] at hmem
      have h1 : ‖((‖u‖ : ℝ) : ℂ)‖ ≤ ‖v‖ :=
        spectrum.norm_le_norm_of_mem (spectrum.algebraMap_mem ℂ hmem)
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)] using h1
    · rw [hsp] at hmem
      have h1 : ‖((-‖u‖ : ℝ) : ℂ)‖ ≤ ‖v‖ :=
        spectrum.norm_le_norm_of_mem (spectrum.algebraMap_mem ℂ hmem)
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (norm_nonneg u)] using h1

/-- Equality of complex spectra of two strictly positive elements implies equality of the norms of
their continuous-functional-calculus logarithms. -/
private lemma norm_log_eq_of_spectrum_eq {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {x : A} {y : B} (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y)
    (hspec : spectrum ℂ x = spectrum ℂ y) :
    ‖CFC.log x‖ = ‖CFC.log y‖ := by
  have hspecR : spectrum ℝ x = spectrum ℝ y := by
    ext r
    rw [← spectrum.algebraMap_mem_iff (R := ℝ) (S := ℂ) (a := x),
      ← spectrum.algebraMap_mem_iff (R := ℝ) (S := ℂ) (a := y), hspec]
  have hx_pos : ∀ r ∈ spectrum ℝ x, 0 < r :=
    (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hx).2
  have hy_pos : ∀ r ∈ spectrum ℝ y, 0 < r :=
    (CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hy).2
  have hspec_log : spectrum ℝ (CFC.log x) = spectrum ℝ (CFC.log y) := by
    rw [CFC.log, CFC.log,
      cfc_map_spectrum Real.log x hx.isSelfAdjoint
        (Real.continuousOn_log.mono fun r hr ↦ (hx_pos r hr).ne'),
      cfc_map_spectrum Real.log y hy.isSelfAdjoint
        (Real.continuousOn_log.mono fun r hr ↦ (hy_pos r hr).ne'),
      hspecR]
  have hlogx_sa : IsSelfAdjoint (CFC.log x) := cfc_predicate Real.log x
  have hlogy_sa : IsSelfAdjoint (CFC.log y) := cfc_predicate Real.log y
  exact le_antisymm (norm_le_of_spectrum_real_eq hlogx_sa hspec_log)
    (norm_le_of_spectrum_real_eq hlogy_sa hspec_log.symm)

/-- For any strictly positive $x$ and arbitrary $y$ in a unital $C^*$-algebra,
$\sigma_{\mathbb{C}}(x^{1/2} y x^{1/2}) = \sigma_{\mathbb{C}}(x y)$. -/
private lemma spectrum_conjSqrt_eq_mul_left {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {x y : C} (hx : IsStrictlyPositive x) :
    spectrum ℂ (CFC.conjSqrt x y) = spectrum ℂ (x * y) := by
  have hsqrt_unit : IsUnit (CFC.sqrt x) := hx.sqrt.isUnit
  have hsqrt_sq : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x hx.nonneg
  have hzero_iff : (0 : ℂ) ∈ spectrum ℂ (CFC.conjSqrt x y) ↔ (0 : ℂ) ∈ spectrum ℂ (x * y) := by
    rw [spectrum.mem_iff, spectrum.mem_iff, map_zero, zero_sub, zero_sub, IsUnit.neg_iff,
      IsUnit.neg_iff, CFC.conjSqrt_apply, mul_assoc, hsqrt_unit.mul_left_iff,
      hsqrt_unit.mul_right_iff, hx.isUnit.mul_left_iff]
  ext z
  by_cases hz : z = 0
  · subst hz; exact hzero_iff
  · have h1 : z ∈ spectrum ℂ ((CFC.sqrt x * y) * CFC.sqrt x) \ {0} ↔
        z ∈ spectrum ℂ (CFC.sqrt x * (CFC.sqrt x * y)) \ {0} := by
      rw [spectrum_mul_diff_zero_comm]
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hz, not_false_eq_true, and_true] at h1
    rw [CFC.conjSqrt_apply, h1, ← mul_assoc, hsqrt_sq]

/-- For any strictly positive $x$ and arbitrary $y$ in a unital $C^*$-algebra,
$\sigma_{\mathbb{C}}(x^{-1/2} y x^{-1/2}) = \sigma_{\mathbb{C}}(y x^{-1})$. -/
private lemma spectrum_conjSqrt_inv_eq {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {x y : C} (hx : IsStrictlyPositive x) :
    spectrum ℂ (CFC.conjSqrt x⁻¹ʳ y) = spectrum ℂ (y * x⁻¹ʳ) := by
  have hsqrt_unit : IsUnit (CFC.sqrt x⁻¹ʳ) := hx.ringInverse.sqrt.isUnit
  have hsqrt_sq : CFC.sqrt x⁻¹ʳ * CFC.sqrt x⁻¹ʳ = x⁻¹ʳ :=
    CFC.sqrt_mul_sqrt_self x⁻¹ʳ hx.ringInverse.nonneg
  have hzero_iff : (0 : ℂ) ∈ spectrum ℂ (CFC.conjSqrt x⁻¹ʳ y) ↔
      (0 : ℂ) ∈ spectrum ℂ (y * x⁻¹ʳ) := by
    rw [spectrum.mem_iff, spectrum.mem_iff, map_zero, zero_sub, zero_sub, IsUnit.neg_iff,
      IsUnit.neg_iff, CFC.conjSqrt_apply, mul_assoc, hsqrt_unit.mul_left_iff,
      hsqrt_unit.mul_right_iff, hx.ringInverse.isUnit.mul_right_iff]
  ext z
  by_cases hz : z = 0
  · subst hz; exact hzero_iff
  · have h1 : z ∈ spectrum ℂ (CFC.sqrt x⁻¹ʳ * (y * CFC.sqrt x⁻¹ʳ)) \ {0} ↔
        z ∈ spectrum ℂ ((y * CFC.sqrt x⁻¹ʳ) * CFC.sqrt x⁻¹ʳ) \ {0} := by
      rw [spectrum_mul_diff_zero_comm]
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hz, not_false_eq_true, and_true] at h1
    rw [CFC.conjSqrt_apply, mul_assoc, h1, mul_assoc, hsqrt_sq]

/-- Positive real scaling of the complex spectrum: for $t > 0$ and $z$ in a unital $C^*$-algebra,
$\sigma_{\mathbb{C}}(t z) = t \cdot \sigma_{\mathbb{C}}(z)$. -/
private lemma spectrum_pos_smul {C : Type*} [CStarAlgebra C] {t : ℝ} (ht : 0 < t) (z : C) :
    spectrum ℂ (t • z) = ((t : ℂ) • ·) '' spectrum ℂ z := by
  have htc : t • z = (t : ℂ) • z := (Complex.coe_smul t z).symm
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let tu : ℂˣ := Units.mk0 (t : ℂ) htne
  have htu : tu • z = t • z := by
    rw [htc]
    rfl
  rw [← htu]
  ext μ
  constructor
  · intro hμ
    refine ⟨(t : ℂ)⁻¹ * μ, ?_, by simp [mul_inv_cancel_left₀ htne]⟩
    have hEq : tu • ((t : ℂ)⁻¹ * μ) = μ := by
      change (t : ℂ) * ((t : ℂ)⁻¹ * μ) = μ
      simp [mul_inv_cancel_left₀ htne]
    exact (spectrum.smul_mem_smul_iff (a := z) (s := (t : ℂ)⁻¹ * μ) (r := tu)).mp (hEq.symm ▸ hμ)
  · rintro ⟨ν, hν, rfl⟩
    exact (spectrum.smul_mem_smul_iff (a := z) (s := ν) (r := tu)).mpr hν

/-- If $x$ and $y$ are strictly positive in a unital $C^*$-algebra, then
`CFC.conjSqrt x y = x^{1/2} y x^{1/2}` is strictly positive. -/
private lemma isStrictlyPositive_conjSqrt {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {x y : C} (hx : IsStrictlyPositive x) (hy : IsStrictlyPositive y) :
    IsStrictlyPositive (CFC.conjSqrt x y) := by
  have h := hx.sqrt.isUnit.isStrictlyPositive_star_right_conjugate_iff.mpr hy
  rwa [(CFC.sqrt_nonneg x).isSelfAdjoint.star_eq, ← CFC.conjSqrt_apply] at h

end Helpers

section MainTheorem

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Let $A$ and $B$ be unital $C^*$-algebras, and suppose a surjective map
$\phi \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ satisfies
$\sigma_{\mathbb{C}}(\phi(a)\phi(b)) = \sigma_{\mathbb{C}}(ab)$ for all $a, b \in A_{\mathrm{sa}}$.
Then there exist a central symmetry $s \in B_{\mathrm{sa}}$ ($s \in \mathcal{U}(B) \cap Z(B)$) and
a Jordan isomorphism $J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ such that $\phi(a) = s J(a)$
for all $a \in A_{\mathrm{sa}}$. -/
theorem exists_centralSymmetry_jordanIso_of_surjective_spectrum_mul_eq
    {ϕ : selfAdjoint A → selfAdjoint B}
    (hsurj : Function.Surjective ϕ)
    (hspec : ∀ a b : selfAdjoint A,
      spectrum ℂ ((ϕ a : B) * (ϕ b : B)) = spectrum ℂ ((a : A) * (b : A))) :
    ∃ (s : selfAdjoint B) (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B),
      (s : B) ∈ unitary B ∧ (s : B) ∈ Subring.center B ∧ selfAdjoint.IsJordanIso J ∧
        ∀ a : selfAdjoint A, (ϕ a : B) = (s : B) * (J a : B) := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  let _ := CStarAlgebra.spectralOrderedRing B
  -- Step 1: s = ϕ(1) is a central symmetry.
  set s : selfAdjoint B := ϕ 1
  obtain ⟨hs2, hs_center⟩ := phi_one_isCentralSymmetry hsurj hspec
  have hs_unit : (s : B) ∈ unitary B :=
    Unitary.mem_iff.mpr ⟨by rw [s.2.star_eq, hs2], by rw [s.2.star_eq, hs2]⟩
  have hs_comm : ∀ y : B, y * (s : B) = (s : B) * y := Subring.mem_center_iff.mp hs_center
  -- Step 2: Define T(a) = s * ϕ(a) on selfAdjoint A.
  let Tsa : selfAdjoint A → selfAdjoint B := fun a ↦
    ⟨(s : B) * (ϕ a : B), by
      rw [selfAdjoint.mem_iff, star_mul, s.2.star_eq, (ϕ a).2.star_eq, hs_comm]⟩
  have hTsa_val : ∀ a : selfAdjoint A, (Tsa a : B) = (s : B) * (ϕ a : B) := fun _ ↦ rfl
  have hTsa_one : Tsa 1 = 1 := Subtype.ext hs2
  have hTsa_surj : Function.Surjective Tsa := by
    intro y
    have hsy_sa : IsSelfAdjoint ((s : B) * (y : B)) := by
      rw [IsSelfAdjoint, star_mul, s.2.star_eq, y.2.star_eq, hs_comm]
    obtain ⟨x, hx⟩ := hsurj ⟨(s : B) * (y : B), hsy_sa⟩
    refine ⟨x, Subtype.ext ?_⟩
    rw [hTsa_val, congrArg Subtype.val hx, ← mul_assoc, hs2, one_mul]
  have hTsa_spec_mul : ∀ a b : selfAdjoint A,
      spectrum ℂ ((Tsa a : B) * (Tsa b : B)) = spectrum ℂ ((a : A) * (b : A)) := by
    intro a b
    have hmul : (Tsa a : B) * (Tsa b : B) = (ϕ a : B) * (ϕ b : B) := by
      calc (Tsa a : B) * (Tsa b : B)
          = (s : B) * ((ϕ a : B) * (s : B)) * (ϕ b : B) := by simp only [hTsa_val, mul_assoc]
        _ = ((s : B) * (s : B)) * ((ϕ a : B) * (ϕ b : B)) := by
            rw [hs_comm (ϕ a : B)]; simp only [mul_assoc]
        _ = (ϕ a : B) * (ϕ b : B) := by rw [hs2, one_mul]
    rw [hmul, hspec a b]
  have hTsa_spec : ∀ a : selfAdjoint A, spectrum ℂ (Tsa a : B) = spectrum ℂ (a : A) := by
    intro a
    simpa [hTsa_one, mul_one] using hTsa_spec_mul a 1
  -- Extend T to A → B via the real part to apply Hatori–Molnár on A_+⁻¹.
  let T : A → B := fun x ↦ (Tsa (ℜ x) : B)
  have hT_coe : ∀ a : selfAdjoint A, T (a : A) = (Tsa a : B) := fun a ↦ by
    simp only [T, selfAdjoint.realPart_coe]
  have hT_one : T 1 = 1 := by
    simpa using (hT_coe 1).trans (congrArg Subtype.val hTsa_one)
  have hT_sp_iff : ∀ a : selfAdjoint A,
      IsStrictlyPositive (Tsa a : B) ↔ IsStrictlyPositive (a : A) := by
    intro a
    rw [isStrictlyPositive_iff_spectrum_subset_pos (Tsa a).2,
      isStrictlyPositive_iff_spectrum_subset_pos a.2, hTsa_spec a]
  have hT_maps : Set.MapsTo T {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y} := by
    intro x hx
    rw [Set.mem_ofPred_eq, show T x = (Tsa ⟨x, hx.isSelfAdjoint⟩ : B) from
      hT_coe ⟨x, hx.isSelfAdjoint⟩]
    exact (hT_sp_iff ⟨x, hx.isSelfAdjoint⟩).mpr hx
  have hT_surj : Set.SurjOn T {x : A | IsStrictlyPositive x} {y : B | IsStrictlyPositive y} := by
    intro y hy
    obtain ⟨a, ha⟩ := hTsa_surj ⟨y, hy.isSelfAdjoint⟩
    have ha_sp : IsStrictlyPositive (a : A) :=
      (hT_sp_iff a).mp (by simpa [ha] using hy)
    refine ⟨(a : A), ha_sp, ?_⟩
    rw [hT_coe a, ha]
  -- Step 3: T(x⁻¹) = T(x)⁻¹ on A_+⁻¹ and Thompson isometry.
  have hT_inv : ∀ x : A, IsStrictlyPositive x → T x⁻¹ʳ = (T x)⁻¹ʳ := by
    intro x hx
    obtain (_ | _) := subsingleton_or_nontrivial B
    · exact Subsingleton.elim _ _
    · have : Nontrivial A := nontrivial_left_of_spectrum_mul_eq hspec
      have hTx : IsStrictlyPositive (T x) := hT_maps hx
      have hxinv : IsStrictlyPositive x⁻¹ʳ := hx.ringInverse
      have hTxinv : IsStrictlyPositive (T x⁻¹ʳ) := hT_maps hxinv
      have hmul_spec : spectrum ℂ (T x * T x⁻¹ʳ) = {1} := by
        have h1 := hTsa_spec_mul ⟨x, hx.isSelfAdjoint⟩ ⟨x⁻¹ʳ, hxinv.isSelfAdjoint⟩
        rw [← hT_coe ⟨x, hx.isSelfAdjoint⟩, ← hT_coe ⟨x⁻¹ʳ, hxinv.isSelfAdjoint⟩] at h1
        change spectrum ℂ (T x * T x⁻¹ʳ) = spectrum ℂ (x * x⁻¹ʳ) at h1
        rw [h1, Ring.mul_inverse_cancel x hx.isUnit, spectrum.one_eq]
      have hconj_spec : spectrum ℂ (CFC.conjSqrt (T x) (T x⁻¹ʳ)) = {1} := by
        rw [spectrum_conjSqrt_eq_mul_left hTx, hmul_spec]
      have hconj_sa : IsSelfAdjoint (CFC.conjSqrt (T x) (T x⁻¹ʳ)) :=
        (isStrictlyPositive_conjSqrt hTx hTxinv).isSelfAdjoint
      have hconj_one : CFC.sqrt (T x) * T x⁻¹ʳ * CFC.sqrt (T x) = 1 := by
        have h1 := eq_one_of_isSelfAdjoint_spectrum_eq_one hconj_sa hconj_spec
        rwa [CFC.conjSqrt_apply] at h1
      have hmul_one : T x * T x⁻¹ʳ = 1 := by
        have hsqrt_sq : CFC.sqrt (T x) * CFC.sqrt (T x) = T x :=
          CFC.sqrt_mul_sqrt_self (T x) hTx.nonneg
        have hinv_sqrt : CFC.sqrt (T x) * (CFC.sqrt (T x))⁻¹ʳ = 1 :=
          Ring.mul_inverse_cancel _ hTx.sqrt.isUnit
        calc T x * T x⁻¹ʳ
            = (CFC.sqrt (T x) * CFC.sqrt (T x)) * T x⁻¹ʳ *
                (CFC.sqrt (T x) * (CFC.sqrt (T x))⁻¹ʳ) := by
              rw [hsqrt_sq, hinv_sqrt, mul_one]
          _ = CFC.sqrt (T x) * (CFC.sqrt (T x) * T x⁻¹ʳ * CFC.sqrt (T x)) *
                (CFC.sqrt (T x))⁻¹ʳ := by simp only [mul_assoc]
          _ = CFC.sqrt (T x) * 1 * (CFC.sqrt (T x))⁻¹ʳ := by rw [hconj_one]
          _ = 1 := by rw [mul_one, hinv_sqrt]
      calc T x⁻¹ʳ
          = (T x)⁻¹ʳ * (T x * T x⁻¹ʳ) := by
            rw [← mul_assoc, Ring.inverse_mul_cancel _ hTx.isUnit, one_mul]
        _ = (T x)⁻¹ʳ := by rw [hmul_one, mul_one]
  have hT_iso : ∀ x y : A, IsStrictlyPositive x → IsStrictlyPositive y →
      CStarAlgebra.thompsonDist (T x) (T y) = CStarAlgebra.thompsonDist x y := by
    intro x y hx hy
    have hTx : IsStrictlyPositive (T x) := hT_maps hx
    have hTy : IsStrictlyPositive (T y) := hT_maps hy
    have hxinv : IsStrictlyPositive x⁻¹ʳ := hx.ringInverse
    have hconjA : IsStrictlyPositive (CFC.conjSqrt x⁻¹ʳ y) :=
      isStrictlyPositive_conjSqrt hxinv hy
    have hconjB : IsStrictlyPositive (CFC.conjSqrt (T x)⁻¹ʳ (T y)) :=
      isStrictlyPositive_conjSqrt hTx.ringInverse hTy
    have hspec_conj :
        spectrum ℂ (CFC.conjSqrt (T x)⁻¹ʳ (T y)) = spectrum ℂ (CFC.conjSqrt x⁻¹ʳ y) := by
      rw [spectrum_conjSqrt_inv_eq hTx, spectrum_conjSqrt_inv_eq hx, ← hT_inv x hx]
      have h1 := hTsa_spec_mul ⟨y, hy.isSelfAdjoint⟩ ⟨x⁻¹ʳ, hxinv.isSelfAdjoint⟩
      rw [← hT_coe ⟨y, hy.isSelfAdjoint⟩, ← hT_coe ⟨x⁻¹ʳ, hxinv.isSelfAdjoint⟩] at h1
      exact h1
    rw [CStarAlgebra.thompsonDist_def, CStarAlgebra.thompsonDist_def]
    exact norm_log_eq_of_spectrum_eq hconjB hconjA hspec_conj
  -- Step 4: Positive homogeneity T(t • x) = t • T(x) on A_+⁻¹ via Lemma 6.
  have hT_posHom : ∀ (t : ℝ), 0 < t → ∀ x : A, IsStrictlyPositive x → T (t • x) = t • T x := by
    intro t ht x hx
    have htx : IsStrictlyPositive (t • x) := by
      have h1 : IsStrictlyPositive (t • (1 : A)) :=
        (CStarAlgebra.isStrictlyPositive_iff_exists_pos_smul_one_le _).mpr
          ⟨(IsSelfAdjoint.all t).smul (IsSelfAdjoint.one A), t, ht, le_rfl⟩
      have hnonneg : 0 ≤ t • x := smul_nonneg ht.le hx.nonneg
      have hunit : IsUnit (t • x) := by
        simpa [smul_mul_assoc, one_mul] using h1.isUnit.mul hx.isUnit
      exact IsStrictlyPositive.iff_of_unital.mpr ⟨hnonneg, hunit⟩
    have hTx : IsStrictlyPositive (T x) := hT_maps hx
    have hTtx : IsStrictlyPositive (T (t • x)) := hT_maps htx
    apply eq_of_forall_isStrictlyPositive_spectrum_mul_eq hTtx.isSelfAdjoint
      ((IsSelfAdjoint.all t).smul hTx.isSelfAdjoint)
    intro y hy
    obtain ⟨u, hu, hTu⟩ := hT_surj hy
    have h1 : spectrum ℂ (T (t • x) * y) = spectrum ℂ ((t • x) * u) := by
      rw [← hTu]
      have h := hTsa_spec_mul ⟨t • x, htx.isSelfAdjoint⟩ ⟨u, hu.isSelfAdjoint⟩
      rw [← hT_coe ⟨t • x, htx.isSelfAdjoint⟩, ← hT_coe ⟨u, hu.isSelfAdjoint⟩] at h
      exact h
    have h2 : spectrum ℂ (T x * y) = spectrum ℂ (x * u) := by
      rw [← hTu]
      have h := hTsa_spec_mul ⟨x, hx.isSelfAdjoint⟩ ⟨u, hu.isSelfAdjoint⟩
      rw [← hT_coe ⟨x, hx.isSelfAdjoint⟩, ← hT_coe ⟨u, hu.isSelfAdjoint⟩] at h
      exact h
    rw [h1, smul_mul_assoc, smul_mul_assoc, spectrum_pos_smul ht (x * u),
      spectrum_pos_smul ht (T x * y), h2]
  -- Step 5: Apply Hatori–Molnár rigidity to obtain Jordan isomorphism J agreeing with T on A_+⁻¹.
  obtain ⟨J, ⟨hJ_iso, hTJ_pos⟩, _⟩ :=
    CStarAlgebra.existsUnique_jordanIso_of_surjOn_thompsonIsometry_of_posHom
      hT_maps hT_surj hT_iso hT_one hT_posHom
  -- Step 6: Extend T = J to all of selfAdjoint A via spectrum_mul_eq + Lemma 6.
  have hTJ_all : ∀ a : selfAdjoint A, (Tsa a : B) = (J a : B) := by
    intro a
    apply eq_of_forall_isStrictlyPositive_spectrum_mul_eq (Tsa a).2 (J a).2
    intro y hy
    obtain ⟨x, hx, hTx⟩ := hT_surj hy
    have hJx : (J ⟨x, hx.isSelfAdjoint⟩ : B) = y := by
      rw [← selfAdjoint.complexify_coe J ⟨x, hx.isSelfAdjoint⟩, ← hTJ_pos x hx, hTx]
    have hT_eq : spectrum ℂ ((Tsa a : B) * y) = spectrum ℂ ((a : A) * x) := by
      rw [← hTx, hT_coe ⟨x, hx.isSelfAdjoint⟩]
      exact hTsa_spec_mul a ⟨x, hx.isSelfAdjoint⟩
    have hJ_eq : spectrum ℂ ((J a : B) * y) = spectrum ℂ ((a : A) * x) := by
      rw [← hJx]
      exact hJ_iso.spectrum_mul_eq a ⟨x, hx.isSelfAdjoint⟩
    rw [hT_eq, hJ_eq]
  refine ⟨s, J, hs_unit, hs_center, hJ_iso, fun a ↦ ?_⟩
  calc (ϕ a : B)
      = ((s : B) * (s : B)) * (ϕ a : B) := by rw [hs2, one_mul]
    _ = (s : B) * (Tsa a : B) := by rw [hTsa_val, mul_assoc]
    _ = (s : B) * (J a : B) := by rw [hTJ_all a]

/-- A map $\phi \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ between the self-adjoint parts of unital
$C^*$-algebras is surjective and multiplicatively spectrum-preserving
($\sigma_{\mathbb{C}}(\phi(a)\phi(b)) = \sigma_{\mathbb{C}}(ab)$ for all $a, b \in A_{\mathrm{sa}}$)
if and only if there exist a central symmetry $s \in B_{\mathrm{sa}}$
($s \in \mathcal{U}(B) \cap Z(B)$) and a Jordan isomorphism
$J \colon A_{\mathrm{sa}} \to B_{\mathrm{sa}}$ such that $\phi(a) = s J(a)$ for all
$a \in A_{\mathrm{sa}}$. -/
theorem surjective_spectrum_mul_eq_iff (ϕ : selfAdjoint A → selfAdjoint B) :
    (Function.Surjective ϕ ∧
      ∀ a b : selfAdjoint A,
        spectrum ℂ ((ϕ a : B) * (ϕ b : B)) = spectrum ℂ ((a : A) * (b : A))) ↔
      ∃ (s : selfAdjoint B) (J : selfAdjoint A →ₗ[ℝ] selfAdjoint B),
        (s : B) ∈ unitary B ∧ (s : B) ∈ Subring.center B ∧ selfAdjoint.IsJordanIso J ∧
          ∀ a : selfAdjoint A, (ϕ a : B) = (s : B) * (J a : B) := by
  refine ⟨fun ⟨hsurj, hspec⟩ ↦ exists_centralSymmetry_jordanIso_of_surjective_spectrum_mul_eq
    hsurj hspec, ?_⟩
  rintro ⟨s, J, hs_unit, hs_center, hJ_iso, hϕ⟩
  have hs2 : (s : B) * (s : B) = 1 := by
    have h := (Unitary.mem_iff.mp hs_unit).1
    rwa [s.2.star_eq] at h
  have hs_comm : ∀ y : B, y * (s : B) = (s : B) * y := Subring.mem_center_iff.mp hs_center
  refine ⟨?_, ?_⟩
  · intro y
    have hsy_sa : IsSelfAdjoint ((s : B) * (y : B)) := by
      rw [IsSelfAdjoint, star_mul, s.2.star_eq, y.2.star_eq, hs_comm]
    obtain ⟨a, ha⟩ := hJ_iso.2.2 ⟨(s : B) * (y : B), hsy_sa⟩
    refine ⟨a, Subtype.ext ?_⟩
    rw [hϕ a, congrArg Subtype.val ha, ← mul_assoc, hs2, one_mul]
  · intro a b
    have hmul : (ϕ a : B) * (ϕ b : B) = (J a : B) * (J b : B) := by
      calc (ϕ a : B) * (ϕ b : B)
          = (s : B) * ((J a : B) * (s : B)) * (J b : B) := by
            simp only [hϕ a, hϕ b, mul_assoc]
        _ = ((s : B) * (s : B)) * ((J a : B) * (J b : B)) := by
            rw [hs_comm (J a : B)]; simp only [mul_assoc]
        _ = (J a : B) * (J b : B) := by rw [hs2, one_mul]
    rw [hmul, hJ_iso.spectrum_mul_eq a b]

end MainTheorem

section NonVacuityWitness

/-- Concrete intended-domain non-vacuity witness on the noncommutative unital $C^*$-algebra
$\mathrm{M}_2(\mathbb{C})$: the map $\phi(X) = -X^{\top}$ on
$\mathrm{M}_2(\mathbb{C})_{\mathrm{sa}}$ is surjective, multiplicatively spectrum-preserving, and
factors with the nontrivial central symmetry $s = -I_2 \neq I_2$ and the non-multiplicative Jordan
isomorphism $J(X) = X^{\top}$. -/
theorem cstarMatrixTwo_negTranspose_witness :
    let M2 := CStarMatrix (Fin 2) (Fin 2) ℂ
    let ϕ : selfAdjoint M2 → selfAdjoint M2 :=
      fun a ↦ -CStarAlgebra.cstarMatrixTwoTranspose a
    Function.Surjective ϕ ∧
      (∀ a b : selfAdjoint M2,
        spectrum ℂ ((ϕ a : M2) * (ϕ b : M2)) = spectrum ℂ ((a : M2) * (b : M2))) ∧
      (ϕ 1 : M2) = -1 ∧ (ϕ 1 : M2) ≠ 1 := by
  let M2 := CStarMatrix (Fin 2) (Fin 2) ℂ
  let ϕ : selfAdjoint M2 → selfAdjoint M2 :=
    fun a ↦ -CStarAlgebra.cstarMatrixTwoTranspose a
  have hsurj : Function.Surjective ϕ := by
    intro y
    obtain ⟨x, hx⟩ := CStarAlgebra.isJordanIso_cstarMatrixTwoTranspose.2.2 (-y)
    exact ⟨x, by simp [ϕ, hx]⟩
  have hspec : ∀ a b : selfAdjoint M2,
      spectrum ℂ ((ϕ a : M2) * (ϕ b : M2)) = spectrum ℂ ((a : M2) * (b : M2)) := by
    intro a b
    have hmul : (ϕ a : M2) * (ϕ b : M2) =
        (CStarAlgebra.cstarMatrixTwoTranspose a : M2) *
          (CStarAlgebra.cstarMatrixTwoTranspose b : M2) := by
      simp [ϕ]
    rw [hmul]
    exact CStarAlgebra.isJordanIso_cstarMatrixTwoTranspose.spectrum_mul_eq a b
  have hphi1 : (ϕ 1 : M2) = -1 := by
    have h1 := CStarAlgebra.isJordanIso_cstarMatrixTwoTranspose.map_one
    change -((CStarAlgebra.cstarMatrixTwoTranspose 1 : selfAdjoint M2) : M2) = -1
    rw [h1]
    rfl
  have hne : (ϕ 1 : M2) ≠ 1 := by
    rw [hphi1]
    intro h
    have h00 := congrArg (fun X : M2 ↦ X 0 0) h
    change (-1 : ℂ) = (1 : ℂ) at h00
    norm_num at h00
  exact ⟨hsurj, hspec, hphi1, hne⟩

end NonVacuityWitness

end Papers.arxiv_2404_04563
