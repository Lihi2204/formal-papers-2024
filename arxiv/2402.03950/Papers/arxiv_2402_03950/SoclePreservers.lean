module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Schulz, "Banach algebra mappings
   preserving the invertibility of linear pencils", arXiv:2402.03950,
   https://arxiv.org/abs/2402.03950, DOI: https://doi.org/10.1016/j.laa.2024.03.017. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.SocleTrace
public import PaperLib.Analysis.BanachAlgebra.SpectralRankDensity
public import Papers.arxiv_2402_03950.InvertibilityVariation

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Linear Pencil Invertibility Preservers on Semisimple Banach Algebras

Formalization of the preparatory results in Section 3 (*Classification of mappings preserving the
invertibility of linear pencils*) of Francois Schulz, "Banach algebra mappings preserving the
invertibility of linear pencils" (`arXiv:2402.03950`, DOI `10.1016/j.laa.2024.03.017`).

Given mappings `φ ψ : A → B` between complex unital Banach algebras preserving the invertibility of
linear pencils in both directions, we prove injectivity when `A` is semisimple and, under
surjectivity of `φ` and `ψ`, establish invertibility preservation, semisimplicity of `B`, vanishing
at zero, homogeneity, symmetry of the pencil condition, spectral-rank preservation, and `ℂ`-linear
bijectivity of the restrictions of `φ` and `ψ` to `TauCeti.socle A A`.

## Main declarations

* `Papers.arxiv_2402_03950.PreservesLinearPencilInvertibility`,
  `Papers.arxiv_2402_03950.preservesLinearPencilInvertibility_def`,
  `Papers.arxiv_2402_03950.preservesLinearPencilInvertibility_iff`,
  `Papers.arxiv_2402_03950.PreservesLinearPencilInvertibility.symm`.
* `Papers.arxiv_2402_03950.injective_of_preservesLinearPencilInvertibility`.
* `Papers.arxiv_2402_03950.invert_properties_of_preservesLinearPencilInvertibility`,
  `Papers.arxiv_2402_03950.isUnit_iff_isUnit_of_preservesLinearPencilInvertibility`.
* `Papers.arxiv_2402_03950.preservesLinearPencilInvertibility_swap`,
  `Papers.arxiv_2402_03950.homogeneous_of_preservesLinearPencilInvertibility`.
* `Papers.arxiv_2402_03950.spectralRank_eq_iff_iSup_isUnit_add`,
  `Papers.arxiv_2402_03950.spectralRank_eq_of_preservesLinearPencilInvertibility`.
* `Papers.arxiv_2402_03950.mem_socle_iff_of_preservesLinearPencilInvertibility`,
  `Papers.arxiv_2402_03950.map_add_on_socle_of_preservesLinearPencilInvertibility`,
  `Papers.arxiv_2402_03950.socle_linear_bijective_of_preservesLinearPencilInvertibility`.

## Source correspondence

Corresponds to the pencil condition and preparatory results of Section 3 of
`main.tex` (`arXiv:2402.03950`):
* `\eqref{eqcond}`: `Papers.arxiv_2402_03950.PreservesLinearPencilInvertibility`.
* `\eqref{eqf}`: `Papers.arxiv_2402_03950.PreservesLinearPencilInvertibility.symm`.
* `\label{inject}`: `Papers.arxiv_2402_03950.injective_of_preservesLinearPencilInvertibility`.
* `\label{invert}`:
  `Papers.arxiv_2402_03950.invert_properties_of_preservesLinearPencilInvertibility`.
* `\eqref{eqcond2}`: `Papers.arxiv_2402_03950.preservesLinearPencilInvertibility_swap`.
* `\label{hom}`: `Papers.arxiv_2402_03950.homogeneous_of_preservesLinearPencilInvertibility`.
* `\label{addthrm}`: `Papers.arxiv_2402_03950.spectralRank_eq_iff_iSup_isUnit_add`.
* `\label{rank}`: `Papers.arxiv_2402_03950.spectralRank_eq_of_preservesLinearPencilInvertibility`.
* `\label{soc}`:
  `Papers.arxiv_2402_03950.socle_linear_bijective_of_preservesLinearPencilInvertibility`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_03950

open Filter Set Topology
open BanachAlgebra
open scoped ENNReal NNReal

/-! ### Linear pencil invertibility preservation -/

section Definition

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- A pair of maps `φ ψ : A → B` between unital `ℂ`-algebras **preserves the invertibility of
linear pencils** (in both directions) if `c • x + y` is invertible in `A` if and only if
`c • φ x + ψ y` is invertible in `B`, for all `x y : A` and `c : ℂ`. -/
def PreservesLinearPencilInvertibility (φ ψ : A → B) : Prop :=
  ∀ (x y : A) (c : ℂ), IsUnit (c • x + y) ↔ IsUnit (c • φ x + ψ y)

/-- Unfolding lemma for `PreservesLinearPencilInvertibility`. -/
theorem preservesLinearPencilInvertibility_def {φ ψ : A → B} :
    PreservesLinearPencilInvertibility φ ψ ↔
      ∀ (x y : A) (c : ℂ), IsUnit (c • x + y) ↔ IsUnit (c • φ x + ψ y) :=
  Iff.rfl

@[simp, grind =]
theorem preservesLinearPencilInvertibility_iff {φ ψ : A → B} :
    PreservesLinearPencilInvertibility φ ψ ↔
      ∀ (x y : A) (c : ℂ), IsUnit (c • x + y) ↔ IsUnit (c • φ x + ψ y) :=
  Iff.rfl

/-- If bijections `eφ eψ : A ≃ B` preserve the invertibility of linear pencils, then so do their
inverses `eφ.symm` and `eψ.symm`. -/
theorem PreservesLinearPencilInvertibility.symm {eφ eψ : A ≃ B}
    (h : PreservesLinearPencilInvertibility eφ eψ) :
    PreservesLinearPencilInvertibility eφ.symm eψ.symm := fun a b c ↦ by
  simpa only [Equiv.apply_symm_apply] using (h (eφ.symm a) (eψ.symm b) c).symm

private lemma isUnit_unit_mul_iff' {R : Type*} [Ring R] (u : Rˣ) (a : R) :
    IsUnit ((u : R) * a) ↔ IsUnit a :=
  ⟨fun h ↦ by simpa only [← mul_assoc, Units.inv_mul, one_mul] using u⁻¹.isUnit.mul h,
    fun h ↦ u.isUnit.mul h⟩

private lemma isUnit_smul_iff_of_ne_zero {R : Type*} [Ring R] [Algebra ℂ R] {c : ℂ} (hc : c ≠ 0)
    (a : R) : IsUnit (c • a) ↔ IsUnit a := by
  obtain ⟨u, hu⟩ := (IsUnit.mk0 c hc).map (algebraMap ℂ R)
  rw [Algebra.smul_def, ← hu]
  exact isUnit_unit_mul_iff' u a

private lemma isUnit_snd_iff {φ ψ : A → B} (h : PreservesLinearPencilInvertibility φ ψ) (x : A) :
    IsUnit x ↔ IsUnit (ψ x) := by
  simpa only [zero_smul, zero_add] using h 0 x 0

private lemma image_isUnit_eq_of_iff_surjective {R S : Type*} [Monoid R] [Monoid S] {f : R → S}
    (hf : Function.Surjective f) (hiff : ∀ x : R, IsUnit x ↔ IsUnit (f x)) :
    f '' {x : R | IsUnit x} = {y : S | IsUnit y} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hiff x).mp hx,
    fun hy ↦ let ⟨x, hx⟩ := hf y; ⟨x, (hiff x).mpr (hx.symm ▸ hy), hx⟩⟩

private lemma spectrum_inv_mul_eq_unit_mul_snd {φ ψ : A → B}
    (h : PreservesLinearPencilInvertibility φ ψ) (y : Aˣ) (u : Bˣ)
    (huy : (u : B) * φ (y : A) = 1) (w : A) :
    spectrum ℂ ((↑y⁻¹ : A) * w) = spectrum ℂ ((u : B) * ψ w) := by
  ext c
  simp only [spectrum.mem_iff, not_iff_not]
  have hA : algebraMap ℂ A c - (↑y⁻¹ : A) * w = (-(↑y⁻¹ : A)) * ((-c) • (y : A) + w) := by
    rw [neg_mul, mul_add, mul_smul_comm, neg_smul, Units.inv_mul, neg_add, neg_neg,
      Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  have hB : algebraMap ℂ B c - (u : B) * ψ w = (-(u : B)) * ((-c) • φ (y : A) + ψ w) := by
    rw [neg_mul, mul_add, mul_smul_comm, neg_smul, huy, neg_add, neg_neg,
      Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  rw [hA, hB, show -(↑y⁻¹ : A) = ((-y⁻¹ : Aˣ) : A) from rfl,
    show -(u : B) = ((-u : Bˣ) : B) from rfl,
    isUnit_unit_mul_iff' (-y⁻¹), isUnit_unit_mul_iff' (-u)]
  exact h (y : A) w (-c)

end Definition

/-! ### Injectivity -/

section Injectivity

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable [Ring B] [Algebra ℂ B]

/-- If `A` is a Jacobson-semisimple complex unital Banach algebra and `φ ψ : A → B` preserve the
invertibility of linear pencils, then both `φ` and `ψ` are injective. -/
theorem injective_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (h : PreservesLinearPencilInvertibility φ ψ) :
    Function.Injective φ ∧ Function.Injective ψ := by
  refine ⟨fun a b hab ↦ eq_of_forall_add_isUnit_iff hJ fun x ↦ ?_,
    fun a b hab ↦ eq_of_forall_add_isUnit_iff hJ fun x ↦ ?_⟩
  · calc IsUnit (x + a) ↔ IsUnit ((1 : ℂ) • a + x) := by rw [one_smul, add_comm]
      _ ↔ IsUnit ((1 : ℂ) • φ a + ψ x) := h a x 1
      _ ↔ IsUnit ((1 : ℂ) • φ b + ψ x) := by rw [hab]
      _ ↔ IsUnit ((1 : ℂ) • b + x) := (h b x 1).symm
      _ ↔ IsUnit (x + b) := by rw [one_smul, add_comm]
  · calc IsUnit (x + a) ↔ IsUnit ((1 : ℂ) • x + a) := by rw [one_smul]
      _ ↔ IsUnit ((1 : ℂ) • φ x + ψ a) := h x a 1
      _ ↔ IsUnit ((1 : ℂ) • φ x + ψ b) := by rw [hab]
      _ ↔ IsUnit ((1 : ℂ) • x + b) := (h x b 1).symm
      _ ↔ IsUnit (x + b) := by rw [one_smul]

end Injectivity

/-! ### Invertibility, semisimplicity, homogeneity, and spectral rank -/

section BasicProperties

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private lemma eq_map_zero_of_mem_jacobson {φ ψ : A → B} (hJ : Ring.jacobson A = ⊥)
    (hφ : Function.Surjective φ) (h : PreservesLinearPencilInvertibility φ ψ) {q : B}
    (hq : q ∈ Ring.jacobson B) : q = φ 0 := by
  obtain ⟨x, rfl⟩ := hφ q
  have hx_mem : x ∈ Ring.jacobson A := mem_jacobson_iff_forall_isUnit_add.mpr fun y hy ↦ by
    have hadd := mem_jacobson_iff_forall_isUnit_add.mp hq (ψ y) ((isUnit_snd_iff h y).mp hy)
    simpa only [one_smul] using (h x y 1).mpr (by simpa only [one_smul] using hadd)
  rw [hJ, Submodule.mem_bot] at hx_mem
  rw [hx_mem]

private lemma isUnit_of_isUnit_fst {R : Type*} [Ring R] [Algebra ℂ R] {φ ψ : R → B}
    (h : PreservesLinearPencilInvertibility φ ψ) {a : R} (ha : IsUnit (φ a)) : IsUnit a := by
  obtain ⟨u, hu⟩ := ha
  by_contra hnot
  let z : B := -((↑u⁻¹ : B) * ψ 0)
  have hmem : ∀ c : ℂ, c ≠ 0 → c ∈ spectrum ℂ z := fun c hc0 ↦ by
    have hna : ¬IsUnit (c • a + 0) := by rwa [add_zero, isUnit_smul_iff_of_ne_zero hc0]
    have hnb : ¬IsUnit (c • (u : B) + ψ 0) := hu ▸ mt (h a 0 c).mpr hna
    have hfac : c • (u : B) + ψ 0 = (u : B) * (algebraMap ℂ B c - z) := by
      simp only [z, sub_neg_eq_add, mul_add, ← mul_assoc, Units.mul_inv, one_mul,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    rwa [hfac, isUnit_unit_mul_iff' u] at hnb
  let c : ℂ := ((‖z‖ + 1 : ℝ) : ℂ)
  have hc_pos : 0 < ‖z‖ + 1 := by positivity
  have hle : (‖c‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ z := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ z) ↦ (‖w‖₊ : ℝ≥0∞)) c
      (hmem c (Complex.ofReal_ne_zero.mpr hc_pos.ne'))
  have hreal : ‖c‖ ≤ ‖z‖ := by
    exact_mod_cast ENNReal.coe_le_coe.mp (hle.trans (spectralRadius_le_nnNorm z))
  have hcnorm : ‖c‖ = ‖z‖ + 1 := by simp only [c, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  linarith

/-- For surjective linear-pencil invertibility preservers `φ ψ : A → B` with `A`
Jacobson-semisimple, both maps preserve the unit group onto `Bˣ`, `B` is Jacobson-semisimple, and
both maps vanish at `0`. -/
theorem invert_properties_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) :
    (ψ '' {x : A | IsUnit x} = {y : B | IsUnit y}) ∧
      Ring.jacobson B = ⊥ ∧
      (φ 0 = 0 ∧ ψ 0 = 0) ∧
      (φ '' {x : A | IsUnit x} = {y : B | IsUnit y}) := by
  have hφ0 : φ 0 = 0 := (eq_map_zero_of_mem_jacobson hJ hφ h (Ring.jacobson B).zero_mem).symm
  have hJB : Ring.jacobson B = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun q hq ↦ (eq_map_zero_of_mem_jacobson hJ hφ h hq).trans hφ0
  have hψ0 : ψ 0 = 0 := by
    have hmem : ψ 0 ∈ Ring.jacobson B := mem_jacobson_iff_forall_isUnit_add.mpr fun y hy ↦ by
      obtain ⟨a, rfl⟩ := hφ y
      have h2 := (h a 0 1).mp (by simpa only [one_smul, add_zero] using isUnit_of_isUnit_fst h hy)
      rwa [one_smul, add_comm] at h2
    rwa [hJB, Submodule.mem_bot] at hmem
  exact ⟨image_isUnit_eq_of_iff_surjective hψ (isUnit_snd_iff h), hJB, ⟨hφ0, hψ0⟩,
    image_isUnit_eq_of_iff_surjective hφ fun x ↦ by
      simpa only [one_smul, add_zero, hψ0] using h x 0 1⟩

/-- For surjective linear-pencil invertibility preservers `φ ψ : A → B` with `A`
Jacobson-semisimple, both `φ` and `ψ` preserve invertibility in both directions. -/
theorem isUnit_iff_isUnit_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) :
    (∀ x : A, IsUnit x ↔ IsUnit (φ x)) ∧ (∀ x : A, IsUnit x ↔ IsUnit (ψ x)) := by
  have hψ0 : ψ 0 = 0 := (invert_properties_of_preservesLinearPencilInvertibility hJ hφ hψ h).2.2.1.2
  exact ⟨fun x ↦ by simpa only [one_smul, add_zero, hψ0] using h x 0 1, isUnit_snd_iff h⟩

/-- Symmetry of linear-pencil invertibility preservation: if surjective maps `φ ψ : A → B` with
`A` Jacobson-semisimple preserve linear-pencil invertibility, then so does the swapped pair
`(ψ, φ)`. -/
theorem preservesLinearPencilInvertibility_swap {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) :
    PreservesLinearPencilInvertibility ψ φ := by
  have hφ_iff := (isUnit_iff_isUnit_of_preservesLinearPencilInvertibility hJ hφ hψ h).1
  intro x y c
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa only [zero_smul, zero_add] using hφ_iff y
  · have hA : c • x + y = c • (c⁻¹ • y + x) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul, add_comm]
    have hB : c • ψ x + φ y = c • (c⁻¹ • φ y + ψ x) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hc0, one_smul, add_comm]
    rw [hA, hB, isUnit_smul_iff_of_ne_zero hc0, isUnit_smul_iff_of_ne_zero hc0]
    exact h y x c⁻¹

private lemma map_smul_fst_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) (c : ℂ) (x : A) :
    φ (c • x) = c • φ x := by
  have hJB := (invert_properties_of_preservesLinearPencilInvertibility hJ hφ hψ h).2.1
  refine eq_of_forall_add_isUnit_iff hJB fun z ↦ ?_
  obtain ⟨y, rfl⟩ := hψ z
  calc IsUnit (ψ y + φ (c • x))
      ↔ IsUnit ((1 : ℂ) • φ (c • x) + ψ y) := by rw [one_smul, add_comm]
    _ ↔ IsUnit ((1 : ℂ) • (c • x) + y) := (h (c • x) y 1).symm
    _ ↔ IsUnit (c • x + y) := by rw [one_smul]
    _ ↔ IsUnit (c • φ x + ψ y) := h x y c
    _ ↔ IsUnit (ψ y + c • φ x) := by rw [add_comm]

/-- Surjective linear-pencil invertibility preservers `φ ψ : A → B` with `A` Jacobson-semisimple
are `ℂ`-homogeneous. -/
theorem homogeneous_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) :
    (∀ (c : ℂ) (x : A), φ (c • x) = c • φ x) ∧ (∀ (c : ℂ) (x : A), ψ (c • x) = c • ψ x) :=
  ⟨map_smul_fst_of_preservesLinearPencilInvertibility hJ hφ hψ h,
    map_smul_fst_of_preservesLinearPencilInvertibility hJ hψ hφ
      (preservesLinearPencilInvertibility_swap hJ hφ hψ h)⟩

/-- In a Jacobson-semisimple complex unital Banach algebra `A`, for any `a : A`, `m : ℕ`, and
`K ⊆ ℂ` with at least `m + 1` nonzero elements, `spectralRank a = m` holds if and only if
`⨆ y : Aˣ, {t ∈ K | ¬IsUnit ((y : A) + t • a)}.encard = m`. -/
theorem spectralRank_eq_iff_iSup_isUnit_add (hJ : Ring.jacobson A = ⊥) (a : A) (m : ℕ)
    {K : Set ℂ} (hK : (m + 1 : ℕ∞) ≤ (K \ {0}).encard) :
    spectralRank a = (m : ℕ∞) ↔
      (⨆ y : Aˣ, {t ∈ K | ¬IsUnit ((y : A) + t • a)}.encard) = (m : ℕ∞) :=
  BanachAlgebra.spectralRank_eq_iff_iSup_isUnit_add hJ a m
    (by simpa only [Nat.cast_add, Nat.cast_one] using hK)

private lemma spectralRank_eq_fst_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) (a : A) :
    spectralRank a = spectralRank (φ a) := by
  have hJB := (invert_properties_of_preservesLinearPencilInvertibility hJ hφ hψ h).2.1
  have hset : ∀ (y : Aˣ) (z : Bˣ), ψ (y : A) = (z : B) →
      {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((y : A) + t • a)} =
        {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((z : B) + t • φ a)} := fun y z hyz ↦ by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, not_iff_not]
    rw [add_comm (y : A), ← hyz, add_comm (ψ (y : A))]
    exact h a (y : A) t
  have hsup_eq : (⨆ y : Aˣ, {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((y : A) + t • a)}.encard) =
      (⨆ z : Bˣ, {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((z : B) + t • φ a)}.encard) := by
    refine le_antisymm (iSup_le fun y ↦ ?_) (iSup_le fun z ↦ ?_)
    · obtain ⟨z, hz⟩ := (isUnit_snd_iff h (y : A)).mp y.isUnit
      rw [hset y z hz.symm]
      exact le_iSup (fun w : Bˣ ↦ {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((w : B) + t • φ a)}.encard) z
    · obtain ⟨x, hx⟩ := hψ (z : B)
      obtain ⟨y, hy⟩ := (isUnit_snd_iff h x).mpr (hx.symm ▸ z.isUnit)
      rw [← hset y z ((congrArg ψ hy).trans hx)]
      exact le_iSup (fun w : Aˣ ↦ {t ∈ (Set.univ : Set ℂ) | ¬IsUnit ((w : A) + t • a)}.encard) y
  have hK : ∀ m : ℕ, (m + 1 : ℕ∞) ≤ ((Set.univ : Set ℂ) \ {0}).encard := fun _ ↦ by
    rw [(Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).encard_eq]; exact le_top
  have hiff_nat : ∀ m : ℕ, spectralRank a = (m : ℕ∞) ↔ spectralRank (φ a) = (m : ℕ∞) := fun m ↦ by
    rw [spectralRank_eq_iff_iSup_isUnit_add hJ a m (hK m),
      spectralRank_eq_iff_iSup_isUnit_add hJB (φ a) m (hK m), hsup_eq]
  cases ha : spectralRank a with
  | top =>
    cases hφa : spectralRank (φ a) with
    | top => rfl
    | coe m => exact absurd (ha ▸ (hiff_nat m).mpr hφa) (ENat.top_ne_natCast m)
  | coe m => exact ((hiff_nat m).mp ha).symm

/-- Surjective linear-pencil invertibility preservers `φ ψ : A → B` with `A` Jacobson-semisimple
preserve spectral rank. -/
theorem spectralRank_eq_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) (a : A) :
    spectralRank a = spectralRank (φ a) ∧ spectralRank a = spectralRank (ψ a) :=
  ⟨spectralRank_eq_fst_of_preservesLinearPencilInvertibility hJ hφ hψ h a,
    spectralRank_eq_fst_of_preservesLinearPencilInvertibility hJ hψ hφ
      (preservesLinearPencilInvertibility_swap hJ hφ hψ h) a⟩

end BasicProperties

/-! ### Linearity and bijectivity on the socle -/

section SocleLinearity

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- Surjective linear-pencil invertibility preservers `φ ψ : A → B` with `A` Jacobson-semisimple
preserve membership in the socle in both directions. -/
theorem mem_socle_iff_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) :
    (∀ x : A, x ∈ TauCeti.socle A A ↔ φ x ∈ TauCeti.socle B B) ∧
      (∀ x : A, x ∈ TauCeti.socle A A ↔ ψ x ∈ TauCeti.socle B B) := by
  have hJB := (invert_properties_of_preservesLinearPencilInvertibility hJ hφ hψ h).2.1
  constructor <;> intro x
  · rw [mem_socle_iff_spectralRank_ne_top hJ, mem_socle_iff_spectralRank_ne_top hJB,
      (spectralRank_eq_of_preservesLinearPencilInvertibility hJ hφ hψ h x).1]
  · rw [mem_socle_iff_spectralRank_ne_top hJ, mem_socle_iff_spectralRank_ne_top hJB,
      (spectralRank_eq_of_preservesLinearPencilInvertibility hJ hφ hψ h x).2]

private lemma socleTrace_eq_of_spectralRank_one_of_spectrum_eq (hJ : Ring.jacobson A = ⊥)
    (hJB : Ring.jacobson B = ⊥) {a : A} {b : B} (ha : spectralRank a = 1)
    (hb : spectralRank b = 1) (hspec : spectrum ℂ a = spectrum ℂ b) :
    socleTrace a = socleTrace b := by
  have hsdiff : spectrum ℂ a \ {0} = spectrum ℂ b \ {0} := by rw [hspec]
  rcases Set.eq_empty_or_nonempty (spectrum ℂ a \ {0}) with hemp | ⟨c, hc⟩
  · rw [socleTrace_eq_zero_of_spectralRank_eq_one hJ ha hemp,
      socleTrace_eq_zero_of_spectralRank_eq_one hJB hb (hsdiff.symm.trans hemp)]
  · have hle : (spectrum ℂ a \ {0}).encard ≤ 1 := by
      simpa only [ha] using encard_spectrum_self_sdiff_zero_le_spectralRank a
    have hsing : spectrum ℂ a \ {0} = {c} :=
      (Set.encard_le_one_iff_subsingleton.mp hle).eq_singleton_of_mem hc
    rw [socleTrace_eq_of_spectralRank_eq_one hJ ha hsing,
      socleTrace_eq_of_spectralRank_eq_one hJB hb (hsdiff.symm.trans hsing)]

private lemma socleTrace_mul_eq_zero_of_forall_isUnit (hJB : Ring.jacobson B = ⊥) {b : B}
    (hb : b ∈ TauCeti.socle B B) (hunit : ∀ u : B, IsUnit u → socleTrace (u * b) = 0)
    (v : B) : socleTrace (v * b) = 0 := by
  let L : B →L[ℂ] ℂ := socleTraceMulRightCLM hJB hb
  let M : ℝ := ‖L‖ * (‖v ^ 2‖ * (‖(1 : B)‖ + 1))
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  have hM : 0 ≤ M := by positivity
  let r : ℝ := min (2 * (‖v‖ + 1))⁻¹ (ε / (M + 1))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hrv_half : ‖(r : ℂ) • v‖ ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    calc r * ‖v‖ ≤ (2 * (‖v‖ + 1))⁻¹ * (‖v‖ + 1) :=
          mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg v) (by positivity)
      _ = 1 / 2 := by field_simp
  have hrv_lt : ‖(r : ℂ) • v‖ < 1 := lt_of_le_of_lt hrv_half (by norm_num)
  let w : B := ↑(Units.oneSub ((r : ℂ) • v) hrv_lt)⁻¹
  have hinv_eq : w = 1 + (r : ℂ) • v + ((r : ℂ) • v) ^ 2 * w := by
    have h2 := NormedRing.inverse_one_sub_nth_order' 2 hrv_lt
    rw [NormedRing.inverse_one_sub ((r : ℂ) • v) hrv_lt] at h2
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] using h2
  have hL_eq : L v = -((r : ℂ) * L (v ^ 2 * w)) := by
    have h1 : L (1 + (r : ℂ) • v + ((r : ℂ) • v) ^ 2 * w) = 0 :=
      hinv_eq ▸ hunit w (Units.oneSub ((r : ℂ) • v) hrv_lt)⁻¹.isUnit
    rw [map_add, map_add, show L 1 = 0 from hunit 1 isUnit_one, zero_add, map_smul, smul_eq_mul,
      smul_pow, smul_mul_assoc, map_smul, smul_eq_mul] at h1
    have hfac : (r : ℂ) * (L v + (r : ℂ) * L (v ^ 2 * w)) = 0 := by linear_combination h1
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr hr_pos.ne'))
  have hw_norm : ‖w‖ ≤ ‖(1 : B)‖ + 1 := by
    have hgeom := tsum_geometric_le_of_norm_lt_one ((r : ℂ) • v) hrv_lt
    have hinv2 : (1 - ‖(r : ℂ) • v‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    change ‖∑' n : ℕ, ((r : ℂ) • v) ^ n‖ ≤ ‖(1 : B)‖ + 1
    linarith
  have hLvw : ‖L (v ^ 2 * w)‖ ≤ M :=
    (L.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _))) (norm_nonneg L)
  calc ‖L v‖ = r * ‖L (v ^ 2 * w)‖ := by
        rw [hL_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    _ ≤ r * M := mul_le_mul_of_nonneg_left hLvw hr_pos.le
    _ ≤ (ε / (M + 1)) * (M + 1) := mul_le_mul (min_le_right _ _) (by linarith) hM (by positivity)
    _ = ε := div_mul_cancel₀ ε (by linarith)

private lemma map_sum_snd_of_spectralRank_one {φ ψ : A → B} (hJ : Ring.jacobson A = ⊥)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) {n : ℕ} (f : Fin n → A)
    (hf : ∀ i, spectralRank (f i) = 1) :
    ψ (∑ i, f i) = ∑ i, ψ (f i) := by
  classical
  obtain ⟨_, hJB, _, hφ_img⟩ := invert_properties_of_preservesLinearPencilInvertibility hJ hφ hψ h
  have hrank := spectralRank_eq_of_preservesLinearPencilInvertibility hJ hφ hψ h
  have hmem := mem_socle_iff_of_preservesLinearPencilInvertibility hJ hφ hψ h
  let x : A := ∑ i, f i
  have hf_soc : ∀ i, f i ∈ TauCeti.socle A A := fun i ↦
    (mem_socle_iff_spectralRank_ne_top hJ).mpr (by rw [hf i]; exact ENat.natCast_ne_top 1)
  have hx_soc : x ∈ TauCeti.socle A A := Submodule.sum_mem _ fun i _ ↦ hf_soc i
  have hψx_soc : ψ x ∈ TauCeti.socle B B := (hmem.2 x).mp hx_soc
  have hψf_soc : ∀ i, ψ (f i) ∈ TauCeti.socle B B := fun i ↦ (hmem.2 (f i)).mp (hf_soc i)
  let b : B := ψ x - ∑ i, ψ (f i)
  have hb_soc : b ∈ TauCeti.socle B B :=
    (TauCeti.socle B B).sub_mem hψx_soc (Submodule.sum_mem _ fun i _ ↦ hψf_soc i)
  have hdense_zero : ∀ u : B, u ∈ maximalRankSet (ψ x) → IsUnit u → socleTrace (u * b) = 0 := by
    rintro _ hu_max ⟨u, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy_eq⟩ : (↑u⁻¹ : B) ∈ φ '' {a : A | IsUnit a} := hφ_img.symm ▸ u⁻¹.isUnit
    have hspec := spectrum_inv_mul_eq_unit_mul_snd h y u (by rw [hy_eq, Units.mul_inv])
    have h1B : (1 : B) ∈ maximalRankSet ((u : B) * ψ x) := by
      rw [mem_maximalRankSet_iff, one_mul, spectralRank_unit_mul]; exact hu_max
    have h1A : (1 : A) ∈ maximalRankSet ((↑y⁻¹ : A) * x) := by
      rw [mem_maximalRankSet_iff, one_mul, spectralRank_unit_mul, hspec x, (hrank x).2]
      exact hu_max
    have htr_x : socleTrace ((u : B) * ψ x) = socleTrace ((↑y⁻¹ : A) * x) := by
      rw [socleTrace_eq_sum_of_mem_maximalRankSet hJB (Ideal.mul_mem_left _ _ hψx_soc) h1B,
        socleTrace_eq_sum_of_mem_maximalRankSet hJ (Ideal.mul_mem_left _ _ hx_soc) h1A]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext z; simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_singleton_iff, hspec x]
    have htr_i : ∀ i : Fin n, socleTrace ((u : B) * ψ (f i)) = socleTrace ((↑y⁻¹ : A) * f i) :=
      fun i ↦ (socleTrace_eq_of_spectralRank_one_of_spectrum_eq hJ hJB
        (by rw [spectralRank_unit_mul, hf i])
        (by rw [spectralRank_unit_mul, ← (hrank (f i)).2, hf i]) (hspec (f i))).symm
    have hsum_uψ : (u : B) * (∑ i, ψ (f i)) ∈ TauCeti.socle B B :=
      Ideal.mul_mem_left _ _ (Submodule.sum_mem _ fun i _ ↦ hψf_soc i)
    calc socleTrace ((u : B) * b)
        = socleTrace ((u : B) * ψ x) - socleTrace ((u : B) * ∑ i, ψ (f i)) := by
            rw [mul_sub, socleTrace_sub hJB (Ideal.mul_mem_left _ _ hψx_soc) hsum_uψ]
      _ = socleTrace ((↑y⁻¹ : A) * x) - socleTrace (∑ i, (u : B) * ψ (f i)) := by
            rw [htr_x, show (u : B) * ∑ i, ψ (f i) = ∑ i, (u : B) * ψ (f i) from Finset.mul_sum ..]
      _ = socleTrace (∑ i, (↑y⁻¹ : A) * f i) - ∑ i, socleTrace ((u : B) * ψ (f i)) := by
            rw [show (↑y⁻¹ : A) * x = ∑ i, (↑y⁻¹ : A) * f i from Finset.mul_sum ..,
              socleTrace_sum hJB Finset.univ fun i _ ↦ Ideal.mul_mem_left _ _ (hψf_soc i)]
      _ = (∑ i, socleTrace ((↑y⁻¹ : A) * f i)) - ∑ i, socleTrace ((↑y⁻¹ : A) * f i) := by
            rw [socleTrace_sum hJ Finset.univ fun i _ ↦ Ideal.mul_mem_left _ _ (hf_soc i)]
            exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ htr_i i)
      _ = 0 := sub_self _
  have hunit_zero : ∀ u : B, IsUnit u → socleTrace (u * b) = 0 := fun u hu ↦ by
    have hu_cl : u ∈ closure (maximalRankSet (ψ x) ∩ {w : B | IsUnit w}) :=
      mem_closure_iff.mpr fun V hV huV ↦ by
        obtain ⟨w, ⟨hwV, hwu⟩, hwmax⟩ := (dense_maximalRankSet hJB hψx_soc).inter_open_nonempty
          (V ∩ {w : B | IsUnit w}) (hV.inter Units.isOpen) ⟨u, huV, hu⟩
        exact ⟨w, hwV, hwmax, hwu⟩
    have hsub : maximalRankSet (ψ x) ∩ {w : B | IsUnit w} ⊆ {w : B | socleTrace (w * b) = 0} :=
      fun w hw ↦ hdense_zero w hw.1 hw.2
    exact closure_minimal hsub
      (isClosed_eq (continuous_socleTrace_mul_right hJB hb_soc) continuous_const) hu_cl
  exact sub_eq_zero.mp <| (socleTrace_nondegenerate hJB fun v _ ↦ by
    rw [socleTrace_mul_comm hJB hb_soc v]
    exact socleTrace_mul_eq_zero_of_forall_isUnit hJB hb_soc hunit_zero v).2 hb_soc

private lemma exists_sum_spectralRank_one_of_mem_socle (hJ : Ring.jacobson A = ⊥) {x : A}
    (hx : x ∈ TauCeti.socle A A) :
    ∃ (n : ℕ) (f : Fin n → A), (∀ i, spectralRank (f i) = 1) ∧ x = ∑ i, f i := by
  refine Submodule.span_induction
    (p := fun z _ ↦ ∃ (n : ℕ) (f : Fin n → A), (∀ i, spectralRank (f i) = 1) ∧ z = ∑ i, f i)
    ?_ ?_ ?_ ?_ ((mem_socle_iff_mem_complexSpan_minimalIdempotent hJ).mp hx)
  · rintro z ⟨p, hp, hzp⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
    · exact ⟨1, fun _ ↦ z, fun _ ↦ (spectralRank_eq_one_iff hJ).mpr ⟨hz0, p, hp, hzp⟩, by simp⟩
  · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  · rintro u v _ _ ⟨m, f, hf, rfl⟩ ⟨n, g, hg, rfl⟩
    let fg : Fin (m + n) → A := Fin.addCases f g
    refine ⟨m + n, fg, Fin.addCases (fun i ↦ by simpa only [fg, Fin.addCases_left] using hf i)
      (fun j ↦ by simpa only [fg, Fin.addCases_right] using hg j), ?_⟩
    rw [Fin.sum_univ_add]; simp [fg]
  · rintro c u _ ⟨m, f, hf, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc0
    · exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
    · exact ⟨m, fun i ↦ c • f i, fun i ↦ by rw [spectralRank_smul_of_ne_zero hc0, hf i],
        by rw [Finset.smul_sum]⟩

private lemma map_add_snd_on_socle {φ ψ : A → B} (hJ : Ring.jacobson A = ⊥)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) {x y : A}
    (hx : x ∈ TauCeti.socle A A) (hy : y ∈ TauCeti.socle A A) :
    ψ (x + y) = ψ x + ψ y := by
  obtain ⟨m, f, hf, rfl⟩ := exists_sum_spectralRank_one_of_mem_socle hJ hx
  obtain ⟨n, g, hg, rfl⟩ := exists_sum_spectralRank_one_of_mem_socle hJ hy
  let fg : Fin (m + n) → A := Fin.addCases f g
  have hfg : ∀ k : Fin (m + n), spectralRank (fg k) = 1 :=
    Fin.addCases (fun i ↦ by simpa only [fg, Fin.addCases_left] using hf i)
      (fun j ↦ by simpa only [fg, Fin.addCases_right] using hg j)
  have hsum : (∑ i : Fin m, f i) + ∑ j : Fin n, g j = ∑ k : Fin (m + n), fg k := by
    rw [Fin.sum_univ_add]; simp only [fg, Fin.addCases_left, Fin.addCases_right]
  rw [hsum, map_sum_snd_of_spectralRank_one hJ hφ hψ h fg hfg, Fin.sum_univ_add]
  simp only [fg, Fin.addCases_left, Fin.addCases_right]
  rw [map_sum_snd_of_spectralRank_one hJ hφ hψ h f hf,
    map_sum_snd_of_spectralRank_one hJ hφ hψ h g hg]

/-- Surjective linear-pencil invertibility preservers `φ ψ : A → B` with `A` Jacobson-semisimple
are additive on the socle `TauCeti.socle A A`. -/
theorem map_add_on_socle_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) {x y : A}
    (hx : x ∈ TauCeti.socle A A) (hy : y ∈ TauCeti.socle A A) :
    φ (x + y) = φ x + φ y ∧ ψ (x + y) = ψ x + ψ y :=
  ⟨map_add_snd_on_socle hJ hψ hφ (preservesLinearPencilInvertibility_swap hJ hφ hψ h) hx hy,
    map_add_snd_on_socle hJ hφ hψ h hx hy⟩

private noncomputable def socleLinearEquivOfMap {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S]
    [Algebra ℂ S] {f : R → S} (hinj : Function.Injective f) (hsurj : Function.Surjective f)
    (hmem : ∀ x : R, x ∈ TauCeti.socle R R ↔ f x ∈ TauCeti.socle S S)
    (hadd : ∀ {x y : R}, x ∈ TauCeti.socle R R → y ∈ TauCeti.socle R R → f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ) (x : R), f (c • x) = c • f x) :
    (TauCeti.socle R R).restrictScalars ℂ ≃ₗ[ℂ] (TauCeti.socle S S).restrictScalars ℂ :=
  let F : (TauCeti.socle R R).restrictScalars ℂ →ₗ[ℂ] (TauCeti.socle S S).restrictScalars ℂ :=
    { toFun := fun x ↦ ⟨f x.1, (hmem x.1).mp x.2⟩
      map_add' := fun x y ↦ Subtype.ext (hadd x.2 y.2)
      map_smul' := fun c x ↦ Subtype.ext (hsmul c x.1) }
  LinearEquiv.ofBijective F
    ⟨fun _ _ hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy)),
      fun ⟨b, hb⟩ ↦ let ⟨a, ha⟩ := hsurj b; ⟨⟨a, (hmem a).mpr (ha.symm ▸ hb)⟩, Subtype.ext ha⟩⟩

/-- Surjective linear-pencil invertibility preservers `φ ψ : A → B` with `A` Jacobson-semisimple
restrict to well-defined `ℂ`-linear bijections from `TauCeti.socle A A` onto
`TauCeti.socle B B`. -/
theorem socle_linear_bijective_of_preservesLinearPencilInvertibility {φ ψ : A → B}
    (hJ : Ring.jacobson A = ⊥) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (h : PreservesLinearPencilInvertibility φ ψ) :
    ∃ (eφ eψ : (TauCeti.socle A A).restrictScalars ℂ ≃ₗ[ℂ]
        (TauCeti.socle B B).restrictScalars ℂ),
      (∀ x : TauCeti.socle A A, (eφ x : B) = φ (x : A)) ∧
      (∀ x : TauCeti.socle A A, (eψ x : B) = ψ (x : A)) := by
  have hinj := injective_of_preservesLinearPencilInvertibility hJ h
  have hhom := homogeneous_of_preservesLinearPencilInvertibility hJ hφ hψ h
  have hmem := mem_socle_iff_of_preservesLinearPencilInvertibility hJ hφ hψ h
  exact ⟨socleLinearEquivOfMap hinj.1 hφ hmem.1
      (fun hx hy ↦ (map_add_on_socle_of_preservesLinearPencilInvertibility hJ hφ hψ h hx hy).1)
      hhom.1,
    socleLinearEquivOfMap hinj.2 hψ hmem.2
      (fun hx hy ↦ (map_add_on_socle_of_preservesLinearPencilInvertibility hJ hφ hψ h hx hy).2)
      hhom.2,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

end SocleLinearity

end Papers.arxiv_2402_03950
