module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjun Bao, Qing Xiang, Meng Zhao,
   "Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups",
   arXiv:2407.15632, https://arxiv.org/abs/2407.15632. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.NumberTheory.MulChar.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.FieldTheory.Finite.EulerCriterion
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

/-!
# Group-Ring and Character Spectral Theory of Partial Difference Sets

This module formalizes the group-ring characterization, Paley and (negative) Latin square
parameter families, strongly regular Cayley graph equivalence, and complex character spectral
characterization (Theorem 2.1, `\label{PDS}`) of partial difference sets from Sections 1 and 2 of
Jingjun Bao, Qing Xiang, and Meng Zhao, *Partial Difference Sets with Denniston Parameters in
Elementary Abelian $p$-Groups* (`arXiv:2407.15632`), stated on the shared canonical carriers
`Finset.IsMulPartialDifferenceSet`, `Finset.IsPartialDifferenceSet`, `Finset.IsRegularMulPDS`,
and `Finset.IsRegularPDS` from `PaperLib.Combinatorics.DifferenceSet.Defs`, under standard
Lean axioms.

## Main declarations

- `finsetMonoidAlgebra`, `invFinsetMonoidAlgebra`, `univMonoidAlgebra`,
  `isMulPartialDifferenceSet_iff_monoidAlgebra_eq`, `invFinsetMonoidAlgebra_eq_of_ne`,
  `sq_finsetMonoidAlgebra_eq_of_ne`: group-ring characterization in `MonoidAlgebra ℤ G` and
  inverse symmetry ($D^{(-1)} = D$) for $\lambda \neq \mu$.
- `isRegularPDS_quadraticResidues`, `IsLatinSquarePDSParams`,
  `IsNegativeLatinSquarePDSParams`: Paley PDS in $\mathbb{F}_q$ ($q \equiv 1 \pmod 4$) and
  (negative) Latin square parameter families.
- `isRegularMulPDS_iff_isSRGWith_mulCayley`, `isRegularPDS_iff_isSRGWith_addCayley`:
  equivalence between regular PDS and strongly regular Cayley graphs.
- `evalMonoidAlgebra`, `evalFinset`, `evalAddFinset`, `discriminant_nonneg_of_pds_param`,
  `isRegularMulPDS_iff_nonprincipal_char_eval`, `isRegularPDS_iff_nonprincipal_addChar_eval`,
  `isMulPartialDifferenceSet_of_nonprincipal_char_quad`,
  `isPartialDifferenceSet_of_nonprincipal_addChar_quad`,
  `evalAddFinset_sq_of_isPartialDifferenceSet`: complex character extension to group algebras
  and Spectral Theorem 2.1 (`\label{PDS}`).
-/

@[expose] public section

namespace Papers.arxiv_2407_15632

/-! ### 1. Group-Ring Characterization of Partial Difference Sets -/

section GroupRingPDS

/-- The element `∑ d ∈ D, d` in `MonoidAlgebra ℤ G` associated to a finite subset `D ⊆ G`. -/
noncomputable def finsetMonoidAlgebra {G : Type*} (D : Finset G) : MonoidAlgebra ℤ G :=
  ∑ d ∈ D, MonoidAlgebra.single d 1

/-- Definitional unfolding of `finsetMonoidAlgebra`. -/
theorem finsetMonoidAlgebra_def {G : Type*} (D : Finset G) :
    finsetMonoidAlgebra D = ∑ d ∈ D, MonoidAlgebra.single d 1 := rfl

/-- The element `D^{(-1)} = ∑ d ∈ D, d⁻¹` in `MonoidAlgebra ℤ G`. -/
noncomputable def invFinsetMonoidAlgebra {G : Type*} [Group G] (D : Finset G) : MonoidAlgebra ℤ G :=
  ∑ d ∈ D, MonoidAlgebra.single d⁻¹ 1

/-- Definitional unfolding of `invFinsetMonoidAlgebra`. -/
theorem invFinsetMonoidAlgebra_def {G : Type*} [Group G] (D : Finset G) :
    invFinsetMonoidAlgebra D = ∑ d ∈ D, MonoidAlgebra.single d⁻¹ 1 := rfl

/-- The all-ones group-ring element `∑ g : G, g` in `MonoidAlgebra ℤ G`. -/
noncomputable def univMonoidAlgebra (G : Type*) [Fintype G] : MonoidAlgebra ℤ G :=
  ∑ g : G, MonoidAlgebra.single g 1

/-- Definitional unfolding of `univMonoidAlgebra`. -/
theorem univMonoidAlgebra_def (G : Type*) [Fintype G] :
    univMonoidAlgebra G = ∑ g : G, MonoidAlgebra.single g 1 := rfl

@[simp]
theorem coeff_finsetMonoidAlgebra {G : Type*} [DecidableEq G]
    (D : Finset G) (g : G) :
    (finsetMonoidAlgebra D).coeff g = if g ∈ D then 1 else 0 := by
  rw [finsetMonoidAlgebra, MonoidAlgebra.coeff_sum]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp]
theorem coeff_invFinsetMonoidAlgebra {G : Type*} [Group G] [DecidableEq G]
    (D : Finset G) (g : G) :
    (invFinsetMonoidAlgebra D).coeff g = if g⁻¹ ∈ D then 1 else 0 := by
  rw [invFinsetMonoidAlgebra, MonoidAlgebra.coeff_sum]
  have hev : (∑ d ∈ D, (MonoidAlgebra.single d⁻¹ (1 : ℤ)).coeff) g =
      ∑ d ∈ D, (MonoidAlgebra.single d⁻¹ (1 : ℤ)).coeff g := by simp
  rw [hev]
  have hsum : (∑ d ∈ D, (MonoidAlgebra.single d⁻¹ (1 : ℤ)).coeff g) =
      ∑ d ∈ D, if d = g⁻¹ then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : d⁻¹ = g
    · have h' : d = g⁻¹ := by rw [← h, inv_inv]
      simp [h']
    · have h' : d ≠ g⁻¹ := fun heq ↦ h (by rw [heq, inv_inv])
      simp [h, h']
  rw [hsum, Finset.sum_ite_eq']

@[simp]
theorem coeff_univMonoidAlgebra {G : Type*} [Fintype G] (g : G) :
    (univMonoidAlgebra G).coeff g = 1 := by
  classical
  rw [univMonoidAlgebra, MonoidAlgebra.coeff_sum]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem invFinsetMonoidAlgebra_eq_finsetMonoidAlgebra_iff {G : Type*} [Group G]
    (D : Finset G) :
    invFinsetMonoidAlgebra D = finsetMonoidAlgebra D ↔ D.IsInvClosed := by
  classical
  refine ⟨fun h d hd ↦ ?_, fun h ↦ by
    ext g; simp only [coeff_invFinsetMonoidAlgebra, coeff_finsetMonoidAlgebra]
    have hiff : g⁻¹ ∈ D ↔ g ∈ D := ⟨fun h1 ↦ inv_inv g ▸ h h1, fun h2 ↦ h h2⟩
    simp [hiff]⟩
  have hg := congrArg (fun A : MonoidAlgebra ℤ G ↦ A.coeff d⁻¹) h
  simp only [coeff_invFinsetMonoidAlgebra, inv_inv, coeff_finsetMonoidAlgebra, hd, ↓reduceIte] at hg
  by_cases hmem : d⁻¹ ∈ D
  · exact hmem
  · simp [hmem] at hg

private theorem coeff_mul_invFinsetMonoidAlgebra {G : Type*} [Group G] [DecidableEq G]
    (D : Finset G) (g : G) :
    (finsetMonoidAlgebra D * invFinsetMonoidAlgebra D).coeff g =
      (Finset.mulDiffCount D D g : ℤ) := by
  have hprod : finsetMonoidAlgebra D * invFinsetMonoidAlgebra D =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, MonoidAlgebra.single (d₁ * d₂⁻¹) (1 : ℤ) := by
    rw [finsetMonoidAlgebra, invFinsetMonoidAlgebra, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d₂ _ ↦ by rw [MonoidAlgebra.single_mul_single, one_mul]
  rw [hprod, MonoidAlgebra.coeff_sum, Finset.mulDiffCount_def, Finset.card_filter, Nat.cast_sum,
    Finset.sum_product]
  have hev1 : (∑ d₁ ∈ D, (∑ d₂ ∈ D, MonoidAlgebra.single (d₁ * d₂⁻¹) (1 : ℤ)).coeff) g =
      ∑ d₁ ∈ D, (∑ d₂ ∈ D, MonoidAlgebra.single (d₁ * d₂⁻¹) (1 : ℤ)).coeff g := by simp
  rw [hev1]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [MonoidAlgebra.coeff_sum]
  have hev2 : (∑ d₂ ∈ D, (MonoidAlgebra.single (d₁ * d₂⁻¹) (1 : ℤ)).coeff) g =
      ∑ d₂ ∈ D, (MonoidAlgebra.single (d₁ * d₂⁻¹) (1 : ℤ)).coeff g := by simp
  rw [hev2]
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

private theorem coeff_pds_rhs {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k l μ : ℕ) (g : G) :
    ((μ : ℤ) • univMonoidAlgebra G + ((l : ℤ) - μ) • finsetMonoidAlgebra D +
      (if (1 : G) ∈ D then (k : ℤ) - l else (k : ℤ) - μ) • (1 : MonoidAlgebra ℤ G)).coeff g =
    (μ : ℤ) + ((l : ℤ) - μ) * (if g ∈ D then 1 else 0) +
      (if (1 : G) ∈ D then (k : ℤ) - l else (k : ℤ) - μ) * (if 1 = g then 1 else 0) := by
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, Finsupp.add_apply,
    Finsupp.smul_apply, coeff_univMonoidAlgebra, coeff_finsetMonoidAlgebra, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, mul_one]

/-- **Group-ring characterization of PDS**: assuming `|G| = v` and `|D| = k`,
`D.IsMulPartialDifferenceSet v k l μ` holds iff in `MonoidAlgebra ℤ G` we have
`D * D^{(-1)} = μ • G + (l - μ) • D + γ • 1`, where `γ = k - l` if `1 ∈ D` and `γ = k - μ` if
`1 ∉ D`. -/
theorem isMulPartialDifferenceSet_iff_monoidAlgebra_eq {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {v k l μ : ℕ} {D : Finset G} (hv : Fintype.card G = v) (hk : D.card = k) :
    D.IsMulPartialDifferenceSet v k l μ ↔
      finsetMonoidAlgebra D * invFinsetMonoidAlgebra D =
        (μ : ℤ) • univMonoidAlgebra G + ((l : ℤ) - μ) • finsetMonoidAlgebra D +
          (if (1 : G) ∈ D then (k : ℤ) - l else (k : ℤ) - μ) • 1 := by
  constructor
  · intro hD; ext g
    rw [coeff_mul_invFinsetMonoidAlgebra, coeff_pds_rhs]
    by_cases hg1 : g = 1
    · subst hg1; rw [Finset.mulDiffCount_self_one, hk]
      by_cases h1D : (1 : G) ∈ D <;> simp [h1D]
    · by_cases hgD : g ∈ D
      · rw [hD.mulDiffCount_eq_of_mem hg1 hgD]; simp [hgD, Ne.symm hg1]
      · rw [hD.mulDiffCount_eq_of_notMem hg1 hgD]; simp [hgD, Ne.symm hg1]
  · intro heq
    refine ⟨hv, hk, fun g hg1 ↦ ⟨fun hgD ↦ ?_, fun hgD ↦ ?_⟩⟩
    · have hg := congrArg (fun A : MonoidAlgebra ℤ G ↦ A.coeff g) heq
      rw [coeff_mul_invFinsetMonoidAlgebra, coeff_pds_rhs] at hg
      simp only [hgD, ↓reduceIte, mul_one, Ne.symm hg1, mul_zero, add_zero] at hg; omega
    · have hg := congrArg (fun A : MonoidAlgebra ℤ G ↦ A.coeff g) heq
      rw [coeff_mul_invFinsetMonoidAlgebra, coeff_pds_rhs] at hg
      simp only [hgD, ↓reduceIte, mul_zero, add_zero, Ne.symm hg1] at hg; omega

/-- If `D` is a `(v, k, l, μ)`-PDS with `l ≠ μ`, then `D^{(-1)} = D` in `MonoidAlgebra ℤ G`
(even without assuming `1 ∉ D`). -/
theorem invFinsetMonoidAlgebra_eq_of_ne {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l μ : ℕ} {D : Finset G} (hD : D.IsMulPartialDifferenceSet v k l μ) (hne : l ≠ μ) :
    invFinsetMonoidAlgebra D = finsetMonoidAlgebra D := by
  have heq := (isMulPartialDifferenceSet_iff_monoidAlgebra_eq hD.1 hD.2.1).mp hD
  refine (invFinsetMonoidAlgebra_eq_finsetMonoidAlgebra_iff D).mpr fun g hg ↦ ?_
  have hg1 := congrArg (fun A : MonoidAlgebra ℤ G ↦ A.coeff g) heq
  have hg2 := congrArg (fun A : MonoidAlgebra ℤ G ↦ A.coeff g⁻¹) heq
  rw [coeff_mul_invFinsetMonoidAlgebra, coeff_pds_rhs] at hg1 hg2
  rw [Finset.mulDiffCount_inv D g] at hg2
  have h1ite : (if (1 : G) = g⁻¹ then (1 : ℤ) else 0) = if (1 : G) = g then 1 else 0 := by
    by_cases h1 : (1 : G) = g
    · subst h1; simp
    · have h1' : (1 : G) ≠ g⁻¹ := fun h ↦ h1 (by rw [← inv_inv g, ← h, inv_one])
      simp only [h1, h1', ↓reduceIte]
  rw [h1ite] at hg2
  by_cases hginv : g⁻¹ ∈ D
  · exact hginv
  · exfalso; simp only [hg, hginv, ↓reduceIte, mul_one, mul_zero, add_zero] at hg1 hg2; omega

/-- If `D` is a `(v, k, l, μ)`-PDS with `l ≠ μ`, then `D^2 = μ • G + (l - μ) • D + γ • 1` in
`MonoidAlgebra ℤ G`. -/
theorem sq_finsetMonoidAlgebra_eq_of_ne {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l μ : ℕ} {D : Finset G} (hD : D.IsMulPartialDifferenceSet v k l μ) (hne : l ≠ μ) :
    finsetMonoidAlgebra D ^ 2 =
      (μ : ℤ) • univMonoidAlgebra G + ((l : ℤ) - μ) • finsetMonoidAlgebra D +
        (if (1 : G) ∈ D then (k : ℤ) - l else (k : ℤ) - μ) • 1 := by
  calc finsetMonoidAlgebra D ^ 2 = finsetMonoidAlgebra D * finsetMonoidAlgebra D := sq _
    _ = finsetMonoidAlgebra D * invFinsetMonoidAlgebra D := by
        rw [invFinsetMonoidAlgebra_eq_of_ne hD hne]
    _ = _ := (isMulPartialDifferenceSet_iff_monoidAlgebra_eq hD.1 hD.2.1).mp hD

end GroupRingPDS

/-! ### 2. Paley PDS and Latin Square Parameters -/

section PaleyAndLatinSquare

private theorem card_filter_sub_one_eq_addDiffCount {F : Type*} [Field F] [DecidableEq F]
    (S T : Finset F) :
    (S.filter fun x : F ↦ x - 1 ∈ T).card = Finset.addDiffCount S T 1 := by
  rw [Finset.addDiffCount_def]
  refine Finset.card_bij (fun x _ ↦ (x, x - 1))
    (fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1, hx.2⟩, by simp [sub_eq_add_neg]⟩)
    (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1)
    (fun ⟨x, y⟩ hp ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hy : y = x - 1 := by
        have hsub : x - y = 1 := by simpa [sub_eq_add_neg] using hp.2
        exact sub_eq_iff_eq_add.mp hsub ▸ by ring
      exact ⟨x, Finset.mem_filter.mpr ⟨hp.1.1, hy ▸ hp.1.2⟩, Prod.ext rfl hy.symm⟩)

private theorem addDiffCount_mul_unit {F : Type*} [Field F] [DecidableEq F]
    (S T : Finset F) {d : F} (hd0 : d ≠ 0) :
    Finset.addDiffCount (S.image (· * d)) (T.image (· * d)) d = Finset.addDiffCount S T 1 := by
  simp only [Finset.addDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ (p.1 * d⁻¹, p.2 * d⁻¹))
    (fun ⟨x, y⟩ hp ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      rcases Finset.mem_image.mp hp.1.1 with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hp.1.2 with ⟨v, hv, rfl⟩
      simp only [mul_inv_cancel_right₀ hd0]
      refine ⟨⟨hu, hv⟩, ?_⟩
      dsimp at hp ⊢
      calc u + -v = (u * d + -(v * d)) * d⁻¹ := by field_simp [hd0]
        _ = d * d⁻¹ := by rw [hp.2]
        _ = 1 := mul_inv_cancel₀ hd0)
    (fun _ _ _ _ heq ↦ by
      injection heq with hx hy
      exact Prod.ext (mul_right_cancel₀ (inv_ne_zero hd0) hx)
        (mul_right_cancel₀ (inv_ne_zero hd0) hy))
    (fun ⟨u, v⟩ hp ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(u * d, v * d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩, ?_⟩,
        by ext <;> exact mul_inv_cancel_right₀ hd0 _⟩
      dsimp at hp ⊢; calc u * d + -(v * d) = (u + -v) * d := by ring
        _ = 1 * d := by rw [hp.2]
        _ = d := one_mul d)

/-- **Paley partial difference set**: in a finite field `F` of order `q ≡ 1 (mod 4)`, the set of
nonzero squares `FiniteField.quadraticResidues F` is a regular
`(q, (q - 1) / 2, (q - 5) / 4, (q - 1) / 4)`-PDS in the additive group `(F, +)`. -/
theorem isRegularPDS_quadraticResidues {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (hcard : Fintype.card F = q) (hq : q % 4 = 1) :
    (FiniteField.quadraticResidues F).IsRegularPDS q ((q - 1) / 2) ((q - 5) / 4) ((q - 1) / 4) := by
  let QR := FiniteField.quadraticResidues F
  let NR := FiniteField.quadraticNonResidues F
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq5 : 5 ≤ q := by omega
  have hchar : ringChar F ≠ 2 := fun h2 ↦ by
    have heven := (FiniteField.even_card_iff_char_two (F := F)).mp h2; rw [hcard] at heven; omega
  have hneg1 : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by rw [hcard]; omega)
  have hneg_sq {x : F} : IsSquare (-x) ↔ IsSquare x :=
    ⟨fun h ↦ by have hm := hneg1.mul h; rwa [neg_one_mul, neg_neg] at hm,
     fun h ↦ by have hm := hneg1.mul h; rwa [neg_one_mul] at hm⟩
  have hneg_qr {x : F} : -x ∈ QR ↔ x ∈ QR := by
    simp only [QR, FiniteField.mem_quadraticResidues_iff, neg_ne_zero, hneg_sq]
  have hneg_nr {x : F} : -x ∈ NR ↔ x ∈ NR := by
    simp only [NR, FiniteField.mem_quadraticNonResidues_iff, neg_ne_zero, hneg_sq]
  have hcardQR : QR.card = (q - 1) / 2 := hcard ▸ FiniteField.card_quadraticResidues hchar
  have hcardNR : NR.card = (q - 1) / 2 := hcard ▸ FiniteField.card_quadraticNonResidues hchar
  have himg_qr {d : F} (hd : d ∈ QR) : QR.image (· * d) = QR := by
    obtain ⟨hd0, hdsq⟩ := FiniteField.mem_quadraticResidues_iff.mp hd
    ext x; simp only [QR, Finset.mem_image, FiniteField.mem_quadraticResidues_iff]
    exact ⟨fun ⟨y, ⟨hy0, hysq⟩, hyx⟩ ↦ hyx ▸ ⟨mul_ne_zero hy0 hd0, hysq.mul hdsq⟩,
      fun ⟨hx0, hxsq⟩ ↦ ⟨x * d⁻¹, ⟨mul_ne_zero hx0 (inv_ne_zero hd0), hxsq.mul hdsq.inv⟩,
        inv_mul_cancel_right₀ hd0 x⟩⟩
  have himg_nr {d : F} (hd : d ∈ NR) : NR.image (· * d) = QR := by
    obtain ⟨hd0, hdnsq⟩ := FiniteField.mem_quadraticNonResidues_iff.mp hd
    ext x; simp only [QR, NR, Finset.mem_image, FiniteField.mem_quadraticNonResidues_iff,
      FiniteField.mem_quadraticResidues_iff]
    refine ⟨fun ⟨y, ⟨hy0, hynsq⟩, hyx⟩ ↦ hyx ▸ ⟨mul_ne_zero hy0 hd0,
      FiniteField.isSquare_mul_of_not_isSquare hchar hynsq hdnsq⟩,
      fun ⟨hx0, hxsq⟩ ↦ ⟨x * d⁻¹, ⟨mul_ne_zero hx0 (inv_ne_zero hd0), fun h ↦ hdnsq ?_⟩,
        inv_mul_cancel_right₀ hd0 x⟩⟩
    have hm := hxsq.mul h.inv
    rwa [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul] at hm
  have hf_qr {d : F} (hd : d ∈ QR) : Finset.addDiffCount QR QR d = Finset.addDiffCount QR QR 1 := by
    nth_rw 1 [← himg_qr hd]; nth_rw 2 [← himg_qr hd]
    exact addDiffCount_mul_unit _ _ (FiniteField.mem_quadraticResidues_iff.mp hd).1
  have hf_nr {d : F} (hd : d ∈ NR) : Finset.addDiffCount QR QR d = Finset.addDiffCount NR NR 1 := by
    nth_rw 1 [← himg_nr hd]; nth_rw 1 [← himg_nr hd]
    exact addDiffCount_mul_unit _ _ (FiniteField.mem_quadraticNonResidues_iff.mp hd).1
  have hmem_union {x : F} (hx0 : x ≠ 0) : x ∈ QR ∪ NR := by
    rw [FiniteField.union_quadraticResidues_quadraticNonResidues]
    exact Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
  have h1QR : (1 : F) ∈ QR := FiniteField.one_mem_quadraticResidues
  have hQR_split : Finset.addDiffCount QR QR 1 + Finset.addDiffCount QR NR 1 = (q - 1) / 2 - 1 := by
    have hbij := Finset.card_filter_add_card_filter_not
      (s := QR.erase 1) (p := fun x : F ↦ x - 1 ∈ QR)
    have hc1 : ((QR.erase 1).filter fun x : F ↦ x - 1 ∈ QR).card = Finset.addDiffCount QR QR 1 := by
      rw [← card_filter_sub_one_eq_addDiffCount]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hx⟩, hx1⟩ ↦ ⟨hx, hx1⟩, fun ⟨hx, hx1⟩ ↦
        ⟨⟨fun h ↦ by subst h; simp [QR] at hx1, hx⟩, hx1⟩⟩
    have hc2 : ((QR.erase 1).filter fun x : F ↦ x - 1 ∉ QR).card = Finset.addDiffCount QR NR 1 := by
      rw [← card_filter_sub_one_eq_addDiffCount]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hxne, hx⟩, hx1⟩ ↦
          ⟨hx, (Finset.mem_union.mp (hmem_union (sub_ne_zero.mpr hxne))).resolve_left hx1⟩,
        fun ⟨hx, hx1⟩ ↦
          ⟨⟨fun h ↦ by
              subst h
              rw [sub_self] at hx1
              exact FiniteField.zero_notMem_quadraticNonResidues hx1, hx⟩,
            Finset.disjoint_right.mp
              FiniteField.disjoint_quadraticResidues_quadraticNonResidues hx1⟩⟩
    rw [hc1, hc2, Finset.card_erase_of_mem h1QR, hcardQR] at hbij; exact hbij
  have hcross : Finset.addDiffCount NR QR 1 = Finset.addDiffCount QR NR 1 := by
    simp only [Finset.addDiffCount_def]
    refine Finset.card_bij (fun p _ ↦ (-p.2, -p.1))
      (fun ⟨x, y⟩ hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨⟨hneg_qr.mpr hp.1.2, hneg_nr.mpr hp.1.1⟩, ?_⟩
        dsimp at hp ⊢; calc -y + -(-x) = x + -y := by ring
          _ = 1 := hp.2)
      (fun _ _ _ _ heq ↦ by
        injection heq with hy hx; exact Prod.ext (neg_injective hx) (neg_injective hy))
      (fun ⟨u, v⟩ hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨(-v, -u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hneg_nr.mpr hp.1.2, hneg_qr.mpr hp.1.1⟩, ?_⟩, by simp⟩
        dsimp at hp ⊢; calc -v + -(-u) = u + -v := by ring
          _ = 1 := hp.2)
  have hNR_split : Finset.addDiffCount NR QR 1 + Finset.addDiffCount NR NR 1 = (q - 1) / 2 := by
    have hbij := Finset.card_filter_add_card_filter_not (s := NR) (p := fun x : F ↦ x - 1 ∈ QR)
    rw [card_filter_sub_one_eq_addDiffCount] at hbij
    have hc2 : (NR.filter fun x : F ↦ x - 1 ∉ QR).card = Finset.addDiffCount NR NR 1 := by
      rw [← card_filter_sub_one_eq_addDiffCount]; congr 1; ext x
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hx, hx1⟩ ↦ ⟨hx, (Finset.mem_union.mp (hmem_union fun h0 ↦ ?_)).resolve_left hx1⟩,
        fun ⟨hx, hx1⟩ ↦ ⟨hx,
          Finset.disjoint_right.mp FiniteField.disjoint_quadraticResidues_quadraticNonResidues hx1⟩⟩
      exact Finset.disjoint_left.mp FiniteField.disjoint_quadraticResidues_quadraticNonResidues
        h1QR (sub_eq_zero.mp h0 ▸ hx)
    rw [hc2, hcardNR] at hbij; exact hbij
  have hgNR_eq : Finset.addDiffCount NR NR 1 = Finset.addDiffCount QR QR 1 + 1 := by omega
  have hsum_all := Finset.sum_addDiffCount_erase_zero QR
  rw [← FiniteField.union_quadraticResidues_quadraticNonResidues,
    Finset.sum_union FiniteField.disjoint_quadraticResidues_quadraticNonResidues,
    Finset.sum_congr rfl fun _ hd ↦ hf_qr hd,
    Finset.sum_congr rfl fun _ hd ↦ (hf_nr hd).trans hgNR_eq,
    Finset.sum_const, Finset.sum_const, hcardQR, hcardNR, smul_eq_mul, smul_eq_mul] at hsum_all
  have hf1 : Finset.addDiffCount QR QR 1 = (q - 5) / 4 := by
    set t := (q - 1) / 4
    have h1 : (q - 1) / 2 = 2 * t := by omega
    have h2 : (q - 5) / 4 = t - 1 := by omega
    rw [h1] at hsum_all; rw [h2]
    have ht1 : 1 ≤ t := by omega
    zify [ht1, show 1 ≤ 2 * t by omega] at hsum_all ⊢; nlinarith
  refine ⟨⟨hcard, hcardQR, fun d hd0 ↦ ⟨fun hd ↦ (hf_qr hd).trans hf1, fun hd ↦ ?_⟩⟩,
    FiniteField.zero_notMem_quadraticResidues, fun _ hx ↦ hneg_qr.mpr hx⟩
  have hdNR : d ∈ NR := (Finset.mem_union.mp (hmem_union hd0)).resolve_left hd
  rw [hf_nr hdNR, hgNR_eq, hf1]; omega

/-- Latin square PDS parameters `(v, k, l, μ) = (n², r(n - 1), n + r² - 3r, r² - r)` expressed
over `ℤ` to avoid natural-number truncation. -/
def IsLatinSquarePDSParams (n r v k l μ : ℕ) : Prop :=
  (v : ℤ) = (n : ℤ) ^ 2 ∧ (k : ℤ) = (r : ℤ) * ((n : ℤ) - 1) ∧
    (l : ℤ) = (n : ℤ) + (r : ℤ) ^ 2 - 3 * (r : ℤ) ∧ (μ : ℤ) = (r : ℤ) ^ 2 - (r : ℤ)

/-- Definitional unfolding of `IsLatinSquarePDSParams`. -/
theorem isLatinSquarePDSParams_def (n r v k l μ : ℕ) :
    IsLatinSquarePDSParams n r v k l μ =
      ((v : ℤ) = (n : ℤ) ^ 2 ∧ (k : ℤ) = (r : ℤ) * ((n : ℤ) - 1) ∧
        (l : ℤ) = (n : ℤ) + (r : ℤ) ^ 2 - 3 * (r : ℤ) ∧ (μ : ℤ) = (r : ℤ) ^ 2 - (r : ℤ)) := rfl

/-- Characterization of `IsLatinSquarePDSParams`. -/
@[simp, grind =]
theorem isLatinSquarePDSParams_iff {n r v k l μ : ℕ} :
    IsLatinSquarePDSParams n r v k l μ ↔
      (v : ℤ) = (n : ℤ) ^ 2 ∧ (k : ℤ) = (r : ℤ) * ((n : ℤ) - 1) ∧
        (l : ℤ) = (n : ℤ) + (r : ℤ) ^ 2 - 3 * (r : ℤ) ∧ (μ : ℤ) = (r : ℤ) ^ 2 - (r : ℤ) := Iff.rfl

/-- Negative Latin square PDS parameters `(v, k, l, μ) = (n², r(n + 1), -n + r² + 3r, r² + r)`
expressed over `ℤ` to avoid natural-number truncation. -/
def IsNegativeLatinSquarePDSParams (n r v k l μ : ℕ) : Prop :=
  (v : ℤ) = (n : ℤ) ^ 2 ∧ (k : ℤ) = (r : ℤ) * ((n : ℤ) + 1) ∧
    (l : ℤ) = -(n : ℤ) + (r : ℤ) ^ 2 + 3 * (r : ℤ) ∧ (μ : ℤ) = (r : ℤ) ^ 2 + (r : ℤ)

/-- Definitional unfolding of `IsNegativeLatinSquarePDSParams`. -/
theorem isNegativeLatinSquarePDSParams_def (n r v k l μ : ℕ) :
    IsNegativeLatinSquarePDSParams n r v k l μ =
      ((v : ℤ) = (n : ℤ) ^ 2 ∧ (k : ℤ) = (r : ℤ) * ((n : ℤ) + 1) ∧
        (l : ℤ) = -(n : ℤ) + (r : ℤ) ^ 2 + 3 * (r : ℤ) ∧ (μ : ℤ) = (r : ℤ) ^ 2 + (r : ℤ)) := rfl

/-- Characterization of `IsNegativeLatinSquarePDSParams`. -/
@[simp, grind =]
theorem isNegativeLatinSquarePDSParams_iff {n r v k l μ : ℕ} :
    IsNegativeLatinSquarePDSParams n r v k l μ ↔
      (v : ℤ) = (n : ℤ) ^ 2 ∧ (k : ℤ) = (r : ℤ) * ((n : ℤ) + 1) ∧
        (l : ℤ) = -(n : ℤ) + (r : ℤ) ^ 2 + 3 * (r : ℤ) ∧ (μ : ℤ) = (r : ℤ) ^ 2 + (r : ℤ) := Iff.rfl

/-- Latin square PDS parameters satisfy `k² = μ v + (l - μ) k + (k - μ)`. -/
theorem IsLatinSquarePDSParams.param_eq {n r v k l μ : ℕ}
    (h : IsLatinSquarePDSParams n r v k l μ) :
    (k : ℤ) ^ 2 = (μ : ℤ) * v + ((l : ℤ) - μ) * k + ((k : ℤ) - μ) := by
  rcases h with ⟨hv, hk, hl, hμ⟩; rw [hv, hk, hl, hμ]; ring

/-- Negative Latin square PDS parameters satisfy `k² = μ v + (l - μ) k + (k - μ)`. -/
theorem IsNegativeLatinSquarePDSParams.param_eq {n r v k l μ : ℕ}
    (h : IsNegativeLatinSquarePDSParams n r v k l μ) :
    (k : ℤ) ^ 2 = (μ : ℤ) * v + ((l : ℤ) - μ) * k + ((k : ℤ) - μ) := by
  rcases h with ⟨hv, hk, hl, hμ⟩; rw [hv, hk, hl, hμ]; ring

end PaleyAndLatinSquare

/-! ### 3. Regular PDS and Strongly Regular Cayley Graphs -/

section StronglyRegularCayley

private theorem mulCayley_adj_iff_of_regular {G : Type*} [Group G]
    {D : Finset G} (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) (u v : G) :
    (SimpleGraph.mulCayley (D : Set G)).Adj u v ↔ u⁻¹ * v ∈ D := by
  rw [SimpleGraph.mulCayley_adj]; simp only [Finset.mem_coe]
  have hsymm : v⁻¹ * u ∈ D ↔ u⁻¹ * v ∈ D := by
    have heq : v⁻¹ * u = (u⁻¹ * v)⁻¹ := by group
    rw [heq]; exact ⟨fun h ↦ inv_inv (u⁻¹ * v) ▸ hinv h, fun h ↦ hinv h⟩
  rw [hsymm, or_self]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun h' ↦ h1 (by subst h'; simpa using h), h⟩⟩

/-- **Regular multiplicative PDS ↔ strongly regular Cayley graph**: for `1 ∉ D` and `D.IsInvClosed`,
`D.IsRegularMulPDS v k l μ` iff `SimpleGraph.mulCayley (D : Set G)` is a strongly regular graph
with parameters `(v, k, l, μ)`. -/
theorem isRegularMulPDS_iff_isSRGWith_mulCayley {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l μ : ℕ} {D : Finset G} (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed) :
    D.IsRegularMulPDS v k l μ ↔
      (SimpleGraph.mulCayley (D : Set G)).IsSRGWith v k l μ := by
  let Γ := SimpleGraph.mulCayley (D : Set G)
  have hadj := mulCayley_adj_iff_of_regular h1 hinv
  have hdeg (u : G) : Γ.degree u = D.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ u⁻¹ * w)
      (fun w hw ↦ (hadj u w).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
      (fun _ _ _ _ heq ↦ mul_left_cancel heq)
      (fun d hd ↦ ⟨u * d, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((hadj u (u * d)).mpr (by simpa using hd)), inv_mul_cancel_left u d⟩)
  have hcommon (u w : G) :
      Fintype.card (Γ.commonNeighbors u w) = Finset.mulDiffCount D D (u⁻¹ * w) := by
    rw [Fintype.card_ofFinset, Finset.mulDiffCount_def]
    refine Finset.card_bij (fun x _ ↦ (u⁻¹ * x, w⁻¹ * x))
      (fun x hx ↦ by
        rw [Finset.mem_filter, SimpleGraph.mem_commonNeighbors] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(hadj u x).mp hx.2.1, (hadj w x).mp hx.2.2⟩, ?_⟩
        dsimp only; group)
      (fun _ _ _ _ heq ↦ mul_left_cancel (congrArg Prod.fst heq))
      (fun ⟨d₁, d₂⟩ hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product] at hp
        have hw1 : u⁻¹ * (u * d₁) = d₁ := inv_mul_cancel_left u d₁
        have hw2 : w⁻¹ * (u * d₁) = d₂ := by
          calc w⁻¹ * (u * d₁) = (u⁻¹ * w)⁻¹ * d₁ := by group
            _ = (d₁ * d₂⁻¹)⁻¹ * d₁ := by rw [hp.2]
            _ = d₂ := by group
        refine ⟨u * d₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hw1 hw2⟩
        rw [SimpleGraph.mem_commonNeighbors, hadj, hadj, hw1, hw2]; exact hp.1)
  constructor
  · intro hD
    refine ⟨hD.1.card_group, fun u ↦ (hdeg u).trans hD.1.card,
      fun u w hΓ ↦ (hcommon u w).trans (hD.1.mulDiffCount_eq_of_mem
        (fun h ↦ h1 (h ▸ (hadj u w).mp hΓ)) ((hadj u w).mp hΓ)),
      fun u w hne hnΓ ↦ (hcommon u w).trans (hD.1.mulDiffCount_eq_of_notMem
        (fun h ↦ hne (inv_mul_eq_one.mp h)) (fun h ↦ hnΓ ((hadj u w).mpr h)))⟩
  · intro hSRG
    refine ⟨⟨hSRG.card, (hdeg 1).symm.trans (hSRG.regular 1), fun g hg1 ↦ ⟨fun hgD ↦ ?_,
      fun hgD ↦ ?_⟩⟩, h1, hinv⟩
    · have hc := hSRG.of_adj 1 g ((hadj 1 g).mpr (by simpa using hgD))
      rw [hcommon] at hc; simpa using hc
    · have hc := hSRG.of_not_adj (Ne.symm hg1) (fun h ↦ hgD (by simpa using (hadj 1 g).mp h))
      rw [hcommon] at hc; simpa using hc

/-- **Regular additive PDS ↔ strongly regular Cayley graph**: for `0 ∉ D` and `D.IsNegClosed`,
`D.IsRegularPDS v k l μ` iff `SimpleGraph.addCayley (D : Set G)` is a strongly regular graph
with parameters `(v, k, l, μ)`. -/
theorem isRegularPDS_iff_isSRGWith_addCayley {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k l μ : ℕ} {D : Finset G} (h0 : (0 : G) ∉ D) (hneg : D.IsNegClosed) :
    D.IsRegularPDS v k l μ ↔
      (SimpleGraph.addCayley (D : Set G)).IsSRGWith v k l μ := by
  let D' : Finset (Multiplicative G) := D.map Multiplicative.ofAdd.toEmbedding
  have h1 : (1 : Multiplicative G) ∉ D' := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨x, hx, hxq⟩
    exact h0 (Multiplicative.ofAdd.injective (by simpa using hxq) ▸ hx)
  have hinv : D'.IsInvClosed := Finset.isInvClosed_map_ofAdd_iff.mpr hneg
  rw [← Finset.isRegularMulPDS_map_ofAdd_iff, isRegularMulPDS_iff_isSRGWith_mulCayley h1 hinv]
  let Γ₁ := SimpleGraph.addCayley (D : Set G)
  let Γ₂ := SimpleGraph.mulCayley (D' : Set (Multiplicative G))
  have hadj_iff (u v : G) :
      Γ₁.Adj u v ↔ Γ₂.Adj (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := by
    simp [Γ₁, Γ₂, SimpleGraph.addCayley_adj, SimpleGraph.mulCayley_adj, D',
      Multiplicative.ofAdd.injective.eq_iff]
  have hdeg_eq (u : G) : Γ₁.degree u = Γ₂.degree (Multiplicative.ofAdd u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ Multiplicative.ofAdd w)
      (fun w hw ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((hadj_iff u w).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)))
      (fun _ _ _ _ h ↦ Multiplicative.ofAdd.injective h)
      (fun w' hw' ↦ ⟨Multiplicative.toAdd w',
        (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((hadj_iff u _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw')), rfl⟩)
  have hcommon_eq (u w : G) :
      Fintype.card (Γ₁.commonNeighbors u w) =
        Fintype.card (Γ₂.commonNeighbors (Multiplicative.ofAdd u) (Multiplicative.ofAdd w)) :=
    Fintype.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd fun x ↦ by
      simp only [SimpleGraph.mem_commonNeighbors, hadj_iff])
  have hcardG : Fintype.card (Multiplicative G) = Fintype.card G := Fintype.card_multiplicative G
  exact ⟨fun hSRG ↦ ⟨hcardG.symm.trans hSRG.card, fun u ↦ (hdeg_eq u).trans (hSRG.regular _),
      fun u w hadj ↦ (hcommon_eq u w).trans (hSRG.of_adj _ _ ((hadj_iff u w).mp hadj)),
      fun u w hne hnadj ↦ (hcommon_eq u w).trans
        (hSRG.of_not_adj (fun h ↦ hne (Multiplicative.ofAdd.injective h))
          (mt (hadj_iff u w).mpr hnadj))⟩,
    fun hSRG ↦ ⟨hcardG.trans hSRG.card, fun u ↦ (hdeg_eq u).symm.trans (hSRG.regular _),
      fun u w hadj ↦ (hcommon_eq u w).symm.trans (hSRG.of_adj _ _ ((hadj_iff u w).mpr hadj)),
      fun u w hne hnadj ↦ (hcommon_eq u w).symm.trans
        (hSRG.of_not_adj (fun h ↦ hne (Multiplicative.ofAdd.injective h))
          (mt (hadj_iff u w).mp hnadj))⟩⟩

end StronglyRegularCayley

/-! ### 4. Character Group-Ring Extension and Spectral Theorem 2.1 (`\label{PDS}`) -/

section SpectralPDS

/-- Evaluation `χ(A) = ∑_{g ∈ G} a_g χ(g)` of a multiplicative character `χ : MulChar G ℂ` on a
group-ring element `A ∈ MonoidAlgebra ℂ G`. -/
noncomputable def evalMonoidAlgebra {G : Type*} [CommGroup G]
    (χ : MulChar G ℂ) (A : MonoidAlgebra ℂ G) : ℂ :=
  MonoidAlgebra.lift ℂ ℂ G χ.toMonoidHom A

/-- Definitional unfolding of `evalMonoidAlgebra`. -/
theorem evalMonoidAlgebra_def {G : Type*} [CommGroup G]
    (χ : MulChar G ℂ) (A : MonoidAlgebra ℂ G) :
    evalMonoidAlgebra χ A = MonoidAlgebra.lift ℂ ℂ G χ.toMonoidHom A := rfl

/-- Evaluation `χ(D) = ∑_{d ∈ D} χ(d)` of a multiplicative character `χ : MulChar G ℂ` on a
finite subset `D ⊆ G`. -/
noncomputable def evalFinset {G : Type*} [CommGroup G]
    (χ : MulChar G ℂ) (D : Finset G) : ℂ :=
  ∑ d ∈ D, χ d

/-- Definitional unfolding of `evalFinset`. -/
theorem evalFinset_def {G : Type*} [CommGroup G]
    (χ : MulChar G ℂ) (D : Finset G) :
    evalFinset χ D = ∑ d ∈ D, χ d := rfl

/-- Evaluation `ψ(D) = ∑_{d ∈ D} ψ(d)` of an additive character `ψ : AddChar G ℂ` on a finite
subset `D ⊆ G`. -/
noncomputable def evalAddFinset {G : Type*} [AddCommGroup G]
    (ψ : AddChar G ℂ) (D : Finset G) : ℂ :=
  ∑ d ∈ D, ψ d

/-- Definitional unfolding of `evalAddFinset`. -/
theorem evalAddFinset_def {G : Type*} [AddCommGroup G]
    (ψ : AddChar G ℂ) (D : Finset G) :
    evalAddFinset ψ D = ∑ d ∈ D, ψ d := rfl

@[simp]
theorem evalMonoidAlgebra_single {G : Type*} [CommGroup G] (χ : MulChar G ℂ) (g : G) (c : ℂ) :
    evalMonoidAlgebra χ (MonoidAlgebra.single g c) = c * χ g := by simp [evalMonoidAlgebra]

@[simp]
theorem evalMonoidAlgebra_one {G : Type*} [CommGroup G] (χ : MulChar G ℂ) :
    evalMonoidAlgebra χ 1 = 1 := map_one (MonoidAlgebra.lift ℂ ℂ G χ.toMonoidHom)

@[simp]
theorem evalMonoidAlgebra_add {G : Type*} [CommGroup G] (χ : MulChar G ℂ)
    (A B : MonoidAlgebra ℂ G) :
    evalMonoidAlgebra χ (A + B) = evalMonoidAlgebra χ A + evalMonoidAlgebra χ B :=
  map_add (MonoidAlgebra.lift ℂ ℂ G χ.toMonoidHom) A B

@[simp]
theorem evalMonoidAlgebra_smul {G : Type*} [CommGroup G] (χ : MulChar G ℂ)
    (c : ℂ) (A : MonoidAlgebra ℂ G) :
    evalMonoidAlgebra χ (c • A) = c * evalMonoidAlgebra χ A :=
  map_smul (MonoidAlgebra.lift ℂ ℂ G χ.toMonoidHom) c A

@[simp]
theorem evalMonoidAlgebra_mul {G : Type*} [CommGroup G] (χ : MulChar G ℂ)
    (A B : MonoidAlgebra ℂ G) :
    evalMonoidAlgebra χ (A * B) = evalMonoidAlgebra χ A * evalMonoidAlgebra χ B :=
  map_mul (MonoidAlgebra.lift ℂ ℂ G χ.toMonoidHom) A B

private noncomputable def intToComplexMonoidAlgebra {G : Type*} [Group G] :
    MonoidAlgebra ℤ G →+* MonoidAlgebra ℂ G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom ℂ)

private theorem evalMonoidAlgebra_intToComplex_finset {G : Type*} [CommGroup G]
    (χ : MulChar G ℂ) (D : Finset G) :
    evalMonoidAlgebra χ (intToComplexMonoidAlgebra (finsetMonoidAlgebra D)) =
      evalFinset χ D := by
  simp [finsetMonoidAlgebra, intToComplexMonoidAlgebra, evalMonoidAlgebra, evalFinset]

private theorem evalMonoidAlgebra_intToComplex_invFinset {G : Type*} [CommGroup G]
    (χ : MulChar G ℂ) (D : Finset G) :
    evalMonoidAlgebra χ (intToComplexMonoidAlgebra (invFinsetMonoidAlgebra D)) =
      ∑ d ∈ D, χ d⁻¹ := by
  simp [invFinsetMonoidAlgebra, intToComplexMonoidAlgebra, evalMonoidAlgebra]

private theorem evalMonoidAlgebra_intToComplex_univ {G : Type*} [CommGroup G] [Fintype G]
    (χ : MulChar G ℂ) :
    evalMonoidAlgebra χ (intToComplexMonoidAlgebra (univMonoidAlgebra G)) = ∑ g : G, χ g := by
  simp [univMonoidAlgebra, intToComplexMonoidAlgebra, evalMonoidAlgebra]

private theorem mulChar_one_apply_group {G : Type*} [CommGroup G] (g : G) :
    (1 : MulChar G ℂ) g = 1 := MulChar.one_apply (Group.isUnit g)

private theorem ofUnitHom_coeHom_apply {G : Type*} [CommGroup G] (φ : G →* ℂˣ) (x : G) :
    MulChar.ofUnitHom (φ.comp (Units.coeHom G)) x = ((φ x : ℂˣ) : ℂ) := by
  have hu : ((Group.isUnit x).unit : G) = x := (Group.isUnit x).unit_spec
  calc MulChar.ofUnitHom (φ.comp (Units.coeHom G)) x
      = MulChar.ofUnitHom (φ.comp (Units.coeHom G)) ((Group.isUnit x).unit : G) := by rw [hu]
    _ = ((φ ((Group.isUnit x).unit : G) : ℂˣ) : ℂ) := by rw [MulChar.ofUnitHom_coe]; rfl
    _ = ((φ x : ℂˣ) : ℂ) := by rw [hu]

private theorem sum_mulChar_eq_ite {G : Type*} [CommGroup G] [Fintype G] (χ : MulChar G ℂ) :
    ∑ g : G, χ g = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with h1
  · subst h1; simp [mulChar_one_apply_group]
  · exact MulChar.sum_eq_zero_of_ne_one h1

private theorem sum_invFinset_eq_evalFinset_of_isInvClosed {G : Type*} [CommGroup G]
    {D : Finset G} (hinv : D.IsInvClosed) (χ : MulChar G ℂ) :
    ∑ d ∈ D, χ d⁻¹ = evalFinset χ D := by
  rw [evalFinset]
  refine Finset.sum_bij (fun d _ ↦ d⁻¹) (fun _ hd ↦ hinv hd) (fun _ _ _ _ h ↦ inv_injective h)
    (fun d hd ↦ ⟨d⁻¹, hinv hd, inv_inv d⟩) (fun _ _ ↦ rfl)

private theorem evalMonoidAlgebra_intCast {G : Type*} [CommGroup G] (χ : MulChar G ℂ) (n : ℤ) :
    evalMonoidAlgebra χ (n : MonoidAlgebra ℂ G) = n :=
  map_intCast (MonoidAlgebra.lift ℂ ℂ G χ.toMonoidHom) n

private theorem evalMonoidAlgebra_intToComplex_pds_rhs {G : Type*} [CommGroup G] [Fintype G]
    (D : Finset G) (a b c : ℤ) (χ : MulChar G ℂ) :
    evalMonoidAlgebra χ (intToComplexMonoidAlgebra
      (a • univMonoidAlgebra G + b • finsetMonoidAlgebra D + c • 1)) =
      (a : ℂ) * (if χ = 1 then (Fintype.card G : ℂ) else 0) +
        (b : ℂ) * evalFinset χ D + (c : ℂ) := by
  simp only [map_add, map_mul, map_intCast, evalMonoidAlgebra_add, evalMonoidAlgebra_mul,
    evalMonoidAlgebra_intCast, evalMonoidAlgebra_intToComplex_univ,
    evalMonoidAlgebra_intToComplex_finset, sum_mulChar_eq_ite, zsmul_eq_mul, mul_one]

private theorem monoidAlgebra_eq_of_forall_evalMonoidAlgebra_eq {G : Type*} [CommGroup G]
    [Finite G] (LHS RHS : MonoidAlgebra ℤ G)
    (h : ∀ χ : MulChar G ℂ,
      evalMonoidAlgebra χ (intToComplexMonoidAlgebra LHS) =
        evalMonoidAlgebra χ (intToComplexMonoidAlgebra RHS)) :
    LHS = RHS := by
  let _ : Fintype G := Fintype.ofFinite G
  let LHSC := intToComplexMonoidAlgebra LHS
  let RHSC := intToComplexMonoidAlgebra RHS
  have heval_hom (φ : G →* ℂˣ) (A : MonoidAlgebra ℂ G) :
      (∑ x : G, ((φ x : ℂˣ) : ℂ) • A.coeff x) =
        evalMonoidAlgebra (MulChar.ofUnitHom (φ.comp (Units.coeHom G))) A := by
    rw [evalMonoidAlgebra, MonoidAlgebra.lift_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [MulChar.coe_toMonoidHom, ofUnitHom_coeHom_apply, smul_eq_mul, mul_comm]
  have hcoeff_eq (g : G) : LHSC.coeff g = RHSC.coeff g := by
    have h1_inv := CommGroup.sum_inv_smul_sum_smul (M := ℂ) (fun x : G ↦ LHSC.coeff x) g
    have h2_inv := CommGroup.sum_inv_smul_sum_smul (M := ℂ) (fun x : G ↦ RHSC.coeff x) g
    have hsum_eq :
        (∑ φ : G →* ℂˣ, (((φ g)⁻¹ : ℂˣ) : ℂ) • ∑ x : G, ((φ x : ℂˣ) : ℂ) • LHSC.coeff x) =
          ∑ φ : G →* ℂˣ, (((φ g)⁻¹ : ℂˣ) : ℂ) • ∑ x : G, ((φ x : ℂˣ) : ℂ) • RHSC.coeff x := by
      refine Finset.sum_congr rfl fun φ _ ↦ congrArg _ ?_
      rw [heval_hom, heval_hom]; exact h _
    rw [h1_inv, h2_inv, smul_eq_mul, smul_eq_mul] at hsum_eq
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hsum_eq
  ext g
  have hg := hcoeff_eq g
  simp only [LHSC, RHSC, intToComplexMonoidAlgebra, MonoidAlgebra.coeff_mapRingHom,
    Int.coe_castRingHom] at hg
  exact Int.cast_injective hg

/-- Nonnegativity of the PDS discriminant `(μ - l)^2 + 4(k - μ)` from the parameter equation
`k² = μ v + (l - μ) k + (k - μ)` and `1 ∉ D`. -/
theorem discriminant_nonneg_of_pds_param {G : Type*} [Group G] [Fintype G]
    {v k l μ : ℕ} {D : Finset G} (hv : Fintype.card G = v) (hk : D.card = k)
    (h1 : (1 : G) ∉ D) (hkpos : 0 < k) (hμpos : 0 < μ)
    (hparam : (k : ℤ) ^ 2 = (μ : ℤ) * v + ((l : ℤ) - μ) * k + ((k : ℤ) - μ)) :
    0 ≤ ((μ : ℝ) - (l : ℝ)) ^ 2 + 4 * ((k : ℝ) - (μ : ℝ)) := by
  classical
  have hkv1 : k ≤ v - 1 := by
    have hle := Finset.card_le_card (show D ⊆ (Finset.univ : Finset G).erase 1 from
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun hx1 ↦ h1 (hx1 ▸ hx), Finset.mem_univ x⟩)
    rwa [Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ, hv, hk] at hle
  have hparam' : (μ : ℤ) * ((v : ℤ) - 1) = (k : ℤ) * ((k : ℤ) - 1 - (l : ℤ) + (μ : ℤ)) := by
    linear_combination -hparam
  have hle_mul : (k : ℤ) * (μ : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1 - (l : ℤ) + (μ : ℤ)) := by
    calc (k : ℤ) * (μ : ℤ) = (μ : ℤ) * (k : ℤ) := mul_comm _ _
      _ ≤ (μ : ℤ) * ((v : ℤ) - 1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      _ = (k : ℤ) * ((k : ℤ) - 1 - (l : ℤ) + (μ : ℤ)) := hparam'
  have hl_le : (l : ℤ) ≤ (k : ℤ) - 1 := by
    have hcancel := le_of_mul_le_mul_left hle_mul (show (0 : ℤ) < k by omega); omega
  have hdisc_int : 0 ≤ ((μ : ℤ) - (l : ℤ)) ^ 2 + 4 * ((k : ℤ) - (μ : ℤ)) := by
    by_cases hkm : (μ : ℤ) ≤ (k : ℤ)
    · have := sq_nonneg ((μ : ℤ) - (l : ℤ)); omega
    · have hgap : (μ : ℤ) - (k : ℤ) + 1 ≤ (μ : ℤ) - (l : ℤ) := by omega
      have hsq : ((μ : ℤ) - (k : ℤ) + 1) ^ 2 ≤ ((μ : ℤ) - (l : ℤ)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; exact hgap)
      have hid : ((μ : ℤ) - (k : ℤ) + 1) ^ 2 + 4 * ((k : ℤ) - (μ : ℤ)) =
          ((μ : ℤ) - (k : ℤ) - 1) ^ 2 := by ring
      have := sq_nonneg ((μ : ℤ) - (k : ℤ) - 1); omega
  exact_mod_cast hdisc_int

/-- **Theorem 2.1 (`\label{PDS}`)**: Spectral characterization of regular PDS in finite abelian
groups via nonprincipal complex characters. -/
theorem isRegularMulPDS_iff_nonprincipal_char_eval {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {v k l μ : ℕ} {D : Finset G}
    (hv : Fintype.card G = v) (hk : D.card = k) (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed)
    (hkpos : 0 < k) (_hlpos : 0 < l) (hμpos : 0 < μ)
    (hparam : (k : ℤ) ^ 2 = (μ : ℤ) * v + ((l : ℤ) - μ) * k + ((k : ℤ) - μ)) :
    D.IsRegularMulPDS v k l μ ↔
      ∀ χ : MulChar G ℂ, χ ≠ 1 →
        ∃ s : Bool, evalFinset χ D =
          (((l : ℝ) - μ) + (if s then 1 else -1) *
            Real.sqrt (((μ : ℝ) - l) ^ 2 + 4 * ((k : ℝ) - μ))) / 2 := by
  have hdisc := discriminant_nonneg_of_pds_param hv hk h1 hkpos hμpos hparam
  set Δ : ℝ := ((μ : ℝ) - l) ^ 2 + 4 * ((k : ℝ) - μ)
  have hΔ_sq : ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 = (Δ : ℂ) := by exact_mod_cast Real.sq_sqrt hdisc
  have hΔ_cast : (Δ : ℂ) = (((l : ℂ) - μ) ^ 2 + 4 * ((k : ℂ) - μ)) := by
    simp only [Δ, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [Finset.isRegularMulPDS_iff, and_iff_left ⟨h1, hinv⟩,
    isMulPartialDifferenceSet_iff_monoidAlgebra_eq hv hk]
  simp only [h1, ↓reduceIte]
  have heval_lhs (χ : MulChar G ℂ) :
      evalMonoidAlgebra χ (intToComplexMonoidAlgebra
        (finsetMonoidAlgebra D * invFinsetMonoidAlgebra D)) = evalFinset χ D ^ 2 := by
    simp only [map_mul, evalMonoidAlgebra_mul, evalMonoidAlgebra_intToComplex_finset,
      evalMonoidAlgebra_intToComplex_invFinset, sum_invFinset_eq_evalFinset_of_isInvClosed hinv, sq]
  constructor
  · intro heq χ hχ
    have heqC := congrArg (evalMonoidAlgebra χ ∘ intToComplexMonoidAlgebra) heq
    dsimp only [Function.comp_apply] at heqC
    rw [heval_lhs, evalMonoidAlgebra_intToComplex_pds_rhs,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hχ), mul_zero, zero_add] at heqC
    push_cast at heqC
    have hquad : (2 * evalFinset χ D - ((l : ℂ) - μ)) ^ 2 = ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 := by
      rw [hΔ_sq, hΔ_cast]; linear_combination 4 * heqC
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hquad with hpos | hneg
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte, Complex.ofReal_natCast, one_mul]; linear_combination hpos / 2
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_natCast]
      linear_combination hneg / 2
  · intro hspec
    refine monoidAlgebra_eq_of_forall_evalMonoidAlgebra_eq _ _ fun χ ↦ ?_
    rw [heval_lhs, evalMonoidAlgebra_intToComplex_pds_rhs]
    by_cases hχ : χ = 1
    · subst hχ; rw [evalFinset]
      simp only [↓reduceIte, hv, mulChar_one_apply_group, Finset.sum_const, hk, nsmul_eq_mul,
        mul_one]
      exact_mod_cast hparam
    · simp only [hχ, ↓reduceIte, mul_zero, zero_add]; push_cast
      obtain ⟨s, hs⟩ := hspec χ hχ
      have hsq_s : ((if s then (1 : ℂ) else -1) * Real.sqrt Δ) ^ 2 = (Δ : ℂ) := by
        cases s <;> simp [hΔ_sq]
      have hs' : 2 * evalFinset χ D - ((l : ℂ) - μ) =
          (if s then (1 : ℂ) else -1) * Real.sqrt Δ := by
        rw [hs]
        cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_natCast] <;> ring
      have hquad : (2 * evalFinset χ D - ((l : ℂ) - μ)) ^ 2 =
          ((l : ℂ) - μ) ^ 2 + 4 * ((k : ℂ) - μ) := by rw [← hΔ_cast, ← hsq_s, hs']
      linear_combination hquad / 4

private noncomputable def addCharToMulChar {G : Type*} [AddCommGroup G] (ψ : AddChar G ℂ) :
    MulChar (Multiplicative G) ℂ where
  toFun x := ψ (Multiplicative.toAdd x)
  map_one' := ψ.map_zero_eq_one
  map_mul' x y := ψ.map_add_eq_mul (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  map_nonunit' x hx := False.elim (hx (Group.isUnit x))

private noncomputable def mulCharToAddChar {G : Type*} [AddCommGroup G]
    (χ : MulChar (Multiplicative G) ℂ) : AddChar G ℂ where
  toFun x := χ (Multiplicative.ofAdd x)
  map_zero_eq_one' := χ.map_one
  map_add_eq_mul' x y := χ.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

private theorem addCharToMulChar_ne_one {G : Type*} [AddCommGroup G]
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 1) : addCharToMulChar ψ ≠ 1 := fun h1 ↦ hψ (by
  ext x; simpa [addCharToMulChar, mulChar_one_apply_group] using
    DFunLike.congr_fun h1 (Multiplicative.ofAdd x))

private theorem mulCharToAddChar_ne_one {G : Type*} [AddCommGroup G]
    {χ : MulChar (Multiplicative G) ℂ} (hχ : χ ≠ 1) : mulCharToAddChar χ ≠ 1 := fun h1 ↦ hχ (by
  ext x; simpa [mulCharToAddChar, mulChar_one_apply_group] using
    DFunLike.congr_fun h1 (Multiplicative.toAdd (x : Multiplicative G)))

/-- Additive-group version of **Theorem 2.1 (`\label{PDS}`)**: spectral characterization of
regular additive PDS via nonprincipal complex additive characters. -/
theorem isRegularPDS_iff_nonprincipal_addChar_eval {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v k l μ : ℕ} {D : Finset G}
    (hv : Fintype.card G = v) (hk : D.card = k) (h0 : (0 : G) ∉ D) (hneg : D.IsNegClosed)
    (hkpos : 0 < k) (hlpos : 0 < l) (hμpos : 0 < μ)
    (hparam : (k : ℤ) ^ 2 = (μ : ℤ) * v + ((l : ℤ) - μ) * k + ((k : ℤ) - μ)) :
    D.IsRegularPDS v k l μ ↔
      ∀ ψ : AddChar G ℂ, ψ ≠ 1 →
        ∃ s : Bool, evalAddFinset ψ D =
          (((l : ℝ) - μ) + (if s then 1 else -1) *
            Real.sqrt (((μ : ℝ) - l) ^ 2 + 4 * ((k : ℝ) - μ))) / 2 := by
  let D' : Finset (Multiplicative G) := D.map Multiplicative.ofAdd.toEmbedding
  have hv' : Fintype.card (Multiplicative G) = v := (Fintype.card_multiplicative G).trans hv
  have hk' : D'.card = k := (Finset.card_map _).trans hk
  have h1' : (1 : Multiplicative G) ∉ D' := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨x, hx, hxq⟩
    exact h0 (Multiplicative.ofAdd.injective (by simpa using hxq) ▸ hx)
  have hinv' : D'.IsInvClosed := Finset.isInvClosed_map_ofAdd_iff.mpr hneg
  rw [← Finset.isRegularMulPDS_map_ofAdd_iff,
    isRegularMulPDS_iff_nonprincipal_char_eval hv' hk' h1' hinv' hkpos hlpos hμpos hparam]
  refine ⟨fun hmul ψ hψ ↦ ?_, fun hadd χ hχ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hmul (addCharToMulChar ψ) (addCharToMulChar_ne_one hψ)
    have hev : evalFinset (addCharToMulChar ψ) D' = evalAddFinset ψ D := by
      simp [D', evalFinset, evalAddFinset, addCharToMulChar]
    exact ⟨s, hev ▸ hs⟩
  · obtain ⟨s, hs⟩ := hadd (mulCharToAddChar χ) (mulCharToAddChar_ne_one hχ)
    have hev : evalFinset χ D' = evalAddFinset (mulCharToAddChar χ) D := by
      simp [D', evalFinset, evalAddFinset, mulCharToAddChar]
    exact ⟨s, hev.symm ▸ hs⟩

/-- **Character quadratic criterion for multiplicative PDS**: if `D ⊆ G` is an inverse-closed
subset of a finite abelian group `G` of order `v` with `|D| = k`, `1 ∉ D`, and every nonprincipal
character `χ : MulChar G ℂ` satisfies `χ(D)^2 = (l - μ) χ(D) + (k - μ)`, then `D` is a
`(v, k, l, μ)`-PDS in `G`. -/
theorem isMulPartialDifferenceSet_of_nonprincipal_char_quad {G : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] {v k l μ : ℕ} {D : Finset G}
    (hv : Fintype.card G = v) (hk : D.card = k) (h1 : (1 : G) ∉ D) (hinv : D.IsInvClosed)
    (hquad : ∀ χ : MulChar G ℂ, χ ≠ 1 →
      evalFinset χ D ^ 2 = ((l : ℂ) - μ) * evalFinset χ D + ((k : ℂ) - μ)) :
    D.IsMulPartialDifferenceSet v k l μ := by
  classical
  let S (φ : G →* ℂˣ) : ℂ := ∑ x ∈ D, (φ x : ℂ)
  have hS_eq (φ : G →* ℂˣ) : S φ = evalFinset (MulChar.ofUnitHom (φ.comp (Units.coeHom G))) D :=
    Finset.sum_congr rfl fun x _ ↦ (ofUnitHom_coeHom_apply φ x).symm
  have hS_inv (φ : G →* ℂˣ) : S φ = ∑ y ∈ D, (((φ y)⁻¹ : ℂˣ) : ℂ) :=
    Finset.sum_bij (fun x _ ↦ x⁻¹) (fun _ hx ↦ hinv hx) (fun _ _ _ _ h ↦ inv_injective h)
      (fun y hy ↦ ⟨y⁻¹, hinv hy, inv_inv y⟩) (fun x _ ↦ by simp [map_inv])
  have hsum1 : ∑ φ : G →* ℂˣ, S φ = 0 := by
    simp only [S]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x hx ↦
      CommGroup.sum_monoidHom_apply_eq_zero_of_ne_one fun h ↦ h1 (h ▸ hx)
  have hsum2 : ∑ φ : G →* ℂˣ, S φ ^ 2 = (v : ℂ) * k := by
    have hsq (φ : G →* ℂˣ) : S φ ^ 2 = ∑ x ∈ D, ∑ y ∈ D, ((φ (x * y⁻¹) : ℂˣ) : ℂ) := by
      conv_lhs => rw [sq]; arg 2; rw [hS_inv φ]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; simp [map_mul, map_inv]
    simp_rw [hsq]; rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm) ?_
    have hinner (x y : G) : (∑ φ : G →* ℂˣ, ((φ (x * y⁻¹) : ℂˣ) : ℂ)) =
        if x = y then (v : ℂ) else 0 := by
      split_ifs with hxy
      · subst hxy; simp only [mul_inv_cancel, map_one, Units.val_one, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
        have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hv] at hc; exact_mod_cast hc
      · exact CommGroup.sum_monoidHom_apply_eq_zero_of_ne_one fun h ↦ hxy (mul_inv_eq_one.mp h)
    simp_rw [hinner]; simp [Finset.sum_ite_eq, hk, mul_comm]
  have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (G →* ℂˣ))
    (fun φ ↦ S φ ^ 2) (Finset.mem_univ (1 : G →* ℂˣ))).symm
  have hS1 : S 1 = k := by simp [S, hk]
  have hsum_er : ∑ φ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, S φ = 0 - k := by
    have := Finset.add_sum_erase (Finset.univ : Finset (G →* ℂˣ)) S (Finset.mem_univ (1 : G →* ℂˣ))
    rw [hsum1, hS1] at this; exact eq_sub_of_add_eq' this
  have hcard_hom : Fintype.card (G →* ℂˣ) = v := by
    have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hv] at hc; exact hc
  have hnonprinc :
      ∑ φ ∈ (Finset.univ : Finset (G →* ℂˣ)).erase 1, S φ ^ 2 =
        ((l : ℂ) - μ) * (0 - k) + ((v - 1 : ℕ) : ℂ) * ((k : ℂ) - μ) := by
    have hterm {φ : G →* ℂˣ} (hφ : φ ≠ 1) : S φ ^ 2 = ((l : ℂ) - μ) * S φ + ((k : ℂ) - μ) := by
      rw [hS_eq]; refine hquad _ fun h1χ ↦ hφ ?_
      ext x; have hx := DFunLike.congr_fun h1χ x
      rw [ofUnitHom_coeHom_apply, mulChar_one_apply_group] at hx
      exact hx.trans (by simp)
    rw [Finset.sum_congr rfl fun φ hφ ↦ hterm (Finset.mem_erase.mp hφ).1,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hsum_er,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_hom, nsmul_eq_mul]
  rw [hsum2, hS1, hnonprinc] at hsplit
  have hsplit_int : (v : ℤ) * k =
      (k : ℤ) ^ 2 + (((l : ℤ) - μ) * (0 - k) + ((v - 1 : ℕ) : ℤ) * ((k : ℤ) - μ)) := by
    exact_mod_cast hsplit
  zify [show 1 ≤ v from hv ▸ Fintype.card_pos] at hsplit_int
  have hparam : (k : ℤ) ^ 2 = (μ : ℤ) * v + ((l : ℤ) - μ) * k + ((k : ℤ) - μ) := by
    linear_combination -hsplit_int
  rw [isMulPartialDifferenceSet_iff_monoidAlgebra_eq hv hk]; simp only [h1, ↓reduceIte]
  refine monoidAlgebra_eq_of_forall_evalMonoidAlgebra_eq _ _ fun χ ↦ ?_
  rw [evalMonoidAlgebra_intToComplex_pds_rhs]
  simp only [map_mul, evalMonoidAlgebra_mul, evalMonoidAlgebra_intToComplex_finset,
    evalMonoidAlgebra_intToComplex_invFinset, sum_invFinset_eq_evalFinset_of_isInvClosed hinv]
  by_cases hχ : χ = 1
  · subst hχ; rw [evalFinset]
    simp only [↓reduceIte, hv, mulChar_one_apply_group, Finset.sum_const, hk, nsmul_eq_mul, mul_one]
    rw [← sq]; exact_mod_cast hparam
  · simp only [hχ, ↓reduceIte, mul_zero, zero_add, ← sq]; push_cast; exact hquad χ hχ

/-- **Character quadratic criterion for additive PDS**: if `D ⊆ G` is a negation-closed subset of
a finite abelian group `(G, +)` of order `v` with `|D| = k`, `0 ∉ D`, and every nonprincipal
additive character `ψ : AddChar G ℂ` satisfies `ψ(D)^2 = (l - μ) ψ(D) + (k - μ)`, then `D` is a
`(v, k, l, μ)`-PDS in `(G, +)`. -/
theorem isPartialDifferenceSet_of_nonprincipal_addChar_quad {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {v k l μ : ℕ} {D : Finset G}
    (hv : Fintype.card G = v) (hk : D.card = k) (h0 : (0 : G) ∉ D) (hneg : D.IsNegClosed)
    (hquad : ∀ ψ : AddChar G ℂ, ψ ≠ 1 →
      evalAddFinset ψ D ^ 2 = ((l : ℂ) - μ) * evalAddFinset ψ D + ((k : ℂ) - μ)) :
    D.IsPartialDifferenceSet v k l μ := by
  let D' : Finset (Multiplicative G) := D.map Multiplicative.ofAdd.toEmbedding
  have hv' : Fintype.card (Multiplicative G) = v := (Fintype.card_multiplicative G).trans hv
  have hk' : D'.card = k := (Finset.card_map _).trans hk
  have h1' : (1 : Multiplicative G) ∉ D' := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨x, hx, hxq⟩
    exact h0 (Multiplicative.ofAdd.injective (by simpa using hxq) ▸ hx)
  have hinv' : D'.IsInvClosed := Finset.isInvClosed_map_ofAdd_iff.mpr hneg
  rw [← Finset.isMulPartialDifferenceSet_map_ofAdd_iff]
  refine isMulPartialDifferenceSet_of_nonprincipal_char_quad hv' hk' h1' hinv' fun χ hχ ↦ ?_
  have hev : evalFinset χ D' = evalAddFinset (mulCharToAddChar χ) D := by
    simp [D', evalFinset, evalAddFinset, mulCharToAddChar]
  rw [hev]
  exact hquad (mulCharToAddChar χ) (mulCharToAddChar_ne_one hχ)

/-- Every nonprincipal complex additive character `ψ ≠ 1` on a finite abelian group `(G, +)`
evaluates on a negation-closed `(v, k, l, μ)`-PDS `D` (`0 ∉ D`) to a root of
`z^2 = (l - μ) z + (k - μ)`. -/
theorem evalAddFinset_sq_of_isPartialDifferenceSet {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {v k l μ : ℕ} {D : Finset G}
    (hD : D.IsPartialDifferenceSet v k l μ) (h0 : (0 : G) ∉ D) (hneg : D.IsNegClosed)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 1) :
    evalAddFinset ψ D ^ 2 = ((l : ℂ) - μ) * evalAddFinset ψ D + ((k : ℂ) - μ) := by
  let D' : Finset (Multiplicative G) := D.map Multiplicative.ofAdd.toEmbedding
  have hv' : Fintype.card (Multiplicative G) = v := (Fintype.card_multiplicative G).trans hD.1
  have hk' : D'.card = k := (Finset.card_map _).trans hD.2.1
  have h1' : (1 : Multiplicative G) ∉ D' := fun h ↦ by
    rcases Finset.mem_map.mp h with ⟨x, hx, hxq⟩
    exact h0 (Multiplicative.ofAdd.injective (by simpa using hxq) ▸ hx)
  have hinv' : D'.IsInvClosed := Finset.isInvClosed_map_ofAdd_iff.mpr hneg
  have hmul : D'.IsMulPartialDifferenceSet v k l μ :=
    Finset.isMulPartialDifferenceSet_map_ofAdd_iff.mpr hD
  have heq := (isMulPartialDifferenceSet_iff_monoidAlgebra_eq hv' hk').mp hmul
  simp only [h1', ↓reduceIte] at heq
  have heqC := congrArg (evalMonoidAlgebra (addCharToMulChar ψ) ∘ intToComplexMonoidAlgebra) heq
  dsimp only [Function.comp_apply] at heqC
  rw [evalMonoidAlgebra_intToComplex_pds_rhs,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (addCharToMulChar_ne_one hψ)),
    mul_zero, zero_add] at heqC
  simp only [map_mul, evalMonoidAlgebra_mul, evalMonoidAlgebra_intToComplex_finset,
    evalMonoidAlgebra_intToComplex_invFinset,
    sum_invFinset_eq_evalFinset_of_isInvClosed hinv', ← sq] at heqC
  have hev : evalFinset (addCharToMulChar ψ) D' = evalAddFinset ψ D := by
    simp [D', evalFinset, evalAddFinset, addCharToMulChar]
  push_cast at heqC
  rwa [hev] at heqC

end SpectralPDS

end Papers.arxiv_2407_15632
