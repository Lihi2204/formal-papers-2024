module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Nir Lev, Máté
   Matolcsi, "Maximality and completeness of orthogonal exponentials on the cube",
   arXiv:2410.12387v1, https://arxiv.org/abs/2410.12387v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Discrete Cube Spectra and Maximal Incomplete Orthogonal Character Sets

Formalizes the finite-group half of Section 7 (`\label{sec:no-cube}`) of Kolountzakis, Lev, and
Matolcsi, *Maximality and completeness of orthogonal exponentials on the cube* (`arXiv:2410.12387`):
the product isomorphism $\phi : \mathbb{Z}_{p^2} \times \mathbb{Z}_{q^2} \times \mathbb{Z}_{r^2}
\simeq \mathbb{Z}_{p^2 q^2 r^2}$, orthogonality, maximality, and spectra of finite character sets,
the discrete cube $H_0$, its canonical spectrum $\Gamma_0$, its maximal incomplete orthogonal set
$\Lambda_0$, their transported subsets $\phi(H_0), \Gamma_0', \Lambda_0' \subset \mathbb{Z}_N$, and
the integer-lift Fourier zero-set restriction (`\label{few-zeros}`).

## Main declarations

* `ZMod.phiMap`, `ZMod.phiAddEquiv`: product additive homomorphism and isomorphism
  $\mathbb{Z}_{p^2} \times \mathbb{Z}_{q^2} \times \mathbb{Z}_{r^2} \simeq+
  \mathbb{Z}_{p^2 q^2 r^2}$ (`\label{eq:iso}`).
* `AddChar.IsFiniteGroupOrthogonal`, `AddChar.IsFiniteGroupMaximalOrthogonal`,
  `AddChar.IsFiniteGroupSpectrum`, `AddChar.dualAddEquiv`: orthogonality, maximality, spectra,
  Parseval identity, and dual transport for finite abelian character sets.
* `ZMod.prodStdAddCharEquiv`, `ZMod.discreteCubeH0`, `ZMod.discreteSpectrumGamma0`,
  `ZMod.discreteThinLambda0`, `ZMod.phiH0`, `ZMod.gamma0'`, `ZMod.lambda0'`: discrete cube $H_0$
  (`\label{eq:h0}`), spectrum $\Gamma_0$, maximal incomplete orthogonal set $\Lambda_0$, and their
  transported counterparts in $\mathbb{Z}_N$.
* `ZMod.phiH0IntSet`, `ZMod.phiH0IntSetEquivPhiH0`,
  `ZMod.exists_int_of_fourier_phiH0IntSet_eq_zero`: integer lift of $\phi(H_0)$ into
  $\{0, \dots, N - 1\}$ and restriction of its Fourier zeros to $\frac{1}{N}\mathbb{Z}$
  (`\label{few-zeros}`).

## Source correspondence

* `main.tex` (`arXiv:2410.12387v1`), §7 (`\label{sec:no-cube}`,
  lines 995–1146): `\label{eq:iso}`, `\label{eq:h0}`, $\Gamma_0$, $\Lambda_0$, $\phi(H_0)$,
  $\Gamma_0'$, $\Lambda_0'$, and `\label{few-zeros}`.
-/

@[expose] public section
noncomputable section

open AddChar ZMod
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2410_12387

namespace ZMod

/-! ### 1. Product isomorphism `\eqref{eq:iso}` -/

section ProductIsomorphism

private lemma mod_mul_cast_add {m M : ℕ} [NeZero m] (x y : ZMod m) :
    ((M * (x + y).val : ℕ) : ZMod (m * M)) =
      ((M * x.val : ℕ) : ZMod (m * M)) + ((M * y.val : ℕ) : ZMod (m * M)) := by
  have hdiv := Nat.mod_add_div (x.val + y.val) m
  have hmul : M * (x + y).val + (m * M) * ((x.val + y.val) / m) = M * x.val + M * y.val := by
    rw [ZMod.val_add]
    calc M * ((x.val + y.val) % m) + (m * M) * ((x.val + y.val) / m)
        = M * ((x.val + y.val) % m + m * ((x.val + y.val) / m)) := by ring
      _ = M * (x.val + y.val) := by rw [hdiv]
      _ = M * x.val + M * y.val := by ring
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using
    congrArg (Nat.cast : ℕ → ZMod (m * M)) hmul

/-- Additive homomorphism
`φ : ZMod (p^2) × ZMod (q^2) × ZMod (r^2) →+ ZMod (p^2 * q^2 * r^2)`. -/
def phiMap (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2) →+ ZMod (p ^ 2 * q ^ 2 * r ^ 2) where
  toFun x := ((q ^ 2 * r ^ 2 * x.1.val + p ^ 2 * r ^ 2 * x.2.1.val +
    p ^ 2 * q ^ 2 * x.2.2.val : ℕ) : ZMod (p ^ 2 * q ^ 2 * r ^ 2))
  map_zero' := by simp
  map_add' x y := by
    have ha := mod_mul_cast_add (M := q ^ 2 * r ^ 2) x.1 y.1
    rw [show p ^ 2 * (q ^ 2 * r ^ 2) = p ^ 2 * q ^ 2 * r ^ 2 by ring] at ha
    have hb := mod_mul_cast_add (M := p ^ 2 * r ^ 2) x.2.1 y.2.1
    rw [show q ^ 2 * (p ^ 2 * r ^ 2) = p ^ 2 * q ^ 2 * r ^ 2 by ring] at hb
    have hc := mod_mul_cast_add (M := p ^ 2 * q ^ 2) x.2.2 y.2.2
    rw [show r ^ 2 * (p ^ 2 * q ^ 2) = p ^ 2 * q ^ 2 * r ^ 2 by ring] at hc
    simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add] at ha hb hc ⊢; rw [ha, hb, hc]; ring

lemma phiMap_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    ⇑(phiMap p q r) = fun x ↦ ((q ^ 2 * r ^ 2 * x.1.val + p ^ 2 * r ^ 2 * x.2.1.val +
      p ^ 2 * q ^ 2 * x.2.2.val : ℕ) : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) := rfl

@[simp, grind =] lemma phiMap_apply (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (a : ZMod (p ^ 2)) (b : ZMod (q ^ 2)) (c : ZMod (r ^ 2)) :
    phiMap p q r (a, b, c) = ((q ^ 2 * r ^ 2 * a.val + p ^ 2 * r ^ 2 * b.val +
      p ^ 2 * q ^ 2 * c.val : ℕ) : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) := rfl

private lemma dvd_coord_of_sum_dvd {m n rest : ℕ} [NeZero m]
    (hcop : Nat.Coprime m n) {z : ZMod m} (hall : m ∣ n * z.val + m * rest) : z = 0 :=
  (ZMod.val_eq_zero z).mp (Nat.eq_zero_of_dvd_of_lt
    (hcop.dvd_of_dvd_mul_left ((Nat.dvd_add_left ⟨rest, rfl⟩).mp hall)) (ZMod.val_lt z))

/-- Injectivity of `ZMod.phiMap` for pairwise coprime `p, q, r`. -/
theorem phiMap_injective {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Function.Injective (phiMap p q r) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨a, b, c⟩ h0
  rw [phiMap_apply, ZMod.natCast_eq_zero_iff] at h0
  have ha := dvd_coord_of_sum_dvd ((hpq.pow 2 2).mul_right (hpr.pow 2 2)) (z := a)
    (rest := r ^ 2 * b.val + q ^ 2 * c.val) <| by
      have hd := Nat.dvd_trans (a := p ^ 2) ⟨q ^ 2 * r ^ 2, by ring⟩ h0
      rw [show q ^ 2 * r ^ 2 * a.val + p ^ 2 * (r ^ 2 * b.val + q ^ 2 * c.val) =
        q ^ 2 * r ^ 2 * a.val + p ^ 2 * r ^ 2 * b.val + p ^ 2 * q ^ 2 * c.val by ring]
      exact hd
  have hb := dvd_coord_of_sum_dvd ((hpq.symm.pow 2 2).mul_right (hqr.pow 2 2)) (z := b)
    (rest := r ^ 2 * a.val + p ^ 2 * c.val) <| by
      have hd := Nat.dvd_trans (a := q ^ 2) ⟨p ^ 2 * r ^ 2, by ring⟩ h0
      rw [show p ^ 2 * r ^ 2 * b.val + q ^ 2 * (r ^ 2 * a.val + p ^ 2 * c.val) =
        q ^ 2 * r ^ 2 * a.val + p ^ 2 * r ^ 2 * b.val + p ^ 2 * q ^ 2 * c.val by ring]
      exact hd
  have hc := dvd_coord_of_sum_dvd ((hpr.symm.pow 2 2).mul_right (hqr.symm.pow 2 2)) (z := c)
    (rest := q ^ 2 * a.val + p ^ 2 * b.val) <| by
      have hd := Nat.dvd_trans (a := r ^ 2) ⟨p ^ 2 * q ^ 2, by ring⟩ h0
      rw [show p ^ 2 * q ^ 2 * c.val + r ^ 2 * (q ^ 2 * a.val + p ^ 2 * b.val) =
        q ^ 2 * r ^ 2 * a.val + p ^ 2 * r ^ 2 * b.val + p ^ 2 * q ^ 2 * c.val by ring]
      exact hd
  simp [ha, hb, hc]

/-- Bijectivity of `ZMod.phiMap` for pairwise coprime `p, q, r`. -/
theorem phiMap_bijective {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Function.Bijective (phiMap p q r) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨phiMap_injective hpq hpr hqr, by simp only [Fintype.card_prod, ZMod.card]; ring⟩

/-- Product group isomorphism
`ZMod (p^2) × ZMod (q^2) × ZMod (r^2) ≃+ ZMod (p^2 * q^2 * r^2)` for pairwise coprime `p, q, r`. -/
def phiAddEquiv (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2) ≃+ ZMod (p ^ 2 * q ^ 2 * r ^ 2) :=
  AddEquiv.ofBijective (phiMap p q r) (phiMap_bijective hpq hpr hqr)

lemma phiAddEquiv_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    ⇑(phiAddEquiv p q r hpq hpr hqr) = phiMap p q r := rfl

@[simp, grind =] lemma phiAddEquiv_apply (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    (x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    phiAddEquiv p q r hpq hpr hqr x = phiMap p q r x := rfl

/-- Bijectivity of `ZMod.phiAddEquiv`. -/
lemma phiAddEquiv_bijective (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Function.Bijective (phiAddEquiv p q r hpq hpr hqr) :=
  (phiAddEquiv p q r hpq hpr hqr).bijective

end ProductIsomorphism

end ZMod

/-! ### 2. Finite group orthogonality, maximality, and spectra -/

namespace AddChar

section FiniteGroupDefs

variable {G : Type*} [AddCommGroup G]

/-- A finite set of characters `Γ` is orthogonal for `H₀ : Finset G` if distinct characters
satisfy `∑ x ∈ H₀, star (χ₁ x) * χ₂ x = 0`. -/
def IsFiniteGroupOrthogonal (H₀ : Finset G) (Γ : Finset (AddChar G ℂ)) : Prop :=
  (Γ : Set (AddChar G ℂ)).Pairwise fun χ₁ χ₂ ↦ ∑ x ∈ H₀, star (χ₁ x) * χ₂ x = 0

lemma isFiniteGroupOrthogonal_def (H₀ : Finset G) (Γ : Finset (AddChar G ℂ)) :
    IsFiniteGroupOrthogonal H₀ Γ =
      (Γ : Set (AddChar G ℂ)).Pairwise fun χ₁ χ₂ ↦ ∑ x ∈ H₀, star (χ₁ x) * χ₂ x = 0 := rfl

@[grind =] lemma isFiniteGroupOrthogonal_iff {H₀ : Finset G} {Γ : Finset (AddChar G ℂ)} :
    IsFiniteGroupOrthogonal H₀ Γ ↔
      ∀ χ₁ ∈ Γ, ∀ χ₂ ∈ Γ, χ₁ ≠ χ₂ → ∑ x ∈ H₀, star (χ₁ x) * χ₂ x = 0 := Iff.rfl

/-- Any subset of a finite-group orthogonal character set is orthogonal. -/
theorem IsFiniteGroupOrthogonal.mono {H₀ : Finset G} {Γ₁ Γ₂ : Finset (AddChar G ℂ)}
    (hsub : Γ₁ ⊆ Γ₂) (h : IsFiniteGroupOrthogonal H₀ Γ₂) : IsFiniteGroupOrthogonal H₀ Γ₁ :=
  fun _ h₁ _ h₂ hne ↦ h (hsub h₁) (hsub h₂) hne

/-- A finite set of characters `Γ` is maximal orthogonal for `H₀` if no strictly larger orthogonal
character set contains `Γ`. -/
def IsFiniteGroupMaximalOrthogonal (H₀ : Finset G) (Γ : Finset (AddChar G ℂ)) : Prop :=
  IsFiniteGroupOrthogonal H₀ Γ ∧
    ∀ Γ' : Finset (AddChar G ℂ), IsFiniteGroupOrthogonal H₀ Γ' → Γ ⊆ Γ' → Γ' = Γ

lemma isFiniteGroupMaximalOrthogonal_def (H₀ : Finset G) (Γ : Finset (AddChar G ℂ)) :
    IsFiniteGroupMaximalOrthogonal H₀ Γ = (IsFiniteGroupOrthogonal H₀ Γ ∧
      ∀ Γ' : Finset (AddChar G ℂ), IsFiniteGroupOrthogonal H₀ Γ' → Γ ⊆ Γ' → Γ' = Γ) := rfl

@[grind =] lemma isFiniteGroupMaximalOrthogonal_iff
    {H₀ : Finset G} {Γ : Finset (AddChar G ℂ)} :
    IsFiniteGroupMaximalOrthogonal H₀ Γ ↔ IsFiniteGroupOrthogonal H₀ Γ ∧
      ∀ Γ' : Finset (AddChar G ℂ), IsFiniteGroupOrthogonal H₀ Γ' → Γ ⊆ Γ' → Γ' = Γ := Iff.rfl

/-- Character-by-character criterion for `IsFiniteGroupMaximalOrthogonal`. -/
theorem isFiniteGroupMaximalOrthogonal_iff_exists_sum_ne_zero
    {H₀ : Finset G} {Γ : Finset (AddChar G ℂ)} :
    IsFiniteGroupMaximalOrthogonal H₀ Γ ↔ IsFiniteGroupOrthogonal H₀ Γ ∧
      ∀ χ : AddChar G ℂ, χ ∉ Γ → ∃ ψ ∈ Γ, ∑ x ∈ H₀, star (χ x) * ψ x ≠ 0 := by
  classical
  rw [isFiniteGroupMaximalOrthogonal_iff]
  refine and_congr_right fun horth ↦ ⟨fun h χ hχ ↦ ?_, fun h Γ' hΓ' hsub ↦ ?_⟩
  · by_contra hall; push Not at hall
    have hins : IsFiniteGroupOrthogonal H₀ (insert χ Γ) := by
      rintro ψ₁ hψ₁ ψ₂ hψ₂ hne
      rcases Finset.mem_insert.mp hψ₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hψ₂ with rfl | h2
      · exact absurd rfl hne
      · exact hall ψ₂ h2
      · simpa [star_sum, mul_comm] using congrArg star (hall ψ₁ h1)
      · exact horth h1 h2 hne
    exact hχ (h (insert χ Γ) hins (Finset.subset_insert χ Γ) ▸ Finset.mem_insert_self χ Γ)
  · refine Finset.Subset.antisymm (fun χ hχΓ' ↦ ?_) hsub
    by_contra hχΓ; obtain ⟨ψ, hψ, hne⟩ := h χ hχΓ
    exact hne (hΓ' hχΓ' (hsub hψ) fun heq ↦ hχΓ (heq ▸ hψ))

/-- `Γ` is a spectrum of `H₀ : Finset G` if it is orthogonal on `H₀` and its restrictions span
`H₀ → ℂ`. -/
def IsFiniteGroupSpectrum (H₀ : Finset G) (Γ : Finset (AddChar G ℂ)) : Prop :=
  IsFiniteGroupOrthogonal H₀ Γ ∧
    Submodule.span ℂ (Set.range fun χ : Γ ↦ fun x : H₀ ↦ χ.1 x.1) = ⊤

lemma isFiniteGroupSpectrum_def (H₀ : Finset G) (Γ : Finset (AddChar G ℂ)) :
    IsFiniteGroupSpectrum H₀ Γ = (IsFiniteGroupOrthogonal H₀ Γ ∧
      Submodule.span ℂ (Set.range fun χ : Γ ↦ fun x : H₀ ↦ χ.1 x.1) = ⊤) := rfl

@[grind =] lemma isFiniteGroupSpectrum_iff {H₀ : Finset G} {Γ : Finset (AddChar G ℂ)} :
    IsFiniteGroupSpectrum H₀ Γ ↔ IsFiniteGroupOrthogonal H₀ Γ ∧
      Submodule.span ℂ (Set.range fun χ : Γ ↦ fun x : H₀ ↦ χ.1 x.1) = ⊤ := Iff.rfl

lemma IsFiniteGroupSpectrum.isFiniteGroupOrthogonal {H₀ : Finset G} {Γ : Finset (AddChar G ℂ)}
    (h : IsFiniteGroupSpectrum H₀ Γ) : IsFiniteGroupOrthogonal H₀ Γ := h.1

end FiniteGroupDefs

section FiniteGroupSpectra

variable {G : Type*} [AddCommGroup G] [Finite G]

private def normalizedCharVec (H₀ : Finset G) (χ : AddChar G ℂ) : EuclideanSpace ℂ H₀ :=
  ((H₀.card : ℝ).sqrt : ℂ)⁻¹ • WithLp.toLp 2 (fun x : H₀ ↦ χ x.1)

private lemma star_mul_self_char (χ : AddChar G ℂ) (x : G) : star (χ x) * χ x = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply x,
    one_pow, Complex.ofReal_one]

private lemma orthonormal_normalizedCharVec {H₀ : Finset G} (hH₀ : H₀.Nonempty)
    {Γ : Finset (AddChar G ℂ)} (horth : IsFiniteGroupOrthogonal H₀ Γ) :
    Orthonormal ℂ (fun χ : Γ ↦ normalizedCharVec H₀ χ.1) := by
  have hpos : (0 : ℝ) < H₀.card := Nat.cast_pos.mpr hH₀.card_pos
  have hsq : ((H₀.card : ℝ).sqrt : ℂ) * ((H₀.card : ℝ).sqrt : ℂ) = (H₀.card : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
  rw [orthonormal_iff_ite]; intro χ₁ χ₂
  rw [normalizedCharVec, normalizedCharVec, inner_smul_left, inner_smul_right,
    PiLp.inner_apply, map_inv₀, Complex.conj_ofReal]
  have hsum : (∑ x : H₀, ⟪χ₁.1 x.1, χ₂.1 x.1⟫_ℂ) = if χ₁ = χ₂ then (H₀.card : ℂ) else 0 := by
    have heq : (∑ x : H₀, ⟪χ₁.1 x.1, χ₂.1 x.1⟫_ℂ) = ∑ x ∈ H₀, star (χ₁.1 x) * χ₂.1 x := by
      simp_rw [RCLike.inner_apply]; rw [← Finset.sum_coe_sort H₀ (fun x ↦ star (χ₁.1 x) * χ₂.1 x)]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [heq]; by_cases h : χ₁ = χ₂
    · subst h; rw [Finset.sum_congr rfl fun x _ ↦ (star_mul_self_char χ₁.1 x : _ = (1 : ℂ))]; simp
    · simp only [h, ↓reduceIte]; exact horth χ₁.2 χ₂.2 (fun hv ↦ h (Subtype.ext hv))
  rw [hsum]; by_cases h : χ₁ = χ₂
  · subst h; simp only [↓reduceIte]
    rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hH₀.card_pos.ne')]
  · simp [h]

private lemma linearIndependent_charVec {H₀ : Finset G} (hH₀ : H₀.Nonempty)
    {Γ : Finset (AddChar G ℂ)} (horth : IsFiniteGroupOrthogonal H₀ Γ) :
    LinearIndependent ℂ (fun χ : Γ ↦ fun x : H₀ ↦ χ.1 x.1) := by
  have hon := (orthonormal_normalizedCharVec hH₀ horth).linearIndependent
  have hc0 : ((H₀.card : ℝ).sqrt : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hH₀.card_pos)).ne')
  let e : EuclideanSpace ℂ H₀ ≃ₗ[ℂ] (H₀ → ℂ) := WithLp.linearEquiv 2 ℂ (H₀ → ℂ)
  have h1 := (e.toLinearMap.linearIndependent_iff e.ker).mpr hon
  change LinearIndependent ℂ (fun χ : Γ ↦ ((H₀.card : ℝ).sqrt : ℂ)⁻¹ • (fun x : H₀ ↦ χ.1 x.1)) at h1
  rw [Fintype.linearIndependent_iff] at h1 ⊢; intro g hg χ
  have hg' : ∑ i : Γ, (g i * (((H₀.card : ℝ).sqrt : ℂ)⁻¹)⁻¹) •
      (((H₀.card : ℝ).sqrt : ℂ)⁻¹ • (fun x : H₀ ↦ i.1 x.1)) = 0 := by
    convert hg using 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  exact (mul_eq_zero.mp (h1 _ hg' χ)).resolve_right (inv_ne_zero hc0)

/-- For nonempty `H₀`, `Γ` is a spectrum of `H₀` iff `Γ` is orthogonal for `H₀` and
`Γ.card = H₀.card`. -/
theorem isFiniteGroupSpectrum_iff_card_eq {H₀ : Finset G} (hH₀ : H₀.Nonempty)
    {Γ : Finset (AddChar G ℂ)} :
    IsFiniteGroupSpectrum H₀ Γ ↔ IsFiniteGroupOrthogonal H₀ Γ ∧ Γ.card = H₀.card := by
  rw [isFiniteGroupSpectrum_iff]; refine and_congr_right fun horth ↦ ?_
  have hli := linearIndependent_charVec hH₀ horth
  have hfin : Module.finrank ℂ (H₀ → ℂ) = H₀.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  constructor
  · intro hsp; simpa [hfin] using (Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)).symm
  · intro hcard
    have : Nonempty Γ := Finset.Nonempty.to_subtype (Finset.card_pos.mp (hcard ▸ hH₀.card_pos))
    have hfc : Fintype.card Γ = Module.finrank ℂ (H₀ → ℂ) := by rw [hfin, Fintype.card_coe, hcard]
    rw [← coe_basisOfLinearIndependentOfCardEqFinrank hli hfc]
    exact (basisOfLinearIndependentOfCardEqFinrank hli hfc).span_eq

lemma IsFiniteGroupSpectrum.card_eq {H₀ : Finset G} (hH₀ : H₀.Nonempty)
    {Γ : Finset (AddChar G ℂ)} (h : IsFiniteGroupSpectrum H₀ Γ) : Γ.card = H₀.card :=
  ((isFiniteGroupSpectrum_iff_card_eq hH₀).mp h).2

/-- Every spectrum of a nonempty finite set `H₀` is a maximal orthogonal character set. -/
theorem IsFiniteGroupSpectrum.isFiniteGroupMaximalOrthogonal {H₀ : Finset G} (hH₀ : H₀.Nonempty)
    {Γ : Finset (AddChar G ℂ)} (h : IsFiniteGroupSpectrum H₀ Γ) :
    IsFiniteGroupMaximalOrthogonal H₀ Γ := by
  rw [isFiniteGroupMaximalOrthogonal_iff]
  refine ⟨h.1, fun Γ' hΓ' hsub ↦ (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  have hle := (linearIndependent_charVec hH₀ hΓ').fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hle
  rwa [h.card_eq hH₀]

/-- Finite-group Parseval identity for a spectrum `Γ` of a nonempty `H₀ : Finset G`. -/
theorem IsFiniteGroupSpectrum.sum_norm_sum_star_mul_sq_eq {H₀ : Finset G} (hH₀ : H₀.Nonempty)
    {Γ : Finset (AddChar G ℂ)} (h : IsFiniteGroupSpectrum H₀ Γ) (f : G → ℂ) :
    ∑ χ ∈ Γ, ‖∑ x ∈ H₀, star (χ x) * f x‖ ^ 2 = (H₀.card : ℝ) * ∑ x ∈ H₀, ‖f x‖ ^ 2 := by
  have hon := orthonormal_normalizedCharVec hH₀ h.1
  have hfc : Fintype.card Γ = Module.finrank ℂ (EuclideanSpace ℂ H₀) := by
    rw [finrank_euclideanSpace, Fintype.card_coe, Fintype.card_coe, h.card_eq hH₀]
  have : Nonempty Γ :=
    Finset.Nonempty.to_subtype (Finset.card_pos.mp ((h.card_eq hH₀) ▸ hH₀.card_pos))
  let b : OrthonormalBasis Γ ℂ (EuclideanSpace ℂ H₀) :=
    (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent hfc).toOrthonormalBasis
      (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank])
  let v : EuclideanSpace ℂ H₀ := WithLp.toLp 2 (fun x : H₀ ↦ f x.1)
  have hpar := b.sum_sq_norm_inner_right v
  have hpos : (0 : ℝ) < H₀.card := Nat.cast_pos.mpr hH₀.card_pos
  have hlhs : ∑ χ : Γ, ‖⟪b χ, v⟫_ℂ‖ ^ 2 =
      (H₀.card : ℝ)⁻¹ * ∑ χ ∈ Γ, ‖∑ x ∈ H₀, star (χ x) * f x‖ ^ 2 := by
    rw [Finset.mul_sum,
      ← Finset.sum_coe_sort Γ (fun χ ↦ (H₀.card : ℝ)⁻¹ * ‖∑ x ∈ H₀, star (χ x) * f x‖ ^ 2)]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hbχ : b χ = normalizedCharVec H₀ χ.1 := by simp [b, Module.Basis.coe_toOrthonormalBasis]
    rw [hbχ, normalizedCharVec, inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, mul_pow,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, PiLp.inner_apply]
    congr 1; apply congrArg (‖·‖ ^ 2)
    rw [← Finset.sum_coe_sort H₀ (fun x ↦ star (χ.1 x) * f x)]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [v, RCLike.inner_apply, mul_comm]
  have hrhs : ‖v‖ ^ 2 = ∑ x ∈ H₀, ‖f x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_coe_sort H₀ (fun x ↦ ‖f x‖ ^ 2)]
  rw [hlhs, hrhs] at hpar
  have := congrArg ((H₀.card : ℝ) * ·) hpar
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this

end FiniteGroupSpectra

section DualTransport

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]

/-- Dual additive equivalence `AddChar G₁ ℂ ≃+ AddChar G₂ ℂ` induced by `e : G₁ ≃+ G₂`. -/
def dualAddEquiv (e : G₁ ≃+ G₂) : AddChar G₁ ℂ ≃+ AddChar G₂ ℂ where
  toFun χ := χ.compAddMonoidHom e.symm.toAddMonoidHom
  invFun ψ := ψ.compAddMonoidHom e.toAddMonoidHom
  left_inv χ := by ext x; simp
  right_inv ψ := by ext y; simp
  map_add' χ₁ χ₂ := by ext y; simp

lemma dualAddEquiv_def (e : G₁ ≃+ G₂) :
    ⇑(dualAddEquiv e) = fun χ : AddChar G₁ ℂ ↦ χ.compAddMonoidHom e.symm.toAddMonoidHom := rfl

@[simp, grind =] lemma dualAddEquiv_apply (e : G₁ ≃+ G₂) (χ : AddChar G₁ ℂ) (y : G₂) :
    dualAddEquiv e χ y = χ (e.symm y) := rfl

@[simp, grind =] lemma dualAddEquiv_symm_apply (e : G₁ ≃+ G₂) (ψ : AddChar G₂ ℂ) (x : G₁) :
    (dualAddEquiv e).symm ψ x = ψ (e x) := rfl

private lemma sum_map_dualAddEquiv (e : G₁ ≃+ G₂) (H₀ : Finset G₁) (χ₁ χ₂ : AddChar G₁ ℂ) :
    ∑ y ∈ H₀.map e.toEquiv.toEmbedding, star (dualAddEquiv e χ₁ y) * dualAddEquiv e χ₂ y =
      ∑ x ∈ H₀, star (χ₁ x) * χ₂ x := by
  rw [Finset.sum_map]; exact Finset.sum_congr rfl fun x _ ↦ by simp

/-- Transport invariance of `IsFiniteGroupOrthogonal` along an additive group equivalence. -/
theorem isFiniteGroupOrthogonal_map_iff (e : G₁ ≃+ G₂)
    (H₀ : Finset G₁) (Γ : Finset (AddChar G₁ ℂ)) :
    IsFiniteGroupOrthogonal (H₀.map e.toEquiv.toEmbedding)
        (Γ.map (dualAddEquiv e).toEquiv.toEmbedding) ↔ IsFiniteGroupOrthogonal H₀ Γ := by
  rw [isFiniteGroupOrthogonal_iff, isFiniteGroupOrthogonal_iff]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro h χ₁ h₁ χ₂ h₂ hne; rw [← sum_map_dualAddEquiv e H₀ χ₁ χ₂]
    exact h _ ⟨χ₁, h₁, rfl⟩ _ ⟨χ₂, h₂, rfl⟩ (fun heq ↦ hne ((dualAddEquiv e).injective heq))
  · rintro h _ ⟨χ₁, h₁, rfl⟩ _ ⟨χ₂, h₂, rfl⟩ hne
    change ∑ y ∈ H₀.map e.toEquiv.toEmbedding,
      star (dualAddEquiv e χ₁ y) * dualAddEquiv e χ₂ y = 0
    rw [sum_map_dualAddEquiv]; exact h χ₁ h₁ χ₂ h₂ (fun heq ↦ hne (congrArg (dualAddEquiv e) heq))

/-- Transport invariance of `IsFiniteGroupMaximalOrthogonal` along an additive equivalence. -/
theorem isFiniteGroupMaximalOrthogonal_map_iff (e : G₁ ≃+ G₂)
    (H₀ : Finset G₁) (Γ : Finset (AddChar G₁ ℂ)) :
    IsFiniteGroupMaximalOrthogonal (H₀.map e.toEquiv.toEmbedding)
        (Γ.map (dualAddEquiv e).toEquiv.toEmbedding) ↔ IsFiniteGroupMaximalOrthogonal H₀ Γ := by
  rw [isFiniteGroupMaximalOrthogonal_iff_exists_sum_ne_zero,
    isFiniteGroupMaximalOrthogonal_iff_exists_sum_ne_zero, isFiniteGroupOrthogonal_map_iff]
  refine and_congr_right fun _ ↦ ⟨fun h χ hχ ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · obtain ⟨ψ, hψ, hne⟩ := h (dualAddEquiv e χ) (by simp [hχ])
    obtain ⟨χ', hχ', rfl⟩ := Finset.mem_map.mp hψ
    refine ⟨χ', hχ', ?_⟩; rwa [← sum_map_dualAddEquiv e H₀ χ χ']
  · have hmem : (dualAddEquiv e).symm ψ ∉ Γ := fun hm ↦
      hψ (Finset.mem_map.mpr ⟨(dualAddEquiv e).symm ψ, hm, by simp⟩)
    obtain ⟨χ, hχ, hne⟩ := h ((dualAddEquiv e).symm ψ) hmem
    refine ⟨dualAddEquiv e χ, Finset.mem_map.mpr ⟨χ, hχ, rfl⟩, ?_⟩
    have hsum := sum_map_dualAddEquiv e H₀ ((dualAddEquiv e).symm ψ) χ
    simp only [AddEquiv.apply_symm_apply] at hsum
    change ∑ y ∈ H₀.map e.toEquiv.toEmbedding, star (ψ y) * dualAddEquiv e χ y ≠ 0
    rwa [hsum]

/-- Transport invariance of `IsFiniteGroupSpectrum` along an additive equivalence of finite
abelian groups. -/
theorem isFiniteGroupSpectrum_map_iff [Finite G₁] [Finite G₂] (e : G₁ ≃+ G₂)
    (H₀ : Finset G₁) (Γ : Finset (AddChar G₁ ℂ)) :
    IsFiniteGroupSpectrum (H₀.map e.toEquiv.toEmbedding)
        (Γ.map (dualAddEquiv e).toEquiv.toEmbedding) ↔ IsFiniteGroupSpectrum H₀ Γ := by
  rcases H₀.eq_empty_or_nonempty with rfl | hH₀
  · simp only [Finset.map_empty, isFiniteGroupSpectrum_iff]
    refine and_congr (by simp [isFiniteGroupOrthogonal_iff]) ?_
    constructor <;> intro _ <;> rw [Submodule.eq_top_iff'] <;> intro x <;>
      exact Subsingleton.elim x 0 ▸ Submodule.zero_mem _
  · have hH₀' : (H₀.map e.toEquiv.toEmbedding).Nonempty :=
      ⟨e hH₀.choose, Finset.mem_map.mpr ⟨_, hH₀.choose_spec, rfl⟩⟩
    rw [isFiniteGroupSpectrum_iff_card_eq hH₀', isFiniteGroupSpectrum_iff_card_eq hH₀,
      isFiniteGroupOrthogonal_map_iff, Finset.card_map, Finset.card_map]

end DualTransport

end AddChar

namespace ZMod

/-! ### 3. Discrete cube `H₀`, spectrum `Γ₀`, and maximal incomplete `Λ₀` -/

section DiscreteCube

/-- Product character homomorphism sending `(u, v, w)` to
`(a, b, c) ↦ stdAddChar (a * u) * stdAddChar (b * v) * stdAddChar (c * w)`. -/
def prodStdAddCharMap (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) →+
      AddChar (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) ℂ where
  toFun u :=
    { toFun := fun x ↦ stdAddChar (x.1 * u.1) * stdAddChar (x.2.1 * u.2.1) *
        stdAddChar (x.2.2 * u.2.2)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, add_mul, AddChar.map_add_eq_mul]; ring }
  map_zero' := by ext x; simp
  map_add' u₁ u₂ := by
    ext x; simp only [AddChar.add_apply, AddChar.coe_mk, Prod.fst_add, Prod.snd_add, mul_add,
      AddChar.map_add_eq_mul]; ring

lemma prodStdAddCharMap_bijective (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Function.Bijective (prodStdAddCharMap p q r) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨u₁, v₁, w₁⟩ ⟨u₂, v₂, w₂⟩ h ↦ ?_, by simp [AddChar.card_eq]⟩
  have h1 : stdAddChar u₁ = stdAddChar u₂ := by
    simpa [prodStdAddCharMap] using DFunLike.congr_fun h (1, 0, 0)
  have h2 : stdAddChar v₁ = stdAddChar v₂ := by
    simpa [prodStdAddCharMap] using DFunLike.congr_fun h (0, 1, 0)
  have h3 : stdAddChar w₁ = stdAddChar w₂ := by
    simpa [prodStdAddCharMap] using DFunLike.congr_fun h (0, 0, 1)
  exact Prod.ext (injective_stdAddChar h1)
    (Prod.ext (injective_stdAddChar h2) (injective_stdAddChar h3))

/-- Canonical self-duality isomorphism on `ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`. -/
def prodStdAddCharEquiv (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) ≃+
      AddChar (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) ℂ :=
  AddEquiv.ofBijective (prodStdAddCharMap p q r) (prodStdAddCharMap_bijective p q r)

lemma prodStdAddCharEquiv_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    ⇑(prodStdAddCharEquiv p q r) = prodStdAddCharMap p q r := rfl

@[simp, grind =] lemma prodStdAddCharEquiv_apply (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (u x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    prodStdAddCharEquiv p q r u x =
      stdAddChar (x.1 * u.1) * stdAddChar (x.2.1 * u.2.1) * stdAddChar (x.2.2 * u.2.2) := rfl

private lemma natCast_injOn_range_sq (p : ℕ) :
    Set.InjOn (Nat.cast : ℕ → ZMod (p ^ 2)) (Finset.range p) := fun a ha b hb hab ↦ by
  have hle : p ≤ p ^ 2 := by nlinarith
  simpa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp ha).trans_le hle),
    ZMod.val_natCast_of_lt ((Finset.mem_range.mp hb).trans_le hle)] using congrArg ZMod.val hab

/-- Discrete cube `H₀ = {(a, b, c) : 0 ≤ a < p, 0 ≤ b < q, 0 ≤ c < r}` in
`ZMod (p^2) × ZMod (q^2) × ZMod (r^2)`. -/
def discreteCubeH0 (p q r : ℕ) : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :=
  ((Finset.range p).image (Nat.cast : ℕ → ZMod (p ^ 2))) ×ˢ
    ((Finset.range q).image (Nat.cast : ℕ → ZMod (q ^ 2))) ×ˢ
    ((Finset.range r).image (Nat.cast : ℕ → ZMod (r ^ 2)))

lemma discreteCubeH0_def (p q r : ℕ) :
    discreteCubeH0 p q r = ((Finset.range p).image (Nat.cast : ℕ → ZMod (p ^ 2))) ×ˢ
      ((Finset.range q).image (Nat.cast : ℕ → ZMod (q ^ 2))) ×ˢ
      ((Finset.range r).image (Nat.cast : ℕ → ZMod (r ^ 2))) := rfl

@[simp, grind =] lemma mem_discreteCubeH0_iff {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)} :
    x ∈ discreteCubeH0 p q r ↔ x.1.val < p ∧ x.2.1.val < q ∧ x.2.2.val < r := by
  have hmem : ∀ (m : ℕ) [NeZero m] (z : ZMod (m ^ 2)),
      z ∈ (Finset.range m).image (Nat.cast : ℕ → ZMod (m ^ 2)) ↔ z.val < m := fun m _ z ↦ by
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨a, ha, haz⟩ ↦ by
        rw [← haz, ZMod.val_natCast_of_lt (ha.trans_le (by nlinarith))]; exact ha,
      fun hz ↦ ⟨z.val, hz, ZMod.natCast_zmod_val z⟩⟩
  simp [discreteCubeH0_def, hmem]

@[simp] theorem card_discreteCubeH0 (p q r : ℕ) : (discreteCubeH0 p q r).card = p * q * r := by
  rw [discreteCubeH0_def, Finset.card_product, Finset.card_product,
    Finset.card_image_of_injOn (natCast_injOn_range_sq p),
    Finset.card_image_of_injOn (natCast_injOn_range_sq q),
    Finset.card_image_of_injOn (natCast_injOn_range_sq r),
    Finset.card_range, Finset.card_range, Finset.card_range, mul_assoc]

/-- `discreteCubeH0 p q r` is nonempty when `p, q, r ≠ 0`. -/
theorem nonempty_discreteCubeH0 {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] :
    (discreteCubeH0 p q r).Nonempty := ⟨0, mem_discreteCubeH0_iff.mpr (by simp [NeZero.pos])⟩

private lemma sum_range_stdAddChar_eq_zero_iff (p : ℕ) [NeZero p] (u : ZMod (p ^ 2)) :
    (∑ a ∈ Finset.range p, stdAddChar ((a : ZMod (p ^ 2)) * u)) = 0 ↔ p ∣ u.val ∧ u ≠ 0 := by
  have hpow : (fun a : ℕ ↦ stdAddChar ((a : ZMod (p ^ 2)) * u)) =
      fun a : ℕ ↦ (stdAddChar u) ^ a := funext fun a ↦ by
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [hpow]; by_cases hu : u = 0
  · subst hu; simp [NeZero.ne p]
  · have hzeta : stdAddChar u ≠ 1 := fun h1 ↦ hu
      (injective_stdAddChar (h1.trans (stdAddChar (N := p ^ 2)).map_zero_eq_one.symm))
    have hmul := mul_neg_geom_sum (stdAddChar u) p
    have hp_char : (stdAddChar u) ^ p = stdAddChar ((p : ZMod (p ^ 2)) * u) := by
      rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    have hpu_iff : (p : ZMod (p ^ 2)) * u = 0 ↔ p ∣ u.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      exact ⟨fun h ↦ (Nat.mul_dvd_mul_iff_left (NeZero.pos p)).mp
          ((_root_.dvd_of_eq (sq p).symm).trans h),
        fun h ↦ (_root_.dvd_of_eq (sq p)).trans (mul_dvd_mul_left p h)⟩
    constructor
    · intro hsum; rw [hsum, mul_zero, eq_comm, sub_eq_zero, hp_char] at hmul
      exact ⟨hpu_iff.mp (injective_stdAddChar
        (hmul.symm.trans (stdAddChar (N := p ^ 2)).map_zero_eq_one.symm)), hu⟩
    · rintro ⟨hdvd, _⟩
      rw [hp_char, hpu_iff.mpr hdvd, AddChar.map_zero_eq_one, sub_self, mul_eq_zero] at hmul
      exact hmul.resolve_left (sub_ne_zero.mpr hzeta.symm)

/-- Zero set of `∑ x ∈ discreteCubeH0 p q r, prodStdAddCharEquiv p q r (u, v, w) x`. -/
theorem sum_discreteCubeH0_prodStdAddCharEquiv_eq_zero_iff (p q r : ℕ)
    [NeZero p] [NeZero q] [NeZero r] (u : ZMod (p ^ 2)) (v : ZMod (q ^ 2)) (w : ZMod (r ^ 2)) :
    (∑ x ∈ discreteCubeH0 p q r, prodStdAddCharEquiv p q r (u, v, w) x) = 0 ↔
      (p ∣ u.val ∧ u ≠ 0) ∨ (q ∣ v.val ∧ v ≠ 0) ∨ (r ∣ w.val ∧ w ≠ 0) := by
  rw [discreteCubeH0_def, Finset.sum_product, Finset.sum_image (natCast_injOn_range_sq p)]
  have hinner : ∀ a ∈ Finset.range p,
      (∑ y ∈ ((Finset.range q).image (Nat.cast : ℕ → ZMod (q ^ 2))) ×ˢ
          ((Finset.range r).image (Nat.cast : ℕ → ZMod (r ^ 2))),
        prodStdAddCharEquiv p q r (u, v, w) ((a : ZMod (p ^ 2)), y)) =
        stdAddChar ((a : ZMod (p ^ 2)) * u) *
          ((∑ b ∈ Finset.range q, stdAddChar ((b : ZMod (q ^ 2)) * v)) *
            (∑ c ∈ Finset.range r, stdAddChar ((c : ZMod (r ^ 2)) * w))) := fun a _ ↦ by
    rw [Finset.sum_product, Finset.sum_image (natCast_injOn_range_sq q)]
    simp_rw [Finset.sum_image (natCast_injOn_range_sq r), prodStdAddCharEquiv_apply, mul_assoc,
      ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, mul_eq_zero, mul_eq_zero,
    sum_range_stdAddChar_eq_zero_iff, sum_range_stdAddChar_eq_zero_iff,
    sum_range_stdAddChar_eq_zero_iff]

private lemma prodStdAddCharEquiv_ortho_iff {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (x y : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    (∑ h ∈ discreteCubeH0 p q r,
        star (prodStdAddCharEquiv p q r x h) * prodStdAddCharEquiv p q r y h) = 0 ↔
      (p ∣ (y.1 - x.1).val ∧ y.1 ≠ x.1) ∨ (q ∣ (y.2.1 - x.2.1).val ∧ y.2.1 ≠ x.2.1) ∨
        (r ∣ (y.2.2 - x.2.2).val ∧ y.2.2 ≠ x.2.2) := by
  have heq : (∑ h ∈ discreteCubeH0 p q r,
      star (prodStdAddCharEquiv p q r x h) * prodStdAddCharEquiv p q r y h) =
      ∑ h ∈ discreteCubeH0 p q r,
        prodStdAddCharEquiv p q r (y.1 - x.1, y.2.1 - x.2.1, y.2.2 - x.2.2) h :=
    Finset.sum_congr rfl fun h _ ↦ by
      have hs : prodStdAddCharEquiv p q r (y.1 - x.1, y.2.1 - x.2.1, y.2.2 - x.2.2) h =
          (prodStdAddCharEquiv p q r y - prodStdAddCharEquiv p q r x) h := by rw [← map_sub]; rfl
      rw [hs, AddChar.sub_apply, RCLike.star_def, ← AddChar.inv_apply_eq_conj,
        ← AddChar.map_neg_eq_inv, mul_comm]
  rw [heq, sum_discreteCubeH0_prodStdAddCharEquiv_eq_zero_iff]; simp only [sub_ne_zero]

private lemma dvd_val_iff_mul_eq_zero {m : ℕ} [NeZero m] (x : ZMod (m ^ 2)) :
    m ∣ x.val ↔ (m : ZMod (m ^ 2)) * x = 0 := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact ⟨fun h ↦ (_root_.dvd_of_eq (sq m)).trans (mul_dvd_mul_left m h),
    fun h ↦ (Nat.mul_dvd_mul_iff_left (NeZero.pos m)).mp ((_root_.dvd_of_eq (sq m).symm).trans h)⟩

private lemma cast_ne_zero_of_two_le {m : ℕ} (hm : 2 ≤ m) : (m : ZMod (m ^ 2)) ≠ 0 := fun h0 ↦ by
  rw [ZMod.natCast_eq_zero_iff] at h0; have := Nat.le_of_dvd (by omega) h0; nlinarith

private lemma dvd_val_sub {m : ℕ} [NeZero m] {a b : ZMod (m ^ 2)}
    (ha : m ∣ a.val) (hb : m ∣ b.val) : m ∣ (a - b).val := by
  rw [dvd_val_iff_mul_eq_zero] at ha hb ⊢; rw [mul_sub, ha, hb, sub_self]

private lemma dvd_val_add {m : ℕ} [NeZero m] {a b : ZMod (m ^ 2)}
    (ha : m ∣ a.val) (hb : m ∣ b.val) : m ∣ (a + b).val := by
  rw [dvd_val_iff_mul_eq_zero] at ha hb ⊢; rw [mul_add, ha, hb, add_zero]

private lemma not_dvd_val_sub_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) {a : ZMod (m ^ 2)}
    (ha : m ∣ a.val) : ¬ (m ∣ (a - 1).val) := by
  rw [dvd_val_iff_mul_eq_zero] at ha ⊢; intro hsub
  rw [mul_sub, ha, zero_sub, mul_one, neg_eq_zero] at hsub; exact cast_ne_zero_of_two_le hm hsub

private lemma not_dvd_val_one_sub {m : ℕ} [NeZero m] (hm : 2 ≤ m) {a : ZMod (m ^ 2)}
    (ha : m ∣ a.val) : ¬ (m ∣ (1 - a).val) := by
  rw [dvd_val_iff_mul_eq_zero] at ha ⊢; intro hsub
  rw [mul_sub, ha, sub_zero, mul_one] at hsub; exact cast_ne_zero_of_two_le hm hsub

private lemma mul_set_card {m : ℕ} [NeZero m] :
    (Finset.univ.filter fun u : ZMod (m ^ 2) ↦ m ∣ u.val).card = m := by
  have himg : (Finset.univ.filter fun u : ZMod (m ^ 2) ↦ m ∣ u.val) =
      (Finset.range m).image fun i : ℕ ↦ ((m * i : ℕ) : ZMod (m ^ 2)) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_, hi ▸ ZMod.natCast_zmod_val u⟩, fun ⟨i, hi, heq⟩ ↦ ?_⟩
    · have hlt : u.val < m * m := by rw [← sq]; exact ZMod.val_lt u
      rw [hi] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
    · have hlt : m * i < m ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hi (NeZero.pos m)
      rw [← heq, ZMod.val_natCast_of_lt hlt]; exact ⟨i, rfl⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : m * i < m ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi) (NeZero.pos m)
  have hj' : m * j < m ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) (NeZero.pos m)
  have hv := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hv
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) hv

/-- Canonical spectrum `Γ₀ = {(u, v, w) | p ∣ u.val ∧ q ∣ v.val ∧ r ∣ w.val}` of
`discreteCubeH0 p q r`. -/
def discreteSpectrumGamma0 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :=
  (Finset.univ.filter fun u : ZMod (p ^ 2) ↦ p ∣ u.val) ×ˢ
    (Finset.univ.filter fun v : ZMod (q ^ 2) ↦ q ∣ v.val) ×ˢ
    (Finset.univ.filter fun w : ZMod (r ^ 2) ↦ r ∣ w.val)

lemma discreteSpectrumGamma0_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    discreteSpectrumGamma0 p q r = (Finset.univ.filter fun u : ZMod (p ^ 2) ↦ p ∣ u.val) ×ˢ
      (Finset.univ.filter fun v : ZMod (q ^ 2) ↦ q ∣ v.val) ×ˢ
      (Finset.univ.filter fun w : ZMod (r ^ 2) ↦ r ∣ w.val) := rfl

@[simp, grind =] lemma mem_discreteSpectrumGamma0_iff {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)} :
    x ∈ discreteSpectrumGamma0 p q r ↔ p ∣ x.1.val ∧ q ∣ x.2.1.val ∧ r ∣ x.2.2.val := by
  simp [discreteSpectrumGamma0_def]

@[simp] theorem card_discreteSpectrumGamma0 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    (discreteSpectrumGamma0 p q r).card = p * q * r := by
  rw [discreteSpectrumGamma0_def, Finset.card_product, Finset.card_product,
    mul_set_card, mul_set_card, mul_set_card, mul_assoc]

/-- `discreteSpectrumGamma0 p q r` is a finite-group spectrum of `discreteCubeH0 p q r`. -/
theorem isFiniteGroupSpectrum_discreteSpectrumGamma0 (p q r : ℕ)
    [NeZero p] [NeZero q] [NeZero r] :
    AddChar.IsFiniteGroupSpectrum (discreteCubeH0 p q r)
      ((discreteSpectrumGamma0 p q r).map (prodStdAddCharEquiv p q r).toEquiv.toEmbedding) := by
  rw [AddChar.isFiniteGroupSpectrum_iff_card_eq nonempty_discreteCubeH0,
    Finset.card_map, card_discreteSpectrumGamma0, card_discreteCubeH0]
  refine ⟨?_, rfl⟩
  rw [AddChar.isFiniteGroupOrthogonal_iff]; rintro _ h1 _ h2 hne
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp h2
  have hne' : x₁ ≠ x₂ := fun heq ↦ hne (by simp [heq])
  rw [mem_discreteSpectrumGamma0_iff] at hx₁ hx₂
  change (∑ h ∈ discreteCubeH0 p q r,
    star (prodStdAddCharEquiv p q r x₁ h) * prodStdAddCharEquiv p q r x₂ h) = 0
  rw [prodStdAddCharEquiv_ortho_iff]
  by_cases hu : x₂.1 ≠ x₁.1
  · exact Or.inl ⟨dvd_val_sub hx₂.1 hx₁.1, hu⟩
  · by_cases hv : x₂.2.1 ≠ x₁.2.1
    · exact Or.inr (Or.inl ⟨dvd_val_sub hx₂.2.1 hx₁.2.1, hv⟩)
    · refine Or.inr (Or.inr ⟨dvd_val_sub hx₂.2.2 hx₁.2.2, fun hw ↦ hne' ?_⟩)
      push Not at hu hv; exact Prod.ext hu.symm (Prod.ext hv.symm hw.symm)

/-- Nonzero multiples of `m` in `ZMod (m^2)`. -/
def nonzeroMulSet (m : ℕ) [NeZero m] : Finset (ZMod (m ^ 2)) :=
  Finset.univ.filter fun u ↦ u ≠ 0 ∧ m ∣ u.val

@[simp] lemma mem_nonzeroMulSet_iff {m : ℕ} [NeZero m] {u : ZMod (m ^ 2)} :
    u ∈ nonzeroMulSet m ↔ u ≠ 0 ∧ m ∣ u.val := by simp [nonzeroMulSet]

private lemma card_nonzeroMulSet {m : ℕ} [NeZero m] : (nonzeroMulSet m).card = m - 1 := by
  have hsplit : nonzeroMulSet m = (Finset.univ.filter fun u : ZMod (m ^ 2) ↦ m ∣ u.val) \ {0} := by
    ext u; simp [nonzeroMulSet, and_comm]
  rw [hsplit, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (by simp)),
    Finset.card_singleton, mul_set_card]

private lemma nonempty_nonzeroMulSet {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (nonzeroMulSet m).Nonempty := by rw [← Finset.card_pos, card_nonzeroMulSet]; omega

/-- Thin orthogonal character set
`Λ₀ = {(0,0,0)} ∪ {(n, 1-k, 1)} ∪ {(1, k, 1-m)} ∪ {(1-n, 1, m)}`
with `n ∈ pℤ \ {0}`, `k ∈ qℤ \ {0}`, `m ∈ rℤ \ {0}`. -/
def discreteThinLambda0 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :=
  {(0, 0, 0)} ∪
    ((nonzeroMulSet p ×ˢ nonzeroMulSet q).image fun nk ↦ (nk.1, 1 - nk.2, 1)) ∪
    ((nonzeroMulSet q ×ˢ nonzeroMulSet r).image fun km ↦ (1, km.1, 1 - km.2)) ∪
    ((nonzeroMulSet p ×ˢ nonzeroMulSet r).image fun nm ↦ (1 - nm.1, 1, nm.2))

lemma discreteThinLambda0_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    discreteThinLambda0 p q r = {(0, 0, 0)} ∪
      ((nonzeroMulSet p ×ˢ nonzeroMulSet q).image fun nk ↦ (nk.1, 1 - nk.2, 1)) ∪
      ((nonzeroMulSet q ×ˢ nonzeroMulSet r).image fun km ↦ (1, km.1, 1 - km.2)) ∪
      ((nonzeroMulSet p ×ˢ nonzeroMulSet r).image fun nm ↦ (1 - nm.1, 1, nm.2)) := rfl

@[simp, grind =] lemma mem_discreteThinLambda0_iff {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)} :
    x ∈ discreteThinLambda0 p q r ↔
      x = (0, 0, 0) ∨
        (∃ n, n ≠ 0 ∧ p ∣ n.val ∧ ∃ k, k ≠ 0 ∧ q ∣ k.val ∧ x = (n, 1 - k, 1)) ∨
        (∃ k, k ≠ 0 ∧ q ∣ k.val ∧ ∃ m, m ≠ 0 ∧ r ∣ m.val ∧ x = (1, k, 1 - m)) ∨
        (∃ n, n ≠ 0 ∧ p ∣ n.val ∧ ∃ m, m ≠ 0 ∧ r ∣ m.val ∧ x = (1 - n, 1, m)) := by
  simp only [discreteThinLambda0_def, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_product, mem_nonzeroMulSet_iff, Prod.exists]
  constructor
  · rintro (((rfl | ⟨n, k, ⟨⟨hn0, hnd⟩, ⟨hk0, hkd⟩⟩, rfl⟩) |
        ⟨k, m, ⟨⟨hk0, hkd⟩, ⟨hm0, hmd⟩⟩, rfl⟩) | ⟨n, m, ⟨⟨hn0, hnd⟩, ⟨hm0, hmd⟩⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨n, hn0, hnd, k, hk0, hkd, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨k, hk0, hkd, m, hm0, hmd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n, hn0, hnd, m, hm0, hmd, rfl⟩))
  · rintro (rfl | ⟨n, hn0, hnd, k, hk0, hkd, rfl⟩ | ⟨k, hk0, hkd, m, hm0, hmd, rfl⟩ |
        ⟨n, hn0, hnd, m, hm0, hmd, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr ⟨n, k, ⟨⟨hn0, hnd⟩, ⟨hk0, hkd⟩⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨k, m, ⟨⟨hk0, hkd⟩, ⟨hm0, hmd⟩⟩, rfl⟩)
    · exact Or.inr ⟨n, m, ⟨⟨hn0, hnd⟩, ⟨hm0, hmd⟩⟩, rfl⟩

/-- `(0, 0, 0)` belongs to `discreteThinLambda0 p q r`. -/
theorem zero_mem_discreteThinLambda0 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    (0, 0, 0) ∈ discreteThinLambda0 p q r := by simp [mem_discreteThinLambda0_iff]

/-- When `3 ≤ p < q < r`, `discreteThinLambda0 p q r` has strictly fewer than `p * q * r`
elements. -/
theorem card_discreteThinLambda0_lt {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r) :
    (discreteThinLambda0 p q r).card < p * q * r := by
  let S₁ := (nonzeroMulSet p ×ˢ nonzeroMulSet q).image
    fun nk ↦ (nk.1, 1 - nk.2, (1 : ZMod (r ^ 2)))
  let S₂ := (nonzeroMulSet q ×ˢ nonzeroMulSet r).image
    fun km ↦ ((1 : ZMod (p ^ 2)), km.1, 1 - km.2)
  let S₃ := (nonzeroMulSet p ×ˢ nonzeroMulSet r).image
    fun nm ↦ (1 - nm.1, (1 : ZMod (q ^ 2)), nm.2)
  have h1 : (discreteThinLambda0 p q r).card ≤
      1 + (p - 1) * (q - 1) + (q - 1) * (r - 1) + (p - 1) * (r - 1) :=
    calc (discreteThinLambda0 p q r).card
        = ({(0, 0, 0)} ∪ S₁ ∪ S₂ ∪ S₃).card := rfl
      _ ≤ ({(0, 0, 0)} ∪ S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
      _ ≤ ({(0, 0, 0)} ∪ S₁).card + S₂.card + S₃.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ ({(0, 0, 0)} : Finset _).card + S₁.card + S₂.card + S₃.card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ 1 + (nonzeroMulSet p ×ˢ nonzeroMulSet q).card +
          (nonzeroMulSet q ×ˢ nonzeroMulSet r).card +
          (nonzeroMulSet p ×ˢ nonzeroMulSet r).card := by
          simp only [Finset.card_singleton]; gcongr <;> exact Finset.card_image_le
      _ = 1 + (p - 1) * (q - 1) + (q - 1) * (r - 1) + (p - 1) * (r - 1) := by
          simp [Finset.card_product, card_nonzeroMulSet]
  have h3qr : 3 * q * r ≤ p * q * r := by
    calc 3 * q * r = 3 * (q * r) := by ring
      _ ≤ p * (q * r) := Nat.mul_le_mul_right _ hp_odd
      _ = p * q * r := by ring
  have h2 : 1 + (p - 1) * (q - 1) + (q - 1) * (r - 1) + (p - 1) * (r - 1) < 3 * q * r := by
    zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ r by omega] at hp_odd hpq hqr ⊢
    nlinarith
  exact h1.trans_lt (h2.trans_le h3qr)

private lemma eq_zero_of_one_sub {m : ℕ} {a : ZMod m} (h : 1 - a = 1) : a = 0 := by
  have := congrArg (1 - ·) h
  simpa using this

private lemma ortho_pair_same_piece {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {a₁ a₂ : ZMod (m₁ ^ 2)} {b₁ b₂ : ZMod (m₂ ^ 2)}
    (ha₁ : m₁ ∣ a₁.val) (ha₂ : m₁ ∣ a₂.val) (hb₁ : m₂ ∣ b₁.val) (hb₂ : m₂ ∣ b₂.val)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) :
    (m₁ ∣ (a₂ - a₁).val ∧ a₂ ≠ a₁) ∨ (m₂ ∣ ((1 - b₂) - (1 - b₁)).val ∧ 1 - b₂ ≠ 1 - b₁) := by
  by_cases ha : a₂ ≠ a₁
  · exact Or.inl ⟨dvd_val_sub ha₂ ha₁, ha⟩
  · push Not at ha
    exact Or.inr ⟨by rw [show (1 - b₂) - (1 - b₁) = b₁ - b₂ by ring]; exact dvd_val_sub hb₁ hb₂,
      fun h1 ↦ hne (Prod.ext ha.symm (sub_right_inj.mp h1).symm)⟩

/-- `discreteThinLambda0 p q r` is orthogonal for `discreteCubeH0 p q r`. -/
theorem isFiniteGroupOrthogonal_discreteThinLambda0 {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] :
    AddChar.IsFiniteGroupOrthogonal (discreteCubeH0 p q r)
      ((discreteThinLambda0 p q r).map (prodStdAddCharEquiv p q r).toEquiv.toEmbedding) := by
  rw [AddChar.isFiniteGroupOrthogonal_iff]; rintro _ h1 _ h2 hne
  obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp h2
  have hne' : x₁ ≠ x₂ := fun heq ↦ hne (by simp [heq])
  change (∑ h ∈ discreteCubeH0 p q r,
    star (prodStdAddCharEquiv p q r x₁ h) * prodStdAddCharEquiv p q r x₂ h) = 0
  rw [prodStdAddCharEquiv_ortho_iff]
  rcases mem_discreteThinLambda0_iff.mp hx₁ with rfl | ⟨n₁, hn₁, hn₁d, k₁, hk₁, hk₁d, rfl⟩ |
      ⟨k₁, hk₁, hk₁d, m₁, hm₁, hm₁d, rfl⟩ | ⟨n₁, hn₁, hn₁d, m₁, hm₁, hm₁d, rfl⟩ <;>
    rcases mem_discreteThinLambda0_iff.mp hx₂ with rfl | ⟨n₂, hn₂, hn₂d, k₂, hk₂, hk₂d, rfl⟩ |
      ⟨k₂, hk₂, hk₂d, m₂, hm₂, hm₂d, rfl⟩ | ⟨n₂, hn₂, hn₂d, m₂, hm₂, hm₂d, rfl⟩
  · exact absurd rfl hne'
  · exact Or.inl ⟨by simpa using hn₂d, by simpa using hn₂⟩
  · exact Or.inr (Or.inl ⟨by simpa using hk₂d, by simpa using hk₂⟩)
  · exact Or.inr (Or.inr ⟨by simpa using hm₂d, by simpa using hm₂⟩)
  · exact Or.inl ⟨dvd_val_sub (by simp) hn₁d, Ne.symm hn₁⟩
  · rcases ortho_pair_same_piece hn₁d hn₂d hk₁d hk₂d
        (fun h ↦ hne' (by rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl)) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨?_, fun h0 ↦ hm₂ (eq_zero_of_one_sub h0)⟩)
    rw [show (1 - m₂) - 1 = 0 - m₂ by ring]; exact dvd_val_sub (by simp) hm₂d
  · refine Or.inr (Or.inl ⟨?_, fun h0 ↦ hk₁ (eq_zero_of_one_sub h0.symm)⟩)
    rw [show 1 - (1 - k₁) = k₁ - 0 by ring]; exact dvd_val_sub hk₁d (by simp)
  · exact Or.inr (Or.inl ⟨dvd_val_sub (by simp) hk₁d, Ne.symm hk₁⟩)
  · refine Or.inr (Or.inr ⟨?_, fun h0 ↦ hm₁ (eq_zero_of_one_sub h0.symm)⟩)
    rw [show 1 - (1 - m₁) = m₁ - 0 by ring]; exact dvd_val_sub hm₁d (by simp)
  · rcases ortho_pair_same_piece hk₁d hk₂d hm₁d hm₂d
        (fun h ↦ hne' (by rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl)) with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · refine Or.inl ⟨?_, fun h0 ↦ hn₂ (eq_zero_of_one_sub h0)⟩
    rw [show (1 - n₂) - 1 = 0 - n₂ by ring]; exact dvd_val_sub (by simp) hn₂d
  · exact Or.inr (Or.inr ⟨dvd_val_sub (by simp) hm₁d, Ne.symm hm₁⟩)
  · refine Or.inr (Or.inl ⟨?_, fun h0 ↦ hk₂ (eq_zero_of_one_sub h0)⟩)
    rw [show (1 - k₂) - 1 = 0 - k₂ by ring]; exact dvd_val_sub (by simp) hk₂d
  · refine Or.inl ⟨?_, fun h0 ↦ hn₁ (eq_zero_of_one_sub h0.symm)⟩
    rw [show 1 - (1 - n₁) = n₁ - 0 by ring]; exact dvd_val_sub hn₁d (by simp)
  · rcases ortho_pair_same_piece hm₁d hm₂d hn₁d hn₂d
        (fun h ↦ hne' (by rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl)) with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h

private lemma not_all_ortho_of_fst_mem_nonzeroMulSet {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    {u : ZMod (p ^ 2)} {v : ZMod (q ^ 2)} {w : ZMod (r ^ 2)}
    (hu0 : u ≠ 0) (hu_dvd : p ∣ u.val)
    (horth : ∀ x ∈ discreteThinLambda0 p q r,
      (p ∣ (u - x.1).val ∧ u ≠ x.1) ∨ (q ∣ (v - x.2.1).val ∧ v ≠ x.2.1) ∨
        (r ∣ (w - x.2.2).val ∧ w ≠ x.2.2)) : False := by
  obtain ⟨k₀, hk₀⟩ := nonempty_nonzeroMulSet hq; rw [mem_nonzeroMulSet_iff] at hk₀
  obtain ⟨m₀, hm₀⟩ := nonempty_nonzeroMulSet hr; rw [mem_nonzeroMulSet_iff] at hm₀
  by_cases hw1 : r ∣ (w - 1).val ∧ w ≠ 1
  · let m₁ : ZMod (r ^ 2) := 1 - w
    have hm₁0 : m₁ ≠ 0 := fun h0 ↦ hw1.2 (by rw [show w = 1 - m₁ by dsimp [m₁]; ring, h0, sub_zero])
    have hm₁d : r ∣ m₁.val := by
      rw [show m₁ = 0 - (w - 1) by dsimp [m₁]; ring]; exact dvd_val_sub (by simp) hw1.1
    have hw_eq : 1 - m₁ = w := by dsimp [m₁]; ring
    have hv_all : ∀ k, k ≠ 0 → q ∣ k.val → q ∣ (v - k).val ∧ v ≠ k := fun k hk0 hkd ↦ by
      rcases horth _ (mem_discreteThinLambda0_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨k, hk0, hkd, m₁, hm₁0, hm₁d, rfl⟩)))) with
          ⟨hp1, _⟩ | hq1 | ⟨_, hne⟩
      · exact absurd hp1 (not_dvd_val_sub_one hp hu_dvd)
      · exact hq1
      · exact absurd hw_eq.symm hne
    have hv_dvd : q ∣ v.val := by
      rw [show v = (v - k₀) + k₀ by ring]; exact dvd_val_add (hv_all k₀ hk₀.1 hk₀.2).1 hk₀.2
    have hv0 : v = 0 := by by_contra hne; exact (hv_all v hne hv_dvd).2 rfl
    rcases horth _ (mem_discreteThinLambda0_iff.mpr
        (Or.inr (Or.inr (Or.inr ⟨u, hu0, hu_dvd, m₁, hm₁0, hm₁d, rfl⟩)))) with
        ⟨hp1, _⟩ | ⟨hq1, _⟩ | ⟨hr1, _⟩
    · rw [show u - (1 - u) = (u + u) - 1 by ring] at hp1
      exact not_dvd_val_sub_one hp (dvd_val_add hu_dvd hu_dvd) hp1
    · rw [hv0, zero_sub, show (-1 : ZMod (q ^ 2)) = 0 - 1 by ring] at hq1
      exact not_dvd_val_sub_one hq (a := 0) (by simp) hq1
    · rw [← hw_eq, show (1 - m₁) - m₁ = 1 - (m₁ + m₁) by ring] at hr1
      exact not_dvd_val_one_sub hr (dvd_val_add hm₁d hm₁d) hr1
  · have hv_all : ∀ k, k ≠ 0 → q ∣ k.val → q ∣ (v - (1 - k)).val ∧ v ≠ 1 - k :=
        fun k hk0 hkd ↦ by
      rcases horth _ (mem_discreteThinLambda0_iff.mpr
          (Or.inr (Or.inl ⟨u, hu0, hu_dvd, k, hk0, hkd, rfl⟩))) with ⟨_, hne⟩ | hq1 | hr1
      · exact absurd rfl hne
      · exact hq1
      · exact absurd hr1 hw1
    have hv1_dvd : q ∣ (1 - v).val := by
      rw [show 1 - v = 0 - ((v - (1 - k₀)) - k₀) by ring]
      exact dvd_val_sub (by simp) (dvd_val_sub (hv_all k₀ hk₀.1 hk₀.2).1 hk₀.2)
    have hv1 : v = 1 := by
      by_contra hne
      exact (hv_all (1 - v) (fun h0 ↦ hne (sub_eq_zero.mp h0).symm) hv1_dvd).2 (by ring)
    have hw_all : ∀ m, m ≠ 0 → r ∣ m.val → r ∣ (w - (1 - m)).val ∧ w ≠ 1 - m :=
        fun m hm0 hmd ↦ by
      rcases horth _ (mem_discreteThinLambda0_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨k₀, hk₀.1, hk₀.2, m, hm0, hmd, rfl⟩)))) with
          ⟨hp1, _⟩ | ⟨hq1, _⟩ | hr1
      · exact absurd hp1 (not_dvd_val_sub_one hp hu_dvd)
      · rw [hv1] at hq1; exact absurd hq1 (not_dvd_val_one_sub hq hk₀.2)
      · exact hr1
    have hw1_dvd : r ∣ (1 - w).val := by
      rw [show 1 - w = 0 - ((w - (1 - m₀)) - m₀) by ring]
      exact dvd_val_sub (by simp) (dvd_val_sub (hw_all m₀ hm₀.1 hm₀.2).1 hm₀.2)
    have hw1' : w = 1 := by
      by_contra hne
      exact (hw_all (1 - w) (fun h0 ↦ hne (sub_eq_zero.mp h0).symm) hw1_dvd).2 (by ring)
    rcases horth _ (mem_discreteThinLambda0_iff.mpr
        (Or.inr (Or.inr (Or.inr ⟨u, hu0, hu_dvd, m₀, hm₀.1, hm₀.2, rfl⟩)))) with
        ⟨hp1, _⟩ | ⟨_, hne⟩ | ⟨hr1, _⟩
    · rw [show u - (1 - u) = (u + u) - 1 by ring] at hp1
      exact not_dvd_val_sub_one hp (dvd_val_add hu_dvd hu_dvd) hp1
    · exact hne hv1
    · rw [hw1'] at hr1; exact not_dvd_val_one_sub hr hm₀.2 hr1

private lemma cyc_mem_discreteThinLambda0 {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {u : ZMod (p ^ 2)} {v : ZMod (q ^ 2)} {w : ZMod (r ^ 2)}
    (h : (v, w, u) ∈ discreteThinLambda0 q r p) : (u, v, w) ∈ discreteThinLambda0 p q r := by
  rw [mem_discreteThinLambda0_iff] at h ⊢
  rcases h with heq | ⟨a, ha, had, b, hb, hbd, heq⟩ | ⟨a, ha, had, b, hb, hbd, heq⟩ |
      ⟨a, ha, had, b, hb, hbd, heq⟩ <;> simp only [Prod.mk.injEq] at heq <;>
    rcases heq with ⟨hv, hw, hu⟩ <;> rw [hu, hv, hw]
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, had, b, hb, hbd, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨b, hb, hbd, a, ha, had, rfl⟩))
  · exact Or.inr (Or.inl ⟨b, hb, hbd, a, ha, had, rfl⟩)

/-- For `2 ≤ p, q, r`, `discreteThinLambda0 p q r` is a maximal orthogonal character set for
`discreteCubeH0 p q r`. -/
theorem isFiniteGroupMaximalOrthogonal_discreteThinLambda0 {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r] (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    AddChar.IsFiniteGroupMaximalOrthogonal (discreteCubeH0 p q r)
      ((discreteThinLambda0 p q r).map (prodStdAddCharEquiv p q r).toEquiv.toEmbedding) := by
  rw [AddChar.isFiniteGroupMaximalOrthogonal_iff_exists_sum_ne_zero]
  refine ⟨isFiniteGroupOrthogonal_discreteThinLambda0, fun χ _ ↦ ?_⟩
  by_contra hall; push Not at hall
  let s := (prodStdAddCharEquiv p q r).symm χ
  have hs : prodStdAddCharEquiv p q r s = χ := (prodStdAddCharEquiv p q r).apply_symm_apply χ
  have horth : ∀ x ∈ discreteThinLambda0 p q r,
      (p ∣ (s.1 - x.1).val ∧ s.1 ≠ x.1) ∨ (q ∣ (s.2.1 - x.2.1).val ∧ s.2.1 ≠ x.2.1) ∨
        (r ∣ (s.2.2 - x.2.2).val ∧ s.2.2 ≠ x.2.2) := fun x hx ↦ by
    have hsum := congrArg star
      (hall (prodStdAddCharEquiv p q r x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
    rw [← hs, star_sum, star_zero] at hsum
    have hsum' : (∑ h ∈ discreteCubeH0 p q r,
        star (prodStdAddCharEquiv p q r x h) * prodStdAddCharEquiv p q r s h) = 0 := by
      rw [← hsum]; exact Finset.sum_congr rfl fun h _ ↦ by rw [star_mul, star_star]
    exact (prodStdAddCharEquiv_ortho_iff x s).mp hsum'
  rcases horth (0, 0, 0) (zero_mem_discreteThinLambda0 p q r) with
      ⟨hp0, hu0⟩ | ⟨hq0, hv0⟩ | ⟨hr0, hw0⟩
  · exact not_all_ortho_of_fst_mem_nonzeroMulSet hp hq hr (by simpa using hu0) (by simpa using hp0)
      horth
  · refine not_all_ortho_of_fst_mem_nonzeroMulSet hq hr hp (u := s.2.1) (v := s.2.2) (w := s.1)
      (by simpa using hv0) (by simpa using hq0) fun y hy ↦ ?_
    rcases horth _ (cyc_mem_discreteThinLambda0 hy) with h1 | h2 | h3
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
  · refine not_all_ortho_of_fst_mem_nonzeroMulSet hr hp hq (u := s.2.2) (v := s.1) (w := s.2.1)
      (by simpa using hw0) (by simpa using hr0) fun y hy ↦ ?_
    rcases horth _ (cyc_mem_discreteThinLambda0 (cyc_mem_discreteThinLambda0 hy)) with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · exact Or.inl h3

/-- Composite dual equivalence identifying `ZMod (p^2) × ZMod (q^2) × ZMod (r^2)` with the dual
of `ZMod (p^2 * q^2 * r^2)` via `phiAddEquiv` and `stdAddCharEquiv`. -/
def phiDualEquiv (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) ≃+ ZMod (p ^ 2 * q ^ 2 * r ^ 2) :=
  (prodStdAddCharEquiv p q r).trans
    ((AddChar.dualAddEquiv (phiAddEquiv p q r hpq hpr hqr)).trans
      (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2)).symm)

lemma phiDualEquiv_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    ⇑(phiDualEquiv p q r hpq hpr hqr) =
      (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2)).symm ∘
        AddChar.dualAddEquiv (phiAddEquiv p q r hpq hpr hqr) ∘
          prodStdAddCharEquiv p q r := rfl

@[simp] lemma phiDualEquiv_apply (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    (x : ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2)) :
    phiDualEquiv p q r hpq hpr hqr x =
      (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2)).symm
        (AddChar.dualAddEquiv (phiAddEquiv p q r hpq hpr hqr) (prodStdAddCharEquiv p q r x)) := rfl

private lemma map_stdAddCharEquiv_phiDualEquiv {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r)
    (S : Finset (ZMod (p ^ 2) × ZMod (q ^ 2) × ZMod (r ^ 2))) :
    (S.map (phiDualEquiv p q r hpq hpr hqr).toEquiv.toEmbedding).map
        (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2)).toEquiv.toEmbedding =
      (S.map (prodStdAddCharEquiv p q r).toEquiv.toEmbedding).map
        (AddChar.dualAddEquiv (phiAddEquiv p q r hpq hpr hqr)).toEquiv.toEmbedding := by
  have h1 : ∀ x, stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2) (phiDualEquiv p q r hpq hpr hqr x) =
      AddChar.dualAddEquiv (phiAddEquiv p q r hpq hpr hqr) (prodStdAddCharEquiv p q r x) :=
    fun x ↦ (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2)).apply_symm_apply _
  ext χ; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨x, hx, heq1⟩, heq2⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, by
      change AddChar.dualAddEquiv (phiAddEquiv p q r hpq hpr hqr) (prodStdAddCharEquiv p q r x) = χ
      rw [← heq2, ← heq1]; exact (h1 x).symm⟩,
    fun ⟨_, ⟨x, hx, heq1⟩, heq2⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, by
      change stdAddCharEquiv _ (phiDualEquiv p q r hpq hpr hqr x) = χ
      rw [← heq2, ← heq1]; exact h1 x⟩⟩

/-- Image of `discreteCubeH0 p q r` in `ZMod (p^2 * q^2 * r^2)` under `phiMap`. -/
def phiH0 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] : Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)) :=
  (discreteCubeH0 p q r).image (phiMap p q r)

lemma phiH0_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    phiH0 p q r = (discreteCubeH0 p q r).image (phiMap p q r) := rfl

lemma phiH0_eq_map (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    phiH0 p q r =
      (discreteCubeH0 p q r).map (phiAddEquiv p q r hpq hpr hqr).toEquiv.toEmbedding := by
  ext y; simp only [phiH0_def, Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]; rfl

/-- Cardinality of `phiH0 p q r` for pairwise coprime `p, q, r`. -/
theorem card_phiH0 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    (phiH0 p q r).card = p * q * r := by
  rw [phiH0_eq_map p q r hpq hpr hqr, Finset.card_map, card_discreteCubeH0]

/-- `phiH0 p q r` is nonempty when `p, q, r ≠ 0`. -/
theorem nonempty_phiH0 (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r] :
    (phiH0 p q r).Nonempty := nonempty_discreteCubeH0.image _

/-- Transported spectrum `Γ₀' ⊆ ZMod (p^2 * q^2 * r^2)` for `phiH0 p q r`. -/
def gamma0' (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)) :=
  (discreteSpectrumGamma0 p q r).map (phiDualEquiv p q r hpq hpr hqr).toEquiv.toEmbedding

lemma gamma0'_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    gamma0' p q r hpq hpr hqr =
      (discreteSpectrumGamma0 p q r).map (phiDualEquiv p q r hpq hpr hqr).toEquiv.toEmbedding := rfl

/-- `gamma0'` is a finite-group spectrum of `phiH0 p q r` in `ZMod (p^2 * q^2 * r^2)`. -/
theorem isFiniteGroupSpectrum_gamma0' (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    AddChar.IsFiniteGroupSpectrum (phiH0 p q r)
      ((gamma0' p q r hpq hpr hqr).map
        (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2)).toEquiv.toEmbedding) := by
  rw [phiH0_eq_map p q r hpq hpr hqr, gamma0'_def, map_stdAddCharEquiv_phiDualEquiv,
    AddChar.isFiniteGroupSpectrum_map_iff]
  exact isFiniteGroupSpectrum_discreteSpectrumGamma0 p q r

/-- Transported maximal incomplete orthogonal set `Λ₀' ⊆ ZMod (p^2 * q^2 * r^2)` for `phiH0`. -/
def lambda0' (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    Finset (ZMod (p ^ 2 * q ^ 2 * r ^ 2)) :=
  (discreteThinLambda0 p q r).map (phiDualEquiv p q r hpq hpr hqr).toEquiv.toEmbedding

lemma lambda0'_def (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    lambda0' p q r hpq hpr hqr =
      (discreteThinLambda0 p q r).map (phiDualEquiv p q r hpq hpr hqr).toEquiv.toEmbedding := rfl

/-- `0` belongs to `lambda0'`. -/
theorem zero_mem_lambda0' (p q r : ℕ) [NeZero p] [NeZero q] [NeZero r]
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    0 ∈ lambda0' p q r hpq hpr hqr := by
  rw [lambda0'_def, Finset.mem_map]; exact ⟨(0, 0, 0), zero_mem_discreteThinLambda0 p q r, by simp⟩

/-- When `3 ≤ p < q < r`, `lambda0'` has strictly smaller cardinality than `phiH0`, hence is
incomplete. -/
theorem card_lambda0'_lt {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r) :
    (lambda0' p q r hcop_pq hcop_pr hcop_qr).card < (phiH0 p q r).card := by
  rw [lambda0'_def, Finset.card_map, card_phiH0 p q r hcop_pq hcop_pr hcop_qr]
  exact card_discreteThinLambda0_lt hp_odd hpq hqr

/-- `lambda0'` is a maximal orthogonal character set for `phiH0` in `ZMod (p^2 * q^2 * r^2)`. -/
theorem isFiniteGroupMaximalOrthogonal_lambda0' {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r) :
    AddChar.IsFiniteGroupMaximalOrthogonal (phiH0 p q r)
      ((lambda0' p q r hcop_pq hcop_pr hcop_qr).map
        (stdAddCharEquiv (p ^ 2 * q ^ 2 * r ^ 2)).toEquiv.toEmbedding) := by
  rw [phiH0_eq_map p q r hcop_pq hcop_pr hcop_qr, lambda0'_def,
    map_stdAddCharEquiv_phiDualEquiv, AddChar.isFiniteGroupMaximalOrthogonal_map_iff]
  exact isFiniteGroupMaximalOrthogonal_discreteThinLambda0 hp hq hr

end DiscreteCube

/-! ### 4. Integer lift `phiH0IntSet` and Lemma `\label{few-zeros}` -/

section FewZeros

/-- Integer representatives
`{q^2 * r^2 * a + p^2 * r^2 * b + p^2 * q^2 * c | 0 ≤ a < p, 0 ≤ b < q, 0 ≤ c < r} ⊂ ℤ`
of `phiH0 p q r`. -/
def phiH0IntSet (p q r : ℕ) : Finset ℤ :=
  (Finset.range p ×ˢ Finset.range q ×ˢ Finset.range r).image fun abc ↦
    ((q ^ 2 * r ^ 2 * abc.1 + p ^ 2 * r ^ 2 * abc.2.1 + p ^ 2 * q ^ 2 * abc.2.2 : ℕ) : ℤ)

lemma phiH0IntSet_def (p q r : ℕ) :
    phiH0IntSet p q r = (Finset.range p ×ˢ Finset.range q ×ˢ Finset.range r).image fun abc ↦
      ((q ^ 2 * r ^ 2 * abc.1 + p ^ 2 * r ^ 2 * abc.2.1 + p ^ 2 * q ^ 2 * abc.2.2 : ℕ) : ℤ) :=
  rfl

@[simp, grind =] lemma mem_phiH0IntSet_iff {p q r : ℕ} {h : ℤ} :
    h ∈ phiH0IntSet p q r ↔ ∃ a < p, ∃ b < q, ∃ c < r,
      h = ((q ^ 2 * r ^ 2 * a + p ^ 2 * r ^ 2 * b + p ^ 2 * q ^ 2 * c : ℕ) : ℤ) := by
  simp only [phiH0IntSet_def, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨a, b, c, ⟨ha, hb, hc⟩, heq⟩ ↦ ⟨a, ha, b, hb, c, hc, heq.symm⟩,
    fun ⟨a, ha, b, hb, c, hc, heq⟩ ↦ ⟨a, b, c, ⟨ha, hb, hc⟩, heq.symm⟩⟩

private lemma phiInt_lt_sq_mul {p q r : ℕ} (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    {a b c : ℕ} (ha : a < p) (hb : b < q) (hc : c < r) :
    q ^ 2 * r ^ 2 * a + p ^ 2 * r ^ 2 * b + p ^ 2 * q ^ 2 * c < p ^ 2 * q ^ 2 * r ^ 2 := by
  have h1 : q ^ 2 * r ^ 2 * a + p ^ 2 * r ^ 2 * b + p ^ 2 * q ^ 2 * c ≤
      (p * q * r) * (q * r + p * r + p * q) := by
    calc _ ≤ q ^ 2 * r ^ 2 * p + p ^ 2 * r ^ 2 * q + p ^ 2 * q ^ 2 * r := by gcongr
      _ = (p * q * r) * (q * r + p * r + p * q) := by ring
  have h3 : q * r + p * r + p * q < 3 * (q * r) := by
    have hpr : p * r < q * r := Nat.mul_lt_mul_of_pos_right hpq (by omega)
    have hpq2 : p * q < q * r := Nat.mul_lt_mul_of_lt_of_le' hpq (le_of_lt hqr) (by omega)
    omega
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have h4 := Nat.mul_lt_mul_of_pos_left h3 (Nat.mul_pos (Nat.mul_pos hp0 hq0) hr0)
  have h5 : (p * q * r) * (3 * (q * r)) ≤ p ^ 2 * q ^ 2 * r ^ 2 := by
    calc (p * q * r) * (3 * (q * r)) ≤ (p * q * r) * (p * (q * r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp_odd)
      _ = p ^ 2 * q ^ 2 * r ^ 2 := by ring
  exact h1.trans_lt (h4.trans_le h5)

/-- Every element of `phiH0IntSet p q r` lies in `{0, 1, ..., p^2 * q^2 * r^2 - 1}` when
`3 ≤ p < q < r`. -/
theorem mem_Ico_of_mem_phiH0IntSet {p q r : ℕ} (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    {h : ℤ} (hh : h ∈ phiH0IntSet p q r) :
    0 ≤ h ∧ h < ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℤ) := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := mem_phiH0IntSet_iff.mp hh
  exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (phiInt_lt_sq_mul hp_odd hpq hqr ha hb hc)⟩

private lemma phiInt_injOn {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r) :
    Set.InjOn
      (fun abc : ℕ × ℕ × ℕ ↦
        ((q ^ 2 * r ^ 2 * abc.1 + p ^ 2 * r ^ 2 * abc.2.1 + p ^ 2 * q ^ 2 * abc.2.2 : ℕ) : ℤ))
      (Finset.range p ×ˢ Finset.range q ×ˢ Finset.range r : Finset (ℕ × ℕ × ℕ)) := by
  intro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
  have hmod : phiMap p q r ((a₁ : ZMod (p ^ 2)), (b₁ : ZMod (q ^ 2)), (c₁ : ZMod (r ^ 2))) =
      phiMap p q r ((a₂ : ZMod (p ^ 2)), (b₂ : ZMod (q ^ 2)), (c₂ : ZMod (r ^ 2))) := by
    rw [phiMap_apply, phiMap_apply,
      ZMod.val_natCast_of_lt (h₁.1.trans_le (by nlinarith)),
      ZMod.val_natCast_of_lt (h₁.2.1.trans_le (by nlinarith)),
      ZMod.val_natCast_of_lt (h₁.2.2.trans_le (by nlinarith)),
      ZMod.val_natCast_of_lt (h₂.1.trans_le (by nlinarith)),
      ZMod.val_natCast_of_lt (h₂.2.1.trans_le (by nlinarith)),
      ZMod.val_natCast_of_lt (h₂.2.2.trans_le (by nlinarith)), Int.ofNat.inj heq]
  have hinj := phiMap_injective hcop_pq hcop_pr hcop_qr hmod
  rcases Prod.ext_iff.mp hinj with ⟨ha, hbc⟩; rcases Prod.ext_iff.mp hbc with ⟨hb, hc⟩
  exact Prod.ext
    (natCast_injOn_range_sq p (Finset.mem_range.mpr h₁.1) (Finset.mem_range.mpr h₂.1) ha)
    (Prod.ext
      (natCast_injOn_range_sq q (Finset.mem_range.mpr h₁.2.1) (Finset.mem_range.mpr h₂.2.1) hb)
      (natCast_injOn_range_sq r (Finset.mem_range.mpr h₁.2.2) (Finset.mem_range.mpr h₂.2.2) hc))

/-- Cardinality of `phiH0IntSet p q r` for pairwise coprime `p, q, r`. -/
theorem card_phiH0IntSet {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r) :
    (phiH0IntSet p q r).card = p * q * r := by
  rw [phiH0IntSet_def, Finset.card_image_of_injOn (phiInt_injOn hcop_pq hcop_pr hcop_qr),
    Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_range, mul_assoc]

/-- `phiH0IntSet p q r` is nonempty when `p, q, r ≠ 0`. -/
theorem nonempty_phiH0IntSet {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r] :
    (phiH0IntSet p q r).Nonempty :=
  ⟨0, mem_phiH0IntSet_iff.mpr ⟨0, NeZero.pos p, 0, NeZero.pos q, 0, NeZero.pos r, by simp⟩⟩

lemma cast_mem_phiH0_of_mem_phiH0IntSet {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    {h : ℤ} (hh : h ∈ phiH0IntSet p q r) :
    (h : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) ∈ phiH0 p q r := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := mem_phiH0IntSet_iff.mp hh
  rw [phiH0_def, Finset.mem_image]
  refine ⟨((a : ZMod (p ^ 2)), (b : ZMod (q ^ 2)), (c : ZMod (r ^ 2))),
    mem_discreteCubeH0_iff.mpr
      ⟨by rwa [ZMod.val_natCast_of_lt (ha.trans_le (by nlinarith))],
       by rwa [ZMod.val_natCast_of_lt (hb.trans_le (by nlinarith))],
       by rwa [ZMod.val_natCast_of_lt (hc.trans_le (by nlinarith))]⟩, ?_⟩
  rw [phiMap_apply, ZMod.val_natCast_of_lt (ha.trans_le (by nlinarith)),
    ZMod.val_natCast_of_lt (hb.trans_le (by nlinarith)),
    ZMod.val_natCast_of_lt (hc.trans_le (by nlinarith)), Int.cast_natCast]

/-- Bijection between `phiH0IntSet p q r` and `phiH0 p q r` via `(h : ℤ) ↦ (h : ZMod N)`. -/
def phiH0IntSetEquivPhiH0 {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r) :
    phiH0IntSet p q r ≃ phiH0 p q r :=
  Equiv.ofBijective
    (fun h ↦ ⟨(h.1 : ZMod (p ^ 2 * q ^ 2 * r ^ 2)), cast_mem_phiH0_of_mem_phiH0IntSet h.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun h₁ h₂ heq ↦ by
      have hm1 := mem_Ico_of_mem_phiH0IntSet hp_odd hpq hqr h₁.2
      have hm2 := mem_Ico_of_mem_phiH0IntSet hp_odd hpq hqr h₂.2
      have hval := congrArg (fun z : phiH0 p q r ↦ (z.1.val : ℤ)) heq
      have hnat_val : ∀ {x : ℤ}, 0 ≤ x → x < ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℤ) →
          ((x : ZMod (p ^ 2 * q ^ 2 * r ^ 2)).val : ℤ) = x := fun {x} hx0 hxlt ↦ by
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hx0
        rw [hn, Int.cast_natCast, ZMod.val_natCast_of_lt (Int.ofNat_lt.mp (hn ▸ hxlt))]
      exact Subtype.ext ((hnat_val hm1.1 hm1.2).symm.trans (hval.trans (hnat_val hm2.1 hm2.2))), by
      rw [Fintype.card_coe, Fintype.card_coe, card_phiH0IntSet hcop_pq hcop_pr hcop_qr,
        card_phiH0 p q r hcop_pq hcop_pr hcop_qr]⟩)

lemma phiH0IntSetEquivPhiH0_def {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r)
    (h : phiH0IntSet p q r) :
    (phiH0IntSetEquivPhiH0 hp_odd hpq hqr hcop_pq hcop_pr hcop_qr h :
      ZMod (p ^ 2 * q ^ 2 * r ^ 2)) = (h.1 : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) := rfl

@[simp] lemma coe_phiH0IntSetEquivPhiH0 {p q r : ℕ} [NeZero p] [NeZero q] [NeZero r]
    (hp_odd : 3 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r)
    (h : phiH0IntSet p q r) :
    (phiH0IntSetEquivPhiH0 hp_odd hpq hqr hcop_pq hcop_pr hcop_qr h :
      ZMod (p ^ 2 * q ^ 2 * r ^ 2)) = (h.1 : ZMod (p ^ 2 * q ^ 2 * r ^ 2)) := rfl

private lemma int_of_geom_sum_exp_eq_zero {m : ℕ} (hm : m ≠ 0) {ξ : ℝ}
    (hsum : ∑ a ∈ Finset.range m,
      Complex.exp (-(2 * Real.pi * Complex.I) * ((a : ℝ) * (ξ / (m ^ 2 : ℝ)))) = 0) :
    ∃ k : ℤ, ξ = (k : ℝ) := by
  let z : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ / (m ^ 2 : ℝ) : ℝ) : ℂ))
  have hz_pow : (fun a : ℕ ↦
      Complex.exp (-(2 * Real.pi * Complex.I) * ((a : ℝ) * (ξ / (m ^ 2 : ℝ))))) =
      fun a : ℕ ↦ z ^ a := funext fun a ↦ by
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hz_pow] at hsum
  have hmul := mul_neg_geom_sum z m
  rw [hsum, mul_zero] at hmul
  have hz1 : z ^ m = 1 := (sub_eq_zero.mp hmul.symm).symm
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hzm : z ^ m =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ / (m : ℝ) : ℝ) : ℂ)) := by
    dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; field_simp [hmR]
  rw [hzm, Complex.exp_eq_one_iff] at hz1
  obtain ⟨n, hn⟩ := hz1
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hre := Complex.ofReal_injective (by
    have hmul_eq : (-((ξ / (m : ℝ) : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [← hn]; push_cast; ring
    have := mul_right_cancel₀ hpi hmul_eq
    simpa using this : ((-(ξ / (m : ℝ)) : ℝ) : ℂ) = ((n : ℝ) : ℂ))
  refine ⟨-n * (m : ℤ), ?_⟩; push_cast; field_simp [hmR] at hre ⊢; linarith

/-- If the Fourier transform of the indicator of `phiH0IntSet p q r` vanishes at `ξ / N`
(with `N = p^2 * q^2 * r^2`), then `ξ` must be an integer. -/
theorem exists_int_of_fourier_phiH0IntSet_eq_zero {p q r : ℕ}
    [NeZero p] [NeZero q] [NeZero r]
    (hcop_pq : Nat.Coprime p q) (hcop_pr : Nat.Coprime p r) (hcop_qr : Nat.Coprime q r)
    {ξ : ℝ}
    (hsum : ∑ h ∈ phiH0IntSet p q r,
      Complex.exp (-(2 * Real.pi * Complex.I) *
        ((h : ℝ) * (ξ / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ)))) = 0) :
    ∃ k : ℤ, ξ = (k : ℝ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [phiH0IntSet_def, Finset.sum_image (phiInt_injOn hcop_pq hcop_pr hcop_qr)] at hsum
  have hterm : ∀ (a b c : ℕ),
      Complex.exp (-(2 * Real.pi * Complex.I) *
        ((((q ^ 2 * r ^ 2 * a + p ^ 2 * r ^ 2 * b + p ^ 2 * q ^ 2 * c : ℕ) : ℤ) : ℝ) *
          (ξ / ((p ^ 2 * q ^ 2 * r ^ 2 : ℕ) : ℝ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I) * ((a : ℝ) * (ξ / (p ^ 2 : ℝ)))) *
          (Complex.exp (-(2 * Real.pi * Complex.I) * ((b : ℝ) * (ξ / (q ^ 2 : ℝ)))) *
            Complex.exp (-(2 * Real.pi * Complex.I) * ((c : ℝ) * (ξ / (r ^ 2 : ℝ))))) :=
      fun a b c ↦ by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
        push_cast; field_simp [hp0, hq0, hr0]; ring
  simp_rw [Finset.sum_product, hterm, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [mul_eq_zero, mul_eq_zero] at hsum
  rcases hsum with h1 | h2 | h3
  · exact int_of_geom_sum_exp_eq_zero (NeZero.ne p) h1
  · exact int_of_geom_sum_exp_eq_zero (NeZero.ne q) h2
  · exact int_of_geom_sum_exp_eq_zero (NeZero.ne r) h3

end FewZeros

end ZMod

end Papers.arxiv_2410_12387
