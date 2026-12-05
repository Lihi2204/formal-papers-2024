module

/-
Source paper attribution (adapted work):
  Title: The combinatorial structure and value distributions of plateaued functions
  Authors: Lukas Kölsch, Alexandr Polujan
  Source: https://arxiv.org/abs/2410.00611 (arXiv:2410.00611; DOI: 10.1007/s00145-026-09578-5)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/),
    copyright (c) 2026 the author(s), provided without warranties
    (https://creativecommons.org/licenses/by/4.0/legalcode).
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs;
    no endorsement by the original authors is implied. See Papers/arxiv-2410.00611/README.md.
-/

public import Papers.arxiv_2410_00611.PreimageBounds

import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Walsh Structure of Surjective Almost-Balanced Functions, Surjectivity, and Linear Post-Composition

Zero-frequency Walsh rigidity and integrality for surjective almost-balanced functions,
single-amplitude consequences for plateaued surjective almost-balanced functions, imbalance-based
surjectivity criteria, linear-perturbation imbalance bounds and universal surjectivity for
$m \le n / 2$, image cardinality lower bounds, and preservation of plateaued, balanced, and
almost-balanced properties under surjective $\mathbb{F}_p$-linear post-composition for Lukas Kölsch
and Alexandr Polujan, *The combinatorial structure and value distributions of plateaued functions*
(`arXiv:2410.00611`, `REVISION3_publication.tex`).

## Main declarations

* **Surjective almost-balanced Walsh rigidity**: `zero_eq_imbalance_bound_iff_unique`,
  `surjective_isAlmostBalanced_zero_unique`, `thm_almostBalanced_surjective_vecSpace`,
  `norm_walshTransform_zero_const_of_surjective_isAlmostBalanced`,
  `isTPlateaued_of_surjective_isAlmostBalanced_isPlateaued`,
  `cor_almostBalanced_plateaued_vecSpace`.
* **Imbalance surjectivity, linear perturbations & image bounds**:
  `surjective_of_imbalance_lt`, `thm_surj_vecSpace`,
  `exists_linearMap_imbalance_add_le_vecSpace`, `exists_linearMap_imbalance_add_le`,
  `exists_linearMap_surjective_add`, `exists_linearMap_surjective_add_vecSpace`,
  `thm_everything_surjective_vecSpace`, `card_imageFinset_ge_div_imbalance`,
  `prop_imageset_vecSpace`.
* **Surjective linear post-composition**: `exists_injective_adjoint_of_surjective`,
  `walshTransform_comp_adjoint`, `IsTPlateaued.comp_surjective_linearMap`,
  `IsPlateaued.comp_surjective_linearMap`, `IsBalanced.comp_surjective_linearMap`,
  `IsAlmostBalanced.comp_surjective_linearMap`.

## Source correspondence

* Section 4 (`\label{sec 3}`): Theorem `\label{thm:AB}`, constant-shift norm remark,
  single-amplitude plateaued corollary, Theorem `\label{thm:surj}`, Lemma `\label{lem:carlet}`,
  Theorem `\label{th: everything is surjective}`, and Proposition `\label{prop:imageset}`.
* Section 5.2 (`\label{sec 4.2}`): preservation of Walsh transform, plateauedness, balancedness, and
  almost balancedness under surjective $\mathbb{F}_p$-linear post-composition.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00611

open Finset

/-! ### Finite $\mathbb{F}_p$-Pairing Duality Helpers -/

section PairingDuality

private lemma neZero_p (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p

variable {p : ℕ} [Fact p.Prime]

private lemma vecSpace_eq_sum_single {m : ℕ} (v : VecSpace p m) :
    (∑ i : Fin m, v i • (Pi.single i (1 : ZMod p) : VecSpace p m)) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma linearMap_eq_of_apply_single {m : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (eW : W ≃ₗ[ZMod p] VecSpace p m) (φ₁ φ₂ : W →ₗ[ZMod p] ZMod p)
    (h : ∀ i : Fin m, φ₁ (eW.symm (Pi.single i 1)) = φ₂ (eW.symm (Pi.single i 1))) (y : W) :
    φ₁ y = φ₂ y := by
  have hy : y = ∑ i : Fin m, (eW y i) • eW.symm (Pi.single i 1) := by
    apply eW.injective
    rw [map_sum]
    simp_rw [map_smul, eW.apply_symm_apply]
    exact (vecSpace_eq_sum_single (eW y)).symm
  rw [hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, h i]

private lemma left_nondeg_of_right_nondeg {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    [Finite W] (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) :
    ∀ b : W, (∀ y : W, BW b y = 0) → b = 0 := by
  let _ : Fintype W := Fintype.ofFinite W
  let m := Module.finrank (ZMod p) W
  have hcardW : Fintype.card W = p ^ m := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := W)
  obtain ⟨eW⟩ := exists_linearEquiv_vecSpace p W hcardW
  let R : W →ₗ[ZMod p] VecSpace p m :=
    { toFun := fun y i ↦ BW (eW.symm (Pi.single i 1)) y
      map_add' := fun y₁ y₂ ↦ by ext i; simp
      map_smul' := fun c y ↦ by ext i; simp }
  have hR_inj : Function.Injective R := by
    intro y₁ y₂ hRy
    have h0 : R (y₁ - y₂) = 0 := by rw [map_sub, hRy, sub_self]
    have hy0 : y₁ - y₂ = 0 := by
      apply hBW_right
      intro b
      have hb := linearMap_eq_of_apply_single eW (BW.flip (y₁ - y₂)) 0
        (fun i ↦ congrFun h0 i) b
      simpa using hb
    exact sub_eq_zero.mp hy0
  have hcard_eq : Fintype.card W = Fintype.card (VecSpace p m) :=
    Fintype.card_congr eW.toEquiv
  have hR_surj : Function.Surjective R :=
    ((Fintype.bijective_iff_injective_and_card R).mpr ⟨hR_inj, hcard_eq⟩).2
  intro b hb
  have hdot : ∀ v : VecSpace p m, vecDotPairing p m (eW b) v = 0 := by
    intro v
    obtain ⟨y, rfl⟩ := hR_surj v
    have hlin : vecDotPairing p m (eW b) (R y) = BW b y := by
      rw [vecDotPairing_apply, dotProduct]
      have h1 := linearMap_eq_of_apply_single eW (BW.flip y)
        (LinearMap.mk₂ (ZMod p) (fun u w ↦ (eW w) ⬝ᵥ u)
          (fun _ _ _ ↦ dotProduct_add _ _ _) (fun _ _ _ ↦ dotProduct_smul _ _ _)
          (fun _ _ _ ↦ by simp [add_dotProduct]) (fun _ _ _ ↦ by simp [smul_dotProduct]) (R y))
        (fun i ↦ by
          change BW (eW.symm (Pi.single i 1)) y = (eW (eW.symm (Pi.single i 1))) ⬝ᵥ R y
          rw [eW.apply_symm_apply, dotProduct]
          simp [Pi.single_apply, R]) b
      simpa [dotProduct] using h1.symm
    rw [hlin, hb y]
  exact eW.injective ( by simpa using vecDotPairing_eq_zero_of_forall hdot )

private noncomputable def rieszEquivOfRightNondeg {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    [Fintype W] {m : ℕ} (eW : W ≃ₗ[ZMod p] VecSpace p m)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) :
    W ≃ₗ[ZMod p] VecSpace p m := by
  have hBW_left := left_nondeg_of_right_nondeg BW hBW_right
  let Lmap : W →ₗ[ZMod p] VecSpace p m :=
    { toFun := fun b i ↦ BW b (eW.symm (Pi.single i 1))
      map_add' := fun b₁ b₂ ↦ by ext i; simp
      map_smul' := fun c b ↦ by ext i; simp }
  have hinj : Function.Injective Lmap := by
    intro b₁ b₂ hLb
    have h0 : Lmap (b₁ - b₂) = 0 := by rw [map_sub, hLb, sub_self]
    have hb0 : b₁ - b₂ = 0 := by
      apply hBW_left
      intro y
      exact linearMap_eq_of_apply_single eW (BW (b₁ - b₂)) 0 (fun i ↦ congrFun h0 i) y
    exact sub_eq_zero.mp hb0
  exact LinearEquiv.ofBijective Lmap
    ((Fintype.bijective_iff_injective_and_card Lmap).mpr ⟨hinj, Fintype.card_congr eW.toEquiv⟩)

private lemma rieszEquivOfRightNondeg_symm_pairing {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    [Fintype W] {m : ℕ} (eW : W ≃ₗ[ZMod p] VecSpace p m)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (φ : W →ₗ[ZMod p] ZMod p) (y : W) :
    BW ((rieszEquivOfRightNondeg eW BW hBW_right).symm
      (fun i ↦ φ (eW.symm (Pi.single i 1)))) y = φ y := by
  set ψ := rieszEquivOfRightNondeg eW BW hBW_right
  refine linearMap_eq_of_apply_single eW
    (BW (ψ.symm (fun i ↦ φ (eW.symm (Pi.single i 1))))) φ (fun i ↦ ?_) y
  have happ := congrFun (ψ.apply_symm_apply (fun j ↦ φ (eW.symm (Pi.single j 1)))) i
  exact happ

private lemma card_dvd_card_of_surjective {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [Fintype V] [Fintype W]
    {F : V → W} (hsurj : Function.Surjective F) :
    Fintype.card W ∣ Fintype.card V := by
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hV : Fintype.card V = p ^ Module.finrank (ZMod p) V := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := V)
  have hW : Fintype.card W = p ^ Module.finrank (ZMod p) W := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := W)
  have hle_card : Fintype.card W ≤ Fintype.card V := Fintype.card_le_of_surjective F hsurj
  rw [hV, hW] at hle_card ⊢
  exact Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp1).mp hle_card)

end PairingDuality

/-! ### Walsh Structure of Surjective Almost-Balanced Functions -/

section SurjectiveAlmostBalanced

private lemma neZero_p' (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p'

variable {p : ℕ} [Fact p.Prime]

/-- For a surjective function $F : V \to W$ into a nontrivial codomain $W$, $F$ is almost balanced
with $F^{-1}(0)$ having unique preimage size if and only if $\Xi(F) \ne 0$ and $|F^{-1}(0)|$
achieves $|V|/|W| \mp \Xi(F)$. -/
theorem zero_eq_imbalance_bound_iff_unique
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W] [Nontrivial W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {F : V → W} (hsurj : Function.Surjective F) :
    (IsAlmostBalanced (p := p) BV BW F ∧
        ∀ β : W, β ≠ 0 → preimageCard F β ≠ preimageCard F 0) ↔
      imbalanceDefect (p := p) BV BW F ≠ 0 ∧
        ((preimageCard F 0 : ℝ) =
            (Fintype.card V : ℝ) / (Fintype.card W : ℝ) - imbalanceDefect (p := p) BV BW F ∨
          (preimageCard F 0 : ℝ) =
            (Fintype.card V : ℝ) / (Fintype.card W : ℝ) + imbalanceDefect (p := p) BV BW F) := by
  have him_univ : imageFinset F = Finset.univ := (surjective_iff_imageFinset_eq_univ F).mp hsurj
  have him_card : (imageFinset F).card = Fintype.card W := by rw [him_univ, Finset.card_univ]
  have hW2 : 2 ≤ Fintype.card W := Fintype.one_lt_card
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hW1pos : (0 : ℝ) < (Fintype.card W : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast hW2
    linarith
  constructor
  · rintro ⟨hAB, huniq⟩
    rw [isAlmostBalanced_iff] at hAB
    obtain ⟨hΞ, β₀, hβ₀_mem, hβ₀_eq⟩ := hAB
    refine ⟨hΞ, ?_⟩
    by_cases hβ0 : β₀ = 0
    · subst hβ0; rwa [him_card] at hβ₀_eq
    · have hother :=
        preimageCard_eq_of_eq_imbalanceDefect_bound BV BW hBW_right F hβ₀_mem hβ₀_eq
      rw [him_univ, Finset.card_univ] at hother
      have h0_val := hother 0 (Finset.mem_erase.mpr ⟨Ne.symm hβ0, Finset.mem_univ 0⟩)
      by_cases hW_eq2 : Fintype.card W = 2
      · rw [him_card] at hβ₀_eq
        have hw2 : (Fintype.card W : ℝ) = 2 := by exact_mod_cast hW_eq2
        rw [hw2] at h0_val hβ₀_eq ⊢
        rcases hβ₀_eq with hneg | hpos
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · have hW3 : 3 ≤ Fintype.card W := by omega
        have hcard_er : 1 ≤ ((Finset.univ.erase β₀).erase (0 : W)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hβ0, Finset.mem_univ 0⟩),
            Finset.card_erase_of_mem (Finset.mem_univ β₀), Finset.card_univ]
          omega
        obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hcard_er
        have hγ0 : γ ≠ 0 := (Finset.mem_erase.mp hγ).1
        have hγβ₀ : γ ∈ Finset.univ.erase β₀ := (Finset.mem_erase.mp hγ).2
        have hγ_val := hother γ hγβ₀
        have heq_nat : preimageCard F γ = preimageCard F 0 := by
          exact_mod_cast hγ_val.trans h0_val.symm
        exact absurd heq_nat (huniq γ hγ0)
  · rintro ⟨hΞ, h0_eq⟩
    have h0_mem : (0 : W) ∈ imageFinset F := by rw [him_univ]; exact Finset.mem_univ 0
    have h0_eq' : (preimageCard F 0 : ℝ) =
          (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) - imbalanceDefect (p := p) BV BW F ∨
        (preimageCard F 0 : ℝ) =
          (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ) + imbalanceDefect (p := p) BV BW F := by
      rwa [him_card]
    refine ⟨(isAlmostBalanced_iff BV BW F).mpr ⟨hΞ, 0, h0_mem, h0_eq'⟩, fun β hβ heq_card ↦ ?_⟩
    have hβ_mem : β ∈ (imageFinset F).erase 0 := by
      rw [him_univ]; exact Finset.mem_erase.mpr ⟨hβ, Finset.mem_univ β⟩
    have hβ_val := preimageCard_eq_of_eq_imbalanceDefect_bound BV BW hBW_right F h0_mem h0_eq'
      β hβ_mem
    rw [him_card, heq_card] at hβ_val
    have hX0 : (preimageCard F 0 : ℝ) = (Fintype.card V : ℝ) / (Fintype.card W : ℝ) := by
      field_simp [hW1pos.ne', hWpos.ne'] at hβ_val ⊢
      linarith
    rcases h0_eq with hneg | hpos <;> exact hΞ (by linarith)

private lemma complex_const_of_sum_and_sum_normSq {α : Type*} {s : Finset α}
    (hs : s.Nonempty) (f : α → ℂ) (M : ℝ)
    (hsum : (∑ x ∈ s, f x) = (M : ℂ))
    (hsq : (s.card : ℝ) * (∑ x ∈ s, ‖f x‖ ^ 2) = M ^ 2) :
    ∀ x ∈ s, f x = ((M / (s.card : ℝ) : ℝ) : ℂ) := by
  have hkpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  set c : ℝ := M / (s.card : ℝ)
  have hre_sum : (∑ x ∈ s, (f x).re) = M := by
    have h := congrArg Complex.re hsum
    simpa [Complex.re_sum] using h
  have hterm : ∀ x : α,
      ‖f x - (c : ℂ)‖ ^ 2 = ‖f x‖ ^ 2 - 2 * c * (f x).re + c ^ 2 := fun x ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero]
    ring
  have hdev_zero : ∑ x ∈ s, ‖f x - (c : ℂ)‖ ^ 2 = 0 := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hre_sum,
      Finset.sum_const, nsmul_eq_mul]
    have hsq' : ∑ x ∈ s, ‖f x‖ ^ 2 = M ^ 2 / (s.card : ℝ) := by
      field_simp [hkpos.ne'] at hsq ⊢; linarith
    rw [hsq']
    dsimp [c]
    field_simp [hkpos.ne']
    ring
  intro x hx
  have hx0 := sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hdev_zero x hx)
  exact sub_eq_zero.mp (norm_eq_zero.mp hx0)

/-- Zero-frequency Walsh rigidity, integrality, divisibility, and fiber-cardinality formulas for a
surjective almost-balanced function $F : V \to W$ whose fiber $F^{-1}(0)$ has unique size. -/
theorem surjective_isAlmostBalanced_zero_unique
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {F : V → W} (hsurj : Function.Surjective F)
    (hAB : IsAlmostBalanced (p := p) BV BW F)
    (h0_unique : ∀ β : W, β ≠ 0 → preimageCard F β ≠ preimageCard F 0)
    {e₁ : W} (he₁ : e₁ ≠ 0) :
    (∀ b : W, b ≠ 0 →
        walshTransform (p := p) BV BW F b 0 = walshTransform (p := p) BV BW F e₁ 0) ∧
      (∀ b : W, ∃ z : ℤ, z ≠ 0 ∧ walshTransform (p := p) BV BW F b 0 = (z : ℂ)) ∧
      imbalance (p := p) BV BW F =
        ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) *
          ‖walshTransform (p := p) BV BW F e₁ 0‖ ^ 2 ∧
      (∃ z : ℤ, walshTransform (p := p) BV BW F e₁ 0 = (z : ℂ) ∧
        ((Fintype.card W : ℤ) ∣ z)) ∧
      (((preimageCard F 0 : ℝ) =
            (Fintype.card V : ℝ) / (Fintype.card W : ℝ) +
              ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) *
                ‖walshTransform (p := p) BV BW F e₁ 0‖ ∧
          ∀ β : W, β ≠ 0 →
            (preimageCard F β : ℝ) =
              (Fintype.card V : ℝ) / (Fintype.card W : ℝ) -
                1 / (Fintype.card W : ℝ) * ‖walshTransform (p := p) BV BW F e₁ 0‖) ∨
        ((preimageCard F 0 : ℝ) =
            (Fintype.card V : ℝ) / (Fintype.card W : ℝ) -
              ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) *
                ‖walshTransform (p := p) BV BW F e₁ 0‖ ∧
          ∀ β : W, β ≠ 0 →
            (preimageCard F β : ℝ) =
              (Fintype.card V : ℝ) / (Fintype.card W : ℝ) +
                1 / (Fintype.card W : ℝ) * ‖walshTransform (p := p) BV BW F e₁ 0‖)) := by
  have hNontriv : Nontrivial W := ⟨⟨e₁, 0, he₁⟩⟩
  obtain ⟨hΞ, h0_bound⟩ := (zero_eq_imbalance_bound_iff_unique BV BW hBW_right hsurj).mp
    ⟨hAB, h0_unique⟩
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hW2 : 2 ≤ Fintype.card W := Fintype.one_lt_card
  have hW1pos : (0 : ℝ) < (Fintype.card W : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast hW2
    linarith
  set S : Finset W := Finset.univ.erase 0
  have he₁_mem : e₁ ∈ S := Finset.mem_erase.mpr ⟨he₁, Finset.mem_univ e₁⟩
  have hS_ne : S.Nonempty := ⟨e₁, he₁_mem⟩
  have hS_card : (S.card : ℝ) = (Fintype.card W : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  set M : ℤ := (Fintype.card W : ℤ) * (preimageCard F 0 : ℤ) - (Fintype.card V : ℤ)
  have hsum_S : (∑ b ∈ S, walshTransform (p := p) BV BW F b 0) = ((M : ℝ) : ℂ) := by
    have hfull := sum_walshTransform_zero_eq_card_mul BV BW hBW_right F
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun b : W ↦ walshTransform (p := p) BV BW F b 0) (Finset.mem_univ 0)
    rw [walshTransform_zero_zero] at hsplit
    have hsub : (∑ b ∈ S, walshTransform (p := p) BV BW F b 0) =
        (Fintype.card W : ℂ) * (preimageCard F 0 : ℂ) - (Fintype.card V : ℂ) := by
      exact eq_sub_of_add_eq' (hsplit.trans hfull)
    rw [hsub]
    dsimp [M]
    push_cast
    rfl
  have hΞ_surj := imbalanceDefect_of_surjective BV BW hsurj
  have hM_sq : (S.card : ℝ) * (∑ b ∈ S, ‖walshTransform (p := p) BV BW F b 0‖ ^ 2) =
      (M : ℝ) ^ 2 := by
    have hM_R : (M : ℝ) = (Fintype.card W : ℝ) * (preimageCard F 0 : ℝ) - (Fintype.card V : ℝ) := by
      dsimp [M]; push_cast; rfl
    have hsq_Ξ : imbalanceDefect (p := p) BV BW F ^ 2 =
        (1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F := by
      rw [hΞ_surj, Real.sq_sqrt (mul_nonneg (by
        have : 1 / (Fintype.card W : ℝ) ≤ 1 := by rw [div_le_one hWpos]; linarith
        linarith) (imbalance_nonneg BV BW F))]
    have hM_abs :
        (M : ℝ) ^ 2 = (Fintype.card W : ℝ) ^ 2 * imbalanceDefect (p := p) BV BW F ^ 2 := by
      rw [hM_R]
      rcases h0_bound with hneg | hpos
      · rw [hneg]; field_simp [hWpos.ne']; ring
      · rw [hpos]; field_simp [hWpos.ne']; ring
    rw [hM_abs, hsq_Ξ, imbalance_def, hS_card]
    field_simp [hWpos.ne']
    ring
  have hconst := complex_const_of_sum_and_sum_normSq hS_ne
    (fun b ↦ walshTransform (p := p) BV BW F b 0) (M : ℝ) hsum_S hM_sq
  have ha_part : ∀ b : W, b ≠ 0 →
      walshTransform (p := p) BV BW F b 0 = walshTransform (p := p) BV BW F e₁ 0 := by
    intro b hb
    rw [hconst b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩), hconst e₁ he₁_mem]
  have h0_bound_im : (preimageCard F 0 : ℝ) =
        (Fintype.card V : ℝ) / (Fintype.card W : ℝ) -
          Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) ∨
      (preimageCard F 0 : ℝ) =
        (Fintype.card V : ℝ) / (Fintype.card W : ℝ) +
          Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) := by
    rwa [← hΞ_surj]
  have hall_ne0 : ∀ β : W, β ≠ 0 →
      (preimageCard F β : ℝ) =
        ((Fintype.card V : ℝ) - (preimageCard F 0 : ℝ)) / ((Fintype.card W : ℝ) - 1) :=
    fun β hβ ↦ preimageCard_eq_of_eq_imbalance_bound BV BW hBW_right F 0 h0_bound_im hβ
  have he₁_pre := hall_ne0 e₁ he₁
  set z : ℤ := (preimageCard F 0 : ℤ) - (preimageCard F e₁ : ℤ)
  have hz_ne : z ≠ 0 := by
    intro hz0
    have heq_pre : preimageCard F e₁ = preimageCard F 0 := by
      have : (preimageCard F 0 : ℤ) = (preimageCard F e₁ : ℤ) := sub_eq_zero.mp hz0
      exact_mod_cast this.symm
    exact h0_unique e₁ he₁ heq_pre
  have hM_div : (M : ℝ) / (S.card : ℝ) = (z : ℝ) := by
    rw [hS_card]
    have hV_split : (Fintype.card V : ℝ) =
        (preimageCard F 0 : ℝ) + ((Fintype.card W : ℝ) - 1) * (preimageCard F e₁ : ℝ) := by
      field_simp [hW1pos.ne'] at he₁_pre
      linarith
    have hM_R : (M : ℝ) = (Fintype.card W : ℝ) * (preimageCard F 0 : ℝ) - (Fintype.card V : ℝ) := by
      dsimp [M]; push_cast; rfl
    have hz_R : (z : ℝ) = (preimageCard F 0 : ℝ) - (preimageCard F e₁ : ℝ) := by
      dsimp [z]; push_cast; rfl
    rw [hM_R, hV_split, hz_R]
    field_simp [hW1pos.ne']
    ring
  have he₁_eq_z : walshTransform (p := p) BV BW F e₁ 0 = (z : ℂ) := by
    rw [hconst e₁ he₁_mem, hM_div, Complex.ofReal_intCast]
  have hb_part : ∀ b : W, ∃ z' : ℤ, z' ≠ 0 ∧ walshTransform (p := p) BV BW F b 0 = (z' : ℂ) := by
    intro b
    by_cases hb : b = 0
    · subst hb
      refine ⟨(Fintype.card V : ℤ), ?_, ?_⟩
      · exact_mod_cast (Fintype.card_pos (α := V)).ne'
      · simp [walshTransform_zero_zero]
    · exact ⟨z, hz_ne, (ha_part b hb).trans he₁_eq_z⟩
  have hc_part : imbalance (p := p) BV BW F =
      ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) *
        ‖walshTransform (p := p) BV BW F e₁ 0‖ ^ 2 := by
    rw [imbalance_def]
    have hcongr : ∑ b ∈ S, ‖walshTransform (p := p) BV BW F b 0‖ ^ 2 =
        ∑ _b ∈ S, ‖walshTransform (p := p) BV BW F e₁ 0‖ ^ 2 :=
      Finset.sum_congr rfl fun b hb ↦ by rw [ha_part b (Finset.mem_erase.mp hb).1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hS_card]
    ring
  have hd_part : ∃ z' : ℤ, walshTransform (p := p) BV BW F e₁ 0 = (z' : ℂ) ∧
      ((Fintype.card W : ℤ) ∣ z') := by
    refine ⟨z, he₁_eq_z, ?_⟩
    have hV_eq_z : z = (Fintype.card V : ℤ) - (Fintype.card W : ℤ) * (preimageCard F e₁ : ℤ) := by
      have hR : (z : ℝ) =
          (Fintype.card V : ℝ) - (Fintype.card W : ℝ) * (preimageCard F e₁ : ℝ) := by
        have hz_R : (z : ℝ) = (preimageCard F 0 : ℝ) - (preimageCard F e₁ : ℝ) := by
          dsimp [z]; push_cast; rfl
        field_simp [hW1pos.ne'] at he₁_pre
        linarith
      exact_mod_cast hR
    rw [hV_eq_z]
    have hdvd_V : (Fintype.card W : ℤ) ∣ (Fintype.card V : ℤ) :=
      Int.natCast_dvd_natCast.mpr (card_dvd_card_of_surjective (p := p) hsurj)
    exact dvd_sub hdvd_V (dvd_mul_right _ _)
  have he_part :
      (((preimageCard F 0 : ℝ) =
            (Fintype.card V : ℝ) / (Fintype.card W : ℝ) +
              ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) *
                ‖walshTransform (p := p) BV BW F e₁ 0‖ ∧
          ∀ β : W, β ≠ 0 →
            (preimageCard F β : ℝ) =
              (Fintype.card V : ℝ) / (Fintype.card W : ℝ) -
                1 / (Fintype.card W : ℝ) * ‖walshTransform (p := p) BV BW F e₁ 0‖) ∨
        ((preimageCard F 0 : ℝ) =
            (Fintype.card V : ℝ) / (Fintype.card W : ℝ) -
              ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) *
                ‖walshTransform (p := p) BV BW F e₁ 0‖ ∧
          ∀ β : W, β ≠ 0 →
            (preimageCard F β : ℝ) =
              (Fintype.card V : ℝ) / (Fintype.card W : ℝ) +
                1 / (Fintype.card W : ℝ) * ‖walshTransform (p := p) BV BW F e₁ 0‖)) := by
    have hnorm_z : ‖walshTransform (p := p) BV BW F e₁ 0‖ = |(z : ℝ)| := by
      rw [he₁_eq_z, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hpre0_z : (preimageCard F 0 : ℝ) =
        (Fintype.card V : ℝ) / (Fintype.card W : ℝ) +
          ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) * (z : ℝ) := by
      have hz_R : (z : ℝ) = (preimageCard F 0 : ℝ) - (preimageCard F e₁ : ℝ) := by
        dsimp [z]; push_cast; rfl
      rw [hz_R]
      field_simp [hW1pos.ne', hWpos.ne'] at he₁_pre ⊢
      linarith
    have hpreβ_z : ∀ β : W, β ≠ 0 →
        (preimageCard F β : ℝ) =
          (Fintype.card V : ℝ) / (Fintype.card W : ℝ) -
            1 / (Fintype.card W : ℝ) * (z : ℝ) := fun β hβ ↦ by
      rw [hall_ne0 β hβ, hpre0_z]
      field_simp [hW1pos.ne', hWpos.ne']
      ring
    rcases lt_trichotomy z 0 with hz_neg | hz0 | hz_pos
    · right
      have habs : |(z : ℝ)| = -(z : ℝ) := abs_of_neg (by exact_mod_cast hz_neg)
      rw [hnorm_z, habs]
      exact ⟨by rw [hpre0_z]; ring, fun β hβ ↦ by rw [hpreβ_z β hβ]; ring⟩
    · exact absurd hz0 hz_ne
    · left
      have habs : |(z : ℝ)| = (z : ℝ) := abs_of_pos (by exact_mod_cast hz_pos)
      rw [hnorm_z, habs]
      exact ⟨hpre0_z, hpreβ_z⟩
  exact ⟨ha_part, hb_part, hc_part, hd_part, he_part⟩

/-- Specialization of `surjective_isAlmostBalanced_zero_unique` to
`F : VecSpace p n → VecSpace p m` ($m \ge 1$) with $\mathbf{e}_1 = (1, 0, \dots, 0)$. -/
theorem thm_almostBalanced_surjective_vecSpace {n m : ℕ} (hm : 1 ≤ m)
    {F : VecSpace p n → VecSpace p m} (hsurj : Function.Surjective F)
    (hAB : IsAlmostBalanced (p := p) (vecDotPairing p n) (vecDotPairing p m) F)
    (h0_unique : ∀ β : VecSpace p m, β ≠ 0 → preimageCard F β ≠ preimageCard F 0) :
    let e₁ : VecSpace p m := Pi.single ⟨0, hm⟩ 1
    (∀ b : VecSpace p m, b ≠ 0 →
        walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F b 0 =
          walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F e₁ 0) ∧
      (∀ b : VecSpace p m, ∃ z : ℤ, z ≠ 0 ∧
        walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F b 0 = (z : ℂ)) ∧
      imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F =
        ((p : ℝ) ^ m - 1) / (p : ℝ) ^ m *
          ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F e₁ 0‖ ^ 2 ∧
      (∃ z : ℤ, walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F e₁ 0 = (z : ℂ) ∧
        ((p : ℤ) ^ m ∣ z)) ∧
      (((preimageCard F 0 : ℝ) =
            (p : ℝ) ^ n / (p : ℝ) ^ m +
              ((p : ℝ) ^ m - 1) / (p : ℝ) ^ m *
                ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F e₁ 0‖ ∧
          ∀ β : VecSpace p m, β ≠ 0 →
            (preimageCard F β : ℝ) =
              (p : ℝ) ^ n / (p : ℝ) ^ m -
                1 / (p : ℝ) ^ m *
                  ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F e₁ 0‖) ∨
        ((preimageCard F 0 : ℝ) =
            (p : ℝ) ^ n / (p : ℝ) ^ m -
              ((p : ℝ) ^ m - 1) / (p : ℝ) ^ m *
                ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F e₁ 0‖ ∧
          ∀ β : VecSpace p m, β ≠ 0 →
            (preimageCard F β : ℝ) =
              (p : ℝ) ^ n / (p : ℝ) ^ m +
                1 / (p : ℝ) ^ m *
                  ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F e₁ 0‖)) := by
  intro e₁
  have he₁ : e₁ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, hm⟩
    simp [e₁] at h1
  have hmain := surjective_isAlmostBalanced_zero_unique (vecDotPairing p n) (vecDotPairing p m)
    (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h) hsurj hAB h0_unique he₁
  rw [card_vecSpace, card_vecSpace, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at hmain
  exact hmain

/-- For any surjective almost-balanced function $F : V \to W$ (regardless of which element has
unique fiber cardinality), $\|W_F(b, 0)\|$ is constant across all $b \ne 0$ and
$\mathrm{Nb}_F = \frac{|W| - 1}{|W|} \|W_F(e_1, 0)\|^2$. -/
theorem norm_walshTransform_zero_const_of_surjective_isAlmostBalanced
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {F : V → W} (hsurj : Function.Surjective F)
    (hAB : IsAlmostBalanced (p := p) BV BW F)
    {e₁ : W} (he₁ : e₁ ≠ 0) :
    (∀ b : W, b ≠ 0 →
        ‖walshTransform (p := p) BV BW F b 0‖ = ‖walshTransform (p := p) BV BW F e₁ 0‖) ∧
      imbalance (p := p) BV BW F =
        ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) *
          ‖walshTransform (p := p) BV BW F e₁ 0‖ ^ 2 := by
  have hNontriv : Nontrivial W := ⟨⟨e₁, 0, he₁⟩⟩
  obtain ⟨hΞ, a₀, _, ha₀_eq⟩ := (isAlmostBalanced_iff BV BW F).mp hAB
  have him_card : (imageFinset F).card = Fintype.card W := by
    rw [(surjective_iff_imageFinset_eq_univ F).mp hsurj, Finset.card_univ]
  rw [him_card] at ha₀_eq
  let G : V → W := fun x ↦ F x + (-a₀)
  have hG_surj : Function.Surjective G := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (y + a₀)
    exact ⟨x, by simp [G, hx]⟩
  have hG_def : imbalanceDefect (p := p) BV BW G = imbalanceDefect (p := p) BV BW F :=
    imbalanceDefect_add_const BV BW F (-a₀)
  have hG_pre0 : preimageCard G 0 = preimageCard F a₀ := by
    simpa [G] using preimageCard_add_const F (-a₀) 0
  have hG_pair := (zero_eq_imbalance_bound_iff_unique BV BW hBW_right hG_surj).mpr
    ⟨by rwa [hG_def], by rwa [hG_pre0, hG_def]⟩
  have hthm := surjective_isAlmostBalanced_zero_unique BV BW hBW_right hG_surj hG_pair.1
    hG_pair.2 he₁
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · have hnorm_b := norm_walshTransform_add_const BV BW F (-a₀) b 0
    have hnorm_e := norm_walshTransform_add_const BV BW F (-a₀) e₁ 0
    rw [← hnorm_b, ← hnorm_e]
    exact congrArg norm (hthm.1 b hb)
  · have himb_G := imbalance_add_const BV BW F (-a₀)
    have hnorm_e := norm_walshTransform_add_const BV BW F (-a₀) e₁ 0
    rw [← himb_G, ← hnorm_e]
    exact hthm.2.2.1

/-- If $k^2 = p^M$ for a prime $p$, then $M$ is even and $k = p^{M / 2}$. -/
lemma even_and_eq_pow_of_sq_eq_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ (M k : ℕ), k ^ 2 = p ^ M → Even M ∧ k = p ^ (M / 2)
  | 0, k, hk => by
    rw [pow_zero] at hk
    have hk1 : k = 1 := by nlinarith
    exact ⟨⟨0, rfl⟩, by simp [hk1]⟩
  | 1, k, hk => by
    rw [pow_one] at hk
    have hdvd2 : p ∣ k ^ 2 := ⟨1, by rw [hk, mul_one]⟩
    have hdvd : p ∣ k := hp.dvd_of_dvd_pow hdvd2
    obtain ⟨r, rfl⟩ := hdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hr0 : r = 0 ∨ 1 ≤ r := by omega
    rcases hr0 with rfl | hr1
    · simp at hk
      exact absurd hk.symm hp.ne_zero
    · have hp_ge : p * 2 ≤ (p * r) ^ 2 := by
        calc
          p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
          _ = p ^ 2 * 1 := by ring
          _ ≤ p ^ 2 * r ^ 2 := Nat.mul_le_mul_left (p ^ 2) (by nlinarith)
          _ = (p * r) ^ 2 := by ring
      omega
  | M + 2, k, hk => by
    have hdvd : p ∣ k := hp.dvd_of_dvd_pow ⟨p ^ (M + 1), by rw [hk]; ring⟩
    obtain ⟨r, rfl⟩ := hdvd
    have hp_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hr_sq : r ^ 2 = p ^ M := by
      apply Nat.eq_of_mul_eq_mul_left hp_pos
      calc
        p ^ 2 * r ^ 2 = (p * r) ^ 2 := by ring
        _ = p ^ (M + 2) := hk
        _ = p ^ 2 * p ^ M := by ring
    obtain ⟨hEven, hr_eq⟩ := even_and_eq_pow_of_sq_eq_prime_pow hp M r hr_sq
    refine ⟨hEven.add (⟨1, rfl⟩ : Even 2), ?_⟩
    have hdiv : (M + 2) / 2 = M / 2 + 1 := Nat.add_div_right M (by decide : 0 < 2)
    rw [hdiv, hr_eq, pow_succ, mul_comm]

/-- Every surjective almost-balanced plateaued function $F : V \to W$ ($|V| = p^n$, $|W| = p^m$)
is single-amplitude $t$-plateaued for some $t$ with $n + t$ even and $m \le (n + t) / 2$. -/
theorem isTPlateaued_of_surjective_isAlmostBalanced_isPlateaued
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {n m : ℕ} (hV : Fintype.card V = p ^ n) (hW : Fintype.card W = p ^ m)
    {F : V → W} (hsurj : Function.Surjective F)
    (hAB : IsAlmostBalanced (p := p) BV BW F)
    (hPlat : IsPlateaued (p := p) BV BW F) :
    ∃ t : ℕ, IsTPlateaued (p := p) BV BW t F ∧ Even (n + t) ∧ m ≤ (n + t) / 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hΞ, a₀, _, ha₀_eq⟩ := (isAlmostBalanced_iff BV BW F).mp hAB
  have hW_gt1 : 1 < Fintype.card W := by
    by_contra hle1
    have hW1 : Fintype.card W = 1 := by
      have := Fintype.card_pos (α := W); omega
    have him1 : (imageFinset F).card = 1 := by
      rw [(surjective_iff_imageFinset_eq_univ F).mp hsurj, Finset.card_univ, hW1]
    apply hΞ
    rw [imbalanceDefect_def, him1, Nat.cast_one, sub_self, zero_mul, zero_div, Real.sqrt_zero]
  have hNontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hW_gt1
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : W)
  have him_card : (imageFinset F).card = Fintype.card W := by
    rw [(surjective_iff_imageFinset_eq_univ F).mp hsurj, Finset.card_univ]
  rw [him_card] at ha₀_eq
  let G : V → W := fun x ↦ F (x + 0) + (-a₀)
  have hG_eq : ∀ x : V, G x = F x + (-a₀) := fun x ↦ by simp [G]
  have hG_surj : Function.Surjective G := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (y + a₀)
    exact ⟨x, by simp [hG_eq, hx]⟩
  have hG_def : imbalanceDefect (p := p) BV BW G = imbalanceDefect (p := p) BV BW F := by
    simpa [G] using imbalanceDefect_add_const BV BW F (-a₀)
  have hG_pre0 : preimageCard G 0 = preimageCard F a₀ := by
    simpa [G] using preimageCard_add_const F (-a₀) 0
  have hG_pair := (zero_eq_imbalance_bound_iff_unique BV BW hBW_right hG_surj).mpr
    ⟨by rwa [hG_def], by rwa [hG_pre0, hG_def]⟩
  have hG_plat : IsPlateaued (p := p) BV BW G :=
    (isPlateaued_shift BV BW F 0 (-a₀)).mpr hPlat
  have hthm := surjective_isAlmostBalanced_zero_unique BV BW hBW_right hG_surj hG_pair.1
    hG_pair.2 he₁
  obtain ⟨z₁, hz₁_ne, hz₁_eq⟩ := hthm.2.1 e₁
  obtain ⟨z₂, hz₂_eq, hz₂_dvd⟩ := hthm.2.2.2.1
  have hz_same : z₁ = z₂ := by exact_mod_cast hz₁_eq.symm.trans hz₂_eq
  subst hz_same
  have hnorm_e₁_pos : ‖walshTransform (p := p) BV BW G e₁ 0‖ ^ 2 ≠ 0 := by
    rw [hz₁_eq]
    have : (z₁ : ℂ) ≠ 0 := by exact_mod_cast hz₁_ne
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr this)
  obtain ⟨t, ht_e₁⟩ := (isPlateaued_iff BV BW G).mp hG_plat e₁ he₁
  have ht_val : ‖walshTransform (p := p) BV BW G e₁ 0‖ ^ 2 =
      (Fintype.card V : ℝ) * (p : ℝ) ^ t := by
    have h0 := (isTPlateauedScalar_iff BV t _).mp ht_e₁ 0
    rw [← walshTransform_eq_scalarWalshTransform] at h0
    exact h0.resolve_left hnorm_e₁_pos
  have hG_tplat : IsTPlateaued (p := p) BV BW t G := by
    rw [isTPlateaued_def]
    intro b hb
    obtain ⟨s, hs_b⟩ := (isPlateaued_iff BV BW G).mp hG_plat b hb
    have hwb_eq : walshTransform (p := p) BV BW G b 0 = walshTransform (p := p) BV BW G e₁ 0 :=
      hthm.1 b hb
    have hs_val : ‖walshTransform (p := p) BV BW G e₁ 0‖ ^ 2 =
        (Fintype.card V : ℝ) * (p : ℝ) ^ s := by
      have h0 := (isTPlateauedScalar_iff BV s _).mp hs_b 0
      rw [← walshTransform_eq_scalarWalshTransform, hwb_eq] at h0
      exact h0.resolve_left hnorm_e₁_pos
    have hst : s = t := by
      have hpow_R : (p : ℝ) ^ (n + s) = (p : ℝ) ^ (n + t) := by
        have h1 := hs_val.symm.trans ht_val
        rw [hV, Nat.cast_pow, ← pow_add, ← pow_add] at h1
        exact h1
      have hpow_N : p ^ (n + s) = p ^ (n + t) := by exact_mod_cast hpow_R
      have hnt := Nat.pow_right_injective hp.one_lt hpow_N
      omega
    rwa [hst] at hs_b
  have hF_tplat : IsTPlateaued (p := p) BV BW t F :=
    (isTPlateaued_shift BV BW t F 0 (-a₀)).mp hG_tplat
  have hz_natAbs_sq : z₁.natAbs ^ 2 = p ^ (n + t) := by
    have hR : ((z₁.natAbs ^ 2 : ℕ) : ℝ) = ((p ^ (n + t) : ℕ) : ℝ) := by
      have hnorm_z₁ : ‖walshTransform (p := p) BV BW G e₁ 0‖ ^ 2 = ((z₁.natAbs ^ 2 : ℕ) : ℝ) := by
        rw [hz₁_eq, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hcast : (z₁ ^ 2 : ℤ) = ((z₁.natAbs ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_pow, Int.natAbs_sq]
        rw [← Int.cast_pow, hcast, Int.cast_natCast]
      have hpow_R : ((p ^ (n + t) : ℕ) : ℝ) = (Fintype.card V : ℝ) * (p : ℝ) ^ t := by
        rw [Nat.cast_pow, pow_add, hV, Nat.cast_pow]
      linarith [ht_val, hnorm_z₁, hpow_R]
    exact_mod_cast hR
  obtain ⟨hEven, hk_eq⟩ := even_and_eq_pow_of_sq_eq_prime_pow hp (n + t) z₁.natAbs hz_natAbs_sq
  have hm_le : m ≤ (n + t) / 2 := by
    have hdvd_nat : p ^ m ∣ z₁.natAbs := by
      rw [← hW]
      exact Int.natCast_dvd.mp hz₂_dvd
    rw [hk_eq] at hdvd_nat
    have hle_pow : p ^ m ≤ p ^ ((n + t) / 2) :=
      Nat.le_of_dvd (pow_pos hp.pos _) hdvd_nat
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_pow
  exact ⟨t, hF_tplat, hEven, hm_le⟩

/-- Specialization of `isTPlateaued_of_surjective_isAlmostBalanced_isPlateaued` to
`VecSpace p n → VecSpace p m`. -/
theorem cor_almostBalanced_plateaued_vecSpace {n m : ℕ}
    {F : VecSpace p n → VecSpace p m} (hsurj : Function.Surjective F)
    (hAB : IsAlmostBalanced (p := p) (vecDotPairing p n) (vecDotPairing p m) F)
    (hPlat : IsPlateaued (p := p) (vecDotPairing p n) (vecDotPairing p m) F) :
    ∃ t : ℕ, IsTPlateaued (p := p) (vecDotPairing p n) (vecDotPairing p m) t F ∧
      Even (n + t) ∧ m ≤ (n + t) / 2 :=
  isTPlateaued_of_surjective_isAlmostBalanced_isPlateaued (vecDotPairing p n) (vecDotPairing p m)
    (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h) (card_vecSpace p n) (card_vecSpace p m)
    hsurj hAB hPlat

end SurjectiveAlmostBalanced

/-! ### Surjectivity Criterion, Linear Perturbations, and Image Size Bounds -/

section SurjectivityAndImageBounds

private lemma neZero_p'' (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p''

variable {p : ℕ} [Fact p.Prime]

/-- Sufficient imbalance condition for surjectivity: if
$\mathrm{Nb}_F < \frac{|V|^2 / |W|}{|W| - 1}$ with nontrivial $W$, then $F$ is surjective. -/
theorem surjective_of_imbalance_lt
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W] [Nontrivial W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {F : V → W}
    (h : imbalance (p := p) BV BW F <
      ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) / ((Fintype.card W : ℝ) - 1)) :
    Function.Surjective F := by
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hW2 : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast Fintype.one_lt_card (α := W)
  have hW1pos : (0 : ℝ) < (Fintype.card W : ℝ) - 1 := by linarith
  have hrad_lt : (1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F <
      ((Fintype.card V : ℝ) / (Fintype.card W : ℝ)) ^ 2 := by
    have hcoeff : 1 - 1 / (Fintype.card W : ℝ) =
        ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) := by
      field_simp [hWpos.ne']
    rw [hcoeff]
    have hmul := mul_lt_mul_of_pos_left h (div_pos hW1pos hWpos)
    calc
      ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) * imbalance (p := p) BV BW F <
          ((Fintype.card W : ℝ) - 1) / (Fintype.card W : ℝ) *
            (((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) /
              ((Fintype.card W : ℝ) - 1)) := hmul
      _ = ((Fintype.card V : ℝ) / (Fintype.card W : ℝ)) ^ 2 := by
        field_simp [hWpos.ne', hW1pos.ne']
  have hsqrt_lt : Real.sqrt ((1 - 1 / (Fintype.card W : ℝ)) * imbalance (p := p) BV BW F) <
      (Fintype.card V : ℝ) / (Fintype.card W : ℝ) :=
    (Real.sqrt_lt' (div_pos hVpos hWpos)).mpr hrad_lt
  rw [surjective_iff_forall_preimageCard_pos]
  intro β
  have hlo := (preimageCard_bounds_imbalance BV BW hBW_right F β).1
  have hpos_R : (0 : ℝ) < (preimageCard F β : ℝ) := by linarith
  exact Nat.cast_pos.mp hpos_R

/-- Specialization of `surjective_of_imbalance_lt` to `VecSpace p n → VecSpace p m` ($m \ge 1$). -/
theorem thm_surj_vecSpace {n m : ℕ} (hm : 1 ≤ m) {F : VecSpace p n → VecSpace p m}
    (h : imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F <
      (p : ℝ) ^ (2 * n) / (p : ℝ) ^ m / ((p : ℝ) ^ m - 1)) :
    Function.Surjective F := by
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hcardW : 1 < Fintype.card (VecSpace p m) := by
    rw [card_vecSpace]
    calc
      1 = p ^ 0 := rfl
      _ < p ^ m := (Nat.pow_lt_pow_iff_right hp1).mpr (by omega)
  have hNontriv : Nontrivial (VecSpace p m) := Fintype.one_lt_card_iff_nontrivial.mp hcardW
  refine surjective_of_imbalance_lt (vecDotPairing p n) (vecDotPairing p m)
    (fun _ hy ↦ vecDotPairing_eq_zero_of_forall_right hy) ?_
  rw [card_vecSpace, card_vecSpace, Nat.cast_pow, Nat.cast_pow]
  convert h using 3
  ring

private def rowDotLin (p n m : ℕ) (M : Fin m → Fin n → ZMod p) :
    VecSpace p n →ₗ[ZMod p] VecSpace p m where
  toFun x i := M i ⬝ᵥ x
  map_add' x y := by ext i; exact dotProduct_add (M i) x y
  map_smul' c x := by ext i; exact dotProduct_smul c (M i) x

private lemma card_fiber_surjective_addMonoidHom {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [Fintype α] [DecidableEq β] (φ : α →+ β) (hφ : Function.Surjective φ) (y : β) :
    (Finset.univ.filter (fun x : α ↦ φ x = y)).card =
      (Finset.univ.filter (fun x : α ↦ φ x = 0)).card := by
  obtain ⟨x₀, hx₀⟩ := hφ y
  refine Finset.card_bij (fun x _ ↦ x - x₀) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_sub, hx, hx₀, sub_self]
  · intro x₁ _ x₂ _ hsub
    exact sub_left_inj.mp hsub
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨z + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right z x₀⟩
    rw [map_add, hz, zero_add, hx₀]

private lemma sum_comp_surjective_addMonoidHom {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [Fintype α] [Fintype β] (φ : α →+ β) (hφ : Function.Surjective φ) (g : β → ℝ) :
    (∑ x : α, g (φ x)) =
      ((Fintype.card α : ℝ) / (Fintype.card β : ℝ)) * ∑ y : β, g y := by
  classical
  have hβ_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hpart : (∑ x : α, g (φ x)) =
      ∑ y : β, ((Finset.univ.filter (fun x : α ↦ φ x = y)).card : ℝ) * g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x : α ↦ φ x = y), g (φ x) =
        ∑ _x ∈ Finset.univ.filter (fun x : α ↦ φ x = y), g y :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hc_const := card_fiber_surjective_addMonoidHom φ hφ
  simp_rw [hc_const] at hpart
  rw [← Finset.mul_sum] at hpart
  have hcard_tot : (Fintype.card α : ℝ) =
      ((Finset.univ.filter (fun x : α ↦ φ x = 0)).card : ℝ) * (Fintype.card β : ℝ) := by
    have hpart1 : (∑ _x : α, (1 : ℝ)) =
        ((Finset.univ.filter (fun x : α ↦ φ x = 0)).card : ℝ) * ∑ _y : β, (1 : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
        (fun _ _ ↦ Finset.mem_univ _)]
      simp_rw [Finset.sum_const, nsmul_eq_mul, mul_one, hc_const]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    simpa [Finset.sum_const, nsmul_eq_mul] using hpart1
  rw [hpart, hcard_tot]
  field_simp [hβ_pos.ne']

/-- For every $F : \mathrm{VecSpace}\,p\,n \to \mathrm{VecSpace}\,p\,m$, there exists an
$\mathbb{F}_p$-linear map $L$ such that $\mathrm{Nb}_{F + L} \le p^n - p^{n - m}$. -/
theorem exists_linearMap_imbalance_add_le_vecSpace {n m : ℕ}
    (F : VecSpace p n → VecSpace p m) :
    ∃ L : VecSpace p n →ₗ[ZMod p] VecSpace p m,
      imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) (fun x ↦ F x + L x) ≤
        (p : ℝ) ^ n - (p : ℝ) ^ n / (p : ℝ) ^ m := by
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos) m
  have hW_adj : ∀ (M : Fin m → Fin n → ZMod p) (b : VecSpace p m),
      walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m)
          (fun x ↦ F x + rowDotLin p n m M x) b 0 =
        walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F b
          (fun j : Fin n ↦ -∑ i : Fin m, b i * M i j) := fun M b ↦ by
    simp only [walshTransform_def, map_zero, LinearMap.zero_apply, sub_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    simp only [vecDotPairing_apply, dotProduct, rowDotLin, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib, sub_neg_eq_add]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_b : ∀ b ∈ Finset.univ.erase (0 : VecSpace p m),
      (∑ M : Fin m → Fin n → ZMod p,
        ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m)
          (fun x ↦ F x + rowDotLin p n m M x) b 0‖ ^ 2) =
      (Fintype.card (Fin m → Fin n → ZMod p) : ℝ) * (p : ℝ) ^ n := by
    intro b hb
    have hb_ne : b ≠ 0 := (Finset.mem_erase.mp hb).1
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb_ne
    let φ : (Fin m → Fin n → ZMod p) →+ VecSpace p n :=
      { toFun := fun M j ↦ -∑ i : Fin m, b i * M i j
        map_zero' := by ext j; simp
        map_add' := fun M₁ M₂ ↦ by
          ext j
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring }
    have hφ_surj : Function.Surjective φ := by
      intro a
      refine ⟨fun i j ↦ if i = i₀ then -(b i₀)⁻¹ * a j else 0, ?_⟩
      ext j
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hite : ∀ i : Fin m,
          b i * (if i = i₀ then -(b i₀)⁻¹ * a j else 0) =
            if i = i₀ then -(a j) else 0 := fun i ↦ by
        split_ifs with h
        · subst h
          calc
            b i * (-(b i)⁻¹ * a j) = -(b i * (b i)⁻¹) * a j := by ring
            _ = -1 * a j := by rw [mul_inv_cancel₀ hi₀]
            _ = -(a j) := by ring
        · simp
      simp_rw [hite]
      simp
    simp_rw [hW_adj]
    change (∑ M : Fin m → Fin n → ZMod p,
      ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F b (φ M)‖ ^ 2) = _
    rw [sum_comp_surjective_addMonoidHom φ hφ_surj
        (fun a ↦ ‖walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m) F b a‖ ^ 2),
      sum_normSq_walshTransform (vecDotPairing p n)
        (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h) (vecDotPairing p m) F b,
      card_vecSpace, Nat.cast_pow]
    have hpn_ne : (p : ℝ) ^ n ≠ 0 :=
      pow_ne_zero n (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos).ne'
    field_simp [hpn_ne]
  have havg : (∑ M : Fin m → Fin n → ZMod p,
      imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m)
        (fun x ↦ F x + rowDotLin p n m M x)) =
      ∑ _M : Fin m → Fin n → ZMod p, ((p : ℝ) ^ n - (p : ℝ) ^ n / (p : ℝ) ^ m) := by
    simp_rw [imbalance_def, card_vecSpace, Nat.cast_pow, ← Finset.sum_div]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hsum_b, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_vecSpace,
      nsmul_eq_mul, Nat.cast_sub (pow_pos (Fact.out : Nat.Prime p).pos m), Nat.cast_pow,
      Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hpm_pos.ne']
  have hne : (Finset.univ : Finset (Fin m → Fin n → ZMod p)).Nonempty := Finset.univ_nonempty
  obtain ⟨M, _, hM⟩ := Finset.exists_le_of_sum_le hne havg.le
  exact ⟨rowDotLin p n m M, hM⟩

/-- Polymorphic linear-perturbation bound: for any $F : V \to W$ between finite
$\mathbb{F}_p$-vector spaces with right-nondegenerate codomain pairing `BW`, there exists an
$\mathbb{F}_p$-linear map $L : V \to_{\mathbb{F}_p} W$ such that
$\mathrm{Nb}_{F + L} \le |V| - |V| / |W|$. -/
theorem exists_linearMap_imbalance_add_le
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    ∃ L : V →ₗ[ZMod p] W,
      imbalance (p := p) BV BW (fun x ↦ F x + L x) ≤
        (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / (Fintype.card W : ℝ) := by
  let n := Module.finrank (ZMod p) V
  let m := Module.finrank (ZMod p) W
  have hcardV : Fintype.card V = p ^ n := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := V)
  have hcardW : Fintype.card W = p ^ m := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := W)
  obtain ⟨eV⟩ := exists_linearEquiv_vecSpace p V hcardV
  obtain ⟨eW⟩ := exists_linearEquiv_vecSpace p W hcardW
  let ψ := rieszEquivOfRightNondeg eW BW hBW_right
  have hψ_pair : ∀ (b' : VecSpace p m) (y : W),
      vecDotPairing p m b' (eW y) = BW (ψ.symm b') y := by
    intro b' y
    have h1 := rieszEquivOfRightNondeg_symm_pairing eW BW hBW_right
      ((vecDotPairing p m b').comp eW.toLinearMap) y
    have hvec : (fun i ↦ ((vecDotPairing p m b').comp eW.toLinearMap)
        (eW.symm (Pi.single i 1))) = b' := by
      ext i
      simp [vecDotPairing_apply, dotProduct, Pi.single_apply]
    rw [hvec] at h1
    exact h1.symm
  have himb_trans : ∀ G : V → W,
      imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m)
          (fun x' ↦ eW (G (eV.symm x'))) =
        imbalance (p := p) BV BW G := fun G ↦ by
    have hwalsh : ∀ b' : VecSpace p m,
        walshTransform (p := p) (vecDotPairing p n) (vecDotPairing p m)
            (fun x' ↦ eW (G (eV.symm x'))) b' 0 =
          walshTransform (p := p) BV BW G (ψ.symm b') 0 := fun b' ↦ by
      simp only [walshTransform_def, map_zero, LinearMap.zero_apply, sub_zero]
      refine Fintype.sum_bijective eV.symm eV.symm.bijective _ _ fun x' ↦ ?_
      rw [hψ_pair]
    rw [imbalance_def, imbalance_def, card_vecSpace, hcardW, Nat.cast_pow]
    congr 1
    simp_rw [hwalsh]
    refine Finset.sum_bij (fun b' _ ↦ ψ.symm b') ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro b' hb'
      exact Finset.mem_erase.mpr
        ⟨fun h0 ↦ (Finset.mem_erase.mp hb').1 (ψ.symm.injective (by simpa using h0)),
          Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h; exact ψ.symm.injective h
    · intro b hb
      refine ⟨ψ b, Finset.mem_erase.mpr
        ⟨fun h0 ↦ (Finset.mem_erase.mp hb).1 (ψ.injective (by simpa using h0)),
          Finset.mem_univ _⟩, ψ.symm_apply_apply b⟩
  obtain ⟨L', hL'⟩ := exists_linearMap_imbalance_add_le_vecSpace (p := p)
    (fun x' ↦ eW (F (eV.symm x')))
  let L : V →ₗ[ZMod p] W := eW.symm.toLinearMap.comp (L'.comp eV.toLinearMap)
  refine ⟨L, ?_⟩
  have hfun : (fun x' : VecSpace p n ↦ eW (F (eV.symm x') + L (eV.symm x'))) =
      fun x' ↦ eW (F (eV.symm x')) + L' x' := by
    ext x' i
    simp [L]
  rw [← himb_trans (fun x ↦ F x + L x), hfun, hcardV, hcardW, Nat.cast_pow, Nat.cast_pow]
  exact hL'

/-- If $|V| = p^n$, $|W| = p^m$, and $2 m \le n$, then for every $F : V \to W$ there exists an
$\mathbb{F}_p$-linear map $L : V \to_{\mathbb{F}_p} W$ such that $F + L$ is surjective. -/
theorem exists_linearMap_surjective_add
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {n m : ℕ} (hV : Fintype.card V = p ^ n) (hW : Fintype.card W = p ^ m) (hmn : 2 * m ≤ n)
    (F : V → W) :
    ∃ L : V →ₗ[ZMod p] W, Function.Surjective (fun x ↦ F x + L x) := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    rw [pow_zero] at hW
    have hSub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hW.le
    exact ⟨0, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have hm1 : 1 ≤ m := by omega
    have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
    have hW_gt1 : 1 < Fintype.card W := by
      rw [hW]
      calc
        1 = p ^ 0 := rfl
        _ < p ^ m := (Nat.pow_lt_pow_iff_right hp1).mpr (by omega)
    have hNontriv : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hW_gt1
    obtain ⟨L, hL⟩ := exists_linearMap_imbalance_add_le BV BW hBW_right F
    refine ⟨L, surjective_of_imbalance_lt BV BW hBW_right (hL.trans_lt ?_)⟩
    rw [hV, hW, Nat.cast_pow, Nat.cast_pow]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
    have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1.le
    have hpm_gt1 : (1 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast (hW ▸ hW_gt1)
    have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := by linarith
    have hpm1_pos : (0 : ℝ) < (p : ℝ) ^ m - 1 := by linarith
    have hpn_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos hp_pos n
    have hsq_lt : ((p : ℝ) ^ m - 1) ^ 2 < (p : ℝ) ^ n := by
      calc
        ((p : ℝ) ^ m - 1) ^ 2 < ((p : ℝ) ^ m) ^ 2 := by nlinarith
        _ = (p : ℝ) ^ (2 * m) := by ring
        _ ≤ (p : ℝ) ^ n := pow_le_pow_right₀ hp_ge1 hmn
    rw [lt_div_iff₀ hpm1_pos, lt_div_iff₀ hpm_pos]
    have hlhs : ((p : ℝ) ^ n - (p : ℝ) ^ n / (p : ℝ) ^ m) * ((p : ℝ) ^ m - 1) * (p : ℝ) ^ m =
        (p : ℝ) ^ n * ((p : ℝ) ^ m - 1) ^ 2 := by
      field_simp [hpm_pos.ne']
    rw [hlhs, sq ((p : ℝ) ^ n)]
    exact mul_lt_mul_of_pos_left hsq_lt hpn_pos

/-- Specialization of `exists_linearMap_surjective_add` to `VecSpace p n → VecSpace p m` under
$2 m \le n$. -/
theorem exists_linearMap_surjective_add_vecSpace {n m : ℕ} (hmn : 2 * m ≤ n)
    (F : VecSpace p n → VecSpace p m) :
    ∃ L : VecSpace p n →ₗ[ZMod p] VecSpace p m, Function.Surjective (fun x ↦ F x + L x) :=
  exists_linearMap_surjective_add (vecDotPairing p n) (vecDotPairing p m)
    (fun _ h ↦ vecDotPairing_eq_zero_of_forall_right h)
    (card_vecSpace p n) (card_vecSpace p m) hmn F

/-- Real-division phrasing ($m \le n / 2$) of `exists_linearMap_surjective_add_vecSpace`. -/
theorem thm_everything_surjective_vecSpace {n m : ℕ} (hm : (m : ℝ) ≤ (n : ℝ) / 2)
    (F : VecSpace p n → VecSpace p m) :
    ∃ L : VecSpace p n →ₗ[ZMod p] VecSpace p m, Function.Surjective (fun x ↦ F x + L x) := by
  have h2m_R : ((2 * m : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact exists_linearMap_surjective_add_vecSpace (Nat.cast_le.mp h2m_R) F

/-- Image cardinality lower bound in terms of `imbalance`:
$|\mathrm{im}(F)| \ge \frac{|V|^2}{|V|^2 / |W| + \mathrm{Nb}_F}$. -/
theorem card_imageFinset_ge_div_imbalance
    {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    [Fintype V] [Fintype W] [DecidableEq W]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0) (F : V → W) :
    (Fintype.card V : ℝ) ^ 2 /
        ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) + imbalance (p := p) BV BW F) ≤
      ((imageFinset F).card : ℝ) := by
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hWpos : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr Fintype.card_pos
  have hdenom_pos : 0 < (Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) +
      imbalance (p := p) BV BW F :=
    add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos hVpos) hWpos) (imbalance_nonneg BV BW F)
  have hrad := imbalanceDefect_radicand_eq_sum_sq BV BW hBW_right F
  have hnn : 0 ≤ ((imageFinset F).card : ℝ) *
      ∑ β ∈ imageFinset F,
        ((preimageCard F β : ℝ) - (Fintype.card V : ℝ) / ((imageFinset F).card : ℝ)) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← hrad] at hnn
  rw [div_le_iff₀ hdenom_pos]
  have hid : ((imageFinset F).card : ℝ) *
        ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ) + imbalance (p := p) BV BW F) -
      (Fintype.card V : ℝ) ^ 2 =
      ((imageFinset F).card : ℝ) * imbalance (p := p) BV BW F -
        ((Fintype.card V : ℝ) ^ 2 / (Fintype.card W : ℝ)) *
          ((Fintype.card W : ℝ) - ((imageFinset F).card : ℝ)) := by
    field_simp [hWpos.ne']
    ring
  linarith

/-- Specialization of `card_imageFinset_ge_div_imbalance` to `VecSpace p n → VecSpace p m`. -/
theorem prop_imageset_vecSpace {n m : ℕ} (F : VecSpace p n → VecSpace p m) :
    (p : ℝ) ^ (2 * n) /
        ((p : ℝ) ^ (2 * n) / (p : ℝ) ^ m +
          imbalance (p := p) (vecDotPairing p n) (vecDotPairing p m) F) ≤
      ((imageFinset F).card : ℝ) := by
  have h := card_imageFinset_ge_div_imbalance (vecDotPairing p n) (vecDotPairing p m)
    (fun _ hy ↦ vecDotPairing_eq_zero_of_forall_right hy) F
  rw [card_vecSpace, card_vecSpace, Nat.cast_pow, Nat.cast_pow] at h
  convert h using 2 <;> ring

end SurjectivityAndImageBounds

/-! ### Preservation under Surjective $\mathbb{F}_p$-Linear Post-Composition -/

section SurjectiveLinearPostComposition

private lemma neZero_p''' (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p'''

variable {p : ℕ} [Fact p.Prime]

/-- Every surjective $\mathbb{F}_p$-linear map $L : W \to_{\mathbb{F}_p} U$ between finite
$\mathbb{F}_p$-spaces equipped with right-nondegenerate pairings `BW` and `BU` admits an injective
adjoint $L^* : U \to_{\mathbb{F}_p} W$ satisfying $\langle u, L y \rangle_U =
\langle L^* u, y \rangle_W$. -/
theorem exists_injective_adjoint_of_surjective
    {W U : Type*} [AddCommGroup W] [Module (ZMod p) W] [AddCommGroup U] [Module (ZMod p) U]
    [Finite W] [Finite U]
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    (BU : U →ₗ[ZMod p] U →ₗ[ZMod p] ZMod p)
    (hBU_right : ∀ z : U, (∀ u : U, BU u z = 0) → z = 0)
    {L : W →ₗ[ZMod p] U} (hL : Function.Surjective L) :
    ∃ Ladj : U →ₗ[ZMod p] W,
      Function.Injective Ladj ∧ ∀ (u : U) (y : W), BU u (L y) = BW (Ladj u) y := by
  let _ : Fintype W := Fintype.ofFinite W
  let m := Module.finrank (ZMod p) W
  have hcardW : Fintype.card W = p ^ m := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod p) (V := W)
  obtain ⟨eW⟩ := exists_linearEquiv_vecSpace p W hcardW
  let ψ := rieszEquivOfRightNondeg eW BW hBW_right
  let toCoord : U →ₗ[ZMod p] VecSpace p m :=
    { toFun := fun u i ↦ BU u (L (eW.symm (Pi.single i 1)))
      map_add' := fun u₁ u₂ ↦ by ext i; simp
      map_smul' := fun c u ↦ by ext i; simp }
  let Ladj : U →ₗ[ZMod p] W := ψ.symm.toLinearMap.comp toCoord
  have hadj : ∀ (u : U) (y : W), BU u (L y) = BW (Ladj u) y := fun u y ↦
    (rieszEquivOfRightNondeg_symm_pairing eW BW hBW_right ((BU u).comp L) y).symm
  have hBU_left := left_nondeg_of_right_nondeg BU hBU_right
  have hinj : Function.Injective Ladj := by
    intro u₁ u₂ hu
    have h0 : Ladj (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    have hu0 : u₁ - u₂ = 0 := by
      apply hBU_left
      intro z
      obtain ⟨y, rfl⟩ := hL z
      rw [hadj (u₁ - u₂) y, h0, map_zero, LinearMap.zero_apply]
    exact sub_eq_zero.mp hu0
  exact ⟨Ladj, hinj, hadj⟩

/-- Adjoint identity for `walshTransform` under post-composition $L \circ F$:
$W_{L \circ F}(u, a) = W_F(L^* u, a)$. -/
theorem walshTransform_comp_adjoint
    {V W U : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [AddCommGroup U] [Module (ZMod p) U] [Fintype V]
    (BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p)
    (BU : U →ₗ[ZMod p] U →ₗ[ZMod p] ZMod p)
    {L : W →ₗ[ZMod p] U} {Ladj : U →ₗ[ZMod p] W}
    (hadj : ∀ (u : U) (y : W), BU u (L y) = BW (Ladj u) y)
    (F : V → W) (u : U) (a : V) :
    walshTransform (p := p) BV BU (L ∘ F) u a =
      walshTransform (p := p) BV BW F (Ladj u) a := by
  simp only [walshTransform_def, Function.comp_apply, hadj]

/-- Single-amplitude $t$-plateauedness is preserved under post-composition with a surjective
$\mathbb{F}_p$-linear map. -/
theorem IsTPlateaued.comp_surjective_linearMap
    {V W U : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [AddCommGroup U] [Module (ZMod p) U]
    [Fintype V] [Finite W] [Finite U]
    {BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p}
    {BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p}
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {BU : U →ₗ[ZMod p] U →ₗ[ZMod p] ZMod p}
    (hBU_right : ∀ z : U, (∀ u : U, BU u z = 0) → z = 0)
    {t : ℕ} {F : V → W} (hF : IsTPlateaued (p := p) BV BW t F)
    {L : W →ₗ[ZMod p] U} (hL : Function.Surjective L) :
    IsTPlateaued (p := p) BV BU t (L ∘ F) := by
  obtain ⟨Ladj, hinj, hadj⟩ := exists_injective_adjoint_of_surjective BW hBW_right BU hBU_right hL
  rw [isTPlateaued_iff] at hF ⊢
  intro u hu a
  rw [walshTransform_comp_adjoint BV BW BU hadj F u a]
  exact hF (Ladj u) (fun h0 ↦ hu (hinj (by simpa using h0))) a

/-- Vectorial plateauedness is preserved under post-composition with a surjective
$\mathbb{F}_p$-linear map. -/
theorem IsPlateaued.comp_surjective_linearMap
    {V W U : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [AddCommGroup U] [Module (ZMod p) U]
    [Fintype V] [Finite W] [Finite U]
    {BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p}
    {BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p}
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {BU : U →ₗ[ZMod p] U →ₗ[ZMod p] ZMod p}
    (hBU_right : ∀ z : U, (∀ u : U, BU u z = 0) → z = 0)
    {F : V → W} (hF : IsPlateaued (p := p) BV BW F)
    {L : W →ₗ[ZMod p] U} (hL : Function.Surjective L) :
    IsPlateaued (p := p) BV BU (L ∘ F) := by
  obtain ⟨Ladj, hinj, hadj⟩ := exists_injective_adjoint_of_surjective BW hBW_right BU hBU_right hL
  rw [isPlateaued_iff] at hF ⊢
  intro u hu
  obtain ⟨s, hs⟩ := hF (Ladj u) (fun h0 ↦ hu (hinj (by simpa using h0)))
  refine ⟨s, ?_⟩
  rw [isTPlateauedScalar_iff] at hs ⊢
  intro a
  simpa only [← walshTransform_eq_scalarWalshTransform,
    walshTransform_comp_adjoint BV BW BU hadj F u a] using hs a

/-- Balancedness is preserved under post-composition with a surjective $\mathbb{F}_p$-linear map. -/
theorem IsBalanced.comp_surjective_linearMap
    {p : ℕ} {V W U : Type*} [Fintype V] [AddCommGroup W] [Module (ZMod p) W] [Fintype W]
    [DecidableEq W] [AddCommGroup U] [Module (ZMod p) U] [Fintype U] [DecidableEq U]
    {F : V → W} (hF : IsBalanced F) {L : W →ₗ[ZMod p] U} (hL : Function.Surjective L) :
    IsBalanced (L ∘ F) := by
  classical
  rw [isBalanced_iff_mul] at hF ⊢
  have hW_pos : 0 < Fintype.card W := Fintype.card_pos
  have hc_const := card_fiber_surjective_addMonoidHom L.toAddMonoidHom hL
  set c₀ := (Finset.univ.filter (fun w : W ↦ L w = 0)).card
  have hc_mul : c₀ * Fintype.card U = Fintype.card W := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := L) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hpart
    have hcongr : ∑ u : U, (Finset.univ.filter (fun w : W ↦ L w = u)).card = ∑ _u : U, c₀ :=
      Finset.sum_congr rfl fun u _ ↦ hc_const u
    rw [hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hpart
    exact hpart.symm
  intro u
  have hpre_u : preimageCard (L ∘ F) u =
      ∑ w ∈ Finset.univ.filter (fun w : W ↦ L w = u), preimageCard F w := by
    simp only [preimageCard_eq_card_filter, Function.comp_apply]
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨F x, h, rfl⟩, fun ⟨w, hw, hFx⟩ ↦ by rw [hFx, hw]⟩
    · intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  have hmul_W : preimageCard (L ∘ F) u * Fintype.card U * Fintype.card W =
      Fintype.card V * Fintype.card W := by
    calc
      preimageCard (L ∘ F) u * Fintype.card U * Fintype.card W =
          (∑ w ∈ Finset.univ.filter (fun w : W ↦ L w = u),
            preimageCard F w * Fintype.card W) * Fintype.card U := by
        rw [hpre_u, ← Finset.sum_mul]
        ring
      _ = (∑ _w ∈ Finset.univ.filter (fun w : W ↦ L w = u), Fintype.card V) * Fintype.card U := by
        congr 1; exact Finset.sum_congr rfl fun w _ ↦ hF w
      _ = c₀ * Fintype.card V * Fintype.card U := by
        rw [Finset.sum_const, smul_eq_mul, show (Finset.univ.filter (fun w : W ↦ L w = u)).card = c₀
          from hc_const u]
      _ = Fintype.card V * (c₀ * Fintype.card U) := by ring
      _ = Fintype.card V * Fintype.card W := by rw [hc_mul]
  exact Nat.eq_of_mul_eq_mul_right hW_pos hmul_W

/-- Surjectivity and almost balancedness are preserved under post-composition with a surjective
$\mathbb{F}_p$-linear map into a nontrivial codomain $U$. -/
theorem IsAlmostBalanced.comp_surjective_linearMap
    {V W U : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] [AddCommGroup U] [Module (ZMod p) U]
    [Fintype V] [Fintype W] [Fintype U] [DecidableEq W] [DecidableEq U] [Nontrivial U]
    {BV : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p}
    {BW : W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p}
    (hBW_right : ∀ y : W, (∀ b : W, BW b y = 0) → y = 0)
    {BU : U →ₗ[ZMod p] U →ₗ[ZMod p] ZMod p}
    (hBU_right : ∀ z : U, (∀ u : U, BU u z = 0) → z = 0)
    {F : V → W} (hsurj : Function.Surjective F)
    (hAB : IsAlmostBalanced (p := p) BV BW F)
    {L : W →ₗ[ZMod p] U} (hL : Function.Surjective L) :
    Function.Surjective (L ∘ F) ∧ IsAlmostBalanced (p := p) BV BU (L ∘ F) := by
  have hLF_surj : Function.Surjective (L ∘ F) := hL.comp hsurj
  refine ⟨hLF_surj, ?_⟩
  obtain ⟨Ladj, hinj, hadj⟩ := exists_injective_adjoint_of_surjective BW hBW_right BU hBU_right hL
  obtain ⟨u₁, hu₁⟩ := exists_ne (0 : U)
  have he₁ : Ladj u₁ ≠ 0 := fun h0 ↦ hu₁ (hinj (by simpa using h0))
  obtain ⟨hΞ, a₀, _, ha₀_eq⟩ := (isAlmostBalanced_iff BV BW F).mp hAB
  have him_card : (imageFinset F).card = Fintype.card W := by
    rw [(surjective_iff_imageFinset_eq_univ F).mp hsurj, Finset.card_univ]
  rw [him_card] at ha₀_eq
  let G : V → W := fun x ↦ F x + (-a₀)
  have hG_surj : Function.Surjective G := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (y + a₀)
    exact ⟨x, by simp [G, hx]⟩
  have hNontrivW : Nontrivial W := ⟨⟨Ladj u₁, 0, he₁⟩⟩
  have hG_def : imbalanceDefect (p := p) BV BW G = imbalanceDefect (p := p) BV BW F :=
    imbalanceDefect_add_const BV BW F (-a₀)
  have hG_pre0 : preimageCard G 0 = preimageCard F a₀ := by
    simpa [G] using preimageCard_add_const F (-a₀) 0
  have hG_pair := (zero_eq_imbalance_bound_iff_unique BV BW hBW_right hG_surj).mpr
    ⟨by rwa [hG_def], by rwa [hG_pre0, hG_def]⟩
  have hthm := surjective_isAlmostBalanced_zero_unique BV BW hBW_right hG_surj hG_pair.1
    hG_pair.2 he₁
  obtain ⟨z, hz_ne, hz_e₁⟩ := hthm.2.1 (Ladj u₁)
  have hLG_walsh : ∀ u : U, u ≠ 0 →
      walshTransform (p := p) BV BU (L ∘ G) u 0 = (z : ℂ) := fun u hu ↦ by
    rw [walshTransform_comp_adjoint BV BW BU hadj G u 0,
      hthm.1 (Ladj u) (fun h0 ↦ hu (hinj (by simpa using h0))), hz_e₁]
  have hU_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hU2 : (2 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.one_lt_card (α := U)
  have hU1_pos : (0 : ℝ) < (Fintype.card U : ℝ) - 1 := by linarith
  have hLG_surj : Function.Surjective (L ∘ G) := hL.comp hG_surj
  have hLG_imb : imbalance (p := p) BV BU (L ∘ G) =
      ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) * (z : ℝ) ^ 2 := by
    rw [imbalance_def]
    have hcongr : ∑ u ∈ Finset.univ.erase (0 : U),
        ‖walshTransform (p := p) BV BU (L ∘ G) u 0‖ ^ 2 =
        ∑ _u ∈ Finset.univ.erase (0 : U), (z : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hLG_walsh u (Finset.mem_erase.mp hu).1, ← Complex.ofReal_intCast, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  have hLG_def : imbalanceDefect (p := p) BV BU (L ∘ G) =
      ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) * |(z : ℝ)| := by
    rw [imbalanceDefect_of_surjective BV BU hLG_surj, hLG_imb]
    have hrad : (1 - 1 / (Fintype.card U : ℝ)) *
        (((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) * (z : ℝ) ^ 2) =
        (((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) * |(z : ℝ)|) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp [hU_pos.ne']
    rw [hrad, Real.sqrt_sq (mul_nonneg (div_nonneg hU1_pos.le hU_pos.le) (abs_nonneg _))]
  have hz_R_ne : (z : ℝ) ≠ 0 := by exact_mod_cast hz_ne
  have hLG_def_ne : imbalanceDefect (p := p) BV BU (L ∘ G) ≠ 0 := by
    rw [hLG_def]
    exact mul_ne_zero (div_ne_zero hU1_pos.ne' hU_pos.ne') (abs_ne_zero.mpr hz_R_ne)
  have hLG_pre0 : (preimageCard (L ∘ G) 0 : ℝ) =
      (Fintype.card V : ℝ) / (Fintype.card U : ℝ) +
        ((Fintype.card U : ℝ) - 1) / (Fintype.card U : ℝ) * (z : ℝ) := by
    have hfull := sum_walshTransform_zero_eq_card_mul BV BU hBU_right (L ∘ G)
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun u : U ↦ walshTransform (p := p) BV BU (L ∘ G) u 0) (Finset.mem_univ 0)
    rw [walshTransform_zero_zero] at hsplit
    have herase : (∑ u ∈ Finset.univ.erase (0 : U), walshTransform (p := p) BV BU (L ∘ G) u 0) =
        (((Fintype.card U : ℝ) - 1) * (z : ℝ) : ℝ) := by
      have hcongr : ∑ u ∈ Finset.univ.erase (0 : U), walshTransform (p := p) BV BU (L ∘ G) u 0 =
          ∑ _u ∈ Finset.univ.erase (0 : U), (z : ℂ) :=
        Finset.sum_congr rfl fun u hu ↦ hLG_walsh u (Finset.mem_erase.mp hu).1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      push_cast; rfl
    rw [herase] at hsplit
    have hR : (Fintype.card V : ℝ) + ((Fintype.card U : ℝ) - 1) * (z : ℝ) =
        (Fintype.card U : ℝ) * (preimageCard (L ∘ G) 0 : ℝ) := by
      have hC := hsplit.trans hfull
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_add] at hC
      have hC' : (((Fintype.card V : ℝ) + ((Fintype.card U : ℝ) - 1) * (z : ℝ) : ℝ) : ℂ) =
          (((Fintype.card U : ℝ) * (preimageCard (L ∘ G) 0 : ℝ) : ℝ) : ℂ) := by
        simpa using hC
      exact Complex.ofReal_injective hC'
    field_simp [hU_pos.ne']
    linarith
  have hLG_AB : IsAlmostBalanced (p := p) BV BU (L ∘ G) := by
    have himLG : (imageFinset (L ∘ G)).card = Fintype.card U := by
      rw [(surjective_iff_imageFinset_eq_univ (L ∘ G)).mp hLG_surj, Finset.card_univ]
    have h0_mem : (0 : U) ∈ imageFinset (L ∘ G) := by
      rw [(surjective_iff_imageFinset_eq_univ (L ∘ G)).mp hLG_surj]
      exact Finset.mem_univ 0
    rw [isAlmostBalanced_iff]
    refine ⟨hLG_def_ne, 0, h0_mem, ?_⟩
    rw [himLG, hLG_pre0, hLG_def]
    rcases lt_or_gt_of_ne hz_R_ne with hneg | hpos
    · left; rw [abs_of_neg hneg]; ring
    · right; rw [abs_of_pos hpos]
  have hLG_eq_shift : L ∘ G = fun x ↦ (L ∘ F) x + (- L a₀) := by
    ext x; simp [G, map_add, map_neg]
  rw [hLG_eq_shift] at hLG_AB
  exact (isAlmostBalanced_add_const BV BU (L ∘ F) (- L a₀)).mp hLG_AB

end SurjectiveLinearPostComposition

end Papers.arxiv_2410_00611
