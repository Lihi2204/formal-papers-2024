module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.Sifting
public import Papers.arxiv_2404_07180.AlmostPeriodicity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Density Increment Steps 5–6 and Quantitative Constants

This module formalizes Steps 5–6 of Proposition 11 in Luka Milićević's paper *Good bounds for sets
lacking skew corners* (`arXiv:2404.07180v1`) under standard Lean axioms, together with the explicit
quantitative density-increment constant `densIncConst = (2 : ℝ) ^ 220`:

1. **Step 5 (`step5_almost_periodicity`)**: applying `almost_periodicity_sub` to extract a regular
   sub-Bohr set `B' ⊆ (B.dilate ν).carrier` preserving the five-fold difference correlation.
2. **Step 6 (`step6_extract_increment`)**: combining `step5_almost_periodicity`, regularity column
   bounds, and `BohrSet.exists_translate_finAvg_ge` to construct `x₁, y₁` and dense
   `X'' ⊆ X_reg ∩ ({x₁} + B'.carrier)` on which `A_reg` has density at least
   `(1 + 2 ^ (-13 : ℤ)) * α`.
3. **Constants and basic bounds (`densIncConstNat`, `densIncConst`,
   `log_two_ge_eleven_sixteenths`)**.

## Main declarations

* `Papers.arxiv_2404_07180.step5_almost_periodicity`
* `Papers.arxiv_2404_07180.step6_extract_increment`
* `Papers.arxiv_2404_07180.densIncConstNat`, `Papers.arxiv_2404_07180.densIncConstNat_def`,
  `Papers.arxiv_2404_07180.densIncConst`, `Papers.arxiv_2404_07180.densIncConst_def`,
  `Papers.arxiv_2404_07180.one_le_densIncConst`, `Papers.arxiv_2404_07180.densIncConst_pos`,
  `Papers.arxiv_2404_07180.pow_le_densIncConst`,
  `Papers.arxiv_2404_07180.densIncConst_inv_le_zpow`,
  `Papers.arxiv_2404_07180.log_two_ge_eleven_sixteenths`

## Source correspondence

* Section 3, Step 5 (`main.tex` lines 705–717): `step5_almost_periodicity`.
* Section 3, Step 6 (`main.tex` lines 719–743): `step6_extract_increment`.
* Section 3, Proposition 11 (`main.tex` lines 437–446): `densIncConstNat`, `densIncConst`.

## Formalization Notes

None in this file.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Step 5: Applying Almost-Periodicity -/

section Step5AlmostPeriodicity

private lemma sAddImg {G : Type*} [Add G] [DecidableEq G] (t : G) (S : Finset G) :
    ({t} + S : Finset G) = S.image (t + ·) := by ext x; simp [Finset.mem_add]

private lemma sAddCard {G : Type*} [AddCommGroup G] [DecidableEq G] (t : G) (S : Finset G) :
    #({t} + S : Finset G) = #S := by
  rw [sAddImg, card_image_of_injective _ (add_right_injective t)]

private lemma neDiv {α : Type*} {S : Finset α} {b : ℝ} (hb : 0 ≤ b) (h : 0 < (#S : ℝ) / b) :
    S.Nonempty := card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by
  rcases hb.eq_or_lt with rfl | h0; · simp at h
  · exact (zero_mul b) ▸ (lt_div_iff₀ h0).mp h))

private lemma memLeAvg {α : Type*} {S : Finset α} (hS : S.Nonempty) {f : α → ℝ} {c : ℝ}
    (hc : c ≤ finAvg S f) : ∃ x ∈ S, c ≤ f x := by
  rw [finAvg_def, le_inv_mul_iff₀ (Nat.cast_pos.mpr hS.card_pos), ← nsmul_eq_mul,
    ← sum_const] at hc
  exact exists_le_of_sum_le hS hc

private lemma avgInd {α : Type*} [DecidableEq α] {B Z : Finset α} (hZ : Z ⊆ B) (hZne : Z.Nonempty)
    (f : α → ℝ) : finAvg B (fun z ↦ f z * setInd Z z) = ((#Z : ℝ) / (#B : ℝ)) * finAvg Z f := by
  rw [finAvg_def, finAvg_def, show ∑ z ∈ B, f z * setInd Z z = ∑ z ∈ Z, f z by
    rw [sum_congr rfl fun z _ ↦ (by by_cases hz : z ∈ Z <;> simp [hz] :
      f z * setInd Z z = if z ∈ Z then f z else 0), ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr hZ]]
  have hZp : (#Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hZne.card_pos.ne'; field_simp [hZp]

private lemma addSAdd {G : Type*} [AddSemigroup G] [DecidableEq G] {S : Finset G} {t₀ w a : G}
    (ha : a ∈ ({t₀} + S : Finset G)) : w + a ∈ ({w + t₀} + S : Finset G) := by
  rw [sAddImg, mem_image] at ha ⊢; obtain ⟨b, hb, rfl⟩ := ha; exact ⟨b, hb, add_assoc w t₀ b⟩

/-- **Step 5: Almost-periodicity application** (`main.tex` lines 706–717): produce a regular
Bohr set `B' ⊆ B.dilate ν` with five-fold correlation
`≥ (1 + 2 ^ (-10 : ℤ)) * α ^ 2 * β * γ * δ_μ`. -/
theorem step5_almost_periodicity {N : ℕ} [NeZero N] (B : BohrSet N)
    {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d) (hB_rad : B.radius ≤ 2)
    {μ ν α δ_μ : ℝ} (hν0 : 0 < ν) (hν_le1 : ν ≤ 1) (hα0 : 0 < α) (hδ_μ0 : 0 < δ_μ)
    (hreg_ν : (B.dilate ν).IsRegular) {x₀ y'₀ : ZMod N} {A : Finset (ZMod N × ZMod N)}
    {D Y Z : Finset (ZMod N)} (hD_sub : D ⊆ (B.dilate μ).carrier)
    (hY_sub : Y ⊆ (B.dilate μ).carrier) (hZ_sub : Z ⊆ (B.dilate ν).carrier)
    (hD_corr : ∀ u ∈ D, (1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ ≤
      finAvg (B.dilate μ).carrier (fun a ↦ finAvg B.carrier (fun b ↦
        setInd A (x₀ + a, b + u) * setInd A (x₀ + a, y'₀ + b))))
    {r' : ℕ}
    (hDYZ : (1 - (2 : ℝ) ^ (-12 : ℤ)) * ((#Y : ℝ) / (#(B.dilate μ).carrier : ℝ)) *
        ((#Z : ℝ) / (#(B.dilate ν).carrier : ℝ)) ≤
      finAvg (B.dilate μ).carrier (fun y ↦ finAvg (B.dilate ν).carrier (fun z ↦
        setInd D (y - z) * setInd Y y * setInd Z z)))
    (hβ_lb : (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ (#Y : ℝ) / (#(B.dilate μ).carrier : ℝ))
    (hγ_lb : (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' ≤ (#Z : ℝ) / (#(B.dilate ν).carrier : ℝ)) :
    let β := (#Y : ℝ) / (#(B.dilate μ).carrier : ℝ)
    let γ := (#Z : ℝ) / (#(B.dilate ν).carrier : ℝ)
    ∃ (B' : BohrSet N) (d' : ℕ),
      B'.IsRegular ∧ B'.carrier ⊆ (B.dilate ν).carrier ∧ 1 ≤ d' ∧ B'.rank ≤ d + d' ∧
      (B.dilate ν).radius * (2 : ℝ) ^ (-12 : ℤ) * β / (24 * (d : ℝ) ^ 3 * (d' : ℝ)) ≤
        B'.radius ∧
      (d' : ℝ) ≤ apConst * ((2 : ℝ) ^ (-12 : ℤ)) ^ (-4 : ℤ) *
        (Real.log (2 * β⁻¹)) ^ 3 * Real.log (2 * γ⁻¹) ∧
      (1 + (2 : ℝ) ^ (-10 : ℤ)) * α ^ 2 * β * γ * δ_μ ≤
        finAvg B'.carrier (fun w ↦ finAvg (B.dilate μ).carrier (fun y ↦
          finAvg (B.dilate ν).carrier (fun z ↦ finAvg (B.dilate μ).carrier (fun a ↦
            finAvg B.carrier (fun b ↦
              setInd A (x₀ + a, b + (y - z + w)) * setInd A (x₀ + a, y'₀ + b) *
                setInd Y y * setInd Z z))))) := by
  intro β γ; let Bμ := B.dilate μ; let Bν := B.dilate ν; let c₃ : ℝ := (2 : ℝ) ^ (-12 : ℤ)
  have hp : 0 < (1 / 2 : ℝ) * α ^ (2 * r') * δ_μ ^ r' := by positivity
  obtain ⟨B', d', hr', hs', hd'1, hrk', hrad', hd'u, herr⟩ := almost_periodicity_sub (ε := c₃) hd
    Bμ Bν hreg_ν hrank (by
      dsimp [Bν]; rw [BohrSet.radius_dilate_of_nonneg B hν0.le]
      exact (mul_le_of_le_one_left B.radius_nonneg hν_le1).trans hB_rad)
    (by dsimp [c₃]; norm_num) (by dsimp [c₃]; norm_num) hY_sub hZ_sub
    (neDiv (Nat.cast_nonneg _) (hp.trans_le hβ_lb))
    (neDiv (Nat.cast_nonneg _) (hp.trans_le hγ_lb))
    ((card_le_card hD_sub).trans (Nat.le_mul_of_pos_left _ zero_lt_two))
  refine ⟨B', d', hr', hs', hd'1, hrk', hrad', hd'u, ?_⟩; simp_rw [← setInd_def] at herr
  have hDlb : (1 - 2 * c₃) * β * γ ≤ finAvg B'.carrier (fun w ↦ finAvg Bμ.carrier (fun y ↦
      finAvg Bν.carrier (fun z ↦ setInd D (y - z + w) * setInd Y y * setInd Z z))) := by
    have h1 := (abs_le.mp herr).1
    change -(c₃ * β * γ) ≤ _ at h1
    dsimp [β, γ, Bμ, Bν] at *
    linarith
  have h5lb : ((1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ) * ((1 - 2 * c₃) * β * γ) ≤
      finAvg B'.carrier (fun w ↦ finAvg Bμ.carrier (fun y ↦ finAvg Bν.carrier (fun z ↦
        finAvg Bμ.carrier (fun a ↦ finAvg B.carrier (fun b ↦ setInd A (x₀ + a, b + (y - z + w)) *
          setInd A (x₀ + a, y'₀ + b) * setInd Y y * setInd Z z))))) := by
    refine (mul_le_mul_of_nonneg_left hDlb (by positivity)).trans ?_
    rw [← finAvg_const_mul]; refine finAvg_le_finAvg fun w _ ↦ ?_
    rw [← finAvg_const_mul]; refine finAvg_le_finAvg fun y _ ↦ ?_
    rw [← finAvg_const_mul]; refine finAvg_le_finAvg fun z _ ↦ ?_
    have hg : (1 + 1 / 512 : ℝ) * α ^ 2 * δ_μ * setInd D (y - z + w) ≤
        finAvg Bμ.carrier (fun a ↦ finAvg B.carrier (fun b ↦
          setInd A (x₀ + a, b + (y - z + w)) * setInd A (x₀ + a, y'₀ + b))) := by
      by_cases hu : y - z + w ∈ D
      · rw [setInd_of_mem hu, mul_one]; exact hD_corr _ hu
      · rw [setInd_of_notMem hu, mul_zero]; exact finAvg_nonneg fun _ _ ↦ finAvg_nonneg fun _ _ ↦
          mul_nonneg (setInd_nonneg _ _) (setInd_nonneg _ _)
    refine (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hg
      (mul_nonneg (setInd_nonneg Y y) (setInd_nonneg Z z)))).trans_eq ?_
    rw [← finAvg_mul_const]; refine finAvg_congr rfl fun a _ ↦ ?_
    rw [← finAvg_mul_const]; exact finAvg_congr rfl fun b _ ↦ by ring
  exact (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right (by dsimp [c₃]; norm_num :
    1 + (2 : ℝ) ^ (-10 : ℤ) ≤ (1 + 1 / 512 : ℝ) * (1 - 2 * c₃))
    (by positivity : 0 ≤ α ^ 2 * β * γ * δ_μ))).trans (le_of_eq_of_le (by ring) h5lb)

end Step5AlmostPeriodicity

/-! ### 2. Step 6: Extracting the Structured Density Increment -/

section Step6ExtractIncrement

/-- **Step 6: Extracting the density increment** (`main.tex` lines 719–743): from `step5`,
column bounds, `24 * d * μ ≤ (c₁ - c₁ ^ 2) * α`, `200 * d * (ν / μ) ≤ 2⁻¹⁴ * α * 2⁻¹⁴ * α⁴δ_reg`,
construct `x₁, y₁` and dense `X'' ⊆ X_reg ∩ ({x₁} + B'.carrier)` with relative density
`≥ (1 + 2 ^ (-13 : ℤ)) * α` on `X'' ×ˢ ({y₁} + B'.carrier)`. -/
theorem step6_extract_increment {N : ℕ} [NeZero N] (B : BohrSet N) (hB_reg : B.IsRegular)
    {d : ℕ} (hrank : B.rank ≤ d) {μ ν α δ_reg : ℝ} (hμ0 : 0 < μ) (hν0 : 0 < ν) (hν_le_μ : ν ≤ μ)
    (hα0 : 0 < α) (hδ0 : 0 < δ_reg) (hreg_μ : (B.dilate μ).IsRegular)
    {X_reg : Finset (ZMod N)} {A_reg : Finset (ZMod N × ZMod N)}
    (hA_sub : A_reg ⊆ X_reg ×ˢ B.carrier)
    (hcol_ub : ∀ x ∈ X_reg, vertDensity B.carrier A_reg x ≤ (1 + ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α)
    {x₀ y'₀ : ZMod N} (hy'₀ : y'₀ ∈ (B.dilate μ).carrier)
    (hδ_μ_lb : (α ^ 2 * δ_reg) / 8 ≤ finAvg (B.dilate μ).carrier (fun a ↦ setInd X_reg (x₀ + a)))
    (hμ_col : 24 * (d : ℝ) * μ ≤ ((2 : ℝ) ^ (-13 : ℤ) - ((2 : ℝ) ^ (-13 : ℤ)) ^ 2) * α)
    (hν_narrow : 200 * (d : ℝ) * (ν / μ) ≤ (2 : ℝ) ^ (-28 : ℤ) * α ^ 5 * δ_reg)
    {Y Z : Finset (ZMod N)} (hY_sub : Y ⊆ (B.dilate μ).carrier)
    (hZ_sub : Z ⊆ (B.dilate ν).carrier) (hY_ne : Y.Nonempty) (hZ_ne : Z.Nonempty)
    {B' : BohrSet N} (hB'_sub : B'.carrier ⊆ (B.dilate ν).carrier)
    (hcorr5 :
      let β := (#Y : ℝ) / (#(B.dilate μ).carrier : ℝ)
      let γ := (#Z : ℝ) / (#(B.dilate ν).carrier : ℝ)
      let δ_μ := finAvg (B.dilate μ).carrier (fun a ↦ setInd X_reg (x₀ + a))
      (1 + (2 : ℝ) ^ (-10 : ℤ)) * α ^ 2 * β * γ * δ_μ ≤
        finAvg B'.carrier (fun w ↦ finAvg (B.dilate μ).carrier (fun y ↦
          finAvg (B.dilate ν).carrier (fun z ↦ finAvg (B.dilate μ).carrier (fun a ↦
            finAvg B.carrier (fun b ↦
              setInd A_reg (x₀ + a, b + (y - z + w)) * setInd A_reg (x₀ + a, y'₀ + b) *
                setInd Y y * setInd Z z)))))) :
    ∃ (x₁ y₁ : ZMod N) (X'' : Finset (ZMod N)),
      X'' ⊆ X_reg ∩ ({x₁} + B'.carrier) ∧
      (2 : ℝ) ^ (-28 : ℤ) * α ^ 5 * δ_reg * (#B'.carrier : ℝ) ≤ (#X'' : ℝ) ∧
      (1 + (2 : ℝ) ^ (-13 : ℤ)) * α * (#X'' : ℝ) * (#({y₁} + B'.carrier) : ℝ) ≤
        (#(A_reg ∩ (X'' ×ˢ ({y₁} + B'.carrier))) : ℝ) := by
  classical
  let Bμ := B.dilate μ; let Bν := B.dilate ν; let c₁ : ℝ := (2 : ℝ) ^ (-13 : ℤ)
  let β := (#Y : ℝ) / (#Bμ.carrier : ℝ); let γ := (#Z : ℝ) / (#Bν.carrier : ℝ)
  let δ_μ := finAvg Bμ.carrier (fun a ↦ setInd X_reg (x₀ + a))
  have hβγp : 0 < β * γ := mul_pos (div_pos (Nat.cast_pos.mpr hY_ne.card_pos)
    (Nat.cast_pos.mpr Bμ.card_carrier_pos))
    (div_pos (Nat.cast_pos.mpr hZ_ne.card_pos) (Nat.cast_pos.mpr Bν.card_carrier_pos))
  let H : ZMod N → ZMod N → ℝ := fun y z ↦ finAvg B.carrier (fun b ↦ finAvg Bμ.carrier (fun a ↦
    finAvg B'.carrier (fun w ↦ setInd A_reg (x₀ + a, b + (y - z + w)) *
      setInd A_reg (x₀ + a, y'₀ + b))))
  have h5eq :
      finAvg B'.carrier (fun w ↦ finAvg Bμ.carrier (fun y ↦ finAvg Bν.carrier (fun z ↦
        finAvg Bμ.carrier (fun a ↦ finAvg B.carrier (fun b ↦
          setInd A_reg (x₀ + a, b + (y - z + w)) * setInd A_reg (x₀ + a, y'₀ + b) *
            setInd Y y * setInd Z z))))) = β * γ * finAvg (Y ×ˢ Z) (fun p ↦ H p.1 p.2) := by
    have hcm : finAvg B'.carrier (fun w ↦ finAvg Bμ.carrier (fun y ↦ finAvg Bν.carrier (fun z ↦
        finAvg Bμ.carrier (fun a ↦ finAvg B.carrier (fun b ↦
          setInd A_reg (x₀ + a, b + (y - z + w)) * setInd A_reg (x₀ + a, y'₀ + b) *
            setInd Y y * setInd Z z))))) = finAvg Bμ.carrier (fun y ↦
          finAvg Bν.carrier (fun z ↦ H y z * setInd Y y * setInd Z z)) := by
      rw [finAvg_comm B'.carrier Bμ.carrier]; refine finAvg_congr rfl fun y _ ↦ ?_
      rw [finAvg_comm B'.carrier Bν.carrier]; refine finAvg_congr rfl fun z _ ↦ ?_
      dsimp [H]; rw [finAvg_comm B.carrier Bμ.carrier, finAvg_comm B'.carrier Bμ.carrier,
        ← finAvg_mul_const, ← finAvg_mul_const]; refine finAvg_congr rfl fun a _ ↦ ?_
      rw [finAvg_comm B'.carrier B.carrier, ← finAvg_mul_const, ← finAvg_mul_const]
      exact finAvg_congr rfl fun b _ ↦ by rw [← finAvg_mul_const, ← finAvg_mul_const]
    rw [hcm]; simp_rw [show ∀ y, finAvg Bν.carrier (fun z ↦ H y z * setInd Y y * setInd Z z) =
      γ * (finAvg Z (fun z ↦ H y z) * setInd Y y) from fun y ↦ by
        rw [avgInd hZ_sub hZ_ne, finAvg_mul_const]]
    rw [finAvg_const_mul, avgInd hY_sub hY_ne, finAvg_product Y Z]; dsimp [β]; ring
  have hYZ : (1 + (2 : ℝ) ^ (-10 : ℤ)) * α ^ 2 * δ_μ ≤ finAvg (Y ×ˢ Z) (fun p ↦ H p.1 p.2) := by
    have h5' := hcorr5.trans_eq h5eq; dsimp [Bμ, Bν, β, γ, δ_μ] at *
    exact le_of_mul_le_mul_left (by nlinarith only [h5']) hβγp
  obtain ⟨⟨y₀, z₀⟩, _, hyz₀⟩ := memLeAvg (hY_ne.product hZ_ne) hYZ
  let gb : ZMod N → ℝ := fun b ↦ finAvg Bμ.carrier (fun a ↦ setInd A_reg (x₀ + a, y'₀ + b))
  let Ib : ZMod N → ℝ := fun b ↦ finAvg Bμ.carrier (fun a ↦ finAvg B'.carrier (fun w ↦
    setInd A_reg (x₀ + a, b + (y₀ - z₀ + w)) * setInd A_reg (x₀ + a, y'₀ + b)))
  let G := B.carrier.filter fun b ↦ (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 * δ_μ ≤ gb b
  have hBp : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hδ_μp : 0 < δ_μ := (by positivity : 0 < (α ^ 2 * δ_reg) / 8).trans_le hδ_μ_lb
  have hGI : (1 + (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * δ_μ ≤ (#B.carrier : ℝ)⁻¹ * ∑ b ∈ G, Ib b := by
    have hIle : ∀ b, Ib b ≤ gb b := fun _ ↦ finAvg_le_finAvg fun _ _ ↦ (finAvg_le_finAvg fun _ _ ↦
      mul_le_of_le_one_left (setInd_nonneg _ _) (setInd_le_one _ _)).trans_eq
      (finAvg_const B'.carrier_nonempty _)
    have havg : finAvg B.carrier Ib ≤ finAvg B.carrier
        (fun b ↦ (if b ∈ G then Ib b else 0) + (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 * δ_μ) :=
      finAvg_le_finAvg fun b hb ↦ by
        by_cases hbG : b ∈ G
        · simp only [hbG, ↓reduceIte]
          linarith [show 0 ≤ (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 * δ_μ by positivity]
        · simp only [hbG, ↓reduceIte, zero_add]
          exact (hIle b).trans (le_of_not_ge fun hge ↦ hbG (mem_filter.mpr ⟨hb, hge⟩))
    rw [finAvg_add, finAvg_const B.carrier_nonempty, finAvg_def, finAvg_def, ← sum_filter,
      show B.carrier.filter (· ∈ G) = G by
        rw [filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]] at havg
    change _ ≤ finAvg B.carrier Ib at hyz₀; rw [finAvg_def] at hyz₀
    linarith [havg, hyz₀, (by norm_num : (2 : ℝ) ^ (-10 : ℤ) = 2 * (2 : ℝ) ^ (-11 : ℤ))]
  have hGne : G.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty.mp hemp, sum_empty, mul_zero] at hGI
    linarith [(by positivity : 0 < (1 + (2 : ℝ) ^ (-11 : ℤ)) * α ^ 2 * δ_μ)]
  have hGg : (#B.carrier : ℝ)⁻¹ * ∑ b ∈ G, gb b ≤ (1 + c₁) * α * δ_μ := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ finAvg_nonneg fun _ _ ↦ setInd_nonneg _ _) (inv_nonneg.mpr hBp.le)).trans ?_
    rw [← finAvg_def]; dsimp only [gb, δ_μ]
    rw [finAvg_comm B.carrier Bμ.carrier, ← finAvg_const_mul]; refine finAvg_le_finAvg fun a _ ↦ ?_
    by_cases hxa : x₀ + a ∈ X_reg
    · rw [setInd_of_mem hxa, mul_one, finAvg_congr rfl fun b _ ↦ by rw [add_comm y'₀ b]]
      have hub := (abs_le.mp (BohrSet.abs_finAvg_shift_sub_le B hB_reg hμ0.le hy'₀
        (fun b ↦ setInd A_reg (x₀ + a, b)) (fun _ ↦ abs_setInd_le_one _ _))).2
      rw [← vertDensity_def] at hub
      have h24 : 24 * μ * (B.rank : ℝ) ≤ (c₁ - c₁ ^ 2) * α :=
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity)).trans
          ((by ring : 24 * μ * (d : ℝ) = 24 * (d : ℝ) * μ).trans_le hμ_col)
      linarith [hcol_ub (x₀ + a) hxa]
    · rw [setInd_of_notMem hxa, mul_zero, finAvg_def, sum_eq_zero, mul_zero]
      exact fun _ _ ↦ setInd_of_notMem fun hm ↦ hxa (mem_product.mp (hA_sub hm)).1
  have hGsum : ∑ b ∈ G, (1 + (2 : ℝ) ^ (-12 : ℤ)) * α * gb b ≤ ∑ b ∈ G, Ib b := by
    refine le_of_mul_le_mul_left (a := (#B.carrier : ℝ)⁻¹) ?_ (inv_pos.mpr hBp)
    rw [← mul_sum, ← mul_assoc, mul_comm (#B.carrier : ℝ)⁻¹, mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left hGg (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right
      (by dsimp [c₁]; norm_num : (1 + (2 : ℝ) ^ (-12 : ℤ)) * (1 + c₁) ≤ 1 + (2 : ℝ) ^ (-11 : ℤ))
      (by positivity : 0 ≤ α ^ 2 * δ_μ)]
  obtain ⟨b₀, hb₀G, hb₀⟩ := exists_le_of_sum_le hGne hGsum
  let Xt := Bμ.carrier.filter fun a ↦ (x₀ + a, y'₀ + b₀) ∈ A_reg
  let δ' : ℝ := finAvg Bμ.carrier (setInd Xt)
  have hmem : ∀ a ∈ Bμ.carrier, setInd A_reg (x₀ + a, y'₀ + b₀) = setInd Xt a := fun a ha ↦ by
    by_cases hm : (x₀ + a, y'₀ + b₀) ∈ A_reg
    · rw [setInd_of_mem hm, setInd_of_mem (mem_filter.mpr ⟨ha, hm⟩)]
    · rw [setInd_of_notMem hm, setInd_of_notMem (S := Xt) fun hf ↦ hm (mem_filter.mp hf).2]
  have hgb₀ : gb b₀ = δ' := finAvg_congr rfl hmem
  have hδ'lb : (2 : ℝ) ^ (-14 : ℤ) * α ^ 4 * δ_reg ≤ δ' :=
    ((by norm_num; ring : (2 : ℝ) ^ (-14 : ℤ) * α ^ 4 * δ_reg =
      (2 : ℝ) ^ (-11 : ℤ) * α ^ 2 * ((α ^ 2 * δ_reg) / 8)).trans_le
      (mul_le_mul_of_nonneg_left hδ_μ_lb (by positivity))).trans (hgb₀ ▸ (mem_filter.mp hb₀G).2)
  let w₀ : ZMod N := y₀ - z₀ + b₀
  let colB' : ZMod N → ℝ := fun a ↦ finAvg B'.carrier (fun w ↦ setInd A_reg (x₀ + a, w₀ + w))
  have hIb₀ : Ib b₀ = finAvg Bμ.carrier (fun a ↦ setInd Xt a * colB' a) :=
    finAvg_congr rfl fun a ha ↦ by
      dsimp only [Ib, colB']; rw [← finAvg_const_mul]; refine finAvg_congr rfl fun w _ ↦ ?_
      rw [show b₀ + (y₀ - z₀ + w) = w₀ + w by dsimp [w₀]; abel, mul_comm, hmem a ha]
  let Xt' := Xt.filter fun a ↦ (1 + c₁) * α ≤ colB' a
  have hXt' : c₁ * α * δ' ≤ finAvg Bμ.carrier (setInd Xt') := by
    have havg : finAvg Bμ.carrier (fun a ↦ setInd Xt a * colB' a) ≤
        finAvg Bμ.carrier (fun a ↦ setInd Xt' a + (1 + c₁) * α * setInd Xt a) :=
      finAvg_le_finAvg fun a _ ↦ by
        have hle1 : colB' a ≤ 1 := (finAvg_le_finAvg fun _ _ ↦ setInd_le_one _ _).trans_eq
          (finAvg_const B'.carrier_nonempty 1)
        by_cases ha1 : a ∈ Xt
        · rw [setInd_of_mem ha1, one_mul, mul_one]; by_cases ha2 : a ∈ Xt'
          · rw [setInd_of_mem ha2]; linarith [hle1, (by positivity : 0 ≤ (1 + c₁) * α)]
          · rw [setInd_of_notMem ha2, zero_add]
            exact le_of_not_ge fun hge ↦ ha2 (mem_filter.mpr ⟨ha1, hge⟩)
        · rw [setInd_of_notMem ha1, setInd_of_notMem (S := Xt') fun hf ↦
            ha1 (filter_subset _ _ hf)]; ring_nf; exact le_rfl
    rw [finAvg_add, finAvg_const_mul, ← hIb₀] at havg; rw [hgb₀] at hb₀; dsimp only [δ'] at *
    have hc : (1 + (2 : ℝ) ^ (-12 : ℤ)) - (1 + c₁) = c₁ := by dsimp [c₁]; norm_num
    linarith [hb₀, havg, show (1 + (2 : ℝ) ^ (-12 : ℤ)) * α * δ' - (1 + c₁) * α * δ' =
      c₁ * α * δ' by rw [← hc]; ring]
  have hνμp : 0 < ν / μ := div_pos hν0 hμ0
  have hδ'p : 0 < δ' := (by positivity : 0 < (2 : ℝ) ^ (-14 : ℤ) * α ^ 4 * δ_reg).trans_le hδ'lb
  have hnar : 200 * (Bμ.rank : ℝ) * (ν / μ) ≤ (2 : ℝ) ^ (-14 : ℤ) * α * δ' :=
    (((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank :
      (Bμ.rank : ℝ) ≤ d) (by norm_num)) hνμp.le).trans hν_narrow).trans_eq (by
        rw [(by norm_num : (2 : ℝ) ^ (-28 : ℤ) = (2 : ℝ) ^ (-14 : ℤ) * (2 : ℝ) ^ (-14 : ℤ))]
        ring : (2 : ℝ) ^ (-28 : ℤ) * α ^ 5 * δ_reg =
          (2 : ℝ) ^ (-14 : ℤ) * α * ((2 : ℝ) ^ (-14 : ℤ) * α ^ 4 * δ_reg))).trans
      (mul_le_mul_of_nonneg_left hδ'lb (by positivity))
  obtain ⟨t₀, _, ht₀⟩ := Bμ.exists_translate_finAvg_ge hreg_μ
    (fun a _ ↦ ⟨setInd_nonneg Xt' a, setInd_le_one Xt' a⟩) hXt' hνμp ((div_le_one hμ0).mpr hν_le_μ)
    (by positivity) hnar B'.carrier_nonempty (by
      dsimp only [Bμ]; rw [B.dilate_dilate hμ0.le hνμp.le, div_mul_cancel₀ _ hμ0.ne']
      exact hB'_sub)
  let Xt'' := Xt' ∩ ({t₀} + B'.carrier); let X'' := Xt''.image (x₀ + ·)
  have hXc : #X'' = #Xt'' := card_image_of_injective _ (add_right_injective x₀)
  have hB'p : (0 : ℝ) < #B'.carrier := Nat.cast_pos.mpr B'.card_carrier_pos
  refine ⟨x₀ + t₀, w₀, X'', ?_, ?_, ?_⟩
  · intro u hu; obtain ⟨a, ha, rfl⟩ := mem_image.mp hu; obtain ⟨ha1, ha2⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨(mem_product.mp (hA_sub (mem_filter.mp (filter_subset _ _ ha1)).2)).1,
      addSAdd ha2⟩
  · rw [hXc]; rw [finAvg_setInd_eq_div, sAddCard, le_div_iff₀ hB'p] at ht₀
    have hc : c₁ - (2 : ℝ) ^ (-14 : ℤ) = (2 : ℝ) ^ (-14 : ℤ) := by dsimp [c₁]; norm_num
    have h1 : (2 : ℝ) ^ (-14 : ℤ) * α * δ' * (#B'.carrier : ℝ) ≤ (#Xt'' : ℝ) := by
      dsimp [Xt'']; linarith [ht₀, show (c₁ * α * δ' - (2 : ℝ) ^ (-14 : ℤ) * α * δ') *
        (#B'.carrier : ℝ) = (2 : ℝ) ^ (-14 : ℤ) * α * δ' * (#B'.carrier : ℝ) by rw [← hc]; ring]
    exact ((by
      rw [(by norm_num : (2 : ℝ) ^ (-28 : ℤ) = (2 : ℝ) ^ (-14 : ℤ) * (2 : ℝ) ^ (-14 : ℤ))]; ring :
      (2 : ℝ) ^ (-28 : ℤ) * α ^ 5 * δ_reg * (#B'.carrier : ℝ) =
      (2 : ℝ) ^ (-14 : ℤ) * α * ((2 : ℝ) ^ (-14 : ℤ) * α ^ 4 * δ_reg) * (#B'.carrier : ℝ)).trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδ'lb (by positivity)) hB'p.le)).trans h1
  · rw [sAddCard, hXc]
    have htot : ∑ _a ∈ Xt'', (1 + c₁) * α * (#B'.carrier : ℝ) ≤
        ∑ a ∈ Xt'', ∑ v ∈ ({w₀} + B'.carrier : Finset (ZMod N)), setInd A_reg (x₀ + a, v) :=
      sum_le_sum fun a ha ↦ by
        have hc := (mem_filter.mp (mem_of_mem_inter_left ha)).2; dsimp [colB'] at hc
        rw [finAvg_def, le_inv_mul_iff₀ hB'p, mul_comm (#B'.carrier : ℝ)] at hc
        exact hc.trans_eq (by rw [sAddImg, sum_image (fun _ _ _ _ h ↦ add_left_cancel h)])
    rw [sum_const, nsmul_eq_mul] at htot
    have hps : (∑ a ∈ Xt'', ∑ v ∈ ({w₀} + B'.carrier : Finset (ZMod N)), setInd A_reg (x₀ + a, v)) =
        (#(A_reg ∩ (X'' ×ˢ ({w₀} + B'.carrier))) : ℝ) := by
      rw [← sum_setInd_eq_card_inter (X'' ×ˢ ({w₀} + B'.carrier)) A_reg, sum_product]
      dsimp [X'']; rw [sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
    linarith [htot, hps]

end Step6ExtractIncrement

/-! ### 3. Quantitative Constants and Shared Numerical Bounds -/

section Constants

/-- Explicit natural exponent `2 ^ 220` governing Proposition 11 (`density_increment_sub`). -/
def densIncConstNat : ℕ := 2 ^ 220

/-- Definitional unfolding of `densIncConstNat`. -/
theorem densIncConstNat_def : densIncConstNat = 2 ^ 220 := by rfl

/-- Explicit real constant `(2 : ℝ) ^ 220` in Proposition 11 (`density_increment_sub`). -/
def densIncConst : ℝ := (densIncConstNat : ℝ)

/-- Definitional unfolding of `densIncConst`. -/
theorem densIncConst_def : densIncConst = (2 : ℝ) ^ 220 := by
  rw [densIncConst, densIncConstNat, Nat.cast_pow, Nat.cast_ofNat]

/-- Lower bound `1 ≤ densIncConst`. -/
theorem one_le_densIncConst : 1 ≤ densIncConst := by
  rw [densIncConst_def]; exact one_le_pow₀ one_le_two

/-- Strict positivity `0 < densIncConst`. -/
theorem densIncConst_pos : 0 < densIncConst := zero_lt_one.trans_le one_le_densIncConst

/-- For `k ≤ 220`, `(2 : ℝ) ^ k ≤ densIncConst`. -/
theorem pow_le_densIncConst {k : ℕ} (hk : k ≤ 220) : (2 : ℝ) ^ k ≤ densIncConst :=
  densIncConst_def ▸ pow_le_pow_right₀ one_le_two hk

/-- For `k ≤ 220`, `densIncConst⁻¹ ≤ (2 : ℝ) ^ (-(k : ℤ))`. -/
theorem densIncConst_inv_le_zpow {k : ℕ} (hk : k ≤ 220) :
    densIncConst⁻¹ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [densIncConst_def, ← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ one_le_two (by omega)

/-- Elementary lower bound `11 / 16 ≤ Real.log 2`. -/
theorem log_two_ge_eleven_sixteenths : 11 / 16 ≤ Real.log 2 := by
  have hexp1 : Real.exp 1 < 68 / 25 := Real.exp_one_lt_d9.trans (by norm_num)
  have h16 : (Real.exp (11 / 16)) ^ 16 < (2 : ℝ) ^ 16 := by
    rw [← Real.exp_nat_mul, show (16 : ℕ) * (11 / 16 : ℝ) = (11 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ hexp1 (Real.exp_nonneg 1) (by decide)).trans (by norm_num)
  exact (Real.le_log_iff_exp_le zero_lt_two).mpr (lt_of_pow_lt_pow_left₀ 16 zero_le_two h16).le

end Constants

end Papers.arxiv_2404_07180
