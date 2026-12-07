module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Papers.arxiv_2404_07180.BohrRegularity
public import Papers.arxiv_2404_07180.GowersHolder
public import Papers.arxiv_2404_07180.Imbalance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-!
# One-Dimensional Kelley–Meka Sifting and Varnavides Reduction for Six-Point Configurations

Formalizes the 1D Kelley–Meka sifting dichotomy (`km1d_sifting_or_increment`) on regular Bohr sets
of `ZMod N` (`Odd N`), affine `ThreeAPFree` transfer (`threeAPFree_image_sub`,
`isUnit_two_zmod_of_odd`), Varnavides supersaturation (`exists_many_threeAP_of_roth_bound`),
and the Corollary 2 reduction in `arXiv:2404.07180v2`.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Affine and Modular Preservation of `ThreeAPFree` -/

section ThreeAPFreeTransfer

/-- Right translation of a `Finset` in an additive commutative group preserves `ThreeAPFree`. -/
theorem threeAPFree_image_add_right {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (hA : ThreeAPFree (A : Set G)) (t : G) :
    ThreeAPFree ((A.image (· + t) : Finset G) : Set G) := by
  rw [Finset.coe_image]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ h
  have hac : a + c = 2 • b := add_right_cancel (b := 2 • t) (by
    simpa only [two_smul] using show (a + c) + (t + t) = b + b + (t + t) by
      calc (a + c) + (t + t) = (a + t) + (c + t) := by abel
        _ = (b + t) + (b + t) := h
        _ = b + b + (t + t) := by abel)
  rw [hA ha hb hc (by simpa only [two_smul] using hac)]

/-- Subtraction of a fixed shift on a `Finset` preserves `ThreeAPFree`. -/
theorem threeAPFree_image_sub {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (hA : ThreeAPFree (A : Set G)) (t : G) :
    ThreeAPFree ((A.image (· - t) : Finset G) : Set G) := by
  simpa [sub_eq_add_neg] using threeAPFree_image_add_right hA (-t)

/-- Left multiplication by a unit in a commutative ring preserves `ThreeAPFree`. -/
theorem threeAPFree_image_mul_of_isUnit {R : Type*} [CommRing R] {A : Set R} {u : R}
    (hu : IsUnit u) (hA : ThreeAPFree A) : ThreeAPFree ((u * ·) '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ h
  rw [hA ha hb hc (hu.mul_right_inj.mp (by linear_combination h))]

/-- Preimage under left multiplication by a unit in a commutative ring preserves `ThreeAPFree`. -/
theorem threeAPFree_preimage_mul_of_isUnit {R : Type*} [CommRing R] {A : Set R} {u : R}
    (hu : IsUnit u) (hA : ThreeAPFree A) : ThreeAPFree ((u * ·) ⁻¹' A) :=
  fun _ ha _ hb _ hc h ↦ hu.mul_right_inj.mp (hA ha hb hc (by linear_combination u * h))

/-- When `N` is odd, `2 : ZMod N` is a unit in `ZMod N`. -/
theorem isUnit_two_zmod_of_odd {N : ℕ} (hN : Odd N) : IsUnit (2 : ZMod N) := by
  simpa using ZMod.isUnit_prime_of_not_dvd Nat.prime_two hN.not_two_dvd_nat

private lemma two_mul_inv_two_zmod {N : ℕ} (hN : Odd N) : (2 : ZMod N) * (2 : ZMod N)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_two_zmod_of_odd hN)
private lemma inv_two_mul_two_zmod {N : ℕ} (hN : Odd N) : (2 : ZMod N)⁻¹ * (2 : ZMod N) = 1 :=
  ZMod.inv_mul_of_unit _ (isUnit_two_zmod_of_odd hN)

/-- Affine rescaling `z ↦ (2 : ZMod N)⁻¹ * (z - x₀)` when `Odd N` preserves `ThreeAPFree`. -/
theorem threeAPFree_image_inv_two_mul_sub {N : ℕ} (hN : Odd N) {A : Finset (ZMod N)}
    (hA : ThreeAPFree (A : Set (ZMod N))) (x₀ : ZMod N) :
    ThreeAPFree
      ((A.image (fun z ↦ (2 : ZMod N)⁻¹ * (z - x₀)) : Finset (ZMod N)) : Set (ZMod N)) := by
  rw [show A.image (fun z ↦ (2 : ZMod N)⁻¹ * (z - x₀)) =
    (A.image (· - x₀)).image (fun x ↦ (2 : ZMod N)⁻¹ * x) by rw [Finset.image_image]; rfl,
    Finset.coe_image]
  exact threeAPFree_image_mul_of_isUnit
    (IsUnit.of_mul_eq_one (2 : ZMod N) (inv_two_mul_two_zmod hN)) (threeAPFree_image_sub hA _)

theorem threeAPFree_zmod_image_of_subset_Icc {n : ℕ} {B : Finset ℤ}
    (hB : B ⊆ Finset.Icc (1 : ℤ) n) (hfree : ThreeAPFree (B : Set ℤ)) :
    ThreeAPFree ((B.image (Int.cast : ℤ → ZMod (2 * n + 1)) : Finset (ZMod (2 * n + 1))) :
      Set (ZMod (2 * n + 1))) ∧ #(B.image (Int.cast : ℤ → ZMod (2 * n + 1))) = #B := by
  have hz : ∀ d : ℤ, -(2 * (n : ℤ)) ≤ d → d ≤ 2 * (n : ℤ) → ((2 * n + 1 : ℕ) : ℤ) ∣ d → d = 0 := by
    rintro d hdl hdu ⟨k, rfl⟩; push_cast at hdl hdu
    rcases lt_trichotomy k 0 with hk | rfl | hk <;>
      [nlinarith [Int.le_sub_one_of_lt hk]; simp; nlinarith]
  refine ⟨?_, Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_⟩
  · rw [Finset.coe_image]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ h
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hB ha); obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hB hb)
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hB hc)
    have := hz ((b + b) - (a + c)) (by omega) (by omega)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub (a + c) (b + b) (2 * n + 1)).mp
        (by simpa [Int.cast_add] using h))
    rw [hfree ha hb hc (by omega)]
  · obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hB hx); obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hB hy)
    have := hz (y - x) (by omega) (by omega)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub x y (2 * n + 1)).mp hxy)
    omega
end ThreeAPFreeTransfer
/-! ### 2. One-Dimensional Kelley–Meka Steps 1–4 on Regular Bohr Sets -/
section KelleyMeka1D

private lemma abs_finAvg_le_of_le {α : Type*} (S : Finset α) (f : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ S, |f x| ≤ M) : |finAvg S f| ≤ M :=
  S.eq_empty_or_nonempty.elim (fun h ↦ by simpa [h] using hM) fun hS ↦
    (abs_finAvg_le_finAvg_abs S f).trans ((finAvg_le_finAvg hf).trans_eq (finAvg_const hS M))

private lemma setInd_image_sub {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (x₀ w : G) : setInd (A.image (· - x₀)) w = setInd A (x₀ + w) := by
  have hiff : w ∈ A.image (· - x₀) ↔ x₀ + w ∈ A := Finset.mem_image.trans
    ⟨by rintro ⟨z, hz, rfl⟩; simpa [add_sub_cancel] using hz, fun h ↦ ⟨x₀ + w, h, by abel⟩⟩
  by_cases h : x₀ + w ∈ A <;> simp [hiff, h]

private lemma setInd_image_inv_two_mul_sub {N : ℕ} (hN : Odd N) (A : Finset (ZMod N))
    (x₀ w : ZMod N) :
    setInd (A.image (fun z ↦ (2 : ZMod N)⁻¹ * (z - x₀))) w = setInd A (x₀ + 2 * w) := by
  have hiff : w ∈ A.image (fun z ↦ (2 : ZMod N)⁻¹ * (z - x₀)) ↔ x₀ + 2 * w ∈ A :=
    Finset.mem_image.trans ⟨by rintro ⟨z, hz, rfl⟩; rwa [show x₀ + 2 * ((2 : ZMod N)⁻¹ * (z - x₀))
        = z by linear_combination (z - x₀) * two_mul_inv_two_zmod hN],
      fun h ↦ ⟨x₀ + 2 * w, h, by linear_combination w * inv_two_mul_two_zmod hN⟩⟩
  by_cases h : x₀ + 2 * w ∈ A <;> simp [hiff, h]

/-- Deterministic subset-size reduction preserving average weight: if `∑ y ∈ Y, w y ≥ c * #Y`,
then for any `k : ℕ` there exists `Y' ⊆ Y` of cardinality `min #Y k` with
`∑ y ∈ Y', w y ≥ c * #Y'`. -/
theorem exists_subset_card_le_preserve_avg {α : Type*} (Y : Finset α)
    (w : α → ℝ) (c : ℝ) (k : ℕ) (hc : c * (#Y : ℝ) ≤ ∑ y ∈ Y, w y) :
    ∃ Y' ⊆ Y, #Y' = min #Y k ∧ c * (#Y' : ℝ) ≤ ∑ y ∈ Y', w y := by
  classical
  suffices ∀ m : ℕ, ∀ S : Finset α, #S = m → c * (#S : ℝ) ≤ ∑ y ∈ S, w y →
      ∃ Y' ⊆ S, #Y' = min m k ∧ c * (#Y' : ℝ) ≤ ∑ y ∈ Y', w y from this #Y Y rfl hc
  intro m; induction m with
  | zero => intro _ _ _; exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ m ih =>
    intro S hS hcS; rcases le_or_gt (m + 1) k with hmk | hkm
    · exact ⟨S, Subset.rfl, by rw [hS, min_eq_left hmk], hcS⟩
    · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := S.exists_min_image w (Finset.card_pos.mp (by omega))
      have hS'_card : #(S.erase y₀) = m := by rw [Finset.card_erase_of_mem hy₀_mem, hS]; omega
      have hmin_mul : ((m + 1 : ℕ) : ℝ) * w y₀ ≤ ∑ y ∈ S, w y := by
        simpa [Finset.sum_const, hS, nsmul_eq_mul] using Finset.sum_le_sum fun y hy ↦ hy₀_min y hy
      have hcS' : c * (#(S.erase y₀) : ℝ) ≤ ∑ y ∈ S.erase y₀, w y := by
        rw [hS] at hcS; rw [hS'_card]
        have hm_hcS := mul_le_mul_of_nonneg_left hcS (Nat.cast_nonneg m)
        push_cast at hmin_mul hm_hcS ⊢
        exact le_of_mul_le_mul_left (by nlinarith [(Finset.add_sum_erase S w hy₀_mem).symm])
          (by positivity : (0 : ℝ) < m + 1)
      obtain ⟨Y', hY'_sub, hY'_card, hY'_avg⟩ := ih (S.erase y₀) hS'_card hcS'
      exact ⟨Y', hY'_sub.trans (Finset.erase_subset y₀ S), by
        rw [hY'_card, min_eq_right (by omega : k ≤ m), min_eq_right (by omega : k ≤ m + 1)],
        hY'_avg⟩

/-- **One-dimensional unbalancing step**: passing from a large `2r`-th vertical segments norm of
`setInd A' - α₀` on `(B_μ, B_ν)` to a large `2(64 * r)`-th vertical segments norm of `setInd A'` via
Gowers–Hölder and the Kelley–Meka even-index binomial inequality. -/
theorem km1d_step3_unbalancing {N : ℕ} [NeZero N] (B_μ : BohrSet N) (hreg_μ : B_μ.IsRegular)
    {d : ℕ} (hd : 1 ≤ d) (hrank : B_μ.rank ≤ d) {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hα0 : 0 < α)
    {B_ν A' : Finset (ZMod N)} (hB_ν_ne : B_ν.Nonempty) (hB_ν_sub : B_ν ⊆ (B_μ.dilate ρ).carrier)
    (hα₀_lb : (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ finAvg B_μ.carrier (setInd A'))
    (hα₀_ub : finAvg B_μ.carrier (setInd A') ≤ (1 + (2 : ℝ) ^ (-35 : ℤ)) * α)
    {r : ℕ} (hr_even : Even r) (hr_pos : 2 ≤ r)
    (himbal : (α ^ 2 / 8) ^ r ≤
      vsNorm B_μ.carrier B_ν r
        (fun p ↦ setInd A' p.2 - finAvg B_μ.carrier (setInd A')) ^ (2 * r))
    (hρ_ub : ρ ≤ (1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * (α ^ 2 / 32) ^ (64 * r)) :
    let α₀ := finAvg B_μ.carrier (setInd A')
    (1 + 1 / 256 : ℝ) ^ (64 * r) * α₀ ^ (2 * (64 * r)) ≤
      vsNorm B_μ.carrier B_ν (64 * r) (fun p ↦ setInd A' p.2) ^ (2 * (64 * r)) := by
  classical
  intro α₀; let r' : ℕ := 64 * r; let c₁ : ℝ := (2 : ℝ) ^ (-13 : ℤ)
  let c₂ : ℝ := (2 : ℝ) ^ (-35 : ℤ); have hr'1 : 1 ≤ r' := by dsimp [r']; omega
  have hr'_even : Even r' := Even.mul_left hr_even 64
  have hα₀_pos : 0 < α₀ := (by dsimp [c₁]; positivity : 0 < (1 - c₁) * α).trans_le hα₀_lb
  have hα₀_le1 : α₀ ≤ 1 :=
    (finAvg_le_finAvg fun _ _ ↦ setInd_le_one _ _).trans_eq (finAvg_const B_μ.carrier_nonempty 1)
  let f₀ : ZMod N × ZMod N → ℝ := fun _ ↦ α₀
  let f₁ : ZMod N × ZMod N → ℝ := fun p ↦ setInd A' p.2 - α₀
  let F_u : (Fin r' → Bool) → Fin r' → ZMod N × ZMod N → ℝ := fun u i ↦ if u i then f₁ else f₀
  have hexpand : vsNorm B_μ.carrier B_ν r' (fun p ↦ setInd A' p.2) ^ (2 * r') =
      ∑ u : Fin r' → Bool, ∑ v : Fin r' → Bool, vsInner B_μ.carrier B_ν r' (F_u u) (F_u v) := by
    rw [vsNorm_pow_two_mul B_μ.carrier B_ν hr'1, show (fun p : ZMod N × ZMod N ↦ setInd A' p.2) =
      f₀ + f₁ by ext p; change setInd A' p.2 = f₀ p + f₁ p; dsimp [f₀, f₁]; ring]
    exact vsInner_const_add B_μ.carrier B_ν r' f₀ f₁
  have hmixed : vsInner B_μ.carrier B_ν r' (fun _ ↦ f₁) (fun _ ↦ f₀) ≤ (50 * (d : ℝ) * ρ) ^ r' := by
    rw [vsInner_const]
    refine (finAvg_le_finAvg fun s hs ↦ (finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq
      (finAvg_const hB_ν_ne _)).trans_eq (finAvg_const hB_ν_ne _)
    rw [← hr'_even.pow_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ r'
    dsimp only [f₀, f₁]; simp_rw [finAvg_const hB_ν_ne]; rw [finAvg_mul_const, abs_mul,
      abs_of_pos hα₀_pos, finAvg_sub, finAvg_const B_μ.carrier_nonempty]
    exact (mul_le_of_le_one_right (abs_nonneg _) hα₀_le1).trans
      ((BohrSet.abs_finAvg_shift_sub_le B_μ hreg_μ hρ0 (hB_ν_sub hs) (setInd A')
        (abs_setInd_le_one A')).trans
        (by nlinarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) hρ0]))
  have hb : ∀ (b : Bool) (p : ZMod N × ZMod N), |(if b then f₁ else f₀) p| ≤ 1 := by
    rintro (_ | _) p
    · simpa [f₀, abs_of_pos hα₀_pos] using hα₀_le1
    · exact abs_le.mpr ⟨by dsimp [f₁]; linarith [setInd_nonneg A' p.2],
        by dsimp [f₁]; linarith [setInd_le_one A' p.2, hα₀_pos]⟩
  have hoff_diag : ∀ u v : Fin r' → Bool, u ≠ v →
      |vsInner B_μ.carrier B_ν r' (F_u u) (F_u v)| ≤ 50 * (d : ℝ) * ρ := fun u v hne ↦ by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    refine abs_vsInner_le_of_exists_le_pow B_μ.carrier B_ν hr'1 hr'_even (by positivity) i₀ ?_
      fun j ↦ ?_
    · dsimp only [F_u]; cases hu : u i₀ <;> cases hv : v i₀ <;>
        try exact absurd (hu.trans hv.symm) hi₀
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine (?_ : _ = vsInner B_μ.carrier B_ν r' (fun _ ↦ f₁) (fun _ ↦ f₀)).trans_le hmixed
        rw [vsInner_const, vsInner_const, finAvg_comm B_ν B_ν]
        exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ congrArg (· ^ r')
          (finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ mul_comm _ _)
      · simpa only [Bool.false_eq_true, ↓reduceIte] using hmixed
    · rw [vsInner_const]
      refine (finAvg_le_finAvg fun _ _ ↦ (finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq
        (finAvg_const hB_ν_ne 1)).trans_eq (finAvg_const hB_ν_ne 1)
      rw [← hr'_even.pow_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) ?_ r').trans_eq (one_pow r')
      refine abs_finAvg_le_of_le B_μ.carrier _ zero_le_one fun _ _ ↦
        abs_finAvg_le_of_le B_ν _ zero_le_one fun _ _ ↦ ?_
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hb (u j) _)).trans (hb (v j) _)
  have hsum_all : (∑ u : Fin r' → Bool, vsInner B_μ.carrier B_ν r' (F_u u) (F_u u)) -
      (4 : ℝ) ^ r' * (50 * (d : ℝ) * ρ) ≤
      ∑ u : Fin r' → Bool, ∑ v : Fin r' → Bool, vsInner B_μ.carrier B_ν r' (F_u u) (F_u v) := by
    have hsum2 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ show
        (if u = v then vsInner B_μ.carrier B_ν r' (F_u u) (F_u u) else 0) - 50 * (d : ℝ) * ρ ≤
          vsInner B_μ.carrier B_ν r' (F_u u) (F_u v) by
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte, sub_le_self_iff]; positivity
        · simp only [huv, ↓reduceIte, zero_sub]; exact (abs_le.mp (hoff_diag u v huv)).1
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum2
    linarith [show (2 : ℝ) ^ r' * ((2 : ℝ) ^ r' * (50 * (d : ℝ) * ρ)) =
      (4 : ℝ) ^ r' * (50 * (d : ℝ) * ρ) by rw [← mul_assoc, ← mul_pow]; norm_num]
  let Q : ZMod N × ZMod N → ℝ := fun ss' ↦
    finAvg B_μ.carrier (fun y ↦ finAvg B_ν (fun a ↦ f₁ (a, y + ss'.1) * f₁ (a, y + ss'.2)))
  let diagTerm : ℕ → ℝ := fun k ↦ finAvg B_ν (fun s ↦ finAvg B_ν (fun s' ↦
    (finAvg B_μ.carrier fun y ↦ finAvg B_ν fun a ↦ f₁ (a, y + s) * f₁ (a, y + s')) ^ k *
      (finAvg B_μ.carrier fun y ↦ finAvg B_ν fun a ↦ f₀ (a, y + s) * f₀ (a, y + s')) ^ (r' - k)))
  have hdiag_sum_lb : (1 + 1 / 128 : ℝ) ^ r' * α₀ ^ (2 * r') ≤
      ∑ u : Fin r' → Bool, vsInner B_μ.carrier B_ν r' (F_u u) (F_u u) := by
    rw [sum_diag_vsInner_bool B_μ.carrier B_ν r' f₀ f₁]
    change _ ≤ ∑ k ∈ Finset.range (r' + 1), (r'.choose k : ℝ) * diagTerm k
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ (r'.choose k : ℝ) *
      diagTerm k) (s := (Finset.Icc r r').filter Even) (t := Finset.range (r' + 1))
      (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp
        (Finset.mem_filter.mp hk).1).2)) fun k hk _ ↦ by
      have huk : #(Finset.univ.filter fun i : Fin r' ↦ decide (i.val < k) = true) = k :=
        (Finset.card_bij (fun (j : Fin k) _ ↦ Fin.castLE (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hk)) j) (fun j _ ↦ by simp [j.isLt]) (fun _ _ _ _ h ↦
          Fin.ext (by simpa using congrArg Fin.val h)) (fun i hi ↦ ⟨⟨i.val, by simpa using hi⟩,
          Finset.mem_univ _, rfl⟩)).symm.trans (Fintype.card_fin k)
      have hbd := vsInner_bool_diag B_μ.carrier B_ν r' f₀ f₁ fun i ↦ decide (i.val < k)
      rw [huk] at hbd; exact (show diagTerm k = _ from hbd.symm) ▸
        mul_nonneg (Nat.cast_nonneg _) (vsInner_self_nonneg B_μ.carrier B_ν r' _))
    have hQ_r : (α ^ 2 / 8) ^ r ≤ finAvg (B_ν ×ˢ B_ν) (fun ss' ↦ Q ss' ^ r) := himbal.trans_eq
      (by rw [vsNorm_pow_two_mul B_μ.carrier B_ν (by omega), vsInner_const, finAvg_product])
    have hk_lb : ∀ k ∈ (Finset.Icc r r').filter Even,
        ((r'.choose k : ℝ) * (1 / 32 : ℝ) ^ k) * α₀ ^ (2 * r') ≤
          (r'.choose k : ℝ) * diagTerm k := fun k hk ↦ by
      obtain ⟨⟨hrk, _⟩, hk_ev⟩ := by simpa [Finset.mem_filter, Finset.mem_Icc] using hk
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hfac_V : diagTerm k =
          finAvg (B_ν ×ˢ B_ν) (fun ss' ↦ Q ss' ^ k) * (α₀ ^ 2) ^ (r' - k) := by
        dsimp [diagTerm]; rw [finAvg_product, ← finAvg_mul_const]
        refine finAvg_congr rfl fun s _ ↦ ?_; rw [← finAvg_mul_const]
        exact finAvg_congr rfl fun s' _ ↦ by
          simp_rw [f₀, finAvg_const hB_ν_ne, finAvg_const B_μ.carrier_nonempty]; ring
      have hα_ge : α₀ ^ 2 / 32 ≤ α ^ 2 / 8 := by
        nlinarith [(pow_le_pow_left₀ hα₀_pos.le hα₀_ub 2).trans_eq (by ring : _ =
          (1 + c₂) ^ 2 * α ^ 2), show (1 + c₂) ^ 2 ≤ 4 by dsimp [c₂]; norm_num]
      have hexp_eq : ((α ^ 2 / 8) ^ r) ^ ((k : ℝ) / (r : ℝ)) = (α ^ 2 / 8) ^ k := by
        rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (by positivity),
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_natCast]
      have hQ_k : (1 / 32 : ℝ) ^ k * (α₀ ^ 2) ^ k ≤ finAvg (B_ν ×ˢ B_ν) (fun ss' ↦ Q ss' ^ k) :=
        ((by rw [← mul_pow]; congr 1; ring : _ = (α₀ ^ 2 / 32) ^ k).trans_le
          (pow_le_pow_left₀ (by positivity) hα_ge k)).trans (hexp_eq ▸
          (Real.rpow_le_rpow (by positivity) hQ_r (by positivity)).trans
            (finAvg_even_pow_rpow_le (B_ν ×ˢ B_ν) (by omega) hrk hr_even hk_ev Q))
      rw [hfac_V]
      exact (show (1 / 32 : ℝ) ^ k * α₀ ^ (2 * r') =
          ((1 / 32 : ℝ) ^ k * (α₀ ^ 2) ^ k) * (α₀ ^ 2) ^ (r' - k) by
        rw [mul_assoc, ← pow_add, ← pow_mul, show 2 * (k + (r' - k)) = 2 * r' by omega]).trans_le
        (mul_le_mul_of_nonneg_right hQ_k (by positivity))
    have hm := kelleyMeka_binomial_ineq hr_pos (by dsimp [r']; omega)
      (by norm_num : (0 : ℝ) < 1 / 32) (by norm_num)
      (by dsimp [r']; push_cast; linarith : 2 * (1 / 32 : ℝ)⁻¹ * (r : ℝ) ≤ (r' : ℝ))
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) r')
      (by positivity)).trans (mul_le_mul_of_nonneg_right hm (by positivity))).trans
      ((Finset.sum_mul _ _ _).trans_le (Finset.sum_le_sum hk_lb))
  have herr_ub : (4 : ℝ) ^ r' * (50 * (d : ℝ) * ρ) ≤ (1 / 256 : ℝ) * α₀ ^ (2 * r') := by
    have hm : (d : ℝ) * ρ ≤ (1 / (2 : ℝ) ^ 20) * (α ^ 2 / 32) ^ r' := by
      change _ ≤ (1 / (2 : ℝ) ^ 20) * (α ^ 2 / 32) ^ (64 * r)
      refine (mul_le_mul_of_nonneg_left hρ_ub (Nat.cast_pos.mpr hd).le).trans_eq ?_; field_simp
    have h4_32 : (4 : ℝ) ^ r' * (α ^ 2 / 32) ^ r' ≤ α₀ ^ (2 * r') := by
      rw [← mul_pow, pow_mul α₀ 2 r']; refine pow_le_pow_left₀ (by positivity) ?_ r'
      have hsq := (mul_pow (1 - c₁) α 2).symm.trans_le
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) hα0.le) hα₀_lb 2)
      exact ((by ring : 4 * (α ^ 2 / 32) = (1 / 8 : ℝ) * α ^ 2).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg α))).trans hsq
    have h1 := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ r' * 50)
    have h2 := mul_le_mul (by norm_num : (50 : ℝ) / (2 : ℝ) ^ 20 ≤ 1 / 256) h4_32 (by positivity)
      (by norm_num)
    exact (by ring : (4 : ℝ) ^ r' * (50 * (d : ℝ) * ρ) =
      ((4 : ℝ) ^ r' * 50) * ((d : ℝ) * ρ)).trans_le (h1.trans ((by ring :
      ((4 : ℝ) ^ r' * 50) * ((1 / (2 : ℝ) ^ 20) * (α ^ 2 / 32) ^ r') =
      (50 / (2 : ℝ) ^ 20 : ℝ) * ((4 : ℝ) ^ r' * (α ^ 2 / 32) ^ r')).trans_le h2))
  have hpow_gap : (1 + 1 / 256 : ℝ) ^ r' + 1 / 256 ≤ (1 + 1 / 128 : ℝ) ^ r' := by
    have haux : ∀ m, (1 + 1 / 256 : ℝ) ^ (m + 1) + 1 / 256 ≤ (1 + 1 / 128 : ℝ) ^ (m + 1) :=
      Nat.rec (by norm_num) fun k ih ↦ by
        have := mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 1 + 1 / 128)
        rw [pow_succ _ (k + 1), pow_succ _ (k + 1)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 256) (k + 1)]
    exact (show r' = (r' - 1) + 1 by omega) ▸ haux (r' - 1)
  rw [hexpand]; linarith [hsum_all, hdiag_sum_lb, herr_ub,
    mul_le_mul_of_nonneg_right hpow_gap (by positivity : 0 ≤ α₀ ^ (2 * r'))]

private lemma abs_pow_sub_pow_le {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (m : ℕ) : |u ^ m - v ^ m| ≤ (m : ℝ) * |u - v| := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ,
      show u ^ k * u - v ^ k * v = (u ^ k - v ^ k) * u + v ^ k * (u - v) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (pow_nonneg hv0 k), Nat.cast_succ,
      add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hu1).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) ((pow_le_pow_left₀ hv0 hv1 k).trans_eq (one_pow k)))

/-- **One-dimensional sifting step**: extract `s'₀ ∈ B_ν` and dense `D, Y ⊆ B_ν`, `Z ⊆ B_ξ` with
`#Y ≤ #D`, boosted self-convolution on `D`, and dense difference-set correlation. -/
theorem km1d_step4_sifting {N : ℕ} [NeZero N] (B : BohrSet N) {d : ℕ} (hd : 1 ≤ d)
    (hrank : B.rank ≤ d) {μ ν ξ α : ℝ} (hμ0 : 0 < μ) (hν0 : 0 < ν) (hξ0 : 0 < ξ)
    (hν_le_μ : ν ≤ μ) (hα0 : 0 < α) (hreg_μ : (B.dilate μ).IsRegular)
    (hreg_ν : (B.dilate ν).IsRegular) {A' : Finset (ZMod N)}
    (hα₀_lb : (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ finAvg (B.dilate μ).carrier (setInd A'))
    {r' : ℕ} (hr'_ge : 2 ^ 22 ≤ r')
    (hunbal : (1 + 1 / 256 : ℝ) ^ r' * (finAvg (B.dilate μ).carrier (setInd A')) ^ (2 * r') ≤
      vsNorm (B.dilate μ).carrier (B.dilate ν).carrier r' (fun p ↦ setInd A' p.2) ^ (2 * r'))
    (hξ_ub : ξ ≤ (1 / (100 * ((r' : ℝ) + 1) * (d : ℝ))) * (α ^ 2 / 8) ^ r' * ν) :
    let α₀ := finAvg (B.dilate μ).carrier (setInd A')
    ∃ (s'₀ : ZMod N) (D Y Z : Finset (ZMod N)),
      s'₀ ∈ (B.dilate ν).carrier ∧ D ⊆ (B.dilate ν).carrier ∧
      Y ⊆ (B.dilate ν).carrier ∧ Z ⊆ (B.dilate ξ).carrier ∧ #Y ≤ #D ∧
      (∀ u ∈ D, (1 + 1 / 512 : ℝ) * α₀ ^ 2 ≤
        finAvg (B.dilate μ).carrier (fun a ↦ setInd A' (a + u) * setInd A' (a + s'₀))) ∧
      (let β := (#Y : ℝ) / (#(B.dilate ν).carrier : ℝ)
       let γ := (#Z : ℝ) / (#(B.dilate ξ).carrier : ℝ)
       (1 - (2 : ℝ) ^ (-12 : ℤ)) * β * γ ≤
         finAvg (B.dilate ν).carrier (fun y ↦ finAvg (B.dilate ξ).carrier (fun z ↦
           setInd D (y - z) * setInd Y y * setInd Z z)) ∧
       (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤ β ∧
       (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤ γ ∧
       (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤ (#D : ℝ) / (#(B.dilate ν).carrier : ℝ)) := by
  classical
  intro α₀; let B_μ := B.dilate μ; let B_ν := B.dilate ν; let B_ξ := B.dilate ξ
  let c₃ : ℝ := (2 : ℝ) ^ (-12 : ℤ); have hr'1 : 1 ≤ r' := (by decide : 1 ≤ 2 ^ 22).trans hr'_ge
  have hα₀_pos : 0 < α₀ := (by positivity : 0 < (1 - (2 : ℝ) ^ (-13 : ℤ)) * α).trans_le hα₀_lb
  have hexp_vs : vsNorm B_μ.carrier B_ν.carrier r' (fun p ↦ setInd A' p.2) ^ (2 * r') =
      finAvg B_ν.carrier (fun s' ↦ finAvg B_ν.carrier (fun s ↦
        (finAvg B_μ.carrier (fun a ↦ setInd A' (a + s) * setInd A' (a + s'))) ^ r')) := by
    rw [vsNorm_pow_two_mul B_μ.carrier B_ν.carrier hr'1, vsInner_const,
      finAvg_comm B_ν.carrier B_ν.carrier]
    exact finAvg_congr rfl fun _ _ ↦ finAvg_congr rfl fun _ _ ↦ congrArg (· ^ r')
      (finAvg_congr rfl fun _ _ ↦ by dsimp; exact finAvg_const B_ν.carrier_nonempty _)
  obtain ⟨s'₀, hs'₀_mem, hs'₀_ge⟩ := Finset.exists_le_of_sum_le B_ν.carrier_nonempty (by
    have h1 := hunbal.trans_eq hexp_vs; rw [finAvg_def B_ν.carrier] at h1
    simpa [Finset.sum_const, nsmul_eq_mul] using (le_inv_mul_iff₀
      (Nat.cast_pos.mpr B_ν.card_carrier_pos)).mp h1 :
      ∑ _s' ∈ B_ν.carrier, (1 + 1 / 256 : ℝ) ^ r' * α₀ ^ (2 * r') ≤
        ∑ s' ∈ B_ν.carrier, finAvg B_ν.carrier (fun s ↦
          (finAvg B_μ.carrier (fun a ↦ setInd A' (a + s) * setInd A' (a + s'))) ^ r'))
  let g : ZMod N → ℝ := fun u ↦ finAvg B_μ.carrier (fun a ↦ setInd A' (a + u) * setInd A' (a + s'₀))
  have hg_nn : ∀ u, 0 ≤ g u :=
    fun _ ↦ finAvg_nonneg fun _ _ ↦ mul_nonneg (setInd_nonneg _ _) (setInd_nonneg _ _)
  have hg_le1 : ∀ u, g u ≤ 1 := fun _ ↦ (finAvg_le_finAvg fun _ _ ↦ (mul_le_of_le_one_left
    (setInd_nonneg _ _) (setInd_le_one _ _)).trans (setInd_le_one _ _)).trans_eq
    (finAvg_const B_μ.carrier_nonempty 1)
  let D : Finset (ZMod N) := B_ν.carrier.filter fun u ↦ (1 + 1 / 512 : ℝ) * α₀ ^ 2 ≤ g u
  have hsift_avg :
      α₀ ^ (2 * r') ≤ finAvg B_ν.carrier (fun y ↦ (setInd D y - (1 - c₃)) * (g y) ^ r') := by
    have hexp_pow : c₃ * (1 + 1 / 256 : ℝ) ^ r' - (1 + 1 / 512 : ℝ) ^ r' ≥ 1 := by
      have hbern : (2 : ℝ) ≤ (1 + 1 / 513 : ℝ) ^ 1024 := (by norm_num : (2 : ℝ) ≤ 1 + (1024 : ℕ) *
        (1 / 513 : ℝ)).trans (one_add_mul_le_pow (by norm_num) 1024)
      have h13 : (8192 : ℝ) ≤ (1 + 1 / 513 : ℝ) ^ r' :=
        ((by norm_num : (8192 : ℝ) = (2 : ℝ) ^ 13).trans_le ((pow_le_pow_left₀ (by norm_num)
          hbern 13).trans_eq (pow_mul _ _ _).symm)).trans
          (pow_le_pow_right₀ (by norm_num) ((by decide : 1024 * 13 ≤ 2 ^ 22).trans hr'_ge))
      have hm := mul_le_mul_of_nonneg_right (by dsimp [c₃]; linarith only [h13] :
        (2 : ℝ) ≤ c₃ * (1 + 1 / 513 : ℝ) ^ r') (by positivity : 0 ≤ (1 + 1 / 512 : ℝ) ^ r')
      rw [show (1 + 1 / 256 : ℝ) ^ r' = (1 + 1 / 513 : ℝ) ^ r' * (1 + 1 / 512 : ℝ) ^ r' by
        rw [← mul_pow]; congr 1; norm_num, ← mul_assoc]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1 + 1 / 512) (n := r')]
    have h2 := finAvg_le_finAvg fun y hy ↦ show c₃ * (g y) ^ r' -
        ((1 + 1 / 512 : ℝ) * α₀ ^ 2) ^ r' ≤ (setInd D y - (1 - c₃)) * (g y) ^ r' by
      by_cases hyD : y ∈ D
      · rw [setInd_of_mem hyD, show (1 : ℝ) - (1 - c₃) = c₃ by ring]
        linarith [(by positivity : 0 ≤ ((1 + 1 / 512 : ℝ) * α₀ ^ 2) ^ r')]
      · rw [setInd_of_notMem hyD]
        linarith only [pow_le_pow_left₀ (hg_nn y)
          (not_le.mp fun hge ↦ hyD (Finset.mem_filter.mpr ⟨hy, hge⟩)).le r']
    rw [finAvg_sub, finAvg_const_mul, finAvg_const B_ν.carrier_nonempty] at h2
    exact (((le_mul_of_one_le_left (by positivity : 0 ≤ α₀ ^ (2 * r')) hexp_pow).trans_eq
      (by rw [mul_pow, pow_mul]; ring)).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hs'₀_ge (by positivity)) _)).trans h2
  have hD_dens : (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤ (#D : ℝ) / (#B_ν.carrier : ℝ) := by
    rw [← finAvg_setInd_of_subset (Finset.filter_subset _ _)]
    refine (by linarith [(by positivity : 0 < α₀ ^ (2 * r'))] : _ ≤ α₀ ^ (2 * r')).trans
      (hsift_avg.trans (finAvg_le_finAvg fun y _ ↦ ?_))
    have hgnn := pow_nonneg (hg_nn y) r'
    have hgle1 := (pow_le_pow_left₀ (hg_nn y) (hg_le1 y) r').trans_eq (one_pow _)
    by_cases hyD : y ∈ D <;> [rw [setInd_of_mem hyD]; rw [setInd_of_notMem hyD]] <;>
      [nlinarith [show 1 - (1 - c₃) ≤ 1 by dsimp [c₃]; norm_num];
       nlinarith [show 0 ≤ 1 - c₃ by dsimp [c₃]; norm_num]]
  have hρ_nn : 0 ≤ ξ / ν := (div_pos hξ0 hν0).le
  have hBξ_ν : B_ξ.carrier ⊆ (B_ν.dilate (ξ / ν)).carrier := by
    dsimp [B_ξ, B_ν]; rw [B.dilate_dilate hν0.le hρ_nn, div_mul_cancel₀ _ hν0.ne']
  have hBξ_μ : B_ξ.carrier ⊆ (B_μ.dilate (ξ / ν)).carrier := by
    dsimp [B_ξ, B_μ]; rw [B.dilate_dilate hμ0.le hρ_nn]; refine B.carrier_dilate_mono ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hν0]; exact mul_le_mul_of_nonneg_left hν_le_μ hξ0.le
  let g_z : ZMod N → ZMod N → ℝ := fun z y ↦
    finAvg B_μ.carrier (fun a ↦ setInd A' (a + y) * setInd A' (a + s'₀ + z))
  have hw_abs : ∀ u, |setInd D u - (1 - c₃)| ≤ 1 := fun u ↦ by
    rcases setInd_zero_or_one D u with h0 | h1 <;> [rw [h0]; rw [h1]] <;> (dsimp [c₃]; norm_num)
  have hz_diff : ∀ z ∈ B_ξ.carrier,
      |finAvg B_ν.carrier (fun y ↦ (setInd D (y - z) - (1 - c₃)) * (g_z z y) ^ r') -
        finAvg B_ν.carrier (fun y ↦ (setInd D y - (1 - c₃)) * (g y) ^ r')| ≤
      24 * ((r' : ℝ) + 1) * (ξ / ν) * (d : ℝ) := fun z hz ↦ by
    have hsh_ν := BohrSet.abs_finAvg_shift_sub_le B_ν hreg_ν hρ_nn
      (hBξ_ν (BohrSet.neg_mem_carrier_iff.mpr hz)) (fun y ↦ (setInd D y - (1 - c₃)) * (g y) ^ r')
      fun y ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg (hg_nn y) _)]
        exact (mul_le_of_le_one_left (pow_nonneg (hg_nn y) _) (hw_abs y)).trans
          ((pow_le_pow_left₀ (hg_nn y) (hg_le1 y) _).trans_eq (one_pow _))
    simp_rw [← sub_eq_add_neg] at hsh_ν; rw [B.rank_dilate] at hsh_ν
    have hsh_μ : ∀ y, |(setInd D (y - z) - (1 - c₃)) * (g_z z y) ^ r' -
        (setInd D (y - z) - (1 - c₃)) * (g (y - z)) ^ r'| ≤ (r' : ℝ) * (24 * (ξ / ν) * (d : ℝ)) :=
      fun y ↦ by
      rw [← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hw_abs _)).trans ((abs_pow_sub_pow_le
        (finAvg_nonneg fun _ _ ↦ mul_nonneg (setInd_nonneg _ _) (setInd_nonneg _ _))
        ((finAvg_le_finAvg fun _ _ ↦ (mul_le_of_le_one_left (setInd_nonneg _ _)
          (setInd_le_one _ _)).trans (setInd_le_one _ _)).trans_eq
          (finAvg_const B_μ.carrier_nonempty 1))
        (hg_nn _) (hg_le1 _) r').trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r')))
      have hsh := BohrSet.abs_finAvg_shift_sub_le B_μ hreg_μ hρ_nn (hBξ_μ hz)
        (fun a ↦ setInd A' (a + (y - z)) * setInd A' (a + s'₀)) fun a ↦ by
          rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_setInd_le_one _ _)).trans
            (abs_setInd_le_one _ _)
      have heq : finAvg B_μ.carrier
          (fun a ↦ setInd A' ((a + z) + (y - z)) * setInd A' ((a + z) + s'₀)) = g_z z y :=
        finAvg_congr rfl fun a _ ↦ by
          rw [show (a + z) + (y - z) = a + y by abel, show (a + z) + s'₀ = a + s'₀ + z by abel]
      rw [heq, B.rank_dilate] at hsh
      exact hsh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity))
    exact ((abs_sub_le _ (finAvg B_ν.carrier fun y ↦ (setInd D (y - z) - (1 - c₃)) *
      (g (y - z)) ^ r') _).trans (add_le_add ((finAvg_sub B_ν.carrier _ _).symm ▸
      abs_finAvg_le_of_le B_ν.carrier _ (by positivity) fun y _ ↦ hsh_μ y)
      (hsh_ν.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity))))).trans_eq
      (by ring)
  have herr_cv : 24 * ((r' : ℝ) + 1) * (ξ / ν) * (d : ℝ) ≤ (1 / 2 : ℝ) * α₀ ^ (2 * r') := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hξ_div : ((r' : ℝ) + 1) * (ξ / ν) * d ≤ (1 / 100 : ℝ) * (α ^ 2 / 8) ^ r' := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_iff₀ hν0).mpr hξ_ub)
        (by positivity)) hd_pos.le).trans_eq ?_; field_simp
    have h8_le : (α ^ 2 / 8) ^ r' ≤ α₀ ^ (2 * r') := by
      rw [pow_mul α₀ 2 r']; refine pow_le_pow_left₀ (by positivity) ?_ r'
      have hsq := (mul_pow (1 - (2 : ℝ) ^ (-13 : ℤ)) α 2).symm.trans_le
        (pow_le_pow_left₀ (mul_nonneg (by norm_num) hα0.le) hα₀_lb 2)
      exact ((by ring : α ^ 2 / 8 = (1 / 8) * α ^ 2).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg α))).trans hsq
    have h1 := mul_le_mul_of_nonneg_left hξ_div (by norm_num : (0 : ℝ) ≤ 24)
    have h2 := mul_le_mul (by norm_num : (24 : ℝ) * (1 / 100) ≤ 1 / 2) h8_le (by positivity)
      (by norm_num)
    exact (by ring : 24 * ((r' : ℝ) + 1) * (ξ / ν) * d =
      24 * (((r' : ℝ) + 1) * (ξ / ν) * d)).trans_le (h1.trans ((by ring : _ =
      (24 * (1 / 100 : ℝ)) * (α ^ 2 / 8) ^ r').trans_le (h2.trans_eq (by ring))))
  let Bμ_pi := Fintype.piFinset fun _ : Fin r' ↦ B_μ.carrier
  let shTerm : (Fin r' → ZMod N) → ZMod N → ZMod N → ℝ := fun t y z ↦
    (setInd D (y - z) - (1 - c₃)) * (∏ i : Fin r', setInd A' (t i + y)) *
      (∏ i : Fin r', setInd A' (t i + s'₀ + z))
  have hsh_lb : (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤ finAvg Bμ_pi (fun t ↦
      finAvg B_ν.carrier (fun y ↦ finAvg B_ξ.carrier (fun z ↦ shTerm t y z))) := by
    have hz_ge : ∀ z ∈ B_ξ.carrier, (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤
        finAvg B_ν.carrier (fun y ↦ (setInd D (y - z) - (1 - c₃)) * (g_z z y) ^ r') :=
      fun z hz ↦ (by ring : (1 / 2 : ℝ) * α₀ ^ (2 * r') =
        α₀ ^ (2 * r') - (1 / 2 : ℝ) * α₀ ^ (2 * r')).trans_le ((sub_le_sub hsift_avg herr_cv).trans
          ((neg_add_eq_sub _ _).symm.trans_le (le_sub_iff_add_le.mp (abs_le.mp (hz_diff z hz)).1)))
    refine ((finAvg_const B_ξ.carrier_nonempty _).symm.trans_le
      (finAvg_le_finAvg hz_ge)).trans_eq ?_
    rw [finAvg_comm B_ξ.carrier B_ν.carrier, finAvg_comm Bμ_pi B_ν.carrier]
    refine finAvg_congr rfl fun y _ ↦ (finAvg_congr rfl fun z _ ↦ ?_).trans
      (finAvg_comm B_ξ.carrier Bμ_pi _)
    dsimp only [Bμ_pi, g_z, shTerm]
    have hprod_eq := finAvg_piFinset_prod (fun _ : Fin r' ↦ B_μ.carrier)
      (fun _ a ↦ setInd A' (a + y) * setInd A' (a + s'₀ + z))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_eq
    rw [← hprod_eq, ← finAvg_const_mul]
    exact finAvg_congr rfl fun t _ ↦ by rw [Finset.prod_mul_distrib, mul_assoc]
  obtain ⟨t₀, _, ht₀_ge⟩ := Finset.exists_le_of_sum_le
    (Fintype.piFinset_nonempty.mpr fun _ ↦ B_μ.carrier_nonempty) (by
      rw [finAvg_def] at hsh_lb
      simpa [Finset.sum_const, nsmul_eq_mul] using (le_inv_mul_iff₀ (Nat.cast_pos.mpr
        (Fintype.piFinset_nonempty.mpr fun _ ↦ B_μ.carrier_nonempty).card_pos)).mp hsh_lb :
        ∑ _t ∈ Bμ_pi, (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤
          ∑ t ∈ Bμ_pi, finAvg B_ν.carrier (fun y ↦ finAvg B_ξ.carrier (fun z ↦ shTerm t y z)))
  let Y₀ := B_ν.carrier.filter fun y ↦ ∀ i : Fin r', t₀ i + y ∈ A'
  let Z := B_ξ.carrier.filter fun z ↦ ∀ i : Fin r', t₀ i + s'₀ + z ∈ A'
  have hprod_ind : ∀ (S : Finset (ZMod N)) (P : ZMod N → Fin r' → ZMod N) (u : ZMod N), u ∈ S →
      (∏ i : Fin r', setInd A' (P u i)) = setInd (S.filter fun w ↦ ∀ i, P w i ∈ A') u := by
    intro S P u hu; by_cases hall : ∀ i : Fin r', P u i ∈ A'
    · rw [setInd_of_mem (Finset.mem_filter.mpr ⟨hu, hall⟩)]
      exact Finset.prod_eq_one fun i _ ↦ setInd_of_mem (hall i)
    · rw [setInd_of_notMem fun hm ↦ hall (Finset.mem_filter.mp hm).2]
      push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (setInd_of_notMem hi₀)
  let E_DY₀Z := finAvg B_ν.carrier (fun y ↦ finAvg B_ξ.carrier (fun z ↦
    setInd D (y - z) * setInd Y₀ y * setInd Z z))
  let γ : ℝ := (#Z : ℝ) / (#B_ξ.carrier : ℝ); have hc₃_le1 : 0 ≤ 1 - c₃ := by dsimp [c₃]; norm_num
  have hY₀Z_ineq : (1 - c₃) * ((#Y₀ : ℝ) / (#B_ν.carrier : ℝ)) * γ +
      (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤ E_DY₀Z := by
    have hrew : finAvg B_ν.carrier (fun y ↦ finAvg B_ξ.carrier (fun z ↦ shTerm t₀ y z)) =
        E_DY₀Z - (1 - c₃) * ((#Y₀ : ℝ) / (#B_ν.carrier : ℝ)) * γ := by
      rw [finAvg_congr rfl fun y hy ↦ finAvg_congr rfl fun z hz ↦ show shTerm t₀ y z =
          setInd D (y - z) * setInd Y₀ y * setInd Z z - (1 - c₃) * setInd Y₀ y * setInd Z z by
        dsimp only [shTerm]; rw [hprod_ind B_ν.carrier (fun w i ↦ t₀ i + w) y hy,
          hprod_ind B_ξ.carrier (fun w i ↦ t₀ i + s'₀ + w) z hz]; ring]
      simp_rw [finAvg_sub, finAvg_const_mul, finAvg_mul_const]
      rw [finAvg_const_mul, finAvg_setInd_of_subset (Finset.filter_subset _ _),
        finAvg_setInd_of_subset (Finset.filter_subset _ _)]
    linarith only [ht₀_ge, hrew]
  have hhalf_le_E : (1 / 2 : ℝ) * α₀ ^ (2 * r') ≤ E_DY₀Z := by
    nlinarith [mul_nonneg (mul_nonneg hc₃_le1 (by positivity : 0 ≤ (#Y₀ : ℝ) / #B_ν.carrier))
      (by positivity : 0 ≤ γ)]
  have hE_ub : E_DY₀Z ≤ γ := by
    dsimp [E_DY₀Z, γ]
    rw [← finAvg_setInd_of_subset (Finset.filter_subset _ _), finAvg_comm B_ν.carrier B_ξ.carrier]
    refine finAvg_le_finAvg fun _ _ ↦ (finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq
      (finAvg_const B_ν.carrier_nonempty _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (setInd_le_one _ _) (setInd_le_one _ _)
      (setInd_nonneg _ _) zero_le_one) (setInd_nonneg _ _)).trans_eq (by ring)
  let w : ZMod N → ℝ := fun y ↦ finAvg B_ξ.carrier (fun z ↦ setInd D (y - z) * setInd Z z)
  have hw_sum_eq : ∀ S : Finset (ZMod N), S ⊆ B_ν.carrier → finAvg B_ν.carrier (fun y ↦
      finAvg B_ξ.carrier (fun z ↦ setInd D (y - z) * setInd S y * setInd Z z)) =
      (#B_ν.carrier : ℝ)⁻¹ * ∑ y ∈ S, w y := fun S hS ↦ by
    rw [finAvg_def]; congr 1; rw [← Finset.sum_subset hS]
    · exact Finset.sum_congr rfl fun y hy ↦ by
        rw [setInd_of_mem hy]; dsimp [w]; exact finAvg_congr rfl fun _ _ ↦ by ring
    · intro y _ hy; rw [setInd_of_notMem hy]; simp [finAvg_def]
  have hw_Y₀ : ((1 - c₃) * γ) * (#Y₀ : ℝ) ≤ ∑ y ∈ Y₀, w y := by
    have h1 : (#B_ν.carrier : ℝ)⁻¹ * (((1 - c₃) * γ) * (#Y₀ : ℝ)) ≤
        (#B_ν.carrier : ℝ)⁻¹ * ∑ y ∈ Y₀, w y := by
      rw [← hw_sum_eq Y₀ (Finset.filter_subset _ _)]
      have hpos : 0 < (1 / 2 : ℝ) * α₀ ^ (2 * r') := by positivity
      exact (by ring : (#B_ν.carrier : ℝ)⁻¹ * (((1 - c₃) * γ) * (#Y₀ : ℝ)) =
        (1 - c₃) * ((#Y₀ : ℝ) / (#B_ν.carrier : ℝ)) * γ).trans_le
        (by linarith only [hY₀Z_ineq, hpos])
    exact le_of_mul_le_mul_left h1 (inv_pos.mpr (Nat.cast_pos.mpr B_ν.card_carrier_pos))
  obtain ⟨Y, hY_sub_Y₀, hY_card, hY_avg⟩ :=
    exists_subset_card_le_preserve_avg Y₀ w ((1 - c₃) * γ) #D hw_Y₀
  have hY_sub_ν : Y ⊆ B_ν.carrier := hY_sub_Y₀.trans (Finset.filter_subset _ _)
  refine ⟨s'₀, D, Y, Z, hs'₀_mem, Finset.filter_subset _ _, hY_sub_ν, Finset.filter_subset _ _,
    by rw [hY_card]; exact min_le_right _ _, fun _ hu ↦ (Finset.mem_filter.mp hu).2, ?_⟩
  intro β γ'; refine ⟨?_, ?_, hhalf_le_E.trans hE_ub, hD_dens⟩
  · dsimp only [B_ν, B_ξ] at hw_sum_eq hY_sub_ν ⊢; rw [hw_sum_eq Y hY_sub_ν]
    exact (le_of_eq (by dsimp [β, B_ν, γ']; ring)).trans
      (mul_le_mul_of_nonneg_left hY_avg (inv_nonneg.mpr (Nat.cast_nonneg _)))
  · dsimp only [β, B_ν]; rw [hY_card]; rcases le_total #Y₀ #D with hle | hle
    · rw [min_eq_left hle]; refine hhalf_le_E.trans ?_
      dsimp [E_DY₀Z]; rw [← finAvg_setInd_of_subset (Finset.filter_subset _ _)]
      refine finAvg_le_finAvg fun y _ ↦ (finAvg_le_finAvg fun _ _ ↦ ?_).trans_eq
        (finAvg_const B_ξ.carrier_nonempty _)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (setInd_le_one _ _) (setInd_nonneg _ _))
        (setInd_le_one _ _) (setInd_nonneg _ _) (by linarith [setInd_nonneg Y₀ y])).trans_eq
        (by ring)
    · rwa [min_eq_right hle]

private lemma var_le_two_mul_of_ub_of_mean_lb {N : ℕ} [NeZero N] (B : BohrSet N)
    {α c₂ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hc₂0 : 0 < c₂) (hc₂1 : c₂ ≤ 1)
    {h : ZMod N → ℝ} (hh_nn : ∀ x, 0 ≤ h x) (hh_ub : ∀ x, h x ≤ (1 + c₂) * α)
    (hmean : α - finAvg B.carrier h ≤ c₂ * α ^ 2) :
    finAvg B.carrier (fun x ↦ (h x - α) ^ 2) ≤ 2 * c₂ * α ^ 2 := by
  have hexp : finAvg B.carrier (fun x ↦ (h x - α) ^ 2) =
      finAvg B.carrier (fun x ↦ (h x) ^ 2) - 2 * α * finAvg B.carrier h + α ^ 2 := by
    rw [show (fun x ↦ (h x - α) ^ 2) = fun x ↦ ((h x) ^ 2 - 2 * α * h x) + α ^ 2 by ext x; ring,
      finAvg_add, finAvg_sub, finAvg_const_mul, finAvg_const B.carrier_nonempty]
  have hsq_le : finAvg B.carrier (fun x ↦ (h x) ^ 2) ≤ (1 + c₂) * α * finAvg B.carrier h := by
    rw [← finAvg_const_mul]; exact finAvg_le_finAvg fun x _ ↦
      (sq (h x)).trans_le (mul_le_mul_of_nonneg_right (hh_ub x) (hh_nn x))
  have hm1 := mul_le_mul_of_nonneg_left hmean (mul_nonneg (by linarith : 0 ≤ 1 - c₂) hα0.le)
  have hm2 := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hα0.le (by linarith)).trans hα1 : (1 - c₂) * α ≤ 1)
    (by positivity : 0 ≤ c₂ * α ^ 2)
  rw [hexp]; linarith [show (1 + c₂) * α * finAvg B.carrier h - 2 * α * finAvg B.carrier h +
    α ^ 2 = c₂ * α ^ 2 + ((1 - c₂) * α) * (α - finAvg B.carrier h) by ring]

private theorem km1d_step12_imbalance {N : ℕ} [NeZero N] (hN : Odd N)
    (B : BohrSet N) (hB_reg : B.IsRegular) {d : ℕ} (hrank : B.rank ≤ d)
    {A : Finset (ZMod N)} (hA_sub : A ⊆ B.carrier) (hA_free : ThreeAPFree (A : Set (ZMod N)))
    {α : ℝ} (hα0 : 0 < α) (hdens : (#A : ℝ) = α * (#B.carrier : ℝ))
    {μ ν : ℝ} (hμ0 : 0 < μ) (hν0 : 0 < ν) (hν_le_μ : ν ≤ μ)
    (hreg_μ : (B.dilate μ).IsRegular) (hBμ_card : 9 * α⁻¹ ^ 3 ≤ (#(B.dilate μ).carrier : ℝ))
    {r : ℕ} (hr_even : Even r) (hr1 : 1 ≤ r) (hr_log : Real.log (2 * α⁻¹) / Real.log 2 ≤ (r : ℝ))
    (h2000_μ : 2000 * (d : ℝ) * μ ≤ (2 : ℝ) ^ (-35 : ℤ) * α ^ 3)
    (h24_νμ : 24 * (ν / μ) * (d : ℝ) ≤ (2 : ℝ) ^ (-13 : ℤ) * α)
    (hno_1 : ∀ B' : BohrSet N, (B' = B.dilate μ ∨ B' = B.dilate ν) → ∀ x : ZMod N,
      finAvg B'.carrier (fun a ↦ setInd A (x + a)) ≤ (1 + (2 : ℝ) ^ (-35 : ℤ)) * α)
    (hno_2 : ∀ B' : BohrSet N, (B' = B.dilate μ ∨ B' = B.dilate ν) → ∀ x : ZMod N,
      finAvg B'.carrier (fun a ↦ setInd A (x + 2 * a)) ≤ (1 + (2 : ℝ) ^ (-35 : ℤ)) * α) :
    ∃ A' : Finset (ZMod N),
      ThreeAPFree (A' : Set (ZMod N)) ∧
      (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ finAvg (B.dilate μ).carrier (setInd A') ∧
      finAvg (B.dilate μ).carrier (setInd A') ≤ (1 + (2 : ℝ) ^ (-35 : ℤ)) * α ∧
      (α ^ 2 / 8) ^ r ≤ vsNorm (B.dilate μ).carrier (B.dilate ν).carrier r
        (fun p ↦ setInd A' p.2 - finAvg (B.dilate μ).carrier (setInd A')) ^ (2 * r) := by
  classical
  set c₁ : ℝ := (2 : ℝ) ^ (-13 : ℤ) with hc₁_def; set c₂ : ℝ := (2 : ℝ) ^ (-35 : ℤ) with hc₂_def
  let B_μ := B.dilate μ; let B_ν := B.dilate ν
  have hB_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  have hα_le1 : α ≤ 1 := le_of_mul_le_mul_right (hdens.symm.trans_le
    ((Nat.cast_le.mpr (Finset.card_le_card hA_sub)).trans_eq (one_mul _).symm)) hB_pos
  let α_μ : ZMod N → ℝ := fun x ↦ finAvg B_μ.carrier (fun a ↦ setInd A (x + a))
  let α_2μ : ZMod N → ℝ := fun x ↦ finAvg B_μ.carrier (fun a ↦ setInd A (x + 2 * a))
  have hcv_d : ∀ {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (k : ℤ) (g : ZMod N → ℝ), (∀ x, |g x| ≤ 1) →
      |finAvg B.carrier g - finAvg B.carrier (fun x ↦
        finAvg (B.dilate ρ).carrier (fun y ↦ g (x + k • y)))| ≤ 50 * ρ * (d : ℝ) * |(k : ℝ)| :=
    fun {ρ} hρ0 k g hg ↦ by
      have hcv := chVar_single B hB_reg hρ0 Subset.rfl k (fun x _ ↦ g x) (fun x _ ↦ hg x)
      simp_rw [finAvg_const (B.dilate ρ).carrier_nonempty] at hcv
      exact hcv.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity)) (abs_nonneg _))
  have hA_avg : finAvg B.carrier (setInd A) = α := by
    rw [finAvg_setInd_of_subset hA_sub, hdens, mul_div_cancel_right₀ _ hB_pos.ne']
  have h100_c2 : 100 * μ * (d : ℝ) ≤ c₂ * α ^ 2 := by
    have hα32 := (by ring : c₂ * α ^ 3 = (c₂ * α ^ 2) * α).trans_le
      (mul_le_of_le_one_right (by rw [hc₂_def]; positivity) hα_le1)
    linarith [h2000_μ, hα32, mul_nonneg (Nat.cast_nonneg d) hμ0.le]
  have hvar_of : ∀ (k : ℤ), |(k : ℝ)| ≤ 2 → ∀ (hfn : ZMod N → ℝ),
      (∀ x, hfn x = finAvg B_μ.carrier (fun y ↦ setInd A (x + k • y))) →
      (∀ x, hfn x ≤ (1 + c₂) * α) →
      finAvg B.carrier (fun x ↦ (hfn x - α) ^ 2) ≤ 2 * c₂ * α ^ 2 := fun k hk hfn heq hub ↦ by
    have hm := hcv_d hμ0.le k (setInd A) (abs_setInd_le_one A)
    rw [hA_avg, show (fun x ↦ finAvg B_μ.carrier (fun y ↦ setInd A (x + k • y))) = hfn from
      funext fun x ↦ (heq x).symm] at hm
    have hbd : 50 * μ * (d : ℝ) * |(k : ℝ)| ≤ 100 * μ * (d : ℝ) := by
      nlinarith [mul_nonneg hμ0.le (Nat.cast_nonneg d)]
    exact var_le_two_mul_of_ub_of_mean_lb B hα0 hα_le1 (by rw [hc₂_def]; positivity)
      (by rw [hc₂_def]; norm_num) (fun x ↦ by
        rw [heq x]; exact finAvg_nonneg fun _ _ ↦ setInd_nonneg _ _)
      hub (by linarith [(abs_le.mp hm).2, hbd, h100_c2])
  have hvar_1 := hvar_of 1 (by norm_num) α_μ
    (fun _ ↦ finAvg_congr rfl fun _ _ ↦ by rw [one_zsmul]) (hno_1 B_μ (Or.inl rfl))
  have hvar_2 := hvar_of 2 (by norm_num) α_2μ
    (fun _ ↦ finAvg_congr rfl fun _ _ ↦ by rw [two_zsmul, two_mul]) (hno_2 B_μ (Or.inl rfl))
  let X : Finset (ZMod N) :=
    B.carrier.filter fun x ↦ (1 - c₁) * α ≤ α_μ x ∧ (1 - c₁) * α ≤ α_2μ x
  have hX_comp : (#(B.carrier \ X) : ℝ) / (#B.carrier : ℝ) ≤ 1 / 128 := by
    have hpt : ∀ x ∈ B.carrier,
        c₁ ^ 2 * α ^ 2 * setInd (B.carrier \ X) x ≤ (α_μ x - α) ^ 2 + (α_2μ x - α) ^ 2 := by
      intro x hx; by_cases hx_sdiff : x ∈ B.carrier \ X
      · rw [setInd_of_mem hx_sdiff, mul_one]
        have hsq : ∀ v, v < (1 - c₁) * α → c₁ ^ 2 * α ^ 2 ≤ (v - α) ^ 2 := fun v hv ↦
          sub_sq_comm α v ▸ (mul_pow c₁ α 2).symm.trans_le
            (pow_le_pow_left₀ (by rw [hc₁_def]; positivity) (by linarith) 2)
        rcases not_and_or.mp (fun h ↦ (Finset.mem_sdiff.mp hx_sdiff).2
            (Finset.mem_filter.mpr ⟨hx, h⟩)) with h1 | h2 <;> push Not at * <;>
          [linarith [hsq _ h1, sq_nonneg (α_2μ x - α)]; linarith [hsq _ h2, sq_nonneg (α_μ x - α)]]
      · rw [setInd_of_notMem hx_sdiff, mul_zero]; positivity
    have havg := (finAvg_const_mul B.carrier (c₁ ^ 2 * α ^ 2)
      (setInd (B.carrier \ X))).symm.trans_le ((finAvg_le_finAvg hpt).trans_eq (finAvg_add _ _ _))
    rw [finAvg_setInd_of_subset Finset.sdiff_subset] at havg
    exact le_of_mul_le_mul_left ((havg.trans (add_le_add hvar_1 hvar_2)).trans_eq
      (by rw [hc₁_def, hc₂_def]; ring : _ = (c₁ ^ 2 * α ^ 2) * (1 / 128 : ℝ)))
      (by rw [hc₁_def]; positivity)
  let S_3 := B.carrier ×ˢ (B_ν.carrier ×ˢ B_ν.carrier)
  let χ : ZMod N × (ZMod N × ZMod N) → ℝ := fun q ↦
    setInd X q.1 * setInd A (q.1 + 2 * q.2.1 - 2 * q.2.2)
  have hχ_01 : ∀ q ∈ S_3, χ q = 0 ∨ χ q = 1 := fun q _ ↦ by
    dsimp [χ]; rcases setInd_zero_or_one X q.1 with h1 | h1 <;>
      rcases setInd_zero_or_one A (q.1 + 2 * q.2.1 - 2 * q.2.2) with h2 | h2 <;> simp [h1, h2]
  have hM_bounds : (126 / 128 : ℝ) * α ≤ finAvg S_3 χ ∧ finAvg S_3 χ ≤ 2 * α := by
    let M_all := finAvg B.carrier (fun x ↦ finAvg B_ν.carrier (fun s ↦
      finAvg B_ν.carrier (fun t ↦ setInd A (x + 2 * s - 2 * t))))
    have hstep_s : |α - finAvg B.carrier (fun x ↦ finAvg B_ν.carrier (fun s ↦
        setInd A (x + 2 * s)))| ≤ 100 * ν * (d : ℝ) := by
      have hs := hcv_d hν0.le 2 (setInd A) (abs_setInd_le_one A)
      rw [hA_avg, show (fun x ↦ finAvg B_ν.carrier (fun s ↦ setInd A (x + (2 : ℤ) • s))) =
        (fun x ↦ finAvg B_ν.carrier (fun s ↦ setInd A (x + 2 * s))) by
          ext x; exact finAvg_congr rfl fun s _ ↦ by rw [two_zsmul, two_mul],
        Int.cast_ofNat, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hs
      exact hs.trans_eq (by ring)
    have hstep_t : |finAvg B.carrier (fun x ↦ finAvg B_ν.carrier (fun s ↦
        setInd A (x + 2 * s))) - M_all| ≤ 100 * ν * (d : ℝ) := by
      dsimp only [M_all]
      rw [finAvg_comm B.carrier B_ν.carrier, finAvg_comm B.carrier B_ν.carrier, ← finAvg_sub]
      refine abs_finAvg_le_of_le B_ν.carrier _ (by positivity) fun s _ ↦ ?_
      have ht := hcv_d hν0.le (-2) (fun x ↦ setInd A (x + 2 * s)) (fun _ ↦ abs_setInd_le_one A _)
      rw [show (fun x ↦ finAvg B_ν.carrier (fun t ↦ setInd A (x + (-2 : ℤ) • t + 2 * s))) =
        (fun x ↦ finAvg B_ν.carrier (fun t ↦ setInd A (x + 2 * s - 2 * t))) by
          ext x; exact finAvg_congr rfl fun t _ ↦ by
            congr 1; rw [neg_zsmul, two_zsmul, two_mul]; ring,
        Int.cast_neg, Int.cast_ofNat, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at ht
      exact ht.trans_eq (by ring)
    have h200_ν : 200 * ν * (d : ℝ) ≤ c₂ * α := by
      have hc2_31 := (by ring : c₂ * α ^ 3 = (c₂ * α) * α ^ 2).trans_le
        (mul_le_of_le_one_right (by rw [hc₂_def]; positivity) (pow_le_one₀ hα0.le hα_le1))
      linarith [h2000_μ, mul_le_mul_of_nonneg_left hν_le_μ (Nat.cast_nonneg d), hc2_31,
        mul_nonneg (Nat.cast_nonneg d) hν0.le]
    let M_bad := finAvg B.carrier (fun x ↦ finAvg B_ν.carrier (fun s ↦
      finAvg B_ν.carrier (fun t ↦ setInd (B.carrier \ X) x * setInd A (x + 2 * s - 2 * t))))
    have hM_bad : M_bad ≤ (1 + c₂) * α * (1 / 128 : ℝ) := by
      have h1 : M_bad ≤ finAvg B.carrier (fun x ↦ setInd (B.carrier \ X) x * ((1 + c₂) * α)) :=
        finAvg_le_finAvg fun x _ ↦ by
          simp_rw [finAvg_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (setInd_nonneg _ _)
          rw [finAvg_comm B_ν.carrier B_ν.carrier]
          refine (finAvg_le_finAvg fun t _ ↦ ?_).trans_eq (finAvg_const B_ν.carrier_nonempty _)
          rw [show (fun s ↦ setInd A (x + 2 * s - 2 * t)) =
            (fun s ↦ setInd A ((x - 2 * t) + 2 * s)) by ext s; congr 1; ring]
          exact hno_2 B_ν (Or.inr rfl) (x - 2 * t)
      rw [finAvg_mul_const, finAvg_setInd_of_subset Finset.sdiff_subset] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right hX_comp (by rw [hc₂_def]; positivity)).trans_eq
        (by ring))
    have hM_split : finAvg S_3 χ = M_all - M_bad := by
      dsimp only [S_3, χ, M_all, M_bad]
      rw [finAvg_product]; simp_rw [finAvg_product, ← finAvg_sub]
      refine finAvg_congr rfl fun x hx ↦ finAvg_congr rfl fun s _ ↦ finAvg_congr rfl fun t _ ↦ ?_
      by_cases hxX : x ∈ X
      · rw [setInd_of_mem hxX, setInd_of_notMem (fun hs ↦ (Finset.mem_sdiff.mp hs).2 hxX)]; ring
      · rw [setInd_of_notMem hxX, setInd_of_mem (Finset.mem_sdiff.mpr ⟨hx, hxX⟩)]; ring
    rw [hM_split]
    have hc2_mul : c₂ * α ≤ α := by rw [hc₂_def]; exact mul_le_of_le_one_left hα0.le (by norm_num)
    refine ⟨((mul_le_mul_of_nonneg_right (by rw [hc₂_def]; norm_num :
          (126 / 128 : ℝ) ≤ 1 - c₂ - (1 + c₂) * (1 / 128 : ℝ)) hα0.le).trans_eq (by ring)).trans
        (sub_le_sub (by linarith only [(abs_le.mp hstep_s).2, (abs_le.mp hstep_t).2, h200_ν] :
          (1 - c₂) * α ≤ M_all) hM_bad),
      (sub_le_self M_all (finAvg_nonneg fun _ _ ↦ finAvg_nonneg fun _ _ ↦
        finAvg_nonneg fun _ _ ↦ mul_nonneg (setInd_nonneg _ _) (setInd_nonneg _ _))).trans
        (by linarith only [(abs_le.mp hstep_s).1, (abs_le.mp hstep_t).1, h200_ν, hc2_mul])⟩
  let g₁ : ZMod N → ZMod N → ℝ := fun x z ↦ setInd A (x + z) - α_μ x
  let g₂ : ZMod N → ZMod N → ℝ := fun x z ↦ setInd A (x + z) - α_2μ x
  let F : ZMod N × (ZMod N × ZMod N) → ℝ := fun q ↦
    setInd X q.1 * finAvg B_μ.carrier (fun a ↦ g₁ q.1 (a + q.2.1) * g₂ q.1 (2 * a + 2 * q.2.2))
  have hEbal_ge : (1 / 2 : ℝ) * α ^ 3 ≤ |finAvg S_3 (fun q ↦ χ q * F q)| := by
    let avg4 := fun (H : ZMod N → ZMod N → ZMod N → ZMod N → ℝ) ↦ finAvg B.carrier fun x ↦
      finAvg B_ν.carrier fun s ↦ finAvg B_ν.carrier fun t ↦ finAvg B_μ.carrier fun a ↦ H x s t a
    let T₁ := avg4 fun x s t a ↦
      χ (x, (s, t)) * setInd A (x + (a + s)) * setInd A (x + (2 * a + 2 * t))
    let T₂ := avg4 fun x s t a ↦ χ (x, (s, t)) * α_2μ x * setInd A (x + (a + s))
    let T₃ := avg4 fun x s t a ↦ χ (x, (s, t)) * α_μ x * setInd A (x + (2 * a + 2 * t))
    let T₄ := finAvg S_3 (fun q ↦ χ q * (α_μ q.1 * α_2μ q.1))
    have hexp_4 : finAvg S_3 (fun q ↦ χ q * F q) = T₁ - T₂ - T₃ + T₄ := by
      dsimp only [S_3, F, T₁, T₂, T₃, T₄, avg4]; rw [finAvg_product]; simp_rw [finAvg_product]
      rw [← finAvg_sub, ← finAvg_sub, ← finAvg_add]; refine finAvg_congr rfl fun x _ ↦ ?_
      rw [← finAvg_sub, ← finAvg_sub, ← finAvg_add]; refine finAvg_congr rfl fun s _ ↦ ?_
      rw [← finAvg_sub, ← finAvg_sub, ← finAvg_add]; refine finAvg_congr rfl fun t _ ↦ ?_
      rw [← mul_assoc, show χ (x, (s, t)) * setInd X x = χ (x, (s, t)) by
        dsimp [χ]; rw [mul_right_comm, setInd_mul_self], ← finAvg_const_mul,
        ← finAvg_const B_μ.carrier_nonempty (χ (x, (s, t)) * (α_μ x * α_2μ x)), ← finAvg_sub,
        ← finAvg_sub, ← finAvg_add]
      exact finAvg_congr rfl fun a _ ↦ by dsimp [g₁, g₂]; ring
    have hT₁_ub : T₁ ≤ (1 / 9 : ℝ) * α ^ 3 := by
      have hpt : ∀ x s t a : ZMod N, χ (x, (s, t)) * setInd A (x + (a + s)) *
          setInd A (x + (2 * a + 2 * t)) ≤ if a = s - 2 * t then 1 else 0 := fun x s t a ↦ by
        have hite : (0 : ℝ) ≤ if a = s - 2 * t then 1 else 0 := by split_ifs <;> norm_num
        dsimp [χ]
        by_cases h1 : x + 2 * s - 2 * t ∈ A <;> [skip; simpa [setInd_of_notMem h1] using hite]
        by_cases h2 : x + (a + s) ∈ A <;> [skip; simpa [setInd_of_notMem h2] using hite]
        by_cases h3 : x + (2 * a + 2 * t) ∈ A <;> [skip; simpa [setInd_of_notMem h3] using hite]
        have ha_eq : a = s - 2 * t := by linear_combination -(hA_free h1 h2 h3 (by ring))
        rw [setInd_of_mem h1, setInd_of_mem h2, setInd_of_mem h3, ha_eq]
        simpa only [↓reduceIte, mul_one] using setInd_le_one X x
      have hinv_le : (#B_μ.carrier : ℝ)⁻¹ ≤ (1 / 9 : ℝ) * α ^ 3 :=
        (inv_anti₀ (by positivity) hBμ_card).trans_eq (by rw [mul_inv, inv_pow, inv_inv]; ring)
      refine (finAvg_le_finAvg fun x _ ↦ (finAvg_le_finAvg fun s _ ↦ (finAvg_le_finAvg fun t _ ↦
        (finAvg_le_finAvg fun a _ ↦ hpt x s t a).trans ((finAvg_def _ _ ▸ (mul_le_mul_of_nonneg_left
          (by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (mul_one _)).trans hinv_le)).trans_eq
        (finAvg_const B_ν.carrier_nonempty _)).trans_eq
        (finAvg_const B_ν.carrier_nonempty _)).trans_eq (finAvg_const B.carrier_nonempty _)
    have hρ_νμ : 0 ≤ ν / μ := (div_pos hν0 hμ0).le
    have hBν_dil : B_ν.carrier ⊆ (B_μ.dilate (ν / μ)).carrier := by
      dsimp [B_μ, B_ν]; rw [B.dilate_dilate hμ0.le hρ_νμ, div_mul_cancel₀ _ hμ0.ne']
    have hT_lb_of : ∀ (w : ZMod N → ℝ) (H : ZMod N → ZMod N → ZMod N → ZMod N → ℝ),
        (∀ x ∈ X, ∀ s ∈ B_ν.carrier, ∀ t ∈ B_ν.carrier,
          (1 - c₁) * α ≤ w x ∧ (1 - 2 * c₁) * α ≤ finAvg B_μ.carrier (H x s t)) →
        (1 - c₁) * (1 - 2 * c₁) * α ^ 2 * finAvg S_3 χ ≤
          avg4 (fun x s t a ↦ χ (x, (s, t)) * w x * H x s t a) := fun w H hbd ↦ by
      dsimp only [avg4, S_3]; rw [finAvg_product]; simp_rw [finAvg_product, ← finAvg_const_mul]
      refine finAvg_le_finAvg fun x _ ↦ finAvg_le_finAvg fun s hs ↦ finAvg_le_finAvg fun t ht ↦ ?_
      rw [finAvg_const_mul B_μ.carrier (χ (x, (s, t)) * w x)]
      by_cases hxX : x ∈ X
      · obtain ⟨hw, hH⟩ := hbd x hxX s hs t ht
        have hp := (by ring : (1 - c₁) * (1 - 2 * c₁) * α ^ 2 =
          ((1 - c₁) * α) * ((1 - 2 * c₁) * α)).trans_le (mul_le_mul hw hH
            (by rw [hc₁_def]; positivity)
            ((mul_nonneg (by rw [hc₁_def]; norm_num) hα0.le).trans hw))
        exact (mul_le_mul_of_nonneg_right hp
          (mul_nonneg (setInd_nonneg _ _) (setInd_nonneg _ _))).trans_eq (by ring)
      · simp [χ, setInd_of_notMem hxX]
    have hsh_fn : ∀ (g : ZMod N → ℝ), (∀ z, |g z| ≤ 1) → ∀ s ∈ B_ν.carrier,
        |finAvg B_μ.carrier (fun a ↦ g (a + s)) - finAvg B_μ.carrier g| ≤ c₁ * α :=
      fun g hg s hs ↦ ((BohrSet.abs_finAvg_shift_sub_le B_μ hreg_μ hρ_νμ (hBν_dil hs) g hg).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) (by positivity))).trans
        (hc₁_def ▸ h24_νμ)
    have hT₂_lb : (1 - c₁) * (1 - 2 * c₁) * α ^ 2 * finAvg S_3 χ ≤ T₂ :=
      hT_lb_of α_2μ (fun x s _ a ↦ setInd A (x + (a + s))) fun x hxX s hs _ _ ↦
        ⟨(Finset.mem_filter.mp hxX).2.2, by linarith only [(Finset.mem_filter.mp hxX).2.1,
          (abs_le.mp (hsh_fn (fun a ↦ setInd A (x + a)) (fun _ ↦ abs_setInd_le_one A _) s hs)).1]⟩
    have hT₃_lb : (1 - c₁) * (1 - 2 * c₁) * α ^ 2 * finAvg S_3 χ ≤ T₃ :=
      hT_lb_of α_μ (fun x _ t a ↦ setInd A (x + (2 * a + 2 * t))) fun x hxX _ _ t ht ↦ by
        have hsh := hsh_fn (fun a ↦ setInd A (x + 2 * a)) (fun _ ↦ abs_setInd_le_one A _) t ht
        rw [show (fun a ↦ setInd A (x + 2 * (a + t))) =
          (fun a ↦ setInd A (x + (2 * a + 2 * t))) by ext a; congr 1; ring] at hsh
        exact ⟨(Finset.mem_filter.mp hxX).2.1, by linarith only [(Finset.mem_filter.mp hxX).2.2,
          (abs_le.mp hsh).1]⟩
    have hT₄_ub : T₄ ≤ (1 + c₂) ^ 2 * α ^ 2 * finAvg S_3 χ := by
      dsimp [T₄]; rw [← finAvg_const_mul]; refine finAvg_le_finAvg fun q _ ↦ ?_
      have hprod_ub := (mul_le_mul (hno_1 B_μ (Or.inl rfl) q.1) (hno_2 B_μ (Or.inl rfl) q.1)
        (finAvg_nonneg fun _ _ ↦ setInd_nonneg _ _) (by rw [hc₂_def]; positivity)).trans_eq
        (by ring : ((1 + c₂) * α) * ((1 + c₂) * α) = (1 + c₂) ^ 2 * α ^ 2)
      exact (mul_le_mul_of_nonneg_left hprod_ub
        (mul_nonneg (setInd_nonneg _ _) (setInd_nonneg _ _))).trans_eq (mul_comm _ _)
    have hcomb_M : ((1 + c₂) ^ 2 - 2 * (1 - c₁) * (1 - 2 * c₁)) * α ^ 2 * finAvg S_3 χ ≤
        (-8185 / 8192 : ℝ) * (126 / 128) * α ^ 3 := by
      have hM_nn : 0 ≤ α ^ 2 * finAvg S_3 χ :=
        mul_nonneg (sq_nonneg α) ((by positivity : 0 < (126 / 128 : ℝ) * α).le.trans hM_bounds.1)
      have h1 := mul_le_mul_of_nonneg_right (by rw [hc₁_def, hc₂_def]; norm_num :
        (1 + c₂) ^ 2 - 2 * (1 - c₁) * (1 - 2 * c₁) ≤ -8185 / 8192) hM_nn
      have h2 := mul_le_mul_of_nonpos_left hM_bounds.1
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-8185 / 8192 : ℝ) ≤ 0) (sq_nonneg α))
      linarith [h1, h2]
    have htot := (add_le_add hT₁_ub
      (((sub_le_sub (sub_le_sub hT₄_ub hT₂_lb) hT₃_lb).trans_eq (by ring)).trans hcomb_M)).trans
      ((by ring : (1 / 9 : ℝ) * α ^ 3 + (-8185 / 8192 : ℝ) * (126 / 128) * α ^ 3 =
        ((1 / 9 : ℝ) + (-8185 / 8192 : ℝ) * (126 / 128)) * α ^ 3).trans_le
        (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ -(1 / 2 : ℝ)) (pow_nonneg hα0.le 3)))
    exact (by linarith [hexp_4, htot] :
      (1 / 2 : ℝ) * α ^ 3 ≤ -finAvg S_3 (fun q ↦ χ q * F q)).trans (neg_le_abs _)
  have hFr_lb : (α ^ 2 / 8) ^ r ≤ finAvg S_3 (fun q ↦ |F q| ^ r) := by
    have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ (Real.log_pos one_lt_two)).mp hr_log)
    rw [Real.exp_log (by positivity : 0 < 2 * α⁻¹), mul_comm (r : ℝ), Real.exp_mul,
      Real.exp_log zero_lt_two, Real.rpow_natCast] at hexp
    have h1_le_2rα : 1 ≤ (2 : ℝ) ^ r * (2 * α) := by
      have hm := mul_le_mul_of_nonneg_right hexp hα0.le
      rw [mul_assoc, inv_mul_cancel₀ hα0.ne', mul_one] at hm; linarith only [hm, hα0]
    have hpow_alg : (2 * α) ^ (r - 1) * (α ^ 2 / 8) ^ r * ((2 : ℝ) ^ r * (2 * α)) =
        ((1 / 2 : ℝ) * α ^ 3) ^ r := by
      rcases r with _ | m; · omega
      rw [Nat.succ_sub_one, show (2 * α) ^ m * (α ^ 2 / 8) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) *
        (2 * α)) = ((2 * α) ^ m * (2 * α)) * ((α ^ 2 / 8) ^ (m + 1) * (2 : ℝ) ^ (m + 1)) by ring,
        ← pow_succ, ← mul_pow, ← mul_pow]; congr 1; ring
    exact le_of_mul_le_mul_left ((le_mul_of_one_le_right (by positivity) h1_le_2rα).trans
      ((hpow_alg.trans_le (pow_le_pow_left₀ (by positivity) hEbal_ge r)).trans
        ((abs_finAvg_mul_pow_le_of_zero_or_one hr1 hχ_01 F).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ((by positivity : 0 < (126 / 128 : ℝ) * α).le.trans hM_bounds.1)
            hM_bounds.2 (r - 1)) (finAvg_nonneg fun _ _ ↦ by positivity))))) (by positivity)
  obtain ⟨x₀, _, hx₀_ge⟩ := Finset.exists_le_of_sum_le B.carrier_nonempty (by
    rw [finAvg_product, finAvg_def] at hFr_lb
    simpa [Finset.sum_const, nsmul_eq_mul] using (le_inv_mul_iff₀ hB_pos).mp hFr_lb :
      ∑ _x ∈ B.carrier, (α ^ 2 / 8) ^ r ≤
        ∑ x ∈ B.carrier, finAvg (B_ν.carrier ×ˢ B_ν.carrier) (fun st ↦ |F (x, st)| ^ r))
  have hx₀_mem_X : x₀ ∈ X := by_contra fun hx₀_not ↦ by
    have h0 : finAvg (B_ν.carrier ×ˢ B_ν.carrier) (fun st ↦ |F (x₀, st)| ^ r) = 0 := by
      rw [finAvg_def, Finset.sum_eq_zero fun st _ ↦ by
        simp [F, setInd_of_notMem hx₀_not, zero_pow (by omega : r ≠ 0)], mul_zero]
    linarith only [hx₀_ge, h0, (by positivity : 0 < (α ^ 2 / 8) ^ r)]
  let A'₁ := A.image (· - x₀); let A'₂ := A.image (fun z ↦ (2 : ZMod N)⁻¹ * (z - x₀))
  let b₁ : ZMod N × ZMod N → ℝ := fun p ↦ setInd A'₁ p.2 - finAvg B_μ.carrier (setInd A'₁)
  let b₂ : ZMod N × ZMod N → ℝ := fun p ↦ setInd A'₂ p.2 - finAvg B_μ.carrier (setInd A'₂)
  have hα₁_eq : finAvg B_μ.carrier (setInd A'₁) = α_μ x₀ :=
    finAvg_congr rfl fun a _ ↦ setInd_image_sub A x₀ a
  have hα₂_eq : finAvg B_μ.carrier (setInd A'₂) = α_2μ x₀ :=
    finAvg_congr rfl fun a _ ↦ setInd_image_inv_two_mul_sub hN A x₀ a
  have hvs_12 : (α ^ 2 / 8) ^ r ≤ vsInner B_μ.carrier B_ν.carrier r (fun _ ↦ b₁) (fun _ ↦ b₂) := by
    refine hx₀_ge.trans_eq ?_; simp_rw [hr_even.pow_abs, vsInner_const, finAvg_product]
    refine finAvg_congr rfl fun s _ ↦ finAvg_congr rfl fun t _ ↦ ?_
    congr 1; dsimp [F]; rw [setInd_of_mem hx₀_mem_X, one_mul]
    exact finAvg_congr rfl fun a _ ↦ by
      dsimp [b₁, b₂, g₁, g₂]; rw [finAvg_const B_ν.carrier_nonempty, hα₁_eq, hα₂_eq,
        setInd_image_sub, setInd_image_inv_two_mul_sub hN, show 2 * (a + t) = 2 * a + 2 * t by ring]
  have hprod_ge := (pow_le_pow_left₀ (by positivity) (hvs_12.trans (le_abs_self _)) 2).trans
    (sq_abs_vsInner_le_mul B_μ.carrier B_ν.carrier r (fun _ ↦ b₁) (fun _ ↦ b₂))
  by_cases hb1 : (α ^ 2 / 8) ^ r ≤ vsInner B_μ.carrier B_ν.carrier r (fun _ ↦ b₁) (fun _ ↦ b₁)
  · exact ⟨A'₁, threeAPFree_image_sub hA_free x₀, hα₁_eq ▸ (Finset.mem_filter.mp hx₀_mem_X).2.1,
      hα₁_eq ▸ hno_1 B_μ (Or.inl rfl) x₀,
      (vsNorm_pow_two_mul B_μ.carrier B_ν.carrier hr1 _).symm ▸ hb1⟩
  · have hb2 : (α ^ 2 / 8) ^ r ≤ vsInner B_μ.carrier B_ν.carrier r (fun _ ↦ b₂) (fun _ ↦ b₂) :=
      by_contra fun hlt ↦ by linarith only [hprod_ge, (mul_lt_mul'' (not_le.mp hb1) (not_le.mp hlt)
        (vsInner_self_nonneg B_μ.carrier B_ν.carrier r _)
        (vsInner_self_nonneg B_μ.carrier B_ν.carrier r _)).trans_eq (sq _).symm]
    exact ⟨A'₂, threeAPFree_image_inv_two_mul_sub hN hA_free x₀,
      hα₂_eq ▸ (Finset.mem_filter.mp hx₀_mem_X).2.2, hα₂_eq ▸ hno_2 B_μ (Or.inl rfl) x₀,
      (vsNorm_pow_two_mul B_μ.carrier B_ν.carrier hr1 _).symm ▸ hb2⟩

/-- **One-dimensional Kelley–Meka Steps 1–4 dichotomy (`km1d_sifting_or_increment`)**. -/
theorem km1d_sifting_or_increment {N : ℕ} [NeZero N] (hN : Odd N)
    (B : BohrSet N) (hB_reg : B.IsRegular) {d : ℕ} (hd : 1 ≤ d) (hrank : B.rank ≤ d)
    {A : Finset (ZMod N)} (hA_sub : A ⊆ B.carrier) (hA_free : ThreeAPFree (A : Set (ZMod N)))
    {α : ℝ} (hα0 : 0 < α) (hdens : (#A : ℝ) = α * (#B.carrier : ℝ))
    {μ ν ξ : ℝ} (hμ0 : 0 < μ) (hν0 : 0 < ν) (hξ0 : 0 < ξ)
    (hreg_μ : (B.dilate μ).IsRegular) (hreg_ν : (B.dilate ν).IsRegular)
    (hBμ_card : 9 * α⁻¹ ^ 3 ≤ (#(B.dilate μ).carrier : ℝ))
    {r : ℕ} (hr_even : Even r) (hr_ge16 : 2 ^ 16 ≤ r)
    (hr_log : Real.log (2 * α⁻¹) / Real.log 2 ≤ (r : ℝ))
    (hμ_ub : μ ≤ (2 : ℝ) ^ (-35 : ℤ) * α ^ 3 / (2000 * (d : ℝ)))
    (hν_ub : ν ≤ (1 / ((2 : ℝ) ^ 20 * (d : ℝ))) * (α ^ 2 / 32) ^ (64 * r) * μ)
    (hξ_ub : ξ ≤ (1 / (100 * ((64 * r : ℕ) + 1 : ℝ) * (d : ℝ))) * (α ^ 2 / 8) ^ (64 * r) * ν) :
    (∃ B' : BohrSet N, (B' = B.dilate μ ∨ B' = B.dilate ν) ∧
      ∃ A' : Finset (ZMod N), A' ⊆ B'.carrier ∧ ThreeAPFree (A' : Set (ZMod N)) ∧
        (1 + (2 : ℝ) ^ (-35 : ℤ)) * α * (#B'.carrier : ℝ) ≤ (#A' : ℝ)) ∨
    (∃ (A' : Finset (ZMod N)) (s'₀ : ZMod N) (D Y Z : Finset (ZMod N)),
      ThreeAPFree (A' : Set (ZMod N)) ∧
      let α₀ := finAvg (B.dilate μ).carrier (setInd A')
      (1 - (2 : ℝ) ^ (-13 : ℤ)) * α ≤ α₀ ∧
      α₀ ≤ (1 + (2 : ℝ) ^ (-35 : ℤ)) * α ∧
      (∀ s ∈ (B.dilate ν).carrier,
        finAvg (B.dilate μ).carrier (fun a ↦ setInd A' (a + s)) ≤
          α₀ + 24 * (d : ℝ) * (ν / μ)) ∧
      s'₀ ∈ (B.dilate ν).carrier ∧ D ⊆ (B.dilate ν).carrier ∧
      Y ⊆ (B.dilate ν).carrier ∧ Z ⊆ (B.dilate ξ).carrier ∧ #Y ≤ #D ∧
      (∀ u ∈ D, (1 + 1 / 512 : ℝ) * α₀ ^ 2 ≤
        finAvg (B.dilate μ).carrier (fun a ↦ setInd A' (a + u) * setInd A' (a + s'₀))) ∧
      (let β := (#Y : ℝ) / (#(B.dilate ν).carrier : ℝ)
       let γ := (#Z : ℝ) / (#(B.dilate ξ).carrier : ℝ)
       (1 - (2 : ℝ) ^ (-12 : ℤ)) * β * γ ≤
         finAvg (B.dilate ν).carrier (fun y ↦ finAvg (B.dilate ξ).carrier (fun z ↦
           setInd D (y - z) * setInd Y y * setInd Z z)) ∧
       (1 / 2 : ℝ) * α₀ ^ (2 * (64 * r)) ≤ β ∧
       (1 / 2 : ℝ) * α₀ ^ (2 * (64 * r)) ≤ γ ∧
       (1 / 2 : ℝ) * α₀ ^ (2 * (64 * r)) ≤ (#D : ℝ) / (#(B.dilate ν).carrier : ℝ))) := by
  classical
  by_cases hinc : ∃ B' : BohrSet N, (B' = B.dilate μ ∨ B' = B.dilate ν) ∧
      ∃ A' : Finset (ZMod N), A' ⊆ B'.carrier ∧ ThreeAPFree (A' : Set (ZMod N)) ∧
        (1 + (2 : ℝ) ^ (-35 : ℤ)) * α * (#B'.carrier : ℝ) ≤ (#A' : ℝ)
  · exact Or.inl hinc
  right
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hr'_ge22 : 2 ^ 22 ≤ 64 * r := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα_le1 : α ≤ 1 := le_of_mul_le_mul_right (hdens.symm.trans_le
    ((Nat.cast_le.mpr (Finset.card_le_card hA_sub)).trans_eq (one_mul _).symm))
    (Nat.cast_pos.mpr B.card_carrier_pos)
  have hα2_32_le1 : α ^ 2 / 32 ≤ 1 := by linarith [pow_le_one₀ (n := 2) hα0.le hα_le1]
  have hν_le_μ : ν ≤ μ := hν_ub.trans (mul_le_of_le_one_left hμ0.le ((mul_le_of_le_one_right
    (by positivity) (pow_le_one₀ (n := 64 * r) (by positivity) hα2_32_le1)).trans
    ((div_le_one (by positivity)).mpr (by linarith [(Nat.one_le_cast.mpr hd : (1 : ℝ) ≤ d)]))))
  have h24_νμ : 24 * (ν / μ) * (d : ℝ) ≤ (2 : ℝ) ^ (-13 : ℤ) * α := by
    have hm : (d : ℝ) * (ν / μ) ≤ (1 / (2 : ℝ) ^ 20) * (α ^ 2 / 32) ^ (64 * r) :=
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ hμ0).mpr hν_ub) hd_pos.le).trans_eq (by field_simp)
    have hp_α : (α ^ 2 / 32) ^ (64 * r) ≤ α := by
      rw [show 64 * r = (64 * r - 1) + 1 by omega, pow_succ]
      exact (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (n := 64 * r - 1) (by positivity) hα2_32_le1)).trans
        (by rw [sq]; linarith [mul_le_of_le_one_right hα0.le hα_le1])
    have h1 := (by ring : 24 * (ν / μ) * (d : ℝ) = 24 * ((d : ℝ) * (ν / μ))).trans_le
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 24))
    have h2 := mul_le_mul (by norm_num : (24 : ℝ) * (1 / (2 : ℝ) ^ 20) ≤ (2 : ℝ) ^ (-13 : ℤ))
      hp_α (by positivity) (by positivity)
    exact h1.trans ((by ring : _ = (24 * (1 / (2 : ℝ) ^ 20)) * (α ^ 2 / 32) ^ (64 * r)).trans_le h2)
  have hno_1 : ∀ B' : BohrSet N, (B' = B.dilate μ ∨ B' = B.dilate ν) → ∀ x : ZMod N,
      finAvg B'.carrier (fun a ↦ setInd A (x + a)) ≤ (1 + (2 : ℝ) ^ (-35 : ℤ)) * α :=
    fun B' hB' x ↦ by_contra fun hgt ↦ by
      push Not at hgt; simp_rw [← setInd_image_sub A x, finAvg_setInd_eq_div] at hgt
      exact hinc ⟨B', hB', (A.image (· - x)) ∩ B'.carrier, Finset.inter_subset_right,
        (threeAPFree_image_sub hA_free x).mono (by exact_mod_cast Finset.inter_subset_left),
        ((lt_div_iff₀ (Nat.cast_pos.mpr B'.card_carrier_pos)).mp hgt).le⟩
  have hno_2 : ∀ B' : BohrSet N, (B' = B.dilate μ ∨ B' = B.dilate ν) → ∀ x : ZMod N,
      finAvg B'.carrier (fun a ↦ setInd A (x + 2 * a)) ≤ (1 + (2 : ℝ) ^ (-35 : ℤ)) * α :=
    fun B' hB' x ↦ by_contra fun hgt ↦ by
      push Not at hgt; simp_rw [← setInd_image_inv_two_mul_sub hN A x, finAvg_setInd_eq_div] at hgt
      exact hinc ⟨B', hB', (A.image (fun z ↦ (2 : ZMod N)⁻¹ * (z - x))) ∩ B'.carrier,
        Finset.inter_subset_right, (threeAPFree_image_inv_two_mul_sub hN hA_free x).mono
          (by exact_mod_cast Finset.inter_subset_left),
        ((lt_div_iff₀ (Nat.cast_pos.mpr B'.card_carrier_pos)).mp hgt).le⟩
  obtain ⟨A', hA'_free, hα₀_lb, hα₀_ub, himbal⟩ :=
    km1d_step12_imbalance hN B hB_reg hrank hA_sub hA_free hα0 hdens hμ0 hν0 hν_le_μ
      hreg_μ hBμ_card hr_even hr1 hr_log
      (by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2000 * d)).mp hμ_ub]) h24_νμ hno_1 hno_2
  have hρ_νμ : 0 ≤ ν / μ := (div_pos hν0 hμ0).le
  have hBν_dil : (B.dilate ν).carrier ⊆ ((B.dilate μ).dilate (ν / μ)).carrier := by
    rw [B.dilate_dilate hμ0.le hρ_νμ, div_mul_cancel₀ _ hμ0.ne']
  have hrank_μ : (B.dilate μ).rank ≤ d := (B.rank_dilate μ).symm ▸ hrank
  obtain ⟨s'₀, D, Y, Z, hs'₀, hD_sub, hY_sub, hZ_sub, hYD, hD_corr, hDYZ⟩ :=
    km1d_step4_sifting B hd hrank hμ0 hν0 hξ0 hν_le_μ hα0 hreg_μ hreg_ν hα₀_lb hr'_ge22
      (km1d_step3_unbalancing (B.dilate μ) hreg_μ hd hrank_μ hρ_νμ hα0 (B.dilate ν).carrier_nonempty
        hBν_dil hα₀_lb hα₀_ub hr_even hr2 himbal ((div_le_iff₀ hμ0).mpr hν_ub)) hξ_ub
  refine ⟨A', s'₀, D, Y, Z, hA'_free, hα₀_lb, hα₀_ub, fun s hs ↦ ?_, hs'₀, hD_sub, hY_sub, hZ_sub,
    hYD, hD_corr, hDYZ.1, hDYZ.2.1, hDYZ.2.2.1, hDYZ.2.2.2⟩
  linarith [(abs_le.mp (BohrSet.abs_finAvg_shift_sub_le (B.dilate μ) hreg_μ hρ_νμ (hBν_dil hs)
    (setInd A') (abs_setInd_le_one A'))).2, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank_μ)
    (by positivity : 0 ≤ 24 * (ν / μ))]

end KelleyMeka1D

/-! ### 3. Varnavides Supersaturation and Corollary 2 Reduction -/

section VarnavidesAndCor2

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact (by norm_num : (4 : ℝ) = 2 * 2).trans_le
    ((mul_le_mul h1 h1 zero_le_two (by positivity)).trans_eq (by rw [← Real.exp_add]; norm_num))

/-- For any six-point-configuration-free set `B : Finset ℤ`, the set of 3-AP parameter pairs
`{(x, y) ∈ [1, n] × [1, n] : x ∈ B ∧ x + y ∈ B ∧ x + 2 * y ∈ B}` is skew-corner-free. -/
theorem isSkewCornerFree_threeAP_pairs (n : ℕ) {B : Finset ℤ}
    (hB : IsSixPointConfigFree (B : Set ℤ)) :
    IsSkewCornerFree
      ((((Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n).filter fun p ↦
          p.1 ∈ B ∧ p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  rw [isSkewCornerFree_iff]; intro x y y' a h1 h2 h3
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2 h3
  exact (hB ⟨Finset.mem_coe.mpr h1.2.1, Finset.mem_coe.mpr h1.2.2.1,
    Finset.mem_coe.mpr (by rw [two_smul, ← two_mul]; exact h1.2.2.2),
    Finset.mem_coe.mpr (by rw [add_assoc]; exact h2.2.2.1), Finset.mem_coe.mpr (by
      rw [two_smul, two_smul, show x + (y + y) + (a + a) = x + 2 * (y + a) by ring]
      exact h2.2.2.2), Finset.mem_coe.mpr h3.2.1⟩).resolve_left (by omega)

private lemma not_cor2_bound_Icc (n : ℕ) (hn2 : 2 ≤ n) (hn3 : n ≤ 3) :
    let B : Finset ℤ := Finset.Icc (1 : ℤ) n
    B ⊆ Finset.Icc (1 : ℤ) n ∧ IsSixPointConfigFree (B : Set ℤ) ∧
      ∀ c' : ℝ, 0 < c' → Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ) < (#B : ℝ) := by
  refine ⟨Subset.rfl, fun x y a ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ?_, fun c' hc' ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_Icc, two_smul] at h1 h2 h3 h4 h5 h6; omega
  · rw [Int.card_Icc]; have h1n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have he := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc') (Real.rpow_pos_of_pos (Real.log_pos h1n) c'))
    exact (mul_lt_of_lt_one_left (by positivity : (0 : ℝ) < n) he).trans_eq
      (by rw [add_sub_cancel_right]; norm_cast)

/-- Counterexample to the unthresholded Corollary 2 bound at `n = 2`. -/
theorem not_cor2_bound_n_eq_two :
    let B : Finset ℤ := Finset.Icc (1 : ℤ) 2
    B ⊆ Finset.Icc (1 : ℤ) (2 : ℕ) ∧ IsSixPointConfigFree (B : Set ℤ) ∧
      ∀ c' : ℝ, 0 < c' → Real.exp (-c' * (Real.log (2 : ℕ)) ^ c') * ((2 : ℕ) : ℝ) < (#B : ℝ) :=
  not_cor2_bound_Icc 2 le_rfl (by decide)

/-- Counterexample to the unthresholded Corollary 2 bound at `n = 3`. -/
theorem not_cor2_bound_n_eq_three :
    let B : Finset ℤ := Finset.Icc (1 : ℤ) 3
    B ⊆ Finset.Icc (1 : ℤ) (3 : ℕ) ∧ IsSixPointConfigFree (B : Set ℤ) ∧
      ∀ c' : ℝ, 0 < c' → Real.exp (-c' * (Real.log (3 : ℕ)) ^ c') * ((3 : ℕ) : ℝ) < (#B : ℝ) :=
  not_cor2_bound_Icc 3 (by decide) le_rfl

private lemma card_le_sub_one_of_isSixPointConfigFree {n : ℕ} (hn : 4 ≤ n) {B : Finset ℤ}
    (hB_sub : B ⊆ Finset.Icc (1 : ℤ) n) (hB_free : IsSixPointConfigFree (B : Set ℤ)) :
    #B ≤ n - 1 := by
  refine Nat.le_sub_one_of_lt ((Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hB_sub, ?_⟩)).trans_eq (by rw [Int.card_Icc]; omega))
  rintro rfl
  have hm : ∀ k : ℤ, 1 ≤ k → k ≤ n → k ∈ ((Finset.Icc (1 : ℤ) n : Finset ℤ) : Set ℤ) :=
    fun k h1 h2 ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  rcases hB_free (⟨hm 2 (by omega) (by omega), hm 3 (by omega) (by omega),
    by rw [two_smul]; exact hm 4 (by omega) (by omega), hm 2 (by omega) (by omega),
    by rw [two_smul]; exact hm 2 (by omega) (by omega), hm 1 (by omega) (by omega)⟩ :
      HasSixPointConfig ((Finset.Icc (1 : ℤ) n : Finset ℤ) : Set ℤ) 2 1 (-1)) with h | h <;> omega

/-- **Varnavides supersaturation for 3-term arithmetic progressions**. -/
theorem exists_many_threeAP_of_roth_bound {C₀ c₀ : ℝ} (_hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (hroth : ∀ ⦃m : ℕ⦄, 3 ≤ m → ∀ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) m →
      ThreeAPFree (S : Set ℤ) →
      (#S : ℝ) ≤ C₀ * Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ)) :
    ∃ C_v : ℝ, 1 ≤ C_v ∧ ∀ ⦃n : ℕ⦄ {B : Finset ℤ}, B.Nonempty → B ⊆ Finset.Icc (1 : ℤ) n →
      let β : ℝ := (#B : ℝ) / (n : ℝ)
      Real.exp (C_v * (Real.log (4 * β⁻¹)) ^ C_v) ≤ (n : ℝ) →
      Real.exp (-C_v * (Real.log (4 * β⁻¹)) ^ C_v) * (n : ℝ) ^ 2 ≤
        (#((Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n).filter fun p ↦
            p.1 ∈ B ∧ p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B) : ℝ) := by
  classical
  set C₁ : ℝ := max 1 C₀; set p : ℝ := max 1 (1 / c₀)
  set A₀ : ℝ := max 2 ((Real.log C₁ + 1) / c₀); set C_v : ℝ := max p (3 * A₀ ^ p + 6)
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _; have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  have hp_ge1 : 1 ≤ p := le_max_left _ _; have hCv_ge1 : 1 ≤ C_v := hp_ge1.trans (le_max_left _ _)
  refine ⟨C_v, hCv_ge1, fun {n B} hB_ne hB_sub hn_lb ↦ ?_⟩
  let β : ℝ := (#B : ℝ) / (n : ℝ)
  obtain ⟨b₀, hb₀⟩ := hB_ne; obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hB_sub hb₀)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨b₀, hb₀⟩)) hn_pos
  have hβ_le1 : β ≤ 1 := (div_le_one hn_pos).mpr
    (Nat.cast_le.mpr ((Finset.card_le_card hB_sub).trans_eq (by rw [Int.card_Icc]; omega)))
  set v : ℝ := Real.log (4 * β⁻¹)
  have hv1 : 1 < v := by
    rw [← Real.exp_lt_exp, Real.exp_log (by rw [← div_eq_mul_inv]; positivity)]
    have h4β : 4 ≤ 4 * β⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hβ_pos]; linarith
    linarith [Real.exp_one_lt_d9]
  have hv_pos : 0 < v := zero_lt_one.trans hv1
  have hvCv_ge1 : 1 ≤ v ^ C_v := Real.one_le_rpow hv1.le (by positivity)
  set u : ℝ := Real.log C₁ + v; set L : ℝ := max 2 ((u / c₀) ^ (1 / c₀))
  have hL_ge2 : 2 ≤ L := le_max_left _ _
  have hu_nn : 0 ≤ u := add_nonneg (Real.log_nonneg hC₁_ge1) hv_pos.le
  have hL_ub : L ≤ A₀ ^ p * v ^ C_v := by
    have hA₀2 : 2 ≤ A₀ := le_max_left _ _
    refine max_le ((hA₀2.trans ((Real.rpow_one A₀).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hp_ge1))).trans
      (le_mul_of_one_le_right (by positivity) hvCv_ge1)) ?_
    have huc₀_le : u / c₀ ≤ A₀ * v := (div_le_iff₀ hc₀).mpr (by
      have h1 : Real.log C₁ + 1 ≤ A₀ * c₀ := (div_le_iff₀ hc₀).mp (le_max_right _ _)
      dsimp [u]; nlinarith [Real.log_nonneg hC₁_ge1, hv1, hv_pos])
    have h2 : (A₀ * v) ^ (1 / c₀) ≤ A₀ ^ p * v ^ p := by
      rw [← Real.mul_rpow (by linarith : 0 ≤ A₀) hv_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (le_max_right _ _)
    exact ((Real.rpow_le_rpow (div_nonneg hu_nn hc₀.le) huc₀_le (by positivity)).trans h2).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv1.le (le_max_left _ _))
        (by positivity))
  set M : ℕ := ⌈Real.exp L⌉₊
  have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hM_ge_expL : Real.exp L ≤ (M : ℝ) := Nat.le_ceil _
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM4 : (4 : ℝ) ≤ (M : ℝ) :=
    (four_le_exp_two.trans (Real.exp_le_exp.mpr hL_ge2)).trans hM_ge_expL
  have hM_ub : (M : ℝ) ≤ Real.exp (L + 1) :=
    ((Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.exp L)).le.trans
      (by linarith [four_le_exp_two.trans (Real.exp_le_exp.mpr hL_ge2)])).trans
      ((mul_le_mul_of_nonneg_left hexp1_ge2 (by positivity)).trans_eq (Real.exp_add L 1).symm)
  have hroth_M : ∀ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) M →
      (β / 4) * (M : ℝ) < (#S : ℝ) → ¬ ThreeAPFree (S : Set ℤ) := fun S hS hgt hfree ↦ by
    have hr := hroth (by exact_mod_cast (by linarith : (3 : ℝ) ≤ M) : 3 ≤ M) S hS hfree
    have hrpowM := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hu_nn hc₀.le) _)
      ((le_max_right _ _).trans ((Real.log_exp L).symm.trans_le
        (Real.log_le_log (by positivity) hM_ge_expL))) hc₀.le
    rw [← Real.rpow_mul (div_nonneg hu_nn hc₀.le), one_div_mul_cancel hc₀.ne',
      Real.rpow_one] at hrpowM
    have hmul_c₀ := mul_le_mul_of_nonneg_left hrpowM hc₀.le
    rw [mul_div_cancel₀ _ hc₀.ne'] at hmul_c₀
    have he1 : Real.exp (-c₀ * (Real.log (M : ℝ)) ^ c₀) ≤ C₁⁻¹ * (β / 4) :=
      (Real.exp_le_exp.mpr (by linarith only [hmul_c₀] :
        -c₀ * (Real.log (M : ℝ)) ^ c₀ ≤ -u)).trans_eq (by
        rw [show -u = -Real.log C₁ + (-v) by dsimp [u]; ring, Real.exp_add, Real.exp_neg,
          Real.exp_log hC₁_pos, Real.exp_neg, Real.exp_log (by positivity), mul_inv, inv_inv]; ring)
    have hexp_ub := (mul_le_mul (le_max_right 1 C₀) he1 (by positivity) hC₁_pos.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hC₁_pos.ne', one_mul])
    linarith [hr, mul_le_mul_of_nonneg_right hexp_ub hM_pos.le]
  have hCv_L6 : L + 6 ≤ C_v * v ^ C_v := by
    have hAp : 0 < A₀ ^ p := by positivity
    have h1 := mul_le_mul_of_nonneg_right ((by linarith : A₀ ^ p + 6 ≤ 3 * A₀ ^ p + 6).trans
      (le_max_right p _)) (by positivity : 0 ≤ v ^ C_v)
    linarith [hL_ub, hvCv_ge1]
  have hn_ge_32M : (32 : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
    have hexp5 : (32 : ℝ) ≤ Real.exp 5 := ((by norm_num : (32 : ℝ) = (2 : ℝ) ^ 5).trans_le
      (pow_le_pow_left₀ zero_le_two hexp1_ge2 5)).trans_eq (by simp [← Real.exp_nat_mul])
    exact ((mul_le_mul hexp5 hM_ub (by positivity) (by positivity)).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)).trans ((Real.exp_le_exp.mpr hCv_L6).trans hn_lb)
  set D : ℕ := n / (2 * M); have h2MD_le : 2 * M * D ≤ n := Nat.mul_div_le n (2 * M)
  have hD_ge16 : 16 ≤ D := by
    have hdiv := Nat.div_le_div_right (c := 2 * M) (by exact_mod_cast hn_ge_32M : 32 * M ≤ n)
    rwa [show 32 * M = (2 * M) * 16 by ring,
      Nat.mul_div_right _ (by exact_mod_cast (by linarith : (0 : ℝ) < 2 * M))] at hdiv
  have hn_le_4MD : (n : ℝ) ≤ 4 * (M : ℝ) * (D : ℝ) := by
    have h2M_pos : 0 < 2 * M := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * (M : ℝ))
    exact_mod_cast (Nat.lt_mul_div_succ n h2M_pos).le.trans (by
      rw [show 4 * M * D = (2 * M) * (2 * D) by ring]
      exact Nat.mul_le_mul_left (2 * M) (by change D + 1 ≤ 2 * D; omega))
  let I_d : ℤ → Finset ℤ := fun d ↦ Finset.Icc (1 - (M : ℤ) * d) (n : ℤ)
  let S_ad : ℤ → ℤ → Finset ℤ := fun a d ↦ (Finset.Icc (1 : ℤ) M).filter fun j ↦ a + j * d ∈ B
  let Good_d : ℤ → Finset ℤ := fun d ↦ (I_d d).filter fun a ↦ (β / 4) * (M : ℝ) < (#(S_ad a d) : ℝ)
  have hGood_card : ∀ d ∈ Finset.Icc (1 : ℤ) D, (β / 2) * (n : ℝ) ≤ (#(Good_d d) : ℝ) := by
    intro d hd; obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    have hMd_le_n : (M : ℤ) * d ≤ (n : ℤ) := by
      have := Int.mul_le_mul_of_nonneg_left hdD (by positivity : (0 : ℤ) ≤ M)
      linarith [show 2 * (M : ℤ) * (D : ℤ) ≤ (n : ℤ) by exact_mod_cast h2MD_le]
    have hId_card : (#(I_d d) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.Icc_subset_Icc (by omega) le_rfl :
        I_d d ⊆ Finset.Icc (1 - (n : ℤ)) (n : ℤ))).trans_eq (by rw [Int.card_Icc]; omega)
    have hsum_S : ∑ a ∈ I_d d, #(S_ad a d) = M * #B := by
      simp only [S_ad, Finset.card_filter]; rw [Finset.sum_comm]
      have hj_eq : ∀ j ∈ Finset.Icc (1 : ℤ) M,
          (∑ a ∈ I_d d, if a + j * d ∈ B then 1 else 0) = #B := fun j hj ↦ by
        rw [← Finset.card_filter]; obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj
        have hjd1 : 1 ≤ j * d := by nlinarith
        have hjdM : j * d ≤ (M : ℤ) * d := Int.mul_le_mul_of_nonneg_right hjM (by omega)
        have himg : (I_d d).filter (fun a ↦ a + j * d ∈ B) = B.image (fun b ↦ b - j * d) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_image, I_d, Finset.mem_Icc]
          refine ⟨fun ⟨_, hab⟩ ↦ ⟨a + j * d, hab, by ring⟩, fun ⟨b, hb, heq⟩ ↦ ?_⟩
          subst heq; obtain ⟨_, _⟩ := Finset.mem_Icc.mp (hB_sub hb)
          exact ⟨⟨by omega, by omega⟩, by simpa [sub_add_cancel] using hb⟩
        rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ by linarith]
      rw [Finset.sum_congr rfl hj_eq, Finset.sum_const, Int.card_Icc, smul_eq_mul]; congr 1; omega
    have hsum_ub := (((by exact_mod_cast hsum_S : (∑ a ∈ I_d d, (#(S_ad a d) : ℝ)) =
        (M : ℝ) * (#B : ℝ)).trans (by dsimp [β]; rw [div_mul_cancel₀ _ hn_pos.ne']; ring) :
      _ = β * (n : ℝ) * (M : ℝ)).symm.trans_le (Finset.sum_le_sum fun a ha ↦
        show (#(S_ad a d) : ℝ) ≤ (if a ∈ Good_d d then (M : ℝ) else 0) + (β / 4) * (M : ℝ) by
          by_cases hg : a ∈ Good_d d
          · simp only [hg, ↓reduceIte]
            have hleM : (#(S_ad a d) : ℝ) ≤ M := by
              exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
                (by rw [Int.card_Icc]; omega)
            linarith [(by positivity : 0 ≤ (β / 4) * (M : ℝ))]
          · simp only [hg, ↓reduceIte, zero_add]
            exact not_lt.mp fun hlt ↦ hg (Finset.mem_filter.mpr ⟨ha, hlt⟩))).trans_eq
      Finset.sum_add_distrib
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum_ub
    exact le_of_mul_le_mul_right (by
      linarith [mul_le_mul_of_nonneg_right hId_card (by positivity : 0 ≤ (β / 4) * (M : ℝ)),
        show 2 * (n : ℝ) * ((β / 4) * (M : ℝ)) = ((β / 2) * (n : ℝ)) * (M : ℝ) by ring,
        show β * (n : ℝ) * (M : ℝ) = 2 * (((β / 2) * (n : ℝ)) * (M : ℝ)) by ring]) hM_pos
  let A_B := (Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n).filter fun p ↦
    p.1 ∈ B ∧ p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B
  let Good := (Finset.Icc (1 : ℤ) D).sigma Good_d
  have hex_jk : ∀ p ∈ Good, ∃ jk ∈ Finset.Icc (1 : ℤ) M ×ˢ Finset.Icc (1 : ℤ) M,
      (p.2 + jk.1 * p.1, jk.2 * p.1) ∈ A_B := by
    rintro ⟨d, a⟩ hp; obtain ⟨hd, ha⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd; change 1 ≤ d at hd1; change d ≤ (D : ℤ) at hdD
    have hnot_free := hroth_M (S_ad a d) (Finset.filter_subset _ _) (Finset.mem_filter.mp ha).2
    simp only [ThreeAPFree, Finset.mem_coe, not_forall] at hnot_free
    obtain ⟨j₁, hj₁, j₂, hj₂, j₃, hj₃, hap, hne⟩ := hnot_free
    obtain ⟨j, k, hj_mem, hjk_mem, hj2k_mem, hk1⟩ :
        ∃ j k : ℤ, j ∈ S_ad a d ∧ j + k ∈ S_ad a d ∧ j + 2 * k ∈ S_ad a d ∧ 1 ≤ k := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨j₁, j₂ - j₁, hj₁, by simpa using hj₂, by convert hj₃ using 1; omega, by omega⟩
      · refine ⟨j₃, j₁ - j₂, hj₃, ?_, ?_, by omega⟩ <;> [convert hj₂ using 1; convert hj₁ using 1]
          <;> omega
    obtain ⟨hj_Icc, ha_j⟩ := Finset.mem_filter.mp hj_mem
    obtain ⟨_, ha_jk⟩ := Finset.mem_filter.mp hjk_mem
    obtain ⟨hj2k_Icc, ha_j2k⟩ := Finset.mem_filter.mp hj2k_mem
    have hkM : k ≤ (M : ℤ) := by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj_Icc; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hj2k_Icc; omega
    have hkd_Icc : k * d ∈ Finset.Icc (1 : ℤ) n := by
      have hkMD : k * d ≤ (M : ℤ) * (D : ℤ) := Int.mul_le_mul hkM hdD (by omega) (by positivity)
      have h2MD_int : 2 * (M : ℤ) * (D : ℤ) ≤ (n : ℤ) := by exact_mod_cast h2MD_le
      exact Finset.mem_Icc.mpr ⟨by nlinarith, by linarith⟩
    refine ⟨(j, k), Finset.mem_product.mpr ⟨hj_Icc, Finset.mem_Icc.mpr ⟨hk1, hkM⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB_sub ha_j, hkd_Icc⟩, ha_j,
        by convert ha_jk using 1; ring, by convert ha_j2k using 1; ring⟩⟩
  let Φ : (Σ _ : ℤ, ℤ) → (ℤ × ℤ) × (ℤ × ℤ) := fun p ↦ if hp : p ∈ Good then
      ((p.2 + (hex_jk p hp).choose.1 * p.1, (hex_jk p hp).choose.2 * p.1), (hex_jk p hp).choose)
    else ((0, 0), (0, 0))
  have hGood_ub : (#Good : ℝ) ≤ (#A_B : ℝ) * (M : ℝ) ^ 2 := by
    have hc := Finset.card_le_card_of_injOn Φ (s := Good)
      (t := A_B ×ˢ (Finset.Icc (1 : ℤ) M ×ˢ Finset.Icc (1 : ℤ) M)) (fun p hp ↦ by
        have hp' : p ∈ Good := hp; dsimp only [Φ]; simp only [hp', ↓reduceDIte]
        exact Finset.mem_product.mpr ⟨(hex_jk p hp').choose_spec.2, (hex_jk p hp').choose_spec.1⟩)
      (by rintro ⟨d₁, a₁⟩ hp₁ ⟨d₂, a₂⟩ hp₂ heq
          have hp₁' : (⟨d₁, a₁⟩ : Σ _ : ℤ, ℤ) ∈ Good := hp₁
          have hp₂' : (⟨d₂, a₂⟩ : Σ _ : ℤ, ℤ) ∈ Good := hp₂
          dsimp only [Φ] at heq; simp only [hp₁', hp₂', ↓reduceDIte] at heq
          obtain ⟨hxy, hjk_eq⟩ := Prod.mk.inj heq; obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hxy
          have hk1 : 1 ≤ (hex_jk ⟨d₁, a₁⟩ hp₁').choose.2 :=
            (Finset.mem_Icc.mp (Finset.mem_product.mp (hex_jk ⟨d₁, a₁⟩ hp₁').choose_spec.1).2).1
          rw [← hjk_eq] at hx_eq hy_eq; obtain rfl : d₁ = d₂ := mul_left_cancel₀ (by omega) hy_eq
          obtain rfl : a₁ = a₂ := by linarith
          rfl)
    rw [Finset.card_product, Finset.card_product, Int.card_Icc,
      add_sub_cancel_right, Int.toNat_natCast, ← sq] at hc; exact_mod_cast hc
  have hGood_lb : (D : ℝ) * ((β / 2) * (n : ℝ)) ≤ (#Good : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine (?_ : _ = ∑ _d ∈ Finset.Icc (1 : ℤ) D, (β / 2) * (n : ℝ)).trans_le
      (Finset.sum_le_sum hGood_card)
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]; congr 1
    exact_mod_cast (by rw [add_sub_cancel_right, Int.toNat_natCast] :
      ((D : ℤ) + 1 - 1).toNat = D).symm
  have hAB_M3 : (β / 8) * (n : ℝ) ^ 2 ≤ (#A_B : ℝ) * (M : ℝ) ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left hn_le_4MD (by positivity : 0 ≤ (β / 8) * (n : ℝ)),
      mul_le_mul_of_nonneg_left (hGood_lb.trans hGood_ub) hM_pos.le,
      show ((β / 8) * (n : ℝ)) * (n : ℝ) = (β / 8) * (n : ℝ) ^ 2 by ring,
      show ((β / 8) * (n : ℝ)) * (4 * (M : ℝ) * (D : ℝ)) =
        (M : ℝ) * ((D : ℝ) * ((β / 2) * (n : ℝ))) by ring,
      show (M : ℝ) * ((#A_B : ℝ) * (M : ℝ) ^ 2) = (#A_B : ℝ) * (M : ℝ) ^ 3 by ring]
  have hexp_M3 : Real.exp (-C_v * v ^ C_v) * (M : ℝ) ^ 3 ≤ β / 8 := by
    have hM3 : (M : ℝ) ^ 3 ≤ Real.exp (3 * L + 3) := (pow_le_pow_left₀ hM_pos.le hM_ub 3).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    have hCv_3L : 3 * L + v + 4 ≤ C_v * v ^ C_v := by
      have hAp : 0 < A₀ ^ p := by positivity
      have hv_le := (Real.rpow_one v).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hv1.le hCv_ge1)
      have h1 := mul_le_mul_of_nonneg_right
        ((by linarith : 3 * A₀ ^ p + 5 ≤ 3 * A₀ ^ p + 6).trans (le_max_right p _))
        (by positivity : 0 ≤ v ^ C_v)
      linarith [hL_ub, hv_le, hvCv_ge1]
    have hexp_comb : Real.exp (-C_v * v ^ C_v) * Real.exp (3 * L + 3) ≤ (β / 4) * (1 / 2) := by
      rw [← Real.exp_add]
      refine (Real.exp_le_exp.mpr (by linarith : -C_v * v ^ C_v + (3 * L + 3) ≤ -v + (-1))).trans ?_
      rw [Real.exp_add, Real.exp_neg, Real.exp_log (mul_pos (by norm_num) (inv_pos.mpr hβ_pos)),
        Real.exp_neg]
      exact mul_le_mul (by rw [mul_inv, inv_inv]; linarith) ((inv_anti₀ zero_lt_two
        hexp1_ge2).trans_eq (one_div 2).symm) (by positivity) (by positivity)
    exact ((mul_le_mul_of_nonneg_left hM3 (by positivity)).trans hexp_comb).trans_eq (by ring)
  exact le_of_mul_le_mul_right (((by ring :
      (Real.exp (-C_v * v ^ C_v) * (n : ℝ) ^ 2) * (M : ℝ) ^ 3 =
      (Real.exp (-C_v * v ^ C_v) * (M : ℝ) ^ 3) * (n : ℝ) ^ 2).trans_le
    (mul_le_mul_of_nonneg_right hexp_M3 (by positivity))).trans hAB_M3) (by positivity)

/-- **Corollary 2 reduction from prefactored skew-corner and Roth bounds**. -/
theorem cor2_of_prefactored_skew_corner_and_roth
    (hskew : ∃ C_s > 0, ∃ c > 0, ∀ ⦃n : ℕ⦄, 4 ≤ n → ∀ A : Finset (ℤ × ℤ),
      A ⊆ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n → IsSkewCornerFree (A : Set (ℤ × ℤ)) →
      (#A : ℝ) ≤ C_s * Real.exp (-c * (Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2)
    (hroth : ∃ C₀ > 0, ∃ c₀ > 0, ∀ ⦃m : ℕ⦄, 3 ≤ m → ∀ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) m →
      ThreeAPFree (S : Set ℤ) →
      (#S : ℝ) ≤ C₀ * Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ)) :
    ∃ c' : ℝ, 0 < c' ∧
      (∀ ⦃n : ℕ⦄, n ≠ 2 → n ≠ 3 → ∀ B : Finset ℤ, B ⊆ Finset.Icc (1 : ℤ) n →
        IsSixPointConfigFree (B : Set ℤ) →
        (#B : ℝ) ≤ Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ)) ∧
      (∀ (n : ℕ) (B : Finset ℤ), B ⊆ Finset.Icc (1 : ℤ) n → IsSixPointConfigFree (B : Set ℤ) →
        (#B : ℝ) ≤ 2 * Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ)) := by
  obtain ⟨C_s, _hCs, c, hc, hskew⟩ := hskew; obtain ⟨C₀, hC₀, c₀, hc₀, hroth⟩ := hroth
  obtain ⟨C_v, hCv_ge1, hvarn⟩ := exists_many_threeAP_of_roth_bound hC₀ hc₀ hroth
  have hCv_pos : 0 < C_v := zero_lt_one.trans_le hCv_ge1
  set c₁ : ℝ := min c 1; set C_s1 : ℝ := max 1 C_s; set θ : ℝ := c₁ / (2 * C_v)
  have hc₁_pos : 0 < c₁ := lt_min hc zero_lt_one
  have hCs1_ge1 : 1 ≤ C_s1 := le_max_left _ _; have hθ_pos : 0 < θ := by positivity
  set L₀ : ℝ := max 2 (max ((2 * Real.log C_s1 / c₁ + 1) ^ (1 / c₁))
    (max (((2 : ℝ) ^ C_v / θ) ^ (2 / c₁)) ((Real.log 4) ^ (1 / θ))))
  have hL₀_ge2 : 2 ≤ L₀ := le_max_left _ _; set N₀ : ℝ := Real.exp L₀
  have h1_N₀_pos : 0 < 1 - 1 / N₀ := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith [four_le_exp_two.trans (Real.exp_le_exp.mpr hL₀_ge2)]
  set δ₀ : ℝ := -Real.log (1 - 1 / N₀)
  have hδ₀_pos : 0 < δ₀ := neg_pos.mpr (Real.log_neg h1_N₀_pos (sub_lt_self 1 (by positivity)))
  set c' : ℝ := min (1 / 6) (min θ (δ₀ / L₀))
  have hc'_pos : 0 < c' := lt_min (by norm_num) (lt_min hθ_pos (by positivity))
  have hmain : ∀ ⦃n : ℕ⦄, n ≠ 2 → n ≠ 3 → ∀ B : Finset ℤ, B ⊆ Finset.Icc (1 : ℤ) n →
      IsSixPointConfigFree (B : Set ℤ) →
      (#B : ℝ) ≤ Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ) := by
    intro n hn2 hn3 B hB_sub hB_free
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Finset.subset_empty.mp (hB_sub.trans (by decide)), Finset.card_empty,
        Nat.cast_zero, mul_zero, le_refl]
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [Nat.cast_one, Real.log_one, Real.zero_rpow hc'_pos.ne', mul_zero, Real.exp_zero, one_mul]
      exact_mod_cast (Finset.card_le_card hB_sub).trans (by decide)
    have hn4 : 4 ≤ n := by omega
    rcases B.eq_empty_or_nonempty with rfl | hB_ne
    · simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
    have hn_pos : (0 : ℝ) < n := by positivity
    set L_n : ℝ := Real.log (n : ℝ)
    have hLn_gt1 : 1 < L_n := by
      have hn4_R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      rw [← Real.exp_lt_exp, Real.exp_log hn_pos]; linarith [Real.exp_one_lt_d9]
    rcases lt_or_ge L_n L₀ with hLn_lt | hLn_ge
    · have hcB_nat : #B + 1 ≤ n := by
        have := card_le_sub_one_of_isSixPointConfigFree hn4 hB_sub hB_free; omega
      have hcB : (#B : ℝ) ≤ (1 - 1 / (n : ℝ)) * (n : ℝ) := by
        rw [sub_mul, one_mul, one_div_mul_cancel hn_pos.ne']
        linarith [show (#B : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast hcB_nat]
      have h1_n_N₀ : 1 - 1 / (n : ℝ) ≤ Real.exp (-δ₀) := by
        rw [show Real.exp (-δ₀) = 1 - 1 / N₀ by dsimp [δ₀]; rw [neg_neg, Real.exp_log h1_N₀_pos]]
        linarith [one_div_le_one_div_of_le hn_pos
          ((Real.exp_log hn_pos).symm.trans_le (Real.exp_le_exp.mpr hLn_lt.le))]
      have hc'_L₀ : c' * L_n ^ c' ≤ δ₀ := (mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
        (((Real.rpow_le_rpow_of_exponent_le hLn_gt1.le ((min_le_left (1 / 6) _).trans
          (by norm_num))).trans_eq (Real.rpow_one L_n)).trans hLn_lt.le) (by positivity)
        (by positivity)).trans_eq (div_mul_cancel₀ _ (by linarith))
      exact hcB.trans (mul_le_mul_of_nonneg_right
        (h1_n_N₀.trans (Real.exp_le_exp.mpr (by linarith))) hn_pos.le)
    · let β : ℝ := (#B : ℝ) / (n : ℝ)
      have hβ_pos : 0 < β := div_pos (Nat.cast_pos.mpr hB_ne.card_pos) hn_pos
      have hβ_le1 : β ≤ 1 := (div_le_one hn_pos).mpr
        (Nat.cast_le.mpr ((Finset.card_le_card hB_sub).trans_eq (by rw [Int.card_Icc]; omega)))
      set v : ℝ := Real.log (4 * β⁻¹)
      have hv_pos : 0 < v := Real.log_pos (by
        have : 4 ≤ 4 * β⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hβ_pos]; linarith
        linarith)
      have hc₁_v : (c₁ / 2) * L_n ^ c₁ ≤ C_v * v ^ C_v := by
        rcases lt_or_ge (n : ℝ) (Real.exp (C_v * v ^ C_v)) with hn_lt_v | hn_ge_v
        · have hLn_v := (Real.log_le_log hn_pos hn_lt_v.le).trans_eq (Real.log_exp _)
          have hp1 := (Real.rpow_le_rpow_of_exponent_le hLn_gt1.le (min_le_right c 1)).trans_eq
            (Real.rpow_one _)
          exact ((mul_le_mul (by linarith [min_le_right c 1] : c₁ / 2 ≤ 1) hp1 (by positivity)
            zero_le_one).trans_eq (one_mul _)).trans hLn_v
        · have hv_ab := hvarn hB_ne hB_sub hn_ge_v
          have hs_ab := hskew hn4 _ (Finset.filter_subset _ _)
            (isSkewCornerFree_threeAP_pairs n hB_free)
          have hc_ge := Real.rpow_le_rpow_of_exponent_le hLn_gt1.le (min_le_left c 1)
          have hs_ab' : (#((Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n).filter fun p ↦
              p.1 ∈ B ∧ p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B) : ℝ) ≤
              Real.exp (Real.log C_s1 - c₁ * L_n ^ c₁) * (n : ℝ) ^ 2 := by
            refine hs_ab.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (zero_lt_one.trans_le hCs1_ge1)]
            exact mul_le_mul (le_max_right 1 C_s) (Real.exp_le_exp.mpr (by
              linarith [mul_le_mul (min_le_left c 1) hc_ge (by positivity) hc.le]))
              (by positivity) (by positivity)
          have hlin := Real.exp_le_exp.mp
            (le_of_mul_le_mul_right (hv_ab.trans hs_ab') (by positivity : 0 < (n : ℝ) ^ 2))
          have hbase_nn : 0 ≤ 2 * Real.log C_s1 / c₁ + 1 := add_nonneg
            (div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hCs1_ge1)) hc₁_pos.le) zero_le_one
          have hr := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn (1 / c₁))
            (((le_max_left _ _).trans (le_max_right _ _)).trans hLn_ge) hc₁_pos.le
          rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hc₁_pos.ne', Real.rpow_one] at hr
          have hm := mul_le_mul_of_nonneg_left hr hc₁_pos.le
          rw [mul_add, mul_div_cancel₀ _ hc₁_pos.ne'] at hm; linarith
      have hv_pow : θ * L_n ^ c₁ ≤ v ^ C_v :=
        (by dsimp [θ]; ring : θ * L_n ^ c₁ = (c₁ / 2) * L_n ^ c₁ / C_v).trans_le
          ((div_le_iff₀ hCv_pos).mpr (hc₁_v.trans_eq (mul_comm _ _)))
      have h2_pow : (2 * L_n ^ θ) ^ C_v ≤ θ * L_n ^ c₁ := by
        have hr := Real.rpow_le_rpow (by positivity) (((le_max_left _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))).trans hLn_ge) (by positivity : 0 ≤ c₁ / 2)
        rw [← Real.rpow_mul (by positivity), show (2 / c₁) * (c₁ / 2) = 1 by
          field_simp [hc₁_pos.ne'], Real.rpow_one, div_le_iff₀ hθ_pos] at hr
        have hm := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ L_n ^ (c₁ / 2))
        have h_lhs : (2 * L_n ^ θ) ^ C_v = (2 : ℝ) ^ C_v * L_n ^ (c₁ / 2) := by
          rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2; dsimp [θ]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hCv_pos.ne']
        have h_rhs : L_n ^ (c₁ / 2) * θ * L_n ^ (c₁ / 2) = θ * L_n ^ c₁ := by
          rw [mul_right_comm, ← Real.rpow_add (by positivity), add_halves, mul_comm]
        linarith
      have h2Ln_v : 2 * L_n ^ θ ≤ v := by
        have hr := Real.rpow_le_rpow (by positivity) (h2_pow.trans hv_pow)
          (by positivity : 0 ≤ 1 / C_v)
        rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul hv_pos.le,
          mul_one_div_cancel hCv_pos.ne', Real.rpow_one, Real.rpow_one] at hr
      have hlog4_le : Real.log 4 ≤ L_n ^ θ := by
        have hr := Real.rpow_le_rpow (by positivity) (((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))).trans hLn_ge) hθ_pos.le
        rwa [← Real.rpow_mul (Real.log_pos (by norm_num)).le, one_div_mul_cancel hθ_pos.ne',
          Real.rpow_one] at hr
      have hθ_le1 : θ ≤ 1 := by
        dsimp [θ]; rw [div_le_one (by positivity)]; linarith [min_le_right c 1, hCv_ge1]
      have hc'_θ : c' ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
      have hc'_Ln : c' * L_n ^ c' ≤ Real.log (β⁻¹) :=
        (mul_le_mul hc'_θ (Real.rpow_le_rpow_of_exponent_le hLn_gt1.le hc'_θ) (by positivity)
          hθ_pos.le).trans (by
            have hv_eq := Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (inv_ne_zero hβ_pos.ne')
            linarith [mul_le_mul_of_nonneg_right hθ_le1 (by positivity : 0 ≤ L_n ^ θ)])
      have he := Real.exp_le_exp.mpr (by linarith : -Real.log (β⁻¹) ≤ -c' * L_n ^ c')
      rw [Real.exp_neg, Real.exp_log (inv_pos.mpr hβ_pos), inv_inv] at he
      exact (div_le_iff₀ hn_pos).mp he
  refine ⟨c', hc'_pos, hmain, fun n B hB_sub hB_free ↦ ?_⟩
  by_cases hn23 : n = 2 ∨ n = 3
  · have hcB : (#B : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hB_sub).trans_eq (by rw [Int.card_Icc]; omega))
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by rcases hn23 with rfl | rfl <;> norm_num)
    have hrpow_le2 : (Real.log (n : ℝ)) ^ c' ≤ 2 :=
      ((Real.rpow_le_rpow hlog_pos.le ((Real.log_le_log (by rcases hn23 with rfl | rfl <;> norm_num)
          ((by rcases hn23 with rfl | rfl <;> norm_num : (n : ℝ) ≤ 4).trans
            four_le_exp_two)).trans_eq (Real.log_exp 2)) hc'_pos.le).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          ((min_le_left (1 / 6) _).trans (by norm_num)))).trans_eq (Real.rpow_one 2)
    have he := Real.exp_le_exp.mpr (by
      linarith [mul_le_mul (min_le_left (1 / 6) (min θ (δ₀ / L₀))) hrpow_le2 (by positivity)
        (by norm_num), Real.log_two_gt_d9] : -Real.log 2 ≤ -c' * (Real.log (n : ℝ)) ^ c')
    rw [Real.exp_neg, Real.exp_log zero_lt_two, ← one_div] at he
    exact hcB.trans ((one_mul (n : ℝ)).symm.trans_le
      (mul_le_mul_of_nonneg_right (by linarith [he]) (Nat.cast_nonneg n)))
  · push Not at hn23; exact (hmain hn23.1 hn23.2 B hB_sub hB_free).trans (by
      linarith [(by positivity : 0 ≤ Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ))])

/-- **Corollary 2 (`main.tex` lines 266–273, sharp `n ∉ {2, 3}` form)**. -/
theorem cor2_of_skew_corner_and_roth
    (hskew : ∃ c > 0, ∀ (n : ℕ) (A : Finset (ℤ × ℤ)),
      A ⊆ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n → IsSkewCornerFree (A : Set (ℤ × ℤ)) →
      (#A : ℝ) ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2)
    (hroth : ∃ c₀ > 0, ∀ ⦃m : ℕ⦄, 3 ≤ m → ∀ S : Finset ℤ, S ⊆ Finset.Icc (1 : ℤ) m →
      ThreeAPFree (S : Set ℤ) → (#S : ℝ) ≤ Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ)) :
    ∃ c' > 0, ∀ ⦃n : ℕ⦄, n ≠ 2 → n ≠ 3 → ∀ B : Finset ℤ, B ⊆ Finset.Icc (1 : ℤ) n →
      IsSixPointConfigFree (B : Set ℤ) →
      (#B : ℝ) ≤ Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ) := by
  obtain ⟨c, hc, hskew⟩ := hskew; obtain ⟨c₀, hc₀, hroth⟩ := hroth
  have h := cor2_of_prefactored_skew_corner_and_roth
    ⟨1, zero_lt_one, c, hc, fun n _ A hA hf ↦ by simpa using hskew n A hA hf⟩
    ⟨1, zero_lt_one, c₀, hc₀, fun m hm S hS hf ↦ by simpa using hroth hm S hS hf⟩
  exact ⟨_, h.choose_spec.1, h.choose_spec.2.1⟩

/-- **Corollary 2 (unconditional all-`n` prefactored form)**. -/
theorem cor2_two_mul_of_skew_corner_and_roth
    (hskew : ∃ c > 0, ∀ (n : ℕ) (A : Finset (ℤ × ℤ)),
      A ⊆ Finset.Icc (1 : ℤ) n ×ˢ Finset.Icc (1 : ℤ) n → IsSkewCornerFree (A : Set (ℤ × ℤ)) →
      (#A : ℝ) ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ c) * (n : ℝ) ^ 2)
    (hroth : ∃ C₀ > 0, ∃ c₀ > 0, ∀ (m : ℕ) (S : Finset ℤ), S ⊆ Finset.Icc (1 : ℤ) m →
      ThreeAPFree (S : Set ℤ) →
      (#S : ℝ) ≤ C₀ * Real.exp (-c₀ * (Real.log (m : ℝ)) ^ c₀) * (m : ℝ)) :
    ∃ c' > 0, ∀ (n : ℕ) (B : Finset ℤ), B ⊆ Finset.Icc (1 : ℤ) n →
      IsSixPointConfigFree (B : Set ℤ) →
      (#B : ℝ) ≤ 2 * Real.exp (-c' * (Real.log (n : ℝ)) ^ c') * (n : ℝ) := by
  obtain ⟨c, hc, hskew⟩ := hskew; obtain ⟨C₀, hC₀, c₀, hc₀, hroth⟩ := hroth
  have h := cor2_of_prefactored_skew_corner_and_roth
    ⟨1, zero_lt_one, c, hc, fun n _ A hA hf ↦ by simpa using hskew n A hA hf⟩
    ⟨C₀, hC₀, c₀, hc₀, fun m _ S hS hf ↦ hroth m S hS hf⟩
  exact ⟨_, h.choose_spec.1, h.choose_spec.2.2⟩

end VarnavidesAndCor2

end Papers.arxiv_2404_07180
