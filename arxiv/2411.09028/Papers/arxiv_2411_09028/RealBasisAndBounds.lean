module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Harrison, Clare Pruss, "Circulant
   graphs as an example of discrete quantum unique ergodicity", arXiv:2411.09028 (v1),
   https://arxiv.org/abs/2411.09028. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09028.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Non-DQUE Bounds and Real Eigenbasis Classification for Circulant Graphs

This module proves the non-equidistribution results and real orthonormal eigenbasis
classification in Section 4 of Harrison and Pruss (`arXiv:2411.09028v1`):

1. **Proposition 4 (`prop_ndque`, `prop_ndque_of_lt`)**: For any infinite family of odd
   graph orders `n ≥ 3`, the standard real Fourier orthonormal basis
   `SimpleGraph.cycleFourierBasis n` fails to exhibit discrete quantum unique ergodicity (DQUE),
   witnessed at density `p = 1 / 2` (or any `0 < p < √6 / π`) by the vertex intervals
   `S_n = {0, ..., ⌊np/2⌋} ∪ {n - ⌊np/2⌋, ..., n - 1}` and sine eigenmodes
   `s_{(n-1)/2} = SimpleGraph.cycleFourierBasis n ⟨(n + 1) / 2, _⟩`.
2. **Proposition 5 (real orthonormal eigenbasis classification and counterexample)**:
   `exists_rotatedFourierBasis_of_sector_decomposition` and
   `exists_rotatedFourierBasis_of_eigenbasis_finrank_le_two` show that every real orthonormal
   basis respecting the DC sector `span {v₀}` and 2D Fourier sectors `span {c_k, s_k}`
   (`1 ≤ k ≤ (n - 1) / 2`) coincides with `rotatedFourierBasis n θ` for some
   `θ ∈ [0, π / 2]^{(n-1)/2}` up to basis-vector permutation and `±1` signs; conversely,
   `prop_basis_form_literal_counterexample` shows on `C_7(1, 2)` that negating `v₀` gives a
   valid real orthonormal eigenbasis whose range differs from `rotatedFourierBasis 7 θ` for every
   `θ`.
3. **Proposition 6 (`prop_no_dque_max_mult_2`, `prop_no_dque_max_mult_2_of_lt`)**: Every family
   of rotated real Fourier bases `rotatedFourierBasis n (θ n)` (`θ n j ∈ [0, π / 2]`) fails
   DQUE, witnessed by shifted modular vertex intervals around `-n θ_{(n-1)/2} / π` and the
   rotated sine modes `s'_{(n-1)/2}`.

## Source correspondence

- `LMPdraft1.tex` (`arXiv:2411.09028v1`, Section 4):
  - Proposition 4 (`\label{lem: NDQUE}`, lines 403-427): `prop_ndque`, `prop_ndque_of_lt`.
  - Proposition 5 (unlabelled proposition, lines 446-459):
    `exists_rotatedFourierBasis_of_sector_decomposition`,
    `exists_rotatedFourierBasis_of_eigenbasis_finrank_le_two`, and
    `prop_basis_form_literal_counterexample`.
  - Proposition 6 (`\label{propn: no DQUE max mult 2}`, lines 465-508):
    `prop_no_dque_max_mult_2`, `prop_no_dque_max_mult_2_of_lt`.

## Formalization notes

- On `C_7(1, 2)` (and in general), a real orthonormal eigenbasis admits `±1` sign flips and
  basis permutations beyond the literal un-signed set `rotatedFourierBasis n θ`
  (`prop_basis_form_literal_counterexample`), captured sharply by
  `exists_rotatedFourierBasis_of_sector_decomposition`.
- Proposition 6's upper bound is proved via exact discrete index splitting around
  `-n θ_{(n-1)/2} / π` rather than the continuous integral comparison in line 498 of the source.
-/

public section

namespace Papers.arxiv_2411_09028

open Finset Function
open scoped BigOperators InnerProductSpace Matrix

/-! ### Auxiliary Arithmetic, Trig, and Filter Lemmas -/

section Helpers

private lemma neBot_atTop_inf_principal_of_infinite {𝒜 : Set ℕ} (hinf : 𝒜.Infinite) :
    (Filter.atTop ⊓ Filter.principal 𝒜).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨n, hn𝒜, hn_gt⟩ := hinf.exists_gt N
  exact ⟨n, hN n hn_gt.le, hn𝒜⟩

private lemma six_mul_sum_sq_range (m : ℕ) :
    6 * ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma two_mul_half_pred_of_odd {n : ℕ} (hodd : Odd n) :
    2 * ((n - 1) / 2) = n - 1 := by
  obtain ⟨r, rfl⟩ := hodd; omega

private lemma lt_one_of_pi_sq_mul_cube_div_six_lt {p : ℝ} (hp0 : 0 < p)
    (hp_lt : Real.pi ^ 2 * p ^ 3 / 6 < p) : p < 1 := by
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hp3 : 0 < p ^ 3 := pow_pos hp0 3
  have hsq : p ^ 2 < 1 := by nlinarith
  nlinarith

private lemma tendsto_const_div_natCast (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma tendsto_card_div_of_bounds {𝒜 : Set ℕ} (S : ∀ n, Finset (Fin n)) (p : ℝ)
    (hbnd : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜,
      (n : ℝ) * p - 1 < ((S n).card : ℝ) ∧ ((S n).card : ℝ) ≤ (n : ℝ) * p + 1) :
    Filter.Tendsto (fun n ↦ ((S n).card : ℝ) / (n : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) := by
  have hlo : Filter.Tendsto (fun n : ℕ ↦ p - 1 / (n : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_div_natCast 1)).mono_left inf_le_left
  have hhi : Filter.Tendsto (fun n : ℕ ↦ p + 1 / (n : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_div_natCast 1)).mono_left inf_le_left
  have hge1 : ∀ᶠ n : ℕ in Filter.atTop ⊓ Filter.principal 𝒜, 1 ≤ n :=
    (Filter.eventually_ge_atTop 1).filter_mono inf_le_left
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hbnd, hge1] with n ⟨h1, _⟩ hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [sub_le_iff_le_add]
    have hlt := (div_lt_div_iff_of_pos_right hn_pos).mpr h1
    nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne',
      div_mul_cancel₀ ((n : ℝ) * p - 1) hn_pos.ne']
  · filter_upwards [hbnd, hge1] with n ⟨_, h2⟩ hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hle := (div_le_div_iff_of_pos_right hn_pos).mpr h2
    nlinarith [div_mul_cancel₀ (1 : ℝ) hn_pos.ne',
      div_mul_cancel₀ ((n : ℝ) * p + 1) hn_pos.ne']

private lemma sin_sq_le_sq (x : ℝ) : (Real.sin x) ^ 2 ≤ x ^ 2 :=
  sq_le_sq.mpr Real.abs_sin_le_abs

private lemma pm_mul_pm {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private lemma pm_neg {a : ℤ} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> decide

private lemma finrank_span_pair_le {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set E)) ≤ 2 := by
  classical
  exact (finrank_span_le_card ({x, y} : Set E)).trans (by simpa using Finset.card_le_two)

end Helpers

/-! ### 1. Proposition 4: Non-DQUE for `SimpleGraph.cycleFourierBasis` -/

section Prop4NDQUE

private lemma cycleFourierBasis_sin_last_coord_sq {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (k : ℕ) (hk : k ≤ n) :
    let idx : Fin n := ⟨(n + 1) / 2, by omega⟩
    let v : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩
    ‖(SimpleGraph.cycleFourierBasis n idx) v‖ ^ 2 =
      (2 / (n : ℝ)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 := by
  intro idx v
  have h2odd := two_mul_half_pred_of_odd hodd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbasis : (SimpleGraph.cycleFourierBasis n idx) v =
      Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (v.val : ℝ) / (n : ℝ)) := by
    rw [SimpleGraph.cycleFourierBasis_apply]
    simp only [show idx.val ≠ 0 by dsimp [idx]; omega, show 2 * idx.val ≠ n by dsimp [idx]; omega,
      or_self, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, SimpleGraph.cycleFourierVec_apply,
      show ¬ 2 * idx.val ≤ n by dsimp [idx]; omega,
      show n - idx.val = (n - 1) / 2 by dsimp [idx]; omega, SimpleGraph.cycleSinVec_apply]
  rw [hbasis, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  congr 1
  rcases Nat.lt_or_eq_of_le hk with hk_lt | rfl
  · have hv : (v.val : ℝ) = (k : ℝ) := by dsimp [v]; rw [Nat.mod_eq_of_lt hk_lt]
    have hsub1 : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hNat : ((2 * ((n - 1) / 2) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2odd
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hNat
      exact hNat
    have harg : 2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (v.val : ℝ) / (n : ℝ) =
        (k : ℝ) * Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by
      rw [hv]
      calc 2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)
          = Real.pi * ((2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ)) * (k : ℝ) / (n : ℝ) := by ring
        _ = Real.pi * ((n : ℝ) - 1) * (k : ℝ) / (n : ℝ) := by rw [hsub1]
        _ = (k : ℝ) * Real.pi - Real.pi * (k : ℝ) / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, neg_sq, mul_pow,
      Real.cos_sq', Real.sin_nat_mul_pi]
    norm_num
  · have hv : v.val = 0 := by dsimp [v]; simp
    rw [hv, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero,
      mul_div_cancel_right₀ _ hn_pos.ne', Real.sin_pi]

private lemma cycleFourierBasis_sin_last_coord_sq_rev {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    let idx : Fin n := ⟨(n + 1) / 2, by omega⟩
    let v : Fin n := ⟨n - k, by omega⟩
    ‖(SimpleGraph.cycleFourierBasis n idx) v‖ ^ 2 =
      (2 / (n : ℝ)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 := by
  intro idx v
  have h1 := cycleFourierBasis_sin_last_coord_sq hodd hn3 (n - k) (by omega)
  dsimp only at h1
  rw [show (⟨(n - k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = v from
    Fin.ext (Nat.mod_eq_of_lt (by omega))] at h1
  rw [h1]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [show Real.pi * ((n - k : ℕ) : ℝ) / (n : ℝ) = Real.pi - Real.pi * (k : ℝ) / (n : ℝ) by
    rw [Nat.cast_sub (by omega)]; field_simp [hn_pos.ne'], Real.sin_pi_sub]

/-- Non-equidistribution for the standard real Fourier basis (general density `p`): for any
density `0 < p` satisfying `π ^ 2 * p ^ 3 / 6 < p` (equivalently `0 < p < √6 / π`) and any
infinite set `𝒜` of odd integers `n ≥ 3`, `SimpleGraph.cycleFourierBasis` does not exhibit DQUE,
witnessed by vertex intervals `S_n = {0, ..., ⌊np/2⌋} ∪ {n - ⌊np/2⌋, ..., n - 1}` and sine modes
`s_{(n-1)/2}`. -/
theorem prop_ndque_of_lt {𝒜 : Set ℕ} (hinf : 𝒜.Infinite) (h𝒜 : ∀ n ∈ 𝒜, Odd n ∧ 3 ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp_lt : Real.pi ^ 2 * p ^ 3 / 6 < p) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 (fun n ↦ SimpleGraph.cycleFourierBasis n) := by
  intro hDQUE
  have hp1 : p < 1 := lt_one_of_pi_sq_mul_cube_div_six_lt hp0 hp_lt
  have hNeBot : (Filter.atTop ⊓ Filter.principal 𝒜).NeBot :=
    neBot_atTop_inf_principal_of_infinite hinf
  let m : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) * p / 2)
  let S : ∀ n, Finset (Fin n) := fun n ↦
    Finset.univ.filter fun v : Fin n ↦ v.val ≤ m n ∨ n - m n ≤ v.val
  let idx : ∀ n : ℕ, 0 < n → Fin n := fun n hn ↦ ⟨((n + 1) / 2) % n, Nat.mod_lt _ hn⟩
  have hm_bound : ∀ n : ℕ, 1 ≤ n → 2 * m n < n := fun n hn ↦ by
    have hm_le : (m n : ℝ) ≤ (n : ℝ) * p / 2 := Nat.floor_le (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (by nlinarith : 2 * (m n : ℝ) < (n : ℝ))
  let L : ∀ (n : ℕ), 1 ≤ n → Finset (Fin n) := fun n hn ↦
    (Finset.range (m n + 1)).image fun k ↦ ⟨k % n, Nat.mod_lt _ hn⟩
  let R : ∀ (n : ℕ), 1 ≤ n → Finset (Fin n) := fun n hn ↦
    (Finset.Icc 1 (m n)).image fun k ↦ ⟨(n - k) % n, Nat.mod_lt _ hn⟩
  have hL_inj : ∀ (n : ℕ) (hn : 1 ≤ n),
      Set.InjOn (fun k ↦ (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)) (Finset.range (m n + 1)) := by
    intro n hn k₁ hk₁ k₂ hk₂ h
    have h2m := hm_bound n hn
    simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    have hv := congrArg Fin.val h; dsimp only at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; exact hv
  have hR_inj : ∀ (n : ℕ) (hn : 1 ≤ n),
      Set.InjOn (fun k ↦ (⟨(n - k) % n, Nat.mod_lt _ hn⟩ : Fin n)) (Finset.Icc 1 (m n)) := by
    intro n hn k₁ hk₁ k₂ hk₂ h
    have h2m := hm_bound n hn
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
    have hv := congrArg Fin.val h; dsimp only at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hS_split : ∀ (n : ℕ) (hn : 1 ≤ n), S n = L n hn ∪ R n hn := fun n hn ↦ by
    have h2m := hm_bound n hn
    ext v; have hvlt := v.isLt
    simp only [S, L, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨v.val, Nat.lt_succ_of_le h, Fin.ext (Nat.mod_eq_of_lt hvlt)⟩
      · exact Or.inr ⟨n - v.val, ⟨by omega, by omega⟩,
          Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inl (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      · exact Or.inr (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hS_disj : ∀ (n : ℕ) (hn : 1 ≤ n), Disjoint (L n hn) (R n hn) := fun n hn ↦ by
    have h2m := hm_bound n hn
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [L, R, Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hv1 hv2
    rcases hv1 with ⟨k₁, hk₁, rfl⟩; rcases hv2 with ⟨k₂, hk₂, hveq⟩
    have hv := congrArg Fin.val hveq; dsimp only at hv
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hS_card : ∀ n : ℕ, 1 ≤ n → (S n).card = 2 * m n + 1 := fun n hn ↦ by
    rw [hS_split n hn, Finset.card_union_of_disjoint (hS_disj n hn),
      Finset.card_image_of_injOn (hL_inj n hn), Finset.card_image_of_injOn (hR_inj n hn),
      Finset.card_range, Nat.card_Icc]
    omega
  have htend_S : Filter.Tendsto (fun n ↦ ((S n).card : ℝ) / (n : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) := by
    refine tendsto_card_div_of_bounds S p ?_
    filter_upwards [(Filter.eventually_ge_atTop 1).filter_mono inf_le_left] with n hn
    rw [hS_card n hn]
    have hm_gt : (n : ℝ) * p / 2 - 1 < (m n : ℝ) := Nat.sub_one_lt_floor _
    have hm_le : (m n : ℝ) ≤ (n : ℝ) * p / 2 := Nat.floor_le (by positivity)
    constructor <;> push_cast <;> linarith
  have hDQUE_app := ((basisFamilyExhibitsDQUE_def 𝒜 _).mp hDQUE) p S idx htend_S
  have hbound : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜,
      (if hn : 0 < n then
        quantumVertexMass (SimpleGraph.cycleFourierBasis n (idx n hn)) (S n) else 0) ≤
      (Real.pi ^ 2 / 6) * p * (p + 2 / (n : ℝ)) * (p + 1 / (n : ℝ)) := by
    have hmem : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜, n ∈ 𝒜 :=
      Filter.mem_inf_of_right (Filter.mem_principal_self 𝒜)
    have hge3 : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜, 3 ≤ n :=
      (Filter.eventually_ge_atTop 3).filter_mono inf_le_left
    filter_upwards [hmem, hge3] with n hn𝒜 hn3
    obtain ⟨hodd, -⟩ := h𝒜 n hn𝒜
    have hn1 : 1 ≤ n := by omega
    have hn0 : 0 < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    simp only [hn0, ↓reduceDIte]
    have hidx_eq : idx n hn0 = ⟨(n + 1) / 2, by omega⟩ := by
      ext; dsimp [idx]; exact Nat.mod_eq_of_lt (by omega)
    rw [hidx_eq, quantumVertexMass_def, hS_split n hn1, Finset.sum_union (hS_disj n hn1)]
    dsimp [L, R]
    rw [Finset.sum_image (hL_inj n hn1), Finset.sum_image (hR_inj n hn1)]
    have h2m := hm_bound n hn1
    have hsum1 : ∑ k ∈ Finset.range (m n + 1),
        ‖(SimpleGraph.cycleFourierBasis n ⟨(n + 1) / 2, by omega⟩)
          ⟨k % n, Nat.mod_lt _ hn1⟩‖ ^ 2 =
        (2 / (n : ℝ)) * ∑ k ∈ Finset.range (m n + 1),
          (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := by rw [Finset.mem_range] at hk; omega
      exact cycleFourierBasis_sin_last_coord_sq hodd hn3 k hk_lt.le
    have hsum2 : ∑ k ∈ Finset.Icc 1 (m n),
        ‖(SimpleGraph.cycleFourierBasis n ⟨(n + 1) / 2, by omega⟩)
          ⟨(n - k) % n, Nat.mod_lt _ hn1⟩‖ ^ 2 =
        (2 / (n : ℝ)) * ∑ k ∈ Finset.range (m n + 1),
          (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 := by
      have hcongr : ∑ k ∈ Finset.Icc 1 (m n),
          ‖(SimpleGraph.cycleFourierBasis n ⟨(n + 1) / 2, by omega⟩)
            ⟨(n - k) % n, Nat.mod_lt _ hn1⟩‖ ^ 2 =
          ∑ k ∈ Finset.Icc 1 (m n),
            (2 / (n : ℝ)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_Icc.mp hk
        rw [show (⟨(n - k) % n, Nat.mod_lt _ hn1⟩ : Fin n) = ⟨n - k, by omega⟩ from
          Fin.ext (Nat.mod_eq_of_lt (by omega))]
        exact cycleFourierBasis_sin_last_coord_sq_rev hodd hn3 hk'.1 (by omega)
      rw [hcongr, ← Finset.mul_sum]; congr 1
      have hsplit0 : Finset.range (m n + 1) = insert 0 (Finset.Icc 1 (m n)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit0, Finset.sum_insert (by simp)]; simp
    simp_rw [Real.norm_eq_abs] at hsum1 hsum2
    rw [hsum1, hsum2]
    have hsin_bound : ∑ k ∈ Finset.range (m n + 1),
        (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 ≤
        (Real.pi ^ 2 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range (m n + 1), (k : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2
          ≤ (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 := sin_sq_le_sq _
        _ = (Real.pi ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) ^ 2 := by ring
    have hsum_sq : ∑ k ∈ Finset.range (m n + 1), (k : ℝ) ^ 2 =
        (m n : ℝ) * ((m n : ℝ) + 1) * (2 * (m n : ℝ) + 1) / 6 := by
      linarith [six_mul_sum_sq_range (m n)]
    have hm_le : (m n : ℝ) ≤ (n : ℝ) * p / 2 := Nat.floor_le (by positivity)
    have hm_nn : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg _
    have hprod : 4 * ((m n : ℝ) * ((m n : ℝ) + 1) * (2 * (m n : ℝ) + 1)) ≤
        ((n : ℝ) * p) * ((n : ℝ) * p + 2) * ((n : ℝ) * p + 1) := by
      have h1 : 2 * (m n : ℝ) ≤ (n : ℝ) * p := by linarith
      have h2 : 2 * ((m n : ℝ) + 1) ≤ (n : ℝ) * p + 2 := by linarith
      have h3 : 2 * (m n : ℝ) + 1 ≤ (n : ℝ) * p + 1 := by linarith
      calc 4 * ((m n : ℝ) * ((m n : ℝ) + 1) * (2 * (m n : ℝ) + 1))
          = (2 * (m n : ℝ)) * (2 * ((m n : ℝ) + 1)) * (2 * (m n : ℝ) + 1) := by ring
        _ ≤ ((n : ℝ) * p) * ((n : ℝ) * p + 2) * ((n : ℝ) * p + 1) := by gcongr
    calc (2 / (n : ℝ)) * ∑ k ∈ Finset.range (m n + 1),
          (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 +
          (2 / (n : ℝ)) * ∑ k ∈ Finset.range (m n + 1),
            (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2
        = (4 / (n : ℝ)) * ∑ k ∈ Finset.range (m n + 1),
            (Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 2 := by ring
      _ ≤ (4 / (n : ℝ)) *
            ((Real.pi ^ 2 / (n : ℝ) ^ 2) * ∑ k ∈ Finset.range (m n + 1), (k : ℝ) ^ 2) := by
            gcongr
      _ = (Real.pi ^ 2 / (6 * (n : ℝ) ^ 3)) *
            (4 * ((m n : ℝ) * ((m n : ℝ) + 1) * (2 * (m n : ℝ) + 1))) := by rw [hsum_sq]; ring
      _ ≤ (Real.pi ^ 2 / (6 * (n : ℝ) ^ 3)) *
            (((n : ℝ) * p) * ((n : ℝ) * p + 2) * ((n : ℝ) * p + 1)) := by gcongr
      _ = (Real.pi ^ 2 / 6) * p * (p + 2 / (n : ℝ)) * (p + 1 / (n : ℝ)) := by
            field_simp [hn_pos.ne']
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ ↦ (Real.pi ^ 2 / 6) * p * (p + 2 / (n : ℝ)) * (p + 1 / (n : ℝ)))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds (Real.pi ^ 2 * p ^ 3 / 6)) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (Real.pi ^ 2 / 6) * p * (p + 2 / (n : ℝ)) * (p + 1 / (n : ℝ)))
        Filter.atTop (nhds ((Real.pi ^ 2 / 6) * p * (p + 0) * (p + 0))) :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_div_natCast 2))).mul
        (tendsto_const_nhds.add (tendsto_const_div_natCast 1)))
    rw [show (Real.pi ^ 2 / 6) * p * (p + 0) * (p + 0) = Real.pi ^ 2 * p ^ 3 / 6 by ring] at hlim
    exact hlim.mono_left inf_le_left
  exact absurd (le_of_tendsto_of_tendsto hDQUE_app htend_rhs hbound) (not_le_of_gt hp_lt)

/-- For any infinite set `𝒜` of odd integers `n ≥ 3`, the canonical real Fourier orthonormal
basis family `SimpleGraph.cycleFourierBasis` does not exhibit discrete quantum unique ergodicity
(verified at density `p = 1 / 2`). -/
theorem prop_ndque {𝒜 : Set ℕ} (hinf : 𝒜.Infinite) (h𝒜 : ∀ n ∈ 𝒜, Odd n ∧ 3 ≤ n) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 (fun n ↦ SimpleGraph.cycleFourierBasis n) := by
  refine prop_ndque_of_lt hinf h𝒜 (p := 1 / 2) (by norm_num) ?_
  nlinarith [Real.pi_lt_four, Real.pi_pos]

end Prop4NDQUE

/-! ### 2. Proposition 5: Sector Decomposition and `C_7(1, 2)` Counterexample -/

section RealBasisClassification

private lemma extract_twoD_sector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c s u w : E}
    (hc : inner ℝ c c = 1) (hs : inner ℝ s s = 1) (hcs : inner ℝ c s = 0)
    (hu_mem : u ∈ Submodule.span ℝ {c, s}) (hw_mem : w ∈ Submodule.span ℝ {c, s})
    (hu_norm : inner ℝ u u = 1) (hw_norm : inner ℝ w w = 1)
    (huw : inner ℝ u w = 0) :
    ∃ (swap : Bool) (σ₁ σ₂ : ℤ) (θ : ℝ),
      θ ∈ Set.Icc 0 (Real.pi / 2) ∧ (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
      (if swap then
        w = (σ₁ : ℝ) • (Real.cos θ • c + Real.sin θ • s) ∧
        u = (σ₂ : ℝ) • ((-Real.sin θ) • c + Real.cos θ • s)
      else
        u = (σ₁ : ℝ) • (Real.cos θ • c + Real.sin θ • s) ∧
        w = (σ₂ : ℝ) • ((-Real.sin θ) • c + Real.cos θ • s)) := by
  rw [Submodule.mem_span_pair] at hu_mem hw_mem
  obtain ⟨α, β, rfl⟩ := hu_mem
  obtain ⟨γ, δ, rfl⟩ := hw_mem
  have hsc : inner ℝ s c = 0 := by rw [real_inner_comm, hcs]
  have hdot : ∀ a₁ b₁ a₂ b₂ : ℝ,
      inner ℝ (a₁ • c + b₁ • s) (a₂ • c + b₂ • s) = a₁ * a₂ + b₁ * b₂ := fun a₁ b₁ a₂ b₂ ↦ by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hc, hs, hcs, hsc]; ring
  have hab : α ^ 2 + β ^ 2 = 1 := by have := hdot α β α β; rw [hu_norm] at this; nlinarith
  have hgd : γ ^ 2 + δ ^ 2 = 1 := by have := hdot γ δ γ δ; rw [hw_norm] at this; nlinarith
  have horth : α * γ + β * δ = 0 := by have := hdot α β γ δ; rw [huw] at this; exact this.symm
  have hdet_sq : (α * δ - β * γ) ^ 2 = 1 := by
    calc (α * δ - β * γ) ^ 2
        = (α ^ 2 + β ^ 2) * (γ ^ 2 + δ ^ 2) - (α * γ + β * δ) ^ 2 := by ring
      _ = 1 := by rw [hab, hgd, horth]; norm_num
  have htau : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ γ = (τ : ℝ) * (-β) ∧ δ = (τ : ℝ) * α := by
    rcases sq_eq_one_iff.mp hdet_sq with h1 | hneg1
    · exact ⟨1, Or.inl rfl, by linear_combination α * horth - β * h1 - γ * hab,
        by linear_combination β * horth + α * h1 - δ * hab⟩
    · exact ⟨-1, Or.inr rfl, by linear_combination α * horth - β * hneg1 - γ * hab,
        by linear_combination β * horth + α * hneg1 - δ * hab⟩
  obtain ⟨τ, hτ, hγ, hδ⟩ := htau
  by_cases hquad : 0 ≤ α * β
  · let s₁ : ℤ := if 0 ≤ α ∧ 0 ≤ β then 1 else -1
    have hs₁_pm : s₁ = 1 ∨ s₁ = -1 := by dsimp [s₁]; split_ifs <;> simp
    have hs₁_sq : (s₁ : ℝ) * (s₁ : ℝ) = 1 := by rcases hs₁_pm with h | h <;> rw [h] <;> norm_num
    have hα_nn : 0 ≤ (s₁ : ℝ) * α := by
      dsimp [s₁]; split_ifs with h
      · simpa using h.1
      · have hα_le : α ≤ 0 := by_contra fun hlt ↦ by
          push Not at hlt; have hβ : β < 0 := lt_of_not_ge fun h2 ↦ h ⟨hlt.le, h2⟩; nlinarith
        norm_num; linarith
    have hβ_nn : 0 ≤ (s₁ : ℝ) * β := by
      dsimp [s₁]; split_ifs with h
      · simpa using h.2
      · have hβ_le : β ≤ 0 := by_contra fun hlt ↦ by
          push Not at hlt; have hα : α < 0 := lt_of_not_ge fun h1 ↦ h ⟨h1, hlt.le⟩; nlinarith
        norm_num; linarith
    have hsum_sq : ((s₁ : ℝ) * α) ^ 2 + ((s₁ : ℝ) * β) ^ 2 = 1 := by
      calc ((s₁ : ℝ) * α) ^ 2 + ((s₁ : ℝ) * β) ^ 2
          = ((s₁ : ℝ) * (s₁ : ℝ)) * (α ^ 2 + β ^ 2) := by ring
        _ = 1 := by rw [hs₁_sq, hab, mul_one]
    let θ : ℝ := Real.arccos ((s₁ : ℝ) * α)
    have hcos : Real.cos θ = (s₁ : ℝ) * α := Real.cos_arccos (by linarith) (by nlinarith)
    have hsin : Real.sin θ = (s₁ : ℝ) * β := by
      rw [Real.sin_arccos, show 1 - ((s₁ : ℝ) * α) ^ 2 = ((s₁ : ℝ) * β) ^ 2 by linarith,
        Real.sqrt_sq hβ_nn]
    refine ⟨false, s₁, τ * s₁, θ,
      ⟨Real.arccos_nonneg _, (Real.arccos_le_arccos hα_nn).trans_eq Real.arccos_zero⟩,
      hs₁_pm, pm_mul_pm hτ hs₁_pm, ⟨?_, ?_⟩⟩
    · rw [hcos, hsin, smul_add, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, hs₁_sq,
        one_mul, one_mul]
    · rw [hγ, hδ, hcos, hsin, smul_add, smul_smul, smul_smul]; push_cast
      rw [show ((τ : ℝ) * (s₁ : ℝ)) * -((s₁ : ℝ) * β) = (τ : ℝ) * -β by
          linear_combination -(τ : ℝ) * β * hs₁_sq,
        show ((τ : ℝ) * (s₁ : ℝ)) * ((s₁ : ℝ) * α) = (τ : ℝ) * α by
          linear_combination (τ : ℝ) * α * hs₁_sq]
  · have hquad_neg : α * β < 0 := lt_of_not_ge hquad
    let s₂ : ℤ := if 0 ≤ α then 1 else -1
    have hs₂_pm : s₂ = 1 ∨ s₂ = -1 := by dsimp [s₂]; split_ifs <;> simp
    have hs₂_sq : (s₂ : ℝ) * (s₂ : ℝ) = 1 := by rcases hs₂_pm with h | h <;> rw [h] <;> norm_num
    have hnb_nn : 0 ≤ (s₂ : ℝ) * (-β) := by
      dsimp [s₂]; split_ifs with h
      · have hαpos : 0 < α := lt_of_le_of_ne h fun h0 ↦ by
          rw [← h0, zero_mul] at hquad_neg; exact lt_irrefl 0 hquad_neg
        have hβneg : β < 0 := by nlinarith
        norm_num; linarith
      · have hαneg : α < 0 := lt_of_not_ge h
        have hβpos : 0 < β := by nlinarith
        norm_num; linarith
    have hα_nn : 0 ≤ (s₂ : ℝ) * α := by
      dsimp [s₂]; split_ifs with h
      · simpa using h
      · have : α < 0 := lt_of_not_ge h; norm_num; linarith
    have hsum_sq : ((s₂ : ℝ) * (-β)) ^ 2 + ((s₂ : ℝ) * α) ^ 2 = 1 := by
      calc ((s₂ : ℝ) * (-β)) ^ 2 + ((s₂ : ℝ) * α) ^ 2
          = ((s₂ : ℝ) * (s₂ : ℝ)) * (α ^ 2 + β ^ 2) := by ring
        _ = 1 := by rw [hs₂_sq, hab, mul_one]
    let θ : ℝ := Real.arccos ((s₂ : ℝ) * (-β))
    have hcos : Real.cos θ = (s₂ : ℝ) * (-β) := Real.cos_arccos (by linarith) (by nlinarith)
    have hsin : Real.sin θ = (s₂ : ℝ) * α := by
      rw [Real.sin_arccos, show 1 - ((s₂ : ℝ) * (-β)) ^ 2 = ((s₂ : ℝ) * α) ^ 2 by linarith,
        Real.sqrt_sq hα_nn]
    refine ⟨true, τ * s₂, -s₂, θ,
      ⟨Real.arccos_nonneg _, (Real.arccos_le_arccos hnb_nn).trans_eq Real.arccos_zero⟩,
      pm_mul_pm hτ hs₂_pm, pm_neg hs₂_pm, ⟨?_, ?_⟩⟩
    · rw [hγ, hδ, hcos, hsin, smul_add, smul_smul, smul_smul]; push_cast
      rw [show ((τ : ℝ) * (s₂ : ℝ)) * ((s₂ : ℝ) * (-β)) = (τ : ℝ) * -β by
          linear_combination -(τ : ℝ) * β * hs₂_sq,
        show ((τ : ℝ) * (s₂ : ℝ)) * ((s₂ : ℝ) * α) = (τ : ℝ) * α by
          linear_combination (τ : ℝ) * α * hs₂_sq]
    · rw [hcos, hsin, smul_add, smul_smul, smul_smul]; push_cast
      rw [show -(s₂ : ℝ) * -((s₂ : ℝ) * α) = α by linear_combination α * hs₂_sq,
        show -(s₂ : ℝ) * ((s₂ : ℝ) * (-β)) = β by linear_combination β * hs₂_sq]

private lemma mirror_sub_one_lt {n k : ℕ} (hodd : Odd n) (h1 : (n - 1) / 2 < k) (hk : k < n) :
    n - k - 1 < (n - 1) / 2 := by
  obtain ⟨r, rfl⟩ := hodd; omega

private lemma sector_decomp_abstract {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    {ι : Type*} [Fintype ι]
    (F : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (hsec : ∀ i : ι,
      B i ∈ Submodule.span ℝ {F ⟨0, by omega⟩} ∨
      ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ (n - 1) / 2),
        B i ∈ Submodule.span ℝ {F ⟨k, by omega⟩, F ⟨n - k, by omega⟩}) :
    ∃ (e : ι ≃ Fin n) (σ : ι → ℤ) (θ : Fin ((n - 1) / 2) → ℝ),
      (∀ j, θ j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∀ i, (e i).val = 0 → B i = (σ i : ℝ) • F ⟨0, by omega⟩) ∧
      (∀ i (h1 : 1 ≤ (e i).val) (h2 : (e i).val ≤ (n - 1) / 2),
        B i = (σ i : ℝ) • (Real.cos (θ ⟨(e i).val - 1, by omega⟩) • F ⟨(e i).val, by omega⟩ +
          Real.sin (θ ⟨(e i).val - 1, by omega⟩) • F ⟨n - (e i).val, by omega⟩)) ∧
      (∀ i (h1 : (n - 1) / 2 < (e i).val),
        B i = (σ i : ℝ) •
          ((-Real.sin (θ ⟨n - (e i).val - 1, mirror_sub_one_lt hodd h1 (e i).isLt⟩)) •
              F ⟨n - (e i).val, by omega⟩ +
            Real.cos (θ ⟨n - (e i).val - 1, mirror_sub_one_lt hodd h1 (e i).isLt⟩) •
              F ⟨(e i).val, by omega⟩)) := by
  classical
  have h2half := two_mul_half_pred_of_odd hodd
  let v₀ : EuclideanSpace ℝ (Fin n) := F ⟨0, by omega⟩
  let c : Fin ((n - 1) / 2) → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ F ⟨j.val + 1, by have := j.isLt; omega⟩
  let s : Fin ((n - 1) / 2) → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ F ⟨n - (j.val + 1), by have := j.isLt; omega⟩
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ {v₀}
  let V : Fin ((n - 1) / 2) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ Submodule.span ℝ {c j, s j}
  have hF_ortho := orthonormal_iff_ite.mp F.orthonormal
  have hB_ortho := orthonormal_iff_ite.mp B.orthonormal
  have hB_self : ∀ i, inner ℝ (B i) (B i) = 1 := fun i ↦ by rw [hB_ortho i i]; simp
  have hF_ne : ∀ (a b : Fin n), a.val ≠ b.val → inner ℝ (F a) (F b) = 0 := fun a b hne ↦ by
    rw [hF_ortho, ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hne]
  have hv₀_V : ∀ j (u : EuclideanSpace ℝ (Fin n)), u ∈ V₀ → ∀ w ∈ V j, inner ℝ u w = 0 := by
    intro j u hu w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, d, rfl⟩ := Submodule.mem_span_pair.mp hw
    have hj := j.isLt
    dsimp [v₀, c, s]
    simp only [inner_smul_left, inner_smul_right, inner_add_right, starRingEnd_apply, star_trivial]
    rw [hF_ne ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩ (by dsimp; omega),
      hF_ne ⟨0, by omega⟩ ⟨n - (j.val + 1), by omega⟩ (by dsimp; omega)]
    ring
  have hV_disj : ∀ {j₁ j₂ : Fin ((n - 1) / 2)}, j₁ ≠ j₂ →
      ∀ u ∈ V j₁, ∀ w ∈ V j₂, inner ℝ u w = 0 := by
    intro j₁ j₂ hne u hu w hw
    obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hw
    have hval_ne : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
    have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    dsimp [c, s]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    rw [hF_ne ⟨j₁.val + 1, by omega⟩ ⟨j₂.val + 1, by omega⟩ (by dsimp; omega),
      hF_ne ⟨j₁.val + 1, by omega⟩ ⟨n - (j₂.val + 1), by omega⟩ (by dsimp; omega),
      hF_ne ⟨n - (j₁.val + 1), by omega⟩ ⟨j₂.val + 1, by omega⟩ (by dsimp; omega),
      hF_ne ⟨n - (j₁.val + 1), by omega⟩ ⟨n - (j₂.val + 1), by omega⟩ (by dsimp; omega)]
    ring
  let I₀ : Finset ι := Finset.univ.filter fun i ↦ B i ∈ V₀
  let I : Fin ((n - 1) / 2) → Finset ι := fun j ↦ Finset.univ.filter fun i ↦ B i ∈ V j
  have hI₀_disj : ∀ j, Disjoint I₀ (I j) := fun j ↦ Finset.disjoint_left.mpr fun i hi0 hij ↦ by
    linarith [hB_self i, hv₀_V j (B i) (Finset.mem_filter.mp hi0).2 (B i)
      (Finset.mem_filter.mp hij).2]
  have hI_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂)) :=
    fun j₁ j₂ hne ↦ Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      linarith [hB_self i, hV_disj hne (B i) (Finset.mem_filter.mp hi1).2 (B i)
        (Finset.mem_filter.mp hi2).2]
  have huniv_eq : (Finset.univ : Finset ι) = I₀ ∪ Finset.univ.biUnion I := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    rcases hsec i with h0 | ⟨k, hk1, hk2, hk⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
    · refine Or.inr ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      simpa [V, c, s, show (k - 1) + 1 = k by omega] using hk
  have hdisj_union : Disjoint I₀ (Finset.univ.biUnion I) :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi2
      exact Finset.disjoint_left.mp (hI₀_disj j) hi1 hj
  have hcard_ι : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis B.toBasis, finrank_euclideanSpace_fin]
  have hcard_sum : I₀.card + ∑ j : Fin ((n - 1) / 2), (I j).card = n := by
    calc I₀.card + ∑ j : Fin ((n - 1) / 2), (I j).card
        = I₀.card + (Finset.univ.biUnion I).card := by
            rw [Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ hI_disj hne]
      _ = (Finset.univ : Finset ι).card := by
            rw [← Finset.card_union_of_disjoint hdisj_union, ← huniv_eq]
      _ = n := by rw [Finset.card_univ, hcard_ι]
  have hv₀_norm : inner ℝ v₀ v₀ = 1 := by
    dsimp [v₀]; simp only [hF_ortho, ↓reduceIte]
  have hI₀_le : I₀.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by
    by_contra hne
    obtain ⟨a₁, ha₁⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hi₁).2
    obtain ⟨a₂, ha₂⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hi₂).2
    have h1 : a₁ ^ 2 = 1 := by
      have := hB_self i₁
      rw [← ha₁, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hv₀_norm]
        at this
      nlinarith
    have h2 : a₂ ^ 2 = 1 := by
      have := hB_self i₂
      rw [← ha₂, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hv₀_norm]
        at this
      nlinarith
    have h0 : a₁ * a₂ = 0 := by
      have := hB_ortho i₁ i₂
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← ha₁, ← ha₂, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial, hv₀_norm] at this
      nlinarith
    nlinarith
  have hI_le : ∀ j : Fin ((n - 1) / 2), (I j).card ≤ 2 := fun j ↦ by
    let v : {i : ι // i ∈ I j} → V j := fun x ↦ ⟨B x.1, (Finset.mem_filter.mp x.2).2⟩
    have hv_lin : LinearIndependent ℝ v := LinearIndependent.of_comp (V j).subtype
      (B.orthonormal.linearIndependent.comp Subtype.val Subtype.coe_injective)
    have hle := hv_lin.fintype_card_le_finrank
    rw [Fintype.card_coe] at hle
    exact hle.trans (finrank_span_pair_le (c j) (s j))
  have hsum_twos : ∑ _j : Fin ((n - 1) / 2), 2 = n - 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, h2half]
  have hI₀_card : I₀.card = 1 := by
    by_contra hne
    have hle : ∑ j : Fin ((n - 1) / 2), (I j).card ≤ n - 1 :=
      (Finset.sum_le_sum fun j _ ↦ hI_le j).trans_eq hsum_twos
    omega
  have hI_card : ∀ j : Fin ((n - 1) / 2), (I j).card = 2 := fun j₀ ↦ by
    by_contra hne
    have hsum_lt : ∑ j : Fin ((n - 1) / 2), (I j).card < ∑ _j : Fin ((n - 1) / 2), 2 :=
      Finset.sum_lt_sum (fun j _ ↦ hI_le j)
        ⟨j₀, Finset.mem_univ j₀, lt_of_le_of_ne (hI_le j₀) hne⟩
    rw [hsum_twos] at hsum_lt; omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hI₀_card
  have hi₀_in : i₀ ∈ I₀ := by rw [hi₀_eq]; simp
  have hα₀ : ∃ σ₀ : ℤ, (σ₀ = 1 ∨ σ₀ = -1) ∧ B i₀ = (σ₀ : ℝ) • v₀ := by
    obtain ⟨a₀, ha₀⟩ := Submodule.mem_span_singleton.mp (Finset.mem_filter.mp hi₀_in).2
    have ha₀_sq : a₀ ^ 2 = 1 := by
      have := hB_self i₀
      rw [← ha₀, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hv₀_norm]
        at this
      nlinarith
    rcases sq_eq_one_iff.mp ha₀_sq with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simpa using ha₀.symm⟩
    · exact ⟨-1, Or.inr rfl, by simpa using ha₀.symm⟩
  obtain ⟨σ₀, hσ₀_pm, hB_i₀⟩ := hα₀
  have hsec_data : ∀ j : Fin ((n - 1) / 2),
      ∃ (i₁ i₂ : ι) (σ₁ σ₂ : ℤ) (θj : ℝ),
        i₁ ∈ I j ∧ i₂ ∈ I j ∧ i₁ ≠ i₂ ∧ θj ∈ Set.Icc 0 (Real.pi / 2) ∧
        (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
        B i₁ = (σ₁ : ℝ) • (Real.cos θj • c j + Real.sin θj • s j) ∧
        B i₂ = (σ₂ : ℝ) • ((-Real.sin θj) • c j + Real.cos θj • s j) := fun j ↦ by
    obtain ⟨u, w, huw_ne, hIj_eq⟩ := Finset.card_eq_two.mp (hI_card j)
    have hu_mem : u ∈ I j := by rw [hIj_eq]; simp
    have hw_mem : w ∈ I j := by rw [hIj_eq]; simp
    have hj := j.isLt
    have hcc : inner ℝ (c j) (c j) = 1 := by dsimp [c]; simp only [hF_ortho, ↓reduceIte]
    have hss : inner ℝ (s j) (s j) = 1 := by dsimp [s]; simp only [hF_ortho, ↓reduceIte]
    have hcs : inner ℝ (c j) (s j) = 0 :=
      hF_ne ⟨j.val + 1, by omega⟩ ⟨n - (j.val + 1), by omega⟩ (by dsimp; omega)
    have hBuw : inner ℝ (B u) (B w) = 0 := by
      rw [hB_ortho u w, ite_eq_right_iff.mpr fun h ↦ absurd h huw_ne]
    obtain ⟨swap, σ₁, σ₂, θj, hθj, hσ₁, hσ₂, hform⟩ := extract_twoD_sector hcc hss hcs
      (Finset.mem_filter.mp hu_mem).2 (Finset.mem_filter.mp hw_mem).2
      (hB_self u) (hB_self w) hBuw
    cases swap
    · exact ⟨u, w, σ₁, σ₂, θj, hu_mem, hw_mem, huw_ne, hθj, hσ₁, hσ₂, hform⟩
    · exact ⟨w, u, σ₁, σ₂, θj, hw_mem, hu_mem, huw_ne.symm, hθj, hσ₁, hσ₂, hform⟩
  choose g₁ g₂ σ₁ σ₂ θ hg₁_mem hg₂_mem hg_ne hθ_mem hσ₁_pm hσ₂_pm hB_cos hB_sin
    using hsec_data
  let g : Fin n → ι := fun r ↦
    if _ : r.val = 0 then i₀
    else if _ : 1 ≤ r.val ∧ r.val ≤ (n - 1) / 2 then g₁ ⟨r.val - 1, by omega⟩
    else g₂ ⟨n - r.val - 1, mirror_sub_one_lt hodd (by omega) r.isLt⟩
  have hg_inj : Function.Injective g := fun r₁ r₂ hreq ↦ by
    have hr₁ := r₁.isLt; have hr₂ := r₂.isLt
    by_cases h01 : r₁.val = 0 <;> by_cases h02 : r₂.val = 0
    · exact Fin.ext (by omega)
    · exfalso
      dsimp [g] at hreq; rw [dite_eq_left h01, dite_eq_right h02] at hreq
      split_ifs at hreq
      · exact Finset.disjoint_left.mp (hI₀_disj _) hi₀_in (hreq ▸ hg₁_mem _)
      · exact Finset.disjoint_left.mp (hI₀_disj _) hi₀_in (hreq ▸ hg₂_mem _)
    · exfalso
      dsimp [g] at hreq; rw [dite_eq_right h01, dite_eq_left h02] at hreq
      split_ifs at hreq
      · exact Finset.disjoint_left.mp (hI₀_disj _) hi₀_in (hreq.symm ▸ hg₁_mem _)
      · exact Finset.disjoint_left.mp (hI₀_disj _) hi₀_in (hreq.symm ▸ hg₂_mem _)
    · dsimp [g] at hreq; rw [dite_eq_right h01, dite_eq_right h02] at hreq
      by_cases h11 : 1 ≤ r₁.val ∧ r₁.val ≤ (n - 1) / 2 <;>
        by_cases h22 : 1 ≤ r₂.val ∧ r₂.val ≤ (n - 1) / 2
      · rw [dite_eq_left h11, dite_eq_left h22] at hreq
        have hj : (⟨r₁.val - 1, by omega⟩ : Fin ((n - 1) / 2)) = ⟨r₂.val - 1, by omega⟩ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hI_disj hne) (hg₁_mem _) (hreq ▸ hg₁_mem _)
        have hv := congrArg Fin.val hj; dsimp at hv; exact Fin.ext (by omega)
      · rw [dite_eq_left h11, dite_eq_right h22] at hreq
        have hj : (⟨r₁.val - 1, by omega⟩ : Fin ((n - 1) / 2)) =
            ⟨n - r₂.val - 1, mirror_sub_one_lt hodd (by omega) hr₂⟩ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hI_disj hne) (hg₁_mem _) (hreq ▸ hg₂_mem _)
        rw [hj] at hreq; exact absurd hreq (hg_ne _)
      · rw [dite_eq_right h11, dite_eq_left h22] at hreq
        have hj : (⟨n - r₁.val - 1, mirror_sub_one_lt hodd (by omega) hr₁⟩ : Fin ((n - 1) / 2)) =
            ⟨r₂.val - 1, by omega⟩ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hI_disj hne) (hg₂_mem _) (hreq ▸ hg₁_mem _)
        rw [← hj] at hreq; exact absurd hreq.symm (hg_ne _)
      · rw [dite_eq_right h11, dite_eq_right h22] at hreq
        have hj : (⟨n - r₁.val - 1, mirror_sub_one_lt hodd (by omega) hr₁⟩ : Fin ((n - 1) / 2)) =
            ⟨n - r₂.val - 1, mirror_sub_one_lt hodd (by omega) hr₂⟩ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hI_disj hne) (hg₂_mem _) (hreq ▸ hg₂_mem _)
        have hv := congrArg Fin.val hj; dsimp at hv; exact Fin.ext (by omega)
  let e₀ : Fin n ≃ ι := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hcard_ι]⟩)
  let e : ι ≃ Fin n := e₀.symm
  let σ : ι → ℤ := fun i ↦
    if _ : (e i).val = 0 then σ₀
    else if _ : 1 ≤ (e i).val ∧ (e i).val ≤ (n - 1) / 2 then σ₁ ⟨(e i).val - 1, by omega⟩
    else σ₂ ⟨n - (e i).val - 1, mirror_sub_one_lt hodd (by omega) (e i).isLt⟩
  refine ⟨e, σ, θ, hθ_mem, fun i ↦ ?_, fun i h0 ↦ ?_, fun i h1 h2 ↦ ?_, fun i hgt ↦ ?_⟩
  · dsimp [σ]; split_ifs <;> [exact hσ₀_pm; exact hσ₁_pm _; exact hσ₂_pm _]
  · have hi_eq : i = g (e i) := (Equiv.apply_symm_apply e₀ i).symm
    conv_lhs => rw [hi_eq]
    dsimp [g, σ]; rw [dite_eq_left h0, dite_eq_left h0]; exact hB_i₀
  · have h0 : (e i).val ≠ 0 := by omega
    have hi_eq : i = g (e i) := (Equiv.apply_symm_apply e₀ i).symm
    conv_lhs => rw [hi_eq]
    dsimp [g, σ]
    rw [dite_eq_right h0, dite_eq_left ⟨h1, h2⟩, dite_eq_right h0, dite_eq_left ⟨h1, h2⟩, hB_cos]
    have hc_eq : c ⟨(e i).val - 1, by omega⟩ = F ⟨(e i).val, by omega⟩ := by
      dsimp [c]; congr 1; ext; dsimp; omega
    have hs_eq : s ⟨(e i).val - 1, by omega⟩ = F ⟨n - (e i).val, by omega⟩ := by
      dsimp [s]; congr 1; ext; dsimp; omega
    rw [hc_eq, hs_eq]
  · have h0 : (e i).val ≠ 0 := by omega
    have hnot : ¬ (1 ≤ (e i).val ∧ (e i).val ≤ (n - 1) / 2) := by omega
    have hi_eq : i = g (e i) := (Equiv.apply_symm_apply e₀ i).symm
    conv_lhs => rw [hi_eq]
    dsimp [g, σ]
    rw [dite_eq_right h0, dite_eq_right hnot, dite_eq_right h0, dite_eq_right hnot, hB_sin]
    have hlt := (e i).isLt
    have hc_eq : c ⟨n - (e i).val - 1, mirror_sub_one_lt hodd hgt hlt⟩ =
        F ⟨n - (e i).val, by omega⟩ := by
      dsimp [c]; congr 1; ext; dsimp; omega
    have hs_eq : s ⟨n - (e i).val - 1, mirror_sub_one_lt hodd hgt hlt⟩ =
        F ⟨(e i).val, by omega⟩ := by
      dsimp [s]; congr 1; ext; dsimp; omega
    rw [hc_eq, hs_eq]

/-- Real orthonormal eigenbasis classification by Fourier sector decomposition: for odd `n ≥ 3`,
any real orthonormal basis `B` of `ℝ^n` whose vectors each lie in either the DC sector
`span {v₀}` or one of the 2D Fourier sectors `span {c_k, s_k}` (`1 ≤ k ≤ (n - 1) / 2`)
coincides with `rotatedFourierBasis n θ` for some `θ : Fin ((n - 1) / 2) → [0, π / 2]`, up to
a basis-index permutation `e : ι ≃ Fin n` and signs `σ : ι → {±1}`. -/
theorem exists_rotatedFourierBasis_of_sector_decomposition {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (hsec : ∀ i : ι,
      B i ∈ Submodule.span ℝ {SimpleGraph.cycleFourierBasis n ⟨0, by omega⟩} ∨
      ∃ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ (n - 1) / 2),
        B i ∈ Submodule.span ℝ
          {SimpleGraph.cycleFourierBasis n ⟨k, by omega⟩,
           SimpleGraph.cycleFourierBasis n ⟨n - k, by omega⟩}) :
    ∃ (e : ι ≃ Fin n) (σ : ι → ℤ) (θ : Fin ((n - 1) / 2) → ℝ),
      (∀ j, θ j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i, B i = (σ i : ℝ) • rotatedFourierBasis n θ (e i) := by
  have h2half := two_mul_half_pred_of_odd hodd
  obtain ⟨e, σ, θ, hθ, hσ, h0_fn, h1_fn, h2_fn⟩ :=
    sector_decomp_abstract hodd hn3 (SimpleGraph.cycleFourierBasis n) B hsec
  refine ⟨e, σ, θ, hθ, hσ, fun i ↦ ?_⟩
  have hlt := (e i).isLt
  by_cases h0 : (e i).val = 0
  · have hei0 : e i = ⟨0, by omega⟩ := Fin.ext h0
    rw [h0_fn i h0, hei0, rotatedFourierBasis_apply_zero (n := n) (by omega) θ]
  · by_cases hle : (e i).val ≤ (n - 1) / 2
    · have h1 : 1 ≤ (e i).val := by omega
      have hrot := rotatedFourierBasis_apply_cos (n := n) (k := (e i).val) h1 hle θ
      dsimp only at hrot
      rw [h1_fn i h1 hle, ← hrot, show (⟨(e i).val, by omega⟩ : Fin n) = e i from Fin.ext rfl]
    · have hgt : (n - 1) / 2 < (e i).val := by omega
      let k := n - (e i).val
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hk2 : k ≤ (n - 1) / 2 := by dsimp [k]; omega
      have hk3 : 2 * k < n := by dsimp [k]; omega
      have hrot := rotatedFourierBasis_apply_sin (n := n) (k := k) hk1 hk2 hk3 θ
      dsimp only at hrot
      have hfin1 : (⟨k - 1, by omega⟩ : Fin ((n - 1) / 2)) =
          ⟨n - (e i).val - 1, mirror_sub_one_lt hodd hgt hlt⟩ := Fin.ext rfl
      have hfin2 : (⟨k, by omega⟩ : Fin n) = ⟨n - (e i).val, by omega⟩ := Fin.ext rfl
      have hfin3 : (⟨n - k, by omega⟩ : Fin n) = e i := Fin.ext (by dsimp [k]; omega)
      rw [hfin1, hfin2, hfin3] at hrot
      rw [h2_fn i hgt, ← hrot]

private lemma adjEuclideanEigenspace_eigenbasis_coeff_zero {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : ℕ → ℝ)
    (hcycle : ∀ k : Fin n,
      G.adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
        μ (SimpleGraph.cycleFourierFreq n k) • ⇑(SimpleGraph.cycleFourierBasis n k))
    {θ : ℝ} {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ G.adjEuclideanEigenspace θ)
    (k : Fin n) (hne : μ (SimpleGraph.cycleFourierFreq n k) ≠ θ) :
    (SimpleGraph.cycleFourierBasis n).repr v k = 0 := by
  let F := SimpleGraph.cycleFourierBasis n
  have hv_eig : Matrix.toEuclideanLin (G.adjMatrix ℝ) v = θ • v := by
    ext x
    simpa [Matrix.toLpLin_apply] using
      congrFun ((G.mem_adjEuclideanEigenspace_iff θ v).mp hv) x
  have h1 : inner ℝ (F k) (Matrix.toEuclideanLin (G.adjMatrix ℝ) v) =
      μ (SimpleGraph.cycleFourierFreq n k) * F.repr v k := by
    rw [F.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    rw [dotProduct_comm, ← (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, hcycle k,
      dotProduct_smul, smul_eq_mul, mul_comm (μ _), dotProduct_comm]
  have h2 : inner ℝ (F k) (θ • v) = θ * F.repr v k := by
    rw [inner_smul_right, F.repr_apply_apply]
  rw [hv_eig, h2] at h1
  by_contra h0
  exact hne (mul_right_cancel₀ h0 h1.symm)

/-- Rotated Fourier form for arbitrary real eigenbases with eigenspace multiplicity `≤ 2`: if
`G` on odd `n ≥ 3` vertices is diagonalized by `SimpleGraph.cycleFourierBasis n` with frequencies
`cycleFourierFreq` and every eigenspace has dimension `≤ 2`, then any real orthonormal
eigenbasis `B` of `G` has the rotated Fourier form up to permutation and `±1` signs. -/
theorem exists_rotatedFourierBasis_of_eigenbasis_finrank_le_two {n : ℕ} (hodd : Odd n)
    (hn3 : 3 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (μ : ℕ → ℝ)
    (hcycle : ∀ k : Fin n,
      G.adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
        μ (SimpleGraph.cycleFourierFreq n k) • ⇑(SimpleGraph.cycleFourierBasis n k))
    (hmult : ∀ θ : ℝ, Module.finrank ℝ (G.adjEuclideanEigenspace θ) ≤ 2)
    {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin n)))
    (hB : IsAdjEigenbasis ℝ G B) :
    ∃ (e : ι ≃ Fin n) (σ : ι → ℤ) (θ : Fin ((n - 1) / 2) → ℝ),
      (∀ j, θ j ∈ Set.Icc 0 (Real.pi / 2)) ∧
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ i, B i = (σ i : ℝ) • rotatedFourierBasis n θ (e i) := by
  have h2half := two_mul_half_pred_of_odd hodd
  let F := SimpleGraph.cycleFourierBasis n
  have hmem_eig : ∀ k : Fin n,
      F k ∈ G.adjEuclideanEigenspace (μ (SimpleGraph.cycleFourierFreq n k)) := fun k ↦
    (G.mem_adjEuclideanEigenspace_iff _ _).mpr (hcycle k)
  have hfreq_pos : ∀ {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ (n - 1) / 2),
      SimpleGraph.cycleFourierFreq n ⟨k, by omega⟩ = k ∧
      SimpleGraph.cycleFourierFreq n ⟨n - k, by omega⟩ = k := fun hk1 hk2 ↦
    ⟨by rw [SimpleGraph.cycleFourierFreq_apply]; dsimp; split_ifs <;> omega,
     by rw [SimpleGraph.cycleFourierFreq_apply]; dsimp; split_ifs <;> omega⟩
  have hμ_ne_zero : ∀ {k : ℕ}, 1 ≤ k → k ≤ (n - 1) / 2 → μ k ≠ μ 0 := fun {k} hk1 hk2 heq ↦ by
    obtain ⟨hf1, hf2⟩ := hfreq_pos hk1 hk2
    have hf0 : SimpleGraph.cycleFourierFreq n ⟨0, by omega⟩ = 0 := by
      simp [SimpleGraph.cycleFourierFreq_apply]
    let idx : Fin 3 → Fin n := ![⟨0, by omega⟩, ⟨k, by omega⟩, ⟨n - k, by omega⟩]
    have hidx_inj : Function.Injective idx := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [idx] at hab <;>
        first | rfl | exact absurd (congrArg Fin.val hab) (by dsimp; omega)
    let v : Fin 3 → G.adjEuclideanEigenspace (μ 0) := fun r ↦
      ⟨F (idx r), by
        fin_cases r
        · have h := hmem_eig ⟨0, by omega⟩; rwa [hf0] at h
        · have h := hmem_eig ⟨k, by omega⟩; rwa [hf1, heq] at h
        · have h := hmem_eig ⟨n - k, by omega⟩; rwa [hf2, heq] at h⟩
    have hv_lin : LinearIndependent ℝ v := LinearIndependent.of_comp
      (G.adjEuclideanEigenspace (μ 0)).subtype (F.orthonormal.linearIndependent.comp idx hidx_inj)
    have h3 : 3 ≤ Module.finrank ℝ (G.adjEuclideanEigenspace (μ 0)) := by
      simpa using hv_lin.fintype_card_le_finrank
    linarith [hmult (μ 0)]
  have hμ_inj : ∀ {k₁ k₂ : ℕ}, 1 ≤ k₁ → k₁ ≤ (n - 1) / 2 → 1 ≤ k₂ → k₂ ≤ (n - 1) / 2 →
      μ k₁ = μ k₂ → k₁ = k₂ := fun {k₁ k₂} hk11 hk12 hk21 hk22 heq ↦ by
    by_contra hne
    obtain ⟨hf11, hf12⟩ := hfreq_pos hk11 hk12
    obtain ⟨hf21, hf22⟩ := hfreq_pos hk21 hk22
    let idx : Fin 4 → Fin n :=
      ![⟨k₁, by omega⟩, ⟨n - k₁, by omega⟩, ⟨k₂, by omega⟩, ⟨n - k₂, by omega⟩]
    have hidx_inj : Function.Injective idx := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [idx] at hab <;>
        first | rfl | exact absurd (congrArg Fin.val hab) (by dsimp; omega)
    let v : Fin 4 → G.adjEuclideanEigenspace (μ k₁) := fun r ↦
      ⟨F (idx r), by
        fin_cases r
        · have h := hmem_eig ⟨k₁, by omega⟩; rwa [hf11] at h
        · have h := hmem_eig ⟨n - k₁, by omega⟩; rwa [hf12] at h
        · have h := hmem_eig ⟨k₂, by omega⟩; rwa [hf21, ← heq] at h
        · have h := hmem_eig ⟨n - k₂, by omega⟩; rwa [hf22, ← heq] at h⟩
    have hv_lin : LinearIndependent ℝ v := LinearIndependent.of_comp
      (G.adjEuclideanEigenspace (μ k₁)).subtype (F.orthonormal.linearIndependent.comp idx hidx_inj)
    have h4 : 4 ≤ Module.finrank ℝ (G.adjEuclideanEigenspace (μ k₁)) := by
      simpa using hv_lin.fintype_card_le_finrank
    linarith [hmult (μ k₁)]
  refine exists_rotatedFourierBasis_of_sector_decomposition hodd hn3 B fun i ↦ ?_
  obtain ⟨θi, hθi⟩ := (isAdjEigenbasis_iff ℝ G B).mp hB i
  have hBi_eig : B i ∈ G.adjEuclideanEigenspace θi :=
    (G.mem_adjEuclideanEigenspace_iff θi (B i)).mpr hθi
  have hcoeff_ex : ∃ k₀ : Fin n, F.repr (B i) k₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hzero : B i = 0 := by
      rw [← F.sum_repr' (B i)]
      simp_rw [← F.repr_apply_apply, hnone, zero_smul, Finset.sum_const_zero]
    have hnorm : ‖B i‖ = 1 := B.orthonormal.1 i
    rw [hzero, norm_zero] at hnorm; exact one_ne_zero hnorm.symm
  obtain ⟨k₀, hk₀⟩ := hcoeff_ex
  have hμk₀ : μ (SimpleGraph.cycleFourierFreq n k₀) = θi := by
    by_contra hne
    exact hk₀ (adjEuclideanEigenspace_eigenbasis_coeff_zero G μ hcycle hBi_eig k₀ hne)
  have hk₀_le : SimpleGraph.cycleFourierFreq n k₀ ≤ (n - 1) / 2 := by
    rw [SimpleGraph.cycleFourierFreq_apply]; have := k₀.isLt; split_ifs <;> omega
  by_cases hfreq0 : SimpleGraph.cycleFourierFreq n k₀ = 0
  · left
    rw [← F.sum_repr' (B i), Submodule.mem_span_singleton]
    refine ⟨⟪F ⟨0, by omega⟩, B i⟫_ℝ, ?_⟩
    symm
    refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun k _ hk_ne ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    have hk_freq_ne : SimpleGraph.cycleFourierFreq n k ≠ 0 := by
      rw [SimpleGraph.cycleFourierFreq_apply]; have := k.isLt
      split_ifs <;> intro h <;> exact hk_ne (Fin.ext (by omega))
    have hk_freq_le : SimpleGraph.cycleFourierFreq n k ≤ (n - 1) / 2 := by
      rw [SimpleGraph.cycleFourierFreq_apply]; have := k.isLt; split_ifs <;> omega
    have hμ_ne : μ (SimpleGraph.cycleFourierFreq n k) ≠ θi := by
      rw [← hμk₀, hfreq0]; exact hμ_ne_zero (Nat.pos_of_ne_zero hk_freq_ne) hk_freq_le
    rw [← F.repr_apply_apply,
      adjEuclideanEigenspace_eigenbasis_coeff_zero G μ hcycle hBi_eig k hμ_ne, zero_smul]
  · right
    let j := SimpleGraph.cycleFourierFreq n k₀
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hfreq0
    refine ⟨j, hj1, hk₀_le, ?_⟩
    rw [← F.sum_repr' (B i)]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk_eq : k = ⟨j, by omega⟩ ∨ k = ⟨n - j, by omega⟩
    · rcases hk_eq with rfl | rfl
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    · have hk_freq_ne : SimpleGraph.cycleFourierFreq n k ≠ j := fun h ↦ hk_eq <| by
        rw [SimpleGraph.cycleFourierFreq_apply] at h; split_ifs at h
        · exact Or.inl (Fin.ext h)
        · have := k.isLt; exact Or.inr (Fin.ext (by dsimp only; omega))
      have hμ_ne : μ (SimpleGraph.cycleFourierFreq n k) ≠ θi := by
        rw [← hμk₀]; intro heq
        by_cases hk0 : SimpleGraph.cycleFourierFreq n k = 0
        · rw [hk0] at heq; exact hμ_ne_zero hj1 hk₀_le heq.symm
        · have hk_le : SimpleGraph.cycleFourierFreq n k ≤ (n - 1) / 2 := by
            rw [SimpleGraph.cycleFourierFreq_apply]; have := k.isLt; split_ifs <;> omega
          exact hk_freq_ne (hμ_inj (Nat.pos_of_ne_zero hk0) hk_le hj1 hk₀_le heq)
      rw [← F.repr_apply_apply,
        adjEuclideanEigenspace_eigenbasis_coeff_zero G μ hcycle hBi_eig k hμ_ne, zero_smul]
      exact Submodule.zero_mem _

private lemma adjMatrix_mulVec_circulantGraphFin_cycleFourierBasis {n m : ℕ} [NeZero n]
    (hn3 : 3 ≤ n) {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (k : Fin n) :
    (circulantGraphFin n a).adjMatrix ℝ *ᵥ ⇑(SimpleGraph.cycleFourierBasis n k) =
      (∑ r : Fin m, 2 * Real.cos
        (2 * Real.pi * (SimpleGraph.cycleFourierFreq n k : ℝ) * (a r : ℝ) / (n : ℝ))) •
        ⇑(SimpleGraph.cycleFourierBasis n k) := by
  obtain ⟨ha_mono, ha_bnd⟩ := (isRegularCirculantGenerators_iff n a).mp ha
  have hmulVec_smul : ∀ (c μ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      (circulantGraphFin n a).adjMatrix ℝ *ᵥ ⇑x = μ • ⇑x →
      (circulantGraphFin n a).adjMatrix ℝ *ᵥ ⇑(c • x) = μ • ⇑(c • x) := fun c μ x hx ↦ by
    change (circulantGraphFin n a).adjMatrix ℝ *ᵥ (c • ⇑x) = μ • (c • ⇑x)
    rw [Matrix.mulVec_smul, hx, smul_comm]
  rw [SimpleGraph.cycleFourierBasis_apply]
  refine hmulVec_smul _ _ _ ?_
  have har : ∀ r : Fin m, (Fin.ofNat n (a r)).val = a r := fun r ↦ by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by have := (ha_bnd r).2; omega)]
  have hmulVec_apply : ∀ (u : Fin n → ℝ) (v : Fin n),
      ((circulantGraphFin n a).adjMatrix ℝ *ᵥ u) v =
        ∑ r : Fin m, (u (v + Fin.ofNat n (a r)) + u (v - Fin.ofNat n (a r))) := by
    intro u v
    have hsum_nb : ((circulantGraphFin n a).adjMatrix ℝ *ᵥ u) v =
        ∑ w ∈ (circulantGraphFin n a).neighborFinset v, u w := by
      classical
      rw [Matrix.mulVec, dotProduct]
      simp_rw [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext w; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
    have hdisj : Disjoint
        (Finset.univ.image fun r : Fin m ↦ v + Fin.ofNat n (a r))
        (Finset.univ.image fun r : Fin m ↦ v - Fin.ofNat n (a r)) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw1 hw2
      rcases hw1 with ⟨r₁, rfl⟩; rcases hw2 with ⟨r₂, hr₂⟩
      have h0 : Fin.ofNat n (a r₁) + Fin.ofNat n (a r₂) = 0 := by
        have h' : v + (Fin.ofNat n (a r₁) + Fin.ofNat n (a r₂)) = v + 0 := by
          rw [← add_assoc, ← hr₂, sub_add_cancel, add_zero]
        exact add_left_cancel h'
      have hval := congrArg Fin.val h0
      have h1 := ha_bnd r₁; have h2 := ha_bnd r₂
      rw [Fin.val_add, har r₁, har r₂, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
      omega
    have hinj1 : Function.Injective (fun r : Fin m ↦ v + Fin.ofNat n (a r)) := fun r₁ r₂ heq ↦ by
      have hval := congrArg Fin.val (add_left_cancel (a := v) heq)
      rw [har r₁, har r₂] at hval; exact ha_mono.injective hval
    have hinj2 : Function.Injective (fun r : Fin m ↦ v - Fin.ofNat n (a r)) := fun r₁ r₂ heq ↦ by
      have heq' : v + -Fin.ofNat n (a r₁) = v + -Fin.ofNat n (a r₂) := by
        simpa [sub_eq_add_neg] using heq
      have hval := congrArg Fin.val (neg_inj.mp (add_left_cancel (a := v) heq'))
      rw [har r₁, har r₂] at hval; exact ha_mono.injective hval
    rw [hsum_nb, circulantGraphFin_neighborFinset_eq ha v, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj1 h),
      Finset.sum_image (fun _ _ _ _ h ↦ hinj2 h), ← Finset.sum_add_distrib]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hshift : ∀ (j : ℕ) (v : Fin n) (r : Fin m),
      let α : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)
      ∃ (q₁ q₂ : ℤ),
        α * ((v + Fin.ofNat n (a r)).val : ℝ) =
          α * (v.val : ℝ) + α * (a r : ℝ) + (q₁ : ℝ) * (2 * Real.pi) ∧
        α * ((v - Fin.ofNat n (a r)).val : ℝ) =
          α * (v.val : ℝ) - α * (a r : ℝ) + (q₂ : ℝ) * (2 * Real.pi) := by
    intro j v r α
    let x := v + Fin.ofNat n (a r); let y := v - Fin.ofNat n (a r)
    let k₁ := (v.val + a r) / n; let k₂ := (y.val + a r) / n
    have hx_val : x.val + k₁ * n = v.val + a r := by
      have hmod : x.val = (v.val + a r) % n := by
        dsimp [x]; rw [Fin.val_add]; change (v.val + (Fin.ofNat n (a r)).val) % n = _; rw [har]
      rw [hmod, add_comm, Nat.div_add_mod']
    have hy_val : v.val + k₂ * n = y.val + a r := by
      have hmod : v.val = (y.val + a r) % n := by
        conv_lhs => rw [← sub_add_cancel v (Fin.ofNat n (a r))]
        rw [Fin.val_add]; change (y.val + (Fin.ofNat n (a r)).val) % n = _; rw [har]
      rw [hmod, add_comm, Nat.div_add_mod']
    refine ⟨-((j * k₁ : ℕ) : ℤ), ((j * k₂ : ℕ) : ℤ), ?_, ?_⟩
    · have hxR : (x.val : ℝ) = (v.val : ℝ) + (a r : ℝ) - (k₁ : ℝ) * (n : ℝ) := by
        have h' : (x.val : ℝ) + (k₁ : ℝ) * (n : ℝ) = (v.val : ℝ) + (a r : ℝ) := by
          exact_mod_cast hx_val
        linarith
      change α * (x.val : ℝ) = _; rw [hxR]; dsimp [α]; push_cast; field_simp [hn_pos.ne']; ring
    · have hyR : (y.val : ℝ) = (v.val : ℝ) - (a r : ℝ) + (k₂ : ℝ) * (n : ℝ) := by
        have h' : (v.val : ℝ) + (k₂ : ℝ) * (n : ℝ) = (y.val : ℝ) + (a r : ℝ) := by
          exact_mod_cast hy_val
        linarith
      change α * (y.val : ℝ) = _; rw [hyR]; dsimp [α]; push_cast; field_simp [hn_pos.ne']
  ext v
  rw [Pi.smul_apply, smul_eq_mul, hmulVec_apply, Finset.sum_mul]
  have hdiv : ∀ c x : ℝ, 2 * Real.pi * c * x / (n : ℝ) = (2 * Real.pi * c / (n : ℝ)) * x :=
    fun _ _ ↦ by ring
  by_cases hk : 2 * k.val ≤ n
  · simp only [SimpleGraph.cycleFourierVec_apply, hk, ↓reduceIte,
      SimpleGraph.cycleFourierFreq_apply, SimpleGraph.cycleCosVec_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain ⟨q₁, q₂, h1, h2⟩ := hshift k.val v r
    simp_rw [hdiv]
    rw [h1, h2, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
      Real.cos_add, Real.cos_sub]
    ring
  · simp only [SimpleGraph.cycleFourierVec_apply, hk, ↓reduceIte,
      SimpleGraph.cycleFourierFreq_apply, SimpleGraph.cycleSinVec_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    obtain ⟨q₁, q₂, h1, h2⟩ := hshift (n - k.val) v r
    simp_rw [hdiv]
    rw [h1, h2, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.sin_add, Real.sin_sub]
    ring

/-- **Literal Basis-Form Counterexample on `C_7(1, 2)`**: `C_7(1, 2)` is a connected `4`-regular
circulant graph of prime order `7` with `7 ∤ 1^2 + 2^2`, yet negating the constant eigenvector
`v₀` of `SimpleGraph.cycleFourierBasis 7` yields a valid real orthonormal eigenbasis `B` whose
elements and range do not match `rotatedFourierBasis 7 θ` for any `θ`. -/
theorem prop_basis_form_literal_counterexample :
    Nat.Prime 7 ∧
    IsRegularCirculantGenerators 7 ![1, 2] ∧
    ¬ (7 ∣ (1 : ℕ) ^ 2 + 2 ^ 2) ∧
    ∃ B : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)),
      B 0 = -SimpleGraph.cycleFourierBasis 7 0 ∧
      IsAdjEigenbasis ℝ (circulantGraphFin 7 ![1, 2]) B ∧
      ∀ θ : Fin ((7 - 1) / 2) → ℝ,
        B 0 ∉ Set.range (rotatedFourierBasis 7 θ) ∧
          Set.range B ≠ Set.range (rotatedFourierBasis 7 θ) := by
  have ha : IsRegularCirculantGenerators 7 ![1, 2] := (isRegularCirculantGenerators_iff 7 _).mpr
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
     fun k ↦ by fin_cases k <;> simp⟩
  refine ⟨by decide, ha, by decide, ?_⟩
  let f : Fin 7 → EuclideanSpace ℝ (Fin 7) := fun i ↦
    if i = 0 then -SimpleGraph.cycleFourierBasis 7 0 else SimpleGraph.cycleFourierBasis 7 i
  have hf_ortho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    have hF := orthonormal_iff_ite.mp (SimpleGraph.cycleFourierBasis 7).orthonormal
    intro i j
    dsimp [f]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj
      simp only [↓reduceIte, inner_neg_left, inner_neg_right, neg_neg]
      simpa using hF 0 0
    · subst hi
      simp only [↓reduceIte, hj, inner_neg_left]
      have h0j := hF 0 j
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj] at h0j ⊢
      rw [h0j, neg_zero]
    · subst hj
      simp only [↓reduceIte, hi, inner_neg_right]
      have hi0 := hF i 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi] at hi0
      rw [hi0, neg_zero]
    · simp only [hi, hj, ↓reduceIte]; exact hF i j
  let B : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)) :=
    OrthonormalBasis.mk hf_ortho
      (hf_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hB_apply : ∀ i, B i = f i := fun i ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [hB_apply]; dsimp [f]
  · rw [isAdjEigenbasis_iff]
    intro i
    have heig := adjMatrix_mulVec_circulantGraphFin_cycleFourierBasis (n := 7) (by omega) ha i
    refine ⟨∑ r : Fin 2, 2 * Real.cos
      (2 * Real.pi * (SimpleGraph.cycleFourierFreq 7 i : ℝ) * ((![1, 2] r : ℕ) : ℝ) / 7), ?_⟩
    rw [hB_apply]; dsimp [f]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, WithLp.ofLp_neg, Matrix.mulVec_neg]
      rw [hi] at heig
      simpa [smul_neg] using congrArg (- ·) heig
    · simp only [hi, ↓reduceIte]; simpa using heig
  · intro θ
    have hnotmem : B 0 ∉ Set.range (rotatedFourierBasis 7 θ) := by
      rintro ⟨i, hi⟩
      let v₀ := SimpleGraph.cycleFourierBasis 7 0
      have hv₀_norm : inner ℝ v₀ v₀ = 1 := by
        simpa [v₀] using orthonormal_iff_ite.mp (SimpleGraph.cycleFourierBasis 7).orthonormal 0 0
      have hB0 : B 0 = -v₀ := by rw [hB_apply]; dsimp [f, v₀]
      have hinner_lhs : inner ℝ v₀ (B 0) = -1 := by rw [hB0, inner_neg_right, hv₀_norm]
      have hinner_rhs : inner ℝ v₀ (rotatedFourierBasis 7 θ i) = 1 ∨
          inner ℝ v₀ (rotatedFourierBasis 7 θ i) = 0 := by
        have hF := orthonormal_iff_ite.mp (SimpleGraph.cycleFourierBasis 7).orthonormal
        have hF0 : ∀ a : Fin 7, a.val ≠ 0 →
            inner ℝ v₀ (SimpleGraph.cycleFourierBasis 7 a) = 0 := fun a ha0 ↦ by
          dsimp [v₀]
          rw [hF, ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h).symm ha0]
        have hilt := i.isLt
        by_cases hi0 : i.val = 0
        · left
          rw [show i = ⟨0, by decide⟩ from Fin.ext hi0, rotatedFourierBasis_apply_zero (by decide)]
          exact hv₀_norm
        · right
          by_cases hle : i.val ≤ 3
          · have hrot := rotatedFourierBasis_apply_cos (n := 7) (k := i.val) (by omega) hle θ
            dsimp only at hrot
            rw [show i = ⟨i.val, by omega⟩ from Fin.ext rfl, hrot, inner_add_right,
              inner_smul_right, inner_smul_right, hF0 _ (by dsimp; omega),
              hF0 _ (by dsimp; omega), mul_zero, mul_zero, add_zero]
          · let k := 7 - i.val
            have hrot := rotatedFourierBasis_apply_sin (n := 7) (k := k) (by dsimp [k]; omega)
              (by dsimp [k]; omega) (by dsimp [k]; omega) θ
            dsimp only at hrot
            rw [show i = ⟨7 - k, by omega⟩ from Fin.ext (by dsimp [k]; omega), hrot,
              inner_add_right, inner_smul_right, inner_smul_right, hF0 _ (by dsimp; omega),
              hF0 _ (by dsimp; omega), mul_zero, mul_zero, add_zero]
      have hcon := congrArg (inner ℝ v₀) hi
      rw [hinner_lhs] at hcon
      rcases hinner_rhs with h1 | h0 <;> linarith
    exact ⟨hnotmem, fun hrng ↦ hnotmem (hrng ▸ ⟨0, rfl⟩)⟩

end RealBasisClassification

/-! ### 3. Proposition 6: Non-DQUE, `rotatedFourierBasis` -/

section Prop6NoDQUE

private lemma rotatedFourierBasis_sin_last_coord_sq {n : ℕ} (hodd : Odd n) (hn3 : 3 ≤ n)
    (θ : Fin ((n - 1) / 2) → ℝ) {k : ℤ} (hk1 : -(n : ℤ) < k) (hk2 : k < (n : ℤ)) :
    let idx : Fin n := ⟨(n + 1) / 2, by omega⟩
    let j₀ : Fin ((n - 1) / 2) := ⟨(n - 1) / 2 - 1, by omega⟩
    let v : Fin n := if hk : 0 ≤ k then ⟨k.toNat, by omega⟩ else ⟨(n + k).toNat, by omega⟩
    ‖(rotatedFourierBasis n θ idx) v‖ ^ 2 =
      (2 / (n : ℝ)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ) + θ j₀)) ^ 2 := by
  intro idx j₀ v
  have h2odd := two_mul_half_pred_of_odd hodd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrot := rotatedFourierBasis_apply_sin (n := n) (k := (n - 1) / 2) (by omega) le_rfl
    (by omega) θ
  dsimp only at hrot
  rw [show (⟨n - (n - 1) / 2, by omega⟩ : Fin n) = idx from Fin.ext (by dsimp [idx]; omega)]
    at hrot
  have hcos_val : (SimpleGraph.cycleFourierBasis n ⟨(n - 1) / 2, by omega⟩) v =
      Real.sqrt (2 / (n : ℝ)) *
        Real.cos (2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (v.val : ℝ) / (n : ℝ)) := by
    rw [SimpleGraph.cycleFourierBasis_apply]
    simp only [show (n - 1) / 2 ≠ 0 by omega, show 2 * ((n - 1) / 2) ≠ n by omega, or_self,
      ↓reduceIte, PiLp.smul_apply, smul_eq_mul, SimpleGraph.cycleFourierVec_apply,
      show 2 * ((n - 1) / 2) ≤ n by omega, SimpleGraph.cycleCosVec_apply]
  have hsin_val : (SimpleGraph.cycleFourierBasis n idx) v =
      Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (v.val : ℝ) / (n : ℝ)) := by
    rw [SimpleGraph.cycleFourierBasis_apply]
    simp only [show idx.val ≠ 0 by dsimp [idx]; omega, show 2 * idx.val ≠ n by dsimp [idx]; omega,
      or_self, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, SimpleGraph.cycleFourierVec_apply,
      show ¬ 2 * idx.val ≤ n by dsimp [idx]; omega,
      show n - idx.val = (n - 1) / 2 by dsimp [idx]; omega, SimpleGraph.cycleSinVec_apply]
  have hbasis : (rotatedFourierBasis n θ idx) v =
      Real.sqrt (2 / (n : ℝ)) *
        Real.sin (2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (v.val : ℝ) / (n : ℝ) - θ j₀) := by
    rw [hrot, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      hcos_val, hsin_val, Real.sin_sub]
    ring
  rw [hbasis, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  congr 1
  have hsub1 : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have hNat : ((2 * ((n - 1) / 2) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2odd
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one] at hNat
    exact hNat
  let m₀ : ℕ := (n - 1) / 2
  have hm₀ : (m₀ : ℝ) = (((n - 1) / 2 : ℕ) : ℝ) := rfl
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (v.val : ℝ) = (k : ℝ) - (n : ℝ) * (q : ℝ) := by
    by_cases hk0 : 0 ≤ k
    · refine ⟨0, ?_⟩
      have hv0 : v.val = k.toNat := by dsimp [v]; rw [dite_eq_left hk0]
      have hkr : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
      have hkr' : ((v.val : ℕ) : ℝ) = (k : ℝ) := by rw [hv0]; exact_mod_cast hkr
      push_cast; linarith
    · refine ⟨-1, ?_⟩
      have hv1 : v.val = (n + k).toNat := by dsimp [v]; rw [dite_eq_right hk0]
      have hkr : (((n + k).toNat : ℕ) : ℤ) = (n : ℤ) + k := Int.toNat_of_nonneg (by omega)
      have hkr' : ((v.val : ℕ) : ℝ) = (n : ℝ) + (k : ℝ) := by rw [hv1]; exact_mod_cast hkr
      push_cast; linarith
  let z : ℤ := -(q * (m₀ : ℤ))
  have harg : 2 * Real.pi * (((n - 1) / 2 : ℕ) : ℝ) * (v.val : ℝ) / (n : ℝ) - θ j₀ =
      ((k : ℝ) * Real.pi - (Real.pi * (k : ℝ) / (n : ℝ) + θ j₀)) + (z : ℝ) * (2 * Real.pi) := by
    rw [hq, ← hm₀]
    have h1 : 2 * Real.pi * (m₀ : ℝ) * ((k : ℝ) - (n : ℝ) * (q : ℝ)) / (n : ℝ) =
        Real.pi * ((2 : ℝ) * (m₀ : ℝ)) * (k : ℝ) / (n : ℝ) -
          (q : ℝ) * (m₀ : ℝ) * (2 * Real.pi) := by field_simp [hn_pos.ne']
    rw [h1, hm₀, hsub1]
    dsimp [z]; push_cast; field_simp [hn_pos.ne']; ring
  rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub,
    neg_sq, mul_pow, Real.cos_sq', Real.sin_int_mul_pi]
  norm_num

private lemma rotatedFourierBasis_interval_mass_le {n : ℕ} (hn_pos : 0 < n)
    {p : ℝ} (hp0 : 0 < p) (u : ℝ) (I : Finset ℤ)
    (hI_sub : ∀ k ∈ I, -(n : ℝ) * p / 2 + u ≤ (k : ℝ) ∧ (k : ℝ) ≤ (n : ℝ) * p / 2 + u) :
    (2 * Real.pi ^ 2 / (n : ℝ) ^ 3) * ∑ k ∈ I, ((k : ℝ) - u) ^ 2 ≤
      (Real.pi ^ 2 / 6) * (p + 2 / (n : ℝ)) * (p + 4 / (n : ℝ)) * (p + 3 / (n : ℝ)) := by
  let kmid : ℤ := Int.floor u
  let m : ℕ := Nat.floor ((n : ℝ) * p / 2)
  let I_left := I.filter (· ≤ kmid)
  let I_right := I.filter (kmid < ·)
  have hI_part : ∑ k ∈ I, ((k : ℝ) - u) ^ 2 =
      ∑ k ∈ I_left, ((k : ℝ) - u) ^ 2 + ∑ k ∈ I_right, ((k : ℝ) - u) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not I (· ≤ kmid) (fun k ↦ ((k : ℝ) - u) ^ 2)]
    congr 1; exact Finset.sum_congr (by ext k; simp [I_right]) fun _ _ ↦ rfl
  have hkmid_le : (kmid : ℝ) ≤ u := Int.floor_le _
  have hkmid_gt : u < (kmid : ℝ) + 1 := Int.lt_floor_add_one _
  have hleft_le : ∑ k ∈ I_left, ((k : ℝ) - u) ^ 2 ≤
      ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ 2 := by
    let g : ℤ → ℕ := fun k ↦ (kmid - k).toNat
    have hg : ∀ k ∈ I_left, (g k : ℝ) = (kmid : ℝ) - (k : ℝ) := fun k hk ↦ by
      have := (Finset.mem_filter.mp hk).2
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ kmid - k)
    have hmap : I_left.image g ⊆ Finset.range (m + 1) := fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hk_ge := (hI_sub k (Finset.mem_filter.mp hk).1).1
      rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.le_floor (by linarith [hg k hk]))
    have hinj : Set.InjOn g I_left := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
      dsimp [g] at heq; omega
    calc ∑ k ∈ I_left, ((k : ℝ) - u) ^ 2
        ≤ ∑ k ∈ I_left, ((g k : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun k hk ↦ by
            have hnn : (0 : ℝ) ≤ (g k : ℝ) := Nat.cast_nonneg _
            have hle1 : 0 ≤ u - (k : ℝ) := by linarith [hg k hk]
            have hle2 : u - (k : ℝ) ≤ (g k : ℝ) + 1 := by linarith [hg k hk]
            rw [show ((k : ℝ) - u) ^ 2 = (u - (k : ℝ)) ^ 2 by ring]; nlinarith
      _ = ∑ j ∈ I_left.image g, ((j : ℝ) + 1) ^ 2 :=
            (Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) hinj).symm
      _ ≤ ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ ↦ sq_nonneg _
  have hright_le : ∑ k ∈ I_right, ((k : ℝ) - u) ^ 2 ≤
      ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ 2 := by
    let g : ℤ → ℕ := fun k ↦ (k - (kmid + 1)).toNat
    have hg : ∀ k ∈ I_right, (g k : ℝ) = (k : ℝ) - ((kmid : ℝ) + 1) := fun k hk ↦ by
      have := (Finset.mem_filter.mp hk).2
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k - (kmid + 1))
    have hmap : I_right.image g ⊆ Finset.range (m + 1) := fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hk_le := (hI_sub k (Finset.mem_filter.mp hk).1).2
      rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.le_floor (by linarith [hg k hk]))
    have hinj : Set.InjOn g I_right := fun k₁ hk₁ k₂ hk₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
      dsimp [g] at heq; omega
    calc ∑ k ∈ I_right, ((k : ℝ) - u) ^ 2
        ≤ ∑ k ∈ I_right, ((g k : ℝ) + 1) ^ 2 := Finset.sum_le_sum fun k hk ↦ by
            have hnn : (0 : ℝ) ≤ (g k : ℝ) := Nat.cast_nonneg _
            have hle1 : 0 ≤ (k : ℝ) - u := by linarith [hg k hk]
            have hle2 : (k : ℝ) - u ≤ (g k : ℝ) + 1 := by linarith [hg k hk]
            nlinarith
      _ = ∑ j ∈ I_right.image g, ((j : ℝ) + 1) ^ 2 :=
            (Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2) hinj).symm
      _ ≤ ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap fun _ _ _ ↦ sq_nonneg _
  have hsum_sq : ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ 2 =
      ((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) / 6 := by
    have hs := Finset.sum_range_succ' (fun k : ℕ ↦ (k : ℝ) ^ 2) (m + 1)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hs
    have h6 := six_mul_sum_sq_range (m + 1); push_cast at h6; linarith
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hm_le : (m : ℝ) ≤ (n : ℝ) * p / 2 := Nat.floor_le (by positivity)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hprod : 4 * (((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3)) ≤
      ((n : ℝ) * p + 2) * ((n : ℝ) * p + 4) * ((n : ℝ) * p + 3) := by
    have h1 : 2 * ((m : ℝ) + 1) ≤ (n : ℝ) * p + 2 := by linarith
    have h2 : 2 * ((m : ℝ) + 2) ≤ (n : ℝ) * p + 4 := by linarith
    have h3 : 2 * (m : ℝ) + 3 ≤ (n : ℝ) * p + 3 := by linarith
    calc 4 * (((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3))
        = (2 * ((m : ℝ) + 1)) * (2 * ((m : ℝ) + 2)) * (2 * (m : ℝ) + 3) := by ring
      _ ≤ ((n : ℝ) * p + 2) * ((n : ℝ) * p + 4) * ((n : ℝ) * p + 3) := by gcongr
  calc (2 * Real.pi ^ 2 / (n : ℝ) ^ 3) * ∑ k ∈ I, ((k : ℝ) - u) ^ 2
      ≤ (2 * Real.pi ^ 2 / (n : ℝ) ^ 3) *
          (2 * ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1) ^ 2) := by
          gcongr; linarith [hI_part, hleft_le, hright_le]
    _ = (Real.pi ^ 2 / (6 * (n : ℝ) ^ 3)) *
          (4 * (((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3))) := by rw [hsum_sq]; ring
    _ ≤ (Real.pi ^ 2 / (6 * (n : ℝ) ^ 3)) *
          (((n : ℝ) * p + 2) * ((n : ℝ) * p + 4) * ((n : ℝ) * p + 3)) := by gcongr
    _ = (Real.pi ^ 2 / 6) * (p + 2 / (n : ℝ)) * (p + 4 / (n : ℝ)) * (p + 3 / (n : ℝ)) := by
          field_simp [hn_real.ne']

/-- Non-equidistribution for rotated real Fourier bases (general density `p`): for any density
`0 < p` satisfying `π ^ 2 * p ^ 3 / 6 < p`, any infinite set `𝒜` of odd integers `n ≥ 3`, and
any angle family `θ : ∀ n, Fin ((n - 1) / 2) → ℝ` with `θ n j ∈ [0, π / 2]`, the rotated basis
family `fun n ↦ rotatedFourierBasis n (θ n)` does not exhibit DQUE, witnessed by the shifted
modular intervals `S_n = {⌈-np/2 - n θ_{(n-1)/2} / π⌉, ..., ⌊np/2 - n θ_{(n-1)/2} / π⌋} mod n`
and the rotated sine modes `s'_{(n-1)/2}`. -/
theorem prop_no_dque_max_mult_2_of_lt {𝒜 : Set ℕ} (hinf : 𝒜.Infinite)
    (h𝒜 : ∀ n ∈ 𝒜, Odd n ∧ 3 ≤ n) (θ : ∀ n, Fin ((n - 1) / 2) → ℝ)
    (hθ : ∀ n ∈ 𝒜, ∀ j, θ n j ∈ Set.Icc 0 (Real.pi / 2))
    {p : ℝ} (hp0 : 0 < p) (hp_lt : Real.pi ^ 2 * p ^ 3 / 6 < p) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 (fun n ↦ rotatedFourierBasis n (θ n)) := by
  intro hDQUE
  have hp1 : p < 1 := lt_one_of_pi_sq_mul_cube_div_six_lt hp0 hp_lt
  have hNeBot : (Filter.atTop ⊓ Filter.principal 𝒜).NeBot :=
    neBot_atTop_inf_principal_of_infinite hinf
  let θ₀ : ℕ → ℝ := fun n ↦ if h : 3 ≤ n then θ n ⟨(n - 1) / 2 - 1, by omega⟩ else 0
  let u : ℕ → ℝ := fun n ↦ -(n : ℝ) * θ₀ n / Real.pi
  let a : ℕ → ℤ := fun n ↦ Int.ceil (-(n : ℝ) * p / 2 + u n)
  let b : ℕ → ℤ := fun n ↦ Int.floor ((n : ℝ) * p / 2 + u n)
  let I : ℕ → Finset ℤ := fun n ↦ Finset.Icc (a n) (b n)
  let φ : ∀ n, 0 < n → ℤ → Fin n := fun n hn k ↦
    if hk : 0 ≤ k then ⟨k.toNat % n, Nat.mod_lt _ hn⟩
    else ⟨((n + k).toNat) % n, Nat.mod_lt _ hn⟩
  let S : ∀ n, Finset (Fin n) := fun n ↦ if hn : 0 < n then (I n).image (φ n hn) else ∅
  let idx : ∀ n : ℕ, 0 < n → Fin n := fun n hn ↦ ⟨((n + 1) / 2) % n, Nat.mod_lt _ hn⟩
  have hba_lt : ∀ n : ℕ, 1 ≤ n → b n - a n < (n : ℤ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hb_le : (b n : ℝ) ≤ (n : ℝ) * p / 2 + u n := Int.floor_le _
    have ha_ge : -(n : ℝ) * p / 2 + u n ≤ (a n : ℝ) := Int.le_ceil _
    exact_mod_cast (by push_cast; nlinarith : ((b n - a n : ℤ) : ℝ) < (n : ℝ))
  have hθ₀_mem : ∀ n ∈ 𝒜, θ₀ n ∈ Set.Icc 0 (Real.pi / 2) := fun n hn𝒜 ↦ by
    have hn3 := (h𝒜 n hn𝒜).2
    dsimp [θ₀]; rw [dite_eq_left hn3]
    exact hθ n hn𝒜 ⟨(n - 1) / 2 - 1, by omega⟩
  have hI_range : ∀ n ∈ 𝒜, ∀ k ∈ I n, -(n : ℤ) < k ∧ k < (n : ℤ) := fun n hn𝒜 k hk ↦ by
    have hn3 := (h𝒜 n hn𝒜).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨hθ0, hθpi⟩ := hθ₀_mem n hn𝒜
    have hu_le : u n ≤ 0 := by
      dsimp [u]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) Real.pi_pos.le
    have hu_ge : -((n : ℝ) / 2) ≤ u n := by
      dsimp [u]
      rw [le_div_iff₀ Real.pi_pos]
      have hpi_pos := Real.pi_pos
      nlinarith
    have ha_gt : -(n : ℝ) < (a n : ℝ) := by
      have ha_ge : -(n : ℝ) * p / 2 + u n ≤ (a n : ℝ) := Int.le_ceil _
      nlinarith
    have hb_lt : (b n : ℝ) < (n : ℝ) := by
      have hb_le : (b n : ℝ) ≤ (n : ℝ) * p / 2 + u n := Int.floor_le _
      nlinarith
    have ha_int : -(n : ℤ) < a n := by exact_mod_cast ha_gt
    have hb_int : b n < (n : ℤ) := by exact_mod_cast hb_lt
    have hk_mem := Finset.mem_Icc.mp hk
    exact ⟨lt_of_lt_of_le ha_int hk_mem.1, lt_of_le_of_lt hk_mem.2 hb_int⟩
  have hφ_inj : ∀ n ∈ 𝒜, ∀ (hn : 0 < n), Set.InjOn (φ n hn) (I n) := by
    intro n hn𝒜 hn k₁ hk₁ k₂ hk₂ heq
    have hr1 := hI_range n hn𝒜 k₁ hk₁; have hr2 := hI_range n hn𝒜 k₂ hk₂
    have hk₁_mem := Finset.mem_Icc.mp hk₁; have hk₂_mem := Finset.mem_Icc.mp hk₂
    have hba := hba_lt n hn
    have hval := congrArg Fin.val heq
    dsimp [φ] at hval
    split_ifs at hval <;> dsimp only at hval <;>
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval <;> omega
  have htend_S : Filter.Tendsto (fun n ↦ ((S n).card : ℝ) / (n : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds p) := by
    refine tendsto_card_div_of_bounds S p ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / p)
    have hmem : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜, n ∈ 𝒜 :=
      Filter.mem_inf_of_right (Filter.mem_principal_self 𝒜)
    have hgeN : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜, N₀ ≤ n :=
      (Filter.eventually_ge_atTop N₀).filter_mono inf_le_left
    filter_upwards [hmem, hgeN] with n hn𝒜 hn
    have hNp : (n : ℝ) * p > 2 :=
      (div_lt_iff₀ hp0).mp (lt_of_lt_of_le hN₀ (by exact_mod_cast hn))
    have hn1 : 0 < n := Nat.cast_pos (α := ℝ).mp <| by
      by_contra hle; push Not at hle; nlinarith
    have hScard : (S n).card = (I n).card := by
      dsimp [S]; rw [dite_eq_left hn1, Finset.card_image_of_injOn (hφ_inj n hn𝒜 hn1)]
    have ha_ge : -(n : ℝ) * p / 2 + u n ≤ (a n : ℝ) := Int.le_ceil _
    have hb_le : (b n : ℝ) ≤ (n : ℝ) * p / 2 + u n := Int.floor_le _
    have ha_lt : (a n : ℝ) < -(n : ℝ) * p / 2 + u n + 1 := Int.ceil_lt_add_one _
    have hb_gt : (n : ℝ) * p / 2 + u n - 1 < (b n : ℝ) := Int.sub_one_lt_floor _
    have hI_card : ((I n).card : ℝ) = ((b n + 1 - a n : ℤ) : ℝ) := by
      simp only [I, Int.card_Icc]
      have : a n ≤ b n := by exact_mod_cast (by linarith : (a n : ℝ) < (b n : ℝ)).le
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hScard, hI_card]
    constructor <;> push_cast <;> linarith
  have hDQUE_app := ((basisFamilyExhibitsDQUE_def 𝒜 _).mp hDQUE) p S idx htend_S
  have hbound : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜,
      (if hn : 0 < n then
        quantumVertexMass (rotatedFourierBasis n (θ n) (idx n hn)) (S n) else 0) ≤
      (Real.pi ^ 2 / 6) * (p + 2 / (n : ℝ)) * (p + 4 / (n : ℝ)) * (p + 3 / (n : ℝ)) := by
    have hmem : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜, n ∈ 𝒜 :=
      Filter.mem_inf_of_right (Filter.mem_principal_self 𝒜)
    have hge3 : ∀ᶠ n in Filter.atTop ⊓ Filter.principal 𝒜, 3 ≤ n :=
      (Filter.eventually_ge_atTop 3).filter_mono inf_le_left
    filter_upwards [hmem, hge3] with n hn𝒜 hn3
    obtain ⟨hodd, -⟩ := h𝒜 n hn𝒜
    have hn1 : 0 < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    simp only [hn1, ↓reduceDIte]
    have hidx_eq : idx n hn1 = ⟨(n + 1) / 2, by omega⟩ := by
      ext; dsimp [idx]; exact Nat.mod_eq_of_lt (by omega)
    rw [hidx_eq, quantumVertexMass_def]
    dsimp [S]
    rw [dite_eq_left hn1, Finset.sum_image (hφ_inj n hn𝒜 hn1)]
    have hθ₀_eq : θ₀ n = θ n ⟨(n - 1) / 2 - 1, by omega⟩ := by
      dsimp [θ₀]; rw [dite_eq_left hn3]
    have hterm : ∀ k ∈ I n,
        ‖(rotatedFourierBasis n (θ n) ⟨(n + 1) / 2, by omega⟩) (φ n hn1 k)‖ ^ 2 ≤
          (2 * Real.pi ^ 2 / (n : ℝ) ^ 3) * ((k : ℝ) - u n) ^ 2 := fun k hk ↦ by
      obtain ⟨hk1, hk2⟩ := hI_range n hn𝒜 k hk
      have hsq := rotatedFourierBasis_sin_last_coord_sq hodd hn3 (θ n) hk1 hk2
      dsimp only at hsq
      have hφ_eq : φ n hn1 k =
          if hk : 0 ≤ k then ⟨k.toNat, by omega⟩ else ⟨(n + k).toNat, by omega⟩ := by
        dsimp [φ]
        split_ifs with h
        · exact Fin.ext (Nat.mod_eq_of_lt (by omega))
        · exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hφ_eq, hsq]
      have hdiff : Real.pi * (k : ℝ) / (n : ℝ) + θ n ⟨(n - 1) / 2 - 1, by omega⟩ =
          (Real.pi / (n : ℝ)) * ((k : ℝ) - u n) := by
        rw [← hθ₀_eq]; dsimp [u]; field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
      rw [hdiff]
      calc (2 / (n : ℝ)) * (Real.sin ((Real.pi / (n : ℝ)) * ((k : ℝ) - u n))) ^ 2
          ≤ (2 / (n : ℝ)) * ((Real.pi / (n : ℝ)) * ((k : ℝ) - u n)) ^ 2 :=
              mul_le_mul_of_nonneg_left (sin_sq_le_sq _) (by positivity)
        _ = (2 * Real.pi ^ 2 / (n : ℝ) ^ 3) * ((k : ℝ) - u n) ^ 2 := by ring
    have hsum_le : ∑ k ∈ I n,
        ‖(rotatedFourierBasis n (θ n) ⟨(n + 1) / 2, by omega⟩) (φ n hn1 k)‖ ^ 2 ≤
        (2 * Real.pi ^ 2 / (n : ℝ) ^ 3) * ∑ k ∈ I n, ((k : ℝ) - u n) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    refine hsum_le.trans (rotatedFourierBasis_interval_mass_le hn1 hp0 (u n) (I n) fun k hk ↦ ?_)
    have hk' := Finset.mem_Icc.mp hk
    exact ⟨le_trans (Int.le_ceil _) (Int.cast_le.mpr hk'.1),
      le_trans (Int.cast_le.mpr hk'.2) (Int.floor_le _)⟩
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ ↦ (Real.pi ^ 2 / 6) * (p + 2 / (n : ℝ)) * (p + 4 / (n : ℝ)) * (p + 3 / (n : ℝ)))
      (Filter.atTop ⊓ Filter.principal 𝒜) (nhds (Real.pi ^ 2 * p ^ 3 / 6)) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (Real.pi ^ 2 / 6) * (p + 2 / (n : ℝ)) * (p + 4 / (n : ℝ)) * (p + 3 / (n : ℝ)))
        Filter.atTop (nhds ((Real.pi ^ 2 / 6) * (p + 0) * (p + 0) * (p + 0))) :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_div_natCast 2))).mul
        (tendsto_const_nhds.add (tendsto_const_div_natCast 4))).mul
        (tendsto_const_nhds.add (tendsto_const_div_natCast 3))
    rw [show (Real.pi ^ 2 / 6) * (p + 0) * (p + 0) * (p + 0) = Real.pi ^ 2 * p ^ 3 / 6 by ring]
      at hlim
    exact hlim.mono_left inf_le_left
  exact absurd (le_of_tendsto_of_tendsto hDQUE_app htend_rhs hbound) (not_le_of_gt hp_lt)

/-- For any infinite set `𝒜` of odd integers `n ≥ 3` and any angle family
`θ : ∀ n, Fin ((n - 1) / 2) → ℝ` with `θ n j ∈ [0, π / 2]`, the rotated real Fourier basis
family `fun n ↦ rotatedFourierBasis n (θ n)` does not exhibit DQUE (verified at `p = 1 / 2`). -/
theorem prop_no_dque_max_mult_2 {𝒜 : Set ℕ} (hinf : 𝒜.Infinite) (h𝒜 : ∀ n ∈ 𝒜, Odd n ∧ 3 ≤ n)
    (θ : ∀ n, Fin ((n - 1) / 2) → ℝ)
    (hθ : ∀ n ∈ 𝒜, ∀ j, θ n j ∈ Set.Icc 0 (Real.pi / 2)) :
    ¬ BasisFamilyExhibitsDQUE 𝒜 (fun n ↦ rotatedFourierBasis n (θ n)) := by
  refine prop_no_dque_max_mult_2_of_lt hinf h𝒜 θ hθ (p := 1 / 2) (by norm_num) ?_
  nlinarith [Real.pi_lt_four, Real.pi_pos]

end Prop6NoDQUE

end Papers.arxiv_2411_09028
