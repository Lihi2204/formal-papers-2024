module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.Bisimulation
public import Papers.arxiv_2403_09033.Defs
public import Papers.arxiv_2403_09033.WhiteNoiseBase
import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
import CslibFrontier.Probability.ChiSquare
import CslibFrontier.Probability.IID.CollisionCount
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# White Noise Testing for Pauli Channels — Lower Bounds & `p > 2` (Section 3.2)

This module completes Section 3.2 of Trinh and Yu (`arXiv:2403.09033`), building on
`WhiteNoiseBase.lean`:

- Single-spike `χ²` lower bound `Ω(log k / (k ε²))` (`uniformity_lower_bound_log_div_k_eps_sq`)
  and TV subadditivity lower bound `Ω(1 / ε)` (`uniformity_lower_bound_inv_eps`) for all
  `1 ≤ p ≤ ∞`;
- **Disproofs of the `p = ∞` sufficiency rows in Tables 1 & 2** (`main.tex:281-283, 549-551`):
  `disproof_classical_top_sufficiency_regime1`, `disproof_classical_top_sufficiency_regime2`,
  `disproof_pauli_top_sufficiency_regime1`, and `disproof_pauli_top_sufficiency_regime2`, proved
  via a truncated second-moment bound on the single-spike mixture;
- **Lemma 5 (`2 ≤ p ≤ ∞`)** (`lemma_uniformity_testing_classical_gt_two`, Table 2 with repaired
  `1/√k` boundary) and **Corollary 2 (`2 ≤ p ≤ ∞`)** (`corollary_testing_white_noise_gt_two`,
  `corollary_testing_white_noise_top_repaired`, Table 1).
-/

open scoped BigOperators ENNReal
open Cslib.Probability.PMF Cslib.DistributionTesting

namespace Papers.arxiv_2403_09033

public section

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hmul : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have h3 : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr h3

/-! ### Single-spike mixture, `Ω(1/ε)`, `Ω(log k / (k ε²))`, and `p = ∞` disproofs -/

/-- Subadditivity of statistical distance under `N` i.i.d. draws:
`dist (iid p N) (iid q N) ≤ N * dist p q`. -/
theorem dist_iid_le_mul_dist {α : Type*} [Fintype α] (p q : PMF α) :
    ∀ N : ℕ, dist (iid p N) (iid q N) ≤ (N : ℝ) * dist p q
  | 0 => by
    have heq : iid p 0 = iid q 0 := by ext x; simp [iid_apply]
    simp [heq]
  | N + 1 => by
    let e : (α × (Fin N → α)) ≃ (Fin (N + 1) → α) :=
      { toFun := fun ⟨a, x⟩ => Fin.cons a x
        invFun := fun y => (y 0, Fin.tail y)
        left_inv := fun ⟨a, x⟩ => by simp
        right_inv := fun y => Fin.cons_self_tail y }
    have hmap : ∀ r : PMF α, iid r (N + 1) = (r.bind fun a => (iid r N).map (a, ·)).map e := by
      intro r; ext y
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm y)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single (y 0)]
        · simp only [PMF.map_apply, tsum_fintype]
          rw [Finset.sum_eq_single (Fin.tail y)]
          · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceIte, iid_apply, Fin.prod_univ_succ]
            rfl
          · intro x _ hx; simp [e, show Fin.tail y ≠ x from fun h => hx h.symm]
          · simp
        · intro a _ ha
          have h0 : ((iid r N).map (a, ·)) (e.symm y) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [e, show y 0 ≠ a from fun h => ha h.symm]
          rw [h0, mul_zero]
        · simp
      · intro z _ hz
        have hne : y ≠ e z := fun h => hz (by rw [h, Equiv.symm_apply_apply] : e.symm y = z).symm
        simp [hne]
      · simp
    rw [hmap p, hmap q]
    calc dist ((p.bind fun a => (iid p N).map (a, ·)).map e)
            ((q.bind fun a => (iid q N).map (a, ·)).map e)
        ≤ dist (p.bind fun a => (iid p N).map (a, ·)) (q.bind fun a => (iid q N).map (a, ·)) :=
          dist_map_le _ _ e
      _ ≤ dist (p.bind fun a => (iid p N).map (a, ·)) (p.bind fun a => (iid q N).map (a, ·)) +
            dist (p.bind fun a => (iid q N).map (a, ·)) (q.bind fun a => (iid q N).map (a, ·)) :=
          dist_triangle _ _ _
      _ ≤ dist (iid p N) (iid q N) + dist p q := by
          gcongr
          · rw [dist_bind_pair, ← Finset.sum_mul, sum_toReal, one_mul]
          · exact dist_bind_le p q (fun a => (iid q N).map (a, ·))
      _ ≤ (N : ℝ) * dist p q + dist p q := by gcongr; exact dist_iid_le_mul_dist p q N
      _ = ((N + 1 : ℕ) : ℝ) * dist p q := by push_cast; ring

/-- Single-spike distribution `spikeDist j η` on `α`: puts `1/k + η` on `j` and `1/k - η/(k - 1)`
on every `i ≠ j` (for `k = |α| ≥ 2` and `0 ≤ η < (k - 1)/k`). -/
private noncomputable def spikeDist {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (j : α) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) : PMF α :=
  let k : ℝ := (Fintype.card α : ℝ)
  PMF.ofFintype
    (fun a => ENNReal.ofReal (if a = j then k⁻¹ + η else k⁻¹ - η / (k - 1)))
    (by
      have hk2 : 2 ≤ k := Nat.ofNat_le_cast.mpr hcard
      have hk1 : 0 < k - 1 := by linarith
      have hpos_off : 0 ≤ k⁻¹ - η / (k - 1) := by
        have : η * k < k - 1 := by rwa [lt_div_iff₀ (by linarith : 0 < k)] at hη1
        rw [sub_nonneg, div_le_iff₀ hk1]
        have : (k - 1) * k⁻¹ = (k - 1) / k := by rw [div_eq_mul_inv]
        rw [inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < k)]; linarith
      have hnn : ∀ a : α, 0 ≤ (if a = j then k⁻¹ + η else k⁻¹ - η / (k - 1)) := fun a => by
        split_ifs <;> linarith [inv_pos.mpr (by linarith : 0 < k)]
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hnn a]
      have hsum : ∑ a : α, (if a = j then k⁻¹ + η else k⁻¹ - η / (k - 1)) = 1 := by
        have hpt : ∀ a : α, (if a = j then k⁻¹ + η else k⁻¹ - η / (k - 1)) =
            (k⁻¹ - η / (k - 1)) + if a = j then η + η / (k - 1) else 0 := fun a => by
          split_ifs <;> ring
        simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hk0 : k ≠ 0 := by linarith
        field_simp [hk0, hk1.ne']; ring
      rw [hsum, ENNReal.ofReal_one])

private lemma spikeDist_apply_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (j : α) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) (a : α) :
    (spikeDist hcard j hη0 hη1 a).toReal =
      if a = j then (Fintype.card α : ℝ)⁻¹ + η
      else (Fintype.card α : ℝ)⁻¹ - η / ((Fintype.card α : ℝ) - 1) := by
  set k : ℝ := (Fintype.card α : ℝ)
  have hk2 : 2 ≤ k := Nat.ofNat_le_cast.mpr hcard
  have hk1 : 0 < k - 1 := by linarith
  have hpos_off : 0 ≤ k⁻¹ - η / (k - 1) := by
    have : η * k < k - 1 := by rwa [lt_div_iff₀ (by linarith : 0 < k)] at hη1
    rw [sub_nonneg, div_le_iff₀ hk1, inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < k)]; linarith
  unfold spikeDist
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> linarith [inv_pos.mpr (by linarith : 0 < k)]

private lemma lpDist_top_spikeDist {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (j : α) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) :
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    η ≤ lpDist ⊤ (spikeDist hcard j hη0 hη1) (uniformOfFintype α) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  dsimp only
  rw [lpDist_top_eq]
  refine le_trans ?_ (le_ciSup (f := fun i : α =>
      |(spikeDist hcard j hη0 hη1 i).toReal - (uniformOfFintype α i).toReal|)
    (Set.finite_range _).bddAbove j)
  rw [spikeDist_apply_toReal, ite_eq_left_iff.mpr (fun h => (h rfl).elim), uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, add_sub_cancel_left, abs_of_nonneg hη0]

private lemma dist_spikeDist_uniform {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (j : α) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) :
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    dist (spikeDist hcard j hη0 hη1) (uniformOfFintype α) = η := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set k : ℝ := (Fintype.card α : ℝ)
  have hk2 : 2 ≤ k := Nat.ofNat_le_cast.mpr hcard
  have hk1 : 0 < k - 1 := by linarith
  dsimp only
  rw [dist_eq]
  have hterm : ∀ a : α,
      |(spikeDist hcard j hη0 hη1 a).toReal - (uniformOfFintype α a).toReal| =
      η / (k - 1) + if a = j then η - η / (k - 1) else 0 := fun a => by
    rw [spikeDist_apply_toReal, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases ha : a = j
    · subst ha; simp [abs_of_nonneg hη0]
    · simp only [ha, ↓reduceIte, sub_sub_cancel_left, abs_neg, add_zero]
      exact abs_of_nonneg (by positivity)
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hk1.ne']; ring

/-- **Universal `Ω(1 / ε)` lower bound** for uniformity testing in EVERY `ℓ_p` norm (`1 ≤ p ≤ ∞`):
for `|α| ≥ 2` and `ε ∈ (0, 1 / 4]`, any tester needs at least `1 / (6 ε)` samples
(`main.tex:277-283, 545-551`). -/
theorem uniformity_lower_bound_inv_eps {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α) {p : ℝ≥0∞} (hp : (1 : ℝ≥0∞) ≤ p)
    {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 4)
    {N : ℕ} {T : (Fin N → α) → PMF Bool}
    (hT : have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      IsLpUniformityTester T p ε) :
    1 / (6 * ε) ≤ N := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := ‹Nonempty α›
  set η : ℝ := 3 / 2 * ε
  have hk2 : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
  have hη1 : η < ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) := by
    rw [lt_div_iff₀ (by linarith)]; simp only [η]; nlinarith
  have hfar : ε < lpDist p (spikeDist hcard j (by positivity) hη1) (uniformOfFintype α) := by
    have htop := lpDist_top_spikeDist hcard j (by positivity : 0 ≤ η) hη1
    have hanti := lpDist_anti hp le_top (spikeDist hcard j (by positivity) hη1) (uniformOfFintype α)
    linarith [show ε < η by simp only [η]; linarith]
  have htv_ge : (1 / 3 : ℝ) ≤ dist (iid (uniformOfFintype α) N)
      (iid (spikeDist hcard j (by positivity) hη1) N) := by
    have h1 := one_third_le_dist_of_isLpUniformityTester hT (PMF.pure j)
      (fun _ => spikeDist hcard j (by positivity) hη1) (fun _ => hfar)
    simpa [PMF.pure_bind] using h1
  have htv_le : dist (iid (uniformOfFintype α) N)
      (iid (spikeDist hcard j (by positivity) hη1) N) ≤ (N : ℝ) * η := by
    calc dist (iid (uniformOfFintype α) N) (iid (spikeDist hcard j (by positivity) hη1) N)
        ≤ (N : ℝ) * dist (uniformOfFintype α) (spikeDist hcard j (by positivity) hη1) :=
          dist_iid_le_mul_dist _ _ N
      _ = (N : ℝ) * η := by rw [dist_comm, dist_spikeDist_uniform]
  rw [div_le_iff₀ (by positivity)]
  have : (1 / 3 : ℝ) ≤ (N : ℝ) * (3 / 2 * ε) := htv_ge.trans htv_le
  linarith

/-- Exact single-sample inner product of two spike distributions relative to `U_α`. -/
private lemma spikeDist_inner_uniform {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) (j j' : α) :
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    ∑ a : α, (spikeDist hcard j hη0 hη1 a).toReal * (spikeDist hcard j' hη0 hη1 a).toReal /
        (uniformOfFintype α a).toReal =
      if j = j' then 1 + (Fintype.card α : ℝ) ^ 2 * η ^ 2 / ((Fintype.card α : ℝ) - 1)
      else 1 - (Fintype.card α : ℝ) ^ 2 * η ^ 2 / ((Fintype.card α : ℝ) - 1) ^ 2 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk2 : 2 ≤ k := Nat.ofNat_le_cast.mpr hcard
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  dsimp only
  simp_rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_inv_eq_mul,
    spikeDist_apply_toReal, ← hk_def]
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte]
    have hpt : ∀ a : α,
        (if a = j then k⁻¹ + η else k⁻¹ - η / (k - 1)) *
          (if a = j then k⁻¹ + η else k⁻¹ - η / (k - 1)) * k =
        (k⁻¹ - η / (k - 1)) ^ 2 * k +
          if a = j then ((k⁻¹ + η) ^ 2 - (k⁻¹ - η / (k - 1)) ^ 2) * k else 0 := fun a => by
      split_ifs <;> ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hk0, hk1]; ring
  · simp only [hjj, ↓reduceIte]
    have hpt : ∀ a : α,
        (if a = j then k⁻¹ + η else k⁻¹ - η / (k - 1)) *
          (if a = j' then k⁻¹ + η else k⁻¹ - η / (k - 1)) * k =
        (k⁻¹ - η / (k - 1)) ^ 2 * k +
          (if a = j then ((k⁻¹ + η) * (k⁻¹ - η / (k - 1)) - (k⁻¹ - η / (k - 1)) ^ 2) * k else 0) +
          (if a = j' then ((k⁻¹ - η / (k - 1)) * (k⁻¹ + η) - (k⁻¹ - η / (k - 1)) ^ 2) * k else 0) :=
      fun a => by
        by_cases h1 : a = j
        · subst h1; simp [hjj]; ring
        · by_cases h2 : a = j'
          · subst h2; simp only [Ne.symm hjj, ↓reduceIte, add_zero]; ring
          · simp only [h1, h2, ↓reduceIte, add_zero]; ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hk0, hk1]; ring

/-- **`Ω(log k / (k ε²))` lower bound** for uniformity testing in any `ℓ_p` norm (`1 ≤ p ≤ ∞`)
when `|α| ≥ 9` and `ε ∈ (0, 1/4]` (`main.tex:275, 281, 543, 549`). -/
theorem uniformity_lower_bound_log_div_k_eps_sq {α : Type*} [Fintype α]
    (hcard : 9 ≤ Fintype.card α) {p : ℝ≥0∞} (hp : (1 : ℝ≥0∞) ≤ p)
    {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 4)
    {N : ℕ} {T : (Fin N → α) → PMF Bool}
    (hT : have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      IsLpUniformityTester T p ε) :
    Real.log (Fintype.card α) / (16 * (Fintype.card α : ℝ) * ε ^ 2) ≤ N := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk9 : 9 ≤ k := Nat.ofNat_le_cast.mpr hcard
  have hk2 : 2 ≤ Fintype.card α := by omega
  set η : ℝ := 3 / 2 * ε
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η < (k - 1) / k := by
    rw [lt_div_iff₀ (by linarith)]; simp only [η]; nlinarith
  let P : α → PMF α := fun j => spikeDist hk2 j hη0 hη1
  have hfar : ∀ j : α, ε < lpDist p (P j) (uniformOfFintype α) := fun j => by
    have htop := lpDist_top_spikeDist hk2 j hη0 hη1
    have hanti := lpDist_anti hp le_top (P j) (uniformOfFintype α)
    linarith [show ε < η by simp only [η]; linarith]
  let M : PMF (Fin N → α) := (uniformOfFintype α).bind fun j => iid (P j) N
  have htv_ge : (1 / 3 : ℝ) ≤ dist (iid (uniformOfFintype α) N) M :=
    one_third_le_dist_of_isLpUniformityTester hT (uniformOfFintype α) P hfar
  have hsupp_each : ∀ j ∈ (uniformOfFintype α).support,
    (P j).support ⊆ (uniformOfFintype α).support :=
    fun _ _ a _ => by rw [PMF.mem_support_iff, uniformOfFintype_apply]; simp
  have hchi_eq :=
    one_add_chiSquare_bind_iid_eq (uniformOfFintype α) P (uniformOfFintype α) N hsupp_each
  have hchi_le : chiSquare M (iid (uniformOfFintype α) N) ≤
      k⁻¹ * Real.exp (2 * (N : ℝ) * k * η ^ 2) := by
    have hinner : ∀ j j' : α,
        (∑ a : α, (P j a).toReal * (P j' a).toReal / (uniformOfFintype α a).toReal) ^ N ≤
        if j = j' then Real.exp (2 * (N : ℝ) * k * η ^ 2) else 1 := fun j j' => by
      rw [spikeDist_inner_uniform hk2 hη0 hη1 j j', ← hk_def]
      split_ifs
      · have h1 : k ^ 2 * η ^ 2 / (k - 1) ≤ 2 * k * η ^ 2 := by
          rw [div_le_iff₀ (by linarith : 0 < k - 1)]
          have hk_le : k ^ 2 ≤ 2 * k * (k - 1) := by nlinarith
          calc k ^ 2 * η ^ 2 ≤ 2 * k * (k - 1) * η ^ 2 :=
                mul_le_mul_of_nonneg_right hk_le (sq_nonneg η)
            _ = 2 * k * η ^ 2 * (k - 1) := by ring
        have hbase_nn : 0 ≤ 1 + k ^ 2 * η ^ 2 / (k - 1) := by
          have : 0 < k - 1 := by linarith
          positivity
        calc (1 + k ^ 2 * η ^ 2 / (k - 1)) ^ N
            ≤ (1 + 2 * k * η ^ 2) ^ N :=
              pow_le_pow_left₀ hbase_nn (by linarith) N
          _ ≤ (Real.exp (2 * k * η ^ 2)) ^ N :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * k * η ^ 2)]) N
          _ = Real.exp (2 * (N : ℝ) * k * η ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      · have hkm1_pos : 0 < k - 1 := by linarith
        have hnn : 0 ≤ 1 - k ^ 2 * η ^ 2 / (k - 1) ^ 2 := by
          rw [sub_nonneg, div_le_one (by positivity)]
          have : k * η < k - 1 := by rwa [lt_div_iff₀ (by linarith : 0 < k), mul_comm] at hη1
          nlinarith [mul_nonneg (by linarith : 0 ≤ k) hη0]
        have hdiv_nn : 0 ≤ k ^ 2 * η ^ 2 / (k - 1) ^ 2 := by positivity
        exact pow_le_one₀ hnn (by linarith)
    have hsum_le :
        1 + chiSquare M (iid (uniformOfFintype α) N) ≤
          k⁻¹ * Real.exp (2 * (N : ℝ) * k * η ^ 2) + 1 := by
      rw [hchi_eq]
      calc ∑ j : α, ∑ j' : α,
              (uniformOfFintype α j).toReal * (uniformOfFintype α j').toReal *
                (∑ a : α, (P j a).toReal * (P j' a).toReal / (uniformOfFintype α a).toReal) ^ N
          ≤ ∑ j : α, ∑ j' : α, (k⁻¹ * k⁻¹) *
              (if j = j' then Real.exp (2 * (N : ℝ) * k * η ^ 2) else 1) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
            rw [uniformOfFintype_apply, uniformOfFintype_apply, ENNReal.toReal_inv,
              ENNReal.toReal_natCast, ← hk_def]
            exact mul_le_mul_of_nonneg_left (hinner j j') (by positivity)
        _ = ∑ j : α, (k⁻¹ * k⁻¹ * (k - 1) + k⁻¹ * k⁻¹ * Real.exp (2 * (N : ℝ) * k * η ^ 2)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hpt : ∀ j' : α, k⁻¹ * k⁻¹ *
                (if j = j' then Real.exp (2 * (N : ℝ) * k * η ^ 2) else 1) =
                k⁻¹ * k⁻¹ + if j' = j then k⁻¹ * k⁻¹ * (Real.exp (2 * (N : ℝ) * k * η ^ 2) - 1)
                  else 0 := fun j' => by
              by_cases hjj : j' = j
              · subst hjj; simp; ring
              · simp [hjj, Ne.symm hjj]
            simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← hk_def, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
        _ = (k - 1) / k + k⁻¹ * Real.exp (2 * (N : ℝ) * k * η ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk_def]; field_simp
        _ ≤ k⁻¹ * Real.exp (2 * (N : ℝ) * k * η ^ 2) + 1 := by
            have : (k - 1) / k ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
    linarith
  have hsuppM : M.support ⊆ (iid (uniformOfFintype α) N).support := fun x _ => by
    simp [PMF.mem_support_iff, iid_apply, uniformOfFintype_apply]
  have h4 := four_mul_dist_sq_le_chiSquare hsuppM
  rw [dist_comm] at htv_ge
  have hchi_ge : (4 / 9 : ℝ) ≤ k⁻¹ * Real.exp (2 * (N : ℝ) * k * η ^ 2) := by nlinarith
  by_contra hlt
  push Not at hlt
  have hprod : 2 * (N : ℝ) * k * η ^ 2 < Real.log k / 2 := by
    have h1 : (N : ℝ) * (16 * k * ε ^ 2) < Real.log k :=
      (lt_div_iff₀ (by positivity)).mp hlt
    have h2 : 2 * (N : ℝ) * k * η ^ 2 = (9 / 32 : ℝ) * ((N : ℝ) * (16 * k * ε ^ 2)) := by
      simp only [η]; ring
    have hlog_pos : 0 < Real.log k := Real.log_pos (by linarith)
    linarith
  have hexp_lt : k⁻¹ * Real.exp (2 * (N : ℝ) * k * η ^ 2) < 1 / 3 := by
    have h1 : Real.exp (2 * (N : ℝ) * k * η ^ 2) < Real.sqrt k := by
      calc Real.exp (2 * (N : ℝ) * k * η ^ 2)
          < Real.exp (Real.log k / 2) := Real.exp_lt_exp.mpr hprod
        _ = Real.sqrt k := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith : 0 < k)]; congr 1; ring
    have hsq3 : (3 : ℝ) ≤ Real.sqrt k := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hk9
    calc k⁻¹ * Real.exp (2 * (N : ℝ) * k * η ^ 2)
        < k⁻¹ * Real.sqrt k := mul_lt_mul_of_pos_left h1 (inv_pos.mpr (by linarith))
      _ = (Real.sqrt k)⁻¹ := by
          have hsqk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (by linarith)
          have hsq_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          field_simp [hsq_ne, (by linarith : k ≠ 0)]
          linarith
      _ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) hsq3
  linarith

/-- **Truncated second-moment TV bound** for the single-spike mixture (`main.tex:281-283, 549-551`):
for any truncation level `T : ℕ` and spike height `η ∈ (0, (k - 1)/k)`, if
`N * (1 / k + η) ≤ (T + 1) / 20` and `(1 + k * η)^T ≤ k / 100`, then
`dist (iid U_α N) (spikeMixture) < 1 / 3`. -/
private lemma dist_spikeMixture_lt_one_third {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (N T : ℕ) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η < ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ))
    (hmarkov : (N : ℝ) * ((Fintype.card α : ℝ)⁻¹ + η) ≤ ((T : ℝ) + 1) / 20)
    (hdiag : (1 + (Fintype.card α : ℝ) * η) ^ T ≤ (Fintype.card α : ℝ) / 100) :
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    dist (iid (uniformOfFintype α) N)
      ((uniformOfFintype α).bind fun j => iid (spikeDist hcard j hη0 hη1) N) < 1 / 3 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk2 : 2 ≤ k := Nat.ofNat_le_cast.mpr hcard
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  let U : PMF (Fin N → α) := iid (uniformOfFintype α) N
  let P : α → PMF α := fun j => spikeDist hcard j hη0 hη1
  let M : PMF (Fin N → α) := (uniformOfFintype α).bind fun j => iid (P j) N
  have hU_val : ∀ x : Fin N → α, (U x).toReal = (k ^ N)⁻¹ := fun x => by
    simp only [U, iid_apply, uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
    rfl
  have hU_pos : ∀ x : Fin N → α, 0 < (U x).toReal := fun x => by rw [hU_val]; positivity
  let L : α → (Fin N → α) → ℝ := fun j x => (iid (P j) N x).toReal / (U x).toReal
  have hL_nn : ∀ j x, 0 ≤ L j x := fun _ _ => div_nonneg ENNReal.toReal_nonneg (hU_pos _).le
  have hL_bound : ∀ j x, occurrenceCount x j ≤ T → L j x ≤ (1 + k * η) ^ T := fun j x hle => by
    have hprod : (iid (P j) N x).toReal / (U x).toReal =
        ∏ r : Fin N, (P j (x r)).toReal * k := by
      rw [hU_val, div_inv_eq_mul, iid_apply, ENNReal.toReal_prod,
        show k ^ N = ∏ _r : Fin N, k by simp, ← Finset.prod_mul_distrib]
    dsimp only [L]
    rw [hprod]
    have hterm : ∀ r : Fin N, (P j (x r)).toReal * k ≤
        if x r = j then 1 + k * η else 1 := fun r => by
      simp only [P, spikeDist_apply_toReal, ← hk_def]
      split_ifs
      · rw [add_mul, inv_mul_cancel₀ hk0.ne', mul_comm η k]
      · have hle1 : (k⁻¹ - η / (k - 1)) * k ≤ 1 := by
          rw [sub_mul, inv_mul_cancel₀ hk0.ne']
          linarith [show 0 ≤ η / (k - 1) * k by positivity]
        exact hle1
    have hnn_term : ∀ r : Fin N, 0 ≤ (P j (x r)).toReal * k := fun _ =>
      mul_nonneg ENNReal.toReal_nonneg hk0.le
    calc ∏ r : Fin N, (P j (x r)).toReal * k
        ≤ ∏ r : Fin N, (if x r = j then 1 + k * η else 1) := by
          gcongr with r _
          exact hterm r
      _ = (1 + k * η) ^ (occurrenceCount x j) := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 1
          have hcnt := occurrenceCount_eq_sum x j
          have hfilt : ((Finset.univ.filter fun r : Fin N => x r = j).card : ℝ) =
              (occurrenceCount x j : ℝ) := by
            rw [hcnt, Finset.sum_boole]
          exact_mod_cast hfilt
      _ ≤ (1 + k * η) ^ T := pow_le_pow_right₀ (by linarith [mul_nonneg hk0.le hη0]) hle
  let Lfull : (Fin N → α) → ℝ := fun x => (M x).toReal / (U x).toReal
  let Lbar : (Fin N → α) → ℝ := fun x =>
    k⁻¹ * ∑ j : α, if occurrenceCount x j ≤ T then L j x else 0
  have hLfull_eq : ∀ x, Lfull x = k⁻¹ * ∑ j : α, L j x := fun x => by
    simp only [Lfull, L, M, PMF.bind_apply, tsum_fintype, uniformOfFintype_apply]
    rw [ENNReal.toReal_sum fun j _ => ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← hk_def,
      ← Finset.mul_sum, mul_div_assoc, Finset.sum_div]
  have hLbar_le : ∀ x, Lbar x ≤ Lfull x := fun x => by
    rw [hLfull_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hk0.le)
    split_ifs
    · exact le_rfl
    · exact hL_nn j x
  -- Bound `1 - 𝔼_U[Lbar] ≤ 1 / 20` via Markov on `occurrenceCount x j`.
  have htail : 1 - ∑ x : Fin N → α, (U x).toReal * Lbar x ≤ 1 / 20 := by
    have hfull_mean : ∑ x : Fin N → α, (U x).toReal * Lfull x = 1 := by
      have : ∀ x, (U x).toReal * Lfull x = (M x).toReal := fun x =>
        mul_div_cancel₀ _ (hU_pos x).ne'
      simp_rw [this]; exact sum_toReal M
    have hdiff : 1 - ∑ x : Fin N → α, (U x).toReal * Lbar x =
        k⁻¹ * ∑ j : α, ∑ x : Fin N → α, (iid (P j) N x).toReal *
          (if T < occurrenceCount x j then 1 else 0) := by
      conv_lhs => rw [← hfull_mean]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ x : Fin N → α,
          (U x).toReal * Lfull x - (U x).toReal * Lbar x =
          k⁻¹ * ∑ j : α, (iid (P j) N x).toReal * (if T < occurrenceCount x j then 1 else 0) :=
        fun x => by
          rw [hLfull_eq]
          simp only [Lbar]
          rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc,
            mul_comm (U x).toReal k⁻¹, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hle : occurrenceCount x j ≤ T
          · simp [hle, not_lt.mpr hle]
          · have hgt : T < occurrenceCount x j := lt_of_not_ge hle
            simp only [hle, hgt, ↓reduceIte, sub_zero, mul_one, L]
            exact mul_div_cancel₀ _ (hU_pos x).ne'
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hdiff]
    have hper_j : ∀ j : α,
        ∑ x : Fin N → α, (iid (P j) N x).toReal * (if T < occurrenceCount x j then 1 else 0) ≤
        1 / 20 := fun j => by
      have hpt : ∀ x : Fin N → α,
          (if T < occurrenceCount x j then (1 : ℝ) else 0) ≤
            (occurrenceCount x j : ℝ) / ((T : ℝ) + 1) := fun x => by
        split_ifs with hgt
        · rw [one_le_div (by positivity)]
          have : T + 1 ≤ occurrenceCount x j := hgt
          exact_mod_cast this
        · positivity
      calc ∑ x : Fin N → α, (iid (P j) N x).toReal * (if T < occurrenceCount x j then 1 else 0)
          ≤ ∑ x : Fin N → α, (iid (P j) N x).toReal * ((occurrenceCount x j : ℝ) / ((T : ℝ) + 1)) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
        _ = (∑ x : Fin N →
          α, (iid (P j) N x).toReal * (occurrenceCount x j : ℝ)) / ((T : ℝ) + 1) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = (N : ℝ) * (k⁻¹ + η) / ((T : ℝ) + 1) := by
            rw [sum_iid_mul_occurrenceCount, show (P j j).toReal = k⁻¹ + η by
              simp [P, spikeDist_apply_toReal, ← hk_def]]
        _ ≤ 1 / 20 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc k⁻¹ * ∑ j : α, ∑ x : Fin N → α, (iid (P j) N x).toReal *
            (if T < occurrenceCount x j then 1 else 0)
        ≤ k⁻¹ * ∑ _j : α, (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hper_j j) (inv_nonneg.mpr hk0.le)
      _ = 1 / 20 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk_def]; field_simp
  -- Second moment `𝔼_U[Lbar²] ≤ 1 + 1 / 100`.
  have hsec : ∑ x : Fin N → α, (U x).toReal * Lbar x ^ 2 ≤ 1 + 1 / 100 := by
    have hexp : ∑ x : Fin N → α, (U x).toReal * Lbar x ^ 2 =
        k⁻¹ * k⁻¹ * ∑ j : α, ∑ j' : α, ∑ x : Fin N → α,
          (U x).toReal * ((if occurrenceCount x j ≤ T then L j x else 0) *
            (if occurrenceCount x j' ≤ T then L j' x else 0)) := by
      have hpt : ∀ x : Fin N → α,
          (U x).toReal * Lbar x ^ 2 =
          k⁻¹ * k⁻¹ * ∑ j : α, ∑ j' : α,
            (U x).toReal * ((if occurrenceCount x j ≤ T then L j x else 0) *
              (if occurrenceCount x j' ≤ T then L j' x else 0)) := fun x => by
        simp only [Lbar, sq]
        rw [show (U x).toReal * (k⁻¹ * (∑ j : α, if occurrenceCount x j ≤ T then L j x else 0) *
            (k⁻¹ * (∑ j : α, if occurrenceCount x j ≤ T then L j x else 0))) =
            k⁻¹ * k⁻¹ * ((U x).toReal * ((∑ j : α, if occurrenceCount x j ≤ T then L j x else 0) *
              (∑ j : α, if occurrenceCount x j ≤ T then L j x else 0))) by ring]
        congr 1
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun x _ => hpt x, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [hexp]
    have hpair : ∀ j j' : α,
        ∑ x : Fin N → α, (U x).toReal *
          ((if occurrenceCount x j ≤ T then L j x else 0) *
            (if occurrenceCount x j' ≤ T then L j' x else 0)) ≤
        if j = j' then (1 + k * η) ^ T else 1 := fun j j' => by
      by_cases hjj : j = j'
      · subst hjj
        simp only [↓reduceIte]
        calc ∑ x : Fin N → α, (U x).toReal *
                ((if occurrenceCount x j ≤ T then L j x else 0) *
                  (if occurrenceCount x j ≤ T then L j x else 0))
            ≤ ∑ x : Fin N → α, (U x).toReal * ((1 + k * η) ^ T * L j x) := by
              refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hU_pos x).le
              split_ifs with hle
              · exact mul_le_mul_of_nonneg_right (hL_bound j x hle) (hL_nn j x)
              · simp only [mul_zero]
                exact mul_nonneg (by positivity) (hL_nn j x)
          _ = (1 + k * η) ^ T * ∑ x : Fin N → α, (iid (P j) N x).toReal := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by
                dsimp only [L]
                rw [mul_left_comm, mul_div_cancel₀ _ (hU_pos x).ne']
          _ = (1 + k * η) ^ T := by rw [sum_toReal, mul_one]
      · simp only [hjj, ↓reduceIte]
        calc ∑ x : Fin N → α, (U x).toReal *
                ((if occurrenceCount x j ≤ T then L j x else 0) *
                  (if occurrenceCount x j' ≤ T then L j' x else 0))
            ≤ ∑ x : Fin N → α, (U x).toReal * (L j x * L j' x) := by
              refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hU_pos x).le
              split_ifs
              · exact le_rfl
              · simp only [mul_zero]; exact mul_nonneg (hL_nn j x) (hL_nn j' x)
              · simp only [zero_mul]; exact mul_nonneg (hL_nn j x) (hL_nn j' x)
              · simp only [mul_zero]; exact mul_nonneg (hL_nn j x) (hL_nn j' x)
          _ = (∑ a : α, (P j a).toReal * (P j' a).toReal / (uniformOfFintype α a).toReal) ^ N := by
              have hpt : ∀ x : Fin N → α, (U x).toReal * (L j x * L j' x) =
                  ∏ r : Fin N, (P j (x r)).toReal * (P j' (x r)).toReal /
                    (uniformOfFintype α (x r)).toReal := fun x => by
                simp only [L, hU_val, iid_apply, ENNReal.toReal_prod, uniformOfFintype_apply,
                  ENNReal.toReal_inv, ENNReal.toReal_natCast, ← hk_def, div_inv_eq_mul,
                  Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                field_simp [hk0.ne']
              simp_rw [hpt]
              exact (Fintype.prod_sum fun (_ : Fin N) (a : α) =>
                (P j a).toReal * (P j' a).toReal / (uniformOfFintype α a).toReal).symm.trans (by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
          _ = (1 - k ^ 2 * η ^ 2 / (k - 1) ^ 2) ^ N := by
              rw [spikeDist_inner_uniform hcard hη0 hη1 j j',
                ite_eq_right_iff.mpr fun h => (hjj h).elim, ← hk_def]
          _ ≤ 1 := by
              have hnn : 0 ≤ 1 - k ^ 2 * η ^ 2 / (k - 1) ^ 2 := by
                rw [sub_nonneg, div_le_one (by positivity)]
                have : k * η < k - 1 := by rwa [lt_div_iff₀ hk0, mul_comm] at hη1
                nlinarith [mul_nonneg hk0.le hη0, hk1]
              have hdiv_nn : 0 ≤ k ^ 2 * η ^ 2 / (k - 1) ^ 2 := by positivity
              exact pow_le_one₀ hnn (by linarith)
    calc k⁻¹ * k⁻¹ * ∑ j : α, ∑ j' : α, ∑ x : Fin N → α,
            (U x).toReal * ((if occurrenceCount x j ≤ T then L j x else 0) *
              (if occurrenceCount x j' ≤ T then L j' x else 0))
        ≤ k⁻¹ * k⁻¹ * ∑ j : α, ∑ j' : α, (if j = j' then (1 + k * η) ^ T else 1) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => hpair j j') (by positivity)
      _ = k⁻¹ * (1 + k * η) ^ T + (k - 1) / k := by
          have hinner : ∀ j : α, ∑ j' : α, (if j = j' then (1 + k * η) ^ T else 1) =
              (k - 1) + (1 + k * η) ^ T := fun j => by
            have hpt : ∀ j' : α, (if j = j' then (1 + k * η) ^ T else 1) =
                1 + if j' = j then (1 + k * η) ^ T - 1 else 0 := fun j' => by
              by_cases hjj : j' = j
              · subst hjj; simp
              · simp [hjj, Ne.symm hjj]
            simp only [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, ← hk_def, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hk_def]
          field_simp [hk0.ne']; ring
      _ ≤ 1 + 1 / 100 := by
          have h1 : k⁻¹ * (1 + k * η) ^ T ≤ 1 / 100 := by
            rw [← div_eq_inv_mul, div_le_iff₀ hk0]; linarith
          have h2 : (k - 1) / k ≤ 1 := (div_le_one hk0).mpr (by linarith)
          linarith
  -- Combine `htail` and `hsec` via Cauchy–Schwarz to get `2 * dist U M ≤ 1 / 20 + 1 / 2 < 2 / 3`.
  have h2tv : 2 * dist U M ≤
      (1 - ∑ x : Fin N → α, (U x).toReal * Lbar x) +
      Real.sqrt (∑ x : Fin N → α, (U x).toReal * (Lbar x - 1) ^ 2) := by
    have h2eq : 2 * dist U M = ∑ x : Fin N → α, (U x).toReal * |Lfull x - 1| := by
      rw [dist_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [abs_sub_comm, show Lfull x - 1 = ((M x).toReal - (U x).toReal) / (U x).toReal by
        simp only [Lfull]; field_simp [(hU_pos x).ne'], abs_div, abs_of_pos (hU_pos x),
        mul_div_cancel₀ _ (hU_pos x).ne']
    rw [h2eq]
    have htri : ∑ x : Fin N → α, (U x).toReal * |Lfull x - 1| ≤
        (∑ x : Fin N → α, (U x).toReal * (Lfull x - Lbar x)) +
        (∑ x : Fin N → α, (U x).toReal * |Lbar x - 1|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hU_pos x).le
      have h1 : |Lfull x - 1| ≤ |Lfull x - Lbar x| + |Lbar x - 1| := abs_sub_le _ _ _
      rwa [abs_of_nonneg (sub_nonneg.mpr (hLbar_le x))] at h1
    have hpart1 : ∑ x : Fin N → α, (U x).toReal * (Lfull x - Lbar x) =
        1 - ∑ x : Fin N → α, (U x).toReal * Lbar x := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hfull_mean : ∑ x : Fin N → α, (U x).toReal * Lfull x = 1 := by
        have : ∀ x, (U x).toReal * Lfull x = (M x).toReal := fun x =>
          mul_div_cancel₀ _ (hU_pos x).ne'
        simp_rw [this]; exact sum_toReal M
      rw [hfull_mean]
    have hcs : ∑ x : Fin N → α, (U x).toReal * |Lbar x - 1| ≤
        Real.sqrt (∑ x : Fin N → α, (U x).toReal * (Lbar x - 1) ^ 2) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → α))
        (fun x => Real.sqrt (U x).toReal) (fun x => Real.sqrt (U x).toReal * |Lbar x - 1|)
      have hL : (∑ x : Fin N → α, Real.sqrt (U x).toReal *
          (Real.sqrt (U x).toReal * |Lbar x - 1|)) =
          ∑ x : Fin N → α, (U x).toReal * |Lbar x - 1| := by
        refine Finset.sum_congr rfl fun x _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (hU_pos x).le]
      have hR1 : ∑ x : Fin N → α, Real.sqrt (U x).toReal ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (hU_pos _).le]; exact sum_toReal U
      have hR2 : ∑ x : Fin N → α, (Real.sqrt (U x).toReal * |Lbar x - 1|) ^ 2 =
          ∑ x : Fin N → α, (U x).toReal * (Lbar x - 1) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => by
          rw [mul_pow, Real.sq_sqrt (hU_pos x).le, sq_abs]
      rw [hL, hR1, hR2, one_mul] at h1
      exact Real.le_sqrt_of_sq_le h1
    linarith
  have hsq_var : ∑ x : Fin N → α, (U x).toReal * (Lbar x - 1) ^ 2 ≤ 11 / 100 := by
    have hexp : ∑ x : Fin N → α, (U x).toReal * (Lbar x - 1) ^ 2 =
        (∑ x : Fin N → α, (U x).toReal * Lbar x ^ 2) -
          2 * (∑ x : Fin N → α, (U x).toReal * Lbar x) + 1 := by
      have hpt : ∀ x, (U x).toReal * (Lbar x - 1) ^ 2 =
          (U x).toReal * Lbar x ^ 2 - 2 * ((U x).toReal * Lbar x) + (U x).toReal := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal]
    linarith
  have hsqrt_le : Real.sqrt (∑ x : Fin N → α, (U x).toReal * (Lbar x - 1) ^ 2) ≤ 1 / 2 := by
    calc Real.sqrt (∑ x : Fin N → α, (U x).toReal * (Lbar x - 1) ^ 2)
        ≤ Real.sqrt (11 / 100 : ℝ) := Real.sqrt_le_sqrt hsq_var
      _ ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

/-- Elementary growth lemma: for every `a > 0` and `T : ℕ`, `(1 + a * (log k)^2)^T ≤ k / 100` for
sufficiently large `k`. -/
private lemma exists_pow_log_sq_le_div_hundred (a : ℝ) (ha : 0 < a) (T : ℕ) :
    ∃ K₀ : ℕ, 16 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      (1 + a * Real.log (k : ℝ) ^ 2) ^ T ≤ (k : ℝ) / 100 ∧
        4 * Real.log (k : ℝ) ^ 2 < (k : ℝ) := by
  -- Use `log k = (2 * (2 * T + 2)) * log (k ^ (1 / (4*T + 4))) ≤ (4*T + 4) * k ^ (1 / (4*T + 4))`.
  set m : ℕ := 4 * T + 4
  have hm_pos : 0 < m := by positivity
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  -- For `k ≥ 1`, `log k ≤ m * k ^ (1 / m)` via `log x ≤ x` applied to `x = k ^ (1 / m)`.
  have hlog_le : ∀ k : ℕ, 1 ≤ k → Real.log (k : ℝ) ≤ (m : ℝ) * (k : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by
    intro k hk
    have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hkr ((1 : ℝ) / (m : ℝ)))
    rw [Real.log_rpow hkr] at h1
    have h2 : (1 : ℝ) / (m : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / (m : ℝ)) := by linarith
    have := mul_le_mul_of_nonneg_left h2 hmr.le
    rw [← mul_assoc, mul_one_div_cancel hmr.ne', one_mul] at this
    exact this
  set B : ℝ := max (100 * (1 + a * (m : ℝ) ^ 2) ^ T) (4 * (m : ℝ) ^ 2 + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set K₀ : ℕ := max 16 (Nat.ceil (B ^ 2) + 1)
  refine ⟨K₀, le_max_left _ _, fun k hk => ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := by omega
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hkr1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hB_lt_sqrt : B < Real.sqrt (k : ℝ) := by
    have h1 : B ^ 2 < (k : ℝ) := by
      have hceil : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (B ^ 2) + 1 : ℕ) ≤ k := le_trans (le_max_right _ _) hk
      have hle' : (Nat.ceil (B ^ 2) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
      linarith
    calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_pos.le).symm
      _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hlog_sq : Real.log (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (k : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by
    have h1 := hlog_le k hk1
    have hnn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hkr1
    have hsq := sq_le_sq' (by linarith) h1
    calc Real.log (k : ℝ) ^ 2 ≤ ((m : ℝ) * (k : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ 2 := hsq
      _ = (m : ℝ) ^ 2 * ((k : ℝ) ^ ((1 : ℝ) / (m : ℝ))) ^ 2 := by rw [mul_pow]
      _ = (m : ℝ) ^ 2 * (k : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by
          rw [← Real.rpow_natCast ((k : ℝ) ^ _) 2, ← Real.rpow_mul hkr.le]; congr 2; push_cast; ring
  have hk_pow_ge1 : 1 ≤ (k : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := Real.one_le_rpow hkr1 (by positivity)
  constructor
  · have hbase : 1 + a * Real.log (k : ℝ) ^ 2 ≤
        (1 + a * (m : ℝ) ^ 2) * (k : ℝ) ^ ((2 : ℝ) / (m : ℝ)) := by
      have : a * Real.log (k : ℝ) ^ 2 ≤ a * ((m : ℝ) ^ 2 * (k : ℝ) ^ ((2 : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_sq ha.le
      nlinarith
    have hpow : (1 + a * Real.log (k : ℝ) ^ 2) ^ T ≤
        (1 + a * (m : ℝ) ^ 2) ^ T * Real.sqrt (k : ℝ) := by
      calc (1 + a * Real.log (k : ℝ) ^ 2) ^ T
          ≤ ((1 + a * (m : ℝ) ^ 2) * (k : ℝ) ^ ((2 : ℝ) / (m : ℝ))) ^ T :=
            pow_le_pow_left₀ (by positivity) hbase T
        _ = (1 + a * (m : ℝ) ^ 2) ^ T * ((k : ℝ) ^ ((2 : ℝ) / (m : ℝ))) ^ T := by rw [mul_pow]
        _ = (1 + a * (m : ℝ) ^ 2) ^ T * (k : ℝ) ^ ((2 * (T : ℝ)) / (m : ℝ)) := by
            rw [← Real.rpow_natCast ((k : ℝ) ^ _) T, ← Real.rpow_mul hkr.le]; congr 2; ring
        _ ≤ (1 + a * (m : ℝ) ^ 2) ^ T * (k : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hkr1 (by
              rw [div_le_div_iff₀ hmr (by norm_num : (0 : ℝ) < 2)]
              simp only [m]; push_cast; linarith)) (by positivity)
        _ = (1 + a * (m : ℝ) ^ 2) ^ T * Real.sqrt (k : ℝ) := by rw [Real.sqrt_eq_rpow]
    have h100 : 100 * (1 + a * (m : ℝ) ^ 2) ^ T ≤ Real.sqrt (k : ℝ) :=
      (le_max_left _ _).trans hB_lt_sqrt.le
    have hmul : 100 * ((1 + a * (m : ℝ) ^ 2) ^ T * Real.sqrt (k : ℝ)) ≤ (k : ℝ) := by
      calc 100 * ((1 + a * (m : ℝ) ^ 2) ^ T * Real.sqrt (k : ℝ))
          = (100 * (1 + a * (m : ℝ) ^ 2) ^ T) * Real.sqrt (k : ℝ) := by ring
        _ ≤ Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
            mul_le_mul_of_nonneg_right h100 (Real.sqrt_nonneg _)
        _ = (k : ℝ) := Real.mul_self_sqrt hkr.le
    linarith
  · have hpow_le : (k : ℝ) ^ ((2 : ℝ) / (m : ℝ)) ≤ Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      apply Real.rpow_le_rpow_of_exponent_le hkr1
      rw [div_le_div_iff₀ hmr (by norm_num : (0 : ℝ) < 2)]
      simp only [m]; push_cast; linarith
    have hB2 : 4 * (m : ℝ) ^ 2 < Real.sqrt (k : ℝ) := by
      have : 4 * (m : ℝ) ^ 2 + 1 ≤ B := le_max_right _ _
      linarith
    calc 4 * Real.log (k : ℝ) ^ 2
        ≤ 4 * ((m : ℝ) ^ 2 * (k : ℝ) ^ ((2 : ℝ) / (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_sq (by norm_num)
      _ ≤ (4 * (m : ℝ) ^ 2) * Real.sqrt (k : ℝ) := by
          rw [← mul_assoc]; gcongr
      _ < Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
          mul_lt_mul_of_pos_right hB2 (Real.sqrt_pos.mpr hkr)
      _ = (k : ℝ) := Real.mul_self_sqrt hkr.le

/-- **Disproof of Table 2's `p = ∞` Regime 2 sufficiency (`main.tex:551`)**: for ANY regime constant
`c_reg > 0` and ANY sample-complexity constant `C > 0`, there exist arbitrarily large domain sizes
`k` and `ε ∈ (c_reg * log k / k, 1)` such that NO classical `ℓ_∞` uniformity tester on `Fin k`
succeeds with `N ≤ C / ε` samples. -/
theorem disproof_classical_top_sufficiency_regime2 (c_reg C : ℝ) (hC : 0 < C) :
    ∀ K_min : ℕ, ∃ (k : ℕ) (_ : 2 ≤ k) (ε : ℝ),
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      K_min ≤ k ∧ c_reg * Real.log (k : ℝ) / (k : ℝ) < ε ∧ ε < 1 ∧
      ∀ (N : ℕ), (N : ℝ) ≤ C / ε →
        ∀ T : (Fin N → Fin k) → PMF Bool, ¬ IsLpUniformityTester T ⊤ ε := by
  intro K_min
  set T₀ : ℕ := Nat.ceil (60 * C) + 1
  obtain ⟨K₀, hK0_16, hK0⟩ := exists_pow_log_sq_le_div_hundred 2 (by norm_num) T₀
  set K_log : ℕ := Nat.ceil (Real.exp (max c_reg 1)) + 1
  set k : ℕ := max K_min (max K₀ K_log)
  have hkK0 : K₀ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk16 : 16 ≤ k := le_trans hK0_16 hkK0
  have hk2 : 2 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hkr : (0 : ℝ) < k := by positivity
  have hlog_gt : max c_reg 1 < Real.log (k : ℝ) := by
    have h1 : Real.exp (max c_reg 1) < (k : ℝ) := by
      have hceil : Real.exp (max c_reg 1) ≤ (Nat.ceil (Real.exp (max c_reg 1)) : ℝ) := Nat.le_ceil _
      have hle : K_log ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
      have hle' : (Nat.ceil (Real.exp (max c_reg 1)) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
      linarith
    exact (Real.lt_log_iff_exp_lt hkr).mpr h1
  set ε : ℝ := Real.log (k : ℝ) ^ 2 / (k : ℝ)
  have hlog_gt1 : 1 < Real.log (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlog_gt
  have hlog_gtc : c_reg < Real.log (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlog_gt
  have hbound := hK0 k hkK0
  refine ⟨k, hk2, ε, le_max_left _ _, ?_, ?_, ?_⟩
  · -- `c_reg * log k / k < (log k)^2 / k`
    rw [div_lt_div_iff_of_pos_right hkr]
    nlinarith
  · -- `ε < 1`
    rw [div_lt_one hkr]; nlinarith [hbound.2]
  · intro N hN T hT
    set η : ℝ := 2 * ε
    have hε_pos : 0 < ε := by simp only [ε]; positivity
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η < ((Fintype.card (Fin k) : ℝ) - 1) / (Fintype.card (Fin k) : ℝ) := by
      simp only [Fintype.card_fin]
      rw [lt_div_iff₀ hkr]
      have : η * (k : ℝ) = 2 * Real.log (k : ℝ) ^ 2 := by simp only [η, ε]; field_simp
      rw [this]; linarith [hbound.2, show (16 : ℝ) ≤ k by exact_mod_cast hk16]
    have hfar : ∀ j : Fin k, ε < lpDist ⊤ (spikeDist (by simpa using hk2) j hη0 hη1)
        (uniformOfFintype (Fin k)) := fun j => by
      have h1 := lpDist_top_spikeDist (by simpa using hk2) j hη0 hη1
      dsimp only at h1
      linarith [show ε < η by simp only [η]; linarith]
    have htv_ge := one_third_le_dist_of_isLpUniformityTester hT (uniformOfFintype (Fin k))
      (fun j => spikeDist (by simpa using hk2) j hη0 hη1) hfar
    have hmarkov : (N : ℝ) * ((Fintype.card (Fin k) : ℝ)⁻¹ + η) ≤ ((T₀ : ℝ) + 1) / 20 := by
      simp only [Fintype.card_fin]
      have hinv_le : (k : ℝ)⁻¹ ≤ ε := by
        rw [inv_le_iff_one_le_mul₀ hkr]
        have : ε * (k : ℝ) = Real.log (k : ℝ) ^ 2 := by simp only [ε]; field_simp
        rw [this]; nlinarith
      have h1 : (N : ℝ) * ((k : ℝ)⁻¹ + η) ≤ 3 * C := by
        calc (N : ℝ) * ((k : ℝ)⁻¹ + η)
            ≤ (C / ε) * (3 * ε) := by
              exact mul_le_mul hN (by simp only [η]; linarith) (by positivity) (by positivity)
          _ = 3 * C := by field_simp [hε_pos.ne']
      have hT0 : 60 * C ≤ (T₀ : ℝ) := by
        have : 60 * C ≤ (Nat.ceil (60 * C) : ℝ) := Nat.le_ceil _
        have : (Nat.ceil (60 * C) : ℝ) ≤ (T₀ : ℝ) := by
          simp only [T₀]; push_cast; linarith
        linarith
      linarith
    have hdiag : (1 + (Fintype.card (Fin k) : ℝ) * η) ^ T₀ ≤ (Fintype.card (Fin k) : ℝ) / 100 := by
      simp only [Fintype.card_fin]
      have hkη : (k : ℝ) * η = 2 * Real.log (k : ℝ) ^ 2 := by simp only [η, ε]; field_simp
      rw [hkη]; exact hbound.1
    have htv_lt := dist_spikeMixture_lt_one_third (by simpa using hk2) N T₀ hη0 hη1 hmarkov hdiag
    dsimp only at htv_lt
    linarith

/-- **Disproof of Table 2's `p = ∞` Regime 1 sufficiency (`main.tex:549`)**: for ANY regime constant
`c_reg > 0` and ANY sample-complexity constant `C > 0`, there exist arbitrarily large domain sizes
`k` and `ε = c_reg * log k / k ∈ (0, 1)` (satisfying `ε ≤ c_reg * log k / k`) such that NO
classical `ℓ_∞` uniformity tester on `Fin k` succeeds with `N ≤ C * log k / (k * ε²)` samples. -/
theorem disproof_classical_top_sufficiency_regime1 (c_reg C : ℝ) (hc : 0 < c_reg) (hC : 0 < C) :
    ∀ K_min : ℕ, ∃ (k : ℕ) (_ : 2 ≤ k) (ε : ℝ),
      have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
      K_min ≤ k ∧ 0 < ε ∧ ε < 1 ∧ ε ≤ c_reg * Real.log (k : ℝ) / (k : ℝ) ∧
      ∀ (N : ℕ), (N : ℝ) ≤ C * Real.log (k : ℝ) / ((k : ℝ) * ε ^ 2) →
        ∀ T : (Fin N → Fin k) → PMF Bool, ¬ IsLpUniformityTester T ⊤ ε := by
  intro K_min
  set T₀ : ℕ := Nat.ceil (60 * C / c_reg) + 1
  obtain ⟨K₀, hK0_16, hK0⟩ := exists_pow_log_sq_le_div_hundred (2 * c_reg) (by positivity) T₀
  set K_log : ℕ := Nat.ceil (Real.exp (max (1 / c_reg) (4 * c_reg + 1))) + 1
  set k : ℕ := max K_min (max K₀ K_log)
  have hkK0 : K₀ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk16 : 16 ≤ k := le_trans hK0_16 hkK0
  have hk2 : 2 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hkr : (0 : ℝ) < k := by positivity
  have hlog_gt : max (1 / c_reg) (4 * c_reg + 1) < Real.log (k : ℝ) := by
    have h1 : Real.exp (max (1 / c_reg) (4 * c_reg + 1)) < (k : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (max (1 / c_reg) (4 * c_reg + 1)))
      have hle : K_log ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
      have hle' : (Nat.ceil (Real.exp (max (1 / c_reg) (4 * c_reg + 1))) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast hle
      linarith
    exact (Real.lt_log_iff_exp_lt hkr).mpr h1
  have hlog_pos : 1 < Real.log (k : ℝ) := by
    have : 4 * c_reg + 1 ≤ max (1 / c_reg) (4 * c_reg + 1) := le_max_right _ _
    linarith
  have hbound := hK0 k hkK0
  set ε : ℝ := c_reg * Real.log (k : ℝ) / (k : ℝ)
  have hε_pos : 0 < ε := by positivity
  have h4c_lt : 4 * c_reg * Real.log (k : ℝ) < (k : ℝ) := by
    have h1 : 4 * c_reg < Real.log (k : ℝ) := by
      have : 4 * c_reg + 1 ≤ max (1 / c_reg) (4 * c_reg + 1) := le_max_right _ _
      linarith
    have h2 : 4 * c_reg * Real.log (k : ℝ) < Real.log (k : ℝ) ^ 2 := by nlinarith
    linarith [hbound.2]
  refine ⟨k, hk2, ε, le_max_left _ _, hε_pos, ?_, le_rfl, ?_⟩
  · rw [div_lt_one hkr]; linarith
  · intro N hN T hT
    set η : ℝ := 2 * ε
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η < ((Fintype.card (Fin k) : ℝ) - 1) / (Fintype.card (Fin k) : ℝ) := by
      simp only [Fintype.card_fin]
      rw [lt_div_iff₀ hkr]
      have : η * (k : ℝ) = 2 * c_reg * Real.log (k : ℝ) := by simp only [η, ε]; field_simp
      rw [this]; linarith [show (16 : ℝ) ≤ k by exact_mod_cast hk16]
    have hfar : ∀ j : Fin k, ε < lpDist ⊤ (spikeDist (by simpa using hk2) j hη0 hη1)
        (uniformOfFintype (Fin k)) := fun j => by
      have h1 := lpDist_top_spikeDist (by simpa using hk2) j hη0 hη1
      dsimp only at h1
      linarith [show ε < η by simp only [η]; linarith]
    have htv_ge := one_third_le_dist_of_isLpUniformityTester hT (uniformOfFintype (Fin k))
      (fun j => spikeDist (by simpa using hk2) j hη0 hη1) hfar
    have hmarkov : (N : ℝ) * ((Fintype.card (Fin k) : ℝ)⁻¹ + η) ≤ ((T₀ : ℝ) + 1) / 20 := by
      simp only [Fintype.card_fin]
      have hinv_le : (k : ℝ)⁻¹ ≤ ε := by
        rw [inv_le_iff_one_le_mul₀ hkr]
        have : ε * (k : ℝ) = c_reg * Real.log (k : ℝ) := by simp only [ε]; field_simp
        rw [this]
        have h1 : 1 / c_reg < Real.log (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hlog_gt
        have := (div_lt_iff₀ hc).mp h1; linarith
      have hN_simp : C * Real.log (k : ℝ) / ((k : ℝ) * ε ^ 2) * (3 * ε) = 3 * C / c_reg := by
        simp only [ε]; field_simp [hc.ne', hkr.ne', (by linarith : Real.log (k : ℝ) ≠ 0)]
      have h1 : (N : ℝ) * ((k : ℝ)⁻¹ + η) ≤ 3 * C / c_reg := by
        calc (N : ℝ) * ((k : ℝ)⁻¹ + η)
            ≤ (C * Real.log (k : ℝ) / ((k : ℝ) * ε ^ 2)) * (3 * ε) :=
              mul_le_mul hN (by simp only [η]; linarith) (by positivity) (by positivity)
          _ = 3 * C / c_reg := hN_simp
      have hT0 : 60 * C / c_reg ≤ (T₀ : ℝ) := by
        have := Nat.le_ceil (60 * C / c_reg)
        have : (Nat.ceil (60 * C / c_reg) : ℝ) ≤ (T₀ : ℝ) := by
          simp only [T₀]; push_cast; linarith
        linarith
      have h20 : 60 * C / c_reg = 20 * (3 * C / c_reg) := by ring
      linarith
    have hdiag : (1 + (Fintype.card (Fin k) : ℝ) * η) ^ T₀ ≤ (Fintype.card (Fin k) : ℝ) / 100 := by
      simp only [Fintype.card_fin]
      have hkη : (k : ℝ) * η = 2 * c_reg * Real.log (k : ℝ) := by simp only [η, ε]; field_simp
      rw [hkη]
      calc (1 + 2 * c_reg * Real.log (k : ℝ)) ^ T₀
          ≤ (1 + 2 * c_reg * Real.log (k : ℝ) ^ 2) ^ T₀ := by
            gcongr; nlinarith
        _ ≤ (k : ℝ) / 100 := hbound.1
    have htv_lt := dist_spikeMixture_lt_one_third (by simpa using hk2) N T₀ hη0 hη1 hmarkov hdiag
    dsimp only at htv_lt
    linarith

/-- **Disproof of Table 1's `p = ∞` Regime 2 sufficiency (`main.tex:283`)**: for ANY regime constant
`c_reg > 0` and ANY query-complexity constant `C > 0`, there exist arbitrarily large qubit counts
`n` and `ε ∈ (c_reg * n / 4ⁿ, 1)` such that NO adaptive quantum Pauli white-noise tester succeeds
with `M ≤ C / ε` queries. -/
theorem disproof_pauli_top_sufficiency_regime2 (c_reg C : ℝ) (hc : 0 < c_reg) (hC : 0 < C) :
    ∀ n_min : ℕ, ∃ (n : ℕ) (ε : ℝ),
      n_min ≤ n ∧ c_reg * (n : ℝ) / (4 : ℝ) ^ n < ε ∧ ε < 1 ∧
      ∀ (M : ℕ), (M : ℝ) ≤ C / ε →
        ∀ alg : AdaptiveQuantumAlgorithm n M Bool, ¬ IsPauliWhiteNoiseTester alg ⊤ ε := by
  intro n_min
  set T₀ : ℕ := Nat.ceil (60 * C) + 1
  obtain ⟨K₀, hK0_16, hK0⟩ := exists_pow_log_sq_le_div_hundred 2 (by norm_num) T₀
  set K_log : ℕ := Nat.ceil (Real.exp (max c_reg 1)) + 1
  set n : ℕ := max n_min (max K₀ K_log)
  have h4n_ge : n ≤ 4 ^ n := by
    have hgen : ∀ m : ℕ, m ≤ 4 ^ m := fun m => by
      induction m with
      | zero => omega
      | succ m ih =>
        have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
        omega
    exact hgen n
  have hkK0 : K₀ ≤ 4 ^ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h4n_ge
  have hk16 : 16 ≤ 4 ^ n := le_trans hK0_16 hkK0
  have hk2 : 2 ≤ Fintype.card (Fin n → Fin 4) := by
    simp only [Fintype.card_fun, Fintype.card_fin]; omega
  have hcard_eq : (Fintype.card (Fin n → Fin 4) : ℝ) = (4 : ℝ) ^ n := by simp [Fintype.card_fin]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hlog_gt : max c_reg 1 < Real.log ((4 : ℝ) ^ n) := by
    have h1 : Real.exp (max c_reg 1) < ((4 ^ n : ℕ) : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (max c_reg 1))
      have hle : K_log ≤ 4 ^ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h4n_ge
      have hle' : (Nat.ceil (Real.exp (max c_reg 1)) : ℝ) + 1 ≤ ((4 ^ n : ℕ) : ℝ) := by
        exact_mod_cast hle
      linarith
    rw [Nat.cast_pow, Nat.cast_ofNat] at h1
    exact (Real.lt_log_iff_exp_lt h4pos).mpr h1
  have hlog_ge_n : (n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := by
    rw [Real.log_pow]
    nlinarith [one_le_log_four, Nat.cast_nonneg (α := ℝ) n]
  set ε : ℝ := Real.log ((4 : ℝ) ^ n) ^ 2 / (4 : ℝ) ^ n
  have hbound := hK0 (4 ^ n) hkK0
  rw [Nat.cast_pow, Nat.cast_ofNat] at hbound
  refine ⟨n, ε, le_max_left _ _, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff_of_pos_right h4pos]
    have h1 : c_reg < Real.log ((4 : ℝ) ^ n) := lt_of_le_of_lt (le_max_left _ _) hlog_gt
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [div_lt_one h4pos]; linarith [hbound.2]
  · intro M hM alg hT
    obtain ⟨T, hCT⟩ := (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester ⊤ ε).mp ⟨alg, hT⟩
    set η : ℝ := 2 * ε
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η < ((Fintype.card (Fin n → Fin 4) : ℝ) - 1) / (Fintype.card (Fin n →
      Fin 4) : ℝ) := by
      rw [hcard_eq, lt_div_iff₀ h4pos]
      have : η * (4 : ℝ) ^ n = 2 * Real.log ((4 : ℝ) ^ n) ^ 2 := by simp only [η, ε]; field_simp
      rw [this]; linarith [hbound.2, show (16 : ℝ) ≤ (4 : ℝ) ^ n by exact_mod_cast hk16]
    have hlog1 : 1 < Real.log ((4 : ℝ) ^ n) := lt_of_le_of_lt (le_max_right _ _) hlog_gt
    have hε_pos : 0 < ε := by simp only [ε]; positivity
    have hfar : ∀ j : Fin n → Fin 4, ε < lpDist ⊤ (spikeDist hk2 j hη0 hη1)
        (uniformOfFintype (Fin n → Fin 4)) := fun j => by
      have h1 := lpDist_top_spikeDist hk2 j hη0 hη1
      dsimp only at h1
      linarith [show ε < η by simp only [η]; linarith]
    have htv_ge := one_third_le_dist_of_isLpUniformityTester hCT (uniformOfFintype (Fin n → Fin 4))
      (fun j => spikeDist hk2 j hη0 hη1) hfar
    have hmarkov : (M : ℝ) * ((Fintype.card (Fin n → Fin 4) : ℝ)⁻¹ + η) ≤ ((T₀ : ℝ) + 1) / 20 := by
      rw [hcard_eq]
      have hinv_le : ((4 : ℝ) ^ n)⁻¹ ≤ ε := by
        rw [inv_le_iff_one_le_mul₀ h4pos]
        have : ε * (4 : ℝ) ^ n = Real.log ((4 : ℝ) ^ n) ^ 2 := by simp only [ε]; field_simp
        rw [this]; nlinarith
      have h1 : (M : ℝ) * (((4 : ℝ) ^ n)⁻¹ + η) ≤ 3 * C := by
        calc (M : ℝ) * (((4 : ℝ) ^ n)⁻¹ + η)
            ≤ (C / ε) * (3 * ε) :=
              mul_le_mul hM (by simp only [η]; linarith) (by positivity) (by positivity)
          _ = 3 * C := by field_simp [hε_pos.ne']
      have hT0 : 60 * C ≤ (T₀ : ℝ) := by
        have := Nat.le_ceil (60 * C)
        have : (Nat.ceil (60 * C) : ℝ) ≤ (T₀ : ℝ) := by simp only [T₀]; push_cast; linarith
        linarith
      linarith
    have hdiag : (1 + (Fintype.card (Fin n → Fin 4) : ℝ) * η) ^ T₀ ≤
        (Fintype.card (Fin n → Fin 4) : ℝ) / 100 := by
      rw [hcard_eq]
      have : (4 : ℝ) ^ n * η = 2 * Real.log ((4 : ℝ) ^ n) ^ 2 := by simp only [η, ε]; field_simp
      rw [this]; exact hbound.1
    have htv_lt := dist_spikeMixture_lt_one_third hk2 M T₀ hη0 hη1 hmarkov hdiag
    dsimp only at htv_lt
    linarith

/-- **Disproof of Table 1's `p = ∞` Regime 1 sufficiency (`main.tex:281`)**: for ANY regime constant
`c_reg > 0` and ANY query-complexity constant `C > 0`, there exist arbitrarily large qubit counts
`n` and `ε = c_reg * n / 4ⁿ ∈ (0, 1)` such that NO adaptive quantum Pauli white-noise tester
succeeds with `M ≤ C * n / (4ⁿ * ε²)` queries. -/
theorem disproof_pauli_top_sufficiency_regime1 (c_reg C : ℝ) (hc : 0 < c_reg) (hC : 0 < C) :
    ∀ n_min : ℕ, ∃ (n : ℕ) (ε : ℝ),
      n_min ≤ n ∧ 0 < ε ∧ ε < 1 ∧ ε ≤ c_reg * (n : ℝ) / (4 : ℝ) ^ n ∧
      ∀ (M : ℕ), (M : ℝ) ≤ C * (n : ℝ) / ((4 : ℝ) ^ n * ε ^ 2) →
        ∀ alg : AdaptiveQuantumAlgorithm n M Bool, ¬ IsPauliWhiteNoiseTester alg ⊤ ε := by
  intro n_min
  set T₀ : ℕ := Nat.ceil (60 * C / c_reg) + 1
  obtain ⟨K₀, hK0_16, hK0⟩ := exists_pow_log_sq_le_div_hundred (2 * c_reg) (by positivity) T₀
  set N_lo : ℕ := max n_min (max K₀ (Nat.ceil (max (1 / c_reg) (4 * c_reg + 1)) + 2))
  set n : ℕ := max N_lo 2
  have h4n_ge : n ≤ 4 ^ n := by
    have hgen : ∀ m : ℕ, m ≤ 4 ^ m := fun m => by
      induction m with
      | zero => omega
      | succ m ih =>
        have : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
        have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega)
        omega
    exact hgen n
  have hkK0 : K₀ ≤ 4 ^ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) h4n_ge
  have hk16 : 16 ≤ 4 ^ n := le_trans hK0_16 hkK0
  have hk2 : 2 ≤ Fintype.card (Fin n → Fin 4) := by
    simp only [Fintype.card_fun, Fintype.card_fin]; omega
  have hcard_eq : (Fintype.card (Fin n → Fin 4) : ℝ) = (4 : ℝ) ^ n := by simp [Fintype.card_fin]
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hn_gt : max (1 / c_reg) (4 * c_reg + 1) < (n : ℝ) := by
    have hceil := Nat.le_ceil (max (1 / c_reg) (4 * c_reg + 1))
    have hle : Nat.ceil (max (1 / c_reg) (4 * c_reg + 1)) + 2 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hle' : (Nat.ceil (max (1 / c_reg) (4 * c_reg + 1)) : ℝ) + 2 ≤ (n : ℝ) := by
      exact_mod_cast hle
    linarith
  have hn_pos : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast le_max_right N_lo 2
    linarith
  have hlog_ge_n : (n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := by
    rw [Real.log_pow]
    nlinarith [one_le_log_four]
  have hbound := hK0 (4 ^ n) hkK0
  rw [Nat.cast_pow, Nat.cast_ofNat] at hbound
  set ε : ℝ := c_reg * (n : ℝ) / (4 : ℝ) ^ n
  have hε_pos : 0 < ε := by positivity
  have h4cn_lt : 4 * c_reg * (n : ℝ) < (4 : ℝ) ^ n := by
    have h1 : 4 * c_reg < (n : ℝ) :=
      lt_of_le_of_lt (by linarith [le_max_right (1 / c_reg) (4 * c_reg + 1)]) hn_gt
    have h2 : 4 * c_reg * (n : ℝ) < (n : ℝ) ^ 2 := by nlinarith
    have h3 : (n : ℝ) ^ 2 ≤ Real.log ((4 : ℝ) ^ n) ^ 2 := by nlinarith
    linarith [hbound.2]
  refine ⟨n, ε, le_trans (le_max_left _ _) (le_max_left _ _), hε_pos, ?_, le_rfl, ?_⟩
  · rw [div_lt_one h4pos]; linarith
  · intro M hM alg hT
    obtain ⟨T, hCT⟩ := (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester ⊤ ε).mp ⟨alg, hT⟩
    set η : ℝ := 2 * ε
    have hη0 : 0 ≤ η := by positivity
    have hη1 : η < ((Fintype.card (Fin n → Fin 4) : ℝ) - 1) / (Fintype.card (Fin n →
      Fin 4) : ℝ) := by
      rw [hcard_eq, lt_div_iff₀ h4pos]
      have : η * (4 : ℝ) ^ n = 2 * c_reg * (n : ℝ) := by simp only [η, ε]; field_simp
      rw [this]; linarith [show (16 : ℝ) ≤ (4 : ℝ) ^ n by exact_mod_cast hk16]
    have hfar : ∀ j : Fin n → Fin 4, ε < lpDist ⊤ (spikeDist hk2 j hη0 hη1)
        (uniformOfFintype (Fin n → Fin 4)) := fun j => by
      have h1 := lpDist_top_spikeDist hk2 j hη0 hη1
      dsimp only at h1
      linarith [show ε < η by simp only [η]; linarith]
    have htv_ge := one_third_le_dist_of_isLpUniformityTester hCT (uniformOfFintype (Fin n → Fin 4))
      (fun j => spikeDist hk2 j hη0 hη1) hfar
    have hmarkov : (M : ℝ) * ((Fintype.card (Fin n → Fin 4) : ℝ)⁻¹ + η) ≤ ((T₀ : ℝ) + 1) / 20 := by
      rw [hcard_eq]
      have hinv_le : ((4 : ℝ) ^ n)⁻¹ ≤ ε := by
        rw [inv_le_iff_one_le_mul₀ h4pos]
        have : ε * (4 : ℝ) ^ n = c_reg * (n : ℝ) := by simp only [ε]; field_simp
        rw [this]
        have h1 : 1 / c_reg < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_gt
        have := (div_lt_iff₀ hc).mp h1; linarith
      have hM_simp : C * (n : ℝ) / ((4 : ℝ) ^ n * ε ^ 2) * (3 * ε) = 3 * C / c_reg := by
        simp only [ε]; field_simp [hc.ne', h4pos.ne', (by linarith : (n : ℝ) ≠ 0)]
      have h1 : (M : ℝ) * (((4 : ℝ) ^ n)⁻¹ + η) ≤ 3 * C / c_reg := by
        calc (M : ℝ) * (((4 : ℝ) ^ n)⁻¹ + η)
            ≤ (C * (n : ℝ) / ((4 : ℝ) ^ n * ε ^ 2)) * (3 * ε) :=
              mul_le_mul hM (by simp only [η]; linarith) (by positivity) (by positivity)
          _ = 3 * C / c_reg := hM_simp
      have hT0 : 60 * C / c_reg ≤ (T₀ : ℝ) := by
        have := Nat.le_ceil (60 * C / c_reg)
        have : (Nat.ceil (60 * C / c_reg) : ℝ) ≤ (T₀ : ℝ) := by simp only [T₀]; push_cast; linarith
        linarith
      have h20 : 60 * C / c_reg = 20 * (3 * C / c_reg) := by ring
      linarith
    have hdiag : (1 + (Fintype.card (Fin n → Fin 4) : ℝ) * η) ^ T₀ ≤
        (Fintype.card (Fin n → Fin 4) : ℝ) / 100 := by
      rw [hcard_eq]
      have : (4 : ℝ) ^ n * η = 2 * c_reg * (n : ℝ) := by simp only [η, ε]; field_simp
      rw [this]
      calc (1 + 2 * c_reg * (n : ℝ)) ^ T₀
          ≤ (1 + 2 * c_reg * Real.log ((4 : ℝ) ^ n) ^ 2) ^ T₀ := by
            gcongr; nlinarith
        _ ≤ (4 : ℝ) ^ n / 100 := hbound.1
    have htv_lt := dist_spikeMixture_lt_one_third hk2 M T₀ hη0 hη1 hmarkov hdiag
    dsimp only at htv_lt
    linarith

/-! ### Part 5: Lemma 5 (Table 2, Classical Uniformity Testing) and Corollary 2 (Table 1) -/

/-- **Lemma 5 (`2 ≤ p ≤ ∞`, Table 2 rows 3–5 with repaired `1/√k` boundary, `main.tex:543-547`)**:
- Sufficient: `O(1 / (√k ε²))` for `ε ≤ 1/√k` and `O(1 / ε)` for `ε > 1/√k`;
- Necessary: `Ω(log k / (k ε²))` (when `k ≥ 9`) and `Ω(1 / ε)` (for all `ε ∈ (0, 1/4]`). -/
theorem lemma_uniformity_testing_classical_gt_two {α : Type*} [Fintype α]
    (hcard : 9 ≤ Fintype.card α) {p : ℝ≥0∞} (hp : (2 : ℝ≥0∞) ≤ p) :
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    -- Upper bound (Regimes 1–2: `ε ≤ 1 / √k`)
    (∀ {ε : ℝ}, 0 < ε → ε ≤ (Real.sqrt (Fintype.card α))⁻¹ →
      ∀ {N : ℕ}, 2 ≤ N → 200 / (Real.sqrt (Fintype.card α) * ε ^ 2) + 1 ≤ N →
        ∃ T : (Fin N → α) → PMF Bool, IsLpUniformityTester T p ε) ∧
    -- Upper bound (Regime 3, repaired boundary: `ε > 1 / √k`)
    (∀ {ε : ℝ}, (Real.sqrt (Fintype.card α))⁻¹ < ε →
      ∀ {N : ℕ}, 2 ≤ N → 200 / ε + 1 ≤ N →
        ∃ T : (Fin N → α) → PMF Bool, IsLpUniformityTester T p ε) ∧
    -- Necessary lower bounds (`Ω(log k / (k ε²))` and `Ω(1 / ε)`)
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
      ∀ {N : ℕ} {T : (Fin N → α) → PMF Bool}, IsLpUniformityTester T p ε →
        Real.log (Fintype.card α) / (16 * (Fintype.card α : ℝ) * ε ^ 2) ≤ N ∧
        1 / (6 * ε) ≤ N) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hsqk_pos : 0 < Real.sqrt (Fintype.card α) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε0 hε_le N hN2 hN_bound
    have hN_a : 200 / (Real.sqrt (Fintype.card α) * ε ^ 2) ≤ (N : ℝ) - 1 := by linarith
    have hN_b : 200 / ε ≤ (N : ℝ) - 1 := by
      have h1 : Real.sqrt (Fintype.card α) * ε ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hε_le hsqk_pos.le
        rwa [mul_inv_cancel₀ hsqk_pos.ne'] at this
      have h2 : 200 / ε ≤ 200 / (Real.sqrt (Fintype.card α) * ε ^ 2) := by
        rw [div_le_div_iff₀ hε0 (by positivity)]; nlinarith
      exact h2.trans hN_a
    have ht2 := isLpUniformityTester_l2CollisionTester (α := α) hε0 hN2 hN_a hN_b
    refine ⟨l2CollisionTester N ε, ?_⟩
    rw [isLpUniformityTester_iff] at ht2 ⊢
    exact ⟨ht2.1, fun P hP => ht2.2 P (lt_of_lt_of_le hP
      (lpDist_anti (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp P _))⟩
  · intro ε hε_gt N hN2 hN_bound
    have hε0 : 0 < ε := lt_trans (inv_pos.mpr hsqk_pos) hε_gt
    have hN_b : 200 / ε ≤ (N : ℝ) - 1 := by linarith
    have hN_a : 200 / (Real.sqrt (Fintype.card α) * ε ^ 2) ≤ (N : ℝ) - 1 := by
      have h1 : 1 < Real.sqrt (Fintype.card α) * ε := by
        have := mul_lt_mul_of_pos_left hε_gt hsqk_pos
        rwa [mul_inv_cancel₀ hsqk_pos.ne'] at this
      have h2 : 200 / (Real.sqrt (Fintype.card α) * ε ^ 2) ≤ 200 / ε := by
        rw [div_le_div_iff₀ (by positivity) hε0]; nlinarith
      exact h2.trans hN_b
    have ht2 := isLpUniformityTester_l2CollisionTester (α := α) hε0 hN2 hN_a hN_b
    refine ⟨l2CollisionTester N ε, ?_⟩
    rw [isLpUniformityTester_iff] at ht2 ⊢
    exact ⟨ht2.1, fun P hP => ht2.2 P (lt_of_lt_of_le hP
      (lpDist_anti (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp P _))⟩
  · intro ε hε0 hε_hi N T hT
    exact ⟨uniformity_lower_bound_log_div_k_eps_sq hcard (le_trans (by norm_num) hp) hε0 hε_hi hT,
      uniformity_lower_bound_inv_eps (by omega) (le_trans (by norm_num) hp) hε0 hε_hi hT⟩

/-- **Corollary 2 (`2 ≤ p ≤ ∞`, Table 1 rows 3–5, `main.tex:275-279`)**:
Query complexity bounds for testing whether an `n`-qubit Pauli channel (`n ≥ 2`) is white noise
in `ℓ_p` distance for `2 ≤ p ≤ ∞` (see `corollary_testing_white_noise_top_repaired` for the sharp
repaired `p = ∞` sufficiency via `maxFreqTester`). -/
theorem corollary_testing_white_noise_gt_two {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : (2 : ℝ≥0∞) ≤ p) :
    (∀ {ε : ℝ}, 0 < ε → ε ≤ ((2 : ℝ) ^ n)⁻¹ →
      ∀ {M : ℕ}, 2 ≤ M → 200 / ((2 : ℝ) ^ n * ε ^ 2) + 1 ≤ M →
        ∃ alg : AdaptiveQuantumAlgorithm n M Bool, IsPauliWhiteNoiseTester alg p ε) ∧
    (∀ {ε : ℝ}, ((2 : ℝ) ^ n)⁻¹ < ε →
      ∀ {M : ℕ}, 2 ≤ M → 200 / ε + 1 ≤ M →
        ∃ alg : AdaptiveQuantumAlgorithm n M Bool, IsPauliWhiteNoiseTester alg p ε) ∧
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 4 →
      ∀ {M : ℕ} {alg : AdaptiveQuantumAlgorithm n M Bool}, IsPauliWhiteNoiseTester alg p ε →
        (n : ℝ) / (16 * (4 : ℝ) ^ n * ε ^ 2) ≤ M ∧ 1 / (6 * ε) ≤ M) := by
  have hcard9 : 9 ≤ Fintype.card (Fin n → Fin 4) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h4 : 4 ^ 2 ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hcard4 : (Fintype.card (Fin n → Fin 4) : ℝ) = (4 : ℝ) ^ n := by simp [Fintype.card_fin]
  have hsq : Real.sqrt (Fintype.card (Fin n → Fin 4)) = (2 : ℝ) ^ n := by
    rw [hcard4, show (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hcl := lemma_uniformity_testing_classical_gt_two (α := Fin n → Fin 4) hcard9 hp
  rw [hsq, hcard4] at hcl
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε0 hε_le M hM2 hM
    exact (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester p ε).mpr
      (hcl.1 hε0 hε_le hM2 hM)
  · intro ε hε_gt M hM2 hM
    exact (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester p ε).mpr
      (hcl.2.1 hε_gt hM2 hM)
  · intro ε hε0 hε_hi M alg hT
    obtain ⟨T, hCT⟩ :=
      (exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester p ε).mp ⟨alg, hT⟩
    obtain ⟨h1, h2⟩ := hcl.2.2 hε0 hε_hi hCT
    refine ⟨le_trans ?_ h1, h2⟩
    have hlog_ge : (n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := by
      rw [Real.log_pow]
      nlinarith [one_le_log_four, Nat.cast_nonneg (α := ℝ) n]
    gcongr

/-- **Sharp repaired `p = ∞` sufficiency for Pauli white-noise testing** (`main.tex:281-283`):
combining `maxFreqTester` with `l2CollisionTester`, for `n ≥ 1`:
- `O(n / (4ⁿ ε²))` queries suffice when `ε ≤ 4 / 4ⁿ`;
- `O(n / ε)` queries suffice when `ε > 4 / 4ⁿ`;
- `O(1 / ε)` queries suffice when `ε > 1 / 2ⁿ`. -/
theorem corollary_testing_white_noise_top_repaired {n : ℕ} (hn : 1 ≤ n) :
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 4 / (4 : ℝ) ^ n →
      ∀ {M : ℕ}, 48 * Real.log (6 * (4 : ℝ) ^ n) / ((4 : ℝ) ^ n * ε ^ 2) ≤ M →
        ∃ alg : AdaptiveQuantumAlgorithm n M Bool, IsPauliWhiteNoiseTester alg ⊤ ε) ∧
    (∀ {ε : ℝ}, 4 / (4 : ℝ) ^ n < ε →
      ∀ {M : ℕ}, 24 * Real.log (6 * (4 : ℝ) ^ n) / ε ≤ M →
        ∃ alg : AdaptiveQuantumAlgorithm n M Bool, IsPauliWhiteNoiseTester alg ⊤ ε) := by
  have hcard2 : 2 ≤ Fintype.card (Fin n → Fin 4) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have h4 : 4 ^ 1 ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  have hcard4 : (Fintype.card (Fin n → Fin 4) : ℝ) = (4 : ℝ) ^ n := by simp [Fintype.card_fin]
  refine ⟨fun {ε} hε0 hε_le M hM => ?_, fun {ε} hε_gt M hM => ?_⟩
  · rw [exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester]
    refine ⟨maxFreqTester M ε, ?_⟩
    exact isLpUniformityTester_maxFreqTester_top hcard2 hε0
      (.inl ⟨by rwa [hcard4], by rwa [hcard4]⟩)
  · rw [exists_pauliWhiteNoiseTester_iff_exists_lpUniformityTester]
    refine ⟨maxFreqTester M ε, ?_⟩
    have hε0 : 0 < ε := lt_trans (by positivity) hε_gt
    exact isLpUniformityTester_maxFreqTester_top hcard2 hε0
      (.inr ⟨by rwa [hcard4], by rwa [hcard4]⟩)

end

end Papers.arxiv_2403_09033
