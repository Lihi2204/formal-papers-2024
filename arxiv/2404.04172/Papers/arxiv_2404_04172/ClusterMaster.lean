module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.ClusterBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Cluster-Expansion Series Closure and Master High-Temperature Bound

This module establishes the elementary series prefactors `seriesUpperBound` and `clusteringConst`,
the exact-factorial connecting-chain sum bound `sum_connectedTuples_prod_norm_le`, and the master
parameterized high-temperature clustering inequality `clustering_master_of_params`, using only
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».seriesUpperBound`, `clusteringConst`: explicit $\mathcal{O}(1)$
  series prefactors for power-law clustering.
- `Papers.«arxiv-2404.04172».sum_connectedTuples_prod_norm_le`: ordered connected-tuple norm bound
  via explicit chain injections canceling $s'!$ exactly (`Eq. rhocl1wclsr`, `Eq. wclr` in SM
  Section `sec3`).
- `Papers.«arxiv-2404.04172».clustering_master_of_params`: parameterized cluster-expansion bound
  valid for any `η > 0` satisfying `q < 1` and `r < 1`.

## Source correspondence

`Thermal_area_main.tex` (`v3`, SM Section `sec3`):
- Elementary series closure (end of SM Section `sec3`): `seriesUpperBound`, `clusteringConst`.
- Connecting-chain and BFS layered remainder factorization (`Eq. rhocl1wclsr`, `Eq. wclr`):
  `sum_connectedTuples_prod_norm_le`, `clustering_master_of_params`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix TauCeti.QuantumSpin
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Analytic Series Bounds and Master High-Temperature Clustering -/

section MasterClustering

/-- Elementary upper bound for `∑' m : ℕ, (m + 1) * (m + 1) ^ α * r ^ (m + 1)` for
`0 ≤ r < 1` and `0 ≤ α`. -/
def seriesUpperBound (α r : ℝ) : ℝ :=
  ((Nat.ceil (1 + α)).factorial : ℝ) / ((1 - r) / 2) ^ (Nat.ceil (1 + α)) * (2 * r / (1 - r))

theorem seriesUpperBound_def (α r : ℝ) :
    seriesUpperBound α r =
      ((Nat.ceil (1 + α)).factorial : ℝ) / ((1 - r) / 2) ^ (Nat.ceil (1 + α)) *
        (2 * r / (1 - r)) := by rfl

theorem seriesUpperBound_nonneg {α r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    0 ≤ seriesUpperBound α r := by
  have : 0 < 1 - r := sub_pos.mpr hr₁
  rw [seriesUpperBound_def]
  positivity

/-- Monotonicity of `seriesUpperBound` in the decay base `r` on `[0, 1)`. -/
theorem seriesUpperBound_mono_right {α r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : r₂ < 1) :
    seriesUpperBound α r₁ ≤ seriesUpperBound α r₂ := by
  have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr (hr₁₂.trans_lt hr₂)
  have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂
  have hsub : (1 - r₂) / 2 ≤ (1 - r₁) / 2 := by linarith
  have hpow : ((1 - r₂) / 2) ^ Nat.ceil (1 + α) ≤ ((1 - r₁) / 2) ^ Nat.ceil (1 + α) :=
    pow_le_pow_left₀ (by positivity) hsub _
  have hnum : ((Nat.ceil (1 + α)).factorial : ℝ) / ((1 - r₁) / 2) ^ Nat.ceil (1 + α) ≤
      ((Nat.ceil (1 + α)).factorial : ℝ) / ((1 - r₂) / 2) ^ Nat.ceil (1 + α) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hfrac : 2 * r₁ / (1 - r₁) ≤ 2 * r₂ / (1 - r₂) :=
    div_le_div₀ (by linarith) (by linarith) h1r₂ (by linarith)
  exact mul_le_mul hnum hfrac (by positivity) (by positivity)

/-- Uniform `O(1)` clustering constant `clusteringConst α` appearing in Theorem 2 for
`0 ≤ β ≤ 1 / (8 * u * g * k)`. -/
def clusteringConst (α : ℝ) : ℝ :=
  2 * (1 - Real.exp 1 / 3)⁻¹ * seriesUpperBound α (Real.exp 1 / 4)

theorem clusteringConst_def (α : ℝ) :
    clusteringConst α =
      2 * (1 - Real.exp 1 / 3)⁻¹ * seriesUpperBound α (Real.exp 1 / 4) := by rfl

theorem clusteringConst_nonneg (α : ℝ) : 0 ≤ clusteringConst α := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : 0 < 1 - Real.exp 1 / 3 := by linarith
  have h2 : Real.exp 1 / 4 < 1 := by linarith
  have h3 := seriesUpperBound_nonneg (α := α) (by positivity) h2
  rw [clusteringConst_def]
  positivity

private lemma summable_pow_mul_rpow_of_lt_one {α r : ℝ} (_hα : 0 ≤ α) (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1)) ∧
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1)) ≤
        seriesUpperBound α r := by
  let M : ℕ := Nat.ceil (1 + α)
  let ε : ℝ := (1 - r) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have h1ε_pos : 0 < 1 - ε := by dsimp [ε]; linarith
  have hexp_ε : Real.exp ε ≤ (1 - ε)⁻¹ := by
    have hneg : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    rw [Real.exp_neg] at hneg
    calc Real.exp ε = ((Real.exp ε)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (1 - ε)⁻¹ := inv_anti₀ h1ε_pos hneg
  let q₀ : ℝ := r * Real.exp ε
  have hq₀_nn : 0 ≤ q₀ := mul_nonneg hr₀ (Real.exp_pos _).le
  have hq₀_le : q₀ ≤ 2 * r / (1 + r) := by
    have h1ε : 1 - ε = (1 + r) / 2 := by dsimp [ε]; ring
    calc q₀ ≤ r * (1 - ε)⁻¹ := mul_le_mul_of_nonneg_left hexp_ε hr₀
      _ = r * ((1 + r) / 2)⁻¹ := by rw [h1ε]
      _ = 2 * r / (1 + r) := by rw [inv_div]; ring
  have hq₀_lt : q₀ < 1 := hq₀_le.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  have hgeom : Summable (fun m : ℕ ↦ q₀ ^ (m + 1)) :=
    (summable_geometric_of_lt_one hq₀_nn hq₀_lt).comp_injective Nat.succ_injective
  let C : ℝ := (M.factorial : ℝ) / ε ^ M
  have hC_nn : 0 ≤ C := by positivity
  have hterm (m : ℕ) :
      ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1) ≤ C * q₀ ^ (m + 1) := by
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (1 + α) ≤ ((m + 1 : ℕ) : ℝ) ^ (M : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil (1 + α))
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_natCast] at hpow_le
    have hexp_M : (ε * ((m + 1 : ℕ) : ℝ)) ^ M / (M.factorial : ℝ) ≤
        Real.exp (ε * ((m + 1 : ℕ) : ℝ)) := by
      simpa using Real.pow_div_factorial_le_exp (ε * ((m + 1 : ℕ) : ℝ)) (by positivity) M
    have hexp_eq : Real.exp (ε * ((m + 1 : ℕ) : ℝ)) = (Real.exp ε) ^ (m + 1) := by
      rw [mul_comm, Real.exp_nat_mul]
    have hM_bound : ((m + 1 : ℕ) : ℝ) ^ M ≤ C * (Real.exp ε) ^ (m + 1) := by
      rw [← hexp_eq]
      have h1 := mul_le_mul_of_nonneg_left hexp_M (by positivity : 0 ≤ (M.factorial : ℝ))
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)), mul_pow] at h1
      have h2 := div_le_div_of_nonneg_right h1 (pow_nonneg hε_pos.le M)
      rw [mul_div_cancel_left₀ _ (pow_ne_zero M hε_pos.ne')] at h2
      exact h2.trans_eq (by dsimp [C]; ring)
    calc ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1)
        ≤ ((m + 1 : ℕ) : ℝ) ^ M * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hr₀ _)
      _ ≤ (C * (Real.exp ε) ^ (m + 1)) * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hM_bound (pow_nonneg hr₀ _)
      _ = C * q₀ ^ (m + 1) := by dsimp [q₀]; rw [mul_pow]; ring
  have hSumm : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm (hgeom.mul_left C)
  refine ⟨hSumm, ?_⟩
  have htsum_geom : (∑' m : ℕ, q₀ ^ (m + 1)) = q₀ * (1 - q₀)⁻¹ := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hq₀_nn hq₀_lt]
  have hq₀_bound : q₀ * (1 - q₀)⁻¹ ≤ 2 * r / (1 - r) := by
    have h1q : 0 < 1 - q₀ := sub_pos.mpr hq₀_lt
    have h1f : (1 - r) / (1 + r) ≤ 1 - q₀ := by
      have : 1 - 2 * r / (1 + r) = (1 - r) / (1 + r) := by
        field_simp [show (1 + r) ≠ 0 by linarith]; ring
      linarith
    have hinv : (1 - q₀)⁻¹ ≤ (1 + r) / (1 - r) := by
      rw [← one_div, div_le_div_iff₀ h1q (by positivity)]
      calc 1 * (1 - r) = (1 + r) * ((1 - r) / (1 + r)) := by
            field_simp [show (1 + r) ≠ 0 by linarith]
        _ ≤ (1 + r) * (1 - q₀) := mul_le_mul_of_nonneg_left h1f (by linarith)
    calc q₀ * (1 - q₀)⁻¹ ≤ (2 * r / (1 + r)) * ((1 + r) / (1 - r)) :=
          mul_le_mul hq₀_le hinv (by positivity) (by positivity)
      _ = 2 * r / (1 - r) := by
          field_simp [show (1 + r) ≠ 0 by linarith, show (1 - r) ≠ 0 by linarith]
  calc ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1)
      ≤ ∑' m : ℕ, C * q₀ ^ (m + 1) :=
        hSumm.tsum_le_tsum hterm (hgeom.mul_left C)
    _ = C * (∑' m : ℕ, q₀ ^ (m + 1)) := tsum_mul_left
    _ ≤ C * (2 * r / (1 - r)) := mul_le_mul_of_nonneg_left (htsum_geom ▸ hq₀_bound) hC_nn
    _ = seriesUpperBound α r := rfl

private lemma real_tsum_antidiagonal_eq_tsum_prod {G : ℕ → ℕ → ℝ} (hG : ∀ m n, 0 ≤ G m n)
    (hSumm : Summable fun p : ℕ × ℕ ↦ G p.1 p.2) :
    ∑' t : ℕ, (∑ m ∈ Finset.range (t + 1), G m (t - m)) = ∑' m : ℕ, ∑' n : ℕ, G m n := by
  let _ := hG
  let eqv : (Σ t : ℕ, Fin (t + 1)) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ (p.2.1, p.1 - p.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun p ↦ by
        have h1 : p.2.1 + (p.1 - p.2.1) = p.1 := Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2.2)
        exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
      right_inv := fun p ↦ Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2) }
  have hSumm_row (m : ℕ) : Summable (G m) :=
    hSumm.comp_injective
      (fun _ _ h ↦ (Prod.ext_iff.mp h).2 : Function.Injective fun n : ℕ ↦ (m, n))
  have hS : Summable fun p : Σ t : ℕ, Fin (t + 1) ↦ G p.2.1 (p.1 - p.2.1) :=
    eqv.summable_iff.mpr hSumm
  calc ∑' t : ℕ, (∑ m ∈ Finset.range (t + 1), G m (t - m))
      = ∑' t : ℕ, ∑' j : Fin (t + 1), G j.1 (t - j.1) := by
        refine tsum_congr fun t ↦ ?_
        rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun m ↦ G m (t - m)) (t + 1)]
    _ = ∑' p : Σ t : ℕ, Fin (t + 1), G p.2.1 (p.1 - p.2.1) :=
        (hS.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable).symm
    _ = ∑' p : ℕ × ℕ, G p.1 p.2 := eqv.tsum_eq (fun p : ℕ × ℕ ↦ G p.1 p.2)
    _ = ∑' m : ℕ, ∑' n : ℕ, G m n := hSumm.tsum_prod' hSumm_row

private lemma sum_piFinset_const_prod_eq_prod_sum {ι : Type*} (c : ι → ℝ) :
    ∀ (n : ℕ) (T : Fin n → Finset ι),
      (∑ f ∈ Fintype.piFinset T, ∏ j : Fin n, c (f j)) = ∏ j : Fin n, ∑ Z ∈ T j, c Z
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [Finset.sum_eq_single Fin.elim0]
    · intro g _ hg; exact absurd (Subsingleton.elim g Fin.elim0) hg
    · intro h; exact absurd (Fintype.mem_piFinset.mpr fun r ↦ r.elim0) h
  | n + 1, T => by
    rw [Fin.prod_univ_succ, ← sum_piFinset_const_prod_eq_prod_sum c n (fun j ↦ T j.succ),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_bij' (fun p _ ↦ Fin.cons p.1 p.2) (fun g _ ↦ (g 0, Fin.tail g))
      (fun p hp ↦ ?_) (fun g hg ↦ ?_) (fun p _ ↦ by simp)
      (fun g _ ↦ Fin.cons_self_tail g) (fun p _ ↦ ?_)).symm
    · obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      exact Fintype.mem_piFinset.mpr fun i ↦ by
        cases i using Fin.cases with
        | zero => exact hp1
        | succ j => exact Fintype.mem_piFinset.mp hp2 j
    · have hg' := Fintype.mem_piFinset.mp hg
      exact Finset.mem_product.mpr ⟨hg' 0, Fintype.mem_piFinset.mpr fun j ↦ hg' j.succ⟩
    · simp [Fin.prod_univ_succ]

/-- Exact-factorial bound for ordered connected cluster tuples (`Eq. rhocl1wclsr` and `Eq. wclr`
in SM Section `sec3` of `Thermal_area_main.tex`), proved via explicit injections `Fin s' ↪ Fin s`
canceling `s'!` against `C(s, s') / s!`. -/
theorem sum_connectedTuples_prod_norm_le {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {Λ X Y : Finset (Site D)}
    {k s : ℕ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y) (hk_pos : 1 ≤ k)
    {g α η : ℝ} (hα : 0 ≤ α) (hg : 0 ≤ g) (hη : 0 < η) (hDecay : HasPowerLawDecay Φ Λ g α)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) :
    (s.factorial : ℝ)⁻¹ * ∑ f₁ ∈ connectedTuples Φ Λ k X Y s, ∏ r : Fin s, ‖Φ (f₁ r)‖ ≤
      ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
        (maxSiteDecaySum Λ α)⁻¹ * Real.exp (η * (X.card : ℝ) / (k : ℝ)) *
        ∑ s' ∈ Finset.Icc 1 s,
          (s' : ℝ) * (s' : ℝ) ^ α * (g * maxSiteDecaySum Λ α * Real.exp η) ^ s' *
            (g * ((k : ℝ) * Real.exp η / η)) ^ (s - s') := by
  classical
  have hΛne : Λ.Nonempty := ⟨hXne.choose, hX hXne.choose_spec⟩
  have hu_ge1 : 1 ≤ maxSiteDecaySum Λ α := one_le_maxSiteDecaySum α hΛne
  have hu_pos : 0 < maxSiteDecaySum Λ α := zero_lt_one.trans_le hu_ge1
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
  let F_s := connectedTuples Φ Λ k X Y s
  by_cases hs0 : s = 0
  · subst hs0
    rw [connectedTuples_eq_empty_of_zero hXY, Finset.sum_empty, mul_zero]
    positivity
  let witness := fun f₁ : Fin s → Finset (Site D) ↦
    if h : f₁ ∈ F_s then
      have h' : (reachableStep X f₁ s).1 = Finset.univ ∧ ¬Disjoint Y (clusterSpan X f₁) := by
        dsimp [F_s] at h; rw [connectedTuples_def, Finset.mem_filter] at h; exact h.2
      Classical.choose (chain_backtrack_aux hXY h')
    else 1
  have hw_spec : ∀ f₁ ∈ F_s,
      witness f₁ ∈ Finset.Icc 1 s ∧
        ∃ (σ : Fin (witness f₁) ↪ Fin s) (v : Fin (witness f₁ + 1) → Site D),
          v 0 ∈ X ∧ v (Fin.last (witness f₁)) ∈ Y ∧
            ∀ j : Fin (witness f₁),
              v j.castSucc ∈ f₁ (σ j) ∧ v j.succ ∈ f₁ (σ j) := by
    intro f₁ hf₁
    have h' : (reachableStep X f₁ s).1 = Finset.univ ∧ ¬Disjoint Y (clusterSpan X f₁) := by
      dsimp [F_s] at hf₁; rw [connectedTuples_def, Finset.mem_filter] at hf₁; exact hf₁.2
    have hweq : Classical.choose (chain_backtrack_aux hXY h') = witness f₁ := by
      dsimp only [witness]
      rw [dite_eq_left hf₁]
    exact hweq ▸ Classical.choose_spec (chain_backtrack_aux hXY h')
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 s) (g := witness)
    (fun f₁ hf₁ ↦ (hw_spec f₁ hf₁).1), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s' hs' ↦ ?_
  have hs'_pos : 1 ≤ s' := (Finset.mem_Icc.mp hs').1
  have hs'_le : s' ≤ s := (Finset.mem_Icc.mp hs').2
  let validChains := (Fintype.piFinset fun _ : Fin s' ↦ activeSubsets Φ Λ k).filter fun c_Z ↦
    ∃ v : Fin (s' + 1) → Site D, v 0 ∈ X ∧ v (Fin.last s') ∈ Y ∧
      ∀ j : Fin s', v j.castSucc ∈ c_Z j ∧ v j.succ ∈ c_Z j
  let T := (Finset.univ : Finset (Fin s' ↪ Fin s)).sigma fun _ ↦
    validChains.sigma fun c_Z ↦
      reachTuples Φ Λ k (X ∪ Finset.univ.biUnion c_Z) (s - s')
  let pack : (Fin s → Finset (Site D)) →
      (σ : Fin s' ↪ Fin s) × (c_Z : Fin s' → Finset (Site D)) ×
        (Fin (s - s') → Finset (Site D)) := fun f₁ ↦
    if h : f₁ ∈ F_s.filter (fun f ↦ witness f = s') then
      let hw := hw_spec f₁ (Finset.mem_filter.mp h).1
      let heq : witness f₁ = s' := (Finset.mem_filter.mp h).2
      let σ : Fin s' ↪ Fin s := heq ▸ Classical.choose hw.2
      let I_c := Finset.univ.image σ
      have hIc : I_c.card = s' := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]
      have hIc_rem : (Finset.univ \ I_c).card = s - s' := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIc]
      let e_r := (Finset.univ \ I_c).orderEmbOfFin hIc_rem
      ⟨σ, fun j ↦ f₁ (σ j), fun a ↦ f₁ (e_r a)⟩
    else ⟨⟨Fin.castLE hs'_le, Fin.castLE_injective hs'_le⟩, fun _ ↦ ∅, fun _ ↦ ∅⟩
  have hpack_fst_snd (f₁ : Fin s → Finset (Site D))
      (hf₁ : f₁ ∈ F_s.filter (fun f ↦ witness f = s')) :
      (pack f₁).2.1 = (fun j ↦ f₁ ((pack f₁).1 j)) ∧
        ∀ a : Fin (s - s'), (pack f₁).2.2 a =
          f₁ (((Finset.univ \ Finset.univ.image (pack f₁).1).orderEmbOfFin (by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_image_of_injective _ (pack f₁).1.injective, Finset.card_univ,
              Fintype.card_fin])) a) := by
    dsimp only [pack]
    split_ifs
    exact ⟨rfl, fun _ ↦ rfl⟩
  have hmaps : ∀ f₁ ∈ F_s.filter (fun f ↦ witness f = s'), pack f₁ ∈ T := by
    intro f₁ hf₁
    obtain ⟨hf₁F, heq⟩ := Finset.mem_filter.mp hf₁
    have hf₁F' := hf₁F
    dsimp [F_s] at hf₁F'
    rw [connectedTuples_def, Finset.mem_filter, Fintype.mem_piFinset] at hf₁F'
    obtain ⟨hf₁A, hf₁R, _⟩ := hf₁F'
    have hw := hw_spec f₁ hf₁F
    let σ₀ := Classical.choose hw.2
    have hσ₀ := Classical.choose_spec hw.2
    let v₀ := Classical.choose hσ₀
    have hv₀ := Classical.choose_spec hσ₀
    let σ : Fin s' ↪ Fin s := heq ▸ σ₀
    let v : Fin (s' + 1) → Site D := heq ▸ v₀
    have hσv : v 0 ∈ X ∧ v (Fin.last s') ∈ Y ∧
        ∀ j : Fin s', v j.castSucc ∈ f₁ (σ j) ∧ v j.succ ∈ f₁ (σ j) := by
      subst heq; exact hv₀
    let I_c := Finset.univ.image σ
    have hIc : I_c.card = s' := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]
    have hIc_rem : (Finset.univ \ I_c).card = s - s' := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hIc]
    let e_r := (Finset.univ \ I_c).orderEmbOfFin hIc_rem
    let c_Z : Fin s' → Finset (Site D) := fun j ↦ f₁ (σ j)
    let g_r : Fin (s - s') → Finset (Site D) := fun a ↦ f₁ (e_r a)
    let L₀ := X ∪ Finset.univ.biUnion c_Z
    have hL₀_reach : ∀ t : ℕ,
        (reachableStep X f₁ t).2 ⊆ (reachableStep L₀ g_r t).2 ∧
          ∀ a : Fin (s - s'), e_r a ∈ (reachableStep X f₁ t).1 →
            a ∈ (reachableStep L₀ g_r t).1 := by
      intro t; induction t with
      | zero =>
        rw [reachableStep_snd_zero, reachableStep_snd_zero]
        refine ⟨Finset.subset_union_left, fun a ha ↦ ?_⟩
        rw [reachableStep_fst_zero] at ha
        exact absurd ha (Finset.notMem_empty _)
      | succ t ih =>
        have hR : ∀ a : Fin (s - s'), e_r a ∈ (reachableStep X f₁ (t + 1)).1 →
            a ∈ (reachableStep L₀ g_r (t + 1)).1 := by
          intro a ha
          rw [reachableStep_fst_succ, Finset.mem_filter] at ha
          rw [reachableStep_fst_succ, Finset.mem_filter]
          exact ⟨Finset.mem_univ a, fun hd ↦ ha.2 (hd.mono_right ih.1)⟩
        refine ⟨fun x hx ↦ ?_, hR⟩
        rw [reachableStep_snd_succ, Finset.mem_union] at hx
        rcases hx with hxX | hxbi
        · exact subset_reachableStep_snd L₀ g_r (t + 1) (Finset.mem_union_left _ hxX)
        · obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hxbi
          by_cases hrI : r ∈ I_c
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hrI
            exact subset_reachableStep_snd L₀ g_r (t + 1)
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxr⟩))
          · have hrs : r ∈ Finset.univ \ I_c := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrI⟩
            obtain ⟨a, rfl⟩ := (Finset.range_orderEmbOfFin (Finset.univ \ I_c) hIc_rem).symm.subset
              hrs
            have haR := hR a hr
            rw [reachableStep_snd_succ]
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haR, hxr⟩)
    have hgr_reach : (reachableStep L₀ g_r (s - s')).1 = Finset.univ := by
      rw [← (reachableStep_eq_of_le L₀ g_r (Nat.sub_le s s')).1]
      ext a
      exact ⟨fun _ ↦ Finset.mem_univ a, fun _ ↦ (hL₀_reach s).2 a (hf₁R ▸ Finset.mem_univ _)⟩
    have hcZ : c_Z ∈ validChains :=
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ hf₁A (σ j), ⟨v, hσv⟩⟩
    have hgr : g_r ∈ reachTuples Φ Λ k L₀ (s - s') := by
      rw [reachTuples_def]
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ hf₁A (e_r a), hgr_reach⟩
    change pack f₁ ∈ T
    dsimp only [pack]
    split_ifs
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr ⟨hcZ, hgr⟩⟩
  have hinj : Set.InjOn pack (F_s.filter (fun f ↦ witness f = s')) := by
    intro f₁ hf₁ f₂ hf₂ heq
    have hf₁' : f₁ ∈ F_s.filter (fun f ↦ witness f = s') := hf₁
    have hf₂' : f₂ ∈ F_s.filter (fun f ↦ witness f = s') := hf₂
    have hσ_eq : (pack f₁).1 = (pack f₂).1 := congrArg Sigma.fst heq
    have hsnd_eq : HEq (pack f₁).2 (pack f₂).2 := (Sigma.ext_iff.mp heq).2
    have hp2 : (pack f₁).2 = (pack f₂).2 := eq_of_heq hsnd_eq
    have h1 : (fun j ↦ f₁ ((pack f₁).1 j)) = (pack f₁).2.1 := (hpack_fst_snd f₁ hf₁').1.symm
    have h2 : (fun j ↦ f₂ ((pack f₂).1 j)) = (pack f₂).2.1 := (hpack_fst_snd f₂ hf₂').1.symm
    have hcZ_eq : (fun j ↦ f₁ ((pack f₁).1 j)) = (fun j ↦ f₂ ((pack f₁).1 j)) := by
      rw [h1, congrArg Sigma.fst hp2, ← h2, hσ_eq]
    have hgr_eq : ∀ a : Fin (s - s'),
        let I₁ := Finset.univ.image (pack f₁).1
        have hI₁ : I₁.card = s' := by
          rw [Finset.card_image_of_injective _ (pack f₁).1.injective, Finset.card_univ,
            Fintype.card_fin]
        have hI₂ : (Finset.univ \ I₁).card = s - s' := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI₁]
        f₁ ((Finset.univ \ I₁).orderEmbOfFin hI₂ a) =
          f₂ ((Finset.univ \ I₁).orderEmbOfFin hI₂ a) := by
      intro a
      have hc2 : (pack f₁).2.2 = (pack f₂).2.2 := eq_of_heq (Sigma.ext_iff.mp hp2).2
      have ha_eq := congrFun hc2 a
      have hk1 := (hpack_fst_snd f₁ hf₁').2 a
      have hk2 := (hpack_fst_snd f₂ hf₂').2 a
      rw [hk1, hk2, ← hσ_eq] at ha_eq
      exact ha_eq
    funext r
    by_cases hr : r ∈ Finset.univ.image (pack f₁).1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact congrFun hcZ_eq j
    · let I₁ := Finset.univ.image (pack f₁).1
      have hI₁ : I₁.card = s' := by
        rw [Finset.card_image_of_injective _ (pack f₁).1.injective, Finset.card_univ,
          Fintype.card_fin]
      have hI₂ : (Finset.univ \ I₁).card = s - s' := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI₁]
      have hrs : r ∈ Finset.univ \ I₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩
      obtain ⟨a, rfl⟩ := (Finset.range_orderEmbOfFin (Finset.univ \ I₁) hI₂).symm.subset hrs
      exact hgr_eq a
  have hweight : ∀ f₁ ∈ F_s.filter (fun f ↦ witness f = s'),
      ∏ r : Fin s, ‖Φ (f₁ r)‖ =
        (∏ j : Fin s', ‖Φ ((pack f₁).2.1 j)‖) *
          (∏ a : Fin (s - s'), ‖Φ ((pack f₁).2.2 a)‖) := by
    intro f₁ hf₁
    let σ := (pack f₁).1
    let I₁ := Finset.univ.image σ
    have hI₁ : I₁.card = s' := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]
    have hI₂ : (Finset.univ \ I₁).card = s - s' := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI₁]
    let e₂ := (Finset.univ \ I₁).orderEmbOfFin hI₂
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r ↦ r ∈ I₁)]
    have h1 : ∏ r ∈ Finset.univ with r ∈ I₁, ‖Φ (f₁ r)‖ =
        ∏ j : Fin s', ‖Φ ((pack f₁).2.1 j)‖ := by
      refine (Finset.prod_bij (fun j _ ↦ σ j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _
          (Finset.mem_univ j)⟩)
        (fun _ _ _ _ h ↦ σ.injective h) (fun r hr ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).2
          exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun j _ ↦ congrArg (fun Z ↦ ‖Φ Z‖) (congrFun (hpack_fst_snd f₁ hf₁).1 j))).symm
    have h2 : ∏ r ∈ Finset.univ with r ∉ I₁, ‖Φ (f₁ r)‖ =
        ∏ a : Fin (s - s'), ‖Φ ((pack f₁).2.2 a)‖ := by
      refine (Finset.prod_bij (fun a _ ↦ e₂ a)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_sdiff.mp ((Finset.univ \ I₁).orderEmbOfFin_mem hI₂ a)).2⟩)
        (fun _ _ _ _ h ↦ e₂.injective h) (fun r hr ↦ by
          have hrs : r ∈ Finset.univ \ I₁ :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩
          obtain ⟨a, rfl⟩ := (Finset.range_orderEmbOfFin (Finset.univ \ I₁) hI₂).symm.subset hrs
          exact ⟨a, Finset.mem_univ a, rfl⟩)
        (fun a _ ↦ congrArg (fun Z ↦ ‖Φ Z‖) ((hpack_fst_snd f₁ hf₁).2 a))).symm
    rw [h1, h2]
  have hsum_pack : ∑ f₁ ∈ F_s.filter (fun f ↦ witness f = s'), ∏ r : Fin s, ‖Φ (f₁ r)‖ ≤
      (Fintype.card (Fin s' ↪ Fin s) : ℝ) *
        ∑ c_Z ∈ validChains, (∏ j : Fin s', ‖Φ (c_Z j)‖) *
          ∑ g_r ∈ reachTuples Φ Λ k (X ∪ Finset.univ.biUnion c_Z) (s - s'),
            ∏ a : Fin (s - s'), ‖Φ (g_r a)‖ := by
    calc ∑ f₁ ∈ F_s.filter (fun f ↦ witness f = s'), ∏ r : Fin s, ‖Φ (f₁ r)‖
        = ∑ f₁ ∈ F_s.filter (fun f ↦ witness f = s'),
            (∏ j : Fin s', ‖Φ ((pack f₁).2.1 j)‖) *
              (∏ a : Fin (s - s'), ‖Φ ((pack f₁).2.2 a)‖) := Finset.sum_congr rfl hweight
      _ ≤ ∑ p ∈ T, (∏ j : Fin s', ‖Φ (p.2.1 j)‖) *
            (∏ a : Fin (s - s'), ‖Φ (p.2.2 a)‖) :=
          Finset.sum_le_sum_of_injOn pack hinj (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ ↦ le_rfl) fun _ _ _ ↦ by positivity
      _ = _ := by
          rw [Finset.sum_sigma]
          rw [Finset.sum_eq_card_nsmul (b := ∑ s_1 ∈ validChains.sigma fun c_Z ↦
              reachTuples Φ Λ k (X ∪ Finset.univ.biUnion c_Z) (s - s'),
              (∏ j : Fin s', ‖Φ (s_1.1 j)‖) * (∏ a_1 : Fin (s - s'), ‖Φ (s_1.2 a_1)‖))
            (fun _ _ ↦ rfl), Finset.card_univ, nsmul_eq_mul]
          congr 1
          rw [Finset.sum_sigma]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [Finset.mul_sum]
  have hcard_emb : (s.factorial : ℝ)⁻¹ * (Fintype.card (Fin s' ↪ Fin s) : ℝ) =
      ((s - s').factorial : ℝ)⁻¹ := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hdesc : (s.descFactorial s' : ℝ) * ((s - s').factorial : ℝ) = (s.factorial : ℝ) := by
      exact_mod_cast (by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm s'.factorial]
        exact Nat.choose_mul_factorial_mul_factorial hs'_le :
        s.descFactorial s' * (s - s').factorial = s.factorial)
    have hrem_ne : ((s - s').factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - s'))
    have hdesc_ne : (s.descFactorial s' : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdesc
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s) hdesc.symm
    rw [← hdesc]
    field_simp [hdesc_ne, hrem_ne]
  have hchain_sum : ∑ c_Z ∈ validChains, ∏ j : Fin s', ‖Φ (c_Z j)‖ ≤
      ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
        ((s' : ℝ) * (s' : ℝ) ^ α * g ^ s' * (maxSiteDecaySum Λ α) ^ (s' - 1)) := by
    let vWit : (Fin s' → Finset (Site D)) → (Fin (s' + 1) → Site D) := fun c_Z ↦
      if h : c_Z ∈ validChains then Classical.choose (Finset.mem_filter.mp h).2 else fun _ ↦ 0
    have hv_spec : ∀ c_Z ∈ validChains, vWit c_Z 0 ∈ X ∧ vWit c_Z (Fin.last s') ∈ Y ∧
        ∀ j : Fin s', (vWit c_Z) j.castSucc ∈ c_Z j ∧ (vWit c_Z) j.succ ∈ c_Z j := by
      intro c_Z hcZ
      have hv_eq : vWit c_Z = Classical.choose (Finset.mem_filter.mp hcZ).2 := by
        dsimp only [vWit]
        exact dite_eq_left hcZ
      rw [hv_eq]
      exact Classical.choose_spec (Finset.mem_filter.mp hcZ).2
    let chainSet : Finset (Fin (s' + 1) → Site D) :=
      (Fintype.piFinset fun _ : Fin (s' + 1) ↦ Λ).filter fun v ↦
        v 0 ∈ X ∧ v (Fin.last s') ∈ Y
    have hv_mem : ∀ c_Z ∈ validChains, vWit c_Z ∈ chainSet := by
      intro c_Z hcZ
      have hspec := hv_spec c_Z hcZ
      have hcA := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hcZ).1
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hspec.1, hspec.2.1⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact hY hspec.2.1
      · have hjΛ : c_Z j ⊆ Λ := by
          have hj := hcA j
          rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset] at hj
          exact hj.1
        exact hjΛ (hspec.2.2 j).1
    rw [← Finset.sum_fiberwise_of_maps_to hv_mem]
    calc ∑ v ∈ chainSet, ∑ c_Z ∈ validChains.filter (fun c ↦ vWit c = v), ∏ j : Fin s', ‖Φ (c_Z j)‖
        ≤ ∑ v ∈ chainSet, ∏ j : Fin s', pairCoupling Φ Λ (v j.castSucc) (v j.succ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          let box_v := Fintype.piFinset fun j : Fin s' ↦
            Λ.powerset.filter fun Z ↦ v j.castSucc ∈ Z ∧ v j.succ ∈ Z
          have hsub_v : validChains.filter (fun c ↦ vWit c = v) ⊆ box_v := by
            intro c_Z hcZ
            obtain ⟨hcZv, heqv⟩ := Finset.mem_filter.mp hcZ
            have hspec := hv_spec c_Z hcZv
            rw [heqv] at hspec
            have hcA := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hcZv).1
            exact Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr
              ⟨by
                have hj := hcA j
                rw [activeSubsets_def, Finset.mem_filter] at hj
                exact hj.1,
              hspec.2.2 j⟩
          calc ∑ c_Z ∈ validChains.filter (fun c ↦ vWit c = v), ∏ j : Fin s', ‖Φ (c_Z j)‖
              ≤ ∑ c_Z ∈ box_v, ∏ j : Fin s', ‖Φ (c_Z j)‖ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_v fun _ _ _ ↦ by positivity
            _ = ∏ j : Fin s', pairCoupling Φ Λ (v j.castSucc) (v j.succ) := by
                simp_rw [pairCoupling_def]
                exact sum_piFinset_const_prod_eq_prod_sum (fun Z ↦ ‖Φ Z‖) s' _
      _ = ∑ i₀ ∈ X, ∑ i_s ∈ Y,
            ∑ v ∈ (Fintype.piFinset fun _ : Fin (s' + 1) ↦ Λ).filter
              (fun v ↦ v 0 = i₀ ∧ v (Fin.last s') = i_s),
                ∏ j : Fin s', pairCoupling Φ Λ (v j.castSucc) (v j.succ) := by
          rw [← Finset.sum_product']
          have hfib : chainSet = (X ×ˢ Y).biUnion fun p ↦
              (Fintype.piFinset fun _ : Fin (s' + 1) ↦ Λ).filter
                (fun v ↦ v 0 = p.1 ∧ v (Fin.last s') = p.2) := by
            ext v; simp [chainSet, Finset.mem_biUnion]; tauto
          rw [hfib, Finset.sum_biUnion]
          rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          simp only [Finset.mem_filter] at hv₁ hv₂
          exact hne (Prod.ext (hv₁.2.1.symm.trans hv₂.2.1) (hv₁.2.2.symm.trans hv₂.2.2))
      _ ≤ ∑ i₀ ∈ X, ∑ i_s ∈ Y,
            (s' : ℝ) * (s' : ℝ) ^ α * g ^ s' * (maxSiteDecaySum Λ α) ^ (s' - 1) /
              (1 + (setDist X Y : ℝ)) ^ α := by
          refine Finset.sum_le_sum fun i₀ hi₀ ↦ Finset.sum_le_sum fun i_s hi_s ↦ ?_
          exact chain_pairCoupling_maxStep_le hα hg hDecay hs'_pos hi₀ hi_s
      _ = _ := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  calc (s.factorial : ℝ)⁻¹ * ∑ f₁ ∈ F_s.filter (fun f ↦ witness f = s'), ∏ r : Fin s, ‖Φ (f₁ r)‖
      ≤ (s.factorial : ℝ)⁻¹ * ((Fintype.card (Fin s' ↪ Fin s) : ℝ) *
          ∑ c_Z ∈ validChains, (∏ j : Fin s', ‖Φ (c_Z j)‖) *
            ∑ g_r ∈ reachTuples Φ Λ k (X ∪ Finset.univ.biUnion c_Z) (s - s'),
              ∏ a : Fin (s - s'), ‖Φ (g_r a)‖) :=
        mul_le_mul_of_nonneg_left hsum_pack (by positivity)
    _ = ∑ c_Z ∈ validChains, (∏ j : Fin s', ‖Φ (c_Z j)‖) *
          (((s - s').factorial : ℝ)⁻¹ *
            ∑ g_r ∈ reachTuples Φ Λ k (X ∪ Finset.univ.biUnion c_Z) (s - s'),
              ∏ a : Fin (s - s'), ‖Φ (g_r a)‖) := by
        rw [← mul_assoc, hcard_emb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ c_Z ∈ validChains, (∏ j : Fin s', ‖Φ (c_Z j)‖) *
          (g ^ (s - s') * (((k : ℝ) * Real.exp η / η) ^ (s - s') *
            Real.exp (η * ((X.card + k * s' : ℕ) : ℝ) / (k : ℝ)))) := by
        apply Finset.sum_le_sum
        intro c_Z hcZ
        have hrem := sum_reachTuples_prod_norm_le (k := k) hg hDecay (s - s')
          (X ∪ Finset.univ.biUnion c_Z)
        have hcard_L : (X ∪ Finset.univ.biUnion c_Z).card ≤ X.card + k * s' := by
          calc (X ∪ Finset.univ.biUnion c_Z).card
              ≤ X.card + (Finset.univ.biUnion c_Z).card := Finset.card_union_le _ _
            _ ≤ X.card + ∑ j : Fin s', (c_Z j).card := by gcongr; exact Finset.card_biUnion_le
            _ ≤ X.card + ∑ _ : Fin s', k := by
                refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) _
                have hj := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hcZ).1 j
                rw [activeSubsets_def, Finset.mem_filter] at hj
                exact hj.2.2
            _ = X.card + k * s' := by simp [mul_comm]
        have hbfs := (bfsLayerBound_mono k hcard_L (s - s')).trans
          (bfsLayerBound_le hk_pos hη (s - s') (X.card + k * s'))
        exact mul_le_mul_of_nonneg_left
          (hrem.trans (mul_le_mul_of_nonneg_left hbfs (pow_nonneg hg _)))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = (∑ c_Z ∈ validChains, ∏ j : Fin s', ‖Φ (c_Z j)‖) *
          ((g * ((k : ℝ) * Real.exp η / η)) ^ (s - s') *
            Real.exp (η * (X.card : ℝ) / (k : ℝ)) * (Real.exp η) ^ s') := by
        rw [← Finset.sum_mul]
        congr 1
        rw [mul_pow, Nat.cast_add, Nat.cast_mul,
          show η * ((X.card : ℝ) + (k : ℝ) * (s' : ℝ)) / (k : ℝ) =
            η * (X.card : ℝ) / (k : ℝ) + (s' : ℝ) * η by field_simp [hk_pos_r.ne'],
          Real.exp_add, Real.exp_nat_mul]
        ring
    _ ≤ ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
          ((s' : ℝ) * (s' : ℝ) ^ α * g ^ s' * (maxSiteDecaySum Λ α) ^ (s' - 1)) *
          ((g * ((k : ℝ) * Real.exp η / η)) ^ (s - s') *
            Real.exp (η * (X.card : ℝ) / (k : ℝ)) * (Real.exp η) ^ s') :=
        mul_le_mul_of_nonneg_right hchain_sum (by positivity)
    _ = ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
          (maxSiteDecaySum Λ α)⁻¹ * Real.exp (η * (X.card : ℝ) / (k : ℝ)) *
          ((s' : ℝ) * (s' : ℝ) ^ α * (g * maxSiteDecaySum Λ α * Real.exp η) ^ s' *
            (g * ((k : ℝ) * Real.exp η / η)) ^ (s - s')) := by
        have hpow_u : (maxSiteDecaySum Λ α) ^ s' =
            maxSiteDecaySum Λ α * (maxSiteDecaySum Λ α) ^ (s' - 1) := by
          conv_lhs => rw [show s' = (s' - 1) + 1 by omega]
          rw [pow_succ']
        rw [mul_pow, mul_pow, mul_pow, hpow_u]
        field_simp [hu_pos.ne']

/-- Master parameterized high-temperature cluster-expansion bound for any `η > 0` satisfying
`q = 2 * β * g * k * exp(2 * β * g * k + η) / η < 1` and
`r = 2 * β * g * u * exp(2 * β * g * k + η) < 1`. -/
theorem clustering_master_of_params {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    (hk_pos : 1 ≤ k) {g α β η : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hη : 0 < η) (hDecay : HasPowerLawDecay Φ Λ g α)
    (hq : 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η < 1)
    (hr : 2 * β * g * maxSiteDecaySum Λ α * Real.exp (2 * β * g * (k : ℝ) + η) < 1)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      2 * (1 - 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η)⁻¹ *
        seriesUpperBound α
          (2 * β * g * maxSiteDecaySum Λ α * Real.exp (2 * β * g * (k : ℝ) + η)) *
        ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) *
          Real.exp ((2 * β * g * (k : ℝ) + η) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) /
          (1 + (setDist X Y : ℝ)) ^ α) := by
  by_cases hEmpty : X = ∅ ∨ Y = ∅
  · rw [clusterExpansion_corFun_eq hX hY hk β OX OY]
    have hzero : ∀ s : ℕ, ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
        ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
          NormedSpace.exp (-((β : ℝ) • liftPlus (inclusion Finset.sdiff_subset
            (Φ.localHamiltonian (Λ \ clusterSpan X f₁))))) *
          liftLeft (inclusion hX OX) * liftMinus (inclusion hY OY)).trace = 0 := fun s ↦ by
      rw [connectedTuples_eq_empty_of_empty hXY hEmpty, Finset.sum_empty]
    simp_rw [hzero, mul_zero, tsum_zero, mul_zero, norm_zero]
    rcases hEmpty with rfl | rfl <;> simp
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).1
  have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).2
  have hΛne : Λ.Nonempty := ⟨hXne.choose, hX hXne.choose_spec⟩
  have hu_ge1 : 1 ≤ maxSiteDecaySum Λ α := one_le_maxSiteDecaySum α hΛne
  have hα_nn : 0 ≤ α := (Nat.cast_nonneg D).trans hα.le
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
  let Z : ℝ := Complex.re (NormedSpace.exp (-((β : ℝ) • Φ.localHamiltonian Λ))).trace
  have hH_herm : (Φ.localHamiltonian Λ).IsHermitian := Φ.isHermitian_localHamiltonian Λ
  have hZ_pos : 0 < Z := by
    have hK0 : (-((β : ℝ) • Φ.localHamiltonian Λ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, star_trivial,
        hH_herm.eq]
    simpa [Z] using Matrix.IsHermitian.re_trace_exp_pos hK0
  let q : ℝ := 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η
  let r : ℝ := 2 * β * g * maxSiteDecaySum Λ α * Real.exp (2 * β * g * (k : ℝ) + η)
  have hq_nn : 0 ≤ q := by positivity
  have hr_nn : 0 ≤ r := by positivity
  have hser := summable_pow_mul_rpow_of_lt_one hα_nn hr_nn hr
  let A₀ : ℝ := 2 * ‖OX‖ * ‖OY‖ *
    ((X.card : ℝ) * (Y.card : ℝ) *
      Real.exp ((2 * β * g * (k : ℝ) + η) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) /
      (1 + (setDist X Y : ℝ)) ^ α) * (maxSiteDecaySum Λ α)⁻¹
  let G : ℕ → ℕ → ℝ := fun m n ↦
    A₀ * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1)) * q ^ n
  have hSumm_G : Summable fun p : ℕ × ℕ ↦ G p.1 p.2 :=
    ((hser.1.mul_left A₀).mul_of_nonneg (summable_geometric_of_lt_one hq_nn hq)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  let Fterm : ℕ → ℂ := fun s ↦ ((-β : ℂ) ^ s / (s.factorial : ℂ)) *
    ∑ f₁ ∈ connectedTuples Φ Λ k X Y s,
      ((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
        NormedSpace.exp (-((β : ℝ) • liftPlus (inclusion Finset.sdiff_subset
          (Φ.localHamiltonian (Λ \ clusterSpan X f₁))))) *
        liftLeft (inclusion hX OX) * liftMinus (inclusion hY OY)).trace
  let Bterm : ℕ → ℝ := fun s ↦ match s with
    | 0 => 0
    | t + 1 => ∑ m ∈ Finset.range (t + 1), G m (t - m)
  have hF_bound (s : ℕ) : ‖Fterm s‖ ≤ (Z ^ 2) * Bterm s := by
    cases s with
    | zero =>
      simp only [Fterm, connectedTuples_eq_empty_of_zero hXY, Finset.sum_empty, mul_zero,
        norm_zero, Bterm, le_refl]
    | succ t =>
      have hterm_le : ∀ f₁ ∈ connectedTuples Φ Λ k X Y (t + 1),
          ‖((List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod *
            NormedSpace.exp (-((β : ℝ) • liftPlus (inclusion Finset.sdiff_subset
              (Φ.localHamiltonian (Λ \ clusterSpan X f₁))))) *
            liftLeft (inclusion hX OX) * liftMinus (inclusion hY OY)).trace‖ ≤
            2 * ‖OX‖ * ‖OY‖ * (2 ^ (t + 1) * ∏ j : Fin (t + 1), ‖Φ (f₁ j)‖) *
              (Z ^ 2 * Real.exp (2 * β * g * ((X.card + k * (t + 1) : ℕ) : ℝ))) := by
        intro f₁ hf₁
        rw [connectedTuples_def, Finset.mem_filter] at hf₁
        have hf₁A := Fintype.mem_piFinset.mp hf₁.1
        have hf₁Λ : ∀ j : Fin (t + 1), f₁ j ⊆ Λ := fun j ↦ by
          have hj := hf₁A j
          rw [activeSubsets_def, Finset.mem_filter, Finset.mem_powerset] at hj
          exact hj.1
        let H_rem := inclusion Finset.sdiff_subset (Φ.localHamiltonian (Λ \ clusterSpan X f₁))
        have hH_rem : H_rem.IsHermitian :=
          ((Φ.isHermitian_localHamiltonian _).isSelfAdjoint.map
            (inclusion Finset.sdiff_subset : _ →⋆ₐ[ℂ] _)).isHermitian
        have hK : (-((β : ℝ) • liftPlus H_rem)).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
            star_trivial, (isHermitian_liftPlus hH_rem).eq]
        have hsch := norm_trace_prod_exp_liftLeft_liftMinus_le hX hY
          (List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod hK OX OY
        have hloew := re_trace_exp_liftPlus_sdiff_le
          (V := clusterSpan X f₁) hg hβ₀ hDecay
        have hspan_card : (clusterSpan X f₁).card ≤ X.card + k * (t + 1) := by
          rw [clusterSpan_def]
          calc (X ∪ Finset.univ.biUnion f₁).card
              ≤ X.card + (Finset.univ.biUnion f₁).card := Finset.card_union_le _ _
            _ ≤ X.card + ∑ j : Fin (t + 1), (f₁ j).card := by
                gcongr; exact Finset.card_biUnion_le
            _ ≤ X.card + ∑ _ : Fin (t + 1), k := by
                gcongr with j _
                have hj := hf₁A j
                rw [activeSubsets_def, Finset.mem_filter] at hj
                exact hj.2.2
            _ = X.card + k * (t + 1) := by simp [mul_comm]
        have hexp_le : Real.exp (2 * β * g * ((clusterSpan X f₁).card : ℝ)) ≤
            Real.exp (2 * β * g * ((X.card + k * (t + 1) : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hspan_card)
            (by positivity))
        have hP_norm : ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod‖ ≤
            2 ^ (t + 1) * ∏ j : Fin (t + 1), ‖Φ (f₁ j)‖ := by
          have hprod_le : ∀ {m : ℕ} (M : Fin m → Matrix ((Λ → S) × (Λ → S))
              ((Λ → S) × (Λ → S)) ℂ), ‖(List.ofFn M).prod‖ ≤ ∏ j : Fin m, ‖M j‖ := by
            intro m; induction m with
            | zero => intro M; simp
            | succ m ihm =>
              intro M; rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
              exact (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_left (ihm _) (norm_nonneg _))
          calc ‖(List.ofFn fun j ↦ siteLiftPlus Φ Λ (f₁ j)).prod‖
              ≤ ∏ j : Fin (t + 1), ‖siteLiftPlus Φ Λ (f₁ j)‖ := hprod_le _
            _ ≤ ∏ j : Fin (t + 1), (2 * ‖Φ (f₁ j)‖) := by
                gcongr with j _
                rw [siteLiftPlus_def, dite_eq_left_of_eq_true (eq_true (hf₁Λ j))]
                exact (l2_opNorm_liftPlus_le _).trans
                  (mul_le_mul_of_nonneg_left (norm_inclusion_le (hf₁Λ j) _) zero_le_two)
            _ = 2 ^ (t + 1) * ∏ j : Fin (t + 1), ‖Φ (f₁ j)‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact hsch.trans (mul_le_mul (mul_le_mul_of_nonneg_left hP_norm (by positivity))
          (hloew.trans (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg Z)))
          (Matrix.IsHermitian.re_trace_exp_nonneg hK) (by positivity))
      have hF_norm : ‖Fterm (t + 1)‖ ≤ Z ^ 2 * (2 * ‖OX‖ * ‖OY‖ *
          Real.exp (2 * β * g * (X.card : ℝ)) * (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t + 1) *
          (((t + 1).factorial : ℝ)⁻¹ *
            ∑ f₁ ∈ connectedTuples Φ Λ k X Y (t + 1), ∏ j : Fin (t + 1), ‖Φ (f₁ j)‖)) := by
        dsimp only [Fterm]
        rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hβ₀,
          Complex.norm_natCast]
        calc (β ^ (t + 1) / ((t + 1).factorial : ℝ)) *
              ‖∑ f₁ ∈ connectedTuples Φ Λ k X Y (t + 1), _‖
            ≤ (β ^ (t + 1) / ((t + 1).factorial : ℝ)) *
                ∑ f₁ ∈ connectedTuples Φ Λ k X Y (t + 1),
                  2 * ‖OX‖ * ‖OY‖ * (2 ^ (t + 1) * ∏ j : Fin (t + 1), ‖Φ (f₁ j)‖) *
                    (Z ^ 2 * Real.exp (2 * β * g * ((X.card + k * (t + 1) : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le))
                (by positivity)
          _ = _ := by
              have hpull : ∀ f₁ : Fin (t + 1) → Finset (Site D),
                  2 * ‖OX‖ * ‖OY‖ * (2 ^ (t + 1) * ∏ j, ‖Φ (f₁ j)‖) *
                    (Z ^ 2 * Real.exp (2 * β * g * ((X.card + k * (t + 1) : ℕ) : ℝ))) =
                  (2 * ‖OX‖ * ‖OY‖ * 2 ^ (t + 1) *
                    (Z ^ 2 * Real.exp (2 * β * g * ((X.card + k * (t + 1) : ℕ) : ℝ)))) *
                    ∏ j, ‖Φ (f₁ j)‖ := fun _ ↦ by ring
              simp_rw [hpull]
              rw [← Finset.mul_sum, Nat.cast_add, Nat.cast_mul, mul_add, Real.exp_add,
                show 2 * β * g * ((k : ℝ) * ((t + 1 : ℕ) : ℝ)) =
                  ((t + 1 : ℕ) : ℝ) * (2 * β * g * (k : ℝ)) by ring, Real.exp_nat_mul,
                mul_pow, mul_pow]
              ring
      have hchain := sum_connectedTuples_prod_norm_le hX hY hXY hk_pos hα_nn hg hη hDecay hXne hYne
        (s := t + 1)
      have hIcc_eq :
          (∑ s' ∈ Finset.Icc 1 (t + 1),
            (s' : ℝ) * (s' : ℝ) ^ α * (g * maxSiteDecaySum Λ α * Real.exp η) ^ s' *
              (g * ((k : ℝ) * Real.exp η / η)) ^ (t + 1 - s')) *
              (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t + 1) =
            ∑ m ∈ Finset.range (t + 1),
              ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1) * q ^ (t - m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun s' _ ↦ s' - 1)
          (fun s' hs' ↦ Finset.mem_range.mpr (by
            have := (Finset.mem_Icc.mp hs').1; have := (Finset.mem_Icc.mp hs').2; omega))
          (fun s₁ hs₁ s₂ hs₂ h ↦ by
            have := (Finset.mem_Icc.mp hs₁).1; have := (Finset.mem_Icc.mp hs₂).1; omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
            Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩, Nat.add_sub_cancel m 1⟩)
          (fun s' hs' ↦ ?_)
        have hs1 := (Finset.mem_Icc.mp hs').1
        have hs2 := (Finset.mem_Icc.mp hs').2
        have hm1 : (s' - 1) + 1 = s' := by omega
        have hrem : t + 1 - s' = t - (s' - 1) := by omega
        rw [hm1, hrem]
        have hpow_c : (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t + 1) =
            (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ s' *
              (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t - (s' - 1)) := by
          rw [← pow_add, show s' + (t - (s' - 1)) = t + 1 by omega]
        rw [hpow_c]
        dsimp [r, q]
        have hmul1 : (g * maxSiteDecaySum Λ α * Real.exp η) ^ s' *
            (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ s' =
            (2 * β * g * maxSiteDecaySum Λ α * Real.exp (2 * β * g * (k : ℝ) + η)) ^ s' := by
          rw [← mul_pow, Real.exp_add]; ring
        have hmul2 : (g * ((k : ℝ) * Real.exp η / η)) ^ (t - (s' - 1)) *
            (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t - (s' - 1)) =
            (2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η) ^ (t - (s' - 1)) := by
          rw [← mul_pow, Real.exp_add]; ring
        calc (s' : ℝ) * (s' : ℝ) ^ α * (g * maxSiteDecaySum Λ α * Real.exp η) ^ s' *
              (g * ((k : ℝ) * Real.exp η / η)) ^ (t - (s' - 1)) *
              ((2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ s' *
                (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t - (s' - 1)))
            = (s' : ℝ) * (s' : ℝ) ^ α *
                ((g * maxSiteDecaySum Λ α * Real.exp η) ^ s' *
                  (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ s') *
                ((g * ((k : ℝ) * Real.exp η / η)) ^ (t - (s' - 1)) *
                  (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t - (s' - 1))) := by ring
          _ = _ := by rw [hmul1, hmul2]
      have hexp_xy : Real.exp (2 * β * g * (X.card : ℝ)) * Real.exp (η * (X.card : ℝ) / (k : ℝ)) ≤
          Real.exp ((2 * β * g * (k : ℝ) + η) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hxy_le : (X.card : ℝ) ≤ ((X.card + Y.card : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_right X.card Y.card
        calc 2 * β * g * (X.card : ℝ) + η * (X.card : ℝ) / (k : ℝ)
            = (2 * β * g * (k : ℝ) + η) * (X.card : ℝ) / (k : ℝ) := by
              field_simp [hk_pos_r.ne']
          _ ≤ (2 * β * g * (k : ℝ) + η) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ) := by gcongr
      calc ‖Fterm (t + 1)‖
          ≤ Z ^ 2 * (2 * ‖OX‖ * ‖OY‖ * Real.exp (2 * β * g * (X.card : ℝ)) *
              (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t + 1) *
              (((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
                (maxSiteDecaySum Λ α)⁻¹ * Real.exp (η * (X.card : ℝ) / (k : ℝ)) *
                ∑ s' ∈ Finset.Icc 1 (t + 1),
                  (s' : ℝ) * (s' : ℝ) ^ α * (g * maxSiteDecaySum Λ α * Real.exp η) ^ s' *
                    (g * ((k : ℝ) * Real.exp η / η)) ^ (t + 1 - s'))) :=
            hF_norm.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hchain (by positivity)) (sq_nonneg Z))
        _ = Z ^ 2 * (2 * ‖OX‖ * ‖OY‖ *
              (Real.exp (2 * β * g * (X.card : ℝ)) * Real.exp (η * (X.card : ℝ) / (k : ℝ))) *
              ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
              (maxSiteDecaySum Λ α)⁻¹ *
              ((∑ s' ∈ Finset.Icc 1 (t + 1),
                (s' : ℝ) * (s' : ℝ) ^ α * (g * maxSiteDecaySum Λ α * Real.exp η) ^ s' *
                  (g * ((k : ℝ) * Real.exp η / η)) ^ (t + 1 - s')) *
                (2 * β * Real.exp (2 * β * g * (k : ℝ))) ^ (t + 1))) := by ring
        _ ≤ Z ^ 2 * (A₀ * ∑ m ∈ Finset.range (t + 1),
              ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1) * q ^ (t - m)) := by
            rw [hIcc_eq]
            have hA₀_le : 2 * ‖OX‖ * ‖OY‖ *
                (Real.exp (2 * β * g * (X.card : ℝ)) * Real.exp (η * (X.card : ℝ) / (k : ℝ))) *
                ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
                (maxSiteDecaySum Λ α)⁻¹ ≤ A₀ := by
              dsimp only [A₀]
              have h1 : 2 * ‖OX‖ * ‖OY‖ *
                  (Real.exp (2 * β * g * (X.card : ℝ)) *
                    Real.exp (η * (X.card : ℝ) / (k : ℝ))) *
                  ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
                  (maxSiteDecaySum Λ α)⁻¹ =
                  (2 * ‖OX‖ * ‖OY‖ *
                    ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
                    (maxSiteDecaySum Λ α)⁻¹) *
                  (Real.exp (2 * β * g * (X.card : ℝ)) *
                    Real.exp (η * (X.card : ℝ) / (k : ℝ))) := by ring
              have h2 : 2 * ‖OX‖ * ‖OY‖ *
                  ((X.card : ℝ) * (Y.card : ℝ) *
                    Real.exp ((2 * β * g * (k : ℝ) + η) *
                      ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) /
                    (1 + (setDist X Y : ℝ)) ^ α) * (maxSiteDecaySum Λ α)⁻¹ =
                  (2 * ‖OX‖ * ‖OY‖ *
                    ((X.card : ℝ) * (Y.card : ℝ) / (1 + (setDist X Y : ℝ)) ^ α) *
                    (maxSiteDecaySum Λ α)⁻¹) *
                  Real.exp ((2 * β * g * (k : ℝ) + η) *
                    ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) := by ring
              rw [h1, h2]
              exact mul_le_mul_of_nonneg_left hexp_xy (by positivity)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hA₀_le (Finset.sum_nonneg fun m _ ↦ by positivity))
              (sq_nonneg Z)
        _ = Z ^ 2 * Bterm (t + 1) := by
            dsimp only [Bterm, G]
            rw [Finset.mul_sum]
            refine congrArg (Z ^ 2 * ·) (Finset.sum_congr rfl fun m _ ↦ by ring)
  have hSumm_B : Summable Bterm := by
    rw [← summable_nat_add_iff 1]
    let eqv : (Σ t : ℕ, Fin (t + 1)) ≃ ℕ × ℕ :=
      { toFun := fun p ↦ (p.2.1, p.1 - p.2.1)
        invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
        left_inv := fun p ↦ by
          have h1 : p.2.1 + (p.1 - p.2.1) = p.1 := Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.2.2)
          exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
        right_inv := fun p ↦ Prod.ext rfl (Nat.add_sub_cancel_left p.1 p.2) }
    have hsigma : Summable fun t : ℕ ↦ ∑' j : Fin (t + 1), G j.1 (t - j.1) :=
      (eqv.summable_iff.mpr hSumm_G).sigma
    refine (summable_congr fun t ↦ ?_).mp hsigma
    dsimp only [Bterm]
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun m ↦ G m (t - m)) (t + 1)]
  rw [clusterExpansion_corFun_eq hX hY hk β OX OY, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg Z)]
  have htsum_B : (∑' s : ℕ, Bterm s) ≤
      A₀ * (1 - q)⁻¹ * seriesUpperBound α r := by
    rw [hSumm_B.tsum_eq_zero_add]
    have hB0 : Bterm 0 = 0 := rfl
    rw [hB0, zero_add]
    have hprod := real_tsum_antidiagonal_eq_tsum_prod (G := G) (fun _ _ ↦ by positivity) hSumm_G
    rw [show (∑' t : ℕ, Bterm (t + 1)) = ∑' t : ℕ, ∑ m ∈ Finset.range (t + 1), G m (t - m) from rfl,
      hprod]
    calc ∑' m : ℕ, ∑' n : ℕ, G m n
        = ∑' m : ℕ, (A₀ * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1))) *
            (∑' n : ℕ, q ^ n) := tsum_congr fun m ↦ tsum_mul_left
      _ = (∑' m : ℕ, A₀ * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1))) *
            (1 - q)⁻¹ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hq_nn hq]
      _ = A₀ * (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ α * r ^ (m + 1)) *
            (1 - q)⁻¹ := by rw [tsum_mul_left]
      _ ≤ A₀ * seriesUpperBound α r * (1 - q)⁻¹ := by gcongr; exact hser.2
      _ = A₀ * (1 - q)⁻¹ * seriesUpperBound α r := by ring
  have htsum_norm : ‖∑' s : ℕ, Fterm s‖ ≤ Z ^ 2 * (A₀ * (1 - q)⁻¹ * seriesUpperBound α r) := by
    have hSumm_F : Summable (fun s ↦ ‖Fterm s‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_bound (hSumm_B.mul_left (Z ^ 2))
    calc ‖∑' s : ℕ, Fterm s‖
        ≤ ∑' s : ℕ, ‖Fterm s‖ := norm_tsum_le_tsum_norm hSumm_F
      _ ≤ ∑' s : ℕ, Z ^ 2 * Bterm s := hSumm_F.tsum_le_tsum hF_bound (hSumm_B.mul_left (Z ^ 2))
      _ = Z ^ 2 * ∑' s : ℕ, Bterm s := tsum_mul_left
      _ ≤ Z ^ 2 * (A₀ * (1 - q)⁻¹ * seriesUpperBound α r) := by gcongr
  calc (Z ^ 2)⁻¹ * ‖∑' s : ℕ, Fterm s‖
      ≤ (Z ^ 2)⁻¹ * (Z ^ 2 * (A₀ * (1 - q)⁻¹ * seriesUpperBound α r)) :=
        mul_le_mul_of_nonneg_left htsum_norm (by positivity)
    _ = A₀ * (1 - q)⁻¹ * seriesUpperBound α r := by
        rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hZ_pos).ne', one_mul]
    _ ≤ 2 * (1 - q)⁻¹ * seriesUpperBound α r * ‖OX‖ * ‖OY‖ *
          ((X.card : ℝ) * (Y.card : ℝ) *
            Real.exp ((2 * β * g * (k : ℝ) + η) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) /
            (1 + (setDist X Y : ℝ)) ^ α) := by
        have hu_inv : (maxSiteDecaySum Λ α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge1
        calc A₀ * (1 - q)⁻¹ * seriesUpperBound α r
            ≤ (2 * ‖OX‖ * ‖OY‖ *
                ((X.card : ℝ) * (Y.card : ℝ) *
                  Real.exp ((2 * β * g * (k : ℝ) + η) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) /
                  (1 + (setDist X Y : ℝ)) ^ α) * 1) *
                (1 - q)⁻¹ * seriesUpperBound α r := by
              have hser_nn := seriesUpperBound_nonneg (α := α) hr_nn hr
              have h1q_nn : 0 ≤ (1 - q)⁻¹ := (sub_pos.mpr hq).le |> inv_nonneg.mpr
              dsimp only [A₀]
              gcongr
          _ = _ := by ring

end MasterClustering

end Papers.arxiv_2404_04172
