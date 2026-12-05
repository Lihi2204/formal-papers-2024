module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Sawicki, "Compactness in Lorentz
   sequence spaces", arXiv:2406.09565, https://arxiv.org/abs/2406.09565. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09565.Basic
public import TauCeti.Topology.Order.DecreasingRearrangement

import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries

/-!
# Optimal Decreasing Rearrangement and Lorentz Norm Realization

This module formalizes Section 2 (Theorem 2.2, the notice on the asymptotic behavior of
`|a (σ n)|`, and Cases 1 and 2) of Paweł Sawicki's paper *Compactness in Lorentz sequence spaces*
(`arXiv:2406.09565`), using `0`-indexed sequences `ℕ → ℝ` and standard Lean axioms.

## Main declarations

* `sum_comp_le_sum_of_antitone_perm`, `sum_range_comp_le_sum_range_of_antitone`, and
  `eLorentzPermSum_le_of_antitone`: finite and infinite rearrangement inequalities showing that
  any nonincreasing rearrangement covering the support maximizes the weighted Lorentz sum.
* `LorentzSeq.norm_rpow_eq_tsum_of_antitone` and `LorentzSeq.norm_eq_tsum_rpow_of_antitone`:
  norm realization for any nonincreasing injection covering the support of `a : LorentzSeq p hp w`.
* `finite_setOf_le_abs`, `optimalRearrangement`, `optimalRearrangement_antitone`,
  `mem_range_optimalRearrangement_of_ne_zero`, and
  `abs_optimalRearrangement_eq_decreasingRearrangement`: greedy construction of the canonical
  nonincreasing rearrangement on `LorentzSeq` and its identification with
  `TauCeti.decreasingRearrangement`.
* `norm_rpow_eq_tsum_optimalRearrangement`, `norm_eq_tsum_rpow_optimalRearrangement`,
  `norm_rpow_eq_tsum_decreasingRearrangement`, `exists_embedding_norm_eq`, and
  `exists_antitone_embedding_norm_eq`: Sawicki's Theorem 2.2 (`basicth2`).
* `not_memLorentzSeq_of_antitone_not_tendsto_zero`, `memLorentzSeq_of_memℓp_and_tendsto`,
  `memLorentzSeq_of_antitone_summable`, `case1_harmonic_memLorentzSeq`, `case1_harmonic_norm`,
  and `case2_invSqrt_not_memLorentzSeq`: Section 2 notice and counterexamples.
-/

public section

namespace Papers.arxiv_2406_09565

open Filter Finset
open scoped NNReal ENNReal

/-! ### Finite and infinite rearrangement inequalities -/

private theorem sum_comp_le_sum_of_antitone_fin_perm :
    ∀ {n : ℕ} {c w : Fin n → ℝ}, Antitone c → Antitone w → (τ : Equiv.Perm (Fin n)) →
      ∑ i : Fin n, c (τ i) * w i ≤ ∑ i : Fin n, c i * w i
  | 0, _, _, _, _, _ => by simp
  | n + 1, c, w, hc, hw, τ => by
    let m : Fin (n + 1) := Fin.last n
    let k : Fin (n + 1) := τ m
    let l : Fin (n + 1) := τ.symm m
    let τ' : Equiv.Perm (Fin (n + 1)) := τ * Equiv.swap l m
    have hτ'_m : τ' m = m := by
      simp [τ', Equiv.Perm.mul_apply, l]
    have hτ'_le : ∑ i : Fin (n + 1), c (τ i) * w i ≤ ∑ i : Fin (n + 1), c (τ' i) * w i := by
      by_cases hlm : l = m
      · have hτ_eq : τ' = τ := by
          ext i
          simp [τ', hlm]
        rw [hτ_eq]
      · have hτ'_l : τ' l = k := by
          simp [τ', Equiv.Perm.mul_apply, k]
        have hτ_l : τ l = m := by simp [l]
        let s : Finset (Fin (n + 1)) := Finset.univ
        have hm : m ∈ s := Finset.mem_univ m
        have hl : l ∈ s.erase m := Finset.mem_erase.mpr ⟨hlm, Finset.mem_univ l⟩
        have hsum_eq : ∀ f : Equiv.Perm (Fin (n + 1)),
            ∑ i : Fin (n + 1), c (f i) * w i =
              c (f m) * w m + c (f l) * w l +
                ∑ i ∈ (s.erase m).erase l, c (f i) * w i := fun f ↦ by
          change ∑ i ∈ s, c (f i) * w i = _
          rw [← Finset.add_sum_erase s _ hm, ← Finset.add_sum_erase (s.erase m) _ hl, add_assoc]
        have hrest :
            ∑ i ∈ (s.erase m).erase l, c (τ' i) * w i =
              ∑ i ∈ (s.erase m).erase l, c (τ i) * w i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hil : i ≠ l := (Finset.mem_erase.mp hi).1
          have him : i ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hil him]
        have hck : c m ≤ c k := hc (Fin.le_last k)
        have hwl : w m ≤ w l := hw (Fin.le_last l)
        have hdiff : 0 ≤ (c k - c m) * (w l - w m) :=
          mul_nonneg (sub_nonneg.mpr hck) (sub_nonneg.mpr hwl)
        rw [hsum_eq τ, hsum_eq τ', hrest, hτ'_m, hτ'_l, hτ_l]
        change c k * w m + c m * w l + _ ≤ c m * w m + c k * w l + _
        linarith
    have hlt_cast : ∀ j : Fin n, (τ' j.castSucc : ℕ) < n := by
      intro j
      have hne : τ' j.castSucc ≠ m := by
        intro heq
        have hj : j.castSucc = m := τ'.injective (heq.trans hτ'_m.symm)
        have hlt : (j : ℕ) < n := j.isLt
        have heq_val : (j : ℕ) = n := by simpa [m] using congrArg Fin.val hj
        omega
      have hle : (τ' j.castSucc : ℕ) ≤ n := Nat.le_of_lt_succ (τ' j.castSucc).isLt
      have hne_val : (τ' j.castSucc : ℕ) ≠ n := fun h ↦ hne (Fin.ext (by simpa [m] using h))
      omega
    have hlt_symm : ∀ j : Fin n, (τ'.symm j.castSucc : ℕ) < n := by
      intro j
      have hsymm_m : τ'.symm m = m := τ'.symm_apply_eq.mpr hτ'_m.symm
      have hne : τ'.symm j.castSucc ≠ m := by
        intro heq
        have hj : j.castSucc = m := τ'.symm.injective (heq.trans hsymm_m.symm)
        have hlt : (j : ℕ) < n := j.isLt
        have heq_val : (j : ℕ) = n := by simpa [m] using congrArg Fin.val hj
        omega
      have hle : (τ'.symm j.castSucc : ℕ) ≤ n := Nat.le_of_lt_succ (τ'.symm j.castSucc).isLt
      have hne_val : (τ'.symm j.castSucc : ℕ) ≠ n := fun h ↦ hne (Fin.ext (by simpa [m] using h))
      omega
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun j ↦ ⟨(τ' j.castSucc : ℕ), hlt_cast j⟩
        invFun := fun j ↦ ⟨(τ'.symm j.castSucc : ℕ), hlt_symm j⟩
        left_inv := fun j ↦ by
          apply Fin.ext
          have hcast :
              (⟨(τ' j.castSucc : ℕ), hlt_cast j⟩ : Fin n).castSucc = τ' j.castSucc :=
            Fin.ext rfl
          simp only [hcast, Equiv.symm_apply_apply]
          rfl
        right_inv := fun j ↦ by
          apply Fin.ext
          have hcast :
              (⟨(τ'.symm j.castSucc : ℕ), hlt_symm j⟩ : Fin n).castSucc = τ'.symm j.castSucc :=
            Fin.ext rfl
          simp only [hcast, Equiv.apply_symm_apply]
          rfl }
    have hc_cast : Antitone (fun j : Fin n ↦ c j.castSucc) :=
      fun _ _ hij ↦ hc (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hw_cast : Antitone (fun j : Fin n ↦ w j.castSucc) :=
      fun _ _ hij ↦ hw (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hIH := sum_comp_le_sum_of_antitone_fin_perm hc_cast hw_cast σ
    have hcast_σ : ∀ j : Fin n, (σ j).castSucc = τ' j.castSucc := fun j ↦ Fin.ext rfl
    have hτ'_id : ∑ i : Fin (n + 1), c (τ' i) * w i ≤ ∑ i : Fin (n + 1), c i * w i := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      change (∑ j : Fin n, c (τ' j.castSucc) * w j.castSucc) + c (τ' m) * w m ≤
        (∑ j : Fin n, c j.castSucc * w j.castSucc) + c m * w m
      rw [hτ'_m]
      refine add_le_add ?_ le_rfl
      simpa only [hcast_σ] using hIH
    exact hτ'_le.trans hτ'_id

/-- Finite Hardy–Littlewood rearrangement inequality for permutations of `Fin n`: for two
antitone sequences `c, w : ℕ → ℝ`, the unpermuted sum maximizes `∑ i : Fin n, c (τ i) * w i`. -/
theorem sum_comp_le_sum_of_antitone_perm {c w : ℕ → ℝ} (hc : Antitone c) (hw : Antitone w)
    {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, c (τ i) * w i ≤ ∑ i : Fin n, c i * w i :=
  sum_comp_le_sum_of_antitone_fin_perm
    (hc.comp_monotone Fin.val_strictMono.monotone)
    (hw.comp_monotone Fin.val_strictMono.monotone) τ

private theorem le_orderEmbOfFin {s : Finset ℕ} {n : ℕ} (hcard : s.card = n) (i : Fin n) :
    (i : ℕ) ≤ s.orderEmbOfFin hcard i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have hlt : s.orderEmbOfFin hcard ⟨k, hk'⟩ < s.orderEmbOfFin hcard ⟨k + 1, hk⟩ :=
      (s.orderEmbOfFin hcard).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)

private theorem sum_fin_comp_le_sum_range_of_antitone {c w : ℕ → ℝ} (hc : Antitone c)
    (hw : Antitone w) (hw0 : ∀ i : ℕ, 0 ≤ w i) {n : ℕ} (ξ : Fin n ↪ ℕ) :
    ∑ i : Fin n, c (ξ i) * w i ≤ ∑ i ∈ Finset.range n, c i * w i := by
  let S : Finset ℕ := Finset.univ.image ξ
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ ξ.injective, Finset.card_fin]
  let e : Fin n ≃o S := S.orderIsoOfFin hS_card
  let g : Fin n → S := fun i ↦ ⟨ξ i, Finset.mem_image_of_mem ξ (Finset.mem_univ i)⟩
  have hg_inj : Function.Injective g := fun i j h ↦
    ξ.injective (congrArg Subtype.val h)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg_inj, by simp [Fintype.card_coe, hS_card]⟩
  let φ : Fin n ≃ S := Equiv.ofBijective g hg_bij
  let τ : Equiv.Perm (Fin n) := φ.trans e.toEquiv.symm
  have heτ : ∀ i : Fin n, (e (τ i) : ℕ) = ξ i := fun i ↦ by
    simp [τ, φ, g]
  have he_ant : Antitone (fun k : Fin n ↦ c (e k : ℕ)) :=
    fun _ _ hij ↦ hc (Subtype.coe_le_coe.mpr (e.monotone hij))
  have hw_ant : Antitone (fun k : Fin n ↦ w k) :=
    hw.comp_monotone Fin.val_strictMono.monotone
  have hperm := sum_comp_le_sum_of_antitone_fin_perm he_ant hw_ant τ
  have he_ge : ∀ k : Fin n, (k : ℕ) ≤ (e k : ℕ) := by
    intro k
    have hval : (e k : ℕ) = S.orderEmbOfFin hS_card k := rfl
    rw [hval]
    exact le_orderEmbOfFin hS_card k
  calc
    ∑ i : Fin n, c (ξ i) * w i
      = ∑ i : Fin n, c (e (τ i) : ℕ) * w i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [heτ i]
    _ ≤ ∑ i : Fin n, c (e i : ℕ) * w i := hperm
    _ ≤ ∑ i : Fin n, c i * w i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hc (he_ge i)) (hw0 i)
    _ = ∑ i ∈ Finset.range n, c i * w i := Fin.sum_univ_eq_sum_range (fun i ↦ c i * w i) n

/-- Finite Hardy–Littlewood rearrangement inequality for an arbitrary injection `ξ : ℕ ↪ ℕ`. -/
theorem sum_range_comp_le_sum_range_of_antitone {c w : ℕ → ℝ} (hc : Antitone c)
    (hw : Antitone w) (hw0 : ∀ i : ℕ, 0 ≤ w i) (n : ℕ) (ξ : ℕ ↪ ℕ) :
    ∑ i ∈ Finset.range n, c (ξ i) * w i ≤ ∑ i ∈ Finset.range n, c i * w i := by
  let ξ' : Fin n ↪ ℕ := ⟨fun i ↦ ξ i, fun _ _ h ↦ Fin.ext (ξ.injective h)⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ c (ξ i) * w i) n]
  exact sum_fin_comp_le_sum_range_of_antitone hc hw hw0 ξ'

/-- Infinite rearrangement inequality: if `σ : ℕ ↪ ℕ` makes `|a (σ i)|` nonincreasing and covers
all nonzero entries of `a`, then `σ` maximizes `eLorentzPermSum a p w` among all injections. -/
theorem eLorentzPermSum_le_of_antitone {a : ℕ → ℝ} {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw0 : ∀ i : ℕ, 0 ≤ w i) (hw : Antitone w) {σ : ℕ ↪ ℕ}
    (hσ : Antitone (fun i : ℕ ↦ |a (σ i)|)) (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ)
    (ψ : ℕ ↪ ℕ) :
    eLorentzPermSum a p w ψ ≤ eLorentzPermSum a p w σ := by
  classical
  rw [eLorentzPermSum_def, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by positivity) (hw0 i)]
  let s : Finset ℕ := (Finset.range n).filter (fun i ↦ a (ψ i) ≠ 0)
  have hsum_s : ∑ i ∈ Finset.range n, |a (ψ i)| ^ p * w i =
      ∑ i ∈ s, |a (ψ i)| ^ p * w i := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i ↦ a (ψ i) ≠ 0)]
    have hzero : ∑ i ∈ (Finset.range n).filter (fun i ↦ ¬ a (ψ i) ≠ 0),
        |a (ψ i)| ^ p * w i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hai : a (ψ i) = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hai, Real.zero_rpow hp.ne']
    rw [hzero, add_zero]
  let k : ℕ := s.card
  let e : Fin k ↪o ℕ := s.orderEmbOfFin rfl
  have hsum_e : ∑ i ∈ s, |a (ψ i)| ^ p * w i = ∑ j : Fin k, |a (ψ (e j))| ^ p * w (e j) := by
    have himg : Finset.univ.image e = s := Finset.image_orderEmbOfFin_univ s rfl
    rw [← himg, Finset.sum_image]
    intro x _ y _ hxy
    exact e.injective hxy
  have hmem_range : ∀ j : Fin k, ∃ m : ℕ, σ m = ψ (e j) := fun j ↦ by
    have hj : e j ∈ s := Finset.orderEmbOfFin_mem s rfl j
    exact hcov (ψ (e j)) (Finset.mem_filter.mp hj).2
  let ξ : Fin k ↪ ℕ :=
    ⟨fun j ↦ Classical.choose (hmem_range j), fun j₁ j₂ h ↦ by
      have h1 : σ (Classical.choose (hmem_range j₁)) = ψ (e j₁) :=
        Classical.choose_spec (hmem_range j₁)
      have h2 : σ (Classical.choose (hmem_range j₂)) = ψ (e j₂) :=
        Classical.choose_spec (hmem_range j₂)
      dsimp only at h
      have hψ : ψ (e j₁) = ψ (e j₂) := by rw [← h1, ← h2, h]
      exact e.injective (ψ.injective hψ)⟩
  have hξ_spec : ∀ j : Fin k, σ (ξ j) = ψ (e j) := fun j ↦
    Classical.choose_spec (hmem_range j)
  have hc_ant : Antitone (fun i : ℕ ↦ |a (σ i)| ^ p) := fun i j hij ↦
    Real.rpow_le_rpow (abs_nonneg _) (hσ hij) hp.le
  have hle_range : ∑ i ∈ Finset.range n, |a (ψ i)| ^ p * w i ≤
      ∑ i ∈ Finset.range k, |a (σ i)| ^ p * w i := by
    calc
      ∑ i ∈ Finset.range n, |a (ψ i)| ^ p * w i
        = ∑ j : Fin k, |a (ψ (e j))| ^ p * w (e j) := hsum_s.trans hsum_e
      _ ≤ ∑ j : Fin k, |a (ψ (e j))| ^ p * w j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hw (le_orderEmbOfFin rfl j)) (by positivity)
      _ = ∑ j : Fin k, |a (σ (ξ j))| ^ p * w j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hξ_spec j]
      _ ≤ ∑ i ∈ Finset.range k, |a (σ i)| ^ p * w i :=
          sum_fin_comp_le_sum_range_of_antitone hc_ant hw hw0 ξ
  exact (ENNReal.ofReal_le_ofReal hle_range).trans (sum_range_le_eLorentzPermSum a p hw0 σ k)

/-- If `σ : ℕ ↪ ℕ` makes `|a (σ i)|` nonincreasing and covers all nonzero entries of `a`, then
`eLorentzNorm p w a ^ p = eLorentzPermSum a p w σ`. -/
theorem eLorentzNorm_rpow_eq_eLorentzPermSum_of_antitone {a : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    {w : ℕ → ℝ} (hw0 : ∀ i : ℕ, 0 ≤ w i) (hw : Antitone w) {σ : ℕ ↪ ℕ}
    (hσ : Antitone (fun i : ℕ ↦ |a (σ i)|)) (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ) :
    eLorentzNorm p w a ^ p = eLorentzPermSum a p w σ := by
  rw [eLorentzNorm_rpow_eq_iSup_embedding hp]
  exact le_antisymm
    (iSup_le fun ψ ↦ eLorentzPermSum_le_of_antitone hp hw0 hw hσ hcov ψ)
    (le_iSup (fun ψ : ℕ ↪ ℕ ↦ eLorentzPermSum a p w ψ) σ)

/-- If `σ : ℕ ↪ ℕ` makes `|a (σ i)|` nonincreasing and covers all nonzero entries of `a`, then
`eLorentzNorm p w a = (eLorentzPermSum a p w σ) ^ (1 / p)`. -/
theorem eLorentzNorm_eq_eLorentzPermSum_rpow_of_antitone {a : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    {w : ℕ → ℝ} (hw0 : ∀ i : ℕ, 0 ≤ w i) (hw : Antitone w) {σ : ℕ ↪ ℕ}
    (hσ : Antitone (fun i : ℕ ↦ |a (σ i)|)) (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ) :
    eLorentzNorm p w a = eLorentzPermSum a p w σ ^ (1 / p) := by
  rw [← eLorentzNorm_rpow_eq_eLorentzPermSum_of_antitone hp hw0 hw hσ hcov, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one]

namespace LorentzSeq

variable {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}

/-- On `LorentzSeq p hp w`, any injection `σ : ℕ ↪ ℕ` making `|a (σ i)|` nonincreasing and
covering all nonzero entries of `a` attains `‖a‖ ^ p`. -/
theorem norm_rpow_eq_tsum_of_antitone (a : LorentzSeq p hp w) {σ : ℕ ↪ ℕ}
    (hσ : Antitone (fun i : ℕ ↦ |a (σ i)|)) (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ) :
    ‖a‖ ^ p = ∑' i : ℕ, |a (σ i)| ^ p * w i := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hofReal : ENNReal.ofReal (‖a‖ ^ p) = ENNReal.ofReal (∑' i : ℕ, |a (σ i)| ^ p * w i) := by
    rw [← eLorentzNorm_rpow_eq_ofReal_norm_rpow a,
      ← eLorentzPermSum_eq_of_summable w.nonneg (a.summable_embedding σ)]
    exact eLorentzNorm_rpow_eq_eLorentzPermSum_of_antitone hp_pos w.nonneg w.antitone hσ hcov
  exact (ENNReal.ofReal_eq_ofReal_iff (Real.rpow_nonneg (norm_nonneg a) p)
    (tsum_nonneg fun i ↦ mul_nonneg (by positivity) (w.nonneg i))).mp hofReal

/-- On `LorentzSeq p hp w`, any injection `σ : ℕ ↪ ℕ` making `|a (σ i)|` nonincreasing and
covering all nonzero entries of `a` attains `‖a‖`. -/
theorem norm_eq_tsum_rpow_of_antitone (a : LorentzSeq p hp w) {σ : ℕ ↪ ℕ}
    (hσ : Antitone (fun i : ℕ ↦ |a (σ i)|)) (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ) :
    ‖a‖ = (∑' i : ℕ, |a (σ i)| ^ p * w i) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  calc
    ‖a‖ = (‖a‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = (∑' i : ℕ, |a (σ i)| ^ p * w i) ^ (1 / p) := by
      rw [a.norm_rpow_eq_tsum_of_antitone hσ hcov]

/-- The absolute values of a sequence in `LorentzSeq p hp w` are bounded above. -/
theorem bddAbove_range_abs (a : LorentzSeq p hp w) :
    BddAbove (Set.range fun i : ℕ ↦ |a i|) :=
  ⟨‖a‖, by rintro _ ⟨i, rfl⟩; exact a.abs_apply_le_norm i⟩

end LorentzSeq

/-! ### Superlevel finiteness, greedy rearrangement, and Theorem 2.2 -/

/-- If `MemLorentzSeq p w a` for a weight sequence `w` and `0 < p`, then for every `d > 0` only
finitely many coordinates satisfy `d ≤ |a j|`. -/
theorem finite_setOf_le_abs_of_memLorentzSeq {p : ℝ} (hp : 0 < p) {w : WeightSequence}
    {a : ℕ → ℝ} (ha : MemLorentzSeq p w a) {d : ℝ} (hd : 0 < d) :
    {j : ℕ | d ≤ |a j|}.Finite := by
  by_contra hinf
  have hp_nonneg : 0 ≤ p := hp.le
  have hbound : ∃ C : ℝ, ∀ (σ : Equiv.Perm ℕ) (s : Finset ℕ),
      ∑ i ∈ s, |a (σ i)| ^ p * w i ≤ C :=
    (memLorentzSeq_iff_exists_finset_le hp w.nonneg).mp ha
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨n, hn⟩ := w.exists_sum_gt (C / d ^ p)
  have hdp : 0 < d ^ p := Real.rpow_pos_of_pos hd p
  have hn_mul : C < d ^ p * ∑ i ∈ Finset.range n, w i := (div_lt_iff₀' hdp).mp hn
  obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf n
  let e : Fin n ↪ ℕ := (t.orderEmbOfFin ht_card).toEmbedding
  let M : ℕ := t.sup id + 1
  let σ : ℕ ↪ ℕ :=
    ⟨fun i ↦ if h : i < n then e ⟨i, h⟩ else M + i, fun i j hij ↦ by
      by_cases hi : i < n <;> by_cases hj : j < n
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact congrArg Fin.val (e.injective hij)
      · simp only [hi, hj, ↓reduceDIte] at hij
        have he_mem : e ⟨i, hi⟩ ∈ t := Finset.orderEmbOfFin_mem t ht_card ⟨i, hi⟩
        have he_lt : e ⟨i, hi⟩ < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) he_mem)
        omega
      · simp only [hi, hj, ↓reduceDIte] at hij
        have he_mem : e ⟨j, hj⟩ ∈ t := Finset.orderEmbOfFin_mem t ht_card ⟨j, hj⟩
        have he_lt : e ⟨j, hj⟩ < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) he_mem)
        omega
      · simp only [hi, hj, ↓reduceDIte] at hij
        omega⟩
  obtain ⟨τ, hτ⟩ := exists_perm_eqOn_range σ n
  have hsum_le : d ^ p * ∑ i ∈ Finset.range n, w i ≤
      ∑ i ∈ Finset.range n, |a (τ i)| ^ p * w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hτi : τ i = e ⟨i, hi_lt⟩ := by
      rw [hτ i hi_lt]
      change (if h : i < n then e ⟨i, h⟩ else M + i) = e ⟨i, hi_lt⟩
      split_ifs
      rfl
    have hmem_t : τ i ∈ t := by
      rw [hτi]
      exact Finset.orderEmbOfFin_mem t ht_card ⟨i, hi_lt⟩
    have hd_le : d ≤ |a (τ i)| := ht_sub hmem_t
    have hrpow_le : d ^ p ≤ |a (τ i)| ^ p := Real.rpow_le_rpow hd.le hd_le hp_nonneg
    exact mul_le_mul_of_nonneg_right hrpow_le (w.nonneg i)
  exact (lt_of_le_of_lt hsum_le (lt_of_le_of_lt (hC τ (Finset.range n)) hn_mul)).false

/-- For any `a : LorentzSeq p hp w` and `d > 0`, only finitely many indices satisfy `d ≤ |a j|`. -/
theorem finite_setOf_le_abs {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence} (a : LorentzSeq p hp w)
    {d : ℝ} (hd : 0 < d) :
    {j : ℕ | d ≤ |a j|}.Finite :=
  finite_setOf_le_abs_of_memLorentzSeq (zero_lt_one.trans_le hp) a.mem_lorentz hd

/-- The absolute values of `a : LorentzSeq p hp w` tend to `0` along `cofinite`. -/
theorem tendsto_abs_cofinite_zero {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    Tendsto (fun n : ℕ ↦ |a n|) cofinite (nhds 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun n ↦ ?_, fun ε hε ↦ ?_⟩
  · exact hb.trans_le (abs_nonneg _)
  · simpa only [Filter.eventually_cofinite, not_lt] using finite_setOf_le_abs a hε

/-- Every `a : LorentzSeq p hp w` converges to `0` at infinity. -/
theorem LorentzSeq.tendsto_zero {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    Tendsto a atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  change Tendsto (fun n : ℕ ↦ |a n|) atTop (nhds 0)
  simpa only [Nat.cofinite_eq_atTop] using tendsto_abs_cofinite_zero a

private theorem exists_greedyNext {a : ℕ → ℝ} (ha : ∀ d : ℝ, 0 < d → {j : ℕ | d ≤ |a j|}.Finite)
    (prev : Finset ℕ) :
    ∃ k : ℕ, k ∉ prev ∧ ∀ j ∉ prev, |a j| ≤ |a k| := by
  classical
  by_cases hne : ∃ j ∉ prev, a j ≠ 0
  · obtain ⟨j₀, hj₀_prev, hj₀_ne⟩ := hne
    let d : ℝ := |a j₀|
    have hd : 0 < d := abs_pos.mpr hj₀_ne
    have hfin := ha d hd
    let S : Finset ℕ := hfin.toFinset.filter (· ∉ prev)
    have hj₀S : j₀ ∈ S :=
      Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (Set.mem_ofPred_eq.mpr le_rfl), hj₀_prev⟩
    let M : ℝ := (S.image (fun j ↦ |a j|)).max' (Finset.image_nonempty.mpr ⟨j₀, hj₀S⟩)
    have hk_mem : M ∈ S.image (fun j ↦ |a j|) :=
      Finset.max'_mem (S.image (fun j ↦ |a j|)) (Finset.image_nonempty.mpr ⟨j₀, hj₀S⟩)
    obtain ⟨k, hkS, hkM⟩ := Finset.mem_image.mp hk_mem
    refine ⟨k, (Finset.mem_filter.mp hkS).2, fun j hj_prev ↦ ?_⟩
    by_cases hdj : d ≤ |a j|
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hdj, hj_prev⟩
      have hj_le : |a j| ≤ M :=
        Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j ↦ |a j|) hjS)
      exact hj_le.trans_eq hkM.symm
    · have hjd : |a j| < d := not_le.mp hdj
      have hdM : d ≤ M := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j ↦ |a j|) hj₀S)
      exact (hjd.le.trans hdM).trans_eq hkM.symm
  · push Not at hne
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset prev
    refine ⟨k, hk, fun j hj_prev ↦ ?_⟩
    simp [hne j hj_prev, hne k hk]

private noncomputable def greedyStep (a : ℕ → ℝ) (prev : Finset ℕ) : ℕ :=
  sInf {k : ℕ | k ∉ prev ∧ ∀ j ∉ prev, |a j| ≤ |a k|}

private noncomputable def greedyPrefix (a : ℕ → ℝ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => greedyStep a (greedyPrefix a n).toFinset :: greedyPrefix a n

private noncomputable def greedySeq (a : ℕ → ℝ) (n : ℕ) : ℕ :=
  greedyStep a (greedyPrefix a n).toFinset

private theorem greedyPrefix_toFinset (a : ℕ → ℝ) (n : ℕ) :
    (greedyPrefix a n).toFinset = (Finset.range n).image (greedySeq a) := by
  induction n with
  | zero => simp [greedyPrefix]
  | succ n ih =>
    have hhead : greedyStep a (greedyPrefix a n).toFinset = greedySeq a n := rfl
    rw [greedyPrefix, List.toFinset_cons, hhead, ih, Finset.range_add_one, Finset.image_insert]

private theorem greedySeq_spec {a : ℕ → ℝ} (ha : ∀ d : ℝ, 0 < d → {j : ℕ | d ≤ |a j|}.Finite)
    (n : ℕ) :
    greedySeq a n ∉ (Finset.range n).image (greedySeq a) ∧
      ∀ j : ℕ, (∀ i < n, greedySeq a i ≠ j) →
        |a j| ≤ |a (greedySeq a n)| ∧ (|a j| = |a (greedySeq a n)| → greedySeq a n ≤ j) := by
  let prev := (Finset.range n).image (greedySeq a)
  let S : Set ℕ := {k : ℕ | k ∉ prev ∧ ∀ j ∉ prev, |a j| ≤ |a k|}
  have hne : S.Nonempty := exists_greedyNext ha prev
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hseq_eq : greedySeq a n = sInf S := by
    rw [greedySeq, greedyStep, greedyPrefix_toFinset]
  rw [← hseq_eq] at hmem
  refine ⟨hmem.1, fun j hj ↦ ?_⟩
  have hj_prev : j ∉ prev := by
    intro hmem_prev
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hmem_prev
    exact hj i (Finset.mem_range.mp hi) hij
  refine ⟨hmem.2 j hj_prev, fun heq ↦ ?_⟩
  have hjS : j ∈ S := ⟨hj_prev, fun m hm ↦ (hmem.2 m hm).trans_eq heq.symm⟩
  rw [hseq_eq]
  exact Nat.sInf_le hjS

private theorem greedySeq_injective {a : ℕ → ℝ}
    (ha : ∀ d : ℝ, 0 < d → {j : ℕ | d ≤ |a j|}.Finite) :
    Function.Injective (greedySeq a) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hnot := (greedySeq_spec ha j).1
    exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hlt, hij⟩)
  · rfl
  · exfalso
    have hnot := (greedySeq_spec ha i).1
    exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hgt, hij.symm⟩)

/-- The canonical greedy nonincreasing rearrangement `optimalRearrangement a : ℕ ↪ ℕ` of
`a : LorentzSeq p hp w`, selecting at step `n` the least index outside
`{σ 0, ..., σ (n - 1)}` maximizing `|a j|`. -/
noncomputable def optimalRearrangement {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) : ℕ ↪ ℕ :=
  ⟨greedySeq a, greedySeq_injective (fun _ hd ↦ finite_setOf_le_abs a hd)⟩

/-- At step `n`, `optimalRearrangement a n` avoids all previously selected indices. -/
theorem optimalRearrangement_notMem_range {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) (n : ℕ) :
    optimalRearrangement a n ∉ (Finset.range n).image (optimalRearrangement a) :=
  (greedySeq_spec (fun _ hd ↦ finite_setOf_le_abs a hd) n).1

/-- Greedy optimality of `optimalRearrangement a`: every index `j` not chosen before step `n`
satisfies `|a j| ≤ |a (optimalRearrangement a n)|`, with ties broken by smallest index. -/
theorem optimalRearrangement_greedy {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    ∀ (n j : ℕ), (∀ i < n, optimalRearrangement a i ≠ j) →
      |a j| ≤ |a (optimalRearrangement a n)| ∧
        (|a j| = |a (optimalRearrangement a n)| → optimalRearrangement a n ≤ j) :=
  fun n ↦ (greedySeq_spec (fun _ hd ↦ finite_setOf_le_abs a hd) n).2

/-- Recursive `sInf` characterization of `optimalRearrangement a n`. -/
theorem optimalRearrangement_eq_sInf {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) (n : ℕ) :
    optimalRearrangement a n = sInf {k : ℕ | (∀ i < n, optimalRearrangement a i ≠ k) ∧
      ∀ j : ℕ, (∀ i < n, optimalRearrangement a i ≠ j) → |a j| ≤ |a k|} := by
  let S : Set ℕ := {k : ℕ | (∀ i < n, optimalRearrangement a i ≠ k) ∧
    ∀ j : ℕ, (∀ i < n, optimalRearrangement a i ≠ j) → |a j| ≤ |a k|}
  have hnot := optimalRearrangement_notMem_range a n
  have hmem : optimalRearrangement a n ∈ S := by
    refine ⟨fun i hi heq ↦ hnot (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq⟩), ?_⟩
    exact fun j hj ↦ (optimalRearrangement_greedy a n j hj).1
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  have hsInf_mem : sInf S ∈ S := Nat.sInf_mem ⟨optimalRearrangement a n, hmem⟩
  have hle : |a (sInf S)| ≤ |a (optimalRearrangement a n)| :=
    (optimalRearrangement_greedy a n (sInf S) hsInf_mem.1).1
  have hge : |a (optimalRearrangement a n)| ≤ |a (sInf S)| := hsInf_mem.2 _ hmem.1
  exact (optimalRearrangement_greedy a n (sInf S) hsInf_mem.1).2 (le_antisymm hle hge)

/-- The sequence `i ↦ |a (optimalRearrangement a i)|` is antitone (nonincreasing). -/
theorem optimalRearrangement_antitone {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    Antitone (fun i : ℕ ↦ |a (optimalRearrangement a i)|) := by
  intro m n hmn
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · refine (optimalRearrangement_greedy a m (optimalRearrangement a n) fun i him heq ↦ ?_).1
    have hin : i = n := (optimalRearrangement a).injective heq
    omega

/-- Every nonzero coordinate of `a : LorentzSeq p hp w` lies in the range of
`optimalRearrangement a`. -/
theorem mem_range_optimalRearrangement_of_ne_zero {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) {m : ℕ} (hm : a m ≠ 0) :
    m ∈ Set.range (optimalRearrangement a) := by
  by_contra hnot
  have hfin : {j : ℕ | |a m| ≤ |a j|}.Finite := finite_setOf_le_abs a (abs_pos.mpr hm)
  let N : ℕ := hfin.toFinset.card
  have hsub : (Finset.range (N + 1)).image (optimalRearrangement a) ⊆ hfin.toFinset := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    refine hfin.mem_toFinset.mpr ?_
    exact (optimalRearrangement_greedy a i m fun j _ hj ↦ hnot ⟨j, hj⟩).1
  have hcard : ((Finset.range (N + 1)).image (optimalRearrangement a)).card = N + 1 := by
    rw [Finset.card_image_of_injective _ (optimalRearrangement a).injective, Finset.card_range]
  have hle := Finset.card_le_card hsub
  omega

/-- Any injection `σ : ℕ ↪ ℕ` making `|a (σ i)|` antitone and covering all nonzero entries of
`a` agrees in absolute value with `TauCeti.decreasingRearrangement (fun i ↦ |a i|)`. -/
theorem abs_eq_decreasingRearrangement_of_antitone {a : ℕ → ℝ}
    (hbdd : BddAbove (Set.range fun i : ℕ ↦ |a i|)) {σ : ℕ ↪ ℕ}
    (hσ : Antitone (fun i : ℕ ↦ |a (σ i)|)) (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ)
    (n : ℕ) :
    |a (σ n)| = TauCeti.decreasingRearrangement (fun i : ℕ ↦ |a i|) n := by
  refine le_antisymm ?_ ?_
  · let s : Finset ℕ := (Finset.range (n + 1)).image σ
    have hs_card : s.card = n + 1 := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range]
    refine TauCeti.le_decreasingRearrangement hbdd hs_card fun j hj ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hσ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  · let s : Finset ℕ := (Finset.range n).image σ
    have hs_card : s.card ≤ n := by
      rw [Finset.card_image_of_injective _ σ.injective, Finset.card_range]
    refine TauCeti.decreasingRearrangement_le_of_card_le (abs_nonneg _) hs_card fun j hj ↦ ?_
    by_cases haj : a j = 0
    · simp [haj]
    · obtain ⟨k, rfl⟩ := hcov j haj
      have hnk : n ≤ k := by
        by_contra hlt
        exact hj (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (not_le.mp hlt), rfl⟩)
      exact hσ hnk

/-- Bridge to `TauCeti.decreasingRearrangement`: for every `n : ℕ`,
`|a (optimalRearrangement a n)| = TauCeti.decreasingRearrangement (fun i ↦ |a i|) n`. -/
theorem abs_optimalRearrangement_eq_decreasingRearrangement {p : ℝ} {hp : 1 ≤ p}
    {w : WeightSequence} (a : LorentzSeq p hp w) (n : ℕ) :
    |a (optimalRearrangement a n)| = TauCeti.decreasingRearrangement (fun i : ℕ ↦ |a i|) n :=
  abs_eq_decreasingRearrangement_of_antitone a.bddAbove_range_abs
    (optimalRearrangement_antitone a) (fun _ hm ↦ mem_range_optimalRearrangement_of_ne_zero a hm) n

/-- Power form of optimal rearrangement realization: `‖a‖ ^ p` is attained at
`optimalRearrangement a`. -/
theorem norm_rpow_eq_tsum_optimalRearrangement {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    ‖a‖ ^ p = ∑' i : ℕ, |a (optimalRearrangement a i)| ^ p * w i :=
  a.norm_rpow_eq_tsum_of_antitone (optimalRearrangement_antitone a)
    fun _ hm ↦ mem_range_optimalRearrangement_of_ne_zero a hm

/-- Norm form of optimal rearrangement realization: `‖a‖` is attained at
`optimalRearrangement a`. -/
theorem norm_eq_tsum_rpow_optimalRearrangement {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    ‖a‖ = (∑' i : ℕ, |a (optimalRearrangement a i)| ^ p * w i) ^ (1 / p) :=
  a.norm_eq_tsum_rpow_of_antitone (optimalRearrangement_antitone a)
    fun _ hm ↦ mem_range_optimalRearrangement_of_ne_zero a hm

/-- Lorentz norm power realization in terms of `TauCeti.decreasingRearrangement`. -/
theorem norm_rpow_eq_tsum_decreasingRearrangement {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    ‖a‖ ^ p = ∑' n : ℕ, TauCeti.decreasingRearrangement (fun i : ℕ ↦ |a i|) n ^ p * w n := by
  rw [norm_rpow_eq_tsum_optimalRearrangement a]
  refine tsum_congr fun n ↦ ?_
  rw [abs_optimalRearrangement_eq_decreasingRearrangement a n]

/-- Norm realization on `lorentzTermLp` at `optimalRearrangement a`. -/
theorem norm_eq_norm_lorentzTermLp_optimalRearrangement {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    ‖a‖ =
      ‖lorentzTermLp a p w (optimalRearrangement a)
        (a.memℓp_lorentzTermSeq_embedding (optimalRearrangement a))‖ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [norm_eq_tsum_rpow_optimalRearrangement a,
    norm_lorentzTermLp_eq hp_pos w.nonneg (optimalRearrangement a)]

/-- For every `a ∈ L_{p, w}`, there exists an injection `σ : ℕ ↪ ℕ` whose weighted `ℓ^p`-norm
`‖lorentzTermLp a p w σ h‖` attains `‖a‖`. -/
theorem exists_embedding_norm_eq {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    ∃ σ : ℕ ↪ ℕ, ∃ h : Memℓp (lorentzTermSeq a p w σ) (ENNReal.ofReal p),
      ‖a‖ = ‖lorentzTermLp a p w σ h‖ :=
  ⟨optimalRearrangement a, a.memℓp_lorentzTermSeq_embedding (optimalRearrangement a),
    norm_eq_norm_lorentzTermLp_optimalRearrangement a⟩

/-- Existence of a nonincreasing, support-covering injection `σ : ℕ ↪ ℕ` attaining `‖a‖`. -/
theorem exists_antitone_embedding_norm_eq {p : ℝ} {hp : 1 ≤ p} {w : WeightSequence}
    (a : LorentzSeq p hp w) :
    ∃ σ : ℕ ↪ ℕ, Antitone (fun i : ℕ ↦ |a (σ i)|) ∧ (∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ) ∧
      ‖a‖ = (∑' i : ℕ, |a (σ i)| ^ p * w i) ^ (1 / p) :=
  ⟨optimalRearrangement a, optimalRearrangement_antitone a,
    fun _ hm ↦ mem_range_optimalRearrangement_of_ne_zero a hm,
    norm_eq_tsum_rpow_optimalRearrangement a⟩

/-! ### Asymptotic behavior and concrete sequence examples -/

/-- If `σ : ℕ ↪ ℕ` makes `|a (σ n)|` antitone and `|a (σ n)| ^ p` does not converge to `0`, then
`a` does not belong to `L_{p, w}`. -/
theorem not_memLorentzSeq_of_antitone_not_tendsto_zero {p : ℝ} (hp : 0 < p) {w : WeightSequence}
    {a : ℕ → ℝ} {σ : ℕ ↪ ℕ} (hσ : Antitone (fun n : ℕ ↦ |a (σ n)|))
    (hntend : ¬ Tendsto (fun n : ℕ ↦ |a (σ n)| ^ p) atTop (nhds 0)) :
    ¬ MemLorentzSeq p w a := by
  intro ha
  have hf_ant : Antitone (fun n : ℕ ↦ |a (σ n)| ^ p) := fun i j hij ↦
    Real.rpow_le_rpow (abs_nonneg _) (hσ hij) hp.le
  have hbound : ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ε ≤ |a (σ n)| ^ p := by
    by_contra hno
    push Not at hno
    apply hntend
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hno ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (hf_ant hn).trans_lt hN
  obtain ⟨ε, hε_pos, hε_le⟩ := hbound
  have hsum := ha.summable_embedding hp w.nonneg σ
  have hsum_eps : Summable (fun n : ℕ ↦ ε * w n) :=
    hsum.of_nonneg_of_le (fun n ↦ mul_nonneg hε_pos.le (w.nonneg n))
      fun n ↦ mul_le_mul_of_nonneg_right (hε_le n) (w.nonneg n)
  exact w.not_summable ((summable_mul_left_iff hε_pos.ne').mp hsum_eps)

/-- Any sequence in `ℓ^p` converges to `0`. -/
theorem tendsto_zero_of_memℓp {p : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal p)) :
    Tendsto a atTop (nhds 0) := by
  have hp_toReal : 0 < (ENNReal.ofReal p).toReal := by
    simpa [ENNReal.toReal_ofReal hp.le] using hp
  have hsum : Summable (fun n : ℕ ↦ |a n| ^ p) := by
    simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using ha.summable hp_toReal
  have htend := hsum.tendsto_atTop_zero
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε ^ p) hεp
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt : |a n| ^ p < ε ^ p := by
    simpa [Real.dist_eq, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)] using hN n hn
  rw [Real.dist_eq, sub_zero]
  exact (Real.rpow_lt_rpow_iff (abs_nonneg _) hε.le hp).mp hlt

/-- Every sequence in `ℓ^p` lies in `L_{p, w}` and converges to `0`. -/
theorem memLorentzSeq_of_memℓp_and_tendsto {p : ℝ} (hp : 1 ≤ p) (w : WeightSequence)
    {a : ℕ → ℝ} (ha : Memℓp a (ENNReal.ofReal p)) :
    MemLorentzSeq p w a ∧ Tendsto a atTop (nhds 0) :=
  ⟨memℓp_to_memLorentzSeq hp ha, tendsto_zero_of_memℓp (zero_lt_one.trans_le hp) ha⟩

/-- Membership in `L_{p, w}` from a summable weighted nonincreasing rearrangement covering the
support. -/
theorem memLorentzSeq_of_antitone_summable {p : ℝ} (hp : 0 < p) {w : ℕ → ℝ}
    (hw0 : ∀ i : ℕ, 0 ≤ w i) (hw : Antitone w) {a : ℕ → ℝ} {σ : ℕ ↪ ℕ}
    (hσ : Antitone (fun n : ℕ ↦ |a (σ n)|)) (hcov : ∀ m : ℕ, a m ≠ 0 → m ∈ Set.range σ)
    (hs : Summable (fun n : ℕ ↦ |a (σ n)| ^ p * w n)) :
    MemLorentzSeq p w a := by
  rw [memLorentzSeq_iff]
  have hrpow_eq : eLorentzNorm p w a ^ p = eLorentzPermSum a p w σ :=
    eLorentzNorm_rpow_eq_eLorentzPermSum_of_antitone hp hw0 hw hσ hcov
  have hlt : eLorentzNorm p w a ^ p < ⊤ := by
    rw [hrpow_eq]
    exact (eLorentzPermSum_lt_top_iff hw0 σ).mpr hs
  have hnorm_eq : eLorentzNorm p w a = (eLorentzNorm p w a ^ p) ^ (1 / p) := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  rw [hnorm_eq]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hlt.ne

private theorem hasSum_harmonic_sq :
    HasSum (fun i : ℕ ↦ 1 / (i + 1 : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
    hasSum_zeta_two
  have hsum0 : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by norm_num
  rw [hsum0, sub_zero] at hshift
  refine hshift.congr_fun fun i ↦ ?_
  simp [Nat.cast_add, Nat.cast_one]

/-- The harmonic sequence `i ↦ 1 / (i + 1 : ℝ)` does not belong to `ℓ^1`. -/
theorem case1_harmonic_not_memℓp :
    ¬ Memℓp (fun i : ℕ ↦ 1 / (i + 1 : ℝ)) (ENNReal.ofReal 1) := by
  intro h
  have hsum : Summable (fun i : ℕ ↦ ‖1 / (i + 1 : ℝ)‖ ^ (1 : ℝ)) := by
    simpa [ENNReal.toReal_one] using h.summable (p := ENNReal.ofReal 1) (by simp)
  apply harmonicWeight.not_summable
  refine hsum.congr fun i ↦ ?_
  rw [harmonicWeight_apply, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_one]

/-- The harmonic sequence `i ↦ 1 / (i + 1 : ℝ)` belongs to `L_{1, harmonicWeight}`. -/
theorem case1_harmonic_memLorentzSeq :
    MemLorentzSeq 1 harmonicWeight (fun i : ℕ ↦ 1 / (i + 1 : ℝ)) := by
  refine memLorentzSeq_of_antitone_summable zero_lt_one harmonicWeight.nonneg
    harmonicWeight.antitone (σ := Function.Embedding.refl ℕ) ?_ (fun m _ ↦ ⟨m, rfl⟩) ?_
  · intro i j hij
    simp only [Function.Embedding.refl_apply]
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    gcongr
  · refine hasSum_harmonic_sq.summable.congr fun i ↦ ?_
    rw [Function.Embedding.refl_apply, abs_of_pos (by positivity), Real.rpow_one,
      harmonicWeight_apply, one_div_mul_one_div, sq]

/-- The `L_{1, harmonicWeight}`-norm of `i ↦ 1 / (i + 1 : ℝ)` equals `π ^ 2 / 6`. -/
theorem case1_harmonic_norm :
    ‖(⟨fun i : ℕ ↦ 1 / (i + 1 : ℝ), case1_harmonic_memLorentzSeq⟩ :
        LorentzSeq 1 le_rfl harmonicWeight)‖ = Real.pi ^ 2 / 6 := by
  let a : LorentzSeq 1 le_rfl harmonicWeight :=
    ⟨fun i : ℕ ↦ 1 / (i + 1 : ℝ), case1_harmonic_memLorentzSeq⟩
  change ‖a‖ = Real.pi ^ 2 / 6
  have hnorm := a.norm_eq_tsum_rpow_of_antitone (σ := Function.Embedding.refl ℕ)
    (fun i j hij ↦ by
      dsimp only [a, LorentzSeq.coe_mk]
      simp only [Function.Embedding.refl_apply]
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      gcongr)
    (fun m _ ↦ ⟨m, rfl⟩)
  rw [hnorm, div_one, Real.rpow_one]
  calc
    ∑' i : ℕ, |a i| ^ (1 : ℝ) * harmonicWeight i
      = ∑' i : ℕ, 1 / (i + 1 : ℝ) ^ 2 := by
        refine tsum_congr fun i ↦ ?_
        dsimp only [a, LorentzSeq.coe_mk]
        rw [abs_of_pos (by positivity), Real.rpow_one, harmonicWeight_apply,
          one_div_mul_one_div, sq]
    _ = Real.pi ^ 2 / 6 := hasSum_harmonic_sq.tsum_eq

/-- The sequence `i ↦ 1 / Real.sqrt (i + 1 : ℝ)` converges to `0`. -/
theorem case2_invSqrt_tendsto_zero :
    Tendsto (fun i : ℕ ↦ 1 / Real.sqrt (i + 1 : ℝ)) atTop (nhds 0) :=
  invSqrtWeight.tendsto_zero.congr fun i ↦ invSqrtWeight_apply i

/-- The sequence `i ↦ 1 / Real.sqrt (i + 1 : ℝ)` does not belong to `ℓ^1`. -/
theorem case2_invSqrt_not_memℓp :
    ¬ Memℓp (fun i : ℕ ↦ 1 / Real.sqrt (i + 1 : ℝ)) (ENNReal.ofReal 1) := by
  intro h
  have hsum : Summable (fun i : ℕ ↦ ‖1 / Real.sqrt (i + 1 : ℝ)‖ ^ (1 : ℝ)) := by
    simpa [ENNReal.toReal_one] using h.summable (p := ENNReal.ofReal 1) (by simp)
  apply invSqrtWeight.not_summable
  refine hsum.congr fun i ↦ ?_
  rw [invSqrtWeight_apply, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_one]

/-- The sequence `i ↦ 1 / Real.sqrt (i + 1 : ℝ)` does not belong to `L_{1, invSqrtWeight}`. -/
theorem case2_invSqrt_not_memLorentzSeq :
    ¬ MemLorentzSeq 1 invSqrtWeight (fun i : ℕ ↦ 1 / Real.sqrt (i + 1 : ℝ)) := by
  intro h
  have hsum := h.summable_embedding zero_lt_one invSqrtWeight.nonneg (Function.Embedding.refl ℕ)
  apply harmonicWeight.not_summable
  refine hsum.congr fun i ↦ ?_
  rw [Function.Embedding.refl_apply, abs_of_pos (by positivity), Real.rpow_one,
    invSqrtWeight_apply, harmonicWeight_apply, one_div_mul_one_div,
    Real.mul_self_sqrt (by positivity)]

end Papers.arxiv_2406_09565
