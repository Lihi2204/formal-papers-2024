module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.SingletConfigPoset
public import Papers.arxiv_2412_01805.SpinPauliPolytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singlet Polytope Helpers and `r = 2` V-Representation / H-Representation (`S = 0`)

Shared singlet polytope helpers (`patchVec`, prefix-sum identities, lineup vertex bounds, abelian
cone reduction, two-ray dual decomposition `ray_decomp_two_le`, window score differences, and
`validLineup_singlet_head`) and the `r = 2` singlet spectral polytope (`Eqs. (46)–(48)`) from
Section 4.4 of Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v2`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2412_01805.patchVec`, `sum_lineupVertex`, `lineupVertex_bounds`,
  `lineupVertex_eq_patchVec`, `occVec_mkSingletCfg_eq_patchVec`,
  `decSort_sum_and_bounds_of_support`, `abel_sum_le_of_cone`, `ray_decomp_two_le`, `sum_eRay`,
  `score_diff_window`, `eq_patchVec_of_cases`, `validLineup_singlet_head`,
  `eq_singletState_of_le`.
* `Papers.arxiv_2412_01805.singletV2`, `generatingVertices_singlet_two`,
  `SatisfiesSingletR2Constraints`, `two_mul_min_sub_eq`, `singlet_r2_vrep_iff_hrep`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 4.4
  (Singlet constraints, `w-spin-v5quantum.tex:557`, Eqs. (46)–(48)).

## Formalization Notes

None in this module; see `SingletPolytopeConstraints.lean`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset

/-! ### 1. Shared Singlet Polytope Helpers -/

section PolytopeHelpers

/-- Real prefix-sum form of `∑ k ∈ Finset.Iic j.castSucc, x k`. -/
theorem prefixSum_castSucc_eq_sum_Iic {d' : ℕ} (j : Fin d') (x : Fin (d' + 1) → ℝ) :
    ∑ k ∈ Finset.Iic j.castSucc, x k = TauCeti.prefixSum (j.1 + 1) x := by
  have hset : Finset.Iic j.castSucc =
      Finset.univ.filter fun k : Fin (d' + 1) ↦ k.1 < j.1 + 1 := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      Fin.val_castSucc]
    omega
  rw [TauCeti.prefixSum_def, hset]

/-- Step recurrence for `TauCeti.prefixSum` on `Fin d → ℝ` without requiring `m < d`. -/
theorem prefixSum_succ_eq {d : ℕ} (x : Fin d → ℝ) (m : ℕ) :
    TauCeti.prefixSum (m + 1) x =
      TauCeti.prefixSum m x + (if h : m < d then x ⟨m, h⟩ else 0) := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  split_ifs with hm
  · let idx : Fin d := ⟨m, hm⟩
    have hset : (Finset.univ.filter fun i : Fin d ↦ i.1 < m + 1) =
        insert idx (Finset.univ.filter fun i : Fin d ↦ i.1 < m) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, idx]; omega
    rw [hset, Finset.sum_insert (by simp [idx]), add_comm]
  · rw [add_zero]
    refine Finset.sum_congr (by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega)
      fun _ _ ↦ rfl

/-- Coordinatewise bounds `0 ≤ decSort lam i ≤ 2` inherited from `MajorizedBy lam v`. -/
theorem decSort_bounds_of_majorizedBy {d : ℕ} {lam v : Fin d → ℝ}
    (hmaj : TauCeti.MajorizedBy lam v) (hv0 : ∀ j, 0 ≤ v j) (hv2 : ∀ j, v j ≤ 2) (i : Fin d) :
    0 ≤ TauCeti.decSort lam i ∧ TauCeti.decSort lam i ≤ 2 := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort lam
  have hmaj' : TauCeti.MajorizedBy (TauCeti.decSort lam) v := by
    rw [hσ]
    exact hmaj.comp_perm_left σ
  have hlo : 0 ≤ TauCeti.decSort lam i :=
    hmaj'.weaklySupermajorizedBy.le_of_forall_le hv0 i
  have hhi : TauCeti.decSort lam i ≤ 2 :=
    hmaj'.weaklySubmajorizedBy.le_of_forall_le hv2 i
  exact ⟨hlo, hhi⟩

/-- Real patch vector: `2` below `m`, `a` on `[m, m + k)`, and `0` above. -/
def patchVec (d m k : ℕ) (a : Fin k → ℝ) (i : Fin d) : ℝ :=
  if i.1 < m then 2 else ∑ j : Fin k, if i.1 = m + j.1 then a j else 0

/-- Definitional expansion of `patchVec`. -/
theorem patchVec_def (d m k : ℕ) (a : Fin k → ℝ) :
    patchVec d m k a =
      fun i ↦ if i.1 < m then 2 else ∑ j : Fin k, if i.1 = m + j.1 then a j else 0 := by
  delta patchVec; rfl

/-- Coordinate evaluation of `patchVec`. -/
@[simp, grind =]
theorem patchVec_apply (d m k : ℕ) (a : Fin k → ℝ) (i : Fin d) :
    patchVec d m k a i =
      if i.1 < m then 2 else ∑ j : Fin k, if i.1 = m + j.1 then a j else 0 := by
  rw [patchVec_def]

/-- Evaluation of `patchVec` below `m`. -/
theorem patchVec_apply_lt {d m k : ℕ} (a : Fin k → ℝ) {i : Fin d} (h : i.1 < m) :
    patchVec d m k a i = 2 := by simp [patchVec_apply, h]

/-- Evaluation of `patchVec` inside `[m, m + k)`. -/
theorem patchVec_apply_add {d m k : ℕ} (a : Fin k → ℝ) {i : Fin d} {j : Fin k}
    (h : i.1 = m + j.1) : patchVec d m k a i = a j := by
  have him : ¬ i.1 < m := by omega
  simp only [patchVec_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' him]
  rw [Finset.sum_eq_single j
    (fun _ _ hj' ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext (by omega)) hj')
    (fun h' ↦ absurd (Finset.mem_univ j) h'), ite_eq_left_iff.mpr fun h' ↦ absurd h h']

/-- Evaluation of `patchVec` at or above `m + k`. -/
theorem patchVec_apply_ge {d m k : ℕ} (a : Fin k → ℝ) {i : Fin d} (h : m + k ≤ i.1) :
    patchVec d m k a i = 0 := by
  have him : ¬ i.1 < m := by omega
  simp only [patchVec_apply, ite_eq_right_iff.mpr fun h' ↦ absurd h' him]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun _ ↦ by have := j.2; omega

/-- Prefix sum of `patchVec` when `m + k ≤ d`. -/
theorem patchVec_prefixSum {d m k : ℕ} {a : Fin k → ℝ} (hmk : m + k ≤ d) (t : ℕ) :
    TauCeti.prefixSum t (patchVec d m k a) =
      2 * ((min t m : ℕ) : ℝ) + ∑ j : Fin k, if m + j.1 < t then a j else 0 := by
  have hsplit : ∀ i : Fin d, patchVec d m k a i =
      (if i.1 < m then (2 : ℝ) else 0) + ∑ j : Fin k, if i.1 = m + j.1 then a j else 0 := by
    intro i; simp only [patchVec_apply]; split_ifs with h
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega, add_zero]
    · ring
  simp_rw [TauCeti.prefixSum_def, hsplit]; rw [Finset.sum_add_distrib]; congr 1
  · have hcongr : (∑ i : Fin d with i.1 < t, if i.1 < m then (2 : ℝ) else 0) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < min t m), (2 : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> first | rfl | omega
    rw [hcongr, Finset.sum_const, card_filter_lt, min_eq_left (by omega), nsmul_eq_mul, mul_comm]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_filter]
    let idx : Fin d := ⟨m + j.1, by have := j.2; omega⟩
    have hid : ∀ i : Fin d, (if i.1 < t then if i.1 = m + j.1 then a j else 0 else 0) =
        if i = idx then (if m + j.1 < t then a j else 0) else 0 := fun i ↦ by
      simp only [idx, Fin.ext_iff]; split_ifs <;> first | rfl | omega
    simp only [hid, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Total sum of `lineupVertex w l` when `∑ J, w J = 1`. -/
theorem sum_lineupVertex {N twoS d r : ℕ} {w : Fin r → ℝ} (hw : ∑ J, w J = 1)
    (l : Fin r → SpinConfigState N twoS d) : ∑ i : Fin d, lineupVertex w l i = (N : ℝ) := by
  simp_rw [lineupVertex_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, OrbitalConfig.sum_occVec, ← Finset.sum_mul, hw, one_mul]

/-- Pauli bounds `0 ≤ lineupVertex w l i ≤ 2` for nonnegative normalized weights `w`. -/
theorem lineupVertex_bounds {N twoS d r : ℕ} {w : Fin r → ℝ} (hw0 : ∀ J, 0 ≤ w J)
    (hw1 : ∑ J, w J = 1) (l : Fin r → SpinConfigState N twoS d) (i : Fin d) :
    0 ≤ lineupVertex w l i ∧ lineupVertex w l i ≤ 2 := by
  simp only [lineupVertex_apply]
  refine ⟨Finset.sum_nonneg fun J _ ↦ mul_nonneg (hw0 J) ((l J).1.1.occVec_nonneg i), ?_⟩
  calc ∑ J, w J * (l J).1.1.occVec i ≤ ∑ J, w J * 2 :=
        Finset.sum_le_sum fun J _ ↦ mul_le_mul_of_nonneg_left ((l J).1.1.occVec_le_two i) (hw0 J)
    _ = 2 := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Convex combination of `patchVec` configurations is a `patchVec`. -/
theorem lineupVertex_eq_patchVec {N twoS d r M k : ℕ} {w : Fin r → ℝ} (hw1 : ∑ J, w J = 1)
    {l : Fin r → SpinConfigState N twoS d} {a : Fin r → Fin k → ℝ}
    (hl : ∀ J, (l J).1.1.occVec = patchVec d M k (a J))
    {b : Fin k → ℝ} (hb : ∀ t : Fin k, b t = ∑ J : Fin r, w J * a J t) :
    lineupVertex w l = patchVec d M k b := by
  ext i; simp only [lineupVertex_apply, hl]
  rcases lt_or_ge i.1 M with hiM | hiM
  · simp_rw [patchVec_apply_lt _ hiM]; rw [← Finset.sum_mul, hw1, one_mul]
  · rcases lt_or_ge i.1 (M + k) with hik | hik
    · let t₀ : Fin k := ⟨i.1 - M, by omega⟩
      have hit₀ : i.1 = M + t₀.1 := by dsimp [t₀]; omega
      calc ∑ J : Fin r, w J * patchVec d M k (a J) i
          = ∑ J : Fin r, w J * a J t₀ :=
            Finset.sum_congr rfl fun J _ ↦ by rw [patchVec_apply_add (a J) hit₀]
        _ = patchVec d M k b i := by rw [patchVec_apply_add b hit₀, hb t₀]
    · simp_rw [patchVec_apply_ge _ hik]; simp

/-- Express `(mkSingletCfg m k' a ...).occVec` as `patchVec d M k b` on a wider window. -/
theorem occVec_mkSingletCfg_eq_patchVec {N d m k' M k : ℕ} {a : Fin k' → ℕ}
    (hmk : m + k' ≤ d) (ha : ∀ j, a j ≤ 2) (hs : 2 * m + ∑ j, a j = N)
    (hM1 : M ≤ m) (hM2 : m + k' ≤ M + k) (hMd : M + k ≤ d) {b : Fin k → ℝ}
    (hb : ∀ t : Fin k, b t = (patchOcc d m k' a ⟨M + t.1, by omega⟩ : ℝ)) :
    (mkSingletCfg m k' a hmk ha hs).occVec = patchVec d M k b := by
  ext i; simp only [OrbitalConfig.occVec_apply, mkSingletCfg_occ]
  rcases lt_or_ge i.1 M with hiM | hiM
  · rw [patchOcc_eq_of_lt _ (by omega), patchVec_apply_lt _ hiM]; norm_num
  · rcases lt_or_ge i.1 (M + k) with hik | hik
    · let t₀ : Fin k := ⟨i.1 - M, by omega⟩
      have hit : i.1 = M + t₀.1 := by dsimp [t₀]; omega
      rw [patchVec_apply_add _ hit, hb t₀,
        show (⟨M + t₀.1, by omega⟩ : Fin d) = i from Fin.ext hit.symm]
    · rw [patchOcc_eq_zero_of_ge _ (by omega), patchVec_apply_ge _ hik]; norm_num

/-- Extract Pauli bounds `0 ≤ decSort lam i ≤ 2` and sum `∑ decSort lam = N` from antitone support
over generators in `[0, 2]^d` summing to `N`. -/
theorem decSort_sum_and_bounds_of_support {N d : ℕ} {V : Finset (Fin d → ℝ)}
    (hVb : ∀ v ∈ V, ∀ i, 0 ≤ v i ∧ v i ≤ 2) (hVs : ∀ v ∈ V, ∑ i, v i = (N : ℝ))
    {lam : Fin d → ℝ}
    (hsupp : ∀ η : Fin d → ℝ, Antitone η →
      ∃ v ∈ V, ∑ i, η i * TauCeti.decSort lam i ≤ ∑ i, η i * v i) :
    (∀ i : Fin d, 0 ≤ TauCeti.decSort lam i ∧ TauCeti.decSort lam i ≤ 2) ∧
      ∑ i : Fin d, TauCeti.decSort lam i = (N : ℝ) := by
  have hsum_eq : ∑ i : Fin d, TauCeti.decSort lam i = (N : ℝ) := by
    obtain ⟨v₁, hv₁, h1⟩ := hsupp (fun _ ↦ 1) antitone_const
    obtain ⟨v₂, hv₂, h2⟩ := hsupp (fun _ ↦ -1) antitone_const
    simp only [one_mul, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at h1 h2
    linarith [hVs v₁ hv₁, hVs v₂ hv₂]
  refine ⟨fun i ↦ ?_, hsum_eq⟩
  cases d with
  | zero => exact Fin.elim0 i
  | succ d' =>
    have hhi : TauCeti.decSort lam ⟨0, Nat.succ_pos _⟩ ≤ 2 := by
      let η : Fin (d' + 1) → ℝ := fun k ↦ if k.1 = 0 then 1 else 0
      obtain ⟨v, hv, hle⟩ := hsupp η fun j₁ j₂ hj ↦ by
        simp only [η]; split_ifs <;> first | exact le_rfl | omega | exact zero_le_one
      have hs : ∀ y : Fin (d' + 1) → ℝ, ∑ k, η k * y k = y ⟨0, Nat.succ_pos _⟩ := fun y ↦ by
        rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩
          (fun k _ hk ↦ by
            dsimp [η]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [η]
      rw [hs, hs] at hle; exact hle.trans (hVb v hv _).2
    have hlo : 0 ≤ TauCeti.decSort lam ⟨d', Nat.lt_succ_self _⟩ := by
      let η : Fin (d' + 1) → ℝ := fun k ↦ if k.1 = d' then -1 else 0
      obtain ⟨v, hv, hle⟩ := hsupp η fun j₁ j₂ hj ↦ by
        simp only [η]; split_ifs <;>
          first | exact le_rfl | (have := j₂.2; have := Fin.le_def.mp hj; omega) | norm_num
      have hs : ∀ y : Fin (d' + 1) → ℝ, ∑ k, η k * y k = -y ⟨d', Nat.lt_succ_self _⟩ := fun y ↦ by
        rw [Finset.sum_eq_single ⟨d', Nat.lt_succ_self _⟩
          (fun k _ hk ↦ by
            dsimp [η]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hk, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [η]
      rw [hs, hs] at hle; linarith [(hVb v hv ⟨d', Nat.lt_succ_self _⟩).1]
    exact ⟨hlo.trans (TauCeti.decSort_antitone lam (Fin.le_def.mpr (Nat.lt_succ_iff.mp i.2))),
      (TauCeti.decSort_antitone lam (Fin.zero_le i)).trans hhi⟩

/-- Abel summation reduction from prefix-sum cone domination to `∑ η_i x_i ≤ ∑ η_i v_i`. -/
theorem abel_sum_le_of_cone {d' : ℕ} {η x v : Fin (d' + 1) → ℝ}
    (hsum : ∑ i, x i = ∑ i, v i)
    (hpref : ∑ j : Fin d', (η j.castSucc - η j.succ) * ∑ k ∈ Finset.Iic j.castSucc, x k ≤
      ∑ j : Fin d', (η j.castSucc - η j.succ) * ∑ k ∈ Finset.Iic j.castSucc, v k) :
    ∑ i, η i * x i ≤ ∑ i, η i * v i := by
  have hx := Convex.sum_mul_eq_abel_summation η x
  have hv := Convex.sum_mul_eq_abel_summation η v
  have htail :
      η (Fin.last d') * ∑ k : Fin (d' + 1), x k =
        η (Fin.last d') * ∑ k : Fin (d' + 1), v k := by
    rw [hsum]
  rw [hx, hv, htail]
  exact add_le_add hpref le_rfl

/-- Two-ray dual decomposition lemma on `Fin d'` with `bad`-index cancellation. -/
theorem ray_decomp_two_le {d' : ℕ} {c P Q : Fin d' → ℝ} {bad : Finset (Fin d')}
    (hPQ_good : ∀ j, j ∉ bad → P j ≤ Q j) {r₁ r₂ : Fin d' → ℝ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hrem_nonneg : ∀ j, 0 ≤ c j - (α₁ * r₁ j + α₂ * r₂ j))
    (hrem_bad : ∀ j ∈ bad, c j - (α₁ * r₁ j + α₂ * r₂ j) = 0)
    (hr₁ : ∑ j, r₁ j * P j ≤ ∑ j, r₁ j * Q j) (hr₂ : ∑ j, r₂ j * P j ≤ ∑ j, r₂ j * Q j) :
    ∑ j, c j * P j ≤ ∑ j, c j * Q j := by
  let rem : Fin d' → ℝ := fun j ↦ c j - (α₁ * r₁ j + α₂ * r₂ j)
  have hrem_le : ∑ j, rem j * P j ≤ ∑ j, rem j * Q j := Finset.sum_le_sum fun j _ ↦ by
    by_cases hj : j ∈ bad
    · dsimp only [rem]; rw [hrem_bad j hj, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hPQ_good j hj) (hrem_nonneg j)
  have hsum_id : ∀ X : Fin d' → ℝ, ∑ j, c j * X j =
      ∑ j, rem j * X j + α₁ * ∑ j, r₁ j * X j + α₂ * ∑ j, r₂ j * X j := fun X ↦ by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, rem]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_id P, hsum_id Q]
  exact add_le_add (add_le_add hrem_le (mul_le_mul_of_nonneg_left hr₁ hα₁))
    (mul_le_mul_of_nonneg_left hr₂ hα₂)

/-- Pairing with the `m`-th coordinate unit ray on `Fin d'`. -/
theorem sum_eRay {d' : ℕ} {m : ℕ} (hm : m < d') (f : Fin d' → ℝ) :
    ∑ j : Fin d', (if j.1 = m then (1 : ℝ) else 0) * f j = f ⟨m, hm⟩ := by
  rw [Finset.sum_eq_single ⟨m, hm⟩
    (fun j _ hj ↦ by
      have hne : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
      simp [hne])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma patchOcc_sum_Iic_window_eq {N d m k M K₀ : ℕ} {a : Fin k → ℕ}
    (hmk : m + k ≤ d) (hs : 2 * m + ∑ j, a j = N) (hM1 : M ≤ m) (hM2 : m + k ≤ M + K₀ + 1)
    (r : Fin d) (hr : r.1 < M ∨ M + K₀ ≤ r.1) :
    ∑ i ∈ Finset.Iic r, patchOcc d m k a i = if r.1 < M then 2 * (r.1 + 1) else N := by
  rw [patchOcc_sum_Iic hmk]
  rcases hr with hlo | hhi
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlo h, min_eq_left (by omega),
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), min_eq_right (by omega),
      Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (by have := j.2; omega) h,
      hs]

/-- Windowed score difference between two `mkSingletCfg` configurations under `ηOfG g`. -/
theorem score_diff_window {N d M K₀ : ℕ} (hMd : M + K₀ + 1 ≤ d) (g : Fin (d - 1) → ℝ)
    {m₁ k₁ m₂ k₂ : ℕ} {a₁ : Fin k₁ → ℕ} {a₂ : Fin k₂ → ℕ}
    (hm₁ : m₁ + k₁ ≤ d) (ha₁ : ∀ j, a₁ j ≤ 2) (hs₁ : 2 * m₁ + ∑ j, a₁ j = N)
    (hm₂ : m₂ + k₂ ≤ d) (ha₂ : ∀ j, a₂ j ≤ 2) (hs₂ : 2 * m₂ + ∑ j, a₂ j = N)
    (h1 : M ≤ m₁ ∧ m₁ + k₁ ≤ M + K₀ + 1) (h2 : M ≤ m₂ ∧ m₂ + k₂ ≤ M + K₀ + 1) :
    ∑ i : Fin d, ηOfG g i * (mkSingletCfg m₁ k₁ a₁ hm₁ ha₁ hs₁).occVec i -
      ∑ i : Fin d, ηOfG g i * (mkSingletCfg m₂ k₂ a₂ hm₂ ha₂ hs₂).occVec i =
      ∑ t : Fin K₀, g ⟨M + t.1, by have := t.2; omega⟩ *
        (((∑ i ∈ Finset.Iic ⟨M + t.1, by have := t.2; omega⟩, patchOcc d m₁ k₁ a₁ i : ℕ) : ℝ) -
         (∑ i ∈ Finset.Iic ⟨M + t.1, by have := t.2; omega⟩, patchOcc d m₂ k₂ a₂ i : ℕ)) := by
  rw [sum_ηOfG_mul_occVec, sum_ηOfG_mul_occVec, ← Finset.sum_sub_distrib]
  simp_rw [mkSingletCfg_occ, ← mul_sub]
  let emb : Fin K₀ ↪ Fin (d - 1) :=
    ⟨fun t ↦ ⟨M + t.1, by have := t.2; omega⟩,
      fun t₁ t₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)) (fun j _ hj ↦ ?_),
    Finset.sum_map]
  · rfl
  · have hjout : j.1 < M ∨ M + K₀ ≤ j.1 := by
      by_contra hnot; push Not at hnot
      exact hj (Finset.mem_map.mpr ⟨⟨j.1 - M, by omega⟩, Finset.mem_univ _,
        Fin.ext (by change M + (j.1 - M) = j.1; omega)⟩)
    have he1 := patchOcc_sum_Iic_window_eq hm₁ hs₁ h1.1 h1.2 ⟨j.1, by omega⟩ hjout
    have he2 := patchOcc_sum_Iic_window_eq hm₂ hs₂ h2.1 h2.2 ⟨j.1, by omega⟩ hjout
    dsimp at he1 he2; rw [he1, he2, sub_self, mul_zero]

/-- Extensional characterization of `patchVec d M k a` by its three index regions. -/
theorem eq_patchVec_of_cases {d M k : ℕ} {f : Fin d → ℝ} {a : Fin k → ℝ}
    (h1 : ∀ i : Fin d, i.1 < M → f i = 2)
    (h2 : ∀ j : Fin k, ∀ i : Fin d, i.1 = M + j.1 → f i = a j)
    (h3 : ∀ i : Fin d, M + k ≤ i.1 → f i = 0) : f = patchVec d M k a := by
  ext i; rcases lt_or_ge i.1 M with h | h
  · rw [h1 i h, patchVec_apply_lt _ h]
  · rcases lt_or_ge i.1 (M + k) with hik | hik
    · let j : Fin k := ⟨i.1 - M, by omega⟩
      have hij : i.1 = M + j.1 := by dsimp [j]; omega
      rw [h2 j i hij, patchVec_apply_add _ hij]
    · rw [h3 i hik, patchVec_apply_ge _ hik]

/-- The first two entries of any valid singlet lineup (`r ≥ 2`) are `cfgC0` and `cfgC1`. -/
theorem validLineup_singlet_head {N d r : ℕ} (hN : Even N) (hN2 : 2 ≤ N)
    (hd : N / 2 + 1 ≤ d) (hr : 2 ≤ r) {l : Fin r → SpinConfigState N 0 d}
    (hl : IsValidLineup l) :
    l ⟨0, by omega⟩ =
      singletState (cfgC0 N d hN (by omega)) (cfgC0_spin hN (by omega)).1
        (cfgC0_spin hN (by omega)).2 ∧
    l ⟨1, by omega⟩ =
      singletState (cfgC1 N d hN hN2 hd) (cfgC1_spin hN hN2 hd).1 (cfgC1_spin hN hN2 hd).2 := by
  have hl0 : l ⟨0, by omega⟩ = singletState (cfgC0 N d hN (by omega))
      (cfgC0_spin hN (by omega)).1 (cfgC0_spin hN (by omega)).2 := by
    refine spinState_eq_of_cfg_eq ?_ (by rw [singletState_cfg]; exact (cfgC0_spin hN (by omega)).2)
    rw [singletState_cfg]
    by_contra hne
    have hlt := lt_of_le_of_ne (cfgC0_le hN (by omega) _) (Ne.symm hne)
    obtain ⟨a, ha, _⟩ := hl.respects_le (s₁ := singletState (cfgC0 N d hN (by omega))
      (cfgC0_spin hN (by omega)).1 (cfgC0_spin hN (by omega)).2)
      (by rw [singletState_cfg]; exact hlt) rfl
    exact absurd (Fin.lt_def.mp ha) (Nat.not_lt_zero _)
  refine ⟨hl0, ?_⟩
  refine spinState_eq_of_cfg_eq ?_ (by rw [singletState_cfg]; exact (cfgC1_spin hN hN2 hd).2)
  rw [singletState_cfg]
  have hne0 : (l ⟨1, by omega⟩).1.1 ≠ cfgC0 N d hN (by omega) := fun h ↦ by
    have h10 : l ⟨1, by omega⟩ = l ⟨0, by omega⟩ :=
      (spinState_eq_of_cfg_eq (by rw [singletState_cfg]; exact h)
        (by rw [singletState_cfg]; exact (cfgC0_spin hN (by omega)).2)).trans hl0.symm
    have hv := congrArg Fin.val (hl.injective h10); dsimp at hv; omega
  by_contra hne1
  have hlt := lt_of_le_of_ne (cfgC1_le_of_ne_cfgC0 hN hN2 hd hne0) (Ne.symm hne1)
  obtain ⟨a, ha, haeq⟩ := hl.respects_le (s₁ := singletState (cfgC1 N d hN hN2 hd)
    (cfgC1_spin hN hN2 hd).1 (cfgC1_spin hN hN2 hd).2)
    (by rw [singletState_cfg]; exact hlt) rfl
  have ha0 : a = ⟨0, by omega⟩ := by
    have hlt : a.1 < 1 := Fin.lt_def.mp ha
    exact Fin.ext (by dsimp; omega)
  rw [ha0, hl0] at haeq
  exact (singlet_strict_order hN hN2 hd).ne
    (by simpa [singletState_cfg] using congrArg (fun x ↦ x.1.1) haeq)

/-- Pin `l b = singletState c hc hm` in a valid lineup once `c ≤ (l b).1.1` and every earlier
entry is strictly below `c`. -/
theorem eq_singletState_of_le {N d r : ℕ} {l : Fin r → SpinConfigState N 0 d}
    (hl : IsValidLineup l) {c : OrbitalConfig N d} (hc : c.IsSpinValid 0)
    (hm : spinMultiplicity 0 c = 1) {b : Fin r} (hb : c ≤ (l b).1.1)
    (hprev : ∀ a : Fin r, a < b → (l a).1.1 < c) :
    l b = singletState c hc hm := by
  refine spinState_eq_of_cfg_eq ?_ (by rw [singletState_cfg]; exact hm)
  rw [singletState_cfg]
  by_contra hne
  obtain ⟨a, ha_lt, ha_eq⟩ := hl.respects_le (s₁ := singletState c hc hm)
    (by simpa [singletState_cfg] using lt_of_le_of_ne hb (Ne.symm hne)) rfl
  have hcfg := congrArg (fun x ↦ x.1.1) ha_eq
  rw [singletState_cfg] at hcfg
  exact (hprev a ha_lt).ne hcfg

end PolytopeHelpers

/-! ### 2. Singlet `r = 2` V-Representation and H-Representation -/

section SingletR2

/-- Unique generating vertex `(2,...,2, 1 + w 0, 1 - w 0, 0,...)` of `Σ_{N,0}(w)` for
`r = 2`. -/
def singletV2 (N d : ℕ) (w : Fin 2 → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.1 < N / 2 - 1 then 2
    else if i.1 = N / 2 - 1 then 1 + w 0
    else if i.1 = N / 2 then 1 - w 0
    else 0

/-- Definitional expansion of `singletV2`. -/
theorem singletV2_def (N d : ℕ) (w : Fin 2 → ℝ) :
    singletV2 N d w = fun i ↦ if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 1 + w 0
      else if i.1 = N / 2 then 1 - w 0
      else 0 := by
  delta singletV2; rfl

/-- Coordinate evaluation of `singletV2`. -/
@[simp, grind =]
theorem singletV2_apply (N d : ℕ) (w : Fin 2 → ℝ) (i : Fin d) :
    singletV2 N d w i = if i.1 < N / 2 - 1 then 2
      else if i.1 = N / 2 - 1 then 1 + w 0
      else if i.1 = N / 2 then 1 - w 0
      else 0 := by
  rw [singletV2_def]

private def singletLineup2 {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d) :
    Fin 2 → SpinConfigState N 0 d :=
  ![singletState (cfgC0 N d hN (by omega)) (cfgC0_spin hN (by omega)).1
      (cfgC0_spin hN (by omega)).2,
    singletState (cfgC1 N d hN hN2 hd) (cfgC1_spin hN hN2 hd).1 (cfgC1_spin hN hN2 hd).2]

private lemma singletLineup2_valid {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N)
    (hd : N / 2 + 1 ≤ d) : IsValidLineup (singletLineup2 hN hN2 hd) := by
  let g : Fin (d - 1) → ℝ := fun _ ↦ 1
  have hg : ∀ j, 0 < g j := fun _ ↦ zero_lt_one
  have h0cfg : (singletLineup2 hN hN2 hd 0).1.1 = cfgC0 N d hN (by omega) := by
    dsimp [singletLineup2]; rw [singletState_cfg]
  have h1cfg : (singletLineup2 hN hN2 hd 1).1.1 = cfgC1 N d hN hN2 hd := by
    dsimp [singletLineup2]; rw [singletState_cfg]
  rw [isValidLineup_def]; refine ⟨ηOfG g, ?_⟩
  rw [isEnforcedBy_def]; refine ⟨?_, (ηOfG_strictAnti hg).antitone, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl |
      (have hc := congrArg (fun x ↦ x.1.1) hab; dsimp at hc; rw [h0cfg, h1cfg] at hc;
        first | exact absurd hc (singlet_strict_order hN hN2 hd).ne |
          exact absurd hc (singlet_strict_order hN hN2 hd).ne')
  · intro a b hab _; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
      (dsimp; rw [h0cfg, h1cfg]; exact sum_occVec_mul_lt_of_lt_of_strictAnti
        (singlet_strict_order hN hN2 hd) (ηOfG_strictAnti hg))
  · intro a s hs _
    have hs0 : s.1.1 ≠ cfgC0 N d hN (by omega) := fun h ↦ hs ⟨0, spinState_eq_of_cfg_eq
      (h0cfg.trans h.symm) (by rw [h]; exact (cfgC0_spin hN (by omega)).2)⟩
    have hs1 : s.1.1 ≠ cfgC1 N d hN hN2 hd := fun h ↦ hs ⟨1, spinState_eq_of_cfg_eq
      (h1cfg.trans h.symm) (by rw [h]; exact (cfgC1_spin hN hN2 hd).2)⟩
    have hlt1 := lt_of_le_of_ne (cfgC1_le_of_ne_cfgC0 hN hN2 hd hs0) (Ne.symm hs1)
    have hlt : (singletLineup2 hN hN2 hd a).1.1 < s.1.1 := by
      fin_cases a <;> dsimp
      · rw [h0cfg]; exact (singlet_strict_order hN hN2 hd).trans hlt1
      · rw [h1cfg]; exact hlt1
    exact sum_occVec_mul_lt_of_lt_of_strictAnti hlt (ηOfG_strictAnti hg)

private lemma singletV2_eq_patchVec {N d : ℕ} (hN2 : 2 ≤ N) (w : Fin 2 → ℝ) :
    singletV2 N d w = patchVec d (N / 2 - 1) 2 ![1 + w 0, 1 - w 0] :=
  eq_patchVec_of_cases (fun i hi ↦ by simp [singletV2_apply, hi])
    (fun j i hij ↦ by
      fin_cases j <;> (dsimp at hij; simp only [singletV2_apply]
                       split_ifs <;> first | rfl | omega))
    (fun i hi ↦ by
      simp [singletV2_apply, show ¬ i.1 < N / 2 - 1 by omega,
        show i.1 ≠ N / 2 - 1 by omega, show i.1 ≠ N / 2 by omega])

private lemma singletV2_eq_lineupVertex {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N)
    (hd : N / 2 + 1 ≤ d) {w : Fin 2 → ℝ} (hsum : w 0 + w 1 = 1) :
    singletV2 N d w = lineupVertex w (singletLineup2 hN hN2 hd) := by
  rw [singletV2_eq_patchVec hN2]
  refine (lineupVertex_eq_patchVec (M := N / 2 - 1) (k := 2)
    (by simpa [Fin.sum_univ_two] using hsum)
    (a := ![ ![2, 0], ![1, 1] ]) (fun J ↦ ?_) (fun t ↦ ?_)).symm
  · fin_cases J <;> (dsimp [singletLineup2]; rw [singletState_cfg]) <;>
      (first | rw [cfgC0_def] | rw [cfgC1_def]) <;>
      refine occVec_mkSingletCfg_eq_patchVec (by omega) _ _ (by omega) (by omega) (by omega)
        fun t ↦ ?_ <;>
      (fin_cases t <;> dsimp <;> rw [patchOcc_eq_dite] <;> dsimp <;> split_ifs <;>
        first | omega | simp)
  · fin_cases t <;> simp [Fin.sum_univ_two] <;> linarith

/-- **Singlet `r = 2` generating vertices**: under `Even N`, `2 ≤ N`, `N / 2 + 1 ≤ d`, and
`w 0 + w 1 = 1`, the unique generating vertex is `singletV2 N d w`. -/
theorem generatingVertices_singlet_two {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N)
    (hd : N / 2 + 1 ≤ d) {w : Fin 2 → ℝ} (hsum : w 0 + w 1 = 1) :
    generatingVertices N 0 d 2 w = {singletV2 N d w} := by
  ext v; simp only [generatingVertices_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h ▸ ⟨singletLineup2 hN hN2 hd, singletLineup2_valid hN hN2 hd,
      singletV2_eq_lineupVertex hN hN2 hd hsum⟩⟩
  rintro ⟨l, hl, rfl⟩
  obtain ⟨hl0, hl1⟩ := validLineup_singlet_head hN hN2 hd le_rfl hl
  have hleq : l = singletLineup2 hN hN2 hd := by
    funext i; fin_cases i <;> [exact hl0; exact hl1]
  rw [hleq, singletV2_eq_lineupVertex hN hN2 hd hsum]

/-- Singlet `r = 2` H-representation constraints on `TauCeti.decSort lam`: Pauli bounds
`0 ≤ λ↓_i ≤ 2`, particle normalization `∑ λ↓_i = N`, and `prefixSum (N / 2) λ↓ ≤ N - 1 + w 0`. -/
def SatisfiesSingletR2Constraints (N d : ℕ) (w : Fin 2 → ℝ) (lam : Fin d → ℝ) : Prop :=
  let x := TauCeti.decSort lam
  (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 2) ∧
    (∑ i : Fin d, x i = (N : ℝ)) ∧
    TauCeti.prefixSum (N / 2) x ≤ (N : ℝ) - 1 + w 0

/-- Definitional expansion of `SatisfiesSingletR2Constraints`. -/
theorem satisfiesSingletR2Constraints_def (N d : ℕ) (w : Fin 2 → ℝ) (lam : Fin d → ℝ) :
    SatisfiesSingletR2Constraints N d w lam ↔
      (∀ i : Fin d, 0 ≤ TauCeti.decSort lam i ∧ TauCeti.decSort lam i ≤ 2) ∧
        (∑ i : Fin d, TauCeti.decSort lam i = (N : ℝ)) ∧
        TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) ≤ (N : ℝ) - 1 + w 0 := by
  delta SatisfiesSingletR2Constraints; rfl

private lemma singletV2_antitone {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d)
    {w : Fin 2 → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) (hsum : w 0 + w 1 = 1) :
    Antitone (singletV2 N d w) := by
  rw [singletV2_eq_lineupVertex hN hN2 hd hsum]
  exact lineupVertex_antitone hw hw0 (singletLineup2_valid hN hN2 hd)

private lemma singletV2_bounds {N d : ℕ} {w : Fin 2 → ℝ} (hw0 : 0 ≤ w 0) (hw1 : w 0 ≤ 1)
    (i : Fin d) : 0 ≤ singletV2 N d w i ∧ singletV2 N d w i ≤ 2 := by
  simp only [singletV2_apply]; split_ifs <;> constructor <;> linarith

/-- Exact evaluation of `2 * min m (N / 2 - r)` for even `N` and `r ≤ N / 2`. -/
theorem two_mul_min_sub_eq {N r : ℕ} (hN : Even N) (hr : r ≤ N / 2) (m : ℕ) :
    2 * ((min m (N / 2 - r) : ℕ) : ℝ) =
      if m < N / 2 - r + 1 then 2 * (m : ℝ) else (N : ℝ) - 2 * (r : ℝ) := by
  obtain ⟨k, hk⟩ := id hN
  have hNcast : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by exact_mod_cast (by omega : N / 2 * 2 = N)
  rcases lt_or_ge m (N / 2 - r + 1) with hm | hm
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, min_eq_left (by omega)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm), min_eq_right (by omega),
      Nat.cast_sub (by omega)]
    linarith

private lemma singletV2_prefixSum {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d)
    (w : Fin 2 → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (singletV2 N d w) =
      if m < N / 2 then 2 * (m : ℝ)
      else if m = N / 2 then (N : ℝ) - 1 + w 0
      else (N : ℝ) := by
  rw [singletV2_eq_patchVec hN2, patchVec_prefixSum (by omega),
    two_mul_min_sub_eq hN (by omega) m, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, add_zero,
    show N / 2 - 1 + 1 = N / 2 from by omega, Nat.cast_one]
  split_ifs <;> first | omega | ring

/-- **Singlet `r = 2` V-rep = H-rep**: `lam ∈ spectralPolytopeVRep N 0 d 2 w` if and only if
`SatisfiesSingletR2Constraints N d w lam`. -/
theorem singlet_r2_vrep_iff_hrep {N d : ℕ} (hN : Even N) (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d)
    {w : Fin 2 → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) (hsum : w 0 + w 1 = 1)
    {lam : Fin d → ℝ} :
    lam ∈ spectralPolytopeVRep N 0 d 2 w ↔ SatisfiesSingletR2Constraints N d w lam := by
  rw [spectralPolytopeVRep_def, generatingVertices_singlet_two hN hN2 hd hsum,
    Convex.mem_permOrbitHull_singleton_iff_majorizedBy,
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, satisfiesSingletR2Constraints_def]
  have hw00 : 0 ≤ w 0 := hw0 0
  have hw01 : w 0 ≤ 1 := by linarith [hw0 1]
  have hv_anti := singletV2_antitone hN hN2 hd hw hw0 hsum
  have hv_sum : ∑ i : Fin d, singletV2 N d w i = (N : ℝ) := by
    rw [singletV2_eq_lineupVertex hN hN2 hd hsum]
    exact sum_lineupVertex (by simpa [Fin.sum_univ_two] using hsum) _
  refine ⟨?_, ?_⟩
  · rintro ⟨hsub, hsum_eq⟩
    have hmaj := TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨hsub, hsum_eq⟩
    refine ⟨decSort_bounds_of_majorizedBy hmaj (fun j ↦ (singletV2_bounds hw00 hw01 j).1)
        (fun j ↦ (singletV2_bounds hw00 hw01 j).2),
      by rw [TauCeti.sum_decSort, hsum_eq, hv_sum], ?_⟩
    have hN2_sub := TauCeti.weaklySubmajorizedBy_def.mp hsub (N / 2)
    rw [TauCeti.decSort_eq_self_of_antitone hv_anti,
      singletV2_prefixSum hN hN2 hd w (N / 2)] at hN2_sub
    simpa [lt_irrefl] using hN2_sub
  · rintro ⟨hbounds, hsum_dec, hcon⟩
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun m ↦ ?_,
      by rw [← TauCeti.sum_decSort lam, hsum_dec, hv_sum]⟩
    rw [TauCeti.decSort_eq_self_of_antitone hv_anti, singletV2_prefixSum hN hN2 hd w m]
    split_ifs with hm1 hm2
    · exact prefixSum_le_two_mul_of_le_two (fun i ↦ (hbounds i).2) m
    · subst hm2; exact hcon
    · rw [← hsum_dec]; exact prefixSum_le_sum_of_nonneg (fun i ↦ (hbounds i).1) m

end SingletR2

end Papers.arxiv_2412_01805
