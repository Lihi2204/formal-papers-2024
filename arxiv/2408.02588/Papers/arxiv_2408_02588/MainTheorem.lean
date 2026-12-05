module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simón Piga, Nicolás Sanhueza-Matamala,
and Mathias Schacht, "The codegree Turán density of 3-uniform tight cycles",
arXiv:2408.02588v1, https://arxiv.org/abs/2408.02588v1 (DOI: 10.1016/j.jctb.2025.07.007).
Original paper copyright (c) 2024 Simón Piga, Nicolás Sanhueza-Matamala, and Mathias Schacht,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2408_02588/README.md for full attribution details.
-/

public import Papers.arxiv_2408_02588.CodegreeTuran
public import Papers.arxiv_2408_02588.CycleConstructions

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Papers.arxiv_2408_02588.HomomorphicTenCycle

/-!
# The Codegree Turán Density of `3`-Uniform Tight Cycles

This module completes the formalization of the main results of Simón Piga, Nicolás
Sanhueza-Matamala, and Mathias Schacht, *"The codegree Turán density of 3-uniform tight cycles"*
(`arXiv:2408.02588v1`), under standard Lean axioms:

1. **Zero codegree Turán density when `3 ∣ ℓ`**: combining `γ(F) ≤ π(F)` with the tripartite
   Turán-density vanishing `π(C_ℓ) = 0` yields `γ(C_ℓ) = 0` whenever `3 ∣ ℓ`
   (`codegTuranDensity_tightCycle_eq_zero_of_three_dvd`).
2. **Modulo-`3` lower bound `1 / 3 ≤ γ(C_ℓ)` when `¬ 3 ∣ ℓ`**: the residue-sum hypergraph
   `modThreeExample n` satisfies `n / 3 - 1 ≤ δ_2(modThreeExample n)`
   (`minCodegree_modThreeExample_ge`) and avoids `C_ℓ` whenever `¬ 3 ∣ ℓ`, yielding
   `1 / 3 ≤ γ(C_ℓ)` (`one_third_le_codegTuranDensity_tightCycle_of_not_three_dvd`).
3. **Homomorphism reductions between tight cycles**: wrap-around and multi-traversal homomorphisms
   combine with Mubayi–Zhao homomorphism monotonicity to give `γ(C_{ℓ + 3}) ≤ γ(C_ℓ)`
   (`codegTuranDensity_tightCycle_add_three_le`), `γ(C_{ℓ + 3k}) ≤ γ(C_ℓ)`
   (`codegTuranDensity_tightCycle_add_mul_three_le`), and `γ(C_{tℓ}) ≤ γ(C_ℓ)`
   (`codegTuranDensity_tightCycle_mul_le`).
4. **Determination of `γ(C_{10})` and `γ(C_ℓ)`**: combining the homomorphic `10`-cycle theorem
   above codegree density `1 / 3` with homomorphic supersaturation yields `γ(C_{10}) ≤ 1 / 3`
   (`codegTuranDensity_tightCycle_ten_le_one_third`), `γ(C_{10}) = 1 / 3`
   (`codegTuranDensity_tightCycle_ten_eq_one_third`), and `γ(C_ℓ) = 1 / 3` for all
   `ℓ ∈ {10, 13, 16}` and all `ℓ ≥ 19` not divisible by `3`
   (`codegTuranDensity_tightCycle_eq_one_third`, `codegTuranDensity_tightCycle_eq_one_third'`).
5. **Asymptotic `(ε, n_0)` copy-containment formulations and concluding reduction**: universe-
   polymorphic copy-containment statements for `C_{10}` and for every `ℓ ∈ {10, 13, 16}` or
   `ℓ ≥ 19` (`exists_embeds_tightCycle_ten_of_codegree_ge`,
   `exists_embeds_tightCycle_of_codegree_ge`), the reduction of `γ(C_ℓ) = 1 / 3` for all `ℓ ≥ 5`
   with `¬ 3 ∣ ℓ` to `γ(C_5) ≤ 1 / 3` and `γ(C_7) ≤ 1 / 3`
   (`codegTuranDensity_tightCycle_eq_one_third_of_five_and_seven`), and concrete `Fin 12`
   witnesses (`modThreeExample_twelve_witness`, `complete_twelve_embeds_tightCycle_ten_witness`).

## Main declarations

- `Papers.arxiv_2408_02588.codegTuranDensity_tightCycle_eq_zero_of_three_dvd`
- `Papers.arxiv_2408_02588.minCodegree_modThreeExample_ge`,
  `one_third_le_codegTuranDensity_tightCycle_of_not_three_dvd`
- `Papers.arxiv_2408_02588.codegTuranDensity_tightCycle_add_three_le`,
  `codegTuranDensity_tightCycle_add_mul_three_le`,
  `codegTuranDensity_tightCycle_mul_le`
- `Papers.arxiv_2408_02588.codegTuranDensity_tightCycle_ten_le_one_third`,
  `codegTuranDensity_tightCycle_ten_eq_one_third`
- `Papers.arxiv_2408_02588.codegTuranDensity_tightCycle_eq_one_third`,
  `codegTuranDensity_tightCycle_eq_one_third'`
- `Papers.arxiv_2408_02588.exists_embeds_tightCycle_ten_of_codegree_ge`,
  `exists_embeds_tightCycle_of_codegree_ge`
- `Papers.arxiv_2408_02588.codegTuranDensity_tightCycle_eq_one_third_of_five_and_seven`
- `Papers.arxiv_2408_02588.modThreeExample_twelve_witness`,
  `complete_twelve_embeds_tightCycle_ten_witness`

## Source correspondence

All references below correspond to `CodegC10.tex`
(`arXiv:2408.02588v1`):

- Abstract, lines 443–444 (`(1 / 3 + ε) n` pair-codegree copy containment for `C_{10}` and for
  `C_ℓ` with `ℓ ≥ 19`): `exists_embeds_tightCycle_ten_of_codegree_ge`,
  `exists_embeds_tightCycle_of_codegree_ge`.
- Section 1, line 491 (`γ(C_ℓ) = 0` when `3 ∣ ℓ`):
  `codegTuranDensity_tightCycle_eq_zero_of_three_dvd`.
- Section 1, line 494 and `\label{example}` (Example 1.1, lines 498–508):
  `minCodegree_modThreeExample_ge`, `one_third_le_codegTuranDensity_tightCycle_of_not_three_dvd`,
  `modThreeExample_twelve_witness`.
- `\label{thm:main}` (Theorem 1.2, lines 515–517):
  `codegTuranDensity_tightCycle_eq_one_third`, `codegTuranDensity_tightCycle_eq_one_third'`.
- Section 1, lines 528–531 and Section 2, lines 539–650 (cycle-homomorphism reductions and
  `γ(C_{10}) = 1 / 3`): `codegTuranDensity_tightCycle_add_three_le`,
  `codegTuranDensity_tightCycle_add_mul_three_le`, `codegTuranDensity_tightCycle_mul_le`,
  `codegTuranDensity_tightCycle_ten_le_one_third`, `codegTuranDensity_tightCycle_ten_eq_one_third`,
  `complete_twelve_embeds_tightCycle_ten_witness`.
- Section 3, lines 655–657 (reduction of all `ℓ ≥ 5` with `¬ 3 ∣ ℓ` to `C_5` and `C_7`):
  `codegTuranDensity_tightCycle_eq_one_third_of_five_and_seven`.

-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2408_02588

/-! ### 1. Zero Codegree Turán Density When `3 ∣ ℓ` -/

section DivisibleByThree

/-- Whenever `3 ≤ ℓ` and `3 ∣ ℓ`, the `3`-uniform tight cycle `tightCycle 3 ℓ hℓ` has codegree
Turán density `0`. -/
theorem codegTuranDensity_tightCycle_eq_zero_of_three_dvd {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hdvd : 3 ∣ ℓ) :
    codegTuranDensity (tightCycle 3 ℓ hℓ) = 0 :=
  le_antisymm
    ((codegTuranDensity_le_singleTuranDensity _).trans_eq
      (singleTuranDensity_tightCycle_eq_zero_of_three_dvd hℓ hdvd))
    (codegTuranDensity_nonneg _)

end DivisibleByThree

/-! ### 2. Modulo-`3` Minimum Codegree and Lower Bound `1 / 3 ≤ γ(C_ℓ)` -/

section LowerBound

/-- For every `n : ℕ`, the modulo-`3` residue-sum `3`-uniform hypergraph `modThreeExample n` has
minimum codegree at least `n / 3 - 1`. -/
theorem minCodegree_modThreeExample_ge (n : ℕ) :
    n / 3 - 1 ≤ minCodegree (modThreeExample n) := by
  by_cases hn : n < 2
  · have hzero : n / 3 - 1 = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _
  · exact (le_minCodegree_iff (by simpa using not_lt.mp hn)).mpr fun _ hS ↦
      codegree_modThreeExample_ge hS

/-- Whenever `3 ≤ ℓ` and `¬ 3 ∣ ℓ`, the codegree Turán density of `tightCycle 3 ℓ hℓ` is at least
`1 / 3`. -/
theorem one_third_le_codegTuranDensity_tightCycle_of_not_three_dvd {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hndvd : ¬ 3 ∣ ℓ) :
    1 / 3 ≤ codegTuranDensity (tightCycle 3 ℓ hℓ) := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) - (5 / 3 : ℝ) / (n : ℝ)) atTop (nhds (1 / 3)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub
      ((tendsto_const_nhds (x := (5 / 3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine le_codegTuranDensity_of_eventually_ge hlim ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  refine ⟨modThreeExample n, not_embeds_modThreeExample_of_not_three_dvd hℓ hndvd n, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnat : n ≤ 3 * (n / 3 - 1) + 5 := by omega
  have hmin : n / 3 - 1 ≤ minCodegree (modThreeExample n) := minCodegree_modThreeExample_ge n
  have hle_nat : n ≤ 3 * minCodegree (modThreeExample n) + 5 := by omega
  have hle_real : (n : ℝ) ≤ 3 * (minCodegree (modThreeExample n) : ℝ) + 5 := by
    exact_mod_cast hle_nat
  rw [sub_le_iff_le_add]
  calc (1 / 3 : ℝ)
      = (n : ℝ) / (3 * (n : ℝ)) := by field_simp [hn_pos.ne']
    _ ≤ (3 * (minCodegree (modThreeExample n) : ℝ) + 5) / (3 * (n : ℝ)) :=
        div_le_div_of_nonneg_right hle_real (by positivity)
    _ = (minCodegree (modThreeExample n) : ℝ) / (n : ℝ) + (5 / 3 : ℝ) / (n : ℝ) := by
        field_simp [hn_pos.ne']

end LowerBound

/-! ### 3. Cycle-to-Cycle Codegree Turán Density Reductions -/

section CycleReductions

/-- Wrapping the last three vertices gives `γ(C_{ℓ + 3}) ≤ γ(C_ℓ)` for every `ℓ ≥ 3`. -/
theorem codegTuranDensity_tightCycle_add_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    codegTuranDensity (tightCycle 3 (ℓ + 3) (by omega)) ≤
      codegTuranDensity (tightCycle 3 ℓ hℓ) :=
  codegTuranDensity_mono_of_isHom (exists_isHom_tightCycle_add_three hℓ)

/-- Iterating the wrap-around homomorphism `k` times gives `γ(C_{ℓ + 3 * k}) ≤ γ(C_ℓ)` for every
`ℓ ≥ 3` and `k : ℕ`. -/
theorem codegTuranDensity_tightCycle_add_mul_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (k : ℕ) :
    codegTuranDensity (tightCycle 3 (ℓ + 3 * k) (by omega)) ≤
      codegTuranDensity (tightCycle 3 ℓ hℓ) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (codegTuranDensity_tightCycle_add_three_le (ℓ := ℓ + 3 * k) (by omega)).trans ih

/-- Winding `t ≥ 1` times around `C_ℓ` gives `γ(C_{t * ℓ}) ≤ γ(C_ℓ)` for every `ℓ ≥ 3`. -/
theorem codegTuranDensity_tightCycle_mul_le {ℓ t : ℕ} (hℓ : 3 ≤ ℓ) (ht : 1 ≤ t) :
    codegTuranDensity (tightCycle 3 (t * ℓ) (by nlinarith)) ≤
      codegTuranDensity (tightCycle 3 ℓ hℓ) :=
  codegTuranDensity_mono_of_isHom ⟨tightCycleMulMap hℓ, isHom_tightCycleMulMap hℓ ht⟩

private lemma codegTuranDensity_tightCycle_le_of_eq_add_mul_three {ℓ m k : ℕ}
    (hℓ3 : 3 ≤ ℓ) (hm3 : 3 ≤ m) (hEq : ℓ = m + 3 * k) :
    codegTuranDensity (tightCycle 3 ℓ hℓ3) ≤ codegTuranDensity (tightCycle 3 m hm3) := by
  subst hEq
  exact codegTuranDensity_tightCycle_add_mul_three_le hm3 k

end CycleReductions

/-! ### 4. Codegree Turán Density of `C_{10}` and Main Determination Theorem -/

section MainResults

/-- The `3`-uniform tight cycle of length `10` has codegree Turán density at most `1 / 3`. -/
theorem codegTuranDensity_tightCycle_ten_le_one_third :
    codegTuranDensity (tightCycle 3 10 (by decide)) ≤ 1 / 3 := by
  refine codegTuranDensity_le_of_eventually_isHom (tightCycle 3 10 (by decide)) (by positivity)
    fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop 9] with n hn H hHmin
  exact exists_isHom_tightCycle_ten_of_codegree_ge hε H (by simpa using hn) fun S hS ↦ by
    simpa only [Fintype.card_fin] using
      hHmin.trans (by exact_mod_cast minCodegree_le_codegree H hS)

/-- The `3`-uniform tight cycle of length `10` has codegree Turán density equal to `1 / 3`. -/
theorem codegTuranDensity_tightCycle_ten_eq_one_third :
    codegTuranDensity (tightCycle 3 10 (by decide)) = 1 / 3 :=
  le_antisymm codegTuranDensity_tightCycle_ten_le_one_third
    (one_third_le_codegTuranDensity_tightCycle_of_not_three_dvd (by decide) (by decide))

/-- Explicit-bound variant of `codegTuranDensity_tightCycle_eq_one_third`: for `ℓ ∈ {10, 13, 16}`
or `ℓ ≥ 19` with `¬ 3 ∣ ℓ`, the `3`-uniform tight cycle `tightCycle 3 ℓ hℓ3` has codegree Turán
density `1 / 3`. -/
theorem codegTuranDensity_tightCycle_eq_one_third' {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ)
    (hℓ : ℓ ∈ ({10, 13, 16} : Set ℕ) ∨ (19 ≤ ℓ ∧ ¬ 3 ∣ ℓ)) :
    codegTuranDensity (tightCycle 3 ℓ hℓ3) = 1 / 3 := by
  have hndvd : ¬ 3 ∣ ℓ := by
    rcases hℓ with (rfl | rfl | rfl) | ⟨_, hnd⟩ <;> omega
  refine le_antisymm ?_ (one_third_le_codegTuranDensity_tightCycle_of_not_three_dvd hℓ3 hndvd)
  have hrem : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
  rcases hrem with hmod1 | hmod2
  · have h10 : 10 ≤ ℓ := by rcases hℓ with (rfl | rfl | rfl) | ⟨h, _⟩ <;> omega
    exact (codegTuranDensity_tightCycle_le_of_eq_add_mul_three hℓ3 (by decide : 3 ≤ 10)
      (k := (ℓ - 10) / 3) (by omega)).trans codegTuranDensity_tightCycle_ten_le_one_third
  · have h20 : 20 ≤ ℓ := by rcases hℓ with (rfl | rfl | rfl) | ⟨h, _⟩ <;> omega
    have h20_le : codegTuranDensity (tightCycle 3 20 (by decide)) ≤ 1 / 3 :=
      (codegTuranDensity_tightCycle_mul_le (ℓ := 10) (t := 2) (by decide) (by decide)).trans
        codegTuranDensity_tightCycle_ten_le_one_third
    exact (codegTuranDensity_tightCycle_le_of_eq_add_mul_three hℓ3 (by decide : 3 ≤ 20)
      (k := (ℓ - 20) / 3) (by omega)).trans h20_le

/-- **Codegree Turán density of `3`-uniform tight cycles**: for `ℓ ∈ {10, 13, 16}` and for every
`ℓ ≥ 19` not divisible by `3`, the `3`-uniform tight cycle of length `ℓ` has codegree Turán density
`1 / 3`. -/
theorem codegTuranDensity_tightCycle_eq_one_third {ℓ : ℕ}
    (hℓ : ℓ ∈ ({10, 13, 16} : Set ℕ) ∨ (19 ≤ ℓ ∧ ¬ 3 ∣ ℓ)) :
    codegTuranDensity
      (tightCycle 3 ℓ (by rcases hℓ with (rfl | rfl | rfl) | ⟨h, _⟩ <;> omega)) = 1 / 3 :=
  codegTuranDensity_tightCycle_eq_one_third' _ hℓ

end MainResults

/-! ### 5. Asymptotic `(ε, n_0)` Copy-Containment Theorems and Concluding Reduction -/

section CopyContainmentAndRemarks

private lemma exists_embeds_of_codegTuranDensity_le {U : Type*} [Fintype U]
    {F : UniformHypergraph 3 U} {α : ℝ} (hF : codegTuranDensity F ≤ α) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V),
      n₀ ≤ Fintype.card V →
      (∀ S : Finset V, #S = 2 → (α + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ)) →
      F.Embeds H := by
  have hlt := (tendsto_codegTuranNumber_div F).eventually
    (gt_mem_nhds (show codegTuranDensity F < α + ε by linarith))
  rcases eventually_atTop.mp hlt with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 2, fun {V} _ _ H hn hdeg ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hne2 : ((univ : Finset V).powersetCard 2).Nonempty := by
    rw [← card_pos, card_powersetCard, card_univ]
    exact Nat.choose_pos hn_2
  rcases exists_mem_eq_inf' hne2 H.codegree with ⟨S₀, hS₀, hinf⟩
  have hmin_eq : minCodegree H = H.codegree S₀ := by
    simp only [minCodegree_def, hne2, ↓reduceDIte, hinf]
  have hmin_ge : (α + ε) * (n : ℝ) ≤ (minCodegree H : ℝ) := by
    rw [hmin_eq]
    exact hdeg S₀ (mem_powersetCard.mp hS₀).2
  have hturan_lt : (codegTuranNumber F n : ℝ) < (minCodegree H : ℝ) :=
    ((div_lt_iff₀ hn_pos).mp (hN₁ n hn_N₁)).trans_le hmin_ge
  by_contra hnot
  have hle : minCodegree H ≤ codegTuranNumber F n :=
    minCodegree_le_codegTuranNumber_of_fintype hnot
  exact (not_le_of_gt hturan_lt) (by exact_mod_cast hle)

/-- For every `ε > 0`, there exists `n₀ : ℕ` such that every finite `3`-uniform hypergraph `H` on
at least `n₀` vertices whose `2`-element vertex subsets satisfy
`(1 / 3 + ε) * |V| ≤ H.codegree S` contains an embedded copy of `tightCycle 3 10`. -/
theorem exists_embeds_tightCycle_ten_of_codegree_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V),
      n₀ ≤ Fintype.card V →
      (∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ)) →
      (tightCycle 3 10 (by decide)).Embeds H :=
  exists_embeds_of_codegTuranDensity_le codegTuranDensity_tightCycle_ten_le_one_third hε

/-- For every `ℓ ∈ {10, 13, 16}` or `ℓ ≥ 19` (whether divisible by `3` or not) and every `ε > 0`,
there exists `n₀ : ℕ` such that every finite `3`-uniform hypergraph `H` on at least `n₀` vertices
whose `2`-element vertex subsets satisfy `(1 / 3 + ε) * |V| ≤ H.codegree S` contains an embedded
copy of `tightCycle 3 ℓ`. -/
theorem exists_embeds_tightCycle_of_codegree_ge {ℓ : ℕ}
    (hℓ : ℓ ∈ ({10, 13, 16} : Set ℕ) ∨ 19 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : UniformHypergraph 3 V),
      n₀ ≤ Fintype.card V →
      (∀ S : Finset V, #S = 2 → (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (H.codegree S : ℝ)) →
      (tightCycle 3 ℓ (by rcases hℓ with (rfl | rfl | rfl) | h <;> omega)).Embeds H := by
  let hℓ3 : 3 ≤ ℓ := by rcases hℓ with (rfl | rfl | rfl) | h <;> omega
  have hle : codegTuranDensity (tightCycle 3 ℓ hℓ3) ≤ 1 / 3 := by
    by_cases hdvd : 3 ∣ ℓ
    · rw [codegTuranDensity_tightCycle_eq_zero_of_three_dvd hℓ3 hdvd]
      positivity
    · have hℓ' : ℓ ∈ ({10, 13, 16} : Set ℕ) ∨ (19 ≤ ℓ ∧ ¬ 3 ∣ ℓ) :=
        hℓ.imp id fun h19 ↦ ⟨h19, hdvd⟩
      rw [codegTuranDensity_tightCycle_eq_one_third' hℓ3 hℓ']
  exact exists_embeds_of_codegTuranDensity_le hle hε

/-- **Concluding reduction to `C_5` and `C_7`**: if `γ(C_5) ≤ 1 / 3` and `γ(C_7) ≤ 1 / 3`, then
`γ(C_ℓ) = 1 / 3` for every `ℓ ≥ 5` not divisible by `3`. -/
theorem codegTuranDensity_tightCycle_eq_one_third_of_five_and_seven
    (h5 : codegTuranDensity (tightCycle 3 5 (by decide)) ≤ 1 / 3)
    (h7 : codegTuranDensity (tightCycle 3 7 (by decide)) ≤ 1 / 3)
    {ℓ : ℕ} (hℓ : 5 ≤ ℓ) (hndvd : ¬ 3 ∣ ℓ) :
    codegTuranDensity (tightCycle 3 ℓ (by omega)) = 1 / 3 := by
  refine le_antisymm ?_
    (one_third_le_codegTuranDensity_tightCycle_of_not_three_dvd (by omega) hndvd)
  have hrem : ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
  rcases hrem with hmod1 | hmod2
  · have h7_le : 7 ≤ ℓ := by omega
    exact (codegTuranDensity_tightCycle_le_of_eq_add_mul_three (by omega) (by decide : 3 ≤ 7)
      (k := (ℓ - 7) / 3) (by omega)).trans h7
  · exact (codegTuranDensity_tightCycle_le_of_eq_add_mul_three (by omega) (by decide : 3 ≤ 5)
      (k := (ℓ - 5) / 3) (by omega)).trans h5

end CopyContainmentAndRemarks

/-! ### 6. Intended-Domain Non-Vacuity and Sharpness Witnesses on `Fin 12` -/

section Witnesses

/-- Concrete sharpness and divisibility witness on `Fin 12`: `modThreeExample 12` has minimum
codegree equal to `3` (`= 12 / 3 - 1`), embeds the tripartite `6`-cycle `tightCycle 3 6`, and does
not embed the `10`-cycle `tightCycle 3 10`. -/
theorem modThreeExample_twelve_witness :
    minCodegree (modThreeExample 12) = 3 ∧
      (tightCycle 3 6 (by decide)).Embeds (modThreeExample 12) ∧
      ¬ (tightCycle 3 10 (by decide)).Embeds (modThreeExample 12) := by
  refine ⟨le_antisymm ?_ (minCodegree_modThreeExample_ge 12), ?_,
    not_embeds_modThreeExample_of_not_three_dvd (by decide) (by decide) 12⟩
  · have hle : minCodegree (modThreeExample 12) ≤ (modThreeExample 12).codegree {0, 2} :=
      minCodegree_le_codegree_pair (modThreeExample 12) (by decide)
    have hsub : pairNeighbors (modThreeExample 12) {0, 2} ⊆ (modThreePart 12 2).erase 2 := by
      intro w hw
      have hedge : insert w ({0, 2} : Finset (Fin 12)) ∈ (modThreeExample 12).edges :=
        mem_pairNeighbors_iff.mp hw
      have hwnot : w ∉ ({0, 2} : Finset (Fin 12)) :=
        notMem_of_mem_pairNeighbors (by decide : #({0, 2} : Finset (Fin 12)) = 2) hw
      rcases mem_modThreeExample_edges_iff.mp hedge with ⟨_, hsum⟩
      rw [sum_insert hwnot, sum_pair (by decide : (0 : Fin 12) ≠ 2)] at hsum
      have hw2 : (w.1 : ZMod 3) = 2 := by
        have h02 : (((0 : Fin 12).1 : ZMod 3) + ((2 : Fin 12).1 : ZMod 3)) = 2 := by decide
        rw [h02] at hsum
        exact (by decide : ∀ x : ZMod 3, x + 2 = 1 → x = 2) (w.1 : ZMod 3) hsum
      refine mem_erase.mpr ⟨fun hw_eq ↦ hwnot (by simp [hw_eq]), mem_modThreePart_iff.mpr hw2⟩
    have hcard_er : #((modThreePart 12 2).erase 2) = 3 := by
      have hmem2 : (2 : Fin 12) ∈ modThreePart 12 2 := by rw [mem_modThreePart_iff]; decide
      rw [card_erase_of_mem hmem2, card_modThreePart_eq_div_three (by decide : 3 ∣ 12) 2]
    rw [← card_pairNeighbors_eq_codegree (modThreeExample 12)
      (by decide : #({0, 2} : Finset (Fin 12)) = 2)] at hle
    exact hle.trans ((card_le_card hsub).trans_eq hcard_er)
  · let f : Fin 6 → Fin 12 := ![0, 3, 1, 6, 9, 4]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_tightCycle_three_iff.mpr fun i ↦ ?_⟩⟩
    rw [mem_modThreeExample_edges_iff]
    fin_cases i <;> decide

/-- Concrete non-vacuity witness on `Fin 12` above the `(1 / 3 + ε) * n` codegree threshold
(`ε = 1 / 6`): `complete 3 (Fin 12)` satisfies
`(1 / 3 + 1 / 6) * 12 ≤ minCodegree (complete 3 (Fin 12))` and embeds `tightCycle 3 10`. -/
theorem complete_twelve_embeds_tightCycle_ten_witness :
    (1 / 3 + 1 / 6 : ℝ) * 12 ≤ (minCodegree (complete 3 (Fin 12)) : ℝ) ∧
      (tightCycle 3 10 (by decide)).Embeds (complete 3 (Fin 12)) := by
  refine ⟨?_, ?_⟩
  · rw [minCodegree_complete (by decide : 2 ≤ Fintype.card (Fin 12)), Fintype.card_fin]
    norm_num
  · refine embeds_iff.mpr ⟨Fin.castLE (by decide : 10 ≤ 12), isEmbed_iff.mpr
      ⟨Fin.castLE_injective _, isHom_complete_right_of_injective (Fin.castLE_injective _)⟩⟩

end Witnesses

end Papers.arxiv_2408_02588
