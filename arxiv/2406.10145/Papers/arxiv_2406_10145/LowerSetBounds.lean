module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelqoddous Moussa, Moulay Abdellah
   Chkifa, "Reconstruction Plans and Efficient Rank-1 Lattice Construction for Chebyshev
   Expansions Over Lower Sets", arXiv:2406.10145, https://arxiv.org/abs/2406.10145. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10145.LowerSets
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.PiLex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirrored Cardinality Bounds and Explicit Extremal Characterizations

Mirrored multi-index cardinality inequalities and explicit maximal and extremal element
characterizations for downward-closed multi-index sets in `\mathbb{N}_0^d` under standard Lean
axioms.

We establish the explicit injection `\mathcal{M}(\Lambda) \hookrightarrow \Lambda \oplus \Lambda`
via `h \mapsto 2|h| - \mathbf{1}_{h < 0}`, the sharp inequality
`\#\mathcal{M}(\Lambda) \le \#(\Lambda \oplus \Lambda)` with equality exclusively for block sets
`\mathcal{B}_k`, the dimension-independent Chkifa–Cohen–DeVore–Schwab mirrored cardinality bound
`\#\mathcal{M}(\Lambda) \le (\#\Lambda)^{\log 3 / \log 2}`, and explicit formulas for maximal and
extremal sets across block, cross, and weighted and isotropic simplex families.

## Main declarations

- `Papers.arxiv_2406_10145.mirroredToSumEmbed`, `card_mirroredFinset_le_card_add`,
  `card_mirroredFinset_eq_card_add_iff`, `card_mirroredFinset_le_rpow_log_three_div_log_two`,
  `card_mirroredFinset_le_max`: embedding `\mathcal{M}(\Lambda) \hookrightarrow \Lambda \oplus
  \Lambda`, block equality characterization, and mirrored cardinality bounds.
- `Papers.arxiv_2406_10145.extremalRankOneFinset`, `extremalHigherFinset`, `setSupportFinset`,
  `maximalSet_blockSet`, `maximalFinset_blockFinset`, `maximalFinset_crossFinset`,
  `maximalFinset_simplexFinset`, `mem_extremalFinset_blockFinset`, `extremalFinset_crossFinset`,
  `extremalRankOneFinset_simplexFinset`, `extremalHigherFinset_simplexFinset_bound`,
  `extremalFinset_isoSimplexFinset`: explicit maximal and extremal characterizations.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`):
  - Section 5.3: `#\Lambda \le #\mathcal{M}(\Lambda) \le \max(2^d #\Lambda,
    (#\Lambda)^{\log 3 / \log 2})`.
  - Appendix A.2 (Proposition A.2 `\label{propSumInequality}`): embedding
    `k \mapsto 2|k| - \mathbf{1}_{k < 0}`, `#\mathcal{M}(\Lambda) \le #(\Lambda \oplus \Lambda)`,
    and lexicographic characterization of equality `\Lambda = \mathcal{B}_k`.
  - Appendix A.3: maximal and extremal decompositions and explicit formulas for block,
    cross, anisotropic simplex, and isotropic simplex sets.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2406_10145

/-! ### 1. `#M(Λ) ≤ #(Λ ⊕ Λ)`, Equality Iff Block, and Mirrored Cardinality Bounds -/

/-- Explicit injection `h ↦ 2|h| - \mathbf{1}_{h < 0}` embedding `\mathcal{M}(\Lambda)` into
`\Lambda \oplus \Lambda` for any lower set `Λ`. -/
def mirroredToSumEmbed {d : ℕ} (h : Fin d → ℤ) : Fin d → ℕ :=
  fun j ↦ 2 * (h j).natAbs - if h j < 0 then 1 else 0

theorem mirroredToSumEmbed_def {d : ℕ} (h : Fin d → ℤ) :
    mirroredToSumEmbed h = fun j ↦ 2 * (h j).natAbs - if h j < 0 then 1 else 0 := rfl

@[simp, grind =]
theorem mirroredToSumEmbed_apply {d : ℕ} (h : Fin d → ℤ) (j : Fin d) :
    mirroredToSumEmbed h j = 2 * (h j).natAbs - if h j < 0 then 1 else 0 := rfl

/-- The map `mirroredToSumEmbed` is injective on `\mathbb{Z}^d`. -/
theorem injective_mirroredToSumEmbed {d : ℕ} :
    Function.Injective (mirroredToSumEmbed (d := d)) := by
  intro h h' heq; ext j
  have hj := congr_fun heq j; simp only [mirroredToSumEmbed_apply] at hj
  split_ifs at hj with hh hh' hh' <;> omega

/-- For any lower set `Λ` and `h ∈ \mathcal{M}(\Lambda)`, `mirroredToSumEmbed h ∈ \Lambda \oplus
\Lambda`. -/
theorem mirroredToSumEmbed_mem_add_set {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {h : Fin d → ℤ} (hh : h ∈ mirroredSet Λ) :
    mirroredToSumEmbed h ∈ Λ + Λ := by
  have hk : intAbsMulti h ∈ Λ := mem_mirroredSet.mp hh
  let k' : Fin d → ℕ := fun j ↦ (h j).natAbs - if h j < 0 then 1 else 0
  refine ⟨intAbsMulti h, hk, k', hΛ (fun j ↦ Nat.sub_le _ _) hk, funext fun j ↦ ?_⟩
  simp only [Pi.add_apply, intAbsMulti_apply, k', mirroredToSumEmbed_apply]; split_ifs <;> omega

/-- Finite `Finset` membership `mirroredToSumEmbed h ∈ \Lambda + \Lambda` for `h ∈
mirroredFinset Λ`. -/
theorem mirroredToSumEmbed_mem_add {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) {h : Fin d → ℤ} (hh : h ∈ mirroredFinset Λ) :
    mirroredToSumEmbed h ∈ Λ + Λ :=
  Finset.mem_coe.mp <| Finset.coe_add Λ Λ ▸
    mirroredToSumEmbed_mem_add_set hΛ (coe_mirroredFinset Λ ▸ Finset.mem_coe.mpr hh)

/-- The image of `\mathcal{M}(\Lambda)` under `mirroredToSumEmbed` equals
`\bigcup_{k \in \Lambda} \mathcal{B}_{2k}`. -/
theorem image_mirroredToSumEmbed_eq_biUnion_blockFinset_two {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) :
    (mirroredFinset Λ).image mirroredToSumEmbed = Λ.biUnion (fun k ↦ blockFinset (2 • k)) := by
  ext m; simp only [Finset.mem_image, mem_mirroredFinset, Finset.mem_biUnion, mem_blockFinset]
  constructor
  · rintro ⟨h, hh, rfl⟩; refine ⟨intAbsMulti h, hh, fun j ↦ ?_⟩
    simp only [mirroredToSumEmbed_apply, Pi.smul_apply, smul_eq_mul, intAbsMulti_apply]; omega
  · rintro ⟨k, hk, hmk⟩
    let h : Fin d → ℤ := fun j ↦
      if m j % 2 = 0 then ((m j / 2 : ℕ) : ℤ) else -(((m j + 1) / 2 : ℕ) : ℤ)
    refine ⟨h, hΛ (fun j ↦ ?_) hk, funext fun j ↦ ?_⟩
    · have hmj : m j ≤ 2 * k j := by simpa [Pi.smul_apply, smul_eq_mul] using hmk j
      simp only [intAbsMulti_apply, h]; split_ifs
      · rw [Int.natAbs_natCast]; omega
      · rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
    · simp only [mirroredToSumEmbed_apply, h]; split_ifs
      · omega
      · rw [Int.natAbs_natCast]; omega
      · rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
      · exfalso; omega

/-- For any finite lower set `Λ`, `\#\mathcal{M}(\Lambda) \le \#(\Lambda \oplus \Lambda)`. -/
theorem card_mirroredFinset_le_card_add {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) :
    (mirroredFinset Λ).card ≤ (Λ + Λ).card := by
  rw [← Finset.card_image_of_injective _ injective_mirroredToSumEmbed]
  exact Finset.card_le_card fun _ hm ↦
    let ⟨_, hh, h⟩ := Finset.mem_image.mp hm; h ▸ mirroredToSumEmbed_mem_add hΛ hh

/-- Sum-of-powers form `\sum_{k \in \Lambda} 2^{|k|_0} \le \#(\Lambda \oplus \Lambda)`. -/
theorem sum_two_pow_supportCard_le_card_add {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) :
    (∑ k ∈ Λ, 2 ^ supportCard k) ≤ (Λ + Λ).card :=
  card_mirroredFinset Λ ▸ card_mirroredFinset_le_card_add hΛ

private theorem card_mirroredFinset_blockFinset_aux {d : ℕ} (k : Fin d → ℕ) :
    (mirroredFinset (blockFinset k)).card = ∏ j : Fin d, (2 * k j + 1) := by
  have himg : (mirroredFinset (blockFinset k)).image mirroredToSumEmbed = blockFinset (2 • k) := by
    rw [image_mirroredToSumEmbed_eq_biUnion_blockFinset_two
      (coe_blockFinset k ▸ isLowerSet_blockSet k)]
    ext m; simp only [Finset.mem_biUnion, mem_blockFinset]
    exact ⟨fun ⟨_, hhk, hm⟩ ↦ le_trans hm (fun j ↦ Nat.mul_le_mul_left 2 (hhk j)),
      fun hm ↦ ⟨k, le_rfl, hm⟩⟩
  rw [← Finset.card_image_of_injective _ injective_mirroredToSumEmbed, himg, card_blockFinset]; rfl

/-- For a nonempty finite lower set `Λ`, equality `\#\mathcal{M}(\Lambda) = \#(\Lambda \oplus
\Lambda)` holds iff `Λ = \mathcal{B}_k` for some `k ∈ \mathbb{N}_0^d`. -/
theorem card_mirroredFinset_eq_card_add_iff {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    (mirroredFinset Λ).card = (Λ + Λ).card ↔ ∃ k : Fin d → ℕ, Λ = blockFinset k := by
  constructor
  · intro hcard; classical
    have heq_set : (mirroredFinset Λ).image mirroredToSumEmbed = Λ + Λ :=
      Finset.eq_of_subset_of_card_le
        (fun _ hm ↦ let ⟨_, hh, h⟩ := Finset.mem_image.mp hm; h ▸ mirroredToSumEmbed_mem_add hΛ hh)
        (by rw [Finset.card_image_of_injective _ injective_mirroredToSumEmbed, hcard])
    rw [image_mirroredToSumEmbed_eq_biUnion_blockFinset_two hΛ] at heq_set
    let M := maximalFinset Λ
    have hMne : M.Nonempty := maximalFinset_nonempty hne
    by_cases hM1 : M.card = 1
    · rcases Finset.card_eq_one.mp hM1 with ⟨k, hk⟩; refine ⟨k, ?_⟩
      rw [← biUnion_maximalFinset_blockFinset hΛ]
      change M.biUnion blockFinset = blockFinset k; simp [hk]
    · exfalso
      have hM2 : 2 ≤ M.card := by have := Finset.card_pos.mpr hMne; omega
      let Mlex : Finset (Πₗ _ : Fin d, ℕ) := M.image toLex
      have hcard_lex : Mlex.card = M.card := Finset.card_image_of_injective M toLex.injective
      have hMlex_ne : Mlex.Nonempty := by rw [← Finset.card_pos, hcard_lex]; omega
      let μlex := Mlex.max' hMlex_ne
      let Mlex' := Mlex.erase μlex
      have hMlex'_ne : Mlex'.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.max'_mem Mlex hMlex_ne), hcard_lex]
        omega
      let νlex := Mlex'.max' hMlex'_ne
      have hν_ne_μ_lex : νlex ≠ μlex := (Finset.mem_erase.mp (Finset.max'_mem Mlex' hMlex'_ne)).1
      let μ : Fin d → ℕ := ofLex μlex
      let ν : Fin d → ℕ := ofLex νlex
      have hof_mem : ∀ xlex ∈ Mlex, ofLex xlex ∈ M := fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨x, hxM, heq⟩; exact (congr_arg ofLex heq) ▸ hxM
      have hμM : μ ∈ M := hof_mem μlex (Finset.max'_mem Mlex hMlex_ne)
      have hνM : ν ∈ M := hof_mem νlex (Finset.mem_of_mem_erase (Finset.max'_mem Mlex' hMlex'_ne))
      have hν_ne_μ : ν ≠ μ := fun h ↦ hν_ne_μ_lex (congr_arg toLex h)
      have hsum_mem : ν + μ ∈ Λ + Λ :=
        Finset.add_mem_add (maximalFinset_subset Λ hνM) (maximalFinset_subset Λ hμM)
      rw [← heq_set, Finset.mem_biUnion] at hsum_mem
      rcases hsum_mem with ⟨k₀, hk₀, hk₀_le⟩
      rcases exists_maximalFinset_ge hk₀ with ⟨l, hlM, hk₀l⟩
      have hl_bound : ∀ j : Fin d, ν j + μ j ≤ 2 * l j := fun j ↦ by
        have h1 : ν j + μ j ≤ 2 * k₀ j := by
          simpa [Pi.smul_apply, smul_eq_mul] using (mem_blockFinset.mp hk₀_le) j
        have h2 : k₀ j ≤ l j := hk₀l j; omega
      have hl_ne_μ : l ≠ μ := fun heq ↦ by
        have hνμ : ν ≤ μ := fun j ↦ by
          have hj := hl_bound j; rw [heq] at hj
          exact Nat.le_of_mul_le_mul_left (by omega) zero_lt_two
        exact hν_ne_μ ((mem_maximalFinset.mp hνM).2 μ
          (maximalFinset_subset Λ (heq ▸ hlM)) hνμ).symm
      have hl_ne_ν : l ≠ ν := fun heq ↦ by
        have hμν : μ ≤ ν := fun j ↦ by
          have hj := hl_bound j; rw [heq] at hj
          exact Nat.le_of_mul_le_mul_left (by omega) zero_lt_two
        exact hν_ne_μ ((mem_maximalFinset.mp hμM).2 ν
          (maximalFinset_subset Λ (heq ▸ hlM)) hμν)
      have hl_mem_lex : toLex l ∈ Mlex := Finset.mem_image_of_mem toLex hlM
      have hl_mem_lex' : toLex l ∈ Mlex' :=
        Finset.mem_erase.mpr ⟨fun h ↦ hl_ne_μ (congr_arg ofLex h), hl_mem_lex⟩
      have hl_lt_μ : toLex l < μlex :=
        lt_of_le_of_ne (Finset.le_max' Mlex _ hl_mem_lex) (fun h ↦ hl_ne_μ (congr_arg ofLex h))
      have hl_lt_ν : toLex l < νlex :=
        lt_of_le_of_ne (Finset.le_max' Mlex' _ hl_mem_lex') (fun h ↦ hl_ne_ν (congr_arg ofLex h))
      have hν_lt_μ : νlex < μlex :=
        lt_of_le_of_ne (Finset.le_max' Mlex _ (Finset.mem_of_mem_erase
          (Finset.max'_mem Mlex' hMlex'_ne))) hν_ne_μ_lex
      rcases hl_lt_ν with ⟨i, hi_eq, hi_lt⟩; rcases hν_lt_μ with ⟨i₀, hi₀_eq, hi₀_lt⟩
      change ∀ j, j < i → l j = ν j at hi_eq; change l i < ν i at hi_lt
      change ∀ j, j < i₀ → ν j = μ j at hi₀_eq; change ν i₀ < μ i₀ at hi₀_lt
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · have hνμ : ν i = μ i := hi₀_eq i hlt; have hb := hl_bound i; omega
      · have hb := hl_bound i; omega
      · have hnot_lex : ¬ toLex l < μlex := by
          rintro ⟨i', hi'_eq, hi'_lt⟩
          change ∀ j, j < i' → l j = μ j at hi'_eq; change l i' < μ i' at hi'_lt
          rcases lt_trichotomy i' i₀ with hlt' | heq' | hgt'
          · have heq := (hi_eq i' (lt_trans hlt' hgt)).trans (hi₀_eq i' hlt')
            rw [heq] at hi'_lt; exact lt_irrefl _ hi'_lt
          · have hl_eq_ν := hi_eq i₀ hgt; have hb := hl_bound i₀; omega
          · have h1 := hi'_eq i₀ hgt'; have h2 := hi_eq i₀ hgt
            exact ne_of_lt hi₀_lt (h2.symm.trans h1)
        exact hnot_lex hl_lt_μ
  · rintro ⟨k, rfl⟩
    rw [blockFinset_add_blockFinset, card_mirroredFinset_blockFinset_aux, card_blockFinset]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [two_mul]

/-- Every finite index set `Λ` satisfies `\#\Lambda \le \#\mathcal{M}(\Lambda)`. -/
theorem card_le_card_mirroredFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    Λ.card ≤ (mirroredFinset Λ).card := by
  rw [card_mirroredFinset, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ _ ↦ Nat.one_le_two_pow

/-- Every finite index set `Λ ⊆ \mathbb{N}_0^d` satisfies `\#\mathcal{M}(\Lambda) \le 2^d
\#\Lambda`. -/
theorem card_mirroredFinset_le_two_pow_mul {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    (mirroredFinset Λ).card ≤ 2 ^ d * Λ.card := by
  rw [card_mirroredFinset, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun k _ ↦ Nat.pow_le_pow_right (by positivity) (supportCard_le k)

private theorem one_lt_log_three_div_log_two :
    1 < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt1 : Real.log 2 < Real.log 3 := Real.log_lt_log (by positivity) (by norm_num)
  have hlt2 : Real.log 3 < 2 * Real.log 2 := by
    have h4 : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; ring
    rw [h4]; exact Real.log_lt_log (by positivity) (by norm_num)
  exact ⟨(one_lt_div hlog2_pos).mpr hlt1, (div_lt_iff₀ hlog2_pos).mpr hlt2⟩

private theorem two_rpow_log_three_div_log_two : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num))), Real.exp_log (by positivity)]

private theorem rpow_add_two_mul_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ (Real.log 3 / Real.log 2) + 2 * b ^ (Real.log 3 / Real.log 2) ≤
      (a + b) ^ (Real.log 3 / Real.log 2) := by
  let α := Real.log 3 / Real.log 2
  rcases one_lt_log_three_div_log_two with ⟨hα1, hα2⟩
  have hα_pos : 0 < α := lt_trans zero_lt_one hα1
  have hα_ne : Real.log 3 / Real.log 2 ≠ 0 := ne_of_gt hα_pos
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := le_antisymm (ha0 ▸ hba) hb; subst ha0 hb0; simp [Real.zero_rpow hα_ne]
  · have ha_pos : 0 < a := lt_of_le_of_ne (le_trans hb hba) (Ne.symm ha0)
    let t := b / a
    have ht0 : 0 ≤ t := div_nonneg hb (le_of_lt ha_pos)
    have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr hba
    let f : ℝ → ℝ := fun x ↦ (1 + x) ^ α - 2 * x ^ α
    let f' : ℝ → ℝ := fun x ↦ α * (1 + x) ^ (α - 1) - 2 * (α * x ^ (α - 1))
    let f'' : ℝ → ℝ := fun x ↦
      α * ((α - 1) * (1 + x) ^ (α - 1 - 1)) - 2 * (α * ((α - 1) * x ^ (α - 1 - 1)))
    have hcont : ContinuousOn f (Set.Icc 0 1) :=
      (((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (le_of_lt hα_pos)).sub
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦
          Or.inr (le_of_lt hα_pos)))).continuousOn
    have hconc : ConcaveOn ℝ (Set.Icc 0 1) f := by
      refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1) hcont (f' := f') (f'' := f'')
        ?_ ?_ ?_
      · intro x hx; rw [interior_Icc] at hx; have hx0 : 0 < x := hx.1
        have hd1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ α) (α * (1 + x) ^ (α - 1)) x := by
          have h1x : (1 : ℝ) + x ≠ 0 := by linarith
          simpa using ((hasDerivAt_id x).const_add 1).rpow_const (Or.inl h1x)
        have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ α) (2 * (α * x ^ (α - 1))) x :=
          (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx0))).const_mul 2
        exact (hd1.sub hd2).hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx; have hx0 : 0 < x := hx.1
        have hd1 : HasDerivAt (fun y : ℝ ↦ α * (1 + y) ^ (α - 1))
            (α * ((α - 1) * (1 + x) ^ (α - 1 - 1))) x := by
          have h1x : (1 : ℝ) + x ≠ 0 := by linarith
          simpa using (((hasDerivAt_id x).const_add 1).rpow_const (Or.inl h1x)).const_mul α
        have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * (α * y ^ (α - 1)))
            (2 * (α * ((α - 1) * x ^ (α - 1 - 1)))) x :=
          ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx0))).const_mul α).const_mul 2
        exact (hd1.sub hd2).hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx
        have hx_pos : 0 < x := hx.1; have h1x_pos : 0 < 1 + x := by linarith
        have hx_rpow_pos : 0 < x ^ (2 - α) := Real.rpow_pos_of_pos hx_pos _
        have hinv_le : ((1 + x) ^ (2 - α))⁻¹ ≤ (x ^ (2 - α))⁻¹ :=
          inv_anti₀ hx_rpow_pos (Real.rpow_le_rpow (le_of_lt hx_pos) (by linarith) (by linarith))
        have heq1 : (1 + x) ^ (α - 1 - 1) = ((1 + x) ^ (2 - α))⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt h1x_pos)]; congr 1; ring
        have heq2 : x ^ (α - 1 - 1) = (x ^ (2 - α))⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt hx_pos)]; congr 1; ring
        change α * ((α - 1) * (1 + x) ^ (α - 1 - 1)) -
          2 * (α * ((α - 1) * x ^ (α - 1 - 1))) ≤ 0
        rw [heq1, heq2]
        have hcoeff : 0 < α * (α - 1) := mul_pos hα_pos (by linarith)
        have hinv_pos : 0 < (x ^ (2 - α))⁻¹ := inv_pos.mpr hx_rpow_pos
        nlinarith
    have hft : 1 ≤ f t := by
      have hcomb := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
      have hf0 : f 0 = 1 := by simp [f, Real.zero_rpow (ne_of_gt hα_pos)]
      have hf1 : f 1 = 1 := by
        change (1 + 1 : ℝ) ^ α - 2 * (1 : ℝ) ^ α = 1
        norm_num; rw [two_rpow_log_three_div_log_two]; ring
      have hpoint : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
      rw [hf0, hf1, hpoint] at hcomb; simp only [smul_eq_mul, mul_one] at hcomb; linarith
    have h1t : 1 + 2 * t ^ α ≤ (1 + t) ^ α := by
      change 1 ≤ (1 + t) ^ α - 2 * t ^ α at hft; linarith
    have hmul := mul_le_mul_of_nonneg_left h1t (Real.rpow_nonneg (le_of_lt ha_pos) α)
    have hmul_lhs : a ^ α * (1 + 2 * t ^ α) = a ^ α + 2 * b ^ α := by
      have ht_pow : a ^ α * t ^ α = b ^ α := by
        rw [← Real.mul_rpow (le_of_lt ha_pos) ht0, mul_div_cancel₀ b ha0]
      linarith
    have hmul_rhs : a ^ α * (1 + t) ^ α = (a + b) ^ α := by
      rw [← Real.mul_rpow (le_of_lt ha_pos) (by linarith), mul_add, mul_one, mul_div_cancel₀ b ha0]
    change a ^ α + 2 * b ^ α ≤ (a + b) ^ α; linarith

private theorem rpow_sum_slices_le :
    ∀ (K : ℕ) (x : ℕ → ℝ), (∀ m, 0 ≤ x m) → (∀ m, x (m + 1) ≤ x m) →
      x 0 ^ (Real.log 3 / Real.log 2) +
          2 * ∑ m ∈ Finset.range K, x (m + 1) ^ (Real.log 3 / Real.log 2) ≤
        (x 0 + ∑ m ∈ Finset.range K, x (m + 1)) ^ (Real.log 3 / Real.log 2)
  | 0, x, _, _ => by simp
  | K + 1, x, hx_nonneg, hx_anti => by
      have hih := rpow_sum_slices_le K x hx_nonneg hx_anti
      have hx0_ge : ∀ m, x m ≤ x 0 := fun m ↦ by
        induction m with
        | zero => exact le_rfl
        | succ m ih => exact le_trans (hx_anti m) ih
      have hle_sum : x (K + 1) ≤ x 0 + ∑ m ∈ Finset.range K, x (m + 1) :=
        le_trans (hx0_ge (K + 1))
          (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ hx_nonneg (m + 1)))
      have hstep := rpow_add_two_mul_le (hx_nonneg (K + 1)) hle_sum
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      have h2 : x 0 + (∑ m ∈ Finset.range K, x (m + 1) + x (K + 1)) =
          (x 0 + ∑ m ∈ Finset.range K, x (m + 1)) + x (K + 1) := by ring
      rw [h2]
      linarith

/-- Dimension-independent Chkifa–Cohen–DeVore–Schwab mirrored cardinality bound:
`\#\mathcal{M}(\Lambda) \le (\#\Lambda)^{\log 3 / \log 2}` for every finite lower set `Λ`. -/
theorem card_mirroredFinset_le_rpow_log_three_div_log_two {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) :
    ((mirroredFinset Λ).card : ℝ) ≤ (Λ.card : ℝ) ^ (Real.log 3 / Real.log 2) := by
  induction d with
  | zero =>
      have hα_ne : Real.log 3 / Real.log 2 ≠ 0 :=
        ne_of_gt (lt_trans zero_lt_one one_lt_log_three_div_log_two.1)
      have hmir_eq : (mirroredFinset Λ).card = Λ.card := by
        rw [card_mirroredFinset, Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk0 : supportCard k = 0 := Nat.eq_zero_of_le_zero (supportCard_le k)
        simp [hk0]
      rw [hmir_eq]
      have hcard_le : Λ.card ≤ 1 := by simpa using Finset.card_le_univ Λ
      rcases (by omega : Λ.card = 0 ∨ Λ.card = 1) with h0 | h1
      · simp [h0, Real.zero_rpow hα_ne]
      · simp [h1]
  | succ d ih =>
      let M := supNormFinset Λ
      let slice : ℕ → Finset (Fin d → ℕ) := fun m ↦ (Λ.filter fun k ↦ k 0 = m).image Fin.tail
      have hslice_mem : ∀ m (t : Fin d → ℕ), t ∈ slice m ↔ Fin.cons m t ∈ Λ := fun m t ↦ by
        simp only [slice, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨k, ⟨hkΛ, rfl⟩, rfl⟩; simpa using hkΛ
        · intro hmem; refine ⟨Fin.cons m t, ⟨hmem, by simp⟩, ?_⟩; ext i; simp
      have hslice_lower : ∀ m, IsLowerSet (slice m : Set (Fin d → ℕ)) := fun m a b hba ha ↦ by
        rw [Finset.mem_coe, hslice_mem] at ha ⊢
        exact hΛ (Fin.cases (by simp) fun i ↦ by simpa using hba i) ha
      have hslice_anti : ∀ m, slice (m + 1) ⊆ slice m := fun m t ht ↦ by
        rw [hslice_mem] at ht ⊢; exact hΛ (Fin.cases (by simp) fun i ↦ by simp) ht
      have hcard_slice : ∀ m, (slice m).card = (Λ.filter fun k ↦ k 0 = m).card := fun m ↦
        Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ htail ↦ by
          have hk₁0 := (Finset.mem_filter.mp hk₁).2
          have hk₂0 := (Finset.mem_filter.mp hk₂).2
          exact funext (Fin.cases (by omega) fun i ↦ congr_fun htail i)
      have hpart : Λ = (Finset.range (M + 1)).biUnion fun m ↦ Λ.filter fun k ↦ k 0 = m := by
        ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hk ↦ ⟨k 0, Nat.lt_succ_of_le (coord_le_supNormFinset hk 0), hk, rfl⟩,
          fun ⟨_, _, hk, _⟩ ↦ hk⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ)
          (fun m ↦ Λ.filter fun k ↦ k 0 = m) := fun _ _ _ _ hne ↦ by
        rw [Function.onFun, Finset.disjoint_left]
        intro _ hk₁ hk₂
        exact hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)
      have hΛ_card : Λ.card = (slice 0).card + ∑ m ∈ Finset.range M, (slice (m + 1)).card := by
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion hdisj]; simp_rw [← hcard_slice]
        rw [Finset.sum_range_succ', add_comm]
      have hsupp_cons : ∀ (m : ℕ) (t : Fin d → ℕ),
          2 ^ supportCard (Fin.cons m t) = (if m = 0 then 1 else 2) * 2 ^ supportCard t := by
        intro m t
        have hbij : coordSupport (Fin.cons m t) =
            (if m = 0 then ∅ else {0}) ∪ (coordSupport t).image Fin.succ := by
          ext j; refine Fin.cases ?_ ?_ j <;> by_cases hm : m = 0 <;> simp [hm, Fin.succ_ne_zero]
        have hcard : supportCard (Fin.cons m t) = (if m = 0 then 0 else 1) + supportCard t := by
          rw [supportCard_def, supportCard_def, hbij, Finset.card_union_of_disjoint,
            Finset.card_image_of_injective _ (Fin.succ_injective d)]
          · split_ifs <;> simp
          · split_ifs <;> simp [Finset.disjoint_left, Fin.succ_ne_zero]
        rw [hcard, pow_add]; split_ifs <;> simp
      have hmir_slice : ∀ m, ∑ k ∈ Λ.filter (fun k ↦ k 0 = m), 2 ^ supportCard k =
          (if m = 0 then 1 else 2) * (mirroredFinset (slice m)).card := by
        intro m; rw [card_mirroredFinset, Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ Fin.tail k)
          (fun _ hk ↦ Finset.mem_image_of_mem Fin.tail hk)
          (fun k₁ hk₁ k₂ hk₂ htail ↦ funext (Fin.cases (by
            have hk₁0 := (Finset.mem_filter.mp hk₁).2
            have hk₂0 := (Finset.mem_filter.mp hk₂).2; omega) fun i ↦ congr_fun htail i))
          (fun _ ht ↦ let ⟨k, hk, h⟩ := Finset.mem_image.mp ht; ⟨k, hk, h⟩) ?_
        intro k hk
        have hk0 := (Finset.mem_filter.mp hk).2
        have hcons : Fin.cons m (Fin.tail k) = k := by rw [← hk0, Fin.cons_self_tail]
        conv_lhs => rw [← hcons, hsupp_cons]
      have hmir_eq : (mirroredFinset Λ).card = (mirroredFinset (slice 0)).card +
          2 * ∑ m ∈ Finset.range M, (mirroredFinset (slice (m + 1))).card := by
        rw [card_mirroredFinset]; conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion hdisj]; simp_rw [hmir_slice]
        rw [Finset.sum_range_succ', add_comm]; simp [Finset.mul_sum]
      let x : ℕ → ℝ := fun m ↦ ((slice m).card : ℝ)
      have hmir_le : ((mirroredFinset Λ).card : ℝ) ≤ x 0 ^ (Real.log 3 / Real.log 2) +
          2 * ∑ m ∈ Finset.range M, x (m + 1) ^ (Real.log 3 / Real.log 2) := by
        rw [hmir_eq]; push_cast
        exact add_le_add (ih (hslice_lower 0))
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ih (hslice_lower (m + 1)))
            (by positivity))
      rw [show (Λ.card : ℝ) = x 0 + ∑ m ∈ Finset.range M, x (m + 1) by rw [hΛ_card]; push_cast; rfl]
      exact le_trans hmir_le (rpow_sum_slices_le M x (fun _ ↦ Nat.cast_nonneg _)
        (fun m ↦ Nat.cast_le.mpr (Finset.card_le_card (hslice_anti m))))

/-- Combined mirrored cardinality bound
`\#\mathcal{M}(\Lambda) \le \max(2^d \#\Lambda, (\#\Lambda)^{\log 3 / \log 2})`. -/
theorem card_mirroredFinset_le_max {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    ((mirroredFinset Λ).card : ℝ) ≤
      max ((2 : ℝ) ^ d * (Λ.card : ℝ)) ((Λ.card : ℝ) ^ (Real.log 3 / Real.log 2)) :=
  le_max_of_le_left (by exact_mod_cast card_mirroredFinset_le_two_pow_mul Λ)

/-! ### 2. Explicit Maximal and Extremal Characterizations -/

/-- The unique maximal element of `\mathcal{B}_k` is `k`. -/
@[simp]
theorem maximalSet_blockSet {d : ℕ} (k : Fin d → ℕ) : maximalSet (blockSet k) = {k} := by
  ext h; simp only [mem_maximalSet, mem_blockSet, Set.mem_singleton_iff]
  exact ⟨fun ⟨hhk, hmax⟩ ↦ (hmax k le_rfl hhk).symm,
    fun hh ↦ hh ▸ ⟨le_rfl, fun _ hmk hkm ↦ le_antisymm hmk hkm⟩⟩

/-- Finite `Finset` maximal set `\mathcal{E}_{\le}(\mathcal{B}_k) = \{k\}`. -/
@[simp]
theorem maximalFinset_blockFinset {d : ℕ} (k : Fin d → ℕ) :
    maximalFinset (blockFinset k) = {k} :=
  Finset.coe_injective <| by
    rw [coe_maximalFinset, coe_blockFinset, maximalSet_blockSet, Finset.coe_singleton]

/-- When `k = 0`, `\mathcal{E}_{\le}(\mathcal{C}_0) = \{0\}`. -/
@[simp]
theorem maximalFinset_crossFinset_zero {d : ℕ} :
    maximalFinset (crossFinset (0 : Fin d → ℕ)) = {0} := by
  have heq : crossFinset (0 : Fin d → ℕ) = blockFinset 0 := by
    ext h; simp only [mem_crossFinset, mem_blockFinset, Pi.zero_apply]
    constructor
    · rintro (rfl | ⟨j, m, hm, rfl⟩)
      · exact le_rfl
      · intro i; have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm; subst hm0; simp
    · intro hh; exact Or.inl (funext fun i ↦ Nat.eq_zero_of_le_zero (hh i))
  rw [heq, maximalFinset_blockFinset]

/-- For `k ≠ 0`, the maximal elements of `\mathcal{C}_k` are `\{k_j e_j \mid j \in
\mathrm{supp}(k)\}`. -/
theorem maximalFinset_crossFinset {d : ℕ} {k : Fin d → ℕ} (hk : k ≠ 0) :
    maximalFinset (crossFinset k) = (coordSupport k).image fun j ↦ Pi.single j (k j) := by
  have hex : ∃ j₀ : Fin d, k j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hk (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  ext h; simp only [mem_maximalFinset, mem_crossFinset, Finset.mem_image, mem_coordSupport]
  constructor
  · rintro ⟨hh_mem, hmax⟩
    have hh_ne : h ≠ 0 := fun hh0 ↦ hj₀ (by
      have heq := hmax (Pi.single j₀ (k j₀)) (Or.inr ⟨j₀, k j₀, le_rfl, rfl⟩)
        (hh0 ▸ fun _ ↦ Nat.zero_le _)
      have hj := congr_fun heq j₀
      rw [hh0, Pi.zero_apply, Pi.single_eq_same] at hj; exact hj)
    rcases hh_mem with rfl | ⟨j, m, hm, rfl⟩
    · exact absurd rfl hh_ne
    · have hmj : m ≠ 0 := fun hm0 ↦ hh_ne (by simp [hm0])
      have heq := hmax (Pi.single j (k j)) (Or.inr ⟨j, k j, le_rfl, rfl⟩) fun i ↦ by
        by_cases hij : i = j
        · subst hij; simpa using hm
        · simp [Pi.single_eq_of_ne hij]
      have hmk : k j = m := by simpa using congr_fun heq j
      exact ⟨j, hmk ▸ hmj, by simp [hmk]⟩
  · rintro ⟨j, hkj_ne, rfl⟩
    refine ⟨Or.inr ⟨j, k j, le_rfl, rfl⟩, fun h' hh' hle ↦ ?_⟩
    have hkj_pos : 1 ≤ k j := Nat.one_le_iff_ne_zero.mpr hkj_ne
    have hh'j_pos : 1 ≤ h' j := le_trans hkj_pos (by simpa using hle j)
    rcases hh' with rfl | ⟨i, m, hm, rfl⟩
    · simp at hh'j_pos
    · have hij : i = j := by by_contra hne; simp [Pi.single_eq_of_ne (Ne.symm hne)] at hh'j_pos
      subst hij; simp [le_antisymm (by simpa using hle i) hm]

/-- Maximal elements of `\mathcal{S}_{w,u}` (`w > 0`, `d > 0`):
`\mathcal{E}_{\le}(\mathcal{S}_{w,u}) = \{h \mid u - \min_i w_i < \|h\|_{w,\ell_1} \le u\}`. -/
theorem mem_maximalSet_simplexSet {d : ℕ} [NeZero d] {w : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) {u : ℝ} {h : Fin d → ℕ} :
    h ∈ maximalSet (simplexSet w u) ↔
      u - Finset.univ.inf' Finset.univ_nonempty w < weightedL1NormNat w h ∧
        weightedL1NormNat w h ≤ u := by
  rw [mem_maximalSet_iff_add_single_notMem (isLowerSet_simplexSet (fun i ↦ le_of_lt (hw i)) u),
    and_comm]
  refine and_congr ?_ Iff.rfl
  simp only [mem_simplexSet, weightedL1NormNat_add, weightedL1NormNat_single, Nat.cast_one,
    mul_one, not_le]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  exact ⟨fun hall ↦ by linarith [hall i₀],
    fun hgt i ↦ by linarith [Finset.inf'_le w (Finset.mem_univ i)]⟩

/-- Finite `Finset` membership characterization for `\mathcal{E}_{\le}(\mathcal{S}_{w,u})`. -/
theorem mem_maximalFinset_simplexFinset {d : ℕ} [NeZero d] {w : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) {u : ℝ} {h : Fin d → ℕ} :
    h ∈ maximalFinset (simplexFinset w u) ↔
      u - Finset.univ.inf' Finset.univ_nonempty w < weightedL1NormNat w h ∧
        weightedL1NormNat w h ≤ u := by
  rw [← Finset.mem_coe, coe_maximalFinset, coe_simplexFinset_of_pos hw]
  exact mem_maximalSet_simplexSet hw

/-- Explicit filter formula for `maximalFinset (simplexFinset w u)` (`w > 0`, `d > 0`). -/
theorem maximalFinset_simplexFinset {d : ℕ} [NeZero d] {w : Fin d → ℝ}
    (hw : ∀ i, 0 < w i) (u : ℝ) :
    maximalFinset (simplexFinset w u) =
      (simplexFinset w u).filter fun h ↦
        u - Finset.univ.inf' Finset.univ_nonempty w < weightedL1NormNat w h := by
  ext h; rw [mem_maximalFinset_simplexFinset hw, Finset.mem_filter, mem_simplexFinset_of_pos hw,
    and_comm]

/-- Rank-1 extremal elements `\mathcal{E}^{(1)}(\Lambda)` (`|k|_0 = 1`). -/
def extremalRankOneFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  (extremalFinset Λ).filter fun k ↦ supportCard k = 1

/-- Higher-support extremal elements `\mathcal{E}^{(2)}(\Lambda)` (`|k|_0 \ge 2`). -/
def extremalHigherFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  (extremalFinset Λ).filter fun k ↦ 2 ≤ supportCard k

/-- Coordinate support `\mathrm{supp}(\Lambda) = \{j \mid \exists k \in \Lambda, k_j \neq 0\}`. -/
def setSupportFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : Finset (Fin d) :=
  Λ.biUnion coordSupport

theorem extremalRankOneFinset_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    extremalRankOneFinset Λ = (extremalFinset Λ).filter fun k ↦ supportCard k = 1 := rfl

theorem extremalHigherFinset_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    extremalHigherFinset Λ = (extremalFinset Λ).filter fun k ↦ 2 ≤ supportCard k := rfl

theorem setSupportFinset_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    setSupportFinset Λ = Λ.biUnion coordSupport := rfl

@[simp, grind =]
theorem mem_extremalRankOneFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {k : Fin d → ℕ} :
    k ∈ extremalRankOneFinset Λ ↔ k ∈ extremalFinset Λ ∧ supportCard k = 1 := Finset.mem_filter

@[simp, grind =]
theorem mem_extremalHigherFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {k : Fin d → ℕ} :
    k ∈ extremalHigherFinset Λ ↔ k ∈ extremalFinset Λ ∧ 2 ≤ supportCard k := Finset.mem_filter

@[simp, grind =]
theorem mem_setSupportFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)} {j : Fin d} :
    j ∈ setSupportFinset Λ ↔ ∃ k ∈ Λ, k j ≠ 0 := by simp [setSupportFinset]

/-- Partition `\mathcal{E}(\Lambda) = (\{0\} \cap \Lambda) \cup \mathcal{E}^{(1)}(\Lambda) \cup
\mathcal{E}^{(2)}(\Lambda)`. -/
theorem extremalFinset_eq_union {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    extremalFinset Λ =
      (if (0 : Fin d → ℕ) ∈ Λ then {0} else ∅) ∪
        extremalRankOneFinset Λ ∪ extremalHigherFinset Λ := by
  ext k; simp only [Finset.mem_union, mem_extremalRankOneFinset, mem_extremalHigherFinset]
  constructor
  · intro hk
    rcases (by omega : supportCard k = 0 ∨ supportCard k = 1 ∨ 2 ≤ supportCard k) with h0 | h1 | h2
    · rw [supportCard_eq_zero_iff] at h0; subst h0; simp [extremalFinset_subset Λ hk]
    · exact Or.inl (Or.inr ⟨hk, h1⟩)
    · exact Or.inr ⟨hk, h2⟩
  · rintro ((h0 | ⟨hk, _⟩) | ⟨hk, _⟩)
    · split_ifs at h0 with h0Λ
      · exact (Finset.mem_singleton.mp h0) ▸ zero_mem_extremalFinset h0Λ
      · simp at h0
    · exact hk
    · exact hk

/-- For any nonempty finite lower set `Λ`, `\mathcal{E}(\Lambda) = \{0\} \cup
\mathcal{E}^{(1)}(\Lambda) \cup \mathcal{E}^{(2)}(\Lambda)`. -/
theorem extremalFinset_eq_union_of_nonempty {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    extremalFinset Λ = {0} ∪ extremalRankOneFinset Λ ∪ extremalHigherFinset Λ := by
  have h0 : (0 : Fin d → ℕ) ∈ Λ := zero_mem_finset_of_isLowerSet hΛ hne
  rw [extremalFinset_eq_union]; split_ifs; rfl

/-- Explicit characterization `\mathcal{E}^{(1)}(\Lambda) = \{m_j e_j \mid j \in
\mathrm{supp}(\Lambda)\}` with `m_j = \max_{k \in \Lambda} k_j`. -/
theorem extremalRankOneFinset_eq {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) :
    extremalRankOneFinset Λ =
      (setSupportFinset Λ).image fun j ↦ Pi.single j (Λ.sup fun k ↦ k j) := by
  ext h; simp only [mem_extremalRankOneFinset, Finset.mem_image, mem_setSupportFinset]
  constructor
  · rintro ⟨hhext, h1⟩
    have hhΛ := extremalFinset_subset Λ hhext
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    have hj_mem : j ∈ coordSupport h := hj ▸ Finset.mem_singleton_self j
    have hzero_off : ∀ i : Fin d, i ≠ j → h i = 0 := fun i hij ↦ by
      by_contra hhi; exact hij (Finset.mem_singleton.mp (hj ▸ mem_coordSupport.mpr hhi))
    have hge_sup : (Λ.sup fun k ↦ k j) ≤ h j := Finset.sup_le_iff.mpr fun k hk ↦ by
      by_contra hlt
      refine notMem_extremalFinset_of_add_single_mem hΛ hj_mem (hΛ (fun i ↦ ?_) hk) hhext
      by_cases hij : i = j
      · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hij, hzero_off i hij]
    have heq_j := le_antisymm hge_sup (Finset.le_sup (f := fun k : Fin d → ℕ ↦ k j) hhΛ)
    refine ⟨j, ⟨h, hhΛ, mem_coordSupport.mp hj_mem⟩, funext fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simp [heq_j]
    · simp [Pi.single_eq_of_ne hij, hzero_off i hij]
  · rintro ⟨j, ⟨k₀, hk₀, hk₀j⟩, rfl⟩
    let mj := Λ.sup fun k ↦ k j
    have hmj_pos : 1 ≤ mj := Nat.le_trans (Nat.one_le_iff_ne_zero.mpr hk₀j)
      (Finset.le_sup (f := fun k : Fin d → ℕ ↦ k j) hk₀)
    obtain ⟨k₁, hk₁, hk₁j⟩ := Finset.exists_mem_eq_sup Λ ⟨k₀, hk₀⟩ (fun k : Fin d → ℕ ↦ k j)
    have hmem : Pi.single j mj ∈ Λ := hΛ (fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [mj, ← hk₁j]
      · simp [Pi.single_eq_of_ne hij]) hk₁
    have hsupp : coordSupport (Pi.single j mj) = {j} := by
      ext i; simp only [mem_coordSupport, Finset.mem_singleton]
      by_cases hij : i = j
      · subst hij; simp [show mj ≠ 0 by omega]
      · simp [hij]
    have h1 : supportCard (Pi.single j mj) = 1 := by
      rw [supportCard_def, hsupp, Finset.card_singleton]
    have hnot : Pi.single j mj + Pi.single j 1 ∉ Λ := fun hadd ↦ by
      have hle := Finset.le_sup (f := fun k : Fin d → ℕ ↦ k j) hadd
      simp only [Pi.add_apply, Pi.single_eq_same] at hle; change mj + 1 ≤ mj at hle; omega
    refine ⟨?_, h1⟩; rw [← Finset.mem_coe, coe_extremalFinset]
    exact mem_extremalSet_of_supportCard_eq_one_of_add_single_notMem hΛ hmem h1
      (hsupp ▸ Finset.mem_singleton_self j) hnot

/-- Extremal elements of `\mathcal{B}_k` satisfy `h_j \in \{0, k_j\}` for every `j`. -/
theorem mem_extremalSet_blockSet {d : ℕ} {k h : Fin d → ℕ} :
    h ∈ extremalSet (blockSet k) ↔ ∀ j : Fin d, h j = 0 ∨ h j = k j := by
  constructor
  · intro hh j; have hhk : h ≤ k := extremalSet_subset _ hh; by_contra hne; push Not at hne
    refine notMem_extremalSet_of_add_single_mem (isLowerSet_blockSet k)
      (mem_coordSupport.mpr hne.1) (fun i ↦ ?_) hh
    by_cases hij : i = j
    · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (hhk i) hne.2)
    · simpa [Pi.single_eq_of_ne hij] using hhk i
  · intro hc; refine ⟨fun j ↦ by rcases hc j with hj | hj <;> simp [hj], fun a ha b hb hmid ↦ ?_⟩
    constructor <;> ext j <;>
      · have hj : 2 * h j = a j + b j := by simpa [Pi.smul_apply] using congr_fun hmid j
        have haj : a j ≤ k j := ha j; have hbj : b j ≤ k j := hb j
        rcases hc j with h0 | hk <;> omega

/-- Finite `Finset` characterization `\mathcal{E}(\mathcal{B}_k) = \{h \mid \forall j, h_j = 0
\vee h_j = k_j\}`. -/
theorem mem_extremalFinset_blockFinset {d : ℕ} {k h : Fin d → ℕ} :
    h ∈ extremalFinset (blockFinset k) ↔ ∀ j : Fin d, h j = 0 ∨ h j = k j := by
  rw [← Finset.mem_coe, coe_extremalFinset, coe_blockFinset, mem_extremalSet_blockSet]

/-- The block extremal set `\mathcal{E}(\mathcal{B}_k)` has cardinality `2^{|k|_0}`. -/
@[simp]
theorem card_extremalFinset_blockFinset {d : ℕ} (k : Fin d → ℕ) :
    (extremalFinset (blockFinset k)).card = 2 ^ supportCard k := by
  have heq : extremalFinset (blockFinset k) = Fintype.piFinset fun j : Fin d ↦
      if k j = 0 then ({0} : Finset ℕ) else ({0, k j} : Finset ℕ) := by
    ext h; rw [mem_extremalFinset_blockFinset, Fintype.mem_piFinset]
    exact forall_congr' fun j ↦ by by_cases hkj : k j = 0 <;> simp [hkj]
  rw [heq, Fintype.card_piFinset]
  have hprod : (∏ j : Fin d,
      (if k j = 0 then ({0} : Finset ℕ) else ({0, k j} : Finset ℕ)).card) =
      ∏ j : Fin d, if k j = 0 then 1 else 2 := Finset.prod_congr rfl fun j _ ↦ by
    split_ifs with hkj
    · simp
    · exact Finset.card_pair (Ne.symm hkj)
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, supportCard_def,
    coordSupport_def]

/-- Explicit formula `\mathcal{E}(\mathcal{C}_k) = \{0\} \cup \{k_j e_j \mid j \in
\mathrm{supp}(k)\}` for cross sets. -/
theorem extremalFinset_crossFinset {d : ℕ} (k : Fin d → ℕ) :
    extremalFinset (crossFinset k) =
      insert 0 ((coordSupport k).image fun j ↦ Pi.single j (k j)) := by
  have h0 : (0 : Fin d → ℕ) ∈ crossFinset k := mem_crossFinset.mpr (Or.inl rfl)
  have hlower : IsLowerSet (crossFinset k : Set (Fin d → ℕ)) :=
    coe_crossFinset k ▸ isLowerSet_crossSet k
  have hhigh : extremalHigherFinset (crossFinset k) = ∅ := by
    ext h; simp only [mem_extremalHigherFinset, Finset.notMem_empty, iff_false, not_and]
    intro hhext; rcases mem_crossFinset.mp (extremalFinset_subset _ hhext) with rfl | ⟨j, m, _, rfl⟩
    · simp
    · have hsub : coordSupport (Pi.single j m) ⊆ {j} := fun i hi ↦ by
        rw [Finset.mem_singleton]; by_contra hij
        have hmi : (Pi.single j m : Fin d → ℕ) i = 0 := by simp [Pi.single_eq_of_ne hij]
        exact (mem_coordSupport.mp hi) hmi
      have hle : supportCard (Pi.single j m) ≤ 1 := by
        simpa [supportCard_def] using Finset.card_le_card hsub
      omega
  have hsupp : setSupportFinset (crossFinset k) = coordSupport k := by
    ext j; simp only [mem_setSupportFinset, mem_crossFinset, mem_coordSupport]; constructor
    · rintro ⟨_, rfl | ⟨i, m, hm, rfl⟩, hhj⟩
      · simp at hhj
      · by_cases hij : j = i
        · subst hij; simp only [Pi.single_eq_same] at hhj; omega
        · simp [Pi.single_eq_of_ne hij] at hhj
    · intro hkj; exact ⟨Pi.single j (k j), Or.inr ⟨j, k j, le_rfl, rfl⟩, by simpa using hkj⟩
  have hsup_eq : ∀ j ∈ coordSupport k, (crossFinset k).sup (fun x ↦ x j) = k j := fun j _ ↦ by
    refine le_antisymm (Finset.sup_le_iff.mpr fun _ hx ↦ ?_) ?_
    · rcases mem_crossFinset.mp hx with rfl | ⟨i, m, hm, rfl⟩
      · exact Nat.zero_le _
      · by_cases hij : j = i
        · subst hij; simpa using hm
        · simp [Pi.single_eq_of_ne hij]
    · have hmem : Pi.single j (k j) ∈ crossFinset k :=
        mem_crossFinset.mpr (Or.inr ⟨j, k j, le_rfl, rfl⟩)
      simpa using Finset.le_sup (f := fun x : Fin d → ℕ ↦ x j) hmem
  rw [extremalFinset_eq_union_of_nonempty hlower ⟨0, h0⟩, hhigh, Finset.union_empty,
    extremalRankOneFinset_eq hlower, hsupp, Finset.singleton_union]
  exact congrArg (insert 0) (Finset.image_congr fun j hj ↦ by rw [hsup_eq j hj])

/-- The cross extremal set `\mathcal{E}(\mathcal{C}_k)` has cardinality `|k|_0 + 1`. -/
@[simp]
theorem card_extremalFinset_crossFinset {d : ℕ} (k : Fin d → ℕ) :
    (extremalFinset (crossFinset k)).card = supportCard k + 1 := by
  rw [extremalFinset_crossFinset, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injOn, supportCard_def]; intro j₁ hj₁ j₂ _ heq; by_contra hne
    exact (mem_coordSupport.mp hj₁) (by simpa [Pi.single_eq_of_ne hne] using congr_fun heq j₁)
  · simp only [Finset.mem_image, mem_coordSupport]
    rintro ⟨j, hkj, heq⟩; exact hkj (by simpa using congr_fun heq j)

/-- Rank-1 extremal elements of `\mathcal{S}_{w,u}` (`w > 0`):
`\mathcal{E}^{(1)}(\mathcal{S}_{w,u}) = \{\lfloor u / w_j \rfloor e_j \mid w_j \le u\}`. -/
theorem extremalRankOneFinset_simplexFinset {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j, 0 < w j) (u : ℝ) :
    extremalRankOneFinset (simplexFinset w u) =
      (Finset.univ.filter fun j ↦ w j ≤ u).image fun j ↦ Pi.single j ⌊u / w j⌋₊ := by
  rw [extremalRankOneFinset_eq (isLowerSet_simplexFinset hw u)]
  have hsupp : setSupportFinset (simplexFinset w u) = Finset.univ.filter fun j ↦ w j ≤ u := by
    ext j; simp only [mem_setSupportFinset, mem_simplexFinset_of_pos hw, Finset.mem_filter,
      Finset.mem_univ, true_and]; constructor
    · rintro ⟨k, hk, hkj⟩
      have hkj1 : (1 : ℝ) ≤ (k j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hkj
      have hsingle : w j * (k j : ℝ) ≤ weightedL1NormNat w k :=
        Finset.single_le_sum (fun i _ ↦ mul_nonneg (le_of_lt (hw i)) (Nat.cast_nonneg _))
          (Finset.mem_univ j)
      nlinarith [hw j]
    · intro hwj; exact ⟨Pi.single j 1, by simpa using hwj, by simp⟩
  rw [hsupp]; refine Finset.image_congr fun j hj ↦ ?_
  have hwj_le : w j ≤ u := (Finset.mem_filter.mp hj).2
  congr 1; refine le_antisymm (Finset.sup_le_iff.mpr fun k hk ↦ ?_) ?_
  · rw [mem_simplexFinset_of_pos hw] at hk
    exact Nat.le_floor ((le_div_iff₀' (hw j)).mpr (le_trans (Finset.single_le_sum
      (fun i _ ↦ mul_nonneg (le_of_lt (hw i)) (Nat.cast_nonneg _)) (Finset.mem_univ j)) hk))
  · have hmem : Pi.single j ⌊u / w j⌋₊ ∈ simplexFinset w u := by
      rw [mem_simplexFinset_of_pos hw, weightedL1NormNat_single, ← le_div_iff₀' (hw j)]
      exact Nat.floor_le (div_nonneg (le_trans (le_of_lt (hw j)) hwj_le) (le_of_lt (hw j)))
    simpa using Finset.le_sup (f := fun k : Fin d → ℕ ↦ k j) hmem

/-- Pairwise weight-gap bound for extremal elements of `\mathcal{S}_{w,u}`: if `h ∈
\mathcal{E}(\mathcal{S}_{w,u})` and `i \neq j` belong to `\mathrm{supp}(h)`, then
`u - |w_i - w_j| < \|h\|_{w,\ell_1} \le u`. -/
theorem extremal_simplexSet_pairwise_bound {d : ℕ} {w : Fin d → ℝ} {u : ℝ} {h : Fin d → ℕ}
    (hh : h ∈ extremalSet (simplexSet w u)) {i j : Fin d}
    (hi : i ∈ coordSupport h) (hj : j ∈ coordSupport h) (hij : i ≠ j) :
    u - |w i - w j| < weightedL1NormNat w h ∧ weightedL1NormNat w h ≤ u := by
  rcases mem_extremalSet.mp hh with ⟨hhu, hext⟩; refine ⟨?_, hhu⟩; by_contra hle; push Not at hle
  have hhi : 1 ≤ h i := Nat.one_le_iff_ne_zero.mpr (mem_coordSupport.mp hi)
  have hhj : 1 ≤ h j := Nat.one_le_iff_ne_zero.mpr (mem_coordSupport.mp hj)
  let k₁ : Fin d → ℕ := h + Pi.single i 1 - Pi.single j 1
  let k₂ : Fin d → ℕ := h + Pi.single j 1 - Pi.single i 1
  have hk₁_add : k₁ + Pi.single j 1 = h + Pi.single i 1 := funext fun l ↦ by
    by_cases hlj : l = j
    · subst hlj; simp only [k₁, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (Ne.symm hij)]; omega
    · simp [k₁, Pi.single_eq_of_ne hlj]
  have hk₂_add : k₂ + Pi.single i 1 = h + Pi.single j 1 := funext fun l ↦ by
    by_cases hli : l = i
    · subst hli; simp only [k₂, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hij]; omega
    · simp [k₂, Pi.single_eq_of_ne hli]
  have hnorm₁ : weightedL1NormNat w k₁ = weightedL1NormNat w h + (w i - w j) := by
    have h1 := congr_arg (weightedL1NormNat w) hk₁_add
    simp only [weightedL1NormNat_add, weightedL1NormNat_single, Nat.cast_one, mul_one] at h1
    linarith
  have hnorm₂ : weightedL1NormNat w k₂ = weightedL1NormNat w h + (w j - w i) := by
    have h2 := congr_arg (weightedL1NormNat w) hk₂_add
    simp only [weightedL1NormNat_add, weightedL1NormNat_single, Nat.cast_one, mul_one] at h2
    linarith
  have hk₁_mem : k₁ ∈ simplexSet w u := by
    rw [mem_simplexSet, hnorm₁]; linarith [le_abs_self (w i - w j)]
  have hk₂_mem : k₂ ∈ simplexSet w u := by
    rw [mem_simplexSet, hnorm₂]; linarith [show w j - w i ≤ |w i - w j| by
      simpa [neg_sub] using neg_le_abs (w i - w j)]
  have hmid : 2 • h = k₁ + k₂ := funext fun l ↦ by
    by_cases hli : l = i
    · subst hli; simp only [k₁, k₂, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne hij]; omega
    · by_cases hlj : l = j
      · subst hlj; simp only [k₁, k₂, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)]; omega
      · simp [k₁, k₂, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]; omega
  have heq := (hext k₁ hk₁_mem k₂ hk₂_mem hmid).1
  have hi_eq : k₁ i = h i + 1 := by simp [k₁, Pi.single_eq_of_ne hij]
  rw [heq] at hi_eq; omega

/-- Finite `Finset` pairwise weight-gap bound for `extremalFinset (simplexFinset w u)`. -/
theorem extremalHigherFinset_simplexFinset_pairwise_bound {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ l, 0 < w l) {u : ℝ} {h : Fin d → ℕ}
    (hh : h ∈ extremalFinset (simplexFinset w u)) {i j : Fin d}
    (hi : i ∈ coordSupport h) (hj : j ∈ coordSupport h) (hij : i ≠ j) :
    u - |w i - w j| < weightedL1NormNat w h ∧ weightedL1NormNat w h ≤ u :=
  extremal_simplexSet_pairwise_bound
    (coe_simplexFinset_of_pos hw u ▸ coe_extremalFinset (simplexFinset w u) ▸ hh) hi hj hij

/-- Global weight-spread bound for higher-support extremal elements of `\mathcal{S}_{w,u}`: every
`h ∈ \mathcal{E}^{(2)}(\mathcal{S}_{w,u})` satisfies
`u - (\max_l w_l - \min_l w_l) < \|h\|_{w,\ell_1} \le u`. -/
theorem extremalHigherFinset_simplexFinset_bound {d : ℕ} [NeZero d] {w : Fin d → ℝ}
    (hw : ∀ l, 0 < w l) {u : ℝ} {h : Fin d → ℕ}
    (hh : h ∈ extremalHigherFinset (simplexFinset w u)) :
    u - (Finset.univ.sup' Finset.univ_nonempty w - Finset.univ.inf' Finset.univ_nonempty w) <
        weightedL1NormNat w h ∧
      weightedL1NormNat w h ≤ u := by
  rcases mem_extremalHigherFinset.mp hh with ⟨hhext, h2⟩; rw [supportCard_def] at h2
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (coordSupport h).card)
  rcases extremalHigherFinset_simplexFinset_pairwise_bound hw hhext hi hj hij with ⟨hgt, hle⟩
  have habs : |w i - w j| ≤
      Finset.univ.sup' Finset.univ_nonempty w - Finset.univ.inf' Finset.univ_nonempty w :=
    abs_le.mpr ⟨by linarith [Finset.le_sup' w (Finset.mem_univ j),
        Finset.inf'_le w (Finset.mem_univ i)],
      by linarith [Finset.le_sup' w (Finset.mem_univ i), Finset.inf'_le w (Finset.mem_univ j)]⟩
  exact ⟨by linarith, hle⟩

/-- In positive dimension `d > 0`, `\mathcal{E}_{\le}(\mathcal{S}_{\mathbf{1},k}) = \{h \mid
\sum_j h_j = k\}`. -/
theorem mem_maximalFinset_isoSimplexFinset {d : ℕ} [NeZero d] {k : ℕ} {h : Fin d → ℕ} :
    h ∈ maximalFinset (isoSimplexFinset (d := d) k) ↔ ∑ j : Fin d, h j = k := by
  rw [isoSimplexFinset_eq_simplexFinset, mem_maximalFinset_simplexFinset (fun _ ↦ zero_lt_one),
    Finset.inf'_const (Finset.univ_nonempty (α := Fin d)) (1 : ℝ)]
  simp only [weightedL1NormNat_def, one_mul]
  have hcast : (∑ j : Fin d, (h j : ℝ)) = ((∑ j : Fin d, h j : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]; refine ⟨fun ⟨hgt, hle⟩ ↦ ?_, fun heq ↦ by rw [heq]; exact ⟨by linarith, le_rfl⟩⟩
  have h1 : k < ∑ j : Fin d, h j + 1 := by
    exact_mod_cast (by linarith : (k : ℝ) < ((∑ j : Fin d, h j : ℕ) : ℝ) + 1)
  have h2 : ∑ j : Fin d, h j ≤ k := by exact_mod_cast hle
  omega

/-- Explicit filter formula for `maximalFinset (isoSimplexFinset k)` (`d > 0`). -/
theorem maximalFinset_isoSimplexFinset {d : ℕ} [NeZero d] (k : ℕ) :
    maximalFinset (isoSimplexFinset (d := d) k) =
      (isoSimplexFinset k).filter fun h ↦ ∑ j : Fin d, h j = k := by
  ext h; simp only [mem_maximalFinset_isoSimplexFinset, Finset.mem_filter, mem_isoSimplexFinset]
  omega

/-- Extremal elements of the isotropic simplex `\mathcal{S}_{\mathbf{1},k}` are `\{0\} \cup
\{k e_j \mid 1 \le j \le d\}`. -/
theorem extremalFinset_isoSimplexFinset (d k : ℕ) :
    extremalFinset (isoSimplexFinset (d := d) k) =
      insert 0 (Finset.univ.image fun j : Fin d ↦ Pi.single j k) := by
  have h0 : (0 : Fin d → ℕ) ∈ isoSimplexFinset k := by simp
  rw [extremalFinset_eq_union_of_nonempty (isLowerSet_isoSimplexFinset (d := d) k) ⟨0, h0⟩]
  have hhigh : extremalHigherFinset (isoSimplexFinset (d := d) k) = ∅ := by
    ext h; simp only [mem_extremalHigherFinset, Finset.notMem_empty, iff_false, not_and]
    intro hhext h2; rw [supportCard_def] at h2
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (coordSupport h).card)
    rw [isoSimplexFinset_eq_simplexFinset] at hhext
    rcases extremalHigherFinset_simplexFinset_pairwise_bound (fun _ ↦ zero_lt_one) hhext hi hj hij
      with ⟨hgt, _⟩
    simp at hgt; linarith
  rw [hhigh, Finset.union_empty, isoSimplexFinset_eq_simplexFinset,
    extremalRankOneFinset_simplexFinset (fun _ ↦ zero_lt_one), Finset.singleton_union]
  by_cases hk0 : k = 0
  · subst hk0; ext h
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.cast_zero, div_one, Nat.floor_zero, Pi.single_zero]
    exact ⟨fun hh ↦ by rcases hh with rfl | ⟨_, _, rfl⟩ <;> exact Or.inl rfl,
      fun hh ↦ by rcases hh with rfl | ⟨_, rfl⟩ <;> exact Or.inl rfl⟩
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    exact congrArg (insert 0) (by ext h; simp [hk1])

/-- For `k ≠ 0`, `\mathcal{E}(\mathcal{S}_{\mathbf{1},k})` has cardinality `d + 1`. -/
theorem card_extremalFinset_isoSimplexFinset {d k : ℕ} (hk : k ≠ 0) :
    (extremalFinset (isoSimplexFinset (d := d) k)).card = d + 1 := by
  rw [extremalFinset_isoSimplexFinset, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective]; · simp
    intro j₁ j₂ heq; by_contra hne
    exact hk (by simpa [Pi.single_eq_of_ne hne] using congr_fun heq j₁)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨j, heq⟩; exact hk (by simpa using congr_fun heq j)

end Papers.arxiv_2406_10145
