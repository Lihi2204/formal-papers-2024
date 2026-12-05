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

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2406_10145.LowerSetBounds
public import Papers.arxiv_2406_10145.NecessaryConditions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissibility Plan Equivalences for General Lower Sets

Equivalences and implications between rank-1 lattice admissibility requirements for reconstruction
plans `0`, `A`, `B`, and `C` when the multi-index set `\Lambda \subseteq \mathbb{N}_0^d` is
downward closed, formalized under standard Lean axioms.

We prove that Plan A admissibility on a lower set `\Lambda` coincides with Plan 0 admissibility on
the Minkowski sum `\Lambda \oplus \Lambda`, deduce consequences for two-dimensional cross sets
`\mathcal{C}_k`, general block sets `\mathcal{B}_k`, and anisotropic simplices `\mathcal{S}_{w,u}`,
and establish that `\|\Lambda\|_\infty` and `2\|\Lambda\|_\infty` in `p^*_{\mathrm{plan}}(\Lambda)`
are strictly dominated on every nonempty finite lower set. We then show that one-to-one dot
products modulo `n` on a lower set imply Plan 0 admissibility (with equivalence on blocks),
characterize Plan B admissibility via Plan C admissibility and `2 h \cdot z \not\equiv 0 \pmod{n}`
on nonzero extremal elements `\mathcal{E}(\Lambda) \setminus \{0\}` (redundant when `n` is odd),
demonstrate `n^*_C(\Lambda) \neq n^*_B(\Lambda)` on `\Lambda = \{0, 1\}`, and analyze same-orbit
sign-flip collisions for odd `n` to specialize Plan A over Plan C.

## Main declarations

- `Papers.arxiv_2406_10145.isAdmissible_planA_iff_plan0_add`, `admissibleSet_planA_eq_plan0_add`,
  `isAdmissible_planA_finset_iff_plan0_add`, `nStarZ_planA_eq_plan0_add`,
  `nStar_planA_eq_plan0_add`: Plan A on lower `\Lambda` vs. Plan 0 on `\Lambda \oplus \Lambda`.
- `Papers.arxiv_2406_10145.blockSet_subset_crossSet_add_two`,
  `isOneToOneMod_blockSet_of_isAdmissible_planA_crossSet_two`,
  `isAdmissible_planA_blockSet_iff_isOneToOneMod_two_smul`,
  `isAdmissible_planA_simplexSet_of_plan0_two_mul`, `supNormFinset_lt_mirrored_half_of_isLowerSet`,
  `pStarThreshold_plan0_of_isLowerSet`, `nStar_planA_simplexFinset_bounds`: cross, block, and
  weighted-simplex specializations and lower-set prime threshold simplifications.
- `Papers.arxiv_2406_10145.isAdmissible_plan0_of_isOneToOneMod`,
  `isOneToOneMod_blockSet_iff_isAdmissible_plan0`: one-to-one modulo-`n` dot products versus Plan 0.
- `Papers.arxiv_2406_10145.isAdmissible_planB_iff_planC_and_extremal`,
  `isAdmissible_planB_iff_planC_of_odd`, `nStarZ_planB_eq_planC_of_odd`,
  `nStar_planB_eq_planC_of_odd`, `nStar_planC_ne_nStar_planB_blockFinset_one_dim`: Plan B and Plan C
  equivalence via `\mathcal{E}(\Lambda)`, odd-`n` equivalence, and 1D separation on `\{0, 1\}`.
- `Papers.arxiv_2406_10145.sameOrbitTilde`, `sameOrbit_modEq_iff_tilde_of_odd`,
  `not_modEq_sameOrbit_of_planC_of_odd`, `remark45_unflipped_tilde_counterexample`,
  `isAdmissible_planA_iff_planC_and_diffAbs_of_odd`: same-orbit collisions and odd-`n` Plan A table.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`):
  - Section 2.2 (`\label{eq: upper bounds}`, lines 657–659): strict dominance of
    `\|\Lambda\|_\infty` and `2\|\Lambda\|_\infty` in `p^*_{\mathrm{plan}}(\Lambda)` for nonempty
    finite lower sets.
  - Section 4.1 (`\label{sec:equivalence_plans_ABC}`, Proposition 4.1 `\label{LemmaPlanA0Lower}`,
    lines 930–996): Plan A and Plan 0 equivalence on `\Lambda \oplus \Lambda`, special cases
    `\mathcal{C}_k`, `\mathcal{B}_k`, and `\mathcal{S}_{w,u}`, and node-count chain `(4.3)`.
  - Section 4.1 (Proposition 4.2, lines 1000–1016): one-to-one dot products modulo `n` imply Plan 0
    admissibility on lower sets, with equivalence on `\mathcal{B}_k`.
  - Section 4.1 (Proposition 4.3 `\label{LemmaPlanBLower}`, Eq. `(4.6)`, Remark 4.4, Remark 4.5,
    Table 2 `\label{tab:Specialized_Lower}`, lines 1022–1102): Plan B and Plan C equivalence,
    odd-modulus simplifications, 1D separation on `\{0, 1\}`, and same-orbit sign-flip analysis.

## Formalization Notes

- In `arXiv:2406.10145v2` (Section 4.1, Remark 4.5, lines 1074–1079), for a lower set `\Lambda`,
  odd `n`, and distinct `h = \sigma(k)`, `h' = \sigma'(k) \in \mathcal{M}(\Lambda)` in the same
  sign-flip orbit `\mathcal{S}_k` (`k \in \Lambda`), the difference `h - h' =
  2 \widetilde{\sigma}(\widetilde{h})` retains the coordinate signs `\widetilde{\sigma} \in
  \mathcal{S}_{\widetilde{h}}` of `h` on the mismatch support `\{j \mid h'_j = -h_j\}`. Thus
  `h' \cdot z \equiv_n h \cdot z` is equivalent to `\widetilde{\sigma}(\widetilde{h}) \cdot z
  \equiv_n 0` (`sameOrbit_modEq_iff_tilde_of_odd`) rather than the unsigned congruence
  `\widetilde{h} \cdot z \equiv_n 0` (`remark45_unflipped_tilde_counterexample` on
  `\Lambda = \mathcal{B}_{(1,1)}`, `n = 5`, `z = (1, 1)`). Because Plan C admissibility excludes
  `\tau(\widetilde{h}) \cdot z \equiv_n 0` for all `\tau \in \mathcal{S}_{\widetilde{h}}`, the
  conclusion that Plan C rules out same-orbit collisions (`not_modEq_sameOrbit_of_planC_of_odd`)
  and Table 2 (`isAdmissible_planA_iff_planC_and_diffAbs_of_odd`) hold without modification.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2406_10145

/-! ### 1. Plan A and Plan 0 Equivalence on Minkowski Sums -/

private theorem dotProduct_sub_modEq_zero_iff {d : ℕ} {h h' z : Fin d → ℤ} {m : ℤ} :
    dotProduct (h - h') z ≡ 0 [ZMOD m] ↔ dotProduct h z ≡ dotProduct h' z [ZMOD m] := by
  rw [sub_dotProduct]
  exact ⟨fun hm ↦ by simpa using hm.add_right (dotProduct h' z),
    fun hm ↦ by simpa using hm.sub_right (dotProduct h' z)⟩

/-- On a lower set `Λ`, `(n, z)` is Plan A admissible on `Λ` if and only if `(n, z)` is Plan 0
admissible on the Minkowski sum `Λ + Λ`. -/
theorem isAdmissible_planA_iff_plan0_add {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planA Λ n z ↔ IsAdmissible .plan0 (Λ + Λ) n z := by
  rw [isAdmissible_planA_iff, isAdmissible_plan0_iff, mirroredSet_add hΛ hΛ,
    ← mirroredSet_sub_self]
  refine and_congr_right fun _ ↦ ⟨fun hA x hx hx0 ↦ ?_, fun h0 a ha b hb hab ↦ ?_⟩
  · rcases Set.mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact dotProduct_sub_modEq_zero_iff.not.mpr (hA a ha b hb (sub_ne_zero.mp hx0))
  · exact dotProduct_sub_modEq_zero_iff.not.mp
      (h0 (a - b) (Set.sub_mem_sub ha hb) (sub_ne_zero.mpr hab))

/-- Equality of admissibility sets `\mathcal{P}_A(\Lambda) = \mathcal{P}_0(\Lambda \oplus \Lambda)`
for any lower set `Λ`. -/
theorem admissibleSet_planA_eq_plan0_add {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ) :
    admissibleSet .planA Λ = admissibleSet .plan0 (Λ + Λ) := by
  ext ⟨n, z⟩; simp only [mem_admissibleSet, isAdmissible_planA_iff_plan0_add hΛ]

/-- Finite `Finset` version of `isAdmissible_planA_iff_plan0_add`: on a finite lower set `Λ`,
Plan A admissibility on `Λ` is equivalent to Plan 0 admissibility on `Λ + Λ`. -/
theorem isAdmissible_planA_finset_iff_plan0_add {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planA (Λ : Set (Fin d → ℕ)) n z ↔
      IsAdmissible .plan0 ((Λ + Λ : Finset (Fin d → ℕ)) : Set (Fin d → ℕ)) n z := by
  rw [Finset.coe_add, isAdmissible_planA_iff_plan0_add hΛ]

/-- Equality of vector-fixed minimal node counts `n^*_A(\Lambda, z) = n^*_0(\Lambda \oplus
\Lambda, z)` for any lower set `Λ`. -/
theorem nStarZ_planA_eq_plan0_add {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    (z : Fin d → ℤ) :
    nStarZ .planA Λ z = nStarZ .plan0 (Λ + Λ) z := by
  simp_rw [nStarZ_def, isAdmissible_planA_iff_plan0_add hΛ]

/-- Equality of minimal node counts `n^*_A(\Lambda) = n^*_0(\Lambda \oplus \Lambda)` for any finite
lower set `Λ`. -/
theorem nStar_planA_eq_plan0_add {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) :
    nStar .planA Λ = nStar .plan0 (Λ + Λ) := by
  obtain ⟨z₁, hz₁⟩ := exists_isAdmissible_nStar .plan0 (Λ + Λ)
  obtain ⟨z₂, hz₂⟩ := exists_isAdmissible_nStar .planA Λ
  exact le_antisymm
    (nStar_le_of_isAdmissible ((isAdmissible_planA_finset_iff_plan0_add hΛ).mpr hz₁))
    (nStar_le_of_isAdmissible ((isAdmissible_planA_finset_iff_plan0_add hΛ).mp hz₂))

/-! ### 2. Cross, Block, Weighted Simplex Specializations and Lower-Set Prime Thresholds -/

/-- Any finite index set `Λ` admitting one-to-one dot products modulo `n` satisfies `#Λ ≤ n`. -/
theorem card_le_of_isOneToOneMod {d : ℕ} {Λ : Finset (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ}
    (h : IsOneToOneMod (Λ : Set (Fin d → ℕ)) n z) : Λ.card ≤ n := by
  classical
  have _ : NeZero n := ⟨Nat.ne_of_gt h.1⟩
  let φ : (Fin d → ℕ) → ZMod n := fun x ↦ ((dotProduct (natToIntMulti x) z : ℤ) : ZMod n)
  have hinj : Set.InjOn φ (Λ : Set (Fin d → ℕ)) := fun x hx y hy heq ↦ by_contra fun hne ↦
    h.2 x hx y hy hne ((ZMod.intCast_eq_intCast_iff _ _ n).mp heq)
  have hcard : (Λ.image φ).card = Λ.card := Finset.card_image_of_injOn hinj
  simpa [hcard, ZMod.card] using Finset.card_le_univ (Λ.image φ)

/-- Difference-set identity `\mathcal{B}_k \ominus \mathcal{B}_k = \mathcal{M}(\mathcal{B}_k)` for
any block parameter `k : Fin d → ℕ`. -/
theorem image_natToIntMulti_blockSet_sub_self {d : ℕ} (k : Fin d → ℕ) :
    natToIntMulti '' blockSet k - natToIntMulti '' blockSet k = mirroredSet (blockSet k) := by
  ext x; rw [Set.mem_sub, mem_mirroredSet_blockSet]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      · have haj : a j ≤ k j := ha j; have hbj : b j ≤ k j := hb j
        simp only [Pi.neg_apply, Pi.sub_apply, natToIntMulti_apply]; omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨natToIntMulti fun j ↦ (x j).toNat, ⟨_, fun j ↦ ?_, rfl⟩,
      natToIntMulti fun j ↦ (-x j).toNat, ⟨_, fun j ↦ ?_, rfl⟩, funext fun j ↦ ?_⟩
    · have := hhi j; simp only [natToIntMulti_apply] at this; dsimp only; omega
    · have := hlo j; simp only [Pi.neg_apply, natToIntMulti_apply] at this; dsimp only; omega
    · simp only [Pi.sub_apply, natToIntMulti_apply]; omega

/-- In dimension `2`, `\mathcal{B}_k \subseteq \mathcal{C}_k \oplus \mathcal{C}_k`. -/
theorem blockSet_subset_crossSet_add_two (k : Fin 2 → ℕ) :
    blockSet k ⊆ crossSet k + crossSet k := by
  intro h hh
  refine ⟨Pi.single 0 (h 0), mem_crossSet.mpr (Or.inr ⟨0, h 0, hh 0, rfl⟩),
    Pi.single 1 (h 1), mem_crossSet.mpr (Or.inr ⟨1, h 1, hh 1, rfl⟩), ?_⟩
  ext i; fin_cases i <;> simp

/-- Finite `Finset` inclusion `\mathcal{B}_k \subseteq \mathcal{C}_k \oplus \mathcal{C}_k` in
dimension `2`. -/
theorem blockFinset_subset_crossFinset_add_two (k : Fin 2 → ℕ) :
    blockFinset k ⊆ crossFinset k + crossFinset k := by
  rw [← Finset.coe_subset, Finset.coe_add, coe_blockFinset, coe_crossFinset]
  exact blockSet_subset_crossSet_add_two k

/-- In dimension `2`, `\mathcal{M}(\mathcal{B}_k) \subseteq \mathcal{M}(\mathcal{C}_k \oplus
\mathcal{C}_k)`. -/
theorem mirroredSet_blockSet_subset_mirroredSet_crossSet_add_two (k : Fin 2 → ℕ) :
    mirroredSet (blockSet k) ⊆ mirroredSet (crossSet k + crossSet k) :=
  mirroredSet_mono (blockSet_subset_crossSet_add_two k)

/-- In dimension `2`, Plan A admissibility on `\mathcal{C}_k` implies one-to-one dot products
modulo `n` on `\mathcal{B}_k`. -/
theorem isOneToOneMod_blockSet_of_isAdmissible_planA_crossSet_two {k : Fin 2 → ℕ} {n : ℕ}
    {z : Fin 2 → ℤ} (h : IsAdmissible .planA (crossSet k) n z) :
    IsOneToOneMod (blockSet k) n z := by
  have h0_block : IsAdmissible .plan0 (blockSet k) n z :=
    ((isAdmissible_planA_iff_plan0_add (isLowerSet_crossSet k)).mp h).mono
      (blockSet_subset_crossSet_add_two k)
  refine ⟨h0_block.1, fun a ha b hb hab ↦ ?_⟩
  rw [← dotProduct_sub_modEq_zero_iff]
  have hmem : natToIntMulti a - natToIntMulti b ∈ mirroredSet (blockSet k) := by
    rw [← image_natToIntMulti_blockSet_sub_self]
    exact Set.sub_mem_sub (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
  exact h0_block.2 _ hmem (sub_ne_zero.mpr fun heq ↦ hab (injective_natToIntMulti heq))

/-- In dimension `2`, Plan A admissibility on `\mathcal{C}_k` implies `\#\mathcal{B}_k \le n`. -/
theorem card_blockFinset_le_of_isAdmissible_planA_crossSet_two {k : Fin 2 → ℕ} {n : ℕ}
    {z : Fin 2 → ℤ} (h : IsAdmissible .planA (crossSet k) n z) :
    (blockFinset k).card ≤ n := by
  have hoo := isOneToOneMod_blockSet_of_isAdmissible_planA_crossSet_two h
  rw [← coe_blockFinset] at hoo; exact card_le_of_isOneToOneMod hoo

/-- Mirrored Minkowski-sum identity `\mathcal{M}(\mathcal{B}_k \oplus \mathcal{B}_k) =
\mathcal{M}(\mathcal{B}_{2k})`. -/
theorem mirroredSet_blockSet_add_self {d : ℕ} (k : Fin d → ℕ) :
    mirroredSet (blockSet k + blockSet k) = mirroredSet (blockSet (2 • k)) := by
  rw [blockSet_add_blockSet, two_smul]

/-- Plan A admissibility on `\mathcal{B}_k` is equivalent to one-to-one dot products modulo `n` on
`\mathcal{B}_{2k}`. -/
theorem isAdmissible_planA_blockSet_iff_isOneToOneMod_two_smul {d : ℕ} (k : Fin d → ℕ) (n : ℕ)
    (z : Fin d → ℤ) :
    IsAdmissible .planA (blockSet k) n z ↔ IsOneToOneMod (blockSet (2 • k)) n z := by
  rw [isAdmissible_planA_iff_plan0_add (isLowerSet_blockSet k), isAdmissible_plan0_iff,
    isOneToOneMod_iff, mirroredSet_blockSet_add_self,
    ← image_natToIntMulti_blockSet_sub_self (2 • k)]
  refine and_congr_right fun _ ↦ ⟨fun h0 a ha b hb hab ↦ ?_, fun hoo x hx hx0 ↦ ?_⟩
  · rw [← dotProduct_sub_modEq_zero_iff]
    exact h0 _ (Set.sub_mem_sub (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))
      (sub_ne_zero.mpr fun heq ↦ hab (injective_natToIntMulti heq))
  · rcases Set.mem_sub.mp hx with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    rw [dotProduct_sub_modEq_zero_iff]
    exact hoo a ha b hb fun heq ↦ hx0 (by simp [heq])

/-- The mixed-radix generator `blockMixedRadixGen k` gives one-to-one dot products modulo
`∏ j, (2 * k j + 1)` on `\mathcal{B}_{2k}`. -/
theorem isOneToOneMod_blockSet_two_smul_blockMixedRadixGen {d : ℕ} (k : Fin d → ℕ) :
    IsOneToOneMod (blockSet (2 • k)) (∏ j : Fin d, (2 * k j + 1)) (blockMixedRadixGen k) :=
  (isAdmissible_planA_blockSet_iff_isOneToOneMod_two_smul k _ _).mp
    (isAdmissible_planA_blockFinset k)

/-- Every nonempty finite lower set `Λ` satisfies
`2 * \|\Lambda\|_\infty + 1 \le \#\mathcal{M}(\Lambda)`. -/
theorem two_mul_supNormFinset_add_one_le_card_mirroredFinset {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    2 * supNormFinset Λ + 1 ≤ (mirroredFinset Λ).card := by
  let M := supNormFinset Λ
  by_cases hM : M = 0
  · have h0 : (0 : Fin d → ℤ) ∈ mirroredFinset Λ :=
      zero_mem_mirroredFinset_iff.mpr (zero_mem_finset_of_isLowerSet hΛ hne)
    have hpos : 1 ≤ (mirroredFinset Λ).card := Finset.card_pos.mpr ⟨0, h0⟩
    change 2 * M + 1 ≤ (mirroredFinset Λ).card; omega
  · obtain ⟨k, hk, hkM⟩ :=
      Finset.exists_mem_eq_sup Λ hne (fun k' : Fin d → ℕ ↦ Finset.univ.sup k')
    have hsup_eq : Finset.univ.sup k = M := by rw [← hkM, ← supNormFinset_def]
    have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sup_empty] at hsup_eq; exact hM hsup_eq.symm
    obtain ⟨j, _, hkj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne k
    have hkj_eq : k j = M := hkj.symm.trans hsup_eq
    let φ : ℤ → (Fin d → ℤ) := fun a ↦ Pi.single j a
    have hinj : Function.Injective φ := fun a b hab ↦ by simpa [φ] using congr_fun hab j
    have hsub : (Finset.Icc (-(M : ℤ)) (M : ℤ)).image φ ⊆ mirroredFinset Λ := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      rcases Finset.mem_Icc.mp ha with ⟨ha_lo, ha_hi⟩
      rw [mem_mirroredFinset]; refine hΛ (fun i ↦ ?_) hk
      by_cases hij : i = j
      · subst hij; simp only [intAbsMulti_apply, φ, Pi.single_eq_same, hkj_eq]; omega
      · simp [φ, Pi.single_eq_of_ne hij]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc] at hcard
    change 2 * M + 1 ≤ (mirroredFinset Λ).card; omega

/-- On any nonempty finite lower set `Λ`, `\|\Lambda\|_\infty` is strictly smaller than
`(\#\mathcal{M}(\Lambda) + 1) / 2`. -/
theorem supNormFinset_lt_mirrored_half_of_isLowerSet {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    (supNormFinset Λ : ℝ) < (((mirroredFinset Λ).card : ℝ) + 1) / 2 := by
  have hle : (2 * supNormFinset Λ + 1 : ℝ) ≤ ((mirroredFinset Λ).card : ℝ) := by
    exact_mod_cast two_mul_supNormFinset_add_one_le_card_mirroredFinset hΛ hne
  linarith

/-- On any nonempty finite lower set `Λ`, the Plan 0 prime threshold simplifies to
`pStarThreshold .plan0 Λ = (\#\mathcal{M}(\Lambda) + 1) / 2`. -/
theorem pStarThreshold_plan0_of_isLowerSet {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    pStarThreshold .plan0 Λ = (((mirroredFinset Λ).card : ℝ) + 1) / 2 := by
  have h0 : (0 : Fin d → ℤ) ∈ mirroredFinset Λ :=
    zero_mem_mirroredFinset_iff.mpr (zero_mem_finset_of_isLowerSet hΛ hne)
  have hcard_pos : 1 ≤ (mirroredFinset Λ).card := Finset.card_pos.mpr ⟨0, h0⟩
  have herase : (((mirroredFinset Λ).erase 0).card : ℝ) / 2 + 1 =
      (((mirroredFinset Λ).card : ℝ) + 1) / 2 := by
    rw [Finset.card_erase_of_mem h0, Nat.cast_sub hcard_pos, Nat.cast_one]; ring
  rw [pStarThreshold_plan0, herase,
    max_eq_right (le_of_lt (supNormFinset_lt_mirrored_half_of_isLowerSet hΛ hne))]

/-- On any nonempty finite lower set `Λ`, `2 * \|\Lambda\|_\infty` is strictly smaller than
`(\#(\mathcal{M}(\Lambda) \oplus \mathcal{M}(\Lambda)) + 1) / 2`, so `pStarThreshold .planA Λ`
reduces to its cardinality branch. -/
theorem pStarThreshold_planA_of_isLowerSet {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    pStarThreshold .planA Λ =
      ((((mirroredFinset Λ + mirroredFinset Λ).card : ℝ) + 1) / 2) := by
  have hsup_two : 2 * supNormFinset Λ ≤ supNormFinset (Λ + Λ) := by
    obtain ⟨k, hk, hkM⟩ :=
      Finset.exists_mem_eq_sup Λ hne (fun k' : Fin d → ℕ ↦ Finset.univ.sup k')
    have hsup_k : Finset.univ.sup k = supNormFinset Λ := hkM.symm.trans (supNormFinset_def Λ).symm
    by_cases hd : (Finset.univ : Finset (Fin d)).Nonempty
    · obtain ⟨j, _, hkj⟩ := Finset.exists_mem_eq_sup Finset.univ hd k
      have hcoord := coord_le_supNormFinset (Finset.add_mem_add hk hk) j
      have hkj_eq : k j = supNormFinset Λ := hkj.symm.trans hsup_k
      simp only [Pi.add_apply, hkj_eq] at hcoord; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hd
      rw [hd, Finset.sup_empty, Nat.bot_eq_zero] at hsup_k; omega
  have hlt := supNormFinset_lt_mirrored_half_of_isLowerSet (isLowerSet_coe_add hΛ hΛ) (hne.add hne)
  rw [mirroredFinset_add hΛ hΛ] at hlt
  have h2le : 2 * (supNormFinset Λ : ℝ) ≤ (supNormFinset (Λ + Λ) : ℝ) := by exact_mod_cast hsup_two
  rw [pStarThreshold_planA, max_eq_right (le_of_lt (lt_of_le_of_lt h2le hlt))]

/-- On any nonempty finite lower set `Λ`, `pStar .planA Λ = pStar .plan0 (Λ + Λ)`. -/
theorem pStar_planA_eq_plan0_add {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    pStar .planA Λ = pStar .plan0 (Λ + Λ) := by
  have hthr : pStarThreshold .planA Λ = pStarThreshold .plan0 (Λ + Λ) := by
    rw [pStarThreshold_planA_of_isLowerSet hΛ hne,
      pStarThreshold_plan0_of_isLowerSet (isLowerSet_coe_add hΛ hΛ) (hne.add hne),
      mirroredFinset_add hΛ hΛ]
  exact le_antisymm
    (pStar_le_of_prime (prime_pStar .plan0 (Λ + Λ))
      (hthr ▸ pStarThreshold_lt_pStar .plan0 (Λ + Λ)))
    (pStar_le_of_prime (prime_pStar .planA Λ)
      (hthr.symm ▸ pStarThreshold_lt_pStar .planA Λ))

/-- On any nonempty finite lower set `Λ`, `2 * \|\Lambda\|_\infty < \#(\Lambda \oplus
\mathcal{M}(\Lambda))`, so `pStarThreshold .planB Λ = \#(\Lambda \oplus \mathcal{M}(\Lambda))`. -/
theorem pStarThreshold_planB_of_isLowerSet {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    pStarThreshold .planB Λ = ((Λ.image natToIntMulti + mirroredFinset Λ).card : ℝ) := by
  have h0_img : (0 : Fin d → ℤ) ∈ Λ.image natToIntMulti :=
    Finset.mem_image.mpr ⟨0, zero_mem_finset_of_isLowerSet hΛ hne, natToIntMulti_zero⟩
  have hsub : mirroredFinset Λ ⊆ Λ.image natToIntMulti + mirroredFinset Λ := fun x hx ↦ by
    simpa using Finset.add_mem_add h0_img hx
  have h2le := le_trans (two_mul_supNormFinset_add_one_le_card_mirroredFinset hΛ hne)
    (Finset.card_le_card hsub)
  have hcast : (2 * supNormFinset Λ + 1 : ℝ) ≤
      ((Λ.image natToIntMulti + mirroredFinset Λ).card : ℝ) := by exact_mod_cast h2le
  rw [pStarThreshold_planB, max_eq_right (by linarith)]

/-- On any nonempty finite lower set `Λ`, `2 * \|\Lambda\|_\infty < \#\Lambda \cdot
\#\mathcal{M}(\Lambda)`, so `pStarThreshold .planC Λ = \#\Lambda \cdot \#\mathcal{M}(\Lambda)`. -/
theorem pStarThreshold_planC_of_isLowerSet {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hne : Λ.Nonempty) :
    pStarThreshold .planC Λ = (Λ.card : ℝ) * ((mirroredFinset Λ).card : ℝ) := by
  have hprod : 2 * supNormFinset Λ + 1 ≤ Λ.card * (mirroredFinset Λ).card :=
    le_trans (two_mul_supNormFinset_add_one_le_card_mirroredFinset hΛ hne)
      (Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr hne))
  have hcast : (2 * supNormFinset Λ + 1 : ℝ) ≤
      ((Λ.card * (mirroredFinset Λ).card : ℕ) : ℝ) := by exact_mod_cast hprod
  push_cast at hcast
  rw [pStarThreshold_planC, max_eq_right (by linarith)]

/-- For `w ≥ 0`, Plan 0 admissibility on the doubled weighted simplex `\mathcal{S}_{w, 2u}` implies
Plan A admissibility on `\mathcal{S}_{w, u}`. -/
theorem isAdmissible_planA_simplexSet_of_plan0_two_mul {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j, 0 ≤ w j) {u : ℝ} {n : ℕ} {z : Fin d → ℤ}
    (h : IsAdmissible .plan0 (simplexSet w (2 * u)) n z) :
    IsAdmissible .planA (simplexSet w u) n z :=
  (isAdmissible_planA_iff_plan0_add (isLowerSet_simplexSet hw u)).mpr
    (h.mono (two_mul u ▸ simplexSet_add_subset w u u))

/-- For `w > 0` and `u ≥ 0`, the Plan 0 prime threshold on `\mathcal{S}_{w, 2u}` equals
`(\#\mathcal{M}(\mathcal{S}_{w, 2u}) + 1) / 2`. -/
theorem pStarThreshold_plan0_simplexFinset_two_mul {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j, 0 < w j) {u : ℝ} (hu : 0 ≤ u) :
    pStarThreshold .plan0 (simplexFinset w (2 * u)) =
      (((mirroredFinset (simplexFinset w (2 * u))).card : ℝ) + 1) / 2 := by
  have h0 : (0 : Fin d → ℕ) ∈ simplexFinset w (2 * u) := by
    rw [mem_simplexFinset_of_pos hw, weightedL1NormNat_zero]; linarith
  exact pStarThreshold_plan0_of_isLowerSet (isLowerSet_simplexFinset hw (2 * u)) ⟨0, h0⟩

/-- Node-count inequalities for weighted simplices (`w > 0`, `u ≥ 0`):
`\#\mathcal{M}(\mathcal{S}_{w,u}) \le n^*_A(\mathcal{S}_{w,u}) \le n^*_0(\mathcal{S}_{w,2u}) \le
p^*_0(\mathcal{S}_{w,2u})`. -/
theorem nStar_planA_simplexFinset_bounds {d : ℕ} {w : Fin d → ℝ}
    (hw : ∀ j, 0 < w j) {u : ℝ} (hu : 0 ≤ u) :
    (mirroredFinset (simplexFinset w u)).card ≤ nStar .planA (simplexFinset w u) ∧
      nStar .planA (simplexFinset w u) ≤ nStar .plan0 (simplexFinset w (2 * u)) ∧
      nStar .plan0 (simplexFinset w (2 * u)) ≤ pStar .plan0 (simplexFinset w (2 * u)) := by
  have h0 : (0 : Fin d → ℕ) ∈ simplexFinset w u := by
    rwa [mem_simplexFinset_of_pos hw, weightedL1NormNat_zero]
  refine ⟨by simpa [lStarA_def, h0] using lStarA_le_nStar (simplexFinset w u), ?_,
    nStar_le_pStar .plan0 (simplexFinset w (2 * u))⟩
  obtain ⟨z, hz⟩ := exists_isAdmissible_nStar .plan0 (simplexFinset w (2 * u))
  rw [coe_simplexFinset_of_pos hw (2 * u)] at hz
  have hA := isAdmissible_planA_simplexSet_of_plan0_two_mul (fun j ↦ le_of_lt (hw j)) hz
  rw [← coe_simplexFinset_of_pos hw u] at hA
  exact nStar_le_of_isAdmissible hA

/-! ### 3. One-to-One Dot Products and Plan 0 Admissibility -/

private def posPartMulti {d : ℕ} (x : Fin d → ℤ) : Fin d → ℕ := fun j ↦ (x j).toNat

private def negPartMulti {d : ℕ} (x : Fin d → ℤ) : Fin d → ℕ := fun j ↦ (-x j).toNat

private theorem posPartMulti_le_intAbsMulti {d : ℕ} (x : Fin d → ℤ) :
    posPartMulti x ≤ intAbsMulti x := fun j ↦ by simp only [posPartMulti, intAbsMulti_apply]; omega

private theorem negPartMulti_le_intAbsMulti {d : ℕ} (x : Fin d → ℤ) :
    negPartMulti x ≤ intAbsMulti x := fun j ↦ by simp only [negPartMulti, intAbsMulti_apply]; omega

private theorem natToIntMulti_posPart_sub_negPart {d : ℕ} (x : Fin d → ℤ) :
    natToIntMulti (posPartMulti x) - natToIntMulti (negPartMulti x) = x := by
  ext j; simp only [Pi.sub_apply, natToIntMulti_apply, posPartMulti, negPartMulti]; omega

private theorem posPartMulti_eq_negPartMulti_iff {d : ℕ} {x : Fin d → ℤ} :
    posPartMulti x = negPartMulti x ↔ x = 0 :=
  ⟨fun heq ↦ by rw [← natToIntMulti_posPart_sub_negPart x, heq, sub_self],
    fun hx ↦ by subst hx; ext j; simp [posPartMulti, negPartMulti]⟩

/-- On any lower set `Λ`, one-to-one dot products modulo `n` on `Λ` imply Plan 0 admissibility on
`Λ`. -/
theorem isAdmissible_plan0_of_isOneToOneMod {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    {n : ℕ} {z : Fin d → ℤ} (h : IsOneToOneMod Λ n z) :
    IsAdmissible .plan0 Λ n z := by
  refine ⟨h.1, fun x hx hne hmod ↦ ?_⟩
  have hx_abs : intAbsMulti x ∈ Λ := mem_mirroredSet.mp hx
  rw [← natToIntMulti_posPart_sub_negPart x, dotProduct_sub_modEq_zero_iff] at hmod
  exact h.2 _ (hΛ (posPartMulti_le_intAbsMulti x) hx_abs)
    _ (hΛ (negPartMulti_le_intAbsMulti x) hx_abs)
    (fun heq ↦ hne (posPartMulti_eq_negPartMulti_iff.mp heq)) hmod

/-- On a block set `\mathcal{B}_k`, one-to-one dot products modulo `n` are equivalent to Plan 0
admissibility. -/
theorem isOneToOneMod_blockSet_iff_isAdmissible_plan0 {d : ℕ} {k : Fin d → ℕ} {n : ℕ}
    {z : Fin d → ℤ} :
    IsOneToOneMod (blockSet k) n z ↔ IsAdmissible .plan0 (blockSet k) n z := by
  refine ⟨isAdmissible_plan0_of_isOneToOneMod (isLowerSet_blockSet k), fun h0 ↦ ⟨h0.1, ?_⟩⟩
  intro a ha b hb hab; rw [← dotProduct_sub_modEq_zero_iff]
  have hmem : natToIntMulti a - natToIntMulti b ∈ mirroredSet (blockSet k) := by
    rw [← image_natToIntMulti_blockSet_sub_self]
    exact Set.sub_mem_sub (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
  exact h0.2 _ hmem (sub_ne_zero.mpr fun heq ↦ hab (injective_natToIntMulti heq))

/-! ### 4. Equivalence Between Plans B and C on Lower Sets -/

private theorem two_mul_modEq_zero_iff_of_odd {n : ℕ} (hn : Odd n) {x : ℤ} :
    2 * x ≡ 0 [ZMOD (n : ℤ)] ↔ x ≡ 0 [ZMOD (n : ℤ)] := by
  refine ⟨fun hmod ↦ ?_, fun hmod ↦ by simpa using hmod.mul_left 2⟩
  rw [Int.modEq_zero_iff_dvd] at hmod ⊢
  rcases hmod with ⟨q, hq⟩; rcases hn with ⟨m, rfl⟩
  have hcast : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
  rw [hcast] at hq ⊢
  refine ⟨((m : ℤ) + 1) * q - x, ?_⟩
  calc x = ((m : ℤ) + 1) * (2 * x) - x * (2 * (m : ℤ) + 1) := by ring
    _ = (2 * (m : ℤ) + 1) * (((m : ℤ) + 1) * q - x) := by rw [hq]; ring

private theorem exists_sub_applySign_eq_two_smul {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {h : Fin d → ℕ} (hh : h ∈ Λ) {σ : Fin d → ℤ}
    (hσ : σ ∈ signFlips h) (hσ1 : σ ≠ 1) :
    ∃ m ∈ Λ, m ≠ 0 ∧ natToIntMulti h - applySign σ h = 2 • natToIntMulti m := by
  rcases mem_signFlips.mp hσ with ⟨hpm, hzero⟩
  let m : Fin d → ℕ := fun j ↦ if σ j = -1 then h j else 0
  have hm_mem : m ∈ Λ := hΛ (fun j ↦ by dsimp [m]; split_ifs <;> simp) hh
  have hm_ne : m ≠ 0 := fun heq ↦ hσ1 <| funext fun j ↦ (hpm j).elim id fun hj ↦ by
    have hj0 : m j = 0 := congr_fun heq j; simp only [m, hj, ↓reduceIte] at hj0
    exact absurd (hzero j hj0) (by rw [hj]; decide)
  refine ⟨m, hm_mem, hm_ne, funext fun j ↦ ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, natToIntMulti_apply,
    applySign_apply, m]
  rcases hpm j with hj | hj <;> simp [hj]; ring

/-- Under Plan B admissibility on any index set `Λ`, every nonzero `h ∈ Λ` satisfies
`2 * (h · z) ≢ 0 (mod n)`. -/
theorem two_mul_dotProduct_not_modEq_zero_of_planB {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hB : IsAdmissible .planB Λ n z) {h : Fin d → ℕ} (hh : h ∈ Λ)
    (hne : h ≠ 0) : ¬ (2 * dotProduct (natToIntMulti h) z ≡ 0 [ZMOD (n : ℤ)]) := fun hmod ↦ by
  have hself := (isAdmissible_planB_iff_planC_and_self.mp hB).2 h hh (negSign h)
    (mem_signFlipsNeId.mpr ⟨mt negSign_eq_one_iff.mp hne, negSign_mem_signFlips h⟩)
  refine hself ?_; rw [applySign_negSign, neg_dotProduct]
  simpa [two_mul] using hmod.symm.sub_right (dotProduct (natToIntMulti h) z)

/-- On a lower set `Λ`, `(n, z)` is Plan B admissible if and only if `(n, z)` is Plan C admissible
and `2 * (h · z) ≢ 0 (mod n)` for every nonzero extremal element `h ∈ \mathcal{E}(\Lambda)`. -/
theorem isAdmissible_planB_iff_planC_and_extremal {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planB Λ n z ↔ IsAdmissible .planC Λ n z ∧
      ∀ h ∈ extremalSet Λ, h ≠ 0 → ¬ (2 * dotProduct (natToIntMulti h) z ≡ 0 [ZMOD (n : ℤ)]) := by
  refine ⟨fun hB ↦ ⟨hB.planC_of_planB, fun h hh hne ↦
    two_mul_dotProduct_not_modEq_zero_of_planB hB (extremalSet_subset Λ hh) hne⟩,
    fun ⟨hC, hext⟩ ↦ isAdmissible_planB_iff_planC_and_self.mpr ⟨hC, fun h hh σ hσ hmod ↦ ?_⟩⟩
  rcases mem_signFlipsNeId.mp hσ with ⟨hσ1, hσ_mem⟩
  obtain ⟨hMinus, hMinus_mem, hMinus_ne, hsub_eq⟩ :=
    exists_sub_applySign_eq_two_smul hΛ hh hσ_mem hσ1
  have h2mod : 2 * dotProduct (natToIntMulti hMinus) z ≡ 0 [ZMOD (n : ℤ)] := by
    have hm := dotProduct_sub_modEq_zero_iff.mpr hmod.symm
    rwa [hsub_eq, smul_dotProduct, nsmul_eq_mul, Nat.cast_ofNat] at hm
  by_cases hhM_ext : hMinus ∈ extremalSet Λ
  · exact hext hMinus hhM_ext hMinus_ne h2mod
  · rw [mem_extremalSet] at hhM_ext; push Not at hhM_ext
    obtain ⟨k, hk, k', hk', hmid, hnot_both⟩ := hhM_ext hMinus_mem
    have hkk' : k ≠ k' := fun heq ↦ by
      subst heq
      have hkeq : k = hMinus := funext fun j ↦ by
        have hj : 2 * hMinus j = k j + k j := by simpa [Pi.smul_apply] using congr_fun hmid j
        omega
      exact hnot_both hkeq hkeq
    have hsum_int : natToIntMulti k + natToIntMulti k' = 2 • natToIntMulti hMinus := by
      ext j; have hj : 2 * hMinus j = k j + k' j := by simpa [Pi.smul_apply] using congr_fun hmid j
      simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, natToIntMulti_apply]
      omega
    have hsum_mod : dotProduct (natToIntMulti k) z + dotProduct (natToIntMulti k') z ≡
        0 [ZMOD (n : ℤ)] := by
      rwa [← add_dotProduct, hsum_int, smul_dotProduct, nsmul_eq_mul, Nat.cast_ofNat]
    refine hC.2 k hk k' hk' (negSign k) (negSign_mem_signFlips k) hkk' ?_
    rw [applySign_negSign, neg_dotProduct]
    simpa using hsum_mod.symm.sub_right (dotProduct (natToIntMulti k) z)

/-- Finite `Finset` version of `isAdmissible_planB_iff_planC_and_extremal` on `extremalFinset`. -/
theorem isAdmissible_planB_finset_iff_planC_and_extremal {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) {n : ℕ} {z : Fin d → ℤ} :
    IsAdmissible .planB (Λ : Set (Fin d → ℕ)) n z ↔ IsAdmissible .planC (Λ : Set (Fin d → ℕ)) n z ∧
      ∀ h ∈ extremalFinset Λ, h ≠ 0 →
        ¬ (2 * dotProduct (natToIntMulti h) z ≡ 0 [ZMOD (n : ℤ)]) := by
  rw [isAdmissible_planB_iff_planC_and_extremal hΛ]; simp_rw [← coe_extremalFinset, Finset.mem_coe]

/-- On a lower set `Λ` with odd node count `n`, Plan B admissibility and Plan C admissibility are
unconditionally equivalent. -/
theorem isAdmissible_planB_iff_planC_of_odd {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    {n : ℕ} (hn : Odd n) {z : Fin d → ℤ} :
    IsAdmissible .planB Λ n z ↔ IsAdmissible .planC Λ n z := by
  rw [isAdmissible_planB_iff_planC_and_extremal hΛ, and_iff_left_iff_imp]
  intro hC h hhext hne h2mod
  have hh : h ∈ Λ := extremalSet_subset Λ hhext
  exact hC.2 h hh 0 (zero_mem_of_isLowerSet hΛ ⟨h, hh⟩) 1 (one_mem_signFlips h) hne
    (by simpa [applySign_one] using (two_mul_modEq_zero_iff_of_odd hn).mp h2mod)

/-- On a lower set `Λ`, if `n^*_C(\Lambda, z)` equals a finite odd integer `m`, then
`n^*_B(\Lambda, z) = n^*_C(\Lambda, z)`. -/
theorem nStarZ_planB_eq_planC_of_odd {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    {z : Fin d → ℤ} {m : ℕ} (hm : nStarZ .planC Λ z = (m : ℕ∞)) (hodd : Odd m) :
    nStarZ .planB Λ z = nStarZ .planC Λ z := by
  refine le_antisymm ?_ (nStarZ_planC_le_planB Λ z); rw [hm]
  exact nStarZ_le_of_isAdmissible
    ((isAdmissible_planB_iff_planC_of_odd hΛ hodd).mpr (isAdmissible_of_nStarZ_eq_coe hm))

/-- On a finite lower set `Λ`, if `n^*_C(\Lambda)` is odd, `n^*_B(\Lambda) = n^*_C(\Lambda)`. -/
theorem nStar_planB_eq_planC_of_odd {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    (hΛ : IsLowerSet (Λ : Set (Fin d → ℕ))) (hodd : Odd (nStar .planC Λ)) :
    nStar .planB Λ = nStar .planC Λ :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar .planC Λ
  le_antisymm (nStar_le_of_isAdmissible ((isAdmissible_planB_iff_planC_of_odd hΛ hodd).mpr hz))
    (nStar_planC_le_planB Λ)

/-! ### 5. Separation of Minimal Node Counts for Plans B and C -/

/-- On the 1D lower set `\mathcal{B}_1 = \{0, 1\}`, `(n, z) = (2, 1)` is Plan C admissible. -/
theorem isAdmissible_planC_blockSet_one_dim :
    IsAdmissible .planC (blockSet (fun _ : Fin 1 ↦ 1)) 2 (fun _ ↦ 1) := by
  rw [← coe_blockFinset, isAdmissible_planC_iff]; simp only [Finset.mem_coe, Int.ModEq]; decide

/-- On the 1D lower set `\mathcal{B}_1 = \{0, 1\}`, `(n, z) = (3, 1)` is Plan B admissible. -/
theorem isAdmissible_planB_blockSet_one_dim :
    IsAdmissible .planB (blockSet (fun _ : Fin 1 ↦ 1)) 3 (fun _ ↦ 1) := by
  rw [← coe_blockFinset, isAdmissible_planB_iff]; simp only [Finset.mem_coe, Int.ModEq]; decide

/-- On `\Lambda = \mathcal{B}_1 = \{0, 1\}` in dimension `1`, `n^*_C(\Lambda) = 2`. -/
theorem nStar_planC_blockFinset_one_dim :
    nStar .planC (blockFinset (fun _ : Fin 1 ↦ 1)) = 2 := by
  rw [nStar_eq_iff]
  refine ⟨⟨fun _ ↦ 1, coe_blockFinset (fun _ : Fin 1 ↦ 1) ▸ isAdmissible_planC_blockSet_one_dim⟩,
    fun m hm z hadm ↦ ?_⟩
  obtain rfl : m = 1 := by have := hadm.pos; omega
  exact hadm.2 0 (by simp) (fun _ ↦ 1) (by simp) 1 (one_mem_signFlips 0) (by decide) Int.modEq_one

/-- On `\Lambda = \mathcal{B}_1 = \{0, 1\}` in dimension `1`, `n^*_B(\Lambda) = 3`. -/
theorem nStar_planB_blockFinset_one_dim :
    nStar .planB (blockFinset (fun _ : Fin 1 ↦ 1)) = 3 := by
  let Λ := blockFinset (fun _ : Fin 1 ↦ 1)
  have h0 : (0 : Fin 1 → ℕ) ∈ Λ := mem_blockFinset.mpr fun _ ↦ Nat.zero_le _
  have hlo : 3 ≤ nStar .planB Λ := by
    simpa [lStarB_def, h0, Λ, card_blockFinset] using lStarB_le_nStar Λ
  have hA : nStar .planA Λ = 3 := by simp [Λ, nStar_planA_blockFinset]
  exact le_antisymm (hA ▸ nStar_planB_le_planA Λ) hlo

/-- On `\Lambda = \mathcal{B}_1 = \{0, 1\}` in dimension `1`, `n^*_C(\Lambda) \neq
n^*_B(\Lambda)`. -/
theorem nStar_planC_ne_nStar_planB_blockFinset_one_dim :
    nStar .planC (blockFinset (fun _ : Fin 1 ↦ 1)) ≠
      nStar .planB (blockFinset (fun _ : Fin 1 ↦ 1)) := by
  rw [nStar_planC_blockFinset_one_dim, nStar_planB_blockFinset_one_dim]; decide

/-! ### 6. Same-Orbit Collisions and Odd-Modulus Plan Specializations -/

/-- Coordinate-mismatch multi-index `\widetilde{h} \in \mathbb{N}_0^d` associated with `h, h' \in
\mathbb{Z}^d`, taking value `|h_j|` on coordinates where `h'_j = -h_j` and `0` elsewhere. -/
def sameOrbitTilde {d : ℕ} (h h' : Fin d → ℤ) : Fin d → ℕ :=
  fun j ↦ if h' j = -h j then (h j).natAbs else 0

theorem sameOrbitTilde_def {d : ℕ} (h h' : Fin d → ℤ) :
    sameOrbitTilde h h' = fun j ↦ if h' j = -h j then (h j).natAbs else 0 := rfl

@[simp, grind =]
theorem sameOrbitTilde_apply {d : ℕ} (h h' : Fin d → ℤ) (j : Fin d) :
    sameOrbitTilde h h' j = if h' j = -h j then (h j).natAbs else 0 := rfl

/-- `sameOrbitTilde h h'` is componentwise bounded by `intAbsMulti h`. -/
theorem sameOrbitTilde_le_intAbsMulti {d : ℕ} (h h' : Fin d → ℤ) :
    sameOrbitTilde h h' ≤ intAbsMulti h := fun j ↦ by
  simp only [sameOrbitTilde_apply, intAbsMulti_apply]; split_ifs <;> simp

/-- For `h = applySign σ k` with `σ ∈ signFlips k`, `sameOrbitTilde h h'` equals `k_j` where
`h'_j = -h_j` and `0` elsewhere. -/
theorem sameOrbitTilde_applySign {d : ℕ} {k : Fin d → ℕ} {σ : Fin d → ℤ}
    (hσ : σ ∈ signFlips k) (h' : Fin d → ℤ) (j : Fin d) :
    sameOrbitTilde (applySign σ k) h' j = if h' j = -applySign σ k j then k j else 0 := by
  have habs : (applySign σ k j).natAbs = k j := by
    simpa [intAbsMulti_apply] using congr_fun (intAbsMulti_applySign hσ) j
  rw [sameOrbitTilde_apply, habs]

/-- Whenever `Λ` is a lower set and `h ∈ mirroredSet Λ`, `sameOrbitTilde h h' ∈ Λ`. -/
theorem sameOrbitTilde_mem_of_mem_mirroredSet {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    {h : Fin d → ℤ} (hh : h ∈ mirroredSet Λ) (h' : Fin d → ℤ) :
    sameOrbitTilde h h' ∈ Λ :=
  hΛ (sameOrbitTilde_le_intAbsMulti h h') (mem_mirroredSet.mp hh)

/-- Whenever `Λ` is a lower set, `k ∈ Λ`, and `σ ∈ signFlips k`, `sameOrbitTilde (applySign σ k)
h' ∈ Λ`. -/
theorem sameOrbitTilde_applySign_mem {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    {k : Fin d → ℕ} (hk : k ∈ Λ) {σ : Fin d → ℤ} (hσ : σ ∈ signFlips k) (h' : Fin d → ℤ) :
    sameOrbitTilde (applySign σ k) h' ∈ Λ :=
  sameOrbitTilde_mem_of_mem_mirroredSet hΛ (applySign_mem_mirroredSet hk hσ) h'

/-- When `|h'| = |h|`, `sameOrbitTilde h h' = 0` if and only if `h' = h`. -/
theorem sameOrbitTilde_eq_zero_iff_of_intAbsMulti_eq {d : ℕ} {h h' : Fin d → ℤ}
    (habs : intAbsMulti h' = intAbsMulti h) : sameOrbitTilde h h' = 0 ↔ h' = h := by
  refine ⟨fun hzero ↦ funext fun j ↦ ?_, fun heq ↦ ?_⟩
  · have hj_abs : (h' j).natAbs = (h j).natAbs := by
      simpa [intAbsMulti_apply] using congr_fun habs j
    refine (Int.natAbs_eq_natAbs_iff.mp hj_abs).elim id fun hj ↦ ?_
    have hj0 : sameOrbitTilde h h' j = 0 := congr_fun hzero j
    simp only [sameOrbitTilde_apply, hj, ↓reduceIte, Int.natAbs_eq_zero] at hj0; simp [hj, hj0]
  · subst heq; ext j; simp only [sameOrbitTilde_apply, Pi.zero_apply]
    split_ifs with hj
    · rw [Int.natAbs_eq_zero]; omega
    · rfl

/-- When `|h'| = |h|` and `h' ≠ h`, `sameOrbitTilde h h'` is nonzero. -/
theorem sameOrbitTilde_ne_zero_of_intAbsMulti_eq {d : ℕ} {h h' : Fin d → ℤ}
    (habs : intAbsMulti h' = intAbsMulti h) (hne : h' ≠ h) : sameOrbitTilde h h' ≠ 0 :=
  mt (sameOrbitTilde_eq_zero_iff_of_intAbsMulti_eq habs).mp hne

/-- For distinct elements `h = applySign σ k` and `h' = applySign σ' k` of the same sign-flip orbit
`\mathcal{S}_k`, `sameOrbitTilde h h' ≠ 0`. -/
theorem sameOrbitTilde_applySign_ne_zero {d : ℕ} {k : Fin d → ℕ} {σ σ' : Fin d → ℤ}
    (hσ : σ ∈ signFlips k) (hσ' : σ' ∈ signFlips k) (hne : applySign σ' k ≠ applySign σ k) :
    sameOrbitTilde (applySign σ k) (applySign σ' k) ≠ 0 :=
  sameOrbitTilde_ne_zero_of_intAbsMulti_eq
    ((intAbsMulti_applySign hσ').trans (intAbsMulti_applySign hσ).symm) hne

/-- Restricting any `±1`-valued sign vector `σ` to `1` outside the support of `m : Fin d → ℕ`
produces a valid element of `signFlips m` with identical `applySign` action on `m`. -/
theorem restrict_mem_signFlips_and_applySign_eq {d : ℕ} (m : Fin d → ℕ) {σ : Fin d → ℤ}
    (hpm : ∀ j, σ j = 1 ∨ σ j = -1) :
    (fun j ↦ if m j = 0 then 1 else σ j) ∈ signFlips m ∧
      applySign (fun j ↦ if m j = 0 then 1 else σ j) m = applySign σ m :=
  ⟨mem_signFlips.mpr ⟨fun j ↦ by split_ifs; exacts [Or.inl rfl, hpm j], fun j hj ↦ by simp [hj]⟩,
    funext fun j ↦ by simp only [applySign_apply]; split_ifs with hj <;> simp [hj]⟩

/-- When `|h'| = |h|`, `h - h' = 2 • applySign (intSign h) (sameOrbitTilde h h')`. -/
theorem sub_eq_two_smul_applySign_intSign_sameOrbitTilde {d : ℕ} {h h' : Fin d → ℤ}
    (habs : intAbsMulti h' = intAbsMulti h) :
    h - h' = 2 • applySign (intSign h) (sameOrbitTilde h h') := funext fun j ↦ by
  have hj_abs : (h' j).natAbs = (h j).natAbs := by
    simpa [intAbsMulti_apply] using congr_fun habs j
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, applySign_apply,
    sameOrbitTilde_apply]
  split_ifs with hneg
  · have hrec : intSign h j * ((h j).natAbs : ℤ) = h j := by
      simpa [applySign_apply, intAbsMulti_apply] using congr_fun (applySign_intSign_intAbsMulti h) j
    rw [hrec, hneg]; ring
  · simp [(Int.natAbs_eq_natAbs_iff.mp hj_abs).resolve_right hneg]

/-- For `σ, σ' ∈ signFlips k` with `h = applySign σ k` and `h' = applySign σ' k`,
`h - h' = 2 • applySign σ (sameOrbitTilde h h')`. -/
theorem applySign_sub_eq_two_smul_sameOrbitTilde {d : ℕ} {k : Fin d → ℕ} {σ σ' : Fin d → ℤ}
    (hσ : σ ∈ signFlips k) (hσ' : σ' ∈ signFlips k) :
    applySign σ k - applySign σ' k =
      2 • applySign σ (sameOrbitTilde (applySign σ k) (applySign σ' k)) := by
  rcases mem_signFlips.mp hσ with ⟨hpm, _⟩; rcases mem_signFlips.mp hσ' with ⟨hpm', _⟩
  ext j; rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    applySign_apply σ (sameOrbitTilde (applySign σ k) (applySign σ' k)) j,
    sameOrbitTilde_applySign hσ]
  split_ifs with hneg
  · rw [hneg, applySign_apply]; ring
  · simp only [applySign_apply] at hneg ⊢
    rcases hpm j with hj | hj <;> rcases hpm' j with hj' | hj'
    · simp [hj, hj']
    · exfalso; apply hneg; rw [hj, hj']; ring
    · exfalso; apply hneg; rw [hj, hj']; ring
    · simp [hj, hj']

/-- For `σ, σ' ∈ signFlips k` and odd `n`, `σ'(k) · z ≡ σ(k) · z (mod n)` is equivalent to
`σ̃(sameOrbitTilde (σ(k)) (σ'(k))) · z ≡ 0 (mod n)` where `σ̃ ∈ signFlips (sameOrbitTilde ...)`
restricts `σ` to the mismatch support. -/
theorem sameOrbit_modEq_iff_tilde_of_odd {d : ℕ} {k : Fin d → ℕ} {σ σ' : Fin d → ℤ}
    (hσ : σ ∈ signFlips k) (hσ' : σ' ∈ signFlips k) {n : ℕ} (hn : Odd n) {z : Fin d → ℤ} :
    (dotProduct (applySign σ' k) z ≡ dotProduct (applySign σ k) z [ZMOD (n : ℤ)]) ↔
      (dotProduct (applySign
        (fun j ↦ if sameOrbitTilde (applySign σ k) (applySign σ' k) j = 0 then 1 else σ j)
        (sameOrbitTilde (applySign σ k) (applySign σ' k))) z ≡ 0 [ZMOD (n : ℤ)]) := by
  have hrestr := restrict_mem_signFlips_and_applySign_eq
    (sameOrbitTilde (applySign σ k) (applySign σ' k)) (mem_signFlips.mp hσ).1
  have hsymm : (dotProduct (applySign σ' k) z ≡ dotProduct (applySign σ k) z [ZMOD (n : ℤ)]) ↔
      (dotProduct (applySign σ k) z ≡ dotProduct (applySign σ' k) z [ZMOD (n : ℤ)]) :=
    ⟨Int.ModEq.symm, Int.ModEq.symm⟩
  rw [hsymm, hrestr.2, ← dotProduct_sub_modEq_zero_iff,
    applySign_sub_eq_two_smul_sameOrbitTilde hσ hσ', smul_dotProduct, nsmul_eq_mul,
    Nat.cast_ofNat, two_mul_modEq_zero_iff_of_odd hn]

/-- On a lower set `Λ` with odd `n`, Plan C admissibility rules out `h' · z ≡ h · z (mod n)` for
any `h ∈ mirroredSet Λ` and `h' ≠ h` with `|h'| = |h|`. -/
theorem not_modEq_of_intAbsMulti_eq_of_planC_of_odd {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {n : ℕ} (hn : Odd n) {z : Fin d → ℤ}
    (hC : IsAdmissible .planC Λ n z) {h h' : Fin d → ℤ}
    (hh : h ∈ mirroredSet Λ) (habs : intAbsMulti h' = intAbsMulti h) (hne : h' ≠ h) :
    ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)]) := by
  intro hmod; let m := sameOrbitTilde h h'
  have hm_mem : m ∈ Λ := sameOrbitTilde_mem_of_mem_mirroredSet hΛ hh h'
  have hm_ne : m ≠ 0 := sameOrbitTilde_ne_zero_of_intAbsMulti_eq habs hne
  have h0_mem : (0 : Fin d → ℕ) ∈ Λ := zero_mem_of_isLowerSet hΛ ⟨m, hm_mem⟩
  have hrestr := restrict_mem_signFlips_and_applySign_eq m
    (mem_signFlips.mp (intSign_mem_signFlips h)).1
  have h2mod : 2 * dotProduct (applySign (intSign h) m) z ≡ 0 [ZMOD (n : ℤ)] := by
    have hsub := dotProduct_sub_modEq_zero_iff.mpr hmod.symm
    rwa [sub_eq_two_smul_applySign_intSign_sameOrbitTilde habs, smul_dotProduct, nsmul_eq_mul,
      Nat.cast_ofNat] at hsub
  have h0mod : dotProduct (applySign (fun j ↦ if m j = 0 then 1 else intSign h j) m) z ≡
      0 [ZMOD (n : ℤ)] := by
    rw [hrestr.2]; exact (two_mul_modEq_zero_iff_of_odd hn).mp h2mod
  exact hC.2 m hm_mem 0 h0_mem _ hrestr.1 hm_ne (by simpa [natToIntMulti_zero] using h0mod)

/-- On a lower set `Λ` with odd `n`, Plan C admissibility rules out `σ'(k) · z ≡ σ(k) · z (mod n)`
for any `k ∈ Λ` and `σ, σ' ∈ signFlips k` with `σ'(k) ≠ σ(k)`. -/
theorem not_modEq_sameOrbit_of_planC_of_odd {d : ℕ} {Λ : Set (Fin d → ℕ)} (hΛ : IsLowerSet Λ)
    {n : ℕ} (hn : Odd n) {z : Fin d → ℤ} (hC : IsAdmissible .planC Λ n z)
    {k : Fin d → ℕ} (hk : k ∈ Λ) {σ σ' : Fin d → ℤ}
    (hσ : σ ∈ signFlips k) (hσ' : σ' ∈ signFlips k) (hne : applySign σ' k ≠ applySign σ k) :
    ¬ (dotProduct (applySign σ' k) z ≡ dotProduct (applySign σ k) z [ZMOD (n : ℤ)]) :=
  not_modEq_of_intAbsMulti_eq_of_planC_of_odd hΛ hn hC (applySign_mem_mirroredSet hk hσ)
    ((intAbsMulti_applySign hσ').trans (intAbsMulti_applySign hσ).symm) hne

/-- Concrete 2D counterexample on `\Lambda = \mathcal{B}_{(1,1)}` with odd modulus `n = 5`,
`z = (1, 1)`, `k = (1, 1)`, `h = (1, -1)`, and `h' = (-1, 1)`: `h' · z ≡ h · z (mod 5)` holds
(`0 ≡ 0`), whereas the unsigned mismatch vector `\widetilde{h} = (1, 1)` satisfies
`\widetilde{h} · z = 2 ≢ 0 (mod 5)`. -/
theorem remark45_unflipped_tilde_counterexample :
    let Λ : Set (Fin 2 → ℕ) := blockSet ![1, 1]
    let k : Fin 2 → ℕ := ![1, 1]
    let σ : Fin 2 → ℤ := ![1, -1]
    let σ' : Fin 2 → ℤ := ![-1, 1]
    let z : Fin 2 → ℤ := ![1, 1]
    IsLowerSet Λ ∧ Odd 5 ∧ k ∈ Λ ∧ σ ∈ signFlips k ∧ σ' ∈ signFlips k ∧
      applySign σ' k ≠ applySign σ k ∧
      (dotProduct (applySign σ' k) z ≡ dotProduct (applySign σ k) z [ZMOD (5 : ℤ)]) ∧
      ¬ (dotProduct (natToIntMulti (sameOrbitTilde (applySign σ k) (applySign σ' k))) z ≡
        0 [ZMOD (5 : ℤ)]) := by
  dsimp only
  refine ⟨isLowerSet_blockSet ![1, 1], ⟨2, rfl⟩, ?_, by decide, by decide, by decide, by decide,
    by decide⟩
  rw [mem_blockSet, Pi.le_def, Fin.forall_fin_two]; simp

/-- Specialization of Plan A over Plan C on a lower set `Λ` when `n` is odd: `(n, z)` is Plan A
admissible if and only if `(n, z)` is Plan C admissible and `h' · z ≢ h · z (mod n)` for all
`h, h' ∈ mirroredSet Λ` with distinct absolute multi-indices `|h'| ≠ |h|`. -/
theorem isAdmissible_planA_iff_planC_and_diffAbs_of_odd {d : ℕ} {Λ : Set (Fin d → ℕ)}
    (hΛ : IsLowerSet Λ) {n : ℕ} (hn : Odd n) {z : Fin d → ℤ} :
    IsAdmissible .planA Λ n z ↔
      IsAdmissible .planC Λ n z ∧
        ∀ h ∈ mirroredSet Λ, ∀ h' ∈ mirroredSet Λ, intAbsMulti h' ≠ intAbsMulti h →
          ¬ (dotProduct h' z ≡ dotProduct h z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hA ↦ ⟨hA.planC_of_planA, fun h hh h' hh' habs ↦
    hA.2 h' hh' h hh fun heq ↦ habs (congr_arg intAbsMulti heq)⟩, fun ⟨hC, hdiff⟩ ↦
      ⟨hC.pos, fun h hh h' hh' hne hmod ↦ ?_⟩⟩
  by_cases habs : intAbsMulti h' = intAbsMulti h
  · exact not_modEq_of_intAbsMulti_eq_of_planC_of_odd hΛ hn hC hh habs hne.symm hmod.symm
  · exact hdiff h hh h' hh' habs hmod.symm

end Papers.arxiv_2406_10145
