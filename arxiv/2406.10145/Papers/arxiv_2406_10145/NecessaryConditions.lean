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

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2406_10145.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incremental Admissibility, Prime Upper Bounds, Necessary Conditions, and Sharpness

Minimal rank-1 lattice node counts, prime existence upper bounds, modular cardinality lower
bounds, and closed-form node counts for block, isotropic simplex, and cross multi-index sets under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_10145.IsOneToOneMod`,
  `Papers.arxiv_2406_10145.isAdmissible_planC_iff_incremental`,
  `Papers.arxiv_2406_10145.isAdmissible_planB_iff_planC_and_self`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_iff_planB_and_other`:
  incremental characterizations separating one-to-one dot products and Plans C, B, and A.
- `Papers.arxiv_2406_10145.nStarZ`, `Papers.arxiv_2406_10145.pStarThreshold`,
  `Papers.arxiv_2406_10145.pStar`, `Papers.arxiv_2406_10145.prime_pStar`,
  `Papers.arxiv_2406_10145.exists_isAdmissible_finset`, `Papers.arxiv_2406_10145.nStar`,
  `Papers.arxiv_2406_10145.nStar_le_pStar`: minimal node counts `n^*_\square(\Lambda, z)` and
  `n^*_\square(\Lambda)` and prime upper bounds `p^*_\square(\Lambda)`.
- `Papers.arxiv_2406_10145.lStarA`, `Papers.arxiv_2406_10145.lStarB`,
  `Papers.arxiv_2406_10145.lStarC`, `Papers.arxiv_2406_10145.lStarCNat`,
  `Papers.arxiv_2406_10145.lStarA_le_nStar`, `Papers.arxiv_2406_10145.lStarB_le_nStar`,
  `Papers.arxiv_2406_10145.lStarC_le_nStar`: modular lower bounds `l^*_A, l^*_B, l^*_C`.
- `Papers.arxiv_2406_10145.blockMixedRadixGen`,
  `Papers.arxiv_2406_10145.nStar_planA_blockFinset`,
  `Papers.arxiv_2406_10145.isAdmissible_planA_isoSimplexSet_padua`,
  `Papers.arxiv_2406_10145.nStar_planA_isoSimplexFinset_two`,
  `Papers.arxiv_2406_10145.not_isAdmissible_planA_crossSet_of_le_card_block`,
  `Papers.arxiv_2406_10145.nStar_planA_crossFinset_two`,
  `Papers.arxiv_2406_10145.nStar_sub_lStarA_crossFinset_two`: sharpness on `\mathcal{B}_k` and
  2D `\mathcal{S}_{\mathbf{1},k}` (Padua generator) and closed form on 2D `\mathcal{C}_k`.

## Source correspondence

- `arXiv:2406.10145v2` (`file_constructive_approx.tex`):
  - Section 2.2 (`\label{tab:IncrementalABC}`, lines 589–659).
  - Section 3.1 (`\label{sec:Necessary conditions}`, lines 748–816).
  - Section 3.2 (lines 818–868), Section 4.1 (lines 950–980), and Appendix A.4
    (`\label{prop: c_k}`, lines 2051–2131).

## Formalization Notes

- In `arXiv:2406.10145v2` (Section 2.2, Table 1 `\label{tab:IncrementalABC}`, row 4, line 623),
  row 4 is written only for `h' \neq h \in \Lambda`; when `|h|_0 \ge 2`, Plan A also requires
  distinct `\sigma \neq \sigma' \in \mathcal{S}_h^*` of the same `h \in \Lambda` to be incongruent
  mod `n` (`planB_and_inter_signFlips_not_planA_blockSet`,
  `isAdmissible_planA_iff_planB_and_other`).
- In `arXiv:2406.10145v2` (Section 3.2, line 864), the gap `n^*_A(\mathcal{C}_k) -
  l^*_A(\mathcal{C}_k)` for `k \in \mathbb{N}^2` (`k_1, k_2 \ge 1`) is written as
  `k_1 k_2 - (k_1 + k_2)`, omitting `+ 1`; the exact gap `(k_1 - 1)(k_2 - 1) =
  k_1 k_2 - (k_1 + k_2) + 1` is proved in `nStar_sub_lStarA_crossFinset_two`,
  `nStar_sub_lStarA_crossFinset_two_factored`, and `nStar_sub_lStarA_crossFinset_one_one_ne`.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2406_10145

/-! ### 1. Incremental Characterizations of Plans C, B, and A -/

/-- One-to-one modulo-`n` dot-product property (`O-O`) on `Λ`: `0 < n` and distinct `h ≠ h'` in `Λ`
have incongruent dot products `h · z ≢ h' · z (mod n)`. -/
def IsOneToOneMod {d : ℕ} (Λ : Set (Fin d → ℕ)) (n : ℕ) (z : Fin d → ℤ) : Prop :=
  0 < n ∧ ∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' →
    ¬ (dotProduct (natToIntMulti h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)])

theorem isOneToOneMod_def {d : ℕ} (Λ : Set (Fin d → ℕ)) (n : ℕ) (z : Fin d → ℤ) :
    IsOneToOneMod Λ n z = (0 < n ∧ ∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' →
      ¬ (dotProduct (natToIntMulti h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)])) := rfl

@[simp, grind =]
theorem isOneToOneMod_iff {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ} :
    IsOneToOneMod Λ n z ↔ 0 < n ∧ ∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' →
      ¬ (dotProduct (natToIntMulti h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)]) :=
  Iff.rfl

/-- Plan A admissibility implies Plan 0 admissibility on any index set `Λ`. -/
theorem IsAdmissible.plan0_of_planA {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ} {z : Fin d → ℤ}
    (h : IsAdmissible .planA Λ n z) : IsAdmissible .plan0 Λ n z := by
  refine ⟨h.1, fun x hx hne hmod ↦ ?_⟩
  have hne_neg : x ≠ -x := fun heq ↦ hne <| funext fun j ↦ by
    have hj : x j = -x j := congr_fun heq j; simp only [Pi.zero_apply]; omega
  exact h.2 x hx (-x) (neg_mem_mirroredSet hx) hne_neg
    (by rw [neg_dotProduct]; exact hmod.trans hmod.neg.symm)

/-- Inclusion `\mathcal{P}_A(\Lambda) \subseteq \mathcal{P}_0(\Lambda)`. -/
theorem admissibleSet_planA_subset_plan0 {d : ℕ} (Λ : Set (Fin d → ℕ)) :
    admissibleSet .planA Λ ⊆ admissibleSet .plan0 Λ := fun _ hp ↦ hp.plan0_of_planA

/-- Incremental characterization of Plan C as `IsOneToOneMod` plus `σ(h) · z ≢ h' · z (mod n)` for
`h ≠ h'` in `Λ` and `σ ∈ signFlipsNeId h`. -/
theorem isAdmissible_planC_iff_incremental {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} :
    IsAdmissible .planC Λ n z ↔ IsOneToOneMod Λ n z ∧
      ∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' → ∀ σ ∈ signFlipsNeId h,
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (natToIntMulti h') z [ZMOD (n : ℤ)]) := by
  rw [isAdmissible_planC_iff, isOneToOneMod_iff]
  refine ⟨fun ⟨hn, hC⟩ ↦ ⟨⟨hn, fun h hh h' hh' hne ↦ ?_⟩, fun h hh h' hh' hne σ hσ ↦
    hC h hh h' hh' σ (mem_signFlipsNeId.mp hσ).2 hne⟩, fun ⟨⟨hn, hoo⟩, hrest⟩ ↦
    ⟨hn, fun h hh h' hh' σ hσ hne ↦ ?_⟩⟩
  · simpa [applySign_one] using hC h hh h' hh' 1 (one_mem_signFlips h) hne
  · by_cases hσ1 : σ = 1
    · subst hσ1; simpa [applySign_one] using hoo h hh h' hh' hne
    · exact hrest h hh h' hh' hne σ (mem_signFlipsNeId.mpr ⟨hσ1, hσ⟩)

/-- Incremental characterization of Plan B as Plan C plus `σ(h) · z ≢ h · z (mod n)` for `h ∈ Λ`
and `σ ∈ signFlipsNeId h`. -/
theorem isAdmissible_planB_iff_planC_and_self {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} :
    IsAdmissible .planB Λ n z ↔ IsAdmissible .planC Λ n z ∧
      ∀ h ∈ Λ, ∀ σ ∈ signFlipsNeId h,
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (natToIntMulti h) z [ZMOD (n : ℤ)]) := by
  refine ⟨fun hB ↦ ⟨hB.planC_of_planB, fun h hh σ hσ ↦ ?_⟩,
    fun ⟨hC, hself⟩ ↦ ⟨hC.1, fun h hh h' hh' σ hσ hne ↦ ?_⟩⟩
  · rcases mem_signFlipsNeId.mp hσ with ⟨hσ1, hσm⟩
    exact hB.2 h hh h hh σ hσm fun heq ↦ hσ1 ((applySign_eq_natToIntMulti_iff hσm).mp heq).2
  · by_cases hhh' : h = h'
    · subst hhh'
      exact hself h hh σ (mem_signFlipsNeId.mpr ⟨fun h1 ↦ hne (h1 ▸ applySign_one h), hσ⟩)
    · exact hC.2 h hh h' hh' σ hσ hhh'

/-- Incremental characterization of Plan A as Plan B plus incongruence modulo `n` across distinct
non-identity sign flips of the same multi-index and of distinct multi-indices. -/
theorem isAdmissible_planA_iff_planB_and_other {d : ℕ} {Λ : Set (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} :
    IsAdmissible .planA Λ n z ↔ IsAdmissible .planB Λ n z ∧
      (∀ h ∈ Λ, ∀ σ ∈ signFlipsNeId h, ∀ σ' ∈ signFlipsNeId h, σ ≠ σ' →
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (applySign σ' h) z [ZMOD (n : ℤ)])) ∧
      (∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' → ∀ σ ∈ signFlipsNeId h, ∀ σ' ∈ signFlipsNeId h',
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (applySign σ' h') z [ZMOD (n : ℤ)])) := by
  refine ⟨fun hA ↦ ⟨hA.planB_of_planA, fun h hh σ hσ σ' hσ' hne ↦ ?_,
    fun h hh h' hh' hne σ hσ σ' hσ' ↦ ?_⟩, ?_⟩
  · have hσm := (mem_signFlipsNeId.mp hσ).2; have hσ'm := (mem_signFlipsNeId.mp hσ').2
    exact hA.2 _ (applySign_mem_mirroredSet hh hσm) _ (applySign_mem_mirroredSet hh hσ'm)
      ((applySign_eq_iff_of_mem_signFlips hσm hσ'm).not.mpr hne)
  · have hσm := (mem_signFlipsNeId.mp hσ).2; have hσ'm := (mem_signFlipsNeId.mp hσ').2
    refine hA.2 _ (applySign_mem_mirroredSet hh hσm) _ (applySign_mem_mirroredSet hh' hσ'm)
      fun heq ↦ hne ?_
    have habs := congr_arg intAbsMulti heq
    rwa [intAbsMulti_applySign hσm, intAbsMulti_applySign hσ'm] at habs
  · rintro ⟨hB, hsame, hdiff⟩; refine ⟨hB.1, fun x hx y hy hxy ↦ ?_⟩
    have hx_abs := mem_mirroredSet.mp hx; have hy_abs := mem_mirroredSet.mp hy
    have hx_eq := applySign_intSign_intAbsMulti x; have hy_eq := applySign_intSign_intAbsMulti y
    have hσx := intSign_mem_signFlips x; have hσy := intSign_mem_signFlips y
    rw [← hx_eq, ← hy_eq]
    by_cases hy1 : intSign y = 1
    · rw [hy1, applySign_one]
      exact hB.2 _ hx_abs _ hy_abs _ hσx (by rwa [hx_eq, ← applySign_one _, ← hy1, hy_eq])
    · by_cases hx1 : intSign x = 1
      · rw [hx1, applySign_one]
        exact fun hm ↦ hB.2 _ hy_abs _ hx_abs _ hσy
          (by rw [hy_eq, ← applySign_one _, ← hx1, hx_eq]; exact hxy.symm) hm.symm
      · have hσx' := mem_signFlipsNeId.mpr ⟨hx1, hσx⟩
        have hσy' := mem_signFlipsNeId.mpr ⟨hy1, hσy⟩
        by_cases habs : intAbsMulti x = intAbsMulti y
        · rw [← habs] at hσy' ⊢
          exact hsame _ hx_abs _ hσx' _ hσy' fun hs ↦ hxy (by rw [← hx_eq, ← hy_eq, ← habs, hs])
        · exact hdiff _ hx_abs _ hy_abs habs _ hσx' _ hσy'

/-- On `\mathcal{B}_{(1,1)}` with `(n, z) = (8, (1, 5))`, Plan B and distinct-index sign-flip
incongruence hold while Plan A fails. -/
theorem planB_and_inter_signFlips_not_planA_blockSet :
    let Λ : Set (Fin 2 → ℕ) := blockSet ![1, 1]
    let z : Fin 2 → ℤ := ![1, 5]
    IsAdmissible .planB Λ 8 z ∧
      (∀ h ∈ Λ, ∀ h' ∈ Λ, h ≠ h' → ∀ σ ∈ signFlipsNeId h, ∀ σ' ∈ signFlipsNeId h',
        ¬ (dotProduct (applySign σ h) z ≡ dotProduct (applySign σ' h') z [ZMOD (8 : ℤ)])) ∧
      ¬ IsAdmissible .planA Λ 8 z := by
  dsimp only; rw [← coe_blockFinset]
  simp only [isAdmissible_planB_iff, isAdmissible_planA_iff, ← coe_mirroredFinset,
    Finset.mem_coe, Int.ModEq]; decide

/-! ### 2. Minimal Node Numbers `nStarZ`, Prime Upper Bounds `pStar`, and `nStar` -/

/-- Minimal node count `n^*_{\mathrm{plan}}(\Lambda, z) \in \mathbb{N}_\infty` for fixed `z`. -/
noncomputable def nStarZ {d : ℕ} (plan : Plan) (Λ : Set (Fin d → ℕ)) (z : Fin d → ℤ) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ IsAdmissible plan Λ m z }

theorem nStarZ_def {d : ℕ} (plan : Plan) (Λ : Set (Fin d → ℕ)) (z : Fin d → ℤ) :
    nStarZ plan Λ z = sInf { n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧ IsAdmissible plan Λ m z } := rfl

/-- `nStarZ plan Λ z = ⊤` iff no `m : ℕ` makes `(m, z)` admissible. -/
theorem nStarZ_eq_top_iff {d : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)} {z : Fin d → ℤ} :
    nStarZ plan Λ z = ⊤ ↔ ∀ m : ℕ, ¬ IsAdmissible plan Λ m z := by
  rw [nStarZ_def, sInf_eq_top]
  refine ⟨fun h m hm ↦ ENat.natCast_ne_top m (h (m : ℕ∞) ⟨m, rfl, hm⟩), ?_⟩
  rintro h _ ⟨m, rfl, hm⟩; exact (h m hm).elim

/-- Any admissible node count `m` bounds `nStarZ plan Λ z` from above. -/
theorem nStarZ_le_of_isAdmissible {d : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)} {m : ℕ}
    {z : Fin d → ℤ} (h : IsAdmissible plan Λ m z) : nStarZ plan Λ z ≤ (m : ℕ∞) :=
  sInf_le ⟨m, rfl, h⟩

/-- Whenever `nStarZ plan Λ z = (m : ℕ∞)`, `(m, z)` is admissible. -/
theorem isAdmissible_of_nStarZ_eq_coe {d : ℕ} {plan : Plan} {Λ : Set (Fin d → ℕ)} {m : ℕ}
    {z : Fin d → ℤ} (h : nStarZ plan Λ z = (m : ℕ∞)) : IsAdmissible plan Λ m z := by
  classical
  have hex : ∃ k : ℕ, IsAdmissible plan Λ k z := by
    by_contra hno; push Not at hno
    exact ENat.natCast_ne_top m (h.symm.trans (nStarZ_eq_top_iff.mpr hno))
  have hk₀_adm : IsAdmissible plan Λ (Nat.find hex) z := Nat.find_spec hex
  have hle₁ : (m : ℕ∞) ≤ (Nat.find hex : ℕ∞) := h ▸ nStarZ_le_of_isAdmissible hk₀_adm
  have hle₂ : (Nat.find hex : ℕ∞) ≤ (m : ℕ∞) := by
    rw [← h, nStarZ_def]; refine le_sInf ?_
    rintro _ ⟨k, rfl, hk⟩; exact Nat.cast_le.mpr (Nat.find_min' hex hk)
  exact Nat.cast_injective (le_antisymm hle₂ hle₁) ▸ hk₀_adm

/-- `nStarZ` is always at least `1`. -/
theorem one_le_nStarZ {d : ℕ} (plan : Plan) (Λ : Set (Fin d → ℕ)) (z : Fin d → ℤ) :
    1 ≤ nStarZ plan Λ z := by refine le_sInf ?_; rintro _ ⟨_, rfl, hm⟩; exact_mod_cast hm.pos

/-- `nStarZ` is monotone with respect to `Λ₁ ⊆ Λ₂`. -/
theorem nStarZ_mono {d : ℕ} (plan : Plan) {Λ₁ Λ₂ : Set (Fin d → ℕ)} (hsub : Λ₁ ⊆ Λ₂)
    (z : Fin d → ℤ) : nStarZ plan Λ₁ z ≤ nStarZ plan Λ₂ z := by
  refine le_sInf ?_; rintro _ ⟨_, rfl, hm⟩; exact nStarZ_le_of_isAdmissible (hm.mono hsub)

/-- Ordering `n^*_C(\Lambda, z) \le n^*_B(\Lambda, z)`. -/
theorem nStarZ_planC_le_planB {d : ℕ} (Λ : Set (Fin d → ℕ)) (z : Fin d → ℤ) :
    nStarZ .planC Λ z ≤ nStarZ .planB Λ z := by
  refine le_sInf ?_; rintro _ ⟨_, rfl, hm⟩; exact nStarZ_le_of_isAdmissible hm.planC_of_planB

/-- Ordering `n^*_B(\Lambda, z) \le n^*_A(\Lambda, z)`. -/
theorem nStarZ_planB_le_planA {d : ℕ} (Λ : Set (Fin d → ℕ)) (z : Fin d → ℤ) :
    nStarZ .planB Λ z ≤ nStarZ .planA Λ z := by
  refine le_sInf ?_; rintro _ ⟨_, rfl, hm⟩; exact nStarZ_le_of_isAdmissible hm.planB_of_planA

/-- Ordering `n^*_0(\Lambda, z) \le n^*_A(\Lambda, z)`. -/
theorem nStarZ_plan0_le_planA {d : ℕ} (Λ : Set (Fin d → ℕ)) (z : Fin d → ℤ) :
    nStarZ .plan0 Λ z ≤ nStarZ .planA Λ z := by
  refine le_sInf ?_; rintro _ ⟨_, rfl, hm⟩; exact nStarZ_le_of_isAdmissible hm.plan0_of_planA

/-- Real threshold defining `pStar plan Λ`. -/
noncomputable def pStarThreshold {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) : ℝ :=
  match plan with
  | .plan0 => max (supNormFinset Λ : ℝ) ((((mirroredFinset Λ).erase 0).card : ℝ) / 2 + 1)
  | .planA => max (2 * (supNormFinset Λ : ℝ))
      ((((mirroredFinset Λ + mirroredFinset Λ).card : ℝ) + 1) / 2)
  | .planB => max (2 * (supNormFinset Λ : ℝ))
      (((Λ.image natToIntMulti + mirroredFinset Λ).card : ℝ))
  | .planC => max (2 * (supNormFinset Λ : ℝ)) ((Λ.card : ℝ) * ((mirroredFinset Λ).card : ℝ))

@[simp, grind =] theorem pStarThreshold_plan0 {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    pStarThreshold .plan0 Λ =
      max (supNormFinset Λ : ℝ) ((((mirroredFinset Λ).erase 0).card : ℝ) / 2 + 1) := rfl

@[simp, grind =] theorem pStarThreshold_planA {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    pStarThreshold .planA Λ = max (2 * (supNormFinset Λ : ℝ))
      ((((mirroredFinset Λ + mirroredFinset Λ).card : ℝ) + 1) / 2) := rfl

@[simp, grind =] theorem pStarThreshold_planB {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    pStarThreshold .planB Λ = max (2 * (supNormFinset Λ : ℝ))
      (((Λ.image natToIntMulti + mirroredFinset Λ).card : ℝ)) := rfl

@[simp, grind =] theorem pStarThreshold_planC {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    pStarThreshold .planC Λ =
      max (2 * (supNormFinset Λ : ℝ)) ((Λ.card : ℝ) * ((mirroredFinset Λ).card : ℝ)) := rfl

/-- Existence of a prime strictly exceeding `pStarThreshold plan Λ`. -/
theorem exists_prime_gt_pStarThreshold {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    ∃ p : ℕ, Nat.Prime p ∧ pStarThreshold plan Λ < (p : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (pStarThreshold plan Λ)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N
  exact ⟨p, hp_prime, lt_of_lt_of_le hN (Nat.cast_le.mpr hp_ge)⟩

/-- Prime upper bound `p^*_{\mathrm{plan}}(\Lambda)`: smallest prime above `pStarThreshold`. -/
noncomputable def pStar {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_prime_gt_pStarThreshold plan Λ)

/-- `pStar plan Λ` is prime. -/
theorem prime_pStar {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) : Nat.Prime (pStar plan Λ) :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_prime_gt_pStarThreshold plan Λ)).1

/-- `pStar plan Λ` strictly exceeds `pStarThreshold plan Λ`. -/
theorem pStarThreshold_lt_pStar {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    pStarThreshold plan Λ < (pStar plan Λ : ℝ) :=
  (@Nat.find_spec _ (Classical.decPred _) (exists_prime_gt_pStarThreshold plan Λ)).2

/-- `pStar plan Λ` is minimal among primes strictly exceeding `pStarThreshold plan Λ`. -/
theorem pStar_le_of_prime {d : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)} {p : ℕ}
    (hp : Nat.Prime p) (hbound : pStarThreshold plan Λ < (p : ℝ)) : pStar plan Λ ≤ p :=
  @Nat.find_min' _ (Classical.decPred _) (exists_prime_gt_pStarThreshold plan Λ) p ⟨hp, hbound⟩

private def isLexPosInt {d : ℕ} (δ : Fin d → ℤ) : Prop :=
  ∃ j : Fin d, 0 < δ j ∧ ∀ i : Fin d, i < j → δ i = 0

private theorem not_isLexPosInt_and_neg {d : ℕ} (δ : Fin d → ℤ) :
    ¬ (isLexPosInt δ ∧ isLexPosInt (-δ)) := by
  rintro ⟨⟨j₁, hj₁, hzero₁⟩, ⟨j₂, hj₂, hzero₂⟩⟩; simp only [Pi.neg_apply] at hj₂ hzero₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have := hzero₂ j₁ hlt; omega
  · omega
  · have := hzero₁ j₂ hgt; omega

private theorem isLexPosInt_or_neg_of_ne_zero {d : ℕ} {δ : Fin d → ℤ} (hδ : δ ≠ 0) :
    isLexPosInt δ ∨ isLexPosInt (-δ) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hδ
  have hne : (Finset.univ.filter fun j : Fin d ↦ δ j ≠ 0).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ := (Finset.univ.filter fun j : Fin d ↦ δ j ≠ 0).min' hne
  have hj₀_ne : δ j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hj₀_min : ∀ i : Fin d, i < j₀ → δ i = 0 := fun i hi ↦ by_contra fun hni ↦
    not_le_of_gt hi (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩))
  exact (lt_or_gt_of_ne hj₀_ne).elim
    (fun hneg ↦ Or.inr ⟨j₀, by simp [hneg], fun i hi ↦ by simp [hj₀_min i hi]⟩)
    (fun hpos ↦ Or.inl ⟨j₀, hpos, hj₀_min⟩)

private theorem exists_antipodal_half {d : ℕ} (S : Finset (Fin d → ℤ))
    (h0 : (0 : Fin d → ℤ) ∉ S) (hsym : ∀ x ∈ S, -x ∈ S) :
    ∃ R : Finset (Fin d → ℤ),
      R ⊆ S ∧ 2 * R.card = S.card ∧ ∀ x ∈ S, x ∈ R ∨ -x ∈ R := by
  classical
  let R := S.filter isLexPosInt; let R' := S.filter fun x ↦ isLexPosInt (-x)
  have hmem : ∀ x ∈ S, x ∈ R ∨ -x ∈ R := fun x hx ↦
    (isLexPosInt_or_neg_of_ne_zero (fun heq ↦ h0 (heq ▸ hx))).imp
      (fun hp ↦ Finset.mem_filter.mpr ⟨hx, hp⟩)
      (fun hn ↦ Finset.mem_filter.mpr ⟨hsym x hx, hn⟩)
  have hunion : R ∪ R' = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, R, R']
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (isLexPosInt_or_neg_of_ne_zero (fun heq ↦ h0 (heq ▸ hx))).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
  have hdisj : Disjoint R R' := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
    not_isLexPosInt_and_neg x ⟨(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2⟩
  have himg : R' = R.image Neg.neg := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, R, R']
    exact ⟨fun ⟨hx, hnx⟩ ↦ ⟨-x, ⟨hsym x hx, hnx⟩, neg_neg x⟩,
      fun ⟨y, ⟨hy, hpy⟩, heq⟩ ↦ heq ▸ ⟨hsym y hy, by simpa using hpy⟩⟩
  have hcard_eq : R'.card = R.card := by
    rw [himg, Finset.card_image_of_injective _ neg_injective]
  have hsum : S.card = R.card + R'.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  exact ⟨R, Finset.filter_subset _ _, by omega, hmem⟩

private theorem card_hyperplane_zmod_le {d p : ℕ} [Fact (Nat.Prime p)]
    {v : Fin d → ZMod p} (hv : v ≠ 0) :
    (Finset.univ.filter fun z : Fin d → ZMod p ↦ ∑ j : Fin d, v j * z j = 0).card ≤
      p ^ (d - 1) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have hj₀' : v j₀ ≠ 0 := hj₀
  let H := Finset.univ.filter fun z : Fin d → ZMod p ↦ ∑ j : Fin d, v j * z j = 0
  let res : (Fin d → ZMod p) → ({j : Fin d // j ≠ j₀} → ZMod p) := fun z j ↦ z j.1
  have hinj : Set.InjOn res (H : Set (Fin d → ZMod p)) := by
    intro z₁ hz₁ z₂ hz₂ hres
    have hz₁' := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
    have hz₂' := (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
    have hrest_eq : ∑ j ∈ Finset.univ.erase j₀, v j * z₁ j =
        ∑ j ∈ Finset.univ.erase j₀, v j * z₂ j :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hc : z₁ j = z₂ j := congr_fun hres ⟨j, (Finset.mem_erase.mp hj).1⟩; rw [hc]
    have hsplit₁ := Finset.add_sum_erase Finset.univ (fun j ↦ v j * z₁ j) (Finset.mem_univ j₀)
    have hsplit₂ := Finset.add_sum_erase Finset.univ (fun j ↦ v j * z₂ j) (Finset.mem_univ j₀)
    rw [hz₁'] at hsplit₁; rw [hz₂', ← hrest_eq, ← hsplit₁] at hsplit₂
    have hz_j₀ : z₁ j₀ = z₂ j₀ := mul_left_cancel₀ hj₀' (add_right_cancel hsplit₂.symm)
    ext j; exact if hj : j = j₀ then hj ▸ hz_j₀ else congr_fun hres ⟨j, hj⟩
  have hle : H.card ≤ Fintype.card ({j : Fin d // j ≠ j₀} → ZMod p) := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_univ _
  have hsub_card : Fintype.card {j : Fin d // j ≠ j₀} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simpa [Fintype.card_fun, ZMod.card, hsub_card] using hle

private theorem exists_gen_avoiding_hyperplanes {d p : ℕ} (hp : Nat.Prime p)
    (R : Finset (Fin d → ℤ)) (h0 : ∀ δ ∈ R, δ ≠ 0)
    (hcoord : ∀ δ ∈ R, ∀ j : Fin d, (δ j).natAbs < p) (hcard : R.card < p) :
    ∃ z : Fin d → ℤ, ∀ δ : Fin d → ℤ, (δ ∈ R ∨ -δ ∈ R) →
      ¬ (dotProduct δ z ≡ 0 [ZMOD (p : ℤ)]) := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hd : d = 0
  · subst hd; refine ⟨0, fun δ hmem _ ↦ ?_⟩
    have hδ0 : δ = 0 := Subsingleton.elim _ _
    exact hmem.elim (fun hR ↦ h0 δ hR hδ0) (fun hR ↦ h0 (-δ) hR (by simp [hδ0]))
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let hyp (δ : Fin d → ℤ) : Finset (Fin d → ZMod p) :=
      Finset.univ.filter fun z : Fin d → ZMod p ↦ ∑ j : Fin d, (δ j : ZMod p) * z j = 0
    let bad : Finset (Fin d → ZMod p) := R.biUnion hyp
    have hhyp_le : ∀ δ ∈ R, (hyp δ).card ≤ p ^ (d - 1) := fun δ hδ ↦
      card_hyperplane_zmod_le fun hzero ↦ by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (h0 δ hδ)
        have hj₀_zmod : ((δ j₀ : ℤ) : ZMod p) = 0 := congr_fun hzero j₀
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hj₀_zmod
        exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hj₀) (hcoord δ hδ j₀)
          (Int.natCast_dvd.mp hj₀_zmod)
    have hbad_lt : bad.card < (Finset.univ : Finset (Fin d → ZMod p)).card := by
      have hbi : bad.card ≤ ∑ δ ∈ R, (hyp δ).card := Finset.card_biUnion_le
      have hsum : ∑ δ ∈ R, (hyp δ).card ≤ R.card * p ^ (d - 1) := by
        simpa using Finset.sum_le_sum hhyp_le
      have hmul_lt := Nat.mul_lt_mul_of_pos_right hcard (pow_pos hp.pos (d - 1))
      have hpow_eq : p * p ^ (d - 1) = p ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd_pos]
      have huniv : (Finset.univ : Finset (Fin d → ZMod p)).card = p ^ d := by simp [ZMod.card]
      linarith
    have hnonempty : ((Finset.univ : Finset (Fin d → ZMod p)) \ bad).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact not_le_of_gt hbad_lt (Finset.card_le_card hempty)
    obtain ⟨zbar, hzbar⟩ := hnonempty
    have hzbar_not_bad : zbar ∉ bad := (Finset.mem_sdiff.mp hzbar).2
    let z : Fin d → ℤ := fun j ↦ ((zbar j).val : ℤ)
    refine ⟨z, fun δ hmem hmod ↦ ?_⟩
    rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
    have hcast : ((dotProduct δ z : ℤ) : ZMod p) = ∑ j : Fin d, (δ j : ZMod p) * zbar j := by
      simp [dotProduct, z]
    rw [hcast] at hmod
    rcases hmem with hR | hR
    · exact hzbar_not_bad (Finset.mem_biUnion.mpr ⟨δ, hR,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩⟩)
    · have hmod_neg : ∑ j : Fin d, ((-δ) j : ZMod p) * zbar j = 0 := by
        simpa [Finset.sum_neg_distrib] using congr_arg Neg.neg hmod
      exact hzbar_not_bad (Finset.mem_biUnion.mpr ⟨-δ, hR,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod_neg⟩⟩)

private theorem exists_gen_planB_bound {d p : ℕ} (hp : Nat.Prime p) (Λ : Finset (Fin d → ℕ))
    (hsup : 2 * supNormFinset Λ < p)
    (hcard : ((Λ.image natToIntMulti + mirroredFinset Λ).erase 0).card < p) :
    ∃ z : Fin d → ℤ, IsAdmissible .planB (Λ : Set (Fin d → ℕ)) p z := by
  let S := (Λ.image natToIntMulti + mirroredFinset Λ).erase 0
  have hcoord : ∀ δ ∈ S, ∀ j : Fin d, (δ j).natAbs < p := fun δ hδ j ↦ by
    rcases Finset.mem_add.mp (Finset.mem_of_mem_erase hδ) with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨k, hk, rfl⟩
    have ha_le : (natToIntMulti k j).natAbs ≤ supNormFinset Λ := by
      simpa using coord_le_supNormFinset hk j
    have hb_le : (b j).natAbs ≤ supNormFinset Λ :=
      coord_le_supNormFinset (mem_mirroredFinset.mp hb) j
    rw [Pi.add_apply]; have := Int.natAbs_add_le (natToIntMulti k j) (b j)
    exact lt_of_le_of_lt (by omega) hsup
  obtain ⟨z, hz⟩ := exists_gen_avoiding_hyperplanes hp S
    (fun δ hδ ↦ (Finset.mem_erase.mp hδ).1) hcoord hcard
  refine ⟨z, hp.pos, fun h hh h' hh' σ hσ hne hmod ↦ ?_⟩
  have hdiff_mem : natToIntMulti h' - applySign σ h ∈ S := by
    refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne.symm, ?_⟩; rw [sub_eq_add_neg]
    exact Finset.add_mem_add (Finset.mem_image_of_mem natToIntMulti (Finset.mem_coe.mp hh'))
      (neg_mem_mirroredFinset (applySign_mem_mirroredFinset (Finset.mem_coe.mp hh) hσ))
  refine hz _ (Or.inl hdiff_mem) ?_
  rw [sub_dotProduct]; simpa [sub_self] using hmod.symm.sub_right (dotProduct (applySign σ h) z)

/-- Existence of an admissible generating vector `z ∈ ℤ^d` at node count `pStar plan Λ`. -/
theorem exists_isAdmissible_pStar {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    ∃ z : Fin d → ℤ, IsAdmissible plan (Λ : Set (Fin d → ℕ)) (pStar plan Λ) z := by
  classical
  have hp : Nat.Prime (pStar plan Λ) := prime_pStar plan Λ
  cases plan with
  | plan0 =>
      have hlt_thr := max_lt_iff.mp (pStarThreshold_lt_pStar .plan0 Λ)
      let S := (mirroredFinset Λ).erase 0
      have hsym : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hx0, hxm⟩
        exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hx0, neg_mem_mirroredFinset hxm⟩
      obtain ⟨R, hRsub, hRcard, hRmem⟩ := exists_antipodal_half S (Finset.notMem_erase 0 _) hsym
      have hsup : supNormFinset Λ < pStar .plan0 Λ := by exact_mod_cast hlt_thr.1
      have hcard_lt : R.card < pStar .plan0 Λ := by
        have hlt : (S.card : ℝ) / 2 + 1 < (pStar .plan0 Λ : ℝ) := hlt_thr.2
        have hcast : (S.card : ℝ) = 2 * (R.card : ℝ) := by exact_mod_cast hRcard.symm
        exact_mod_cast (by linarith : (R.card : ℝ) < (pStar .plan0 Λ : ℝ))
      have hcoord : ∀ δ ∈ R, ∀ j : Fin d, (δ j).natAbs < pStar .plan0 Λ := fun δ hδ j ↦
        lt_of_le_of_lt
          (coord_le_supNormFinset (mem_mirroredFinset.mp (Finset.mem_of_mem_erase (hRsub hδ))) j)
          hsup
      obtain ⟨z, hz⟩ := exists_gen_avoiding_hyperplanes hp R
        (fun δ hδ ↦ (Finset.mem_erase.mp (hRsub hδ)).1) hcoord hcard_lt
      exact ⟨z, hp.pos, fun h hh hne ↦ hz h (hRmem h (Finset.mem_erase.mpr
        ⟨hne, mem_mirroredFinset.mpr (mem_mirroredSet.mp hh)⟩))⟩
  | planA =>
      have hlt_thr := max_lt_iff.mp (pStarThreshold_lt_pStar .planA Λ)
      let M := mirroredFinset Λ; let S := (M + M).erase 0
      have hsym : ∀ x ∈ S, -x ∈ S := fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hx0, hxm⟩
        rcases Finset.mem_add.mp hxm with ⟨a, ha, b, hb, rfl⟩
        exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hx0,
          neg_add a b ▸ Finset.add_mem_add (neg_mem_mirroredFinset ha) (neg_mem_mirroredFinset hb)⟩
      obtain ⟨R, hRsub, hRcard, hRmem⟩ := exists_antipodal_half S (Finset.notMem_erase 0 _) hsym
      have hsup : 2 * supNormFinset Λ < pStar .planA Λ := by exact_mod_cast hlt_thr.1
      have hcard_lt : R.card < pStar .planA Λ := by
        have hlt : (((M + M).card : ℝ) + 1) / 2 < (pStar .planA Λ : ℝ) := hlt_thr.2
        have hcast : 2 * (R.card : ℝ) ≤ ((M + M).card : ℝ) := by
          exact_mod_cast (hRcard ▸ Finset.card_erase_le : 2 * R.card ≤ (M + M).card)
        exact_mod_cast (by linarith : (R.card : ℝ) < (pStar .planA Λ : ℝ))
      have hcoord : ∀ δ ∈ R, ∀ j : Fin d, (δ j).natAbs < pStar .planA Λ := fun δ hδ j ↦ by
        rcases Finset.mem_add.mp (Finset.mem_of_mem_erase (hRsub hδ)) with ⟨a, ha, b, hb, rfl⟩
        have ha_le : (a j).natAbs ≤ supNormFinset Λ :=
          coord_le_supNormFinset (mem_mirroredFinset.mp ha) j
        have hb_le : (b j).natAbs ≤ supNormFinset Λ :=
          coord_le_supNormFinset (mem_mirroredFinset.mp hb) j
        rw [Pi.add_apply]; have := Int.natAbs_add_le (a j) (b j)
        exact lt_of_le_of_lt (by omega) hsup
      obtain ⟨z, hz⟩ := exists_gen_avoiding_hyperplanes hp R
        (fun δ hδ ↦ (Finset.mem_erase.mp (hRsub hδ)).1) hcoord hcard_lt
      refine ⟨z, hp.pos, fun h hh h' hh' hne hmod ↦ ?_⟩
      have hdiff_mem : h - h' ∈ S := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne,
        sub_eq_add_neg h h' ▸ Finset.add_mem_add (mem_mirroredFinset.mpr (mem_mirroredSet.mp hh))
          (neg_mem_mirroredFinset (mem_mirroredFinset.mpr (mem_mirroredSet.mp hh')))⟩
      exact hz (h - h') (hRmem (h - h') hdiff_mem)
        (by rw [sub_dotProduct]; simpa [sub_self] using hmod.sub_right (dotProduct h' z))
  | planB =>
      have hlt_thr := max_lt_iff.mp (pStarThreshold_lt_pStar .planB Λ)
      exact exists_gen_planB_bound hp Λ (by exact_mod_cast hlt_thr.1)
        (lt_of_le_of_lt Finset.card_erase_le (by exact_mod_cast hlt_thr.2))
  | planC =>
      have hlt_thr := max_lt_iff.mp (pStarThreshold_lt_pStar .planC Λ)
      obtain ⟨z, hz⟩ := exists_gen_planB_bound hp Λ (by exact_mod_cast hlt_thr.1)
        (lt_of_le_of_lt (Finset.card_erase_le.trans (Finset.card_add_le.trans
          (Nat.mul_le_mul_right _ Finset.card_image_le))) (by exact_mod_cast hlt_thr.2))
      exact ⟨z, hz.planC_of_planB⟩

/-- Every finite multi-index set `Λ` admits an admissible pair `(n, z)` for every `plan : Plan`. -/
theorem exists_isAdmissible_finset {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    ∃ n : ℕ, ∃ z : Fin d → ℤ, IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z :=
  ⟨pStar plan Λ, exists_isAdmissible_pStar plan Λ⟩

/-- Minimal rank-1 lattice node count `n^*_{\mathrm{plan}}(\Lambda)` over all `z ∈ ℤ^d`. -/
noncomputable def nStar {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isAdmissible_finset plan Λ)

/-- Attainment of `nStar`: there exists `z ∈ ℤ^d` with `(nStar plan Λ, z)` admissible. -/
theorem exists_isAdmissible_nStar {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    ∃ z : Fin d → ℤ, IsAdmissible plan (Λ : Set (Fin d → ℕ)) (nStar plan Λ) z :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isAdmissible_finset plan Λ)

/-- `nStar` is always positive (`1 ≤ nStar plan Λ`). -/
theorem one_le_nStar {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    1 ≤ nStar plan Λ := (exists_isAdmissible_nStar plan Λ).choose_spec.pos

/-- Any admissible pair `(n, z)` satisfies `nStar plan Λ ≤ n`. -/
theorem nStar_le_of_isAdmissible {d : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (h : IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z) : nStar plan Λ ≤ n :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isAdmissible_finset plan Λ) n ⟨z, h⟩

/-- No generating vector `z ∈ ℤ^d` is admissible for fewer than `nStar plan Λ` nodes. -/
theorem not_isAdmissible_of_lt_nStar {d : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)} {n : ℕ}
    (hn : n < nStar plan Λ) (z : Fin d → ℤ) : ¬ IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z :=
  fun hadm ↦ not_le_of_gt hn (nStar_le_of_isAdmissible hadm)

/-- Exact characterization of `nStar plan Λ = n` by attainment and minimality. -/
theorem nStar_eq_iff {d : ℕ} {plan : Plan} {Λ : Finset (Fin d → ℕ)} {n : ℕ} :
    nStar plan Λ = n ↔
      (∃ z : Fin d → ℤ, IsAdmissible plan (Λ : Set (Fin d → ℕ)) n z) ∧
        ∀ m < n, ∀ z : Fin d → ℤ, ¬ IsAdmissible plan (Λ : Set (Fin d → ℕ)) m z := by
  refine ⟨?_, fun ⟨⟨z, hz⟩, hmin⟩ ↦ le_antisymm (nStar_le_of_isAdmissible hz) ?_⟩
  · rintro rfl
    exact ⟨exists_isAdmissible_nStar plan Λ, fun m hm z ↦ not_isAdmissible_of_lt_nStar hm z⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨z₀, hz₀⟩ := exists_isAdmissible_nStar plan Λ; exact hmin (nStar plan Λ) hlt z₀ hz₀

/-- Monotonicity of `nStar` under `Finset` inclusion `Λ₁ ⊆ Λ₂`. -/
theorem nStar_mono {d : ℕ} (plan : Plan) {Λ₁ Λ₂ : Finset (Fin d → ℕ)} (hsub : Λ₁ ⊆ Λ₂) :
    nStar plan Λ₁ ≤ nStar plan Λ₂ :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar plan Λ₂
  nStar_le_of_isAdmissible (hz.mono (Finset.coe_subset.mpr hsub))

/-- Ordering `n^*_C(\Lambda) \le n^*_B(\Lambda)`. -/
theorem nStar_planC_le_planB {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    nStar .planC Λ ≤ nStar .planB Λ :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar .planB Λ; nStar_le_of_isAdmissible hz.planC_of_planB

/-- Ordering `n^*_B(\Lambda) \le n^*_A(\Lambda)`. -/
theorem nStar_planB_le_planA {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    nStar .planB Λ ≤ nStar .planA Λ :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar .planA Λ; nStar_le_of_isAdmissible hz.planB_of_planA

/-- Ordering `n^*_0(\Lambda) \le n^*_A(\Lambda)`. -/
theorem nStar_plan0_le_planA {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    nStar .plan0 Λ ≤ nStar .planA Λ :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar .planA Λ; nStar_le_of_isAdmissible hz.plan0_of_planA

/-- `nStar plan Λ` bounds `nStarZ plan Λ z` below for every `z ∈ ℤ^d`. -/
theorem nStar_le_nStarZ {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) (z : Fin d → ℤ) :
    (nStar plan Λ : ℕ∞) ≤ nStarZ plan (Λ : Set (Fin d → ℕ)) z := by
  refine le_sInf ?_; rintro _ ⟨_, rfl, hm⟩; exact Nat.cast_le.mpr (nStar_le_of_isAdmissible hm)

/-- Prime upper bound `n^*_{\mathrm{plan}}(\Lambda) \le p^*_{\mathrm{plan}}(\Lambda)`. -/
theorem nStar_le_pStar {d : ℕ} (plan : Plan) (Λ : Finset (Fin d → ℕ)) :
    nStar plan Λ ≤ pStar plan Λ :=
  let ⟨_, hz⟩ := exists_isAdmissible_pStar plan Λ; nStar_le_of_isAdmissible hz

/-! ### 3. Necessary Conditions and Lower Bounds `lStarA`, `lStarB`, and `lStarC` -/

/-- Necessary lower bound `l^*_A(\Lambda) = \#\mathcal{M}(\Lambda) + 1_{0 \notin \Lambda}`. -/
def lStarA {d : ℕ} (Λ : Finset (Fin d → ℕ)) : ℕ :=
  (mirroredFinset Λ).card + if 0 ∈ Λ then 0 else 1

/-- Necessary lower bound `l^*_B(\Lambda) = 2\#\Lambda + \epsilon_{\Lambda, 0}` for Plan B. -/
def lStarB {d : ℕ} (Λ : Finset (Fin d → ℕ)) : ℕ :=
  if 0 ∈ Λ then 2 * Λ.card - 1 else 2 * Λ.card + 1

/-- Integer necessary lower bound `l^*_C(\Lambda) = 2\#\Lambda - 2` for Plan C. -/
def lStarC {d : ℕ} (Λ : Finset (Fin d → ℕ)) : ℤ := 2 * (Λ.card : ℤ) - 2

/-- Truncated natural lower bound `2\#\Lambda - 2` for Plan C. -/
def lStarCNat {d : ℕ} (Λ : Finset (Fin d → ℕ)) : ℕ := 2 * Λ.card - 2

theorem lStarA_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    lStarA Λ = (mirroredFinset Λ).card + if 0 ∈ Λ then 0 else 1 := rfl

theorem lStarB_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    lStarB Λ = if 0 ∈ Λ then 2 * Λ.card - 1 else 2 * Λ.card + 1 := rfl

theorem lStarC_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) : lStarC Λ = 2 * (Λ.card : ℤ) - 2 := rfl

theorem lStarCNat_def {d : ℕ} (Λ : Finset (Fin d → ℕ)) : lStarCNat Λ = 2 * Λ.card - 2 := rfl

/-- Signed integer expression `(lStarB Λ : ℤ) = 2 * #Λ + ε_{Λ,0}`. -/
theorem coe_lStarB {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    (lStarB Λ : ℤ) = 2 * (Λ.card : ℤ) + if 0 ∈ Λ then -1 else 1 := by
  rw [lStarB_def]; split_ifs with h0
  · have := Finset.card_pos.mpr ⟨0, h0⟩; omega
  · push_cast; ring

/-- Finite signed index union `\Lambda \cup -\Lambda \subseteq \mathbb{Z}^d`. -/
def signedUnionFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) : Finset (Fin d → ℤ) :=
  Λ.image natToIntMulti ∪ Λ.image fun k ↦ -natToIntMulti k

/-- Exact cardinality of `\Lambda \cup -\Lambda`. -/
theorem card_signedUnionFinset {d : ℕ} (Λ : Finset (Fin d → ℕ)) :
    (signedUnionFinset Λ).card = if 0 ∈ Λ then 2 * Λ.card - 1 else 2 * Λ.card := by
  classical
  let A := Λ.image natToIntMulti; let B := Λ.image fun k ↦ -natToIntMulti k
  have hA : A.card = Λ.card := Finset.card_image_of_injective Λ injective_natToIntMulti
  have hB : B.card = Λ.card :=
    Finset.card_image_of_injective Λ (neg_injective.comp injective_natToIntMulti)
  have hinter : A ∩ B = if 0 ∈ Λ then {0} else ∅ := by
    ext v; simp only [Finset.mem_inter, Finset.mem_image, A, B]; constructor
    · rintro ⟨⟨k₁, hk₁, rfl⟩, ⟨k₂, _, heq⟩⟩
      have hk₁0 : k₁ = 0 := funext fun j ↦ by
        have hj := congr_fun heq j
        simp only [Pi.neg_apply, natToIntMulti_apply, Pi.zero_apply] at hj ⊢; omega
      subst hk₁0; simp [hk₁]
    · intro hv; split_ifs at hv with h0
      · rw [Finset.mem_singleton] at hv; subst hv; exact ⟨⟨0, h0, by simp⟩, ⟨0, h0, by simp⟩⟩
      · exact (Finset.notMem_empty v hv).elim
  have hcard_union := Finset.card_union_add_card_inter A B
  rw [hA, hB, hinter] at hcard_union; change (A ∪ B).card = _; split_ifs with h0
  · simp [h0] at hcard_union; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
  · simp [h0] at hcard_union; omega

/-- Under Plan A admissibility, `h ↦ ((dotProduct h z : ℤ) : ZMod n)` is injective on
`mirroredFinset Λ`. -/
theorem injOn_dotProduct_zmod_mirroredFinset_of_planA {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    {n : ℕ} {z : Fin d → ℤ} (hA : IsAdmissible .planA (Λ : Set (Fin d → ℕ)) n z) :
    Set.InjOn (fun h : Fin d → ℤ ↦ ((dotProduct h z : ℤ) : ZMod n)) (mirroredFinset Λ) :=
  fun x hx y hy heq ↦ by_contra fun hne ↦ hA.2 x (by simpa using hx) y (by simpa using hy) hne
    ((ZMod.intCast_eq_intCast_iff _ _ n).mp heq)

/-- Under Plan A with `0 ∉ Λ`, `0 : ZMod n` avoids the modular image of `mirroredFinset Λ`. -/
theorem zero_notMem_image_mirroredFinset_of_planA {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    {n : ℕ} {z : Fin d → ℤ} (hA : IsAdmissible .planA (Λ : Set (Fin d → ℕ)) n z) (h0 : 0 ∉ Λ) :
    (0 : ZMod n) ∉
      (mirroredFinset Λ).image (fun h : Fin d → ℤ ↦ ((dotProduct h z : ℤ) : ZMod n)) := by
  rintro hx; rcases Finset.mem_image.mp hx with ⟨h, hh, hz0⟩
  exact hA.plan0_of_planA.2 h (by simpa using hh)
    (by rintro rfl; exact h0 (zero_mem_mirroredFinset_iff.mp hh))
    (Int.modEq_zero_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0))

/-- Any `(n, z)` admissible for Plan A on `Λ` satisfies `lStarA Λ ≤ n`. -/
theorem lStarA_le_of_isAdmissible_planA {d : ℕ} {Λ : Finset (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hA : IsAdmissible .planA (Λ : Set (Fin d → ℕ)) n z) : lStarA Λ ≤ n := by
  classical
  have _ : NeZero n := ⟨Nat.ne_of_gt hA.pos⟩
  let φ : (Fin d → ℤ) → ZMod n := fun h ↦ ((dotProduct h z : ℤ) : ZMod n)
  have himg_card : ((mirroredFinset Λ).image φ).card = (mirroredFinset Λ).card :=
    Finset.card_image_of_injOn (injOn_dotProduct_zmod_mirroredFinset_of_planA hA)
  rw [lStarA_def]; split_ifs with h0
  · simpa [himg_card, ZMod.card] using Finset.card_le_univ ((mirroredFinset Λ).image φ)
  · have hle := Finset.card_le_card (s := (mirroredFinset Λ).image φ)
      (t := (Finset.univ : Finset (ZMod n)).erase 0) fun y hy ↦ Finset.mem_erase.mpr
        ⟨by rintro rfl; exact zero_notMem_image_mirroredFinset_of_planA hA h0 hy,
          Finset.mem_univ y⟩
    rw [himg_card, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card] at hle
    have := hA.pos; omega

/-- Under Plan B admissibility, `h ↦ ((dotProduct h z : ℤ) : ZMod n)` is injective on
`signedUnionFinset Λ`. -/
theorem injOn_dotProduct_zmod_signedUnionFinset_of_planB {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    {n : ℕ} {z : Fin d → ℤ} (hB : IsAdmissible .planB (Λ : Set (Fin d → ℕ)) n z) :
    Set.InjOn (fun h : Fin d → ℤ ↦ ((dotProduct h z : ℤ) : ZMod n)) (signedUnionFinset Λ) := by
  intro x hx y hy heq; by_contra hne
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ n).mp heq
  simp only [Finset.mem_coe, signedUnionFinset, Finset.mem_union, Finset.mem_image] at hx hy
  rcases hx with ⟨k₁, hk₁, rfl⟩ | ⟨k₁, hk₁, rfl⟩ <;> rcases hy with ⟨k₂, hk₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩
  · exact hB.2 k₁ hk₁ k₂ hk₂ 1 (one_mem_signFlips k₁) (by simpa using hne) (by simpa using hmod)
  · exact hB.2 k₂ hk₂ k₁ hk₁ (negSign k₂) (negSign_mem_signFlips k₂)
      (by simpa [applySign_negSign] using Ne.symm hne)
      (by simpa [applySign_negSign] using hmod.symm)
  · exact hB.2 k₁ hk₁ k₂ hk₂ (negSign k₁) (negSign_mem_signFlips k₁)
      (by simpa [applySign_negSign] using hne) (by simpa [applySign_negSign] using hmod)
  · have hmod' : dotProduct (natToIntMulti k₁) z ≡
        dotProduct (natToIntMulti k₂) z [ZMOD (n : ℤ)] := by simpa [neg_dotProduct] using hmod.neg
    have hne' : natToIntMulti k₁ ≠ natToIntMulti k₂ := fun h ↦ hne (congr_arg Neg.neg h)
    exact hB.2 k₁ hk₁ k₂ hk₂ 1 (one_mem_signFlips k₁) (by simpa using hne') (by simpa using hmod')

/-- Under Plan B with `0 ∉ Λ`, `0 : ZMod n` avoids the modular image of `signedUnionFinset Λ`. -/
theorem zero_notMem_image_signedUnionFinset_of_planB {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    {n : ℕ} {z : Fin d → ℤ} (hB : IsAdmissible .planB (Λ : Set (Fin d → ℕ)) n z) (h0 : 0 ∉ Λ) :
    (0 : ZMod n) ∉
      (signedUnionFinset Λ).image (fun h : Fin d → ℤ ↦ ((dotProduct h z : ℤ) : ZMod n)) := by
  rintro hx; rcases Finset.mem_image.mp hx with ⟨v, hv, hz0⟩
  have hmod0 : dotProduct v z ≡ 0 [ZMOD (n : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz0)
  have hne_neg : ∀ k ∈ Λ, applySign (negSign k) k ≠ natToIntMulti k := fun k hk heq ↦ by
    rw [applySign_negSign] at heq
    have hk_zero : k = 0 := funext fun j ↦ by
      have hj := congr_fun heq j
      simp only [Pi.neg_apply, natToIntMulti_apply, Pi.zero_apply] at hj ⊢; omega
    exact h0 (hk_zero ▸ hk)
  simp only [signedUnionFinset, Finset.mem_union, Finset.mem_image] at hv
  rcases hv with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact hB.2 k hk k hk (negSign k) (negSign_mem_signFlips k) (hne_neg k hk)
      (by rw [applySign_negSign, neg_dotProduct]; exact hmod0.neg.trans hmod0.symm)
  · have hmod_pos : dotProduct (natToIntMulti k) z ≡ 0 [ZMOD (n : ℤ)] := by
      simpa [neg_dotProduct] using hmod0.neg
    exact hB.2 k hk k hk (negSign k) (negSign_mem_signFlips k) (hne_neg k hk)
      (by rw [applySign_negSign]; exact hmod0.trans hmod_pos.symm)

/-- Any `(n, z)` admissible for Plan B on `Λ` satisfies `lStarB Λ ≤ n`. -/
theorem lStarB_le_of_isAdmissible_planB {d : ℕ} {Λ : Finset (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hB : IsAdmissible .planB (Λ : Set (Fin d → ℕ)) n z) : lStarB Λ ≤ n := by
  classical
  have _ : NeZero n := ⟨Nat.ne_of_gt hB.pos⟩
  let φ : (Fin d → ℤ) → ZMod n := fun h ↦ ((dotProduct h z : ℤ) : ZMod n)
  have himg_card : ((signedUnionFinset Λ).image φ).card = (signedUnionFinset Λ).card :=
    Finset.card_image_of_injOn (injOn_dotProduct_zmod_signedUnionFinset_of_planB hB)
  rw [lStarB_def]; split_ifs with h0
  · have hle := Finset.card_le_univ ((signedUnionFinset Λ).image φ)
    rw [himg_card, card_signedUnionFinset, ZMod.card] at hle; simpa [h0] using hle
  · have hle := Finset.card_le_card (s := (signedUnionFinset Λ).image φ)
      (t := (Finset.univ : Finset (ZMod n)).erase 0) fun y hy ↦ Finset.mem_erase.mpr
        ⟨by rintro rfl; exact zero_notMem_image_signedUnionFinset_of_planB hB h0 hy,
          Finset.mem_univ y⟩
    rw [himg_card, card_signedUnionFinset, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card] at hle
    simp only [h0, ↓reduceIte] at hle; have := hB.pos; omega

private def foldModNat (n : ℕ) (x : ℤ) : ℕ := min (x % (n : ℤ)).toNat ((-x % (n : ℤ)).toNat)

private theorem foldModNat_le_div_two {n : ℕ} (hn : 0 < n) (x : ℤ) : foldModNat n x ≤ n / 2 := by
  have hn' : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  let u := x % (n : ℤ); let v := -x % (n : ℤ)
  have hu0 := Int.emod_nonneg x (ne_of_gt hn'); have hu1 := Int.emod_lt_of_pos x hn'
  have hv0 := Int.emod_nonneg (-x) (ne_of_gt hn'); have hv1 := Int.emod_lt_of_pos (-x) hn'
  by_cases hu_zero : u = 0
  · have : (x % (n : ℤ)).toNat = 0 := by simp [u, hu_zero]
    simp [foldModNat, this]
  · have hsum_mod : (u + v) % (n : ℤ) = 0 := by
      rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod, add_neg_cancel, Int.zero_emod]
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsum_mod
    have hq1 : q = 1 := by
      have : 0 < u + v := by omega
      have : u + v < 2 * (n : ℤ) := by omega
      nlinarith
    have huv : u + v = (n : ℤ) := by rw [hq, hq1, mul_one]
    change min u.toNat v.toNat ≤ n / 2; omega

/-- Under Plan C admissibility on `Λ`, `Λ.card ≤ n / 2 + 1`. -/
theorem card_le_div_two_add_one_of_isAdmissible_planC {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    {n : ℕ} {z : Fin d → ℤ} (hC : IsAdmissible .planC (Λ : Set (Fin d → ℕ)) n z) :
    Λ.card ≤ n / 2 + 1 := by
  classical
  have hn : 0 < n := hC.pos; have hn' : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  let f : (Fin d → ℕ) → ℕ := fun h ↦ foldModNat n (dotProduct (natToIntMulti h) z)
  have hinj : Set.InjOn f (Λ : Set (Fin d → ℕ)) := fun h hh h' hh' heq ↦ by_contra fun hne ↦ by
    let x := dotProduct (natToIntMulti h) z; let x' := dotProduct (natToIntMulti h') z
    have := Int.emod_nonneg x (ne_of_gt hn'); have := Int.emod_nonneg (-x) (ne_of_gt hn')
    have := Int.emod_nonneg x' (ne_of_gt hn'); have := Int.emod_nonneg (-x') (ne_of_gt hn')
    have hcases : x % (n : ℤ) = x' % (n : ℤ) ∨ -x % (n : ℤ) = x' % (n : ℤ) ∨
        x % (n : ℤ) = -x' % (n : ℤ) ∨ -x % (n : ℤ) = -x' % (n : ℤ) := by
      change min (x % (n : ℤ)).toNat (-x % (n : ℤ)).toNat =
        min (x' % (n : ℤ)).toNat (-x' % (n : ℤ)).toNat at heq; omega
    rcases hcases with h1 | h2 | h3 | h4
    · exact hC.2 h hh h' hh' 1 (one_mem_signFlips h) hne
        (by simpa [applySign_one, x, x', Int.ModEq] using h1)
    · exact hC.2 h hh h' hh' (negSign h) (negSign_mem_signFlips h) hne
        (by simpa [applySign_negSign, neg_dotProduct, x, x', Int.ModEq] using h2)
    · have hm : x ≡ -x' [ZMOD (n : ℤ)] := h3
      exact hC.2 h hh h' hh' (negSign h) (negSign_mem_signFlips h) hne
        (by simpa [applySign_negSign, neg_dotProduct, x, x'] using hm.neg)
    · have hm : -x ≡ -x' [ZMOD (n : ℤ)] := h4
      exact hC.2 h hh h' hh' 1 (one_mem_signFlips h) hne
        (by simpa [applySign_one, x, x'] using hm.neg)
  have hle := Finset.card_le_card (s := Λ.image f) (t := Finset.Iic (n / 2)) fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨h, _, rfl⟩
    exact Finset.mem_Iic.mpr (foldModNat_le_div_two hn _)
  rwa [Finset.card_image_of_injOn hinj, Nat.card_Iic] at hle

/-- Under Plan B admissibility on `Λ`, `Λ.card ≤ n / 2 + 1`. -/
theorem card_le_div_two_add_one_of_isAdmissible_planB {d : ℕ} {Λ : Finset (Fin d → ℕ)}
    {n : ℕ} {z : Fin d → ℤ} (hB : IsAdmissible .planB (Λ : Set (Fin d → ℕ)) n z) :
    Λ.card ≤ n / 2 + 1 := card_le_div_two_add_one_of_isAdmissible_planC hB.planC_of_planB

/-- Any `(n, z)` admissible for Plan C on `Λ` satisfies `lStarC Λ ≤ (n : ℤ)`. -/
theorem lStarC_le_of_isAdmissible_planC {d : ℕ} {Λ : Finset (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hC : IsAdmissible .planC (Λ : Set (Fin d → ℕ)) n z) : lStarC Λ ≤ (n : ℤ) := by
  have := card_le_div_two_add_one_of_isAdmissible_planC hC; rw [lStarC_def]; omega

/-- Any `(n, z)` admissible for Plan C on `Λ` satisfies `lStarCNat Λ ≤ n` in `ℕ`. -/
theorem lStarCNat_le_of_isAdmissible_planC {d : ℕ} {Λ : Finset (Fin d → ℕ)} {n : ℕ}
    {z : Fin d → ℤ} (hC : IsAdmissible .planC (Λ : Set (Fin d → ℕ)) n z) : lStarCNat Λ ≤ n := by
  have := card_le_div_two_add_one_of_isAdmissible_planC hC; rw [lStarCNat_def]; omega

/-- Necessary lower bound `l^*_A(\Lambda) \le n^*_A(\Lambda)` for every finite `Λ`. -/
theorem lStarA_le_nStar {d : ℕ} (Λ : Finset (Fin d → ℕ)) : lStarA Λ ≤ nStar .planA Λ :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar .planA Λ; lStarA_le_of_isAdmissible_planA hz

/-- Necessary lower bound `l^*_B(\Lambda) \le n^*_B(\Lambda)` for every finite `Λ`. -/
theorem lStarB_le_nStar {d : ℕ} (Λ : Finset (Fin d → ℕ)) : lStarB Λ ≤ nStar .planB Λ :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar .planB Λ; lStarB_le_of_isAdmissible_planB hz

/-- Necessary lower bound `l^*_C(\Lambda) \le n^*_C(\Lambda)` in `ℤ` for every finite `Λ`. -/
theorem lStarC_le_nStar {d : ℕ} (Λ : Finset (Fin d → ℕ)) : lStarC Λ ≤ (nStar .planC Λ : ℤ) :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar .planC Λ; lStarC_le_of_isAdmissible_planC hz

/-- Necessary lower bound `2 * Λ.card - 2 ≤ nStar .planC Λ` in `ℕ` for every finite `Λ`. -/
theorem lStarCNat_le_nStar {d : ℕ} (Λ : Finset (Fin d → ℕ)) : lStarCNat Λ ≤ nStar .planC Λ :=
  let ⟨_, hz⟩ := exists_isAdmissible_nStar .planC Λ; lStarCNat_le_of_isAdmissible_planC hz

/-! ### 4. Sharpness, Closed Forms, Mixed-Radix & Padua Generators, and Cross Lower Bound -/

/-- Mirrored block `\mathcal{M}(\mathcal{B}_k) = \{h \in \mathbb{Z}^d \mid -k \le h \le k\}`. -/
theorem mem_mirroredSet_blockSet {d : ℕ} {k : Fin d → ℕ} {h : Fin d → ℤ} :
    h ∈ mirroredSet (blockSet k) ↔ -natToIntMulti k ≤ h ∧ h ≤ natToIntMulti k := by
  rw [mem_mirroredSet, mem_blockSet, Pi.le_def, Pi.le_def, Pi.le_def, ← forall_and]
  exact forall_congr' fun j ↦ by
    rw [intAbsMulti_apply, Pi.neg_apply, natToIntMulti_apply, ← Nat.cast_le (α := ℤ),
      Int.natCast_natAbs, abs_le]

/-- Finite mirrored block decomposition as a product of symmetric integer intervals. -/
theorem mirroredFinset_blockFinset_eq_piFinset {d : ℕ} (k : Fin d → ℕ) :
    mirroredFinset (blockFinset k) =
      Fintype.piFinset fun j : Fin d ↦ Finset.Icc (-(k j : ℤ)) (k j : ℤ) := by
  ext h; rw [mem_mirroredFinset, mem_blockFinset, Pi.le_def, Fintype.mem_piFinset]
  exact forall_congr' fun j ↦ by
    rw [intAbsMulti_apply, Finset.mem_Icc, ← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]

/-- Exact cardinality `\#\mathcal{M}(\mathcal{B}_k) = \prod_{j=1}^d (2k_j + 1)`. -/
theorem card_mirroredFinset_blockFinset {d : ℕ} (k : Fin d → ℕ) :
    (mirroredFinset (blockFinset k)).card = ∏ j : Fin d, (2 * k j + 1) := by
  rw [mirroredFinset_blockFinset_eq_piFinset, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Int.card_Icc]; omega

/-- 2D block cardinality `\#\mathcal{B}_k = (k_1 + 1)(k_2 + 1)`. -/
theorem card_blockFinset_two (k : Fin 2 → ℕ) : (blockFinset k).card = (k 0 + 1) * (k 1 + 1) := by
  rw [card_blockFinset, Fin.prod_univ_two]

/-- 2D mirrored block cardinality `\#\mathcal{M}(\mathcal{B}_k) = (2k_1 + 1)(2k_2 + 1)`. -/
theorem card_mirroredFinset_blockFinset_two (k : Fin 2 → ℕ) :
    (mirroredFinset (blockFinset k)).card = (2 * k 0 + 1) * (2 * k 1 + 1) := by
  rw [card_mirroredFinset_blockFinset, Fin.prod_univ_two]

/-- 2D mirrored cross `\mathcal{M}(\mathcal{C}_k) = \{h \in \mathcal{M}(\mathcal{B}_k) \mid
h_1 h_2 = 0\}`. -/
theorem mem_mirroredSet_crossSet_two {k : Fin 2 → ℕ} {h : Fin 2 → ℤ} :
    h ∈ mirroredSet (crossSet k) ↔ h ∈ mirroredSet (blockSet k) ∧ h 0 * h 1 = 0 := by
  rw [mem_mirroredSet, mem_crossSet_two_iff, mem_mirroredSet, mem_blockSet]
  simp [intAbsMulti_apply, mul_eq_zero]

/-- 2D cross cardinality `\#\mathcal{C}_k = k_1 + k_2 + 1`. -/
theorem card_crossFinset_two (k : Fin 2 → ℕ) : (crossFinset k).card = k 0 + k 1 + 1 := by
  let A : Finset (Fin 2 → ℕ) := (Finset.Iic (k 0)).image (Pi.single 0)
  let B : Finset (Fin 2 → ℕ) := (Finset.Ioc 0 (k 1)).image (Pi.single 1)
  have heq : crossFinset k = A ∪ B := by
    ext h; rw [mem_crossFinset_two_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    refine ⟨fun ⟨hle, hmul⟩ ↦ ?_, ?_⟩
    · rcases eq_or_ne (h 1) 0 with h1 | h1
      · exact Or.inl ⟨h 0, Finset.mem_Iic.mpr (hle 0), by ext i; fin_cases i <;> simp [h1]⟩
      · have h0 : h 0 = 0 := (mul_eq_zero.mp hmul).resolve_right h1
        exact Or.inr ⟨h 1, Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h1, hle 1⟩,
          by ext i; fin_cases i <;> simp [h0]⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨by rw [Pi.le_def, Fin.forall_fin_two]; simpa using Finset.mem_Iic.mp hm, by simp⟩
      · exact ⟨by rw [Pi.le_def, Fin.forall_fin_two]; simpa using (Finset.mem_Ioc.mp hm).2, by simp⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun h hhA hhB ↦ by
    rcases Finset.mem_image.mp hhA with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hhB with ⟨m₁, hm₁, heq'⟩
    have h1 := congr_fun heq' 1
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] at h1
    exact absurd h1 (ne_of_gt (Finset.mem_Ioc.mp hm₁).1)
  have hinj0 : Function.Injective (Pi.single (M := fun _ : Fin 2 ↦ ℕ) 0) :=
    fun _ _ h ↦ by simpa using congr_fun h 0
  have hinj1 : Function.Injective (Pi.single (M := fun _ : Fin 2 ↦ ℕ) 1) :=
    fun _ _ h ↦ by simpa using congr_fun h 1
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj0,
    Finset.card_image_of_injective _ hinj1, Nat.card_Iic, Nat.card_Ioc, Nat.sub_zero]; omega

/-- 2D mirrored cross cardinality `\#\mathcal{M}(\mathcal{C}_k) = 2(k_1 + k_2) + 1`. -/
theorem card_mirroredFinset_crossFinset_two (k : Fin 2 → ℕ) :
    (mirroredFinset (crossFinset k)).card = 2 * (k 0 + k 1) + 1 := by
  let C := (Finset.Icc (-(k 0 : ℤ)) (k 0 : ℤ)).image fun a : ℤ ↦ (![a, 0] : Fin 2 → ℤ)
  let D := ((Finset.Icc (-(k 1 : ℤ)) (k 1 : ℤ)).erase 0).image fun b : ℤ ↦ (![0, b] : Fin 2 → ℤ)
  have hmem : ∀ h : Fin 2 → ℤ, h ∈ mirroredFinset (crossFinset k) ↔
      (-natToIntMulti k ≤ h ∧ h ≤ natToIntMulti k) ∧ h 0 * h 1 = 0 := fun h ↦ by
    rw [← Finset.mem_coe, coe_mirroredFinset, coe_crossFinset, mem_mirroredSet_crossSet_two,
      mem_mirroredSet_blockSet]
  have heq : mirroredFinset (crossFinset k) = C ∪ D := by
    ext h; rw [hmem, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    refine ⟨fun ⟨⟨hlow, hhigh⟩, hmul⟩ ↦ ?_, ?_⟩
    · rcases eq_or_ne (h 1) 0 with hh1 | hh1
      · exact Or.inl ⟨h 0, Finset.mem_Icc.mpr ⟨by simpa using hlow 0, by simpa using hhigh 0⟩,
          by ext i; fin_cases i <;> simp [hh1]⟩
      · have hh0 : h 0 = 0 := (mul_eq_zero.mp hmul).resolve_right hh1
        exact Or.inr ⟨h 1, Finset.mem_erase.mpr ⟨hh1,
          Finset.mem_Icc.mpr ⟨by simpa using hlow 1, by simpa using hhigh 1⟩⟩,
          by ext i; fin_cases i <;> simp [hh0]⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · rcases Finset.mem_Icc.mp ha with ⟨ha_lo, ha_hi⟩
        exact ⟨⟨by rw [Pi.le_def, Fin.forall_fin_two]; simp [ha_lo],
          by rw [Pi.le_def, Fin.forall_fin_two]; simp [ha_hi]⟩, by simp⟩
      · rcases Finset.mem_Icc.mp (Finset.mem_of_mem_erase hb) with ⟨hb_lo, hb_hi⟩
        exact ⟨⟨by rw [Pi.le_def, Fin.forall_fin_two]; simp [hb_lo],
          by rw [Pi.le_def, Fin.forall_fin_two]; simp [hb_hi]⟩, by simp⟩
  have hdisj : Disjoint C D := Finset.disjoint_left.mpr fun h hhC hhD ↦ by
    rcases Finset.mem_image.mp hhC with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hhD with ⟨b, hb, heq'⟩
    exact (Finset.mem_erase.mp hb).1 (by simpa using congr_fun heq' 1)
  have hinjC : Function.Injective (fun a : ℤ ↦ (![a, 0] : Fin 2 → ℤ)) :=
    fun _ _ h ↦ by simpa using congr_fun h 0
  have hinjD : Function.Injective (fun b : ℤ ↦ (![0, b] : Fin 2 → ℤ)) :=
    fun _ _ h ↦ by simpa using congr_fun h 1
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(k 1 : ℤ)) (k 1 : ℤ) := by simp
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinjC,
    Finset.card_image_of_injective _ hinjD, Finset.card_erase_of_mem h0_mem, Int.card_Icc,
    Int.card_Icc]; omega

/-- 2D mirrored isotropic simplex `\mathcal{M}(\mathcal{S}_{\mathbf{1},k}) =
\{h \in \mathbb{Z}^2 \mid |h_1| + |h_2| \le k\}`. -/
theorem mem_mirroredSet_isoSimplexSet_two {k : ℕ} {h : Fin 2 → ℤ} :
    h ∈ mirroredSet (isoSimplexSet (d := 2) k) ↔ (h 0).natAbs + (h 1).natAbs ≤ k := by
  rw [mem_mirroredSet, mem_isoSimplexSet, Fin.sum_univ_two]; rfl

private def simplexShellTwo (m : ℕ) : Finset (Fin 2 → ℕ) :=
  (Finset.Iic m).image fun a : ℕ ↦ ![a, m - a]

private theorem inj_simplexShellTwo_fn (m : ℕ) :
    Function.Injective (fun a : ℕ ↦ (![a, m - a] : Fin 2 → ℕ)) :=
  fun _ _ h ↦ by simpa using congr_fun h 0

private theorem mem_simplexShellTwo {m : ℕ} {h : Fin 2 → ℕ} :
    h ∈ simplexShellTwo m ↔ h 0 + h 1 = m := by
  simp only [simplexShellTwo, Finset.mem_image, Finset.mem_Iic]
  refine ⟨fun ⟨a, ha, heq⟩ ↦ ?_, fun hsum ↦ ⟨h 0, by omega, ?_⟩⟩
  · subst heq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  · ext i; fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; omega

private theorem isoSimplexFinset_two_zero : isoSimplexFinset (d := 2) 0 = {0} := by
  ext h; rw [mem_isoSimplexFinset, Fin.sum_univ_two, Finset.mem_singleton]
  exact ⟨fun hle ↦ by ext i; fin_cases i <;> (simp; omega), fun h0 ↦ by simp [h0]⟩

private theorem isoSimplexFinset_two_succ (k : ℕ) :
    isoSimplexFinset (d := 2) (k + 1) =
      isoSimplexFinset (d := 2) k ∪ simplexShellTwo (k + 1) := by
  ext h; rw [Finset.mem_union, mem_isoSimplexFinset, mem_isoSimplexFinset, Fin.sum_univ_two,
    mem_simplexShellTwo]; omega

private theorem disjoint_isoSimplexFinset_simplexShellTwo (k : ℕ) :
    Disjoint (isoSimplexFinset (d := 2) k) (simplexShellTwo (k + 1)) :=
  Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦ by
    rw [mem_isoSimplexFinset, Fin.sum_univ_two] at hh₁; rw [mem_simplexShellTwo] at hh₂; omega

/-- 2D isotropic simplex cardinality `\#\mathcal{S}_{\mathbf{1},k} = (k + 1)(k + 2) / 2`. -/
theorem card_isoSimplexFinset_two (k : ℕ) :
    (isoSimplexFinset (d := 2) k).card = (k + 1) * (k + 2) / 2 := by
  induction k with
  | zero => rw [isoSimplexFinset_two_zero]; simp
  | succ k ih =>
      rw [isoSimplexFinset_two_succ,
        Finset.card_union_of_disjoint (disjoint_isoSimplexFinset_simplexShellTwo k), ih,
        simplexShellTwo, Finset.card_image_of_injective _ (inj_simplexShellTwo_fn (k + 1)),
        Nat.card_Iic]
      obtain ⟨q, hq⟩ := Nat.even_mul_succ_self (k + 1)
      have h1 : (k + 1) * (k + 2) = 2 * q := by rw [hq]; ring
      have h2 : (k + 1 + 1) * (k + 1 + 2) = 2 * (q + k + 2) := by
        calc (k + 1 + 1) * (k + 1 + 2) = (k + 1) * (k + 2) + 2 * (k + 2) := by ring
          _ = 2 * (q + k + 2) := by rw [h1]; ring
      rw [h1, h2]; omega

private theorem supportCard_fin_two (a b : ℕ) :
    supportCard ![a, b] = (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) := by
  rw [supportCard_def, coordSupport_def, Finset.card_filter, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-- 2D mirrored isotropic simplex cardinality `\#\mathcal{M}(\mathcal{S}_{\mathbf{1},k}) =
2k^2 + 2k + 1`. -/
theorem card_mirroredFinset_isoSimplexFinset_two (k : ℕ) :
    (mirroredFinset (isoSimplexFinset (d := 2) k)).card = 2 * k ^ 2 + 2 * k + 1 := by
  rw [card_mirroredFinset]; induction k with
  | zero => rw [isoSimplexFinset_two_zero]; simp
  | succ k ih =>
      rw [isoSimplexFinset_two_succ,
        Finset.sum_union (disjoint_isoSimplexFinset_simplexShellTwo k), ih]
      have hshell : ∑ x ∈ simplexShellTwo (k + 1), 2 ^ supportCard x = 4 * k + 4 := by
        rw [simplexShellTwo, Finset.sum_image (fun _ _ _ _ h ↦ inj_simplexShellTwo_fn (k + 1) h)]
        have h0 : (0 : ℕ) ∈ Finset.Iic (k + 1) := Finset.mem_Iic.mpr (Nat.zero_le _)
        have hk1 : k + 1 ∈ (Finset.Iic (k + 1)).erase 0 :=
          Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, Finset.mem_Iic.mpr (le_refl _)⟩
        rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hk1]
        have hmid : ∑ x ∈ ((Finset.Iic (k + 1)).erase 0).erase (k + 1),
            2 ^ supportCard (![x, k + 1 - x] : Fin 2 → ℕ) =
            ∑ _x ∈ ((Finset.Iic (k + 1)).erase 0).erase (k + 1), 4 :=
          Finset.sum_congr rfl fun x hx ↦ by
            rcases Finset.mem_erase.mp hx with ⟨hx_hi, hx'⟩
            rcases Finset.mem_erase.mp hx' with ⟨hx_lo, hx_le⟩
            have hsub_ne : k + 1 - x ≠ 0 := by have := Finset.mem_Iic.mp hx_le; omega
            rw [supportCard_fin_two]; simp [hx_lo, hsub_ne]
        have hcard_mid : (((Finset.Iic (k + 1)).erase 0).erase (k + 1)).card = k := by
          rw [Finset.card_erase_of_mem hk1, Finset.card_erase_of_mem h0, Nat.card_Iic]; omega
        rw [supportCard_fin_two, supportCard_fin_two, hmid, Finset.sum_const, hcard_mid,
          smul_eq_mul]; simp; omega
      rw [hshell]; ring

/-- Mixed-radix generating vector `z_i = \prod_{j < i} (2k_j + 1)` for `\mathcal{B}_k`. -/
def blockMixedRadixGen {d : ℕ} (k : Fin d → ℕ) : Fin d → ℤ :=
  fun i ↦ ∏ j ∈ Finset.univ.filter (· < i), (2 * (k j : ℤ) + 1)

theorem blockMixedRadixGen_def {d : ℕ} (k : Fin d → ℕ) :
    blockMixedRadixGen k = fun i ↦ ∏ j ∈ Finset.univ.filter (· < i), (2 * (k j : ℤ) + 1) := rfl

@[simp, grind =]
theorem blockMixedRadixGen_apply {d : ℕ} (k : Fin d → ℕ) (i : Fin d) :
    blockMixedRadixGen k i = ∏ j ∈ Finset.univ.filter (· < i), (2 * (k j : ℤ) + 1) := rfl

/-- In dimension `2`, `blockMixedRadixGen k = ![1, 2 * k 0 + 1]`. -/
theorem blockMixedRadixGen_two (k : Fin 2 → ℕ) :
    blockMixedRadixGen k = ![1, 2 * (k 0 : ℤ) + 1] := by
  ext i; fin_cases i
  · have hemp : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
    rw [Fin.zero_eta, blockMixedRadixGen_apply, hemp]; simp
  · have hsingle : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
    rw [Fin.mk_one, blockMixedRadixGen_apply, hsingle]; simp

private theorem mixedRadix_partial_bounds_and_inj {d : ℕ} (b : Fin d → ℤ)
    (hb : ∀ j : Fin d, 1 ≤ b j) :
    let w : Fin d → ℤ := fun i ↦ ∏ j ∈ Finset.univ.filter (· < i), b j
    ∀ m : ℕ,
      (∀ u : Fin d → ℤ, (∀ j, 0 ≤ u j ∧ u j < b j) →
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), u i * w i ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), u i * w i) <
            ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < m), b j) ∧
      (∀ u u' : Fin d → ℤ,
        (∀ j, 0 ≤ u j ∧ u j < b j) → (∀ j, 0 ≤ u' j ∧ u' j < b j) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), u i * w i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), u' i * w i) →
        ∀ i : Fin d, i.val < m → u i = u' i) := by
  intro w m; induction m with
  | zero =>
      have hemp : Finset.univ.filter (fun i : Fin d ↦ i.val < 0) = ∅ := by ext i; simp
      exact ⟨fun _ _ ↦ by rw [hemp]; simp, fun _ _ _ _ _ i hi ↦ (Nat.not_lt_zero i.val hi).elim⟩
  | succ m ih =>
      rcases ih with ⟨hbound, hinj⟩
      by_cases hm : m < d
      · let i₀ : Fin d := ⟨m, hm⟩
        have hset_eq : Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1) =
            insert i₀ (Finset.univ.filter (fun i : Fin d ↦ i.val < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i₀]; omega
        have hnot_mem : i₀ ∉ Finset.univ.filter (fun i : Fin d ↦ i.val < m) := by simp [i₀]
        have hw_eq : ∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val < m), b j = w i₀ :=
          Finset.prod_congr (by ext j; simp [Fin.lt_def, i₀]) (fun _ _ ↦ rfl)
        have hw_pos : 1 ≤ w i₀ := Finset.prod_induction b (1 ≤ ·)
          (fun _ _ _ _ ↦ by nlinarith) (le_refl 1) (fun j _ ↦ hb j)
        refine ⟨fun u hu ↦ ?_, fun u u' hu hu' hsum_eq i hi ↦ ?_⟩
        · obtain ⟨hs0, hs1⟩ := hbound u hu; rw [hw_eq] at hs1; obtain ⟨hu0, hu1⟩ := hu i₀
          rw [hset_eq, Finset.sum_insert hnot_mem, Finset.prod_insert hnot_mem, hw_eq]
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [hset_eq, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem] at hsum_eq
          obtain ⟨hs0, hs1⟩ := hbound u hu; obtain ⟨hs'0, hs'1⟩ := hbound u' hu'
          rw [hw_eq] at hs1 hs'1
          have hui₀ : u i₀ = u' i₀ := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
          have hprev : (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), u i * w i) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < m), u' i * w i := by
            rw [hui₀] at hsum_eq; linarith
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact hinj u u' hu hu' hprev i hlt
          · have hi_eq : i = i₀ := Fin.ext heq; exact hi_eq ▸ hui₀
      · have hsame : Finset.univ.filter (fun i : Fin d ↦ i.val < m + 1) =
            Finset.univ.filter (fun i : Fin d ↦ i.val < m) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; omega
        rw [hsame]
        exact ⟨hbound, fun u u' hu hu' hsum i _ ↦
          hinj u u' hu hu' hsum i (by have := i.isLt; omega)⟩

/-- `(∏ j, (2 * k j + 1), blockMixedRadixGen k)` is Plan A admissible on `blockSet k`. -/
theorem isAdmissible_planA_blockFinset {d : ℕ} (k : Fin d → ℕ) :
    IsAdmissible .planA (blockSet k) (∏ j : Fin d, (2 * k j + 1)) (blockMixedRadixGen k) := by
  let b : Fin d → ℤ := fun j ↦ 2 * (k j : ℤ) + 1
  have hb : ∀ j : Fin d, 1 ≤ b j := fun j ↦ by dsimp [b]; omega
  have hN_pos : 0 < ∏ j : Fin d, (2 * k j + 1) := Finset.prod_induction _ (0 < ·)
    (fun _ _ ↦ Nat.mul_pos) Nat.one_pos (fun j _ ↦ Nat.succ_pos (2 * k j))
  obtain ⟨hbound, hinj⟩ := mixedRadix_partial_bounds_and_inj b hb d
  have hfilter_univ : Finset.univ.filter (fun i : Fin d ↦ i.val < d) = Finset.univ := by
    ext i; simp
  rw [hfilter_univ] at hbound hinj; refine ⟨hN_pos, fun h hh h' hh' hne hmod ↦ ?_⟩
  rcases mem_mirroredSet_blockSet.mp hh with ⟨hh_lo, hh_hi⟩
  rcases mem_mirroredSet_blockSet.mp hh' with ⟨hh'_lo, hh'_hi⟩
  let u : Fin d → ℤ := h + natToIntMulti k; let u' : Fin d → ℤ := h' + natToIntMulti k
  have hu : ∀ j : Fin d, 0 ≤ u j ∧ u j < b j := fun j ↦ by
    have h1 := hh_lo j; have h2 := hh_hi j
    simp only [Pi.add_apply, Pi.neg_apply, natToIntMulti_apply, u, b] at h1 h2 ⊢; omega
  have hu' : ∀ j : Fin d, 0 ≤ u' j ∧ u' j < b j := fun j ↦ by
    have h1 := hh'_lo j; have h2 := hh'_hi j
    simp only [Pi.add_apply, Pi.neg_apply, natToIntMulti_apply, u', b] at h1 h2 ⊢; omega
  have hbu := hbound u hu; have hbu' := hbound u' hu'
  change 0 ≤ dotProduct u (blockMixedRadixGen k) ∧
    dotProduct u (blockMixedRadixGen k) < ∏ j : Fin d, b j at hbu
  change 0 ≤ dotProduct u' (blockMixedRadixGen k) ∧
    dotProduct u' (blockMixedRadixGen k) < ∏ j : Fin d, b j at hbu'
  have hcast_prod : ((∏ j : Fin d, (2 * k j + 1) : ℕ) : ℤ) = ∏ j : Fin d, b j := by simp [b]
  have hu_mod : dotProduct u (blockMixedRadixGen k) ≡
      dotProduct u' (blockMixedRadixGen k) [ZMOD ((∏ j : Fin d, (2 * k j + 1) : ℕ) : ℤ)] := by
    simp only [u, u', add_dotProduct]; exact hmod.add_right _
  rw [Int.ModEq, hcast_prod, Int.emod_eq_of_lt hbu.1 hbu.2,
    Int.emod_eq_of_lt hbu'.1 hbu'.2] at hu_mod
  exact hne (add_right_cancel (funext fun i ↦ hinj u u' hu hu' hu_mod i i.isLt))

/-- Exact minimal Plan A node count `n^*_A(\mathcal{B}_k) = \prod_{j=1}^d (2k_j + 1)`. -/
theorem nStar_planA_blockFinset {d : ℕ} (k : Fin d → ℕ) :
    nStar .planA (blockFinset k) = ∏ j : Fin d, (2 * k j + 1) := by
  refine le_antisymm ?_ ?_
  · have hadm := isAdmissible_planA_blockFinset k
    rw [← coe_blockFinset] at hadm; exact nStar_le_of_isAdmissible hadm
  · have h0 : (0 : Fin d → ℕ) ∈ blockFinset k := mem_blockFinset.mpr fun _ ↦ Nat.zero_le _
    simpa [lStarA_def, h0, card_mirroredFinset_blockFinset] using lStarA_le_nStar (blockFinset k)

/-- Sharpness `n^*_A(\mathcal{B}_k) = l^*_A(\mathcal{B}_k)` on every block `blockFinset k`. -/
theorem nStar_planA_blockFinset_eq_lStarA {d : ℕ} (k : Fin d → ℕ) :
    nStar .planA (blockFinset k) = lStarA (blockFinset k) := by
  have h0 : (0 : Fin d → ℕ) ∈ blockFinset k := mem_blockFinset.mpr fun _ ↦ Nat.zero_le _
  simp [nStar_planA_blockFinset, lStarA_def, h0, card_mirroredFinset_blockFinset]

/-- 2D specialization `n^*_A(\mathcal{B}_k) = (2k_1 + 1)(2k_2 + 1)`. -/
theorem nStar_planA_blockFinset_two (k : Fin 2 → ℕ) :
    nStar .planA (blockFinset k) = (2 * k 0 + 1) * (2 * k 1 + 1) := by
  rw [nStar_planA_blockFinset, Fin.prod_univ_two]

private theorem eq_zero_of_dvd_of_abs_lt {N x : ℤ} (hN : 0 < N) (hdvd : N ∣ x)
    (hlt : |x| < N) : x = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  by_cases hq : q = 0
  · simp [hq]
  · have := Int.one_le_abs hq; rw [abs_mul, abs_of_pos hN] at hlt; nlinarith

private theorem not_dvd_of_lt_of_lt_two_mul {N x : ℤ} (hdvd : N ∣ x) (hlo : N < x)
    (hhi : x < 2 * N) : False := by
  rcases hdvd with ⟨q, rfl⟩; have : 1 < q := by nlinarith
  have : q < 2 := by nlinarith
  omega

private theorem abs_add_mul_le {a c b : ℤ} (hc : 0 ≤ c) : |a + c * b| ≤ |a| + c * |b| :=
  (abs_add_le a (c * b)).trans (by rw [abs_mul, abs_of_nonneg hc])

private theorem dvd_linComb_of_modEq_two {n : ℕ} {h h' : Fin 2 → ℤ} {z0 z1 : ℤ}
    (hm : dotProduct h ![z0, z1] ≡ dotProduct h' ![z0, z1] [ZMOD (n : ℤ)]) :
    (n : ℤ) ∣ z0 * (h 0 - h' 0) + z1 * (h 1 - h' 1) := by
  have hsub : dotProduct h ![z0, z1] - dotProduct h' ![z0, z1] ≡ 0 [ZMOD (n : ℤ)] := by
    simpa [sub_self] using hm.sub_right (dotProduct h' ![z0, z1])
  rw [Int.modEq_zero_iff_dvd] at hsub
  convert hsub using 1; simp [dotProduct, Fin.sum_univ_two]; ring

private theorem eq_zero_of_linComb_eq_zero {a c b : ℤ} (hc : 0 < c) (hac : |a| < c)
    (heq : a + c * b = 0) : a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    by_contra hbne; have := Int.one_le_abs hbne
    have ha_eq : |a| = c * |b| := by
      have : a = -(c * b) := by linarith
      rw [this, abs_neg, abs_mul, abs_of_pos hc]
    nlinarith [abs_nonneg a]
  exact ⟨by rw [hb0, mul_zero, add_zero] at heq; exact heq, hb0⟩

private theorem abs_sum_le_of_mem_mirrored_isoSimplexTwo {k : ℕ} {h : Fin 2 → ℤ}
    (hh : h ∈ mirroredSet (isoSimplexSet (d := 2) k)) : |h 0| + |h 1| ≤ (k : ℤ) := by
  have hcast : (((h 0).natAbs + (h 1).natAbs : ℕ) : ℤ) ≤ (k : ℤ) :=
    Nat.cast_le.mpr (mem_mirroredSet_isoSimplexSet_two.mp hh)
  simpa [Nat.cast_add, Int.natCast_natAbs] using hcast

/-- `(2k^2 + 2k + 1, (1, 2k + 1))` is Plan A admissible on 2D `\mathcal{S}_{\mathbf{1},k}`. -/
theorem isAdmissible_planA_isoSimplexSet_two (k : ℕ) :
    IsAdmissible .planA (isoSimplexSet (d := 2) k) (2 * k ^ 2 + 2 * k + 1)
      ![1, 2 * (k : ℤ) + 1] := by
  let N : ℕ := 2 * k ^ 2 + 2 * k + 1
  have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  have hN_int : (N : ℤ) = 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) + 1 := by push_cast [N]; ring
  have hN_pos_int : (0 : ℤ) < (N : ℤ) := by positivity
  refine ⟨by positivity, fun h hh h' hh' hne hmod ↦ ?_⟩
  have hh_sum := abs_sum_le_of_mem_mirrored_isoSimplexTwo hh
  have hh'_sum := abs_sum_le_of_mem_mirrored_isoSimplexTwo hh'
  let a : ℤ := h 0 - h' 0; let b : ℤ := h 1 - h' 1
  have hab_sum : |a| + |b| ≤ 2 * (k : ℤ) := by
    linarith [abs_sub (h 0) (h' 0), abs_sub (h 1) (h' 1)]
  have hdvd : (N : ℤ) ∣ a + (2 * (k : ℤ) + 1) * b := by
    have h0 := dvd_linComb_of_modEq_two hmod; simpa only [one_mul, a, b] using h0
  rcases le_or_gt |b| (k : ℤ) with hble | hbgt
  · have hlt : |a + (2 * (k : ℤ) + 1) * b| < (N : ℤ) := by
      have := abs_add_mul_le (a := a) (c := 2 * (k : ℤ) + 1) (b := b) (by omega)
      nlinarith [abs_nonneg a, abs_nonneg b]
    obtain ⟨ha0, hb0⟩ := eq_zero_of_linComb_eq_zero (by omega) (by linarith [abs_nonneg b])
      (eq_zero_of_dvd_of_abs_lt hN_pos_int hdvd hlt)
    exact hne <| funext fun i ↦ by
      fin_cases i <;> simp only [a, b, Fin.zero_eta, Fin.mk_one] at ha0 hb0 ⊢ <;> omega
  · rcases le_or_gt 0 b with hb_pos | hb_neg
    · have hb_ge : (k : ℤ) + 1 ≤ b := by rw [abs_of_nonneg hb_pos] at hbgt; omega
      have h_abs_a : |a| ≤ 2 * (k : ℤ) - b := by rw [abs_of_nonneg hb_pos] at hab_sum; linarith
      exact not_dvd_of_lt_of_lt_two_mul hdvd
        (by nlinarith [neg_le_of_abs_le h_abs_a])
        (by nlinarith [le_of_abs_le h_abs_a, abs_nonneg a])
    · have hb_ge : (k : ℤ) + 1 ≤ -b := by rw [abs_of_neg hb_neg] at hbgt; omega
      have h_abs_a : |-a| ≤ 2 * (k : ℤ) + b := by
        rw [abs_neg]; rw [abs_of_neg hb_neg] at hab_sum; linarith
      exact not_dvd_of_lt_of_lt_two_mul hdvd.neg_right
        (by nlinarith [neg_le_of_abs_le h_abs_a])
        (by nlinarith [le_of_abs_le h_abs_a, abs_nonneg (-a)])

/-- Padua generator `(2k^2 + 2k + 1, (k, k + 1))` is Plan A admissible on 2D simplices. -/
theorem isAdmissible_planA_isoSimplexSet_padua (k : ℕ) :
    IsAdmissible .planA (isoSimplexSet (d := 2) k) (2 * k ^ 2 + 2 * k + 1)
      ![(k : ℤ), (k : ℤ) + 1] := by
  let N : ℕ := 2 * k ^ 2 + 2 * k + 1
  have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  have hN_int : (N : ℤ) = 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) + 1 := by push_cast [N]; ring
  have hN_pos_int : (0 : ℤ) < (N : ℤ) := by positivity
  refine ⟨by positivity, fun h hh h' hh' hne hmod ↦ ?_⟩
  have hh_sum := abs_sum_le_of_mem_mirrored_isoSimplexTwo hh
  have hh'_sum := abs_sum_le_of_mem_mirrored_isoSimplexTwo hh'
  let a : ℤ := h 0 - h' 0; let b : ℤ := h 1 - h' 1
  have hab_sum : |a| + |b| ≤ 2 * (k : ℤ) := by
    linarith [abs_sub (h 0) (h' 0), abs_sub (h 1) (h' 1)]
  have hdvd : (N : ℤ) ∣ (k : ℤ) * a + ((k : ℤ) + 1) * b := dvd_linComb_of_modEq_two hmod
  have hlt : |(k : ℤ) * a + ((k : ℤ) + 1) * b| < (N : ℤ) := by
    have h1 : |(k : ℤ) * a| = (k : ℤ) * |a| := by rw [abs_mul, abs_of_nonneg hk_nn]
    have h2 : |((k : ℤ) + 1) * b| = ((k : ℤ) + 1) * |b| := by
      rw [abs_mul, abs_of_nonneg (by omega)]
    nlinarith [abs_add_le ((k : ℤ) * a) (((k : ℤ) + 1) * b), abs_nonneg a, abs_nonneg b]
  have heq0 := eq_zero_of_dvd_of_abs_lt hN_pos_int hdvd hlt
  let q : ℤ := a + b
  have hb_eq : b = -(k : ℤ) * q := by dsimp [q]; linarith
  have ha_eq : a = ((k : ℤ) + 1) * q := by dsimp [q] at hb_eq ⊢; linarith
  have ha_abs : |a| = ((k : ℤ) + 1) * |q| := by rw [ha_eq, abs_mul, abs_of_nonneg (by omega)]
  have hb_abs : |b| = (k : ℤ) * |q| := by
    have : b = -((k : ℤ) * q) := by linarith
    rw [this, abs_neg, abs_mul, abs_of_nonneg hk_nn]
  have hq0 : q = 0 := by by_contra hqne; have := Int.one_le_abs hqne; nlinarith
  have ha0 : a = 0 := by rw [ha_eq, hq0, mul_zero]
  have hb0 : b = 0 := by rw [hb_eq, hq0, mul_zero]
  exact hne <| funext fun i ↦ by
    fin_cases i <;> simp only [a, b, Fin.zero_eta, Fin.mk_one] at ha0 hb0 ⊢ <;> omega

/-- Exact minimal Plan A node count `n^*_A(\mathcal{S}_{\mathbf{1},k}) = 2k^2 + 2k + 1`. -/
theorem nStar_planA_isoSimplexFinset_two (k : ℕ) :
    nStar .planA (isoSimplexFinset (d := 2) k) = 2 * k ^ 2 + 2 * k + 1 := by
  refine le_antisymm ?_ ?_
  · have hadm := isAdmissible_planA_isoSimplexSet_two k
    rw [← coe_isoSimplexFinset] at hadm; exact nStar_le_of_isAdmissible hadm
  · have h0 : (0 : Fin 2 → ℕ) ∈ isoSimplexFinset (d := 2) k := by simp
    simpa [lStarA_def, h0, card_mirroredFinset_isoSimplexFinset_two] using
      lStarA_le_nStar (isoSimplexFinset (d := 2) k)

/-- Sharpness `n^*_A(\mathcal{S}_{\mathbf{1},k}) = l^*_A(\mathcal{S}_{\mathbf{1},k})` in 2D. -/
theorem nStar_planA_isoSimplexFinset_two_eq_lStarA (k : ℕ) :
    nStar .planA (isoSimplexFinset (d := 2) k) = lStarA (isoSimplexFinset (d := 2) k) := by
  have h0 : (0 : Fin 2 → ℕ) ∈ isoSimplexFinset (d := 2) k := by simp
  simp [nStar_planA_isoSimplexFinset_two, lStarA_def, h0, card_mirroredFinset_isoSimplexFinset_two]

private theorem mem_mirrored_cross_left {k : Fin 2 → ℕ} {a : ℤ} (ha : |a| ≤ (k 0 : ℤ)) :
    (![a, 0] : Fin 2 → ℤ) ∈ mirroredSet (crossSet k) := by
  rw [mem_mirroredSet_crossSet_two, mem_mirroredSet_blockSet]
  exact ⟨⟨by rw [Pi.le_def, Fin.forall_fin_two]; simp [neg_le_of_abs_le ha],
    by rw [Pi.le_def, Fin.forall_fin_two]; simp [le_of_abs_le ha]⟩, by simp⟩

private theorem mem_mirrored_cross_right {k : Fin 2 → ℕ} {b : ℤ} (hb : |b| ≤ (k 1 : ℤ)) :
    (![0, b] : Fin 2 → ℤ) ∈ mirroredSet (crossSet k) := by
  rw [mem_mirroredSet_crossSet_two, mem_mirroredSet_blockSet]
  exact ⟨⟨by rw [Pi.le_def, Fin.forall_fin_two]; simp [neg_le_of_abs_le hb],
    by rw [Pi.le_def, Fin.forall_fin_two]; simp [le_of_abs_le hb]⟩, by simp⟩

/-- No `n ≤ (blockFinset k).card` is Plan A admissible on `crossSet k` when `1 ≤ k 0, k 1`. -/
theorem not_isAdmissible_planA_crossSet_of_le_card_block {k : Fin 2 → ℕ} (hk0 : 1 ≤ k 0)
    (hk1 : 1 ≤ k 1) {n : ℕ} (hn : n ≤ (blockFinset k).card) (z : Fin 2 → ℤ) :
    ¬ IsAdmissible .planA (crossSet k) n z := by
  classical
  intro hadm
  have _ : NeZero n := ⟨Nat.ne_of_gt hadm.pos⟩
  let B := blockFinset k
  let φ : (Fin 2 → ℕ) → ZMod n := fun h ↦ ((dotProduct (natToIntMulti h) z : ℤ) : ZMod n)
  by_cases hinj : Set.InjOn φ (B : Set (Fin 2 → ℕ))
  · have himg_card : (B.image φ).card = B.card := Finset.card_image_of_injOn hinj
    have hn_eq : n = B.card := le_antisymm hn
      (by simpa [himg_card, ZMod.card] using Finset.card_le_univ (B.image φ))
    have hn_prod : n = (k 0 + 1) * (k 1 + 1) := hn_eq.trans (card_blockFinset_two k)
    have hsurj : B.image φ = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simp [himg_card, ZMod.card, hn_eq])
    have hex_res : ∀ r : ZMod n, ∃ h ∈ B, φ h = r := fun r ↦
      Finset.mem_image.mp (hsurj ▸ Finset.mem_univ r)
    obtain ⟨ab, _, hab_eq⟩ := hex_res 1
    obtain ⟨h, hhB, hh_eq⟩ := hex_res ((((k 0 : ℤ) + 1) * z 0 : ℤ) : ZMod n)
    obtain ⟨h', hh'B, hh'_eq⟩ := hex_res ((((k 1 : ℤ) + 1) * z 1 : ℤ) : ZMod n)
    have hab_mod : (ab 0 : ℤ) * z 0 + (ab 1 : ℤ) * z 1 ≡ 1 [ZMOD (n : ℤ)] := by
      have hcast : ((dotProduct (natToIntMulti ab) z : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) := by
        simpa [φ] using hab_eq
      simpa [dotProduct, Fin.sum_univ_two] using (ZMod.intCast_eq_intCast_iff _ _ n).mp hcast
    have hh_mod : (h 1 : ℤ) * z 1 ≡ ((k 0 : ℤ) + 1 - (h 0 : ℤ)) * z 0 [ZMOD (n : ℤ)] := by
      have hm := (ZMod.intCast_eq_intCast_iff _ _ n).mp hh_eq
      simp only [dotProduct, Fin.sum_univ_two, natToIntMulti_apply] at hm
      convert hm.sub_right ((h 0 : ℤ) * z 0) using 1 <;> ring
    have hh'_mod : (h' 0 : ℤ) * z 0 ≡ ((k 1 : ℤ) + 1 - (h' 1 : ℤ)) * z 1 [ZMOD (n : ℤ)] := by
      have hm := (ZMod.intCast_eq_intCast_iff _ _ n).mp hh'_eq
      simp only [dotProduct, Fin.sum_univ_two, natToIntMulti_apply] at hm
      convert hm.sub_right ((h' 1 : ℤ) * z 1) using 1 <;> ring
    have hh0_le : h 0 ≤ k 0 := (mem_blockFinset.mp hhB) 0
    have hh1_le : h 1 ≤ k 1 := (mem_blockFinset.mp hhB) 1
    have hh'0_le : h' 0 ≤ k 0 := (mem_blockFinset.mp hh'B) 0
    have hh'1_le : h' 1 ≤ k 1 := (mem_blockFinset.mp hh'B) 1
    by_cases hh0_pos : 1 ≤ h 0
    · exact hadm.2 ![(k 0 : ℤ) + 1 - (h 0 : ℤ), 0]
        (mem_mirrored_cross_left (by rw [abs_of_nonneg (by omega)]; omega)) ![0, (h 1 : ℤ)]
        (mem_mirrored_cross_right (by rw [abs_of_nonneg (by positivity)]; omega))
        (fun heq ↦ by have h0 := congr_fun heq 0; simp only [Matrix.cons_val_zero] at h0; omega)
        (by simpa [dotProduct, Fin.sum_univ_two] using hh_mod.symm)
    · by_cases hh'1_pos : 1 ≤ h' 1
      · exact hadm.2 ![(h' 0 : ℤ), 0]
          (mem_mirrored_cross_left (by rw [abs_of_nonneg (by positivity)]; omega))
          ![0, (k 1 : ℤ) + 1 - (h' 1 : ℤ)]
          (mem_mirrored_cross_right (by rw [abs_of_nonneg (by omega)]; omega))
          (fun heq ↦ by
            have h1 := congr_fun heq 1
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1; omega)
          (by simpa [dotProduct, Fin.sum_univ_two] using hh'_mod)
      · have hh0_zero : h 0 = 0 := by omega
        have hh'1_zero : h' 1 = 0 := by omega
        rw [hh0_zero, Nat.cast_zero, sub_zero] at hh_mod
        rw [hh'1_zero, Nat.cast_zero, sub_zero] at hh'_mod
        have hn_int : (n : ℤ) = ((k 0 : ℤ) + 1) * ((k 1 : ℤ) + 1) := by exact_mod_cast hn_prod
        rcases Int.modEq_iff_dvd.mp hh_mod with ⟨q₁, hq₁⟩
        rcases Int.modEq_iff_dvd.mp hh'_mod with ⟨q₂, hq₂⟩
        rcases Int.modEq_iff_dvd.mp hab_mod with ⟨q₃, hq₃⟩
        have hdvd_int : (n : ℤ) ∣ (h 1 : ℤ) * (h' 0 : ℤ) :=
          ⟨(h 1 : ℤ) * (h' 0 : ℤ) * q₃ +
              (ab 0 : ℤ) * (z 0 - (h 1 : ℤ) * q₂ - ((k 1 : ℤ) + 1) * q₁) +
              (ab 1 : ℤ) * (z 1 - (h' 0 : ℤ) * q₁ - ((k 0 : ℤ) + 1) * q₂), by
            calc (h 1 : ℤ) * (h' 0 : ℤ)
                = (h 1 : ℤ) * (h' 0 : ℤ) * (1 - ((ab 0 : ℤ) * z 0 + (ab 1 : ℤ) * z 1)) -
                    (ab 0 : ℤ) * (h 1 : ℤ) * (((k 1 : ℤ) + 1) * z 1 - (h' 0 : ℤ) * z 0) -
                    (ab 0 : ℤ) * ((k 1 : ℤ) + 1) * (((k 0 : ℤ) + 1) * z 0 - (h 1 : ℤ) * z 1) -
                    (ab 1 : ℤ) * (h' 0 : ℤ) * (((k 0 : ℤ) + 1) * z 0 - (h 1 : ℤ) * z 1) -
                    (ab 1 : ℤ) * ((k 0 : ℤ) + 1) * (((k 1 : ℤ) + 1) * z 1 - (h' 0 : ℤ) * z 0) +
                    ((ab 0 : ℤ) * z 0 + (ab 1 : ℤ) * z 1) * (((k 0 : ℤ) + 1) * ((k 1 : ℤ) + 1)) :=
                  by ring
              _ = _ := by rw [hq₁, hq₂, hq₃, ← hn_int]; ring⟩
        have hdvd_nat : n ∣ h 1 * h' 0 := Int.ofNat_dvd.mp (by simpa using hdvd_int)
        have hprod_lt : h 1 * h' 0 < n := by have := Nat.mul_le_mul hh1_le hh'0_le; nlinarith
        rcases mul_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd_nat hprod_lt) with hh1_0 | hh'0_0
        · rw [hh1_0, Nat.cast_zero, zero_mul] at hh_mod
          exact hadm.2 ![-1, 0] (mem_mirrored_cross_left (by simp; omega)) ![(k 0 : ℤ), 0]
            (mem_mirrored_cross_left (by simp))
            (fun heq ↦ by have h0 := congr_fun heq 0; simp only [Matrix.cons_val_zero] at h0; omega)
            (by simpa [dotProduct, Fin.sum_univ_two, add_mul] using hh_mod.sub_right (z 0))
        · rw [hh'0_0, Nat.cast_zero, zero_mul] at hh'_mod
          exact hadm.2 ![0, -1] (mem_mirrored_cross_right (by simp; omega)) ![0, (k 1 : ℤ)]
            (mem_mirrored_cross_right (by simp))
            (fun heq ↦ by
              have h1 := congr_fun heq 1
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1; omega)
            (by simpa [dotProduct, Fin.sum_univ_two, add_mul] using hh'_mod.sub_right (z 1))
  · rw [Set.InjOn] at hinj; push Not at hinj
    obtain ⟨h, hhB, h', hh'B, hphi_eq, hne⟩ := hinj
    have hh0_le : h 0 ≤ k 0 := (mem_blockFinset.mp hhB) 0
    have hh1_le : h 1 ≤ k 1 := (mem_blockFinset.mp hhB) 1
    have hh'0_le : h' 0 ≤ k 0 := (mem_blockFinset.mp hh'B) 0
    have hh'1_le : h' 1 ≤ k 1 := (mem_blockFinset.mp hh'B) 1
    have hmod := (ZMod.intCast_eq_intCast_iff _ _ n).mp hphi_eq
    let l' : Fin 2 → ℤ := ![(h' 0 : ℤ) - (h 0 : ℤ), 0]
    let l : Fin 2 → ℤ := ![0, (h 1 : ℤ) - (h' 1 : ℤ)]
    have hne_l : l' ≠ l := fun heq ↦ by
      have h0 := congr_fun heq 0; have h1 := congr_fun heq 1
      simp only [l', l, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact hne (by ext i; fin_cases i <;> (simp; omega))
    have hmod_l : dotProduct l' z ≡ dotProduct l z [ZMOD (n : ℤ)] := by
      simp only [dotProduct, Fin.sum_univ_two, natToIntMulti_apply, l', l,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add] at hmod ⊢
      convert (hmod.symm.sub_right ((h 0 : ℤ) * z 0)).sub_right ((h' 1 : ℤ) * z 1) using 1 <;> ring
    exact hadm.2 l' (mem_mirrored_cross_left (by rw [abs_le]; constructor <;> omega))
      l (mem_mirrored_cross_right (by rw [abs_le]; constructor <;> omega)) hne_l hmod_l

/-- `((k 0 + 1)(k 1 + 1) + 1, (1, k 0 + 1))` is Plan A admissible on `crossSet k` when `k ≥ 1`. -/
theorem isAdmissible_planA_crossSet_two {k : Fin 2 → ℕ} (hk0 : 1 ≤ k 0) (hk1 : 1 ≤ k 1) :
    IsAdmissible .planA (crossSet k) ((k 0 + 1) * (k 1 + 1) + 1) ![1, (k 0 : ℤ) + 1] := by
  let N : ℕ := (k 0 + 1) * (k 1 + 1) + 1
  have hN_int : (N : ℤ) = ((k 0 : ℤ) + 1) * ((k 1 : ℤ) + 1) + 1 := by push_cast [N]; ring
  have hN_pos_int : (0 : ℤ) < (N : ℤ) := by positivity
  have hk0_int : (1 : ℤ) ≤ (k 0 : ℤ) := by exact_mod_cast hk0
  have hk1_int : (1 : ℤ) ≤ (k 1 : ℤ) := by exact_mod_cast hk1
  refine ⟨by positivity, fun h hh h' hh' hne hmod ↦ ?_⟩
  rcases mem_mirroredSet_crossSet_two.mp hh with ⟨hhB, hhmul⟩
  rcases mem_mirroredSet_crossSet_two.mp hh' with ⟨hh'B, hh'mul⟩
  rcases mem_mirroredSet_blockSet.mp hhB with ⟨hh_lo, hh_hi⟩
  rcases mem_mirroredSet_blockSet.mp hh'B with ⟨hh'_lo, hh'_hi⟩
  have hh0_abs : |h 0| ≤ (k 0 : ℤ) := abs_le.mpr ⟨by simpa using hh_lo 0, by simpa using hh_hi 0⟩
  have hh1_abs : |h 1| ≤ (k 1 : ℤ) := abs_le.mpr ⟨by simpa using hh_lo 1, by simpa using hh_hi 1⟩
  have hh'0_abs : |h' 0| ≤ (k 0 : ℤ) :=
    abs_le.mpr ⟨by simpa using hh'_lo 0, by simpa using hh'_hi 0⟩
  have hh'1_abs : |h' 1| ≤ (k 1 : ℤ) :=
    abs_le.mpr ⟨by simpa using hh'_lo 1, by simpa using hh'_hi 1⟩
  let a : ℤ := h 0 - h' 0; let b : ℤ := h 1 - h' 1
  have hmk_eq : a = 0 → b = 0 → False := fun ha0 hb0 ↦ hne <| funext fun i ↦ by
    fin_cases i <;> simp only [a, b, Fin.zero_eta, Fin.mk_one] at ha0 hb0 ⊢ <;> omega
  have hdvd : (N : ℤ) ∣ a + ((k 0 : ℤ) + 1) * b := by
    have h0 := dvd_linComb_of_modEq_two hmod; simpa only [one_mul, a, b] using h0
  have hoff : |a| ≤ (k 0 : ℤ) → |b| ≤ (k 1 : ℤ) → False := fun ha_abs hb_abs ↦ by
    have hlt : |a + ((k 0 : ℤ) + 1) * b| < (N : ℤ) := by
      have := abs_add_mul_le (a := a) (c := (k 0 : ℤ) + 1) (b := b) (by omega)
      nlinarith [abs_nonneg a, abs_nonneg b]
    obtain ⟨ha0, hb0⟩ := eq_zero_of_linComb_eq_zero (by omega) (by omega)
      (eq_zero_of_dvd_of_abs_lt hN_pos_int hdvd hlt)
    exact hmk_eq ha0 hb0
  rcases mul_eq_zero.mp hhmul with hh0 | hh1 <;> rcases mul_eq_zero.mp hh'mul with hh'0 | hh'1
  · have ha0 : a = 0 := by simp [a, hh0, hh'0]
    rw [ha0, zero_add] at hdvd
    have hdvd_b : (N : ℤ) ∣ b := by
      rcases hdvd with ⟨q, hq⟩
      exact ⟨b - ((k 1 : ℤ) + 1) * q, by
        calc b = (N : ℤ) * b - ((k 1 : ℤ) + 1) * (((k 0 : ℤ) + 1) * b) := by rw [hN_int]; ring
          _ = (N : ℤ) * (b - ((k 1 : ℤ) + 1) * q) := by rw [hq]; ring⟩
    exact hmk_eq ha0 (eq_zero_of_dvd_of_abs_lt hN_pos_int hdvd_b
      (by have := abs_sub (h 1) (h' 1); nlinarith))
  · exact hoff (by simpa [a, hh0] using hh'0_abs) (by simpa [b, hh'1] using hh1_abs)
  · exact hoff (by simpa [a, hh'0] using hh0_abs) (by simpa [b, hh1] using hh'1_abs)
  · have hb0 : b = 0 := by simp [b, hh1, hh'1]
    rw [hb0, mul_zero, add_zero] at hdvd
    exact hmk_eq (eq_zero_of_dvd_of_abs_lt hN_pos_int hdvd
      (by have := abs_sub (h 0) (h' 0); nlinarith)) hb0

/-- Exact minimal Plan A node count `n^*_A(\mathcal{C}_k) = (k_1 + 1)(k_2 + 1) + 1` in 2D. -/
theorem nStar_planA_crossFinset_two {k : Fin 2 → ℕ} (hk0 : 1 ≤ k 0) (hk1 : 1 ≤ k 1) :
    nStar .planA (crossFinset k) = (k 0 + 1) * (k 1 + 1) + 1 := by
  rw [nStar_eq_iff]
  refine ⟨⟨![1, (k 0 : ℤ) + 1], ?_⟩, fun m hm z ↦ ?_⟩
  · simpa [coe_crossFinset] using isAdmissible_planA_crossSet_two hk0 hk1
  · have hm_le : m ≤ (blockFinset k).card := by rw [card_blockFinset_two]; omega
    simpa [coe_crossFinset] using not_isAdmissible_planA_crossSet_of_le_card_block hk0 hk1 hm_le z

/-- Exact gap `n^*_A(\mathcal{C}_k) - l^*_A(\mathcal{C}_k) = k_1 k_2 - (k_1 + k_2) + 1` in 2D. -/
theorem nStar_sub_lStarA_crossFinset_two {k : Fin 2 → ℕ} (hk0 : 1 ≤ k 0) (hk1 : 1 ≤ k 1) :
    (nStar .planA (crossFinset k) : ℤ) - (lStarA (crossFinset k) : ℤ) =
      (k 0 : ℤ) * (k 1 : ℤ) - ((k 0 : ℤ) + (k 1 : ℤ)) + 1 := by
  have h0 : (0 : Fin 2 → ℕ) ∈ crossFinset k := mem_crossFinset.mpr (Or.inl rfl)
  simp only [nStar_planA_crossFinset_two hk0 hk1, lStarA_def, h0, ↓reduceIte, add_zero,
    card_mirroredFinset_crossFinset_two]
  push_cast; ring

/-- Factored gap `n^*_A(\mathcal{C}_k) - l^*_A(\mathcal{C}_k) = (k_1 - 1)(k_2 - 1)` in 2D. -/
theorem nStar_sub_lStarA_crossFinset_two_factored {k : Fin 2 → ℕ} (hk0 : 1 ≤ k 0)
    (hk1 : 1 ≤ k 1) :
    (nStar .planA (crossFinset k) : ℤ) - (lStarA (crossFinset k) : ℤ) =
      ((k 0 : ℤ) - 1) * ((k 1 : ℤ) - 1) := by
  rw [nStar_sub_lStarA_crossFinset_two hk0 hk1]; ring

/-- On `k = (1, 1)`, `n^*_A(\mathcal{C}_{(1,1)}) - l^*_A(\mathcal{C}_{(1,1)}) = 0 \ne -1`. -/
theorem nStar_sub_lStarA_crossFinset_one_one_ne :
    (nStar .planA (crossFinset ![1, 1]) : ℤ) - (lStarA (crossFinset ![1, 1]) : ℤ) ≠
      (1 : ℤ) * 1 - (1 + 1) := by
  have h := nStar_sub_lStarA_crossFinset_two (k := ![1, 1]) (by simp) (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one] at h; omega

end Papers.arxiv_2406_10145
