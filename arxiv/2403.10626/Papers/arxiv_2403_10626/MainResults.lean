module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ahmet I. Seven and İbrahim Ünal,
"Congruence invariants of matrix mutation", arXiv:2403.10626 (v2),
https://arxiv.org/abs/2403.10626 (DOI: https://doi.org/10.1016/j.jpaa.2025.107920).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2403.10626/README.md.
-/

public import Papers.arxiv_2403_10626.SkewMutation

import Papers.arxiv_2403_10626.NormalForm
import Papers.arxiv_2403_10626.ParamReductions

/-!
# Modulo-4 Congruence Classification, Determinant Invariants, and Casals' $\delta$-Invariant

This module establishes the main classification and mutation-invariance theorems of Seven and Ünal
(`arXiv:2403.10626v2`) together with explicit worked matrix examples:

1. **Modulo-$4$ congruence classification and canonical reduced normal forms**:
   two even-diagonal symmetric integer matrices are unimodularly congruent modulo $4$ if and only
   if $\dim_{\mathbb{F}_2}(\overline{V}_{000})$ agrees and their associated $\mathbb{F}_2$-quadratic
   forms are isometric (`isMod4Congruent_iff_of_isEvenDiagSymm`), and `IsReducedNormalFormParams`
   singles out a unique normal-form $5$-tuple (`existsUnique_reduced_hasNormalFormMod4`).
2. **Determinants modulo $4$**: rank/radical characterizations of $\det(A) \pmod{4}$, even/odd
   binary dichotomies, and quadratic-form invariance (`det_mod4_eq_of_equivalent_assocQuadForm`).
3. **Mutation companions and Casals' $\delta$-invariant**: companion modulo-$4$ congruence iff
   $m = m'$ (`isMod4Congruent_companion_iff_param_m_eq`), mutation invariance of $\det(A) \pmod{4}$
   and $\delta(B)$, binary-valuedness of $\delta$, and exact characterization of
   $\delta(B) \neq \delta(B')$ (`casalsDelta_ne_iff`).
4. **Worked matrix examples**: $4 \times 4$ companions with $m = 0 \neq 2 = m'$ and $3 \times 3$
   $\mathbb{Z}$-congruent skew-symmetric matrices separated by $\delta(B) = 0 \neq 2 = \delta(B')$.

## Main declarations

- `Papers.«arxiv-2403.10626».isMod4Congruent_iff_of_isEvenDiagSymm`,
  `Papers.«arxiv-2403.10626».hasNormalFormMod4_params_determined`,
  `Papers.«arxiv-2403.10626».IsReducedNormalFormParams`,
  `Papers.«arxiv-2403.10626».existsUnique_reduced_hasNormalFormMod4`
- `Papers.«arxiv-2403.10626».det_mod4_eq_one_or_neg_one_iff_rank`,
  `Papers.«arxiv-2403.10626».det_mod4_eq_two_iff`,
  `Papers.«arxiv-2403.10626».det_mod4_eq_zero_iff`,
  `Papers.«arxiv-2403.10626».det_mod4_eq_of_equivalent_assocQuadForm`
- `Papers.«arxiv-2403.10626».isMod4Congruent_companion_iff_param_m_eq`,
  `Papers.«arxiv-2403.10626».det_mod4_eq_of_isMutationEquivalent`,
  `Papers.«arxiv-2403.10626».casalsDelta_eq_det_mod4_of_isQuasiCartanCompanion`,
  `Papers.«arxiv-2403.10626».IsMutationEquivalent.casalsDelta_eq`,
  `Papers.«arxiv-2403.10626».casalsDelta_ne_iff`
- `Papers.«arxiv-2403.10626».not_isMod4Congruent_fourCycleCompanions`,
  `Papers.«arxiv-2403.10626».not_isMutationEquivalent_path3Skew_weightedPath3Skew`

## Source correspondence

- `th:mod4-unique`: `isMod4Congruent_iff_of_isEvenDiagSymm`, `hasNormalFormMod4_params_determined`,
  `existsUnique_hasNormalFormMod4_of_ker_eq_zero`,
  `existsUnique_hasNormalFormMod4_of_image_ker_eq_univ`, `IsReducedNormalFormParams`,
  `existsUnique_reduced_hasNormalFormMod4`.
- `cor:det`: `rank_mod2Map_eq_iff_finrank_subspaceV0Bar_eq_zero`,
  `det_mod4_eq_one_or_neg_one_iff_rank`, `det_mod4_eq_two_iff_finrank`, `det_mod4_eq_two_iff`,
  `det_mod4_eq_zero_iff`, `det_mod4_eq_zero_of_rank_add_two_le`, `det_mod4_of_mod_four_eq_zero`,
  `det_mod4_binary_of_mod_four_eq_zero`, `det_mod4_of_mod_four_eq_two`,
  `det_mod4_binary_of_mod_four_eq_two`.
- `rem:det`: `rank_mod2Map_le_pred_of_odd`, `det_mod4_of_odd`,
  `det_mod4_eq_of_even_of_finrank_subspaceV0Bar_eq`,
  `det_mod4_eq_of_equivalent_assocQuadForm`.
- `th:mut`: `isMod4Congruent_companion_iff_param_m_eq`,
  `isMod4Congruent_companion_iff_finrank_subspaceV000Bar_eq`,
  `det_mod4_eq_of_isMutationEquivalent`.
- `cor:delta`: `casalsDelta_eq_det_mod4_of_isQuasiCartanCompanion`,
  `IsMutationEquivalent.casalsDelta_eq`, `casalsDelta_binary_of_mod_four_eq_zero`,
  `casalsDelta_binary_of_mod_four_eq_two`, `casalsDelta_binary_of_odd`,
  `casalsDelta_ne_iff`, `IsCongruentInt.casalsDelta_ne_iff`,
  `casalsDelta_ne_iff_ker_mulVecLin`.
- `sec:mut-proof`: `fourCycleSkew`, `fourCycleCompanionZero`, `fourCycleCompanionTwo`,
  `fourCycleNormalizer`, `not_isMod4Congruent_fourCycleCompanions`, `det_mod4_fourCycleCompanions`.
- `sec:delta-ex`: `path3Skew`, `weightedPath3Skew`, `path3CongrMatrix`, `path3Companion`,
  `weightedPath3Companion`, `isCongruentInt_path3Skew_weightedPath3Skew`,
  `ker_mod2Bilin_path3Skew_eq_span`, `ker_mod2Bilin_weightedPath3Skew_eq_span`,
  `casalsDelta_path3Skew_ne_weightedPath3Skew`,
  `det_mod4_of_isQuasiCartanCompanion_path3Skew`,
  `det_mod4_of_isQuasiCartanCompanion_weightedPath3Skew`,
  `not_equivalent_skewQuadForm_path3Skew_weightedPath3Skew`,
  `not_isMutationEquivalent_path3Skew_weightedPath3Skew`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_10626

/-! ### 1. Modulo-4 Congruence Classification and Canonical Reduced Normal Forms -/

section Mod4Classification

/-- Full modulo-`4` unimodular congruence classification for even-diagonal symmetric integer
matrices: `A` and `A'` are congruent modulo `4` if and only if
`finrank (subspaceV000Bar A) = finrank (subspaceV000Bar A')` and their associated
`ZMod 2`-quadratic forms `assocQuadForm A hA` and `assocQuadForm A' hA'` are equivalent. -/
theorem isMod4Congruent_iff_of_isEvenDiagSymm {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A') :
    IsMod4Congruent A A' ↔
      Module.finrank (ZMod 2) (subspaceV000Bar A) =
        Module.finrank (ZMod 2) (subspaceV000Bar A') ∧
        (assocQuadForm A hA).Equivalent (assocQuadForm A' hA') := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  obtain ⟨r', s', t', p', m', hNF'⟩ := exists_hasNormalFormMod4 hA'
  rw [finrank_subspaceV000Bar_of_hasNormalFormMod4 hNF,
    finrank_subspaceV000Bar_of_hasNormalFormMod4 hNF',
    isMod4Congruent_iff_of_hasNormalFormMod4 hA hA' hNF hNF']

/-- Parameter determination across modulo-`4` normal forms: if even-diagonal symmetric `n × n`
integer matrices `A` and `A'` admit normal forms `(r, s, t, p, m)` and `(r', s', t', p', m')` with
equal `subspaceV000Bar` dimensions and equivalent associated `ZMod 2`-quadratic forms, then
`m = m'`, `r + s = r' + s'`, `2 * t + p = 2 * t' + p'`, `p = 0 ↔ p' = 0`,
`(p : ZMod 2) = (p' : ZMod 2)`, and `(r : ZMod 2) = (r' : ZMod 2)` whenever `assocQuadForm A hA`
vanishes on `subspaceV0Bar A`. -/
theorem hasNormalFormMod4_params_determined {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A')
    {r s t p m r' s' t' p' m' : ℕ}
    (hNF : HasNormalFormMod4 A r s t p m) (hNF' : HasNormalFormMod4 A' r' s' t' p' m')
    (hm_dim : Module.finrank (ZMod 2) (subspaceV000Bar A) =
      Module.finrank (ZMod 2) (subspaceV000Bar A'))
    (heq : (assocQuadForm A hA).Equivalent (assocQuadForm A' hA')) :
    m = m' ∧ r + s = r' + s' ∧ 2 * t + p = 2 * t' + p' ∧ (p = 0 ↔ p' = 0) ∧
      (p : ZMod 2) = (p' : ZMod 2) ∧
      ((∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0) → (r : ZMod 2) = (r' : ZMod 2)) := by
  have hm : m = m' := by
    rwa [finrank_subspaceV000Bar_of_hasNormalFormMod4 hNF,
      finrank_subspaceV000Bar_of_hasNormalFormMod4 hNF'] at hm_dim
  rw [QuadraticForm.equivalent_zmod2_iff,
    polarBilin_assocQuadForm A hA, polarBilin_assocQuadForm A' hA',
    ← subspaceV0Bar_eq_ker_mod2Bilin A,
    ← subspaceV0Bar_eq_ker_mod2Bilin A'] at heq
  obtain ⟨hdim0, himg, harf⟩ := heq
  rw [finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF,
    finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF'] at hdim0
  have hsz := hNF.size_eq
  have hsz' := hNF'.size_eq
  have htp : 2 * t + p = 2 * t' + p' := by omega
  have hrs : r + s = r' + s' := by omega
  have hp0 : p = 0 ↔ p' = 0 := by
    rw [← assocQuadForm_image_subspaceV0Bar_eq_singleton_zero_iff hA hNF, himg,
      assocQuadForm_image_subspaceV0Bar_eq_singleton_zero_iff hA' hNF']
  have hp_mod : (p : ZMod 2) = (p' : ZMod 2) := by
    rw [natCast_p_eq_finrank_quotient_of_hasNormalFormMod4 hNF,
      natCast_p_eq_finrank_quotient_of_hasNormalFormMod4 hNF',
      finrank_quotient_subspaceV0Bar_subspaceV000Bar_eq hNF,
      finrank_quotient_subspaceV0Bar_subspaceV000Bar_eq hNF', htp]
  refine ⟨hm, hrs, htp, hp0, hp_mod, fun hker0 ↦ ?_⟩
  have hp_zero : p = 0 := (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF).mp hker0
  have hker0' : ∀ u ∈ subspaceV0Bar A', assocQuadForm A' hA' u = 0 :=
    (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA' hNF').mpr (hp0.mp hp_zero)
  rw [natCast_r_eq_zmod2Arf_of_hasNormalFormMod4 hA hNF hker0,
    natCast_r_eq_zmod2Arf_of_hasNormalFormMod4 hA' hNF' hker0', harf hker0]

/-- When `assocQuadForm A hA` vanishes identically on `subspaceV0Bar A`, there exists a unique
parameter `5`-tuple `(r, s, t, p, m)` with `r = 0 ∨ r = 1` and `HasNormalFormMod4 A r s t p m`
(with `p = 0` forced automatically). -/
theorem existsUnique_hasNormalFormMod4_of_ker_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hker : ∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0) :
    ∃! params : ℕ × ℕ × ℕ × ℕ × ℕ,
      let (r, s, t, p, m) := params
      (r = 0 ∨ r = 1) ∧ HasNormalFormMod4 A r s t p m := by
  obtain ⟨r₀, s₀, t₀, p₀, m₀, hNF₀⟩ := exists_hasNormalFormMod4 hA
  obtain ⟨r, s, hr, _, _, hNF⟩ := exists_hasNormalFormMod4_r_le_one hNF₀
  refine ⟨(r, s, t₀, p₀, m₀), ⟨hr, hNF⟩, ?_⟩
  rintro ⟨r', s', t', p', m'⟩ ⟨hr', hNF'⟩
  have hdet := hasNormalFormMod4_params_determined hA hA hNF hNF' rfl
    ⟨QuadraticMap.IsometryEquiv.refl _⟩
  rcases hdet with ⟨hm, hrs, htp, _, _, hrarf⟩
  have hp₀ : p₀ = 0 := (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF).mp hker
  have hp' : p' = 0 := (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF').mp hker
  have hrmod : r % 2 = r' % 2 := (ZMod.natCast_eq_natCast_iff' r r' 2).mp (hrarf hker)
  have hr_eq : r' = r := by omega
  have hs_eq : s' = s := by omega
  have ht_eq : t' = t₀ := by omega
  subst hr_eq hs_eq ht_eq hp₀ hp' hm
  rfl

/-- When `assocQuadForm A hA` maps `subspaceV0Bar A` surjectively onto `ZMod 2`, there exists a
unique parameter `5`-tuple `(r, s, t, p, m)` with `(p = 1 ∨ p = 2)`, `r = 0`, and
`HasNormalFormMod4 A r s t p m`. -/
theorem existsUnique_hasNormalFormMod4_of_image_ker_eq_univ {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A)
    (himg : assocQuadForm A hA '' (subspaceV0Bar A : Set (Fin n → ZMod 2)) = Set.univ) :
    ∃! params : ℕ × ℕ × ℕ × ℕ × ℕ,
      let (r, s, t, p, m) := params
      (p = 1 ∨ p = 2) ∧ r = 0 ∧ HasNormalFormMod4 A r s t p m := by
  obtain ⟨r₀, s₀, t₀, p₀, m₀, hNF₀⟩ := exists_hasNormalFormMod4 hA
  have hp₀ : 1 ≤ p₀ := (assocQuadForm_image_subspaceV0Bar_eq_univ_iff hA hNF₀).mp himg
  obtain ⟨t, p, hp_le, _, hp_zero, hNF₁⟩ := exists_hasNormalFormMod4_p_le_two hNF₀
  have hp_ne : p ≠ 0 := fun h0 ↦ by have := hp_zero.mpr h0; omega
  have hp12 : p = 1 ∨ p = 2 := by omega
  have hNF := hasNormalFormMod4_zero_r_of_one_le_p hNF₁ (by omega)
  refine ⟨(0, r₀ + s₀, t, p, m₀), ⟨hp12, rfl, hNF⟩, ?_⟩
  rintro ⟨r', s', t', p', m'⟩ ⟨hp12', hr', hNF'⟩
  have hdet := hasNormalFormMod4_params_determined hA hA hNF hNF' rfl
    ⟨QuadraticMap.IsometryEquiv.refl _⟩
  rcases hdet with ⟨hm, hrs, htp, _, _, _⟩
  have hs_eq : s' = r₀ + s₀ := by omega
  have hp_eq : p' = p := by omega
  have ht_eq : t' = t := by omega
  subst hr' hs_eq ht_eq hp_eq hm
  rfl

/-- Canonical reduced multiplicity condition `(p = 0 ∧ (r = 0 ∨ r = 1)) ∨ ((p = 1 ∨ p = 2) ∧ r = 0)`
selecting minimal non-negative normal-form parameters `(r, p)`. -/
def IsReducedNormalFormParams (r p : ℕ) : Prop :=
  (p = 0 ∧ (r = 0 ∨ r = 1)) ∨ ((p = 1 ∨ p = 2) ∧ r = 0)

theorem isReducedNormalFormParams_def (r p : ℕ) :
    IsReducedNormalFormParams r p =
      ((p = 0 ∧ (r = 0 ∨ r = 1)) ∨ ((p = 1 ∨ p = 2) ∧ r = 0)) := rfl

@[simp, grind =]
theorem isReducedNormalFormParams_iff {r p : ℕ} :
    IsReducedNormalFormParams r p ↔
      (p = 0 ∧ (r = 0 ∨ r = 1)) ∨ ((p = 1 ∨ p = 2) ∧ r = 0) := Iff.rfl

/-- Every even-diagonal symmetric `n × n` integer matrix `A` admits a unique modulo-`4` normal form
`5`-tuple `(r, s, t, p, m)` satisfying `IsReducedNormalFormParams r p`. -/
theorem existsUnique_reduced_hasNormalFormMod4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) :
    ∃! params : ℕ × ℕ × ℕ × ℕ × ℕ,
      let (r, s, t, p, m) := params
      IsReducedNormalFormParams r p ∧ HasNormalFormMod4 A r s t p m := by
  have hdic := (assocQuadForm A hA).image_ker_polarBilin_dichotomy
  rw [polarBilin_assocQuadForm A hA, ← subspaceV0Bar_eq_ker_mod2Bilin A] at hdic
  rcases hdic with himg0 | himgU
  · have hker : ∀ u ∈ subspaceV0Bar A, assocQuadForm A hA u = 0 := by
      rw [subspaceV0Bar_eq_ker_mod2Bilin A, ← polarBilin_assocQuadForm A hA] at himg0 ⊢
      exact QuadraticForm.forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton.mpr himg0
    have heqv : ∀ params : ℕ × ℕ × ℕ × ℕ × ℕ,
        (let (r, s, t, p, m) := params;
          IsReducedNormalFormParams r p ∧ HasNormalFormMod4 A r s t p m) ↔
          (let (r, s, t, p, m) := params; (r = 0 ∨ r = 1) ∧ HasNormalFormMod4 A r s t p m) := by
      rintro ⟨r, s, t, p, m⟩
      refine ⟨fun ⟨hred, hNF⟩ ↦ ⟨?_, hNF⟩, fun ⟨hr, hNF⟩ ↦ ⟨?_, hNF⟩⟩
      · have hp0 : p = 0 := (assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF).mp hker
        rcases hred with ⟨_, hr⟩ | ⟨hp12, _⟩
        · exact hr
        · omega
      · exact Or.inl ⟨(assocQuadForm_eq_zero_on_subspaceV0Bar_iff hA hNF).mp hker, hr⟩
    simpa only [heqv] using existsUnique_hasNormalFormMod4_of_ker_eq_zero hA hker
  · have heqv : ∀ params : ℕ × ℕ × ℕ × ℕ × ℕ,
        (let (r, s, t, p, m) := params;
          IsReducedNormalFormParams r p ∧ HasNormalFormMod4 A r s t p m) ↔
          (let (r, s, t, p, m) := params;
            (p = 1 ∨ p = 2) ∧ r = 0 ∧ HasNormalFormMod4 A r s t p m) := by
      rintro ⟨r, s, t, p, m⟩
      refine ⟨fun ⟨hred, hNF⟩ ↦ ?_, fun ⟨hp12, hr0, hNF⟩ ↦ ⟨Or.inr ⟨hp12, hr0⟩, hNF⟩⟩
      have hp1 : 1 ≤ p := (assocQuadForm_image_subspaceV0Bar_eq_univ_iff hA hNF).mp himgU
      rcases hred with ⟨hp0, _⟩ | ⟨hp12, hr0⟩
      · omega
      · exact ⟨hp12, hr0, hNF⟩
    simpa only [heqv] using existsUnique_hasNormalFormMod4_of_image_ker_eq_univ hA himgU

end Mod4Classification

/-! ### 2. Determinant Modulo 4 Characterizations and Invariance -/

section DetMod4

/-- Rank-nullity identity `(mod2Map A).rank + finrank (subspaceV0Bar A) = n` for any `n × n`
integer matrix `A`. -/
theorem rank_mod2Map_add_finrank_subspaceV0Bar {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (mod2Map A).rank + Module.finrank (ZMod 2) (subspaceV0Bar A) = n := by
  let b := Pi.basisFun (ZMod 2) (Fin n)
  have hbil : ∀ u w : Fin n → ZMod 2, mod2Bilin A u w = ((mod2Map A)ᵀ *ᵥ u) ⬝ᵥ w := fun u w ↦ by
    rw [mod2Bilin_apply, dotProduct_mulVec]
    congr 1; ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hker : LinearMap.ker (Matrix.toLin b b (mod2Map A)ᵀ) = subspaceV0Bar A := by
    ext u
    rw [Matrix.toLin_eq_toLin', LinearMap.mem_ker, Matrix.toLin'_apply,
      mem_subspaceV0Bar_iff_mod2Bilin]
    constructor
    · intro hu w; rw [hbil, hu, zero_dotProduct]
    · intro hu; ext i
      have hi := hu (Pi.single i 1)
      rwa [hbil, dotProduct_single_one] at hi
  have hrk := Matrix.rank_eq_finrank_range_toLin (mod2Map A)ᵀ b b
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin b b (mod2Map A)ᵀ)
  rw [← hrk, Matrix.rank_transpose, hker, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hrn
  exact hrn

/-- The modulo-`2` reduction `mod2Map A` has full rank `n` if and only if
`finrank (subspaceV0Bar A) = 0`. -/
theorem rank_mod2Map_eq_iff_finrank_subspaceV0Bar_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} :
    (mod2Map A).rank = n ↔ Module.finrank (ZMod 2) (subspaceV0Bar A) = 0 := by
  have h := rank_mod2Map_add_finrank_subspaceV0Bar A
  omega

private lemma zmod4_neg_one_pow_even {k : ℕ} (hk : k % 2 = 0) : (-1 : ZMod 4) ^ k = 1 := by
  have hk_eq : k = 2 * (k / 2) := by omega
  rw [hk_eq, pow_mul]
  have hsq : (-1 : ZMod 4) ^ 2 = 1 := by decide
  rw [hsq, one_pow]

private lemma zmod4_neg_one_pow_odd {k : ℕ} (hk : k % 2 = 1) : (-1 : ZMod 4) ^ k = -1 := by
  have hk_eq : k = 2 * (k / 2) + 1 := by omega
  rw [hk_eq, pow_succ, zmod4_neg_one_pow_even (by omega), one_mul]

private lemma normalForm_det_val_eq (k p d : ℕ) :
    (p = 0 ∧ d = 0 ∧ k % 2 = 0 →
        (-1 : ZMod 4) ^ k * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ d = 1) ∧
      (p = 0 ∧ d = 0 ∧ k % 2 = 1 →
        (-1 : ZMod 4) ^ k * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ d = -1) ∧
      (p = 1 ∧ d = 0 →
        (-1 : ZMod 4) ^ k * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ d = 2) ∧
      (2 ≤ p ∨ 1 ≤ d →
        (-1 : ZMod 4) ^ k * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ d = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl, hk⟩
    simp [zmod4_neg_one_pow_even hk]
  · rintro ⟨rfl, rfl, hk⟩
    simp [zmod4_neg_one_pow_odd hk]
  · rintro ⟨rfl, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [zmod4_neg_one_pow_even hk]; decide
    · rw [zmod4_neg_one_pow_odd hk]; decide
  · rintro (hp | hd)
    · have hp_eq : p = (p - 2) + 2 := by omega
      have h22 : (2 : ZMod 4) ^ 2 = 0 := by decide
      rw [hp_eq, pow_add, h22, mul_zero, mul_zero, zero_mul]
    · rw [zero_pow (by omega), mul_zero]

private lemma normalForm_det_iff (k p d : ℕ) :
    ((-1 : ZMod 4) ^ k * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ d = 1 ↔
        p = 0 ∧ d = 0 ∧ k % 2 = 0) ∧
      ((-1 : ZMod 4) ^ k * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ d = -1 ↔
        p = 0 ∧ d = 0 ∧ k % 2 = 1) ∧
      ((-1 : ZMod 4) ^ k * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ d = 2 ↔
        p = 1 ∧ d = 0) ∧
      ((-1 : ZMod 4) ^ k * (2 : ZMod 4) ^ p * (0 : ZMod 4) ^ d = 0 ↔
        2 ≤ p ∨ 1 ≤ d) := by
  obtain ⟨h1, hm1, h2, h0⟩ := normalForm_det_val_eq k p d
  have hcases : (p = 0 ∧ d = 0 ∧ k % 2 = 0) ∨ (p = 0 ∧ d = 0 ∧ k % 2 = 1) ∨
      (p = 1 ∧ d = 0) ∨ (2 ≤ p ∨ 1 ≤ d) := by omega
  have hno : ∀ {x y : ZMod 4} {P : Prop}, x ≠ y → ¬P → (x = y ↔ P) :=
    fun hne hP ↦ ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hP⟩
  rcases hcases with c1 | c2 | c3 | c4
  · rw [h1 c1]; exact ⟨⟨fun _ ↦ c1, fun _ ↦ rfl⟩, hno (by decide) (by omega),
      hno (by decide) (by omega), hno (by decide) (by omega)⟩
  · rw [hm1 c2]; exact ⟨hno (by decide) (by omega), ⟨fun _ ↦ c2, fun _ ↦ rfl⟩,
      hno (by decide) (by omega), hno (by decide) (by omega)⟩
  · rw [h2 c3]; exact ⟨hno (by decide) (by omega), hno (by decide) (by omega),
      ⟨fun _ ↦ c3, fun _ ↦ rfl⟩, hno (by decide) (by omega)⟩
  · rw [h0 c4]; exact ⟨hno (by decide) (by omega), hno (by decide) (by omega),
      hno (by decide) (by omega), ⟨fun _ ↦ c4, fun _ ↦ rfl⟩⟩

/-- For an even-diagonal symmetric `n × n` integer matrix `A`, `det A ≡ ±1 (mod 4)` holds if and
only if `(mod2Map A).rank = n`. -/
theorem det_mod4_eq_one_or_neg_one_iff_rank {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) :
    ((A.det : ZMod 4) = 1 ∨ (A.det : ZMod 4) = -1) ↔ (mod2Map A).rank = n := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  have hsz := hNF.size_eq
  obtain ⟨h1, hm1, _, _⟩ := normalForm_det_iff (r + s) p (2 * t + m)
  rw [hNF.det_mod4_eq, h1, hm1, rank_mod2Map_of_hasNormalFormMod4 hNF]
  omega

/-- Dimension characterization of `det A ≡ 2 (mod 4)`: for an even-diagonal symmetric `n × n`
integer matrix `A`, `(A.det : ZMod 4) = 2` holds if and only if
`finrank (subspaceV0Bar A) = 1` and `finrank (subspaceV00Bar A hA) = 0`. -/
theorem det_mod4_eq_two_iff_finrank {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) :
    (A.det : ZMod 4) = 2 ↔
      Module.finrank (ZMod 2) (subspaceV0Bar A) = 1 ∧
        Module.finrank (ZMod 2) (subspaceV00Bar A hA) = 0 := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  obtain ⟨_, _, h2, _⟩ := normalForm_det_iff (r + s) p (2 * t + m)
  rw [hNF.det_mod4_eq, h2, finrank_subspaceV0Bar_of_hasNormalFormMod4 hNF,
    finrank_subspaceV00Bar_of_hasNormalFormMod4 hA hNF]
  by_cases hp : p = 0
  · simp [hp]; omega
  · simp [hp]; omega

/-- Rank and quadratic-image characterization of `det A ≡ 2 (mod 4)`: for an even-diagonal
symmetric `n × n` integer matrix `A`, `(A.det : ZMod 4) = 2` holds if and only if `n` is odd,
`(mod2Map A).rank = n - 1`, and `assocQuadForm A hA` maps `subspaceV0Bar A` onto `ZMod 2`. -/
theorem det_mod4_eq_two_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) :
    (A.det : ZMod 4) = 2 ↔
      Odd n ∧ (mod2Map A).rank = n - 1 ∧
        assocQuadForm A hA '' (subspaceV0Bar A : Set (Fin n → ZMod 2)) = Set.univ := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  have hsz := hNF.size_eq
  obtain ⟨_, _, h2, _⟩ := normalForm_det_iff (r + s) p (2 * t + m)
  rw [hNF.det_mod4_eq, h2, Nat.odd_iff, rank_mod2Map_of_hasNormalFormMod4 hNF,
    assocQuadForm_image_subspaceV0Bar_eq_univ_iff hA hNF]
  omega

/-- Radical-dimension characterization of `det A ≡ 0 (mod 4)`: for an even-diagonal symmetric
`n × n` integer matrix `A`, `(A.det : ZMod 4) = 0` holds if and only if
`1 ≤ finrank (subspaceV00Bar A hA)`. -/
theorem det_mod4_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) :
    (A.det : ZMod 4) = 0 ↔ 1 ≤ Module.finrank (ZMod 2) (subspaceV00Bar A hA) := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  obtain ⟨_, _, _, h0⟩ := normalForm_det_iff (r + s) p (2 * t + m)
  rw [hNF.det_mod4_eq, h0, one_le_finrank_subspaceV00Bar_iff hA hNF]

/-- If `(mod2Map A).rank + 2 ≤ n` for an even-diagonal symmetric `n × n` integer matrix `A`, then
`(A.det : ZMod 4) = 0`. -/
theorem det_mod4_eq_zero_of_rank_add_two_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hrk : (mod2Map A).rank + 2 ≤ n) :
    (A.det : ZMod 4) = 0 := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  have hsz := hNF.size_eq
  rw [rank_mod2Map_of_hasNormalFormMod4 hNF] at hrk
  rw [det_mod4_eq_zero_iff hA, one_le_finrank_subspaceV00Bar_iff hA hNF]
  omega

/-- Modulo-`4` determinant dichotomy when `n % 4 = 0`: `(A.det : ZMod 4) = 1` if and only if
`(mod2Map A).rank = n`, and `(A.det : ZMod 4) = 0` if and only if `(mod2Map A).rank < n`. -/
theorem det_mod4_of_mod_four_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hn : n % 4 = 0) :
    ((A.det : ZMod 4) = 1 ↔ (mod2Map A).rank = n) ∧
      ((A.det : ZMod 4) = 0 ↔ (mod2Map A).rank < n) := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  have hsz := hNF.size_eq
  obtain ⟨h1, _, _, h0⟩ := normalForm_det_iff (r + s) p (2 * t + m)
  rw [hNF.det_mod4_eq, h1, h0, rank_mod2Map_of_hasNormalFormMod4 hNF]
  omega

/-- Binary-valuedness of `det A (mod 4)` when `n % 4 = 0`. -/
theorem det_mod4_binary_of_mod_four_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hn : n % 4 = 0) :
    (A.det : ZMod 4) = 1 ∨ (A.det : ZMod 4) = 0 := by
  have hrn := rank_mod2Map_add_finrank_subspaceV0Bar A
  obtain ⟨h1, h0⟩ := det_mod4_of_mod_four_eq_zero hA hn
  rw [h1, h0]
  omega

/-- Modulo-`4` determinant dichotomy when `n % 4 = 2`: `(A.det : ZMod 4) = -1` if and only if
`(mod2Map A).rank = n`, and `(A.det : ZMod 4) = 0` if and only if `(mod2Map A).rank < n`. -/
theorem det_mod4_of_mod_four_eq_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hn : n % 4 = 2) :
    ((A.det : ZMod 4) = -1 ↔ (mod2Map A).rank = n) ∧
      ((A.det : ZMod 4) = 0 ↔ (mod2Map A).rank < n) := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  have hsz := hNF.size_eq
  obtain ⟨_, hm1, _, h0⟩ := normalForm_det_iff (r + s) p (2 * t + m)
  rw [hNF.det_mod4_eq, hm1, h0, rank_mod2Map_of_hasNormalFormMod4 hNF]
  omega

/-- Binary-valuedness of `det A (mod 4)` when `n % 4 = 2`. -/
theorem det_mod4_binary_of_mod_four_eq_two {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hn : n % 4 = 2) :
    (A.det : ZMod 4) = -1 ∨ (A.det : ZMod 4) = 0 := by
  have hrn := rank_mod2Map_add_finrank_subspaceV0Bar A
  obtain ⟨hm1, h0⟩ := det_mod4_of_mod_four_eq_two hA hn
  rw [hm1, h0]
  omega

/-- In odd dimension `n`, every even-diagonal symmetric `n × n` integer matrix `A` has modulo-`2`
rank at most `n - 1`. -/
theorem rank_mod2Map_le_pred_of_odd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hn : Odd n) :
    (mod2Map A).rank ≤ n - 1 := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  have hsz := hNF.size_eq
  rw [Nat.odd_iff] at hn
  rw [rank_mod2Map_of_hasNormalFormMod4 hNF]
  omega

/-- Binary-valuedness of `det A (mod 4)` in odd dimension `n`: `(A.det : ZMod 4)` takes only the
values `0` or `2`. -/
theorem det_mod4_of_odd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hn : Odd n) :
    (A.det : ZMod 4) = 0 ∨ (A.det : ZMod 4) = 2 := by
  obtain ⟨r, s, t, p, m, hNF⟩ := exists_hasNormalFormMod4 hA
  have hsz := hNF.size_eq
  rw [Nat.odd_iff] at hn
  obtain ⟨_, _, h2, h0⟩ := normalForm_det_iff (r + s) p (2 * t + m)
  rw [hNF.det_mod4_eq, h0, h2]
  omega

/-- In even dimension `n`, `(A.det : ZMod 4)` is determined by `finrank (subspaceV0Bar A)` alone.
-/
theorem det_mod4_eq_of_even_of_finrank_subspaceV0Bar_eq {n : ℕ}
    {A A' : Matrix (Fin n) (Fin n) ℤ} (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A')
    (hn : Even n)
    (hdim : Module.finrank (ZMod 2) (subspaceV0Bar A) =
      Module.finrank (ZMod 2) (subspaceV0Bar A')) :
    (A.det : ZMod 4) = (A'.det : ZMod 4) := by
  have hrn := rank_mod2Map_add_finrank_subspaceV0Bar A
  have hrn' := rank_mod2Map_add_finrank_subspaceV0Bar A'
  have hrk_eq : (mod2Map A).rank = (mod2Map A').rank := by omega
  have hmod4 : n % 4 = 0 ∨ n % 4 = 2 := by
    obtain ⟨k, rfl⟩ := hn
    omega
  rcases hmod4 with hn0 | hn2
  · obtain ⟨h1, h0⟩ := det_mod4_of_mod_four_eq_zero hA hn0
    obtain ⟨h1', h0'⟩ := det_mod4_of_mod_four_eq_zero hA' hn0
    by_cases hrk : (mod2Map A).rank = n
    · rw [h1.mpr hrk, h1'.mpr (hrk_eq ▸ hrk)]
    · have hlt : (mod2Map A).rank < n := by omega
      rw [h0.mpr hlt, h0'.mpr (hrk_eq ▸ hlt)]
  · obtain ⟨hm1, h0⟩ := det_mod4_of_mod_four_eq_two hA hn2
    obtain ⟨hm1', h0'⟩ := det_mod4_of_mod_four_eq_two hA' hn2
    by_cases hrk : (mod2Map A).rank = n
    · rw [hm1.mpr hrk, hm1'.mpr (hrk_eq ▸ hrk)]
    · have hlt : (mod2Map A).rank < n := by omega
      rw [h0.mpr hlt, h0'.mpr (hrk_eq ▸ hlt)]

/-- Quadratic-form invariance of `det A (mod 4)`: if two even-diagonal symmetric `n × n` integer
matrices `A` and `A'` have equivalent associated `ZMod 2`-quadratic forms, then
`(A.det : ZMod 4) = (A'.det : ZMod 4)`. -/
theorem det_mod4_eq_of_equivalent_assocQuadForm {n : ℕ} {A A' : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsEvenDiagSymm A) (hA' : IsEvenDiagSymm A')
    (heq : (assocQuadForm A hA).Equivalent (assocQuadForm A' hA')) :
    (A.det : ZMod 4) = (A'.det : ZMod 4) := by
  obtain ⟨φ⟩ := heq
  have hdim0 : Module.finrank (ZMod 2) (subspaceV0Bar A) =
      Module.finrank (ZMod 2) (subspaceV0Bar A') := by
    rw [subspaceV0Bar_eq_ker_mod2Bilin A, subspaceV0Bar_eq_ker_mod2Bilin A',
      ← polarBilin_assocQuadForm A hA, ← polarBilin_assocQuadForm A' hA']
    exact QuadraticForm.finrank_ker_polarBilin_eq_of_isometryEquiv φ
  have hdim00 : Module.finrank (ZMod 2) (subspaceV00Bar A hA) =
      Module.finrank (ZMod 2) (subspaceV00Bar A' hA') := by
    rw [subspaceV00Bar_eq_radical A hA, subspaceV00Bar_eq_radical A' hA']
    exact QuadraticForm.finrank_radical_eq_of_isometryEquiv φ
  rcases Nat.even_or_odd n with heven | hodd
  · exact det_mod4_eq_of_even_of_finrank_subspaceV0Bar_eq hA hA' heven hdim0
  · have hzero_iff : (A.det : ZMod 4) = 0 ↔ (A'.det : ZMod 4) = 0 := by
      rw [det_mod4_eq_zero_iff hA, det_mod4_eq_zero_iff hA', hdim00]
    rcases det_mod4_of_odd hA hodd with h0 | h2 <;>
      rcases det_mod4_of_odd hA' hodd with h0' | h2'
    · rw [h0, h0']
    · exact absurd (hzero_iff.mp h0) (by rw [h2']; decide)
    · exact absurd (hzero_iff.mpr h0') (by rw [h2]; decide)
    · rw [h2, h2']

end DetMod4

/-! ### 3. Quasi-Cartan Companions Under Mutation and Casals' $\delta$-Invariant -/

section MutationAndCasalsDelta

/-- Quasi-Cartan companions `A` and `A'` of mutation-equivalent skew-symmetric integer matrices `B`
and `B'` admitting modulo-`4` normal forms with parameters `m` and `m'` are congruent modulo `4` if
and only if `m = m'`. -/
theorem isMod4Congruent_companion_iff_param_m_eq {n : ℕ}
    {B B' A A' : Matrix (Fin n) (Fin n) ℤ}
    (hMut : IsMutationEquivalent B B')
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1))
    (hB'A' : TauCeti.IsQuasiCartanCompanion B' A' (fun _ ↦ 1))
    {r s t p m r' s' t' p' m' : ℕ}
    (hNF : HasNormalFormMod4 A r s t p m)
    (hNF' : HasNormalFormMod4 A' r' s' t' p' m') :
    IsMod4Congruent A A' ↔ m = m' := by
  have hA := (isQuasiCartanCompanion_const_one_iff.mp hBA).2.1.isEvenDiagSymm
  have hA' := (isQuasiCartanCompanion_const_one_iff.mp hB'A').2.1.isEvenDiagSymm
  rw [isMod4Congruent_iff_of_hasNormalFormMod4 hA hA' hNF hNF']
  exact and_iff_left (equivalent_assocQuadForm_of_isMutationEquivalent hMut hBA hB'A')

/-- Parameter-free modulo-`4` congruence criterion for quasi-Cartan companions of
mutation-equivalent skew-symmetric integer matrices. -/
theorem isMod4Congruent_companion_iff_finrank_subspaceV000Bar_eq {n : ℕ}
    {B B' A A' : Matrix (Fin n) (Fin n) ℤ}
    (hMut : IsMutationEquivalent B B')
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1))
    (hB'A' : TauCeti.IsQuasiCartanCompanion B' A' (fun _ ↦ 1)) :
    IsMod4Congruent A A' ↔
      Module.finrank (ZMod 2) (subspaceV000Bar A) =
        Module.finrank (ZMod 2) (subspaceV000Bar A') := by
  have hA := (isQuasiCartanCompanion_const_one_iff.mp hBA).2.1.isEvenDiagSymm
  have hA' := (isQuasiCartanCompanion_const_one_iff.mp hB'A').2.1.isEvenDiagSymm
  rw [isMod4Congruent_iff_of_isEvenDiagSymm hA hA']
  exact and_iff_left (equivalent_assocQuadForm_of_isMutationEquivalent hMut hBA hB'A')

/-- Mutation invariance of `det A (mod 4)` across arbitrary quasi-Cartan companions `A` and `A'` of
mutation-equivalent skew-symmetric integer matrices `B` and `B'`. -/
theorem det_mod4_eq_of_isMutationEquivalent {n : ℕ}
    {B B' A A' : Matrix (Fin n) (Fin n) ℤ}
    (hMut : IsMutationEquivalent B B')
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1))
    (hB'A' : TauCeti.IsQuasiCartanCompanion B' A' (fun _ ↦ 1)) :
    (A.det : ZMod 4) = (A'.det : ZMod 4) :=
  det_mod4_eq_of_equivalent_assocQuadForm
    (isQuasiCartanCompanion_const_one_iff.mp hBA).2.1.isEvenDiagSymm
    (isQuasiCartanCompanion_const_one_iff.mp hB'A').2.1.isEvenDiagSymm
    (equivalent_assocQuadForm_of_isMutationEquivalent hMut hBA hB'A')

/-- For any quasi-Cartan companion `A` of a skew-symmetric integer matrix `B`, Casals'
`δ`-invariant `casalsDelta B` equals `(A.det : ZMod 4)`. -/
theorem casalsDelta_eq_det_mod4_of_isQuasiCartanCompanion {n : ℕ}
    {B A : Matrix (Fin n) (Fin n) ℤ}
    (hBA : TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1)) :
    casalsDelta B = (A.det : ZMod 4) := by
  have hB : Bᵀ = -B := (isQuasiCartanCompanion_const_one_iff.mp hBA).1
  rw [casalsDelta_def]
  exact det_mod4_eq_of_isMutationEquivalent (IsMutationEquivalent.refl B)
    (isQuasiCartanCompanion_casalsCompanion hB) hBA

/-- Casals' `δ`-invariant is invariant under matrix mutation of skew-symmetric integer matrices. -/
theorem IsMutationEquivalent.casalsDelta_eq {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (hMut : IsMutationEquivalent B B') :
    casalsDelta B = casalsDelta B' := by
  have hB' : B'ᵀ = -B' := hMut.skew hB
  rw [casalsDelta_def, casalsDelta_def]
  exact det_mod4_eq_of_isMutationEquivalent hMut
    (isQuasiCartanCompanion_casalsCompanion hB)
    (isQuasiCartanCompanion_casalsCompanion hB')

/-- Binary-valuedness of `casalsDelta B` in `{1, 0}` when `n % 4 = 0`. -/
theorem casalsDelta_binary_of_mod_four_eq_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hn : n % 4 = 0) :
    casalsDelta B = 1 ∨ casalsDelta B = 0 := by
  rw [casalsDelta_def]
  exact det_mod4_binary_of_mod_four_eq_zero (isQuasiCartan_casalsCompanion B).isEvenDiagSymm hn

/-- Binary-valuedness of `casalsDelta B` in `{-1, 0}` when `n % 4 = 2`. -/
theorem casalsDelta_binary_of_mod_four_eq_two {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hn : n % 4 = 2) :
    casalsDelta B = -1 ∨ casalsDelta B = 0 := by
  rw [casalsDelta_def]
  exact det_mod4_binary_of_mod_four_eq_two (isQuasiCartan_casalsCompanion B).isEvenDiagSymm hn

/-- Binary-valuedness of `casalsDelta B` in `{0, 2}` when `n` is odd. -/
theorem casalsDelta_binary_of_odd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (hn : Odd n) :
    casalsDelta B = 0 ∨ casalsDelta B = 2 := by
  rw [casalsDelta_def]
  exact det_mod4_of_odd (isQuasiCartan_casalsCompanion B).isEvenDiagSymm hn

private lemma skewQuadForm_image_ker_eq_casalsCompanion {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) :
    skewQuadForm B hB '' (LinearMap.ker (mod2Bilin B) : Set (Fin n → ZMod 2)) =
      assocQuadForm (casalsCompanion B) (isQuasiCartan_casalsCompanion B).isEvenDiagSymm ''
        (subspaceV0Bar (casalsCompanion B) : Set (Fin n → ZMod 2)) := by
  have hBA := isQuasiCartanCompanion_casalsCompanion hB
  have hmod2 : mod2Map (casalsCompanion B) = mod2Map B :=
    mod2Map_eq_of_isQuasiCartanCompanion hBA
  have hker : LinearMap.ker (mod2Bilin B) = subspaceV0Bar (casalsCompanion B) := by
    rw [subspaceV0Bar_eq_ker_mod2Bilin (casalsCompanion B),
      mod2Bilin_def, mod2Bilin_def, hmod2]
  have hq : skewQuadForm B hB =
      assocQuadForm (casalsCompanion B) (isQuasiCartan_casalsCompanion B).isEvenDiagSymm :=
    (assocQuadForm_eq_skewQuadForm hBA).symm
  rw [hq, hker]

/-- Exact characterization of `casalsDelta B ≠ casalsDelta B'` for skew-symmetric `n × n` integer
matrices `B` and `B'` having equal modulo-`2` rank: their `δ`-invariants differ if and only if `n`
is odd, `(mod2Map B).rank = n - 1`, and the images of the modulo-`2` kernels under `skewQuadForm`
differ. -/
theorem casalsDelta_ne_iff {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (hB' : B'ᵀ = -B') (hrank : (mod2Map B).rank = (mod2Map B').rank) :
    casalsDelta B ≠ casalsDelta B' ↔
      Odd n ∧ (mod2Map B).rank = n - 1 ∧
        skewQuadForm B hB '' (LinearMap.ker (mod2Bilin B) : Set (Fin n → ZMod 2)) ≠
          skewQuadForm B' hB' '' (LinearMap.ker (mod2Bilin B') : Set (Fin n → ZMod 2)) := by
  rw [casalsDelta_def, casalsDelta_def, skewQuadForm_image_ker_eq_casalsCompanion hB,
    skewQuadForm_image_ker_eq_casalsCompanion hB']
  set A := casalsCompanion B
  set A' := casalsCompanion B'
  have hA : IsEvenDiagSymm A := (isQuasiCartan_casalsCompanion B).isEvenDiagSymm
  have hA' : IsEvenDiagSymm A' := (isQuasiCartan_casalsCompanion B').isEvenDiagSymm
  have hrkA : (mod2Map A).rank = (mod2Map B).rank := by
    rw [mod2Map_eq_of_isQuasiCartanCompanion (isQuasiCartanCompanion_casalsCompanion hB)]
  have hrkA' : (mod2Map A').rank = (mod2Map B').rank := by
    rw [mod2Map_eq_of_isQuasiCartanCompanion (isQuasiCartanCompanion_casalsCompanion hB')]
  have hrk_eq : (mod2Map A).rank = (mod2Map A').rank := by omega
  rw [← hrkA]
  constructor
  · intro hne
    have hodd : Odd n := by
      rcases Nat.even_or_odd n with heven | hodd
      · exfalso
        have hrn := rank_mod2Map_add_finrank_subspaceV0Bar A
        have hrn' := rank_mod2Map_add_finrank_subspaceV0Bar A'
        have hdim_eq : Module.finrank (ZMod 2) (subspaceV0Bar A) =
            Module.finrank (ZMod 2) (subspaceV0Bar A') := by omega
        exact hne (det_mod4_eq_of_even_of_finrank_subspaceV0Bar_eq hA hA' heven hdim_eq)
      · exact hodd
    rcases det_mod4_of_odd hA hodd with h0 | h2 <;>
      rcases det_mod4_of_odd hA' hodd with h0' | h2'
    · exact absurd (h0.trans h0'.symm) hne
    · obtain ⟨_, hrk1', himg'⟩ := (det_mod4_eq_two_iff hA').mp h2'
      have hrk1 : (mod2Map A).rank = n - 1 := hrk_eq.trans hrk1'
      refine ⟨hodd, hrk1, fun himg_eq ↦ ?_⟩
      have hdet2 : (A.det : ZMod 4) = 2 :=
        (det_mod4_eq_two_iff hA).mpr ⟨hodd, hrk1, himg_eq.trans himg'⟩
      exact absurd (h0.symm.trans hdet2) (by decide)
    · obtain ⟨_, hrk1, himg⟩ := (det_mod4_eq_two_iff hA).mp h2
      refine ⟨hodd, hrk1, fun himg_eq ↦ ?_⟩
      have hdet2' : (A'.det : ZMod 4) = 2 :=
        (det_mod4_eq_two_iff hA').mpr ⟨hodd, hrk_eq.symm.trans hrk1, himg_eq.symm.trans himg⟩
      exact absurd (h0'.symm.trans hdet2') (by decide)
    · exact absurd (h2.trans h2'.symm) hne
  · rintro ⟨hodd, hrk1, himg_ne⟩
    have hdic := (assocQuadForm A hA).image_ker_polarBilin_dichotomy
    rw [polarBilin_assocQuadForm A hA, ← subspaceV0Bar_eq_ker_mod2Bilin A] at hdic
    have hdic' := (assocQuadForm A' hA').image_ker_polarBilin_dichotomy
    rw [polarBilin_assocQuadForm A' hA', ← subspaceV0Bar_eq_ker_mod2Bilin A'] at hdic'
    have h0_ne_univ : ({0} : Set (ZMod 2)) ≠ Set.univ := fun h ↦
      one_ne_zero (Set.mem_singleton_iff.mp (by rw [h]; trivial))
    rcases hdic with hs | hu <;> rcases hdic' with hs' | hu'
    · exact absurd (hs.trans hs'.symm) himg_ne
    · have hdet2' : (A'.det : ZMod 4) = 2 :=
        (det_mod4_eq_two_iff hA').mpr ⟨hodd, hrk_eq.symm.trans hrk1, hu'⟩
      have hdet_ne2 : (A.det : ZMod 4) ≠ 2 := fun h2 ↦
        h0_ne_univ (hs.symm.trans ((det_mod4_eq_two_iff hA).mp h2).2.2)
      exact fun heq ↦ hdet_ne2 (heq.trans hdet2')
    · have hdet2 : (A.det : ZMod 4) = 2 :=
        (det_mod4_eq_two_iff hA).mpr ⟨hodd, hrk1, hu⟩
      have hdet_ne2' : (A'.det : ZMod 4) ≠ 2 := fun h2' ↦
        h0_ne_univ (hs'.symm.trans ((det_mod4_eq_two_iff hA').mp h2').2.2)
      exact fun heq ↦ hdet_ne2' (heq.symm.trans hdet2)
    · exact absurd (hu.trans hu'.symm) himg_ne

/-- Specialization of `casalsDelta_ne_iff` to skew-symmetric `n × n` integer matrices that are
unimodularly congruent over `ℤ`. -/
theorem IsCongruentInt.casalsDelta_ne_iff {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (hB' : B'ᵀ = -B') (hcong : IsCongruentInt B B') :
    casalsDelta B ≠ casalsDelta B' ↔
      Odd n ∧ (mod2Map B).rank = n - 1 ∧
        skewQuadForm B hB '' (LinearMap.ker (mod2Bilin B) : Set (Fin n → ZMod 2)) ≠
          skewQuadForm B' hB' '' (LinearMap.ker (mod2Bilin B') : Set (Fin n → ZMod 2)) :=
  Papers.arxiv_2403_10626.casalsDelta_ne_iff hB hB' hcong.rank_mod2Map_eq

/-- Matrix-nullspace formulation of `casalsDelta_ne_iff` using
`LinearMap.ker (mod2Map B).mulVecLin`. -/
theorem casalsDelta_ne_iff_ker_mulVecLin {n : ℕ} {B B' : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (hB' : B'ᵀ = -B') (hrank : (mod2Map B).rank = (mod2Map B').rank) :
    casalsDelta B ≠ casalsDelta B' ↔
      Odd n ∧ (mod2Map B).rank = n - 1 ∧
        skewQuadForm B hB '' (LinearMap.ker (mod2Map B).mulVecLin : Set (Fin n → ZMod 2)) ≠
          skewQuadForm B' hB' ''
            (LinearMap.ker (mod2Map B').mulVecLin : Set (Fin n → ZMod 2)) := by
  rw [← ker_mod2Bilin_eq_ker_mulVecLin hB, ← ker_mod2Bilin_eq_ker_mulVecLin hB']
  exact casalsDelta_ne_iff hB hB' hrank

end MutationAndCasalsDelta

/-! ### 4. Worked Matrix Examples -/

section WorkedExamples

/-- Oriented `4`-cycle skew-symmetric `4 × 4` integer matrix witnessing two quasi-Cartan companions
with distinct normal-form parameters `m = 0` and `m = 2`. -/
def fourCycleSkew : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, 0, -1], ![-1, 0, 1, 0], ![0, -1, 0, 1], ![1, 0, -1, 0]]

theorem fourCycleSkew_def :
    fourCycleSkew =
      Matrix.of ![![0, 1, 0, -1], ![-1, 0, 1, 0], ![0, -1, 0, 1], ![1, 0, -1, 0]] := rfl

/-- Quasi-Cartan companion of `fourCycleSkew` having modulo-`4` normal-form parameter `m = 0`. -/
def fourCycleCompanionZero : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![2, 1, 0, 1], ![1, 2, 1, 0], ![0, 1, 2, -1], ![1, 0, -1, 2]]

theorem fourCycleCompanionZero_def :
    fourCycleCompanionZero =
      Matrix.of ![![2, 1, 0, 1], ![1, 2, 1, 0], ![0, 1, 2, -1], ![1, 0, -1, 2]] := rfl

/-- Quasi-Cartan companion of `fourCycleSkew` having modulo-`4` normal-form parameter `m = 2`. -/
def fourCycleCompanionTwo : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![2, 1, 0, 1], ![1, 2, 1, 0], ![0, 1, 2, 1], ![1, 0, 1, 2]]

theorem fourCycleCompanionTwo_def :
    fourCycleCompanionTwo =
      Matrix.of ![![2, 1, 0, 1], ![1, 2, 1, 0], ![0, 1, 2, 1], ![1, 0, 1, 2]] := rfl

/-- Unimodular `4 × 4` integer matrix putting both `fourCycleCompanionZero` and
`fourCycleCompanionTwo` into modulo-`4` normal form. -/
def fourCycleNormalizer : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![1, 0, -1, 2], ![0, 1, 2, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]]

theorem fourCycleNormalizer_def :
    fourCycleNormalizer =
      Matrix.of ![![1, 0, -1, 2], ![0, 1, 2, -1], ![0, 0, 1, 0], ![0, 0, 0, 1]] := rfl

private lemma isQuasiCartanCompanion_of_check {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (hAsym : A.IsSymm) (hAdiag : ∀ i : Fin n, A i i = 2)
    (habs : ∀ i j : Fin n, i ≠ j → |A i j| = |B i j|) :
    TauCeti.IsQuasiCartanCompanion B A (fun _ ↦ 1) :=
  isQuasiCartanCompanion_const_one_iff.mpr ⟨hB, ⟨hAsym, hAdiag⟩, habs⟩

/-- `fourCycleCompanionZero` is a quasi-Cartan companion of `fourCycleSkew`. -/
theorem isQuasiCartanCompanion_fourCycleCompanionZero :
    TauCeti.IsQuasiCartanCompanion fourCycleSkew fourCycleCompanionZero (fun _ ↦ 1) :=
  isQuasiCartanCompanion_of_check
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

/-- `fourCycleCompanionTwo` is a quasi-Cartan companion of `fourCycleSkew`. -/
theorem isQuasiCartanCompanion_fourCycleCompanionTwo :
    TauCeti.IsQuasiCartanCompanion fourCycleSkew fourCycleCompanionTwo (fun _ ↦ 1) :=
  isQuasiCartanCompanion_of_check
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

/-- `fourCycleNormalizer` has integer determinant `1`. -/
theorem det_fourCycleNormalizer : fourCycleNormalizer.det = 1 := by decide

/-- Modulo-`4` reduction of `fourCycleNormalizerᵀ * fourCycleCompanionZero * fourCycleNormalizer`
equals `mod4NormalForm 1 0 1 0 0` (`m = 0`). -/
theorem mod4Map_congr_fourCycleCompanionZero :
    mod4Map (fourCycleNormalizerᵀ * fourCycleCompanionZero * fourCycleNormalizer) =
      mod4NormalForm 1 0 1 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Modulo-`4` reduction of `fourCycleNormalizerᵀ * fourCycleCompanionTwo * fourCycleNormalizer`
equals `mod4NormalForm 1 0 0 0 2` (`m = 2`). -/
theorem mod4Map_congr_fourCycleCompanionTwo :
    mod4Map (fourCycleNormalizerᵀ * fourCycleCompanionTwo * fourCycleNormalizer) =
      mod4NormalForm 1 0 0 0 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `fourCycleCompanionZero` admits modulo-`4` normal form `(1, 0, 1, 0, 0)`. -/
theorem hasNormalFormMod4_fourCycleCompanionZero :
    HasNormalFormMod4 fourCycleCompanionZero 1 0 1 0 0 :=
  ⟨fourCycleNormalizer, Or.inl det_fourCycleNormalizer, rfl, mod4Map_congr_fourCycleCompanionZero⟩

/-- `fourCycleCompanionTwo` admits modulo-`4` normal form `(1, 0, 0, 0, 2)`. -/
theorem hasNormalFormMod4_fourCycleCompanionTwo :
    HasNormalFormMod4 fourCycleCompanionTwo 1 0 0 0 2 :=
  ⟨fourCycleNormalizer, Or.inl det_fourCycleNormalizer, rfl, mod4Map_congr_fourCycleCompanionTwo⟩

/-- `fourCycleCompanionZero` and `fourCycleCompanionTwo` are quasi-Cartan companions of the same
skew-symmetric matrix `fourCycleSkew` that are not unimodularly congruent modulo `4`. -/
theorem not_isMod4Congruent_fourCycleCompanions :
    ¬ IsMod4Congruent fourCycleCompanionZero fourCycleCompanionTwo := by
  rw [isMod4Congruent_companion_iff_param_m_eq (IsMutationEquivalent.refl fourCycleSkew)
    isQuasiCartanCompanion_fourCycleCompanionZero isQuasiCartanCompanion_fourCycleCompanionTwo
    hasNormalFormMod4_fourCycleCompanionZero hasNormalFormMod4_fourCycleCompanionTwo]
  decide

/-- Both `fourCycleCompanionZero` and `fourCycleCompanionTwo` have determinant `0` modulo `4`. -/
theorem det_mod4_fourCycleCompanions :
    (fourCycleCompanionZero.det : ZMod 4) = 0 ∧ (fourCycleCompanionTwo.det : ZMod 4) = 0 := by
  rw [hasNormalFormMod4_fourCycleCompanionZero.det_mod4_eq,
    hasNormalFormMod4_fourCycleCompanionTwo.det_mod4_eq]
  decide

/-- Unweighted `A₃`-path `3 × 3` skew-symmetric integer matrix witnessing non-invariance of
`casalsDelta` under unimodular `ℤ`-congruence. -/
def path3Skew : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]]

theorem path3Skew_def :
    path3Skew = Matrix.of ![![0, 1, 0], ![-1, 0, 1], ![0, -1, 0]] := rfl

/-- Edge-weighted `(2, 1)`-path `3 × 3` skew-symmetric integer matrix, unimodularly congruent over
`ℤ` to `path3Skew` with distinct `casalsDelta`. -/
def weightedPath3Skew : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 2, 0], ![-2, 0, 1], ![0, -1, 0]]

theorem weightedPath3Skew_def :
    weightedPath3Skew = Matrix.of ![![0, 2, 0], ![-2, 0, 1], ![0, -1, 0]] := rfl

/-- Unimodular `3 × 3` integer matrix realizing
`path3CongrMatrixᵀ * path3Skew * path3CongrMatrix = weightedPath3Skew`. -/
def path3CongrMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1]]

theorem path3CongrMatrix_def :
    path3CongrMatrix = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1]] := rfl

/-- Positive off-diagonal quasi-Cartan companion of `path3Skew`. -/
def path3Companion : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]]

theorem path3Companion_def :
    path3Companion = Matrix.of ![![2, 1, 0], ![1, 2, 1], ![0, 1, 2]] := rfl

/-- Positive off-diagonal quasi-Cartan companion of `weightedPath3Skew`. -/
def weightedPath3Companion : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![2, 2, 0], ![2, 2, 1], ![0, 1, 2]]

theorem weightedPath3Companion_def :
    weightedPath3Companion = Matrix.of ![![2, 2, 0], ![2, 2, 1], ![0, 1, 2]] := rfl

/-- Skew-symmetry of `path3Skew`. -/
theorem transpose_path3Skew : path3Skewᵀ = -path3Skew := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Skew-symmetry of `weightedPath3Skew`. -/
theorem transpose_weightedPath3Skew : weightedPath3Skewᵀ = -weightedPath3Skew := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `path3CongrMatrix` has integer determinant `1`. -/
theorem det_path3CongrMatrix : path3CongrMatrix.det = 1 := by decide

/-- Exact congruence identity
`path3CongrMatrixᵀ * path3Skew * path3CongrMatrix = weightedPath3Skew`. -/
theorem congr_path3CongrMatrix_eq_weightedPath3Skew :
    path3CongrMatrixᵀ * path3Skew * path3CongrMatrix = weightedPath3Skew := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `path3Skew` and `weightedPath3Skew` are unimodularly congruent over `ℤ`. -/
theorem isCongruentInt_path3Skew_weightedPath3Skew :
    IsCongruentInt path3Skew weightedPath3Skew :=
  ⟨path3CongrMatrix, Or.inl det_path3CongrMatrix, congr_path3CongrMatrix_eq_weightedPath3Skew⟩

/-- `path3Companion` is a quasi-Cartan companion of `path3Skew`. -/
theorem isQuasiCartanCompanion_path3Companion :
    TauCeti.IsQuasiCartanCompanion path3Skew path3Companion (fun _ ↦ 1) :=
  isQuasiCartanCompanion_of_check transpose_path3Skew
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

/-- `weightedPath3Companion` is a quasi-Cartan companion of `weightedPath3Skew`. -/
theorem isQuasiCartanCompanion_weightedPath3Companion :
    TauCeti.IsQuasiCartanCompanion weightedPath3Skew weightedPath3Companion (fun _ ↦ 1) :=
  isQuasiCartanCompanion_of_check transpose_weightedPath3Skew
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (fun i ↦ by fin_cases i <;> decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

/-- The modulo-`2` kernel `LinearMap.ker (mod2Bilin path3Skew)` is spanned over `ZMod 2` by
`![1, 0, 1]`. -/
theorem ker_mod2Bilin_path3Skew_eq_span :
    LinearMap.ker (mod2Bilin path3Skew) = Submodule.span (ZMod 2) {![1, 0, 1]} := by
  have hmem : ∀ u : Fin 3 → ZMod 2,
      (∀ w : Fin 3 → ZMod 2, u ⬝ᵥ mod2Map path3Skew *ᵥ w = 0) ↔
        u = 0 ∨ u = ![1, 0, 1] := by decide
  ext u
  rw [LinearMap.mem_ker, LinearMap.ext_iff, Submodule.mem_span_singleton]
  simp only [LinearMap.zero_apply, mod2Bilin_apply]
  rw [hmem]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, by simp [h0]⟩) (fun h1 ↦ ⟨1, by simp [h1]⟩),
    fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a; exacts [Or.inl (zero_smul _ _), Or.inr (one_smul _ _)]⟩

/-- The modulo-`2` kernel `LinearMap.ker (mod2Bilin weightedPath3Skew)` is spanned over `ZMod 2` by
`![1, 0, 0]`. -/
theorem ker_mod2Bilin_weightedPath3Skew_eq_span :
    LinearMap.ker (mod2Bilin weightedPath3Skew) = Submodule.span (ZMod 2) {![1, 0, 0]} := by
  have hmem : ∀ u : Fin 3 → ZMod 2,
      (∀ w : Fin 3 → ZMod 2, u ⬝ᵥ mod2Map weightedPath3Skew *ᵥ w = 0) ↔
        u = 0 ∨ u = ![1, 0, 0] := by decide
  ext u
  rw [LinearMap.mem_ker, LinearMap.ext_iff, Submodule.mem_span_singleton]
  simp only [LinearMap.zero_apply, mod2Bilin_apply]
  rw [hmem]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, by simp [h0]⟩) (fun h1 ↦ ⟨1, by simp [h1]⟩),
    fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a; exacts [Or.inl (zero_smul _ _), Or.inr (one_smul _ _)]⟩

/-- The modulo-`2` reduction of `path3Skew` has rank `2`. -/
theorem rank_mod2Map_path3Skew : (mod2Map path3Skew).rank = 2 := by
  have hrn := rank_mod2Map_add_finrank_subspaceV0Bar path3Companion
  have hmod2 := mod2Map_eq_of_isQuasiCartanCompanion isQuasiCartanCompanion_path3Companion
  have hker : subspaceV0Bar path3Companion = Submodule.span (ZMod 2) {![1, 0, 1]} := by
    rw [subspaceV0Bar_eq_ker_mod2Bilin path3Companion, mod2Bilin_def, hmod2, ← mod2Bilin_def,
      ker_mod2Bilin_path3Skew_eq_span]
  rw [hmod2, hker, finrank_span_singleton (by decide : (![1, 0, 1] : Fin 3 → ZMod 2) ≠ 0)] at hrn
  omega

/-- The modulo-`2` reduction of `weightedPath3Skew` has rank `2`. -/
theorem rank_mod2Map_weightedPath3Skew : (mod2Map weightedPath3Skew).rank = 2 := by
  rw [← isCongruentInt_path3Skew_weightedPath3Skew.rank_mod2Map_eq, rank_mod2Map_path3Skew]

/-- `skewQuadForm path3Skew` maps the modulo-`2` kernel `ker (mod2Bilin path3Skew)` to `{0}`. -/
theorem skewQuadForm_image_ker_path3Skew :
    skewQuadForm path3Skew transpose_path3Skew ''
      (LinearMap.ker (mod2Bilin path3Skew) : Set (Fin 3 → ZMod 2)) = {0} := by
  rw [← polarBilin_skewQuadForm path3Skew transpose_path3Skew,
    ← QuadraticForm.forall_mem_ker_polarBilin_eq_zero_iff_image_eq_singleton,
    polarBilin_skewQuadForm, ker_mod2Bilin_path3Skew_eq_span]
  rintro u hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hval : skewQuadForm path3Skew transpose_path3Skew ![1, 0, 1] = 0 := by
    rw [skewQuadForm_apply]; decide
  rw [QuadraticMap.map_smul, hval, smul_zero]

/-- `skewQuadForm weightedPath3Skew` maps the modulo-`2` kernel
`ker (mod2Bilin weightedPath3Skew)` onto `ZMod 2`. -/
theorem skewQuadForm_image_ker_weightedPath3Skew :
    skewQuadForm weightedPath3Skew transpose_weightedPath3Skew ''
      (LinearMap.ker (mod2Bilin weightedPath3Skew) : Set (Fin 3 → ZMod 2)) = Set.univ := by
  rw [← polarBilin_skewQuadForm weightedPath3Skew transpose_weightedPath3Skew,
    ← QuadraticForm.exists_mem_ker_polarBilin_eq_one_iff_image_eq_univ,
    polarBilin_skewQuadForm]
  refine ⟨Pi.single 0 1, LinearMap.mem_ker.mpr (LinearMap.ext fun w ↦ ?_),
    skewQuadForm_single_one weightedPath3Skew transpose_weightedPath3Skew 0⟩
  rw [LinearMap.zero_apply, mod2Bilin_apply]
  revert w; decide

/-- `path3Companion` has determinant `0` modulo `4`. -/
theorem det_mod4_path3Companion : (path3Companion.det : ZMod 4) = 0 := by decide

/-- `weightedPath3Companion` has determinant `2` modulo `4`. -/
theorem det_mod4_weightedPath3Companion : (weightedPath3Companion.det : ZMod 4) = 2 := by decide

/-- Casals' `δ`-invariant of `path3Skew` equals `0`. -/
theorem casalsDelta_path3Skew : casalsDelta path3Skew = 0 := by
  rw [casalsDelta_eq_det_mod4_of_isQuasiCartanCompanion isQuasiCartanCompanion_path3Companion,
    det_mod4_path3Companion]

/-- Casals' `δ`-invariant of `weightedPath3Skew` equals `2`. -/
theorem casalsDelta_weightedPath3Skew : casalsDelta weightedPath3Skew = 2 := by
  rw [casalsDelta_eq_det_mod4_of_isQuasiCartanCompanion
      isQuasiCartanCompanion_weightedPath3Companion,
    det_mod4_weightedPath3Companion]

/-- `casalsDelta` separates the unimodularly `ℤ`-congruent skew-symmetric matrices `path3Skew`
and `weightedPath3Skew`. -/
theorem casalsDelta_path3Skew_ne_weightedPath3Skew :
    casalsDelta path3Skew ≠ casalsDelta weightedPath3Skew := by
  rw [casalsDelta_path3Skew, casalsDelta_weightedPath3Skew]
  decide

/-- Every quasi-Cartan companion `A` of `path3Skew` satisfies `(A.det : ZMod 4) = 0`. -/
theorem det_mod4_of_isQuasiCartanCompanion_path3Skew {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : TauCeti.IsQuasiCartanCompanion path3Skew A (fun _ ↦ 1)) :
    (A.det : ZMod 4) = 0 := by
  rw [← casalsDelta_eq_det_mod4_of_isQuasiCartanCompanion hA, casalsDelta_path3Skew]

/-- Every quasi-Cartan companion `A'` of `weightedPath3Skew` satisfies `(A'.det : ZMod 4) = 2`. -/
theorem det_mod4_of_isQuasiCartanCompanion_weightedPath3Skew {A' : Matrix (Fin 3) (Fin 3) ℤ}
    (hA' : TauCeti.IsQuasiCartanCompanion weightedPath3Skew A' (fun _ ↦ 1)) :
    (A'.det : ZMod 4) = 2 := by
  rw [← casalsDelta_eq_det_mod4_of_isQuasiCartanCompanion hA', casalsDelta_weightedPath3Skew]

/-- The skew `ZMod 2`-quadratic forms of `path3Skew` and `weightedPath3Skew` are not equivalent. -/
theorem not_equivalent_skewQuadForm_path3Skew_weightedPath3Skew :
    ¬ (skewQuadForm path3Skew transpose_path3Skew).Equivalent
      (skewQuadForm weightedPath3Skew transpose_weightedPath3Skew) := by
  rintro ⟨φ⟩
  have himg := QuadraticForm.image_ker_polarBilin_eq_of_isometryEquiv φ
  rw [polarBilin_skewQuadForm, polarBilin_skewQuadForm, skewQuadForm_image_ker_path3Skew,
    skewQuadForm_image_ker_weightedPath3Skew] at himg
  have h1 : (1 : ZMod 2) ∈ ({0} : Set (ZMod 2)) := himg ▸ Set.mem_univ 1
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- Although unimodularly congruent over `ℤ`, `path3Skew` and `weightedPath3Skew` are not mutation
equivalent. -/
theorem not_isMutationEquivalent_path3Skew_weightedPath3Skew :
    ¬ IsMutationEquivalent path3Skew weightedPath3Skew := fun hMut ↦
  casalsDelta_path3Skew_ne_weightedPath3Skew (hMut.casalsDelta_eq transpose_path3Skew)

end WorkedExamples

end Papers.arxiv_2403_10626
