module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Papers.arxiv_2408_15648.BoxSchanuel
public import Papers.arxiv_2408_15648.MinimalResultant
public import Papers.arxiv_2408_15648.QuadraticResultantCounts
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Degree-`2` Squarefree Resultant Locus and Explicit Euler Product Lower Bound

Formalizes the identification of the degree-`2` squarefree resultant locus `𝒱_∅ ⊆ ℛ^{(2)}` with the
intersection of mod-`p^2` local condition sets `𝒮_p`, the local projective density identity
`π(𝒮_p) = (p^6 |Ā_p| + (p^6 - p^5) |B̄_p|) / (p^{12} (1 - p^{-6}))`, the explicit tail local-factor
lower bound `(p^{12} - 3 p^{10} - 2 p^9 + 4 p^8) / (p^{12} (1 - p^{-6})) < π(𝒮_p)` for primes
`p > 3`, and the two-step Euler product bound exceeding `0.327` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.quadLocalSp`,
  `Papers.arxiv_2408_15648.quadLocalSp_eq_localConditionSet`,
  `Papers.arxiv_2408_15648.isDefinedByLocalConditionAt_quadLocalSp`: mod-`p^2` local sets `𝒮_p`.
* `Papers.arxiv_2408_15648.VSigma_two_empty_eq_biInter_quadLocalSp`,
  `Papers.arxiv_2408_15648.mem_VSigma_two_empty_iff_squarefree`,
  `Papers.arxiv_2408_15648.ratMapPoint_mem_VSigma_two_empty_iff_squarefree`,
  `Papers.arxiv_2408_15648.isGloballyMinimal_of_ratMapDeg_two_of_squarefree`: squarefree
  characterization of `𝒱_∅` and global minimality of squarefree-resultant quadratic maps.
* `Papers.arxiv_2408_15648.localProjDensity_quadLocalSp`,
  `Papers.arxiv_2408_15648.localProjDensity_quadLocalSp_eq_div`: local projective density
  formulas.
* `Papers.arxiv_2408_15648.quadTailFactor`, `Papers.arxiv_2408_15648.quadTailFactor_pos`,
  `Papers.arxiv_2408_15648.quadTailFactor_lt_localProjDensity_quadLocalSp`: explicit tail factor
  and strict lower bound for `π(𝒮_p)` at every prime `p > 3`.
* `Papers.arxiv_2408_15648.quadTailEulerProd`,
  `Papers.arxiv_2408_15648.quadTailEulerProd_mul_primesBelow_gt`,
  `Papers.arxiv_2408_15648.quadTailEulerProd_mul_primesBelow_lt_eulerPrimeProd`,
  `Papers.arxiv_2408_15648.eulerPrimeProd_quadLocalSp_gt`: explicit numerical inequalities
  `0.327 < (∏_{p ≥ 23} quadTailFactor p) · (∏_{p < 20} π(𝒮_p)) < ∏_p π(𝒮_p)`.

## Source correspondence

* `arXiv:2408.15648v3`, Section 5 (`v5_Submitted.tex:1068-1081`).
* `arXiv:2408.15648v3`, Section 5 (`v5_Submitted.tex:1188-1197`).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Filter
open scoped Topology

/-! ### 1. Squarefree resultant locus `𝒱_∅` and mod-`p^2` local condition sets -/

/-- Local nondivisibility subset `𝒮_p := 𝒩_p^{(2)} ⊆ ℛ^{(2)}` of degree-`2` rational map points
whose integer resultant is not divisible by `p^2` (`v5_Submitted.tex:1068-1071`). -/
def quadLocalSp (p : ℕ) : Set (ProjCoeffSpace 2) :=
  notDivResLocus 2 p 2

theorem quadLocalSp_def (p : ℕ) : quadLocalSp p = notDivResLocus 2 p 2 := rfl

@[simp, grind =]
theorem mem_quadLocalSp_iff {p : ℕ} {P : ProjCoeffSpace 2} :
    P ∈ quadLocalSp p ↔ P ∈ ratMapLocus 2 ∧ ¬ ((p : ℤ) ^ 2 ∣ projResultant P) :=
  Iff.rfl

/-- For every prime `p`, `quadLocalSp p` coincides with the preimage under `projRedPrimePow` of the
projective mod-`p^2` nonvanishing locus `barSpProj quadResultant p` (`v5_Submitted.tex:1068-1070`).
-/
theorem quadLocalSp_eq_localConditionSet {p : ℕ} (hp : p.Prime) :
    quadLocalSp p = localConditionSet hp (barSpProj quadResultant p) := by
  ext P
  rw [mem_quadLocalSp_iff, mem_localConditionSet_iff, projRedPrimePow_def,
    mem_barSpProj_ringProjMk_iff isHomogeneous_quadResultant]
  let Q := (projToPrimTuple P).1
  have hcast : MvPolynomial.aeval (fun i ↦ (Q i : ZMod (p ^ 2))) quadResultant =
      (projResultant P : ZMod (p ^ 2)) := by
    rw [projResultant_def, genericResultant_two_eq_quadResultant]
    change MvPolynomial.aeval (fun i ↦ (Q i : ZMod (p ^ 2))) quadResultant =
      Int.castRingHom (ZMod (p ^ 2)) (MvPolynomial.eval₂ (RingHom.id ℤ) Q quadResultant)
    rw [MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
    rfl
  rw [hcast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  refine ⟨fun h ↦ h.2, fun hndvd ↦ ⟨?_, hndvd⟩⟩
  rw [← projResultant_ne_zero_iff]
  exact fun h0 ↦ hndvd (h0 ▸ dvd_zero _)

/-- For every prime `p`, `quadLocalSp p` is defined by a local condition modulo `p^2`
(`v5_Submitted.tex:1068-1070`). -/
theorem isDefinedByLocalConditionAt_quadLocalSp {p : ℕ} (hp : p.Prime) :
    IsDefinedByLocalConditionAt 2 p (quadLocalSp p) := by
  rw [quadLocalSp_eq_localConditionSet hp]
  exact isDefinedByLocalConditionAt_localConditionSet (d := 2) hp (by decide : 1 ≤ 2)
    (barSpProj quadResultant p)

/-- When `d = 2` and `Σ = ∅`, `VSigma 2 ∅` equals the intersection of `quadLocalSp p` over all
primes `p` (`v5_Submitted.tex:1070-1071`). -/
theorem VSigma_two_empty_eq_biInter_quadLocalSp :
    VSigma 2 ∅ = ⋂ p ∈ {p : ℕ | p.Prime}, quadLocalSp p := by
  ext P; simp [VSigma_def, quadLocalSp_def]

/-- A projective point `P ∈ ℙ^5(ℚ)` belongs to `VSigma 2 ∅` if and only if `P ∈ ratMapLocus 2` and
its integer resultant `projResultant P` is squarefree (`v5_Submitted.tex:1070-1071`). -/
theorem mem_VSigma_two_empty_iff_squarefree {P : ProjCoeffSpace 2} :
    P ∈ VSigma 2 ∅ ↔ P ∈ ratMapLocus 2 ∧ Squarefree (projResultant P) := by
  constructor
  · intro hP
    refine ⟨VSigma_subset_ratMapLocus 2 ∅ hP, Int.squarefree_iff_prime_sq_not_dvd.mpr fun p hp ↦ ?_⟩
    rw [VSigma_two_empty_eq_biInter_quadLocalSp] at hP
    exact ((Set.mem_iInter₂.mp hP) p hp).2
  · rintro ⟨hP, hsq⟩
    rw [VSigma_two_empty_eq_biInter_quadLocalSp]
    exact Set.mem_iInter₂.mpr fun p hp ↦ ⟨hP, Int.squarefree_iff_prime_sq_not_dvd.mp hsq p hp⟩

/-- For a degree-`2` rational map `φ ∈ ℚ(X)`, its projective point `ratMapPoint φ hφ` lies in
`VSigma 2 ∅` if and only if `ratMapResultant φ` is squarefree (`v5_Submitted.tex:1070-1071`). -/
theorem ratMapPoint_mem_VSigma_two_empty_iff_squarefree {φ : RatFunc ℚ} (hφ : ratMapDeg φ = 2) :
    ratMapPoint φ hφ ∈ VSigma 2 ∅ ↔ Squarefree (ratMapResultant φ) := by
  rw [mem_VSigma_two_empty_iff_squarefree, ratMapPoint_projResultant φ hφ]
  exact and_iff_right (ratMapPoint_mem_ratMapLocus (by decide : 1 ≤ 2) φ hφ)

/-- Every degree-`2` rational map `φ ∈ ℚ(X)` with squarefree resultant is globally minimal
(`v5_Submitted.tex:1191`). -/
theorem isGloballyMinimal_of_ratMapDeg_two_of_squarefree {φ : RatFunc ℚ} (hφ : ratMapDeg φ = 2)
    (hsq : Squarefree (ratMapResultant φ)) : IsGloballyMinimal φ := by
  have hmem : ratMapPoint φ hφ ∈ VSigma 2 ∅ :=
    (ratMapPoint_mem_VSigma_two_empty_iff_squarefree hφ).mpr hsq
  have hmin := (isGloballyMinimal_of_mem_VSigma (by decide : 1 ≤ 2) hmem).2.1
  have hleft : locusToRatMap ⟨ratMapPoint φ hφ, VSigma_subset_ratMapLocus 2 ∅ hmem⟩ = φ :=
    congrArg Subtype.val ((ratMapEquivLocus (by decide : 1 ≤ 2)).left_inv ⟨φ, hφ⟩)
  rwa [hleft] at hmin

/-! ### 2. Local projective density formula for `𝒮_p` -/

/-- At every prime `p`, the local projective density `localProjDensity 2 p (quadLocalSp p)` equals
`(quadLocalFactor p : ℝ)` (`v5_Submitted.tex:1078-1081`). -/
theorem localProjDensity_quadLocalSp {p : ℕ} [NeZero p] (hp : p.Prime) :
    localProjDensity 2 p (quadLocalSp p) = (quadLocalFactor p : ℝ) := by
  rw [quadLocalSp_eq_localConditionSet hp,
    localProjDensity_localConditionSet hp (by decide : 1 ≤ 2)]
  have hSp := natCard_quadBarSpProj_mul_eq hp
  have hProj := natCard_ringProj_zmod_prime_pow_mul (m := 5) hp (by decide : 1 ≤ 2)
  simp only [Nat.reduceSub, pow_one, Nat.reduceAdd, Nat.reduceMul] at hProj
  have hmul_ne : ((p * (p - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)).ne'
  have hp56 : p ^ 5 ≤ p ^ 6 := Nat.pow_le_pow_right hp.pos (by decide : 5 ≤ 6)
  have hp612 : p ^ 6 ≤ p ^ 12 := Nat.pow_le_pow_right hp.pos (by decide : 6 ≤ 12)
  rw [← mul_div_mul_right (Nat.card (barSpProj quadResultant p) : ℝ)
    (Nat.card (RingProj (ZMod (p ^ 2)) 5) : ℝ) hmul_ne]
  have hnum : (Nat.card (barSpProj quadResultant p) : ℝ) * ((p * (p - 1) : ℕ) : ℝ) =
      (p : ℝ) ^ 6 * (quadBarAp p).card + ((p : ℝ) ^ 6 - (p : ℝ) ^ 5) * (quadBarBp p).card := by
    simpa [Nat.cast_sub hp56] using congrArg ((↑) : ℕ → ℝ) hSp
  have hden : (Nat.card (RingProj (ZMod (p ^ 2)) 5) : ℝ) * ((p * (p - 1) : ℕ) : ℝ) =
      (p : ℝ) ^ 12 - (p : ℝ) ^ 6 := by
    simpa [Nat.cast_sub hp612] using congrArg ((↑) : ℕ → ℝ) hProj
  rw [hnum, hden, quadLocalFactor_def]
  push_cast; rfl

private lemma quadTailFactor_denom_eq (p : ℕ) (hp : p ≠ 0) :
    (p : ℝ) ^ 12 * (1 - ((p : ℝ) ^ 6)⁻¹) = (p : ℝ) ^ 12 - (p : ℝ) ^ 6 := by
  have hp6_ne : (p : ℝ) ^ 6 ≠ 0 := pow_ne_zero 6 (Nat.cast_ne_zero.mpr hp)
  have h12 : (p : ℝ) ^ 12 = (p : ℝ) ^ 6 * (p : ℝ) ^ 6 := by ring
  rw [mul_sub, mul_one, h12, mul_assoc, mul_inv_cancel₀ hp6_ne, mul_one]

/-- Real-valued ratio expression `(p^6 |Ā_p| + (p^6 - p^5) |B̄_p|) / (p^{12} (1 - p^{-6}))` for
`localProjDensity 2 p (quadLocalSp p)` (`v5_Submitted.tex:1080`). -/
theorem localProjDensity_quadLocalSp_eq_div {p : ℕ} [NeZero p] (hp : p.Prime) :
    localProjDensity 2 p (quadLocalSp p) =
      ((p : ℝ) ^ 6 * (quadBarAp p).card + ((p : ℝ) ^ 6 - (p : ℝ) ^ 5) * (quadBarBp p).card) /
        ((p : ℝ) ^ 12 * (1 - ((p : ℝ) ^ 6)⁻¹)) := by
  rw [localProjDensity_quadLocalSp hp, quadLocalFactor_def, quadTailFactor_denom_eq p hp.ne_zero]
  push_cast; rfl

/-! ### 3. Explicit tail local factor and strict lower bound for `p > 3` -/

/-- Explicit degree-`2` tail local factor
`(p^{12} - 3 p^{10} - 2 p^9 + 4 p^8) / (p^{12} (1 - p^{-6}))` (`v5_Submitted.tex:1190`). -/
noncomputable def quadTailFactor (p : ℕ) : ℝ :=
  ((p : ℝ) ^ 12 - 3 * (p : ℝ) ^ 10 - 2 * (p : ℝ) ^ 9 + 4 * (p : ℝ) ^ 8) /
    ((p : ℝ) ^ 12 * (1 - ((p : ℝ) ^ 6)⁻¹))

theorem quadTailFactor_def (p : ℕ) :
    quadTailFactor p =
      ((p : ℝ) ^ 12 - 3 * (p : ℝ) ^ 10 - 2 * (p : ℝ) ^ 9 + 4 * (p : ℝ) ^ 8) /
        ((p : ℝ) ^ 12 * (1 - ((p : ℝ) ^ 6)⁻¹)) := rfl

/-- For every prime `p > 3`, `quadTailFactor p` is strictly positive (`v5_Submitted.tex:1190`). -/
theorem quadTailFactor_pos {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    0 < quadTailFactor p := by
  rw [quadTailFactor_def, quadTailFactor_denom_eq p hp.ne_zero]
  let y : ℝ := (p : ℝ) - 4
  have hy : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast (show 4 ≤ p by omega))
  have hpy : (p : ℝ) = y + 4 := by ring
  have hnum : 0 < (p : ℝ) ^ 12 - 3 * (p : ℝ) ^ 10 - 2 * (p : ℝ) ^ 9 + 4 * (p : ℝ) ^ 8 := by
    rw [hpy, show (y + 4) ^ 12 - 3 * (y + 4) ^ 10 - 2 * (y + 4) ^ 9 + 4 * (y + 4) ^ 8 =
      (y + 4) ^ 8 * (y ^ 4 + 16 * y ^ 3 + 93 * y ^ 2 + 230 * y + 204) by ring]
    positivity
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact div_pos hnum (by linarith [pow_lt_pow_right₀ hp1 (by decide : 6 < 12)])

/-- For every prime `p > 3`, `quadTailFactor p < localProjDensity 2 p (quadLocalSp p)`
(`v5_Submitted.tex:1189-1196`). -/
theorem quadTailFactor_lt_localProjDensity_quadLocalSp {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    quadTailFactor p < localProjDensity 2 p (quadLocalSp p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [quadTailFactor_def, localProjDensity_quadLocalSp_eq_div hp,
    quadTailFactor_denom_eq p hp.ne_zero]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  refine div_lt_div_of_pos_right ?_ (by linarith [pow_lt_pow_right₀ hp1 (by decide : 6 < 12)])
  have hcompl : (p : ℝ) ^ 6 * (quadBarAp p).card +
      ((p : ℝ) ^ 6 - (p : ℝ) ^ 5) * (quadBarBp p).card =
      (p : ℝ) ^ 12 - (p : ℝ) ^ 5 * (quadBarApCompl p).card -
        ((p : ℝ) ^ 6 - (p : ℝ) ^ 5) * (quadBarBpCompl p).card := by
    simpa using congrArg ((↑) : ℤ → ℝ) (quad_weighted_count_eq_compl p)
  rw [hcompl]
  have hp35 : p ^ 3 ≤ 2 * p ^ 5 :=
    (Nat.pow_le_pow_right hp.pos (by decide : 3 ≤ 5)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hAp_le : ((quadBarApCompl p).card : ℝ) ≤ 2 * (p : ℝ) ^ 5 - (p : ℝ) ^ 3 := by
    have hcast : ((quadBarApCompl p).card : ℝ) ≤ ((2 * p ^ 5 - p ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast card_quadBarApCompl_le hp
    simpa [Nat.cast_sub hp35] using hcast
  have hBp_lt : ((quadBarBpCompl p).card : ℝ) < (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 3 := by
    exact_mod_cast card_quadBarBpCompl_lt hp hp3
  have htermA := mul_le_mul_of_nonneg_left hAp_le (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 5)
  have hp65_pos : 0 < (p : ℝ) ^ 6 - (p : ℝ) ^ 5 := by
    linarith [pow_lt_pow_right₀ hp1 (by decide : 5 < 6)]
  have htermB := mul_lt_mul_of_pos_left hBp_lt hp65_pos
  have hid : (p : ℝ) ^ 12 - (p : ℝ) ^ 5 * (2 * (p : ℝ) ^ 5 - (p : ℝ) ^ 3) -
      ((p : ℝ) ^ 6 - (p : ℝ) ^ 5) * ((p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 3) =
      (p : ℝ) ^ 12 - 3 * (p : ℝ) ^ 10 - 2 * (p : ℝ) ^ 9 + 4 * (p : ℝ) ^ 8 := by ring
  linarith

private lemma quadTailFactor_mem_Icc {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    0 ≤ quadTailFactor p ∧ quadTailFactor p ≤ 1 :=
  ⟨(quadTailFactor_pos hp hp3).le,
    (quadTailFactor_lt_localProjDensity_quadLocalSp hp hp3).le.trans
      (localProjDensity_mem_Icc 2 p (quadLocalSp p)).2⟩

/-! ### 4. Prime Euler product splitting, `ζ(2)` / `ζ(3)` tail bounds, and `> 0.327` -/

/-- Tail Euler product `∏_{p ≥ 23} (p^{12} - 3 p^{10} - 2 p^9 + 4 p^8) / (p^{12} (1 - p^{-6}))`
over primes `p ≥ 23` (`v5_Submitted.tex:1190`). -/
noncomputable def quadTailEulerProd : ℝ :=
  eulerPrimeProd (fun p ↦ if 23 ≤ p then quadTailFactor p else 1)

theorem quadTailEulerProd_def :
    quadTailEulerProd = eulerPrimeProd (fun p ↦ if 23 ≤ p then quadTailFactor p else 1) := rfl

private lemma ite_ge_mem_Icc (M : ℕ) {f : ℕ → ℝ} (hf : ∀ p, p.Prime → M ≤ p → 0 ≤ f p ∧ f p ≤ 1) :
    ∀ p, p.Prime → 0 ≤ (if M ≤ p then f p else 1) ∧ (if M ≤ p then f p else 1) ≤ 1 := fun p hp ↦ by
  split_ifs with hM
  · exact hf p hp hM
  · exact ⟨zero_le_one, le_rfl⟩

private lemma eulerPrimeProd_one : eulerPrimeProd (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [eulerPrimeProd_def]; simp [tendsto_const_nhds.limUnder_eq]

private lemma eulerPrimeProd_mul {f g : ℕ → ℝ} (hf : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1)
    (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p ≤ 1) :
    eulerPrimeProd (fun p ↦ f p * g p) = eulerPrimeProd f * eulerPrimeProd g := by
  have hlim := (tendsto_prod_primesBelow_eulerPrimeProd hf).mul
    (tendsto_prod_primesBelow_eulerPrimeProd hg)
  have hcongr : (fun n : ℕ ↦ (∏ p ∈ Nat.primesBelow n, f p) * (∏ p ∈ Nat.primesBelow n, g p)) =
      (fun n : ℕ ↦ ∏ p ∈ Nat.primesBelow n, (f p * g p)) :=
    funext fun _ ↦ Finset.prod_mul_distrib.symm
  rw [hcongr] at hlim
  exact hlim.limUnder_eq

private lemma eulerPrimeProd_pow {f : ℕ → ℝ} (hf : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1) (k : ℕ) :
    eulerPrimeProd (fun p ↦ f p ^ k) = eulerPrimeProd f ^ k := by
  induction k with
  | zero => simpa using eulerPrimeProd_one
  | succ k ih =>
    have hfk : ∀ p, p.Prime → 0 ≤ f p ^ k ∧ f p ^ k ≤ 1 := fun p hp ↦
      ⟨pow_nonneg (hf p hp).1 k, pow_le_one₀ (hf p hp).1 (hf p hp).2⟩
    simp_rw [pow_succ]
    rw [eulerPrimeProd_mul hfk hf, ih]

private lemma eulerPrimeProd_mono {f g : ℕ → ℝ} (hf : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1)
    (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p ≤ 1) (hle : ∀ p, p.Prime → f p ≤ g p) :
    eulerPrimeProd f ≤ eulerPrimeProd g := by
  refine le_of_tendsto_of_tendsto (tendsto_prod_primesBelow_eulerPrimeProd hf)
    (tendsto_prod_primesBelow_eulerPrimeProd hg) (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  gcongr with p hp
  · exact fun p hp ↦ (hf p (Nat.mem_primesBelow.mp hp).2).1
  · exact hle p (Nat.mem_primesBelow.mp hp).2

private lemma eulerPrimeProd_split (M : ℕ) {f : ℕ → ℝ} (hf : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1) :
    eulerPrimeProd f =
      (∏ p ∈ Nat.primesBelow M, f p) * eulerPrimeProd (fun p ↦ if M ≤ p then f p else 1) := by
  let fTail : ℕ → ℝ := fun p ↦ if M ≤ p then f p else 1
  have hfTail := ite_ge_mem_Icc M (fun p hp _ ↦ hf p hp)
  have h1 := tendsto_prod_primesBelow_eulerPrimeProd hf
  have h2 := (tendsto_prod_primesBelow_eulerPrimeProd hfTail).const_mul
    (∏ p ∈ Nat.primesBelow M, f p)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop M] with n hn
  have hunion : (Nat.primesBelow n \ Nat.primesBelow M) ∪ Nat.primesBelow M = Nat.primesBelow n :=
    Finset.sdiff_union_of_subset (Nat.primesBelow_mono hn)
  have hprod_f : ∏ p ∈ Nat.primesBelow n, f p =
      (∏ p ∈ Nat.primesBelow M, f p) * (∏ p ∈ Nat.primesBelow n \ Nat.primesBelow M, f p) := by
    conv_lhs => rw [← hunion, Finset.prod_union Finset.sdiff_disjoint]
    exact mul_comm _ _
  have hprod_tail : ∏ p ∈ Nat.primesBelow n, fTail p =
      ∏ p ∈ Nat.primesBelow n \ Nat.primesBelow M, f p := by
    conv_lhs => rw [← hunion, Finset.prod_union Finset.sdiff_disjoint]
    have hlow : ∏ p ∈ Nat.primesBelow M, fTail p = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simp [fTail, not_le.mpr (Nat.mem_primesBelow.mp hp).1]
    have hhigh : ∏ p ∈ Nat.primesBelow n \ Nat.primesBelow M, fTail p =
        ∏ p ∈ Nat.primesBelow n \ Nat.primesBelow M, f p := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_sdiff.mp hp with ⟨hpn, hpM⟩
      have hge : M ≤ p := by
        by_contra hlt
        exact hpM (Nat.mem_primesBelow.mpr ⟨not_le.mp hlt, (Nat.mem_primesBelow.mp hpn).2⟩)
      simp [fTail, hge]
    rw [hhigh, hlow, mul_one]
  rw [hprod_tail, hprod_f]

private lemma primesBelow_23_eq_primesBelow_20 : Nat.primesBelow 23 = Nat.primesBelow 20 := by
  decide

private lemma eulerPrimeProd_peel_23 {h : ℕ → ℝ}
    (hh : ∀ p, p.Prime → 23 ≤ p → 0 ≤ h p ∧ h p ≤ 1) :
    eulerPrimeProd (fun p ↦ if 23 ≤ p then h p else 1) =
      h 23 * eulerPrimeProd (fun p ↦ if 24 ≤ p then h p else 1) := by
  let h23 : ℕ → ℝ := fun p ↦ if 23 ≤ p then h p else 1
  rw [eulerPrimeProd_split 24 (ite_ge_mem_Icc 23 hh)]
  have hpb24 : Nat.primesBelow 24 = insert 23 (Nat.primesBelow 23) := by decide
  have hnot23 : (23 : ℕ) ∉ Nat.primesBelow 23 := by decide
  have hlow : ∏ p ∈ Nat.primesBelow 24, h23 p = h 23 := by
    rw [hpb24, Finset.prod_insert hnot23]
    have h1 : ∏ p ∈ Nat.primesBelow 23, h23 p = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simp [h23, not_le.mpr (Nat.mem_primesBelow.mp hp).1]
    simp [h23, h1]
  have hhigh : eulerPrimeProd (fun p ↦ if 24 ≤ p then h23 p else 1) =
      eulerPrimeProd (fun p ↦ if 24 ≤ p then h p else 1) := by
    refine eulerPrimeProd_congr fun p _ ↦ ?_
    split_ifs with h24
    · simp [h23, show 23 ≤ p by omega]
    · rfl
  rw [hlow, hhigh]

private lemma poly_lower_bound_quadTailFactor {x : ℝ} (hx : 7 ≤ x) :
    (1 - 1 / x ^ 2) ^ 3 * (1 - 1 / x ^ 3) ^ 2 ≤
      (x ^ 12 - 3 * x ^ 10 - 2 * x ^ 9 + 4 * x ^ 8) / (x ^ 12 * (1 - (x ^ 6)⁻¹)) := by
  have hx_pos : 0 < x := by linarith
  have hx6_ne : x ^ 6 ≠ 0 := by positivity
  have hx6_sub_pos : 0 < x ^ 6 - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < x) (by decide : 6 ≠ 0))
  have hlhs : (1 - 1 / x ^ 2) ^ 3 * (1 - 1 / x ^ 3) ^ 2 =
      (x ^ 2 - 1) ^ 3 * (x ^ 3 - 1) ^ 2 / x ^ 12 := by field_simp
  have hrhs_den : x ^ 12 * (1 - (x ^ 6)⁻¹) = x ^ 6 * (x ^ 6 - 1) := by field_simp
  have hrhs : (x ^ 12 - 3 * x ^ 10 - 2 * x ^ 9 + 4 * x ^ 8) / (x ^ 6 * (x ^ 6 - 1)) =
      (x ^ 6 - 3 * x ^ 4 - 2 * x ^ 3 + 4 * x ^ 2) / (x ^ 6 - 1) := by
    rw [show x ^ 12 - 3 * x ^ 10 - 2 * x ^ 9 + 4 * x ^ 8 =
      x ^ 6 * (x ^ 6 - 3 * x ^ 4 - 2 * x ^ 3 + 4 * x ^ 2) by ring, mul_div_mul_left _ _ hx6_ne]
  rw [hlhs, hrhs_den, hrhs, div_le_div_iff₀ (pow_pos hx_pos 12) hx6_sub_pos]
  let y : ℝ := x - 7
  have hy : 0 ≤ y := sub_nonneg.mpr hx
  have hdiff : x ^ 12 * (x ^ 6 - 3 * x ^ 4 - 2 * x ^ 3 + 4 * x ^ 2) -
      (x ^ 2 - 1) ^ 3 * (x ^ 3 - 1) ^ 2 * (x ^ 6 - 1) =
      y ^ 14 + 92 * y ^ 13 + 3914 * y ^ 12 + 102010 * y ^ 11 + 1818509 * y ^ 10 +
        23438950 * y ^ 9 + 225044106 * y ^ 8 + 1633143546 * y ^ 7 + 8987680402 * y ^ 6 +
        37249293082 * y ^ 5 + 114116543678 * y ^ 4 + 249565331682 * y ^ 3 +
        366011818399 * y ^ 2 + 318994464824 * y + 122437795332 := by
    rw [show x = y + 7 by ring]; ring
  have hpos_diff : 0 ≤ x ^ 12 * (x ^ 6 - 3 * x ^ 4 - 2 * x ^ 3 + 4 * x ^ 2) -
      (x ^ 2 - 1) ^ 3 * (x ^ 3 - 1) ^ 2 * (x ^ 6 - 1) := by rw [hdiff]; positivity
  linarith

private lemma inv_riemannZeta_two_gt :
    6 / (3.1416 : ℝ) ^ 2 < eulerPrimeProd (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 2) := by
  rw [eulerPrimeProd_one_sub_inv_pow (by decide : 2 ≤ 2)]
  have hz2 : (riemannZeta (2 : ℕ)).re = Real.pi ^ 2 / 6 := by
    have h := congrArg Complex.re riemannZeta_two
    have hcast : ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re] at h; exact h
  rw [hz2, one_div_div]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsq_lt : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos hpi_pos, abs_of_pos (by norm_num)]; exact Real.pi_lt_d4)
  exact div_lt_div_of_pos_left (by norm_num) (pow_pos hpi_pos 2) hsq_lt

private lemma riemannZeta_three_re_le :
    0 < (riemannZeta (3 : ℕ)).re ∧ (riemannZeta (3 : ℕ)).re ≤ 65 / 54 := by
  have hpos : 0 < (riemannZeta (3 : ℕ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < (3 : ℕ))
  refine ⟨hpos, ?_⟩
  have hsum_r : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)).congr fun n ↦ (one_div _).symm
  have hre : (riemannZeta (3 : ℕ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ 3 := by
    have hz := congrArg Complex.re (zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3))
    have hfun : (fun n : ℕ ↦ (1 / (n : ℂ) ^ 3 : ℂ)) =
        (fun n : ℕ ↦ ((1 / (n : ℝ) ^ 3 : ℝ) : ℂ)) := funext fun n ↦ by push_cast; rfl
    rw [hz, hfun, Complex.re_tsum (Complex.summable_ofReal.mpr hsum_r)]
    simp only [Complex.ofReal_re]
  rw [hre]
  refine Real.tsum_le_of_sum_range_le (fun n ↦ by positivity) fun N ↦ ?_
  have h4 : ∑ n ∈ Finset.range 4, 1 / (n : ℝ) ^ 3 = 251 / 216 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  by_cases hN : N ≤ 4
  · calc ∑ n ∈ Finset.range N, 1 / (n : ℝ) ^ 3
        ≤ ∑ n ∈ Finset.range 4, 1 / (n : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) (fun _ _ _ ↦ by positivity)
      _ = 251 / 216 := h4
      _ ≤ 65 / 54 := by norm_num
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp hN).le
    rw [Finset.sum_range_add, h4]
    let φ : ℕ → ℝ := fun j ↦ 1 / (((j : ℝ) + 3) * ((j : ℝ) + 4))
    have htail : ∑ k ∈ Finset.range K, 1 / ((4 + k : ℕ) : ℝ) ^ 3 ≤ 1 / 24 := by
      calc ∑ k ∈ Finset.range K, 1 / ((4 + k : ℕ) : ℝ) ^ 3
          ≤ ∑ k ∈ Finset.range K, (1 / 2) * (φ k - φ (k + 1)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            let m : ℝ := (k : ℝ) + 4
            have hm4 : 4 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) k]
            have hdiff_φ : (1 / 2) * (φ k - φ (k + 1)) =
                1 / (((k : ℝ) + 3) * m * (m + 1)) := by
              dsimp only [φ, m]; push_cast; field_simp; ring
            rw [show ((4 + k : ℕ) : ℝ) = m by dsimp [m]; push_cast; ring, hdiff_φ]
            have hm_le : ((k : ℝ) + 3) * m * (m + 1) ≤ m ^ 3 := by
              have hexp : ((k : ℝ) + 3) * m * (m + 1) = m ^ 3 - m := by dsimp [m]; ring
              linarith
            exact one_div_le_one_div_of_le (by positivity) hm_le
        _ = (1 / 2) * (φ 0 - φ K) := by rw [← Finset.mul_sum, Finset.sum_range_sub' φ K]
        _ ≤ 1 / 24 := by
            have hφ0 : φ 0 = 1 / 12 := by dsimp [φ]; norm_num
            have hφK : 0 ≤ φ K := by dsimp [φ]; positivity
            linarith
    linarith

private lemma inv_riemannZeta_three_ge :
    54 / 65 ≤ eulerPrimeProd (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 3) := by
  rw [eulerPrimeProd_one_sub_inv_pow (by decide : 2 ≤ 3)]
  obtain ⟨hpos, hle⟩ := riemannZeta_three_re_le
  rw [show (54 : ℝ) / 65 = 1 / (65 / 54 : ℝ) by norm_num]
  exact one_div_le_one_div_of_le hpos hle

private lemma one_sub_inv_pow_mem_Icc (k : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ 1 - 1 / (p : ℝ) ^ k ∧ 1 - 1 / (p : ℝ) ^ k ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hp.one_le)
  exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hp1 (by positivity)), sub_le_self 1 (by positivity)⟩

/-- Explicit numerical lower bound `(327 : ℝ) / 1000` for the product of `quadTailEulerProd` and the
small-prime local density product over `p < 20` (`v5_Submitted.tex:1189-1190`). -/
theorem quadTailEulerProd_mul_primesBelow_gt :
    (327 : ℝ) / 1000 <
      quadTailEulerProd * (∏ p ∈ Nat.primesBelow 20, localProjDensity 2 p (quadLocalSp p)) := by
  let u₂ : ℕ → ℝ := fun p ↦ 1 - 1 / (p : ℝ) ^ 2
  let u₃ : ℕ → ℝ := fun p ↦ 1 - 1 / (p : ℝ) ^ 3
  let t₂ : ℕ → ℝ := fun p ↦ if 23 ≤ p then u₂ p else 1
  let t₃ : ℕ → ℝ := fun p ↦ if 23 ≤ p then u₃ p else 1
  have hu₂ : ∀ p, p.Prime → 0 ≤ u₂ p ∧ u₂ p ≤ 1 := fun _ hp ↦ one_sub_inv_pow_mem_Icc 2 hp
  have hu₃ : ∀ p, p.Prime → 0 ≤ u₃ p ∧ u₃ p ≤ 1 := fun _ hp ↦ one_sub_inv_pow_mem_Icc 3 hp
  have ht₂ := ite_ge_mem_Icc 23 (fun p hp _ ↦ hu₂ p hp)
  have ht₃ := ite_ge_mem_Icc 23 (fun p hp _ ↦ hu₃ p hp)
  have htail_q := ite_ge_mem_Icc 23 (fun p hp h23 ↦ quadTailFactor_mem_Icc hp (by omega))
  have htail_ge : eulerPrimeProd t₂ ^ 3 * eulerPrimeProd t₃ ^ 2 ≤ quadTailEulerProd := by
    have ht23 : ∀ p, p.Prime → 0 ≤ t₂ p ^ 3 ∧ t₂ p ^ 3 ≤ 1 := fun p hp ↦
      ⟨pow_nonneg (ht₂ p hp).1 3, pow_le_one₀ (ht₂ p hp).1 (ht₂ p hp).2⟩
    have ht32 : ∀ p, p.Prime → 0 ≤ t₃ p ^ 2 ∧ t₃ p ^ 2 ≤ 1 := fun p hp ↦
      ⟨pow_nonneg (ht₃ p hp).1 2, pow_le_one₀ (ht₃ p hp).1 (ht₃ p hp).2⟩
    rw [← eulerPrimeProd_pow ht₂ 3, ← eulerPrimeProd_pow ht₃ 2, ← eulerPrimeProd_mul ht23 ht32,
      quadTailEulerProd_def]
    refine eulerPrimeProd_mono
      (fun p hp ↦ ⟨mul_nonneg (ht23 p hp).1 (ht32 p hp).1,
        (mul_le_of_le_one_right (ht23 p hp).1 (ht32 p hp).2).trans (ht23 p hp).2⟩)
      htail_q fun p hp ↦ ?_
    dsimp only [t₂, t₃]; split_ifs with h23
    · rw [quadTailFactor_def]
      exact poly_lower_bound_quadTailFactor (by exact_mod_cast (by omega : 7 ≤ p))
    · norm_num
  have hsplit₂ := eulerPrimeProd_split 23 hu₂
  have hsplit₃ := eulerPrimeProd_split 23 hu₃
  rw [primesBelow_23_eq_primesBelow_20] at hsplit₂ hsplit₃
  have hset20 : Nat.primesBelow 20 = ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by decide
  let P₂ : ℝ := ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (1 - 1 / (p : ℝ) ^ 2)
  let P₃ : ℝ := ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ), (1 - 1 / (p : ℝ) ^ 3)
  have hP₂_pos : 0 < P₂ := by dsimp [P₂]; norm_num
  have hP₃_pos : 0 < P₃ := by dsimp [P₃]; norm_num
  have ht₂_gt : (6 / (3.1416 : ℝ) ^ 2) / P₂ < eulerPrimeProd t₂ := by
    rw [div_lt_iff₀' hP₂_pos, ← show (∏ p ∈ Nat.primesBelow 20, u₂ p) = P₂ by rw [hset20],
      ← hsplit₂]
    exact inv_riemannZeta_two_gt
  have ht₃_ge : ((54 : ℝ) / 65) / P₃ ≤ eulerPrimeProd t₃ := by
    rw [div_le_iff₀' hP₃_pos, ← show (∏ p ∈ Nat.primesBelow 20, u₃ p) = P₃ by rw [hset20],
      ← hsplit₃]
    exact inv_riemannZeta_three_ge
  have hq₂_pos : 0 < (6 / (3.1416 : ℝ) ^ 2) / P₂ := div_pos (by norm_num) hP₂_pos
  have hq₃_pos : 0 < ((54 : ℝ) / 65) / P₃ := div_pos (by norm_num) hP₃_pos
  have htail_num : ((6 / (3.1416 : ℝ) ^ 2) / P₂) ^ 3 * (((54 : ℝ) / 65) / P₃) ^ 2 <
      quadTailEulerProd := by
    have hpow2 := pow_lt_pow_left₀ ht₂_gt hq₂_pos.le (by decide : 3 ≠ 0)
    have hpow3 := pow_le_pow_left₀ hq₃_pos.le ht₃_ge 2
    calc ((6 / (3.1416 : ℝ) ^ 2) / P₂) ^ 3 * (((54 : ℝ) / 65) / P₃) ^ 2
        < eulerPrimeProd t₂ ^ 3 * (((54 : ℝ) / 65) / P₃) ^ 2 :=
          mul_lt_mul_of_pos_right hpow2 (pow_pos hq₃_pos 2)
      _ ≤ eulerPrimeProd t₂ ^ 3 * eulerPrimeProd t₃ ^ 2 :=
          mul_le_mul_of_nonneg_left hpow3 (pow_nonneg (eulerPrimeProd_mem_Icc ht₂).1 3)
      _ ≤ quadTailEulerProd := htail_ge
  have hsmall_eq : (∏ p ∈ Nat.primesBelow 20, localProjDensity 2 p (quadLocalSp p)) =
      ((∏ p ∈ Nat.primesBelow 20,
        ((p : ℚ) ^ 4 - (p : ℚ) ^ 2 - (p : ℚ) + 1) / ((p : ℚ) ^ 4 + (p : ℚ) ^ 2 + 1) : ℚ) : ℝ) := by
    rw [Rat.cast_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    let _ : NeZero p := ⟨hprime.ne_zero⟩
    rw [localProjDensity_quadLocalSp hprime, quadLocalFactor_eq hprime]
  have hsmall_gt : (33843144838 : ℝ) / 100000000000 <
      ∏ p ∈ Nat.primesBelow 20, localProjDensity 2 p (quadLocalSp p) := by
    rw [hsmall_eq]; simpa using Rat.cast_lt (K := ℝ).mpr quadSmallPrimeProd_gt.1
  calc (327 : ℝ) / 1000
      < (((6 / (3.1416 : ℝ) ^ 2) / P₂) ^ 3 * (((54 : ℝ) / 65) / P₃) ^ 2) *
          ((33843144838 : ℝ) / 100000000000) := by dsimp [P₂, P₃]; norm_num
    _ < quadTailEulerProd *
          (∏ p ∈ Nat.primesBelow 20, localProjDensity 2 p (quadLocalSp p)) :=
        mul_lt_mul'' htail_num hsmall_gt (by positivity) (by norm_num)

/-- Strict upper link
`quadTailEulerProd * (∏_{p < 20} π(𝒮_p)) < ∏_p π(𝒮_p)` for the degree-`2` squarefree-resultant
Euler product (`v5_Submitted.tex:1189-1196`). -/
theorem quadTailEulerProd_mul_primesBelow_lt_eulerPrimeProd :
    quadTailEulerProd * (∏ p ∈ Nat.primesBelow 20, localProjDensity 2 p (quadLocalSp p)) <
      eulerPrimeProd (fun p ↦ localProjDensity 2 p (quadLocalSp p)) := by
  let g : ℕ → ℝ := fun p ↦ localProjDensity 2 p (quadLocalSp p)
  have hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p ≤ 1 :=
    fun p _ ↦ localProjDensity_mem_Icc 2 p (quadLocalSp p)
  have hf_tail : ∀ p, p.Prime → 23 ≤ p → 0 ≤ quadTailFactor p ∧ quadTailFactor p ≤ 1 :=
    fun p hp h23 ↦ quadTailFactor_mem_Icc hp (by omega)
  have hprod_gt : (327 : ℝ) / 1000 < quadTailEulerProd * ∏ p ∈ Nat.primesBelow 20, g p :=
    quadTailEulerProd_mul_primesBelow_gt
  have hsmall_nn : 0 ≤ ∏ p ∈ Nat.primesBelow 20, g p :=
    Finset.prod_nonneg fun p hp ↦ (hg p (Nat.mem_primesBelow.mp hp).2).1
  have htail_nn : 0 ≤ quadTailEulerProd := (eulerPrimeProd_mem_Icc (ite_ge_mem_Icc 23 hf_tail)).1
  have hsmall_pos : 0 < ∏ p ∈ Nat.primesBelow 20, g p := by nlinarith
  have htail_pos : 0 < quadTailEulerProd := by nlinarith
  have hf24_eq : quadTailEulerProd =
      quadTailFactor 23 * eulerPrimeProd (fun p ↦ if 24 ≤ p then quadTailFactor p else 1) := by
    rw [quadTailEulerProd_def, eulerPrimeProd_peel_23 hf_tail]
  have hg24_eq := eulerPrimeProd_peel_23 (fun p hp _ ↦ hg p hp)
  have hp23 : Nat.Prime 23 := by decide
  have h23_pos : 0 < quadTailFactor 23 := quadTailFactor_pos hp23 (by decide)
  have h23_lt : quadTailFactor 23 < g 23 :=
    quadTailFactor_lt_localProjDensity_quadLocalSp hp23 (by decide)
  have hf24_nn : 0 ≤ eulerPrimeProd (fun p ↦ if 24 ≤ p then quadTailFactor p else 1) :=
    (eulerPrimeProd_mem_Icc
      (ite_ge_mem_Icc 24 (fun p hp h24 ↦ quadTailFactor_mem_Icc hp (by omega)))).1
  have hf24_pos : 0 < eulerPrimeProd (fun p ↦ if 24 ≤ p then quadTailFactor p else 1) := by
    nlinarith
  have hf24_le_g24 : eulerPrimeProd (fun p ↦ if 24 ≤ p then quadTailFactor p else 1) ≤
      eulerPrimeProd (fun p ↦ if 24 ≤ p then g p else 1) := by
    refine eulerPrimeProd_mono
      (ite_ge_mem_Icc 24 (fun p hp h24 ↦ quadTailFactor_mem_Icc hp (by omega)))
      (ite_ge_mem_Icc 24 (fun p hp _ ↦ hg p hp)) fun p hp ↦ ?_
    split_ifs with h24
    · exact (quadTailFactor_lt_localProjDensity_quadLocalSp hp (by omega)).le
    · exact le_rfl
  have htail_lt : quadTailEulerProd < eulerPrimeProd (fun p ↦ if 23 ≤ p then g p else 1) := by
    rw [hf24_eq, hg24_eq]; nlinarith
  have hsplit_g := eulerPrimeProd_split 23 hg
  rw [primesBelow_23_eq_primesBelow_20] at hsplit_g
  change quadTailEulerProd * (∏ p ∈ Nat.primesBelow 20, g p) < eulerPrimeProd g
  rw [hsplit_g]
  nlinarith

/-- Combined strict lower bound `(327 : ℝ) / 1000 < eulerPrimeProd (fun p ↦ π(𝒮_p))` for the
degree-`2` squarefree-resultant Euler product (`v5_Submitted.tex:1189-1191`). -/
theorem eulerPrimeProd_quadLocalSp_gt :
    (327 : ℝ) / 1000 < eulerPrimeProd (fun p ↦ localProjDensity 2 p (quadLocalSp p)) :=
  quadTailEulerProd_mul_primesBelow_gt.trans quadTailEulerProd_mul_primesBelow_lt_eulerPrimeProd

end Papers.arxiv_2408_15648
