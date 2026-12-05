module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v5), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2408_15648.LocalConditionDensity
public import Papers.arxiv_2408_15648.MinimalResultant
import Papers.arxiv_2408_15648.CoprimePolynomialElim
import Papers.arxiv_2408_15648.FiniteFieldEquations
import Papers.arxiv_2408_15648.GenericResultantIrreducibility

/-!
# Local Densities of Good-Reduction and Resultant-Nondivisibility Loci

Formalizes the mod-`p` and mod-`p^k` resultant loci `𝒢̄_p`, `Ḡ_p`, `Ḡ_p'`, `𝒩̄_p^{(k)}`,
`N̄_p^{(k)}`, and `(N̄_p^{(k)})'`, identifies `goodReductionLocus` and `notDivResLocus` as
local-condition sets with explicit integral affine liftings, proves Lemma 4.8 and Corollary 4.9
bounding `# Ḡ_p` and `π(𝒢_p)`, establishes Equations (4.1)–(4.5) for `π(𝒩_p^{(k)})` and its
complement, and proves Propositions 4.11 and 4.13 bounding `π((𝒩_p^{(k)})') ≤ γ₂ / p^2` for
`2 ≤ k ≤ 2d` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.barGpProj`, `Papers.arxiv_2408_15648.barGp`,
  `Papers.arxiv_2408_15648.barGpCompl`, `Papers.arxiv_2408_15648.barNpkProj`,
  `Papers.arxiv_2408_15648.barNpk`, `Papers.arxiv_2408_15648.barNpkCompl`: projective and
  affine resultant loci modulo `p` and `p^k`.
* `Papers.arxiv_2408_15648.notDivResLocus_eq_localConditionSet`,
  `Papers.arxiv_2408_15648.goodReductionLocus_eq_localConditionSet`,
  `Papers.arxiv_2408_15648.affineLiftingAt_notDivResLocus`,
  `Papers.arxiv_2408_15648.affineLiftingAt_goodReductionLocus`: local-condition presentations and
  integral affine liftings of `𝒩_p^{(k)}` and `𝒢_p`.
* `Papers.arxiv_2408_15648.localProjDensity_goodReductionLocus`,
  `Papers.arxiv_2408_15648.card_barGp_and_compl_bounds`,
  `Papers.arxiv_2408_15648.localProjDensity_goodReductionLocus_ge_inv_pow`,
  `Papers.arxiv_2408_15648.localProjDensity_goodReductionLocus_ge_sub`: Equation (4.1),
  Lemma 4.8, and Corollary 4.9.
* `Papers.arxiv_2408_15648.localProjDensity_notDivResLocus`,
  `Papers.arxiv_2408_15648.localProjDensity_notDivResLocus_mono`,
  `Papers.arxiv_2408_15648.localProjDensity_notDivResLocus_compl_antitone`,
  `Papers.arxiv_2408_15648.localProjDensity_notDivResLocus_compl_le`: Equations (4.2)–(4.5).
* `Papers.arxiv_2408_15648.exists_pos_common_zeros_genericResultant_pderiv_le`,
  `Papers.arxiv_2408_15648.exists_pos_localProjDensity_notDivResLocus_compl_le`: Propositions
  4.11 and 4.13.

## Source correspondence

* `arXiv:2408.15648v5`, Section 4.2 (`v5_Submitted.tex:744-780`).
* `arXiv:2408.15648v5`, Section 4.3 (`v5_Submitted.tex:786-826, 843-899`).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

/-! ### 1. Mod-`p` and mod-`p^k` resultant loci and local-condition presentations -/

/-- Projective mod-`p` good-reduction locus `𝒢̄_p = {P ∈ ℙ^{2d+1}(ℤ/pℤ) | 𝔯(P) ≠ 0}`
(`v5_Submitted.tex:746`). -/
def barGpProj (d p : ℕ) : Set (RingProj (ZMod p) (2 * d + 1)) :=
  {P | ∃ (Q : Fin (2 * d + 2) → ZMod p) (hQ : HasUnitCoord Q),
    ringProjMk Q hQ = P ∧ MvPolynomial.aeval Q (genericResultant d) ≠ 0}

theorem barGpProj_def (d p : ℕ) :
    barGpProj d p = {P | ∃ (Q : Fin (2 * d + 2) → ZMod p) (hQ : HasUnitCoord Q),
      ringProjMk Q hQ = P ∧ MvPolynomial.aeval Q (genericResultant d) ≠ 0} :=
  rfl

/-- Affine mod-`p` nonvanishing resultant locus `Ḡ_p = {Q ∈ (ℤ/pℤ)^{2d+2} | 𝔯(Q) ≠ 0}`
(`v5_Submitted.tex:748`). -/
def barGp (d p : ℕ) : Set (Fin (2 * d + 2) → ZMod p) :=
  {Q | MvPolynomial.aeval Q (genericResultant d) ≠ 0}

theorem barGp_def (d p : ℕ) :
    barGp d p = {Q | MvPolynomial.aeval Q (genericResultant d) ≠ 0} :=
  rfl

@[simp]
theorem mem_barGp_iff {d p : ℕ} {Q : Fin (2 * d + 2) → ZMod p} :
    Q ∈ barGp d p ↔ MvPolynomial.aeval Q (genericResultant d) ≠ 0 :=
  Iff.rfl

/-- Affine mod-`p` vanishing resultant locus `Ḡ_p' = {Q ∈ (ℤ/pℤ)^{2d+2} | 𝔯(Q) = 0}`
(`v5_Submitted.tex:751-752`). -/
def barGpCompl (d p : ℕ) : Set (Fin (2 * d + 2) → ZMod p) :=
  {Q | MvPolynomial.aeval Q (genericResultant d) = 0}

theorem barGpCompl_def (d p : ℕ) :
    barGpCompl d p = {Q | MvPolynomial.aeval Q (genericResultant d) = 0} :=
  rfl

@[simp]
theorem mem_barGpCompl_iff {d p : ℕ} {Q : Fin (2 * d + 2) → ZMod p} :
    Q ∈ barGpCompl d p ↔ MvPolynomial.aeval Q (genericResultant d) = 0 :=
  Iff.rfl

/-- Projective mod-`p^k` resultant-nondivisibility locus
`𝒩̄_p^{(k)} = {P ∈ ℙ^{2d+1}(ℤ/p^kℤ) | 𝔯(P) ≠ 0 in ℤ/p^kℤ}` (`v5_Submitted.tex:788`). -/
def barNpkProj (d p k : ℕ) : Set (RingProj (ZMod (p ^ k)) (2 * d + 1)) :=
  {P | ∃ (Q : Fin (2 * d + 2) → ZMod (p ^ k)) (hQ : HasUnitCoord Q),
    ringProjMk Q hQ = P ∧ MvPolynomial.aeval Q (genericResultant d) ≠ 0}

theorem barNpkProj_def (d p k : ℕ) :
    barNpkProj d p k = {P | ∃ (Q : Fin (2 * d + 2) → ZMod (p ^ k)) (hQ : HasUnitCoord Q),
      ringProjMk Q hQ = P ∧ MvPolynomial.aeval Q (genericResultant d) ≠ 0} :=
  rfl

/-- Affine mod-`p^k` nonvanishing resultant locus
`N̄_p^{(k)} = {Q ∈ (ℤ/p^kℤ)^{2d+2} | 𝔯(Q) ≠ 0 in ℤ/p^kℤ}` (`v5_Submitted.tex:792`). -/
def barNpk (d p k : ℕ) : Set (Fin (2 * d + 2) → ZMod (p ^ k)) :=
  {Q | MvPolynomial.aeval Q (genericResultant d) ≠ 0}

theorem barNpk_def (d p k : ℕ) :
    barNpk d p k = {Q | MvPolynomial.aeval Q (genericResultant d) ≠ 0} :=
  rfl

@[simp]
theorem mem_barNpk_iff {d p k : ℕ} {Q : Fin (2 * d + 2) → ZMod (p ^ k)} :
    Q ∈ barNpk d p k ↔ MvPolynomial.aeval Q (genericResultant d) ≠ 0 :=
  Iff.rfl

/-- Affine mod-`p^k` vanishing resultant locus
`(N̄_p^{(k)})' = {Q ∈ (ℤ/p^kℤ)^{2d+2} | 𝔯(Q) = 0 in ℤ/p^kℤ}` (`v5_Submitted.tex:819-820`). -/
def barNpkCompl (d p k : ℕ) : Set (Fin (2 * d + 2) → ZMod (p ^ k)) :=
  {Q | MvPolynomial.aeval Q (genericResultant d) = 0}

theorem barNpkCompl_def (d p k : ℕ) :
    barNpkCompl d p k = {Q | MvPolynomial.aeval Q (genericResultant d) = 0} :=
  rfl

@[simp]
theorem mem_barNpkCompl_iff {d p k : ℕ} {Q : Fin (2 * d + 2) → ZMod (p ^ k)} :
    Q ∈ barNpkCompl d p k ↔ MvPolynomial.aeval Q (genericResultant d) = 0 :=
  Iff.rfl

private lemma aeval_ne_zero_iff_of_ringProjMk_eq {R : Type*} [CommRing R] {d : ℕ}
    {x y : Fin (2 * d + 2) → R} (hx : HasUnitCoord x) (hy : HasUnitCoord y)
    (heq : ringProjMk x hx = ringProjMk y hy) :
    MvPolynomial.aeval x (genericResultant d) ≠ 0 ↔
      MvPolynomial.aeval y (genericResultant d) ≠ 0 := by
  obtain ⟨c, hc⟩ := (ringProjMk_eq_ringProjMk_iff hx hy).mp heq
  have hx_eq : x = fun i ↦ (c : R) * y i := funext hc
  rw [hx_eq, isHomogeneous_aeval_smul (isHomogeneous_genericResultant d) (c : R) y]
  exact not_congr (c.isUnit.pow (2 * d)).mul_right_eq_zero

private lemma mem_barNpkProj_ringProjMk_iff {d p k : ℕ} {Q : Fin (2 * d + 2) → ZMod (p ^ k)}
    (hQ : HasUnitCoord Q) :
    ringProjMk Q hQ ∈ barNpkProj d p k ↔ MvPolynomial.aeval Q (genericResultant d) ≠ 0 :=
  ⟨fun ⟨_, hQ', hmk, hne⟩ ↦ (aeval_ne_zero_iff_of_ringProjMk_eq hQ hQ' hmk.symm).mpr hne,
    fun hne ↦ ⟨Q, hQ, rfl, hne⟩⟩

private lemma mem_barGpProj_ringProjMk_iff {d p : ℕ} {Q : Fin (2 * d + 2) → ZMod p}
    (hQ : HasUnitCoord Q) :
    ringProjMk Q hQ ∈ barGpProj d p ↔ MvPolynomial.aeval Q (genericResultant d) ≠ 0 :=
  ⟨fun ⟨_, hQ', hmk, hne⟩ ↦ (aeval_ne_zero_iff_of_ringProjMk_eq hQ hQ' hmk.symm).mpr hne,
    fun hne ↦ ⟨Q, hQ, rfl, hne⟩⟩

/-- For `1 ≤ k ≤ 2d` and prime `p`, nonvanishing of `𝔯(Q)` in `ℤ/p^kℤ` forces `Q` to have at least
one unit coordinate (`v5_Submitted.tex:793-795`). -/
theorem hasUnitCoord_of_aeval_genericResultant_ne_zero {d p k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ 2 * d)
    (hp : p.Prime) {Q : Fin (2 * d + 2) → ZMod (p ^ k)}
    (hQ : MvPolynomial.aeval Q (genericResultant d) ≠ 0) : HasUnitCoord Q := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_contra hall
  rw [hasUnitCoord_iff] at hall; push Not at hall
  have hdvd (i : Fin (2 * d + 2)) : p ∣ (Q i).val := by
    have hni : ¬ IsUnit (((Q i).val : ℕ) : ZMod (p ^ k)) := by
      simpa [ZMod.natCast_zmod_val] using hall i
    rwa [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by omega), not_not] at hni
  choose c hc using hdvd
  let Q' : Fin (2 * d + 2) → ZMod (p ^ k) := fun i ↦ (c i : ZMod (p ^ k))
  have hQ_eq : Q = fun i ↦ (p : ZMod (p ^ k)) * Q' i := funext fun i ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val (Q i), hc i]
    simp [Q']
  have hp_pow : (p : ZMod (p ^ k)) ^ (2 * d) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ (2 * d)) (p ^ k)).mpr (pow_dvd_pow p hkd)
  apply hQ
  rw [hQ_eq, isHomogeneous_aeval_smul (isHomogeneous_genericResultant d) (p : ZMod (p ^ k)) Q',
    hp_pow, zero_mul]

/-- For `1 ≤ k ≤ 2d` and prime `p`, the mod-`p^k` affine lifting of `𝒩̄_p^{(k)}` equals `N̄_p^{(k)}`
(`v5_Submitted.tex:791-795`). -/
theorem barAffineLifting_barNpkProj {d p k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ 2 * d) (hp : p.Prime) :
    barAffineLifting (barNpkProj d p k) = barNpk d p k := by
  ext Q
  simp only [mem_barAffineLifting_iff, mem_barNpk_iff]
  exact ⟨fun ⟨hQ, hmem⟩ ↦ (mem_barNpkProj_ringProjMk_iff hQ).mp hmem,
    fun hne ↦ ⟨hasUnitCoord_of_aeval_genericResultant_ne_zero hk hkd hp hne,
      (mem_barNpkProj_ringProjMk_iff _).mpr hne⟩⟩

/-- For `d ≥ 1` and prime `p`, the mod-`p` affine lifting of `𝒢̄_p` equals `Ḡ_p`
(`v5_Submitted.tex:747-748`). -/
theorem barAffineLifting_barGpProj {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    barAffineLifting (barGpProj d p) = barGp d p := by
  let _ : Fact p.Prime := ⟨hp⟩
  ext Q
  simp only [mem_barAffineLifting_iff, mem_barGp_iff]
  refine ⟨fun ⟨hQ, hmem⟩ ↦ (mem_barGpProj_ringProjMk_iff hQ).mp hmem, fun hne ↦ ?_⟩
  have hQ0 : Q ≠ 0 := fun h0 ↦ hne <| by
    have hzero : (0 : Fin (2 * d + 2) → ZMod p) = fun _ ↦ (0 : ZMod p) * 0 := by ext; simp
    rw [h0, hzero, isHomogeneous_aeval_smul (isHomogeneous_genericResultant d),
      zero_pow (by omega), zero_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hQ0
  have hQ : HasUnitCoord Q := ⟨i, hi.isUnit⟩
  exact ⟨hQ, (mem_barGpProj_ringProjMk_iff hQ).mpr hne⟩

private lemma aeval_intCast_zmod {M d : ℕ} (Q : Fin (2 * d + 2) → ℤ) :
    MvPolynomial.aeval (fun i ↦ (Q i : ZMod M)) (genericResultant d) =
      ((MvPolynomial.eval Q (genericResultant d) : ℤ) : ZMod M) := by
  change MvPolynomial.eval₂ (algebraMap ℤ (ZMod M)) (fun i ↦ (Int.castRingHom (ZMod M)) (Q i))
      (genericResultant d) =
    Int.castRingHom (ZMod M) (MvPolynomial.eval₂ (RingHom.id ℤ) Q (genericResultant d))
  rw [MvPolynomial.hom_eval₂]
  have halg : (Int.castRingHom (ZMod M)).comp (RingHom.id ℤ) = algebraMap ℤ (ZMod M) :=
    RingHom.ext_int _ _
  rw [halg]

/-- Identification `𝒩_p^{(k)} = localConditionSet hp (barNpkProj d p k)`
(`v5_Submitted.tex:786-789`). -/
theorem notDivResLocus_eq_localConditionSet {d p k : ℕ} (hp : p.Prime) :
    notDivResLocus d p k = localConditionSet hp (barNpkProj d p k) := by
  ext P
  simp only [mem_notDivResLocus_iff, mem_ratMapLocus_iff, projResultant_def,
    mem_localConditionSet_iff, projRedPrimePow_def, mem_barNpkProj_ringProjMk_iff,
    aeval_intCast_zmod, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact ⟨fun ⟨_, hndvd⟩ ↦ hndvd, fun hndvd ↦ ⟨fun h0 ↦ hndvd (h0 ▸ dvd_zero _), hndvd⟩⟩

/-- Identification `𝒢_p = localConditionSet hp (barNpkProj d p 1)` (`v5_Submitted.tex:744-747`). -/
theorem goodReductionLocus_eq_localConditionSet {d p : ℕ} (hp : p.Prime) :
    goodReductionLocus d p = localConditionSet hp (barNpkProj d p 1) := by
  rw [goodReductionLocus_def, notDivResLocus_eq_localConditionSet hp]

/-- For `k ≥ 1` and prime `p`, `notDivResLocus d p k` is defined by a local condition at `p`
(`v5_Submitted.tex:786-789`). -/
theorem isDefinedByLocalConditionAt_notDivResLocus {d p k : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    IsDefinedByLocalConditionAt d p (notDivResLocus d p k) := by
  rw [notDivResLocus_eq_localConditionSet hp]
  exact isDefinedByLocalConditionAt_localConditionSet hp hk (barNpkProj d p k)

/-- For prime `p`, `goodReductionLocus d p` is defined by a local condition at `p`
(`v5_Submitted.tex:744-747`). -/
theorem isDefinedByLocalConditionAt_goodReductionLocus {d p : ℕ} (hp : p.Prime) :
    IsDefinedByLocalConditionAt d p (goodReductionLocus d p) :=
  isDefinedByLocalConditionAt_notDivResLocus le_rfl hp

/-- For `1 ≤ k ≤ 2d` and prime `p`, the integral affine lifting of `𝒩_p^{(k)}` at `p` consists of
all integer tuples `C` with `¬ (p^k ∣ 𝔯(C))` (`v5_Submitted.tex:796-798`). -/
theorem affineLiftingAt_notDivResLocus {d p k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ 2 * d) (hp : p.Prime) :
    affineLiftingAt d p (notDivResLocus d p k) =
      {C : Fin (2 * d + 2) → ℤ | ¬ ((p : ℤ) ^ k ∣ MvPolynomial.eval C (genericResultant d))} := by
  rw [notDivResLocus_eq_localConditionSet hp, affineLiftingAt_localConditionSet hp hk,
    barAffineLifting_barNpkProj hk hkd hp]
  ext C
  simp only [Set.mem_ofPred, mem_barNpk_iff, aeval_intCast_zmod, ne_eq,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

/-- For `d ≥ 1` and prime `p`, the integral affine lifting of `𝒢_p` at `p` consists of all integer
tuples `C` with `¬ (p ∣ 𝔯(C))` (`v5_Submitted.tex:749-750`). -/
theorem affineLiftingAt_goodReductionLocus {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    affineLiftingAt d p (goodReductionLocus d p) =
      {C : Fin (2 * d + 2) → ℤ | ¬ ((p : ℤ) ∣ MvPolynomial.eval C (genericResultant d))} := by
  simpa [goodReductionLocus_def] using affineLiftingAt_notDivResLocus le_rfl (by omega) hp

/-! ### 2. Equations (4.1)–(4.5) for `π(𝒩_p^{(k)})` and `π(𝒢_p)` -/

/-- Equation (4.2): `π(𝒩_p^{(k)}) = # N̄_p^{(k)} / (p^{(2d+2)k} (1 - p^{-(2d+2)}))` for `1 ≤ k ≤ 2d`
(`v5_Submitted.tex:800-802`). -/
theorem localProjDensity_notDivResLocus {d p k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ 2 * d) (hp : p.Prime) :
    localProjDensity d p (notDivResLocus d p k) =
      (Nat.card (barNpk d p k) : ℝ) /
        ((p : ℝ) ^ ((2 * d + 2) * k) * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹)) := by
  rw [localProjDensity_eq_div (isDefinedByLocalConditionAt_notDivResLocus hk hp),
    notDivResLocus_eq_localConditionSet hp, localAffineDensity_localConditionSet hp hk,
    barAffineLifting_barNpkProj hk hkd hp, zpow_neg, zpow_natCast, div_div, Nat.cast_pow,
    ← pow_mul, mul_comm k (2 * d + 2)]

private lemma natCard_barNpk_one_eq_barGp (d p : ℕ) :
    Nat.card (barNpk d p 1) = Nat.card (barGp d p) := by
  let e₁ : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  let eVec : (Fin (2 * d + 2) → ZMod (p ^ 1)) ≃ (Fin (2 * d + 2) → ZMod p) :=
    Equiv.piCongrRight fun _ ↦ e₁.toEquiv
  refine Nat.card_congr (eVec.subtypeEquiv fun Q ↦ ?_)
  simp only [mem_barNpk_iff, mem_barGp_iff]
  have hev : e₁ (MvPolynomial.aeval Q (genericResultant d)) =
      MvPolynomial.aeval (eVec Q) (genericResultant d) := by
    change e₁.toRingHom (MvPolynomial.eval₂ (algebraMap ℤ (ZMod (p ^ 1))) Q (genericResultant d)) =
      MvPolynomial.eval₂ (algebraMap ℤ (ZMod p)) (fun i ↦ e₁.toRingHom (Q i)) (genericResultant d)
    rw [MvPolynomial.hom_eval₂,
      show e₁.toRingHom.comp (algebraMap ℤ (ZMod (p ^ 1))) = algebraMap ℤ (ZMod p) from
        RingHom.ext_int _ _]
  exact ⟨fun h0 heq ↦ h0 (e₁.injective (by rw [hev, heq, map_zero])),
    fun h0 heq ↦ h0 (by rw [← hev, heq, map_zero])⟩

/-- Equation (4.1): `π(𝒢_p) = # Ḡ_p / (p^{2d+2} - 1)` for `d ≥ 1` and prime `p`
(`v5_Submitted.tex:753-755`). -/
theorem localProjDensity_goodReductionLocus {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) :
    localProjDensity d p (goodReductionLocus d p) =
      (Nat.card (barGp d p) : ℝ) / ((p : ℝ) ^ (2 * d + 2) - 1) := by
  rw [goodReductionLocus_def, localProjDensity_notDivResLocus le_rfl (by omega) hp,
    natCard_barNpk_one_eq_barGp, mul_one]
  congr 1
  have hp_ne : (p : ℝ) ^ (2 * d + 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [mul_sub, mul_one, mul_inv_cancel₀ hp_ne]

/-- Monotonicity `𝒩_p^{(k₁)} ⊆ 𝒩_p^{(k₂)}` for `k₁ ≤ k₂`. -/
theorem notDivResLocus_mono {d p k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) :
    notDivResLocus d p k₁ ⊆ notDivResLocus d p k₂ :=
  fun _ ⟨hloc, hndvd⟩ ↦ ⟨hloc, fun hdvd ↦ hndvd ((pow_dvd_pow (p : ℤ) hk₁₂).trans hdvd)⟩

private lemma mul_natCard_barNpk_le {d p k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hp : p.Prime) :
    p ^ ((2 * d + 2) * (k₂ - k₁)) * Nat.card (barNpk d p k₁) ≤ Nat.card (barNpk d p k₂) := by
  have : NeZero (p ^ k₁) := ⟨pow_ne_zero k₁ hp.ne_zero⟩
  have : NeZero (p ^ k₂) := ⟨pow_ne_zero k₂ hp.ne_zero⟩
  let π := ZMod.castHom (pow_dvd_pow p hk₁₂) (ZMod (p ^ k₁))
  let liftCoord (x : ZMod (p ^ k₁)) (t : Fin (p ^ (k₂ - k₁))) : ZMod (p ^ k₂) :=
    ((x.val + p ^ k₁ * t.1 : ℕ) : ZMod (p ^ k₂))
  have hval (x : ZMod (p ^ k₁)) (t : Fin (p ^ (k₂ - k₁))) :
      (liftCoord x t).val = x.val + p ^ k₁ * t.1 := by
    refine ZMod.val_natCast_of_lt ?_
    have hx : x.val < p ^ k₁ := ZMod.val_lt x
    have hmul : p ^ k₁ * (t.1 + 1) ≤ p ^ k₁ * p ^ (k₂ - k₁) := Nat.mul_le_mul_left _ t.2
    have hpow : p ^ k₁ * p ^ (k₂ - k₁) = p ^ k₂ := by rw [← pow_add, Nat.add_sub_of_le hk₁₂]
    linarith
  have hcast (x : ZMod (p ^ k₁)) (t : Fin (p ^ (k₂ - k₁))) : π (liftCoord x t) = x := by
    simp only [liftCoord, π, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, map_add, map_mul, map_pow,
      map_natCast, ZMod.natCast_zmod_val]
    have hp0 : (p : ZMod (p ^ k₁)) ^ k₁ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hp0, zero_mul, add_zero]
  let φ : (Fin (2 * d + 2) → Fin (p ^ (k₂ - k₁))) × barNpk d p k₁ → barNpk d p k₂ :=
    fun ⟨t, x⟩ ↦ ⟨fun i ↦ liftCoord (x.1 i) (t i), fun h0 ↦ x.2 <| by
      have hhom : π (MvPolynomial.aeval (fun i ↦ liftCoord (x.1 i) (t i)) (genericResultant d)) =
          MvPolynomial.aeval x.1 (genericResultant d) := by
        change π (MvPolynomial.eval₂ (algebraMap ℤ (ZMod (p ^ k₂))) _ (genericResultant d)) = _
        rw [MvPolynomial.hom_eval₂,
          show π.comp (algebraMap ℤ (ZMod (p ^ k₂))) = algebraMap ℤ (ZMod (p ^ k₁)) from
            RingHom.ext_int _ _,
          show (fun i ↦ π (liftCoord (x.1 i) (t i))) = x.1 from funext fun i ↦ hcast (x.1 i) (t i)]
        rfl
      rw [← hhom, h0, map_zero]⟩
  have hinj : Function.Injective φ := by
    rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ heq
    have hx_eq : x₁ = x₂ := Subtype.ext <| funext fun i ↦ by
      have hi := congr_arg π (congr_fun (congr_arg Subtype.val heq) i)
      rwa [hcast, hcast] at hi
    subst hx_eq
    refine Prod.ext (funext fun i ↦ Fin.ext ?_) rfl
    have hi := congr_arg ZMod.val (congr_fun (congr_arg Subtype.val heq) i)
    rw [hval, hval] at hi
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k₁) (add_left_cancel hi)
  have hcard_dom : Nat.card ((Fin (2 * d + 2) → Fin (p ^ (k₂ - k₁))) × barNpk d p k₁) =
      p ^ ((2 * d + 2) * (k₂ - k₁)) * Nat.card (barNpk d p k₁) := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (2 * d + 2) → Fin (p ^ (k₂ - k₁))),
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    congr 1; rw [mul_comm]
  rw [← hcard_dom]
  exact Nat.card_le_card_of_injective φ hinj

/-- Equation (4.3): `π(𝒩_p^{(k₁)}) ≤ π(𝒩_p^{(k₂)})` for `1 ≤ k₁ ≤ k₂ ≤ 2d`
(`v5_Submitted.tex:803-807`). -/
theorem localProjDensity_notDivResLocus_mono {d p k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ 2 * d) (hp : p.Prime) :
    localProjDensity d p (notDivResLocus d p k₁) ≤
      localProjDensity d p (notDivResLocus d p k₂) := by
  rw [localProjDensity_notDivResLocus hk₁ (hk₁₂.trans hk₂) hp,
    localProjDensity_notDivResLocus (hk₁.trans hk₁₂) hk₂ hp]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hfac_pos : 0 < 1 - ((p : ℝ) ^ (2 * d + 2))⁻¹ := by
    have : ((p : ℝ) ^ (2 * d + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by omega))
    linarith
  have hd1 : 0 < (p : ℝ) ^ ((2 * d + 2) * k₁) * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹) := by positivity
  have hd2 : 0 < (p : ℝ) ^ ((2 * d + 2) * k₂) * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹) := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hle : (p : ℝ) ^ ((2 * d + 2) * (k₂ - k₁)) * (Nat.card (barNpk d p k₁) : ℝ) ≤
      (Nat.card (barNpk d p k₂) : ℝ) := by exact_mod_cast mul_natCard_barNpk_le hk₁₂ hp
  have hpow : (p : ℝ) ^ ((2 * d + 2) * k₂) =
      (p : ℝ) ^ ((2 * d + 2) * k₁) * (p : ℝ) ^ ((2 * d + 2) * (k₂ - k₁)) := by
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le hk₁₂]
  rw [hpow]
  nlinarith [hle, show (0 : ℝ) < (p : ℝ) ^ ((2 * d + 2) * k₁) by positivity]

/-- Equation (4.4): `π((𝒩_p^{(k₂)})') ≤ π((𝒩_p^{(k₁)})')` for `1 ≤ k₁ ≤ k₂ ≤ 2d`
(`v5_Submitted.tex:814-816`). -/
theorem localProjDensity_notDivResLocus_compl_antitone {d p k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ 2 * d) (hp : p.Prime) :
    localProjDensity d p (notDivResLocus d p k₂)ᶜ ≤
      localProjDensity d p (notDivResLocus d p k₁)ᶜ := by
  rw [localProjDensity_compl (isDefinedByLocalConditionAt_notDivResLocus (hk₁.trans hk₁₂) hp),
    localProjDensity_compl (isDefinedByLocalConditionAt_notDivResLocus hk₁ hp)]
  exact sub_le_sub_left (localProjDensity_notDivResLocus_mono hk₁ hk₁₂ hk₂ hp) 1

/-- Equation (4.5): `π((𝒩_p^{(k)})') ≤ # (N̄_p^{(k)})' / (p^{(2d+2)k} (1 - p^{-(2d+2)}))` for
`1 ≤ k ≤ 2d` (`v5_Submitted.tex:824-826`). -/
theorem localProjDensity_notDivResLocus_compl_le {d p k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ 2 * d)
    (hp : p.Prime) :
    localProjDensity d p (notDivResLocus d p k)ᶜ ≤
      (Nat.card (barNpkCompl d p k) : ℝ) /
        ((p : ℝ) ^ ((2 * d + 2) * k) * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hdef := (isDefinedByLocalConditionAt_notDivResLocus (d := d) hk hp).compl
  rw [localProjDensity_eq_div hdef, notDivResLocus_eq_localConditionSet hp,
    localConditionSet_compl hp, localAffineDensity_localConditionSet hp hk, zpow_neg, zpow_natCast,
    div_div, Nat.cast_pow, ← pow_mul, mul_comm k (2 * d + 2)]
  have hsub : barAffineLifting (barNpkProj d p k)ᶜ ⊆ barNpkCompl d p k := by
    rw [barAffineLifting_compl, barAffineLifting_barNpkProj hk hkd hp]
    intro Q ⟨_, hnot⟩
    simpa [barNpk, barNpkCompl] using hnot
  have hcard : Nat.card (barAffineLifting (barNpkProj d p k)ᶜ) ≤ Nat.card (barNpkCompl d p k) :=
    Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hden_pos : 0 < (p : ℝ) ^ ((2 * d + 2) * k) * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹) := by
    have : ((p : ℝ) ^ (2 * d + 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by omega))
    exact mul_pos (by positivity) (by linarith)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hden_pos.le

/-! ### 3. Lemma 4.8 and Corollary 4.9: bounds on `# Ḡ_p`, `# Ḡ_p'`, and `π(𝒢_p)` -/

/-- Lemma 4.8: for `d ≥ 2` and every prime `p`,
1. `p` divides both `# Ḡ_p` and `# Ḡ_p'`,
2. `p^2 ≤ # Ḡ_p'`,
3. `# Ḡ_p' ≤ 2 d p^{2d+1}` and `p^{2d+2} - 2 d p^{2d+1} ≤ # Ḡ_p`,
4. `p^2 ≤ # Ḡ_p`
(`v5_Submitted.tex:757-769`). -/
theorem card_barGp_and_compl_bounds {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    (p ∣ Nat.card (barGp d p) ∧ p ∣ Nat.card (barGpCompl d p)) ∧
      p ^ 2 ≤ Nat.card (barGpCompl d p) ∧
      (Nat.card (barGpCompl d p) ≤ 2 * d * p ^ (2 * d + 1) ∧
        (p : ℤ) ^ (2 * d + 2) - 2 * (d : ℤ) * (p : ℤ) ^ (2 * d + 1) ≤ (Nat.card (barGp d p) : ℤ)) ∧
      p ^ 2 ≤ Nat.card (barGp d p) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let r_p : MvPolynomial (Fin (2 * d + 2)) (ZMod p) :=
    (genericResultant d).map (Int.castRingHom (ZMod p))
  have heval_rp (Q : Fin (2 * d + 2) → ZMod p) :
      MvPolynomial.eval Q r_p = MvPolynomial.aeval Q (genericResultant d) := by
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def,
      RingHom.ext_int (Int.castRingHom (ZMod p)) (algebraMap ℤ (ZMod p))]
  have hdeg_le : r_p.totalDegree ≤ 2 * d :=
    (Finset.sup_le fun _ hs ↦ MvPolynomial.le_totalDegree
      (MvPolynomial.support_map_subset _ _ hs)).trans (totalDegree_genericResultant d).le
  have hdeg_lt : r_p.totalDegree < 2 * d + 2 := by omega
  let v₀ : Fin (2 * d + 2) → ZMod p := fun k ↦ if k.1 = d ∨ k.1 = d + 1 then 1 else 0
  have hv₀_eval : MvPolynomial.eval v₀ r_p = 1 := by
    let vInt : Fin (2 * d + 2) → ℤ := fun k ↦ if k.1 = d ∨ k.1 = d + 1 then 1 else 0
    have hv_eq : v₀ = fun k ↦ (vInt k : ZMod p) := by ext k; dsimp [v₀, vInt]; split_ifs <;> simp
    rw [heval_rp, hv_eq, aeval_intCast_zmod, eval_genericResultant_Xd_one, Int.cast_one]
  have hrp_ne : r_p ≠ 0 := fun h0 ↦ one_ne_zero (hv₀_eval.symm.trans (by simp [h0]))
  have hCompl_eq : Nat.card (barGpCompl d p) =
      Nat.card {Q : Fin (2 * d + 2) → ZMod p // MvPolynomial.eval Q r_p = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun Q ↦ by simp only [mem_barGpCompl_iff, heval_rp])
  have hsum : Nat.card (barGp d p) + Nat.card (barGpCompl d p) = p ^ (2 * d + 2) := by
    let F0 : Finset (Fin (2 * d + 2) → ZMod p) :=
      Finset.univ.filter fun Q ↦ MvPolynomial.aeval Q (genericResultant d) = 0
    let F1 : Finset (Fin (2 * d + 2) → ZMod p) :=
      Finset.univ.filter fun Q ↦ ¬ MvPolynomial.aeval Q (genericResultant d) = 0
    have hc0 : Nat.card (barGpCompl d p) = F0.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype F0 fun _ ↦ by
        dsimp [F0]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; rfl
    have hc1 : Nat.card (barGp d p) = F1.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype F1 fun _ ↦ by
        dsimp [F1]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; rfl
    rw [hc1, hc0, add_comm]
    have hf := Finset.card_filter_add_card_filter_not
      (fun Q : Fin (2 * d + 2) → ZMod p ↦ MvPolynomial.aeval Q (genericResultant d) = 0)
      (s := Finset.univ)
    rwa [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hf
  have hdvd_compl : p ∣ Nat.card (barGpCompl d p) := by
    rw [hCompl_eq]; exact warning_dvd_natCard_solutions hdeg_lt
  have hdvd_gp : p ∣ Nat.card (barGp d p) := by
    have hpow_dvd : p ∣ p ^ (2 * d + 2) := dvd_pow_self p (by omega)
    exact (Nat.dvd_add_left hdvd_compl).mp (hsum.symm ▸ hpow_dvd)
  have hge_compl : p ^ 2 ≤ Nat.card (barGpCompl d p) := by
    rw [hCompl_eq]
    have h0_root : MvPolynomial.eval 0 r_p = 0 := by
      rw [heval_rp]
      have hzero : (0 : Fin (2 * d + 2) → ZMod p) = fun _ ↦ (0 : ZMod p) * 0 := by ext; simp
      rw [hzero, isHomogeneous_aeval_smul (isHomogeneous_genericResultant d),
        zero_pow (by omega), zero_mul]
    calc p ^ 2 ≤ (Nat.card (ZMod p)) ^ (2 * d + 2 - r_p.totalDegree) := by
          rw [Nat.card_zmod]; exact Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ Nat.card {Q : Fin (2 * d + 2) → ZMod p // MvPolynomial.eval Q r_p = 0} :=
          warning_natCard_solutions_ge hdeg_lt ⟨0, h0_root⟩
  have hle_compl : Nat.card (barGpCompl d p) ≤ 2 * d * p ^ (2 * d + 1) := by
    rw [hCompl_eq]
    calc Nat.card {Q : Fin (2 * d + 2) → ZMod p // MvPolynomial.eval Q r_p = 0}
        ≤ r_p.totalDegree * (Nat.card (ZMod p)) ^ (2 * d + 2 - 1) :=
          natCard_solutions_le_totalDegree_mul_pow hrp_ne
      _ ≤ 2 * d * p ^ (2 * d + 1) := by
          rw [Nat.card_zmod, show 2 * d + 2 - 1 = 2 * d + 1 by omega]
          exact Nat.mul_le_mul_right _ hdeg_le
  have hge_gp_sub :
      (p : ℤ) ^ (2 * d + 2) - 2 * (d : ℤ) * (p : ℤ) ^ (2 * d + 1) ≤ (Nat.card (barGp d p) : ℤ) := by
    have hsum_z : (Nat.card (barGp d p) : ℤ) + (Nat.card (barGpCompl d p) : ℤ) =
        (p : ℤ) ^ (2 * d + 2) := by exact_mod_cast hsum
    have hle_z : (Nat.card (barGpCompl d p) : ℤ) ≤ 2 * (d : ℤ) * (p : ℤ) ^ (2 * d + 1) := by
      exact_mod_cast hle_compl
    linarith
  have hge_gp_sq : p ^ 2 ≤ Nat.card (barGp d p) := by
    let h₁ : MvPolynomial (Fin (2 * d + 2)) (ZMod p) := r_p - 1
    have hh₁_deg : h₁.totalDegree ≤ 2 * d := by
      dsimp [h₁]; rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le hdeg_le (by rw [MvPolynomial.totalDegree_neg]; simp))
    have hh₁_lt : h₁.totalDegree < 2 * d + 2 := by omega
    have hv₀_h₁ : MvPolynomial.eval v₀ h₁ = 0 := by simp [h₁, hv₀_eval]
    let emb : {Q : Fin (2 * d + 2) → ZMod p // MvPolynomial.eval Q h₁ = 0} → barGp d p :=
      fun x ↦ ⟨x.1, by
        rw [mem_barGp_iff, ← heval_rp]
        have hx := x.2; simp only [h₁, map_sub, map_one, sub_eq_zero] at hx
        rw [hx]; exact one_ne_zero⟩
    have hinj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    calc p ^ 2 ≤ (Nat.card (ZMod p)) ^ (2 * d + 2 - h₁.totalDegree) := by
          rw [Nat.card_zmod]; exact Nat.pow_le_pow_right hp.pos (by omega)
      _ ≤ Nat.card {Q : Fin (2 * d + 2) → ZMod p // MvPolynomial.eval Q h₁ = 0} :=
          warning_natCard_solutions_ge hh₁_lt ⟨v₀, hv₀_h₁⟩
      _ ≤ Nat.card (barGp d p) := Nat.card_le_card_of_injective emb hinj
  exact ⟨⟨hdvd_gp, hdvd_compl⟩, hge_compl, ⟨hle_compl, hge_gp_sub⟩, hge_gp_sq⟩

/-- Corollary 4.9(1): `1 / p^{2d} ≤ π(𝒢_p)` for `d ≥ 2` and every prime `p`
(`v5_Submitted.tex:774`). -/
theorem localProjDensity_goodReductionLocus_ge_inv_pow {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    (1 : ℝ) / (p : ℝ) ^ (2 * d) ≤ localProjDensity d p (goodReductionLocus d p) := by
  rw [localProjDensity_goodReductionLocus (by omega) hp]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hden_pos : 0 < (p : ℝ) ^ (2 * d + 2) - 1 := sub_pos.mpr (one_lt_pow₀ hp1 (by omega))
  have hgp : ((p : ℝ) ^ 2) ≤ (Nat.card (barGp d p) : ℝ) := by
    exact_mod_cast (card_barGp_and_compl_bounds hd hp).2.2.2
  calc (1 : ℝ) / (p : ℝ) ^ (2 * d)
      = (p : ℝ) ^ 2 / (p : ℝ) ^ (2 * d + 2) := by
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [pow_add]; field_simp [hp_ne]
    _ ≤ (p : ℝ) ^ 2 / ((p : ℝ) ^ (2 * d + 2) - 1) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
    _ ≤ (Nat.card (barGp d p) : ℝ) / ((p : ℝ) ^ (2 * d + 2) - 1) :=
        div_le_div_of_nonneg_right hgp hden_pos.le

/-- Corollary 4.9(2): `(p^{2d+2} - 2 d p^{2d+1}) / (p^{2d+2} - 1) ≤ π(𝒢_p)` for `d ≥ 2` and every
prime `p`, and `1 - 2 d / p ≤ π(𝒢_p)` whenever `2d < p`
(`v5_Submitted.tex:775`). -/
theorem localProjDensity_goodReductionLocus_ge_sub {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) :
    ((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
        ((p : ℝ) ^ (2 * d + 2) - 1) ≤
      localProjDensity d p (goodReductionLocus d p) ∧
    (2 * d < p → 1 - (2 * (d : ℝ)) / (p : ℝ) ≤ localProjDensity d p (goodReductionLocus d p)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hden_pos : 0 < (p : ℝ) ^ (2 * d + 2) - 1 := sub_pos.mpr (one_lt_pow₀ hp1 (by omega))
  have hsub_z := (card_barGp_and_compl_bounds hd hp).2.2.1.2
  have hsub_r : (p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1) ≤
      (Nat.card (barGp d p) : ℝ) := by exact_mod_cast hsub_z
  have h1 : ((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
      ((p : ℝ) ^ (2 * d + 2) - 1) ≤ localProjDensity d p (goodReductionLocus d p) := by
    rw [localProjDensity_goodReductionLocus (by omega) hp]
    exact div_le_div_of_nonneg_right hsub_r hden_pos.le
  refine ⟨h1, fun hdp ↦ ?_⟩
  have hdp_r : 2 * (d : ℝ) < (p : ℝ) := by exact_mod_cast hdp
  have hnum_nn : 0 ≤ (p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1) := by
    have : (p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1) =
        (p : ℝ) ^ (2 * d + 1) * ((p : ℝ) - 2 * (d : ℝ)) := by ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  refine le_trans ?_ h1
  calc 1 - (2 * (d : ℝ)) / (p : ℝ)
      = ((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) / (p : ℝ) ^ (2 * d + 2) := by
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have : (p : ℝ) ^ (2 * d + 2) = (p : ℝ) ^ (2 * d + 1) * (p : ℝ) := pow_succ _ _
        field_simp [hp_ne]; ring
    _ ≤ ((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
          ((p : ℝ) ^ (2 * d + 2) - 1) :=
        div_le_div_of_nonneg_left hnum_nn hden_pos (by linarith)

/-! ### 4. Propositions 4.11 and 4.13: singular mod-`p` zeros and `γ₂ / p^2` tail bound -/

/-- For `d ≥ 1` and every variable `i`, `genericResultant d` and its `i`-th partial derivative are
coprime over `ℚ` (`v5_Submitted.tex:848-849`). -/
theorem isRelPrime_genericResultant_pderiv {d : ℕ} (hd : 1 ≤ d) (i : Fin (2 * d + 2)) :
    IsRelPrime ((genericResultant d).map (Int.castRingHom ℚ))
      ((MvPolynomial.pderiv i (genericResultant d)).map (Int.castRingHom ℚ)) := by
  refine isRelPrime_of_irreducible_of_totalDegree_lt (irreducible_genericResultant_rat hd)
    (pderiv_genericResultant_ne_zero hd i) ?_
  rw [totalDegree_pderiv_genericResultant hd i, totalDegree_genericResultant d]
  omega

/-- Proposition 4.11: for `d ≥ 1`, there exists `γ₁ > 0` (depending only on `d`) such that for
every variable `i` and every prime `p`, `# {P ∈ 𝔽_p^{2d+2} | 𝔯(P) = 𝔰_i(P) = 0} ≤ γ₁ p^{2d}`
(`v5_Submitted.tex:843-854`). -/
theorem exists_pos_common_zeros_genericResultant_pderiv_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ (i : Fin (2 * d + 2)) (p : ℕ), p.Prime →
      (Nat.card {P : Fin (2 * d + 2) → ZMod p |
        MvPolynomial.aeval P (genericResultant d) = 0 ∧
          MvPolynomial.aeval P (MvPolynomial.pderiv i (genericResultant d)) = 0} : ℝ) ≤
        γ₁ * (p : ℝ) ^ (2 * d) := by
  have hex (i : Fin (2 * d + 2)) :=
    natCard_common_zeros_of_isRelPrime (m := 2 * d + 2) (by omega)
      (isRelPrime_genericResultant_pderiv hd i)
  choose C hC_pos hC_bd using hex
  let C_max : ℕ := Finset.univ.sup' Finset.univ_nonempty C
  have hC_max_pos : 0 < C_max :=
    lt_of_lt_of_le (hC_pos ⟨0, by omega⟩) (Finset.le_sup' C (Finset.mem_univ _))
  refine ⟨(C_max : ℝ), Nat.cast_pos.mpr hC_max_pos, fun i p hp ↦ ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hbd := hC_bd i p hp
  rw [show 2 * d + 2 - 2 = 2 * d by omega] at hbd
  have hle : C i * p ^ (2 * d) ≤ C_max * p ^ (2 * d) :=
    Nat.mul_le_mul_right _ (Finset.le_sup' C (Finset.mem_univ i))
  exact_mod_cast hbd.trans hle

private lemma card_lifts_mod_sq_eq {p n : ℕ} [Fact p.Prime] (α : Fin n → ZMod p) :
    (Finset.univ.filter fun β : Fin n → ZMod (p ^ 2) ↦
      (fun j ↦ ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (β j)) = α).card =
      p ^ n := by
  have hp : p.Prime := Fact.out
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let lift1 (a t : ZMod p) : ZMod (p ^ 2) := ((a.val + p * t.val : ℕ) : ZMod (p ^ 2))
  have hval (a t : ZMod p) : (lift1 a t).val = a.val + p * t.val := by
    refine ZMod.val_natCast_of_lt ?_
    have ha : a.val < p := ZMod.val_lt a
    have hm : p * (t.val + 1) ≤ p * p := Nat.mul_le_mul_left p (ZMod.val_lt t)
    linarith [sq p]
  have hπ (a t : ZMod p) : π (lift1 a t) = a := by
    simp only [lift1, π, Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
  have hcard_univ : (Finset.univ : Finset (Fin n → ZMod p)).card = p ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← hcard_univ]
  symm
  refine Finset.card_bij (fun t _ j ↦ lift1 (α j) (t j))
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun j ↦ hπ (α j) (t j)⟩)
    (fun t₁ _ t₂ _ h12 ↦ funext fun j ↦ ZMod.val_injective p <| by
      have hj := congr_arg ZMod.val (congr_fun h12 j); rw [hval, hval] at hj
      exact Nat.eq_of_mul_eq_mul_left hp.pos (add_left_cancel hj))
    (fun β hβ ↦ by
      have hβα := (Finset.mem_filter.mp hβ).2
      refine ⟨fun j ↦ ((β j).val / p : ℕ), Finset.mem_univ _, funext fun j ↦ ?_⟩
      have hαj : α j = ((β j).val : ZMod p) := by
        rw [← congr_fun hβα j]; conv_lhs => rw [← ZMod.natCast_zmod_val (β j)]
        rw [map_natCast]
      have hdiv_lt : (β j).val / p < p := Nat.div_lt_of_lt_mul (sq p ▸ ZMod.val_lt (β j))
      exact ZMod.val_injective (p ^ 2) <| by
        rw [hval, hαj, ZMod.val_natCast, ZMod.val_natCast_of_lt hdiv_lt, Nat.mod_add_div])

/-- Proposition 4.13: for `d ≥ 2`, there exists `γ₂ > 0` (depending only on `d`) such that for all
`2 ≤ k ≤ 2d` and every prime `p`, `π((𝒩_p^{(k)})') ≤ γ₂ / p^2`
(`v5_Submitted.tex:884-899`). -/
theorem exists_pos_localProjDensity_notDivResLocus_compl_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ γ₂ : ℝ, 0 < γ₂ ∧ ∀ (k p : ℕ), 2 ≤ k → k ≤ 2 * d → p.Prime →
      localProjDensity d p (notDivResLocus d p k)ᶜ ≤ γ₂ / (p : ℝ) ^ 2 := by
  classical
  obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ :=
    exists_pos_common_zeros_genericResultant_pderiv_le (d := d) (by omega)
  refine ⟨2 * (γ₁ + 2 * (d : ℝ)), by positivity, fun k p hk2 hkd hp ↦ ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  refine (localProjDensity_notDivResLocus_compl_antitone (by decide : 1 ≤ 2) hk2 hkd hp).trans ?_
  refine (localProjDensity_notDivResLocus_compl_le (by decide : 1 ≤ 2) (by omega) hp).trans ?_
  let i₀ : Fin (2 * d + 2) := ⟨0, by omega⟩
  let 𝔯 := genericResultant d
  let 𝔰 := MvPolynomial.pderiv i₀ 𝔯
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let red (β : Fin (2 * d + 2) → ZMod (p ^ 2)) : Fin (2 * d + 2) → ZMod p := fun j ↦ π (β j)
  let T₂ : Finset (Fin (2 * d + 2) → ZMod (p ^ 2)) :=
    Finset.univ.filter fun β ↦ MvPolynomial.aeval β 𝔯 = 0
  let S₁ : Finset (Fin (2 * d + 2) → ZMod p) :=
    Finset.univ.filter fun α ↦ MvPolynomial.aeval α 𝔯 = 0 ∧ MvPolynomial.aeval α 𝔰 = 0
  let S₂ : Finset (Fin (2 * d + 2) → ZMod p) :=
    Finset.univ.filter fun α ↦ MvPolynomial.aeval α 𝔯 = 0 ∧ MvPolynomial.aeval α 𝔰 ≠ 0
  have hred_mem : ∀ β ∈ T₂, red β ∈ S₁ ∪ S₂ := fun β hβ ↦ by
    have hβ0 : MvPolynomial.aeval β 𝔯 = 0 := (Finset.mem_filter.mp hβ).2
    have hα0 : MvPolynomial.aeval (red β) 𝔯 = 0 := by
      have hhom : π (MvPolynomial.aeval β 𝔯) = MvPolynomial.aeval (red β) 𝔯 := by
        change π (MvPolynomial.eval₂ (algebraMap ℤ (ZMod (p ^ 2))) β 𝔯) = _
        rw [MvPolynomial.hom_eval₂,
          show π.comp (algebraMap ℤ (ZMod (p ^ 2))) = algebraMap ℤ (ZMod p) from
            RingHom.ext_int _ _]
        rfl
      rw [← hhom, hβ0, map_zero]
    by_cases hs : MvPolynomial.aeval (red β) 𝔰 = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0, hs⟩)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun α h1 h2 ↦
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hpart : T₂.card =
      (∑ α ∈ S₁, (T₂.filter fun β ↦ red β = α).card) +
        ∑ α ∈ S₂, (T₂.filter fun β ↦ red β = α).card := by
    rw [← Finset.sum_union hdisj, ← Finset.card_eq_sum_card_fiberwise (f := red) (t := S₁ ∪ S₂)]
    exact fun β hβ ↦ Finset.mem_coe.mpr (hred_mem β hβ)
  have hsum₁ : (∑ α ∈ S₁, (T₂.filter fun β ↦ red β = α).card : ℝ) ≤
      γ₁ * (p : ℝ) ^ (4 * d + 2) := by
    have hfib (α : Fin (2 * d + 2) → ZMod p) :
        (T₂.filter fun β ↦ red β = α).card ≤ p ^ (2 * d + 2) := by
      rw [← card_lifts_mod_sq_eq α]
      exact Finset.card_le_card fun β hβ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2⟩
    have hnat : ∑ α ∈ S₁, (T₂.filter fun β ↦ red β = α).card ≤ S₁.card * p ^ (2 * d + 2) := by
      calc ∑ α ∈ S₁, (T₂.filter fun β ↦ red β = α).card
          ≤ ∑ _α ∈ S₁, p ^ (2 * d + 2) := Finset.sum_le_sum fun α _ ↦ hfib α
        _ = S₁.card * p ^ (2 * d + 2) := by rw [Finset.sum_const, smul_eq_mul]
    have hS₁_card : (S₁.card : ℝ) ≤ γ₁ * (p : ℝ) ^ (2 * d) := by
      have heq : S₁.card = Nat.card {P : Fin (2 * d + 2) → ZMod p |
          MvPolynomial.aeval P 𝔯 = 0 ∧ MvPolynomial.aeval P 𝔰 = 0} := by
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_of_subtype S₁ fun _ ↦ by
          dsimp [S₁]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]).symm
      rw [heq]; exact hγ₁ i₀ p hp
    calc (∑ α ∈ S₁, (T₂.filter fun β ↦ red β = α).card : ℝ)
        ≤ (S₁.card : ℝ) * (p : ℝ) ^ (2 * d + 2) := by exact_mod_cast hnat
      _ ≤ (γ₁ * (p : ℝ) ^ (2 * d)) * (p : ℝ) ^ (2 * d + 2) :=
          mul_le_mul_of_nonneg_right hS₁_card (by positivity)
      _ = γ₁ * (p : ℝ) ^ (4 * d + 2) := by rw [mul_assoc, ← pow_add]; ring_nf
  have hsum₂ : (∑ α ∈ S₂, (T₂.filter fun β ↦ red β = α).card : ℝ) ≤
      2 * (d : ℝ) * (p : ℝ) ^ (4 * d + 2) := by
    have hfib : ∀ α ∈ S₂, (T₂.filter fun β ↦ red β = α).card = p ^ (2 * d + 1) := fun α hα ↦ by
      obtain ⟨hα_r, hα_s⟩ := (Finset.mem_filter.mp hα).2
      have hhen := natCard_hensel_lifts_int (by decide : 1 ≤ 2) 𝔯 α hα_r ⟨i₀, hα_s⟩
      rw [show (2 * d + 2 - 1) * (2 - 1) = 2 * d + 1 by omega] at hhen
      rw [← hhen, Nat.card_eq_fintype_card]
      exact (Fintype.card_of_subtype (T₂.filter fun β ↦ red β = α) fun β ↦ by
        dsimp [T₂, red, π]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, and_comm]).symm
    have hS₂_le : S₂.card ≤ 2 * d * p ^ (2 * d + 1) := by
      let F0 : Finset (Fin (2 * d + 2) → ZMod p) :=
        Finset.univ.filter fun α ↦ MvPolynomial.aeval α 𝔯 = 0
      have hsub : S₂ ⊆ F0 := fun α hα ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.1⟩
      have hcard_compl : F0.card = Nat.card (barGpCompl d p) := by
        rw [Nat.card_eq_fintype_card]
        exact (Fintype.card_of_subtype F0 fun _ ↦ by
          dsimp [F0]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; rfl).symm
      exact (Finset.card_le_card hsub).trans
        (le_of_eq_of_le hcard_compl (card_barGp_and_compl_bounds hd hp).2.2.1.1)
    have hnat : ∑ α ∈ S₂, (T₂.filter fun β ↦ red β = α).card ≤ 2 * d * p ^ (4 * d + 2) := by
      calc ∑ α ∈ S₂, (T₂.filter fun β ↦ red β = α).card
          = ∑ _α ∈ S₂, p ^ (2 * d + 1) := Finset.sum_congr rfl hfib
        _ = S₂.card * p ^ (2 * d + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * d * p ^ (2 * d + 1)) * p ^ (2 * d + 1) := Nat.mul_le_mul_right _ hS₂_le
        _ = 2 * d * p ^ (4 * d + 2) := by rw [mul_assoc, ← pow_add]; ring_nf
    exact_mod_cast hnat
  have hT₂_card : Nat.card (barNpkCompl d p 2) = T₂.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype T₂ fun _ ↦ by
      dsimp [T₂]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; rfl
  have hnum_le : (Nat.card (barNpkCompl d p 2) : ℝ) ≤
      (γ₁ + 2 * (d : ℝ)) * (p : ℝ) ^ (4 * d + 2) := by
    rw [hT₂_card, hpart, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]; linarith
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpow_ge : (2 : ℝ) ≤ (p : ℝ) ^ (2 * d + 2) :=
    hp2.trans (le_self_pow₀ (by linarith) (by omega))
  have hfac_ge : (1 : ℝ) / 2 ≤ 1 - ((p : ℝ) ^ (2 * d + 2))⁻¹ := by
    have : ((p : ℝ) ^ (2 * d + 2))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ zero_lt_two hpow_ge
    linarith
  have hden_pos : 0 < (p : ℝ) ^ ((2 * d + 2) * 2) * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹) :=
    mul_pos (by positivity) (by linarith)
  calc (Nat.card (barNpkCompl d p 2) : ℝ) /
        ((p : ℝ) ^ ((2 * d + 2) * 2) * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹))
      ≤ ((γ₁ + 2 * (d : ℝ)) * (p : ℝ) ^ (4 * d + 2)) /
          ((p : ℝ) ^ ((2 * d + 2) * 2) * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹)) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = (γ₁ + 2 * (d : ℝ)) / ((p : ℝ) ^ 2 * (1 - ((p : ℝ) ^ (2 * d + 2))⁻¹)) := by
        have hp_pow_ne : (p : ℝ) ^ (4 * d + 2) ≠ 0 := by positivity
        have hden_eq : (p : ℝ) ^ ((2 * d + 2) * 2) = (p : ℝ) ^ (4 * d + 2) * (p : ℝ) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [hden_eq, mul_assoc, mul_comm ((p : ℝ) ^ (4 * d + 2))]
        exact mul_div_mul_right _ _ hp_pow_ne
    _ ≤ (γ₁ + 2 * (d : ℝ)) / ((p : ℝ) ^ 2 * (1 / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hfac_ge (by positivity))
    _ = 2 * (γ₁ + 2 * (d : ℝ)) / (p : ℝ) ^ 2 := by ring

end Papers.arxiv_2408_15648
