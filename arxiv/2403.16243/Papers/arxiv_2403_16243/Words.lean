module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16243.DualGrowthProb
public import Papers.arxiv_2403_16243.Operators

import all Papers.arxiv_2403_16243.DualGrowthBase
import all Papers.arxiv_2403_16243.Operators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# `$qt$`RS for Words: Commutation Relation, Probabilistic Bijection, and Insertion

This module formalizes Section 7 of Frieden and Schreier-Aigner (`arXiv:2403.16243`) under
standard Lean axioms:

- Single-cell comparison between `φ_{ρ/μ}` and `φ*_{ρ/μ}` (`phiSkew_eq_phiStarSkew_of_card_le_one`),
  weighted sets `DSetRS` and `USetRS`, the restricted `(q, t)`-down operator `qtResDownOp`, and
  **Theorem 7.1** (`qtResDownOp_comp_qtUpOp`):
  `D_{q, t} U_x(q, t) = U_x(q, t) D_{q, t} + ((1 - t) / (1 - q)) x U_x(q, t)`.
- Restriction of `qtRSK*` to column-sparse `{0, 1}`-matrices (`WordMatrix`) and pairs of bounded
  SSYTs with partial SYT recording tableaux (`IsPartialSYT`, `BoundedWordPair`), transposition of
  dual partial SYTs (`partialSYTOfDual`, `phiTableau_partialSYTOfDual`), **Corrected Corollary 7.2**
  (`qrstWordProbBijection`), the squarefree-in-`y` Macdonald Cauchy identity
  (`macdonald_cauchy_squarefree`), the `q, t → 0` and `q, t → ∞` limits (`tendsto_qrstWord_zero`,
  `tendsto_qrstWord_atTop`), and the explicit `1 × 1` counterexample to the literal matrix weight
  of the source statement (`cor72_literal_weight_counterexample`).
- Single-letter probabilistic insertion (**Definition 7.3**, `qrstInsertProb`) and its sum-to-one
  identity (`sum_qrstInsertProb_eq_one`).
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators Topology
open Finset Filter Set

/-- Local decidable equality on `YoungDiagram`. -/
local instance instDecidableEqYDW : DecidableEq YoungDiagram := decidableEqYD

/-! ### 1. Single-Cell Strip Lemmas and Restricted `(q, t)`-Down Operator (Theorem 7.1) -/

section RestrictedDownOp

private theorem card_le_card_yd {a b : YoungDiagram} (h : a ≤ b) : a.card ≤ b.card :=
  Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr h)

private theorem eq_of_le_of_card_le {mu rho : YoungDiagram} (hle : mu ≤ rho)
    (hcard : rho.card ≤ mu.card) : mu = rho :=
  YoungDiagram.ext (Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr hle) hcard)

private theorem interlacedBy_refl (d : YoungDiagram) : d.InterlacedBy d :=
  YoungDiagram.interlacedBy_iff.mpr fun i ↦ ⟨d.rowLen_anti _ _ (Nat.le_succ i), le_rfl⟩

private theorem interlacedBy_of_le_of_card_diff_le_one {mu rho : YoungDiagram} (hle : mu ≤ rho)
    (hcard : rho.card - mu.card ≤ 1) : rho.InterlacedBy mu := by
  have hsdiff : (rho.cells \ mu.cells).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle)]; exact hcard
  rw [YoungDiagram.interlacedBy_iff]
  intro i
  refine ⟨?_, YoungDiagram.rowLen_le_of_le hle i⟩
  by_contra hlt; push Not at hlt
  have h2 : (i + 1, mu.rowLen i) ∈ rho := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
  have h1 : (i, mu.rowLen i) ∈ rho := rho.up_left_mem (Nat.le_succ i) le_rfl h2
  have hn1 : (i, mu.rowLen i) ∉ mu := by simp [YoungDiagram.mem_iff_lt_rowLen]
  have hn2 : (i + 1, mu.rowLen i) ∉ mu := fun hm ↦ hn1 (mu.up_left_mem (Nat.le_succ i) le_rfl hm)
  have heq := Finset.card_le_one.mp hsdiff (i, mu.rowLen i)
    (Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr h1,
      fun h ↦ hn1 ((YoungDiagram.mem_cells _).mp h)⟩)
    (i + 1, mu.rowLen i)
    (Finset.mem_sdiff.mpr ⟨(YoungDiagram.mem_cells _).mpr h2,
      fun h ↦ hn2 ((YoungDiagram.mem_cells _).mp h)⟩)
  have := congrArg Prod.fst heq; omega

private theorem isVerticalStrip_of_le_of_card_diff_le_one {mu rho : YoungDiagram} (hle : mu ≤ rho)
    (hcard : rho.card - mu.card ≤ 1) : rho.IsVerticalStrip mu := by
  rw [YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose]
  refine interlacedBy_of_le_of_card_diff_le_one (YoungDiagram.transpose_mono hle) ?_
  simpa only [YoungDiagram.card_transpose] using hcard

private theorem boundedSSYT_ext_of_subShape_eq {n : ℕ} {lam : YoungDiagram}
    {T₁ T₂ : TauCeti.BoundedSSYT n lam}
    (h : ∀ k : Fin (n + 1), subShape T₁ k.1 = subShape T₂ k.1) : T₁ = T₂ := by
  refine Subtype.ext (SemistandardYoungTableau.ext fun r c ↦ ?_)
  by_cases hmem : (r, c) ∈ lam
  · have hle : ∀ {S₁ S₂ : TauCeti.BoundedSSYT n lam},
        (∀ k : Fin (n + 1), subShape S₁ k.1 = subShape S₂ k.1) →
        S₁.1 r c < n → S₂.1 r c ≤ S₁.1 r c := fun {S₁ S₂} h' hs1 ↦ by
      have hm : (r, c) ∈ subShape S₁ (S₁.1 r c + 1) :=
        mem_subShape.mpr ⟨hmem, Nat.lt_succ_self _⟩
      rw [h' ⟨S₁.1 r c + 1, Nat.succ_lt_succ hs1⟩, mem_subShape] at hm
      dsimp only at hm; omega
    exact le_antisymm
      (hle (fun k ↦ (h k).symm) (TauCeti.BoundedSSYT.entry_lt T₂ hmem))
      (hle h (TauCeti.BoundedSSYT.entry_lt T₁ hmem))
  · rw [T₁.1.zeros hmem, T₂.1.zeros hmem]

/-- Comparison of `φ_{ρ/μ}` and `φ*_{ρ/μ}` when `μ ⊆ ρ` and `|ρ / μ| ≤ 1`: they coincide when
`μ = ρ`, and differ by `(1 - t) / (1 - q)` when `|ρ / μ| = 1`. -/
theorem phiSkew_eq_phiStarSkew_of_card_le_one {K : Type*} [Field K] (q t : K)
    {rho mu : YoungDiagram} (hle : mu ≤ rho) (hcard : rho.card - mu.card ≤ 1) :
    phiSkew q t rho mu =
      (if mu = rho then 1 else (1 - t) / (1 - q)) * phiStarSkew q t rho mu := by
  have hle_c : mu.card ≤ rho.card := card_le_card_yd hle
  by_cases heq : mu = rho
  · subst heq; simp [phiSkew_self, phiStarSkew_self]
  · simp only [heq, ↓reduceIte]
    have hlt : mu.card < rho.card := lt_of_le_of_ne hle_c fun hc ↦
      heq (eq_of_le_of_card_le hle hc.ge)
    exact phiSkew_eq_of_covBy q t hle (by omega)

/-- The finite set `𝒟^{(k, l)}(λ, ρ) = {μ ≺ λ, ρ : |λ/μ| = k, |ρ/μ| = l}`. -/
noncomputable def DSetRS (lam rho : YoungDiagram) (k l : ℕ) : Finset YoungDiagram := by
  classical
  exact (horizSubStrips lam k).filter fun mu ↦ rho.InterlacedBy mu ∧ rho.card - mu.card = l

/-- The finite set `𝒰^{(k, l)}(λ, ρ) = {ν ≻ λ, ρ : |ν/ρ| = k, |ν/λ| = l}`. -/
noncomputable def USetRS (lam rho : YoungDiagram) (k l : ℕ) : Finset YoungDiagram := by
  classical
  exact (horizSuperStrips rho k).filter fun nu ↦ nu.InterlacedBy lam ∧ nu.card - lam.card = l

/-- Membership characterization for `DSetRS`. -/
@[simp]
theorem mem_DSetRS {lam rho mu : YoungDiagram} {k l : ℕ} :
    mu ∈ DSetRS lam rho k l ↔
      lam.InterlacedBy mu ∧ rho.InterlacedBy mu ∧
        lam.card - mu.card = k ∧ rho.card - mu.card = l := by
  classical
  simp only [DSetRS, Finset.mem_filter, mem_horizSubStrips]; tauto

/-- Membership characterization for `USetRS`. -/
@[simp]
theorem mem_USetRS {lam rho nu : YoungDiagram} {k l : ℕ} :
    nu ∈ USetRS lam rho k l ↔
      nu.InterlacedBy lam ∧ nu.InterlacedBy rho ∧
        nu.card - rho.card = k ∧ nu.card - lam.card = l := by
  classical
  simp only [USetRS, Finset.mem_filter, mem_horizSuperStrips]; tauto

/-- Restricted local weight `ω^{RS}_{λ, ρ}(μ) = ψ_{λ/μ}(q, t) φ_{ρ/μ}(q, t)`. -/
def omegaRS {K : Type*} [Field K] (q t : K) (lam rho mu : YoungDiagram) : K :=
  psiSkew q t lam mu * phiSkew q t rho mu

/-- Restricted local weight `ω̄^{RS}_{λ, ρ}(ν) = ψ_{ν/ρ}(q, t) φ_{ν/λ}(q, t)`. -/
def omegaBarRS {K : Type*} [Field K] (q t : K) (lam rho nu : YoungDiagram) : K :=
  psiSkew q t nu rho * phiSkew q t nu lam

/-- Defining formula for `omegaRS`. -/
theorem omegaRS_def {K : Type*} [Field K] (q t : K) (lam rho mu : YoungDiagram) :
    omegaRS q t lam rho mu = psiSkew q t lam mu * phiSkew q t rho mu := (rfl)

/-- Defining formula for `omegaBarRS`. -/
theorem omegaBarRS_def {K : Type*} [Field K] (q t : K) (lam rho nu : YoungDiagram) :
    omegaBarRS q t lam rho nu = psiSkew q t nu rho * phiSkew q t nu lam := (rfl)

private theorem DSetRS_eq_DSet_of_le_one {lam rho : YoungDiagram} {k l m : ℕ} (hl : l ≤ 1)
    (hk : lam.card - (lam ⊓ rho).card + m = k) (hr : rho.card - (lam ⊓ rho).card + m = l) :
    DSetRS lam rho k l = DSet lam rho m := by
  have hil := card_le_card_yd (inf_le_left : lam ⊓ rho ≤ lam)
  have hir := card_le_card_yd (inf_le_right : lam ⊓ rho ≤ rho)
  ext mu
  simp only [mem_DSetRS, mem_DSet]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hinf : mu ≤ lam ⊓ rho := le_inf h1.le h2.le
    have hle_i := card_le_card_yd hinf
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)]
    change lam.InterlacedBy mu ∧ rho.IsVerticalStrip mu ∧ (lam ⊓ rho).card - mu.card = m
    exact ⟨h1, isVerticalStrip_of_le_of_card_diff_le_one h2.le (by omega), by omega⟩
  · rintro ⟨h1, h2, h3⟩
    have hinf : mu ≤ lam ⊓ rho := le_inf h1.le h2.le
    have hle_i := card_le_card_yd hinf
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hinf)] at h3
    change (lam ⊓ rho).card - mu.card = m at h3
    exact ⟨h1, interlacedBy_of_le_of_card_diff_le_one h2.le (by omega), by omega, by omega⟩

private theorem USetRS_eq_USet_of_le_one {lam rho : YoungDiagram} {k l m : ℕ} (hl : l ≤ 1)
    (hk : (lam ⊔ rho).card - rho.card + m = k) (hr : (lam ⊔ rho).card - lam.card + m = l) :
    USetRS lam rho k l = USet lam rho m := by
  have hsl := card_le_card_yd (le_sup_left : lam ≤ lam ⊔ rho)
  have hsr := card_le_card_yd (le_sup_right : rho ≤ lam ⊔ rho)
  ext nu
  simp only [mem_USetRS, mem_USet]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hsup : lam ⊔ rho ≤ nu := sup_le h1.le h2.le
    have hle_s := card_le_card_yd hsup
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)]
    change nu.IsVerticalStrip lam ∧ nu.InterlacedBy rho ∧ nu.card - (lam ⊔ rho).card = m
    exact ⟨isVerticalStrip_of_le_of_card_diff_le_one h1.le (by omega), h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    have hsup : lam ⊔ rho ≤ nu := sup_le h1.le h2.le
    have hle_s := card_le_card_yd hsup
    rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hsup)] at h3
    change nu.card - (lam ⊔ rho).card = m at h3
    exact ⟨interlacedBy_of_le_of_card_diff_le_one h1.le (by omega), h2, by omega, by omega⟩

/-- Weighted-set identity underlying the restricted `(q, t)`-down commutation relation:
for generic `(q, t)`,
`∑_{ν ∈ 𝒰^{(k+1, 1)}(λ, ρ)} ω̄^{RS}(ν) = ∑_{μ ∈ 𝒟^{(k+1, 1)}(λ, ρ)} ω^{RS}(μ) +
 ((1 - t) / (1 - q)) ∑_{μ ∈ 𝒟^{(k, 0)}(λ, ρ)} ω^{RS}(μ)`. -/
theorem sum_omegaBarRS_eq {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (k : ℕ) :
    ∑ nu ∈ USetRS lam rho (k + 1) 1, omegaBarRS q t lam rho nu =
      ∑ mu ∈ DSetRS lam rho (k + 1) 1, omegaRS q t lam rho mu +
        ((1 - t) / (1 - q)) * ∑ mu ∈ DSetRS lam rho k 0, omegaRS q t lam rho mu := by
  have hcard_si : (lam ⊔ rho).card + (lam ⊓ rho).card = lam.card + rho.card :=
    Finset.card_union_add_card_inter lam.cells rho.cells
  have hle_sl := card_le_card_yd (le_sup_left : lam ≤ lam ⊔ rho)
  have hle_sr := card_le_card_yd (le_sup_right : rho ≤ lam ⊔ rho)
  have hle_il := card_le_card_yd (inf_le_left : lam ⊓ rho ≤ lam)
  have hle_ir := card_le_card_yd (inf_le_right : lam ⊓ rho ≤ rho)
  set a0 := (lam ⊔ rho).card - rho.card
  set b0 := (lam ⊔ rho).card - lam.card
  have ha0 : a0 = lam.card - (lam ⊓ rho).card := by omega
  have hb0 : b0 = rho.card - (lam ⊓ rho).card := by omega
  have hU_w : ∀ nu ∈ USetRS lam rho (k + 1) 1,
      omegaBarRS q t lam rho nu = ((1 - t) / (1 - q)) * omegaBarLocal q t lam rho nu := by
    intro nu hnu; rcases mem_USetRS.mp hnu with ⟨h1, _, _, h4⟩
    have hle := card_le_card_yd h1.le
    rw [omegaBarRS_def, omegaBarLocal_def, phiSkew_eq_of_covBy q t h1.le (by omega)]; ring
  have hD1_w : ∀ mu ∈ DSetRS lam rho (k + 1) 1,
      omegaRS q t lam rho mu = ((1 - t) / (1 - q)) * omegaLocal q t lam rho mu := by
    intro mu hmu; rcases mem_DSetRS.mp hmu with ⟨_, h2, _, h4⟩
    have hle := card_le_card_yd h2.le
    rw [omegaRS_def, omegaLocal_def, phiSkew_eq_of_covBy q t h2.le (by omega)]; ring
  have hD0_w : ∀ mu ∈ DSetRS lam rho k 0,
      omegaRS q t lam rho mu = omegaLocal q t lam rho mu := by
    intro mu hmu; rcases mem_DSetRS.mp hmu with ⟨_, h2, _, h4⟩
    have heq : mu = rho := eq_of_le_of_card_le h2.le (by omega)
    subst heq; rw [omegaRS_def, omegaLocal_def, phiSkew_self, phiStarSkew_self]
  rw [Finset.sum_congr rfl hU_w, Finset.sum_congr rfl hD1_w, Finset.sum_congr rfl hD0_w,
    ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  by_cases hmatch : a0 ≤ k + 1 ∧ b0 ≤ 1 ∧ k + 1 - a0 = 1 - b0
  · obtain ⟨ha, hb, hab⟩ := hmatch
    set m := 1 - b0
    rw [USetRS_eq_USet_of_le_one (m := m) le_rfl (by omega) (by omega),
      DSetRS_eq_DSet_of_le_one (m := m) le_rfl (by omega) (by omega),
      ← sum_omegaLocal_eq_sum_omegaBarLocal hqt lam rho m]
    congr 1
    by_cases hm0 : m = 0
    · have hD0_e : DSetRS lam rho k 0 = ∅ := by
        ext mu; simp only [mem_DSetRS, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, _, h4⟩; have := card_le_card_yd (le_inf h1.le h2.le); omega
      have hDU : DSetUnion lam rho m = DSet lam rho m := by ext mu; simp [mem_DSetUnion, hm0]
      rw [hDU, hD0_e, Finset.sum_empty, add_zero]
    · have hm1 : m = 1 := by omega
      have hD0_eq : DSetRS lam rho k 0 = DSet lam rho 0 :=
        DSetRS_eq_DSet_of_le_one (Nat.zero_le 1) (by omega) (by omega)
      have hDU : DSetUnion lam rho 1 = DSet lam rho 1 ∪ DSet lam rho 0 := by
        ext mu; simp [mem_DSetUnion]
      have hdisj : Disjoint (DSet lam rho 1) (DSet lam rho 0) :=
        disjoint_DSet_pred lam rho one_ne_zero
      rw [hm1, hD0_eq, hDU, Finset.sum_union hdisj]
  · have hU_e : USetRS lam rho (k + 1) 1 = ∅ := by
      ext nu; simp only [mem_USetRS, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2, h3, h4⟩; have := card_le_card_yd (sup_le h1.le h2.le)
      exact hmatch ⟨by omega, by omega, by omega⟩
    have hD1_e : DSetRS lam rho (k + 1) 1 = ∅ := by
      ext mu; simp only [mem_DSetRS, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2, h3, h4⟩; have := card_le_card_yd (le_inf h1.le h2.le)
      exact hmatch ⟨by omega, by omega, by omega⟩
    have hD0_e : DSetRS lam rho k 0 = ∅ := by
      ext mu; simp only [mem_DSetRS, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2, h3, h4⟩; have := card_le_card_yd (le_inf h1.le h2.le)
      exact hmatch ⟨by omega, by omega, by omega⟩
    simp [hU_e, hD1_e, hD0_e]

/-- Single-step restricted `(q, t)`-down map
`D_{q, t} λ = ∑_{μ ≺ λ, |λ/μ| = 1} φ_{λ/μ}(q, t) μ`. -/
noncomputable def qtResDownStep {K : Type*} [Field K] (q t : K) (lam : YoungDiagram) :
    YoungDiagram →₀ K :=
  ∑ mu ∈ horizSubStrips lam 1, Finsupp.single mu (phiSkew q t lam mu)

/-- Defining sum formula for `qtResDownStep`. -/
theorem qtResDownStep_def {K : Type*} [Field K] (q t : K) (lam : YoungDiagram) :
    qtResDownStep q t lam =
      ∑ mu ∈ horizSubStrips lam 1, Finsupp.single mu (phiSkew q t lam mu) := (rfl)

/-- Coordinate evaluation of `qtResDownStep`. -/
@[simp]
theorem qtResDownStep_apply {K : Type*} [Field K] (q t : K) (lam mu : YoungDiagram) :
    qtResDownStep q t lam mu =
      if mu ∈ horizSubStrips lam 1 then phiSkew q t lam mu else 0 := by
  rw [qtResDownStep_def, finsupp_finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

/-- The restricted `(q, t)`-down operator `D_{q, t}` acting on `YDSeries2 K` at `y`-degree `0`. -/
noncomputable def qtResDownOp {K : Type*} [Field K] (q t : K) :
    YDSeries2 K →ₗ[K] YDSeries2 K where
  toFun f a b := (f a b).sum fun mu c ↦ c • qtResDownStep q t mu
  map_add' f g := by
    funext a b
    exact Finsupp.sum_add_index' (fun mu ↦ zero_smul K (qtResDownStep q t mu))
      (fun mu x y ↦ add_smul x y (qtResDownStep q t mu))
  map_smul' c f := by
    funext a b
    dsimp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun mu ↦ zero_smul K (qtResDownStep q t mu)), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun mu _ ↦ by simp only [smul_eq_mul, mul_smul]

/-- Coefficient formula for `qtResDownOp`. -/
@[simp]
theorem ydCoeff_qtResDownOp {K : Type*} [Field K] (q t : K) (a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) :
    ydCoeff a b lam (qtResDownOp q t f) =
      (f a b).sum fun rho c ↦ c * qtResDownStep q t rho lam := by
  change ((f a b).sum fun rho c ↦ c • qtResDownStep q t rho) lam = _
  rw [Finsupp.sum_apply]
  exact Finsupp.sum_congr fun rho _ ↦ by simp

/-- Multiplication by `x` on `YDSeries2 K` (shifting `x`-degree by `1`). -/
noncomputable def mulXOp {K : Type*} [Semiring K] : YDSeries2 K →ₗ[K] YDSeries2 K :=
  shiftXY 1 0

/-- Coefficient formula for `mulXOp`. -/
@[simp]
theorem ydCoeff_mulXOp {K : Type*} [Semiring K] (a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) :
    ydCoeff a b lam (mulXOp f) = if 1 ≤ a then ydCoeff (a - 1) b lam f else 0 := by
  rw [mulXOp, ydCoeff_shiftXY]; simp

private theorem qtUpStep_eq {K : Type*} [Field K] (q t : K) (r : ℕ) (lam : YoungDiagram) :
    qtUpStep q t r lam = ∑ nu ∈ horizSuperStrips lam r, Finsupp.single nu (psiSkew q t nu lam) :=
  rfl

private theorem qtUpOp_eq {K : Type*} [Field K] (q t : K) :
    qtUpOp q t = seriesOpX (qtUpStep q t) := rfl

private theorem ydCoeff_eq {K : Type*} [Semiring K] (a b : ℕ) (lam : YoungDiagram)
    (f : YDSeries2 K) : ydCoeff a b lam f = f a b lam := rfl

private theorem qtResDown_step_comm {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (p : ℕ) (rho lam : YoungDiagram) :
    (qtUpStep q t p rho).sum (fun nu c ↦ c * qtResDownStep q t nu lam) =
      (qtResDownStep q t rho).sum (fun mu c ↦ c * qtUpStep q t p mu lam) +
        if 1 ≤ p then ((1 - t) / (1 - q)) * qtUpStep q t (p - 1) rho lam else 0 := by
  classical
  have hL : (qtUpStep q t p rho).sum (fun nu c ↦ c * qtResDownStep q t nu lam) =
      ∑ nu ∈ USetRS lam rho p 1, omegaBarRS q t lam rho nu := by
    rw [qtUpStep_eq,
      finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    trans ∑ nu ∈ horizSuperStrips rho p, psiSkew q t nu rho * qtResDownStep q t nu lam
    · exact Finset.sum_congr rfl fun nu _ ↦ Finsupp.sum_single_index (zero_mul _)
    · simp_rw [qtResDownStep_apply, mem_horizSubStrips, mul_ite, mul_zero, ← Finset.sum_filter,
        omegaBarRS_def]; rfl
  have hR : (qtResDownStep q t rho).sum (fun mu c ↦ c * qtUpStep q t p mu lam) =
      ∑ mu ∈ DSetRS lam rho p 1, omegaRS q t lam rho mu := by
    rw [qtResDownStep_def,
      finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    trans ∑ mu ∈ horizSubStrips rho 1, phiSkew q t rho mu * qtUpStep q t p mu lam
    · exact Finset.sum_congr rfl fun mu _ ↦ Finsupp.sum_single_index (zero_mul _)
    · simp_rw [qtUpStep_apply, mem_horizSuperStrips, mul_ite, mul_zero, ← Finset.sum_filter,
        omegaRS_def, mul_comm (phiSkew q t rho _)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext mu; simp only [Finset.mem_filter, mem_horizSubStrips, mem_DSetRS]; tauto
  rw [hL, hR]
  cases p with
  | zero =>
    simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, add_zero]
    by_cases hrl : rho.InterlacedBy lam ∧ rho.card - lam.card = 1
    · have hU0 : USetRS lam rho 0 1 = {rho} := by
        ext nu; simp only [mem_USetRS, Finset.mem_singleton]
        refine ⟨fun ⟨_, h2, h3, _⟩ ↦ (eq_of_le_of_card_le h2.le (by omega)).symm, ?_⟩
        rintro rfl; exact ⟨hrl.1, interlacedBy_refl _, Nat.sub_self _, hrl.2⟩
      have hD0 : DSetRS lam rho 0 1 = {lam} := by
        ext mu; simp only [mem_DSetRS, Finset.mem_singleton]
        refine ⟨fun ⟨h1, _, h3, _⟩ ↦ eq_of_le_of_card_le h1.le (by omega), ?_⟩
        rintro rfl; exact ⟨interlacedBy_refl _, hrl.1, Nat.sub_self _, hrl.2⟩
      rw [hU0, hD0, Finset.sum_singleton, Finset.sum_singleton, omegaBarRS_def, omegaRS_def,
        psiSkew_self, psiSkew_self]
    · have hU0 : USetRS lam rho 0 1 = ∅ := by
        ext nu; simp only [mem_USetRS, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, h3, h4⟩; have heq := eq_of_le_of_card_le h2.le (by omega)
        subst heq; exact hrl ⟨h1, h4⟩
      have hD0 : DSetRS lam rho 0 1 = ∅ := by
        ext mu; simp only [mem_DSetRS, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, h3, h4⟩; have heq := eq_of_le_of_card_le h1.le (by omega)
        subst heq; exact hrl ⟨h2, h4⟩
      simp [hU0, hD0]
  | succ k =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [sum_omegaBarRS_eq hqt lam rho k]
    congr 2
    rw [qtUpStep_apply]
    by_cases hmem : lam ∈ horizSuperStrips rho k
    · simp only [hmem, ↓reduceIte]
      have hD0 : DSetRS lam rho k 0 = {rho} := by
        ext mu; simp only [mem_DSetRS, Finset.mem_singleton]
        refine ⟨fun ⟨_, h2, _, h4⟩ ↦ eq_of_le_of_card_le h2.le (by omega), ?_⟩
        rintro rfl
        rcases mem_horizSuperStrips.mp hmem with ⟨h1, h2⟩
        exact ⟨h1, interlacedBy_refl _, h2, Nat.sub_self _⟩
      rw [hD0, Finset.sum_singleton, omegaRS_def, phiSkew_self, mul_one]
    · simp only [hmem, ↓reduceIte]
      have hD0 : DSetRS lam rho k 0 = ∅ := by
        ext mu; simp only [mem_DSetRS, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, h3, h4⟩; have heq := eq_of_le_of_card_le h2.le (by omega)
        subst heq; exact hmem (mem_horizSuperStrips.mpr ⟨h1, h3⟩)
      rw [hD0, Finset.sum_empty]

/-- Commutation relation between the restricted `(q, t)`-down operator `D_{q, t}` and the
`(q, t)`-up operator `U_x(q, t)` for generic `(q, t)`:
`D_{q, t} U_x(q, t) = U_x(q, t) D_{q, t} + ((1 - t) / (1 - q)) x U_x(q, t)`. -/
theorem qtResDownOp_comp_qtUpOp {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) :
    (qtResDownOp q t).comp (qtUpOp q t) =
      (qtUpOp q t).comp (qtResDownOp q t) +
        ((1 - t) / (1 - q)) • (mulXOp.comp (qtUpOp q t)) := by
  ext1 f
  refine ydSeries2_ext fun a b lam ↦ ?_
  change ydCoeff a b lam (qtResDownOp q t (qtUpOp q t f)) =
    ydCoeff a b lam (qtUpOp q t (qtResDownOp q t f) +
      ((1 - t) / (1 - q)) • mulXOp (qtUpOp q t f))
  have hadd_smul :
      ydCoeff a b lam (qtUpOp q t (qtResDownOp q t f) +
        ((1 - t) / (1 - q)) • mulXOp (qtUpOp q t f)) =
      ydCoeff a b lam (qtUpOp q t (qtResDownOp q t f)) +
        ((1 - t) / (1 - q)) * ydCoeff a b lam (mulXOp (qtUpOp q t f)) := by
    rw [ydCoeff_eq, ydCoeff_eq, ydCoeff_eq]
    simp
  rw [hadd_smul, ydCoeff_mulXOp, ydCoeff_qtResDownOp]
  have hLHS : ((qtUpOp q t f) a b).sum (fun nu c ↦ c * qtResDownStep q t nu lam) =
      ∑ p ∈ Finset.range (a + 1), (f (a - p) b).sum fun rho c ↦
        c * (qtUpStep q t p rho).sum (fun nu d ↦ d * qtResDownStep q t nu lam) := by
    change (∑ p ∈ Finset.range (a + 1),
      (f (a - p) b).sum fun rho c ↦ c • qtUpStep q t p rho).sum
        (fun nu d ↦ d * qtResDownStep q t nu lam) = _
    rw [finsupp_sum_finset_sum _ _ _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    refine Finsupp.sum_congr fun rho _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun nu _ ↦ by simp only [smul_eq_mul, mul_assoc]
  have hRHS1 : ydCoeff a b lam (qtUpOp q t (qtResDownOp q t f)) =
      ∑ p ∈ Finset.range (a + 1), (f (a - p) b).sum fun rho c ↦
        c * (qtResDownStep q t rho).sum (fun mu d ↦ d * qtUpStep q t p mu lam) := by
    rw [qtUpOp_eq, ydCoeff_seriesOpX]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ((f (a - p) b).sum fun rho c ↦ c • qtResDownStep q t rho).sum
      (fun mu d ↦ d * qtUpStep q t p mu lam) = _
    rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
    refine Finsupp.sum_congr fun rho _ ↦ ?_
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun mu _ ↦ by simp only [smul_eq_mul, mul_assoc]
  rw [hLHS, hRHS1]
  have hterm : ∀ p,
      (f (a - p) b).sum (fun rho c ↦
        c * (qtUpStep q t p rho).sum (fun nu d ↦ d * qtResDownStep q t nu lam)) =
      (f (a - p) b).sum (fun rho c ↦
        c * (qtResDownStep q t rho).sum (fun mu d ↦ d * qtUpStep q t p mu lam)) +
      if 1 ≤ p then
        ((1 - t) / (1 - q)) *
          (f (a - p) b).sum (fun rho c ↦ c * qtUpStep q t (p - 1) rho lam)
      else 0 := by
    intro p
    simp_rw [qtResDown_step_comm hqt p, mul_add]
    rw [Finsupp.sum_add]
    congr 1
    split_ifs with hp
    · rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun rho _ ↦ by ring
    · simp
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  cases a with
  | zero => simp
  | succ a' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, add_zero, Nat.le_add_left,
      Nat.add_sub_cancel]
    rw [qtUpOp_eq, ydCoeff_seriesOpX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : a' + 1 - (k + 1) = a' - k := by omega
    rw [hsub]

end RestrictedDownOp

/-! ### 2. Word Matrices, Partial SYTs, Corrected Corollary 7.2, and Cauchy Identity -/

section WordsProbBij

/-- Decidability of `HasAtMostOnePerCol`. -/
instance instDecidablePredHasAtMostOnePerCol (m n : ℕ) :
    DecidablePred (@HasAtMostOnePerCol m n) := fun A ↦
  decidable_of_iff' _ (hasAtMostOnePerCol_iff A)

/-- The type of `m × n` `{0, 1}`-matrices with at most one `1` entry in each column. -/
abbrev WordMatrix (m n : ℕ) : Type :=
  {A : BoolMatrix m n // HasAtMostOnePerCol A}

/-- A bounded SSYT `Q` with entries in `Fin n` is a partial SYT (`SYT^{≤ n}`) if every letter
appears at most once. -/
def IsPartialSYT {n : ℕ} {lam : YoungDiagram} (Q : TauCeti.BoundedSSYT n lam) : Prop :=
  ∀ j : Fin n, TauCeti.BoundedSSYT.weight Q j ≤ 1

/-- Unfolding characterization of `IsPartialSYT`. -/
@[simp]
theorem isPartialSYT_iff {n : ℕ} {lam : YoungDiagram} (Q : TauCeti.BoundedSSYT n lam) :
    IsPartialSYT Q ↔ ∀ j : Fin n, TauCeti.BoundedSSYT.weight Q j ≤ 1 := Iff.rfl

/-- Decidability of `IsPartialSYT`. -/
noncomputable instance instDecidablePredIsPartialSYT (n : ℕ) (lam : YoungDiagram) :
    DecidablePred (@IsPartialSYT n lam) := fun Q ↦
  decidable_of_iff' _ (isPartialSYT_iff Q)

/-- The type of bounded SSYT pairs `(P, Q)` of common shape `λ ⊆ (m^n)` whose recording tableau `Q`
has weight at most `1` in every letter. -/
abbrev BoundedWordPair (m n : ℕ) : Type :=
  {PQ : BoundedSSYTPair m n // IsPartialSYT PQ.2.2}

/-- Decidability of `fun PQ ↦ IsPartialSYT PQ.2.2`. -/
noncomputable instance instDecidablePredBoundedWordPair (m n : ℕ) :
    DecidablePred (fun PQ : BoundedSSYTPair m n ↦ IsPartialSYT PQ.2.2) := fun PQ ↦
  instDecidablePredIsPartialSYT n PQ.1.1.transpose PQ.2.2

/-- Transposing a partial SYT `T` of shape `lam` yields a partial SYT of shape `lam.transpose`. -/
def partialSYTTranspose {n : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT n lam)
    (hT : IsPartialSYT T) : TauCeti.BoundedSSYT n lam.transpose :=
  cast (congrArg (TauCeti.BoundedSSYT n) (by simp))
    (chainToBoundedSSYT n (fun j ↦ (subShape T j.1).transpose)
      (by simp [transpose_bot_yd])
      (fun j ↦ by
        refine interlacedBy_of_le_of_card_diff_le_one
          (YoungDiagram.transpose_mono (subShape_mono T (Nat.le_succ j.1))) ?_
        rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose, Fin.val_succ,
          Fin.val_castSucc, ← boundedSSYT_weight_eq_subShape_card_diff T j]
        exact hT j))

/-- Transposing a dual partial SYT `Q` of shape `lam.transpose` yields a partial SYT of shape
`lam`. -/
def partialSYTOfDual {n : ℕ} {lam : YoungDiagram} (Q : TauCeti.BoundedSSYT n lam.transpose)
    (hQ : IsPartialSYT Q) : TauCeti.BoundedSSYT n lam :=
  cast (congrArg (TauCeti.BoundedSSYT n) (YoungDiagram.transpose_transpose lam))
    (partialSYTTranspose Q hQ)

/-- Sub-shapes of `partialSYTTranspose` are transposes of sub-shapes of the input tableau. -/
@[simp]
theorem subShape_partialSYTTranspose {n : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT n lam)
    (hT : IsPartialSYT T) (k : Fin (n + 1)) :
    subShape (partialSYTTranspose T hT) k.1 = (subShape T k.1).transpose := by
  rw [partialSYTTranspose, subShape_cast (by simp), subShape_chainToBoundedSSYT]

/-- Sub-shapes of `partialSYTOfDual` are transposes of sub-shapes of `Q`. -/
@[simp]
theorem subShape_partialSYTOfDual {n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) (hQ : IsPartialSYT Q) (k : Fin (n + 1)) :
    subShape (partialSYTOfDual Q hQ) k.1 = (subShape Q k.1).transpose := by
  rw [partialSYTOfDual, subShape_cast (YoungDiagram.transpose_transpose lam),
    subShape_partialSYTTranspose]

/-- Transposing a partial SYT preserves its weight vector. -/
@[simp]
theorem weight_partialSYTTranspose {n : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT n lam)
    (hT : IsPartialSYT T) :
    TauCeti.BoundedSSYT.weight (partialSYTTranspose T hT) = TauCeti.BoundedSSYT.weight T := by
  ext j
  rw [boundedSSYT_weight_eq_subShape_card_diff, boundedSSYT_weight_eq_subShape_card_diff]
  have h1 := subShape_partialSYTTranspose T hT j.succ
  have h0 := subShape_partialSYTTranspose T hT j.castSucc
  rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0
  rw [h1, h0, YoungDiagram.card_transpose, YoungDiagram.card_transpose]

/-- `partialSYTOfDual` preserves the weight vector of `Q`. -/
@[simp]
theorem weight_partialSYTOfDual {n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) (hQ : IsPartialSYT Q) :
    TauCeti.BoundedSSYT.weight (partialSYTOfDual Q hQ) = TauCeti.BoundedSSYT.weight Q := by
  ext j
  rw [boundedSSYT_weight_eq_subShape_card_diff, boundedSSYT_weight_eq_subShape_card_diff]
  have h1 := subShape_partialSYTOfDual Q hQ j.succ
  have h0 := subShape_partialSYTOfDual Q hQ j.castSucc
  rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0
  rw [h1, h0, YoungDiagram.card_transpose, YoungDiagram.card_transpose]

/-- `partialSYTTranspose` maps partial SYTs to partial SYTs. -/
theorem isPartialSYT_partialSYTTranspose {n : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT n lam) (hT : IsPartialSYT T) :
    IsPartialSYT (partialSYTTranspose T hT) := fun j ↦ by
  rw [weight_partialSYTTranspose]; exact hT j

/-- `partialSYTOfDual` maps dual partial SYTs to partial SYTs. -/
theorem isPartialSYT_partialSYTOfDual {n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) (hQ : IsPartialSYT Q) :
    IsPartialSYT (partialSYTOfDual Q hQ) := fun j ↦ by
  rw [weight_partialSYTOfDual]; exact hQ j

/-- Bijection between dual partial SYTs of shape `lam.transpose` and partial SYTs of shape `lam`. -/
def partialSYTDualEquiv (n : ℕ) (lam : YoungDiagram) :
    {Q : TauCeti.BoundedSSYT n lam.transpose // IsPartialSYT Q} ≃
      {T : TauCeti.BoundedSSYT n lam // IsPartialSYT T} where
  toFun Q := ⟨partialSYTOfDual Q.1 Q.2, isPartialSYT_partialSYTOfDual Q.1 Q.2⟩
  invFun T := ⟨partialSYTTranspose T.1 T.2, isPartialSYT_partialSYTTranspose T.1 T.2⟩
  left_inv Q := Subtype.ext (boundedSSYT_ext_of_subShape_eq fun k ↦ by
    rw [subShape_partialSYTTranspose, subShape_partialSYTOfDual, YoungDiagram.transpose_transpose])
  right_inv T := Subtype.ext (boundedSSYT_ext_of_subShape_eq fun k ↦ by
    rw [subShape_partialSYTOfDual, subShape_partialSYTTranspose, YoungDiagram.transpose_transpose])

private theorem sum_weight_eq_card {n : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT n lam) :
    ∑ j : Fin n, TauCeti.BoundedSSYT.weight T j = lam.card := by
  have htele : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, ((subShape T (j + 1)).card - (subShape T j).card) =
        (subShape T k).card := by
    intro k
    induction k with
    | zero => simp [YoungDiagram.card]
    | succ k' ih =>
      rw [Finset.sum_range_succ, ih]
      have := card_le_card_yd (subShape_mono T (Nat.le_add_right k' 1)); omega
  calc ∑ j : Fin n, TauCeti.BoundedSSYT.weight T j
      = ∑ j : Fin n, ((subShape T (j.1 + 1)).card - (subShape T j.1).card) :=
        Finset.sum_congr rfl fun j _ ↦ boundedSSYT_weight_eq_subShape_card_diff T j
    _ = ∑ j ∈ Finset.range n, ((subShape T (j + 1)).card - (subShape T j).card) :=
        Fin.sum_univ_eq_sum_range (fun j ↦ (subShape T (j + 1)).card - (subShape T j).card) n
    _ = (subShape T n).card := htele n
    _ = lam.card := by rw [subShape_self]

/-- Weight comparison for transposed partial SYTs:
`φ_{Q'}(q, t) = ((1 - t) / (1 - q))^{|λ|} φ*_{Q}(q, t)`. -/
theorem phiTableau_partialSYTOfDual {K : Type*} [Field K] (q t : K) {n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) (hQ : IsPartialSYT Q) :
    phiTableau q t (partialSYTOfDual Q hQ) =
      ((1 - t) / (1 - q)) ^ lam.card * phiStarDualTableau q t Q := by
  rw [phiTableau_def, phiStarDualTableau_def, ← Fin.prod_univ_eq_prod_range,
    ← Fin.prod_univ_eq_prod_range]
  have hfactor : ∀ j : Fin n,
      phiSkew q t (subShape (partialSYTOfDual Q hQ) (j.1 + 1))
        (subShape (partialSYTOfDual Q hQ) j.1) =
      ((1 - t) / (1 - q)) ^ (TauCeti.BoundedSSYT.weight Q j) *
        phiStarSkew q t (subShape Q (j.1 + 1)).transpose (subShape Q j.1).transpose := by
    intro j
    have h1 := subShape_partialSYTOfDual Q hQ j.succ
    have h0 := subShape_partialSYTOfDual Q hQ j.castSucc
    rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0
    rw [h1, h0]
    have hle := YoungDiagram.transpose_mono (subShape_mono Q (Nat.le_add_right j.1 1))
    have hle_c := card_le_card_yd hle
    have hdiff : ((subShape Q (j.1 + 1)).transpose).card - ((subShape Q j.1).transpose).card =
        TauCeti.BoundedSSYT.weight Q j := by
      rw [YoungDiagram.card_transpose, YoungDiagram.card_transpose,
        boundedSSYT_weight_eq_subShape_card_diff Q j]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hQ j) with hw0 | hw1
    · rw [hw0, pow_zero, one_mul, eq_of_le_of_card_le hle (by omega), phiSkew_self,
        phiStarSkew_self]
    · rw [hw1, pow_one]; exact phiSkew_eq_of_covBy q t hle (by omega)
  rw [Finset.prod_congr rfl fun j _ ↦ hfactor j, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, sum_weight_eq_card Q, YoungDiagram.card_transpose]

/-- Corrected matrix weight for column-sparse `{0, 1}`-matrices:
`∏_{i, j} (((1 - t) / (1 - q)) x_i y_j)^{A_{i, j}}`. -/
noncomputable def wordMatrixWeightCorrected {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : WordMatrix m n) : MvPolynomial (Fin m ⊕ Fin n) K :=
  ∏ i : Fin m, ∏ j : Fin n,
    if A.1 i j then
      MvPolynomial.C ((1 - t) / (1 - q)) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)
    else 1

/-- Defining product formula for `wordMatrixWeightCorrected`. -/
theorem wordMatrixWeightCorrected_def {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : WordMatrix m n) :
    wordMatrixWeightCorrected q t A =
      ∏ i : Fin m, ∏ j : Fin n,
        if A.1 i j then
          MvPolynomial.C ((1 - t) / (1 - q)) * MvPolynomial.X (Sum.inl i) *
            MvPolynomial.X (Sum.inr j)
        else 1 := (rfl)

/-- Tableau-pair weight `ω̄^{RS}(P, Q) = ψ_P(q, t) φ_{Q'}(q, t) x^P y^Q` on `BoundedWordPair`. -/
noncomputable def wordPairWeight {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (PQ : BoundedWordPair m n) : MvPolynomial (Fin m ⊕ Fin n) K :=
  MvPolynomial.C (psiTableau q t PQ.1.2.1 * phiTableau q t (partialSYTOfDual PQ.1.2.2 PQ.2)) *
    tableauMonomialX PQ.1.2.1 * tableauMonomialY PQ.1.2.2

/-- Defining formula for `wordPairWeight`. -/
theorem wordPairWeight_def {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (PQ : BoundedWordPair m n) :
    wordPairWeight q t PQ =
      MvPolynomial.C (psiTableau q t PQ.1.2.1 * phiTableau q t (partialSYTOfDual PQ.1.2.2 PQ.2)) *
        tableauMonomialX PQ.1.2.1 * tableauMonomialY PQ.1.2.2 := (rfl)

/-- `wordMatrixWeightCorrected` differs from `matrixWeight` by `((1 - t) / (1 - q))^{|A|}`. -/
theorem wordMatrixWeightCorrected_eq_C_mul_matrixWeight {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (A : WordMatrix m n) :
    wordMatrixWeightCorrected q t A =
      MvPolynomial.C (((1 - t) / (1 - q)) ^ nwCount A.1 (Fin.last m) (Fin.last n)) *
        matrixWeight A.1 := by
  rw [wordMatrixWeightCorrected_def, matrixWeight_def]
  have hsplit : ∀ (i : Fin m) (j : Fin n),
      (if A.1 i j then
        MvPolynomial.C ((1 - t) / (1 - q)) * MvPolynomial.X (Sum.inl i) *
          MvPolynomial.X (Sum.inr j)
      else (1 : MvPolynomial (Fin m ⊕ Fin n) K)) =
      (if A.1 i j then MvPolynomial.C ((1 - t) / (1 - q)) else 1) *
      (if A.1 i j then MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j) else 1) := by
    intro i j; split_ifs <;> ring
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  have hC : (∏ i : Fin m, ∏ j : Fin n,
      if A.1 i j then MvPolynomial.C ((1 - t) / (1 - q))
      else (1 : MvPolynomial (Fin m ⊕ Fin n) K)) =
      MvPolynomial.C (∏ i : Fin m, ∏ j : Fin n, if A.1 i j then (1 - t) / (1 - q) else 1) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hC]; congr 1
  rw [← Fintype.prod_prod_type', Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  congr 1; rw [nwCount_def]; refine congrArg Finset.card ?_
  ext ⟨i, j⟩; simp

/-- `wordPairWeight` differs from `tableauPairWeight` by `((1 - t) / (1 - q))^{|λ|}`. -/
theorem wordPairWeight_eq_C_mul_tableauPairWeight {K : Type*} [Field K] (q t : K) {m n : ℕ}
    (PQ : BoundedWordPair m n) :
    wordPairWeight q t PQ =
      MvPolynomial.C (((1 - t) / (1 - q)) ^ PQ.1.1.1.card) * tableauPairWeight q t PQ.1 := by
  rw [wordPairWeight_def, tableauPairWeight_def, phiTableau_partialSYTOfDual q t PQ.1.2.2 PQ.2]
  have hmul :
      psiTableau q t PQ.1.2.1 *
        (((1 - t) / (1 - q)) ^ PQ.1.1.1.card * phiStarDualTableau q t PQ.1.2.2) =
      ((1 - t) / (1 - q)) ^ PQ.1.1.1.card *
        (psiTableau q t PQ.1.2.1 * phiStarDualTableau q t PQ.1.2.2) := by ring
  rw [hmul, map_mul]
  simp only [mul_assoc]

private theorem isPartialSYT_toQ_iff_hasAtMostOnePerCol {m n : ℕ} {A : BoolMatrix m n}
    (Λ : DualGrowth A) : IsPartialSYT Λ.toQ ↔ HasAtMostOnePerCol A := by
  simp only [isPartialSYT_iff, hasAtMostOnePerCol_iff, weight_toQ_eq_colSum Λ]

/-- Forward `qtRSK*` probabilities from a column-sparse matrix vanish on non-partial-SYT pairs. -/
theorem dRSKFwdProb_eq_zero_of_not_isPartialSYT {K : Type*} [Field K] (q t : K) {m n : ℕ}
    {A : BoolMatrix m n} (hA : HasAtMostOnePerCol A) {PQ : BoundedSSYTPair m n}
    (hPQ : ¬ IsPartialSYT PQ.2.2) : dRSKFwdProb q t A PQ = 0 := by
  classical
  rw [dRSKFwdProb_def]
  refine Finset.sum_eq_zero fun Λ _ ↦ ?_
  split_ifs with h
  · exfalso
    have hQ : IsPartialSYT Λ.toQ := (isPartialSYT_toQ_iff_hasAtMostOnePerCol Λ).mpr hA
    have heq := congrArg (fun x : BoundedSSYTPair m n ↦ IsPartialSYT x.2.2) h
    rw [DualGrowth.toPair_def] at heq
    exact hPQ (heq ▸ hQ)
  · rfl

/-- Backward `qtRSK*` probabilities from a partial-SYT pair vanish on matrices that are not
column-sparse. -/
theorem dRSKBwdProb_eq_zero_of_not_hasAtMostOnePerCol {K : Type*} [Field K] (q t : K) {m n : ℕ}
    {A : BoolMatrix m n} (hA : ¬ HasAtMostOnePerCol A) {PQ : BoundedSSYTPair m n}
    (hPQ : IsPartialSYT PQ.2.2) : dRSKBwdProb q t A PQ = 0 := by
  classical
  rw [dRSKBwdProb_def]
  refine Finset.sum_eq_zero fun Λ _ ↦ ?_
  split_ifs with h
  · exfalso
    have heq := congrArg (fun x : BoundedSSYTPair m n ↦ IsPartialSYT x.2.2) h
    rw [DualGrowth.toPair_def] at heq
    exact hA ((isPartialSYT_toQ_iff_hasAtMostOnePerCol Λ).mp (heq.symm ▸ hPQ))
  · rfl

/-- Forward sum-to-one restricted to `WordMatrix` and `BoundedWordPair`. -/
theorem sum_dRSKFwdProb_wordMatrix_eq_one {K : Type*} [Field K] {q t : K}
    (hqt : IsGenericQT q t) {m n : ℕ} (A : WordMatrix m n) :
    ∑ PQ : BoundedWordPair m n, dRSKFwdProb q t A.1 PQ.1 = 1 := by
  classical
  rw [← sum_dRSKFwdProb_eq_one hqt A.1,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun PQ : BoundedSSYTPair m n ↦ IsPartialSYT PQ.2.2)]
  have hzero : ∑ PQ ∈ Finset.univ.filter (fun PQ : BoundedSSYTPair m n ↦ ¬ IsPartialSYT PQ.2.2),
      dRSKFwdProb q t A.1 PQ = 0 :=
    Finset.sum_eq_zero fun PQ hPQ ↦
      dRSKFwdProb_eq_zero_of_not_isPartialSYT q t A.2 (Finset.mem_filter.mp hPQ).2
  rw [hzero, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter fun PQ : BoundedSSYTPair m n ↦ IsPartialSYT PQ.2.2)
    (fun _ ↦ by simp) (fun PQ ↦ dRSKFwdProb q t A.1 PQ)).symm

/-- Backward sum-to-one restricted to `WordMatrix` and `BoundedWordPair`. -/
theorem sum_dRSKBwdProb_wordPair_eq_one {K : Type*} [Field K] {q t : K}
    (hqt : IsGenericQT q t) {m n : ℕ} (PQ : BoundedWordPair m n) :
    ∑ A : WordMatrix m n, dRSKBwdProb q t A.1 PQ.1 = 1 := by
  classical
  rw [← sum_dRSKBwdProb_eq_one hqt PQ.1,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun A : BoolMatrix m n ↦ HasAtMostOnePerCol A)]
  have hzero : ∑ A ∈ Finset.univ.filter (fun A : BoolMatrix m n ↦ ¬ HasAtMostOnePerCol A),
      dRSKBwdProb q t A PQ.1 = 0 :=
    Finset.sum_eq_zero fun A hA ↦
      dRSKBwdProb_eq_zero_of_not_hasAtMostOnePerCol q t (Finset.mem_filter.mp hA).2 PQ.2
  rw [hzero, add_zero]
  exact (Finset.sum_subtype (Finset.univ.filter fun A : BoolMatrix m n ↦ HasAtMostOnePerCol A)
    (fun _ ↦ by simp) (fun A ↦ dRSKBwdProb q t A PQ.1)).symm

/-- Detailed-balance compatibility for `qtRS` on words with the corrected matrix weight. -/
theorem qrstWord_compat {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) {m n : ℕ}
    (A : WordMatrix m n) (PQ : BoundedWordPair m n) :
    wordMatrixWeightCorrected q t A * MvPolynomial.C (dRSKFwdProb q t A.1 PQ.1) =
      MvPolynomial.C (dRSKBwdProb q t A.1 PQ.1) * wordPairWeight q t PQ := by
  classical
  rw [dRSKFwdProb_def, dRSKBwdProb_def, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  split_ifs with h
  · have hsh : Λ.toShape = PQ.1.1.1 := by
      have := congrArg (fun x : BoundedSSYTPair m n ↦ x.1.1) h
      rwa [DualGrowth.toPair_def] at this
    have hcard : nwCount A.1 (Fin.last m) (Fin.last n) = PQ.1.1.1.card := by
      rw [← hsh, DualGrowth.toShape_def, Λ.card_eq]
    rw [wordMatrixWeightCorrected_eq_C_mul_matrixWeight,
      wordPairWeight_eq_C_mul_tableauPairWeight, hcard, mul_assoc,
      ← h, dualGrowth_compat hqt Λ, mul_left_comm]
  · simp

/-- Corrected probabilistic bijection for `qtRS` on words: restricts `qtRSK*` to `WordMatrix m n`
with corrected matrix weight `∏_{i,j} (((1 - t) / (1 - q)) x_i y_j)^{A_{i,j}}` and
`BoundedWordPair m n` with weight `ψ_P(q, t) φ_{Q'}(q, t) x^P y^Q`. -/
noncomputable def qrstWordProbBijection {K : Type*} [Field K] {q t : K}
    (hqt : IsGenericQT q t) (m n : ℕ) :
    ProbabilisticBijection
      (wordMatrixWeightCorrected (K := K) q t (m := m) (n := n))
      (wordPairWeight (K := K) q t (m := m) (n := n)) where
  fwd A PQ := MvPolynomial.C (dRSKFwdProb q t A.1 PQ.1)
  bwd A PQ := MvPolynomial.C (dRSKBwdProb q t A.1 PQ.1)
  sum_fwd A := by rw [← map_sum, sum_dRSKFwdProb_wordMatrix_eq_one hqt A, map_one]
  sum_bwd PQ := by rw [← map_sum, sum_dRSKBwdProb_wordPair_eq_one hqt PQ, map_one]
  compat A PQ := qrstWord_compat hqt A PQ

/-- The squarefree part of the Macdonald polynomial `Q_λ(y_0, …, y_{n-1}; q, t)`, summing only
over partial standard Young tableaux `T ∈ SYT^{≤ n}(λ)`. -/
noncomputable def macdonaldQSquarefree {K : Type*} [Field K] (q t : K) (n : ℕ)
    (lam : YoungDiagram) : MvPolynomial (Fin n) K :=
  ∑ T : {T : TauCeti.BoundedSSYT n lam // IsPartialSYT T},
    MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T.1) (phiTableau q t T.1)

/-- Defining sum expansion of `macdonaldQSquarefree`. -/
theorem macdonaldQSquarefree_def {K : Type*} [Field K] (q t : K) (n : ℕ) (lam : YoungDiagram) :
    macdonaldQSquarefree q t n lam =
      ∑ T : {T : TauCeti.BoundedSSYT n lam // IsPartialSYT T},
        MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T.1) (phiTableau q t T.1) := (rfl)

private noncomputable def wordMatrixEquiv (m n : ℕ) :
    WordMatrix m n ≃ (Fin n → Option (Fin m)) where
  toFun A j :=
    if h : (Finset.univ.filter fun i : Fin m ↦ A.1 i j = true).Nonempty then
      some h.choose
    else none
  invFun f :=
    ⟨fun i j ↦ decide (f j = some i), fun j ↦ by
      cases hf : f j with
      | none => simp [hf]
      | some i₀ =>
        have hsub : (Finset.univ.filter fun i : Fin m ↦ decide (f j = some i) = true) = {i₀} := by
          ext i; simp [hf, eq_comm]
        rw [hsub, Finset.card_singleton]⟩
  left_inv A := by
    refine Subtype.ext (funext fun i ↦ funext fun j ↦ ?_)
    dsimp only
    split_ifs with h
    · have hmem : h.choose ∈ Finset.univ.filter fun r : Fin m ↦ A.1 r j = true := h.choose_spec
      have hA_ch : A.1 h.choose j = true := (Finset.mem_filter.mp hmem).2
      by_cases hi : A.1 i j = true
      · have heq : h.choose = i := Finset.card_le_one.mp (A.2 j)
          h.choose hmem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        simp [heq, hi]
      · have hne : h.choose ≠ i := fun heq ↦ hi (heq ▸ hA_ch)
        simp [hne, Bool.eq_false_iff.mpr hi]
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      have hnot : A.1 i j ≠ true := fun hi ↦
        Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      simp [Bool.eq_false_iff.mpr hnot]
  right_inv f := by
    funext j; dsimp only
    rcases Option.eq_none_or_eq_some (f j) with hf | ⟨i₀, hf⟩
    · simp [hf]
    · have hsing : (Finset.univ.filter fun i : Fin m ↦ decide (f j = some i) = true) = {i₀} := by
        ext i; simp [hf, eq_comm]
      have hne : (Finset.univ.filter fun i : Fin m ↦ decide (f j = some i) = true).Nonempty :=
        hsing ▸ Finset.singleton_nonempty i₀
      split_ifs with h
      · exact (congrArg some (Finset.mem_singleton.mp (hsing ▸ h.choose_spec))).trans hf.symm
      · exact absurd hne h

private theorem tableauMonomialX_eq {K : Type*} [CommSemiring K] {m n : ℕ} {lam : YoungDiagram}
    (P : TauCeti.BoundedSSYT m lam) :
    tableauMonomialX (K := K) (n := n) P =
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inl (TauCeti.BoundedSSYT.weight P)) 1 := rfl

private theorem tableauMonomialY_eq {K : Type*} [CommSemiring K] {m n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) :
    tableauMonomialY (K := K) (m := m) Q =
      MvPolynomial.monomial (Finsupp.mapDomain Sum.inr (TauCeti.BoundedSSYT.weight Q)) 1 := rfl

/-- Squarefree-in-`y` Macdonald Cauchy identity deduced from the word probabilistic bijection:
`∏_j (1 + ((1 - t) / (1 - q)) (∑_i x_i) y_j) = ∑_{λ ⊆ (m^n)} P_λ(x; q, t) Q_λ^{sf}(y; q, t)`. -/
theorem macdonald_cauchy_squarefree {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (m n : ℕ) :
    ∏ j : Fin n,
        (1 + MvPolynomial.C ((1 - t) / (1 - q)) *
          (∑ i : Fin m, MvPolynomial.X (Sum.inl i)) * MvPolynomial.X (Sum.inr j)) =
      ∑ lam ∈ subDiagrams (rectDiagram m n),
        MvPolynomial.rename Sum.inl (macdonaldP q t m lam) *
          MvPolynomial.rename Sum.inr (macdonaldQSquarefree q t n lam) := by
  classical
  have hbij := (qrstWordProbBijection hqt m n).sum_weight_eq
  have hLHS :
      ∑ A : WordMatrix m n, wordMatrixWeightCorrected (K := K) q t A =
        ∏ j : Fin n,
          (1 + MvPolynomial.C ((1 - t) / (1 - q)) *
            (∑ i : Fin m, MvPolynomial.X (Sum.inl i)) * MvPolynomial.X (Sum.inr j)) := by
    let term (j : Fin n) (o : Option (Fin m)) : MvPolynomial (Fin m ⊕ Fin n) K :=
      match o with
      | none => 1
      | some i =>
        MvPolynomial.C ((1 - t) / (1 - q)) * MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr j)
    calc ∑ A : WordMatrix m n, wordMatrixWeightCorrected (K := K) q t A
        = ∑ f : Fin n → Option (Fin m),
            wordMatrixWeightCorrected (K := K) q t ((wordMatrixEquiv m n).symm f) :=
          Fintype.sum_equiv (wordMatrixEquiv m n) _ _ fun A ↦ by simp
      _ = ∑ f : Fin n → Option (Fin m), ∏ j : Fin n, term j (f j) := by
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          rw [wordMatrixWeightCorrected_def, Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          cases hf : f j with
          | none =>
            refine Finset.prod_eq_one fun i _ ↦ ?_
            change (if decide (f j = some i) then _ else 1) = 1
            rw [hf]; simp
          | some i₀ =>
            rw [Finset.prod_eq_single i₀]
            · change (if decide (f j = some i₀) then _ else 1) = term j (some i₀)
              rw [hf]; simp [term]
            · intro i _ hne
              change (if decide (f j = some i) then _ else 1) = 1
              rw [hf]; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ i₀) h
      _ = ∏ j : Fin n, ∑ o : Option (Fin m), term j o := (Fintype.prod_sum term).symm
      _ = ∏ j : Fin n,
            (1 + MvPolynomial.C ((1 - t) / (1 - q)) *
              (∑ i : Fin m, MvPolynomial.X (Sum.inl i)) * MvPolynomial.X (Sum.inr j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Fintype.sum_option]; dsimp only [term]; rw [Finset.mul_sum, Finset.sum_mul]
  have hRHS :
      ∑ PQ : BoundedWordPair m n, wordPairWeight (K := K) q t PQ =
        ∑ lam ∈ subDiagrams (rectDiagram m n),
          MvPolynomial.rename Sum.inl (macdonaldP q t m lam) *
            MvPolynomial.rename Sum.inr (macdonaldQSquarefree q t n lam) := by
    let e : BoundedWordPair m n ≃
        Σ lam : {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m n)},
          TauCeti.BoundedSSYT m lam.1 × {T : TauCeti.BoundedSSYT n lam.1 // IsPartialSYT T} :=
      { toFun := fun PQ ↦
          ⟨PQ.1.1, PQ.1.2.1, partialSYTDualEquiv n PQ.1.1.1 ⟨PQ.1.2.2, PQ.2⟩⟩
        invFun := fun s ↦
          let Q := (partialSYTDualEquiv n s.1.1).symm s.2.2
          ⟨⟨s.1, s.2.1, Q.1⟩, Q.2⟩
        left_inv := fun ⟨⟨lam, P, Q⟩, hQ⟩ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq (Prod.ext rfl
          (congrArg Subtype.val ((partialSYTDualEquiv n lam.1).symm_apply_apply ⟨Q, hQ⟩)))))
        right_inv := fun ⟨lam, P, T⟩ ↦ Sigma.ext rfl (heq_of_eq (Prod.ext rfl
          ((partialSYTDualEquiv n lam.1).apply_symm_apply T))) }
    calc ∑ PQ : BoundedWordPair m n, wordPairWeight (K := K) q t PQ
        = ∑ s : Σ lam : {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m n)},
              TauCeti.BoundedSSYT m lam.1 × {T : TauCeti.BoundedSSYT n lam.1 // IsPartialSYT T},
            MvPolynomial.rename Sum.inl
              (MvPolynomial.monomial (TauCeti.BoundedSSYT.weight s.2.1) (psiTableau q t s.2.1)) *
            MvPolynomial.rename Sum.inr
              (MvPolynomial.monomial (TauCeti.BoundedSSYT.weight s.2.2.1)
                (phiTableau q t s.2.2.1)) := by
          refine Fintype.sum_equiv e _ _ fun PQ ↦ ?_
          change wordPairWeight (K := K) q t PQ =
            MvPolynomial.rename Sum.inl
              (MvPolynomial.monomial (TauCeti.BoundedSSYT.weight PQ.1.2.1)
                (psiTableau q t PQ.1.2.1)) *
            MvPolynomial.rename Sum.inr
              (MvPolynomial.monomial (TauCeti.BoundedSSYT.weight (partialSYTOfDual PQ.1.2.2 PQ.2))
                (phiTableau q t (partialSYTOfDual PQ.1.2.2 PQ.2)))
          rw [wordPairWeight_def, tableauMonomialX_eq, tableauMonomialY_eq,
            MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, map_mul,
            weight_partialSYTOfDual PQ.1.2.2 PQ.2]
          rw [mul_assoc (MvPolynomial.C (psiTableau q t PQ.1.2.1)),
            mul_comm (MvPolynomial.C (phiTableau q t (partialSYTOfDual PQ.1.2.2 PQ.2))),
            ← mul_assoc (MvPolynomial.C (psiTableau q t PQ.1.2.1)),
            mul_assoc (MvPolynomial.C (psiTableau q t PQ.1.2.1) * _),
            MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
      _ = ∑ lam : {d : YoungDiagram // d ∈ subDiagrams (rectDiagram m n)},
            (∑ P : TauCeti.BoundedSSYT m lam.1,
              MvPolynomial.rename Sum.inl
                (MvPolynomial.monomial (TauCeti.BoundedSSYT.weight P) (psiTableau q t P))) *
            (∑ T : {T : TauCeti.BoundedSSYT n lam.1 // IsPartialSYT T},
              MvPolynomial.rename Sum.inr
                (MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T.1)
                  (phiTableau q t T.1))) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun lam _ ↦ ?_
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = ∑ lam ∈ subDiagrams (rectDiagram m n),
            MvPolynomial.rename Sum.inl (macdonaldP q t m lam) *
              MvPolynomial.rename Sum.inr (macdonaldQSquarefree q t n lam) := by
          rw [← Finset.sum_coe_sort (subDiagrams (rectDiagram m n))
            (fun lam ↦ MvPolynomial.rename Sum.inl (macdonaldP q t m lam) *
              MvPolynomial.rename Sum.inr (macdonaldQSquarefree q t n lam))]
          refine Finset.sum_congr rfl fun lam _ ↦ ?_
          rw [macdonaldP_def, macdonaldQSquarefree_def, map_sum, map_sum]
  rw [← hLHS, hbij, hRHS]

/-- Deterministic word bijection induced by any local dual growth rule `F`. -/
def rskWordEquiv (F : LocalDualGrowthRule) (m n : ℕ) :
    WordMatrix m n ≃ BoundedWordPair m n where
  toFun A := ⟨rskStarEquiv F m n A.1, by
    rw [rskStarEquiv_apply, DualGrowth.toPair_def]
    exact (isPartialSYT_toQ_iff_hasAtMostOnePerCol (ruleGrowthOfMatrix F A.1).1).mpr A.2⟩
  invFun PQ := ⟨(rskStarEquiv F m n).symm PQ.1, by
    have hinv := (rskStarEquiv F m n).apply_symm_apply PQ.1
    rw [rskStarEquiv_apply] at hinv
    have heq := congrArg (fun x : BoundedSSYTPair m n ↦ IsPartialSYT x.2.2) hinv
    rw [DualGrowth.toPair_def] at heq
    exact (isPartialSYT_toQ_iff_hasAtMostOnePerCol _).mp (heq.symm ▸ PQ.2)⟩
  left_inv A := Subtype.ext ((rskStarEquiv F m n).left_inv A.1)
  right_inv PQ := Subtype.ext ((rskStarEquiv F m n).right_inv PQ.1)

/-- As `(q, t) → (0, 0)` within `(0, 1)²`, `qtRS` for words recovers deterministic row-insertion
RS for words. -/
theorem tendsto_qrstWord_zero {m n : ℕ} (A : WordMatrix m n) (PQ : BoundedWordPair m n)
    [Decidable (rskWordEquiv rowLocalRule m n A = PQ)] :
    Tendsto (fun p : ℝ × ℝ ↦ dRSKFwdProb p.1 p.2 A.1 PQ.1)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if rskWordEquiv rowLocalRule m n A = PQ then (1 : ℝ) else 0)) := by
  classical
  have hiff : rskWordEquiv rowLocalRule m n A = PQ ↔ rskStarEquiv rowLocalRule m n A.1 = PQ.1 :=
    Subtype.ext_iff
  convert tendsto_dRSKFwdProb_zero A.1 PQ.1 using 2
  by_cases h1 : rskWordEquiv rowLocalRule m n A = PQ
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

/-- As `(q, t) → (∞, ∞)`, `qtRS` for words recovers deterministic column-insertion RS for words. -/
theorem tendsto_qrstWord_atTop {m n : ℕ} (A : WordMatrix m n) (PQ : BoundedWordPair m n)
    [Decidable (rskWordEquiv colLocalRule m n A = PQ)] :
    Tendsto (fun p : ℝ × ℝ ↦ dRSKFwdProb p.1 p.2 A.1 PQ.1) (atTop ×ˢ atTop)
      (𝓝 (if rskWordEquiv colLocalRule m n A = PQ then (1 : ℝ) else 0)) := by
  classical
  have hiff : rskWordEquiv colLocalRule m n A = PQ ↔ rskStarEquiv colLocalRule m n A.1 = PQ.1 :=
    Subtype.ext_iff
  convert tendsto_dRSKFwdProb_atTop A.1 PQ.1 using 2
  by_cases h1 : rskWordEquiv colLocalRule m n A = PQ
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

/-! ### 3. Counterexample to the Literal Matrix Weight in Corollary 7.2 -/

/-- The `1 × 1` word matrix `[[1]]`. -/
def singleOneWordMatrix : WordMatrix 1 1 :=
  ⟨fun _ _ ↦ true, fun _ ↦ by simp⟩

/-- The unique `1`-bounded SSYT of single-box shape `rectDiagram 1 1`. -/
def singleBoxSSYT : TauCeti.BoundedSSYT 1 (rectDiagram 1 1) :=
  ⟨{ entry := fun _ _ ↦ 0
     row_weak' := fun _ _ ↦ le_rfl
     col_strict' := fun {i₁ i₂ j} hlt hmem ↦ by rw [mem_rectDiagram] at hmem; omega
     zeros' := fun _ ↦ rfl },
   fun _ _ _ ↦ Nat.zero_lt_one⟩

/-- The unique bounded word pair of shape `(1)` for `m = 1, n = 1`. -/
def singleBoxWordPair : BoundedWordPair 1 1 :=
  ⟨⟨⟨rectDiagram 1 1, mem_subDiagrams.mpr le_rfl⟩,
    singleBoxSSYT,
    cast (congrArg (TauCeti.BoundedSSYT 1) (rectDiagram_transpose 1 1).symm) singleBoxSSYT⟩,
   fun j ↦ by
     dsimp only
     have hcard : ((rectDiagram 1 1).transpose).card = 1 := by
       rw [rectDiagram_transpose]; decide
     have hle : TauCeti.BoundedSSYT.weight
         (cast (congrArg (TauCeti.BoundedSSYT 1) (rectDiagram_transpose 1 1).symm)
           singleBoxSSYT) j ≤
         ((rectDiagram 1 1).transpose).card := by
       rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
       exact Finset.card_filter_le _ _
     omega⟩

/-- Counterexample to the literal unweighted matrix weight `ω(A) = ∏ (x_i y_j)^{A_{i,j}}`: for
`m = 1, n = 1`, `A = [[1]]`, and `PQ` of shape `(1)`, compatibility with `ω̄^{RS}(P, Q)` fails
whenever `(q, t)` is generic with `q ≠ t`. -/
theorem cor72_literal_weight_counterexample {K : Type*} [Field K] {q t : K}
    (hqt : IsGenericQT q t) (hne : q ≠ t) :
    matrixWeight (K := K) singleOneWordMatrix.1 *
        MvPolynomial.C (dRSKFwdProb q t singleOneWordMatrix.1 singleBoxWordPair.1) ≠
      MvPolynomial.C (dRSKBwdProb q t singleOneWordMatrix.1 singleBoxWordPair.1) *
        wordPairWeight (K := K) q t singleBoxWordPair := by
  classical
  have hcard1 : (rectDiagram 1 1).card = 1 := by decide
  have hnw1 : nwCount singleOneWordMatrix.1 (Fin.last 1) (Fin.last 1) = 1 := by
    rw [nwCount_def]
    have hfilt : (Finset.univ.filter fun p : Fin 1 × Fin 1 ↦
        p.1.1 < (Fin.last 1).1 ∧ p.2.1 < (Fin.last 1).1 ∧
          singleOneWordMatrix.1 p.1 p.2 = true) = {(0, 0)} := by
      ext ⟨i, j⟩; simp [Fin.eq_zero i, Fin.eq_zero j, singleOneWordMatrix]
    rw [hfilt, Finset.card_singleton]
  have huniq_pair : ∀ Λ : DualGrowth singleOneWordMatrix.1, Λ.toPair = singleBoxWordPair.1 := by
    intro Λ
    have hsh : Λ.toShape = rectDiagram 1 1 := by
      refine eq_of_le_of_card_le Λ.toShape_le_rect ?_
      rw [DualGrowth.toShape_def, Λ.card_eq, hnw1, hcard1]
    rw [DualGrowth.toPair_def]
    refine BoundedSSYTPair.sigma_pair_ext hsh (fun r c ↦ ?_) (fun r c ↦ ?_)
    · by_cases hmem : (r, c) ∈ Λ.toShape
      · have hlt := TauCeti.BoundedSSYT.entry_lt Λ.toP hmem; exact Nat.lt_one_iff.mp hlt
      · exact Λ.toP.1.zeros hmem
    · change Λ.toQ.1 r c = (cast (congrArg (TauCeti.BoundedSSYT 1)
        (rectDiagram_transpose 1 1).symm) singleBoxSSYT).1 r c
      rw [boundedSSYT_cast_val (rectDiagram_transpose 1 1).symm]
      by_cases hmem : (r, c) ∈ Λ.toShape.transpose
      · have hlt := TauCeti.BoundedSSYT.entry_lt Λ.toQ hmem; exact Nat.lt_one_iff.mp hlt
      · exact Λ.toQ.1.zeros hmem
  have hfwd1 : dRSKFwdProb q t singleOneWordMatrix.1 singleBoxWordPair.1 = 1 := by
    have hsum := sum_dRSKFwdProb_eq_one hqt singleOneWordMatrix.1
    rw [Finset.sum_eq_single singleBoxWordPair.1] at hsum
    · exact hsum
    · intro PQ _ hnePQ; rw [dRSKFwdProb_def]
      exact Finset.sum_eq_zero fun Λ _ ↦ by rw [huniq_pair Λ]; simp [hnePQ.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbwd1 : dRSKBwdProb q t singleOneWordMatrix.1 singleBoxWordPair.1 = 1 := by
    have hsum := sum_dRSKBwdProb_eq_one hqt singleBoxWordPair.1
    rw [Finset.sum_eq_single singleOneWordMatrix.1] at hsum
    · exact hsum
    · intro A _ hneA; rw [dRSKBwdProb_def]
      refine Finset.sum_eq_zero fun Λ _ ↦ ?_
      split_ifs with hpair
      · exfalso
        have hA00 : A 0 0 = false := by
          by_contra htrue
          apply hneA; funext i j
          rw [Fin.eq_zero i, Fin.eq_zero j, Bool.eq_true_of_not_eq_false htrue]; rfl
        have hnw0 : nwCount A (Fin.last 1) (Fin.last 1) = 0 := by
          rw [nwCount_def, Finset.card_eq_zero]
          ext ⟨i, j⟩; simp [Fin.eq_zero i, Fin.eq_zero j, hA00]
        have hsh : Λ.toShape = rectDiagram 1 1 := by
          have := congrArg (fun x : BoundedSSYTPair 1 1 ↦ x.1.1) hpair
          rwa [DualGrowth.toPair_def] at this
        have hce : (rectDiagram 1 1).card = 0 := by
          rw [← hsh, DualGrowth.toShape_def, Λ.card_eq, hnw0]
        omega
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcompat := qrstWord_compat hqt singleOneWordMatrix singleBoxWordPair
  rw [hfwd1, hbwd1, map_one, mul_one, one_mul] at hcompat ⊢
  rw [wordMatrixWeightCorrected_eq_C_mul_matrixWeight, hnw1, pow_one] at hcompat
  intro heq
  rw [← hcompat] at heq
  have hmat : matrixWeight (K := K) singleOneWordMatrix.1 =
      MvPolynomial.X (Sum.inl (0 : Fin 1)) * MvPolynomial.X (Sum.inr (0 : Fin 1)) := by
    rw [matrixWeight_def, Finset.univ_unique, Finset.prod_singleton, Finset.prod_singleton]
    change (if true then MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 0) else 1) = _
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have heval := congrArg (MvPolynomial.eval (fun _ ↦ (1 : K))) heq
  simp only [hmat, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one] at heval
  have hq1 : 1 - q ≠ 0 := by
    simpa using hqt.one_sub_pow_mul_pow_ne_zero (a := 1) (b := 0) (Or.inl one_ne_zero)
  have hqt_eq : 1 - q = 1 - t := by
    simpa using ((div_eq_iff hq1).mp heval.symm).symm
  exact hne (sub_right_inj.mp hqt_eq)

/-- Concrete instantiation of `cor72_literal_weight_counterexample` in `ℚ(q, t)`. -/
theorem cor72_literal_weight_counterexample_ratFunc :
    matrixWeight (K := QTRatFunc) singleOneWordMatrix.1 *
        MvPolynomial.C (dRSKFwdProb qVar tVar singleOneWordMatrix.1 singleBoxWordPair.1) ≠
      MvPolynomial.C (dRSKBwdProb qVar tVar singleOneWordMatrix.1 singleBoxWordPair.1) *
        wordPairWeight (K := QTRatFunc) qVar tVar singleBoxWordPair := by
  refine cor72_literal_weight_counterexample isGenericQT_qVar_tVar fun heq ↦ ?_
  rw [qVar_def, tVar_def] at heq
  have hpoly : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 1 :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QTRatFunc heq
  have heval := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (0 : ℚ) else 1)) hpoly
  simp at heval

end WordsProbBij

/-! ### 4. Single-Letter `qtRS` Insertion (Definition 7.3) -/

section QRStInsertion

/-- Validity predicate for inserting letter `i : Fin m` into `T : BoundedSSYT m lam` to obtain
`T' : BoundedSSYT m lam'`, corresponding to a single-column dual growth with column indicator
`fun r ↦ decide (r = i)`. -/
def IsValidQRStInsert {m : ℕ} (i : Fin m) {lam lam' : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (T' : TauCeti.BoundedSSYT m lam') : Prop :=
  (∀ r : Fin (m + 1), (subShape T' r.1).IsVerticalStrip (subShape T r.1)) ∧
  (∀ r : Fin m,
    (subShape T' (r.1 + 1)).card + (subShape T r.1).card =
      (subShape T (r.1 + 1)).card + (subShape T' r.1).card + if r = i then 1 else 0)

/-- Unfolding characterization of `IsValidQRStInsert`. -/
@[simp]
theorem isValidQRStInsert_iff {m : ℕ} (i : Fin m) {lam lam' : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) (T' : TauCeti.BoundedSSYT m lam') :
    IsValidQRStInsert i T T' ↔
      (∀ r : Fin (m + 1), (subShape T' r.1).IsVerticalStrip (subShape T r.1)) ∧
      (∀ r : Fin m,
        (subShape T' (r.1 + 1)).card + (subShape T r.1).card =
          (subShape T (r.1 + 1)).card + (subShape T' r.1).card + if r = i then 1 else 0) :=
  Iff.rfl

/-- Single-column `qtRS` insertion probability of obtaining `T'` when inserting letter `i` into
`T`. -/
noncomputable def qrstInsertProb {K : Type*} [Field K] (q t : K) {m : ℕ} (i : Fin m)
    {lam lam' : YoungDiagram} (T : TauCeti.BoundedSSYT m lam)
    (T' : TauCeti.BoundedSSYT m lam') : K := by
  classical
  exact if IsValidQRStInsert i T T' then
    ∏ r : Fin m,
      fwdProb q t (subShape T (r.1 + 1)) (subShape T' r.1) (subShape T r.1)
        (subShape T' (r.1 + 1))
  else 0

/-- Defining formula for `qrstInsertProb`. -/
theorem qrstInsertProb_def {K : Type*} [Field K] (q t : K) {m : ℕ} (i : Fin m)
    {lam lam' : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) (T' : TauCeti.BoundedSSYT m lam')
    [Decidable (IsValidQRStInsert i T T')] :
    qrstInsertProb q t i T T' =
      if IsValidQRStInsert i T T' then
        ∏ r : Fin m,
          fwdProb q t (subShape T (r.1 + 1)) (subShape T' r.1) (subShape T r.1)
            (subShape T' (r.1 + 1))
      else 0 := by
  classical
  unfold qrstInsertProb; split_ifs <;> rfl

/-- Before the inserted letter `i`, valid `qtRS` insertion leaves all sub-shapes unchanged. -/
theorem IsValidQRStInsert.subShape_eq_of_le {m : ℕ} {i : Fin m} {lam lam' : YoungDiagram}
    {T : TauCeti.BoundedSSYT m lam} {T' : TauCeti.BoundedSSYT m lam'}
    (h : IsValidQRStInsert i T T') {k : ℕ} (hk : k ≤ i.1) :
    subShape T' k = subShape T k := by
  induction k with
  | zero => simp
  | succ k' ih =>
    let rk : Fin m := ⟨k', by omega⟩
    have hne : rk ≠ i := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp only [rk] at this; omega
    have hsq := h.2 rk
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hne, add_zero] at hsq
    dsimp only [rk] at hsq
    rw [ih (by omega)] at hsq
    have hv := h.1 ⟨k' + 1, by omega⟩
    dsimp only at hv
    exact (eq_of_le_of_card_le hv.le (by omega)).symm

/-- Valid `qtRS` insertion of a single letter adds exactly one cell to the shape. -/
theorem IsValidQRStInsert.mem_horizSuperStrips_one {m : ℕ} {i : Fin m} {lam lam' : YoungDiagram}
    {T : TauCeti.BoundedSSYT m lam} {T' : TauCeti.BoundedSSYT m lam'}
    (h : IsValidQRStInsert i T T') : lam' ∈ horizSuperStrips lam 1 := by
  have hcard_aux : ∀ k : ℕ, (hk : k < m + 1) →
      (subShape T' k).card = (subShape T k).card + if i.1 < k then 1 else 0 := by
    intro k hk
    induction k with
    | zero => simp [YoungDiagram.card]
    | succ k' ih =>
      let rk : Fin m := ⟨k', by omega⟩
      have hsq := h.2 rk; have ih' := ih (by omega)
      by_cases hri : rk = i
      · have hval : k' = i.1 := congrArg Fin.val hri
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hri hc] at hsq
        dsimp only [rk] at hsq
        rw [ite_eq_right_iff.mpr (by omega), add_zero] at ih'
        rw [ite_eq_left_iff.mpr (by omega)]; omega
      · have hval : k' ≠ i.1 := fun hc ↦ hri (Fin.ext hc)
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hri, add_zero] at hsq
        dsimp only [rk] at hsq
        split_ifs at ih' ⊢ <;> omega
  have hlast := hcard_aux m (Nat.lt_succ_self m)
  rw [subShape_self, subShape_self, ite_eq_left_iff.mpr (fun hc ↦ absurd i.isLt hc)] at hlast
  have hv := h.1 (Fin.last m)
  rw [Fin.val_last, subShape_self, subShape_self] at hv
  exact mem_horizSuperStrips.mpr
    ⟨interlacedBy_of_le_of_card_diff_le_one hv.le (by omega), by omega⟩

private theorem heq_boundedSSYT_of_subShape {m : ℕ} {d₁ d₂ : YoungDiagram} (hd : d₁ = d₂)
    {T₁ : TauCeti.BoundedSSYT m d₁} {T₂ : TauCeti.BoundedSSYT m d₂}
    (h : ∀ k : Fin (m + 1), subShape T₁ k.1 = subShape T₂ k.1) : HEq T₁ T₂ := by
  subst hd; exact heq_of_eq (boundedSSYT_ext_of_subShape_eq h)

/-- Single-letter `qtRS` insertion probabilities sum to `1` over all bounded SSYTs whose shape
differs from `lam` by one cell. -/
theorem sum_qrstInsertProb_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {m : ℕ} (i : Fin m) {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) :
    ∑ p : (Σ lam' : {d : YoungDiagram // d ∈ horizSuperStrips lam 1},
        TauCeti.BoundedSSYT m lam'.1),
      qrstInsertProb q t i T p.2 = 1 := by
  classical
  let left : Fin (m + 1) → YoungDiagram := fun r ↦ subShape T r.1
  let top : Fin 2 → YoungDiagram := fun _ ↦ ⊥
  let A : BoolMatrix m 1 := fun r _ ↦ decide (r = i)
  have hcorner : left 0 = top 0 := subShape_zero T
  have hlh : ∀ r : Fin m, (left r.succ).InterlacedBy (left r.castSucc) := fun r ↦
    interlacedBy_subShape_succ T r.1
  have htv : ∀ j : Fin 1, (top j.succ).IsVerticalStrip (top j.castSucc) := fun _ ↦
    YoungDiagram.isVerticalStrip_iff.mpr fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩
  let PType := Σ lam' : {d : YoungDiagram // d ∈ horizSuperStrips lam 1},
    TauCeti.BoundedSSYT m lam'.1
  let toValid (g : FwdGrid left top A) : {p : PType // IsValidQRStInsert i T p.2} :=
    let T' : TauCeti.BoundedSSYT m (g.grid (Fin.last m) 1) :=
      chainToBoundedSSYT m (fun r ↦ g.grid r 1) (g.grid_top 1) (fun r ↦ g.interlaced_row r 1)
    have hsub : ∀ r : Fin (m + 1), subShape T' r.1 = g.grid r 1 := fun r ↦
      subShape_chainToBoundedSSYT m (fun k ↦ g.grid k 1) (g.grid_top 1)
        (fun k ↦ g.interlaced_row k 1) r
    have hvalid : IsValidQRStInsert i T T' := (isValidQRStInsert_iff i T T').mpr
      ⟨fun r ↦ by
        rw [hsub r]
        simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, g.grid_left r] using
          g.vertical_col r 0,
       fun r ↦ by
        have h1 := hsub r.succ; have h0 := hsub r.castSucc
        rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0; rw [h1, h0]
        have hsq := g.sq r 0
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, g.grid_left, left, A,
          decide_eq_true_eq] at hsq
        exact hsq⟩
    ⟨⟨⟨g.grid (Fin.last m) 1, hvalid.mem_horizSuperStrips_one⟩, T'⟩, hvalid⟩
  have hsub_toValid : ∀ (g : FwdGrid left top A) (r : Fin (m + 1)),
      subShape (toValid g).1.2 r.1 = g.grid r 1 := fun g r ↦
    subShape_chainToBoundedSSYT m (fun k ↦ g.grid k 1) (g.grid_top 1)
      (fun k ↦ g.interlaced_row k 1) r
  let ofValid (p : {p : PType // IsValidQRStInsert i T p.2}) : FwdGrid left top A :=
    { grid := fun r j ↦ if j = 0 then subShape T r.1 else subShape p.1.2 r.1
      grid_top := fun j ↦ by fin_cases j <;> simp [top]
      grid_left := fun r ↦ by simp [left]
      interlaced_row := fun r j ↦ by
        fin_cases j
        · simpa using interlacedBy_subShape_succ T r.1
        · simpa using interlacedBy_subShape_succ p.1.2 r.1
      vertical_col := fun r j ↦ by fin_cases j; exact p.2.1 r
      sq := fun r j ↦ by fin_cases j; simpa [A] using p.2.2 r }
  let e : FwdGrid left top A ≃ {p : PType // IsValidQRStInsert i T p.2} :=
    { toFun := toValid
      invFun := ofValid
      left_inv := fun g ↦ FwdGrid.ext (funext fun r ↦ funext fun j ↦ by
        fin_cases j
        · exact (g.grid_left r).symm
        · change subShape (toValid g).1.2 r.1 = g.grid r 1
          exact hsub_toValid g r)
      right_inv := fun ⟨⟨⟨lam', hlam'⟩, T'⟩, hvalid⟩ ↦ by
        refine Subtype.ext ?_
        have hfst : (toValid (ofValid ⟨⟨⟨lam', hlam'⟩, T'⟩, hvalid⟩)).1.1 = ⟨lam', hlam'⟩ :=
          Subtype.ext (by
            change (if (1 : Fin 2) = 0 then subShape T (Fin.last m).1
              else subShape T' (Fin.last m).1) = lam'
            simp)
        refine Sigma.ext hfst (heq_boundedSSYT_of_subShape (congrArg Subtype.val hfst) fun k ↦ ?_)
        rw [hsub_toValid]
        change (if (1 : Fin 2) = 0 then subShape T k.1 else subShape T' k.1) = subShape T' k.1
        simp }
  have hgrid := sum_fwdGrid_eq_one hqt m 1 left top hcorner hlh htv A
  calc ∑ p : PType, qrstInsertProb q t i T p.2
      = ∑ p : PType, if IsValidQRStInsert i T p.2 then
          ∏ r : Fin m,
            fwdProb q t (subShape T (r.1 + 1)) (subShape p.2 r.1) (subShape T r.1)
              (subShape p.2 (r.1 + 1))
        else 0 := Finset.sum_congr rfl fun p _ ↦ qrstInsertProb_def q t i T p.2
    _ = ∑ p : {p : PType // IsValidQRStInsert i T p.2},
          ∏ r : Fin m,
            fwdProb q t (subShape T (r.1 + 1)) (subShape p.1.2 r.1) (subShape T r.1)
              (subShape p.1.2 (r.1 + 1)) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype (Finset.univ.filter fun p : PType ↦ IsValidQRStInsert i T p.2)
          (fun _ ↦ by simp) _
    _ = ∑ g : FwdGrid left top A,
          ∏ r : Fin m, ∏ j : Fin 1,
            fwdProb q t (g.grid r.succ j.castSucc) (g.grid r.castSucc j.succ)
              (g.grid r.castSucc j.castSucc) (g.grid r.succ j.succ) := by
        refine (Fintype.sum_equiv e _ _ fun g ↦ ?_).symm
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Finset.univ_unique, Finset.prod_singleton]
        change fwdProb q t (g.grid r.succ 0) (g.grid r.castSucc 1) (g.grid r.castSucc 0)
            (g.grid r.succ 1) =
          fwdProb q t (subShape T (r.1 + 1)) (subShape (toValid g).1.2 r.1) (subShape T r.1)
            (subShape (toValid g).1.2 (r.1 + 1))
        have h1 := hsub_toValid g r.succ; have h0 := hsub_toValid g r.castSucc
        rw [Fin.val_succ] at h1; rw [Fin.val_castSucc] at h0
        rw [h1, h0, g.grid_left r.succ, g.grid_left r.castSucc]; rfl
    _ = 1 := hgrid

end QRStInsertion

end Papers.arxiv_2403_16243
