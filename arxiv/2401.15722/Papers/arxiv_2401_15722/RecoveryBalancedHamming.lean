module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Daniella Bar-Lev, Alberto
   Ravagnani, Eitan Yaakobi, "A Combinatorial Perspective on Random Access Efficiency for DNA
   Storage", arXiv:2401.15722, https://arxiv.org/abs/2401.15722, DOI:
   https://doi.org/10.1109/tit.2025.3623202. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2401_15722.AverageExpectation
public import Papers.arxiv_2401_15722.ProjectiveHyperplanes

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_15722.GeneralFormulas
import Papers.arxiv_2401_15722.RecoveryBalancedFamilies

/-!
# Recovery Balance of q-ary Projective Hamming Codes

Formalization of Proposition `\ref{prop:betahamm}` (repaired) from Section `\ref{sec:rec_bal}`
(`L1199–1266`) of Gruica, Bar-Lev, Ravagnani, and Yaakobi (`arXiv:2401.15722`):

- Minimal recovery set classification for projective Hamming codes
  (`mem_minimalRecoverySets_projectiveHammingCode_iff`).
- Repaired `\widetilde{\beta}_i(s, j)` formula (`betaTilde_projectiveHammingCode`) via subspace
  Möbius inversion (`gammaHamm`), resolving the `{p}` singleton term at `s = 1, j = 1`, the
  `gammaHamm q k 0 0` boundary at `s = 1, j = (q^k-1)/(q-1)`, and the overlapping `v = 0`/`v = 1`
  branches at `q = 2, j = 2^k - 2`.
- Recovery balance (`isRecoveryBalanced_projectiveHammingCode`) and systematic depth `n - k`
  (`TMax_projectiveHammingCode_of_isSystematic`,
  `TMax_reindex_projectiveHammingCode_of_isSystematic`), plus `[7, 4]_2` witness checks.

## Main declarations

- `mem_minimalRecoverySets_projectiveHammingCode_iff`, `betaTilde_projectiveHammingCode`.
- `isRecoveryBalanced_projectiveHammingCode`, `TMax_projectiveHammingCode_of_isSystematic`,
  `TMax_reindex_projectiveHammingCode_of_isSystematic`.
- `gammaHamm_two_three_eval`, `betaTilde_binaryHamming_seven_four_one_one`,
  `betaTilde_binaryHamming_seven_four_one_seven`, `betaTilde_binaryHamming_seven_four_two_six`,
  `betaTilde_binaryHamming_seven_four_three_six`, `TMax_binaryHamming_seven_four_eq_four`,
  `TMax_binaryHammingCode_three_of_isSystematic`.

## Formalization Notes

See `README.md#formalization-notes` for Proposition `\ref{prop:betahamm}` repairs.
-/

public section

namespace Papers.arxiv_2401_15722

section HammingCodes

private lemma col_ne_zero_projectiveHammingCode {F κ : Type*} [Field F] [Finite F]
    [Fintype κ] {k : ℕ} (hk : 2 ≤ k) [Fintype (Projectivization F (Fin k → F))]
    {G : Matrix κ (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.projectiveHammingCode F (Fin k → F)).IsGeneratorMatrix G)
    (p : Projectivization F (Fin k → F)) : G.col p ≠ 0 := by
  cases nonempty_fintype F
  classical
  intro hp0
  have hdual : (Pi.single p (1 : F) : Projectivization F (Fin k → F) → F) ∈
      (TauCeti.projectiveHammingCode F (Fin k → F)).euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro w hw
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG] at hw
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
    simp only [dotProduct, Matrix.vecMul_apply]
    have hsum : (∑ r : κ, a r * G r p) = 0 := Finset.sum_eq_zero fun r _ ↦ by
      have hcolr := congrFun hp0 r
      rw [Matrix.col_apply, Pi.zero_apply] at hcolr; simp [hcolr]
    rw [Finset.sum_eq_single p (fun q _ hqp ↦ by simp [Pi.single_eq_of_ne hqp])
      (fun hp ↦ absurd (Finset.mem_univ p) hp), Pi.single_eq_same, mul_one]
    exact hsum
  rw [TauCeti.euclideanDual_projectiveHammingCode] at hdual
  have _ : Nontrivial (Fin k → F) :=
    Module.nontrivial_of_finrank_pos (R := F) (by rw [Module.finrank_fin_fun]; omega)
  have hne : (Pi.single p (1 : F) : Projectivization F (Fin k → F) → F) ≠ 0 := fun h ↦
    one_ne_zero (α := F) (by simpa using congrFun h p)
  have hwt := TauCeti.hammingNorm_eq_of_mem_simplexCode hdual hne
  have h1 : hammingNorm (Pi.single p (1 : F) : Projectivization F (Fin k → F) → F) = 1 := by
    rw [TauCeti.hammingNorm_eq_ncard_support]
    have hsupp : Function.support (Pi.single p (1 : F) :
        Projectivization F (Fin k → F) → F) = {p} := by
      ext q; simp [eq_comm]
    rw [hsupp, Set.ncard_singleton]
  have hpow : 2 ≤ Fintype.card F ^ (Module.finrank F (Fin k → F) - 1) := by
    rw [Module.finrank_fin_fun]
    calc 2 = 2 ^ 1 := by decide
      _ ≤ Fintype.card F ^ (k - 1) :=
        le_trans (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k - 1))
          (Nat.pow_le_pow_left (Nat.succ_le_of_lt Fintype.one_lt_card) (k - 1))
  omega

/-- Classification of minimal recovery sets for a coordinate `p` of a projective Hamming code:
either the singleton `{p}` or `{r | r.rep ∉ H} \ {p}` for a hyperplane `H` avoiding `p.rep`. -/
theorem mem_minimalRecoverySets_projectiveHammingCode_iff {F κ : Type*} [Field F]
    [Finite F] [Fintype κ] {k : ℕ} (hk : 2 ≤ k) [Fintype (Projectivization F (Fin k → F))]
    {G : Matrix κ (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.projectiveHammingCode F (Fin k → F)).IsGeneratorMatrix G)
    (p : Projectivization F (Fin k → F)) (R : Set (Projectivization F (Fin k → F))) :
    R ∈ minimalRecoverySets G (G.col p) ↔
      R = {p} ∨
        ∃ H : {H : Submodule F (Fin k → F) // Module.finrank F H = k - 1 ∧ p.rep ∉ H},
          R = {r : Projectivization F (Fin k → F) | r.rep ∉ H.1} \ {p} := by
  cases nonempty_fintype F
  classical
  let V := Fin k → F
  let P := Projectivization F V
  have _ : Nontrivial V :=
    Module.nontrivial_of_finrank_pos (R := F) (by rw [Module.finrank_fin_fun]; omega)
  constructor
  · intro hR
    by_cases hpR : p ∈ R
    · exact Or.inl
        (eq_singleton_of_isMinimalRecoverySet_col_mem (mem_minimalRecoverySets_iff.mp hR) hpR)
    · rw [mem_minimalRecoverySets_iff,
        isMinimalRecoverySet_col_iff_exists_minimal_support_mem_euclideanDual hG hpR] at hR
      obtain ⟨x, hx, hpx, rfl, -⟩ := hR
      rw [TauCeti.euclideanDual_projectiveHammingCode, TauCeti.mem_simplexCode] at hx
      obtain ⟨φ, rfl⟩ := hx
      have hφ0 : φ ≠ 0 := fun h0 ↦ by simp [h0] at hpx
      have hsurj_φ : Function.Surjective φ := fun c ↦ by
        obtain ⟨v, hv⟩ := not_forall.mp (LinearMap.ext_iff.not.mp hφ0)
        simp only [LinearMap.zero_apply] at hv
        exact ⟨(c * (φ v)⁻¹) • v, by simp [mul_assoc, inv_mul_cancel₀ hv]⟩
      have hker_dim : Module.finrank F (LinearMap.ker φ) = k - 1 := by
        have h1 := φ.finrank_range_add_finrank_ker
        have hF : Module.finrank F F = 1 := Module.finrank_self F
        rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, hF, Module.finrank_fin_fun] at h1
        omega
      have hp_ker : p.rep ∉ LinearMap.ker φ := by
        simpa [Function.mem_support, TauCeti.projectiveEvalLinearMap_apply] using hpx
      refine Or.inr ⟨⟨LinearMap.ker φ, hker_dim, hp_ker⟩, ?_⟩
      ext r; simp [Function.mem_support, TauCeti.projectiveEvalLinearMap_apply]
  · rintro (rfl | ⟨H, rfl⟩)
    · rw [mem_minimalRecoverySets_iff, isMinimalRecoverySet_col_singleton_iff]
      exact col_ne_zero_projectiveHammingCode hk hG p
    · have hp_not : p ∉ {r : P | r.rep ∉ H.1} \ {p} := fun h ↦ h.2 rfl
      rw [mem_minimalRecoverySets_iff,
        isMinimalRecoverySet_col_iff_exists_minimal_support_mem_euclideanDual hG hp_not]
      have hdimq : Module.finrank F (V ⧸ H.1) = Module.finrank F F := by
        have hsum := Submodule.finrank_quotient_add_finrank H.1
        have hF : Module.finrank F F = 1 := Module.finrank_self F
        have hV : Module.finrank F V = k := Module.finrank_fin_fun F
        rw [H.2.1, hV] at hsum
        dsimp only [V]
        rw [hF]; omega
      let eQ : (V ⧸ H.1) ≃ₗ[F] F := LinearEquiv.ofFinrankEq (V ⧸ H.1) F hdimq
      let φ : Module.Dual F V := eQ.toLinearMap.comp H.1.mkQ
      let x := TauCeti.projectiveEvalLinearMap F V φ
      have hx_dual : x ∈ (TauCeti.projectiveHammingCode F V).euclideanDual := by
        rw [TauCeti.euclideanDual_projectiveHammingCode, TauCeti.mem_simplexCode]
        exact ⟨φ, rfl⟩
      have hsupp : Function.support x = {r : P | r.rep ∉ H.1} := by
        ext r
        simp only [Function.mem_support, ne_eq, x, TauCeti.projectiveEvalLinearMap_apply, φ,
          LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff eQ eQ.injective,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rfl
      have hx0 : x ≠ 0 := fun hx ↦ by
        have hp_supp : p ∈ Function.support x := by rw [hsupp]; exact H.2.2
        rw [hx] at hp_supp; simp at hp_supp
      refine ⟨x, hx_dual, by rw [hsupp]; exact H.2.2, by rw [hsupp], fun y hy hy0 hyx ↦ ?_⟩
      rw [TauCeti.euclideanDual_projectiveHammingCode] at hy hx_dual
      have hnx := TauCeti.hammingNorm_eq_of_mem_simplexCode hx_dual hx0
      have hny := TauCeti.hammingNorm_eq_of_mem_simplexCode hy hy0
      have hcard_eq : (Function.support y).ncard = (Function.support x).ncard := by
        rw [← TauCeti.hammingNorm_eq_ncard_support, ← TauCeti.hammingNorm_eq_ncard_support,
          hny, hnx]
      exact Set.eq_of_subset_of_ncard_le hyx hcard_eq.ge (Set.toFinite _)

private lemma recSetOfHyp_injective {F : Type*} [Field F] {k : ℕ}
    (p : Projectivization F (Fin k → F)) :
    Function.Injective (fun H : {H : Submodule F (Fin k → F) //
        Module.finrank F H = k - 1 ∧ p.rep ∉ H} ↦
      ({r : Projectivization F (Fin k → F) | r.rep ∉ H.1} \ {p})) := by
  intro H₁ H₂ hseq
  dsimp only at hseq
  have hmem_p : ∀ r : Projectivization F (Fin k → F), r.rep ∉ H₁.1 ↔ r.rep ∉ H₂.1 := fun r ↦ by
    by_cases hrp : r = p
    · subst hrp; exact ⟨fun _ ↦ H₂.2.2, fun _ ↦ H₁.2.2⟩
    · have h1 : r.rep ∉ H₁.1 ↔ r ∈ {r | r.rep ∉ H₁.1} \ {p} := ⟨fun h ↦ ⟨h, hrp⟩, fun h ↦ h.1⟩
      have h2 : r.rep ∉ H₂.1 ↔ r ∈ {r | r.rep ∉ H₂.1} \ {p} := ⟨fun h ↦ ⟨h, hrp⟩, fun h ↦ h.1⟩
      rw [h1, h2, hseq]
  apply Subtype.ext; ext v
  by_cases hv : v = 0
  · simp [hv]
  · let r := Projectivization.mk F v hv
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
    have hv1 : v ∈ H₁.1 ↔ r.rep ∈ H₁.1 := by
      rw [← ha]; exact ⟨fun h ↦ H₁.1.smul_mem a h, fun h ↦ by
        simpa [smul_smul] using H₁.1.smul_mem (a⁻¹ : Fˣ) h⟩
    have hv2 : v ∈ H₂.1 ↔ r.rep ∈ H₂.1 := by
      rw [← ha]; exact ⟨fun h ↦ H₂.1.smul_mem a h, fun h ↦ by
        simpa [smul_smul] using H₂.1.smul_mem (a⁻¹ : Fˣ) h⟩
    rw [hv1, hv2, not_iff_not.mp (hmem_p r)]

/-- Proposition `\ref{prop:betahamm}` (repaired): for the `q`-ary projective Hamming code of
redundancy `k ≥ 2`, `p : Projectivization F (Fin k → F)`, `s ≥ 1`, and `j : ℕ`,
`betaTilde G p s j` equals the `{p}` singleton contribution (`1` iff `s = 1 ∧ j = 1`) plus the sum
over `v < k` of `gammaHamm q k s v` (when `j = (q^k-q^v)/(q-1)-1`) and `gammaHamm q k (s-1) v`
(when `2 ≤ s` and `j = (q^k-q^v)/(q-1)`). -/
theorem betaTilde_projectiveHammingCode {F κ : Type*} [Field F] [Fintype F]
    [Fintype κ] {k : ℕ} (hk : 2 ≤ k) [Fintype (Projectivization F (Fin k → F))]
    {G : Matrix κ (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.projectiveHammingCode F (Fin k → F)).IsGeneratorMatrix G)
    (p : Projectivization F (Fin k → F)) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    ((betaTilde G p s j : ℕ) : ℤ) =
      (if s = 1 ∧ j = 1 then (1 : ℤ) else 0) +
        ∑ v ∈ Finset.range k,
          ((if j = (Fintype.card F ^ k - Fintype.card F ^ v) / (Fintype.card F - 1) - 1 then
              gammaHamm (Fintype.card F) k s v
            else 0) +
           (if 2 ≤ s ∧ j = (Fintype.card F ^ k - Fintype.card F ^ v) / (Fintype.card F - 1) then
              gammaHamm (Fintype.card F) k (s - 1) v
            else 0)) := by
  classical
  let V := Fin k → F
  let P := Projectivization F V
  let q := Fintype.card F
  let HSet := {H : Submodule F V // Module.finrank F H = k - 1 ∧ p.rep ∉ H}
  let _ : Fintype HSet := Fintype.ofFinite _
  let infH : Finset HSet → Submodule F V := fun ℋ ↦ ℋ.inf fun H ↦ (H.1 : Submodule F V)
  have mem_infH : ∀ {v : V} {ℋ : Finset HSet}, v ∈ infH ℋ ↔ ∀ H ∈ ℋ, v ∈ H.1 := by
    intro v ℋ
    induction ℋ using Finset.induction_on with
    | empty => simp [infH]
    | @insert H ℋ _ ih =>
      simp only [infH, Finset.inf_insert, Submodule.mem_inf, Finset.mem_insert,
        forall_eq_or_imp]
      exact and_congr_right fun _ ↦ ih
  let recSet : HSet ⊕ Unit → Set P := fun x ↦ match x with
    | Sum.inl H => {r : P | r.rep ∉ H.1} \ {p}
    | Sum.inr () => {p}
  have hrec_inj : Function.Injective recSet := by
    rintro (H₁ | ⟨⟨⟩⟩) (H₂ | ⟨⟨⟩⟩) heq
    · exact congrArg Sum.inl (recSetOfHyp_injective p heq)
    · exfalso; have hp_in : p ∈ recSet (Sum.inl H₁) := by rw [heq]; exact Set.mem_singleton p
      exact hp_in.2 rfl
    · exfalso; have hp_in : p ∈ recSet (Sum.inl H₂) := by rw [← heq]; exact Set.mem_singleton p
      exact hp_in.2 rfl
    · rfl
  have hrec_mem : ∀ x : HSet ⊕ Unit, recSet x ∈ minimalRecoverySets G (G.col p) := by
    rintro (H | ⟨⟨⟩⟩)
    · exact (mem_minimalRecoverySets_projectiveHammingCode_iff hk hG p _).mpr (Or.inr ⟨H, rfl⟩)
    · exact (mem_minimalRecoverySets_projectiveHammingCode_iff hk hG p _).mpr (Or.inl rfl)
  have hrec_surj : ∀ R ∈ minimalRecoverySets G (G.col p), ∃ x : HSet ⊕ Unit, recSet x = R := by
    intro R hR
    rcases (mem_minimalRecoverySets_projectiveHammingCode_iff hk hG p R).mp hR with rfl | ⟨H, rfl⟩
    · exact ⟨Sum.inr (), rfl⟩
    · exact ⟨Sum.inl H, rfl⟩
  let recUnion : Finset (HSet ⊕ Unit) → Set P := fun T ↦ ⋃ x ∈ T, recSet x
  have hbeta_eq :
      betaTilde G p s j =
        (Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦
          T.card = s ∧ (recUnion T).ncard = j).card := by
    have himgS : ∀ S : Set (Set P), S ⊆ minimalRecoverySets G (G.col p) →
        recSet '' ((Finset.univ.filter fun x ↦ recSet x ∈ S) : Set (HSet ⊕ Unit)) = S := by
      intro S hSsub; ext R
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx, fun hRS ↦ ?_⟩
      obtain ⟨x, hx⟩ := hrec_surj R (hSsub hRS)
      exact ⟨x, hx.symm ▸ hRS, hx⟩
    rw [betaTilde_def, betaVec_def, Nat.card_eq_fintype_card]
    let eBeta :
        {S : Set (Set P) //
          S ⊆ minimalRecoverySets G (G.col p) ∧ S.ncard = s ∧ (⋃₀ S).ncard = j} ≃
        Finset.univ.filter (fun T : Finset (HSet ⊕ Unit) ↦
          T.card = s ∧ (recUnion T).ncard = j) :=
      { toFun := fun ⟨S, hSsub, hScard, hSunion⟩ ↦
          ⟨Finset.univ.filter fun x ↦ recSet x ∈ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hcard : (Finset.univ.filter fun x ↦ recSet x ∈ S).card = S.ncard := by
              rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hrec_inj,
                himgS S hSsub]
            have hunion : recUnion (Finset.univ.filter fun x ↦ recSet x ∈ S) = ⋃₀ S := by
              ext r; simp only [recUnion, Set.mem_iUnion, Finset.mem_filter,
                Finset.mem_univ, true_and, Set.mem_sUnion, exists_prop]
              refine ⟨fun ⟨x, hx, hr⟩ ↦ ⟨recSet x, hx, hr⟩, fun ⟨R, hRS, hrR⟩ ↦ ?_⟩
              obtain ⟨x, hx⟩ := hrec_surj R (hSsub hRS)
              exact ⟨x, hx.symm ▸ hRS, hx.symm ▸ hrR⟩
            exact ⟨hcard.trans hScard, hunion.symm ▸ hSunion⟩⟩⟩
        invFun := fun ⟨T, hT⟩ ↦
          ⟨recSet '' (T : Set (HSet ⊕ Unit)), by rintro _ ⟨x, _, rfl⟩; exact hrec_mem x, by
            rw [Set.ncard_image_of_injective _ hrec_inj, Set.ncard_coe_finset]
            exact (Finset.mem_filter.mp hT).2.1, by
            have hu : ⋃₀ (recSet '' (T : Set (HSet ⊕ Unit))) = recUnion T := by
              ext r; simp [recUnion]
            rw [hu]; exact (Finset.mem_filter.mp hT).2.2⟩
        left_inv := fun ⟨S, hSsub, _, _⟩ ↦ Subtype.ext (himgS S hSsub)
        right_inv := fun ⟨T, _⟩ ↦ Subtype.ext <| by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image,
            Finset.mem_coe]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ hrec_inj hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩ }
    rw [Fintype.card_congr eBeta, Fintype.card_coe]
  have hpart_T :
      (Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦
          T.card = s ∧ (recUnion T).ncard = j).card =
        (Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦
            Sum.inr () ∉ T ∧ T.card = s ∧ (recUnion T).ncard = j).card +
          (Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦
            Sum.inr () ∈ T ∧ T.card = s ∧ (recUnion T).ncard = j).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦ T.card = s ∧ (recUnion T).ncard = j)
      (fun T ↦ Sum.inr () ∉ T)]
    congr 1 <;> [skip; skip] <;>
    · congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hunion_ℋ : ∀ ℋ : Finset HSet, ℋ.Nonempty →
      p.rep ∉ infH ℋ ∧
        (⋃ H ∈ ℋ, ({r : P | r.rep ∉ H.1} \ {p})) = {r : P | r.rep ∉ infH ℋ} \ {p} ∧
        ({r : P | r.rep ∉ infH ℋ} \ {p}).ncard =
          (q ^ k - q ^ Module.finrank F (infH ℋ)) / (q - 1) - 1 ∧
        ({r : P | r.rep ∉ infH ℋ}).ncard =
          (q ^ k - q ^ Module.finrank F (infH ℋ)) / (q - 1) := by
    intro ℋ ⟨H₀, hH₀⟩
    have hpW : p.rep ∉ infH ℋ := fun hp ↦ H₀.2.2 ((Finset.inf_le hH₀ : infH ℋ ≤ H₀.1) hp)
    have hUeq : (⋃ H ∈ ℋ, ({r : P | r.rep ∉ H.1} \ {p})) = {r : P | r.rep ∉ infH ℋ} \ {p} := by
      ext r; simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, exists_prop]
      constructor
      · rintro ⟨H, hHℋ, hrH, hrp⟩
        exact ⟨fun hrW ↦ hrH ((Finset.inf_le hHℋ : infH ℋ ≤ H.1) hrW), hrp⟩
      · rintro ⟨hrW, hrp⟩
        have hnot : ¬ ∀ H ∈ ℋ, r.rep ∈ H.1 := fun hall ↦ hrW (mem_infH.mpr hall)
        push Not at hnot; obtain ⟨H, hHℋ, hrH⟩ := hnot; exact ⟨H, hHℋ, hrH, hrp⟩
    have hnot_card : ({r : P | r.rep ∉ infH ℋ}).ncard =
        (q ^ k - q ^ Module.finrank F (infH ℋ)) / (q - 1) := by
      rw [Set.ncard_ofPred]; simpa [V, q] using card_proj_notMem_submodule (infH ℋ)
    have hsdiff_card : ({r : P | r.rep ∉ infH ℋ} \ {p}).ncard =
        (q ^ k - q ^ Module.finrank F (infH ℋ)) / (q - 1) - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hpW), Set.ncard_singleton, hnot_card]
    exact ⟨hpW, hUeq, hsdiff_card, hnot_card⟩
  have hpart1 :
      ((Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦
          Sum.inr () ∉ T ∧ T.card = s ∧ (recUnion T).ncard = j).card : ℤ) =
        ∑ v ∈ Finset.range k,
          if j = (q ^ k - q ^ v) / (q - 1) - 1 then gammaHamm q k s v else 0 := by
    let gdim₁ : ℕ → Prop := fun v ↦ (q ^ k - q ^ v) / (q - 1) - 1 = j
    let S₁ := Finset.univ.filter fun ℋ : Finset HSet ↦
      ℋ.card = s ∧ gdim₁ (Module.finrank F (infH ℋ))
    let φ₁ : Finset HSet → Finset (HSet ⊕ Unit) := fun ℋ ↦ ℋ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hφ₁_inj : Function.Injective φ₁ := fun ℋ₁ ℋ₂ h ↦ Finset.ext fun H ↦ by
      simpa [φ₁] using iff_of_eq (congrArg (fun T : Finset (HSet ⊕ Unit) ↦ Sum.inl H ∈ T) h)
    have himg₁ :
        (Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦
            Sum.inr () ∉ T ∧ T.card = s ∧ (recUnion T).ncard = j) = S₁.image φ₁ := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S₁, gdim₁]
      constructor
      · rintro ⟨hin, hcard, hun⟩
        let ℋ := T.preimage Sum.inl Sum.inl_injective.injOn
        have hmap : φ₁ ℋ = T := by ext x; rcases x with H | ⟨⟨⟩⟩ <;> simp [φ₁, ℋ, hin]
        have hℋcard : ℋ.card = s := by
          have hc := congrArg Finset.card hmap; rwa [Finset.card_map, hcard] at hc
        have hℋne : ℋ.Nonempty := Finset.card_pos.mp (by omega)
        have hrec : recUnion T = ⋃ H ∈ ℋ, ({r : P | r.rep ∉ H.1} \ {p}) := by
          rw [← hmap]; ext r; simp [recUnion, recSet, φ₁]
        have huc := (hunion_ℋ ℋ hℋne).2.2.1
        rw [← (hunion_ℋ ℋ hℋne).2.1, ← hrec] at huc
        exact ⟨ℋ, ⟨hℋcard, huc.symm.trans hun⟩, hmap⟩
      · rintro ⟨ℋ, ⟨hℋcard, hℋdim⟩, rfl⟩
        have hℋne : ℋ.Nonempty := Finset.card_pos.mp (by omega)
        have hrec : recUnion (φ₁ ℋ) = ⋃ H ∈ ℋ, ({r : P | r.rep ∉ H.1} \ {p}) := by
          ext r; simp [recUnion, recSet, φ₁]
        have huc := (hunion_ℋ ℋ hℋne).2.2.1
        rw [← (hunion_ℋ ℋ hℋne).2.1, ← hrec] at huc
        exact ⟨by simp [φ₁], by simp [φ₁, hℋcard], huc.trans hℋdim⟩
    rw [himg₁, Finset.card_image_of_injective S₁ hφ₁_inj,
      sum_gammaHamm_of_finset_filter p hs gdim₁]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp only [q, gdim₁]; simp [eq_comm]
  have hpart2 :
      ((Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦
          Sum.inr () ∈ T ∧ T.card = s ∧ (recUnion T).ncard = j).card : ℤ) =
        (if s = 1 ∧ j = 1 then (1 : ℤ) else 0) +
          ∑ v ∈ Finset.range k,
            if 2 ≤ s ∧ j = (q ^ k - q ^ v) / (q - 1) then gammaHamm q k (s - 1) v else 0 := by
    rcases Nat.eq_or_lt_of_le hs with rfl | hs2
    · have hif_eq : ∀ T : Finset (HSet ⊕ Unit),
          (Sum.inr () ∈ T ∧ T.card = 1 ∧ (recUnion T).ncard = j) ↔
            (T = {Sum.inr ()} ∧ j = 1) := fun T ↦ by
        constructor
        · rintro ⟨hin, hcard, hun⟩
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
          obtain rfl : Sum.inr () = x := Finset.mem_singleton.mp hin
          have hrec : recUnion {Sum.inr ()} = ({p} : Set P) := by ext r; simp [recUnion, recSet]
          rw [hrec, Set.ncard_singleton] at hun; exact ⟨rfl, hun.symm⟩
        · rintro ⟨rfl, rfl⟩
          have hrec : recUnion {Sum.inr ()} = ({p} : Set P) := by ext r; simp [recUnion, recSet]
          exact ⟨Finset.mem_singleton_self _, Finset.card_singleton _,
            by rw [hrec, Set.ncard_singleton]⟩
      have hfilt_eq :
          Finset.univ.filter (fun T : Finset (HSet ⊕ Unit) ↦
              Sum.inr () ∈ T ∧ T.card = 1 ∧ (recUnion T).ncard = j) =
            if j = 1 then {{Sum.inr ()}} else ∅ := by
        ext T; split_ifs with hj1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hif_eq T]; simp [hj1]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; exact hj1 ((hif_eq T).mp h).2
      have hsum0 :
          (∑ v ∈ Finset.range k,
            if 2 ≤ 1 ∧ j = (q ^ k - q ^ v) / (q - 1) then gammaHamm q k (1 - 1) v else 0) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by simp
      rw [hfilt_eq, hsum0, add_zero]
      by_cases hj1 : j = 1 <;> simp [hj1]
    · have hs2' : 2 ≤ s := hs2
      have hs1_not : ¬ (s = 1 ∧ j = 1) := fun h ↦ by omega
      simp only [hs1_not, ↓reduceIte, zero_add]
      let gdim₂ : ℕ → Prop := fun v ↦ (q ^ k - q ^ v) / (q - 1) = j
      let S₂ := Finset.univ.filter fun ℋ : Finset HSet ↦
        ℋ.card = s - 1 ∧ gdim₂ (Module.finrank F (infH ℋ))
      let φ₂ : Finset HSet → Finset (HSet ⊕ Unit) :=
        fun ℋ ↦ insert (Sum.inr ()) (ℋ.map ⟨Sum.inl, Sum.inl_injective⟩)
      have hφ₂_inj : Function.Injective φ₂ := fun ℋ₁ ℋ₂ h ↦ Finset.ext fun H ↦ by
        simpa [φ₂] using iff_of_eq (congrArg (fun T : Finset (HSet ⊕ Unit) ↦ Sum.inl H ∈ T) h)
      have hrec_φ₂ : ∀ ℋ : Finset HSet, ℋ.Nonempty →
          (recUnion (φ₂ ℋ)).ncard = (q ^ k - q ^ Module.finrank F (infH ℋ)) / (q - 1) := by
        intro ℋ hℋ
        have huc := hunion_ℋ ℋ hℋ
        have h1 : recUnion (φ₂ ℋ) = insert p (⋃ H ∈ ℋ, ({r : P | r.rep ∉ H.1} \ {p})) := by
          ext r; simp only [recUnion, Finset.mem_insert, Finset.mem_map, Set.mem_iUnion,
            Set.mem_insert_iff, exists_prop, φ₂]
          constructor
          · rintro ⟨x, rfl | ⟨H, hH, rfl⟩, hr⟩
            · exact Or.inl (by simpa [recSet] using hr)
            · exact Or.inr ⟨H, hH, by simpa [recSet] using hr⟩
          · rintro (rfl | ⟨H, hH, hr⟩)
            · exact ⟨Sum.inr (), Or.inl rfl, by simp [recSet]⟩
            · exact ⟨Sum.inl H, Or.inr ⟨H, hH, rfl⟩, by simpa [recSet] using hr⟩
        have hW : recUnion (φ₂ ℋ) = {r : P | r.rep ∉ infH ℋ} := by
          rw [h1, huc.2.1]; ext r
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ huc.1) (fun h1 ↦ h1.1),
            fun h ↦ if hrp : r = p then Or.inl hrp else Or.inr ⟨h, hrp⟩⟩
        rw [hW]; exact huc.2.2.2
      have himg₂ :
          (Finset.univ.filter fun T : Finset (HSet ⊕ Unit) ↦
              Sum.inr () ∈ T ∧ T.card = s ∧ (recUnion T).ncard = j) = S₂.image φ₂ := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S₂, gdim₂]
        constructor
        · rintro ⟨hin, hcard, hun⟩
          let ℋ := T.preimage Sum.inl Sum.inl_injective.injOn
          have hmap : φ₂ ℋ = T := by ext x; rcases x with H | ⟨⟨⟩⟩ <;> simp [φ₂, ℋ, hin]
          have hin_not : Sum.inr () ∉ ℋ.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
          have hℋcard : ℋ.card = s - 1 := by
            have hc := congrArg Finset.card hmap
            rw [show φ₂ ℋ = insert (Sum.inr ()) (ℋ.map ⟨Sum.inl, Sum.inl_injective⟩) from rfl,
              Finset.card_insert_of_notMem hin_not, Finset.card_map, hcard] at hc
            omega
          have hℋne : ℋ.Nonempty := Finset.card_pos.mp (by omega)
          have huc := hrec_φ₂ ℋ hℋne; rw [hmap] at huc
          exact ⟨ℋ, ⟨hℋcard, huc.symm.trans hun⟩, hmap⟩
        · rintro ⟨ℋ, ⟨hℋcard, hℋdim⟩, rfl⟩
          have hℋne : ℋ.Nonempty := Finset.card_pos.mp (by omega)
          have hin_not : Sum.inr () ∉ ℋ.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
          refine ⟨Finset.mem_insert_self _ _, ?_, (hrec_φ₂ ℋ hℋne).trans hℋdim⟩
          change (insert (Sum.inr ()) (ℋ.map ⟨Sum.inl, Sum.inl_injective⟩)).card = s
          rw [Finset.card_insert_of_notMem hin_not, Finset.card_map, hℋcard]; omega
      rw [himg₂, Finset.card_image_of_injective S₂ hφ₂_inj,
        sum_gammaHamm_of_finset_filter p (by omega : 1 ≤ s - 1) gdim₂]
      refine Finset.sum_congr rfl fun v _ ↦ ?_; dsimp only [q, gdim₂]; simp [hs2', eq_comm]
  rw [hbeta_eq, hpart_T, Nat.cast_add, hpart1, hpart2]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Proposition `\ref{prop:betahamm}`: for every finite field `F` and nontrivial
finite-dimensional `F`-vector space `V`, the projective Hamming code
`TauCeti.projectiveHammingCode F V` is recovery balanced. -/
theorem isRecoveryBalanced_projectiveHammingCode (F V : Type*) [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    [Fintype (Projectivization F V)] :
    IsRecoveryBalanced (TauCeti.projectiveHammingCode F V) := by
  cases nonempty_fintype F
  let k := Module.finrank F V
  have hk1 : 1 ≤ k := Module.finrank_pos
  rcases Nat.eq_or_lt_of_le hk1 with hk_one | hk2
  · have hsub : Subsingleton (Projectivization F V) := by
      rw [← Finite.card_le_one_iff_subsingleton, card_proj_eq_geom_sum]
      dsimp only [k] at hk_one; rw [← hk_one]; simp
    rw [isRecoveryBalanced_def]; intro i j; rw [Subsingleton.elim i j]
  · have _ : Nontrivial (Fin k → F) :=
      Module.nontrivial_of_finrank_pos (R := F) (by rw [Module.finrank_fin_fun]; omega)
    let _ : Fintype (Projectivization F (Fin k → F)) := Fintype.ofFinite _
    have hbal_fin : IsRecoveryBalanced (TauCeti.projectiveHammingCode F (Fin k → F)) := by
      refine isRecoveryBalanced_of_betaTilde_const
        (canonicalGeneratorMatrix_isGeneratorMatrix
          (TauCeti.projectiveHammingCode F (Fin k → F))) ?_
      intro p p' s l hs _ _
      exact Nat.cast_injective (R := ℤ)
        ((betaTilde_projectiveHammingCode (by omega : 2 ≤ k)
          (canonicalGeneratorMatrix_isGeneratorMatrix
            (TauCeti.projectiveHammingCode F (Fin k → F))) p hs l).trans
          (betaTilde_projectiveHammingCode (by omega : 2 ≤ k)
            (canonicalGeneratorMatrix_isGeneratorMatrix
              (TauCeti.projectiveHammingCode F (Fin k → F))) p' hs l).symm)
    let e : V ≃ₗ[F] (Fin k → F) := LinearEquiv.ofFinrankEq V (Fin k → F) (by simp [k])
    let eP := projEquivOfLinearEquiv e
    choose c hc_eq using projEquivOfLinearEquiv_rep e
    refine isRecoveryBalanced_of_monomial_rescale eP c ?_ hbal_fin
    intro w
    rw [TauCeti.mem_projectiveHammingCode_iff, TauCeti.mem_projectiveHammingCode_iff, ← eP.sum_comp]
    have hsum_eq :
        (∑ p : Projectivization F V,
            ((c (eP.symm (eP p)) : F)⁻¹ * w (eP.symm (eP p))) • (eP p).rep) =
          e (∑ p : Projectivization F V, w p • p.rep) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [eP.symm_apply_apply, map_smul, ← hc_eq p, smul_smul]
      congr 1
      change ((c p : F)⁻¹ * w p) * (c p : F) = w p
      rw [mul_right_comm, inv_mul_cancel₀ (c p).ne_zero, one_mul]
    rw [hsum_eq, map_eq_zero_iff e e.injective]

/-- Proposition `\ref{prop:betahamm}`: for any systematic generator matrix `G` of the projective
Hamming code `TauCeti.projectiveHammingCode F (Fin k → F)` (`1 ≤ k`), `TMax G` equals
`finrank F (TauCeti.projectiveHammingCode F (Fin k → F)) = Fintype.card (ℙ F (Fin k → F)) - k`
(not `k`). -/
theorem TMax_projectiveHammingCode_of_isSystematic {F κ : Type*} [Field F] [Finite F]
    [Fintype κ] {k : ℕ} (hk : 1 ≤ k) [Fintype (Projectivization F (Fin k → F))]
    {G : Matrix κ (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.projectiveHammingCode F (Fin k → F)).IsGeneratorMatrix G)
    {e : κ ↪ Projectivization F (Fin k → F)} (hsys : IsSystematicOn G e) :
    have _ : Nontrivial (Fin k → F) :=
      Module.nontrivial_of_finrank_pos (R := F) (by rw [Module.finrank_fin_fun]; exact hk)
    TMax G = (Module.finrank F (TauCeti.projectiveHammingCode F (Fin k → F)) : ℝ) ∧
      TMax G = ((Fintype.card (Projectivization F (Fin k → F)) - k : ℕ) : ℝ) := by
  have _ : Nontrivial (Fin k → F) :=
    Module.nontrivial_of_finrank_pos (R := F) (by rw [Module.finrank_fin_fun]; exact hk)
  have hbal := isRecoveryBalanced_projectiveHammingCode (F := F) (V := Fin k → F)
  have hdim : Fintype.card κ = Module.finrank F (TauCeti.projectiveHammingCode F (Fin k → F)) :=
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG
      (linearIndependent_row_of_isSystematicOn hsys)
  have hT := TMax_eq_of_isRecoveryBalanced_isSystematicOn hbal hG hsys
  rw [hdim] at hT
  refine ⟨hT, ?_⟩
  rw [hT, TauCeti.finrank_projectiveHammingCode, Module.finrank_fin_fun]

/-- Reindexed systematic form of `TMax_projectiveHammingCode_of_isSystematic` for `m × n`
matrices `G : Matrix (Fin m) (Fin n) F` (`IsSystematic G`). -/
theorem TMax_reindex_projectiveHammingCode_of_isSystematic {F : Type*} [Field F] [Finite F]
    {k m n : ℕ} (hk : 1 ≤ k) [NeZero n] [Fintype (Projectivization F (Fin k → F))]
    (eCol : Fin n ≃ Projectivization F (Fin k → F))
    {G : Matrix (Fin m) (Fin n) F}
    (hG :
      (TauCeti.reindex (TauCeti.projectiveHammingCode F (Fin k → F)) eCol).IsGeneratorMatrix G)
    (hsys : IsSystematic G) :
    TMax G = ((n - k : ℕ) : ℝ) ∧
      TMax G = (Module.finrank F (TauCeti.projectiveHammingCode F (Fin k → F)) : ℝ) := by
  have _ : Nontrivial (Fin k → F) :=
    Module.nontrivial_of_finrank_pos (R := F) (by rw [Module.finrank_fin_fun]; exact hk)
  have hbal_proj := isRecoveryBalanced_projectiveHammingCode (F := F) (V := Fin k → F)
  have hbal :
      IsRecoveryBalanced
        (TauCeti.reindex (TauCeti.projectiveHammingCode F (Fin k → F)) eCol) := by
    refine isRecoveryBalanced_of_monomial_rescale eCol (fun _ ↦ 1) (fun w ↦ ?_) hbal_proj
    rw [TauCeti.mem_reindex]
    constructor
    · rintro ⟨y, hy, hyw⟩
      have heq : (fun q ↦ ((1 : Fˣ) : F)⁻¹ * w (eCol.symm q)) = y := by
        ext q; simpa using (hyw (eCol.symm q)).symm
      rwa [heq]
    · intro hw
      exact ⟨fun q ↦ ((1 : Fˣ) : F)⁻¹ * w (eCol.symm q), hw, fun j ↦ by simp⟩
  have hdim : m = Module.finrank F (TauCeti.projectiveHammingCode F (Fin k → F)) := by
    have hc := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG
      (linearIndependent_row_of_isSystematicOn hsys.isSystematicOn)
    rwa [Fintype.card_fin, TauCeti.finrank_reindex] at hc
  have hcard : Fintype.card (Projectivization F (Fin k → F)) = n := by
    rw [← Fintype.card_congr eCol, Fintype.card_fin]
  have hT := TMax_eq_of_isRecoveryBalanced_isSystematic hbal hG hsys
  have hT' : TMax G = (Module.finrank F (TauCeti.projectiveHammingCode F (Fin k → F)) : ℝ) := by
    rw [hT]; congr 1
  refine ⟨?_, hT'⟩
  rw [hT', TauCeti.finrank_projectiveHammingCode, hcard, Module.finrank_fin_fun]

/-- Exact evaluations of `gammaHamm 2 3 s v` for the `[7, 4]_2` Hamming parameters
(`q = 2, k = 3`), witnessing `gammaHamm 2 3 0 0 = 3`, the zero terms at `s = 2, j = 6`,
and the two nonzero terms `4` and `6` at `s = 3, j = 6`. -/
theorem gammaHamm_two_three_eval :
    gammaHamm 2 3 0 0 = 3 ∧ gammaHamm 2 3 2 0 = 0 ∧ gammaHamm 2 3 1 1 = 0 ∧
      gammaHamm 2 3 3 0 = 4 ∧ gammaHamm 2 3 2 1 = 6 := by
  simp only [gammaHamm_def]; decide

private lemma betaTilde_seven_four_eval {κ : Type*} [Fintype κ]
    (inst : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)))
    {G : Matrix κ (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) (ZMod 2)}
    (hG : (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)).IsGeneratorMatrix G)
    (p : Projectivization (ZMod 2) (Fin 3 → ZMod 2)) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    ((betaTilde G p s j : ℕ) : ℤ) =
      (if s = 1 ∧ j = 1 then (1 : ℤ) else 0) +
        ∑ v ∈ Finset.range 3,
          ((if j = (2 ^ 3 - 2 ^ v) / (2 - 1) - 1 then gammaHamm 2 3 s v else 0) +
           (if 2 ≤ s ∧ j = (2 ^ 3 - 2 ^ v) / (2 - 1) then
              gammaHamm 2 3 (s - 1) v else 0)) := by
  have h := betaTilde_projectiveHammingCode (F := ZMod 2) (k := 3) (by omega) hG p hs j
  rwa [ZMod.card] at h

/-- Concrete `[7, 4]_2` Hamming witness (erratum item (a), part 1): `betaTilde G p 1 1 = 1`
(the singleton recovery set `{p}` omitted from Proposition `\ref{prop:betahamm}`). -/
theorem betaTilde_binaryHamming_seven_four_one_one {κ : Type*} [Fintype κ] :
    let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    ∀ {G : Matrix κ (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) (ZMod 2)},
      (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)).IsGeneratorMatrix G →
      ∀ p : Projectivization (ZMod 2) (Fin 3 → ZMod 2), betaTilde G p 1 1 = 1 := by
  intro _ G hG p
  have h := betaTilde_seven_four_eval _ hG p (s := 1) le_rfl 1
  exact Nat.cast_injective (R := ℤ) (by
    rw [h]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; decide)

/-- Concrete `[7, 4]_2` Hamming witness (erratum item (a), part 2): `betaTilde G p 1 7 = 0`,
whereas the un-repaired `gamma(0, 0)` branch of Proposition `\ref{prop:betahamm}` evaluates to
`gammaHamm 2 3 0 0 = 3`. -/
theorem betaTilde_binaryHamming_seven_four_one_seven {κ : Type*} [Fintype κ] :
    let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    ∀ {G : Matrix κ (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) (ZMod 2)},
      (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)).IsGeneratorMatrix G →
      ∀ p : Projectivization (ZMod 2) (Fin 3 → ZMod 2),
        betaTilde G p 1 7 = 0 ∧ (betaTilde G p 1 7 : ℤ) ≠ gammaHamm 2 3 0 0 := by
  intro _ G hG p
  have h := betaTilde_seven_four_eval _ hG p (s := 1) le_rfl 7
  have hz : betaTilde G p 1 7 = 0 := Nat.cast_injective (R := ℤ) (by
    rw [h]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; decide)
  exact ⟨hz, by rw [hz, gammaHamm_two_three_eval.1]; decide⟩

/-- Concrete `[7, 4]_2` Hamming witness (overlap formula at `s = 2, j = 6`):
`betaTilde G p 2 6 = gammaHamm 2 3 2 0 + gammaHamm 2 3 1 1 = 0`. -/
theorem betaTilde_binaryHamming_seven_four_two_six {κ : Type*} [Fintype κ] :
    let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    ∀ {G : Matrix κ (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) (ZMod 2)},
      (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)).IsGeneratorMatrix G →
      ∀ p : Projectivization (ZMod 2) (Fin 3 → ZMod 2),
        (betaTilde G p 2 6 : ℤ) = gammaHamm 2 3 2 0 + gammaHamm 2 3 1 1 ∧
          betaTilde G p 2 6 = 0 := by
  intro _ G hG p
  have h := betaTilde_seven_four_eval _ hG p (s := 2) (by decide) 6
  have heq : (betaTilde G p 2 6 : ℤ) = gammaHamm 2 3 2 0 + gammaHamm 2 3 1 1 := by
    rw [h]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [gammaHamm_def]
  have hz : betaTilde G p 2 6 = 0 := Nat.cast_injective (R := ℤ) (by
    rw [heq, gammaHamm_two_three_eval.2.1, gammaHamm_two_three_eval.2.2.1, add_zero]; rfl)
  exact ⟨heq, hz⟩

/-- Concrete `[7, 4]_2` Hamming witness (nonzero overlap at `s = 3, j = 6`):
`betaTilde G p 3 6 = gammaHamm 2 3 3 0 + gammaHamm 2 3 2 1 = 4 + 6 = 10`, with both summands
strictly positive. -/
theorem betaTilde_binaryHamming_seven_four_three_six {κ : Type*} [Fintype κ] :
    let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    ∀ {G : Matrix κ (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) (ZMod 2)},
      (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)).IsGeneratorMatrix G →
      ∀ p : Projectivization (ZMod 2) (Fin 3 → ZMod 2),
        (betaTilde G p 3 6 : ℤ) = gammaHamm 2 3 3 0 + gammaHamm 2 3 2 1 ∧
          gammaHamm 2 3 3 0 = 4 ∧ gammaHamm 2 3 2 1 = 6 ∧ betaTilde G p 3 6 = 10 := by
  intro _ G hG p
  have h := betaTilde_seven_four_eval _ hG p (s := 3) (by decide) 6
  have heq : (betaTilde G p 3 6 : ℤ) = gammaHamm 2 3 3 0 + gammaHamm 2 3 2 1 := by
    rw [h]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [gammaHamm_def]
  have h10 : betaTilde G p 3 6 = 10 := Nat.cast_injective (R := ℤ) (by
    rw [heq, gammaHamm_two_three_eval.2.2.2.1, gammaHamm_two_three_eval.2.2.2.2]; norm_num)
  exact ⟨heq, gammaHamm_two_three_eval.2.2.2.1, gammaHamm_two_three_eval.2.2.2.2, h10⟩

/-- Concrete `[7, 4]_2` Hamming witness (erratum item (c)): for any systematic generator matrix
`G` of `TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)`, `TMax G = 4 ≠ 3`. -/
theorem TMax_binaryHamming_seven_four_eq_four {κ : Type*} [Fintype κ] :
    let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    ∀ {G : Matrix κ (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) (ZMod 2)},
      (TauCeti.projectiveHammingCode (ZMod 2) (Fin 3 → ZMod 2)).IsGeneratorMatrix G →
      ∀ {e : κ ↪ Projectivization (ZMod 2) (Fin 3 → ZMod 2)}, IsSystematicOn G e →
        TMax G = 4 ∧ TMax G ≠ 3 := by
  intro _ G hG e hsys
  obtain ⟨hT, -⟩ :=
    TMax_projectiveHammingCode_of_isSystematic (F := ZMod 2) (k := 3) (by omega) hG hsys
  obtain ⟨hdim4, -, -, -⟩ :=
    TauCeti.parameters_projectiveHammingCode_fin (F := ZMod 2) (r := 3) (by omega)
  have h4 : TMax G = 4 := by
    rw [hT, hdim4, ZMod.card]; norm_num [Finset.sum_range_succ]
  exact ⟨h4, by rw [h4]; norm_num⟩

/-- Concrete `[7, 4]_2` binary Hamming witness on `TauCeti.binaryHammingCode 3`:
`binaryHammingCode 3` is recovery balanced and any systematic generator matrix `G` satisfies
`TMax G = 4 ≠ 3`. -/
theorem TMax_binaryHammingCode_three_of_isSystematic {κ : Type*} [Fintype κ]
    {G : Matrix κ (TauCeti.NonzeroBitVec 3) (ZMod 2)}
    (hG : (TauCeti.binaryHammingCode 3).IsGeneratorMatrix G)
    {e : κ ↪ TauCeti.NonzeroBitVec 3} (hsys : IsSystematicOn G e) :
    have _ : Nonempty (TauCeti.NonzeroBitVec 3) := ⟨⟨fun _ ↦ 1, by decide⟩⟩
    IsRecoveryBalanced (TauCeti.binaryHammingCode 3) ∧ TMax G = 4 ∧ TMax G ≠ 3 := by
  have _ : Nonempty (TauCeti.NonzeroBitVec 3) := ⟨⟨fun _ ↦ 1, by decide⟩⟩
  let _ : Fintype (Projectivization (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  have hbal_proj := isRecoveryBalanced_projectiveHammingCode (F := ZMod 2) (V := Fin 3 → ZMod 2)
  have hre := TauCeti.binaryHammingCode_eq_reindex_projectiveHammingCode 3
  have hbal : IsRecoveryBalanced (TauCeti.binaryHammingCode 3) := by
    rw [hre]
    refine isRecoveryBalanced_of_monomial_rescale (TauCeti.nonzeroBitVecEquivProj 3)
      (fun _ ↦ 1) (fun w ↦ ?_) hbal_proj
    rw [TauCeti.mem_reindex]
    constructor
    · rintro ⟨y, hy, hyw⟩
      have heq : (fun q ↦ ((1 : (ZMod 2)ˣ) : ZMod 2)⁻¹ *
          w ((TauCeti.nonzeroBitVecEquivProj 3).symm q)) = y := by
        ext q
        rw [← hyw ((TauCeti.nonzeroBitVecEquivProj 3).symm q), Equiv.apply_symm_apply]
        simp
      rwa [heq]
    · intro hw
      refine ⟨fun q ↦ ((1 : (ZMod 2)ˣ) : ZMod 2)⁻¹ *
        w ((TauCeti.nonzeroBitVecEquivProj 3).symm q), hw, fun v ↦ ?_⟩
      dsimp only; rw [Equiv.symm_apply_apply]; simp
  have hdim : Fintype.card κ = 4 := by
    rw [TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG
      (linearIndependent_row_of_isSystematicOn hsys), TauCeti.finrank_binaryHammingCode]
    decide
  have h4 : TMax G = 4 := by
    rw [TMax_eq_of_isRecoveryBalanced_isSystematicOn hbal hG hsys, hdim]; norm_num
  exact ⟨hbal, h4, by rw [h4]; norm_num⟩

end HammingCodes

end Papers.arxiv_2401_15722
