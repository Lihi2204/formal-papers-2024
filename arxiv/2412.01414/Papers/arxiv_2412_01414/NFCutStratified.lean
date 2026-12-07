module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Data.Multiset.Filter
import Papers.arxiv_2412_01414.STheory
public import Papers.arxiv_2412_01414.NFCutAdmissibility

/-!
# Predicate-Atom Cut Admissibility, Stratified/Atomic Cut Elimination, and NF Mix Helpers

Provides common Gentzen mix-reduction infrastructure and unconditional cut elimination results for
Section 4 (`main.tex`, lines 1022, 1111, 1181) of Andrzej Indrzejczak, *"Towards Proof-Theoretic
Formulation of the General Theory of Term-Forming Operators"* (`arXiv:2412.01414`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Predicate-Atom Cut Admissibility**:
   - `gtnfCutPredMix`, `gtnf_cut_pred_admissible`, `gtnfPrime_cut_pred_admissible`: all
     predicate-atom cuts `.pred p args` (including arbitrary `∈`-atoms) are cut-free admissible in
     `GTNF` and `GTNF'`.
2. **Stratified and Atomic Cut Elimination**:
   - `IsGSNFAdmissibleCut`, `IsGTNFAdmissibleCut`, `AllCutsSatisfy`: side conditions characterizing
     derivations whose cuts are stratified closed formulas or atomic formulas.
   - `gsnf_stratOrAtom_cut_elim`, `gtnf_stratOrAtom_cut_elim`: unconditional cut elimination for
     every derivation satisfying those cut side conditions.
3. **Open-Abstraction Weight and Shared Logical Clash Helpers**:
   - `openTfoWeightTerm`, `openTfoWeightFormula`, `openTfoWeightFormula_memAtom_tfo_lt`,
     `CutFreeSubstParam`, and `nfClash{Neg,And,Or,Imp,Iff,Inst}` used in `NFCutElim.lean`.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFCutStratified

variable {P : Type u} {ar : P → ℕ}

/-! ### Multiset, Erasure, Contraction, and Freshness Helpers -/

/-- Sequent-equality transport on derivations for NF cut elimination. -/
def nfCastSeq {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : TFODeriv spec s₂ :=
  h ▸ d

@[simp]
private theorem height_nfCastSeq {spec : CalcSpec P ar} {s₁ s₂ : Sequent P ar}
    (d : TFODeriv spec s₁) (h : s₁ = s₂) : (nfCastSeq d h).height = d.height := by
  subst h; rfl

/-- Antecedent/succedent multiset transport helper for NF Gentzen mix reductions. -/
def nfCastMix {spec : CalcSpec P ar} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨Γ₁, Δ₁⟩)
    (h₁ : Γ₁ = Γ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)
    (h₂ : Δ₁ = Δ₂ := by simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl) :
    TFODeriv spec ⟨Γ₂, Δ₂⟩ :=
  TFODeriv.castAnt h₁ (TFODeriv.castSuc h₂ d)

/-- Axiom derivation constructed from membership witnesses on both sides of a sequent. -/
noncomputable def nfAxOfMem {spec : CalcSpec P ar} {Γ Δ : Multiset (TFOFormula P ar)}
    {ψ : TFOFormula P ar} (hΓ : ψ ∈ Γ) (hΔ : ψ ∈ Δ) : TFODeriv spec ⟨Γ, Δ⟩ := by
  classical
  exact TFODeriv.castAnt (Multiset.cons_erase hΓ)
    (TFODeriv.castSuc (Multiset.cons_erase hΔ) (.ax ψ (Γ.erase ψ) (Δ.erase ψ)))

/-- Multiset deletion of all occurrences of `φ` for Gentzen's mix rule. -/
noncomputable def nfEraseAll (φ : TFOFormula P ar)
    (M : Multiset (TFOFormula P ar)) : Multiset (TFOFormula P ar) := by
  classical
  exact M.filter (· ≠ φ)

/-- `nfEraseAll φ M` is a submultiset of `M`. -/
theorem nfEraseAll_le (φ : TFOFormula P ar) (M : Multiset (TFOFormula P ar)) :
    nfEraseAll φ M ≤ M := by classical exact Multiset.filter_le _ _

/-- Deleting `φ` leaves `M` unchanged when `φ ∉ M`. -/
theorem nfEraseAll_of_notMem {φ : TFOFormula P ar} {M : Multiset (TFOFormula P ar)}
    (h : φ ∉ M) : nfEraseAll φ M = M := by
  classical exact Multiset.filter_eq_self.mpr fun _ hψ heq ↦ h (heq ▸ hψ)

/-- Deleting `φ` from `φ ::ₘ M` removes the leading occurrence. -/
@[simp]
theorem nfEraseAll_cons_self (φ : TFOFormula P ar) (M : Multiset (TFOFormula P ar)) :
    nfEraseAll φ (φ ::ₘ M) = nfEraseAll φ M := by classical simp [nfEraseAll]

/-- Deleting `φ` preserves a leading formula `ψ ≠ φ`. -/
theorem nfEraseAll_cons_of_ne {ψ φ : TFOFormula P ar} (h : ψ ≠ φ)
    (M : Multiset (TFOFormula P ar)) :
    nfEraseAll φ (ψ ::ₘ M) = ψ ::ₘ nfEraseAll φ M := by classical simp [nfEraseAll, h]

/-- `nfEraseAll` distributes over multiset addition. -/
theorem nfEraseAll_add (φ : TFOFormula P ar) (M₁ M₂ : Multiset (TFOFormula P ar)) :
    nfEraseAll φ (M₁ + M₂) = nfEraseAll φ M₁ + nfEraseAll φ M₂ := by
  classical simp [nfEraseAll, Multiset.filter_add]

private theorem nfEraseAll_self_le_add {M : Multiset (TFOFormula P ar)} (χ : TFOFormula P ar) :
    M + nfEraseAll χ (χ ::ₘ M) ≤ M + M := by
  rw [nfEraseAll_cons_self]; exact add_le_add le_rfl (nfEraseAll_le _ _)

private theorem nfEraseAll_self_le_add' {M : Multiset (TFOFormula P ar)} (χ : TFOFormula P ar) :
    nfEraseAll χ (χ ::ₘ M) + M ≤ M + M := by
  rw [nfEraseAll_cons_self]; exact add_le_add (nfEraseAll_le _ _) le_rfl

private theorem nfEraseAll_twice_le (χ₁ χ₂ : TFOFormula P ar) (M : Multiset (TFOFormula P ar)) :
    nfEraseAll χ₂ (nfEraseAll χ₁ M) ≤ M :=
  le_trans (nfEraseAll_le _ _) (nfEraseAll_le _ _)

private theorem not_mem_paramsMultiset_nfEraseAll {φ : TFOFormula P ar}
    {M : Multiset (TFOFormula P ar)} {c : ℕ} (hc : c ∉ paramsMultiset M) :
    c ∉ paramsMultiset (nfEraseAll φ M) := by
  intro hc'; rcases mem_paramsMultiset_iff.mp hc' with ⟨ψ, hψ, hcψ⟩
  exact hc (mem_paramsMultiset_iff.mpr ⟨ψ, Multiset.mem_of_le (nfEraseAll_le φ M) hψ, hcψ⟩)

private theorem exists_add_cons_nfEraseAll {φ : TFOFormula P ar}
    {M : Multiset (TFOFormula P ar)} (hφ : φ ∈ M) :
    ∃ R, (∀ ψ ∈ R, ψ = φ) ∧ φ ::ₘ nfEraseAll φ M + R = M := by
  classical
  have hle : φ ::ₘ nfEraseAll φ M ≤ M := by
    rw [Multiset.le_iff_count]; intro ψ
    by_cases hψ : ψ = φ
    · subst hψ; simp [nfEraseAll, Nat.succ_le_of_lt (Multiset.count_pos.mpr hφ)]
    · simp [nfEraseAll, hψ]
  rcases exists_add_of_le hle with ⟨R, hR⟩
  refine ⟨R, fun ψ hψ ↦ ?_, hR.symm⟩
  by_contra hne
  have hcnt := congrArg (Multiset.count ψ) hR
  simp only [Multiset.count_cons_of_ne hne, nfEraseAll,
    Multiset.count_filter_of_pos (p := (· ≠ φ)) hne, Multiset.count_add] at hcnt
  have := Multiset.count_pos.mpr hψ; omega

private noncomputable def nfContractListLeft {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} :
    ∀ (l : List (TFOFormula P ar)), (∀ ψ ∈ l, ψ = φ) →
      TFODeriv spec ⟨φ ::ₘ Γ + (l : Multiset _), Δ⟩ →
      TFODeriv spec ⟨φ ::ₘ Γ, Δ⟩
  | [], _, d => TFODeriv.castAnt (add_zero _) d
  | ψ :: l, honly, d => by
    have hψ : ψ = φ := honly ψ (List.mem_cons_self ..)
    subst hψ
    have d' : TFODeriv spec ⟨ψ ::ₘ ψ ::ₘ (Γ + (l : Multiset _)), Δ⟩ :=
      TFODeriv.castAnt (by rw [Multiset.cons_add, ← Multiset.cons_coe, Multiset.add_cons]) d
    exact nfContractListLeft l (fun χ hχ ↦ honly χ (List.mem_cons_of_mem _ hχ))
      (TFODeriv.castAnt (Multiset.cons_add _ _ _).symm (.contrL ψ d'))

/-- Contracts all duplicates of `φ ∈ Γ` into a single leading occurrence `φ ::ₘ nfEraseAll φ Γ`. -/
noncomputable def nfContractToSingleLeft {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} (hφ : φ ∈ Γ) (d : TFODeriv spec ⟨Γ, Δ⟩) :
    TFODeriv spec ⟨φ ::ₘ nfEraseAll φ Γ, Δ⟩ := by
  have hex := exists_add_cons_nfEraseAll hφ
  have hR_spec := Classical.choose_spec hex
  let l := (Classical.choose hex).toList
  have hR_eq : (l : Multiset (TFOFormula P ar)) = Classical.choose hex := Multiset.coe_toList _
  rw [← hR_eq] at hR_spec
  rcases hR_spec with ⟨hR_only, hR⟩
  exact nfContractListLeft l (fun ψ hψ ↦ hR_only ψ (Multiset.mem_coe.mpr hψ))
    (TFODeriv.castAnt hR.symm d)

private noncomputable def nfContractListRight {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} :
    ∀ (l : List (TFOFormula P ar)), (∀ ψ ∈ l, ψ = φ) →
      TFODeriv spec ⟨Γ, φ ::ₘ Δ + (l : Multiset _)⟩ →
      TFODeriv spec ⟨Γ, φ ::ₘ Δ⟩
  | [], _, d => TFODeriv.castSuc (add_zero _) d
  | ψ :: l, honly, d => by
    have hψ : ψ = φ := honly ψ (List.mem_cons_self ..)
    subst hψ
    have d' : TFODeriv spec ⟨Γ, ψ ::ₘ ψ ::ₘ (Δ + (l : Multiset _))⟩ :=
      TFODeriv.castSuc (by rw [Multiset.cons_add, ← Multiset.cons_coe, Multiset.add_cons]) d
    exact nfContractListRight l (fun χ hχ ↦ honly χ (List.mem_cons_of_mem _ hχ))
      (TFODeriv.castSuc (Multiset.cons_add _ _ _).symm (.contrR ψ d'))

/-- Contracts all duplicates of `φ ∈ Δ` into a single leading occurrence `φ ::ₘ nfEraseAll φ Δ`. -/
noncomputable def nfContractToSingleRight {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} (hφ : φ ∈ Δ) (d : TFODeriv spec ⟨Γ, Δ⟩) :
    TFODeriv spec ⟨Γ, φ ::ₘ nfEraseAll φ Δ⟩ := by
  have hex := exists_add_cons_nfEraseAll hφ
  have hR_spec := Classical.choose_spec hex
  let l := (Classical.choose hex).toList
  have hR_eq : (l : Multiset (TFOFormula P ar)) = Classical.choose hex := Multiset.coe_toList _
  rw [← hR_eq] at hR_spec
  rcases hR_spec with ⟨hR_only, hR⟩
  exact nfContractListRight l (fun ψ hψ ↦ hR_only ψ (Multiset.mem_coe.mpr hψ))
    (TFODeriv.castSuc hR.symm d)

/-- Restores a succedent formula `χ` after left-premise mix reduction. -/
noncomputable def nfMixConsSucHead {spec : CalcSpec P ar} {φ χ : TFOFormula P ar}
    {G D E : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨G, nfEraseAll φ (χ ::ₘ D) + E⟩) :
    TFODeriv spec ⟨G, χ ::ₘ (nfEraseAll φ D + E)⟩ := by
  classical
  by_cases h : χ = φ
  · subst h; rw [nfEraseAll_cons_self] at d; exact .weakR χ d
  · rw [nfEraseAll_cons_of_ne h] at d; exact TFODeriv.castSuc (Multiset.cons_add _ _ _) d

/-- Restores two succedent formulas `χ₁, χ₂` after left-premise mix reduction. -/
noncomputable def nfMixTwoConsSucHead {spec : CalcSpec P ar}
    {φ χ₁ χ₂ : TFOFormula P ar} {G D E : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨G, nfEraseAll φ (χ₁ ::ₘ χ₂ ::ₘ D) + E⟩) :
    TFODeriv spec ⟨G, χ₁ ::ₘ χ₂ ::ₘ (nfEraseAll φ D + E)⟩ :=
  TFODeriv.castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)
    (nfMixConsSucHead (φ := φ) (χ := χ₂) (E := {χ₁} + E)
      (TFODeriv.castSuc (by simp only [← Multiset.singleton_add]; ac_rfl)
        (nfMixConsSucHead d)))

/-- Restores an antecedent formula `χ` after right-premise mix reduction. -/
noncomputable def nfMixConsAntTail {spec : CalcSpec P ar} {φ χ : TFOFormula P ar}
    {H G D : Multiset (TFOFormula P ar)} (d : TFODeriv spec ⟨H + nfEraseAll φ (χ ::ₘ G), D⟩) :
    TFODeriv spec ⟨H + (χ ::ₘ nfEraseAll φ G), D⟩ := by
  classical
  by_cases h : χ = φ
  · subst h; rw [nfEraseAll_cons_self] at d
    exact TFODeriv.castAnt (by simp only [Multiset.add_cons]) (.weakL χ d)
  · rw [nfEraseAll_cons_of_ne h] at d; exact d

/-- Restores two antecedent formulas `χ₁, χ₂` after right-premise mix reduction. -/
noncomputable def nfMixTwoConsAntTail {spec : CalcSpec P ar}
    {φ χ₁ χ₂ : TFOFormula P ar} {H G D : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨H + nfEraseAll φ (χ₁ ::ₘ χ₂ ::ₘ G), D⟩) :
    TFODeriv spec ⟨H + (χ₁ ::ₘ χ₂ ::ₘ nfEraseAll φ G), D⟩ :=
  TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
    (nfMixConsAntTail (φ := φ) (χ := χ₂) (H := H + {χ₁}) (G := G)
      (TFODeriv.castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
        (nfMixConsAntTail (φ := φ) (χ := χ₁) (H := H) (G := χ₂ ::ₘ G) d)))

/-- Weakens a single-cut mix result back to duplicated contexts `⟨G + G, D + D⟩`. -/
noncomputable def nfMixContractStep {spec : CalcSpec P ar}
    {G D : Multiset (TFOFormula P ar)} (χ : TFOFormula P ar)
    (d : TFODeriv spec ⟨G + nfEraseAll χ (χ ::ₘ G), nfEraseAll χ (χ ::ₘ D) + D⟩) :
    TFODeriv spec ⟨G + G, D + D⟩ := by
  classical
  have h₁ := exists_add_of_le (nfEraseAll_self_le_add (M := G) χ)
  have h₂ := exists_add_of_le (nfEraseAll_self_le_add' (M := D) χ)
  rw [Classical.choose_spec h₁, Classical.choose_spec h₂]
  exact nfCastMix
    (weakLMultiset (Classical.choose h₁) (weakRMultiset (Classical.choose h₂) d))
    (by ac_rfl) (by ac_rfl)

/-- Contracts duplicated sequents `⟨G + G, D + D⟩` to `⟨G, D⟩`. -/
noncomputable def nfContractTwoCopies {spec : CalcSpec P ar}
    (G D : Multiset (TFOFormula P ar)) (d : TFODeriv spec ⟨G + G, D + D⟩) :
    TFODeriv spec ⟨G, D⟩ :=
  TFODeriv.castSuc (add_zero D)
    (sContrRMultiset (Δ := 0) D
      (TFODeriv.castSuc (add_zero (D + D)).symm
        (TFODeriv.castAnt (add_zero G)
          (sContrLMultiset (Γ := 0) G
            (TFODeriv.castAnt (add_zero (G + G)).symm d)))))

/-- Contracts triple mix outputs bounded by three copies of `G` and `D` down to `⟨G, D⟩`. -/
noncomputable def nfMixBinContract {spec : CalcSpec P ar}
    (G D : Multiset (TFOFormula P ar)) {G₁ G₂ G₃ D₁ D₂ D₃ : Multiset (TFOFormula P ar)}
    (d : TFODeriv spec ⟨G₁ + (G₂ + G₃), D₁ + (D₂ + D₃)⟩)
    (hG : G₁ + (G₂ + G₃) ≤ G + (G + G)) (hD : D₁ + (D₂ + D₃) ≤ D + (D + D)) :
    TFODeriv spec ⟨G, D⟩ := by
  classical
  have h₁ := exists_add_of_le hG
  have h₂ := exists_add_of_le hD
  have d' : TFODeriv spec ⟨G + (G + G), D + (D + D)⟩ := by
    rw [Classical.choose_spec h₁, Classical.choose_spec h₂]
    exact nfCastMix
      (weakLMultiset (Classical.choose h₁) (weakRMultiset (Classical.choose h₂) d))
      (by ac_rfl) (by ac_rfl)
  have d₁ : TFODeriv spec ⟨G + G, D + (D + D)⟩ :=
    sContrLMultiset (Γ := G) G (TFODeriv.castAnt (by ac_rfl) d')
  have d₂ : TFODeriv spec ⟨G, D + (D + D)⟩ :=
    TFODeriv.castAnt (add_zero _)
      (sContrLMultiset (Γ := 0) G (TFODeriv.castAnt (add_zero _).symm d₁))
  have d₃ : TFODeriv spec ⟨G, D + D⟩ :=
    sContrRMultiset (Δ := D) D (TFODeriv.castSuc (by ac_rfl) d₂)
  exact TFODeriv.castSuc (add_zero _)
    (sContrRMultiset (Δ := 0) D (TFODeriv.castSuc (add_zero _).symm d₃))

/-- Strict degree decrease implies syntactic inequality. -/
theorem nfNeOfDegreeFormulaLt {ψ φ : TFOFormula P ar}
    (h : degreeFormula ψ < degreeFormula φ) : ψ ≠ φ := fun heq ↦ by subst heq; omega

/-- Injectivity of `memAtom` into its two term arguments. -/
theorem memAtomInjCE {memPred : P} {hmem : ar memPred = 2}
    {u₁ u₂ v₁ v₂ : TFOTerm P ar}
    (h : memAtom memPred hmem u₁ v₁ = memAtom memPred hmem u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have heq := eq_of_heq (TFOFormula.pred.inj h).2
  exact ⟨by simpa using congr_fun heq ⟨0, by omega⟩, by simpa using congr_fun heq ⟨1, by omega⟩⟩

/-! ### Common NF Mix-Reduction Infrastructure & Predicate-Atom Cut Admissibility -/

/-- Calculus flag invariants shared by cut-free `GSNF` and cut-free `GTNF`. -/
structure NFMixClosed (spec : CalcSpec P ar) : Prop where
  /-- Closed under bijective parameter permutations. -/
  perm : PermParamClosed spec
  /-- Cut rule is disabled. -/
  allowCut : spec.allowCut = false
  /-- No extra schematic axioms. -/
  extraAxioms : spec.extraAxioms = ∅
  /-- Standard `(2LL)` is disabled. -/
  has2LL : spec.has2LL = false
  /-- Modified `(2LL'')` is disabled. -/
  has2LLDoublePrime : spec.has2LLDoublePrime = false
  /-- `(Tr)` is disabled. -/
  hasTr : spec.hasTr = false
  /-- `(E)` is disabled. -/
  hasE : spec.hasE = false
  /-- Restricted `(3LL')` is disabled. -/
  has3LLPrimeRestricted : spec.has3LLPrimeRestricted = false

/-- Cut-free `GSNF` satisfies `NFMixClosed`. -/
theorem gsnfCF_nfMixClosed (memPred : P) (hmem : ar memPred = 2) :
    NFMixClosed (GSNFCF memPred hmem) :=
  ⟨permParamClosed_GSNFCF memPred hmem, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cut-free `GTNF` satisfies `NFMixClosed`. -/
theorem gtnfCF_nfMixClosed (memPred : P) (hmem : ar memPred = 2) :
    NFMixClosed (GTNF memPred hmem).withoutCut :=
  ⟨permParamClosed_GTNFCF memPred hmem, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Left-principal formula predicate for NF mix reduction. -/
@[expose]
def IsLeftPrincipalNF (φ : TFOFormula P ar) {spec : CalcSpec P ar} :
    {Γ Δ : Multiset (TFOFormula P ar)} → TFODeriv spec ⟨Γ, Δ⟩ → Prop
  | _, _, .negL (φ := ψ) _ => .neg ψ = φ
  | _, _, .andL (φ := ψ₁) (ψ := ψ₂) _ => .and ψ₁ ψ₂ = φ
  | _, _, .orL (φ := ψ₁) (ψ := ψ₂) _ _ => .or ψ₁ ψ₂ = φ
  | _, _, .impL (φ := ψ₁) (ψ := ψ₂) _ _ => .imp ψ₁ ψ₂ = φ
  | _, _, .iffL (φ := ψ₁) (ψ := ψ₂) _ _ => .iff ψ₁ ψ₂ = φ
  | _, _, .allL _ x _ _ _ (φ := ψ) _ => .all x ψ = φ
  | _, _, .exL _ x _ _ (φ := ψ) _ => .ex x ψ = φ
  | _, _, .quineEqL _ _ _ t t' _ _ _ _ => .eq t t' = φ
  | _, _, @TFODeriv.nfAbsL _ _ _ memPred' _ _ _ x t _ ψ _ _ _ _ =>
      .pred memPred' (fun i ↦ if i.val = 0 then t else .tfo x ψ) = φ
  | _, _, .nfTennantL1 _ _ x _ t _ (φ := ψ) _ _ _ _ => .eq t (.tfo x ψ) = φ
  | _, _, .nfTennantL2 _ _ x _ t _ (φ := ψ) _ _ _ _ => .eq t (.tfo x ψ) = φ
  | _, _, _ => False

/-- Inductive view of left-principal derivations on `φ` for clean clash case analysis. -/
inductive LeftPrincipalNF {spec : CalcSpec P ar} :
    TFOFormula P ar → {s : Sequent P ar} → TFODeriv spec s → Prop
  | negL {ψ Γ Δ} (d : TFODeriv spec ⟨Γ, ψ ::ₘ Δ⟩) :
      LeftPrincipalNF (.neg ψ) (.negL d)
  | andL {ψ₁ ψ₂ Γ Δ} (d : TFODeriv spec ⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.and ψ₁ ψ₂) (.andL d)
  | orL {ψ₁ ψ₂ Γ Δ} (d₁ : TFODeriv spec ⟨ψ₁ ::ₘ Γ, Δ⟩)
      (d₂ : TFODeriv spec ⟨ψ₂ ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.or ψ₁ ψ₂) (.orL d₁ d₂)
  | impL {ψ₁ ψ₂ Γ Δ} (d₁ : TFODeriv spec ⟨Γ, ψ₁ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨ψ₂ ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.imp ψ₁ ψ₂) (.impL d₁ d₂)
  | iffL {ψ₁ ψ₂ Γ Δ} (d₁ : TFODeriv spec ⟨Γ, ψ₁ ::ₘ ψ₂ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.iff ψ₁ ψ₂) (.iffL d₁ d₂)
  | allL {hclass x t ht hpure ψ Γ Δ}
      (d : TFODeriv spec ⟨instBVarFormula x t ψ ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.all x ψ) (.allL hclass x t ht hpure d)
  | exL {hclass x a ψ Γ Δ hfresh}
      (d : TFODeriv spec ⟨instBVarFormula x (.param a) ψ ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.ex x ψ) (.exL hclass x a hfresh d)
  | quineEqL {memPred hmem hnf hq b t t' ht ht' Γ Δ}
      (d₁ : TFODeriv spec ⟨Γ, .pred memPred (fun i ↦ if i.val = 0 then .param b else t) ::ₘ
        .pred memPred (fun i ↦ if i.val = 0 then .param b else t') ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨.pred memPred (fun i ↦ if i.val = 0 then .param b else t) ::ₘ
        .pred memPred (fun i ↦ if i.val = 0 then .param b else t') ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.eq t t')
        (.quineEqL (memPred := memPred) (hmem := hmem) hnf hq b t t' ht ht' d₁ d₂)
  | nfAbsL {memPred hmem hnf habs x t ht ψ hstrat Γ Δ args}
      (hargs : args = fun i ↦ if i.val = 0 then t else .tfo x ψ)
      (d : TFODeriv spec ⟨instBVarFormula x t ψ ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.pred memPred args)
        (.nfAbsL (memPred := memPred) (hmem := hmem) hnf habs x t ht hstrat d)
  | nfTennantL1 {memPred hmem hnf htn x b t ht ψ htφ hstrat Γ Δ}
      (d₁ : TFODeriv spec ⟨Γ, instBVarFormula x (.param b) ψ ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨.pred memPred (fun i ↦ if i.val = 0 then .param b else t) ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.eq t (.tfo x ψ))
        (.nfTennantL1 (memPred := memPred) (hmem := hmem) hnf htn x b t ht htφ hstrat d₁ d₂)
  | nfTennantL2 {memPred hmem hnf htn x b t ht ψ htφ hstrat Γ Δ}
      (d₁ : TFODeriv spec ⟨Γ, .pred memPred (fun i ↦ if i.val = 0 then .param b else t) ::ₘ Δ⟩)
      (d₂ : TFODeriv spec ⟨instBVarFormula x (.param b) ψ ::ₘ Γ, Δ⟩) :
      LeftPrincipalNF (.eq t (.tfo x ψ))
        (.nfTennantL2 (memPred := memPred) (hmem := hmem) hnf htn x b t ht htφ hstrat d₁ d₂)

/-- Converts a decidable `IsLeftPrincipalNF` premise into the inductive `LeftPrincipalNF` view. -/
theorem IsLeftPrincipalNF.witness {spec : CalcSpec P ar} {φ : TFOFormula P ar}
    {Γ Δ : Multiset (TFOFormula P ar)} {d : TFODeriv spec ⟨Γ, Δ⟩}
    (h : IsLeftPrincipalNF φ d) : LeftPrincipalNF φ d := by
  cases d with
  | negL d' => obtain rfl : _ = φ := h; exact .negL d'
  | andL d' => obtain rfl : _ = φ := h; exact .andL d'
  | orL d₁ d₂ => obtain rfl : _ = φ := h; exact .orL d₁ d₂
  | impL d₁ d₂ => obtain rfl : _ = φ := h; exact .impL d₁ d₂
  | iffL d₁ d₂ => obtain rfl : _ = φ := h; exact .iffL d₁ d₂
  | allL _ _ _ _ _ d' => obtain rfl : _ = φ := h; exact .allL d'
  | exL _ _ _ _ d' => obtain rfl : _ = φ := h; exact .exL d'
  | quineEqL _ _ _ _ _ _ _ d₁ d₂ => obtain rfl : _ = φ := h; exact .quineEqL d₁ d₂
  | nfAbsL _ _ _ _ _ _ d' => obtain rfl : _ = φ := h; exact .nfAbsL rfl d'
  | nfTennantL1 _ _ _ _ _ _ _ _ d₁ d₂ => obtain rfl : _ = φ := h; exact .nfTennantL1 d₁ d₂
  | nfTennantL2 _ _ _ _ _ _ _ _ d₁ d₂ => obtain rfl : _ = φ := h; exact .nfTennantL2 d₁ d₂
  | _ => simp [IsLeftPrincipalNF] at h

/-- Fresh eigenvariable renaming for quantifier rules avoiding mix contexts and `E`. -/
theorem nfFreshQuantRenameWith {spec : CalcSpec P ar}
    (hclosed : PermParamClosed spec) (φ : TFOFormula P ar)
    (C D A B : Multiset (TFOFormula P ar)) (E : Finset ℕ) {x a : ℕ} {ψ : TFOFormula P ar}
    (hfresh : a ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ) :
    ∃ c, c ∉ E ∧
      (c ∉ paramsMultiset (C + nfEraseAll φ A) ∪
        paramsMultiset (nfEraseAll φ D + B) ∪ paramsFormula ψ) ∧
      (c ∉ paramsMultiset (A + nfEraseAll φ C) ∪
        paramsMultiset (nfEraseAll φ B + D) ∪ paramsFormula ψ) ∧
      (∀ (d : TFODeriv spec ⟨A, instBVarFormula x (.param a) ψ ::ₘ B⟩),
        ∃ d' : TFODeriv spec ⟨A, instBVarFormula x (.param c) ψ ::ₘ B⟩, d'.height ≤ d.height) ∧
      (∀ (d : TFODeriv spec ⟨instBVarFormula x (.param a) ψ ::ₘ A, B⟩),
        ∃ d' : TFODeriv spec ⟨instBVarFormula x (.param c) ψ ::ₘ A, B⟩, d'.height ≤ d.height) := by
  let S := paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ ∪
    paramsMultiset C ∪ paramsMultiset D ∪ E
  let c := freshParam S
  have hc : c ∉ S := freshParam_not_mem S
  have hcE : c ∉ E := fun h ↦ hc (by simp [S, h])
  have hcA : c ∉ paramsMultiset A := fun h ↦ hc (by simp [S, h])
  have hcB : c ∉ paramsMultiset B := fun h ↦ hc (by simp [S, h])
  have hcψ : c ∉ paramsFormula ψ := fun h ↦ hc (by simp [S, h])
  have hcC : c ∉ paramsMultiset C := fun h ↦ hc (by simp [S, h])
  have hcD : c ∉ paramsMultiset D := fun h ↦ hc (by simp [S, h])
  have hc1 : c ∉ paramsMultiset (C + nfEraseAll φ A) ∪
      paramsMultiset (nfEraseAll φ D + B) ∪ paramsFormula ψ := by
    simp only [Finset.mem_union, paramsMultiset_add, not_or]
    exact ⟨⟨⟨hcC, not_mem_paramsMultiset_nfEraseAll hcA⟩,
      ⟨not_mem_paramsMultiset_nfEraseAll hcD, hcB⟩⟩, hcψ⟩
  have hc2 : c ∉ paramsMultiset (A + nfEraseAll φ C) ∪
      paramsMultiset (nfEraseAll φ B + D) ∪ paramsFormula ψ := by
    simp only [Finset.mem_union, paramsMultiset_add, not_or]
    exact ⟨⟨⟨hcA, not_mem_paramsMultiset_nfEraseAll hcC⟩,
      ⟨not_mem_paramsMultiset_nfEraseAll hcB, hcD⟩⟩, hcψ⟩
  simp only [Finset.mem_union, not_or] at hfresh
  let σ := Equiv.swap a c
  have hA : permParamMultiset σ A = A := permParamMultiset_swap_not_mem hfresh.1.1 hcA
  have hB : permParamMultiset σ B = B := permParamMultiset_swap_not_mem hfresh.1.2 hcB
  have hψ : permParamFormula σ ψ = ψ := permParamFormula_swap_not_mem hfresh.2 hcψ
  have hinst : permParamFormula σ (instBVarFormula x (.param a) ψ) =
      instBVarFormula x (.param c) ψ := by
    rw [permParamFormula_instBVarFormula, hψ]; simp [σ, permParamTerm]
  refine ⟨c, hcE, hc1, hc2, ?_, ?_⟩
  · intro d
    rcases exists_permParam_deriv hclosed σ d with ⟨d', hht⟩
    refine ⟨nfCastSeq d' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hA, hB, hinst]), by simp [hht]⟩
  · intro d
    rcases exists_permParam_deriv hclosed σ d with ⟨d', hht⟩
    refine ⟨nfCastSeq d' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hA, hB, hinst]), by simp [hht]⟩

/-- Fresh eigenvariable renaming for `(⇒=)` (`quineEqR`) avoiding mix contexts and `E`. -/
theorem nfFreshQuineEqRRename {spec : CalcSpec P ar}
    {memPred : P} {hmem : ar memPred = 2}
    (hclosed : PermParamClosed spec) (φ : TFOFormula P ar) (C D A B : Multiset (TFOFormula P ar))
    (E : Finset ℕ) {a : ℕ} {t t' : TFOTerm P ar}
    (hfresh : a ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsTerm t ∪ paramsTerm t')
    (d₁ : TFODeriv spec
      ⟨memAtom memPred hmem (.param a) t ::ₘ A, memAtom memPred hmem (.param a) t' ::ₘ B⟩)
    (d₂ : TFODeriv spec
      ⟨memAtom memPred hmem (.param a) t' ::ₘ A, memAtom memPred hmem (.param a) t ::ₘ B⟩) :
    ∃ c, c ∉ E ∧
      (c ∉ paramsMultiset (C + nfEraseAll φ A) ∪
        paramsMultiset (nfEraseAll φ D + B) ∪ paramsTerm t ∪ paramsTerm t') ∧
      (c ∉ paramsMultiset (A + nfEraseAll φ C) ∪
        paramsMultiset (nfEraseAll φ B + D) ∪ paramsTerm t ∪ paramsTerm t') ∧
      ∃ (d₁' : TFODeriv spec
          ⟨memAtom memPred hmem (.param c) t ::ₘ A, memAtom memPred hmem (.param c) t' ::ₘ B⟩)
        (d₂' : TFODeriv spec
          ⟨memAtom memPred hmem (.param c) t' ::ₘ A, memAtom memPred hmem (.param c) t ::ₘ B⟩),
        d₁'.height ≤ d₁.height ∧ d₂'.height ≤ d₂.height := by
  let S := paramsMultiset A ∪ paramsMultiset B ∪ paramsTerm t ∪ paramsTerm t' ∪
    paramsMultiset C ∪ paramsMultiset D ∪ E
  let c := freshParam S
  have hc : c ∉ S := freshParam_not_mem S
  have hcE : c ∉ E := fun h ↦ hc (by simp [S, h])
  have hcA : c ∉ paramsMultiset A := fun h ↦ hc (by simp [S, h])
  have hcB : c ∉ paramsMultiset B := fun h ↦ hc (by simp [S, h])
  have hct : c ∉ paramsTerm t := fun h ↦ hc (by simp [S, h])
  have hct' : c ∉ paramsTerm t' := fun h ↦ hc (by simp [S, h])
  have hcC : c ∉ paramsMultiset C := fun h ↦ hc (by simp [S, h])
  have hcD : c ∉ paramsMultiset D := fun h ↦ hc (by simp [S, h])
  have hc1 : c ∉ paramsMultiset (C + nfEraseAll φ A) ∪
      paramsMultiset (nfEraseAll φ D + B) ∪ paramsTerm t ∪ paramsTerm t' := by
    simp only [Finset.mem_union, paramsMultiset_add, not_or]
    exact ⟨⟨⟨⟨hcC, not_mem_paramsMultiset_nfEraseAll hcA⟩,
      ⟨not_mem_paramsMultiset_nfEraseAll hcD, hcB⟩⟩, hct⟩, hct'⟩
  have hc2 : c ∉ paramsMultiset (A + nfEraseAll φ C) ∪
      paramsMultiset (nfEraseAll φ B + D) ∪ paramsTerm t ∪ paramsTerm t' := by
    simp only [Finset.mem_union, paramsMultiset_add, not_or]
    exact ⟨⟨⟨⟨hcA, not_mem_paramsMultiset_nfEraseAll hcC⟩,
      ⟨not_mem_paramsMultiset_nfEraseAll hcB, hcD⟩⟩, hct⟩, hct'⟩
  simp only [Finset.mem_union, not_or] at hfresh
  let σ := Equiv.swap a c
  have hA : permParamMultiset σ A = A := permParamMultiset_swap_not_mem hfresh.1.1.1 hcA
  have hB : permParamMultiset σ B = B := permParamMultiset_swap_not_mem hfresh.1.1.2 hcB
  have ht : permParamTerm σ t = t := permParamTerm_swap_not_mem hfresh.1.2 hct
  have ht' : permParamTerm σ t' = t' := permParamTerm_swap_not_mem hfresh.2 hct'
  have hmem_fn (u : TFOTerm P ar) (hu : permParamTerm σ u = u) :
      permParamFormula σ (memAtom memPred hmem (.param a) u) =
        memAtom memPred hmem (.param c) u := by
    simp only [memAtom_def, permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
    funext i; split_ifs <;> simp [σ, permParamTerm, hu]
  rcases exists_permParam_deriv hclosed σ d₁ with ⟨d₁', h₁⟩
  rcases exists_permParam_deriv hclosed σ d₂ with ⟨d₂', h₂⟩
  refine ⟨c, hcE, hc1, hc2,
    nfCastSeq d₁' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hA, hB,
        hmem_fn t ht, hmem_fn t' ht']),
    nfCastSeq d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hA, hB,
        hmem_fn t ht, hmem_fn t' ht']),
    by simp [h₁], by simp [h₂]⟩

/-- Fresh eigenvariable renaming for `(⇒:)` (`nfTennantR`) avoiding mix contexts. -/
theorem nfFreshTennantRRename {spec : CalcSpec P ar}
    {memPred : P} {hmem : ar memPred = 2}
    (hclosed : PermParamClosed spec) (φ : TFOFormula P ar) (C D A B : Multiset (TFOFormula P ar))
    {x a : ℕ} {t : TFOTerm P ar} {ψ : TFOFormula P ar}
    (hfresh : a ∉ paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ ∪ paramsTerm t)
    (d₁ : TFODeriv spec
      ⟨instBVarFormula x (.param a) ψ ::ₘ A, memAtom memPred hmem (.param a) t ::ₘ B⟩)
    (d₂ : TFODeriv spec
      ⟨memAtom memPred hmem (.param a) t ::ₘ A, instBVarFormula x (.param a) ψ ::ₘ B⟩) :
    ∃ c, (c ∉ paramsMultiset (C + nfEraseAll φ A) ∪
          paramsMultiset (nfEraseAll φ D + B) ∪ paramsFormula ψ ∪ paramsTerm t) ∧
      (c ∉ paramsMultiset (A + nfEraseAll φ C) ∪
          paramsMultiset (nfEraseAll φ B + D) ∪ paramsFormula ψ ∪ paramsTerm t) ∧
      ∃ (d₁' : TFODeriv spec
          ⟨instBVarFormula x (.param c) ψ ::ₘ A, memAtom memPred hmem (.param c) t ::ₘ B⟩)
        (d₂' : TFODeriv spec
          ⟨memAtom memPred hmem (.param c) t ::ₘ A, instBVarFormula x (.param c) ψ ::ₘ B⟩),
        d₁'.height ≤ d₁.height ∧ d₂'.height ≤ d₂.height := by
  let S := paramsMultiset A ∪ paramsMultiset B ∪ paramsFormula ψ ∪ paramsTerm t ∪
    paramsMultiset C ∪ paramsMultiset D
  let c := freshParam S
  have hc : c ∉ S := freshParam_not_mem S
  have hcA : c ∉ paramsMultiset A := fun h ↦ hc (by simp [S, h])
  have hcB : c ∉ paramsMultiset B := fun h ↦ hc (by simp [S, h])
  have hcψ : c ∉ paramsFormula ψ := fun h ↦ hc (by simp [S, h])
  have hct : c ∉ paramsTerm t := fun h ↦ hc (by simp [S, h])
  have hcC : c ∉ paramsMultiset C := fun h ↦ hc (by simp [S, h])
  have hcD : c ∉ paramsMultiset D := fun h ↦ hc (by simp [S, h])
  have hc1 : c ∉ paramsMultiset (C + nfEraseAll φ A) ∪
      paramsMultiset (nfEraseAll φ D + B) ∪ paramsFormula ψ ∪ paramsTerm t := by
    simp only [Finset.mem_union, paramsMultiset_add, not_or]
    exact ⟨⟨⟨⟨hcC, not_mem_paramsMultiset_nfEraseAll hcA⟩,
      ⟨not_mem_paramsMultiset_nfEraseAll hcD, hcB⟩⟩, hcψ⟩, hct⟩
  have hc2 : c ∉ paramsMultiset (A + nfEraseAll φ C) ∪
      paramsMultiset (nfEraseAll φ B + D) ∪ paramsFormula ψ ∪ paramsTerm t := by
    simp only [Finset.mem_union, paramsMultiset_add, not_or]
    exact ⟨⟨⟨⟨hcA, not_mem_paramsMultiset_nfEraseAll hcC⟩,
      ⟨not_mem_paramsMultiset_nfEraseAll hcB, hcD⟩⟩, hcψ⟩, hct⟩
  simp only [Finset.mem_union, not_or] at hfresh
  let σ := Equiv.swap a c
  have hA : permParamMultiset σ A = A := permParamMultiset_swap_not_mem hfresh.1.1.1 hcA
  have hB : permParamMultiset σ B = B := permParamMultiset_swap_not_mem hfresh.1.1.2 hcB
  have hψ : permParamFormula σ ψ = ψ := permParamFormula_swap_not_mem hfresh.1.2 hcψ
  have ht : permParamTerm σ t = t := permParamTerm_swap_not_mem hfresh.2 hct
  have hinst : permParamFormula σ (instBVarFormula x (.param a) ψ) =
      instBVarFormula x (.param c) ψ := by
    rw [permParamFormula_instBVarFormula, hψ]; simp [σ, permParamTerm]
  have hmem_fn : permParamFormula σ (memAtom memPred hmem (.param a) t) =
      memAtom memPred hmem (.param c) t := by
    simp only [memAtom_def, permParamFormula, TFOFormula.pred.injEq, heq_eq_eq, true_and]
    funext i; split_ifs <;> simp [σ, permParamTerm, ht]
  rcases exists_permParam_deriv hclosed σ d₁ with ⟨d₁', h₁⟩
  rcases exists_permParam_deriv hclosed σ d₂ with ⟨d₂', h₂⟩
  refine ⟨c, hc1, hc2,
    nfCastSeq d₁' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hA, hB, hinst, hmem_fn]),
    nfCastSeq d₂' (by
      simp only [permParamSequent_mk, permParamMultiset_cons, hA, hB, hinst, hmem_fn]),
    by simp [h₁], by simp [h₂]⟩

/-- Generic right-premise mix reduction for `NFMixClosed` calculi (`GSNFCF` and `GTNF.withoutCut`),
delegating left-principal rules on `φ` to `hclash`. -/
theorem nfMixRightReduce {spec : CalcSpec P ar} (hmix : NFMixClosed spec)
    {φ : TFOFormula P ar} {Γ Δ Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv spec ⟨Γ, Δ⟩) (d₂ : TFODeriv spec ⟨Γ₂, Δ₂⟩) (hφΔ : φ ∈ Δ)
    (ih_right : ∀ {Γ₃ Δ₃} (d₂' : TFODeriv spec ⟨Γ₃, Δ₃⟩), d₂'.height < d₂.height →
      Proves spec ⟨Γ + nfEraseAll φ Γ₃, nfEraseAll φ Δ + Δ₃⟩)
    (hclash : IsLeftPrincipalNF φ d₂ →
      Proves spec ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩) :
    Proves spec ⟨Γ + nfEraseAll φ Γ₂, nfEraseAll φ Δ + Δ₂⟩ := by
  classical
  have hcore := hmix.perm.core
  cases d₂ with
  | ax ψ Γ₀ Δ₀ =>
    by_cases hψ : ψ = φ
    · subst hψ; rw [nfEraseAll_cons_self]
      exact ⟨nfCastMix (weakLMultiset (nfEraseAll ψ Γ₀) (weakRMultiset Δ₀
        (nfContractToSingleRight hφΔ d₁))) (h₁ := add_comm _ _)⟩
    · refine ⟨nfAxOfMem (Multiset.mem_add.mpr (Or.inr ?_))
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))⟩
      rw [nfEraseAll_cons_of_ne hψ]; exact Multiset.mem_cons_self _ _
  | extraAx hs => rw [hmix.extraAxioms] at hs; exact False.elim hs
  | cut hcut _ _ => rw [hmix.allowCut] at hcut; cases hcut
  | weakL ψ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    by_cases hψ : ψ = φ
    · subst hψ; rw [nfEraseAll_cons_self]; exact ⟨ih⟩
    · rw [nfEraseAll_cons_of_ne hψ]; exact ⟨nfCastMix (.weakL ψ ih) (h₂ := rfl)⟩
  | weakR ψ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.weakR ψ ih) (h₁ := rfl)⟩
  | contrL ψ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    by_cases hψ : ψ = φ
    · subst hψ; simp only [nfEraseAll_cons_self] at ih ⊢; exact ⟨ih⟩
    · simp only [nfEraseAll_cons_of_ne hψ] at ih ⊢
      exact ⟨nfCastMix (.contrL ψ (Γ := Γ + nfEraseAll φ _) (nfCastMix ih (h₂ := rfl)))
        (h₂ := rfl)⟩
  | @contrR ψ _ Δ₀ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.contrR ψ (Δ := nfEraseAll φ Δ + Δ₀) (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | negR d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.negR (nfCastMix (nfMixConsAntTail ih) (h₂ := rfl))) (h₁ := rfl)⟩
  | @andR χ₁ χ₂ _ Δ₀ d₂₁ d₂₂ =>
    rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
    exact ⟨nfCastMix (.andR (φ := χ₁) (ψ := χ₂) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix ih₁ (h₁ := rfl)) (nfCastMix ih₂ (h₁ := rfl))) (h₁ := rfl)⟩
  | @orR χ₁ χ₂ _ Δ₀ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.orR (φ := χ₁) (ψ := χ₂) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | @impR χ₁ χ₂ _ Δ₀ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.impR (φ := χ₁) (ψ := χ₂) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix (nfMixConsAntTail ih))) (h₁ := rfl)⟩
  | @iffR χ₁ χ₂ _ Δ₀ d₂₁ d₂₂ =>
    rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
    exact ⟨nfCastMix (.iffR (φ := χ₁) (ψ := χ₂) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix (nfMixConsAntTail ih₁)) (nfCastMix (nfMixConsAntTail ih₂)))
      (h₁ := rfl)⟩
  | allR hclass x a hfresh d₂' =>
    rcases nfFreshQuantRenameWith hmix.perm φ Γ Δ _ _ ∅ hfresh with ⟨c, _, hfresh', _, hren, _⟩
    rcases hren d₂' with ⟨d₂c, hht⟩
    rcases ih_right d₂c (Nat.lt_succ_of_le hht) with ⟨ih⟩
    exact ⟨nfCastMix (.allR hclass x c hfresh' (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | @exR hclass x t ht hpure ψ _ Δ₀ d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.exR hclass x t ht hpure (φ := ψ) (Δ := nfEraseAll φ Δ + Δ₀)
      (nfCastMix ih (h₁ := rfl))) (h₁ := rfl)⟩
  | ref href t ht d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨.ref href t ht (nfCastMix (nfMixConsAntTail ih) (h₂ := rfl))⟩
  | @negL χ _ _ d₂' =>
    by_cases hχ : TFOFormula.neg χ = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.negL (nfCastMix ih (h₁ := rfl))) (h₂ := rfl)⟩
  | @andL χ₁ χ₂ Γ₀ _ d₂' =>
    by_cases hχ : TFOFormula.and χ₁ χ₂ = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.andL (φ := χ₁) (ψ := χ₂) (Γ := Γ + nfEraseAll φ Γ₀)
        (nfCastMix (nfMixTwoConsAntTail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | @orL χ₁ χ₂ Γ₀ _ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.or χ₁ χ₂ = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.orL (φ := χ₁) (ψ := χ₂) (Γ := Γ + nfEraseAll φ Γ₀)
        (nfCastMix (nfMixConsAntTail ih₁) (h₂ := rfl))
        (nfCastMix (nfMixConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @impL χ₁ χ₂ _ _ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.imp χ₁ χ₂ = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.impL (nfCastMix ih₁ (h₁ := rfl))
        (nfCastMix (nfMixConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @iffL χ₁ χ₂ _ _ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.iff χ₁ χ₂ = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.iffL (nfCastMix ih₁ (h₁ := rfl))
        (nfCastMix (nfMixTwoConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @allL hclass x t ht hpure ψ Γ₀ _ d₂' =>
    by_cases hχ : TFOFormula.all x ψ = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.allL hclass x t ht hpure (φ := ψ) (Γ := Γ + nfEraseAll φ Γ₀)
        (nfCastMix (nfMixConsAntTail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | @exL hclass x a ψ _ _ hfresh d₂' =>
    by_cases hχ : TFOFormula.ex x ψ = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases nfFreshQuantRenameWith hmix.perm φ Γ Δ _ _ ∅ hfresh with
        ⟨c, _, hfresh', _, _, hren⟩
      rcases hren d₂' with ⟨d₂c, hht⟩
      rcases ih_right d₂c (Nat.lt_succ_of_le hht) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.exL hclass x c hfresh'
        (nfCastMix (nfMixConsAntTail ih) (h₂ := rfl))) (h₂ := rfl)⟩
  | @quineEqR memPred' hmem' hnf hq a t t' ht ht' Γ₂ Δ₀ hfresh d₂₁ d₂₂ =>
    rcases nfFreshQuineEqRRename (memPred := memPred') (hmem := hmem')
      hmix.perm φ Γ Δ _ _ ∅ hfresh d₂₁ d₂₂ with ⟨c, _, hfresh', _, d₂₁c, d₂₂c, h₁, h₂⟩
    rcases ih_right d₂₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
    rcases ih_right d₂₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
    exact ⟨nfCastMix (.quineEqR hnf hq c t t' ht ht' hfresh'
      (nfCastMix (nfMixConsAntTail ih₁) (by rw [memAtom_def, Multiset.add_cons])
        (by rw [memAtom_def, Multiset.add_cons]))
      (nfCastMix (nfMixConsAntTail ih₂) (by rw [memAtom_def, Multiset.add_cons])
        (by rw [memAtom_def, Multiset.add_cons])))
      rfl (Multiset.add_cons _ _ _).symm⟩
  | @quineEqL memPred' hmem' hnf hq b t t' ht ht' Γ₀ Δ₂ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.eq t t' = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.quineEqL hnf hq b t t' ht ht'
        (nfCastMix ih₁ (h₁ := rfl))
        (nfCastMix (nfMixTwoConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @nfAbsL memPred' hmem' hnf habs x t ht ψ hstrat Γ₀ Δ₂ d₂' =>
    by_cases hχ : (TFOFormula.pred memPred' fun i ↦ if i.val = 0 then t else .tfo x ψ) = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.nfAbsL hnf habs x t ht hstrat
        (nfCastMix (nfMixConsAntTail ih) (Multiset.add_cons _ _ _) rfl))
        (Multiset.add_cons _ _ _).symm rfl⟩
  | nfAbsR hnf habs x t ht hstrat d₂' =>
    rcases ih_right d₂' (Nat.lt_succ_self _) with ⟨ih⟩
    exact ⟨nfCastMix (.nfAbsR hnf habs x t ht hstrat
      (nfCastMix ih rfl (Multiset.add_cons _ _ _))) rfl (Multiset.add_cons _ _ _).symm⟩
  | threeLL hnf h3 t t' ht ht' hpair d₂₁ d₂₂ d₂₃ =>
    rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
      (Nat.le_max_right _ _))) with ⟨ih₂⟩
    rcases ih_right d₂₃ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _))) with ⟨ih₃⟩
    exact ⟨nfCastMix (.threeLL hnf h3 t t' ht ht' hpair
      (nfCastMix ih₁ (h₁ := rfl)) (nfCastMix ih₂ (h₁ := rfl))
      (nfCastMix (nfMixConsAntTail ih₃) (h₂ := rfl))) (h₁ := rfl) (h₂ := rfl)⟩
  | @nfTennantR memPred' hmem' hnf htn x a t ht ψ htφ hstrat Γ₂ Δ₀ hfresh d₂₁ d₂₂ =>
    rcases nfFreshTennantRRename (memPred := memPred') (hmem := hmem')
      hmix.perm φ Γ Δ _ _ hfresh d₂₁ d₂₂ with ⟨c, hfresh', _, d₂₁c, d₂₂c, h₁, h₂⟩
    rcases ih_right d₂₁c (Nat.lt_succ_of_le (le_trans h₁ (Nat.le_max_left _ _))) with ⟨ih₁⟩
    rcases ih_right d₂₂c (Nat.lt_succ_of_le (le_trans h₂ (Nat.le_max_right _ _))) with ⟨ih₂⟩
    exact ⟨nfCastMix (.nfTennantR hnf htn x c t ht htφ hstrat hfresh'
      (nfCastMix (nfMixConsAntTail ih₁) (Multiset.add_cons _ _ _)
        (by rw [memAtom_def, Multiset.add_cons]))
      (nfCastMix (nfMixConsAntTail ih₂) (by rw [memAtom_def, Multiset.add_cons])
        (Multiset.add_cons _ _ _)))
      rfl (Multiset.add_cons _ _ _).symm⟩
  | @nfTennantL1 memPred' hmem' hnf htn x b t ht ψ htφ hstrat Γ₀ Δ₂ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.eq t (.tfo x ψ) = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.nfTennantL1 hnf htn x b t ht htφ hstrat
        (nfCastMix ih₁ (h₁ := rfl))
        (nfCastMix (nfMixConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @nfTennantL2 memPred' hmem' hnf htn x b t ht ψ htφ hstrat Γ₀ Δ₂ d₂₁ d₂₂ =>
    by_cases hχ : TFOFormula.eq t (.tfo x ψ) = φ
    · exact hclash (by simpa [IsLeftPrincipalNF] using hχ)
    · rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
      rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
      rw [nfEraseAll_cons_of_ne hχ]
      exact ⟨nfCastMix (.nfTennantL2 hnf htn x b t ht htφ hstrat
        (nfCastMix ih₁ (h₁ := rfl))
        (nfCastMix (nfMixConsAntTail ih₂) (h₂ := rfl))) (h₂ := rfl)⟩
  | @twoLLPrime memPred' hmem' hnf h2 x t t' ht ht' args Γ₂ Δ₀ d₂₁ d₂₂ =>
    rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ (Nat.lt_succ_of_le (Nat.le_max_right _ _)) with ⟨ih₂⟩
    exact ⟨nfCastMix (.twoLLPrime hnf h2 x t t' ht ht' args
      (nfCastMix ih₁ rfl (Multiset.add_cons _ _ _))
      (nfCastMix ih₂ rfl (Multiset.add_cons _ _ _))) rfl (Multiset.add_cons _ _ _).symm⟩
  | threeLLPrime h3 t t' t'' ht ht' ht'' d₂₁ d₂₂ d₂₃ =>
    rcases ih_right d₂₁ (Nat.lt_succ_of_le (Nat.le_max_left _ _)) with ⟨ih₁⟩
    rcases ih_right d₂₂ (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
      (Nat.le_max_right _ _))) with ⟨ih₂⟩
    rcases ih_right d₂₃ (Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
      (Nat.le_max_right _ _))) with ⟨ih₃⟩
    exact ⟨nfCastMix (.threeLLPrime h3 t t' t'' ht ht' ht''
      (nfCastMix ih₁ (h₁ := rfl)) (nfCastMix ih₂ (h₁ := rfl))
      (nfCastMix (nfMixConsAntTail ih₃) (h₂ := rfl))) (h₁ := rfl) (h₂ := rfl)⟩
  | allLF h | allRF h | exLF h | exRF h => simp [hcore.freeLogic] at h
  | strict h => simp [hcore.strictPred] at h
  | refPrime h => simp [hcore.hasRefPrime] at h
  | refN h => simp [hcore.hasRefN] at h
  | twoLL h => simp [hmix.has2LL] at h
  | twoLLRestricted h => simp [hcore.has2LLRestricted] at h
  | oneLL h => simp [hcore.has1LL] at h
  | ext h => simp [hcore.hasExt] at h
  | av h => simp [hcore.hasAV] at h
  | extAV h => simp [hcore.hasExtAV] at h
  | witnessParam h => simp [hcore.hasWitnessParam] at h
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h => simp [hcore.freeTennant] at h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h => simp [hcore.classTennant] at h
  | twoLLDoublePrime _ h => simp [hmix.has2LLDoublePrime] at h
  | trRule h => simp [hmix.hasTr] at h
  | eRule h => simp [hmix.hasE] at h
  | threeLLPrimeRestricted h => simp [hmix.has3LLPrimeRestricted] at h

/-- Mix elimination for predicate atoms `.pred p args` in cut-free `GTNF`. -/
theorem gtnfCutPredMix {memPred : P} {hmem : ar memPred = 2}
    (p : P) (args : Fin (ar p) → TFOTerm P ar)
    {Γ Δ : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .pred p args ::ₘ Δ⟩) :
    ∀ (k : ℕ) {Γ₂ Δ₂ : Multiset (TFOFormula P ar)}
      (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ₂, Δ₂⟩),
      d₂.height ≤ k →
      CutFreeProves (GTNF memPred hmem)
        ⟨Γ + nfEraseAll (.pred p args) Γ₂, nfEraseAll (.pred p args) Δ + Δ₂⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Γ₂ Δ₂ d₂ hk
    rw [← nfEraseAll_cons_self (.pred p args) Δ]
    refine nfMixRightReduce (gtnfCF_nfMixClosed memPred hmem) d₁ d₂
      (Multiset.mem_cons_self _ _) ?_ ?_
    · intro Γ₃ Δ₃ d₂' hd₂'
      rw [nfEraseAll_cons_self]
      exact ih d₂'.height (lt_of_lt_of_le hd₂' hk) d₂' le_rfl
    · intro hcl
      cases d₂ with
      | negL _ | andL _ | orL _ _ | impL _ _ | iffL _ _ | allL _ _ _ _ _ _ | exL _ _ _ _ _
      | nfTennantL1 _ _ _ _ _ _ _ _ _ | nfTennantL2 _ _ _ _ _ _ _ _ _ =>
        simp [IsLeftPrincipalNF] at hcl
      | quineEqL _ h _ _ _ _ _ _ _ | nfAbsL _ h _ _ _ _ _ =>
        change false = true at h; cases h
      | _ => simp [IsLeftPrincipalNF] at hcl

/-- Unconditional cut-free admissibility of all predicate-atom cuts `.pred p args` (including
arbitrary `∈`-atoms without stratification or local-closure hypotheses) in `GTNF`. -/
theorem gtnf_cut_pred_admissible {memPred : P} {hmem : ar memPred = 2}
    (p : P) (args : Fin (ar p) → TFOTerm P ar)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNF memPred hmem).withoutCut ⟨Γ, .pred p args ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNF memPred hmem).withoutCut ⟨.pred p args ::ₘ Γ', Δ'⟩) :
    CutFreeProves (GTNF memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ := by
  rcases gtnfCutPredMix p args d₁ d₂.height d₂ le_rfl with ⟨dc⟩
  rw [nfEraseAll_cons_self] at dc
  have hle1 : Γ + nfEraseAll (.pred p args) Γ' ≤ Γ + Γ' :=
    add_le_add le_rfl (nfEraseAll_le _ _)
  have hle2 : nfEraseAll (.pred p args) Δ + Δ' ≤ Δ + Δ' :=
    add_le_add (nfEraseAll_le _ _) le_rfl
  classical
  have h1 := exists_add_of_le hle1
  have h2 := exists_add_of_le hle2
  refine ⟨?_⟩
  rw [Classical.choose_spec h1, Classical.choose_spec h2]
  exact nfCastMix (weakLMultiset (Classical.choose h1) (weakRMultiset (Classical.choose h2) dc))
    (by ac_rfl) (by ac_rfl)

/-- Cut-free admissibility of predicate-atom cuts in `GTNF'`. -/
theorem gtnfPrime_cut_pred_admissible {memPred : P} {hmem : ar memPred = 2}
    (p : P) (args : Fin (ar p) → TFOTerm P ar)
    {Γ Δ Γ' Δ' : Multiset (TFOFormula P ar)}
    (d₁ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨Γ, .pred p args ::ₘ Δ⟩)
    (d₂ : TFODeriv (GTNFPrime memPred hmem).withoutCut ⟨.pred p args ::ₘ Γ', Δ'⟩) :
    CutFreeProves (GTNFPrime memPred hmem) ⟨Γ + Γ', Δ + Δ'⟩ := by
  rcases (gtnfPrime_cutFree_iff_gtnf_cutFree memPred hmem _).mp ⟨d₁⟩ with ⟨c₁⟩
  rcases (gtnfPrime_cutFree_iff_gtnf_cutFree memPred hmem _).mp ⟨d₂⟩ with ⟨c₂⟩
  exact (gtnfPrime_cutFree_iff_gtnf_cutFree memPred hmem _).mpr
    (gtnf_cut_pred_admissible p args c₁ c₂)

/-- Cut-formula side condition for unconditional stratified/atomic cut elimination in `GSNF`. -/
@[expose]
def IsGSNFAdmissibleCut (memPred : P) (hmem : ar memPred = 2) (φ : TFOFormula P ar) : Prop :=
  (IsStratified memPred hmem φ ∧ LocallyClosedFormula φ) ∨
    (∃ u v, LocallyClosedTerm v ∧ φ = memAtom memPred hmem u v)

/-- Cut-formula side condition for unconditional stratified/atomic cut elimination in `GTNF`. -/
@[expose]
def IsGTNFAdmissibleCut (memPred : P) (hmem : ar memPred = 2) (φ : TFOFormula P ar) : Prop :=
  (IsStratified memPred hmem φ ∧ LocallyClosedFormula φ) ∨
    (∃ t₁ t₂, LocallyClosedTerm t₁ ∧ LocallyClosedTerm t₂ ∧ φ = .eq t₁ t₂) ∨
    (∃ p args, φ = .pred p args)

/-- Inductive predicate stating that every `(Cut)` node in `d` uses a formula satisfying `Pcut`. -/
@[expose]
def AllCutsSatisfy {spec : CalcSpec P ar} (Pcut : TFOFormula P ar → Prop) :
    {s : Sequent P ar} → TFODeriv spec s → Prop
  | _, .cut (φ := φ) _ d₁ d₂ => Pcut φ ∧ AllCutsSatisfy Pcut d₁ ∧ AllCutsSatisfy Pcut d₂
  | _, .weakL _ d | _, .weakR _ d | _, .contrL _ d | _, .contrR _ d
  | _, .negL d | _, .negR d | _, .andL d | _, .orR d | _, .impR d
  | _, .allL _ _ _ _ _ d | _, .allR _ _ _ _ d | _, .exL _ _ _ _ d | _, .exR _ _ _ _ _ d
  | _, .allLF _ _ _ _ _ d | _, .allRF _ _ _ _ d | _, .exLF _ _ _ _ d | _, .exRF _ _ _ _ _ d
  | _, .strict _ _ _ _ d | _, .ref _ _ _ d | _, .refPrime _ _ d | _, .refN _ _ _ d
  | _, .oneLL _ _ _ _ _ _ _ d | _, .av _ _ _ _ _ _ d | _, .witnessParam _ _ _ _ _ d
  | _, .tennantFreeE2 _ _ _ _ d | _, .tennantFreeL2 _ _ _ _ d
  | _, .nfAbsL _ _ _ _ _ _ d | _, .nfAbsR _ _ _ _ _ _ d => AllCutsSatisfy Pcut d
  | _, .andR d₁ d₂ | _, .orL d₁ d₂ | _, .impL d₁ d₂ | _, .iffL d₁ d₂ | _, .iffR d₁ d₂
  | _, .twoLL _ _ _ _ _ _ _ d₁ d₂ | _, .twoLLRestricted _ _ _ _ _ _ _ d₁ d₂
  | _, .ext _ _ _ _ _ _ d₁ d₂
  | _, .extAV _ _ _ _ _ _ _ _ _ _ d₁ d₂ | _, .tennantFreeE3 _ _ _ _ _ d₁ d₂
  | _, .tennantFreeL3 _ _ _ _ _ d₁ d₂ | _, .tennantClassR _ _ _ _ _ _ d₁ d₂
  | _, .tennantClassL1 _ _ _ _ _ d₁ d₂ | _, .tennantClassL2 _ _ _ _ _ d₁ d₂
  | _, .quineEqR _ _ _ _ _ _ _ _ d₁ d₂ | _, .quineEqL _ _ _ _ _ _ _ d₁ d₂
  | _, .nfTennantR _ _ _ _ _ _ _ _ _ d₁ d₂ | _, .nfTennantL1 _ _ _ _ _ _ _ _ d₁ d₂
  | _, .nfTennantL2 _ _ _ _ _ _ _ _ d₁ d₂ | _, .twoLLPrime _ _ _ _ _ _ _ _ d₁ d₂
  | _, .twoLLDoublePrime _ _ _ _ _ _ _ _ d₁ d₂ | _, .trRule _ _ _ _ _ d₁ d₂
  | _, .eRule _ _ _ _ _ d₁ d₂ => AllCutsSatisfy Pcut d₁ ∧ AllCutsSatisfy Pcut d₂
  | _, .tennantFreeR _ _ _ _ _ _ d₁ d₂ d₃ | _, .tennantFreeE1 _ _ _ _ _ d₁ d₂ d₃
  | _, .tennantFreeL1 _ _ _ _ _ d₁ d₂ d₃ | _, .threeLL _ _ _ _ _ _ _ d₁ d₂ d₃
  | _, .threeLLPrime _ _ _ _ _ _ _ d₁ d₂ d₃
  | _, .threeLLPrimeRestricted _ _ _ _ _ _ _ _ d₁ d₂ d₃ =>
    AllCutsSatisfy Pcut d₁ ∧ AllCutsSatisfy Pcut d₂ ∧ AllCutsSatisfy Pcut d₃
  | _, .ax _ _ _ | _, .extraAx _ => True

/-- Unconditional cut elimination in `GSNF` for every derivation whose cuts are stratified
locally closed formulas or `∈`-atoms with locally closed right argument. -/
theorem gsnf_stratOrAtom_cut_elim {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (d : TFODeriv (GSNF memPred hmem) s)
    (hd : AllCutsSatisfy (IsGSNFAdmissibleCut memPred hmem) d) :
    CutFreeProves (GSNF memPred hmem) s := by
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => cases hs
  | cut _ d₁ d₂ ih₁ ih₂ =>
    rcases hd with ⟨hcut, hd₁, hd₂⟩
    rcases ih₁ hd₁, ih₂ hd₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    rcases hcut with ⟨hstrat, hlc⟩ | ⟨u, v, hv, rfl⟩
    · exact ⟨gsnfCutStratifiedAdmissible hlc hstrat c₁ c₂⟩
    · exact ⟨gsnfCutMemAtomAdmissible hv c₁ c₂⟩
  | weakL φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.weakL φ c⟩
  | weakR φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.weakR φ c⟩
  | contrL φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.contrL φ c⟩
  | contrR φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.contrR φ c⟩
  | negL _ ih => rcases ih hd with ⟨c⟩; exact ⟨.negL c⟩
  | negR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.negR c⟩
  | andL _ ih => rcases ih hd with ⟨c⟩; exact ⟨.andL c⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.andR c₁ c₂⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.orL c₁ c₂⟩
  | orR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.orR c⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.impL c₁ c₂⟩
  | impR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.impR c⟩
  | iffL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffL c₁ c₂⟩
  | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffR c₁ c₂⟩
  | allL _ x t ht hp _ ih =>
    rcases ih hd with ⟨c⟩; exact ⟨.allL (spec := GSNFCF memPred hmem) rfl x t ht hp c⟩
  | allR _ x a hf _ ih =>
    rcases ih hd with ⟨c⟩; exact ⟨.allR (spec := GSNFCF memPred hmem) rfl x a hf c⟩
  | exL _ x a hf _ ih =>
    rcases ih hd with ⟨c⟩; exact ⟨.exL (spec := GSNFCF memPred hmem) rfl x a hf c⟩
  | exR _ x t ht hp _ ih =>
    rcases ih hd with ⟨c⟩; exact ⟨.exR (spec := GSNFCF memPred hmem) rfl x t ht hp c⟩
  | quineEqR hnf _ a t t' ht ht' hf _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.quineEqR (spec := GSNFCF memPred hmem) rfl rfl a t t' ht ht' hf c₁ c₂⟩
  | quineEqL hnf _ b t t' ht ht' _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.quineEqL (spec := GSNFCF memPred hmem) rfl rfl b t t' ht ht' c₁ c₂⟩
  | nfAbsL hnf _ x t ht hs _ ih =>
    cases hnf; rcases ih hd with ⟨c⟩
    exact ⟨.nfAbsL (spec := GSNFCF memPred hmem) rfl rfl x t ht hs c⟩
  | nfAbsR hnf _ x t ht hs _ ih =>
    cases hnf; rcases ih hd with ⟨c⟩
    exact ⟨.nfAbsR (spec := GSNFCF memPred hmem) rfl rfl x t ht hs c⟩
  | threeLL hnf _ t t' ht ht' hp _ _ _ ih₁ ih₂ ih₃ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2.1, ih₃ hd.2.2 with ⟨⟨c₁⟩, ⟨c₂⟩, ⟨c₃⟩⟩
    exact ⟨.threeLL (spec := GSNFCF memPred hmem) rfl rfl t t' ht ht' hp c₁ c₂ c₃⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | ref h | refPrime h | refN h
  | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
  | nfTennantR _ h | nfTennantL1 _ h | nfTennantL2 _ h | twoLLPrime _ h
  | threeLLPrime h | twoLLDoublePrime _ h | trRule h | eRule h
  | threeLLPrimeRestricted h => exact absurd h Bool.false_ne_true
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    change none = some _ at h; cases h

/-- Unconditional cut elimination in `GTNF` for every derivation whose cuts are stratified
locally closed formulas, locally closed equalities, or predicate atoms. -/
theorem gtnf_stratOrAtom_cut_elim {memPred : P} {hmem : ar memPred = 2}
    {s : Sequent P ar} (d : TFODeriv (GTNF memPred hmem) s)
    (hd : AllCutsSatisfy (IsGTNFAdmissibleCut memPred hmem) d) :
    CutFreeProves (GTNF memPred hmem) s := by
  induction d with
  | ax φ Γ Δ => exact ⟨.ax φ Γ Δ⟩
  | extraAx hs => cases hs
  | cut _ d₁ d₂ ih₁ ih₂ =>
    rcases hd with ⟨hcut, hd₁, hd₂⟩
    rcases ih₁ hd₁, ih₂ hd₂ with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    rcases hcut with ⟨hstrat, hlc⟩ | ⟨t₁, t₂, ht₁, ht₂, rfl⟩ | ⟨p, args, rfl⟩
    · exact ⟨gtnfCutStratifiedAdmissible hlc hstrat c₁ c₂⟩
    · exact ⟨gtnfCutEqAdmissible ht₁ ht₂ c₁ c₂⟩
    · exact gtnf_cut_pred_admissible p args c₁ c₂
  | weakL φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.weakL φ c⟩
  | weakR φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.weakR φ c⟩
  | contrL φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.contrL φ c⟩
  | contrR φ _ ih => rcases ih hd with ⟨c⟩; exact ⟨.contrR φ c⟩
  | negL _ ih => rcases ih hd with ⟨c⟩; exact ⟨.negL c⟩
  | negR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.negR c⟩
  | andL _ ih => rcases ih hd with ⟨c⟩; exact ⟨.andL c⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.andR c₁ c₂⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.orL c₁ c₂⟩
  | orR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.orR c⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.impL c₁ c₂⟩
  | impR _ ih => rcases ih hd with ⟨c⟩; exact ⟨.impR c⟩
  | iffL _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffL c₁ c₂⟩
  | iffR _ _ ih₁ ih₂ =>
    rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩; exact ⟨.iffR c₁ c₂⟩
  | allL _ x t ht hp _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.allL (spec := (GTNF memPred hmem).withoutCut) rfl x t ht hp c⟩
  | allR _ x a hf _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.allR (spec := (GTNF memPred hmem).withoutCut) rfl x a hf c⟩
  | exL _ x a hf _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.exL (spec := (GTNF memPred hmem).withoutCut) rfl x a hf c⟩
  | exR _ x t ht hp _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.exR (spec := (GTNF memPred hmem).withoutCut) rfl x t ht hp c⟩
  | ref _ t ht _ ih =>
    rcases ih hd with ⟨c⟩
    exact ⟨.ref (spec := (GTNF memPred hmem).withoutCut) rfl t ht c⟩
  | nfTennantR hnf _ x a t ht htφ hs hf _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.nfTennantR (spec := (GTNF memPred hmem).withoutCut)
      rfl rfl x a t ht htφ hs hf c₁ c₂⟩
  | nfTennantL1 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.nfTennantL1 (spec := (GTNF memPred hmem).withoutCut)
      rfl rfl x b t ht htφ hs c₁ c₂⟩
  | nfTennantL2 hnf _ x b t ht htφ hs _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.nfTennantL2 (spec := (GTNF memPred hmem).withoutCut)
      rfl rfl x b t ht htφ hs c₁ c₂⟩
  | twoLLPrime hnf _ x t t' ht ht' args _ _ ih₁ ih₂ =>
    cases hnf; rcases ih₁ hd.1, ih₂ hd.2 with ⟨⟨c₁⟩, ⟨c₂⟩⟩
    exact ⟨.twoLLPrime (spec := (GTNF memPred hmem).withoutCut)
      rfl rfl x t t' ht ht' args c₁ c₂⟩
  | threeLLPrime _ t t' t'' ht ht' ht'' _ _ _ ih₁ ih₂ ih₃ =>
    rcases ih₁ hd.1, ih₂ hd.2.1, ih₃ hd.2.2 with ⟨⟨c₁⟩, ⟨c₂⟩, ⟨c₃⟩⟩
    exact ⟨.threeLLPrime (spec := (GTNF memPred hmem).withoutCut)
      rfl t t' t'' ht ht' ht'' c₁ c₂ c₃⟩
  | allLF h | allRF h | exLF h | exRF h | strict h | refPrime h | refN h
  | twoLL h | twoLLRestricted h | oneLL h | ext h | av h | extAV h | witnessParam h
  | quineEqR _ h | quineEqL _ h | nfAbsL _ h | nfAbsR _ h | threeLL _ h
  | twoLLDoublePrime _ h | trRule h | eRule h | threeLLPrimeRestricted h =>
    exact absurd h Bool.false_ne_true
  | tennantFreeR h | tennantFreeE1 h | tennantFreeE2 h | tennantFreeE3 h
  | tennantFreeL1 h | tennantFreeL2 h | tennantFreeL3 h
  | tennantClassR h | tennantClassL1 h | tennantClassL2 h =>
    change none = some _ at h; cases h

/-! ### Open-Abstraction Weight and Shared Logical Clash Helpers -/

mutual
  /-- Weight measuring unclosed `.tfo` abstractions not enclosed inside a locally closed term
  (zero on every locally closed term). -/
  @[expose] def openTfoWeightTerm : TFOTerm P ar → ℕ
    | .bvar _ => 0
    | .param _ => 0
    | .tfo x φ =>
      if (freeBVarsFormula φ).erase x = ∅ then 0 else openTfoWeightFormula φ + 1

  /-- Formula-level unclosed `.tfo` weight used in Gentzen mix elimination for NF calculi. -/
  @[expose] def openTfoWeightFormula : TFOFormula P ar → ℕ
    | .pred _ args => finMax fun i ↦ openTfoWeightTerm (args i)
    | .eq t₁ t₂ => max (openTfoWeightTerm t₁) (openTfoWeightTerm t₂)
    | .neg φ => openTfoWeightFormula φ
    | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ =>
      max (openTfoWeightFormula φ) (openTfoWeightFormula ψ)
    | .all _ φ | .ex _ φ => openTfoWeightFormula φ
end

private theorem le_finMaxCE {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i ≤ finMax f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ ?_ i
    · exact le_max_left _ _
    · intro j; exact le_trans (ih (fun j ↦ f j.succ) j) (le_max_right _ _)

private theorem finMaxCE_le {n : ℕ} {f : Fin n → ℕ} {b : ℕ} (hb : ∀ i, f i ≤ b) :
    finMax f ≤ b := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih => exact max_le (hb 0) (ih fun j ↦ hb j.succ)

private theorem openTfoWeightTerm_eq_zero_of_lc {t : TFOTerm P ar} (ht : LocallyClosedTerm t) :
    openTfoWeightTerm t = 0 := by
  cases t with
  | bvar _ | param _ => rfl
  | tfo x φ =>
    rw [locallyClosedTerm_def, freeBVarsTerm] at ht
    simp [openTfoWeightTerm, ht]

mutual
  private theorem openTfoWeightTerm_instBVar_le (x : ℕ) {t : TFOTerm P ar}
      (ht : LocallyClosedTerm t) (s : TFOTerm P ar) :
      openTfoWeightTerm (instBVarTerm x t s) ≤ openTfoWeightTerm s := by
    cases s with
    | bvar y =>
      by_cases h : y = x
      · subst h; simp [instBVarTerm, openTfoWeightTerm_eq_zero_of_lc ht, openTfoWeightTerm]
      · simp [instBVarTerm, h, openTfoWeightTerm]
    | param _ => simp [instBVarTerm, openTfoWeightTerm]
    | tfo y ψ =>
      by_cases hyx : y = x
      · subst hyx; simp [instBVarTerm]
      · simp only [instBVarTerm, hyx, ↓reduceIte, openTfoWeightTerm]
        split_ifs with h1 h2 h3
        · exact Nat.zero_le _
        · exact Nat.zero_le _
        · exfalso
          have hsub : freeBVarsFormula (instBVarFormula x t ψ) ⊆ freeBVarsFormula ψ := by
            intro w hw
            have h1' := freeBVarsFormula_instBVarFormula_subset x t ψ hw
            rw [ht] at h1'; simp only [Finset.union_empty] at h1'
            exact Finset.mem_of_mem_erase h1'
          apply h1
          ext w; simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
          intro hwy hw'
          have hmem : w ∈ (freeBVarsFormula ψ).erase y :=
            Finset.mem_erase.mpr ⟨hwy, hsub hw'⟩
          rw [h3] at hmem; exact Finset.notMem_empty w hmem
        · exact Nat.succ_le_succ (openTfoWeightFormula_instBVar_le x ht ψ)

  private theorem openTfoWeightFormula_instBVar_le (x : ℕ) {t : TFOTerm P ar}
      (ht : LocallyClosedTerm t) (φ : TFOFormula P ar) :
      openTfoWeightFormula (instBVarFormula x t φ) ≤ openTfoWeightFormula φ := by
    cases φ with
    | pred p args =>
      simp only [instBVarFormula, openTfoWeightFormula]
      refine finMaxCE_le fun i ↦
        le_trans (openTfoWeightTerm_instBVar_le x ht (args i))
          (le_finMaxCE (fun i ↦ openTfoWeightTerm (args i)) i)
    | eq t₁ t₂ =>
      simp only [instBVarFormula, openTfoWeightFormula]
      exact max_le_max (openTfoWeightTerm_instBVar_le x ht t₁)
        (openTfoWeightTerm_instBVar_le x ht t₂)
    | neg ψ => exact openTfoWeightFormula_instBVar_le x ht ψ
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ | iff ψ₁ ψ₂ =>
      exact max_le_max (openTfoWeightFormula_instBVar_le x ht ψ₁)
        (openTfoWeightFormula_instBVar_le x ht ψ₂)
    | all y ψ | ex y ψ =>
      by_cases hyx : y = x
      · subst hyx; simp [instBVarFormula]
      · simp only [instBVarFormula, hyx, ↓reduceIte, openTfoWeightFormula]
        exact openTfoWeightFormula_instBVar_le x ht ψ
end

/-- Unclosing an abstraction `.tfo x ψ` inside `t ∈ .tfo x ψ` strictly lowers
`openTfoWeightFormula` when `t` is locally closed. -/
theorem openTfoWeightFormula_memAtom_tfo_lt {memPred : P} {hmem : ar memPred = 2}
    {x : ℕ} {t : TFOTerm P ar} (ht : LocallyClosedTerm t) {ψ : TFOFormula P ar}
    (hnot : ¬ LocallyClosedTerm (.tfo x ψ)) :
    openTfoWeightFormula (instBVarFormula x t ψ) <
      openTfoWeightFormula (memAtom memPred hmem t (.tfo x ψ)) := by
  have hne : (freeBVarsFormula ψ).erase x ≠ ∅ := by
    intro heq; apply hnot; rw [locallyClosedTerm_def, freeBVarsTerm]; exact heq
  have h1 : openTfoWeightFormula (instBVarFormula x t ψ) ≤ openTfoWeightFormula ψ :=
    openTfoWeightFormula_instBVar_le x ht ψ
  have h2 : openTfoWeightFormula ψ + 1 = openTfoWeightTerm (.tfo x ψ) := by
    simp [openTfoWeightTerm, hne]
  have h3 : openTfoWeightTerm (.tfo x ψ) ≤
      openTfoWeightFormula (memAtom memPred hmem t (.tfo x ψ)) := by
    simpa [memAtom_def, openTfoWeightFormula] using
      le_finMaxCE
        (fun i : Fin (ar memPred) ↦ openTfoWeightTerm (if i.val = 0 then t else .tfo x ψ))
        ⟨1, by omega⟩
  omega

/-- Shared principal clash reduction for negation cuts. -/
theorem nfClashNeg {spec : CalcSpec P ar} {w deg : ℕ} {χ : TFOFormula P ar}
    (hw : openTfoWeightFormula (.neg χ) ≤ w) (hdeg : degreeFormula (.neg χ) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (ih₁ : TFODeriv spec ⟨χ ::ₘ Γ + nfEraseAll (.neg χ) Γ₀, nfEraseAll (.neg χ) Δ₀ + Δ₂⟩)
    (ih₂ : TFODeriv spec ⟨Γ + nfEraseAll (.neg χ) Γ₀, nfEraseAll (.neg χ) (χ ::ₘ Δ₀) + Δ₂⟩)
    (ih_cut : ∀ ψ, openTfoWeightFormula ψ ≤ w → degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂}, TFODeriv spec ⟨G₁, D₁⟩ → TFODeriv spec ⟨G₂, D₂⟩ →
      Proves spec ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    Proves spec ⟨Γ + nfEraseAll (.neg χ) Γ₀, nfEraseAll (.neg χ) Δ₀ + Δ₂⟩ := by
  have hdeg' : degreeFormula χ < deg := by
    change degreeFormula χ + 1 ≤ deg at hdeg; omega
  have hw' : openTfoWeightFormula χ ≤ w := by simpa [openTfoWeightFormula] using hw
  have hne : χ ≠ .neg χ := nfNeOfDegreeFormulaLt (by change degreeFormula χ < _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne] at ih₂
  let G' := Γ + nfEraseAll (.neg χ) Γ₀
  let D' := nfEraseAll (.neg χ) Δ₀ + Δ₂
  have ih₁' : TFODeriv spec ⟨χ ::ₘ G', D'⟩ :=
    nfCastMix ih₁ (by simp only [G', Multiset.cons_add]) rfl
  have ih₂' : TFODeriv spec ⟨G', χ ::ₘ D'⟩ :=
    nfCastMix ih₂ rfl (by simp only [D', Multiset.cons_add])
  rcases ih_cut χ hw' hdeg' ih₂' ih₁' with ⟨dcut⟩
  exact ⟨nfContractTwoCopies G' D' (nfMixContractStep χ dcut)⟩

/-- Shared principal clash reduction for conjunction cuts. -/
theorem nfClashAnd {spec : CalcSpec P ar} {w deg : ℕ} {χ₁ χ₂ : TFOFormula P ar}
    (hw : openTfoWeightFormula (.and χ₁ χ₂) ≤ w) (hdeg : degreeFormula (.and χ₁ χ₂) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (ih₁ : TFODeriv spec ⟨Γ + nfEraseAll (.and χ₁ χ₂) Γ₀,
      nfEraseAll (.and χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩)
    (ih₂ : TFODeriv spec ⟨Γ + nfEraseAll (.and χ₁ χ₂) Γ₀,
      nfEraseAll (.and χ₁ χ₂) (χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₃ : TFODeriv spec ⟨Γ + nfEraseAll (.and χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Γ₀),
      nfEraseAll (.and χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih_cut : ∀ ψ, openTfoWeightFormula ψ ≤ w → degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂}, TFODeriv spec ⟨G₁, D₁⟩ → TFODeriv spec ⟨G₂, D₂⟩ →
      Proves spec ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    Proves spec ⟨Γ + nfEraseAll (.and χ₁ χ₂) Γ₀, nfEraseAll (.and χ₁ χ₂) Δ₀ + Δ₂⟩ := by
  classical
  change max (degreeFormula χ₁) (degreeFormula χ₂) + 1 ≤ deg at hdeg
  have hw' : max (openTfoWeightFormula χ₁) (openTfoWeightFormula χ₂) ≤ w := hw
  have hne₁ : χ₁ ≠ .and χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
  have hne₂ : χ₂ ≠ .and χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne₁] at ih₁
  rw [nfEraseAll_cons_of_ne hne₂] at ih₂
  rw [nfEraseAll_cons_of_ne hne₁, nfEraseAll_cons_of_ne hne₂] at ih₃
  let G' := Γ + nfEraseAll (.and χ₁ χ₂) Γ₀
  let D' := nfEraseAll (.and χ₁ χ₂) Δ₀ + Δ₂
  have ih₁' : TFODeriv spec ⟨G', χ₁ ::ₘ D'⟩ :=
    nfCastMix ih₁ rfl (by simp only [D', Multiset.cons_add])
  have ih₂' : TFODeriv spec ⟨G', χ₂ ::ₘ D'⟩ :=
    nfCastMix ih₂ rfl (by simp only [D', Multiset.cons_add])
  have ih₃' : TFODeriv spec ⟨χ₁ ::ₘ χ₂ ::ₘ G', D'⟩ :=
    nfCastMix ih₃ (by simp only [G', Multiset.add_cons]) rfl
  rcases ih_cut χ₁ (le_trans (le_max_left _ _) hw') (by omega) ih₁' ih₃' with ⟨dc₁⟩
  rcases ih_cut χ₂ (le_trans (le_max_right _ _) hw') (by omega) ih₂' dc₁ with ⟨dc₂⟩
  have hG₃ : nfEraseAll χ₂ (nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ G')) ≤ G' := by
    rw [nfEraseAll_cons_self]
    change ((χ₂ ::ₘ G').filter (· ≠ χ₁)).filter (· ≠ χ₂) ≤ G'
    rw [Multiset.filter_comm]
    change nfEraseAll χ₁ (nfEraseAll χ₂ (χ₂ ::ₘ G')) ≤ G'
    rw [nfEraseAll_cons_self]
    exact nfEraseAll_twice_le χ₂ χ₁ G'
  exact ⟨nfMixBinContract G' D'
    (TFODeriv.castAnt (congrArg (G' + ·) (nfEraseAll_add _ _ _)) dc₂)
    (add_le_add le_rfl (add_le_add (nfEraseAll_le _ _) hG₃))
    (add_le_add (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))
      (add_le_add (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _)) le_rfl))⟩

/-- Shared principal clash reduction for disjunction cuts. -/
theorem nfClashOr {spec : CalcSpec P ar} {w deg : ℕ} {χ₁ χ₂ : TFOFormula P ar}
    (hw : openTfoWeightFormula (.or χ₁ χ₂) ≤ w) (hdeg : degreeFormula (.or χ₁ χ₂) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (ih₁ : TFODeriv spec ⟨Γ + nfEraseAll (.or χ₁ χ₂) Γ₀,
      nfEraseAll (.or χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₂ : TFODeriv spec ⟨Γ + nfEraseAll (.or χ₁ χ₂) (χ₁ ::ₘ Γ₀), nfEraseAll (.or χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih₃ : TFODeriv spec ⟨Γ + nfEraseAll (.or χ₁ χ₂) (χ₂ ::ₘ Γ₀), nfEraseAll (.or χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih_cut : ∀ ψ, openTfoWeightFormula ψ ≤ w → degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂}, TFODeriv spec ⟨G₁, D₁⟩ → TFODeriv spec ⟨G₂, D₂⟩ →
      Proves spec ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    Proves spec ⟨Γ + nfEraseAll (.or χ₁ χ₂) Γ₀, nfEraseAll (.or χ₁ χ₂) Δ₀ + Δ₂⟩ := by
  classical
  change max (degreeFormula χ₁) (degreeFormula χ₂) + 1 ≤ deg at hdeg
  have hw' : max (openTfoWeightFormula χ₁) (openTfoWeightFormula χ₂) ≤ w := hw
  have hne₁ : χ₁ ≠ .or χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
  have hne₂ : χ₂ ≠ .or χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne₁, nfEraseAll_cons_of_ne hne₂] at ih₁
  rw [nfEraseAll_cons_of_ne hne₁] at ih₂
  rw [nfEraseAll_cons_of_ne hne₂] at ih₃
  let G' := Γ + nfEraseAll (.or χ₁ χ₂) Γ₀
  let D' := nfEraseAll (.or χ₁ χ₂) Δ₀ + Δ₂
  have ih₁' : TFODeriv spec ⟨G', χ₁ ::ₘ χ₂ ::ₘ D'⟩ :=
    nfCastMix ih₁ rfl (by simp only [D', Multiset.cons_add])
  have ih₂' : TFODeriv spec ⟨χ₁ ::ₘ G', D'⟩ :=
    nfCastMix ih₂ (by simp only [G', Multiset.add_cons]) rfl
  have ih₃' : TFODeriv spec ⟨χ₂ ::ₘ G', D'⟩ :=
    nfCastMix ih₃ (by simp only [G', Multiset.add_cons]) rfl
  rcases ih_cut χ₁ (le_trans (le_max_left _ _) hw') (by omega) ih₁' ih₂' with ⟨dc₁⟩
  rcases ih_cut χ₂ (le_trans (le_max_right _ _) hw') (by omega) dc₁ ih₃' with ⟨dc₂⟩
  have hD₁ : nfEraseAll χ₂ (nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ D')) ≤ D' := by
    rw [nfEraseAll_cons_self]
    change ((χ₂ ::ₘ D').filter (· ≠ χ₁)).filter (· ≠ χ₂) ≤ D'
    rw [Multiset.filter_comm]
    change nfEraseAll χ₁ (nfEraseAll χ₂ (χ₂ ::ₘ D')) ≤ D'
    rw [nfEraseAll_cons_self]
    exact nfEraseAll_twice_le χ₂ χ₁ D'
  exact ⟨nfMixBinContract G' D'
    (TFODeriv.castAnt (add_assoc _ _ _)
      (TFODeriv.castSuc (by rw [nfEraseAll_add, add_assoc]) dc₂))
    (add_le_add le_rfl (add_le_add
      (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))
      (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))))
    (add_le_add hD₁ (add_le_add (nfEraseAll_le _ _) le_rfl))⟩

/-- Shared principal clash reduction for implication cuts. -/
theorem nfClashImp {spec : CalcSpec P ar} {w deg : ℕ} {χ₁ χ₂ : TFOFormula P ar}
    (hw : openTfoWeightFormula (.imp χ₁ χ₂) ≤ w) (hdeg : degreeFormula (.imp χ₁ χ₂) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (ih₁ : TFODeriv spec ⟨χ₁ ::ₘ Γ + nfEraseAll (.imp χ₁ χ₂) Γ₀,
      nfEraseAll (.imp χ₁ χ₂) (χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₂ : TFODeriv spec ⟨Γ + nfEraseAll (.imp χ₁ χ₂) Γ₀,
      nfEraseAll (.imp χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩)
    (ih₃ : TFODeriv spec ⟨Γ + nfEraseAll (.imp χ₁ χ₂) (χ₂ ::ₘ Γ₀), nfEraseAll (.imp χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih_cut : ∀ ψ, openTfoWeightFormula ψ ≤ w → degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂}, TFODeriv spec ⟨G₁, D₁⟩ → TFODeriv spec ⟨G₂, D₂⟩ →
      Proves spec ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    Proves spec ⟨Γ + nfEraseAll (.imp χ₁ χ₂) Γ₀, nfEraseAll (.imp χ₁ χ₂) Δ₀ + Δ₂⟩ := by
  change max (degreeFormula χ₁) (degreeFormula χ₂) + 1 ≤ deg at hdeg
  have hw' : max (openTfoWeightFormula χ₁) (openTfoWeightFormula χ₂) ≤ w := hw
  have hne₁ : χ₁ ≠ .imp χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
  have hne₂ : χ₂ ≠ .imp χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne₂] at ih₁ ih₃
  rw [nfEraseAll_cons_of_ne hne₁] at ih₂
  let G' := Γ + nfEraseAll (.imp χ₁ χ₂) Γ₀
  let D' := nfEraseAll (.imp χ₁ χ₂) Δ₀ + Δ₂
  have ih₁' : TFODeriv spec ⟨χ₁ ::ₘ G', χ₂ ::ₘ D'⟩ :=
    nfCastMix ih₁ (by simp only [G', Multiset.cons_add]) (by simp only [D', Multiset.cons_add])
  have ih₂' : TFODeriv spec ⟨G', χ₁ ::ₘ D'⟩ :=
    nfCastMix ih₂ rfl (by simp only [D', Multiset.cons_add])
  have ih₃' : TFODeriv spec ⟨χ₂ ::ₘ G', D'⟩ :=
    nfCastMix ih₃ (by simp only [G', Multiset.add_cons]) rfl
  rcases ih_cut χ₁ (le_trans (le_max_left _ _) hw') (by omega) ih₂' ih₁' with ⟨dc₁⟩
  rcases ih_cut χ₂ (le_trans (le_max_right _ _) hw') (by omega) dc₁ ih₃' with ⟨dc₂⟩
  exact ⟨nfMixBinContract G' D'
    (TFODeriv.castAnt (add_assoc _ _ _)
      (TFODeriv.castSuc (by rw [nfEraseAll_add, add_assoc]) dc₂))
    (add_le_add le_rfl (add_le_add
      (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))
      (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _))))
    (add_le_add (le_of_eq_of_le (by rw [nfEraseAll_cons_self]) (nfEraseAll_twice_le χ₁ χ₂ D'))
      (add_le_add (le_of_eq_of_le (nfEraseAll_cons_self _ _) (nfEraseAll_le _ _)) le_rfl))⟩

/-- Shared principal clash reduction for biconditional cuts. -/
theorem nfClashIff {spec : CalcSpec P ar} {w deg : ℕ} {χ₁ χ₂ : TFOFormula P ar}
    (hw : openTfoWeightFormula (.iff χ₁ χ₂) ≤ w) (hdeg : degreeFormula (.iff χ₁ χ₂) ≤ deg)
    {Γ Γ₀ Δ₀ Δ₂ : Multiset (TFOFormula P ar)}
    (ih₁ : TFODeriv spec ⟨χ₁ ::ₘ Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀,
      nfEraseAll (.iff χ₁ χ₂) (χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₂ : TFODeriv spec ⟨χ₂ ::ₘ Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀,
      nfEraseAll (.iff χ₁ χ₂) (χ₁ ::ₘ Δ₀) + Δ₂⟩)
    (ih₃ : TFODeriv spec ⟨Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀,
      nfEraseAll (.iff χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Δ₀) + Δ₂⟩)
    (ih₄ : TFODeriv spec ⟨Γ + nfEraseAll (.iff χ₁ χ₂) (χ₁ ::ₘ χ₂ ::ₘ Γ₀),
      nfEraseAll (.iff χ₁ χ₂) Δ₀ + Δ₂⟩)
    (ih_cut : ∀ ψ, openTfoWeightFormula ψ ≤ w → degreeFormula ψ < deg →
      ∀ {G₁ D₁ G₂ D₂}, TFODeriv spec ⟨G₁, D₁⟩ → TFODeriv spec ⟨G₂, D₂⟩ →
      Proves spec ⟨G₁ + nfEraseAll ψ G₂, nfEraseAll ψ D₁ + D₂⟩) :
    Proves spec ⟨Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀, nfEraseAll (.iff χ₁ χ₂) Δ₀ + Δ₂⟩ := by
  classical
  change max (degreeFormula χ₁) (degreeFormula χ₂) + 1 ≤ deg at hdeg
  have hw' : max (openTfoWeightFormula χ₁) (openTfoWeightFormula χ₂) ≤ w := hw
  have hne₁ : χ₁ ≠ .iff χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₁ < max _ _ + 1; omega)
  have hne₂ : χ₂ ≠ .iff χ₁ χ₂ :=
    nfNeOfDegreeFormulaLt (by change degreeFormula χ₂ < max _ _ + 1; omega)
  rw [nfEraseAll_cons_of_ne hne₂] at ih₁
  rw [nfEraseAll_cons_of_ne hne₁] at ih₂
  rw [nfEraseAll_cons_of_ne hne₁, nfEraseAll_cons_of_ne hne₂] at ih₃ ih₄
  let G := Γ + nfEraseAll (.iff χ₁ χ₂) Γ₀
  let D := nfEraseAll (.iff χ₁ χ₂) Δ₀ + Δ₂
  have ih₁' : TFODeriv spec ⟨χ₁ ::ₘ G, χ₂ ::ₘ D⟩ :=
    nfCastMix ih₁ (by simp only [G, Multiset.cons_add]) (by simp only [D, Multiset.cons_add])
  have ih₂' : TFODeriv spec ⟨χ₂ ::ₘ G, χ₁ ::ₘ D⟩ :=
    nfCastMix ih₂ (by simp only [G, Multiset.cons_add]) (by simp only [D, Multiset.cons_add])
  have ih₃' : TFODeriv spec ⟨G, χ₁ ::ₘ χ₂ ::ₘ D⟩ :=
    nfCastMix ih₃ rfl (by simp only [D, Multiset.cons_add])
  have ih₄' : TFODeriv spec ⟨χ₁ ::ₘ χ₂ ::ₘ G, D⟩ :=
    nfCastMix ih₄ (by simp only [G, Multiset.add_cons]) rfl
  rcases ih_cut χ₁ (le_trans (le_max_left _ _) hw') (by omega) ih₃' ih₁' with ⟨da⟩
  have ha₂ : nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ D) + (χ₂ ::ₘ D) ≤ χ₂ ::ₘ χ₂ ::ₘ (D + D) := by
    rw [nfEraseAll_cons_self]
    exact le_of_le_of_eq (add_le_add (nfEraseAll_le _ _) le_rfl)
      ((Multiset.cons_add _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _)))
  rcases exists_add_of_le (nfEraseAll_self_le_add (M := G) χ₁) with ⟨Ra₁, hRa₁⟩
  rcases exists_add_of_le ha₂ with ⟨Ra₂, hRa₂⟩
  have da' : TFODeriv spec ⟨G + G, χ₂ ::ₘ (D + D)⟩ := by
    refine .contrR χ₂ ?_; rw [hRa₁, hRa₂]
    exact nfCastMix (weakLMultiset Ra₁ (weakRMultiset Ra₂ (nfCastMix da (by ac_rfl) (by ac_rfl))))
      (by ac_rfl) (by ac_rfl)
  rcases ih_cut χ₁ (le_trans (le_max_left _ _) hw') (by omega) ih₂' ih₄' with ⟨db⟩
  have hb₁ : (χ₂ ::ₘ G) + nfEraseAll χ₁ (χ₁ ::ₘ χ₂ ::ₘ G) ≤ χ₂ ::ₘ χ₂ ::ₘ (G + G) := by
    rw [nfEraseAll_cons_self]
    exact le_of_le_of_eq (add_le_add le_rfl (nfEraseAll_le _ _))
      ((Multiset.cons_add _ _ _).trans (congrArg _ (Multiset.add_cons _ _ _)))
  rcases exists_add_of_le hb₁ with ⟨Rb₁, hRb₁⟩
  rcases exists_add_of_le (nfEraseAll_self_le_add' (M := D) χ₁) with ⟨Rb₂, hRb₂⟩
  have db' : TFODeriv spec ⟨χ₂ ::ₘ (G + G), D + D⟩ := by
    refine .contrL χ₂ ?_; rw [hRb₁, hRb₂]
    exact nfCastMix (weakLMultiset Rb₁ (weakRMultiset Rb₂ (nfCastMix db (by ac_rfl) (by ac_rfl))))
      (by ac_rfl) (by ac_rfl)
  rcases ih_cut χ₂ (le_trans (le_max_right _ _) hw') (by omega) da' db' with ⟨dc⟩
  exact ⟨TFODeriv.castAnt (add_zero _) (TFODeriv.castSuc (add_zero _)
    (sContrLMultiset (Γ := 0) G (sContrRMultiset (Δ := 0) D (sContrLMultiset (Γ := 0) (G + G)
      (sContrRMultiset (Δ := 0) (D + D)
        (nfCastMix (nfMixContractStep χ₂ dc) (by ac_rfl) (by ac_rfl)))))))⟩

/-- Shared principal clash reduction for parameter-instantiated quantifier cuts (`∀` and `∃`). -/
theorem nfClashInst {spec : CalcSpec P ar} {w deg : ℕ}
    (x b : ℕ) {ψ : TFOFormula P ar}
    (hw : openTfoWeightFormula ψ ≤ w) (hdeg : degreeFormula ψ < deg)
    {G' D' : Multiset (TFOFormula P ar)}
    (ih₁ : TFODeriv spec ⟨G', instBVarFormula x (.param b) ψ ::ₘ D'⟩)
    (ih₂ : TFODeriv spec ⟨instBVarFormula x (.param b) ψ ::ₘ G', D'⟩)
    (ih_cut : ∀ χ, openTfoWeightFormula χ ≤ w → degreeFormula χ < deg →
      ∀ {G₁ D₁ G₂ D₂}, TFODeriv spec ⟨G₁, D₁⟩ → TFODeriv spec ⟨G₂, D₂⟩ →
      Proves spec ⟨G₁ + nfEraseAll χ G₂, nfEraseAll χ D₁ + D₂⟩) :
    Proves spec ⟨G', D'⟩ := by
  let instb := instBVarFormula x (.param b) ψ
  have hw_inst : openTfoWeightFormula instb ≤ w :=
    le_trans (openTfoWeightFormula_instBVar_le x (locallyClosedTerm_param b) ψ) hw
  have hdeg_inst : degreeFormula instb < deg := by
    dsimp only [instb]; rw [degreeFormula_instBVar_param]; exact hdeg
  rcases ih_cut instb hw_inst hdeg_inst ih₁ ih₂ with ⟨dcut⟩
  exact ⟨nfContractTwoCopies G' D' (nfMixContractStep instb dcut)⟩

/-- Cut-free closure under parameter substitution `substParamSequent`. -/
@[expose]
def CutFreeSubstParam (spec : CalcSpec P ar) : Prop :=
  ∀ b₁ b₂ {s : Sequent P ar}, CutFreeProves spec s → CutFreeProves spec (substParamSequent b₁ b₂ s)

end NFCutStratified
end Papers.arxiv_2412_01414
