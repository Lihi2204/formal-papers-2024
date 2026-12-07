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

public import Papers.arxiv_2412_01414.NFCloseBVars

/-!
# Local-Closure Normalization for `GTNF` Derivations

Proves height-preserving elimination of stray free bound variables inside cut/weakening/`(2LL')`/
`(3LL')` subderivations of `GTNF` and cut-free `GTNF` when the conclusion sequent is locally
closed (`gtnf_normalize_lc`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFGTNFCloseBVars

variable {P : Type u} {ar : P → ℕ}

private theorem closeBVarsFormula_of_lc_tfo {N x : ℕ} {φ : TFOFormula P ar}
    (htφ : LocallyClosedTerm (.tfo x φ)) :
    closeBVarsFormula N {x} φ = φ := by
  apply closeBVarsFormula_eq_self
  intro w hw
  by_contra hwx
  have hmem : w ∈ (freeBVarsFormula φ).erase x := by
    refine Finset.mem_erase.mpr ⟨?_, hw⟩
    simpa [Finset.mem_singleton] using hwx
  rw [← freeBVarsTerm, htφ] at hmem
  exact Finset.notMem_empty w hmem

private structure IsGTNFSpec (memPred : P) (hmem : ar memPred = 2)
    (spec : CalcSpec P ar) : Prop where
  pureQuant : spec.pureQuant = true
  freeLogic : spec.freeLogic = false
  strictPred : spec.strictPred = false
  hasRef : spec.hasRef = true
  hasRefPrime : spec.hasRefPrime = false
  hasRefN : spec.hasRefN = false
  has2LL : spec.has2LL = false
  has2LLRestricted : spec.has2LLRestricted = false
  has1LL : spec.has1LL = false
  hasExt : spec.hasExt = false
  hasAV : spec.hasAV = false
  hasExtAV : spec.hasExtAV = false
  hasWitnessParam : spec.hasWitnessParam = false
  freeTennantRel : spec.freeTennantRel = none
  classicalTennantRel : spec.classicalTennantRel = none
  nfSetData : spec.nfSetData = some ⟨memPred, hmem⟩
  isStratified : spec.isStratified = Set.ofPred (IsStratified memPred hmem)
  hasQuineEq : spec.hasQuineEq = false
  hasNFAbs : spec.hasNFAbs = false
  has3LL : spec.has3LL = false
  hasNFTennant : spec.hasNFTennant = true
  has2LLPrime : spec.has2LLPrime = true
  has3LLPrime : spec.has3LLPrime = true
  has2LLDoublePrime : spec.has2LLDoublePrime = false
  hasTr : spec.hasTr = false
  hasE : spec.hasE = false
  has3LLPrimeRestricted : spec.has3LLPrimeRestricted = false
  extraAxioms : spec.extraAxioms = ∅

private theorem isGTNFSpec_gtnf (memPred : P) (hmem : ar memPred = 2) (hc : Bool) :
    IsGTNFSpec memPred hmem { GTNF memPred hmem with allowCut := hc } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private noncomputable def closeBVarsDerivGTNF {memPred : P} {hmem : ar memPred = 2}
    {spec : CalcSpec P ar} (hspec : IsGTNFSpec memPred hmem spec) (N : ℕ) :
    {s : Sequent P ar} →
    (d : TFODeriv spec s) →
    derivParamBound d ≤ N →
    { d' : TFODeriv spec (closeBVarsSequent N s) //
      d'.height ≤ d.height ∧ AllLocallyClosedDeriv d' }
  | _, .ax φ Γ Δ, _ =>
    let d₀ : TFODeriv spec ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
        closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      .ax (closeBVarsFormula N ∅ φ) (closeBVarsMultiset N Γ) (closeBVarsMultiset N Δ)
    have hseq : ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
        closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨φ ::ₘ Γ, φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB d₀ hseq,
      by rw [height_castSeqCB]; exact le_rfl,
      allLocallyClosedDeriv_castSeqCB d₀ hseq ⟨locallyClosedSequent_of_closeBVars hseq, trivial⟩⟩
  | _, .extraAx hs, _ =>
    False.elim (by rw [hspec.extraAxioms] at hs; exact hs)
  | _, .cut hcut (φ := φ) (Γ := Γ) (Δ := Δ) (Γ' := Γ') (Δ' := Δ') d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ', closeBVarsMultiset N Δ'⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ + closeBVarsMultiset N Γ',
        closeBVarsMultiset N Δ + closeBVarsMultiset N Δ'⟩ =
        closeBVarsSequent N ⟨Γ + Γ', Δ + Δ'⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_add]
    ⟨castSeqCB (.cut hcut d₁' d₂') hseq,
      by
        rw [height_castSeqCB]
        change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]
        exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .weakL φ (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec ⟨closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 rfl
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
        closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨φ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB (.weakL (closeBVarsFormula N ∅ φ) d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .weakR φ (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec ⟨closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 rfl
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB (.weakR (closeBVarsFormula N ∅ φ) d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .contrL φ (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨φ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB (.contrL (closeBVarsFormula N ∅ φ) d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .contrR φ (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons]
    ⟨castSeqCB (.contrR (closeBVarsFormula N ∅ φ) d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .negL (φ := φ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).neg ::ₘ closeBVarsMultiset N Γ,
        closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.neg φ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.negL d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .negR (φ := φ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).neg ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .neg φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.negR d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .andL (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).and (closeBVarsFormula N ∅ ψ) ::ₘ
        closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.and φ ψ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.andL d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .andR (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).and (closeBVarsFormula N ∅ ψ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .and φ ψ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.andR d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .orL (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).or (closeBVarsFormula N ∅ ψ) ::ₘ
        closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.or φ ψ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.orL d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .orR (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).or (closeBVarsFormula N ∅ ψ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .or φ ψ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.orR d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .impL (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ, closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).imp (closeBVarsFormula N ∅ ψ) ::ₘ
        closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.imp φ ψ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.impL d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .impR (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).imp (closeBVarsFormula N ∅ ψ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .imp φ ψ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.impR d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .iffL (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨(closeBVarsFormula N ∅ φ).iff (closeBVarsFormula N ∅ ψ) ::ₘ
        closeBVarsMultiset N Γ, closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.iff φ ψ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.iffL d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .iffR (φ := φ) (ψ := ψ) (Γ := Γ) (Δ := Δ) d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let d₁' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    let d₂' : TFODeriv spec
        ⟨closeBVarsFormula N ∅ ψ ::ₘ closeBVarsMultiset N Γ,
          closeBVarsFormula N ∅ φ ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        (closeBVarsFormula N ∅ φ).iff (closeBVarsFormula N ∅ ψ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .iff φ ψ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]
    ⟨castSeqCB (.iffR d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .allL hclass x t ht hpure (φ := φ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨instBVarFormula x t (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ,
          closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x ht φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨TFOFormula.all x (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ,
        closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨.all x φ ::ₘ Γ, Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]; rfl
    ⟨castSeqCB (.allL hclass x t ht hpure d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .allR hclass x a (φ := φ) (Γ := Γ₀) (Δ := Δ₀) hfresh d, hN =>
    let r := closeBVarsDerivGTNF hspec N d
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have ha_lt : a < N :=
      Nat.lt_of_succ_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hfresh' : a ∉ paramsMultiset (closeBVarsMultiset N Γ₀) ∪
        paramsMultiset (closeBVarsMultiset N Δ₀) ∪
        paramsFormula (closeBVarsFormula N {x} φ) := by
      simp only [Finset.mem_union, not_or] at hfresh ⊢
      exact ⟨⟨not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.1,
        not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.2⟩,
        not_mem_paramsFormula_closeBVars ha_lt hfresh.2⟩
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀,
          instBVarFormula x (.param a) (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x (locallyClosedTerm_param a) φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ₀,
        TFOFormula.all x (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨Γ₀, .all x φ ::ₘ Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]; rfl
    ⟨castSeqCB (.allR hclass x a hfresh' d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .exL hclass x a (φ := φ) (Γ := Γ₀) (Δ := Δ₀) hfresh d, hN =>
    let r := closeBVarsDerivGTNF hspec N d
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have ha_lt : a < N :=
      Nat.lt_of_succ_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hfresh' : a ∉ paramsMultiset (closeBVarsMultiset N Γ₀) ∪
        paramsMultiset (closeBVarsMultiset N Δ₀) ∪
        paramsFormula (closeBVarsFormula N {x} φ) := by
      simp only [Finset.mem_union, not_or] at hfresh ⊢
      exact ⟨⟨not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.1,
        not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.2⟩,
        not_mem_paramsFormula_closeBVars ha_lt hfresh.2⟩
    let d' : TFODeriv spec
        ⟨instBVarFormula x (.param a) (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ₀,
          closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x (locallyClosedTerm_param a) φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨TFOFormula.ex x (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Γ₀,
        closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨.ex x φ ::ₘ Γ₀, Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]; rfl
    ⟨castSeqCB (.exL hclass x a hfresh' d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .exR hclass x t ht hpure (φ := φ) (Γ := Γ) (Δ := Δ) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    let d' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ,
          instBVarFormula x t (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ⟩ :=
      castSeqCB r.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons,
          closeBVarsFormula_instBVarFormula_lc N ∅ x ht φ]
        rfl)
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ,
        TFOFormula.ex x (closeBVarsFormula N {x} φ) ::ₘ closeBVarsMultiset N Δ⟩ =
        closeBVarsSequent N ⟨Γ, .ex x φ ::ₘ Δ⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula]; rfl
    ⟨castSeqCB (.exR hclass x t ht hpure d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .ref href t ht (Γ := Γ₀) (Δ := Δ₀) d, hN =>
    let r := closeBVarsDerivGTNF hspec N d (le_trans (le_max_right _ _) hN)
    have heq_cb : closeBVarsFormula N ∅ (.eq t t) = .eq t t := by
      simp [closeBVarsFormula, closeBVarsTerm_eq_self_of_lc N ∅ ht]
    let d' : TFODeriv spec
        ⟨.eq t t ::ₘ closeBVarsMultiset N Γ₀, closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, heq_cb])
    have hdh : d'.height = r.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ₀, closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨Γ₀, Δ₀⟩ := rfl
    ⟨castSeqCB (.ref href t ht d') hseq,
      by
        rw [height_castSeqCB]; change d'.height + 1 ≤ d.height + 1
        rw [hdh]; exact Nat.add_le_add_right r.2.1 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq, allLocallyClosedDeriv_castSeqCB _ _ r.2.2⟩⟩
  | _, .nfTennantR (memPred := memPred') (hmem := hmem') hnf htn x a t ht (φ := φ) htφ hstrat
      (Γ := Γ₀) (Δ := Δ₀) hfresh d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have ha_in_d₁ : a ∈ paramsSequent (derivSequent d₁) := by
      refine Finset.mem_union.mpr (Or.inr (mem_paramsMultiset_iff.mpr ?_))
      refine ⟨.pred memPred' fun i ↦ if i.val = 0 then .param a else t,
        Multiset.mem_cons_self _ _, ?_⟩
      simp only [paramsFormula, mem_finUnion_iff]
      exact ⟨Fin.cast hmem'.symm 0, by simp [paramsTerm]⟩
    have ha_lt : a < N := Nat.lt_of_lt_of_le (lt_maxParamFinset ha_in_d₁)
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN)
    have hfresh' : a ∉ paramsMultiset (closeBVarsMultiset N Γ₀) ∪
        paramsMultiset (closeBVarsMultiset N Δ₀) ∪ paramsFormula φ ∪ paramsTerm t := by
      simp only [Finset.mem_union, not_or] at hfresh ⊢
      exact ⟨⟨⟨not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.1.1,
        not_mem_paramsMultiset_closeBVars ha_lt hfresh.1.1.2⟩, hfresh.1.2⟩, hfresh.2⟩
    have hφ_cb : closeBVarsFormula N {x} φ = φ := closeBVarsFormula_of_lc_tfo htφ
    have hinst_cb (b : ℕ) :
        closeBVarsFormula N ∅ (instBVarFormula x (.param b) φ) =
          instBVarFormula x (.param b) φ := by
      rw [closeBVarsFormula_instBVarFormula_lc N ∅ x (locallyClosedTerm_param b) φ]
      exact congrArg (instBVarFormula x (.param b)) hφ_cb
    have hmem_cb (b : ℕ) :
        closeBVarsFormula N ∅ (.pred memPred' fun i ↦ if i.val = 0 then .param b else t) =
          (.pred memPred' fun i ↦ if i.val = 0 then .param b else t) := by
      simp only [closeBVarsFormula]
      congr 1; funext i; split_ifs
      · rfl
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht
    let d₁' : TFODeriv spec
        ⟨instBVarFormula x (.param a) φ ::ₘ closeBVarsMultiset N Γ₀,
          (.pred memPred' fun i ↦ if i.val = 0 then .param a else t) ::ₘ
            closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₁.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hinst_cb a, hmem_cb a])
    let d₂' : TFODeriv spec
        ⟨(.pred memPred' fun i ↦ if i.val = 0 then .param a else t) ::ₘ closeBVarsMultiset N Γ₀,
          instBVarFormula x (.param a) φ ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₂.1 (by
        simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hinst_cb a, hmem_cb a])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ₀, .eq t (.tfo x φ) ::ₘ closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨Γ₀, .eq t (.tfo x φ) ::ₘ Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula,
        closeBVarsTerm_eq_self_of_lc N ∅ ht, closeBVarsTerm_eq_self_of_lc N ∅ htφ]
    ⟨castSeqCB (.nfTennantR hnf htn x a t ht htφ hstrat hfresh' d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .nfTennantL1 (memPred := memPred') (hmem := hmem') hnf htn x b t ht (φ := φ) htφ hstrat
      (Γ := Γ₀) (Δ := Δ₀) d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have hφ_cb : closeBVarsFormula N {x} φ = φ := closeBVarsFormula_of_lc_tfo htφ
    have hinst_cb :
        closeBVarsFormula N ∅ (instBVarFormula x (.param b) φ) =
          instBVarFormula x (.param b) φ := by
      rw [closeBVarsFormula_instBVarFormula_lc N ∅ x (locallyClosedTerm_param b) φ]
      exact congrArg (instBVarFormula x (.param b)) hφ_cb
    have hmem_cb :
        closeBVarsFormula N ∅ (.pred memPred' fun i ↦ if i.val = 0 then .param b else t) =
          (.pred memPred' fun i ↦ if i.val = 0 then .param b else t) := by
      simp only [closeBVarsFormula]
      congr 1; funext i; split_ifs
      · rfl
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀,
          instBVarFormula x (.param b) φ ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hinst_cb])
    let d₂' : TFODeriv spec
        ⟨(.pred memPred' fun i ↦ if i.val = 0 then .param b else t) ::ₘ closeBVarsMultiset N Γ₀,
          closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hmem_cb])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨.eq t (.tfo x φ) ::ₘ closeBVarsMultiset N Γ₀, closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨.eq t (.tfo x φ) ::ₘ Γ₀, Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula,
        closeBVarsTerm_eq_self_of_lc N ∅ ht, closeBVarsTerm_eq_self_of_lc N ∅ htφ]
    ⟨castSeqCB (.nfTennantL1 hnf htn x b t ht htφ hstrat d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .nfTennantL2 (memPred := memPred') (hmem := hmem') hnf htn x b t ht (φ := φ) htφ hstrat
      (Γ := Γ₀) (Δ := Δ₀) d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have hφ_cb : closeBVarsFormula N {x} φ = φ := closeBVarsFormula_of_lc_tfo htφ
    have hinst_cb :
        closeBVarsFormula N ∅ (instBVarFormula x (.param b) φ) =
          instBVarFormula x (.param b) φ := by
      rw [closeBVarsFormula_instBVarFormula_lc N ∅ x (locallyClosedTerm_param b) φ]
      exact congrArg (instBVarFormula x (.param b)) hφ_cb
    have hmem_cb :
        closeBVarsFormula N ∅ (.pred memPred' fun i ↦ if i.val = 0 then .param b else t) =
          (.pred memPred' fun i ↦ if i.val = 0 then .param b else t) := by
      simp only [closeBVarsFormula]
      congr 1; funext i; split_ifs
      · rfl
      · exact closeBVarsTerm_eq_self_of_lc N ∅ ht
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀,
          (.pred memPred' fun i ↦ if i.val = 0 then .param b else t) ::ₘ
            closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hmem_cb])
    let d₂' : TFODeriv spec
        ⟨instBVarFormula x (.param b) φ ::ₘ closeBVarsMultiset N Γ₀,
          closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hinst_cb])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨.eq t (.tfo x φ) ::ₘ closeBVarsMultiset N Γ₀, closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨.eq t (.tfo x φ) ::ₘ Γ₀, Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, closeBVarsFormula,
        closeBVarsTerm_eq_self_of_lc N ∅ ht, closeBVarsTerm_eq_self_of_lc N ∅ htφ]
    ⟨castSeqCB (.nfTennantL2 hnf htn x b t ht htφ hstrat d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .twoLLPrime (memPred := memPred') (hmem := hmem') hnf h2 x t t' ht ht' args
      (Γ := Γ₀) (Δ := Δ₀) d₁ d₂, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    let args' : Fin (ar memPred') → TFOTerm P ar := fun i ↦ closeBVarsTerm N {x} (args i)
    have heq_cb : closeBVarsFormula N ∅ (.eq t t') = .eq t t' := by
      simp [closeBVarsFormula, closeBVarsTerm_eq_self_of_lc N ∅ ht,
        closeBVarsTerm_eq_self_of_lc N ∅ ht']
    have hpred_cb (u : TFOTerm P ar) (hu : LocallyClosedTerm u) :
        closeBVarsFormula N ∅ (instBVarFormula x u (.pred memPred' args)) =
          instBVarFormula x u (.pred memPred' args') := by
      rw [closeBVarsFormula_instBVarFormula_lc N ∅ x hu (.pred memPred' args)]
      rfl
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀, .eq t t' ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₁.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, heq_cb])
    let d₂' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀,
          instBVarFormula x t (.pred memPred' args') ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₂.1 (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hpred_cb t ht])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have hseq : ⟨closeBVarsMultiset N Γ₀,
        instBVarFormula x t' (.pred memPred' args') ::ₘ closeBVarsMultiset N Δ₀⟩ =
        closeBVarsSequent N ⟨Γ₀, instBVarFormula x t' (.pred memPred' args) ::ₘ Δ₀⟩ := by
      simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, hpred_cb t' ht']
    ⟨castSeqCB (.twoLLPrime hnf h2 x t t' ht ht' args' d₁' d₂') hseq,
      by
        rw [height_castSeqCB]; change max d₁'.height d₂'.height + 1 ≤ max d₁.height d₂.height + 1
        rw [h₁h, h₂h]; exact Nat.add_le_add_right (max_le_max r₁.2.1 r₂.2.1) 1,
      allLocallyClosedDeriv_castSeqCB _ hseq
        ⟨locallyClosedSequent_of_closeBVars hseq,
          And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)⟩⟩
  | _, .threeLLPrime h3 t t' t'' ht ht' ht'' (Γ := Γ₀) (Δ := Δ₀) d₁ d₂ d₃, hN =>
    let r₁ := closeBVarsDerivGTNF hspec N d₁
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    let r₂ := closeBVarsDerivGTNF hspec N d₂
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    let r₃ := closeBVarsDerivGTNF hspec N d₃
      (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    have heq_cb (u v : TFOTerm P ar) (hu : LocallyClosedTerm u) (hv : LocallyClosedTerm v) :
        closeBVarsFormula N ∅ (.eq u v) = .eq u v := by
      simp [closeBVarsFormula, closeBVarsTerm_eq_self_of_lc N ∅ hu,
        closeBVarsTerm_eq_self_of_lc N ∅ hv]
    let d₁' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀, .eq t t' ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₁.1
        (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, heq_cb t t' ht ht'])
    let d₂' : TFODeriv spec
        ⟨closeBVarsMultiset N Γ₀, .eq t t'' ::ₘ closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₂.1
        (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, heq_cb t t'' ht ht''])
    let d₃' : TFODeriv spec
        ⟨.eq t' t'' ::ₘ closeBVarsMultiset N Γ₀, closeBVarsMultiset N Δ₀⟩ :=
      castSeqCB r₃.1
        (by simp only [closeBVarsSequent_mk, closeBVarsMultiset_cons, heq_cb t' t'' ht' ht''])
    have h₁h : d₁'.height = r₁.1.height := height_castSeqCB _ _
    have h₂h : d₂'.height = r₂.1.height := height_castSeqCB _ _
    have h₃h : d₃'.height = r₃.1.height := height_castSeqCB _ _
    ⟨.threeLLPrime h3 t t' t'' ht ht' ht'' d₁' d₂' d₃',
      by
        change max d₁'.height (max d₂'.height d₃'.height) + 1 ≤
          max d₁.height (max d₂.height d₃.height) + 1
        rw [h₁h, h₂h, h₃h]
        exact Nat.add_le_add_right (max_le_max r₁.2.1 (max_le_max r₂.2.1 r₃.2.1)) 1,
      ⟨locallyClosedSequent_of_closeBVars rfl,
        And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₁.2.2)
          (And.intro (allLocallyClosedDeriv_castSeqCB _ _ r₂.2.2)
            (allLocallyClosedDeriv_castSeqCB _ _ r₃.2.2))⟩⟩
  | _, .allLF h .., _ | _, .allRF h .., _ | _, .exLF h .., _ | _, .exRF h .., _ =>
    False.elim (by rw [hspec.freeLogic] at h; cases h)
  | _, .strict h .., _ => False.elim (by rw [hspec.strictPred] at h; cases h)
  | _, .refPrime h .., _ => False.elim (by rw [hspec.hasRefPrime] at h; cases h)
  | _, .refN h .., _ => False.elim (by rw [hspec.hasRefN] at h; cases h)
  | _, .twoLL h .., _ => False.elim (by rw [hspec.has2LL] at h; cases h)
  | _, .twoLLRestricted h .., _ => False.elim (by rw [hspec.has2LLRestricted] at h; cases h)
  | _, .oneLL h .., _ => False.elim (by rw [hspec.has1LL] at h; cases h)
  | _, .ext h .., _ => False.elim (by rw [hspec.hasExt] at h; cases h)
  | _, .av h .., _ => False.elim (by rw [hspec.hasAV] at h; cases h)
  | _, .extAV h .., _ => False.elim (by rw [hspec.hasExtAV] at h; cases h)
  | _, .witnessParam h .., _ => False.elim (by rw [hspec.hasWitnessParam] at h; cases h)
  | _, .quineEqR _ h .., _ | _, .quineEqL _ h .., _ =>
    False.elim (by rw [hspec.hasQuineEq] at h; cases h)
  | _, .nfAbsL _ h .., _ | _, .nfAbsR _ h .., _ =>
    False.elim (by rw [hspec.hasNFAbs] at h; cases h)
  | _, .threeLL _ h .., _ => False.elim (by rw [hspec.has3LL] at h; cases h)
  | _, .twoLLDoublePrime _ h .., _ => False.elim (by rw [hspec.has2LLDoublePrime] at h; cases h)
  | _, .trRule h .., _ => False.elim (by rw [hspec.hasTr] at h; cases h)
  | _, .eRule h .., _ => False.elim (by rw [hspec.hasE] at h; cases h)
  | _, .threeLLPrimeRestricted h .., _ =>
    False.elim (by rw [hspec.has3LLPrimeRestricted] at h; cases h)
  | _, .tennantFreeR h .., _ | _, .tennantFreeE1 h .., _ | _, .tennantFreeE2 h .., _
  | _, .tennantFreeE3 h .., _ | _, .tennantFreeL1 h .., _ | _, .tennantFreeL2 h .., _
  | _, .tennantFreeL3 h .., _ => False.elim (by rw [hspec.freeTennantRel] at h; cases h)
  | _, .tennantClassR h .., _ | _, .tennantClassL1 h .., _ | _, .tennantClassL2 h .., _ =>
    False.elim (by rw [hspec.classicalTennantRel] at h; cases h)

/-- Normalizes any `GTNF` or cut-free `GTNF` derivation of a locally closed sequent so that every
sequent throughout the derivation tree is locally closed, without increasing derivation height. -/
theorem gtnf_normalize_lc {memPred : P} {hmem : ar memPred = 2} {hc : Bool}
    {s : Sequent P ar} (d : TFODeriv { GTNF memPred hmem with allowCut := hc } s)
    (hs : LocallyClosedSequent s) :
    ∃ d' : TFODeriv { GTNF memPred hmem with allowCut := hc } s,
      d'.height ≤ d.height ∧ AllLocallyClosedDeriv d' := by
  let N := derivParamBound d
  rcases closeBVarsDerivGTNF (isGTNFSpec_gtnf memPred hmem hc) N d le_rfl with ⟨d', hh, hlc⟩
  exact ⟨castSeqCB d' (closeBVarsSequent_eq_self (N := N) hs),
    by rw [height_castSeqCB]; exact hh,
    allLocallyClosedDeriv_castSeqCB d' (closeBVarsSequent_eq_self (N := N) hs) hlc⟩

end NFGTNFCloseBVars
end Papers.arxiv_2412_01414
