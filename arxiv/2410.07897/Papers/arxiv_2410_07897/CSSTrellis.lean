module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import Papers.arxiv_2410_07897.Trellis
public import Papers.arxiv_2410_07897.ChannelDecoding
public import Papers.arxiv_2410_07897.BCJRWolf
public import Papers.arxiv_2410_07897.ShannonProduct
public import Papers.arxiv_2410_07897.MultiGoalTrellis
public import Papers.arxiv_2410_07897.ExtendedJointGenerator
public import Papers.arxiv_2410_07897.MultiGoalShannon
public import Papers.arxiv_2410_07897.DegenerateTrellis
public import Papers.arxiv_2410_07897.CSSCodes

import Mathlib.Tactic

/-!
# CSS Minimal Multi-Goal Trellises, Separate DML Decoding, and Table 1 Examples

Formalizes Section 6.2, Figure `fig:CSS`, Table 1 (`[[4, 2, 2]]` and `[[7, 1, 3]]`), and
Examples 4–5 of Stylianou, Sidorenko, Deppe, and Boche (`arXiv:2410.07897v1`):
- Normalizer product factorization `N = N_X × N_Z` and Shannon product presentation
  (`cssStabilizerCode_N_group_eq_codeProd`, `shannonProd_css_presentsCode`,
  `shannonProd_css_code_eq_of_presentsJointCode`).
- CSS coset joint codes `(N_X, S_X)` and `(N_Z, S_Z)` and their four §5 minimal multi-goal
  trellises, plus separate forward sum-product DML optimality
  (`css_trellis_dml_independent_optimality`).
- Steane `[[7, 1, 3]]` trellis profile (`|V| = 33`, `|E| = 42`, `2|E| - |V| = 51`) and syndrome
  identities (Examples 4–5), and `[[4, 2, 2]]` CSS trellis profile (`|V| = 19`, `|E| = 22`,
  `2|E| - |V| = 25`, Table 1).
-/

public section
namespace Papers.arxiv_2410_07897
open Function QuantumInformation TauCeti
universe u u' v

/-! ## 1. CSS Coset Joint Codes `(N_X, S_X)` and `(N_Z, S_Z)` -/

private noncomputable def subgroupQuotientEquivPow2 {n k : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hcard : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ k) :
    Fin (2 ^ k) ≃ (↥H ⧸ H'.subgroupOf H) :=
  let _ := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by rw [hcard]; positivity))
  (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard])).symm

section CSSJointCodes
variable {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (hdual : C₂.euclideanDual ≤ C₁)

/-- Quotient bijection `Fin (2 ^ cssDim C₁ C₂) ≃ (N_X / S_X)` for CSS codes (`C₂⊥ ≤ C₁`). -/
noncomputable def cssXQuotientEquiv : Fin (2 ^ cssDim C₁ C₂) ≃
    (↥(cssNormalizerX C₂) ⧸ (cssStabilizerX C₁).subgroupOf (cssNormalizerX C₂)) :=
  subgroupQuotientEquivPow2 (natCard_quotient_cssNormalizerX_stabilizerX hdual)
/-- Quotient bijection `Fin (2 ^ cssDim C₁ C₂) ≃ (N_Z / S_Z)` for CSS codes (`C₂⊥ ≤ C₁`). -/
noncomputable def cssZQuotientEquiv : Fin (2 ^ cssDim C₁ C₂) ≃
    (↥(cssNormalizerZ C₁) ⧸ (cssStabilizerZ C₂).subgroupOf (cssNormalizerZ C₁)) :=
  subgroupQuotientEquivPow2 (natCard_quotient_cssNormalizerZ_stabilizerZ hdual)
/-- Canonical coset representative `ℓ_{X, i} ∈ cssNormalizerX C₂` for `(N_X, S_X)`. -/
noncomputable def cssXRep (i : Fin (2 ^ cssDim C₁ C₂)) : Fin n → Pauli1 :=
  (Quotient.out (cssXQuotientEquiv C₁ C₂ hdual i)).1
/-- Canonical coset representative `ℓ_{Z, i} ∈ cssNormalizerZ C₁` for `(N_Z, S_Z)`. -/
noncomputable def cssZRep (i : Fin (2 ^ cssDim C₁ C₂)) : Fin n → Pauli1 :=
  (Quotient.out (cssZQuotientEquiv C₁ C₂ hdual i)).1
/-- The `2 ^ k`-joint-code `(N_X, S_X)` of pure-$X$ cosets of `S_X` inside `N_X`. -/
noncomputable def cssJointCodeX : JointCode n (fun _ ↦ Pauli1) (2 ^ cssDim C₁ C₂) :=
  subgroupJointCode (cssStabilizerX_le_cssNormalizerX hdual) (cssXQuotientEquiv C₁ C₂ hdual)
/-- The `2 ^ k`-joint-code `(N_Z, S_Z)` of pure-$Z$ cosets of `S_Z` inside `N_Z`. -/
noncomputable def cssJointCodeZ : JointCode n (fun _ ↦ Pauli1) (2 ^ cssDim C₁ C₂) :=
  subgroupJointCode (cssStabilizerZ_le_cssNormalizerZ hdual) (cssZQuotientEquiv C₁ C₂ hdual)

theorem cssXRep_def (i : Fin (2 ^ cssDim C₁ C₂)) :
    cssXRep C₁ C₂ hdual i = (Quotient.out (cssXQuotientEquiv C₁ C₂ hdual i)).1 := by rw [cssXRep]
theorem cssZRep_def (i : Fin (2 ^ cssDim C₁ C₂)) :
    cssZRep C₁ C₂ hdual i = (Quotient.out (cssZQuotientEquiv C₁ C₂ hdual i)).1 := by rw [cssZRep]
theorem cssXRep_mem_normalizerX (i : Fin (2 ^ cssDim C₁ C₂)) :
    cssXRep C₁ C₂ hdual i ∈ cssNormalizerX C₂ :=
  (Quotient.out (cssXQuotientEquiv C₁ C₂ hdual i)).2
theorem cssZRep_mem_normalizerZ (i : Fin (2 ^ cssDim C₁ C₂)) :
    cssZRep C₁ C₂ hdual i ∈ cssNormalizerZ C₁ :=
  (Quotient.out (cssZQuotientEquiv C₁ C₂ hdual i)).2
theorem cssXRep_isPureX (i : Fin (2 ^ cssDim C₁ C₂)) : IsPureX (cssXRep C₁ C₂ hdual i) :=
  (mem_cssNormalizerX_iff.mp (cssXRep_mem_normalizerX C₁ C₂ hdual i)).elim fun _ h ↦
    h.2 ▸ cssXVec_isPureX _
theorem cssZRep_isPureZ (i : Fin (2 ^ cssDim C₁ C₂)) : IsPureZ (cssZRep C₁ C₂ hdual i) :=
  (mem_cssNormalizerZ_iff.mp (cssZRep_mem_normalizerZ C₁ C₂ hdual i)).elim fun _ h ↦
    h.2 ▸ cssZVec_isPureZ _
theorem cssJointCodeX_def : cssJointCodeX C₁ C₂ hdual =
    subgroupJointCode (cssStabilizerX_le_cssNormalizerX hdual) (cssXQuotientEquiv C₁ C₂ hdual) :=
  by rw [cssJointCodeX]
theorem cssJointCodeZ_def : cssJointCodeZ C₁ C₂ hdual =
    subgroupJointCode (cssStabilizerZ_le_cssNormalizerZ hdual) (cssZQuotientEquiv C₁ C₂ hdual) :=
  by rw [cssJointCodeZ]

@[simp] theorem mem_cssJointCodeX_iff {i : Fin (2 ^ cssDim C₁ C₂)} {w : Fin n → Pauli1} :
    w ∈ cssJointCodeX C₁ C₂ hdual i ↔
      ∃ h ∈ cssStabilizerX C₁, w = cssXRep C₁ C₂ hdual i * h := by
  rw [cssJointCodeX_def, mem_subgroupJointCode_iff, cssXRep_def]
@[simp] theorem mem_cssJointCodeZ_iff {i : Fin (2 ^ cssDim C₁ C₂)} {w : Fin n → Pauli1} :
    w ∈ cssJointCodeZ C₁ C₂ hdual i ↔
      ∃ h ∈ cssStabilizerZ C₂, w = cssZRep C₁ C₂ hdual i * h := by
  rw [cssJointCodeZ_def, mem_subgroupJointCode_iff, cssZRep_def]

theorem cssJointCodeX_eq_cosetMul (i : Fin (2 ^ cssDim C₁ C₂)) : cssJointCodeX C₁ C₂ hdual i =
    cosetMul (cssXRep C₁ C₂ hdual i) (cssStabilizerX C₁ : Set (Fin n → Pauli1)) := by
  rw [cssJointCodeX_def, cssXRep_def, subgroupJointCode_eq_cosetMul]
theorem cssJointCodeZ_eq_cosetMul (i : Fin (2 ^ cssDim C₁ C₂)) : cssJointCodeZ C₁ C₂ hdual i =
    cosetMul (cssZRep C₁ C₂ hdual i) (cssStabilizerZ C₂ : Set (Fin n → Pauli1)) := by
  rw [cssJointCodeZ_def, cssZRep_def, subgroupJointCode_eq_cosetMul]
theorem cssJointCodeX_nonempty (i : Fin (2 ^ cssDim C₁ C₂)) :
    (cssJointCodeX C₁ C₂ hdual i).Nonempty :=
  cssJointCodeX_def C₁ C₂ hdual ▸ subgroupJointCode_nonempty _ _ i
theorem cssJointCodeZ_nonempty (i : Fin (2 ^ cssDim C₁ C₂)) :
    (cssJointCodeZ C₁ C₂ hdual i).Nonempty :=
  cssJointCodeZ_def C₁ C₂ hdual ▸ subgroupJointCode_nonempty _ _ i
theorem cssJointCodeX_disjoint : Pairwise (Disjoint on cssJointCodeX C₁ C₂ hdual) :=
  cssJointCodeX_def C₁ C₂ hdual ▸ subgroupJointCode_disjoint _ _
theorem cssJointCodeZ_disjoint : Pairwise (Disjoint on cssJointCodeZ C₁ C₂ hdual) :=
  cssJointCodeZ_def C₁ C₂ hdual ▸ subgroupJointCode_disjoint _ _
theorem cssJointCodeX_union :
    (cssJointCodeX C₁ C₂ hdual).union = (cssNormalizerX C₂ : Set (Fin n → Pauli1)) :=
  cssJointCodeX_def C₁ C₂ hdual ▸ subgroupJointCode_union _ _
theorem cssJointCodeZ_union :
    (cssJointCodeZ C₁ C₂ hdual).union = (cssNormalizerZ C₁ : Set (Fin n → Pauli1)) :=
  cssJointCodeZ_def C₁ C₂ hdual ▸ subgroupJointCode_union _ _
theorem isRectangularJointCode_cssJointCodeX : IsRectangularJointCode (cssJointCodeX C₁ C₂ hdual) :=
  cssJointCodeX_def C₁ C₂ hdual ▸ isRectangularJointCode_subgroupJointCode _ _
theorem isRectangularJointCode_cssJointCodeZ : IsRectangularJointCode (cssJointCodeZ C₁ C₂ hdual) :=
  cssJointCodeZ_def C₁ C₂ hdual ▸ isRectangularJointCode_subgroupJointCode _ _

end CSSJointCodes

/-! ## 2. Four Minimal Multi-Goal Trellis Constructions for `(N_X, S_X)` and `(N_Z, S_Z)` -/

/-- Universal isomorphism-uniqueness and vertex-, edge-, and cyclic-rank optimality of a minimal
multi-goal trellis `T` presenting `C` across vertex universes `u₂`. -/
@[expose] def IsMinimalJointOptimality.{u₁, u₂, w} {n m : ℕ} {A : Fin n → Type w}
    (T : Trellis.{u₁, w} n A) (C : JointCode n A m) : Prop :=
  (∀ T' : Trellis.{u₂, w} n A, T'.IsMinimalJoint C → Nonempty (TrellisIso T T')) ∧
    ∀ T' : Trellis.{u₂, w} n A, T'.PresentsJointCode C →
      (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
      (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
      (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff)

section CSSMinimalTrellises
variable {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (hdual : C₂.euclideanDual ≤ C₁)

/-- Canonical minimal multi-goal trellis `jointCanonicalTrellis (cssJointCodeX C₁ C₂ hdual)`. -/
theorem jointCanonicalTrellis_cssX_isMinimal :
    let J := jointCanonicalTrellis (cssJointCodeX C₁ C₂ hdual)
    let C := cssJointCodeX C₁ C₂ hdual
    J.PresentsJointCode C ∧ J.IsReduced ∧ J.IsBiproper ∧ J.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, u', 0} J C :=
  th_joint_trellis (by positivity) (cssJointCodeX_nonempty C₁ C₂ hdual)
    (cssJointCodeX_disjoint C₁ C₂ hdual) (isRectangularJointCode_cssJointCodeX C₁ C₂ hdual)
/-- Canonical minimal multi-goal trellis `jointCanonicalTrellis (cssJointCodeZ C₁ C₂ hdual)`. -/
theorem jointCanonicalTrellis_cssZ_isMinimal :
    let J := jointCanonicalTrellis (cssJointCodeZ C₁ C₂ hdual)
    let C := cssJointCodeZ C₁ C₂ hdual
    J.PresentsJointCode C ∧ J.IsReduced ∧ J.IsBiproper ∧ J.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, u', 0} J C :=
  th_joint_trellis (by positivity) (cssJointCodeZ_nonempty C₁ C₂ hdual)
    (cssJointCodeZ_disjoint C₁ C₂ hdual) (isRectangularJointCode_cssJointCodeZ C₁ C₂ hdual)

private lemma rtof_css_finish {m₂ rL : ℕ} {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (e₂ : Fin m₂ ≃ (↥H ⧸ H'.subgroupOf H)) (G_L : Fin rL → Fin n → Pauli1)
    (hL_mem : ∀ j, G_L j ∈ H) (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ H' → b₁ = b₂)
    (hc : Nat.card (↥H ⧸ H'.subgroupOf H) = 2 ^ rL) {T : Trellis.{0, 0} n (fun _ ↦ Pauli1)}
    {P₁ P₂ : Prop} (hm : T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode
      (subgroupJointCode hsub (logicalGeneratorsEquiv G_L hL_mem hL_indep hc)) ∧ P₁ ∧ P₂) :
    let C := subgroupJointCode hsub e₂
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, u', 0} T C := by
  let e₁ := logicalGeneratorsEquiv G_L hL_mem hL_indep hc
  obtain ⟨h0, g, hg⟩ := hm.2.2.1
  have hP' : T.PresentsJointCode (subgroupJointCode hsub e₂) :=
    ⟨h0, (e₂.trans e₁.symm).trans g, fun i ↦ by
      change (T.subtrellisGoal (g (e₁.symm (e₂ i)))).code = subgroupJointCode hsub e₂ i
      rw [hg]; ext w; simp [e₁, mem_subgroupJointCode_iff]⟩
  exact ⟨hm.1, hm.2.1, hP', isMinimalJoint_bundle.{0, u', 0} hP' hm.1 hm.2.1⟩

/-- Restricted TOF prefix extended generator trellis for `(N_X, S_X)` (`sec:Shan`). -/
theorem prefixExtendGenerator_cssX_isMinimal {rS rL : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (hRTOF : IsRestrictedTOF G_S G_L)
    (hS : Subgroup.closure (Set.range G_S) = cssStabilizerX C₁)
    (hL_mem : ∀ j, G_L j ∈ cssNormalizerX C₂) (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ cssStabilizerX C₁ → b₁ = b₂)
    (hrL : rL = cssDim C₁ C₂) :
    let T := prefixTrellis (generatorTrellis (extendPauliGenerator G_S G_L))
    let C := cssJointCodeX C₁ C₂ hdual
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, u', 0} T C :=
  have hc := (natCard_quotient_cssNormalizerX_stabilizerX hdual).trans (congrArg (2 ^ ·) hrL.symm)
  (cssJointCodeX_def _ _ _).symm ▸ rtof_css_finish.{u'} _ (cssXQuotientEquiv C₁ C₂ hdual)
    G_L hL_mem hL_indep hc (prefixExtendGenerator_isMinimal_of_isRestrictedTOF.{0}
      (cssStabilizerX_le_cssNormalizerX hdual) G_S G_L hRTOF hS hL_mem hL_indep hc)
/-- Restricted TOF prefix extended generator trellis for `(N_Z, S_Z)` (`sec:Shan`). -/
theorem prefixExtendGenerator_cssZ_isMinimal {rS rL : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (hRTOF : IsRestrictedTOF G_S G_L)
    (hS : Subgroup.closure (Set.range G_S) = cssStabilizerZ C₂)
    (hL_mem : ∀ j, G_L j ∈ cssNormalizerZ C₁) (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ cssStabilizerZ C₂ → b₁ = b₂)
    (hrL : rL = cssDim C₁ C₂) :
    let T := prefixTrellis (generatorTrellis (extendPauliGenerator G_S G_L))
    let C := cssJointCodeZ C₁ C₂ hdual
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, u', 0} T C :=
  have hc := (natCard_quotient_cssNormalizerZ_stabilizerZ hdual).trans (congrArg (2 ^ ·) hrL.symm)
  (cssJointCodeZ_def _ _ _).symm ▸ rtof_css_finish.{u'} _ (cssZQuotientEquiv C₁ C₂ hdual)
    G_L hL_mem hL_indep hc (prefixExtendGenerator_isMinimal_of_isRestrictedTOF.{0}
      (cssStabilizerZ_le_cssNormalizerZ hdual) G_S G_L hRTOF hS hL_mem hL_indep hc)

/-- Multi-goal Shannon product trellis for `(N_X, S_X)` under restricted TOF (`sec:shannonmult`). -/
theorem multiGoalShannonTrellis_cssX_isMinimal {rS rL : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (hRTOF : IsRestrictedTOF G_S G_L)
    (hS : Subgroup.closure (Set.range G_S) = cssStabilizerX C₁)
    (hL_mem : ∀ j, G_L j ∈ cssNormalizerX C₂) (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ cssStabilizerX C₁ → b₁ = b₂)
    (hrL : rL = cssDim C₁ C₂) :
    let T := multiGoalShannonTrellis G_S G_L
    let C := cssJointCodeX C₁ C₂ hdual
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, u', 0} T C :=
  have hc := (natCard_quotient_cssNormalizerX_stabilizerX hdual).trans (congrArg (2 ^ ·) hrL.symm)
  (cssJointCodeX_def _ _ _).symm ▸ rtof_css_finish.{u'} _ (cssXQuotientEquiv C₁ C₂ hdual)
    G_L hL_mem hL_indep hc (multiGoalShannonTrellis_isMinimal_of_isRestrictedTOF.{0}
      (cssStabilizerX_le_cssNormalizerX hdual) G_S G_L hRTOF hS hL_mem hL_indep hc)
/-- Multi-goal Shannon product trellis for `(N_Z, S_Z)` under restricted TOF (`sec:shannonmult`). -/
theorem multiGoalShannonTrellis_cssZ_isMinimal {rS rL : ℕ} (G_S : Fin rS → Fin n → Pauli1)
    (G_L : Fin rL → Fin n → Pauli1) (hRTOF : IsRestrictedTOF G_S G_L)
    (hS : Subgroup.closure (Set.range G_S) = cssStabilizerZ C₂)
    (hL_mem : ∀ j, G_L j ∈ cssNormalizerZ C₁) (hL_indep : ∀ b₁ b₂ : Fin rL → Bool,
      cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ cssStabilizerZ C₂ → b₁ = b₂)
    (hrL : rL = cssDim C₁ C₂) :
    let T := multiGoalShannonTrellis G_S G_L
    let C := cssJointCodeZ C₁ C₂ hdual
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, u', 0} T C :=
  have hc := (natCard_quotient_cssNormalizerZ_stabilizerZ hdual).trans (congrArg (2 ^ ·) hrL.symm)
  (cssJointCodeZ_def _ _ _).symm ▸ rtof_css_finish.{u'} _ (cssZQuotientEquiv C₁ C₂ hdual)
    G_L hL_mem hL_indep hc (multiGoalShannonTrellis_isMinimal_of_isRestrictedTOF.{0}
      (cssStabilizerZ_le_cssNormalizerZ hdual) G_S G_L hRTOF hS hL_mem hL_indep hc)

/-- BCJR-Wolf multi-goal trellis specialization for `(N_X, S_X)` (`sec:Wolf`). -/
theorem bcjrMultiGoalTrellis_cssX_isMinimal {rS rL : ℕ} (H_S : Matrix (Fin rS) (Fin n) Pauli1)
    (H_L : Matrix (Fin rL) (Fin n) Pauli1)
    (hN : {c | matrixSyndrome H_S c = 0} = (cssNormalizerX C₂ : Set (Fin n → Pauli1)))
    (hS : {c | matrixSyndrome (Matrix.of (Fin.append H_S H_L)) c = 0} =
      (cssStabilizerX C₁ : Set (Fin n → Pauli1)))
    (hSurj : ∀ σ : Fin rL → ZMod 2, ∃ w ∈ cssNormalizerX C₂, matrixSyndrome H_L w = σ) :
    let T := bcjrMultiGoalTrellis H_S H_L
    let C := cssJointCodeX C₁ C₂ hdual
    T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧ IsMinimalJointOptimality.{0, u', 0} T C :=
  (cssJointCodeX_def C₁ C₂ hdual).symm ▸ bcjrMultiGoalTrellis_presentsJointCode.{u'}
    (cssStabilizerX_le_cssNormalizerX hdual) (cssXQuotientEquiv C₁ C₂ hdual) H_S H_L hN hS hSurj
/-- BCJR-Wolf multi-goal trellis specialization for `(N_Z, S_Z)` (`sec:Wolf`). -/
theorem bcjrMultiGoalTrellis_cssZ_isMinimal {rS rL : ℕ} (H_S : Matrix (Fin rS) (Fin n) Pauli1)
    (H_L : Matrix (Fin rL) (Fin n) Pauli1)
    (hN : {c | matrixSyndrome H_S c = 0} = (cssNormalizerZ C₁ : Set (Fin n → Pauli1)))
    (hS : {c | matrixSyndrome (Matrix.of (Fin.append H_S H_L)) c = 0} =
      (cssStabilizerZ C₂ : Set (Fin n → Pauli1)))
    (hSurj : ∀ σ : Fin rL → ZMod 2, ∃ w ∈ cssNormalizerZ C₁, matrixSyndrome H_L w = σ) :
    let T := bcjrMultiGoalTrellis H_S H_L
    let C := cssJointCodeZ C₁ C₂ hdual
    T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧ IsMinimalJointOptimality.{0, u', 0} T C :=
  (cssJointCodeZ_def C₁ C₂ hdual).symm ▸ bcjrMultiGoalTrellis_presentsJointCode.{u'}
    (cssStabilizerZ_le_cssNormalizerZ hdual) (cssZQuotientEquiv C₁ C₂ hdual) H_S H_L hN hS hSurj

private lemma cosetWedge_subgroup_presentsJointCode {m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hP_S : T_S.PresentsCode (H' : Set (Fin n → Pauli1))) :
    (cosetWedgeTrellis T_S (fun i ↦ (Quotient.out (e i)).1)).PresentsJointCode
      (subgroupJointCode hsub e) := by
  have hn : 0 < n ∨ m = 1 := (Nat.eq_zero_or_pos n).symm.imp_right fun hn ↦ by
    subst hn; have _ : Subsingleton (Fin m) := ⟨fun i j ↦ e.injective <|
      Quotient.inductionOn₂ (e i) (e j) fun _ _ ↦ congrArg _ (Subtype.ext (Subsingleton.elim _ _))⟩
    exact (Fintype.card_fin m).symm.trans (Fintype.card_eq_one_iff.mpr
      ⟨⟨0, subgroupJointCode_pos e⟩, fun _ ↦ Subsingleton.elim _ _⟩)
  convert cosetWedgeTrellis_presentsJointCode hP_S hn (fun i ↦ (Quotient.out (e i)).1) using 1
  ext i w; simp [subgroupJointCode_eq_cosetMul]

/-- Merged coset wedge trellis construction for `(N_X, S_X)` (`sec:merge`). -/
theorem algMerge_cssX_presentsJointCode {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hP_S : T_S.PresentsCode (cssStabilizerX C₁ : Set (Fin n → Pauli1))) (hR_S : T_S.IsReduced) :
    let ℓ i := (Quotient.out (cssXQuotientEquiv C₁ C₂ hdual i)).1
    let C := cssJointCodeX C₁ C₂ hdual
    let T₀ := cosetWedgeTrellis T_S ℓ
    let hP₀ : T₀.PresentsJointCode C := by
      dsimp [C]; rw [cssJointCodeX_def]; exact cosetWedge_subgroup_presentsJointCode _ _ hP_S
    let T := initSections (Trellis.algMerge (extendJointTrellis T₀ C hP₀))
    T.PresentsJointCode C ∧ T.IsReduced ∧ T.IsBiproper ∧ T.IsMinimalJoint C ∧
      ∀ T' : Trellis.{u', 0} n (fun _ ↦ Pauli1),
        T'.IsMinimalJoint C → Nonempty (TrellisIso T T') := by
  simpa [cssJointCodeX_def] using algMerge_extended_presentsJointCode
    (cssStabilizerX_le_cssNormalizerX hdual) (cssXQuotientEquiv C₁ C₂ hdual) hP_S hR_S
/-- Merged coset wedge trellis construction for `(N_Z, S_Z)` (`sec:merge`). -/
theorem algMerge_cssZ_presentsJointCode {T_S : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hP_S : T_S.PresentsCode (cssStabilizerZ C₂ : Set (Fin n → Pauli1))) (hR_S : T_S.IsReduced) :
    let ℓ i := (Quotient.out (cssZQuotientEquiv C₁ C₂ hdual i)).1
    let C := cssJointCodeZ C₁ C₂ hdual
    let T₀ := cosetWedgeTrellis T_S ℓ
    let hP₀ : T₀.PresentsJointCode C := by
      dsimp [C]; rw [cssJointCodeZ_def]; exact cosetWedge_subgroup_presentsJointCode _ _ hP_S
    let T := initSections (Trellis.algMerge (extendJointTrellis T₀ C hP₀))
    T.PresentsJointCode C ∧ T.IsReduced ∧ T.IsBiproper ∧ T.IsMinimalJoint C ∧
      ∀ T' : Trellis.{u', 0} n (fun _ ↦ Pauli1),
        T'.IsMinimalJoint C → Nonempty (TrellisIso T T') := by
  simpa [cssJointCodeZ_def] using algMerge_extended_presentsJointCode
    (cssStabilizerZ_le_cssNormalizerZ hdual) (cssZQuotientEquiv C₁ C₂ hdual) hP_S hR_S

end CSSMinimalTrellises

/-! ## 3. Separate CSS Sum-Product DML Correctness (`sec:css`, §6.1–6.2) -/

private lemma css_sumProdDP_subgroup_correct {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (q : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (p : Pauli1 → ℝ) (ρ : Fin n → Pauli1)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (subgroupJointCode hsub q))
    (e : Fin m ≃ T.V (Fin.last n))
    (he : ∀ j, (T.subtrellisGoal (e j)).code = subgroupJointCode hsub q j) (i : Fin m)
    [DecidablePred (· ∈ cosetMul (Quotient.out (q i)).1 (H' : Set (Fin n → Pauli1)))] :
    sumProdDP T (fun t a ↦ p (ρ t * a)) n le_rfl (e i) =
      ∑ w ∈ Finset.univ.filter (· ∈ cosetMul (Quotient.out (q i)).1
          (H' : Set (Fin n → Pauli1))), ∏ t : Fin n, p (ρ t * w t) := by
  classical
  have hm := th_joint_trellis.{u, 0} (subgroupJointCode_pos q) (subgroupJointCode_nonempty hsub q)
    (subgroupJointCode_disjoint hsub q) (isRectangularJointCode_subgroupJointCode hsub q)
  obtain ⟨iso⟩ := hm.2.2.2.2.1 T hMin
  rw [sumProdDP_eq_sum_codewords hMin.1.1 (iso.isBiproper_iff.mp hm.2.2.1).1 _ (e i)
    (subgroupJointCode hsub q i) fun c ↦ by rw [← he i, Trellis.mem_subtrellisGoal_code]]
  exact Finset.sum_congr (by ext c; simp [subgroupJointCode_eq_cosetMul]) fun _ _ ↦ rfl

private lemma css_dml_branch_opt {n m : ℕ} {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (q : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) (p : Pauli1 → ℝ) (ρ : Fin n → Pauli1)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (subgroupJointCode hsub q))
    (eT : Fin m ≃ T.V (Fin.last n))
    (heT : ∀ j, (T.subtrellisGoal (eT j)).code = subgroupJointCode hsub q j) (i : Fin m)
    (hmax : ∀ j, sumProdDP T (fun t a ↦ p (ρ t * a)) n le_rfl (eT j) ≤
      sumProdDP T (fun t a ↦ p (ρ t * a)) n le_rfl (eT i)) {ℓ' : Fin n → Pauli1} (hℓ' : ℓ' ∈ H) :
    (∑ w ∈ @Finset.filter _ (· ∈ cosetMul ℓ' (H' : Set _)) (Classical.decPred _) Finset.univ,
        ∏ t : Fin n, p (ρ t * w t)) ≤
      ∑ w ∈ @Finset.filter _ (· ∈ cosetMul (Quotient.out (q i)).1 (H' : Set _))
          (Classical.decPred _) Finset.univ, ∏ t : Fin n, p (ρ t * w t) := by
  classical
  let j := q.symm (QuotientGroup.mk ⟨ℓ', hℓ'⟩)
  have hcos := (cosetMul_eq_subgroupJointCode_of_mk hsub q hℓ'
    (q.apply_symm_apply _).symm).trans (subgroupJointCode_eq_cosetMul hsub q j)
  rw [← css_sumProdDP_subgroup_correct hsub q p ρ hMin eT heT i]
  refine le_trans (le_of_eq ?_) (hmax j)
  rw [css_sumProdDP_subgroup_correct hsub q p ρ hMin eT heT j]
  exact Finset.sum_congr (by ext w; simp [hcos]) fun _ _ ↦ rfl

section CSSSumProdDML
variable {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (hdual : C₂.euclideanDual ≤ C₁)

/-- Forward sum-product DP on any minimal multi-goal trellis `T_X` presenting `(N_X, S_X)` with
shifted weights `p (ρ_X t * a)` computes the exact `X`-coset sum-product at goal `e_X i`. -/
theorem css_sumProdDP_X_correct (p : Pauli1 → ℝ) (ρ_X : Fin n → Pauli1)
    {T_X : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMinX : T_X.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual))
    (e_X : Fin (2 ^ cssDim C₁ C₂) ≃ T_X.V (Fin.last n))
    (he_X : ∀ j, (T_X.subtrellisGoal (e_X j)).code = cssJointCodeX C₁ C₂ hdual j)
    (i : Fin (2 ^ cssDim C₁ C₂)) [DecidablePred
      (· ∈ cosetMul (cssXRep C₁ C₂ hdual i) (cssStabilizerX C₁ : Set (Fin n → Pauli1)))] :
    sumProdDP T_X (fun t a ↦ p (ρ_X t * a)) n le_rfl (e_X i) =
      ∑ w_X ∈ Finset.univ.filter (· ∈ cosetMul (cssXRep C₁ C₂ hdual i)
          (cssStabilizerX C₁ : Set (Fin n → Pauli1))), ∏ t : Fin n, p (ρ_X t * w_X t) := by
  classical
  rw [cssJointCodeX_def] at hMinX he_X
  simpa [cssXRep_def] using css_sumProdDP_subgroup_correct
    (cssStabilizerX_le_cssNormalizerX hdual) (cssXQuotientEquiv C₁ C₂ hdual) p ρ_X hMinX e_X he_X i
/-- Forward sum-product DP on any minimal multi-goal trellis `T_Z` presenting `(N_Z, S_Z)` with
shifted weights `p (ρ_Z t * a)` computes the exact `Z`-coset sum-product at goal `e_Z i`. -/
theorem css_sumProdDP_Z_correct (p : Pauli1 → ℝ) (ρ_Z : Fin n → Pauli1)
    {T_Z : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMinZ : T_Z.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual))
    (e_Z : Fin (2 ^ cssDim C₁ C₂) ≃ T_Z.V (Fin.last n))
    (he_Z : ∀ j, (T_Z.subtrellisGoal (e_Z j)).code = cssJointCodeZ C₁ C₂ hdual j)
    (i : Fin (2 ^ cssDim C₁ C₂)) [DecidablePred
      (· ∈ cosetMul (cssZRep C₁ C₂ hdual i) (cssStabilizerZ C₂ : Set (Fin n → Pauli1)))] :
    sumProdDP T_Z (fun t a ↦ p (ρ_Z t * a)) n le_rfl (e_Z i) =
      ∑ w_Z ∈ Finset.univ.filter (· ∈ cosetMul (cssZRep C₁ C₂ hdual i)
          (cssStabilizerZ C₂ : Set (Fin n → Pauli1))), ∏ t : Fin n, p (ρ_Z t * w_Z t) := by
  classical
  rw [cssJointCodeZ_def] at hMinZ he_Z
  simpa [cssZRep_def] using css_sumProdDP_subgroup_correct
    (cssStabilizerZ_le_cssNormalizerZ hdual) (cssZQuotientEquiv C₁ C₂ hdual) p ρ_Z hMinZ e_Z he_Z i

/-- **Separate CSS trellis DML optimality (§6.1–6.2)**: maximizing `sumProdDP` separately over
minimal multi-goal trellises `T_X` and `T_Z` under `independentXZProb pX pZ` maximizes the full
stabilizer coset probability across `N_group`. -/
theorem css_trellis_dml_independent_optimality
    (pX pZ : Bool → ℝ) (hpX : ∀ b, 0 ≤ pX b) (hpZ : ∀ b, 0 ≤ pZ b)
    (hp0 : 0 < independentXZProb pX pZ .I) {ρ_X ρ_Z : Fin n → Pauli1}
    (hρX : IsPureX ρ_X) (hρZ : IsPureZ ρ_Z) {T_X T_Z : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMinX : T_X.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual))
    (hMinZ : T_Z.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual))
    (e_X : Fin (2 ^ cssDim C₁ C₂) ≃ T_X.V (Fin.last n))
    (he_X : ∀ j, (T_X.subtrellisGoal (e_X j)).code = cssJointCodeX C₁ C₂ hdual j)
    (e_Z : Fin (2 ^ cssDim C₁ C₂) ≃ T_Z.V (Fin.last n))
    (he_Z : ∀ j, (T_Z.subtrellisGoal (e_Z j)).code = cssJointCodeZ C₁ C₂ hdual j)
    {i_X i_Z : Fin (2 ^ cssDim C₁ C₂)}
    (hmaxX : ∀ j, sumProdDP T_X (fun t a ↦ independentXZProb pX pZ (ρ_X t * a)) n le_rfl (e_X j) ≤
      sumProdDP T_X (fun t a ↦ independentXZProb pX pZ (ρ_X t * a)) n le_rfl (e_X i_X))
    (hmaxZ : ∀ j, sumProdDP T_Z (fun t a ↦ independentXZProb pX pZ (ρ_Z t * a)) n le_rfl (e_Z j) ≤
      sumProdDP T_Z (fun t a ↦ independentXZProb pX pZ (ρ_Z t * a)) n le_rfl (e_Z i_Z))
    {ℓ' : Fin n → Pauli1} (hℓ' : ℓ' ∈ (cssStabilizerCode C₁ C₂ hdual).N_group) :
    (∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
          (cosetMul ℓ' ((cssStabilizerCode C₁ C₂ hdual).S_group : Set (Fin n → Pauli1))))
          (Classical.decPred _) Finset.univ, channelProb (independentXZProb pX pZ) w) ≤
      ∑ w ∈ @Finset.filter _ (· ∈ cosetMul (ρ_X * ρ_Z)
          (cosetMul (cssXRep C₁ C₂ hdual i_X * cssZRep C₁ C₂ hdual i_Z)
            ((cssStabilizerCode C₁ C₂ hdual).S_group : Set (Fin n → Pauli1))))
          (Classical.decPred _) Finset.univ, channelProb (independentXZProb pX pZ) w := by
  classical
  rw [cssJointCodeX_def] at hMinX he_X; rw [cssJointCodeZ_def] at hMinZ he_Z
  exact css_dml_independent_optimality C₁ C₂ hdual pX pZ hpX hpZ hp0 hρX hρZ
    (cssXRep_isPureX C₁ C₂ hdual i_X) (cssZRep_isPureZ C₁ C₂ hdual i_Z)
    (fun _ h ↦ cssXRep_def _ _ _ _ ▸ css_dml_branch_opt _ _ _ ρ_X hMinX e_X he_X i_X hmaxX h)
    (fun _ h ↦ cssZRep_def _ _ _ _ ▸ css_dml_branch_opt _ _ _ ρ_Z hMinZ e_Z he_Z i_Z hmaxZ h)
    hℓ'

end CSSSumProdDML

/-! ## 4. Example 4: Steane `[[7, 1, 3]]` CSS Trellis (`ex:4`, `fig:CSS`, Table 1) -/

/-- Classical `[7, 4, 3]` Hamming parity-check matrix `H₁ = G₂` of Example 4. -/
def steaneH : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  ![![1, 1, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1, 0]]
theorem steaneH_def :
    steaneH = ![![1, 1, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 1, 1], ![0, 0, 1, 1, 1, 1, 0]] := by
  rw [steaneH]
/-- Classical `[7, 4, 3]` Hamming code `steaneCode := Matrix.checkedBy steaneH`. -/
noncomputable def steaneCode : LinearCode (ZMod 2) (Fin 7) := Matrix.checkedBy steaneH
theorem steaneCode_def : steaneCode = Matrix.checkedBy steaneH := by rw [steaneCode]
private lemma steaneH_isParityCheck : steaneCode.IsParityCheckMatrix steaneH :=
  steaneCode_def ▸ Matrix.isParityCheckMatrix_checkedBy steaneH
private lemma steaneH_rows_linearIndependent : LinearIndependent (ZMod 2) steaneH.row := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  fin_cases i <;> [simpa [Fin.sum_univ_three, Matrix.row, steaneH_def] using congrFun hc 0;
    simpa [Fin.sum_univ_three, Matrix.row, steaneH_def] using congrFun hc 6;
    simpa [Fin.sum_univ_three, Matrix.row, steaneH_def] using congrFun hc 4]

/-- The `[7, 4, 3]` Hamming code satisfies `steaneCode.euclideanDual ≤ steaneCode`. -/
theorem steaneCode_dual_le : steaneCode.euclideanDual ≤ steaneCode := by
  rw [steaneCode_def]; nth_rw 1 [Matrix.checkedBy_eq_euclideanDual_generatedBy]
  rw [Submodule.euclideanDual_euclideanDual, Matrix.generatedBy_le_checkedBy_iff, steaneH_def]
  decide
theorem finrank_steaneCode : Module.finrank (ZMod 2) steaneCode = 4 := by
  have hcard := LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
    steaneH_isParityCheck steaneH_rows_linearIndependent
  have := Submodule.finrank_le steaneCode
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this hcard; omega
theorem cssDim_steaneCode : cssDim steaneCode steaneCode = 1 := by
  have ⟨_, hle, hdim⟩ := cssDim_le steaneCode_dual_le
  have hd := Submodule.finrank_add_finrank_euclideanDual steaneCode
  have hf := finrank_steaneCode; rw [Fintype.card_fin] at hd; omega

/-- Steane `[[7, 1, 3]]` CSS stabilizer code. -/
@[expose] noncomputable def steaneCSSCode : StabilizerCode 7 1 :=
  cast (congrArg (StabilizerCode 7) cssDim_steaneCode)
    (cssStabilizerCode steaneCode steaneCode steaneCode_dual_le)

/-- Pure-$X$ stabilizer generator matrix `G(S_X)` of `[[7, 1, 3]]` (`eq:X`). -/
def steaneGSX : Fin 3 → Fin 7 → Pauli1 :=
  ![![.X, .X, .X, .X, .I, .I, .I], ![.I, .X, .X, .I, .I, .X, .X], ![.I, .I, .X, .X, .X, .X, .I]]
/-- Pure-$X$ logical generator matrix `G(L_X)` of `[[7, 1, 3]]` (`eq:X`). -/
def steaneGLX : Fin 1 → Fin 7 → Pauli1 := ![![.I, .I, .I, .I, .X, .X, .X]]
/-- Pure-$Z$ stabilizer generator matrix `G(S_Z)` of `[[7, 1, 3]]`. -/
def steaneGSZ : Fin 3 → Fin 7 → Pauli1 :=
  ![![.Z, .Z, .Z, .Z, .I, .I, .I], ![.I, .Z, .Z, .I, .I, .Z, .Z], ![.I, .I, .Z, .Z, .Z, .Z, .I]]
/-- Pure-$Z$ logical generator matrix `G(L_Z)` of `[[7, 1, 3]]`. -/
def steaneGLZ : Fin 1 → Fin 7 → Pauli1 := ![![.I, .I, .I, .I, .Z, .Z, .Z]]
theorem steaneX_isRestrictedTOF : IsRestrictedTOF steaneGSX steaneGLX := by decide
theorem steaneZ_isRestrictedTOF : IsRestrictedTOF steaneGSZ steaneGLZ := by decide
/-- Minimal $X$-coset multi-goal trellis of the `[[7, 1, 3]]` code (`fig:CSS`). -/
noncomputable def steaneTrellisX : Trellis.{0, 0} 7 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator steaneGSX steaneGLX))
/-- Minimal $Z$-coset multi-goal trellis of the `[[7, 1, 3]]` code. -/
noncomputable def steaneTrellisZ : Trellis.{0, 0} 7 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator steaneGSZ steaneGLZ))

private lemma steane_range_eq {G₁ G₂ : Fin 3 → Fin 7 → Pauli1} (h : ∀ i : Fin 3, G₁ i = G₂ i) :
    Subgroup.closure (Set.range G₁) = Subgroup.closure (Set.range G₂) :=
  congrArg Subgroup.closure (Set.ext fun _ ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨i, h i ▸ hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, (h i).symm ▸ hi⟩⟩)
private lemma steane_closure_GSX :
    Subgroup.closure (Set.range steaneGSX) = cssStabilizerX steaneCode :=
  (steane_range_eq fun i ↦ by fin_cases i <;> decide).trans
    (cssStabilizerX_eq_closure_rows steaneH_isParityCheck).symm
private lemma steane_closure_GSZ :
    Subgroup.closure (Set.range steaneGSZ) = cssStabilizerZ steaneCode :=
  (steane_range_eq fun i ↦ by fin_cases i <;> decide).trans
    (cssStabilizerZ_eq_closure_rows steaneH_isParityCheck).symm
private lemma steane_GLX_mem : ∀ j, steaneGLX j ∈ cssNormalizerX steaneCode := fun j ↦ by
  fin_cases j; refine (cssSyndromeZ_eq_zero_iff_mem_cssNormalizerX steaneH_isParityCheck ?_).mp ?_
  · exact (by decide : steaneGLX 0 = cssXVec ![0, 0, 0, 0, 1, 1, 1]) ▸ cssXVec_isPureX _
  · rw [cssSyndromeZ_eq_mulVec]; ext i; fin_cases i <;> decide
private lemma steane_GLZ_mem : ∀ j, steaneGLZ j ∈ cssNormalizerZ steaneCode := fun j ↦ by
  fin_cases j; refine (cssSyndromeX_eq_zero_iff_mem_cssNormalizerZ steaneH_isParityCheck ?_).mp ?_
  · exact (by decide : steaneGLZ 0 = cssZVec ![0, 0, 0, 0, 1, 1, 1]) ▸ cssZVec_isPureZ _
  · rw [cssSyndromeX_eq_mulVec]; ext i; fin_cases i <;> decide
private lemma steane_GL_indep_aux {r : ℕ} {G_S : Fin r → Fin 7 → Pauli1}
    {G_L : Fin 1 → Fin 7 → Pauli1} (u : Fin 7 → Pauli1) (hS : ∀ i, pauliInner u (G_S i) = 0)
    (hL : pauliInner u (G_L 0) ≠ 0) {b₁ b₂ : Fin 1 → Bool}
    (hmem : cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ Subgroup.closure (Set.range G_S)) :
    b₁ = b₂ := by
  have h0 : pauliInner u (cosetWordProd G_L b₁ * cosetWordProd G_L b₂) = 0 := by
    have hin : ∀ x ∈ Subgroup.closure (Set.range G_S), pauliInner u x = 0 := fun x hx ↦ by
      induction hx using Subgroup.closure_induction with
      | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact hS i
      | one => simp
      | mul _ _ _ _ a b => rw [pauliInner_mul_right, a, b, add_zero]
      | inv x _ a => rwa [show x⁻¹ = x from funext fun _ ↦ Pauli1.inv_eq_self _]
    exact hin _ hmem
  rw [cosetWordProd_mul, cosetWordProd_def, Fin.prod_univ_one] at h0
  ext j; fin_cases j; cases h1 : b₁ 0 <;> cases h2 : b₂ 0 <;> simp_all
private lemma steane_GLX_indep (b₁ b₂ : Fin 1 → Bool)
    (h : cosetWordProd steaneGLX b₁ * cosetWordProd steaneGLX b₂ ∈ cssStabilizerX steaneCode) :
    b₁ = b₂ :=
  steane_GL_indep_aux (fun _ ↦ .Z) (fun i ↦ by fin_cases i <;> decide) (by decide)
    (steane_closure_GSX ▸ h)
private lemma steane_GLZ_indep (b₁ b₂ : Fin 1 → Bool)
    (h : cosetWordProd steaneGLZ b₁ * cosetWordProd steaneGLZ b₂ ∈ cssStabilizerZ steaneCode) :
    b₁ = b₂ :=
  steane_GL_indep_aux (fun _ ↦ .X) (fun i ↦ by fin_cases i <;> decide) (by decide)
    (steane_closure_GSZ ▸ h)

theorem steaneTrellisX_layerCards (t : Fin 8) :
    Fintype.card (steaneTrellisX.V t) = ![1, 2, 4, 8, 4, 8, 4, 2] t := by
  change Fintype.card (∀ i : Fin 4,
    (atomicTrellis (extendPauliGenerator steaneGSX steaneGLX i)).V ⟨t.1, by omega⟩) = _
  rw [Fintype.card_pi]; simp_rw [card_atomicTrellis_V]; fin_cases t <;> decide
theorem steaneTrellisX_edgeCards (t : Fin 7) :
    (steaneTrellisX.E t).card = ![2, 4, 8, 8, 8, 8, 4] t := by
  change ((generatorTrellis (extendPauliGenerator steaneGSX steaneGLX)).E
    (Fin.castAdd 1 t)).card = _
  rw [card_generatorTrellis_E_of_isTOF (extendPauliGenerator_isTOF_of_isRestrictedTOF
    steaneX_isRestrictedTOF)]; fin_cases t <;> decide
theorem steaneTrellisZ_layerCards (t : Fin 8) :
    Fintype.card (steaneTrellisZ.V t) = ![1, 2, 4, 8, 4, 8, 4, 2] t := by
  change Fintype.card (∀ i : Fin 4,
    (atomicTrellis (extendPauliGenerator steaneGSZ steaneGLZ i)).V ⟨t.1, by omega⟩) = _
  rw [Fintype.card_pi]; simp_rw [card_atomicTrellis_V]; fin_cases t <;> decide
theorem steaneTrellisZ_edgeCards (t : Fin 7) :
    (steaneTrellisZ.E t).card = ![2, 4, 8, 8, 8, 8, 4] t := by
  change ((generatorTrellis (extendPauliGenerator steaneGSZ steaneGLZ)).E
    (Fin.castAdd 1 t)).card = _
  rw [card_generatorTrellis_E_of_isTOF (extendPauliGenerator_isTOF_of_isRestrictedTOF
    steaneZ_isRestrictedTOF)]; fin_cases t <;> decide

private lemma steane_profile_isMinimal {m : ℕ} {T : Trellis.{0, 0} 7 (fun _ ↦ Pauli1)}
    {C : JointCode 7 (fun _ ↦ Pauli1) m}
    (hm : T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, 0, 0} T C)
    (hV : ∀ t : Fin 8, Fintype.card (T.V t) = ![1, 2, 4, 8, 4, 8, 4, 2] t)
    (hE : ∀ t : Fin 7, (T.E t).card = ![2, 4, 8, 8, 8, 8, 4] t) :
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      T.numVertices = 33 ∧ T.numEdges = 42 ∧ 2 * T.numEdges - T.numVertices = 51 :=
  have hnV : T.numVertices = 33 := by
    change ∑ t : Fin 8, Fintype.card (T.V t) = 33; simp_rw [hV]; decide
  have hnE : T.numEdges = 42 := by change ∑ t : Fin 7, (T.E t).card = 42; simp_rw [hE]; decide
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hnV, hnE, by omega⟩

/-- Minimality and exact complexity (`|V| = 33`, `|E| = 42`, `2|E| - |V| = 51`) of
`steaneTrellisX` (`fig:CSS`, Table 1). -/
theorem steaneTrellisX_isMinimal :
    steaneTrellisX.IsReduced ∧ steaneTrellisX.IsBiproper ∧
      steaneTrellisX.PresentsJointCode (cssJointCodeX steaneCode steaneCode steaneCode_dual_le) ∧
      steaneTrellisX.IsMinimalJoint (cssJointCodeX steaneCode steaneCode steaneCode_dual_le) ∧
      steaneTrellisX.numVertices = 33 ∧ steaneTrellisX.numEdges = 42 ∧
      2 * steaneTrellisX.numEdges - steaneTrellisX.numVertices = 51 :=
  steane_profile_isMinimal (prefixExtendGenerator_cssX_isMinimal.{0} steaneCode steaneCode
    steaneCode_dual_le steaneGSX steaneGLX steaneX_isRestrictedTOF steane_closure_GSX
    steane_GLX_mem steane_GLX_indep cssDim_steaneCode.symm)
    steaneTrellisX_layerCards steaneTrellisX_edgeCards
/-- Minimality and exact complexity (`|V| = 33`, `|E| = 42`, `2|E| - |V| = 51`) of
`steaneTrellisZ` (Table 1). -/
theorem steaneTrellisZ_isMinimal :
    steaneTrellisZ.IsReduced ∧ steaneTrellisZ.IsBiproper ∧
      steaneTrellisZ.PresentsJointCode (cssJointCodeZ steaneCode steaneCode steaneCode_dual_le) ∧
      steaneTrellisZ.IsMinimalJoint (cssJointCodeZ steaneCode steaneCode steaneCode_dual_le) ∧
      steaneTrellisZ.numVertices = 33 ∧ steaneTrellisZ.numEdges = 42 ∧
      2 * steaneTrellisZ.numEdges - steaneTrellisZ.numVertices = 51 :=
  steane_profile_isMinimal (prefixExtendGenerator_cssZ_isMinimal.{0} steaneCode steaneCode
    steaneCode_dual_le steaneGSZ steaneGLZ steaneZ_isRestrictedTOF steane_closure_GSZ
    steane_GLZ_mem steane_GLZ_indep cssDim_steaneCode.symm)
    steaneTrellisZ_layerCards steaneTrellisZ_edgeCards

/-! ## 5. Example 5: `[[7, 1, 3]]` Syndrome-Decoding Calculation (`lines 1103–1125`) -/

/-- $X$-error coset representative `ρ_X = IIXXIII` from Example 5. -/
def steaneRhoX : Fin 7 → Pauli1 := ![.I, .I, .X, .X, .I, .I, .I]
/-- $Z$-error coset representative `ρ_Z = ZIIZIII` from Example 5. -/
def steaneRhoZ : Fin 7 → Pauli1 := ![.Z, .I, .I, .Z, .I, .I, .I]
/-- Decoded $X$-error estimate `ê_X = IIIIIIX` from Example 5. -/
def steaneEHatX : Fin 7 → Pauli1 := ![.I, .I, .I, .I, .I, .I, .X]
/-- Decoded $Z$-error estimate `ê_Z = ZIZIIIZ` from Example 5. -/
def steaneEHatZ : Fin 7 → Pauli1 := ![.Z, .I, .Z, .I, .I, .I, .Z]

/-- Exact $Z$-stabilizer syndrome of `ρ_X = IIXXIII` against `steaneH` is `(0, 1, 0)`. -/
theorem steaneRhoX_syndromeZ : cssSyndromeZ steaneH steaneRhoX = ![0, 1, 0] := by
  rw [cssSyndromeZ_eq_mulVec]; ext i; fin_cases i <;> decide
/-- Exact $X$-stabilizer syndrome of `ρ_Z = ZIIZIII` against `steaneH` is `(0, 0, 1)`
(note: the source preprint writes `(1, 0, 1)` for `σ_Z`). -/
theorem steaneRhoZ_syndromeX : cssSyndromeX steaneH steaneRhoZ = ![0, 0, 1] := by
  rw [cssSyndromeX_eq_mulVec]; ext i; fin_cases i <;> decide

private lemma steane_coset_id_aux {H' H : Subgroup (Fin 7 → Pauli1)} (hsub : H' ≤ H)
    {eHat rho gL gS : Fin 7 → Pauli1} (heq : eHat = rho * gL * gS) (hL : gL ∈ H) (hS : gS ∈ H') :
    eHat = rho * gL * gS ∧ eHat ∈ cosetMul (rho * gL) (H' : Set (Fin 7 → Pauli1)) ∧
      eHat ∈ cosetMul rho (H : Set (Fin 7 → Pauli1)) :=
  ⟨heq, ⟨gS, hS, heq⟩, ⟨gL * gS, H.mul_mem hL (hsub hS), heq.trans (mul_assoc _ _ _)⟩⟩

/-- `ê_X` has the same $Z$-stabilizer syndrome `(0, 1, 0)` as `ρ_X` and differs from
`ρ_X * steaneGLX 0` by `steaneGSX 2 ∈ cssStabilizerX steaneCode`. -/
theorem steaneEHatX_coset_identities :
    cssSyndromeZ steaneH steaneEHatX = ![0, 1, 0] ∧
      steaneEHatX = steaneRhoX * steaneGLX 0 * steaneGSX 2 ∧
      steaneEHatX ∈ cosetMul (steaneRhoX * steaneGLX 0)
        (cssStabilizerX steaneCode : Set (Fin 7 → Pauli1)) ∧
      steaneEHatX ∈ cosetMul steaneRhoX (cssNormalizerX steaneCode : Set (Fin 7 → Pauli1)) :=
  ⟨by rw [cssSyndromeZ_eq_mulVec]; ext i; fin_cases i <;> decide,
   steane_coset_id_aux (cssStabilizerX_le_cssNormalizerX steaneCode_dual_le)
     (by ext i; fin_cases i <;> decide) (steane_GLX_mem 0)
     (steane_closure_GSX ▸ Subgroup.subset_closure ⟨2, rfl⟩)⟩
/-- `ê_Z` has the same $X$-stabilizer syndrome `(0, 0, 1)` as `ρ_Z` and differs from
`ρ_Z * steaneGLZ 0` by `steaneGSZ 2 ∈ cssStabilizerZ steaneCode`. -/
theorem steaneEHatZ_coset_identities :
    cssSyndromeX steaneH steaneEHatZ = ![0, 0, 1] ∧
      steaneEHatZ = steaneRhoZ * steaneGLZ 0 * steaneGSZ 2 ∧
      steaneEHatZ ∈ cosetMul (steaneRhoZ * steaneGLZ 0)
        (cssStabilizerZ steaneCode : Set (Fin 7 → Pauli1)) ∧
      steaneEHatZ ∈ cosetMul steaneRhoZ (cssNormalizerZ steaneCode : Set (Fin 7 → Pauli1)) :=
  ⟨by rw [cssSyndromeX_eq_mulVec]; ext i; fin_cases i <;> decide,
   steane_coset_id_aux (cssStabilizerZ_le_cssNormalizerZ steaneCode_dual_le)
     (by ext i; fin_cases i <;> decide) (steane_GLZ_mem 0)
     (steane_closure_GSZ ▸ Subgroup.subset_closure ⟨2, rfl⟩)⟩

/-- Combined decoded error `ê = ê_X * ê_Z = ZIZIIIY` (Example 5). -/
theorem steaneEHat_mul_eq : steaneEHatX * steaneEHatZ = ![.Z, .I, .Z, .I, .I, .I, .Y] := by
  ext i; fin_cases i <;> decide

/-! ## 6. CSS Normalizer Product Factorization and Shannon Product (L985, `product`, `L1`) -/

section CSSShannonProduct
variable {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (hdual : C₂.euclideanDual ≤ C₁)

/-- Factorization `N = N_X × N_Z` of the full CSS normalizer code (`samplepaper.tex` L985,
`(product)`). -/
theorem cssStabilizerCode_N_group_eq_codeProd :
    ((cssStabilizerCode C₁ C₂ hdual).N_group : Set (Fin n → Pauli1)) =
      codeProd (cssNormalizerX C₂ : Set (Fin n → Pauli1))
        (cssNormalizerZ C₁ : Set (Fin n → Pauli1)) := by
  ext e; rw [SetLike.mem_coe, mem_cssStabilizerCode_N_group_iff, mem_codeProd_iff]; rfl

/-- If `T_X` presents `N_X` and `T_Z` presents `N_Z`, then `shannonProd T_X T_Z` presents the
full CSS normalizer code `N` (`samplepaper.tex` L985, Lemma `L1`). -/
theorem shannonProd_css_presentsCode
    {T_X : Trellis.{u, 0} n (fun _ ↦ Pauli1)} {T_Z : Trellis.{u', 0} n (fun _ ↦ Pauli1)}
    (hPX : T_X.PresentsCode (cssNormalizerX C₂ : Set (Fin n → Pauli1)))
    (hPZ : T_Z.PresentsCode (cssNormalizerZ C₁ : Set (Fin n → Pauli1))) :
    (shannonProd T_X T_Z).PresentsCode
      ((cssStabilizerCode C₁ C₂ hdual).N_group : Set (Fin n → Pauli1)) := by
  rw [cssStabilizerCode_N_group_eq_codeProd C₁ C₂ hdual]
  exact shannonProd_presentsCode hPX hPZ

/-- If `T_X` and `T_Z` present the CSS coset joint codes `(N_X, S_X)` and `(N_Z, S_Z)`, the
path code of `shannonProd T_X T_Z` equals `N`. -/
theorem shannonProd_css_code_eq_of_presentsJointCode
    {T_X : Trellis.{u, 0} n (fun _ ↦ Pauli1)} {T_Z : Trellis.{u', 0} n (fun _ ↦ Pauli1)}
    (hPX : T_X.PresentsJointCode (cssJointCodeX C₁ C₂ hdual))
    (hPZ : T_Z.PresentsJointCode (cssJointCodeZ C₁ C₂ hdual)) :
    (shannonProd T_X T_Z).code =
      ((cssStabilizerCode C₁ C₂ hdual).N_group : Set (Fin n → Pauli1)) := by
  rw [shannonProd_code, hPX.code_eq_union, hPZ.code_eq_union, cssJointCodeX_union,
    cssJointCodeZ_union, ← cssStabilizerCode_N_group_eq_codeProd C₁ C₂ hdual]

end CSSShannonProduct

/-- Reducedness of `shannonProd T_X T_Z` from reducedness of `T_X` and `T_Z`. -/
theorem shannonProd_css_isReduced {n : ℕ}
    {T_X : Trellis.{u, 0} n (fun _ ↦ Pauli1)} {T_Z : Trellis.{u', 0} n (fun _ ↦ Pauli1)}
    (hRX : T_X.IsReduced) (hRZ : T_Z.IsReduced) :
    (shannonProd T_X T_Z).IsReduced :=
  shannonProd_isReduced hRX hRZ

/-! ## 7. Table 1 `[[4, 2, 2]]` CSS Trellis Profile (`|V| = 19`, `|E| = 22`, `2|E| - |V| = 25`) -/

/-- Parity-check matrix `[1 1 1 1]` of the `[4, 3, 2]` binary even-weight code (Table 1). -/
def fourEvenH : Matrix (Fin 1) (Fin 4) (ZMod 2) := ![![1, 1, 1, 1]]
theorem fourEvenH_def : fourEvenH = ![![1, 1, 1, 1]] := by rw [fourEvenH]

/-- Balanced `[4, 3, 2]` classical binary even-weight code `C₁ = C₂` of the `[[4, 2, 2]]` CSS
code (Table 1). -/
def fourEvenCode : LinearCode (ZMod 2) (Fin 4) := Matrix.checkedBy fourEvenH
theorem fourEvenCode_def : fourEvenCode = Matrix.checkedBy fourEvenH := by rw [fourEvenCode]

/-- `fourEvenH` is a parity-check matrix for `fourEvenCode`. -/
theorem fourEvenH_isParityCheck : fourEvenCode.IsParityCheckMatrix fourEvenH :=
  fourEvenCode_def ▸ Matrix.isParityCheckMatrix_checkedBy fourEvenH

private lemma fourEvenH_rows_linearIndependent : LinearIndependent (ZMod 2) fourEvenH.row := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
  simpa [Fin.sum_univ_one, Matrix.row, fourEvenH_def] using congrFun hc 0

/-- Dual-containment `fourEvenCode.euclideanDual ≤ fourEvenCode`. -/
theorem fourEven_dual_le : fourEvenCode.euclideanDual ≤ fourEvenCode := by
  rw [fourEvenCode_def]; nth_rw 1 [Matrix.checkedBy_eq_euclideanDual_generatedBy]
  rw [Submodule.euclideanDual_euclideanDual, Matrix.generatedBy_le_checkedBy_iff, fourEvenH_def]
  decide

/-- Dimension `k₁ = k₂ = 3` of the `[4, 3, 2]` classical binary even-weight code. -/
theorem finrank_fourEvenCode : Module.finrank (ZMod 2) fourEvenCode = 3 := by
  have hcard := LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
    fourEvenH_isParityCheck fourEvenH_rows_linearIndependent
  have := Submodule.finrank_le fourEvenCode
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this hcard; omega

/-- Logical dimension `cssDim fourEvenCode fourEvenCode = 2` of the `[[4, 2, 2]]` CSS code. -/
theorem fourEven_cssDim : cssDim fourEvenCode fourEvenCode = 2 := by
  have ⟨_, hle, hdim⟩ := cssDim_le fourEven_dual_le
  have hd := Submodule.finrank_add_finrank_euclideanDual fourEvenCode
  have hf := finrank_fourEvenCode; rw [Fintype.card_fin] at hd; omega

/-- Pure-$X$ stabilizer generator matrix `G(S_X)` of `[[4, 2, 2]]` (Table 1). -/
def fourEvenGSX : Fin 1 → Fin 4 → Pauli1 := ![![.X, .X, .X, .X]]
theorem fourEvenGSX_def : fourEvenGSX = ![![.X, .X, .X, .X]] := by rw [fourEvenGSX]

/-- Pure-$X$ logical generator matrix `G(L_X)` of `[[4, 2, 2]]` (Table 1). -/
def fourEvenGLX : Fin 2 → Fin 4 → Pauli1 := ![![.I, .X, .X, .I], ![.I, .I, .X, .X]]
theorem fourEvenGLX_def :
    fourEvenGLX = ![![.I, .X, .X, .I], ![.I, .I, .X, .X]] := by rw [fourEvenGLX]

/-- Pure-$Z$ stabilizer generator matrix `G(S_Z)` of `[[4, 2, 2]]` (Table 1). -/
def fourEvenGSZ : Fin 1 → Fin 4 → Pauli1 := ![![.Z, .Z, .Z, .Z]]
theorem fourEvenGSZ_def : fourEvenGSZ = ![![.Z, .Z, .Z, .Z]] := by rw [fourEvenGSZ]

/-- Pure-$Z$ logical generator matrix `G(L_Z)` of `[[4, 2, 2]]` (Table 1). -/
def fourEvenGLZ : Fin 2 → Fin 4 → Pauli1 := ![![.I, .Z, .Z, .I], ![.I, .I, .Z, .Z]]
theorem fourEvenGLZ_def :
    fourEvenGLZ = ![![.I, .Z, .Z, .I], ![.I, .I, .Z, .Z]] := by rw [fourEvenGLZ]

theorem fourEvenX_isRestrictedTOF : IsRestrictedTOF fourEvenGSX fourEvenGLX := by decide
theorem fourEvenZ_isRestrictedTOF : IsRestrictedTOF fourEvenGSZ fourEvenGLZ := by decide

/-- Minimal $X$-coset multi-goal trellis of the `[[4, 2, 2]]` CSS code (Table 1). -/
noncomputable def fourEvenTrellisX : Trellis.{0, 0} 4 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator fourEvenGSX fourEvenGLX))
theorem fourEvenTrellisX_def :
    fourEvenTrellisX =
      prefixTrellis (generatorTrellis (extendPauliGenerator fourEvenGSX fourEvenGLX)) := by
  rw [fourEvenTrellisX]

/-- Minimal $Z$-coset multi-goal trellis of the `[[4, 2, 2]]` CSS code (Table 1). -/
noncomputable def fourEvenTrellisZ : Trellis.{0, 0} 4 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator fourEvenGSZ fourEvenGLZ))
theorem fourEvenTrellisZ_def :
    fourEvenTrellisZ =
      prefixTrellis (generatorTrellis (extendPauliGenerator fourEvenGSZ fourEvenGLZ)) := by
  rw [fourEvenTrellisZ]

theorem fourEven_closure_GSX :
    Subgroup.closure (Set.range fourEvenGSX) = cssStabilizerX fourEvenCode := by
  rw [show fourEvenGSX = fun i ↦ cssXVec (fourEvenH.row i) from by
    ext i j; fin_cases i; fin_cases j <;> decide]
  exact (cssStabilizerX_eq_closure_rows fourEvenH_isParityCheck).symm

theorem fourEven_closure_GSZ :
    Subgroup.closure (Set.range fourEvenGSZ) = cssStabilizerZ fourEvenCode := by
  rw [show fourEvenGSZ = fun i ↦ cssZVec (fourEvenH.row i) from by
    ext i j; fin_cases i; fin_cases j <;> decide]
  exact (cssStabilizerZ_eq_closure_rows fourEvenH_isParityCheck).symm

theorem fourEven_GLX_mem : ∀ j, fourEvenGLX j ∈ cssNormalizerX fourEvenCode := fun j ↦ by
  refine (cssSyndromeZ_eq_zero_iff_mem_cssNormalizerX fourEvenH_isParityCheck ?_).mp ?_
  · fin_cases j
    · exact (by decide : fourEvenGLX 0 = cssXVec ![0, 1, 1, 0]) ▸ cssXVec_isPureX _
    · exact (by decide : fourEvenGLX 1 = cssXVec ![0, 0, 1, 1]) ▸ cssXVec_isPureX _
  · rw [cssSyndromeZ_eq_mulVec]; fin_cases j <;> ext i <;> fin_cases i <;> decide

theorem fourEven_GLZ_mem : ∀ j, fourEvenGLZ j ∈ cssNormalizerZ fourEvenCode := fun j ↦ by
  refine (cssSyndromeX_eq_zero_iff_mem_cssNormalizerZ fourEvenH_isParityCheck ?_).mp ?_
  · fin_cases j
    · exact (by decide : fourEvenGLZ 0 = cssZVec ![0, 1, 1, 0]) ▸ cssZVec_isPureZ _
    · exact (by decide : fourEvenGLZ 1 = cssZVec ![0, 0, 1, 1]) ▸ cssZVec_isPureZ _
  · rw [cssSyndromeX_eq_mulVec]; fin_cases j <;> ext i <;> fin_cases i <;> decide

private lemma fourEven_GL_indep_aux {G_S : Fin 1 → Fin 4 → Pauli1} {G_L : Fin 2 → Fin 4 → Pauli1}
    (hG : ∀ i j, G_S 0 i = G_S 0 j)
    (hc : ∀ b : Fin 2 → Bool, (∀ i, cosetWordProd G_L b i = cosetWordProd G_L b 0) →
      ∀ j, b j = false)
    {b₁ b₂ : Fin 2 → Bool}
    (hm : cosetWordProd G_L b₁ * cosetWordProd G_L b₂ ∈ Subgroup.closure (Set.range G_S)) :
    b₁ = b₂ := by
  have hconst : ∀ s ∈ Subgroup.closure (Set.range G_S), ∀ i j : Fin 4, s i = s j := fun s hs ↦ by
    induction hs using Subgroup.closure_induction with
    | mem _ hx => obtain ⟨k, rfl⟩ := hx; fin_cases k; exact hG
    | one => intro _ _; rfl
    | mul _ _ _ _ ha hb => intro i j; simp [ha i j, hb i j]
    | inv _ _ ha => intro i j; simp [ha i j]
  rw [cosetWordProd_mul] at hm
  have h0 := hc _ (fun i ↦ hconst _ hm i 0)
  ext j; have hj := h0 j; cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp_all

theorem fourEven_GLX_indep (b₁ b₂ : Fin 2 → Bool)
    (h : cosetWordProd fourEvenGLX b₁ * cosetWordProd fourEvenGLX b₂ ∈
      cssStabilizerX fourEvenCode) :
    b₁ = b₂ :=
  fourEven_GL_indep_aux (by decide) (by decide) (fourEven_closure_GSX ▸ h)

theorem fourEven_GLZ_indep (b₁ b₂ : Fin 2 → Bool)
    (h : cosetWordProd fourEvenGLZ b₁ * cosetWordProd fourEvenGLZ b₂ ∈
      cssStabilizerZ fourEvenCode) :
    b₁ = b₂ :=
  fourEven_GL_indep_aux (by decide) (by decide) (fourEven_closure_GSZ ▸ h)

theorem fourEvenTrellisX_layerCards (t : Fin 5) :
    Fintype.card (fourEvenTrellisX.V t) = ![1, 2, 4, 8, 4] t := by
  change Fintype.card (∀ i : Fin 3,
    (atomicTrellis (extendPauliGenerator fourEvenGSX fourEvenGLX i)).V ⟨t.1, by omega⟩) = _
  rw [Fintype.card_pi]; simp_rw [card_atomicTrellis_V]; fin_cases t <;> decide

theorem fourEvenTrellisX_edgeCards (t : Fin 4) :
    (fourEvenTrellisX.E t).card = ![2, 4, 8, 8] t := by
  change ((generatorTrellis (extendPauliGenerator fourEvenGSX fourEvenGLX)).E
    (Fin.castAdd 2 t)).card = _
  rw [card_generatorTrellis_E_of_isTOF (extendPauliGenerator_isTOF_of_isRestrictedTOF
    fourEvenX_isRestrictedTOF)]; fin_cases t <;> decide

theorem fourEvenTrellisZ_layerCards (t : Fin 5) :
    Fintype.card (fourEvenTrellisZ.V t) = ![1, 2, 4, 8, 4] t := by
  change Fintype.card (∀ i : Fin 3,
    (atomicTrellis (extendPauliGenerator fourEvenGSZ fourEvenGLZ i)).V ⟨t.1, by omega⟩) = _
  rw [Fintype.card_pi]; simp_rw [card_atomicTrellis_V]; fin_cases t <;> decide

theorem fourEvenTrellisZ_edgeCards (t : Fin 4) :
    (fourEvenTrellisZ.E t).card = ![2, 4, 8, 8] t := by
  change ((generatorTrellis (extendPauliGenerator fourEvenGSZ fourEvenGLZ)).E
    (Fin.castAdd 2 t)).card = _
  rw [card_generatorTrellis_E_of_isTOF (extendPauliGenerator_isTOF_of_isRestrictedTOF
    fourEvenZ_isRestrictedTOF)]; fin_cases t <;> decide

private lemma fourEven_profile_isMinimal {m : ℕ} {T : Trellis.{0, 0} 4 (fun _ ↦ Pauli1)}
    {C : JointCode 4 (fun _ ↦ Pauli1) m}
    (hm : T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      IsMinimalJointOptimality.{0, 0, 0} T C)
    (hV : ∀ t : Fin 5, Fintype.card (T.V t) = ![1, 2, 4, 8, 4] t)
    (hE : ∀ t : Fin 4, (T.E t).card = ![2, 4, 8, 8] t) :
    T.IsReduced ∧ T.IsBiproper ∧ T.PresentsJointCode C ∧ T.IsMinimalJoint C ∧
      T.numVertices = 19 ∧ T.numEdges = 22 ∧ 2 * T.numEdges - T.numVertices = 25 :=
  have hnV : T.numVertices = 19 := by
    change ∑ t : Fin 5, Fintype.card (T.V t) = 19; simp_rw [hV]; decide
  have hnE : T.numEdges = 22 := by change ∑ t : Fin 4, (T.E t).card = 22; simp_rw [hE]; decide
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hnV, hnE, by omega⟩

/-- Minimality and exact complexity (`|V| = 19`, `|E| = 22`, `2|E| - |V| = 25`) of
`fourEvenTrellisX` (Table 1). -/
theorem fourEvenTrellisX_isMinimal :
    fourEvenTrellisX.IsReduced ∧ fourEvenTrellisX.IsBiproper ∧
      fourEvenTrellisX.PresentsJointCode
        (cssJointCodeX fourEvenCode fourEvenCode fourEven_dual_le) ∧
      fourEvenTrellisX.IsMinimalJoint
        (cssJointCodeX fourEvenCode fourEvenCode fourEven_dual_le) ∧
      fourEvenTrellisX.numVertices = 19 ∧ fourEvenTrellisX.numEdges = 22 ∧
      2 * fourEvenTrellisX.numEdges - fourEvenTrellisX.numVertices = 25 :=
  fourEven_profile_isMinimal (prefixExtendGenerator_cssX_isMinimal.{0} fourEvenCode fourEvenCode
    fourEven_dual_le fourEvenGSX fourEvenGLX fourEvenX_isRestrictedTOF fourEven_closure_GSX
    fourEven_GLX_mem fourEven_GLX_indep fourEven_cssDim.symm)
    fourEvenTrellisX_layerCards fourEvenTrellisX_edgeCards

/-- Minimality and exact complexity (`|V| = 19`, `|E| = 22`, `2|E| - |V| = 25`) of
`fourEvenTrellisZ` (Table 1). -/
theorem fourEvenTrellisZ_isMinimal :
    fourEvenTrellisZ.IsReduced ∧ fourEvenTrellisZ.IsBiproper ∧
      fourEvenTrellisZ.PresentsJointCode
        (cssJointCodeZ fourEvenCode fourEvenCode fourEven_dual_le) ∧
      fourEvenTrellisZ.IsMinimalJoint
        (cssJointCodeZ fourEvenCode fourEvenCode fourEven_dual_le) ∧
      fourEvenTrellisZ.numVertices = 19 ∧ fourEvenTrellisZ.numEdges = 22 ∧
      2 * fourEvenTrellisZ.numEdges - fourEvenTrellisZ.numVertices = 25 :=
  fourEven_profile_isMinimal (prefixExtendGenerator_cssZ_isMinimal.{0} fourEvenCode fourEvenCode
    fourEven_dual_le fourEvenGSZ fourEvenGLZ fourEvenZ_isRestrictedTOF fourEven_closure_GSZ
    fourEven_GLZ_mem fourEven_GLZ_indep fourEven_cssDim.symm)
    fourEvenTrellisZ_layerCards fourEvenTrellisZ_edgeCards

end Papers.arxiv_2410_07897
end
