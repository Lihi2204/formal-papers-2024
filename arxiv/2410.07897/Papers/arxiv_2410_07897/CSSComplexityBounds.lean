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
public import Papers.arxiv_2410_07897.MultiGoalTrellis
public import Papers.arxiv_2410_07897.ExtendedJointGenerator
public import Papers.arxiv_2410_07897.MultiGoalShannon
public import Papers.arxiv_2410_07897.CSSCodes
public import Papers.arxiv_2410_07897.CSSTrellis
public import Papers.arxiv_2410_07897.ComplexityBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# CSS Minimal Multi-Goal Trellis Complexity Bounds, Comparison Ratios, and Witnesses

Formalizes Section 6.3 (`eq:bound21`, repaired CSS Complexity Corollary
`eq:upVcss`/`eq:upEcss`/`eq:upcompcss`, CSS decoding comparison ratios, and
sharpness/edge-case witnesses) of Stylianou, Sidorenko, Deppe, and Boche (`arXiv:2410.07897v1`).
-/

public section

namespace Papers.arxiv_2410_07897

open Function TauCeti

universe u

/-! ## 1. CSS Phase-Space Dimensions, Step Bounds, and `eq:bound21` -/

private lemma finrank_phaseSubmodule_of_natCard {n r : ℕ} {H : Subgroup (Fin n → Pauli1)}
    (h : Nat.card ↥H = 2 ^ r) : Module.finrank (ZMod 2) (phaseSubmodule H) = r :=
  Nat.pow_right_injective (by decide : 1 < 2) ((natCard_subgroup_eq_pow_finrank H).symm.trans h)

private lemma cssNormalizerX_isPureX {n : ℕ} (C₂ : LinearCode (ZMod 2) (Fin n))
    {w : Fin n → Pauli1} (hw : w ∈ cssNormalizerX C₂) : IsPureX w := by
  obtain ⟨α, _, rfl⟩ := mem_cssNormalizerX_iff.mp hw; exact cssXVec_isPureX α

private lemma cssNormalizerZ_isPureZ {n : ℕ} (C₁ : LinearCode (ZMod 2) (Fin n))
    {w : Fin n → Pauli1} (hw : w ∈ cssNormalizerZ C₁) : IsPureZ w := by
  obtain ⟨β, _, rfl⟩ := mem_cssNormalizerZ_iff.mp hw; exact cssZVec_isPureZ β

private lemma finrank_code_le {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) :
    Module.finrank (ZMod 2) C ≤ n := by
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C

private lemma cssDim_eq {n : ℕ} {C₁ C₂ : LinearCode (ZMod 2) (Fin n)}
    (hdual : C₂.euclideanDual ≤ C₁) :
    cssDim C₁ C₂ = Module.finrank (ZMod 2) C₁ + Module.finrank (ZMod 2) C₂ - n := by
  have ⟨_, hle, hdim⟩ := cssDim_le hdual
  have h1 := Submodule.finrank_add_finrank_euclideanDual C₁
  have h2 := Submodule.finrank_add_finrank_euclideanDual C₂
  rw [Fintype.card_fin] at h1 h2; omega

/-- Endpoint vertex counts `|V_0| = 1` and `|V_n| = 2 ^ k` for minimal `T_X`. -/
theorem cssX_minimal_card_endpoints {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual)) :
    Fintype.card (T.V 0) = 1 ∧ Fintype.card (T.V (Fin.last n)) = 2 ^ cssDim C₁ C₂ :=
  let ⟨e, _⟩ := hMin.1.2; ⟨hMin.1.1, (Fintype.card_congr e.symm).trans (Fintype.card_fin _)⟩

/-- Endpoint vertex counts `|V_0| = 1` and `|V_n| = 2 ^ k` for minimal `T_Z`. -/
theorem cssZ_minimal_card_endpoints {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) :
    Fintype.card (T.V 0) = 1 ∧ Fintype.card (T.V (Fin.last n)) = 2 ^ cssDim C₁ C₂ :=
  let ⟨e, _⟩ := hMin.1.2; ⟨hMin.1.1, (Fintype.card_congr e.symm).trans (Fintype.card_fin _)⟩

private lemma css_card_E_bounds_aux {n m r : ℕ} {H' H : Subgroup (Fin n → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (subgroupJointCode hsub e))
    (p₁ : Pauli1) (hp₁ : p₁ ≠ .I) (hcardH : Nat.card ↥H = 2 ^ r)
    (hmem : ∀ w ∈ H, ∀ s : Fin n, w s = .I ∨ w s = p₁) (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ (T.E t).card ∧ Fintype.card (T.V t.castSucc) ≤ (T.E t).card ∧
    (T.E t).card ≤ 2 * Fintype.card (T.V t.castSucc) ∧
    (T.E t).card ≤ 2 * Fintype.card (T.V t.succ) ∧ (T.E t).card ≤ 2 ^ r := by
  have hb := subgroup_minimal_card_E_bounds hsub e hMin {.I, p₁}
    (fun w hw s ↦ by rcases hmem w hw s with h | h <;> simp [h]) t
  rwa [Finset.card_pair hp₁.symm, finrank_phaseSubmodule_of_natCard hcardH] at hb

/-- Section degree and Wolf-type edge bounds on minimal trellises for `cssJointCodeX`. -/
theorem cssX_minimal_card_E_bounds {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual)) (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ (T.E t).card ∧ Fintype.card (T.V t.castSucc) ≤ (T.E t).card ∧
    (T.E t).card ≤ 2 * Fintype.card (T.V t.castSucc) ∧
    (T.E t).card ≤ 2 * Fintype.card (T.V t.succ) ∧
    (T.E t).card ≤ 2 ^ Module.finrank (ZMod 2) C₂ :=
  css_card_E_bounds_aux (cssStabilizerX_le_cssNormalizerX hdual) (cssXQuotientEquiv C₁ C₂ hdual)
    (cssJointCodeX_def C₁ C₂ hdual ▸ hMin) .X (by decide) (natCard_cssNormalizerX C₂)
    (fun _ hw s ↦ by
      obtain ⟨α, _, rfl⟩ := mem_cssNormalizerX_iff.mp hw; rw [cssXVec_apply]; split_ifs <;> simp) t

/-- Section degree and Wolf-type edge bounds on minimal trellises for `cssJointCodeZ`. -/
theorem cssZ_minimal_card_E_bounds {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ (T.E t).card ∧ Fintype.card (T.V t.castSucc) ≤ (T.E t).card ∧
    (T.E t).card ≤ 2 * Fintype.card (T.V t.castSucc) ∧
    (T.E t).card ≤ 2 * Fintype.card (T.V t.succ) ∧
    (T.E t).card ≤ 2 ^ Module.finrank (ZMod 2) C₁ :=
  css_card_E_bounds_aux (cssStabilizerZ_le_cssNormalizerZ hdual) (cssZQuotientEquiv C₁ C₂ hdual)
    (cssJointCodeZ_def C₁ C₂ hdual ▸ hMin) .Z (by decide) (natCard_cssNormalizerZ C₁)
    (fun _ hw s ↦ by
      obtain ⟨β, _, rfl⟩ := mem_cssNormalizerZ_iff.mp hw; rw [cssZVec_apply]; split_ifs <;> simp) t

/-- Adjacent-layer factor-of-2 bounds for minimal trellises of `cssJointCodeX`. -/
theorem cssX_minimal_card_V_step {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual)) (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ 2 * Fintype.card (T.V t.castSucc) ∧
    Fintype.card (T.V t.castSucc) ≤ 2 * Fintype.card (T.V t.succ) :=
  let hb := cssX_minimal_card_E_bounds C₁ C₂ hdual hMin t
  ⟨hb.1.trans hb.2.2.1, hb.2.1.trans hb.2.2.2.1⟩

/-- Adjacent-layer factor-of-2 bounds for minimal trellises of `cssJointCodeZ`. -/
theorem cssZ_minimal_card_V_step {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) (t : Fin n) :
    Fintype.card (T.V t.succ) ≤ 2 * Fintype.card (T.V t.castSucc) ∧
    Fintype.card (T.V t.castSucc) ≤ 2 * Fintype.card (T.V t.succ) :=
  let hb := cssZ_minimal_card_E_bounds C₁ C₂ hdual hMin t
  ⟨hb.1.trans hb.2.2.1, hb.2.1.trans hb.2.2.2.1⟩

/-- **Layer bound (`eq:bound21`) for `T_X`**: `|V_t| ≤ min (2 ^ t) (2 ^ (n + k - t))`. -/
theorem cssX_minimal_bound21 {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual)) (t : Fin (n + 1)) :
    Fintype.card (T.V t) ≤ min (2 ^ t.1) (2 ^ (n + cssDim C₁ C₂ - t.1)) :=
  let ⟨h0, hlast⟩ := cssX_minimal_card_endpoints C₁ C₂ hdual hMin
  minimal_bound_of_step h0 hlast (cssX_minimal_card_V_step C₁ C₂ hdual hMin) t

/-- **Layer bound (`eq:bound21`) for `T_Z`**: `|V_t| ≤ min (2 ^ t) (2 ^ (n + k - t))`. -/
theorem cssZ_minimal_bound21 {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) (t : Fin (n + 1)) :
    Fintype.card (T.V t) ≤ min (2 ^ t.1) (2 ^ (n + cssDim C₁ C₂ - t.1)) :=
  let ⟨h0, hlast⟩ := cssZ_minimal_card_endpoints C₁ C₂ hdual hMin
  minimal_bound_of_step h0 hlast (cssZ_minimal_card_V_step C₁ C₂ hdual hMin) t

/-! ## 2. General and Balanced CSS Complexity Bounds (`eq:upVcss`, `eq:upEcss`, `eq:upcompcss`) -/

private lemma css_subgroup_general_bounds {n m kA kB : ℕ}
    {H' H : Subgroup (Fin n → Pauli1)} (hsub : H' ≤ H)
    (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H)) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (subgroupJointCode hsub e))
    (hkA : kA ≤ n) (hkB : kB ≤ n) (hsum : n ≤ kA + kB)
    (hdimH : Module.finrank (ZMod 2) (phaseSubmodule H) = kB)
    (hdimH' : Module.finrank (ZMod 2) (phaseSubmodule H') = n - kA)
    (hpstep : ∀ t : Fin n, pastDim H' t.succ ≤ pastDim H' t.castSucc + 1)
    (hfstep : ∀ t : Fin n, futDim H t.castSucc ≤ futDim H t.succ + 1) :
    let a := min kA kB; let c := max kA kB; let k := kA + kB - n
    T.numVertices ≤ (c - a + 3) * 2 ^ a - 2 ^ k - 1 ∧
    T.numEdges ≤ ((if kB ≤ kA then c - a else 2 * (c - a)) + 4) * 2 ^ a - 2 ^ (k + 1) - 2 ∧
    2 * (T.numEdges : ℤ) - T.numVertices ≤
      ((if kB ≤ kA then c - a + 5 else 3 * (c - a) + 5 : ℕ) : ℤ) * (2 : ℤ) ^ a -
        3 * (2 : ℤ) ^ k - 3 := by
  intro a c k
  have hs := subgroup_minimal_seq_bounds hsub e hMin kB (n - kA) hdimH hdimH' (by omega)
    hpstep hfstep
  have h1n : n - (n - kA) = kA := by omega
  simp only [one_mul, h1n, Fin.val_castSucc, Fin.val_succ] at hs
  have hVstar : (∑ t : Fin (n + 1), (2 : ℤ) ^ (kB - ((t.1 - kA) + (kB - t.1)))) =
      (((c - a + 3) * 2 ^ a - 2 ^ k - 1 : ℕ) : ℤ) := by
    exact_mod_cast sum_bin_VStar n kA kB hkA hkB hsum
  have hEstar : (∑ t : Fin n, (2 : ℤ) ^ (kB - ((t.1 - kA) + (kB - (t.1 + 1))))) =
      ((((if kB ≤ kA then c - a else 2 * (c - a)) + 4) * 2 ^ a - 2 ^ (k + 1) - 2 : ℕ) : ℤ) := by
    exact_mod_cast sum_bin_EStar n kA kB hkA hkB hsum
  have hka : k ≤ a := by dsimp [a, k]; omega
  have hp2k : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hka
  have hp2a : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
  have hp2k1 : 2 ^ (k + 1) ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2a1 : 2 ≤ 2 ^ (a + 1) := Nat.le_self_pow (by omega) 2
  have hsubV : 2 ^ k + 1 ≤ (c - a + 3) * 2 ^ a := by nlinarith [Nat.zero_le (c - a)]
  have hsubE : 2 ^ (k + 1) + 2 ≤ ((if kB ≤ kA then c - a else 2 * (c - a)) + 4) * 2 ^ a := by
    rw [pow_succ 2 a] at hp2k1 h2a1; split_ifs <;> nlinarith [Nat.zero_le (c - a)]
  have hZ := hs.2.2
  rw [hVstar, hEstar, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hZ
  push_cast at hZ
  refine ⟨(Finset.sum_le_sum fun t _ ↦ hs.1 t).trans_eq (sum_bin_VStar n kA kB hkA hkB hsum),
    (Finset.sum_le_sum fun t _ ↦ hs.2.1 t).trans_eq (sum_bin_EStar n kA kB hkA hkB hsum),
    hZ.trans_eq ?_⟩
  rw [pow_succ 2 k]; split_ifs <;> push_cast <;> ring

/-- Sharp general vertex, edge, and arithmetic complexity bounds on minimal `T_X`. -/
theorem cssX_minimal_general_bounds {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual)) :
    let k₁ := Module.finrank (ZMod 2) C₁; let k₂ := Module.finrank (ZMod 2) C₂
    let a := min k₁ k₂; let c := max k₁ k₂; let k := cssDim C₁ C₂
    T.numVertices ≤ (c - a + 3) * 2 ^ a - 2 ^ k - 1 ∧
    T.numEdges ≤ ((if k₂ ≤ k₁ then c - a else 2 * (c - a)) + 4) * 2 ^ a - 2 ^ (k + 1) - 2 ∧
    2 * (T.numEdges : ℤ) - T.numVertices ≤
      ((if k₂ ≤ k₁ then c - a + 5 else 3 * (c - a) + 5 : ℕ) : ℤ) * (2 : ℤ) ^ a -
        3 * (2 : ℤ) ^ k - 3 := by
  intro k₁ k₂ a c k; rw [show (k : ℕ) = k₁ + k₂ - n from cssDim_eq hdual]
  rw [cssJointCodeX_def] at hMin; have hsub := cssStabilizerX_le_cssNormalizerX hdual
  exact css_subgroup_general_bounds hsub (cssXQuotientEquiv C₁ C₂ hdual) hMin
    (finrank_code_le C₁) (finrank_code_le C₂) (cssDim_le hdual).1
    (finrank_phaseSubmodule_of_natCard (natCard_cssNormalizerX C₂))
    (finrank_phaseSubmodule_of_natCard (natCard_cssStabilizerX C₁))
    (pastDim_step_le_one_of_pureX fun _ hw ↦ cssNormalizerX_isPureX C₂ (hsub hw))
    (futDim_step_le_one_of_pureX fun _ hw ↦ cssNormalizerX_isPureX C₂ hw)

/-- Sharp general vertex, edge, and arithmetic complexity bounds on minimal `T_Z`. -/
theorem cssZ_minimal_general_bounds {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) :
    let k₁ := Module.finrank (ZMod 2) C₁; let k₂ := Module.finrank (ZMod 2) C₂
    let a := min k₁ k₂; let c := max k₁ k₂; let k := cssDim C₁ C₂
    T.numVertices ≤ (c - a + 3) * 2 ^ a - 2 ^ k - 1 ∧
    T.numEdges ≤ ((if k₁ ≤ k₂ then c - a else 2 * (c - a)) + 4) * 2 ^ a - 2 ^ (k + 1) - 2 ∧
    2 * (T.numEdges : ℤ) - T.numVertices ≤
      ((if k₁ ≤ k₂ then c - a + 5 else 3 * (c - a) + 5 : ℕ) : ℤ) * (2 : ℤ) ^ a -
        3 * (2 : ℤ) ^ k - 3 := by
  intro k₁ k₂ a c k; rw [show (k : ℕ) = k₁ + k₂ - n from cssDim_eq hdual]
  rw [cssJointCodeZ_def] at hMin; have hsub := cssStabilizerZ_le_cssNormalizerZ hdual
  have hs := css_subgroup_general_bounds hsub (cssZQuotientEquiv C₁ C₂ hdual) hMin
    (finrank_code_le C₂) (finrank_code_le C₁) (by have := (cssDim_le hdual).1; omega)
    (finrank_phaseSubmodule_of_natCard (natCard_cssNormalizerZ C₁))
    (finrank_phaseSubmodule_of_natCard (natCard_cssStabilizerZ C₂))
    (pastDim_step_le_one_of_pureZ fun _ hw ↦ cssNormalizerZ_isPureZ C₁ (hsub hw))
    (futDim_step_le_one_of_pureZ fun _ hw ↦ cssNormalizerZ_isPureZ C₁ hw)
  simpa only [min_comm (Module.finrank (ZMod 2) C₂), max_comm (Module.finrank (ZMod 2) C₂),
    add_comm (Module.finrank (ZMod 2) C₂)] using hs

private lemma css_balanced_complexity_aux {n k₁ k numV numE : ℕ}
    (hk₁ : k₁ ≤ n) (hsum : n ≤ 2 * k₁) (hk : k = 2 * k₁ - n)
    (hV : numV ≤ 3 * 2 ^ k₁ - 2 ^ k - 1) (hE0 : numE ≤ 4 * 2 ^ k₁ - 2 ^ (k + 1) - 2)
    (hZ : 2 * (numE : ℤ) - numV ≤ 5 * (2 : ℤ) ^ k₁ - 3 * (2 : ℤ) ^ k - 3) :
    numV ≤ 3 * 2 ^ ((n + k) / 2) - 2 ^ k - 1 ∧ (numV : ℝ) < 3 * (2 : ℝ) ^ ((n + k) / 2) ∧
    numE ≤ 2 * (2 ^ ((n + k) / 2 + 1) - 2 ^ k - 1) ∧
    (numE : ℝ) < 4 * (2 : ℝ) ^ ((n + k) / 2) ∧
    2 * (numE : ℤ) - numV ≤ 5 * (2 : ℤ) ^ ((n + k) / 2) - 3 * (2 : ℤ) ^ k - 3 ∧
    2 * (numE : ℝ) - numV < 5 * (2 : ℝ) ^ ((n + k) / 2) ∧
    2 * (numE : ℝ) - numV + 1 < 5 * (2 : ℝ) ^ ((n + k) / 2) := by
  rw [show (n + k) / 2 = k₁ by omega]
  have hp2k : 2 ^ k ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2a : 1 ≤ 2 ^ k₁ := Nat.one_le_pow _ _ (by decide)
  have hpos1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by decide)
  rw [pow_succ 2 k] at hE0; rw [pow_succ 2 k₁]
  have h1 := Nat.cast_le (α := ℝ).mpr (show numV + 2 ^ k + 1 ≤ 3 * 2 ^ k₁ by omega)
  have h2 := Nat.cast_le (α := ℝ).mpr (show numE + 2 * 2 ^ k + 2 ≤ 4 * 2 ^ k₁ by omega)
  have h3 := Int.cast_le (R := ℝ).mpr hZ; push_cast at h1 h2 h3
  exact ⟨hV, by linarith, by omega, by linarith, hZ, by linarith, by linarith⟩

/-- **Repaired CSS Complexity Corollary (`eq:upVcss`, `eq:upEcss`, `eq:upcompcss`) for `T_X`**. -/
theorem cssX_minimal_complexity_bounds {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁)
    (hbal : Module.finrank (ZMod 2) C₁ = Module.finrank (ZMod 2) C₂)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual)) :
    let k := cssDim C₁ C₂
    T.numVertices ≤ 3 * 2 ^ ((n + k) / 2) - 2 ^ k - 1 ∧
    (T.numVertices : ℝ) < 3 * (2 : ℝ) ^ ((n + k) / 2) ∧
    T.numEdges ≤ 2 * (2 ^ ((n + k) / 2 + 1) - 2 ^ k - 1) ∧
    (T.numEdges : ℝ) < 4 * (2 : ℝ) ^ ((n + k) / 2) ∧
    2 * (T.numEdges : ℤ) - T.numVertices ≤
      5 * (2 : ℤ) ^ ((n + k) / 2) - 3 * (2 : ℤ) ^ k - 3 ∧
    2 * (T.numEdges : ℝ) - T.numVertices < 5 * (2 : ℝ) ^ ((n + k) / 2) ∧
    2 * (T.numEdges : ℝ) - T.numVertices + 1 < 5 * (2 : ℝ) ^ ((n + k) / 2) := by
  have hg := cssX_minimal_general_bounds C₁ C₂ hdual hMin
  have hsum := (cssDim_le hdual).1; have hdeq := cssDim_eq hdual
  simp only [hbal, ← two_mul, min_self, max_self, Nat.sub_self, le_refl, ↓reduceIte,
    zero_add] at hg hsum hdeq
  exact css_balanced_complexity_aux (hbal ▸ finrank_code_le C₁) hsum hdeq
    hg.1 hg.2.1 (by simpa using hg.2.2)

/-- **Repaired CSS Complexity Corollary (`eq:upVcss`, `eq:upEcss`, `eq:upcompcss`) for `T_Z`**. -/
theorem cssZ_minimal_complexity_bounds {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁)
    (hbal : Module.finrank (ZMod 2) C₁ = Module.finrank (ZMod 2) C₂)
    {T : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMin : T.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) :
    let k := cssDim C₁ C₂
    T.numVertices ≤ 3 * 2 ^ ((n + k) / 2) - 2 ^ k - 1 ∧
    (T.numVertices : ℝ) < 3 * (2 : ℝ) ^ ((n + k) / 2) ∧
    T.numEdges ≤ 2 * (2 ^ ((n + k) / 2 + 1) - 2 ^ k - 1) ∧
    (T.numEdges : ℝ) < 4 * (2 : ℝ) ^ ((n + k) / 2) ∧
    2 * (T.numEdges : ℤ) - T.numVertices ≤
      5 * (2 : ℤ) ^ ((n + k) / 2) - 3 * (2 : ℤ) ^ k - 3 ∧
    2 * (T.numEdges : ℝ) - T.numVertices < 5 * (2 : ℝ) ^ ((n + k) / 2) ∧
    2 * (T.numEdges : ℝ) - T.numVertices + 1 < 5 * (2 : ℝ) ^ ((n + k) / 2) := by
  have hg := cssZ_minimal_general_bounds C₁ C₂ hdual hMin
  have hsum := (cssDim_le hdual).1; have hdeq := cssDim_eq hdual
  simp only [hbal, ← two_mul, min_self, max_self, Nat.sub_self, le_refl, ↓reduceIte,
    zero_add] at hg hsum hdeq
  exact css_balanced_complexity_aux (hbal ▸ finrank_code_le C₁) hsum hdeq
    hg.1 hg.2.1 (by simpa using hg.2.2)

/-! ## 3. Unconditional Combined CSS Real Bounds and Comparison Ratios -/

private lemma quad_gap_sq_lt {d : ℕ} (hd : 1 ≤ d) : (4 * d + 10) ^ 2 < 100 * 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih => have := pow_succ 2 m; nlinarith

private lemma css_sum_real_upper {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T_X T_Z : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMinX : T_X.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual))
    (hMinZ : T_Z.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) :
    (2 * (T_X.numEdges : ℝ) - T_X.numVertices + 1) +
      (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices + 1) <
      10 * (2 : ℝ) ^ (((n + cssDim C₁ C₂ : ℕ) : ℝ) / 2) := by
  have hx := (cssX_minimal_general_bounds C₁ C₂ hdual hMinX).2.2
  have hz := (cssZ_minimal_general_bounds C₁ C₂ hdual hMinZ).2.2
  set k₁ := Module.finrank (ZMod 2) C₁; set k₂ := Module.finrank (ZMod 2) C₂
  set a := min k₁ k₂; set c := max k₁ k₂; set d := c - a; set k := cssDim C₁ C₂
  have hsumZ : (2 * (T_X.numEdges : ℤ) - T_X.numVertices + 1) +
      (2 * (T_Z.numEdges : ℤ) - T_Z.numVertices + 1) ≤
      ((4 * d + 10 : ℕ) : ℤ) * (2 : ℤ) ^ a - 6 * (2 : ℤ) ^ k - 4 := by
    have hadd := add_le_add hx hz
    by_cases h12 : k₁ ≤ k₂ <;> by_cases h21 : k₂ ≤ k₁
    · have h0 : d = 0 := by dsimp only [d, a, c]; omega
      simp only [h12, h21, h0, ↓reduceIte, zero_add] at hadd ⊢; push_cast at hadd ⊢; linarith
    · simp only [h12, h21, ↓reduceIte] at hadd; dsimp only [d] at *; push_cast at hadd ⊢; linarith
    · simp only [h12, h21, ↓reduceIte] at hadd; dsimp only [d] at *; push_cast at hadd ⊢; linarith
    · exact absurd (le_total k₁ k₂) (by simp [h12, h21])
  have hposk : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlt_a : (2 * (T_X.numEdges : ℝ) - T_X.numVertices + 1) +
      (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices + 1) < (4 * (d : ℝ) + 10) * (2 : ℝ) ^ a := by
    have hcast := Int.cast_le (R := ℝ).mpr hsumZ; push_cast at hcast; linarith
  have hnk : n + k = 2 * a + d := by have := (cssDim_le hdual).1; have := cssDim_eq hdual; omega
  have hrpow : (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) = (2 : ℝ) ^ a * (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rw [hnk, show ((2 * a + d : ℕ) : ℝ) / 2 = (a : ℝ) + (d : ℝ) / 2 by push_cast; ring,
      Real.rpow_add (by positivity : (0 : ℝ) < 2), Real.rpow_natCast]
  have hle_d : (4 * (d : ℝ) + 10) ≤ 10 * (2 : ℝ) ^ ((d : ℝ) / 2) := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · simp [hd0]
    · have h2d : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
          show ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
      have hnat : (((4 * d + 10) ^ 2 : ℕ) : ℝ) < ((100 * 2 ^ d : ℕ) : ℝ) := by
        exact_mod_cast quad_gap_sq_lt hd1
      have hsq : (4 * (d : ℝ) + 10) ^ 2 < (10 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, h2d]; push_cast at hnat ⊢; linarith
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) ((d : ℝ) / 2)]
  have hmul : (4 * (d : ℝ) + 10) * (2 : ℝ) ^ a ≤
      (10 * (2 : ℝ) ^ ((d : ℝ) / 2)) * (2 : ℝ) ^ a :=
    mul_le_mul_of_nonneg_right hle_d (by positivity)
  linarith [hlt_a.trans_le hmul, show (10 * (2 : ℝ) ^ ((d : ℝ) / 2)) * (2 : ℝ) ^ a =
    10 * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) by rw [hrpow]; ring]

private lemma card_n1_of_subgroup {m r : ℕ} {H' H : Subgroup (Fin 1 → Pauli1)}
    (hsub : H' ≤ H) (e : Fin m ≃ (↥H ⧸ H'.subgroupOf H))
    {T : Trellis.{u, 0} 1 (fun _ ↦ Pauli1)} (hMin : T.IsMinimalJoint (subgroupJointCode hsub e))
    (hcardH : Nat.card ↥H = 2 ^ r) :
    T.numVertices = 1 + m ∧ T.numEdges = 2 ^ r := by
  obtain ⟨iso⟩ := isMinimalJoint_subgroup_iso_canonical hsub e hMin
  have ⟨eV, _⟩ := hMin.1.2
  refine ⟨?_, ?_⟩
  · rw [trellis_numVertices_eq, Fin.sum_univ_two, hMin.1.1,
      show (1 : Fin 2) = Fin.last 1 from rfl,
      (Fintype.card_congr eV.symm).trans (Fintype.card_fin _)]
  · rw [trellis_numEdges_eq, Fin.sum_univ_one, ← trellisIso_card_E iso 0,
      jointCanonicalTrellis_subgroup_card_E, show Fin.castSucc (0 : Fin 1) = 0 from rfl,
      show (0 : Fin 1).succ = Fin.last 1 from rfl, pastDim_zero, futDim_last, add_zero,
      tsub_zero, finrank_phaseSubmodule_of_natCard hcardH]

private lemma css_sum_pos_of_pos {n : ℕ} (hn : 1 ≤ n) (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T_X T_Z : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMinX : T_X.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual))
    (hMinZ : T_Z.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) :
    0 < (2 * (T_X.numEdges : ℝ) - T_X.numVertices) +
      (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices) := by
  have hsumZ : (0 : ℤ) < (2 * (T_X.numEdges : ℤ) - T_X.numVertices) +
      (2 * (T_Z.numEdges : ℤ) - T_Z.numVertices) := by
    have ⟨h0X, _⟩ := cssX_minimal_card_endpoints C₁ C₂ hdual hMinX
    have ⟨h0Z, _⟩ := cssZ_minimal_card_endpoints C₁ C₂ hdual hMinZ
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · have ⟨hVX, hEX⟩ := card_n1_of_subgroup (cssStabilizerX_le_cssNormalizerX hdual)
        (cssXQuotientEquiv C₁ C₂ hdual) (cssJointCodeX_def C₁ C₂ hdual ▸ hMinX)
        (natCard_cssNormalizerX C₂)
      have ⟨hVZ, hEZ⟩ := card_n1_of_subgroup (cssStabilizerZ_le_cssNormalizerZ hdual)
        (cssZQuotientEquiv C₁ C₂ hdual) (cssJointCodeZ_def C₁ C₂ hdual ▸ hMinZ)
        (natCard_cssNormalizerZ C₁)
      have hk₁ := finrank_code_le C₁; have hk₂ := finrank_code_le C₂
      have h12 := (cssDim_le hdual).1; rw [hVX, hVZ, hEX, hEZ, cssDim_eq hdual]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk₁ with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk₂ with h2 | h2
      · rw [h1, h2] at h12; omega
      all_goals simp [h1, h2]
    · have hneX := nonempty_verts_of_subgroup (cssStabilizerX_le_cssNormalizerX hdual)
        (cssXQuotientEquiv C₁ C₂ hdual) (cssJointCodeX_def C₁ C₂ hdual ▸ hMinX.1)
      have hneZ := nonempty_verts_of_subgroup (cssStabilizerZ_le_cssNormalizerZ hdual)
        (cssZQuotientEquiv C₁ C₂ hdual) (cssJointCodeZ_def C₁ C₂ hdual ▸ hMinZ.1)
      have hX := two_numEdges_sub_numVertices_ge_of_reduced h0X
        (fun t ↦ (cssX_minimal_card_E_bounds C₁ C₂ hdual hMinX t).1) hneX
      have hZ := two_numEdges_sub_numVertices_ge_of_reduced h0Z
        (fun t ↦ (cssZ_minimal_card_E_bounds C₁ C₂ hdual hMinZ t).1) hneZ
      omega
  have := Int.cast_lt (R := ℝ).mpr hsumZ; push_cast at this; exact this

/-- **Unconditional CSS combined real bounds** for all CSS codes `(C₁, C₂)`. -/
theorem css_minimal_real_bounds {n : ℕ} (C₁ C₂ : LinearCode (ZMod 2) (Fin n))
    (hdual : C₂.euclideanDual ≤ C₁) {T_X T_Z : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMinX : T_X.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual))
    (hMinZ : T_Z.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) :
    let k := cssDim C₁ C₂
    (2 * (T_X.numEdges : ℝ) - T_X.numVertices) + (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices) <
      10 * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) ∧
    (2 * (T_X.numEdges : ℝ) - T_X.numVertices + 1) +
      (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices + 1) <
      10 * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) ∧
    (1 ≤ n → 0 < (2 * (T_X.numEdges : ℝ) - T_X.numVertices) +
      (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices)) :=
  let hup := css_sum_real_upper C₁ C₂ hdual hMinX hMinZ
  ⟨by linarith, hup, fun hn ↦ css_sum_pos_of_pos hn C₁ C₂ hdual hMinX hMinZ⟩

/-- **CSS decoding comparison ratios**: for `1 ≤ n` and any `(C₁, C₂)`, separate CSS
decoding beats `n * 2^(n+k)` by `> (n/10) * 2^((n+k)/2)` and `(11/3) * 2^(n+k)` by
`> (11/30) * 2^((n+k)/2)`. -/
theorem css_minimal_comparison_ratios {n : ℕ} (hn : 1 ≤ n)
    (C₁ C₂ : LinearCode (ZMod 2) (Fin n)) (hdual : C₂.euclideanDual ≤ C₁)
    {T_X T_Z : Trellis.{u, 0} n (fun _ ↦ Pauli1)}
    (hMinX : T_X.IsMinimalJoint (cssJointCodeX C₁ C₂ hdual))
    (hMinZ : T_Z.IsMinimalJoint (cssJointCodeZ C₁ C₂ hdual)) :
    let k := cssDim C₁ C₂
    ((n : ℝ) / 10) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) < ((n : ℝ) * (2 : ℝ) ^ (n + k)) /
      ((2 * (T_X.numEdges : ℝ) - T_X.numVertices) +
        (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices)) ∧
    ((n : ℝ) / 10) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) < ((n : ℝ) * (2 : ℝ) ^ (n + k)) /
      ((2 * (T_X.numEdges : ℝ) - T_X.numVertices + 1) +
        (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices + 1)) ∧
    (11 / 30 : ℝ) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) < ((11 / 3 : ℝ) * (2 : ℝ) ^ (n + k)) /
      ((2 * (T_X.numEdges : ℝ) - T_X.numVertices) +
        (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices)) ∧
    (11 / 30 : ℝ) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) < ((11 / 3 : ℝ) * (2 : ℝ) ^ (n + k)) /
      ((2 * (T_X.numEdges : ℝ) - T_X.numVertices + 1) +
        (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices + 1)) := by
  intro k
  have ⟨hlt1, hlt2, hposFn⟩ := css_minimal_real_bounds C₁ C₂ hdual hMinX hMinZ
  have hpos1 := hposFn hn
  have hpos2 : 0 < (2 * (T_X.numEdges : ℝ) - T_X.numVertices + 1) +
      (2 * (T_Z.numEdges : ℝ) - T_Z.numVertices + 1) := by linarith
  have hsq : (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ (n + k) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2),
      show (((n + k : ℕ) : ℝ) / 2) + (((n + k : ℕ) : ℝ) / 2) = ((n + k : ℕ) : ℝ) by ring,
      Real.rpow_natCast]
  have hratio : ∀ {c D : ℝ}, 0 < c → 0 < D → D < 10 * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) →
      (c / 10) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) < (c * (2 : ℝ) ^ (n + k)) / D := by
    intro c D hc hD hDlt; rw [lt_div_iff₀ hD]
    have hmul := mul_lt_mul_of_pos_left hDlt
      (by positivity : 0 < (c / 10) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2))
    linarith [show (c / 10) * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) *
      (10 * (2 : ℝ) ^ (((n + k : ℕ) : ℝ) / 2)) = c * (2 : ℝ) ^ (n + k) by
        rw [← hsq]; ring]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hratio hn_pos hpos1 hlt1, hratio hn_pos hpos2 hlt2, ?_, ?_⟩ <;>
    simpa only [show ((11 / 3 : ℝ) / 10) = 11 / 30 from by norm_num] using
      hratio (by norm_num : (0 : ℝ) < 11 / 3) (by assumption) (by assumption)

/-! ## 4. Sharpness Witnesses -/

/-- `fourQubitJointTOF` prefix trellis achieves equality in `eq:bound2` and `thm:complexity`. -/
theorem fourQubit_complexity_witness :
    let T := prefixTrellis (n := 4) (r := 4) (generatorTrellis fourQubitJointTOF)
    T.IsMinimalJoint (stabilizerJointCode fourQubitCode) ∧
    (∀ t : Fin 5, Fintype.card (T.V t) = min (4 ^ t.1) (4 ^ (4 + 2 - t.1))) ∧
    3 * T.numVertices = 5 * 2 ^ 6 - 2 ^ 4 - 1 ∧
    3 * T.numEdges = 4 * (2 ^ 7 - 2 ^ 4 - 1) ∧
    3 * (2 * (T.numEdges : ℤ) - T.numVertices) = 11 * (2 : ℤ) ^ 6 - 7 * (2 : ℤ) ^ 4 - 7 := by
  intro T; have hm := fourQubitJointTOF_isMinimalJoint
  refine ⟨hm.2.2.2.1, fun t ↦ ?_, by rw [hm.2.2.2.2.1]; decide,
    by rw [hm.2.2.2.2.2.1]; decide, ?_⟩
  · change Fintype.card ((generatorTrellis fourQubitJointTOF).V (Fin.castAdd 4 t)) = _
    rw [fourQubitJointTOF_layerCards t]; fin_cases t <;> decide
  · rw [hm.2.2.2.2.1, hm.2.2.2.2.2.1]; norm_num

/-- `fourEvenTrellisX` achieves equality in `eq:bound21`, `eq:upVcss`, `eq:upEcss`,
and `eq:upcompcss`. -/
theorem fourQubitCSS_complexity_witness :
    fourEvenTrellisX.IsMinimalJoint (cssJointCodeX fourEvenCode fourEvenCode fourEven_dual_le) ∧
    (∀ t : Fin 5, Fintype.card (fourEvenTrellisX.V t) =
      min (2 ^ t.1) (2 ^ (4 + cssDim fourEvenCode fourEvenCode - t.1))) ∧
    fourEvenTrellisX.numVertices = 3 * 2 ^ ((4 + cssDim fourEvenCode fourEvenCode) / 2) -
      2 ^ cssDim fourEvenCode fourEvenCode - 1 ∧
    fourEvenTrellisX.numEdges = 2 * (2 ^ ((4 + cssDim fourEvenCode fourEvenCode) / 2 + 1) -
      2 ^ cssDim fourEvenCode fourEvenCode - 1) ∧
    2 * (fourEvenTrellisX.numEdges : ℤ) - fourEvenTrellisX.numVertices =
      5 * (2 : ℤ) ^ ((4 + cssDim fourEvenCode fourEvenCode) / 2) -
        3 * (2 : ℤ) ^ cssDim fourEvenCode fourEvenCode - 3 ∧
    fourEvenTrellisX.numVertices = 19 ∧ fourEvenTrellisX.numEdges = 22 ∧
    2 * fourEvenTrellisX.numEdges - fourEvenTrellisX.numVertices = 25 := by
  have hm := fourEvenTrellisX_isMinimal; have hd := fourEven_cssDim
  refine ⟨hm.2.2.2.1, fun t ↦ ?_, by rw [hm.2.2.2.2.1, hd]; decide,
    by rw [hm.2.2.2.2.2.1, hd]; decide, ?_, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
  · rw [fourEvenTrellisX_layerCards t, hd]; fin_cases t <;> decide
  · rw [hm.2.2.2.2.1, hm.2.2.2.2.2.1, hd]; norm_num

/-! ## 5. Asymmetric `[8, 3]` / `[8, 5]` (`k = 0`) CSS Counterexample -/

private lemma prefixElim0_counts {n r : ℕ} (G : Fin r → Fin n → Pauli1)
    (hR : IsRestrictedTOF G (Fin.elim0 : Fin 0 → Fin n → Pauli1)) (nv ne : ℕ)
    (hv : (∑ t : Fin (n + 1), ∏ i : Fin (r + 0),
      if activeAt (extendPauliGenerator G Fin.elim0 i) ⟨t.1, by omega⟩ then 2 else 1) = nv)
    (he : (∑ t : Fin n, ∏ i : Fin (r + 0),
      ((atomicTrellis (extendPauliGenerator G Fin.elim0 i)).E (Fin.castAdd 0 t)).card) = ne) :
    let T := prefixTrellis (generatorTrellis (extendPauliGenerator G (Fin.elim0 : Fin 0 → _)))
    T.numVertices = nv ∧ T.numEdges = ne := by
  refine ⟨?_, ?_⟩
  · rw [trellis_numVertices_eq]
    change (∑ t : Fin (n + 1), Fintype.card (∀ i : Fin (r + 0),
      (atomicTrellis (extendPauliGenerator G Fin.elim0 i)).V ⟨t.1, by omega⟩)) = nv
    simpa only [Fintype.card_pi, card_atomicTrellis_V] using hv
  · rw [trellis_numEdges_eq]
    change (∑ t : Fin n, ((generatorTrellis
      (extendPauliGenerator G Fin.elim0)).E (Fin.castAdd 0 t)).card) = ne
    simpa only [card_generatorTrellis_E_of_isTOF
      (extendPauliGenerator_isTOF_of_isRestrictedTOF hR)] using he

/-- Parity/generator matrix of the `[8, 5]` binary linear code `asymEightC₂`. -/
@[expose] def asymEightH : Matrix (Fin 5) (Fin 8) (ZMod 2) :=
  ![![1, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 1]]

/-- Asymmetric `[8, 5]` binary linear code `C₂ = asymEightH.generatedBy`. -/
noncomputable def asymEightC₂ : LinearCode (ZMod 2) (Fin 8) := asymEightH.generatedBy
theorem asymEightC₂_def : asymEightC₂ = asymEightH.generatedBy := by rw [asymEightC₂]

/-- Asymmetric `[8, 3]` binary linear code `C₁ = C₂⊥`. -/
noncomputable def asymEightC₁ : LinearCode (ZMod 2) (Fin 8) := asymEightC₂.euclideanDual
theorem asymEightC₁_def : asymEightC₁ = asymEightC₂.euclideanDual := by rw [asymEightC₁]

theorem asymEight_dual_le : asymEightC₂.euclideanDual ≤ asymEightC₁ := le_rfl

private lemma asymEightH_isParityCheck : asymEightC₁.IsParityCheckMatrix asymEightH := by
  rw [asymEightC₁_def, asymEightC₂_def, ← Matrix.checkedBy_eq_euclideanDual_generatedBy]
  exact Matrix.isParityCheckMatrix_checkedBy asymEightH

private lemma asymEightH_rows_linearIndependent : LinearIndependent (ZMod 2) asymEightH.row := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  fin_cases i <;> [simpa [Fin.sum_univ_five, Matrix.row, asymEightH] using congrFun hc 0;
    simpa [Fin.sum_univ_five, Matrix.row, asymEightH] using congrFun hc 1;
    simpa [Fin.sum_univ_five, Matrix.row, asymEightH] using congrFun hc 2;
    simpa [Fin.sum_univ_five, Matrix.row, asymEightH] using congrFun hc 6;
    simpa [Fin.sum_univ_five, Matrix.row, asymEightH] using congrFun hc 7]

/-- Pure-$X$ stabilizer generator matrix `G(S_X)` for `asymEightC₁`. -/
@[expose] def asymEightGSX : Fin 5 → Fin 8 → Pauli1 :=
  ![![.X, .I, .I, .X, .I, .I, .I, .I], ![.I, .X, .I, .I, .X, .I, .I, .I],
    ![.I, .I, .X, .I, .I, .X, .I, .I], ![.I, .I, .I, .X, .I, .I, .X, .I],
    ![.I, .I, .I, .I, .X, .I, .I, .X]]

/-- Minimal $X$-coset multi-goal trellis of the asymmetric `[8, 3]`/`[8, 5]` CSS code. -/
noncomputable def asymEightTrellisX : Trellis.{0, 0} 8 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator asymEightGSX (Fin.elim0 : Fin 0 → _)))
theorem asymEightTrellisX_def : asymEightTrellisX =
    prefixTrellis (generatorTrellis
      (extendPauliGenerator asymEightGSX (Fin.elim0 : Fin 0 → _))) := by
  rw [asymEightTrellisX]

private lemma asymEight_isRTOF :
    IsRestrictedTOF asymEightGSX (Fin.elim0 : Fin 0 → Fin 8 → Pauli1) := by decide

/-- Counterexample showing single-trellis bounds fail when `k₁ ≠ k₂`: for `[8, 3]`/`[8, 5]`
(`k = 0`), `|V_X| = 38`, `|E_X| = 60`, and `2|E_X| - |V_X| = 82 > 80 = 5 * 2^((8 + 0)/2)`. -/
theorem asymEightZeroCSS_counterexample :
    Module.finrank (ZMod 2) asymEightC₁ = 3 ∧ Module.finrank (ZMod 2) asymEightC₂ = 5 ∧
    cssDim asymEightC₁ asymEightC₂ = 0 ∧
    asymEightTrellisX.IsMinimalJoint (cssJointCodeX asymEightC₁ asymEightC₂ asymEight_dual_le) ∧
    asymEightTrellisX.numVertices = 38 ∧ asymEightTrellisX.numEdges = 60 ∧
    2 * asymEightTrellisX.numEdges - asymEightTrellisX.numVertices = 82 ∧
    5 * 2 ^ ((8 + cssDim asymEightC₁ asymEightC₂) / 2) = 80 ∧
    5 * 2 ^ ((8 + cssDim asymEightC₁ asymEightC₂) / 2) <
      2 * asymEightTrellisX.numEdges - asymEightTrellisX.numVertices := by
  have hk2 : Module.finrank (ZMod 2) asymEightC₂ = 5 :=
    (LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy asymEightH)
      asymEightH_rows_linearIndependent).symm.trans (Fintype.card_fin 5)
  have hk1 : Module.finrank (ZMod 2) asymEightC₁ = 3 := by
    have hd := Submodule.finrank_add_finrank_euclideanDual asymEightC₂
    rw [Fintype.card_fin, hk2, ← asymEightC₁_def] at hd; omega
  have hk : cssDim asymEightC₁ asymEightC₂ = 0 := by rw [cssDim_eq asymEight_dual_le, hk1, hk2]
  have hS : Subgroup.closure (Set.range asymEightGSX) = cssStabilizerX asymEightC₁ := by
    rw [show asymEightGSX = fun i ↦ cssXVec (asymEightH.row i) from by
      ext i j; fin_cases i <;> fin_cases j <;> decide]
    exact (cssStabilizerX_eq_closure_rows asymEightH_isParityCheck).symm
  have hm := prefixExtendGenerator_cssX_isMinimal.{0} asymEightC₁ asymEightC₂ asymEight_dual_le
    asymEightGSX (Fin.elim0 : Fin 0 → Fin 8 → Pauli1) asymEight_isRTOF hS
    (fun j ↦ Fin.elim0 j) (fun _ _ _ ↦ Subsingleton.elim _ _) hk.symm
  have ⟨hnV, hnE⟩ := prefixElim0_counts asymEightGSX asymEight_isRTOF 38 60 (by decide) (by decide)
  rw [← asymEightTrellisX_def] at hnV hnE
  exact ⟨hk1, hk2, hk, hm.2.2.2.1, hnV, hnE, by omega, by rw [hk]; decide, by rw [hk]; omega⟩

/-! ## 6. Symmetric Self-Dual `[4, 2, 2]` (`k = 0`) Ratio-Gap Counterexample -/

/-- Parity-check matrix `[[1, 1, 0, 0], [0, 0, 1, 1]]` of the self-dual `[4, 2, 2]` code. -/
@[expose] def symFourH : Matrix (Fin 2) (Fin 4) (ZMod 2) := ![![1, 1, 0, 0], ![0, 0, 1, 1]]

/-- Symmetric self-dual `[4, 2, 2]` binary linear code `Matrix.checkedBy symFourH`. -/
noncomputable def symFourCode : LinearCode (ZMod 2) (Fin 4) := Matrix.checkedBy symFourH
theorem symFourCode_def : symFourCode = Matrix.checkedBy symFourH := by rw [symFourCode]

private lemma symFourH_isParityCheck : symFourCode.IsParityCheckMatrix symFourH :=
  symFourCode_def ▸ Matrix.isParityCheckMatrix_checkedBy symFourH

theorem symFour_dual_le : symFourCode.euclideanDual ≤ symFourCode := by
  rw [symFourCode_def]; nth_rw 1 [Matrix.checkedBy_eq_euclideanDual_generatedBy]
  rw [Submodule.euclideanDual_euclideanDual, Matrix.generatedBy_le_checkedBy_iff, symFourH]
  decide

private lemma symFourH_rows_linearIndependent : LinearIndependent (ZMod 2) symFourH.row := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  fin_cases i <;> [simpa [Fin.sum_univ_two, Matrix.row, symFourH] using congrFun hc 0;
    simpa [Fin.sum_univ_two, Matrix.row, symFourH] using congrFun hc 2]

/-- Pure-$X$ stabilizer generator matrix `G(S_X)` of `symFourCode`. -/
@[expose] def symFourGSX : Fin 2 → Fin 4 → Pauli1 := ![![.X, .X, .I, .I], ![.I, .I, .X, .X]]

/-- Pure-$Z$ stabilizer generator matrix `G(S_Z)` of `symFourCode`. -/
@[expose] def symFourGSZ : Fin 2 → Fin 4 → Pauli1 := ![![.Z, .Z, .I, .I], ![.I, .I, .Z, .Z]]

/-- Full `[[4, 0]]` stabilizer generator matrix `G_S` in restricted TOF. -/
@[expose] def symFourGS : Fin 4 → Fin 4 → Pauli1 :=
  ![![.X, .X, .I, .I], ![.Z, .Z, .I, .I], ![.I, .I, .X, .X], ![.I, .I, .Z, .Z]]

/-- Minimal $X$-coset multi-goal trellis of the `[4, 2, 2]` self-dual CSS code (`k = 0`). -/
noncomputable def symFourTrellisX : Trellis.{0, 0} 4 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator symFourGSX (Fin.elim0 : Fin 0 → _)))
theorem symFourTrellisX_def : symFourTrellisX =
    prefixTrellis (generatorTrellis
      (extendPauliGenerator symFourGSX (Fin.elim0 : Fin 0 → _))) := by
  rw [symFourTrellisX]

/-- Minimal $Z$-coset multi-goal trellis of the `[4, 2, 2]` self-dual CSS code (`k = 0`). -/
noncomputable def symFourTrellisZ : Trellis.{0, 0} 4 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator symFourGSZ (Fin.elim0 : Fin 0 → _)))
theorem symFourTrellisZ_def : symFourTrellisZ =
    prefixTrellis (generatorTrellis
      (extendPauliGenerator symFourGSZ (Fin.elim0 : Fin 0 → _))) := by
  rw [symFourTrellisZ]

/-- Minimal joint multi-goal trellis of the `[4, 0]` self-dual CSS stabilizer code. -/
noncomputable def symFourTrellis : Trellis.{0, 0} 4 (fun _ ↦ Pauli1) :=
  prefixTrellis (generatorTrellis (extendPauliGenerator symFourGS (Fin.elim0 : Fin 0 → _)))
theorem symFourTrellis_def : symFourTrellis =
    prefixTrellis (generatorTrellis
      (extendPauliGenerator symFourGS (Fin.elim0 : Fin 0 → _))) := by
  rw [symFourTrellis]

private lemma symFour_presents_of_k_zero {k : ℕ} (C : StabilizerCode 4 k) (hk0 : k = 0)
    {hL_mem : ∀ j : Fin 0, (Fin.elim0 j : Fin 4 → Pauli1) ∈ C.N_group}
    {hL_indep : ∀ b₁ b₂ : Fin 0 → Bool,
      cosetWordProd Fin.elim0 b₁ * cosetWordProd Fin.elim0 b₂ ∈ C.S_group → b₁ = b₂}
    {hcard : Nat.card (↥C.N_group ⧸ C.S_group.subgroupOf C.N_group) = 2 ^ 0}
    (hP : symFourTrellis.PresentsJointCode (subgroupJointCode C.S_group_le_N_group
      (logicalGeneratorsEquiv Fin.elim0 hL_mem hL_indep hcard))) :
    symFourTrellis.PresentsJointCode (stabilizerJointCode C) := by
  subst hk0
  exact (presentsJointCode_subgroupJointCode_congr C.S_group_le_N_group
    (logicalGeneratorsEquiv Fin.elim0 hL_mem hL_indep hcard) (stabilizerQuotientEquiv C)).mp hP

/-- Counterexample showing the joint-to-CSS complexity ratio equals
`21 / 18 < (11 / 30) * 2 ^ ((4 + 0) / 2)` for the symmetric `[4, 2, 2]` CSS code (`k = 0`). -/
theorem symFourZeroCSS_ratio_counterexample :
    let C := cssStabilizerCode symFourCode symFourCode symFour_dual_le
    Module.finrank (ZMod 2) symFourCode = 2 ∧ cssDim symFourCode symFourCode = 0 ∧
    symFourTrellisX.IsMinimalJoint (cssJointCodeX symFourCode symFourCode symFour_dual_le) ∧
    symFourTrellisZ.IsMinimalJoint (cssJointCodeZ symFourCode symFourCode symFour_dual_le) ∧
    symFourTrellis.IsMinimalJoint (stabilizerJointCode C) ∧
    symFourTrellisX.numVertices = 7 ∧ symFourTrellisX.numEdges = 8 ∧
    2 * symFourTrellisX.numEdges - symFourTrellisX.numVertices = 9 ∧
    symFourTrellisZ.numVertices = 7 ∧ symFourTrellisZ.numEdges = 8 ∧
    2 * symFourTrellisZ.numEdges - symFourTrellisZ.numVertices = 9 ∧
    symFourTrellis.numVertices = 11 ∧ symFourTrellis.numEdges = 16 ∧
    2 * symFourTrellis.numEdges - symFourTrellis.numVertices = 21 ∧
    (2 * (symFourTrellis.numEdges : ℝ) - symFourTrellis.numVertices) /
      ((2 * (symFourTrellisX.numEdges : ℝ) - symFourTrellisX.numVertices) +
        (2 * (symFourTrellisZ.numEdges : ℝ) - symFourTrellisZ.numVertices)) = 21 / 18 ∧
    (2 * (symFourTrellis.numEdges : ℝ) - symFourTrellis.numVertices) /
      ((2 * (symFourTrellisX.numEdges : ℝ) - symFourTrellisX.numVertices) +
        (2 * (symFourTrellisZ.numEdges : ℝ) - symFourTrellisZ.numVertices)) <
      (11 / 30 : ℝ) * (2 : ℝ) ^ (((4 + cssDim symFourCode symFourCode : ℕ) : ℝ) / 2) := by
  intro C
  have hk_sym : Module.finrank (ZMod 2) symFourCode = 2 := by
    have hcard := LinearCode.card_eq_card_sub_finrank_of_isParityCheckMatrix_of_linearIndependent
      symFourH_isParityCheck symFourH_rows_linearIndependent
    have := Submodule.finrank_le symFourCode
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this hcard; omega
  have hdim0 : cssDim symFourCode symFourCode = 0 := by rw [cssDim_eq symFour_dual_le, hk_sym]
  have hSX : Subgroup.closure (Set.range symFourGSX) = cssStabilizerX symFourCode := by
    rw [show symFourGSX = fun i ↦ cssXVec (symFourH.row i) from by
      ext i j; fin_cases i <;> fin_cases j <;> decide]
    exact (cssStabilizerX_eq_closure_rows symFourH_isParityCheck).symm
  have hSZ : Subgroup.closure (Set.range symFourGSZ) = cssStabilizerZ symFourCode := by
    rw [show symFourGSZ = fun i ↦ cssZVec (symFourH.row i) from by
      ext i j; fin_cases i <;> fin_cases j <;> decide]
    exact (cssStabilizerZ_eq_closure_rows symFourH_isParityCheck).symm
  have hS_full : Subgroup.closure (Set.range symFourGS) = C.S_group := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_cssStabilizerCode_S_group_iff]
      have hx : ∀ j : Fin 2, cssXVec (symFourH.row j) ∈ cssStabilizerX symFourCode := fun j ↦
        hSX ▸ Subgroup.subset_closure ⟨j, by fin_cases j <;> ext s <;> fin_cases s <;> decide⟩
      have hz : ∀ j : Fin 2, cssZVec (symFourH.row j) ∈ cssStabilizerZ symFourCode := fun j ↦
        hSZ ▸ Subgroup.subset_closure ⟨j, by fin_cases j <;> ext s <;> fin_cases s <;> decide⟩
      fin_cases i
      · exact ⟨_, hx 0, 1, (cssStabilizerZ _).one_mem, by ext s; fin_cases s <;> decide⟩
      · exact ⟨1, (cssStabilizerX _).one_mem, _, hz 0, by ext s; fin_cases s <;> decide⟩
      · exact ⟨_, hx 1, 1, (cssStabilizerZ _).one_mem, by ext s; fin_cases s <;> decide⟩
      · exact ⟨1, (cssStabilizerX _).one_mem, _, hz 1, by ext s; fin_cases s <;> decide⟩
    · rintro e he; obtain ⟨x, hx, z, hz, rfl⟩ := mem_cssStabilizerCode_S_group_iff.mp he
      have hX : cssStabilizerX symFourCode ≤ Subgroup.closure (Set.range symFourGS) := by
        rw [← hSX, Subgroup.closure_le]; rintro _ ⟨j, rfl⟩
        fin_cases j <;> [exact Subgroup.subset_closure ⟨0, rfl⟩;
          exact Subgroup.subset_closure ⟨2, rfl⟩]
      have hZ : cssStabilizerZ symFourCode ≤ Subgroup.closure (Set.range symFourGS) := by
        rw [← hSZ, Subgroup.closure_le]; rintro _ ⟨j, rfl⟩
        fin_cases j <;> [exact Subgroup.subset_closure ⟨1, rfl⟩;
          exact Subgroup.subset_closure ⟨3, rfl⟩]
      exact Subgroup.mul_mem _ (hX hx) (hZ hz)
  have hRX : IsRestrictedTOF symFourGSX (Fin.elim0 : Fin 0 → Fin 4 → Pauli1) := by decide
  have hRZ : IsRestrictedTOF symFourGSZ (Fin.elim0 : Fin 0 → Fin 4 → Pauli1) := by decide
  have hRF : IsRestrictedTOF symFourGS (Fin.elim0 : Fin 0 → Fin 4 → Pauli1) := by decide
  have hmX := prefixExtendGenerator_cssX_isMinimal.{0} symFourCode symFourCode symFour_dual_le
    symFourGSX (Fin.elim0 : Fin 0 → Fin 4 → Pauli1) hRX hSX
    (fun j ↦ Fin.elim0 j) (fun _ _ _ ↦ Subsingleton.elim _ _) hdim0.symm
  have hmZ := prefixExtendGenerator_cssZ_isMinimal.{0} symFourCode symFourCode symFour_dual_le
    symFourGSZ (Fin.elim0 : Fin 0 → Fin 4 → Pauli1) hRZ hSZ
    (fun j ↦ Fin.elim0 j) (fun _ _ _ ↦ Subsingleton.elim _ _) hdim0.symm
  have hmF := prefixExtendGenerator_isMinimal_of_isRestrictedTOF.{0} C.S_group_le_N_group
    symFourGS (Fin.elim0 : Fin 0 → Fin 4 → Pauli1) hRF hS_full
    (fun j ↦ Fin.elim0 j) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (by rw [C.natCard_quotient_N_S, hdim0])
  have hMinF : symFourTrellis.IsMinimalJoint (stabilizerJointCode C) :=
    (isMinimalJoint_bundle.{0, 0, 0} (symFour_presents_of_k_zero C hdim0 hmF.2.2.1)
      hmF.1 hmF.2.1).1
  have ⟨hnVX, hnEX⟩ := prefixElim0_counts symFourGSX hRX 7 8 (by decide) (by decide)
  have ⟨hnVZ, hnEZ⟩ := prefixElim0_counts symFourGSZ hRZ 7 8 (by decide) (by decide)
  have ⟨hnVF, hnEF⟩ := prefixElim0_counts symFourGS hRF 11 16 (by decide) (by decide)
  rw [← symFourTrellisX_def] at hnVX hnEX
  rw [← symFourTrellisZ_def] at hnVZ hnEZ
  rw [← symFourTrellis_def] at hnVF hnEF
  have hratio_eq : (2 * (symFourTrellis.numEdges : ℝ) - symFourTrellis.numVertices) /
      ((2 * (symFourTrellisX.numEdges : ℝ) - symFourTrellisX.numVertices) +
        (2 * (symFourTrellisZ.numEdges : ℝ) - symFourTrellisZ.numVertices)) = 21 / 18 := by
    rw [hnVX, hnEX, hnVZ, hnEZ, hnVF, hnEF]; norm_num
  have hrhs : (2 : ℝ) ^ (((4 + cssDim symFourCode symFourCode : ℕ) : ℝ) / 2) = 4 := by
    rw [hdim0]; norm_num
  refine ⟨hk_sym, hdim0, hmX.2.2.2.1, hmZ.2.2.2.1, hMinF, hnVX, hnEX, by omega, hnVZ, hnEZ,
    by omega, hnVF, hnEF, by omega, hratio_eq, ?_⟩
  rw [hratio_eq, hrhs]; norm_num

end Papers.arxiv_2410_07897
end
