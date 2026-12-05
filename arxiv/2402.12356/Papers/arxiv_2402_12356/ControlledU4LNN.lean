module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Zindorf, Sougato Bose, "All You Need is
   pi: Quantum Computing with Hermitian Gates", arXiv:2402.12356,
   https://arxiv.org/abs/2402.12356, DOI: https://doi.org/10.22331/q-2025-12-02-1925. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12356.ControlledU4
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear Nearest-Neighbour Controlled-`U(4)` Circuits (Section 3.1, Lemmas 10–11)

This module formalizes the LNN connectivity extensions of Section 3.1 (`main.tex:839-923`) of
Ben Zindorf and Sougato Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*
(`arXiv:2402.12356`):

## Main results

* `Papers.arxiv_2402_12356.cnot_cnot_eq_lnn`: the 3-CNOT LNN identity (`qc:a2a2lnn`).
* `Papers.arxiv_2402_12356.lem_CU4_LNN_top`: Lemma 10 (`lem:CU4_LNN_top`) — exact `13`-CNOT
  LNN implementation of `[V]^c_{t₁, t₂}` when the control qubit is `c = 0` or `c = 2`.
* `Papers.arxiv_2402_12356.cnot_mul_swap_eq`, `Papers.arxiv_2402_12356.swap_mul_cnot_eq`:
  the 2-CNOT SWAP-merging identities (`main.tex:894-919`).
* `Papers.arxiv_2402_12356.lem_CU4_LNN_mid`: Lemma 11 (`lem:CU4_LNN_mid`) — exact `13`-CNOT
  LNN implementation of `[V]^c_{t₁, t₂}` when the control qubit is `c = 1`.

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
-/

public section

open Matrix Complex Real
open scoped Matrix

namespace Papers.arxiv_2402_12356

private lemma fin3_cases_lnn {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (j : Fin 3) : j = c ∨ j = t₁ ∨ j = t₂ := by
  fin_cases c <;> fin_cases t₁ <;> fin_cases t₂ <;> fin_cases j <;> simp_all

/-- Entry formula for `cnotAt a b hab` on `Fin 3 → Bool`. -/
private lemma cnotAt_apply_fin3 {a b : Fin 3} (hab : a ≠ b) (y x : Fin 3 → Bool) :
    (cnotAt a b hab).val y x = if y = Function.update x b (x b ^^ x a) then 1 else 0 := by
  rw [cnotAt_eq_place2, place2_apply, Cslib.Quantum.Gate.cnot_apply]
  have hiff : ((∀ j : Fin 3, j ≠ a → j ≠ b → y j = x j) ∧
      ![y a, y b] = Function.update ![x a, x b] 1 (![x a, x b] 1 ^^ ![x a, x b] 0)) ↔
      y = Function.update x b (x b ^^ x a) := by
    constructor
    · rintro ⟨hoff, h2'⟩
      have hya : y a = x a := by simpa using congrFun h2' 0
      have hyb : y b = (x b ^^ x a) := by simpa using congrFun h2' 1
      funext j
      by_cases hjb : j = b
      · subst hjb; simp [hyb]
      · rw [Function.update_of_ne hjb]
        by_cases hja : j = a
        · subst hja; exact hya
        · exact hoff j hja hjb
    · intro heq; subst heq
      refine ⟨fun j _ hjb => Function.update_of_ne hjb _ _, ?_⟩
      funext k; fin_cases k <;> simp [hab]
  by_cases h1 : ∀ j : Fin 3, j ≠ a → j ≠ b → y j = x j
  · by_cases h2' : ![y a, y b] = Function.update ![x a, x b] 1 (x b ^^ x a)
    · have h2'' : ![y a, y b] =
          Function.update ![x a, x b] 1 (![x a, x b] 1 ^^ ![x a, x b] 0) := h2'
      simp [eq_true h1, eq_true h2', eq_true (hiff.mp ⟨h1, h2''⟩)]
    · have h2'' : ¬![y a, y b] =
          Function.update ![x a, x b] 1 (![x a, x b] 1 ^^ ![x a, x b] 0) := h2'
      simp [eq_true h1, eq_false h2', eq_false (fun h => h2'' (hiff.mpr h).2)]
  · simp [eq_false h1, eq_false (fun h => h1 (hiff.mpr h).1)]

/-- `cnotAt` is an involution on `Fin 3`. -/
theorem cnotAt_mul_self {a b : Fin 3} (hab : a ≠ b) :
    cnotAt a b hab * cnotAt a b hab = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single (Function.update x b (x b ^^ x a))]
  · rw [cnotAt_apply_fin3 hab, cnotAt_apply_fin3 hab]
    have hsq : Function.update (Function.update x b (x b ^^ x a)) b
        (Function.update x b (x b ^^ x a) b ^^ Function.update x b (x b ^^ x a) a) = x := by
      funext j; by_cases hjb : j = b
      · subst hjb
        simp only [Function.update_self, Function.update_of_ne hab]
        cases x a <;> cases x j <;> rfl
      · simp [hjb]
    rw [hsq]
    change (if y = x then (1 : ℂ) else 0) * (if _ then 1 else 0) =
      (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x
    rw [Matrix.one_apply]; simp
  · intro z _ hne
    rw [cnotAt_apply_fin3 hab z x]; simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact 3-CNOT LNN identity (`qc:a2a2lnn`, `main.tex:854-864`):
`CNOT(c→t₁) · CNOT(c→t₂) = CNOT(t₁→t₂) · CNOT(c→t₁) · CNOT(t₁→t₂)`. -/
theorem cnot_cnot_eq_lnn {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂) :
    cnotAt c t₁ h₁ * cnotAt c t₂ h₂ =
      cnotAt t₁ t₂ h₁₂ * cnotAt c t₁ h₁ * cnotAt t₁ t₂ h₁₂ := by
  have hmul_perm (f g : (Fin 3 → Bool) → (Fin 3 → Bool))
      (M N : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
      (hM : ∀ y x, M y x = if y = f x then 1 else 0)
      (hN : ∀ y x, N y x = if y = g x then 1 else 0) :
      ∀ y x, (M * N) y x = if y = f (g x) then 1 else 0 := by
    intro y x
    rw [Matrix.mul_apply, Finset.sum_eq_single (g x)]
    · simp [hM, hN]
    · intro z _ hne; simp [hN, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_assoc]
  rw [hmul_perm (fun z => Function.update z t₁ (z t₁ ^^ z c))
      (fun z => Function.update z t₂ (z t₂ ^^ z c)) _ _
      (cnotAt_apply_fin3 h₁) (cnotAt_apply_fin3 h₂)]
  rw [hmul_perm (fun z => Function.update z t₂ (z t₂ ^^ z t₁))
      (fun z => Function.update (Function.update z t₂ (z t₂ ^^ z t₁)) t₁
        (Function.update z t₂ (z t₂ ^^ z t₁) t₁ ^^ Function.update z t₂ (z t₂ ^^ z t₁) c))
      _ _ (cnotAt_apply_fin3 h₁₂)
      (hmul_perm _ _ _ _ (cnotAt_apply_fin3 h₁) (cnotAt_apply_fin3 h₁₂))]
  have heq_fn :
      Function.update (Function.update x t₂ (x t₂ ^^ x c)) t₁
        (Function.update x t₂ (x t₂ ^^ x c) t₁ ^^ Function.update x t₂ (x t₂ ^^ x c) c) =
      Function.update
        (Function.update (Function.update x t₂ (x t₂ ^^ x t₁)) t₁
          (Function.update x t₂ (x t₂ ^^ x t₁) t₁ ^^ Function.update x t₂ (x t₂ ^^ x t₁) c))
        t₂
        (Function.update (Function.update x t₂ (x t₂ ^^ x t₁)) t₁
          (Function.update x t₂ (x t₂ ^^ x t₁) t₁ ^^ Function.update x t₂ (x t₂ ^^ x t₁) c) t₂ ^^
         Function.update (Function.update x t₂ (x t₂ ^^ x t₁)) t₁
          (Function.update x t₂ (x t₂ ^^ x t₁) t₁ ^^
            Function.update x t₂ (x t₂ ^^ x t₁) c) t₁) := by
    funext j
    rcases fin3_cases_lnn h₁ h₂ h₁₂ j with rfl | rfl | rfl
    · simp [h₁, h₂]
    · simp [h₂, h₁₂]
    · simp only [Function.update_self, Function.update_of_ne h₁₂.symm, Function.update_of_ne h₂,
        Function.update_of_ne h₁₂]
      cases x c <;> cases x t₁ <;> cases x j <;> rfl
  rw [heq_fn]

/-- Exact 3-CNOT LNN snippet implementing `[Π(v_a)]^c_{t₁} · [Π(v_b)]^c_{t₂}` (`qc:a2a2lnn`). -/
private noncomputable def doubleCrpiLNNSnippet {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (_h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) {va vb : Fin 3 → ℝ} (hva : IsUnitVec va) (hvb : IsUnitVec vb) :
    Cslib.Quantum.Circuit 3 :=
  let hMa := (midpointAxes_nonempty hva isUnitVec_eX).choose_spec
  let hMb := (midpointAxes_nonempty hvb isUnitVec_eX).choose_spec
  [mkGate1 t₁ (piRotGate hMa.1), mkGate1 t₂ (piRotGate hMb.1),
   mkCNOT t₁ t₂ h₁₂, mkCNOT c t₁ h₁, mkCNOT t₁ t₂ h₁₂,
   mkGate1 t₁ (piRotGate hMa.1), mkGate1 t₂ (piRotGate hMb.1)]

private lemma doubleCrpiLNNSnippet_matrix {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) {va vb : Fin 3 → ℝ} (hva : IsUnitVec va) (hvb : IsUnitVec vb) :
    (doubleCrpiLNNSnippet h₁ h₂ h₁₂ hva hvb).matrix =
      ctrl1 c t₁ h₁ (piRotGate hva) * ctrl1 c t₂ h₂ (piRotGate hvb) := by
  let hMa := (midpointAxes_nonempty hva isUnitVec_eX).choose_spec
  let hMb := (midpointAxes_nonempty hvb isUnitVec_eX).choose_spec
  have ha : ctrl1 c t₁ h₁ (piRotGate hva) =
      place1 t₁ (piRotGate hMa.1) * cnotAt c t₁ h₁ * place1 t₁ (piRotGate hMa.1) :=
    ctrl1_piRot_eq_midpoint_conj c t₁ h₁ hva
  have hb : ctrl1 c t₂ h₂ (piRotGate hvb) =
      place1 t₂ (piRotGate hMb.1) * cnotAt c t₂ h₂ * place1 t₂ (piRotGate hMb.1) :=
    ctrl1_piRot_eq_midpoint_conj c t₂ h₂ hvb
  have hcomm_cnot1 :
      cnotAt c t₁ h₁ * place1 t₂ (piRotGate hMb.1) =
        place1 t₂ (piRotGate hMb.1) * cnotAt c t₁ h₁ := by
    rw [← ctrl1_not_eq_cnotAt]
    exact ctrl1_place1_comm h₁ h₂ h₁₂ Cslib.Quantum.Gate.not (piRotGate hMb.1)
  have hcomm_cnot2 :
      place1 t₁ (piRotGate hMa.1) * cnotAt c t₂ h₂ =
        cnotAt c t₂ h₂ * place1 t₁ (piRotGate hMa.1) := by
    rw [← ctrl1_not_eq_cnotAt]
    exact (ctrl1_place1_comm h₂ h₁ h₁₂.symm Cslib.Quantum.Gate.not (piRotGate hMa.1)).symm
  simp only [doubleCrpiLNNSnippet, Cslib.Quantum.Circuit.matrix_cons,
    Cslib.Quantum.Circuit.matrix_nil, one_mul, mkGate1_matrix, mkCNOT_matrix]
  rw [ha, hb]
  calc _ = place1 t₁ (piRotGate hMa.1) * place1 t₂ (piRotGate hMb.1) *
          (cnotAt t₁ t₂ h₁₂ * cnotAt c t₁ h₁ * cnotAt t₁ t₂ h₁₂) *
          place1 t₁ (piRotGate hMa.1) * place1 t₂ (piRotGate hMb.1) := by
          simp only [mul_assoc]
          rw [← mul_assoc (place1 t₂ (piRotGate hMb.1)) (place1 t₁ (piRotGate hMa.1)),
            place1_comm h₁₂.symm]
          simp only [mul_assoc]
    _ = place1 t₁ (piRotGate hMa.1) * place1 t₂ (piRotGate hMb.1) *
          (cnotAt c t₁ h₁ * cnotAt c t₂ h₂) *
          place1 t₁ (piRotGate hMa.1) * place1 t₂ (piRotGate hMb.1) := by
          rw [← cnot_cnot_eq_lnn h₁ h₂ h₁₂]
    _ = place1 t₁ (piRotGate hMa.1) * cnotAt c t₁ h₁ *
          (place1 t₂ (piRotGate hMb.1) * place1 t₁ (piRotGate hMa.1)) *
          cnotAt c t₂ h₂ * place1 t₂ (piRotGate hMb.1) := by
          simp only [mul_assoc]
          rw [← mul_assoc (place1 t₂ (piRotGate hMb.1)) (cnotAt c t₁ h₁), ← hcomm_cnot1,
            mul_assoc (cnotAt c t₁ h₁) (place1 t₂ (piRotGate hMb.1)),
            ← mul_assoc (cnotAt c t₂ h₂) (place1 t₁ (piRotGate hMa.1)), ← hcomm_cnot2,
            ← mul_assoc (place1 t₂ (piRotGate hMb.1)) (place1 t₁ (piRotGate hMa.1))]
          simp only [mul_assoc]
    _ = place1 t₁ (piRotGate hMa.1) * cnotAt c t₁ h₁ * place1 t₁ (piRotGate hMa.1) *
          (place1 t₂ (piRotGate hMb.1) * cnotAt c t₂ h₂ * place1 t₂ (piRotGate hMb.1)) := by
          rw [place1_comm h₁₂.symm]; simp only [mul_assoc]

private lemma doubleCrpiLNNSnippet_uses {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) {va vb : Fin 3 → ℝ} (hva : IsUnitVec va) (hvb : IsUnitVec vb) :
    UsesOnlySingleQubitAndCNOT (doubleCrpiLNNSnippet h₁ h₂ h₁₂ hva hvb) := by
  intro g hg
  simp only [doubleCrpiLNNSnippet, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (isCNOTGate_mkCNOT t₁ t₂ h₁₂)
  · exact Or.inr (isCNOTGate_mkCNOT c t₁ h₁)
  · exact Or.inr (isCNOTGate_mkCNOT t₁ t₂ h₁₂)
  · exact Or.inl rfl
  · exact Or.inl rfl

private lemma doubleCrpiLNNSnippet_cnotCount {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) {va vb : Fin 3 → ℝ} (hva : IsUnitVec va) (hvb : IsUnitVec vb) :
    cnotCount (doubleCrpiLNNSnippet h₁ h₂ h₁₂ hva hvb) = 3 := by
  simp only [doubleCrpiLNNSnippet, cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
    not_isCNOTGate_mkGate1, ↓reduceIte]

private lemma doubleCrpiLNNSnippet_isLNN {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂)
    (h₁₂ : t₁ ≠ t₂) (hadj1 : Int.natAbs ((c : ℤ) - (t₁ : ℤ)) = 1)
    (hadj2 : Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)) = 1)
    {va vb : Fin 3 → ℝ} (hva : IsUnitVec va) (hvb : IsUnitVec vb) :
    IsLNN (doubleCrpiLNNSnippet h₁ h₂ h₁₂ hva hvb) := by
  intro g hg
  simp only [doubleCrpiLNNSnippet, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, hadj2⟩
  · exact Or.inr ⟨rfl, hadj1⟩
  · exact Or.inr ⟨rfl, hadj2⟩
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Entrywise formula for `swapGate`. -/
private lemma swapGate_entry (y x : Fin 2 → Bool) :
    swapGate.val y x = if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  have h : swapGate.val y x = if y = (fun i => x (1 - i)) then 1 else 0 :=
    Cslib.Quantum.Gate.ofPerm_apply _ y x
  rw [h]
  refine if_congr ?_ rfl rfl
  simp [funext_iff, Fin.forall_fin_two]

/-- Target-swap identity: `[V]^c_{t₁, t₂} = [SWAP · V · SWAP]^c_{t₂, t₁}`. -/
theorem ctrl2_swap_targets {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) :
    ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V =
      ctrl2 c t₂ t₁ h₂ h₁ h₁₂.symm (swapGate * V * swapGate) := by
  have hswap_entry (y x : Fin 2 → Bool) :
      swapGate.val y x = if y = ![x 1, x 0] then 1 else 0 := by
    rw [swapGate_entry]
    have hiff : (y 0 = x 1 ∧ y 1 = x 0) ↔ y = ![x 1, x 0] := by
      simp [funext_iff, Fin.forall_fin_two]
    exact if_congr hiff rfl rfl
  have hswapVswap (y x : Fin 2 → Bool) :
      (swapGate * V * swapGate).val y x = V.val ![y 1, y 0] ![x 1, x 0] := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_single ![x 1, x 0]]
    · rw [Matrix.mul_apply, Finset.sum_eq_single ![y 1, y 0]]
      · have h1 : ![![y 1, y 0] 1, ![y 1, y 0] 0] = y := by
          funext i; fin_cases i <;> rfl
        rw [hswap_entry, hswap_entry, h1]; simp
      · intro z _ hne
        have hnot : y ≠ ![z 1, z 0] := by
          intro h; apply hne; funext i; fin_cases i
          · exact (congrFun h 1).symm
          · exact (congrFun h 0).symm
        simp [hswap_entry, hnot]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro z _ hne; simp [hswap_entry, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  apply Subtype.ext; ext y x
  rw [ctrl2_apply h₁ h₂ h₁₂ V y x, ctrl2_apply h₂ h₁ h₁₂.symm (swapGate * V * swapGate) y x]
  by_cases hc : y c = x c
  · simp only [eq_true hc, ↓reduceIte]
    cases x c
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact if_congr and_comm rfl rfl
    · simp only [↓reduceIte, hswapVswap]
      have hy : ![![y t₂, y t₁] 1, ![y t₂, y t₁] 0] = ![y t₁, y t₂] := by
        funext i; fin_cases i <;> rfl
      have hx : ![![x t₂, x t₁] 1, ![x t₂, x t₁] 0] = ![x t₁, x t₂] := by
        funext i; fin_cases i <;> rfl
      rw [hy, hx]
  · simp [hc]

/-- Core adjacent-order case of Lemma 10 (`|c - t₁| = 1 ∧ |t₁ - t₂| = 1`). -/
private lemma lem_CU4_LNN_top_adj {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (hadj1 : Int.natAbs ((c : ℤ) - (t₁ : ℤ)) = 1)
    (hadj2 : Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)) = 1)
    (V : Cslib.Quantum.Gate 2) :
    ∃ C : Cslib.Quantum.Circuit 3,
      UsesOnlySingleQubitAndCNOT C ∧ IsLNN C ∧ cnotCount C = 13 ∧
      C.matrix = ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V := by
  obtain ⟨ϕ, U₁, U₂, v₁, v₂, v₃, v₄, v₅, v₆, v₇,
    hv₁, hv₂, hv₃, hv₄, hv₅, hv₆, hv₇, _, _, _, _, _, hV⟩ := lem_SU4_pi_rot V
  let gU₁ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₁.1, U₁.2.1⟩
  let gU₂ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₂.1, U₂.2.1⟩
  have hadj2' : Int.natAbs ((t₂ : ℤ) - (t₁ : ℤ)) = 1 := by
    rw [show (t₂ : ℤ) - (t₁ : ℤ) = -((t₁ : ℤ) - (t₂ : ℤ)) by ring, Int.natAbs_neg]; exact hadj2
  let C : Cslib.Quantum.Circuit 3 :=
    doubleCrpiLNNSnippet h₁ h₂ h₁₂ hv₁ hv₂ ++
    [mkGate1 t₂ gU₂, mkGate1 t₁ gU₁, mkGate1 c (phaseGateU ϕ)] ++
    crpiSnippet t₁ t₂ h₁₂ (Real.pi / 2) isUnitVec_eY ++
    doubleCrpiLNNSnippet h₁ h₂ h₁₂ hv₃ hv₄ ++
    crpi0Snippet t₂ t₁ h₁₂.symm isUnitVec_eZ ++
    crpi0Snippet c t₁ h₁ hv₅ ++
    [mkCNOT t₁ t₂ h₁₂, mkGate1 t₂ gU₂⁻¹, mkGate1 t₁ gU₁⁻¹] ++
    doubleCrpiLNNSnippet h₁ h₂ h₁₂ hv₆ hv₇
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact doubleCrpiLNNSnippet_uses h₁ h₂ h₁₂ hv₁ hv₂ g h
    · rcases h with rfl | rfl | rfl <;> exact Or.inl rfl
    · exact crpiSnippet_uses t₁ t₂ h₁₂ (Real.pi / 2) isUnitVec_eY g h
    · exact doubleCrpiLNNSnippet_uses h₁ h₂ h₁₂ hv₃ hv₄ g h
    · exact crpi0Snippet_uses t₂ t₁ h₁₂.symm isUnitVec_eZ g h
    · exact crpi0Snippet_uses c t₁ h₁ hv₅ g h
    · rcases h with rfl | rfl | rfl
      · exact Or.inr (isCNOTGate_mkCNOT t₁ t₂ h₁₂)
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact doubleCrpiLNNSnippet_uses h₁ h₂ h₁₂ hv₆ hv₇ g h
  · intro g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact doubleCrpiLNNSnippet_isLNN h₁ h₂ h₁₂ hadj1 hadj2 hv₁ hv₂ g h
    · rcases h with rfl | rfl | rfl <;> exact Or.inl rfl
    · exact crpiSnippet_isLNN t₁ t₂ h₁₂ hadj2 (Real.pi / 2) isUnitVec_eY g h
    · exact doubleCrpiLNNSnippet_isLNN h₁ h₂ h₁₂ hadj1 hadj2 hv₃ hv₄ g h
    · exact crpi0Snippet_isLNN t₂ t₁ h₁₂.symm hadj2' isUnitVec_eZ g h
    · exact crpi0Snippet_isLNN c t₁ h₁ hadj1 hv₅ g h
    · rcases h with rfl | rfl | rfl
      · exact Or.inr ⟨rfl, hadj2⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact doubleCrpiLNNSnippet_isLNN h₁ h₂ h₁₂ hadj1 hadj2 hv₆ hv₇ g h
  · simp only [C, cnotCount_append, doubleCrpiLNNSnippet_cnotCount, crpi0Snippet_cnotCount,
      crpiSnippet_cnotCount]
    simp only [cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
      not_isCNOTGate_mkGate1, ↓reduceIte]
  · simp only [C, circuit_matrix_append, Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_nil, one_mul, mkGate1_matrix, mkCNOT_matrix,
      doubleCrpiLNNSnippet_matrix, crpi0Snippet_matrix, crpiSnippet_matrix]
    rw [← cu4A2AOperator_eq_ctrl2 h₁ h₂ h₁₂ V ϕ U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ hV]
    simp only [cu4A2AOperator_eq_prod, mul_assoc]
    rfl

/-- **Lemma 10 (`lem:CU4_LNN_top`, `main.tex:841-867`)**: Any `[V]^c_{t₁, t₂}` (`V ∈ U(4)`) over
three neighbouring qubits can be implemented in LNN architecture using `13` CNOT gates if the
control qubit `c` is the first (`c = 0`) or the last (`c = 2`) qubit. -/
theorem lem_CU4_LNN_top {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (hc : c = 0 ∨ c = 2) (V : Cslib.Quantum.Gate 2) :
    ∃ C : Cslib.Quantum.Circuit 3,
      UsesOnlySingleQubitAndCNOT C ∧ IsLNN C ∧ cnotCount C = 13 ∧
      C.matrix = ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V := by
  by_cases ht1 : t₁ = 1
  · have hadj1 : Int.natAbs ((c : ℤ) - (t₁ : ℤ)) = 1 := by
      rcases hc with rfl | rfl <;> subst ht1 <;> decide
    have hadj2 : Int.natAbs ((t₁ : ℤ) - (t₂ : ℤ)) = 1 := by
      rcases hc with rfl | rfl <;> subst ht1 <;> fin_cases t₂ <;> simp_all
    exact lem_CU4_LNN_top_adj h₁ h₂ h₁₂ hadj1 hadj2 V
  · have ht2 : t₂ = 1 := by
      rcases hc with rfl | rfl <;> fin_cases t₁ <;> fin_cases t₂ <;> simp_all
    have hadj1 : Int.natAbs ((c : ℤ) - (t₂ : ℤ)) = 1 := by
      rcases hc with rfl | rfl <;> subst ht2 <;> decide
    have hadj2 : Int.natAbs ((t₂ : ℤ) - (t₁ : ℤ)) = 1 := by
      rcases hc with rfl | rfl <;> subst ht2 <;> fin_cases t₁ <;> simp_all
    obtain ⟨C, huse, hlnn, hcnt, hmat⟩ :=
      lem_CU4_LNN_top_adj h₂ h₁ h₁₂.symm hadj1 hadj2 (swapGate * V * swapGate)
    refine ⟨C, huse, hlnn, hcnt, hmat.trans (ctrl2_swap_targets h₁ h₂ h₁₂ V).symm⟩

/-! ### SWAP-Merging Identities & Lemma 11 (`lem:CU4_LNN_mid`, `main.tex:869-922`) -/

/-- Basis-state permutation swapping wires `a` and `b`. -/
private def swapFn (a b : Fin 3) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  Function.update (Function.update x a (x b)) b (x a)

/-- Exact entry formula for `swapAt a b hab` on `Fin 3 → Bool`. -/
private lemma swapAt_apply_eq {a b : Fin 3} (hab : a ≠ b) (y x : Fin 3 → Bool) :
    (swapAt a b hab).val y x = if y = swapFn a b x then 1 else 0 := by
  rw [swapAt_eq_place2, place2_apply, swapGate_entry]
  have hiff : ((∀ j : Fin 3, j ≠ a → j ≠ b → y j = x j) ∧ y a = x b ∧ y b = x a) ↔
      y = swapFn a b x := by
    constructor
    · rintro ⟨hoff, hya, hyb⟩
      funext j
      by_cases hjb : j = b
      · subst hjb; simp [swapFn, hyb]
      · simp only [swapFn, Function.update_of_ne hjb]
        by_cases hja : j = a
        · subst hja; simp [hya]
        · rw [Function.update_of_ne hja]; exact hoff j hja hjb
    · intro heq; subst heq
      refine ⟨fun j hja hjb => ?_, ?_, ?_⟩
      · simp [swapFn, hja, hjb]
      · simp [swapFn, hab]
      · simp [swapFn]
  by_cases h1 : ∀ j : Fin 3, j ≠ a → j ≠ b → y j = x j
  · by_cases h2 : y a = x b ∧ y b = x a
    · simp [eq_true h1, eq_true h2, eq_true (hiff.mp ⟨h1, h2⟩)]
    · simp [eq_true h1, eq_false h2, eq_false (fun h => h2 (hiff.mpr h).2)]
  · simp [eq_false h1, eq_false (fun h => h1 (hiff.mpr h).1)]

private lemma swapFn_invol {a b : Fin 3} (hab : a ≠ b) (x : Fin 3 → Bool) :
    swapFn a b (swapFn a b x) = x := by
  funext j
  by_cases hjb : j = b
  · subst hjb; simp [swapFn, hab]
  · by_cases hja : j = a
    · subst hja; simp [swapFn, hab]
    · simp [swapFn, hja, hjb]

private lemma swapFn_a {a b : Fin 3} (hab : a ≠ b) (x : Fin 3 → Bool) :
    swapFn a b x a = x b := by
  simp [swapFn, hab]

private lemma swapFn_b {a b : Fin 3} (x : Fin 3 → Bool) :
    swapFn a b x b = x a := by
  simp [swapFn]

private lemma swapFn_other {a b j : Fin 3} (hja : j ≠ a) (hjb : j ≠ b) (x : Fin 3 → Bool) :
    swapFn a b x j = x j := by
  simp [swapFn, hja, hjb]

private lemma swapAt_mul_apply {a b : Fin 3} (hab : a ≠ b)
    (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (y x : Fin 3 → Bool) :
    ((swapAt a b hab).val * M) y x = M (swapFn a b y) x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapFn a b y)]
  · rw [swapAt_apply_eq hab, swapFn_invol hab]; simp
  · intro z _ hne
    rw [swapAt_apply_eq hab]
    have hnot : y ≠ swapFn a b z := fun h => hne (by rw [h, swapFn_invol hab])
    simp [hnot]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma mul_swapAt_apply {a b : Fin 3} (hab : a ≠ b)
    (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (y x : Fin 3 → Bool) :
    (M * (swapAt a b hab).val) y x = M y (swapFn a b x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapFn a b x)]
  · rw [swapAt_apply_eq hab]; simp
  · intro z _ hne
    rw [swapAt_apply_eq hab]; simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- `swapAt a b` is an involution. -/
theorem swapAt_mul_self {a b : Fin 3} (hab : a ≠ b) :
    swapAt a b hab * swapAt a b hab = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, swapAt_mul_apply hab, swapAt_apply_eq hab]
  change (if swapFn a b y = swapFn a b x then (1 : ℂ) else 0) =
    (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x
  rw [Matrix.one_apply]
  exact if_congr
    ⟨fun h => by rw [← swapFn_invol hab y, h, swapFn_invol hab], fun h => by subst h; rfl⟩
    rfl rfl

/-- Conjugating `[V]^{t₁}_{c, t₂}` by `SWAP(t₁, c)` yields `[V]^c_{t₁, t₂}` (`main.tex:873-881`). -/
theorem ctrl2_swap_ctrl_tgt1 {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (V : Cslib.Quantum.Gate 2) :
    swapAt t₁ c h₁.symm * ctrl2 t₁ c t₂ h₁.symm h₁₂ h₂ V * swapAt t₁ c h₁.symm =
      ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_swapAt_apply h₁.symm, swapAt_mul_apply h₁.symm,
    ctrl2_apply h₁.symm h₁₂ h₂ V, ctrl2_apply h₁ h₂ h₁₂ V]
  simp only [swapFn_a h₁.symm, swapFn_b, swapFn_other h₁₂.symm h₂.symm]

/-- Commuting a single-qubit gate through `SWAP`:
`place1 b U * swapAt a b = swapAt a b * place1 a U`. -/
theorem place1_swap_comm {a b : Fin 3} (hab : a ≠ b) (U : Cslib.Quantum.Gate 1) :
    place1 b U * swapAt a b hab = swapAt a b hab * place1 a U := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_swapAt_apply hab, swapAt_mul_apply hab,
    place1_apply, place1_apply]
  have hiff : (∀ j : Fin 3, j ≠ b → y j = swapFn a b x j) ↔
      (∀ j : Fin 3, j ≠ a → swapFn a b y j = x j) := by
    constructor <;> intro h j hj
    · by_cases hjb : j = b
      · subst hjb; rw [swapFn_b]; have := h a hab; rwa [swapFn_a hab] at this
      · rw [swapFn_other hj hjb]; have := h j hjb; rwa [swapFn_other hj hjb] at this
    · by_cases hja : j = a
      · subst hja; rw [swapFn_a hab]; have := h b hab.symm; rwa [swapFn_b] at this
      · rw [swapFn_other hja hj]; have := h j hja; rwa [swapFn_other hja hj] at this
  simp only [swapFn_b, swapFn_a hab]
  exact if_congr hiff rfl rfl

/-- Reverse direction of `place1_swap_comm`:
`place1 a U * swapAt a b = swapAt a b * place1 b U`. -/
theorem place1_swap_comm' {a b : Fin 3} (hab : a ≠ b) (U : Cslib.Quantum.Gate 1) :
    place1 a U * swapAt a b hab = swapAt a b hab * place1 b U := by
  calc place1 a U * swapAt a b hab
    _ = swapAt a b hab * (swapAt a b hab * place1 a U) * swapAt a b hab := by
          rw [← mul_assoc, swapAt_mul_self hab, one_mul]
    _ = swapAt a b hab * place1 b U * (swapAt a b hab * swapAt a b hab) := by
          rw [← place1_swap_comm hab U]; simp only [mul_assoc]
    _ = swapAt a b hab * place1 b U := by rw [swapAt_mul_self hab, mul_one]

/-- Commuting a controlled gate on `(a, d)` through `SWAP(a, b)`:
`ctrl1 a d U * swapAt a b = swapAt a b * ctrl1 b d U`. -/
theorem ctrl1_swap_comm {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (U : Cslib.Quantum.Gate 1) :
    ctrl1 a d had U * swapAt a b hab = swapAt a b hab * ctrl1 b d hbd U := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_swapAt_apply hab, swapAt_mul_apply hab,
    ctrl1_eq_multiCtrl, ctrl1_eq_multiCtrl, multiCtrl_apply, multiCtrl_apply]
  have hiff : (∀ j : Fin 3, j ≠ d → y j = swapFn a b x j) ↔
      (∀ j : Fin 3, j ≠ d → swapFn a b y j = x j) := by
    constructor <;> intro h j hj
    · by_cases hja : j = a
      · subst hja; rw [swapFn_a hab]; have := h b hbd; rwa [swapFn_b] at this
      · by_cases hjb : j = b
        · subst hjb; rw [swapFn_b]; have := h a had; rwa [swapFn_a hab] at this
        · rw [swapFn_other hja hjb]; have := h j hj; rwa [swapFn_other hja hjb] at this
    · by_cases hja : j = a
      · subst hja; rw [swapFn_a hab]; have := h b hbd; rwa [swapFn_b] at this
      · by_cases hjb : j = b
        · subst hjb; rw [swapFn_b]; have := h a had; rwa [swapFn_a hab] at this
        · rw [swapFn_other hja hjb]; have := h j hj; rwa [swapFn_other hja hjb] at this
  simp only [Finset.mem_singleton, forall_eq, swapFn_a hab, swapFn_other had.symm hbd.symm]
  exact if_congr hiff rfl rfl

/-- Reverse direction of `ctrl1_swap_comm`:
`ctrl1 b d U * swapAt a b = swapAt a b * ctrl1 a d U`. -/
theorem ctrl1_swap_comm' {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (U : Cslib.Quantum.Gate 1) :
    ctrl1 b d hbd U * swapAt a b hab = swapAt a b hab * ctrl1 a d had U := by
  calc ctrl1 b d hbd U * swapAt a b hab
    _ = swapAt a b hab * (swapAt a b hab * ctrl1 b d hbd U) * swapAt a b hab := by
          rw [← mul_assoc, swapAt_mul_self hab, one_mul]
    _ = swapAt a b hab * ctrl1 a d had U * (swapAt a b hab * swapAt a b hab) := by
          rw [← ctrl1_swap_comm hab had hbd U]; simp only [mul_assoc]
    _ = swapAt a b hab * ctrl1 a d had U := by rw [swapAt_mul_self hab, mul_one]

/-- First 2-CNOT SWAP-merging identity (`main.tex:894-907`):
`CNOT(a→b) · SWAP(a, b) = CNOT(b→a) · CNOT(a→b)`. -/
theorem cnot_mul_swap_eq {a b : Fin 3} (hab : a ≠ b) :
    cnotAt a b hab * swapAt a b hab = cnotAt b a hab.symm * cnotAt a b hab := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_swapAt_apply hab, cnotAt_apply_fin3 hab,
    Matrix.mul_apply, Finset.sum_eq_single (Function.update x b (x b ^^ x a))]
  · rw [cnotAt_apply_fin3 hab.symm, cnotAt_apply_fin3 hab]
    simp only [↓reduceIte, mul_one]
    have heq : Function.update (swapFn a b x) b (swapFn a b x b ^^ swapFn a b x a) =
        Function.update (Function.update x b (x b ^^ x a)) a
          (Function.update x b (x b ^^ x a) a ^^ Function.update x b (x b ^^ x a) b) := by
      funext j
      by_cases hja : j = a
      · subst hja
        simp only [swapFn, Function.update_self, Function.update_of_ne hab]
        cases x j <;> cases x b <;> rfl
      · by_cases hjb : j = b
        · subst hjb
          simp only [swapFn, Function.update_self, Function.update_of_ne hab,
            Function.update_of_ne hab.symm]
          cases x a <;> cases x j <;> rfl
        · simp [swapFn, hja, hjb]
    rw [heq]
  · intro z _ hne; rw [cnotAt_apply_fin3 hab]; simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Second 2-CNOT SWAP-merging identity (`main.tex:911-919`):
`SWAP(a, b) · CNOT(a→b) = CNOT(a→b) · CNOT(b→a)`. -/
theorem swap_mul_cnot_eq {a b : Fin 3} (hab : a ≠ b) :
    swapAt a b hab * cnotAt a b hab = cnotAt a b hab * cnotAt b a hab.symm := by
  have h1 := cnot_mul_swap_eq hab
  have h1' : (cnotAt a b hab * swapAt a b hab) * (swapAt a b hab * cnotAt a b hab) = 1 := by
    calc (cnotAt a b hab * swapAt a b hab) * (swapAt a b hab * cnotAt a b hab)
      _ = cnotAt a b hab * (swapAt a b hab * swapAt a b hab) * cnotAt a b hab := by
            simp only [mul_assoc]
      _ = 1 := by rw [swapAt_mul_self hab, mul_one, cnotAt_mul_self hab]
  have h2' :
      (cnotAt b a hab.symm * cnotAt a b hab) * (cnotAt a b hab * cnotAt b a hab.symm) = 1 := by
    calc (cnotAt b a hab.symm * cnotAt a b hab) * (cnotAt a b hab * cnotAt b a hab.symm)
      _ = cnotAt b a hab.symm * (cnotAt a b hab * cnotAt a b hab) * cnotAt b a hab.symm := by
            simp only [mul_assoc]
      _ = 1 := by rw [cnotAt_mul_self hab, mul_one, cnotAt_mul_self hab.symm]
  rw [h1] at h1'
  exact mul_left_cancel (h1'.trans h2'.symm)

/-- **Lemma 11 (`lem:CU4_LNN_mid`, `main.tex:869-922`)**: Any `[V]^c_{t₁, t₂}` (`V ∈ U(4)`) over
three neighbouring qubits can be implemented in LNN architecture using `13` CNOT gates if the
control qubit `c` is the central qubit (`c = 1`). -/
theorem lem_CU4_LNN_mid {c t₁ t₂ : Fin 3} (h₁ : c ≠ t₁) (h₂ : c ≠ t₂) (h₁₂ : t₁ ≠ t₂)
    (hc : c = 1) (V : Cslib.Quantum.Gate 2) :
    ∃ C : Cslib.Quantum.Circuit 3,
      UsesOnlySingleQubitAndCNOT C ∧ IsLNN C ∧ cnotCount C = 13 ∧
      C.matrix = ctrl2 c t₁ t₂ h₁ h₂ h₁₂ V := by
  have hadj1 : Int.natAbs ((t₁ : ℤ) - (c : ℤ)) = 1 := by
    subst hc; fin_cases t₁ <;> simp_all
  have hadj1' : Int.natAbs ((c : ℤ) - (t₁ : ℤ)) = 1 := by
    rw [show (c : ℤ) - (t₁ : ℤ) = -((t₁ : ℤ) - (c : ℤ)) by ring, Int.natAbs_neg]; exact hadj1
  have hadj2 : Int.natAbs ((c : ℤ) - (t₂ : ℤ)) = 1 := by
    subst hc; fin_cases t₂ <;> simp_all
  have hadj2' : Int.natAbs ((t₂ : ℤ) - (c : ℤ)) = 1 := by
    rw [show (t₂ : ℤ) - (c : ℤ) = -((c : ℤ) - (t₂ : ℤ)) by ring, Int.natAbs_neg]; exact hadj2
  obtain ⟨ϕ, U₁, U₂, v₁, v₂, v₃, v₄, v₅, v₆, v₇,
    hv₁, hv₂, hv₃, hv₄, hv₅, hv₆, hv₇, _, _, _, _, _, hV⟩ := lem_SU4_pi_rot V
  let gU₁ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₁.1, U₁.2.1⟩
  let gU₂ : Cslib.Quantum.Gate 1 := gate1OfUnitary ⟨U₂.1, U₂.2.1⟩
  let hM1 := (midpointAxes_nonempty hv₁ isUnitVec_eX).choose_spec
  let hM6 := (midpointAxes_nonempty hv₆ isUnitVec_eX).choose_spec
  let C : Cslib.Quantum.Circuit 3 :=
    crpi0Snippet c t₂ h₂ hv₂ ++
    [mkGate1 t₁ (piRotGate hM1.1), mkCNOT t₁ c h₁.symm, mkCNOT c t₁ h₁,
      mkGate1 c (piRotGate hM1.1),
      mkGate1 t₂ gU₂, mkGate1 c gU₁, mkGate1 t₁ (phaseGateU ϕ)] ++
    crpiSnippet c t₂ h₂ (Real.pi / 2) isUnitVec_eY ++
    doubleCrpiLNNSnippet h₁.symm h₁₂ h₂ hv₃ hv₄ ++
    crpi0Snippet t₂ c h₂.symm isUnitVec_eZ ++
    crpi0Snippet t₁ c h₁.symm hv₅ ++
    [mkCNOT c t₂ h₂, mkGate1 t₂ gU₂⁻¹, mkGate1 c gU₁⁻¹,
      mkGate1 c (piRotGate hM6.1), mkCNOT c t₁ h₁, mkCNOT t₁ c h₁.symm,
      mkGate1 t₁ (piRotGate hM6.1)] ++
    crpi0Snippet c t₂ h₂ hv₇
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact crpi0Snippet_uses c t₂ h₂ hv₂ g h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (isCNOTGate_mkCNOT t₁ c h₁.symm)
      · exact Or.inr (isCNOTGate_mkCNOT c t₁ h₁)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact crpiSnippet_uses c t₂ h₂ (Real.pi / 2) isUnitVec_eY g h
    · exact doubleCrpiLNNSnippet_uses h₁.symm h₁₂ h₂ hv₃ hv₄ g h
    · exact crpi0Snippet_uses t₂ c h₂.symm isUnitVec_eZ g h
    · exact crpi0Snippet_uses t₁ c h₁.symm hv₅ g h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (isCNOTGate_mkCNOT c t₂ h₂)
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (isCNOTGate_mkCNOT c t₁ h₁)
      · exact Or.inr (isCNOTGate_mkCNOT t₁ c h₁.symm)
      · exact Or.inl rfl
    · exact crpi0Snippet_uses c t₂ h₂ hv₇ g h
  · intro g hg
    simp only [C, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact crpi0Snippet_isLNN c t₂ h₂ hadj2 hv₂ g h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hadj1⟩
      · exact Or.inr ⟨rfl, hadj1'⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    · exact crpiSnippet_isLNN c t₂ h₂ hadj2 (Real.pi / 2) isUnitVec_eY g h
    · exact doubleCrpiLNNSnippet_isLNN h₁.symm h₁₂ h₂ hadj1 hadj2 hv₃ hv₄ g h
    · exact crpi0Snippet_isLNN t₂ c h₂.symm hadj2' isUnitVec_eZ g h
    · exact crpi0Snippet_isLNN t₁ c h₁.symm hadj1 hv₅ g h
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨rfl, hadj2⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, hadj1'⟩
      · exact Or.inr ⟨rfl, hadj1⟩
      · exact Or.inl rfl
    · exact crpi0Snippet_isLNN c t₂ h₂ hadj2 hv₇ g h
  · simp only [C, cnotCount_append, doubleCrpiLNNSnippet_cnotCount, crpi0Snippet_cnotCount,
      crpiSnippet_cnotCount]
    simp only [cnotCount_cons, cnotCount_nil, isCNOTGate_mkCNOT,
      not_isCNOTGate_mkGate1, ↓reduceIte]
  · have hmergeR :
        place1 c (piRotGate hM1.1) * cnotAt c t₁ h₁ * cnotAt t₁ c h₁.symm *
          place1 t₁ (piRotGate hM1.1) =
        ctrl1 t₁ c h₁.symm (piRotGate hv₁) * swapAt t₁ c h₁.symm := by
      have hcrpi : ctrl1 t₁ c h₁.symm (piRotGate hv₁) =
          place1 c (piRotGate hM1.1) * cnotAt t₁ c h₁.symm * place1 c (piRotGate hM1.1) :=
        ctrl1_piRot_eq_midpoint_conj t₁ c h₁.symm hv₁
      rw [hcrpi]
      calc place1 c (piRotGate hM1.1) * cnotAt c t₁ h₁ * cnotAt t₁ c h₁.symm *
            place1 t₁ (piRotGate hM1.1)
        _ = place1 c (piRotGate hM1.1) * (cnotAt c t₁ h₁ * cnotAt t₁ c h₁.symm) *
              place1 t₁ (piRotGate hM1.1) := by simp only [mul_assoc]
        _ = place1 c (piRotGate hM1.1) * cnotAt t₁ c h₁.symm *
              (swapAt t₁ c h₁.symm * place1 t₁ (piRotGate hM1.1)) := by
              rw [← cnot_mul_swap_eq h₁.symm]; simp only [mul_assoc]
        _ = place1 c (piRotGate hM1.1) * cnotAt t₁ c h₁.symm * place1 c (piRotGate hM1.1) *
              swapAt t₁ c h₁.symm := by
              rw [← place1_swap_comm h₁.symm]; simp only [mul_assoc]
    have hmergeL :
        place1 t₁ (piRotGate hM6.1) * cnotAt t₁ c h₁.symm * cnotAt c t₁ h₁ *
          place1 c (piRotGate hM6.1) =
        swapAt t₁ c h₁.symm * ctrl1 t₁ c h₁.symm (piRotGate hv₆) := by
      have hcrpi : ctrl1 t₁ c h₁.symm (piRotGate hv₆) =
          place1 c (piRotGate hM6.1) * cnotAt t₁ c h₁.symm * place1 c (piRotGate hM6.1) :=
        ctrl1_piRot_eq_midpoint_conj t₁ c h₁.symm hv₆
      rw [hcrpi]
      calc place1 t₁ (piRotGate hM6.1) * cnotAt t₁ c h₁.symm * cnotAt c t₁ h₁ *
            place1 c (piRotGate hM6.1)
        _ = place1 t₁ (piRotGate hM6.1) * (cnotAt t₁ c h₁.symm * cnotAt c t₁ h₁) *
              place1 c (piRotGate hM6.1) := by simp only [mul_assoc]
        _ = (place1 t₁ (piRotGate hM6.1) * swapAt t₁ c h₁.symm) * cnotAt t₁ c h₁.symm *
              place1 c (piRotGate hM6.1) := by
              rw [← swap_mul_cnot_eq h₁.symm]; simp only [mul_assoc]
        _ = swapAt t₁ c h₁.symm *
              (place1 c (piRotGate hM6.1) * cnotAt t₁ c h₁.symm *
                place1 c (piRotGate hM6.1)) := by
              rw [place1_swap_comm' h₁.symm]; simp only [mul_assoc]
    have hsw2 : ctrl1 t₁ t₂ h₁₂ (piRotGate hv₂) * swapAt t₁ c h₁.symm =
        swapAt t₁ c h₁.symm * ctrl1 c t₂ h₂ (piRotGate hv₂) :=
      ctrl1_swap_comm h₁.symm h₁₂ h₂ (piRotGate hv₂)
    have hsw7 : ctrl1 c t₂ h₂ (piRotGate hv₇) * swapAt t₁ c h₁.symm =
        swapAt t₁ c h₁.symm * ctrl1 t₁ t₂ h₁₂ (piRotGate hv₇) :=
      ctrl1_swap_comm' h₁.symm h₁₂ h₂ (piRotGate hv₇)
    have hcomm67 :
        ctrl1 t₁ t₂ h₁₂ (piRotGate hv₇) * ctrl1 t₁ c h₁.symm (piRotGate hv₆) =
          ctrl1 t₁ c h₁.symm (piRotGate hv₆) * ctrl1 t₁ t₂ h₁₂ (piRotGate hv₇) :=
      (ctrl1_ctrl1_same_ctrl_comm h₁.symm h₁₂ h₂ (piRotGate hv₆) (piRotGate hv₇)).symm
    simp only [C, circuit_matrix_append, Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_nil, one_mul, mkGate1_matrix, mkCNOT_matrix,
      doubleCrpiLNNSnippet_matrix, crpi0Snippet_matrix, crpiSnippet_matrix]
    rw [← ctrl2_swap_ctrl_tgt1 h₁ h₂ h₁₂ V,
      ← cu4A2AOperator_eq_ctrl2 h₁.symm h₁₂ h₂ V ϕ U₁ U₂ hv₁ hv₂ hv₃ hv₄ hv₅ hv₆ hv₇ hV,
      cu4A2AOperator_eq_prod]
    calc _ = ctrl1 c t₂ h₂ (piRotGate hv₇) *
          (place1 t₁ (piRotGate hM6.1) * cnotAt t₁ c h₁.symm * cnotAt c t₁ h₁ *
            place1 c (piRotGate hM6.1)) *
          place1 c gU₁⁻¹ * place1 t₂ gU₂⁻¹ * cnotAt c t₂ h₂ *
          ctrl1 t₁ c h₁.symm (piRotGate hv₅) *
          ctrl1 t₂ c h₂.symm (piRotGate isUnitVec_eZ) *
          ctrl1 t₁ c h₁.symm (piRotGate hv₃) * ctrl1 t₁ t₂ h₁₂ (piRotGate hv₄) *
          ctrl1 c t₂ h₂ (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
          place1 t₁ (phaseGateU ϕ) * place1 c gU₁ * place1 t₂ gU₂ *
          (place1 c (piRotGate hM1.1) * cnotAt c t₁ h₁ * cnotAt t₁ c h₁.symm *
            place1 t₁ (piRotGate hM1.1)) *
          ctrl1 c t₂ h₂ (piRotGate hv₂) := by
          simp only [mul_assoc]
      _ = (ctrl1 c t₂ h₂ (piRotGate hv₇) * swapAt t₁ c h₁.symm) *
            ctrl1 t₁ c h₁.symm (piRotGate hv₆) *
            place1 c gU₁⁻¹ * place1 t₂ gU₂⁻¹ * cnotAt c t₂ h₂ *
            ctrl1 t₁ c h₁.symm (piRotGate hv₅) *
            ctrl1 t₂ c h₂.symm (piRotGate isUnitVec_eZ) *
            ctrl1 t₁ c h₁.symm (piRotGate hv₃) * ctrl1 t₁ t₂ h₁₂ (piRotGate hv₄) *
            ctrl1 c t₂ h₂ (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
            place1 t₁ (phaseGateU ϕ) * place1 c gU₁ * place1 t₂ gU₂ *
            ctrl1 t₁ c h₁.symm (piRotGate hv₁) *
            (swapAt t₁ c h₁.symm * ctrl1 c t₂ h₂ (piRotGate hv₂)) := by
            rw [hmergeL, hmergeR]; simp only [mul_assoc]
      _ = swapAt t₁ c h₁.symm *
            (ctrl1 t₁ t₂ h₁₂ (piRotGate hv₇) * ctrl1 t₁ c h₁.symm (piRotGate hv₆)) *
            place1 c gU₁⁻¹ * place1 t₂ gU₂⁻¹ * cnotAt c t₂ h₂ *
            ctrl1 t₁ c h₁.symm (piRotGate hv₅) *
            ctrl1 t₂ c h₂.symm (piRotGate isUnitVec_eZ) *
            ctrl1 t₁ c h₁.symm (piRotGate hv₃) * ctrl1 t₁ t₂ h₁₂ (piRotGate hv₄) *
            ctrl1 c t₂ h₂ (phaseMulGate (Real.pi / 2) (piRotGate isUnitVec_eY)) *
            place1 t₁ (phaseGateU ϕ) * place1 c gU₁ * place1 t₂ gU₂ *
            ctrl1 t₁ c h₁.symm (piRotGate hv₁) * ctrl1 t₁ t₂ h₁₂ (piRotGate hv₂) *
            swapAt t₁ c h₁.symm := by
            rw [hsw7, ← hsw2]; simp only [mul_assoc]
      _ = _ := by rw [hcomm67]; simp only [mul_assoc]; rfl

end Papers.arxiv_2402_12356
