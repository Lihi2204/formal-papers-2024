module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.RankNDimers

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rank-$N$ Non-Vacuity Verifications on `torusDessin` (`g = 1`) and `cycleRibbonGraph 2` (`g = 0`)

Instantiates the joint hypotheses of Theorem 2 (`det_twistedKasteleynMatrix_eq_spin_sum`), planar
reduction (`det_twistedKasteleynMatrix_of_genus_zero_field`), and Corollary 3
(`homologyPartitionFunc_eq_spin_sum`, `totalPartitionFunc_eq_arf_sum`,
`sum_multiwebTrace_eq_arf_sum`) on concrete non-abelian `SL_2(ℚ)` connections over both:

1. **`TauCeti.BipartiteRibbonGraph.torusDessin` (`g = 1`)**: non-commuting `SL_2(ℚ)` connection
   `torusSL2Connection` with `det(K_η(Φ)) = 2 ≠ 0`, jointly satisfying Theorem 2 and Corollary 3.
2. **`cycleRibbonGraph 2` (`g = 0`)**: non-commuting `SL_2(ℚ)` connection `cycle2SL2Connection`
   with monodromy `sl2Mat1 * sl2Mat2`, `det(K_η(Φ)) = 5 ≠ 0`, and planar reduction evaluating
   `∑ m, multiwebTrace m (by decide) cycle2RefDimer.ciliation Φ = 5`.

## Main declarations

- `Papers.arxiv_2408_12066.torusSL2Connection`,
  `Papers.arxiv_2408_12066.torusSL2Connection_det`,
  `Papers.arxiv_2408_12066.torusDessin_rankTwo_verification`
- `Papers.arxiv_2408_12066.cycle2RefDimer`,
  `Papers.arxiv_2408_12066.cycle2OddSigning`,
  `Papers.arxiv_2408_12066.cycle2SL2Connection`,
  `Papers.arxiv_2408_12066.cycleRibbonGraph2_rankTwo_verification`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section IV
  (Theorem `\ref{thm:dks_on_surfaces}`, planar reduction line 688, Corollary 3).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv PaperLib PaperLib.SpinStructure TauCeti
open scoped BigOperators Matrix

section NonVacuity

/-- Elementary upper-triangular shear `[[1, 1], [0, 1]] ∈ SL_2(ℚ)`. -/
def sl2Mat1 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 1]]

/-- Elementary lower-triangular shear `[[1, 0], [1, 1]] ∈ SL_2(ℚ)`. -/
def sl2Mat2 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 0], ![1, 1]]

/-- Product `sl2Mat1 * sl2Mat2 = [[2, 1], [1, 1]] ∈ SL_2(ℚ)`. -/
def sl2Mat3 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![1, 1]]

/-- `sl2Mat1` as an element of `GL_2(ℚ)`. -/
def sl2Unit1 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  ⟨sl2Mat1, Matrix.of ![![1, -1], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Mat1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Mat1]⟩

/-- `sl2Mat2` as an element of `GL_2(ℚ)`. -/
def sl2Unit2 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  ⟨sl2Mat2, Matrix.of ![![1, 0], ![-1, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Mat2],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Mat2]⟩

/-- `sl2Mat3` as an element of `GL_2(ℚ)`. -/
def sl2Unit3 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  ⟨sl2Mat3, Matrix.of ![![1, -1], ![-1, 2]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Mat3] <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Mat3] <;> norm_num⟩

private lemma torusDessin_black_uniq_ex (b₁ b₂ : BipartiteRibbonGraph.torusDessin.B) :
    b₁ = b₂ :=
  (Fintype.card_le_one_iff.mp BipartiteRibbonGraph.card_B_torusDessin.le) b₁ b₂

private lemma torusDessin_white_uniq_ex (w₁ w₂ : BipartiteRibbonGraph.torusDessin.W) :
    w₁ = w₂ :=
  (Fintype.card_le_one_iff.mp BipartiteRibbonGraph.card_W_torusDessin.le) w₁ w₂

/-- Concrete non-abelian `SL_2(ℚ)` connection on `TauCeti.BipartiteRibbonGraph.torusDessin`,
assigning `I`, `sl2Unit1`, `sl2Unit2`, and `sl2Unit3` to the four torus edges. -/
def torusSL2Connection : GLConnection BipartiteRibbonGraph.torusDessin 2 ℚ :=
  ![1, sl2Unit1, sl2Unit2, sl2Unit3]

/-- Every edge matrix of `torusSL2Connection` has determinant `1`. -/
theorem torusSL2Connection_det (e : BipartiteRibbonGraph.torusDessin.E) :
    (torusSL2Connection e).1.det = 1 := by
  fin_cases e <;>
    simp [torusSL2Connection, sl2Unit1, sl2Unit2, sl2Unit3, sl2Mat1, sl2Mat2, sl2Mat3,
      Matrix.det_fin_two]
  norm_num

/-- Joint rank-2 verification on `TauCeti.BipartiteRibbonGraph.torusDessin` (`g = 1`):
1. `torusDessin` is connected of genus `1`.
2. `torusSL2Connection` is a non-commuting `SL_2(ℚ)` connection (`Φ 1 * Φ 2 ≠ Φ 2 * Φ 1`).
3. `det(twistedKasteleynMatrix ℚ torusOddSigning bIdx wIdx Φ) = 2 ≠ 0`.
4. Theorem 2 (`det_twistedKasteleynMatrix_eq_spin_sum`) and both parts of Corollary 3
   (`homologyPartitionFunc_eq_spin_sum`, `sum_multiwebTrace_eq_arf_sum`) hold jointly. -/
theorem torusDessin_rankTwo_verification
    (bIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.B)
    (wIdx : Fin 1 ≃ BipartiteRibbonGraph.torusDessin.W) :
    let Φ := torusSL2Connection.toGraphConnection
    BipartiteRibbonGraph.torusDessin.IsConnected ∧
    BipartiteRibbonGraph.torusDessin.genus = 1 ∧
    (∀ e, (torusSL2Connection e).1.det = 1) ∧
    (Φ (1 : Fin 4) * Φ (2 : Fin 4) ≠ Φ (2 : Fin 4) * Φ (1 : Fin 4)) ∧
    (twistedKasteleynMatrix ℚ torusOddSigning bIdx wIdx Φ).det = 2 ∧
    ((twistedKasteleynMatrix ℚ torusOddSigning bIdx wIdx Φ).det =
      (refSignN bIdx wIdx torusRefDimer 2 torusOddSigning : ℚ) *
        ∑ m : Multiweb BipartiteRibbonGraph.torusDessin 2,
          spinBlowupMultiwebTrace ℚ torusRefDimer
            (kasteleynQuadRefinement torusRefDimer torusOddSigning) m Φ) ∧
    (∀ ξ : SurfaceHomologyZ2 BipartiteRibbonGraph.torusDessin,
      homologyPartitionFunc ℚ 2 torusRefDimer ξ Φ =
        (((torusRefDimer.matchingPerm bIdx wIdx).sign ^ 2 : ℤˣ) : ℚ) *
          (⅟(2 : ℚ)) ^ (2 * BipartiteRibbonGraph.torusDessin.genus) *
          ∑ η : QuadraticRefinement (surfaceIntersectionForm BipartiteRibbonGraph.torusDessin),
            (-1 : ℚ) ^ (η ξ).val *
              (twistedKasteleynMatrix ℚ (signingOfSpin torusRefDimer η) bIdx wIdx Φ).det) ∧
    (∑ m : Multiweb BipartiteRibbonGraph.torusDessin 2,
        multiwebTrace m (by decide : 0 < 2) torusRefDimer.ciliation Φ =
      (((torusRefDimer.matchingPerm bIdx wIdx).sign ^ 2 : ℤˣ) : ℚ) *
        (2⁻¹ : ℚ) ^ BipartiteRibbonGraph.torusDessin.genus *
        ∑ η : QuadraticRefinement (surfaceIntersectionForm BipartiteRibbonGraph.torusDessin),
          arfInvariant ℚ BipartiteRibbonGraph.torusDessin.genus η *
            (twistedKasteleynMatrix ℚ (signingOfSpin torusRefDimer η) bIdx wIdx Φ).det) := by
  intro Φ
  have hnc : Φ (1 : Fin 4) * Φ (2 : Fin 4) ≠ Φ (2 : Fin 4) * Φ (1 : Fin 4) := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h
    have h1 : Φ (1 : Fin 4) = sl2Mat1 :=
      (torusSL2Connection.toGraphConnection_apply (1 : Fin 4)).trans rfl
    have h2 : Φ (2 : Fin 4) = sl2Mat2 :=
      (torusSL2Connection.toGraphConnection_apply (2 : Fin 4)).trans rfl
    rw [h1, h2, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    revert h00
    simp only [sl2Mat1, sl2Mat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hdet : (twistedKasteleynMatrix ℚ torusOddSigning bIdx wIdx Φ).det = 2 := by
    let e12 : Fin 2 ≃ Fin 1 × Fin 2 :=
      ⟨fun a ↦ (0, a), Prod.snd, fun _ ↦ rfl, fun ⟨i, a⟩ ↦ by fin_cases i; rfl⟩
    rw [← Matrix.det_submatrix_equiv_self e12]
    have hsub : (twistedKasteleynMatrix ℚ torusOddSigning bIdx wIdx Φ).submatrix e12 e12 =
        Matrix.of ![![-3, -2], ![-2, -2]] := by
      ext a b
      rw [Matrix.submatrix_apply, twistedKasteleynMatrix_apply]
      have hfilt : (Finset.univ.filter fun e : BipartiteRibbonGraph.torusDessin.E ↦
          bIdx.symm (BipartiteRibbonGraph.torusDessin.blackEnd e) = (e12 a).1 ∧
          wIdx.symm (BipartiteRibbonGraph.torusDessin.whiteEnd e) = (e12 b).1) = Finset.univ := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, e12]
        exact ⟨bIdx.injective (by rw [bIdx.apply_symm_apply]; exact torusDessin_black_uniq_ex _ _),
          wIdx.injective (by rw [wIdx.apply_symm_apply]; exact torusDessin_white_uniq_ex _ _)⟩
      rw [hfilt]
      have hsum : (∑ e : BipartiteRibbonGraph.torusDessin.E,
          (torusOddSigning.sign e : ℚ) * Φ e (e12 a).2 (e12 b).2) =
          ∑ e : Fin 4, ((![(1 : ℤˣ), -1, -1, -1] e : ℤˣ) : ℚ) *
            (![1, sl2Unit1, sl2Unit2, sl2Unit3] e).1 a b := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hs : torusOddSigning.sign e = ![(1 : ℤˣ), -1, -1, -1] e := torusOddSigning_sign e
        have hphi : Φ e = (torusSL2Connection e).1 := torusSL2Connection.toGraphConnection_apply e
        rw [hs, hphi]
        rfl
      rw [hsum]
      fin_cases a <;> fin_cases b <;>
        simp [sl2Unit1, sl2Unit2, sl2Unit3, sl2Mat1, sl2Mat2, sl2Mat3, Fin.sum_univ_four] <;>
        norm_num
    rw [hsub, Matrix.det_fin_two]; norm_num
  refine ⟨BipartiteRibbonGraph.isConnected_torusDessin, BipartiteRibbonGraph.genus_torusDessin,
    torusSL2Connection_det, hnc, hdet,
    det_twistedKasteleynMatrix_eq_spin_sum ℚ bIdx wIdx torusRefDimer torusOddSigning Φ,
    fun ξ ↦ homologyPartitionFunc_eq_spin_sum ℚ BipartiteRibbonGraph.isConnected_torusDessin
      bIdx wIdx torusRefDimer ξ Φ,
    sum_multiwebTrace_eq_arf_sum ℚ BipartiteRibbonGraph.isConnected_torusDessin (by decide)
      bIdx wIdx torusRefDimer Φ⟩

private def c2E (x : Fin 2 ⊕ Fin 2) : (cycleRibbonGraph 2 (by decide)).E := x

private lemma c2_perm_swap_of_two {α : Type*} (σ : Equiv.Perm α) (x y : α) (hne : x ≠ y)
    (hcyc : σ.SameCycle x y) (hmem : ∀ z, σ x = z → z = x ∨ z = y) : σ x = y := by
  rcases hmem (σ x) rfl with hx | hy
  · have hfix : ∀ (k : ℤ), (σ ^ k) x = x := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add, Equiv.Perm.mul_apply, zpow_one, hx, ih]
      | pred n ih =>
        have hinv : σ⁻¹ x = x := (Equiv.Perm.inv_eq_iff_eq.mpr hx.symm)
        rw [zpow_sub, Equiv.Perm.mul_apply, zpow_one, hinv, ih]
    obtain ⟨k, hk⟩ := hcyc
    exact absurd ((hfix k).symm.trans hk) hne
  · exact hy

private lemma c2_rotB_eq (x y : Fin 2 ⊕ Fin 2) (b : (cycleRibbonGraph 2 (by decide)).B)
    (hne : c2E x ≠ c2E y)
    (hbx : (cycleRibbonGraph 2 (by decide)).blackEnd (c2E x) = b)
    (hby : (cycleRibbonGraph 2 (by decide)).blackEnd (c2E y) = b)
    (hfib : ∀ z : Fin 2 ⊕ Fin 2,
      (cycleRibbonGraph 2 (by decide)).blackEnd (c2E z) = b → c2E z = c2E x ∨ c2E z = c2E y) :
    (cycleRibbonGraph 2 (by decide)).rotB (c2E x) = c2E y := by
  let C := cycleRibbonGraph 2 (by decide)
  have hcyc := (C.isCycleOn_rotB b).2 (by simpa using hbx) (by simpa using hby)
  refine c2_perm_swap_of_two C.rotB (c2E x) (c2E y) hne hcyc fun z hz ↦ ?_
  let u : Fin 2 ⊕ Fin 2 := z
  have hz' : C.rotB (c2E x) = c2E u := hz
  exact hfib u (by rw [← hz', C.blackEnd_rotB, hbx])

private lemma c2_rotW_eq (x y : Fin 2 ⊕ Fin 2) (w : (cycleRibbonGraph 2 (by decide)).W)
    (hne : c2E x ≠ c2E y)
    (hwx : (cycleRibbonGraph 2 (by decide)).whiteEnd (c2E x) = w)
    (hwy : (cycleRibbonGraph 2 (by decide)).whiteEnd (c2E y) = w)
    (hfib : ∀ z : Fin 2 ⊕ Fin 2,
      (cycleRibbonGraph 2 (by decide)).whiteEnd (c2E z) = w → c2E z = c2E x ∨ c2E z = c2E y) :
    (cycleRibbonGraph 2 (by decide)).rotW (c2E x) = c2E y := by
  let C := cycleRibbonGraph 2 (by decide)
  have hcyc := (C.isCycleOn_rotW w).2 (by simpa using hwx) (by simpa using hwy)
  refine c2_perm_swap_of_two C.rotW (c2E x) (c2E y) hne hcyc fun z hz ↦ ?_
  let u : Fin 2 ⊕ Fin 2 := z
  have hz' : C.rotW (c2E x) = c2E u := hz
  exact hfib u (by rw [← hz', C.whiteEnd_rotW, hwx])

private lemma c2_blackEnd_val : ∀ z : Fin 2 ⊕ Fin 2,
    (cycleRibbonGraph 2 (by decide)).blackEnd (c2E z) = Sum.elim id (finRotate 2) z
  | Sum.inl _ => rfl
  | Sum.inr a => by fin_cases a <;> rfl

private lemma c2_whiteEnd_val : ∀ z : Fin 2 ⊕ Fin 2,
    (cycleRibbonGraph 2 (by decide)).whiteEnd (c2E z) = Sum.elim id id z
  | Sum.inl _ => rfl
  | Sum.inr _ => rfl

private lemma c2_rotB_inl (a : Fin 2) :
    (cycleRibbonGraph 2 (by decide)).rotB (c2E (Sum.inl a)) = c2E (Sum.inr (finRotate 2 a)) :=
  c2_rotB_eq (Sum.inl a) (Sum.inr (finRotate 2 a)) a (by fin_cases a <;> decide) rfl
    (by fin_cases a <;> rfl) fun z hz ↦ by
      rw [c2_blackEnd_val] at hz
      rcases z with u | u <;> fin_cases a <;> fin_cases u <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          (exfalso; have hv := congrArg (Fin.val : Fin 2 → ℕ) hz; revert hv; decide)

private lemma c2_rotB_inr (a : Fin 2) :
    (cycleRibbonGraph 2 (by decide)).rotB (c2E (Sum.inr a)) = c2E (Sum.inl (finRotate 2 a)) :=
  c2_rotB_eq (Sum.inr a) (Sum.inl (finRotate 2 a)) (finRotate 2 a) (by fin_cases a <;> decide)
    (by fin_cases a <;> rfl) rfl fun z hz ↦ by
      rw [c2_blackEnd_val] at hz
      rcases z with u | u <;> fin_cases a <;> fin_cases u <;>
        first | exact Or.inl rfl | exact Or.inr rfl |
          (exfalso; have hv := congrArg (Fin.val : Fin 2 → ℕ) hz; revert hv; decide)

private lemma c2_rotW_inl (a : Fin 2) :
    (cycleRibbonGraph 2 (by decide)).rotW (c2E (Sum.inl a)) = c2E (Sum.inr a) :=
  c2_rotW_eq (Sum.inl a) (Sum.inr a) a (by fin_cases a <;> decide) rfl rfl fun z hz ↦ by
    rw [c2_whiteEnd_val] at hz
    rcases z with u | u <;> fin_cases a <;> fin_cases u <;>
      first | exact Or.inl rfl | exact Or.inr rfl |
        (exfalso; have hv := congrArg (Fin.val : Fin 2 → ℕ) hz; revert hv; decide)

private lemma c2_rotW_inr (a : Fin 2) :
    (cycleRibbonGraph 2 (by decide)).rotW (c2E (Sum.inr a)) = c2E (Sum.inl a) :=
  c2_rotW_eq (Sum.inr a) (Sum.inl a) a (by fin_cases a <;> decide) rfl rfl fun z hz ↦ by
    rw [c2_whiteEnd_val] at hz
    rcases z with u | u <;> fin_cases a <;> fin_cases u <;>
      first | exact Or.inl rfl | exact Or.inr rfl |
        (exfalso; have hv := congrArg (Fin.val : Fin 2 → ℕ) hz; revert hv; decide)

private lemma c2_rotW_inv_inl (a : Fin 2) :
    (cycleRibbonGraph 2 (by decide)).rotW⁻¹ (c2E (Sum.inl a)) = c2E (Sum.inr a) :=
  Equiv.Perm.inv_eq_iff_eq.mpr (c2_rotW_inr a).symm

private lemma c2_rotW_inv_inr (a : Fin 2) :
    (cycleRibbonGraph 2 (by decide)).rotW⁻¹ (c2E (Sum.inr a)) = c2E (Sum.inl a) :=
  Equiv.Perm.inv_eq_iff_eq.mpr (c2_rotW_inl a).symm

private lemma cycle2_facePerm_inl (a : Fin 2) :
    (cycleRibbonGraph 2 (by decide)).facePerm (c2E (Sum.inl a)) =
      c2E (Sum.inl (finRotate 2 a)) := by
  rw [BipartiteRibbonGraph.facePerm_def]
  apply Equiv.Perm.inv_eq_iff_eq.mpr
  change c2E (Sum.inl a) = (cycleRibbonGraph 2 (by decide)).rotW
    ((cycleRibbonGraph 2 (by decide)).rotB (c2E (Sum.inl (finRotate 2 a))))
  rw [c2_rotB_inl, c2_rotW_inr]
  fin_cases a <;> rfl

private lemma cycle2_facePerm_inr (a : Fin 2) :
    (cycleRibbonGraph 2 (by decide)).facePerm (c2E (Sum.inr a)) =
      c2E (Sum.inr (finRotate 2 a)) := by
  rw [BipartiteRibbonGraph.facePerm_def]
  apply Equiv.Perm.inv_eq_iff_eq.mpr
  change c2E (Sum.inr a) = (cycleRibbonGraph 2 (by decide)).rotW
    ((cycleRibbonGraph 2 (by decide)).rotB (c2E (Sum.inr (finRotate 2 a))))
  rw [c2_rotB_inr, c2_rotW_inl]
  fin_cases a <;> rfl

private lemma cycle2_facePerm_pow_tag (n : ℤ) (x : Fin 2 ⊕ Fin 2) :
    let tag := Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)
    tag (((cycleRibbonGraph 2 (by decide)).facePerm ^ n) (c2E x)) = tag x := by
  intro tag
  have h1 : ∀ z : Fin 2 ⊕ Fin 2,
      tag ((cycleRibbonGraph 2 (by decide)).facePerm (c2E z)) = tag z := fun z ↦ by
    rcases z with a | a
    · rw [cycle2_facePerm_inl]; rfl
    · rw [cycle2_facePerm_inr]; rfl
  have hinv1 : ∀ z : Fin 2 ⊕ Fin 2,
      tag ((cycleRibbonGraph 2 (by decide)).facePerm⁻¹ (c2E z)) = tag z := fun z ↦ by
    let u : Fin 2 ⊕ Fin 2 := (cycleRibbonGraph 2 Nat.two_pos).facePerm⁻¹ (c2E z)
    have hp := h1 u
    change tag (((cycleRibbonGraph 2 Nat.two_pos).facePerm *
      (cycleRibbonGraph 2 Nat.two_pos).facePerm⁻¹) (c2E z)) = tag u at hp
    rw [mul_inv_cancel, Equiv.Perm.one_apply] at hp
    exact hp.symm
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_one]
    exact (ih ((cycleRibbonGraph 2 (by decide)).facePerm (c2E x))).trans (h1 x)
  | pred n ih =>
    rw [zpow_sub, Equiv.Perm.mul_apply, zpow_one]
    exact (ih ((cycleRibbonGraph 2 (by decide)).facePerm⁻¹ (c2E x))).trans (hinv1 x)

private lemma cycle2_sameCycle_iff (x y : Fin 2 ⊕ Fin 2) :
    (cycleRibbonGraph 2 (by decide)).facePerm.SameCycle (c2E x) (c2E y) ↔
      Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) x =
        Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) y := by
  constructor
  · rintro ⟨n, hn⟩
    have ht := cycle2_facePerm_pow_tag n x
    rw [hn] at ht; exact ht.symm
  · rcases x with a | a <;> rcases y with b | b
    · intro _
      rcases eq_or_ne a b with rfl | hab
      · exact ⟨0, rfl⟩
      · refine ⟨1, ?_⟩
        rw [zpow_one, cycle2_facePerm_inl]
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl
    · intro h; simp at h
    · intro h; simp at h
    · intro _
      rcases eq_or_ne a b with rfl | hab
      · exact ⟨0, rfl⟩
      · refine ⟨1, ?_⟩
        rw [zpow_one, cycle2_facePerm_inr]
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl

private lemma isConnected_cycleRibbonGraph2 :
    (cycleRibbonGraph 2 (by decide)).IsConnected := by
  let C := cycleRibbonGraph 2 Nat.two_pos
  change C.IsConnected
  rw [BipartiteRibbonGraph.isConnected_def]
  refine ⟨⟨c2E (Sum.inl 0)⟩, ⟨fun x y ↦ ?_⟩⟩
  have hreach : ∀ z : C.E,
      ∃ g : Equiv.Perm C.E, g ∈ C.rotationGroup ∧ g • c2E (Sum.inl 0) = z := by
    intro z
    have hrB := BipartiteRibbonGraph.rotB_mem_rotationGroup C
    have hrW := BipartiteRibbonGraph.rotW_mem_rotationGroup C
    let u : Fin 2 ⊕ Fin 2 := z
    have hz : z = c2E u := rfl
    rw [hz]
    rcases u with a | a <;> fin_cases a
    · exact ⟨1, C.rotationGroup.one_mem, rfl⟩
    · refine ⟨C.rotB * C.rotW, C.rotationGroup.mul_mem hrB hrW, ?_⟩
      change C.rotB (C.rotW (c2E (Sum.inl 0))) = c2E (Sum.inl 1)
      rw [c2_rotW_inl, c2_rotB_inr]; rfl
    · refine ⟨C.rotW, hrW, c2_rotW_inl 0⟩
    · refine ⟨C.rotB, hrB, c2_rotB_inl 0⟩
  obtain ⟨gx, hgx, hxs⟩ := hreach x
  obtain ⟨gy, hgy, hys⟩ := hreach y
  refine ⟨⟨gy * gx⁻¹, C.rotationGroup.mul_mem hgy (C.rotationGroup.inv_mem hgx)⟩, ?_⟩
  change (gy * gx⁻¹) • x = y
  rw [← hxs, mul_smul, inv_smul_smul, hys]

private lemma genus_cycleRibbonGraph2 :
    (cycleRibbonGraph 2 (by decide)).genus = 0 := by
  let fEquiv : (cycleRibbonGraph 2 (by decide)).Face ≃ Fin 2 :=
    { toFun := Quotient.lift (fun z ↦ Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) z)
        fun x y h ↦ (cycle2_sameCycle_iff x y).mp h
      invFun := ![Quotient.mk'' (c2E (Sum.inl 0)), Quotient.mk'' (c2E (Sum.inr 0))]
      left_inv := fun f ↦ by
        obtain ⟨e, rfl⟩ := Quotient.exists_rep f
        let x : Fin 2 ⊕ Fin 2 := e
        have heq : e = c2E x := rfl
        change ![Quotient.mk'' (c2E (Sum.inl 0)), Quotient.mk'' (c2E (Sum.inr 0))]
          (Quotient.lift (fun z ↦ Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) z) _
            (Quotient.mk'' e)) = Quotient.mk'' e
        rw [heq]
        rcases x with a | a
        · change Quotient.mk'' (c2E (Sum.inl 0)) = Quotient.mk'' (c2E (Sum.inl a))
          exact Quotient.eq''.mpr ((cycle2_sameCycle_iff (Sum.inl 0) (Sum.inl a)).mpr rfl)
        · change Quotient.mk'' (c2E (Sum.inr 0)) = Quotient.mk'' (c2E (Sum.inr a))
          exact Quotient.eq''.mpr ((cycle2_sameCycle_iff (Sum.inr 0) (Sum.inr a)).mpr rfl)
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hfc : (cycleRibbonGraph 2 (by decide)).faceCount = 2 := by
    rw [BipartiteRibbonGraph.faceCount_def, Fintype.card_congr fEquiv, Fintype.card_fin]
  have heul : (cycleRibbonGraph 2 (by decide)).eulerChar = 2 := by
    rw [BipartiteRibbonGraph.eulerChar_def, hfc]
    change (Fintype.card (Fin 2) : ℤ) + Fintype.card (Fin 2) + 2 -
      Fintype.card (Fin 2 ⊕ Fin 2) = 2
    simp
  rw [BipartiteRibbonGraph.genus_def, heul]; norm_num

/-- Reference dimer cover `{Sum.inl 0, Sum.inl 1}` on `cycleRibbonGraph 2 (by decide)`. -/
noncomputable def cycle2RefDimer : DimerCover (cycleRibbonGraph 2 (by decide)) where
  edges := {c2E (Sum.inl 0), c2E (Sum.inl 1)}
  existsUnique_black b := by
    refine ⟨c2E (Sum.inl b), ⟨by fin_cases b <;> simp, rfl⟩, ?_⟩
    rintro x ⟨hm, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> fin_cases b <;>
      first
      | rfl
      | ( rw [c2_blackEnd_val] at hx; exfalso
          have hv := congrArg (Fin.val : Fin 2 → ℕ) hx; revert hv; decide )
  existsUnique_white w := by
    refine ⟨c2E (Sum.inl w), ⟨by fin_cases w <;> simp, rfl⟩, ?_⟩
    rintro x ⟨hm, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> fin_cases w <;>
      first
      | rfl
      | ( rw [c2_whiteEnd_val] at hx; exfalso
          have hv := congrArg (Fin.val : Fin 2 → ℕ) hx; revert hv; decide )

private def c2SignFun (e : (cycleRibbonGraph 2 (by decide)).E) : ℤˣ :=
  match (e : Fin 2 ⊕ Fin 2) with
  | Sum.inl 0 => -1
  | Sum.inl 1 => 1
  | Sum.inr _ => 1

/-- Concrete Kasteleyn signing on `cycleRibbonGraph 2 (by decide)` assigning `-1` to edge
`Sum.inl 0` and `+1` to the other three edges (each face has degree `4 ≡ 0 mod 4`). -/
noncomputable def cycle2OddSigning : KasteleynSigning (cycleRibbonGraph 2 (by decide)) where
  sign := c2SignFun
  face_cond f := by
    let C := cycleRibbonGraph 2 (by decide)
    obtain ⟨e, he⟩ := Quotient.exists_rep f
    subst he
    let x : Fin 2 ⊕ Fin 2 := e
    change (∏ y ∈ faceOrbitEdges C (Quotient.mk'' (c2E x)), c2SignFun y) *
        (∏ y ∈ faceOrbitEdges C (Quotient.mk'' (c2E x)), c2SignFun (C.rotW⁻¹ y)) =
      if faceDegree C (Quotient.mk'' (c2E x)) % 4 = 2 then 1 else -1
    have hne_inl : c2E (Sum.inl 0) ≠ c2E (Sum.inl 1) := by decide
    have hne_inr : c2E (Sum.inr 0) ≠ c2E (Sum.inr 1) := by decide
    rcases x with a | a
    · have hset : faceOrbitEdges C (Quotient.mk'' (c2E (Sum.inl a))) =
          {c2E (Sum.inl 0), c2E (Sum.inl 1)} := by
        refine Finset.ext fun z ↦ ?_
        let u : Fin 2 ⊕ Fin 2 := z
        change c2E u ∈ faceOrbitEdges C (Quotient.mk'' (c2E (Sum.inl a))) ↔
          c2E u ∈ ({c2E (Sum.inl 0), c2E (Sum.inl 1)} : Finset C.E)
        rw [mem_faceOrbitEdges_iff, Quotient.eq'']
        change C.facePerm.SameCycle (c2E u) (c2E (Sum.inl a)) ↔ _
        rw [cycle2_sameCycle_iff, Finset.mem_insert, Finset.mem_singleton]
        rcases u with r | r <;> fin_cases r
        · exact iff_of_true rfl (Or.inl rfl)
        · exact iff_of_true rfl (Or.inr rfl)
        · exact iff_of_false (by change (1 : Fin 2) ≠ 0; decide)
            (by rintro (h | h) <;> { dsimp [c2E] at h; exact Sum.inr_ne_inl h })
        · exact iff_of_false (by change (1 : Fin 2) ≠ 0; decide)
            (by rintro (h | h) <;> { dsimp [c2E] at h; exact Sum.inr_ne_inl h })
      have hcard : (faceOrbitEdges C (Quotient.mk'' (c2E (Sum.inl a)))).card = 2 := by
        rw [hset, Finset.card_pair hne_inl]
      have hmod : faceDegree C (Quotient.mk'' (c2E (Sum.inl a))) % 4 ≠ 2 := by
        rw [faceDegree_def, hcard]; decide
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, hset,
        Finset.prod_pair hne_inl, Finset.prod_pair hne_inl,
        c2_rotW_inv_inl 0, c2_rotW_inv_inl 1]
      rfl
    · have hset : faceOrbitEdges C (Quotient.mk'' (c2E (Sum.inr a))) =
          {c2E (Sum.inr 0), c2E (Sum.inr 1)} := by
        refine Finset.ext fun z ↦ ?_
        let u : Fin 2 ⊕ Fin 2 := z
        change c2E u ∈ faceOrbitEdges C (Quotient.mk'' (c2E (Sum.inr a))) ↔
          c2E u ∈ ({c2E (Sum.inr 0), c2E (Sum.inr 1)} : Finset C.E)
        rw [mem_faceOrbitEdges_iff, Quotient.eq'']
        change C.facePerm.SameCycle (c2E u) (c2E (Sum.inr a)) ↔ _
        rw [cycle2_sameCycle_iff, Finset.mem_insert, Finset.mem_singleton]
        rcases u with r | r <;> fin_cases r
        · exact iff_of_false (by change (0 : Fin 2) ≠ 1; decide)
            (by rintro (h | h) <;> { dsimp [c2E] at h; exact Sum.inl_ne_inr h })
        · exact iff_of_false (by change (0 : Fin 2) ≠ 1; decide)
            (by rintro (h | h) <;> { dsimp [c2E] at h; exact Sum.inl_ne_inr h })
        · exact iff_of_true rfl (Or.inl rfl)
        · exact iff_of_true rfl (Or.inr rfl)
      have hcard : (faceOrbitEdges C (Quotient.mk'' (c2E (Sum.inr a)))).card = 2 := by
        rw [hset, Finset.card_pair hne_inr]
      have hmod : faceDegree C (Quotient.mk'' (c2E (Sum.inr a))) % 4 ≠ 2 := by
        rw [faceDegree_def, hcard]; decide
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, hset,
        Finset.prod_pair hne_inr, Finset.prod_pair hne_inr,
        c2_rotW_inv_inr 0, c2_rotW_inv_inr 1]
      rfl

/-- Non-commuting `SL_2(ℚ)` connection on `cycleRibbonGraph 2 (by decide)` assigning
`sl2Unit1`, `sl2Unit2` to the two forward edges and `1` to the two backward edges. -/
def cycle2SL2Connection : GLConnection (cycleRibbonGraph 2 (by decide)) 2 ℚ :=
  Sum.elim ![sl2Unit1, sl2Unit2] ![1, 1]

private lemma det_fromBlocks_neg_one_one {N : ℕ} {S : Type*} [CommRing S]
    (A B : Matrix (Fin N) (Fin N) S) :
    (Matrix.fromBlocks (-A) 1 1 B).det =
      ((Equiv.Perm.sign (Equiv.sumComm (Fin N) (Fin N)) : ℤˣ) : S) * (1 + B * A).det := by
  let σ : Equiv.Perm (Fin N ⊕ Fin N) := Equiv.sumComm (Fin N) (Fin N)
  let R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) S := Matrix.fromBlocks 1 0 A 1
  let M1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) S := Matrix.fromBlocks 0 1 (1 + B * A) B
  have hR_det : R.det = 1 := by rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have hmul : Matrix.fromBlocks (-A) 1 1 B * R = M1 := by
    dsimp [R, M1]; rw [Matrix.fromBlocks_multiply]; simp [add_comm]
  have hdet_prod : (Matrix.fromBlocks (-A) 1 1 B).det = M1.det := by
    have := congrArg Matrix.det hmul
    rwa [Matrix.det_mul, hR_det, mul_one] at this
  have hswap : M1.submatrix id σ = Matrix.fromBlocks 1 0 B (1 + B * A) := by
    dsimp [M1]; ext (i | i) (j | j) <;> simp [σ]
  have hperm := Matrix.det_permute' σ M1
  rw [hswap, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hperm
  have hmul_sign := congrArg ((Equiv.Perm.sign σ : S) * ·) hperm.symm
  have hsq : ((Equiv.Perm.sign σ : S) * (Equiv.Perm.sign σ : S)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [← mul_assoc, hsq, one_mul] at hmul_sign
  exact hdet_prod.trans hmul_sign

/-- Joint rank-2 planar verification on `cycleRibbonGraph 2 (by decide)` (`g = 0`):
1. `cycleRibbonGraph 2` is connected of genus `0`.
2. `cycle2SL2Connection` is an `SL_2(ℚ)` connection with nontrivial non-commuting monodromy
   `sl2Mat1 * sl2Mat2 ≠ sl2Mat2 * sl2Mat1` along `cycleLoop 2`.
3. `det(twistedKasteleynMatrix ℚ cycle2OddSigning (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) Φ) = 5`
   and planar reduction (`det_twistedKasteleynMatrix_of_genus_zero_field`) evaluates
   `∑ m : Multiweb (cycleRibbonGraph 2 _) 2, multiwebTrace m (by decide) cycle2RefDimer.ciliation Φ`
   to `5`. -/
theorem cycleRibbonGraph2_rankTwo_verification :
    let C := cycleRibbonGraph 2 (by decide)
    let bIdx : Fin 2 ≃ C.B := Equiv.refl (Fin 2)
    let wIdx : Fin 2 ≃ C.W := Equiv.refl (Fin 2)
    let Φ := cycle2SL2Connection.toGraphConnection
    C.IsConnected ∧
    C.genus = 0 ∧
    (∀ e, (cycle2SL2Connection e).1.det = 1) ∧
    (cycle2SL2Connection.monodromyMatrix (cycleLoop 2 (by decide)) = sl2Mat1 * sl2Mat2) ∧
    (sl2Mat1 * sl2Mat2 ≠ sl2Mat2 * sl2Mat1) ∧
    (twistedKasteleynMatrix ℚ cycle2OddSigning bIdx wIdx Φ).det = 5 ∧
    ((twistedKasteleynMatrix ℚ cycle2OddSigning bIdx wIdx Φ).det =
      (refSignN bIdx wIdx cycle2RefDimer 2 cycle2OddSigning : ℚ) *
        ∑ m : Multiweb C 2,
          multiwebTrace m (by decide : 0 < 2) cycle2RefDimer.ciliation Φ) ∧
    (∑ m : Multiweb C 2,
        multiwebTrace m (by decide : 0 < 2) cycle2RefDimer.ciliation Φ = 5) := by
  intro C bIdx wIdx Φ
  have hdet_sl : ∀ e, (cycle2SL2Connection e).1.det = 1 := fun e ↦ by
    let u : Fin 2 ⊕ Fin 2 := e
    change (cycle2SL2Connection (c2E u)).1.det = 1
    rcases u with a | a
    · fin_cases a <;>
        simp [cycle2SL2Connection, c2E, sl2Unit1, sl2Unit2, sl2Mat1, sl2Mat2, Matrix.det_fin_two]
    · fin_cases a <;> simp [cycle2SL2Connection, c2E]
  have hmon : cycle2SL2Connection.monodromyMatrix (cycleLoop 2 (by decide)) =
      sl2Mat1 * sl2Mat2 := by
    rw [GLConnection.monodromyMatrix_def, GLConnection.monodromy_def]
    simp [cycle2SL2Connection, List.ofFn_succ, sl2Unit1, sl2Unit2]
  have hnc : sl2Mat1 * sl2Mat2 ≠ sl2Mat2 * sl2Mat1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    revert h00
    simp only [sl2Mat1, sl2Mat2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have href : refSignN bIdx wIdx cycle2RefDimer 2 cycle2OddSigning = 1 := by
    rw [refSignN_def, Int.units_sq]
  have hdet : (twistedKasteleynMatrix ℚ cycle2OddSigning bIdx wIdx Φ).det = 5 := by
    let e22 : (Fin 2 ⊕ Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := Sum.elim (fun a ↦ (0, a)) (fun a ↦ (1, a))
        invFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        left_inv := by rintro (a | a) <;> rfl
        right_inv := by rintro ⟨i, a⟩; fin_cases i <;> rfl }
    rw [← Matrix.det_submatrix_equiv_self e22]
    have hsub : (twistedKasteleynMatrix ℚ cycle2OddSigning bIdx wIdx Φ).submatrix e22 e22 =
        Matrix.fromBlocks (-sl2Mat1) 1 1 sl2Mat2 := by
      have hb_eq : ∀ u : Fin 2 ⊕ Fin 2,
          bIdx.symm (C.blackEnd (c2E u)) = Sum.elim id (finRotate 2) u := fun u ↦ by
        rcases u with r | r <;> fin_cases r <;> rfl
      have hw_eq : ∀ u : Fin 2 ⊕ Fin 2,
          wIdx.symm (C.whiteEnd (c2E u)) = Sum.elim id id u := fun u ↦ by
        rcases u with r | r <;> fin_cases r <;> rfl
      have hsign : ∀ u, cycle2OddSigning.sign (c2E u) = c2SignFun (c2E u) := fun _ ↦ rfl
      have hs0 : c2SignFun (c2E (Sum.inl 0)) = -1 := rfl
      have hs1 : c2SignFun (c2E (Sum.inl 1)) = 1 := rfl
      have hs2 : c2SignFun (c2E (Sum.inr 0)) = 1 := rfl
      have hs3 : c2SignFun (c2E (Sum.inr 1)) = 1 := rfl
      ext x y
      rw [Matrix.submatrix_apply, twistedKasteleynMatrix_apply, Finset.sum_filter]
      change (∑ u : Fin 2 ⊕ Fin 2, if (bIdx.symm (C.blackEnd (c2E u)) = (e22 x).1 ∧
          wIdx.symm (C.whiteEnd (c2E u)) = (e22 y).1) then
          (cycle2OddSigning.sign (c2E u) : ℚ) * Φ (c2E u) (e22 x).2 (e22 y).2 else 0) = _
      simp only [hb_eq, hw_eq, Φ, GLConnection.toGraphConnection_apply]
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hsign, hs0, hs1, hs2, hs3]
      rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [e22, c2E, cycle2SL2Connection, sl2Unit1, sl2Unit2, sl2Mat1, sl2Mat2]
    rw [hsub, det_fromBlocks_neg_one_one,
      show Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 by decide,
      Units.val_one, Int.cast_one, one_mul, Matrix.det_fin_two]
    simp [sl2Mat1, sl2Mat2]; norm_num
  have hred := det_twistedKasteleynMatrix_of_genus_zero_field ℚ isConnected_cycleRibbonGraph2
    genus_cycleRibbonGraph2 (by decide : 0 < 2) bIdx wIdx cycle2RefDimer cycle2OddSigning Φ
  have hsum : (∑ m : Multiweb C 2,
      multiwebTrace m (by decide : 0 < 2) cycle2RefDimer.ciliation Φ = 5) := by
    rw [hred, href, Units.val_one, Int.cast_one, one_mul] at hdet
    exact hdet
  exact ⟨isConnected_cycleRibbonGraph2, genus_cycleRibbonGraph2, hdet_sl, hmon, hnc, hdet,
    hred, hsum⟩

end NonVacuity

end Papers.arxiv_2408_12066
end
