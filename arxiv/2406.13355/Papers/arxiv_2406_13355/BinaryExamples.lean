module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, Rubén
   Rodríguez-Ballesteros, "Linear codes in the folded Hamming distance and the quasi MDS
   property", arXiv:2406.13355 (v1), https://arxiv.org/abs/2406.13355. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.13355/README.md.
-/

public import Papers.arxiv_2406_13355.LongCodes

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Sharp Binary Length Bounds and Long Binary QMDS Examples

This module completes Section 6 (`\label{sec long qmds}`) of `arXiv:2406.13355v1`, establishing the
sharp block-length upper bounds for binary QMDS and dually QMDS codes of minimum distance
`d = n - 1` and verifying the binary `[9, 2, 13, 3]` QMDS and `[6, 2, 5, 4]` dually QMDS codes
that exceed MDS block-length bounds.

## Main declarations

* `length_le_two_pow_sub_one_of_isQMDS_binary`: every binary QMDS code of type `[n, r, k, n - 1]`
  with `1 ≤ r` and `r + 1 ≤ k ≤ 2r` satisfies `n ≤ 2^{r+1} - 1` (Proposition 42,
  `\label{prop longest qmds F_2 r+1}`).
* `length_le_of_isDuallyQMDS_binary_of_add_two_le`,
  `length_rat_le_of_isDuallyQMDS_binary_of_add_two_le`: integer and rational length bounds
  `n ≤ (4 / 3)(2^r - 1) + 1 < 2^{r+1} - 2` for binary dually QMDS codes of type `[n, r, k, n - 1]`
  with `2 ≤ r` and `r + 2 ≤ k ≤ 2r` (Proposition 43).
* `example55GenMatrix`, `example55Code`, `finrank_example55Code`, `foldedMinDist_example55Code`,
  `isQMDS_example55Code`: explicit `[9, 2, 13, 3]` binary QMDS code exceeding the MDS length
  bound `n ≤ 5` (Example 44).
* `example56GenMatrix`, `example56Code`, `finrank_example56Code`, `foldedMinDist_example56Code`,
  `isQMDS_example56Code`, `foldedMinDist_foldedDual_example56Code`, `isDuallyQMDS_example56Code`:
  explicit `[6, 2, 5, 4]` binary dually QMDS code exceeding the MDS conjecture bound `n ≤ 5`
  (Example 45).

## Source correspondence

* `main.tex` (`arXiv:2406.13355v1`), Section 6
  (`\label{sec long qmds}`): Proposition 42 (`\label{prop longest qmds F_2 r+1}`), Proposition 43,
  Example 44, Example 45.
-/

@[expose] public section

open scoped Matrix
open TauCeti

namespace Papers.arxiv_2406_13355

/-! ### 1. Local matrix helpers -/

private noncomputable def binGenCodeword {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)) (a : Fin k → ZMod 2) :
    Fin n → (Fin r → ZMod 2) :=
  (arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r)).symm (a ᵥ* G)

private lemma binGenCodeword_zero {n r k : ℕ} (G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)) :
    binGenCodeword G 0 = 0 := by simp [binGenCodeword]

private lemma bin_ne_bot_of_finrank_eq_succ {n r k : ℕ}
    {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)} (h : Module.finrank (ZMod 2) C = k + 1) :
    C ≠ ⊥ := by intro hbot; rw [hbot] at h; simp at h

private lemma bin_isFoldedGeneratorMatrix_comap {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)) :
    IsFoldedGeneratorMatrix G (G.generatedBy.comap
      (arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r)).toLinearMap) := by
  rw [isFoldedGeneratorMatrix_def, flattenCode_def, Submodule.map_comap_eq_of_surjective
    (arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r)).surjective]

private lemma bin_mem_code_of_isFoldedGeneratorMatrix {n r k : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (a : Fin k → ZMod 2) :
    binGenCodeword G a ∈ C := by
  rw [binGenCodeword, ← mem_flattenCode, ← hG.eq, Matrix.mem_generatedBy_iff]; exact ⟨a, rfl⟩

private lemma bin_finrank_eq_of_vecMul_eq_zero {n r k : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hinj : ∀ a : Fin k → ZMod 2, a ᵥ* G = 0 → a = 0) :
    Module.finrank (ZMod 2) C = k := by
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]; intro a ha i; refine congrFun (hinj a (funext fun p ↦ ?_)) i
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using congrFun ha p
  rw [← hG.rank_eq, Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]

private lemma bin_exists_vecMul_eq_of_mem {n r k : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) {c : Fin n → (Fin r → ZMod 2)} (hc : c ∈ C) :
    ∃ a : Fin k → ZMod 2, binGenCodeword G a = c := by
  have hflat : arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r) c ∈ G.generatedBy := by
    rw [hG.eq, mem_flattenCode, LinearEquiv.symm_apply_apply]; exact hc
  obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hflat
  exact ⟨a, by rw [binGenCodeword, ha, LinearEquiv.symm_apply_apply]⟩

private lemma bin_genCodeword_ne_zero {n r k : ℕ} {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)}
    (hinj : ∀ a : Fin k → ZMod 2, a ᵥ* G = 0 → a = 0) {a : Fin k → ZMod 2} (ha : a ≠ 0) :
    binGenCodeword G a ≠ 0 := by
  intro h0; apply ha; apply hinj
  simpa [binGenCodeword] using congrArg (arrayFlattenLinearEquiv (ZMod 2) (Fin n) (Fin r)) h0

private lemma bin_le_foldedMinDist_of_genMatrix_weight {n r k d : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hC : C ≠ ⊥)
    (hwt : ∀ a : Fin k → ZMod 2, a ≠ 0 → d ≤ foldedWeight (binGenCodeword G a)) :
    d ≤ foldedMinDist C := by
  rw [le_foldedMinDist_iff hC]; intro c hc hc0; obtain ⟨a, rfl⟩ := bin_exists_vecMul_eq_of_mem hG hc
  exact hwt a (fun ha0 ↦ hc0 (by rw [ha0, binGenCodeword_zero]))

private lemma bin_foldedWeight_genCodeword_eq_card {n r k : ℕ}
    (G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)) (a : Fin k → ZMod 2) :
    foldedWeight (binGenCodeword G a) =
      (Finset.univ.filter fun i : Fin n ↦ ∃ b : Fin r, ∑ j : Fin k, a j * G j (i, b) ≠ 0).card := by
  classical
  rw [foldedWeight_eq_card_filter]; congr 1; ext i
  simp [binGenCodeword, Matrix.vecMul, dotProduct, funext_iff, not_forall]

private lemma bin_isQMDS_of_eq {n r k d : ℕ} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hr : 1 ≤ r) (hfin : Module.finrank (ZMod 2) C = k + 1)
    (hd : foldedMinDist C = d) (heq : d = n - k / r) : IsQMDS C :=
  ⟨hr, bin_ne_bot_of_finrank_eq_succ hfin, by rw [hd, hfin, add_tsub_cancel_right, heq]⟩

private lemma bin_isDuallyQMDS_of_eq {n r k dDual : ℕ}
    {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hQMDS : IsQMDS C) (hr : 1 ≤ r) (hfin : Module.finrank (ZMod 2) C = k)
    (hdDual : foldedMinDist (foldedDual C) = dDual) (hdDual_pos : 1 ≤ dDual)
    (heq : dDual = n - (r * n - k - 1) / r) : IsDuallyQMDS C := by
  refine ⟨hQMDS, hr, ?_, ?_⟩
  · intro hbot; rw [← not_ne_iff, ← foldedMinDist_pos_iff, hdDual] at hbot; omega
  · rw [hdDual, finrank_foldedDual, hfin, heq]

private lemma bin_blockCols_rank_eq_of_mulVec_eq_zero {m n r : ℕ}
    (H : Matrix (Fin m) (Fin n × Fin r) (ZMod 2)) (I : Finset (Fin n))
    (hinj : ∀ y : (I × Fin r) → ZMod 2, blockCols H I *ᵥ y = 0 → y = 0) :
    (blockCols H I).rank = r * I.card := by
  have hlin := (blockCols H I).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fin, mul_comm] at hlin
  have hker : LinearMap.ker (blockCols H I).mulVecLin = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun y hy ↦
      hinj y (by simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hy)
  have htr : (blockCols H I).mulVecLin = (blockCols H I)ᵀ.vecMulLinear := by
    ext v j; simp [Matrix.mulVec, dotProduct]
  rw [hker, finrank_bot, add_zero, htr, ← Matrix.generatedBy_def,
    Matrix.finrank_generatedBy, Matrix.rank_transpose] at hlin
  exact hlin

private lemma bin_blockCols_rank_singleton_two {m n : ℕ}
    (H : Matrix (Fin m) (Fin n × Fin 2) (ZMod 2)) (i : Fin n)
    (hinj : ∀ y0 y1 : ZMod 2, (∀ row : Fin m, H row (i, 0) * y0 + H row (i, 1) * y1 = 0) →
      y0 = 0 ∧ y1 = 0) :
    (blockCols H {i}).rank = 2 * ({i} : Finset (Fin n)).card := by
  refine bin_blockCols_rank_eq_of_mulVec_eq_zero H {i} fun y hy ↦ ?_
  have hres := hinj (y (⟨i, Finset.mem_singleton_self i⟩, 0))
    (y (⟨i, Finset.mem_singleton_self i⟩, 1)) fun row ↦ by
      have hr := congrFun hy row
      simp only [Matrix.mulVec, dotProduct, blockCols_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply] at hr
      exact hr
  ext ⟨⟨j, hj⟩, b⟩; rw [Finset.mem_singleton] at hj; subst hj; fin_cases b <;> simp [hres.1, hres.2]

private lemma bin_blockCols_rank_pair_two {m n : ℕ}
    (H : Matrix (Fin m) (Fin n × Fin 2) (ZMod 2)) {i j : Fin n} (hij : i ≠ j)
    (hinj : ∀ y0 y1 y2 y3 : ZMod 2, (∀ row : Fin m, H row (i, 0) * y0 + H row (i, 1) * y1 +
        H row (j, 0) * y2 + H row (j, 1) * y3 = 0) →
      y0 = 0 ∧ y1 = 0 ∧ y2 = 0 ∧ y3 = 0) :
    (blockCols H {i, j}).rank = 2 * ({i, j} : Finset (Fin n)).card := by
  refine bin_blockCols_rank_eq_of_mulVec_eq_zero H {i, j} fun y hy ↦ ?_
  have hi_mem : i ∈ ({i, j} : Finset (Fin n)) := Finset.mem_insert_self i _
  have hj_mem : j ∈ ({i, j} : Finset (Fin n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hres := hinj (y (⟨i, hi_mem⟩, 0)) (y (⟨i, hi_mem⟩, 1))
    (y (⟨j, hj_mem⟩, 0)) (y (⟨j, hj_mem⟩, 1)) fun row ↦ by
      have hr := congrFun hy row
      simp only [Matrix.mulVec, dotProduct, blockCols_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Pi.zero_apply] at hr
      have huniv :
          (Finset.univ : Finset ({i, j} : Finset (Fin n))) = {⟨i, hi_mem⟩, ⟨j, hj_mem⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff]; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_singleton.mp hx')
      rw [huniv, Finset.sum_pair (fun h ↦ hij (congrArg Subtype.val h))] at hr
      simpa only [add_assoc] using hr
  ext ⟨⟨m', hm⟩, b⟩; rw [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl <;> fin_cases b <;> simp [hres.1, hres.2.1, hres.2.2.1, hres.2.2.2]

private lemma bin_foldedMinDist_foldedDual_eq_of_genMatrix {n r k d : ℕ}
    {G : Matrix (Fin k) (Fin n × Fin r) (ZMod 2)} {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)}
    (hG : IsFoldedGeneratorMatrix G C) (hr : 1 ≤ r)
    (hdual_ne : foldedDual C ≠ ⊥) (hd1 : 1 ≤ d) (hd2 : d ≤ n + 1)
    (hub : Module.finrank (ZMod 2) C / r + 1 ≤ d)
    (hrk : ∀ I : Finset (Fin n), I.card < d → (blockCols G I).rank = r * I.card) :
    foldedMinDist (foldedDual C) = d :=
  le_antisymm
    ((folded_singleton_bound_dual_dist hdual_ne hr).trans hub)
    ((le_foldedMinDist_iff_forall_blockCols_parity_rank
      (isFoldedGeneratorMatrix_iff_isFoldedParityCheckMatrix_foldedDual.mp hG)
      hdual_ne hd1 hd2).mpr fun I hI ↦ by rw [← hI]; exact hrk I (by omega))

private lemma bin_zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

/-! ### 2. Binary length bounds for `d = n - 1` (Propositions 42 and 43) -/

private lemma exists_le_finrank_eq {F : Type*} [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (C : Submodule F V) {m : ℕ}
    (hm : m ≤ Module.finrank F C) : ∃ C' ≤ C, Module.finrank F C' = m := by
  induction m with
  | zero => exact ⟨⊥, bot_le, finrank_bot F V⟩
  | succ m ih =>
    obtain ⟨D, hDC, hDm⟩ := ih (Nat.le_of_succ_le hm)
    have hne : D ≠ C := fun h ↦ by subst h; omega
    obtain ⟨v, hvC, hvD⟩ : ∃ v ∈ C, v ∉ D := by
      by_contra hall; push Not at hall; exact hne (le_antisymm hDC hall)
    refine ⟨D ⊔ Submodule.span F {v},
      sup_le hDC ((Submodule.span_singleton_le_iff_mem v C).mpr hvC), ?_⟩
    have hinf : D ⊓ Submodule.span F {v} = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun x ⟨hxD, hxv⟩ ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv; by_cases hc : c = 0
        · simp [hc]
        · have hv1 : (c⁻¹ * c) • v ∈ D := by rw [mul_smul]; exact D.smul_mem c⁻¹ hxD
          rw [inv_mul_cancel₀ hc, one_smul] at hv1
          exact absurd hv1 hvD
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span F {v})
    rw [hinf, finrank_bot, add_zero, hDm,
      finrank_span_singleton (fun h0 ↦ hvD (by rw [h0]; exact D.zero_mem))] at hsum; exact hsum

/-- **Proposition 42 (`\label{prop longest qmds F_2 r+1}`)**: for `1 ≤ r` and `r + 1 ≤ k ≤ 2r`,
every binary QMDS code of type `[n, r, k, n - 1]` satisfies `n ≤ 2^{r+1} - 1`. -/
theorem length_le_two_pow_sub_one_of_isQMDS_binary {n r : ℕ}
    {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)} (hr : 1 ≤ r)
    (hk_lo : r + 1 ≤ Module.finrank (ZMod 2) C) (hk_hi : Module.finrank (ZMod 2) C ≤ 2 * r)
    (hC : IsQMDS C) (hd : foldedMinDist C = n - 1) :
    n ≤ 2 ^ (r + 1) - 1 := by
  classical
  have _ := hr; obtain ⟨C', hC'_le, hfin'⟩ := exists_le_finrank_eq C hk_lo
  have hsub_qmds : IsQMDS C' ∧ foldedMinDist C' = n - 1 := by
    by_cases heq : r + 1 = Module.finrank (ZMod 2) C
    · rw [Submodule.eq_of_le_of_finrank_eq hC'_le (hfin'.trans heq)]; exact ⟨hC, hd⟩
    · have hceil : (Module.finrank (ZMod 2) C + r - 1) / r = 2 := by
        rw [Nat.div_eq_iff (by omega : 0 < r)]; omega
      have hsub := hC.of_subcode hC'_le (by rw [hceil, hfin']; omega) (by rw [hfin']; omega)
      rwa [hd] at hsub
  obtain ⟨G, hG, _⟩ := exists_isFoldedGeneratorMatrix C'
  let G' : Matrix (Fin (r + 1)) (Fin n × Fin r) (ZMod 2) := G.submatrix (finCongr hfin').symm id
  have hG'_mem : ∀ y : Fin (r + 1) → ZMod 2, binGenCodeword G' y ∈ C' := fun y ↦ by
    simp only [binGenCodeword, ← mem_flattenCode, ← hG.eq, Matrix.mem_generatedBy_iff]
    refine ⟨fun i ↦ y ((finCongr hfin') i), funext fun p ↦ ?_⟩
    simp only [G', Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← (finCongr hfin').symm.sum_comp]; simp
  have hrk_G' : G'.rank = r + 1 := by
    rw [← Matrix.finrank_generatedBy]
    have hgen : G'.generatedBy = G.generatedBy := by
      ext p; simp only [Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨x, rfl⟩; refine ⟨x ∘ ⇑(finCongr hfin'), funext fun q ↦ ?_⟩
        simp only [G', Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
          Function.comp_apply]
        symm
        simpa using (finCongr hfin').symm.sum_comp
          (fun idx : Fin (Module.finrank (ZMod 2) C') ↦ x (finCongr hfin' idx) * G idx q)
      · rintro ⟨x, rfl⟩; refine ⟨x ∘ ⇑(finCongr hfin').symm, funext fun q ↦ ?_⟩
        simp only [G', Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
          Function.comp_apply]
        exact (finCongr hfin').symm.sum_comp
          (fun idx : Fin (Module.finrank (ZMod 2) C') ↦ x idx * G idx q)
    rw [hgen, Matrix.finrank_generatedBy, hG.rank_eq, hfin']
  have hG'_inj : ∀ x : Fin (r + 1) → ZMod 2, x ᵥ* G' = 0 → x = 0 := fun x hx ↦ by
    have hrk' := G'.vecMulLinear.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.generatedBy_def,
      Matrix.finrank_generatedBy, hrk_G'] at hrk'
    have hbot : LinearMap.ker G'.vecMulLinear = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hmem : x ∈ LinearMap.ker G'.vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]; exact hx
    rw [hbot, Submodule.mem_bot] at hmem; exact hmem
  have hnull : ∀ i : Fin n, ∃ x : Fin (r + 1) → ZMod 2,
      x ≠ 0 ∧ ∀ b : Fin r, ∑ j : Fin (r + 1), x j * G' j (i, b) = 0 := fun i ↦ by
    let φ : (Fin (r + 1) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
      { toFun := fun x b ↦ ∑ j : Fin (r + 1), x j * G' j (i, b)
        map_add' := fun x y ↦ by ext b; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by ext b; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
    have hnot_inj : ¬ Function.Injective φ := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin] at hle; omega
    rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
    obtain ⟨x, hx0, hxne⟩ := hnot_inj; exact ⟨x, hxne, fun b ↦ congrFun hx0 b⟩
  choose x hx_ne hx_null using hnull
  let f : Fin n → {I : Finset (Fin (r + 1)) // I.Nonempty} := fun i ↦
    ⟨Finset.univ.filter fun j : Fin (r + 1) ↦ x i j ≠ 0, ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Function.ne_iff.mp (hx_ne i)).choose_spec⟩⟩⟩
  have hf_inj : Function.Injective f := by
    intro i ℓ hfeq; by_contra hiℓ; have hx_eq : x i = x ℓ := by
      ext j; have hmem : j ∈ (f i).1 ↔ j ∈ (f ℓ).1 := by rw [hfeq]
      simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases bin_zmod2_eq_zero_or_one (x i j) with h1 | h1 <;>
        rcases bin_zmod2_eq_zero_or_one (x ℓ j) with h2 | h2 <;> simp_all
    let c := binGenCodeword G' (x i)
    have hci : c i = 0 := by
      ext b; simpa [c, binGenCodeword, Matrix.vecMul, dotProduct] using hx_null i b
    have hcℓ : c ℓ = 0 := by
      ext b; simp only [c, binGenCodeword, arrayFlattenLinearEquiv_symm_apply, Matrix.vecMul,
        dotProduct, Pi.zero_apply]; rw [hx_eq]; exact hx_null ℓ b
    have hwt_le : foldedWeight c ≤ n - 2 := by
      rw [foldedWeight_eq_card_filter]
      have hcard := Finset.card_le_card (s := Finset.univ.filter fun m : Fin n ↦ c m ≠ 0)
        (t := Finset.univ \ {i, ℓ}) fun m hm ↦ by
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Finset.mem_univ m, ⟨fun h ↦ (Finset.mem_filter.mp hm).2 (h ▸ hci),
            fun h ↦ (Finset.mem_filter.mp hm).2 (h ▸ hcℓ)⟩⟩
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hiℓ,
        Finset.card_univ, Fintype.card_fin] at hcard; exact hcard
    have hn2 : 2 ≤ n := by
      have hmul := finrank_le_mul C
      nlinarith
    have hd_le := foldedMinDist_le_foldedWeight (hG'_mem (x i))
      (bin_genCodeword_ne_zero hG'_inj (hx_ne i))
    rw [hsub_qmds.2] at hd_le
    change n - 1 ≤ foldedWeight c at hd_le
    omega
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  rwa [Fintype.card_fin, ← Fintype.card_congr (defaultNonemptySubsetEquiv r), Fintype.card_fin]
    at hcard_le

/-- **Proposition 43 (integer form)**: for `2 ≤ r` and `r + 2 ≤ k ≤ 2r`, every binary dually
QMDS code of type `[n, r, k, n - 1]` satisfies `3(n - 1) ≤ 4(2^r - 1)` and `n < 2^{r+1} - 2`. -/
theorem length_le_of_isDuallyQMDS_binary_of_add_two_le {n r : ℕ}
    {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)} (hr : 2 ≤ r)
    (hk_lo : r + 2 ≤ Module.finrank (ZMod 2) C) (hk_hi : Module.finrank (ZMod 2) C ≤ 2 * r)
    (hC : IsDuallyQMDS C) (hd : foldedMinDist C = n - 1) :
    3 * (n - 1) ≤ 4 * (2 ^ r - 1) ∧ n < 2 ^ (r + 1) - 2 := by
  set k := Module.finrank (ZMod 2) C; have hbound := hC.foldedMinDist_le (by omega : r < k)
  rw [hd, ZMod.card] at hbound; dsimp only at hbound; set ε := r - (r * ((k + r - 1) / r) - k)
  have hceil : (k + r - 1) / r = 2 := by rw [Nat.div_eq_iff (by omega : 0 < r)]; omega
  have h4 : 4 ≤ 2 ^ ε :=
    (by norm_num : 4 = 2 ^ 2).trans_le
      (Nat.pow_le_pow_right (by omega) (by dsimp [ε]; rw [hceil]; omega))
  have hdiv_le := Nat.div_le_div_left (a := 2 ^ r - 1) (by omega : 3 ≤ 2 ^ ε - 1) (by omega : 0 < 3)
  have hn1 : n - 1 ≤ (2 ^ r - 1) + (2 ^ r - 1) / 3 := hbound.trans (by omega)
  have h2r : 4 ≤ 2 ^ r := (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) hr)
  have h2r1 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
  exact ⟨by omega, by omega⟩

/-- **Proposition 43 (rational form)**: `n ≤ (4 / 3)(2^r - 1) + 1 < 2^{r+1} - 2` in `ℚ`. -/
theorem length_rat_le_of_isDuallyQMDS_binary_of_add_two_le {n r : ℕ}
    {C : LinearArrayCode (ZMod 2) (Fin n) (Fin r)} (hr : 2 ≤ r)
    (hk_lo : r + 2 ≤ Module.finrank (ZMod 2) C) (hk_hi : Module.finrank (ZMod 2) C ≤ 2 * r)
    (hC : IsDuallyQMDS C) (hd : foldedMinDist C = n - 1) :
    (n : ℚ) ≤ (4 / 3 : ℚ) * ((2 : ℚ) ^ r - 1) + 1 ∧
      (4 / 3 : ℚ) * ((2 : ℚ) ^ r - 1) + 1 < (2 : ℚ) ^ (r + 1) - 2 := by
  obtain ⟨h3, _⟩ := length_le_of_isDuallyQMDS_binary_of_add_two_le hr hk_lo hk_hi hC hd
  have h2r : (4 : ℚ) ≤ (2 : ℚ) ^ r := by
    exact_mod_cast ((by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) hr))
  have h2r1 : (2 : ℚ) ^ (r + 1) = 2 * (2 : ℚ) ^ r := by rw [pow_succ, mul_comm]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h0 ↦
    Nat.ne_of_gt (foldedMinDist_pos_iff.mpr hC.1.2.1) (by omega)
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  have hq : (3 : ℚ) * ((n : ℚ) - 1) ≤ (4 : ℚ) * ((2 : ℚ) ^ r - 1) := by exact_mod_cast h3
  constructor <;> linarith

/-! ### 3. Examples 44 and 45: binary QMDS and dually QMDS codes longer than MDS codes -/

/-- Boolean support indicator for the tail blocks of Example 44. -/
def example55TailBit (r t b : ℕ) : Bool :=
  match r, t, b with
  | 0, 0, 0 | 0, 1, 0 | 1, 0, 1 | 1, 2, 1 | 2, 1, 0 | 2, 2, 1 | 3, 0, 0 | 3, 1, 0 | 3, 1, 1
  | 4, 0, 1 | 4, 1, 0 | 5, 1, 1 | 5, 2, 1 | 6, 0, 0 | 6, 1, 0 | 6, 2, 0 | 7, 0, 0 | 7, 0, 1
  | 7, 2, 1 | 8, 0, 1 | 8, 1, 0 | 8, 2, 1 | 9, 1, 1 | 9, 2, 0 | 9, 2, 1 | 10, 0, 0 | 10, 2, 0
  | 10, 2, 1 | 11, 0, 0 | 11, 0, 1 | 11, 1, 1 | 11, 2, 1 | 12, 0, 0 | 12, 0, 1 | 12, 1, 0
  | 12, 1, 1 | 12, 2, 0 | 12, 2, 1 => true
  | _, _, _ => false

/-- Generator matrix of the `[9, 2, 13, 3]` binary QMDS code in Example 44. -/
def example55GenMatrix : Matrix (Fin 13) (Fin 9 × Fin 2) (ZMod 2) :=
  Matrix.of fun row col ↦
    if col.1.1 < 6 then if row.1 = 2 * col.1.1 + col.2.1 then 1 else 0
    else if example55TailBit row.1 (col.1.1 - 6) col.2.1 then 1 else 0

/-- The `[9, 2, 13, 3]` binary QMDS code of Example 44. -/
noncomputable def example55Code : LinearArrayCode (ZMod 2) (Fin 9) (Fin 2) :=
  example55GenMatrix.generatedBy.comap
    (arrayFlattenLinearEquiv (ZMod 2) (Fin 9) (Fin 2)).toLinearMap

theorem isFoldedGeneratorMatrix_example55 :
    IsFoldedGeneratorMatrix example55GenMatrix example55Code :=
  bin_isFoldedGeneratorMatrix_comap example55GenMatrix

private lemma example55GenMatrix_left_block (a : Fin 13 → ZMod 2) (m : Fin 6) (b : Fin 2) :
    binGenCodeword example55GenMatrix a ⟨m.1, by omega⟩ b = a ⟨2 * m.1 + b.1, by omega⟩ := by
  simp only [binGenCodeword, arrayFlattenLinearEquiv_symm_apply, Matrix.vecMul, dotProduct,
    example55GenMatrix, Matrix.of_apply, show m.1 < 6 from m.2, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨2 * m.1 + b.1, by omega⟩]
  · simp
  · intro row _ hne; have hne' : row.1 ≠ 2 * m.1 + b.1 := fun h ↦ hne (Fin.ext h); simp [hne']
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma example55GenMatrix_vecMul_eq_zero_iff (a : Fin 13 → ZMod 2) :
    a ᵥ* example55GenMatrix = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Matrix.zero_vecMul _⟩
  have h011 : ∀ j : Fin 12, a ⟨j.1, by omega⟩ = 0 := fun j ↦ by
    let m : Fin 6 := ⟨j.1 / 2, by omega⟩
    let b : Fin 2 := ⟨j.1 % 2, Nat.mod_lt j.1 (by omega)⟩
    have h1 : binGenCodeword example55GenMatrix a ⟨m.1, by omega⟩ b = 0 := by
      rw [binGenCodeword, h, map_zero]; rfl
    rw [example55GenMatrix_left_block a m b] at h1
    convert h1 using 2; exact Fin.ext (Nat.div_add_mod j.1 2).symm
  have htail : (a ᵥ* example55GenMatrix) (⟨6, by omega⟩, ⟨0, by omega⟩) = 0 := congrFun h _
  have htail_sum : (a ᵥ* example55GenMatrix) (⟨6, by omega⟩, ⟨0, by omega⟩) =
      a ⟨0, by omega⟩ + a ⟨3, by omega⟩ + a ⟨6, by omega⟩ + a ⟨7, by omega⟩ +
      a ⟨10, by omega⟩ + a ⟨11, by omega⟩ + a 12 := by
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Fin.val_zero, Fin.val_succ, example55GenMatrix, Matrix.of_apply, example55TailBit]
    norm_num [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring
  rw [htail_sum, h011 ⟨0, by omega⟩, h011 ⟨3, by omega⟩, h011 ⟨6, by omega⟩,
    h011 ⟨7, by omega⟩, h011 ⟨10, by omega⟩, h011 ⟨11, by omega⟩] at htail
  have ha12 : a 12 = 0 := by simpa using htail
  ext i; rcases Nat.lt_or_ge i.1 12 with hlt | hge
  · exact h011 ⟨i.1, hlt⟩
  · exact (show i = 12 from Fin.ext (by omega)) ▸ ha12

theorem finrank_example55Code : Module.finrank (ZMod 2) example55Code = 13 :=
  bin_finrank_eq_of_vecMul_eq_zero isFoldedGeneratorMatrix_example55
    (fun a ↦ (example55GenMatrix_vecMul_eq_zero_iff a).mp)

private def example55TailRow (r : Fin 13) (t : Fin 3) (b : Fin 2) : ZMod 2 :=
  example55GenMatrix r (⟨t.1 + 6, by omega⟩, b)

private def example55TailWeight (a : Fin 13 → ZMod 2) : ℕ :=
  (Finset.univ.filter fun t : Fin 3 ↦
    (∑ r : Fin 13, a r * example55TailRow r t 0) ≠ 0 ∨
    (∑ r : Fin 13, a r * example55TailRow r t 1) ≠ 0).card

private def example55TwoBlockBit (m1 m2 : ℕ) (u1 v1 u2 v2 b0 : Bool) (t j : ℕ) : Bool :=
  (((u1 && example55TailBit (2 * m1) t j) != (v1 && example55TailBit (2 * m1 + 1) t j)) !=
   ((u2 && example55TailBit (2 * m2) t j) != (v2 && example55TailBit (2 * m2 + 1) t j))) !=
  (b0 && example55TailBit 12 t j)

private def example55TailNonzero2 (m1 m2 : ℕ) (u1 v1 u2 v2 b0 : Bool) : Bool :=
  [0, 1, 2].any fun t ↦ [0, 1].any fun j ↦ example55TwoBlockBit m1 m2 u1 v1 u2 v2 b0 t j

private noncomputable def example55TwoBlockVec (m1 m2 : Fin 6) (u1 v1 u2 v2 b0 : ZMod 2) :
    Fin 13 → ZMod 2 :=
  Pi.single ⟨2 * m1.1, by omega⟩ u1 + Pi.single ⟨2 * m1.1 + 1, by omega⟩ v1 +
  Pi.single ⟨2 * m2.1, by omega⟩ u2 + Pi.single ⟨2 * m2.1 + 1, by omega⟩ v2 +
  Pi.single 12 b0

private lemma example55TailBit_iff (r : Fin 13) (t : Fin 3) (b : Fin 2) :
    example55TailRow r t b = if example55TailBit r.1 t.1 b.1 then 1 else 0 := by
  simp only [example55TailRow, example55GenMatrix, Matrix.of_apply,
    show ¬ t.1 + 6 < 6 by omega, ↓reduceIte, add_tsub_cancel_right]

private lemma zmod2_mul_ite_one (p q : Bool) :
    ((if p then (1 : ZMod 2) else 0) * (if q then (1 : ZMod 2) else 0)) =
      if (p && q) then (1 : ZMod 2) else 0 := by cases p <;> cases q <;> decide

private lemma zmod2_five_xor (a b c d e : Bool) :
    ((if a then (1 : ZMod 2) else 0) + (if b then (1 : ZMod 2) else 0) +
      (if c then (1 : ZMod 2) else 0) + (if d then (1 : ZMod 2) else 0) +
      (if e then (1 : ZMod 2) else 0)) =
      if ((((a != b) != (c != d)) != e)) then (1 : ZMod 2) else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private lemma zmod2_eq_ite_beq_one (u : ZMod 2) : u = if (u == 1) then (1 : ZMod 2) else 0 := by
  rcases bin_zmod2_eq_zero_or_one u with rfl | rfl <;> decide

private lemma zmod2_beq_ite_one (x : Bool) : ((if x = true then (1 : ZMod 2) else 0) == 1) = x := by
  cases x <;> decide

private lemma zmod2_pair_bool_of_or {u v : ZMod 2} (h : u ≠ 0 ∨ v ≠ 0) :
    ((u == 1) || (v == 1)) = true := by
  rcases bin_zmod2_eq_zero_or_one u with rfl | rfl <;>
    rcases bin_zmod2_eq_zero_or_one v with rfl | rfl <;> simp_all

private lemma example55_tail_one_block_bool :
    ∀ m ∈ List.range 6, ∀ u1 v1 b0 : Bool, (u1 || v1) = true →
      2 ≤ (Finset.univ.filter fun t : Fin 3 ↦ [0, 1].any fun j ↦
        example55TwoBlockBit m m u1 v1 false false b0 t.1 j).card := by decide

private lemma example55_tail_two_blocks_bool :
    ∀ m1 ∈ List.range 6, ∀ m2 ∈ List.range 6, ∀ u1 v1 u2 v2 b0 : Bool,
      m1 < m2 → (u1 || v1) = true → (u2 || v2) = true →
      example55TailNonzero2 m1 m2 u1 v1 u2 v2 b0 = true := by decide

private lemma example55TwoBlockVec_eval (m1 m2 : Fin 6) (u1 v1 u2 v2 b0 : ZMod 2)
    (t : Fin 3) (j : Fin 2) :
    (∑ r : Fin 13, example55TwoBlockVec m1 m2 u1 v1 u2 v2 b0 r * example55TailRow r t j) =
      if example55TwoBlockBit m1.1 m2.1 (u1 == 1) (v1 == 1) (u2 == 1) (v2 == 1)
        (b0 == 1) t.1 j.1 then 1 else 0 := by
  have hsingle : ∀ (i : Fin 13) (w : ZMod 2),
      ∑ r : Fin 13, (Pi.single i w : Fin 13 → ZMod 2) r * example55TailRow r t j =
        w * example55TailRow i t j := fun i w ↦ by rw [Finset.sum_eq_single i] <;> simp +contextual
  simp only [example55TwoBlockVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hsingle, hsingle, hsingle, hsingle, hsingle]
  simp only [example55TailBit_iff, show (12 : Fin 13).1 = 12 from rfl]
  rw [zmod2_eq_ite_beq_one u1, zmod2_eq_ite_beq_one v1, zmod2_eq_ite_beq_one u2,
    zmod2_eq_ite_beq_one v2, zmod2_eq_ite_beq_one b0]
  simp only [zmod2_mul_ite_one, zmod2_five_xor, zmod2_beq_ite_one]
  congr 1

private lemma example55TailWeight_one_block {m : Fin 6} {u1 v1 : ZMod 2}
    (huv1 : ((u1 == 1) || (v1 == 1)) = true) (b0 : ZMod 2) :
    2 ≤ example55TailWeight (example55TwoBlockVec m m u1 v1 0 0 b0) := by
  refine (example55_tail_one_block_bool m.1 (List.mem_range.mpr m.2)
    (u1 == 1) (v1 == 1) (b0 == 1) huv1).trans (Finset.card_le_card fun t ht ↦ ?_)
  have htj := (Finset.mem_filter.mp ht).2
  simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left] at htj
  have hev := fun j : Fin 2 ↦ example55TwoBlockVec_eval m m u1 v1 0 0 b0 t j
  have hz : ((0 : ZMod 2) == 1) = false := rfl
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩
  rcases htj with h0 | h1
  · left; simp [hev 0, hz, h0]
  · right; simp [hev 1, hz, h1]

private lemma example55TailWeight_two_blocks {m1 m2 : Fin 6}
    {u1 v1 u2 v2 : ZMod 2} (hlt : m1 < m2)
    (huv1 : ((u1 == 1) || (v1 == 1)) = true) (huv2 : ((u2 == 1) || (v2 == 1)) = true)
    (b0 : ZMod 2) :
    1 ≤ example55TailWeight (example55TwoBlockVec m1 m2 u1 v1 u2 v2 b0) := by
  have hbool := example55_tail_two_blocks_bool m1.1 (List.mem_range.mpr m1.2)
    m2.1 (List.mem_range.mpr m2.2) (u1 == 1) (v1 == 1) (u2 == 1) (v2 == 1) (b0 == 1) hlt huv1 huv2
  simp only [example55TailNonzero2, List.any_eq_true, List.mem_cons, List.not_mem_nil,
    or_false, exists_eq_or_imp, exists_eq_left] at hbool
  rw [example55TailWeight, Finset.one_le_card]
  have hpick : ∀ (t : Fin 3) (j : Fin 2),
      example55TwoBlockBit m1.1 m2.1 (u1 == 1) (v1 == 1) (u2 == 1) (v2 == 1)
        (b0 == 1) t.1 j.1 = true →
      Finset.Nonempty (Finset.univ.filter fun t : Fin 3 ↦
        (∑ r : Fin 13, example55TwoBlockVec m1 m2 u1 v1 u2 v2 b0 r * example55TailRow r t 0) ≠ 0 ∨
        (∑ r : Fin 13, example55TwoBlockVec m1 m2 u1 v1 u2 v2 b0 r * example55TailRow r t 1) ≠ 0) :=
    fun t j htrue ↦ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, by
      have hev := example55TwoBlockVec_eval m1 m2 u1 v1 u2 v2 b0 t j
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · left; rw [hev, htrue]; simp
      · right; rw [hev, htrue]; simp⟩⟩
  rcases hbool with (h | h) | (h | h) | (h | h)
  exacts [hpick 0 0 h, hpick 0 1 h, hpick 1 0 h, hpick 1 1 h, hpick 2 0 h, hpick 2 1 h]

private lemma eq_example55TwoBlockVec_of_outside {a : Fin 13 → ZMod 2} {p q : Fin 6}
    (hsub : ∀ r : Fin 13, (hr12 : r.1 ≠ 12) → (⟨r.1 / 2, by have := r.2; omega⟩ : Fin 6) ≠ p →
      (⟨r.1 / 2, by have := r.2; omega⟩ : Fin 6) ≠ q → a r = 0) :
    a = example55TwoBlockVec p q
      (a ⟨2 * p.1, by omega⟩) (a ⟨2 * p.1 + 1, by omega⟩)
      (if p = q then 0 else a ⟨2 * q.1, by omega⟩)
      (if p = q then 0 else a ⟨2 * q.1 + 1, by omega⟩) (a 12) := by
  ext ⟨r, hr⟩
  by_cases h12 : r = 12
  · subst h12
    simp only [example55TwoBlockVec, Pi.add_apply, Pi.single_apply, Fin.ext_iff,
      show (12 : Fin 13).1 = 12 from rfl,
      show ¬ (12 : ℕ) = 2 * p.1 by omega, show ¬ (12 : ℕ) = 2 * p.1 + 1 by omega,
      show ¬ (12 : ℕ) = 2 * q.1 by omega, show ¬ (12 : ℕ) = 2 * q.1 + 1 by omega,
      ↓reduceIte, zero_add]
    rfl
  · simp only [example55TwoBlockVec, Pi.add_apply, Pi.single_apply, Fin.ext_iff,
      show (12 : Fin 13).1 = 12 from rfl, h12, ↓reduceIte]
    split_ifs with h1 h2 hpq h3 h4 hpq'
    all_goals first
      | omega
      | (simp only [add_zero, zero_add]; exact congrArg a (Fin.ext ‹_›))
      | (have := Nat.div_add_mod r 2; have := Nat.mod_lt r (by omega : 0 < 2)
         refine hsub ⟨r, hr⟩ h12 ?_ ?_ <;>
           (intro heq; have := congrArg Fin.val heq; simp only at this; omega))

private lemma sum_fin9_eq (f : Fin 9 → ℕ) :
    ∑ i : Fin 9, f i =
      (∑ m : Fin 6, f ⟨m.1, by omega⟩) + (∑ t : Fin 3, f ⟨t.1 + 6, by omega⟩) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero, add_assoc]
  rfl

private lemma example55TailWeight_e12 :
    example55TailWeight (fun r : Fin 13 ↦ if r.1 = 12 then 1 else 0) = 3 := by
  have huniv : (Finset.univ.filter fun t : Fin 3 ↦
      (∑ r : Fin 13, (if r.1 = 12 then (1 : ZMod 2) else 0) * example55TailRow r t 0) ≠ 0 ∨
      (∑ r : Fin 13, (if r.1 = 12 then (1 : ZMod 2) else 0) * example55TailRow r t 1) ≠ 0) =
      Finset.univ := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    left
    have hsum : (∑ r : Fin 13, (if r.1 = 12 then (1 : ZMod 2) else 0) * example55TailRow r t 0) =
        example55TailRow 12 t 0 := by
      rw [Finset.sum_eq_single 12]
      · simp
      · intro r _ hr; have hr12 : r.1 ≠ 12 := fun h ↦ hr (Fin.ext h); simp [hr12]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum, example55TailBit_iff]
    fin_cases t <;> decide
  rw [example55TailWeight, huniv, Finset.card_univ, Fintype.card_fin]

private lemma example55GenMatrix_three_le_weight (a : Fin 13 → ZMod 2) (ha : a ≠ 0) :
    3 ≤ foldedWeight (binGenCodeword example55GenMatrix a) := by
  classical
  let c := binGenCodeword example55GenMatrix a
  let suppL : Finset (Fin 6) := Finset.univ.filter fun m : Fin 6 ↦
    a ⟨2 * m.1, by omega⟩ ≠ 0 ∨ a ⟨2 * m.1 + 1, by omega⟩ ≠ 0
  have hsplit : foldedWeight c = suppL.card + example55TailWeight a := by
    rw [foldedWeight_eq_card_filter, Finset.card_filter, Finset.card_filter,
      example55TailWeight, Finset.card_filter, sum_fin9_eq]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      (Finset.sum_congr rfl fun t _ ↦ ?_)
    · refine if_congr ?_ rfl rfl
      simp only [ne_eq, funext_iff, Pi.zero_apply, Fin.forall_fin_two, Fin.val_zero,
        Fin.val_one, add_zero, not_and_or, c, example55GenMatrix_left_block]
    · refine if_congr ?_ rfl rfl
      simp only [ne_eq, funext_iff, Pi.zero_apply, Fin.forall_fin_two, not_and_or, c,
        binGenCodeword, arrayFlattenLinearEquiv_symm_apply, Matrix.vecMul, dotProduct,
        example55TailRow]
  rw [hsplit]
  have houtside : ∀ {S : Finset (Fin 6)}, suppL = S → ∀ r : Fin 13,
      (hr12 : r.1 ≠ 12) → (⟨r.1 / 2, by have := r.2; omega⟩ : Fin 6) ∉ S → a r = 0 := by
    intro S hS r hr12 hm_not; rw [← hS] at hm_not
    simp only [suppL, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hm_not
    have := r.2; have hdiv : 2 * (r.1 / 2) + r.1 % 2 = r.1 := Nat.div_add_mod r.1 2
    rcases Nat.mod_two_eq_zero_or_one r.1 with hm0 | hm1
    · convert hm_not.1 using 2; exact Fin.ext (by dsimp only; omega)
    · convert hm_not.2 using 2; exact Fin.ext (by dsimp only; omega)
  rcases lt_or_ge suppL.card 3 with hlt3 | h3
  · interval_cases hcard : suppL.card
    · have hempty := Finset.card_eq_zero.mp hcard
      have ha_eq : a = fun r : Fin 13 ↦ if r.1 = 12 then 1 else 0 := by
        have hne12 : a 12 ≠ 0 := fun h0 ↦ ha (funext fun r ↦ if hr12 : r.1 = 12
          then (show r = 12 from Fin.ext hr12) ▸ h0
          else houtside hempty r hr12 (Finset.notMem_empty _))
        ext r; by_cases hr12 : r.1 = 12
        · rw [show r = 12 from Fin.ext hr12]
          simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ, ↓reduceIte]
          rcases bin_zmod2_eq_zero_or_one (a 12) with h0 | h1 <;> simp_all
        · simp [hr12, houtside hempty r hr12 (Finset.notMem_empty _)]
      rw [ha_eq, example55TailWeight_e12]
    · obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
      have h0 := @eq_example55TwoBlockVec_of_outside a m m
        (fun r hr12 hne _ ↦ houtside hm r hr12 (by simpa using hne))
      simp only [↓reduceIte] at h0
      have hm_supp : a ⟨2 * m.1, by omega⟩ ≠ 0 ∨ a ⟨2 * m.1 + 1, by omega⟩ ≠ 0 :=
        (Finset.mem_filter.mp (show m ∈ Finset.univ.filter (fun m : Fin 6 ↦
          a ⟨2 * m.1, by omega⟩ ≠ 0 ∨ a ⟨2 * m.1 + 1, by omega⟩ ≠ 0) from
          hm.symm ▸ Finset.mem_singleton_self m)).2
      rw [h0]
      have := @example55TailWeight_one_block m
        (a ⟨2 * m.1, by omega⟩) (a ⟨2 * m.1 + 1, by omega⟩)
        (zmod2_pair_bool_of_or hm_supp) (a 12)
      omega
    · obtain ⟨m1, m2, hm12, hm⟩ := Finset.card_eq_two.mp hcard
      have hpair : ∀ p q : Fin 6, suppL = {p, q} → p < q →
          1 ≤ example55TailWeight a := fun p q hpq hlt ↦ by
        have h0 := @eq_example55TwoBlockVec_of_outside a p q
          (fun r hr12 hnep hneq ↦ houtside hpq r hr12 (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hnep, hneq⟩))
        simp only [ne_of_lt hlt, ↓reduceIte] at h0
        have hp_supp : a ⟨2 * p.1, by omega⟩ ≠ 0 ∨ a ⟨2 * p.1 + 1, by omega⟩ ≠ 0 :=
          (Finset.mem_filter.mp (show p ∈ Finset.univ.filter (fun m : Fin 6 ↦
            a ⟨2 * m.1, by omega⟩ ≠ 0 ∨ a ⟨2 * m.1 + 1, by omega⟩ ≠ 0) from
            hpq.symm ▸ Finset.mem_insert_self p _)).2
        have hq_supp : a ⟨2 * q.1, by omega⟩ ≠ 0 ∨ a ⟨2 * q.1 + 1, by omega⟩ ≠ 0 :=
          (Finset.mem_filter.mp (show q ∈ Finset.univ.filter (fun m : Fin 6 ↦
            a ⟨2 * m.1, by omega⟩ ≠ 0 ∨ a ⟨2 * m.1 + 1, by omega⟩ ≠ 0) from
            hpq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
        rw [h0]
        exact example55TailWeight_two_blocks hlt
          (zmod2_pair_bool_of_or hp_supp) (zmod2_pair_bool_of_or hq_supp) _
      rcases lt_or_gt_of_ne hm12 with hlt | hgt
      · have := hpair m1 m2 hm hlt; omega
      · have := hpair m2 m1 (hm.trans (Finset.pair_comm m1 m2)) hgt; omega
  · omega

theorem foldedMinDist_example55Code : foldedMinDist example55Code = 3 := by
  have hne : example55Code ≠ ⊥ := bin_ne_bot_of_finrank_eq_succ finrank_example55Code
  refine le_antisymm ?_
    (bin_le_foldedMinDist_of_genMatrix_weight isFoldedGeneratorMatrix_example55 hne
      example55GenMatrix_three_le_weight)
  have hsub : (Finset.univ.filter fun i : Fin 9 ↦
      ∃ b : Fin 2, example55GenMatrix 12 (i, b) ≠ 0) ⊆ ({6, 7, 8} : Finset (Fin 9)) := by
    intro i hi
    have hb := (Finset.mem_filter.mp hi).2
    fin_cases i <;>
      simp [example55GenMatrix, example55TailBit] at hb ⊢
  have hwt : foldedWeight (binGenCodeword example55GenMatrix (Pi.single 12 1)) ≤ 3 := by
    rw [bin_foldedWeight_genCodeword_eq_card]
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact (Finset.card_le_card hsub).trans (by decide)
  exact (foldedMinDist_le_foldedWeight
    (bin_mem_code_of_isFoldedGeneratorMatrix isFoldedGeneratorMatrix_example55 (Pi.single 12 1))
    (bin_genCodeword_ne_zero (fun x hx ↦ (example55GenMatrix_vecMul_eq_zero_iff x).mp hx)
      (fun h0 ↦ by simpa using congrFun h0 12))).trans hwt

theorem isQMDS_example55Code : IsQMDS example55Code :=
  bin_isQMDS_of_eq (by omega) finrank_example55Code foldedMinDist_example55Code rfl

/-- Boolean support indicator for the `5 × 12` generator matrix of Example 45. -/
def example56Entry (row block bit : ℕ) : Bool :=
  match row, block, bit with
  | 0, 0, 0 | 0, 2, 1 | 0, 4, 1 | 0, 5, 0 | 0, 5, 1 => true
  | 1, 0, 1 | 1, 3, 0 | 1, 3, 1 | 1, 4, 1 | 1, 5, 1 => true
  | 2, 1, 0 | 2, 2, 0 | 2, 2, 1 | 2, 4, 1 | 2, 5, 1 => true
  | 3, 1, 1 | 3, 3, 0 | 3, 3, 1 | 3, 4, 0 | 3, 5, 0 => true
  | 4, 2, 0 | 4, 3, 1 | 4, 4, 0 | 4, 5, 1 => true
  | _, _, _ => false

/-- Generator matrix of the `[6, 2, 5, 4]` binary dually QMDS code in Example 45. -/
def example56GenMatrix : Matrix (Fin 5) (Fin 6 × Fin 2) (ZMod 2) :=
  Matrix.of fun row col ↦ if example56Entry row.1 col.1.1 col.2.1 then 1 else 0

/-- The `[6, 2, 5, 4]` binary dually QMDS code of Example 45. -/
noncomputable def example56Code : LinearArrayCode (ZMod 2) (Fin 6) (Fin 2) :=
  example56GenMatrix.generatedBy.comap
    (arrayFlattenLinearEquiv (ZMod 2) (Fin 6) (Fin 2)).toLinearMap

theorem isFoldedGeneratorMatrix_example56 :
    IsFoldedGeneratorMatrix example56GenMatrix example56Code :=
  bin_isFoldedGeneratorMatrix_comap example56GenMatrix

private lemma example56GenMatrix_vecMul_eq_zero_iff (a : Fin 5 → ZMod 2) :
    a ᵥ* example56GenMatrix = 0 ↔ a = 0 :=
  ⟨fun h ↦ by
    have h0 := congrFun h (0, 0); have h1 := congrFun h (0, 1); have h2 := congrFun h (1, 0)
    have h3 := congrFun h (1, 1); have h4 := congrFun h (2, 0)
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_five, example56GenMatrix,
      Matrix.of_apply, example56Entry] at h0 h1 h2 h3 h4; ext i; fin_cases i <;> simp_all,
   fun h ↦ h ▸ Matrix.zero_vecMul _⟩

theorem finrank_example56Code : Module.finrank (ZMod 2) example56Code = 5 :=
  bin_finrank_eq_of_vecMul_eq_zero isFoldedGeneratorMatrix_example56
    (fun a ↦ (example56GenMatrix_vecMul_eq_zero_iff a).mp)

private def example56BlockNonzero (a0 a1 a2 a3 a4 : Bool) (i : ℕ) : Bool :=
  [0, 1].any fun b ↦
    ((((a0 && example56Entry 0 i b) != (a1 && example56Entry 1 i b)) !=
      ((a2 && example56Entry 2 i b) != (a3 && example56Entry 3 i b))) !=
     (a4 && example56Entry 4 i b))

private lemma example56_four_le_bool :
    ∀ a0 a1 a2 a3 a4 : Bool, (a0 || a1 || a2 || a3 || a4) = true →
      4 ≤ ([0, 1, 2, 3, 4, 5].filter (example56BlockNonzero a0 a1 a2 a3 a4)).length := by
  decide

private lemma example56GenMatrix_four_le_weight (a : Fin 5 → ZMod 2) (ha : a ≠ 0) :
    4 ≤ foldedWeight (binGenCodeword example56GenMatrix a) := by
  have hne : ((a 0 == 1) || (a 1 == 1) || (a 2 == 1) || (a 3 == 1) || (a 4 == 1)) = true :=
    by_contra fun h0 ↦ ha (funext fun i ↦ by
      fin_cases i
      · rcases bin_zmod2_eq_zero_or_one (a 0) with h | h <;> simp_all
      · rcases bin_zmod2_eq_zero_or_one (a 1) with h | h <;> simp_all
      · rcases bin_zmod2_eq_zero_or_one (a 2) with h | h <;> simp_all
      · rcases bin_zmod2_eq_zero_or_one (a 3) with h | h <;> simp_all
      · rcases bin_zmod2_eq_zero_or_one (a 4) with h | h <;> simp_all)
  have hbool := example56_four_le_bool (a 0 == 1) (a 1 == 1) (a 2 == 1) (a 3 == 1) (a 4 == 1) hne
  rw [bin_foldedWeight_genCodeword_eq_card]
  have hlen : ([0, 1, 2, 3, 4, 5].filter
      (example56BlockNonzero (a 0 == 1) (a 1 == 1) (a 2 == 1) (a 3 == 1) (a 4 == 1))).length =
      Finset.card (Finset.univ.filter fun i : Fin 6 ↦
        example56BlockNonzero (a 0 == 1) (a 1 == 1) (a 2 == 1) (a 3 == 1) (a 4 == 1) i.1 = true)
      := by
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide))]
    refine Finset.card_bij (fun (m : ℕ) _ ↦ (⟨m, ?_⟩ : Fin 6))
      (fun m hm ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hm)).2⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i hi ↦ ⟨i.1, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨by fin_cases i <;> decide, (Finset.mem_filter.mp hi).2⟩), rfl⟩)
    · have hm' := List.mem_filter.mp (List.mem_toFinset.mp ‹_›); simp at hm'; omega
  rw [hlen] at hbool
  refine hbool.trans (Finset.card_le_card fun i hi ↦ ?_)
  have hbi := (Finset.mem_filter.mp hi).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heval : ∀ b : Fin 2, (∑ j : Fin 5, a j * example56GenMatrix j (i, b)) =
      if ((((a 0 == 1) && example56Entry 0 i.1 b.1) != ((a 1 == 1) && example56Entry 1 i.1 b.1)) !=
        (((a 2 == 1) && example56Entry 2 i.1 b.1) != ((a 3 == 1) && example56Entry 3 i.1 b.1))) !=
        ((a 4 == 1) && example56Entry 4 i.1 b.1) then (1 : ZMod 2) else 0 := fun b ↦ by
    simp only [Fin.sum_univ_five, example56GenMatrix, Matrix.of_apply]
    rw [zmod2_eq_ite_beq_one (a 0), zmod2_eq_ite_beq_one (a 1), zmod2_eq_ite_beq_one (a 2),
      zmod2_eq_ite_beq_one (a 3), zmod2_eq_ite_beq_one (a 4)]
    simp only [zmod2_mul_ite_one, zmod2_five_xor, zmod2_beq_ite_one]; rfl
  simp only [example56BlockNonzero, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left] at hbi
  rcases hbi with h0 | h1
  · refine ⟨0, ?_⟩
    rw [heval 0]
    change (if ((((a 0 == 1) && example56Entry 0 i.1 0) !=
        ((a 1 == 1) && example56Entry 1 i.1 0)) !=
      (((a 2 == 1) && example56Entry 2 i.1 0) !=
        ((a 3 == 1) && example56Entry 3 i.1 0))) !=
      ((a 4 == 1) && example56Entry 4 i.1 0) then (1 : ZMod 2) else 0) ≠ 0
    rw [h0]; decide
  · refine ⟨1, ?_⟩
    rw [heval 1]
    change (if ((((a 0 == 1) && example56Entry 0 i.1 1) !=
        ((a 1 == 1) && example56Entry 1 i.1 1)) !=
      (((a 2 == 1) && example56Entry 2 i.1 1) !=
        ((a 3 == 1) && example56Entry 3 i.1 1))) !=
      ((a 4 == 1) && example56Entry 4 i.1 1) then (1 : ZMod 2) else 0) ≠ 0
    rw [h1]; decide

theorem foldedMinDist_example56Code : foldedMinDist example56Code = 4 := by
  have hne : example56Code ≠ ⊥ := bin_ne_bot_of_finrank_eq_succ finrank_example56Code
  exact le_antisymm (by
    have hb := folded_singleton_bound_dist hne (by omega : 1 ≤ 2)
    rw [finrank_example56Code] at hb; exact hb)
    (bin_le_foldedMinDist_of_genMatrix_weight isFoldedGeneratorMatrix_example56 hne
      example56GenMatrix_four_le_weight)

theorem isQMDS_example56Code : IsQMDS example56Code :=
  bin_isQMDS_of_eq (by omega) finrank_example56Code foldedMinDist_example56Code rfl

private lemma example56_pair_cols_indep :
    ∀ i ∈ List.range 6, ∀ j ∈ List.range 6, i ≠ j →
      ∀ y0 y1 y2 y3 : Bool,
        ([0, 1, 2, 3, 4].all fun row ↦
          ((((y0 && example56Entry row i 0) != (y1 && example56Entry row i 1)) !=
            ((y2 && example56Entry row j 0) != (y3 && example56Entry row j 1))) == false)) →
        y0 = false ∧ y1 = false ∧ y2 = false ∧ y3 = false := by decide

theorem foldedMinDist_foldedDual_example56Code :
    foldedMinDist (foldedDual example56Code) = 3 := by
  refine bin_foldedMinDist_foldedDual_eq_of_genMatrix isFoldedGeneratorMatrix_example56 (by omega)
    (bin_ne_bot_of_finrank_eq_succ
      (show Module.finrank (ZMod 2) (foldedDual example56Code) = 6 + 1 by
        rw [finrank_foldedDual, finrank_example56Code]))
    (by omega) (by omega) (by rw [finrank_example56Code]) fun I hI ↦ ?_
  interval_cases hcard : I.card
  · rw [Finset.card_eq_zero.mp hcard, Matrix.rank_eq_finrank_span_cols, Set.range_eq_empty,
      Submodule.span_empty, finrank_bot]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [bin_blockCols_rank_singleton_two example56GenMatrix i fun y0 y1 hrow ↦ ?_,
      Finset.card_singleton]
    have hpair := example56_pair_cols_indep i.1 (List.mem_range.mpr i.2)
      ((i.1 + 1) % 6) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
      (by omega) (y0 == 1) (y1 == 1) false false (by
        have hev_row : ∀ row : Fin 5,
            (((y0 == 1) && example56Entry row.1 i.1 0) !=
             ((y1 == 1) && example56Entry row.1 i.1 1)) = false := by
          intro row
          have hr := hrow row
          simp only [example56GenMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one] at hr
          rw [zmod2_eq_ite_beq_one y0, zmod2_eq_ite_beq_one y1] at hr
          simp only [zmod2_mul_ite_one] at hr
          generalize (y0 == 1) = b0, (y1 == 1) = b1 at hr ⊢
          cases h_e0 : example56Entry row.1 i.1 0 <;>
            cases h_e1 : example56Entry row.1 i.1 1 <;>
            cases b0 <;> cases b1 <;>
            simp_all only [Bool.and_self, Bool.and_true, Bool.and_false, Bool.bne_true,
              Bool.bne_false, Bool.not_false, bne_self_eq_false, Bool.true_eq_false,
              Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] <;>
            exact absurd hr (by decide)
        simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, Bool.false_and, Bool.bne_false, beq_iff_eq]
        exact ⟨hev_row 0, hev_row 1, hev_row 2, hev_row 3, hev_row 4⟩)
    exact ⟨by rcases bin_zmod2_eq_zero_or_one y0 with rfl | rfl <;> simp_all,
      by rcases bin_zmod2_eq_zero_or_one y1 with rfl | rfl <;> simp_all⟩
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
    rw [bin_blockCols_rank_pair_two example56GenMatrix hij fun y0 y1 y2 y3 hrow ↦ ?_,
      Finset.card_pair hij]
    have hpair := example56_pair_cols_indep i.1 (List.mem_range.mpr i.2)
      j.1 (List.mem_range.mpr j.2) (Fin.val_ne_of_ne hij)
      (y0 == 1) (y1 == 1) (y2 == 1) (y3 == 1) (by
        have hev_row : ∀ row : Fin 5,
            ((((y0 == 1) && example56Entry row.1 i.1 0) !=
              ((y1 == 1) && example56Entry row.1 i.1 1)) !=
             (((y2 == 1) && example56Entry row.1 j.1 0) !=
              ((y3 == 1) && example56Entry row.1 j.1 1))) = false := by
          intro row
          have hr := hrow row
          simp only [example56GenMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one] at hr
          rw [zmod2_eq_ite_beq_one y0, zmod2_eq_ite_beq_one y1,
            zmod2_eq_ite_beq_one y2, zmod2_eq_ite_beq_one y3] at hr
          simp only [zmod2_mul_ite_one] at hr
          generalize (y0 == 1) = b0, (y1 == 1) = b1, (y2 == 1) = b2, (y3 == 1) = b3 at hr ⊢
          cases h_e0 : example56Entry row.1 i.1 0 <;>
            cases h_e1 : example56Entry row.1 i.1 1 <;>
            cases h_e2 : example56Entry row.1 j.1 0 <;>
            cases h_e3 : example56Entry row.1 j.1 1 <;>
            cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
            simp_all only [Bool.and_self, Bool.and_true, Bool.and_false, Bool.bne_true,
              Bool.bne_false, Bool.not_false, bne_self_eq_false, Bool.true_eq_false,
              Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] <;>
            exact absurd hr (by decide)
        simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, beq_iff_eq]
        exact ⟨hev_row 0, hev_row 1, hev_row 2, hev_row 3, hev_row 4⟩)
    exact ⟨by rcases bin_zmod2_eq_zero_or_one y0 with rfl | rfl <;> simp_all,
      by rcases bin_zmod2_eq_zero_or_one y1 with rfl | rfl <;> simp_all,
      by rcases bin_zmod2_eq_zero_or_one y2 with rfl | rfl <;> simp_all,
      by rcases bin_zmod2_eq_zero_or_one y3 with rfl | rfl <;> simp_all⟩

theorem isDuallyQMDS_example56Code : IsDuallyQMDS example56Code :=
  bin_isDuallyQMDS_of_eq isQMDS_example56Code (by omega) finrank_example56Code
    foldedMinDist_foldedDual_example56Code (by omega) rfl

end Papers.arxiv_2406_13355
