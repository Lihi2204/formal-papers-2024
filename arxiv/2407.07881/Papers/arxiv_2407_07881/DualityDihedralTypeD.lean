module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   deletion order and Coxeter groups", arXiv:2407.07881, https://arxiv.org/abs/2407.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.041. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.DihedralBruhat
public import PaperLib.GroupTheory.Coxeter.FiniteCriterion
public import Papers.arxiv_2407_07881.DualityAB
public import TauCeti.GroupTheory.Presentation.Coxeter
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType

import Mathlib.Tactic.FinCases
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Dihedral Duality, Type-`D_5` Failure of Duality, and Structural Complements

Formalization of the second half of Section 7 ("Duality for Coxeter Groups", `main.tex:839-892`)
together with explicit complements from Sections 1 and 4 of Nicolaides and Rowley,
*The deletion order and Coxeter groups* (`arXiv:2407.07881v1`).

## Main declarations

* `Papers.arxiv_2407_07881.not_ranked_by_length_permCoxeterSystem_four`:
  explicit witness on `Sym 4` showing `<_Δ^W` is not ranked by Coxeter length (`main.tex:133`).
* `Papers.arxiv_2407_07881.flatten_map_invShortLexNormalForm_coxDeltaPart`:
  parabolic concatenation `NF_{RLex}(w) = NF_{RLex}(w_n) ⋯ NF_{RLex}(w_1)` (`main.tex:465`).
* `Papers.arxiv_2407_07881.algoLabel_dihedral_eq`,
  `Papers.arxiv_2407_07881.hasDualityProperty_dihedral`:
  closed-form vertex label `L(w)` and proof of the duality property for every finite dihedral
  Coxeter system of type `I_2(k + 2)` (`CoxeterMatrix.I k`, `main.tex:890-892`).
* `Papers.arxiv_2407_07881.d5BourbakiToPaper`,
  `Papers.arxiv_2407_07881.coxeterMatrixD5Paper`,
  `Papers.arxiv_2407_07881.finite_coxeterMatrixD5Paper_group`,
  `Papers.arxiv_2407_07881.cD5`:
  the canonical type-`D_5` Coxeter matrix `(TauCeti.DynkinType.D 5).coxeterMatrix` reindexed to
  the diagram of `main.tex:852-870`, finiteness of its Coxeter group, and the 10-element transversal
  `C` of minimal left coset representatives for `X = ⟨s_1, s_2, s_3, s_4⟩` (`main.tex:874`).
* `Papers.arxiv_2407_07881.d5_duality_counterexample`,
  `Papers.arxiv_2407_07881.not_hasDualityProperty_typeD5`,
  `Papers.arxiv_2407_07881.exists_coxeterSystem_typeD5_not_hasDualityProperty`:
  verification of every identity in the `D_5` example (`main.tex:846-888`), including coset
  stabilization by `ω_0`, `L(s_1 s_2 s_4 s_5) = 4 |X| + 1`,
  `L(ω_0 s_1 s_2 s_4 s_5) = 5 |X|`,
  `L(s_1 s_2 s_4 s_5) + L(ω_0 s_1 s_2 s_4 s_5) = 9 |X| + 1 ≠ 10 |X| + 1 = |W| + 1`, and failure of
  `HasDualityProperty` on every finite Coxeter system of type `coxeterMatrixD5Paper`.

## Source correspondence

* Section 1 (`main.tex:133`, non-length-ranked total order):
  `not_ranked_by_length_permCoxeterSystem_four`.
* Section 4 (`main.tex:465`, reverse-lexicographic concatenation of parabolic factors):
  `flatten_map_invShortLexNormalForm_coxDeltaPart`.
* Section 7 (`main.tex:846-888`, unlabelled `example` on type `D_5`):
  `d5BourbakiToPaper`, `coxeterMatrixD5Paper`, `coxeterMatrixD5Paper_eq_ofEdges`,
  `finite_coxeterMatrixD5Paper_group`, `cD5`, `d5_duality_counterexample`,
  `not_hasDualityProperty_typeD5`, `exists_coxeterSystem_typeD5_not_hasDualityProperty`.
* Section 7 (`main.tex:890-892`, dihedral duality observation on `I_2(m)`):
  `algoLabel_dihedral_eq`, `hasDualityProperty_dihedral`,
  `hasDualityProperty_dihedral_group`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07881

open CoxeterSystem

/-! ### Complements from Sections 1 and 4 -/

section Complements

/-- On `Sym 4` (`TauCeti.permCoxeterSystem 4`), the element `s₀ s₁ s₀` of Coxeter length `3`
strictly precedes the simple reflection `s₂` of Coxeter length `1` in `<_Δ^W`, demonstrating that
the deletion order is not ranked by Coxeter length. -/
theorem not_ranked_by_length_permCoxeterSystem_four :
    let cs := TauCeti.permCoxeterSystem 4
    let u := cs.wordProd [0, 1, 0]
    let v := cs.simple 2
    coxDeletionLT cs u v ∧ cs.length v < cs.length u := by
  intro cs u v
  have hex := example_algoLabel_sym4.1
  have hu_row := hex (6, [3, 2, 1, 4], [0, 1, 0]) (by simp)
  have hv_row := hex (7, [1, 2, 4, 3], [2]) (by simp)
  have hv_eq : cs.wordProd [2] = v := cs.wordProd_singleton 2
  have hlt : coxDeletionLT cs u v := by
    rw [← algoLabel_lt_iff_coxDeletionLT cs, ← hv_eq, hu_row.1, hv_row.1]
    omega
  have hlen_u : cs.length u = 3 := by
    rw [← length_deletionNormalForm cs u, hu_row.2.1]
    rfl
  have hlen_v : cs.length v = 1 := cs.length_simple 2
  exact ⟨hlt, by omega⟩

/-- For any finitely generated Coxeter system, concatenating the reverse-lexicographic normal forms
`cs.invShortLexNormalForm (coxDeltaPart cs k w)` in descending generator order recovers
`cs.invShortLexNormalForm w`. -/
theorem flatten_map_invShortLexNormalForm_coxDeltaPart
    {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    [Fintype B] [LinearOrder B] (w : W) :
    ((Finset.univ.sort (· ≥ ·)).map
      (fun k ↦ cs.invShortLexNormalForm (coxDeltaPart cs k w))).flatten =
      cs.invShortLexNormalForm w := by
  simp_rw [← deletionNormalForm_eq_invShortLexNormalForm cs, deletionNormalForm_coxDeltaPart]
  exact flatten_map_deltaPart (deletionNormalForm cs w)

end Complements

/-! ### Dihedral Coxeter groups `I_2(m)` (`main.tex:890-892`) -/

section DihedralDuality

private lemma wordProd_dihedralAltWord_one_mul_simple_zero
    {k : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.I k) W) (r : ℕ) :
    cs.wordProd (dihedralAltWord 1 r) * cs.simple 0 =
      cs.wordProd (dihedralAltWord 0 (r + 1)) := by
  rw [dihedralAltWord_zero, alternatingWord_succ, List.concat_eq_append, cs.wordProd_append,
    cs.wordProd_singleton, dihedralAltWord_one]

private lemma isMinimalCosetRep_dihedralAltWord_one
    {k : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.I k) W)
    {r : ℕ} (hr : r ≤ k + 1) :
    cs.IsMinimalCosetRep
      {j : Fin 2 | j < Finset.univ.max' Finset.univ_nonempty}
      (cs.wordProd (dihedralAltWord 1 r)) := by
  rw [cs.isMinimalCosetRep_iff]
  intro j hj hdesc
  have hm : (Finset.univ : Finset (Fin 2)).max' Finset.univ_nonempty = 1 :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
  have hj0 : j = 0 := by
    change j < _ at hj
    rw [hm] at hj
    fin_cases j
    · rfl
    · exact absurd hj (lt_irrefl _)
  subst hj0
  have hlen1 := cs.isRightDescent_iff.mp hdesc
  rw [wordProd_dihedralAltWord_one_mul_simple_zero,
    cs.length_wordProd_dihedralAltWord 0 (by omega),
    cs.length_wordProd_dihedralAltWord 1 (by omega)] at hlen1
  omega

private lemma parabolic_dihedral_iso_A1
    {k : ℕ} {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.I k) W) :
    let J : Set (Fin 2) := {j : Fin 2 | j < Finset.univ.max' Finset.univ_nonempty}
    ∃ (eB : Fin 1 ≃o J) (eW : Equiv.Perm (Fin 2) ≃* cs.parabolic J),
      ∀ i : Fin 1, eW ((TauCeti.permCoxeterSystem 2).simple i) =
        (cs.parabolicSystem J).simple (eB i) := by
  intro J
  have hm : (Finset.univ : Finset (Fin 2)).max' Finset.univ_nonempty = 1 :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
  have h0J : (0 : Fin 2) ∈ J := by
    change (0 : Fin 2) < _
    rw [hm]; decide
  have hJ_eq : J = {0} := by
    ext x
    change x < _ ↔ x = 0
    rw [hm]
    fin_cases x <;> decide
  let eB : Fin 1 ≃o J :=
    { toFun := fun _ ↦ ⟨0, h0J⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by rw [hJ_eq] at hx; exact hx.symm)
      map_rel_iff' := fun {a b} ↦ by fin_cases a; fin_cases b; simp }
  let csA := TauCeti.permCoxeterSystem 2
  let f : Fin 1 → Fin 2 := fun _ ↦ 0
  have hf_mat : ∀ i j : Fin 1, (CoxeterMatrix.A (2 - 1)) i j = (CoxeterMatrix.I k) (f i) (f j) := by
    intro i j; fin_cases i; fin_cases j; rfl
  have hrange : Set.range f = J := by
    rw [hJ_eq]
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff, f]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  let φ : Equiv.Perm (Fin 2) →* cs.parabolic J :=
    MonoidHom.codRestrict (csA.parabolicHom cs hf_mat) (cs.parabolic J) fun w ↦ by
      rw [← hrange, ← csA.range_parabolicHom (cs' := cs) hf_mat]
      exact Set.mem_range_self w
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    (csA.parabolicHom_injective (cs' := cs) hf_mat) (congrArg Subtype.val hab)
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    rw [← hrange, ← csA.range_parabolicHom (cs' := cs) hf_mat] at hy
    obtain ⟨a, ha⟩ := hy
    exact ⟨a, Subtype.ext ha⟩
  let eW : Equiv.Perm (Fin 2) ≃* cs.parabolic J := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  refine ⟨eB, eW, fun i ↦ ?_⟩
  fin_cases i
  apply Subtype.ext
  change csA.parabolicHom cs hf_mat (csA.simple 0) = ((cs.parabolicSystem J).simple (eB 0)).1
  rw [csA.parabolicHom_simple (cs' := cs) hf_mat, cs.parabolicSystem_simple]
  rfl

/-- Explicit closed-form formula for the Algorithm 5.1 label `algoLabel cs w` on any finite dihedral
Coxeter system `cs : CoxeterSystem (CoxeterMatrix.I k) W` of type `I_2(k + 2)`:
`L(1) = 1`, `L(ω_0) = 2(k + 2)`, and for `0 < ℓ(w) < k + 2`, `L(w) = 2 ℓ(w)` when the unique
reduced word of `w` ends in `s_0` (`dihedralEndBit = 0`) and `L(w) = 2 ℓ(w) + 1` when it ends in
`s_1` (`dihedralEndBit = 1`). -/
theorem algoLabel_dihedral_eq (k : ℕ) {W : Type*} [Group W] [Fintype W]
    (cs : CoxeterSystem (CoxeterMatrix.I k) W) (w : W) :
    algoLabel cs w =
      if cs.length w = 0 then 1
      else if cs.length w = k + 2 then 2 * (k + 2)
      else if cs.dihedralEndBit w = 0 then 2 * cs.length w
      else 2 * cs.length w + 1 := by
  let m : Fin 2 := Finset.univ.max' Finset.univ_nonempty
  have hm : m = 1 :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
  let J : Set (Fin 2) := {j : Fin 2 | j < m}
  have h0J : (0 : Fin 2) ∈ J := by change (0 : Fin 2) < m; rw [hm]; decide
  let c : Fin (k + 2) → W := fun i ↦ cs.wordProd (dihedralAltWord 1 i.val)
  have hc_rep : ∀ i : Fin (k + 2), cs.IsMinimalCosetRep J (c i) := fun i ↦
    isMinimalCosetRep_dihedralAltWord_one cs (Nat.lt_succ_iff.mp i.isLt)
  have hc_len : ∀ i : Fin (k + 2), cs.length (c i) = i.val := fun i ↦
    cs.length_wordProd_dihedralAltWord 1 i.isLt.le
  have hc_lt : ∀ ⦃i j : Fin (k + 2)⦄, i < j → coxDeletionLT cs (c i) (c j) := fun i j hij ↦ by
    refine coxDeletionLT_of_bruhatLT_ne cs
      (cs.dihedral_bruhatLE_of_length_lt (by rw [hc_len i, hc_len j]; exact hij)) ?_
    intro heq
    have hlen := congrArg cs.length heq
    rw [hc_len i, hc_len j] at hlen
    exact hij.ne (Fin.ext hlen)
  obtain ⟨_, eW, _⟩ := parabolic_dihedral_iso_A1 cs
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Fintype (cs.parabolic J) := Fintype.ofFinite (cs.parabolic J)
  let _ : Fintype {u : W // cs.IsMinimalCosetRep J u} := Fintype.ofFinite _
  have hcardJ : Fintype.card (cs.parabolic J) = 2 := by
    rw [← Fintype.card_congr eW.toEquiv, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hnatCardJ : Nat.card (cs.parabolic J) = 2 := by
    rw [Nat.card_eq_fintype_card, hcardJ]
  have hcardW : Fintype.card W = 2 * (k + 2) := by
    rw [← Nat.card_eq_fintype_card, cs.natCard_dihedral]
  have hcardC : Fintype.card {u : W // cs.IsMinimalCosetRep J u} = k + 2 := by
    have hprod := Fintype.card_congr (cs.minimalCosetRepProdParabolicEquiv J)
    rw [Fintype.card_prod, hcardJ, hcardW] at hprod
    omega
  have hc_inj : Function.Injective (fun i : Fin (k + 2) ↦
      (⟨c i, hc_rep i⟩ : {u : W // cs.IsMinimalCosetRep J u})) := fun a b hab ↦ by
    have hlen := congrArg (fun x : {u : W // cs.IsMinimalCosetRep J u} ↦ cs.length x.1) hab
    dsimp only at hlen
    rw [hc_len a, hc_len b] at hlen
    exact Fin.ext hlen
  have hc_bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hc_inj, by rw [Fintype.card_fin, hcardC]⟩
  have hc_surj : ∀ u : W, cs.IsMinimalCosetRep J u → ∃ i : Fin (k + 2), c i = u := fun u hu ↦ by
    obtain ⟨i, hi⟩ := hc_bij.2 ⟨u, hu⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hLs0 : algoLabel cs (cs.simple 0) = 2 := by
    have hm0 : (Finset.univ : Finset (Fin 2)).min' Finset.univ_nonempty = 0 := by decide
    rw [algoLabel_eq_artinianRank_add_one, ← hm0, artinianRank_simple_min cs]
  have hw_le : cs.length w ≤ k + 2 := cs.length_le_dihedral w
  rcases eq_or_ne (cs.length w) 0 with h0 | hne0
  · rw [cs.length_eq_zero_iff.mp h0, cs.length_one, algoLabel_one]
    simp
  · rcases eq_or_lt_of_le hw_le with hmax | hlt
    · have hw_eq : w = c ⟨k + 1, by omega⟩ * cs.simple 0 := by
        have hw_long : w = cs.dihedralLongest := (cs.eq_dihedralLongest_iff).mpr hmax
        rw [hw_long, cs.dihedralLongest_def]
        exact (wordProd_dihedralAltWord_one_mul_simple_zero cs (k + 1)).symm
      have hs0_mem : cs.simple 0 ∈ cs.parabolic J := cs.simple_mem_parabolic h0J
      have hL := duality_step3_decomp cs c hc_rep hc_surj hc_lt hc_len ⟨k + 1, by omega⟩ hs0_mem
      rw [hc_len ⟨k + 1, by omega⟩, hnatCardJ, hLs0] at hL
      dsimp only at hL
      have hLw : algoLabel cs w = (k + 1) * 2 + 2 := by rw [hw_eq, hL]
      have hk2 : k + 2 ≠ 0 := by omega
      simp only [hmax, hk2, ↓reduceIte]
      rw [hLw]
      omega
    · have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
      rcases hfin2 (cs.dihedralEndBit w) with hbit | hbit
      · have hw_word := cs.wordProd_dihedralAltWord_dihedralEndBit w
        rw [hbit] at hw_word
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        have hr' : cs.length w = r + 1 := hr
        have hr_lt : r < k + 2 := by omega
        have hw_eq : w = c ⟨r, hr_lt⟩ * cs.simple 0 := by
          calc w = cs.wordProd (dihedralAltWord 0 (r + 1)) := by rw [← hr']; exact hw_word.symm
            _ = c ⟨r, hr_lt⟩ * cs.simple 0 :=
              (wordProd_dihedralAltWord_one_mul_simple_zero cs r).symm
        have hs0_mem : cs.simple 0 ∈ cs.parabolic J := cs.simple_mem_parabolic h0J
        have hL := duality_step3_decomp cs c hc_rep hc_surj hc_lt hc_len ⟨r, hr_lt⟩ hs0_mem
        rw [hc_len ⟨r, hr_lt⟩, hnatCardJ, hLs0] at hL
        dsimp only at hL
        have hLw : algoLabel cs w = r * 2 + 2 := by rw [hw_eq, hL]
        simp only [hne0, hlt.ne, hbit, ↓reduceIte]
        rw [hLw, hr']
        omega
      · have hw_word := cs.wordProd_dihedralAltWord_dihedralEndBit w
        rw [hbit] at hw_word
        have hw_eq : w = c ⟨cs.length w, hlt⟩ := hw_word.symm
        have hL := duality_step3_decomp cs c hc_rep hc_surj hc_lt hc_len ⟨cs.length w, hlt⟩
          (one_mem _)
        rw [hc_len ⟨cs.length w, hlt⟩, hnatCardJ, algoLabel_one, mul_one] at hL
        dsimp only at hL
        have hLw : algoLabel cs w = cs.length w * 2 + 1 :=
          (congrArg (algoLabel cs) hw_eq).trans hL
        have hbit_ne : cs.dihedralEndBit w ≠ 0 := by rw [hbit]; decide
        simp only [hne0, hlt.ne, hbit_ne, ↓reduceIte]
        rw [hLw]
        ring

/-- Every finite dihedral Coxeter system `cs : CoxeterSystem (CoxeterMatrix.I k) W` of type
`I_2(k + 2)` satisfies the duality property `L(w) + L(ω_0 * w) = |W| + 1`. -/
theorem hasDualityProperty_dihedral (k : ℕ) {W : Type*} [Group W] [Fintype W]
    (cs : CoxeterSystem (CoxeterMatrix.I k) W) : HasDualityProperty cs := by
  let m : Fin 2 := Finset.univ.max' Finset.univ_nonempty
  let J : Set (Fin 2) := {j : Fin 2 | j < m}
  let c : Fin (k + 2) → W := fun i ↦ cs.wordProd (dihedralAltWord 1 i.val)
  have hc_rep : ∀ i : Fin (k + 2), cs.IsMinimalCosetRep J (c i) := fun i ↦
    isMinimalCosetRep_dihedralAltWord_one cs (Nat.lt_succ_iff.mp i.isLt)
  have hc_len : ∀ i : Fin (k + 2), cs.length (c i) = i.val := fun i ↦
    cs.length_wordProd_dihedralAltWord 1 i.isLt.le
  have hc_lt : ∀ ⦃i j : Fin (k + 2)⦄, i < j → coxDeletionLT cs (c i) (c j) := fun i j hij ↦ by
    refine coxDeletionLT_of_bruhatLT_ne cs
      (cs.dihedral_bruhatLE_of_length_lt (by rw [hc_len i, hc_len j]; exact hij)) ?_
    intro heq
    have hlen := congrArg cs.length heq
    rw [hc_len i, hc_len j] at hlen
    exact hij.ne (Fin.ext hlen)
  obtain ⟨eB, eW, he⟩ := parabolic_dihedral_iso_A1 cs
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Fintype (cs.parabolic J) := Fintype.ofFinite (cs.parabolic J)
  let _ : Fintype {u : W // cs.IsMinimalCosetRep J u} := Fintype.ofFinite _
  have hcardJ : Fintype.card (cs.parabolic J) = 2 := by
    rw [← Fintype.card_congr eW.toEquiv, Fintype.card_perm, Fintype.card_fin]
    rfl
  have hcardW : Fintype.card W = 2 * (k + 2) := by
    rw [← Nat.card_eq_fintype_card, cs.natCard_dihedral]
  have hcardC : Fintype.card {u : W // cs.IsMinimalCosetRep J u} = k + 2 := by
    have hprod := Fintype.card_congr (cs.minimalCosetRepProdParabolicEquiv J)
    rw [Fintype.card_prod, hcardJ, hcardW] at hprod
    omega
  have hc_inj : Function.Injective (fun i : Fin (k + 2) ↦
      (⟨c i, hc_rep i⟩ : {u : W // cs.IsMinimalCosetRep J u})) := fun a b hab ↦ by
    have hlen := congrArg (fun x : {u : W // cs.IsMinimalCosetRep J u} ↦ cs.length x.1) hab
    dsimp only at hlen
    rw [hc_len a, hc_len b] at hlen
    exact Fin.ext hlen
  have hc_bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hc_inj, by rw [Fintype.card_fin, hcardC]⟩
  have hc_surj : ∀ u : W, cs.IsMinimalCosetRep J u → ∃ i : Fin (k + 2), c i = u := fun u hu ↦ by
    obtain ⟨i, hi⟩ := hc_bij.2 ⟨u, hu⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have ih_J : HasDualityProperty (cs.parabolicSystem J) :=
    (hasDualityProperty_of_coxeterOrderIso (TauCeti.permCoxeterSystem 2)
      (cs.parabolicSystem J) eB eW he).mp (hasDualityProperty_permCoxeterSystem 2)
  exact hasDualityProperty_of_cosetChain cs c hc_rep hc_surj hc_lt hc_len ih_J

/-- Concrete non-vacuity witness: the canonical dihedral Coxeter group `(CoxeterMatrix.I k).Group`
is finite and satisfies `HasDualityProperty` for every `k : ℕ`. -/
theorem hasDualityProperty_dihedral_group (k : ℕ) :
    let _ : Finite (CoxeterMatrix.I k).Group := (CoxeterMatrix.I k).toCoxeterSystem.finite_dihedral
    let _ : Fintype (CoxeterMatrix.I k).Group := Fintype.ofFinite _
    HasDualityProperty (CoxeterMatrix.I k).toCoxeterSystem := by
  let _ : Finite (CoxeterMatrix.I k).Group := (CoxeterMatrix.I k).toCoxeterSystem.finite_dihedral
  let _ : Fintype (CoxeterMatrix.I k).Group := Fintype.ofFinite _
  exact hasDualityProperty_dihedral k (CoxeterMatrix.I k).toCoxeterSystem

end DihedralDuality

/-! ### Failure of duality on Coxeter groups of type `D_5` (`main.tex:846-888`) -/

section TypeD5Failure

/-- Permutation of `Fin 5` mapping Bourbaki's `D_5` node numbering (`0 — 1 — 2` with fork leaves
`3, 4` adjacent to `2`) to the diagram numbering of `main.tex:852-870` (`0` and `2` as the two fork
leaves adjacent to the branch node `1`, followed by `1 — 3 — 4`). -/
def d5BourbakiToPaper : Equiv.Perm (Fin 5) where
  toFun := ![4, 3, 1, 2, 0]
  invFun := ![4, 2, 3, 1, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The canonical type-`D_5` Coxeter matrix `(TauCeti.DynkinType.D 5).coxeterMatrix` reindexed by
`d5BourbakiToPaper` so that `0, 1, 2, 3, 4` correspond to `s_1, s_2, s_3, s_4, s_5` in the Coxeter
diagram of `main.tex:852-870` (with edges `0—1`, `2—1`, `1—3`, `3—4`). -/
def coxeterMatrixD5Paper : CoxeterMatrix (Fin 5) :=
  (TauCeti.DynkinType.D 5).coxeterMatrix.reindex d5BourbakiToPaper

/-- Explicit entry formula for `coxeterMatrixD5Paper` matching the simply-laced tree with branch
node `1` joined to `0`, `2`, `3` and edge `3 — 4`. -/
theorem coxeterMatrixD5Paper_eq_ofEdges :
    coxeterMatrixD5Paper = TauCeti.coxeterMatrixOfEdges [(0, 1), (2, 1), (1, 3), (3, 4)] := by
  ext i j
  change (TauCeti.DynkinType.D 5).coxeterMatrix (d5BourbakiToPaper.symm i)
      (d5BourbakiToPaper.symm j) =
      TauCeti.coxeterMatrixOfEdges [(0, 1), (2, 1), (1, 3), (3, 4)] i j
  rw [TauCeti.coxeterMatrixOfEdges_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]
    exact (TauCeti.DynkinType.D 5).coxeterMatrix.diagonal _
  · have hij' : d5BourbakiToPaper.symm i ≠ d5BourbakiToPaper.symm j :=
      d5BourbakiToPaper.symm.injective.ne hij
    rw [TauCeti.DynkinType.coxeterMatrix_D_apply 5 hij']
    fin_cases i <;> fin_cases j <;> simp [CartanMatrix.D, d5BourbakiToPaper] at hij ⊢

@[simp]
theorem coxeterMatrixD5Paper_apply (i j : Fin 5) :
    coxeterMatrixD5Paper i j =
      if i = j then 1
      else if (i, j) ∈ ([(0, 1), (2, 1), (1, 3), (3, 4)] : List (Fin 5 × Fin 5)) ∨
          (j, i) ∈ ([(0, 1), (2, 1), (1, 3), (3, 4)] : List (Fin 5 × Fin 5)) then 3
      else 2 := by
  rw [coxeterMatrixD5Paper_eq_ofEdges, TauCeti.coxeterMatrixOfEdges_apply]

/-- Positive definiteness of the canonical geometric bilinear form of `coxeterMatrixD5Paper`. -/
theorem isPosDefGeometricForm_coxeterMatrixD5Paper :
    coxeterMatrixD5Paper.IsPosDefGeometricForm := by
  rw [CoxeterMatrix.isPosDefGeometricForm_iff]
  intro v hv
  have hv_sum : v = v 0 • Finsupp.single 0 1 + v 1 • Finsupp.single 1 1 +
      v 2 • Finsupp.single 2 1 + v 3 • Finsupp.single 3 1 + v 4 • Finsupp.single 4 1 := by
    ext i; fin_cases i <;> simp
  have hadj : ∀ i j : Fin 5, (i, j) ∈ ([(0, 1), (2, 1), (1, 3), (3, 4)] : List (Fin 5 × Fin 5)) →
      coxeterMatrixD5Paper.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) = -1 / 2 := by
    intro i j hmem
    have hm3 : coxeterMatrixD5Paper i j = 3 := by
      fin_cases i <;> fin_cases j <;> simp at hmem ⊢
    rw [CoxeterMatrix.geometricForm_single_single, show coxeterMatrixD5Paper.M i j = 3 from hm3]
    norm_num [Real.cos_pi_div_three]
  have hcomm_orth : ∀ i j : Fin 5, coxeterMatrixD5Paper i j = 2 →
      coxeterMatrixD5Paper.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) = 0 := by
    intro i j hm2
    rw [CoxeterMatrix.geometricForm_single_single, show coxeterMatrixD5Paper.M i j = 2 from hm2]
    simp [Real.cos_pi_div_two]
  have h01 := hadj 0 1 (by simp)
  have h21 := hadj 2 1 (by simp)
  have h12 : coxeterMatrixD5Paper.geometricForm (Finsupp.single 1 1) (Finsupp.single 2 1) =
      -1 / 2 := by
    rw [CoxeterMatrix.geometricForm_comm]
    exact h21
  have h13 := hadj 1 3 (by simp)
  have h34 := hadj 3 4 (by simp)
  have h02 := hcomm_orth 0 2 (by simp)
  have h03 := hcomm_orth 0 3 (by simp)
  have h04 := hcomm_orth 0 4 (by simp)
  have h14 := hcomm_orth 1 4 (by simp)
  have h23 := hcomm_orth 2 3 (by simp)
  have h24 := hcomm_orth 2 4 (by simp)
  have hquad : 2 * coxeterMatrixD5Paper.geometricForm v v =
      2 * (v 0 - v 1 / 2) ^ 2 + 2 * (v 2 - v 1 / 2) ^ 2 +
        (v 1 - v 3) ^ 2 + (v 3 - v 4) ^ 2 + v 4 ^ 2 := by
    conv_lhs => rw [hv_sum]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      CoxeterMatrix.geometricForm_single_self, h01, h12, h21, h13, h34, h02, h03, h04, h14, h23,
      h24, CoxeterMatrix.geometricForm_comm (M := coxeterMatrixD5Paper)]
    ring
  by_contra hle
  push Not at hle
  have hsq1 : 0 ≤ (v 0 - v 1 / 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (v 2 - v 1 / 2) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ (v 1 - v 3) ^ 2 := sq_nonneg _
  have hsq4 : 0 ≤ (v 3 - v 4) ^ 2 := sq_nonneg _
  have hsq5 : 0 ≤ v 4 ^ 2 := sq_nonneg _
  have hz5 : v 4 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz4 : v 3 - v 4 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz3 : v 1 - v 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz2 : v 2 - v 1 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hz1 : v 0 - v 1 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  apply hv
  rw [hv_sum]
  have hv3 : v 3 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  simp [hv0, hv1, hv2, hv3, hz5]

/-- The Coxeter group `coxeterMatrixD5Paper.Group` of type `D_5` is finite. -/
theorem finite_coxeterMatrixD5Paper_group : Finite coxeterMatrixD5Paper.Group :=
  coxeterMatrixD5Paper.toCoxeterSystem.finite_of_isPosDefGeometricForm
    isPosDefGeometricForm_coxeterMatrixD5Paper

/-! #### Signed-permutation root-inversion representation for `D_5` -/

private def genD5 : Fin 5 → SignedPerm 5
  | 0 => SignedPerm.flipGen 0 * SignedPerm.flipGen 1 * SignedPerm.swapGen 0
  | 1 => SignedPerm.swapGen 1
  | 2 => SignedPerm.swapGen 0
  | 3 => SignedPerm.swapGen 2
  | 4 => SignedPerm.swapGen 3

private lemma signedVal_mul_genD5_zero (g : SignedPerm 5) (k : Fin 5) :
    (g * genD5 0).signedVal k =
      if k = 0 then -g.signedVal 1
      else if k = 1 then -g.signedVal 0
      else g.signedVal k := by
  dsimp only [genD5]
  rw [mul_assoc (SignedPerm.flipGen 0), ← mul_assoc g, ← mul_assoc (g * _),
    SignedPerm.signedVal_mul_swapGen, SignedPerm.signedVal_mul_flipGen,
    SignedPerm.signedVal_mul_flipGen]
  fin_cases k <;> rfl

private lemma signedVal_mul_genD5 (g : SignedPerm 5) (i k : Fin 5) :
    (g * genD5 i).signedVal k =
      match i with
      | 0 => if k = 0 then -g.signedVal 1 else if k = 1 then -g.signedVal 0 else g.signedVal k
      | 1 => if k = 1 then g.signedVal 2 else if k = 2 then g.signedVal 1 else g.signedVal k
      | 2 => if k = 0 then g.signedVal 1 else if k = 1 then g.signedVal 0 else g.signedVal k
      | 3 => if k = 2 then g.signedVal 3 else if k = 3 then g.signedVal 2 else g.signedVal k
      | 4 => if k = 3 then g.signedVal 4 else if k = 4 then g.signedVal 3 else g.signedVal k := by
  fin_cases i
  · exact signedVal_mul_genD5_zero g k
  · dsimp only [genD5]; rw [SignedPerm.signedVal_mul_swapGen]; fin_cases k <;> rfl
  · dsimp only [genD5]; rw [SignedPerm.signedVal_mul_swapGen]; fin_cases k <;> rfl
  · dsimp only [genD5]; rw [SignedPerm.signedVal_mul_swapGen]; fin_cases k <;> rfl
  · dsimp only [genD5]; rw [SignedPerm.signedVal_mul_swapGen]; fin_cases k <;> rfl

private lemma isLiftable_genD5 : coxeterMatrixD5Paper.IsLiftable genD5 := by
  intro i j
  refine SignedPerm.eq_one_of_forall_signedVal fun k ↦ ?_
  have hm : coxeterMatrixD5Paper i j =
      (TauCeti.coxeterMatrixOfEdges [(0, 1), (2, 1), (1, 3), (3, 4)] :
        CoxeterMatrix (Fin 5)) i j := by
    rw [coxeterMatrixD5Paper_eq_ofEdges]
  change ((genD5 i * genD5 j) ^ coxeterMatrixD5Paper i j).signedVal k = _
  rw [hm]
  clear hm
  revert i j k
  decide

private def liftD5 {W : Type*} [Group W] (cs : CoxeterSystem coxeterMatrixD5Paper W) :
    W →* SignedPerm 5 :=
  cs.lift ⟨genD5, isLiftable_genD5⟩

private lemma liftD5_simple {W : Type*} [Group W] (cs : CoxeterSystem coxeterMatrixD5Paper W)
    (i : Fin 5) : liftD5 cs (cs.simple i) = genD5 i :=
  cs.lift_apply_simple isLiftable_genD5 i

private def wordSignedD5 : List (Fin 5) → SignedPerm 5
  | [] => 1
  | i :: ω => genD5 i * wordSignedD5 ω

private lemma liftD5_wordProd {W : Type*} [Group W] (cs : CoxeterSystem coxeterMatrixD5Paper W) :
    ∀ ω : List (Fin 5), liftD5 cs (cs.wordProd ω) = wordSignedD5 ω
  | [] => by simp [wordSignedD5]
  | i :: ω => by simp [cs.wordProd_cons, liftD5_simple, wordSignedD5, liftD5_wordProd cs ω]

private def tupleSignedD5 (g : SignedPerm 5) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (g.signedVal 0, g.signedVal 1, g.signedVal 2, g.signedVal 3, g.signedVal 4)

private def stepTupleD5 (t : ℤ × ℤ × ℤ × ℤ × ℤ) (i : Fin 5) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  match i with
  | 0 => (-t.2.1, -t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
  | 1 => (t.1, t.2.2.1, t.2.1, t.2.2.2.1, t.2.2.2.2)
  | 2 => (t.2.1, t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
  | 3 => (t.1, t.2.1, t.2.2.2.1, t.2.2.1, t.2.2.2.2)
  | 4 => (t.1, t.2.1, t.2.2.1, t.2.2.2.2, t.2.2.2.1)

private lemma tupleSignedD5_mul_genD5 (g : SignedPerm 5) (i : Fin 5) :
    tupleSignedD5 (g * genD5 i) = stepTupleD5 (tupleSignedD5 g) i := by
  fin_cases i <;>
    simp only [tupleSignedD5, stepTupleD5, signedVal_mul_genD5, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]

private lemma tupleSignedD5_mul_wordSignedD5 :
    ∀ (ω : List (Fin 5)) (g : SignedPerm 5),
      tupleSignedD5 (g * wordSignedD5 ω) = ω.foldl stepTupleD5 (tupleSignedD5 g)
  | [], g => by simp [wordSignedD5]
  | i :: ω, g => by
    rw [wordSignedD5, ← mul_assoc, tupleSignedD5_mul_wordSignedD5 ω (g * genD5 i),
      tupleSignedD5_mul_genD5, List.foldl_cons]

private lemma tupleSignedD5_liftD5_wordProd {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) (ω : List (Fin 5)) :
    tupleSignedD5 (liftD5 cs (cs.wordProd ω)) = ω.foldl stepTupleD5 (1, 2, 3, 4, 5) := by
  have h1 : tupleSignedD5 1 = (1, 2, 3, 4, 5) := by decide
  rw [liftD5_wordProd, ← one_mul (wordSignedD5 ω), tupleSignedD5_mul_wordSignedD5, h1]

private def rootVecD5 (s : Bool) (p : Fin 5 × Fin 5) : Fin 5 → ℤ :=
  fun k ↦ (if k = p.2 then 1 else 0) + (if k = p.1 then (if s then 1 else -1) else 0)

private def posRootsD5 : Finset (Fin 5 → ℤ) :=
  ((Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 < p.2).product {false, true}).image
    fun q ↦ rootVecD5 q.2 q.1

private def simpleRootD5 : Fin 5 → (Fin 5 → ℤ)
  | 0 => rootVecD5 true (0, 1)
  | 1 => rootVecD5 false (1, 2)
  | 2 => rootVecD5 false (0, 1)
  | 3 => rootVecD5 false (2, 3)
  | 4 => rootVecD5 false (3, 4)

private def actionRootD5 (i : Fin 5) (v : Fin 5 → ℤ) : Fin 5 → ℤ :=
  match i with
  | 0 => fun k ↦ if k = 0 then -v 1 else if k = 1 then -v 0 else v k
  | 1 => fun k ↦ if k = 1 then v 2 else if k = 2 then v 1 else v k
  | 2 => fun k ↦ if k = 0 then v 1 else if k = 1 then v 0 else v k
  | 3 => fun k ↦ if k = 2 then v 3 else if k = 3 then v 2 else v k
  | 4 => fun k ↦ if k = 3 then v 4 else if k = 4 then v 3 else v k

private def dotSignedD5 (g : SignedPerm 5) (v : Fin 5 → ℤ) : ℤ :=
  g.signedVal 0 * v 0 + g.signedVal 1 * v 1 + g.signedVal 2 * v 2 +
    g.signedVal 3 * v 3 + g.signedVal 4 * v 4

private lemma dotSignedD5_mul_genD5 (g : SignedPerm 5) (i : Fin 5) (v : Fin 5 → ℤ) :
    dotSignedD5 (g * genD5 i) v = dotSignedD5 g (actionRootD5 i v) := by
  fin_cases i <;> simp only [dotSignedD5, signedVal_mul_genD5, actionRootD5, Fin.isValue,
    Fin.reduceEq, ↓reduceIte] <;> ring

private lemma actionRootD5_involutive (i : Fin 5) (v : Fin 5 → ℤ) :
    actionRootD5 i (actionRootD5 i v) = v := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [actionRootD5]

private lemma actionRootD5_mem_erase (i : Fin 5) :
    ∀ v ∈ posRootsD5.erase (simpleRootD5 i),
      actionRootD5 i v ∈ posRootsD5.erase (simpleRootD5 i) := by
  fin_cases i <;> decide

private def invCountD5 (g : SignedPerm 5) : ℕ :=
  (posRootsD5.filter fun v ↦ dotSignedD5 g v < 0).card

private lemma invCountD5_one : invCountD5 1 = 0 := by decide

private lemma invCountD5_mul_genD5_le (g : SignedPerm 5) (i : Fin 5) :
    invCountD5 (g * genD5 i) ≤ invCountD5 g + 1 := by
  have hsub1 : posRootsD5.filter (fun v ↦ dotSignedD5 (g * genD5 i) v < 0) ⊆
      insert (simpleRootD5 i)
        ((posRootsD5.erase (simpleRootD5 i)).filter
          (fun v ↦ dotSignedD5 (g * genD5 i) v < 0)) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    by_cases hvi : v = simpleRootD5 i
    · subst hvi; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hvi, hv.1⟩, hv.2⟩)
  have hbij : ((posRootsD5.erase (simpleRootD5 i)).filter
        (fun v ↦ dotSignedD5 (g * genD5 i) v < 0)).card =
      ((posRootsD5.erase (simpleRootD5 i)).filter
        (fun v ↦ dotSignedD5 g v < 0)).card := by
    refine Finset.card_nbij' (actionRootD5 i) (actionRootD5 i) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      exact ⟨actionRootD5_mem_erase i v hv.1, by rw [← dotSignedD5_mul_genD5]; exact hv.2⟩
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      refine ⟨actionRootD5_mem_erase i v hv.1, ?_⟩
      rw [dotSignedD5_mul_genD5, actionRootD5_involutive]
      exact hv.2
    · intro v _; exact actionRootD5_involutive i v
    · intro v _; exact actionRootD5_involutive i v
  have hsub2 : (posRootsD5.erase (simpleRootD5 i)).filter (fun v ↦ dotSignedD5 g v < 0) ⊆
      posRootsD5.filter (fun v ↦ dotSignedD5 g v < 0) :=
    Finset.filter_subset_filter _ (Finset.erase_subset _ _)
  calc invCountD5 (g * genD5 i)
      ≤ (insert (simpleRootD5 i)
          ((posRootsD5.erase (simpleRootD5 i)).filter
            (fun v ↦ dotSignedD5 (g * genD5 i) v < 0))).card := Finset.card_le_card hsub1
    _ ≤ ((posRootsD5.erase (simpleRootD5 i)).filter
          (fun v ↦ dotSignedD5 (g * genD5 i) v < 0)).card + 1 := Finset.card_insert_le _ _
    _ = ((posRootsD5.erase (simpleRootD5 i)).filter
          (fun v ↦ dotSignedD5 g v < 0)).card + 1 := by rw [hbij]
    _ ≤ invCountD5 g + 1 := Nat.add_le_add_right (Finset.card_le_card hsub2) 1

private lemma invCountD5_wordSignedD5_le :
    ∀ ω : List (Fin 5), invCountD5 (wordSignedD5 ω) ≤ ω.length := by
  intro ω
  induction ω using List.reverseRecOn with
  | nil => simp [wordSignedD5, invCountD5_one]
  | append_singleton ω i ih =>
    have hmul : wordSignedD5 (ω ++ [i]) = wordSignedD5 ω * genD5 i := by
      clear ih
      induction ω with
      | nil => simp [wordSignedD5]
      | cons a l ihl => simp [wordSignedD5, ihl, mul_assoc]
    rw [hmul, List.length_append, List.length_singleton]
    exact (invCountD5_mul_genD5_le _ i).trans (Nat.add_le_add_right ih 1)

private lemma invCountD5_liftD5_le_length {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) (w : W) :
    invCountD5 (liftD5 cs w) ≤ cs.length w := by
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced w
  rw [hred.eq, liftD5_wordProd]
  exact invCountD5_wordSignedD5_le ω

/-! #### Explicit minimal coset representatives and parabolic order calculation -/

private def cD5Words : Fin 10 → List (Fin 5)
  | 0 => [] | 1 => [4] | 2 => [3, 4] | 3 => [1, 3, 4] | 4 => [0, 1, 3, 4]
  | 5 => [2, 1, 3, 4] | 6 => [0, 2, 1, 3, 4] | 7 => [1, 0, 2, 1, 3, 4]
  | 8 => [3, 1, 0, 2, 1, 3, 4] | 9 => [4, 3, 1, 0, 2, 1, 3, 4]

private def dD4Words : Fin 8 → List (Fin 5)
  | 0 => [] | 1 => [3] | 2 => [1, 3] | 3 => [0, 1, 3]
  | 4 => [2, 1, 3] | 5 => [0, 2, 1, 3] | 6 => [1, 0, 2, 1, 3] | 7 => [3, 1, 0, 2, 1, 3]

/-- The 10 minimal left coset representatives `C` of `X = ⟨s_1, s_2, s_3, s_4⟩` in the type-`D_5`
Coxeter system `cs` (`main.tex:874`). -/
def cD5 {W : Type*} [Group W] (cs : CoxeterSystem coxeterMatrixD5Paper W) (r : Fin 10) : W :=
  cs.wordProd (cD5Words r)

private lemma isReduced_and_length_of_invCountD5 {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) {ω : List (Fin 5)}
    (h : invCountD5 (wordSignedD5 ω) = ω.length) :
    cs.IsReduced ω ∧ cs.length (cs.wordProd ω) = ω.length := by
  have hle1 := invCountD5_liftD5_le_length cs (cs.wordProd ω)
  rw [liftD5_wordProd, h] at hle1
  have hle2 := cs.length_wordProd_le ω
  have heq : cs.length (cs.wordProd ω) = ω.length := le_antisymm hle2 hle1
  exact ⟨heq, heq⟩

private lemma not_isRightDescent_of_invCountD5 {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) {ω : List (Fin 5)} {j : Fin 5}
    (hω : invCountD5 (wordSignedD5 ω) = ω.length)
    (hj : invCountD5 (wordSignedD5 (ω ++ [j])) = ω.length + 1) :
    ¬ cs.IsRightDescent (cs.wordProd ω) j := by
  intro hdesc
  have hlen := (isReduced_and_length_of_invCountD5 cs hω).2
  have heq : liftD5 cs (cs.wordProd ω * cs.simple j) = wordSignedD5 (ω ++ [j]) := by
    rw [← cs.wordProd_singleton j, ← cs.wordProd_append, liftD5_wordProd]
  have hle := invCountD5_liftD5_le_length cs (cs.wordProd ω * cs.simple j)
  rw [heq, hj] at hle
  have hd := cs.isRightDescent_iff.mp hdesc
  omega

private lemma cD5_isReduced_and_minCosetRep {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) (r : Fin 10) :
    cs.IsReduced (cD5Words r) ∧
      cs.length (cD5 cs r) = (cD5Words r).length ∧
      cs.IsMinimalCosetRep {j : Fin 5 | j < 4} (cD5 cs r) := by
  have hinv : invCountD5 (wordSignedD5 (cD5Words r)) = (cD5Words r).length := by
    fin_cases r <;> decide
  obtain ⟨hred, hlen⟩ := isReduced_and_length_of_invCountD5 cs hinv
  refine ⟨hred, hlen, cs.isMinimalCosetRep_iff.mpr fun j hj ↦ ?_⟩
  have hstep : invCountD5 (wordSignedD5 (cD5Words r ++ [j])) = (cD5Words r).length + 1 := by
    fin_cases r <;> fin_cases j <;> simp at hj <;> decide
  exact not_isRightDescent_of_invCountD5 cs hinv hstep

private lemma dD4_isReduced_and_minCosetRep {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) (r : Fin 8) :
    cs.length (cs.wordProd (dD4Words r)) = (dD4Words r).length ∧
      cs.IsMinimalCosetRep {0, 1, 2} (cs.wordProd (dD4Words r)) := by
  have hinv : invCountD5 (wordSignedD5 (dD4Words r)) = (dD4Words r).length := by
    fin_cases r <;> decide
  obtain ⟨_, hlen⟩ := isReduced_and_length_of_invCountD5 cs hinv
  refine ⟨hlen, cs.isMinimalCosetRep_iff.mpr fun j hj ↦ ?_⟩
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using hj
  have hstep : invCountD5 (wordSignedD5 (dD4Words r ++ [j])) = (dD4Words r).length + 1 := by
    rcases hj_cases with rfl | rfl | rfl <;> fin_cases r <;> decide
  exact not_isRightDescent_of_invCountD5 cs hinv hstep

private lemma d5_simple_comm {W : Type*} [Group W] (cs : CoxeterSystem coxeterMatrixD5Paper W)
    {i j : Fin 5} (hm : coxeterMatrixD5Paper i j = 2) :
    cs.simple i * cs.simple j = cs.simple j * cs.simple i := by
  have hpow : (cs.simple i * cs.simple j) ^ 2 = 1 := hm ▸ cs.simple_mul_simple_pow i j
  rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, cs.inv_simple, cs.inv_simple] at hpow
  exact hpow

private lemma d5_simple_braid {W : Type*} [Group W] (cs : CoxeterSystem coxeterMatrixD5Paper W)
    {i j : Fin 5} (hm : coxeterMatrixD5Paper i j = 3) :
    cs.simple i * cs.simple j * cs.simple i = cs.simple j * cs.simple i * cs.simple j := by
  have hpow : (cs.simple i * cs.simple j) ^ 3 = 1 := hm ▸ cs.simple_mul_simple_pow i j
  have h1 : (cs.simple i * cs.simple j * cs.simple i) *
      (cs.simple j * cs.simple i * cs.simple j) = 1 := by
    simpa [pow_succ, pow_zero, mul_assoc] using hpow
  rw [mul_eq_one_iff_eq_inv] at h1
  simpa [mul_inv_rev, mul_assoc, cs.inv_simple] using h1

private lemma comm_right {G : Type*} [Group G] {a b : G} (h : a * b = b * a) (x : G) :
    a * (b * x) = b * (a * x) := by
  rw [← mul_assoc, h, mul_assoc]

private lemma braid_right {G : Type*} [Group G] {a b : G}
    (h : a * b * a = b * a * b) (x : G) :
    a * (b * (a * x)) = b * (a * (b * x)) := by
  simp only [← mul_assoc]
  rw [h]

private def embed3 : Fin 3 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 2

private def embed4 : Fin 4 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3

private def dD4StepTable (i : Fin 4) (r : Fin 8) : Fin 8 × Option (Fin 3) :=
  match r, i with
  | 0, 0 => (0, some 0) | 0, 1 => (0, some 1) | 0, 2 => (0, some 2) | 0, 3 => (1, none)
  | 1, 0 => (1, some 0) | 1, 1 => (2, none)   | 1, 2 => (1, some 2) | 1, 3 => (0, none)
  | 2, 0 => (3, none)   | 2, 1 => (1, none)   | 2, 2 => (4, none)   | 2, 3 => (2, some 1)
  | 3, 0 => (2, none)   | 3, 1 => (3, some 0) | 3, 2 => (5, none)   | 3, 3 => (3, some 1)
  | 4, 0 => (5, none)   | 4, 1 => (4, some 2) | 4, 2 => (2, none)   | 4, 3 => (4, some 1)
  | 5, 0 => (4, none)   | 5, 1 => (6, none)   | 5, 2 => (3, none)   | 5, 3 => (5, some 1)
  | 6, 0 => (6, some 2) | 6, 1 => (5, none)   | 6, 2 => (6, some 0) | 6, 3 => (7, none)
  | 7, 0 => (7, some 2) | 7, 1 => (7, some 1) | 7, 2 => (7, some 0) | 7, 3 => (6, none)

private def cD5StepTable (i : Fin 5) (r : Fin 10) : Fin 10 × Option (Fin 4) :=
  match r, i with
  | 0, 0 => (0, some 0) | 0, 1 => (0, some 1) | 0, 2 => (0, some 2)
  | 0, 3 => (0, some 3) | 0, 4 => (1, none)
  | 1, 0 => (1, some 0) | 1, 1 => (1, some 1) | 1, 2 => (1, some 2)
  | 1, 3 => (2, none)   | 1, 4 => (0, none)
  | 2, 0 => (2, some 0) | 2, 1 => (3, none)   | 2, 2 => (2, some 2)
  | 2, 3 => (1, none)   | 2, 4 => (2, some 3)
  | 3, 0 => (4, none)   | 3, 1 => (2, none)   | 3, 2 => (5, none)
  | 3, 3 => (3, some 1) | 3, 4 => (3, some 3)
  | 4, 0 => (3, none)   | 4, 1 => (4, some 0) | 4, 2 => (6, none)
  | 4, 3 => (4, some 1) | 4, 4 => (4, some 3)
  | 5, 0 => (6, none)   | 5, 1 => (5, some 2) | 5, 2 => (3, none)
  | 5, 3 => (5, some 1) | 5, 4 => (5, some 3)
  | 6, 0 => (5, none)   | 6, 1 => (7, none)   | 6, 2 => (4, none)
  | 6, 3 => (6, some 1) | 6, 4 => (6, some 3)
  | 7, 0 => (7, some 2) | 7, 1 => (6, none)   | 7, 2 => (7, some 0)
  | 7, 3 => (8, none)   | 7, 4 => (7, some 3)
  | 8, 0 => (8, some 2) | 8, 1 => (8, some 1) | 8, 2 => (8, some 0)
  | 8, 3 => (7, none)   | 8, 4 => (9, none)
  | 9, 0 => (9, some 2) | 9, 1 => (9, some 1) | 9, 2 => (9, some 0)
  | 9, 3 => (9, some 3) | 9, 4 => (8, none)

private lemma wordProd_dD4Step {W : Type*} [Group W] (cs : CoxeterSystem coxeterMatrixD5Paper W)
    (i : Fin 4) (r : Fin 8) :
    let p := dD4StepTable i r
    cs.simple (embed4 i) * cs.wordProd (dD4Words r) =
      cs.wordProd (dD4Words p.1) *
        match p.2 with | none => 1 | some k => cs.simple (embed3 k) := by
  dsimp only
  have hrhs : (cs.wordProd (dD4Words (dD4StepTable i r).1) *
      match (dD4StepTable i r).2 with | none => 1 | some k => cs.simple (embed3 k)) =
      cs.wordProd (dD4Words (dD4StepTable i r).1 ++
        Option.toList ((dD4StepTable i r).2.map embed3)) := by
    cases (dD4StepTable i r).2 <;> simp [cs.wordProd_append, cs.wordProd_singleton]
  rw [← cs.wordProd_cons, hrhs]
  have c02 := d5_simple_comm cs (i := 0) (j := 2) (by simp)
  have c03 := d5_simple_comm cs (i := 0) (j := 3) (by simp)
  have c20 := c02.symm
  have c23 := d5_simple_comm cs (i := 2) (j := 3) (by simp)
  have c30 := c03.symm
  have c32 := c23.symm
  have b01 := d5_simple_braid cs (i := 0) (j := 1) (by simp)
  have b10 := b01.symm
  have b12 := d5_simple_braid cs (i := 1) (j := 2) (by simp)
  have b21 := b12.symm
  have b13 := d5_simple_braid cs (i := 1) (j := 3) (by simp)
  have b31 := b13.symm
  fin_cases r <;> fin_cases i <;>
    simp only [dD4StepTable, dD4Words, embed4, embed3, Option.map, Option.toList,
      List.cons_append, List.nil_append, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil]
  case «1».«0» => rw [comm_right c03]
  case «1».«2» => rw [comm_right c23]
  case «1».«3» => rw [cs.simple_mul_simple_cancel_left]
  case «2».«1» => rw [cs.simple_mul_simple_cancel_left]
  case «2».«3» => rw [braid_right b31]
  case «3».«0» => rw [cs.simple_mul_simple_cancel_left]
  case «3».«1» => rw [braid_right b10, comm_right c03]
  case «3».«2» => rw [comm_right c20]
  case «3».«3» => rw [comm_right c30, braid_right b31]
  case «4».«1» => rw [braid_right b12, comm_right c23]
  case «4».«2» => rw [cs.simple_mul_simple_cancel_left]
  case «4».«3» => rw [comm_right c32, braid_right b31]
  case «5».«0» => rw [cs.simple_mul_simple_cancel_left]
  case «5».«2» => rw [comm_right c02, cs.simple_mul_simple_cancel_left]
  case «5».«3» => rw [comm_right c30, comm_right c32, braid_right b31]
  case «6».«0» => rw [braid_right b01, braid_right b12, comm_right c23]
  case «6».«1» => rw [cs.simple_mul_simple_cancel_left]
  case «6».«2» => rw [comm_right c02, braid_right b21, braid_right b10, comm_right c03,
      comm_right c20]
  case «7».«0» => rw [comm_right c03, braid_right b01, braid_right b12, comm_right c23]
  case «7».«1» => rw [braid_right b13, comm_right c30, comm_right c32, braid_right b31]
  case «7».«2» => rw [comm_right c02, comm_right c23, braid_right b21, braid_right b10,
      comm_right c03, comm_right c20]
  case «7».«3» => rw [cs.simple_mul_simple_cancel_left]

private lemma wordProd_cD5Step {W : Type*} [Group W] (cs : CoxeterSystem coxeterMatrixD5Paper W)
    (i : Fin 5) (r : Fin 10) :
    let p := cD5StepTable i r
    cs.simple i * cD5 cs r =
      cD5 cs p.1 *
        match p.2 with | none => 1 | some k => cs.simple (embed4 k) := by
  dsimp only [cD5]
  have hrhs : (cs.wordProd (cD5Words (cD5StepTable i r).1) *
      match (cD5StepTable i r).2 with | none => 1 | some k => cs.simple (embed4 k)) =
      cs.wordProd (cD5Words (cD5StepTable i r).1 ++
        Option.toList ((cD5StepTable i r).2.map embed4)) := by
    cases (cD5StepTable i r).2 <;> simp [cs.wordProd_append, cs.wordProd_singleton]
  rw [← cs.wordProd_cons, hrhs]
  have c02 := d5_simple_comm cs (i := 0) (j := 2) (by simp)
  have c03 := d5_simple_comm cs (i := 0) (j := 3) (by simp)
  have c04 := d5_simple_comm cs (i := 0) (j := 4) (by simp)
  have c14 := d5_simple_comm cs (i := 1) (j := 4) (by simp)
  have c20 := c02.symm
  have c23 := d5_simple_comm cs (i := 2) (j := 3) (by simp)
  have c24 := d5_simple_comm cs (i := 2) (j := 4) (by simp)
  have c30 := c03.symm
  have c32 := c23.symm
  have c40 := c04.symm
  have c41 := c14.symm
  have c42 := c24.symm
  have b01 := d5_simple_braid cs (i := 0) (j := 1) (by simp)
  have b10 := b01.symm
  have b12 := d5_simple_braid cs (i := 1) (j := 2) (by simp)
  have b21 := b12.symm
  have b13 := d5_simple_braid cs (i := 1) (j := 3) (by simp)
  have b31 := b13.symm
  have b34 := d5_simple_braid cs (i := 3) (j := 4) (by simp)
  have b43 := b34.symm
  fin_cases r <;> fin_cases i <;>
    simp only [cD5StepTable, cD5Words, embed4, Option.map, Option.toList, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, List.cons_append, List.nil_append, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_nil]
  case «1».«0» => rw [comm_right c04]
  case «1».«1» => rw [comm_right c14]
  case «1».«2» => rw [comm_right c24]
  case «1».«4» => rw [cs.simple_mul_simple_cancel_left]
  case «2».«0» => rw [comm_right c03, comm_right c04]
  case «2».«2» => rw [comm_right c23, comm_right c24]
  case «2».«3» => rw [cs.simple_mul_simple_cancel_left]
  case «2».«4» => rw [braid_right b43]
  case «3».«1» => rw [cs.simple_mul_simple_cancel_left]
  case «3».«3» => rw [braid_right b31, comm_right c14]
  case «3».«4» => rw [comm_right c41, braid_right b43]
  case «4».«0» => rw [cs.simple_mul_simple_cancel_left]
  case «4».«1» => rw [braid_right b10, comm_right c03, comm_right c04]
  case «4».«2» => rw [comm_right c20]
  case «4».«3» => rw [comm_right c30, braid_right b31, comm_right c14]
  case «4».«4» => rw [comm_right c40, comm_right c41, braid_right b43]
  case «5».«1» => rw [braid_right b12, comm_right c23, comm_right c24]
  case «5».«2» => rw [cs.simple_mul_simple_cancel_left]
  case «5».«3» => rw [comm_right c32, braid_right b31, comm_right c14]
  case «5».«4» => rw [comm_right c42, comm_right c41, braid_right b43]
  case «6».«0» => rw [cs.simple_mul_simple_cancel_left]
  case «6».«2» => rw [comm_right c02, cs.simple_mul_simple_cancel_left]
  case «6».«3» => rw [comm_right c30, comm_right c32, braid_right b31, comm_right c14]
  case «6».«4» => rw [comm_right c40, comm_right c42, comm_right c41, braid_right b43]
  case «7».«0» => rw [braid_right b01, braid_right b12, comm_right c23, comm_right c24]
  case «7».«1» => rw [cs.simple_mul_simple_cancel_left]
  case «7».«2» => rw [comm_right c02, braid_right b21, braid_right b10, comm_right c03,
      comm_right c04, comm_right c20]
  case «7».«4» => rw [comm_right c41, comm_right c40, comm_right c42, comm_right c41,
      braid_right b43]
  case «8».«0» => rw [comm_right c03, braid_right b01, braid_right b12, comm_right c23,
      comm_right c24]
  case «8».«1» => rw [braid_right b13, comm_right c30, comm_right c32, braid_right b31,
      comm_right c14]
  case «8».«2» => rw [comm_right c02, comm_right c23, braid_right b21, braid_right b10,
      comm_right c03, comm_right c04, comm_right c20]
  case «8».«3» => rw [cs.simple_mul_simple_cancel_left]
  case «9».«0» => rw [comm_right c04, comm_right c03, braid_right b01, braid_right b12,
      comm_right c23, comm_right c24]
  case «9».«1» => rw [comm_right c14, braid_right b13, comm_right c30, comm_right c32,
      braid_right b31, comm_right c14]
  case «9».«2» => rw [comm_right c02, comm_right c24, comm_right c23, braid_right b21,
      braid_right b10, comm_right c03, comm_right c04, comm_right c20]
  case «9».«3» => rw [braid_right b34, comm_right c41, comm_right c40, comm_right c42,
      comm_right c41, braid_right b43]
  case «9».«4» => rw [cs.simple_mul_simple_cancel_left]

private lemma exists_cD5_mul_parabolic {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) (w : W) :
    ∃ r : Fin 10, ∃ x ∈ cs.parabolic {j : Fin 5 | j < 4}, w = cD5 cs r * x := by
  refine cs.simple_induction_left (p := fun u ↦
    ∃ r : Fin 10, ∃ x ∈ cs.parabolic {j : Fin 5 | j < 4}, u = cD5 cs r * x) w
    ⟨0, 1, one_mem _, by simp [cD5, cD5Words]⟩ fun u i ⟨r, x, hx, hu⟩ ↦ ?_
  let p := cD5StepTable i r
  have hstep := wordProd_cD5Step cs i r
  dsimp only at hstep
  let g : W := match p.2 with | none => 1 | some k => cs.simple (embed4 k)
  have hg : g ∈ cs.parabolic {j : Fin 5 | j < 4} := by
    dsimp only [g]
    cases hk : p.2 with
    | none => exact one_mem _
    | some k =>
      refine cs.simple_mem_parabolic ?_
      change embed4 k < 4
      fin_cases k <;> decide
  refine ⟨p.1, g * x, Subgroup.mul_mem _ hg hx, ?_⟩
  rw [hu, ← mul_assoc, hstep, mul_assoc]

private lemma exists_dD4_mul_parabolic {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) {x : W}
    (hx : x ∈ cs.parabolic {j : Fin 5 | j < 4}) :
    ∃ r : Fin 8, ∃ z ∈ cs.parabolic {0, 1, 2}, x = cs.wordProd (dD4Words r) * z := by
  obtain ⟨ω, -, hω_mem, hω_eq⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hx
  rw [← hω_eq]
  clear hx hω_eq
  induction ω with
  | nil => exact ⟨0, 1, one_mem _, by simp [dD4Words]⟩
  | cons a l ih =>
    have ha : a < 4 := hω_mem a List.mem_cons_self
    obtain ⟨r, z, hz, hl⟩ := ih fun b hb ↦ hω_mem b (List.mem_cons_of_mem a hb)
    let i : Fin 4 := ⟨a.val, ha⟩
    have hai : a = embed4 i := by
      dsimp only [i]
      fin_cases a <;> simp at ha <;> rfl
    let p := dD4StepTable i r
    have hstep := wordProd_dD4Step cs i r
    dsimp only at hstep
    let g : W := match p.2 with | none => 1 | some k => cs.simple (embed3 k)
    have hg : g ∈ cs.parabolic ({0, 1, 2} : Set (Fin 5)) := by
      dsimp only [g]
      cases hk : p.2 with
      | none => exact one_mem _
      | some k =>
        refine cs.simple_mem_parabolic ?_
        fin_cases k <;> simp [embed3]
    refine ⟨p.1, g * z, Subgroup.mul_mem _ hg hz, ?_⟩
    rw [cs.wordProd_cons, hl, hai, ← mul_assoc, hstep, mul_assoc]

private lemma parabolic_012_card_and_length {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) :
    let _ : Fintype (cs.parabolic ({0, 1, 2} : Set (Fin 5))) := Fintype.ofFinite _
    Fintype.card (cs.parabolic ({0, 1, 2} : Set (Fin 5))) = 24 ∧
      ∀ z ∈ cs.parabolic ({0, 1, 2} : Set (Fin 5)), cs.length z ≤ 6 := by
  let P3 : Set (Fin 5) := {0, 1, 2}
  let _ : Fintype (cs.parabolic P3) := Fintype.ofFinite _
  let csA := TauCeti.permCoxeterSystem 4
  let f : Fin 3 → Fin 5 := ![0, 1, 2]
  have hf_mat : ∀ i j : Fin 3, (CoxeterMatrix.A (4 - 1)) i j = coxeterMatrixD5Paper (f i) (f j) :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [f, CoxeterMatrix.A]
  have hrange : Set.range f = P3 := by
    ext x
    simp only [Set.mem_range, P3, Set.mem_insert_iff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  let φ : Equiv.Perm (Fin 4) →* cs.parabolic P3 :=
    MonoidHom.codRestrict (csA.parabolicHom cs hf_mat) (cs.parabolic P3) fun σ ↦ by
      rw [← hrange, ← csA.range_parabolicHom (cs' := cs) hf_mat]
      exact Set.mem_range_self σ
  have hφ_inj : Function.Injective φ := fun a b hab ↦
    (csA.parabolicHom_injective (cs' := cs) hf_mat) (congrArg Subtype.val hab)
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    rw [← hrange, ← csA.range_parabolicHom (cs' := cs) hf_mat] at hy
    obtain ⟨a, ha⟩ := hy
    exact ⟨a, Subtype.ext ha⟩
  let eW : Equiv.Perm (Fin 4) ≃* cs.parabolic P3 := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [← Fintype.card_congr eW.toEquiv, Fintype.card_perm, Fintype.card_fin]
    rfl
  · obtain ⟨σ, hσ⟩ := hφ_surj ⟨z, hz⟩
    have hz_eq : csA.parabolicHom cs hf_mat σ = z := congrArg Subtype.val hσ
    obtain ⟨ω, hred, rfl⟩ := csA.exists_isReduced σ
    have hmap : csA.parabolicHom cs hf_mat (csA.wordProd ω) = cs.wordProd (ω.map f) := by
      clear hz_eq hσ hred
      induction ω with
      | nil => simp
      | cons a l ih => simp [csA.wordProd_cons, cs.wordProd_cons, csA.parabolicHom_simple, ih]
    rw [← hz_eq, hmap]
    refine (cs.length_wordProd_le (ω.map f)).trans ?_
    rw [List.length_map, ← hred.eq, TauCeti.permCoxeterSystem_length_eq_card_inversion]
    have hsub : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
        p.1 < p.2 ∧ csA.wordProd ω p.2 < csA.wordProd ω p.1) ⊆
        Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.1
    exact (Finset.card_le_card hsub).trans (by decide)

private lemma parabolic_D4_card_and_longest {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) :
    let J : Set (Fin 5) := {j : Fin 5 | j < Finset.univ.max' Finset.univ_nonempty}
    let _ : Fintype (cs.parabolic J) := Fintype.ofFinite _
    let ωXWord : List (Fin 5) := [3, 1, 0, 2, 1, 3, 0, 1, 0, 2, 1, 0]
    Fintype.card (cs.parabolic J) = 192 ∧
      (∀ x ∈ cs.parabolic J, cs.length x ≤ 12) ∧
      ((cs.parabolicSystem J).longestElement : W) = cs.wordProd ωXWord ∧
      (cs.parabolicSystem J).length (cs.parabolicSystem J).longestElement = 12 := by
  intro J _ ωXWord
  have hm : (Finset.univ : Finset (Fin 5)).max' Finset.univ_nonempty = 4 :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
  have hJ_eq : J = {j : Fin 5 | j < 4} := by dsimp only [J]; rw [hm]
  let P3 : Set (Fin 5) := {0, 1, 2}
  let _ : Fintype (cs.parabolic P3) := Fintype.ofFinite _
  obtain ⟨hcardP3, hlenP3⟩ := parabolic_012_card_and_length cs
  have hd_inj : Function.Injective (fun r : Fin 8 ↦ cs.wordProd (dD4Words r)) := fun a b hab ↦ by
    have himg := congrArg (fun u ↦ tupleSignedD5 (liftD5 cs u)) hab
    rw [tupleSignedD5_liftD5_wordProd, tupleSignedD5_liftD5_wordProd] at himg
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert himg; decide)
  have hd_memJ : ∀ r : Fin 8, cs.wordProd (dD4Words r) ∈ cs.parabolic J := fun r ↦
    cs.wordProd_mem_parabolic fun j hj ↦ by
      rw [hJ_eq]; fin_cases r <;> fin_cases j <;> simp [dD4Words] at hj ⊢
  have hP3_sub_J : P3 ⊆ J := fun j hj ↦ by
    rw [hJ_eq]; rcases hj with rfl | rfl | rfl <;> change _ < (4 : Fin 5) <;> decide
  let mulMap : Fin 8 × cs.parabolic P3 → cs.parabolic J := fun ⟨r, z⟩ ↦
    ⟨cs.wordProd (dD4Words r) * z.1,
      Subgroup.mul_mem _ (hd_memJ r) (cs.parabolic_mono hP3_sub_J z.2)⟩
  have hmul_inj : Function.Injective mulMap := by
    rintro ⟨r₁, z₁⟩ ⟨r₂, z₂⟩ heq
    have hval : cs.wordProd (dD4Words r₁) * z₁.1 = cs.wordProd (dD4Words r₂) * z₂.1 :=
      congrArg Subtype.val heq
    obtain ⟨_, -, huniq⟩ :=
      cs.existsUnique_isMinimalCosetRep_mul P3 (cs.wordProd (dD4Words r₂) * z₂.1)
    have h1 := huniq (cs.wordProd (dD4Words r₁), z₁.1)
      ⟨(dD4_isReduced_and_minCosetRep cs r₁).2, z₁.2, hval.symm⟩
    have h2 := huniq (cs.wordProd (dD4Words r₂), z₂.1)
      ⟨(dD4_isReduced_and_minCosetRep cs r₂).2, z₂.2, rfl⟩
    have hp := h1.trans h2.symm
    exact Prod.ext (hd_inj (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  have hmul_surj : Function.Surjective mulMap := fun ⟨x, hx⟩ ↦ by
    obtain ⟨r, z, hz, rfl⟩ := exists_dD4_mul_parabolic cs (hJ_eq ▸ hx)
    exact ⟨(r, ⟨z, hz⟩), rfl⟩
  have hcardJ : Fintype.card (cs.parabolic J) = 192 := by
    rw [← Fintype.card_congr (Equiv.ofBijective mulMap ⟨hmul_inj, hmul_surj⟩),
      Fintype.card_prod, Fintype.card_fin, hcardP3]
  have hlenJ : ∀ x ∈ cs.parabolic J, cs.length x ≤ 12 := fun x hx ↦ by
    obtain ⟨r, z, hz, rfl⟩ := exists_dD4_mul_parabolic cs (hJ_eq ▸ hx)
    have hdr_le : (dD4Words r).length ≤ 6 := by fin_cases r <;> decide
    exact (cs.length_mul_le _ _).trans
      (Nat.add_le_add ((dD4_isReduced_and_minCosetRep cs r).1.le.trans hdr_le) (hlenP3 z hz))
  have hωX_mem : cs.wordProd ωXWord ∈ cs.parabolic J :=
    cs.wordProd_mem_parabolic fun j hj ↦ by
      rw [hJ_eq]; fin_cases j <;> simp [ωXWord] at hj ⊢
  have hωX_inv : invCountD5 (wordSignedD5 ωXWord) = 12 := by decide
  obtain ⟨_, hωX_len⟩ := isReduced_and_length_of_invCountD5 cs hωX_inv
  let csJ := cs.parabolicSystem J
  let y₀ : cs.parabolic J := ⟨cs.wordProd ωXWord, hωX_mem⟩
  have hy₀_len : csJ.length y₀ = 12 := by
    rw [cs.parabolicSystem_length J y₀]
    exact hωX_len
  have hlongJ_le : csJ.length csJ.longestElement ≤ 12 := by
    rw [cs.parabolicSystem_length J csJ.longestElement]
    exact hlenJ _ csJ.longestElement.2
  have hy₀_eq : y₀ = csJ.longestElement := by
    have h1 := csJ.length_mul_longestElement_add_length y₀⁻¹
    rw [csJ.length_inv, hy₀_len] at h1
    have h0 : csJ.length (y₀⁻¹ * csJ.longestElement) = 0 := by omega
    exact inv_mul_eq_one.mp (csJ.length_eq_zero_iff.mp h0) |>.symm ▸ rfl
  exact ⟨hcardJ, hlenJ, congrArg Subtype.val hy₀_eq.symm, hy₀_eq ▸ hy₀_len⟩

private lemma deletionNormalForm_cD5_four {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) :
    deletionNormalForm cs (cD5 cs 4) = [0, 1, 3, 4] := by
  have h1 : cs.invShortLexNormalForm (cs.wordProd [0]) = [0] := by
    rw [cs.wordProd_singleton, cs.invShortLexNormalForm_simple]
  have h2 : cs.invShortLexNormalForm (cs.wordProd [0, 1]) = [0, 1] := by
    have hlen2 : cs.length (cs.wordProd [0, 1]) = 2 :=
      (isReduced_and_length_of_invCountD5 cs (ω := [0, 1]) (by decide)).2
    have hne : cs.wordProd [0, 1] ≠ 1 := fun heq ↦ by rw [heq, cs.length_one] at hlen2; omega
    have hfirst : cs.firstRightDescent (cs.wordProd [0, 1]) hne = 1 := by
      rw [cs.firstRightDescent_eq_iff hne]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [cs.isRightDescent_iff, show cs.wordProd [0, 1] * cs.simple 1 = cs.simple 0 by
            simp [cs.wordProd_cons, mul_assoc], cs.length_simple, hlen2]
      · have hj0 : j = 0 := by fin_cases j <;> simp at hj ⊢
        subst hj0
        exact not_isRightDescent_of_invCountD5 cs (by decide) (by decide)
    rw [cs.invShortLexNormalForm_ne_one hne, hfirst,
      show cs.wordProd [0, 1] * cs.simple 1 = cs.wordProd [0] by
        simp [cs.wordProd_cons, mul_assoc], h1]
    rfl
  have h3 : cs.invShortLexNormalForm (cs.wordProd [0, 1, 3]) = [0, 1, 3] := by
    have hlen3 : cs.length (cs.wordProd [0, 1, 3]) = 3 :=
      (isReduced_and_length_of_invCountD5 cs (ω := [0, 1, 3]) (by decide)).2
    have hne : cs.wordProd [0, 1, 3] ≠ 1 := fun heq ↦ by rw [heq, cs.length_one] at hlen3; omega
    have hfirst : cs.firstRightDescent (cs.wordProd [0, 1, 3]) hne = 3 := by
      rw [cs.firstRightDescent_eq_iff hne]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [cs.isRightDescent_iff, show cs.wordProd [0, 1, 3] * cs.simple 3 = cs.wordProd [0, 1] by
            simp [cs.wordProd_cons, mul_assoc],
          (isReduced_and_length_of_invCountD5 cs (ω := [0, 1]) (by decide)).2, hlen3]
        rfl
      · refine not_isRightDescent_of_invCountD5 cs (by decide) ?_
        fin_cases j <;> simp at hj <;> decide
    rw [cs.invShortLexNormalForm_ne_one hne, hfirst,
      show cs.wordProd [0, 1, 3] * cs.simple 3 = cs.wordProd [0, 1] by
        simp [cs.wordProd_cons, mul_assoc], h2]
    rfl
  have hlen4 := (cD5_isReduced_and_minCosetRep cs 4).2.1
  have hne4 : cD5 cs 4 ≠ 1 := fun heq ↦ by
    rw [heq, cs.length_one] at hlen4; simp [cD5Words] at hlen4
  have hfirst4 : cs.firstRightDescent (cD5 cs 4) hne4 = 4 := by
    rw [cs.firstRightDescent_eq_iff hne4]
    refine ⟨?_, fun j hj ↦
      cs.isMinimalCosetRep_iff.mp (cD5_isReduced_and_minCosetRep cs 4).2.2 j hj⟩
    rw [cs.isRightDescent_iff, show cD5 cs 4 * cs.simple 4 = cs.wordProd [0, 1, 3] by
        simp [cD5, cD5Words, cs.wordProd_cons, mul_assoc],
      (isReduced_and_length_of_invCountD5 cs (ω := [0, 1, 3]) (by decide)).2, hlen4]
    rfl
  rw [deletionNormalForm_eq_invShortLexNormalForm, cs.invShortLexNormalForm_ne_one hne4, hfirst4,
    show cD5 cs 4 * cs.simple 4 = cs.wordProd [0, 1, 3] by
      simp [cD5, cD5Words, cs.wordProd_cons, mul_assoc], h3]
  rfl

private lemma deletionNormalForm_cD5_five {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) :
    deletionNormalForm cs (cD5 cs 5) = [2, 1, 3, 4] := by
  have h1 : cs.invShortLexNormalForm (cs.wordProd [2]) = [2] := by
    rw [cs.wordProd_singleton, cs.invShortLexNormalForm_simple]
  have h2 : cs.invShortLexNormalForm (cs.wordProd [2, 1]) = [2, 1] := by
    have hlen2 : cs.length (cs.wordProd [2, 1]) = 2 :=
      (isReduced_and_length_of_invCountD5 cs (ω := [2, 1]) (by decide)).2
    have hne : cs.wordProd [2, 1] ≠ 1 := fun heq ↦ by rw [heq, cs.length_one] at hlen2; omega
    have hfirst : cs.firstRightDescent (cs.wordProd [2, 1]) hne = 1 := by
      rw [cs.firstRightDescent_eq_iff hne]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [cs.isRightDescent_iff, show cs.wordProd [2, 1] * cs.simple 1 = cs.simple 2 by
            simp [cs.wordProd_cons, mul_assoc], cs.length_simple, hlen2]
      · have hj0 : j = 0 := by fin_cases j <;> simp at hj ⊢
        subst hj0
        exact not_isRightDescent_of_invCountD5 cs (by decide) (by decide)
    rw [cs.invShortLexNormalForm_ne_one hne, hfirst,
      show cs.wordProd [2, 1] * cs.simple 1 = cs.wordProd [2] by
        simp [cs.wordProd_cons, mul_assoc], h1]
    rfl
  have h3 : cs.invShortLexNormalForm (cs.wordProd [2, 1, 3]) = [2, 1, 3] := by
    have hlen3 : cs.length (cs.wordProd [2, 1, 3]) = 3 :=
      (isReduced_and_length_of_invCountD5 cs (ω := [2, 1, 3]) (by decide)).2
    have hne : cs.wordProd [2, 1, 3] ≠ 1 := fun heq ↦ by rw [heq, cs.length_one] at hlen3; omega
    have hfirst : cs.firstRightDescent (cs.wordProd [2, 1, 3]) hne = 3 := by
      rw [cs.firstRightDescent_eq_iff hne]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [cs.isRightDescent_iff, show cs.wordProd [2, 1, 3] * cs.simple 3 = cs.wordProd [2, 1] by
            simp [cs.wordProd_cons, mul_assoc],
          (isReduced_and_length_of_invCountD5 cs (ω := [2, 1]) (by decide)).2, hlen3]
        rfl
      · refine not_isRightDescent_of_invCountD5 cs (by decide) ?_
        fin_cases j <;> simp at hj <;> decide
    rw [cs.invShortLexNormalForm_ne_one hne, hfirst,
      show cs.wordProd [2, 1, 3] * cs.simple 3 = cs.wordProd [2, 1] by
        simp [cs.wordProd_cons, mul_assoc], h2]
    rfl
  have hlen5 := (cD5_isReduced_and_minCosetRep cs 5).2.1
  have hne5 : cD5 cs 5 ≠ 1 := fun heq ↦ by
    rw [heq, cs.length_one] at hlen5; simp [cD5Words] at hlen5
  have hfirst5 : cs.firstRightDescent (cD5 cs 5) hne5 = 4 := by
    rw [cs.firstRightDescent_eq_iff hne5]
    refine ⟨?_, fun j hj ↦
      cs.isMinimalCosetRep_iff.mp (cD5_isReduced_and_minCosetRep cs 5).2.2 j hj⟩
    rw [cs.isRightDescent_iff, show cD5 cs 5 * cs.simple 4 = cs.wordProd [2, 1, 3] by
        simp [cD5, cD5Words, cs.wordProd_cons, mul_assoc],
      (isReduced_and_length_of_invCountD5 cs (ω := [2, 1, 3]) (by decide)).2, hlen5]
    rfl
  rw [deletionNormalForm_eq_invShortLexNormalForm, cs.invShortLexNormalForm_ne_one hne5, hfirst5,
    show cD5 cs 5 * cs.simple 4 = cs.wordProd [2, 1, 3] by
      simp [cD5, cD5Words, cs.wordProd_cons, mul_assoc], h3]
  rfl

private lemma cD5_strictMono_coxDeletionLT {W : Type*} [Group W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) :
    ∀ ⦃a b : Fin 10⦄, a < b → coxDeletionLT cs (cD5 cs a) (cD5 cs b) := by
  have hstep_sub : ∀ (a b : Fin 10),
      (cD5Words a).Sublist (cD5Words b) → (cD5Words a).length < (cD5Words b).length →
      coxDeletionLT cs (cD5 cs a) (cD5 cs b) := fun a b hsub hlt ↦ by
    refine coxDeletionLT_of_bruhatLT_ne cs
      (cs.bruhatLE_wordProd_of_sublist (cD5_isReduced_and_minCosetRep cs b).1 hsub) ?_
    intro heq
    have hlen := congrArg cs.length heq
    rw [(cD5_isReduced_and_minCosetRep cs a).2.1, (cD5_isReduced_and_minCosetRep cs b).2.1] at hlen
    omega
  have h01 : coxDeletionLT cs (cD5 cs 0) (cD5 cs 1) := hstep_sub 0 1 (by decide) (by decide)
  have h12 : coxDeletionLT cs (cD5 cs 1) (cD5 cs 2) := hstep_sub 1 2 (by decide) (by decide)
  have h23 : coxDeletionLT cs (cD5 cs 2) (cD5 cs 3) := hstep_sub 2 3 (by decide) (by decide)
  have h34 : coxDeletionLT cs (cD5 cs 3) (cD5 cs 4) := hstep_sub 3 4 (by decide) (by decide)
  have h45 : coxDeletionLT cs (cD5 cs 4) (cD5 cs 5) := by
    rw [coxDeletionLT_iff, deletionNormalForm_cD5_four cs, deletionNormalForm_cD5_five cs]
    change deletionLT (([0] : List (Fin 5)) ++ [1, 3, 4]) ([2] ++ [1, 3, 4])
    rw [deletionLT_append_right_iff, deletionLT_singleton_iff]
    decide
  have h56 : coxDeletionLT cs (cD5 cs 5) (cD5 cs 6) := hstep_sub 5 6 (by decide) (by decide)
  have h67 : coxDeletionLT cs (cD5 cs 6) (cD5 cs 7) := hstep_sub 6 7 (by decide) (by decide)
  have h78 : coxDeletionLT cs (cD5 cs 7) (cD5 cs 8) := hstep_sub 7 8 (by decide) (by decide)
  have h89 : coxDeletionLT cs (cD5 cs 8) (cD5 cs 9) := hstep_sub 8 9 (by decide) (by decide)
  have hchain : ∀ k : ℕ, (hk : k + 1 < 10) →
      coxDeletionLT cs (cD5 cs ⟨k, by omega⟩) (cD5 cs ⟨k + 1, hk⟩) := by
    intro k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨
        k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h67
    · exact h78
    · exact h89
  suffices H : ∀ (d a : ℕ) (hb : a + d + 1 < 10),
      coxDeletionLT cs (cD5 cs ⟨a, by omega⟩) (cD5 cs ⟨a + d + 1, hb⟩) by
    intro a b hab
    have hd : b.val = a.val + (b.val - a.val - 1) + 1 := by omega
    have hb_eq : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext hd
    rw [hb_eq]
    exact H (b.val - a.val - 1) a.val (by omega)
  intro d
  induction d with
  | zero => intro a hb; exact hchain a hb
  | succ d ih =>
    intro a hb
    exact coxDeletionLT_trans cs (ih a (by omega))
      (hchain (a + d + 1) (by simpa [Nat.add_assoc] using hb))

/-- Full formalization of the `D_5` counterexample (`main.tex:846-888`): for every finite Coxeter
system `cs : CoxeterSystem coxeterMatrixD5Paper W` and `X = cs.parabolic {j | j < 4}` (`|X| = 192`,
`|W| = 10 |X| = 1920`), `cD5 cs` enumerates the 10 minimal coset representatives `C`, `ω_0`
stabilizes both cosets `s_1 s_2 s_4 s_5 X` (`cD5 cs 4`) and `s_3 s_2 s_4 s_5 X` (`cD5 cs 5`),
`L(s_1 s_2 s_4 s_5) = 4 |X| + 1`, `L(ω_0 s_1 s_2 s_4 s_5) = 5 |X|`, and
`L(s_1 s_2 s_4 s_5) + L(ω_0 s_1 s_2 s_4 s_5) = 9 |X| + 1` while `|W| + 1 = 10 |X| + 1`. -/
theorem d5_duality_counterexample {W : Type*} [Group W] [Fintype W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) :
    let J : Set (Fin 5) := {j : Fin 5 | j < Finset.univ.max' Finset.univ_nonempty}
    let _ : Fintype (cs.parabolic J) := Fintype.ofFinite _
    let cardX := Fintype.card (cs.parabolic J)
    let w := cD5 cs 4
    let w' := cD5 cs 5
    cardX = 192 ∧
    Fintype.card W = 10 * cardX ∧
    (∀ r : Fin 10, cs.IsMinimalCosetRep J (cD5 cs r)) ∧
    (∀ u : W, cs.IsMinimalCosetRep J u → ∃ r : Fin 10, cD5 cs r = u) ∧
    cs.longestElement * w = w * ((cs.parabolicSystem J).longestElement : W) ∧
    cs.longestElement * w' = w' * ((cs.parabolicSystem J).longestElement : W) ∧
    algoLabel cs w = 4 * cardX + 1 ∧
    algoLabel cs (cs.longestElement * w) = 5 * cardX ∧
    algoLabel cs w + algoLabel cs (cs.longestElement * w) = 9 * cardX + 1 := by
  intro J instFJ cardX w w'
  have hm : (Finset.univ : Finset (Fin 5)).max' Finset.univ_nonempty = 4 :=
    (Finset.max'_eq_iff _ _ _).mpr ⟨Finset.mem_univ _, fun b _ ↦ Fin.le_last b⟩
  have hJ_eq : J = {j : Fin 5 | j < 4} := by dsimp only [J]; rw [hm]
  obtain ⟨hcardX0, hlenX, hωJ_coe, hωJ_len⟩ := parabolic_D4_card_and_longest cs
  have hcardX : cardX = 192 := by
    dsimp only [cardX]
    convert hcardX0
  have hc_rep : ∀ r : Fin 10, cs.IsMinimalCosetRep J (cD5 cs r) := fun r ↦ by
    rw [hJ_eq]; exact (cD5_isReduced_and_minCosetRep cs r).2.2
  have hc_lt : ∀ ⦃a b : Fin 10⦄, a < b → coxDeletionLT cs (cD5 cs a) (cD5 cs b) :=
    cD5_strictMono_coxDeletionLT cs
  have hc_inj : Function.Injective (cD5 cs) := fun a b hab ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact ne_of_coxDeletionLT cs (hc_lt h) hab
    · exact (ne_of_coxDeletionLT cs (hc_lt h)).symm hab
  let mulW : Fin 10 × cs.parabolic J → W := fun ⟨r, x⟩ ↦ cD5 cs r * x.1
  have hmulW_inj : Function.Injective mulW := by
    rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ heq
    dsimp only [mulW] at heq
    obtain ⟨_, -, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul J (cD5 cs r₂ * x₂.1)
    have h1 := huniq (cD5 cs r₁, x₁.1) ⟨hc_rep r₁, x₁.2, heq.symm⟩
    have h2 := huniq (cD5 cs r₂, x₂.1) ⟨hc_rep r₂, x₂.2, rfl⟩
    have hp := h1.trans h2.symm
    exact Prod.ext (hc_inj (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  have hmulW_surj : Function.Surjective mulW := fun u ↦ by
    obtain ⟨r, x, hx, rfl⟩ := exists_cD5_mul_parabolic cs u
    exact ⟨(r, ⟨x, hJ_eq ▸ hx⟩), rfl⟩
  have hcardW : Fintype.card W = 10 * cardX := by
    dsimp only [cardX]
    rw [← Fintype.card_congr (Equiv.ofBijective mulW ⟨hmulW_inj, hmulW_surj⟩),
      Fintype.card_prod, Fintype.card_fin]
  have hc_surj : ∀ u : W, cs.IsMinimalCosetRep J u → ∃ r : Fin 10, cD5 cs r = u := fun u hu ↦ by
    obtain ⟨⟨r, x⟩, hrx⟩ := hmulW_surj u
    dsimp only [mulW] at hrx
    obtain ⟨_, -, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul J u
    have h1 := huniq (cD5 cs r, x.1) ⟨hc_rep r, x.2, hrx.symm⟩
    have h2 := huniq (u, 1) ⟨hu, one_mem _, (mul_one u).symm⟩
    exact ⟨r, congrArg Prod.fst (h1.trans h2.symm)⟩
  have hlenW_le : ∀ u : W, cs.length u ≤ 20 := fun u ↦ by
    obtain ⟨r, x, hx, rfl⟩ := exists_cD5_mul_parabolic cs u
    have hcr_le : (cD5Words r).length ≤ 8 := by fin_cases r <;> decide
    exact (cs.length_mul_le _ _).trans
      (Nat.add_le_add ((cD5_isReduced_and_minCosetRep cs r).2.1.le.trans hcr_le)
        (hlenX x (hJ_eq ▸ hx)))
  let ω0Word : List (Fin 5) :=
    [4, 3, 1, 0, 2, 1, 3, 4, 3, 1, 0, 2, 1, 3, 0, 1, 0, 2, 1, 0]
  have hω0_inv : invCountD5 (wordSignedD5 ω0Word) = 20 := by decide
  have hω0_len : cs.length (cs.wordProd ω0Word) = 20 :=
    (isReduced_and_length_of_invCountD5 cs hω0_inv).2
  have hω0_eq : cs.longestElement = cs.wordProd ω0Word := by
    have hle := hlenW_le cs.longestElement
    have h1 := cs.length_mul_longestElement_add_length (cs.wordProd ω0Word)⁻¹
    rw [cs.length_inv, hω0_len] at h1
    have h0 : cs.length ((cs.wordProd ω0Word)⁻¹ * cs.longestElement) = 0 := by omega
    exact (inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h0)).symm
  have hlen_ω0 : cs.length cs.longestElement = 20 := by rw [hω0_eq, hω0_len]
  let csJ := cs.parabolicSystem J
  have hωJ_coe' : (csJ.longestElement : W) =
      cs.wordProd [3, 1, 0, 2, 1, 3, 0, 1, 0, 2, 1, 0] := hωJ_coe
  obtain ⟨hc2_min4, hswap4, -, hsum4, -⟩ := duality_step4_cosetSwap cs J (hc_rep 4)
  obtain ⟨r4, hr4⟩ := hc_surj (cs.longestElement * cD5 cs 4 * (csJ.longestElement : W)) hc2_min4
  have hr4_len : (cD5Words r4).length = 4 := by
    have h1 := (cD5_isReduced_and_minCosetRep cs r4).2.1
    have h4len : cs.length (cD5 cs 4) = 4 := (cD5_isReduced_and_minCosetRep cs 4).2.1
    change cs.length (cD5 cs 4) +
        cs.length (cs.longestElement * cD5 cs 4 * (csJ.longestElement : W)) +
        csJ.length csJ.longestElement = cs.length cs.longestElement at hsum4
    rw [← hr4, h1, h4len, hωJ_len, hlen_ω0] at hsum4
    omega
  have hr4_eq : r4 = 4 := by
    have h45 : r4 = 4 ∨ r4 = 5 := by fin_cases r4 <;> simp [cD5Words] at hr4_len ⊢
    rcases h45 with h | h
    · exact h
    · exfalso
      have hprod4 : cs.longestElement * cD5 cs 4 * (csJ.longestElement : W) =
          cs.wordProd (ω0Word ++ cD5Words 4 ++ [3, 1, 0, 2, 1, 3, 0, 1, 0, 2, 1, 0]) := by
        rw [hω0_eq, cD5, hωJ_coe', cs.wordProd_append, cs.wordProd_append]
      have himg := congrArg (fun g : W ↦ tupleSignedD5 (liftD5 cs g)) hr4
      rw [h, cD5, hprod4, tupleSignedD5_liftD5_wordProd, tupleSignedD5_liftD5_wordProd] at himg
      revert himg; decide
  have hfix4 : cs.longestElement * w = w * (csJ.longestElement : W) := by
    dsimp only [w]
    rw [hswap4, ← hr4, hr4_eq]
  obtain ⟨hc2_min5, hswap5, -, hsum5, -⟩ := duality_step4_cosetSwap cs J (hc_rep 5)
  obtain ⟨r5, hr5⟩ := hc_surj (cs.longestElement * cD5 cs 5 * (csJ.longestElement : W)) hc2_min5
  have hr5_len : (cD5Words r5).length = 4 := by
    have h1 := (cD5_isReduced_and_minCosetRep cs r5).2.1
    have h5len : cs.length (cD5 cs 5) = 4 := (cD5_isReduced_and_minCosetRep cs 5).2.1
    change cs.length (cD5 cs 5) +
        cs.length (cs.longestElement * cD5 cs 5 * (csJ.longestElement : W)) +
        csJ.length csJ.longestElement = cs.length cs.longestElement at hsum5
    rw [← hr5, h1, h5len, hωJ_len, hlen_ω0] at hsum5
    omega
  have hr5_eq : r5 = 5 := by
    have h45 : r5 = 4 ∨ r5 = 5 := by fin_cases r5 <;> simp [cD5Words] at hr5_len ⊢
    rcases h45 with h | h
    · exfalso
      have hprod5 : cs.longestElement * cD5 cs 5 * (csJ.longestElement : W) =
          cs.wordProd (ω0Word ++ cD5Words 5 ++ [3, 1, 0, 2, 1, 3, 0, 1, 0, 2, 1, 0]) := by
        rw [hω0_eq, cD5, hωJ_coe', cs.wordProd_append, cs.wordProd_append]
      have himg := congrArg (fun g : W ↦ tupleSignedD5 (liftD5 cs g)) hr5
      rw [h, cD5, hprod5, tupleSignedD5_liftD5_wordProd, tupleSignedD5_liftD5_wordProd] at himg
      revert himg; decide
    · exact h
  have hfix5 : cs.longestElement * w' = w' * (csJ.longestElement : W) := by
    dsimp only [w']
    rw [hswap5, ← hr5, hr5_eq]
  have hLw : algoLabel cs w = 4 * cardX + 1 := by
    dsimp only [w, cardX]
    have h := duality_step2_cosetRep_of_strictMono cs (cD5 cs) hc_rep hc_surj hc_lt 4
    rwa [Nat.card_eq_fintype_card] at h
  let _ : Fintype J := Fintype.ofFinite J
  have hLωJ : algoLabel cs (csJ.longestElement : W) = cardX := by
    dsimp only [cardX]
    rw [← algoLabel_parabolicSystem_eq cs csJ.longestElement]
    classical
    rw [algoLabel_eq_rank csJ csJ.longestElement]
    have hfilt : (Finset.univ.filter fun y : cs.parabolic J ↦
        coxDeletionLT csJ y csJ.longestElement) = Finset.univ.erase csJ.longestElement := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq]
      exact ⟨fun h ↦ ne_of_coxDeletionLT csJ h,
        fun hne ↦ coxDeletionLT_of_bruhatLT_ne csJ (csJ.isLongest_longestElement.bruhatLE y) hne⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < cardX := by omega
    dsimp only [cardX] at hpos
    omega
  have hLωw : algoLabel cs (cs.longestElement * w) = 5 * cardX := by
    have h1 := duality_step1_rank cs (hc_rep 4) csJ.longestElement.2
    change algoLabel cs (w * (csJ.longestElement : W)) + 1 =
      algoLabel cs w + algoLabel cs (csJ.longestElement : W) at h1
    rw [hLw, hLωJ] at h1
    rw [hfix4]
    omega
  exact ⟨hcardX, hcardW, hc_rep, hc_surj, hfix4, hfix5, hLw, hLωw, by omega⟩

/-- No finite Coxeter system of type `coxeterMatrixD5Paper` (`D_5` with the generator ordering of
`main.tex:852-872`) satisfies `HasDualityProperty`. -/
theorem not_hasDualityProperty_typeD5 {W : Type*} [Group W] [Fintype W]
    (cs : CoxeterSystem coxeterMatrixD5Paper W) : ¬ HasDualityProperty cs := by
  intro hdual
  obtain ⟨hcardX, hcardW, -, -, -, -, -, -, hsum⟩ := d5_duality_counterexample cs
  have hbad := (hasDualityProperty_def cs).mp hdual (cD5 cs 4)
  omega

/-- Non-vacuity witness: there exists a finite Coxeter system of type `coxeterMatrixD5Paper` (`D_5`,
of group order `1920`) on which `HasDualityProperty` fails. -/
theorem exists_coxeterSystem_typeD5_not_hasDualityProperty :
    ∃ (W : Type) (_ : Group W) (_ : Fintype W) (cs : CoxeterSystem coxeterMatrixD5Paper W),
      Fintype.card W = 1920 ∧ ¬ HasDualityProperty cs := by
  let _ : Finite coxeterMatrixD5Paper.Group := finite_coxeterMatrixD5Paper_group
  let _ : Fintype coxeterMatrixD5Paper.Group := Fintype.ofFinite _
  let cs := coxeterMatrixD5Paper.toCoxeterSystem
  obtain ⟨hcardX, hcardW, -⟩ := d5_duality_counterexample cs
  exact ⟨coxeterMatrixD5Paper.Group, inferInstance, inferInstance, cs, by omega,
    not_hasDualityProperty_typeD5 cs⟩

end TypeD5Failure

end Papers.arxiv_2407_07881
