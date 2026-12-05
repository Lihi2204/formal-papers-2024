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

public import Papers.arxiv_2401_15722.Defs
public import Papers.arxiv_2401_15722.GeneralAverage
public import Papers.arxiv_2401_15722.SubspaceBasisCounts

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobiusExt
import Mathlib.Data.Finset.Interval
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_15722.GeneralFormulas

/-!
# Systematic Average Random Access Expectation Formula

Formalization of the Systematic Average Claim in Appendix  (and Remark
) of Gruica, Bar-Lev, Ravagnani, and Yaakobi (*A Combinatorial Perspective on
Random Access Efficiency for DNA Storage*, `arXiv:2401.15722`):

- Full-row-rank property of every systematic matrix (`isSystematic_implies_rank_eq`).
- Enumeration `natCard_systematicMatrices` of systematic `k × n` generator matrices (`q^(k(n-k))`).
- Average expected random-access depth `expTau G i` over all systematic `k × n` generator
  matrices (`avg_expTau_systematic`).

## Main declarations

- `isSystematic_implies_rank_eq`: every systematic `k × n` matrix has rank `k`.
- `natCard_systematicMatrices`: cardinality `q ^ (k * (n - k))` of systematic `k × n` matrices.
- `avg_expTau_systematic`: systematic average expectation formula.

## Source correspondence

- `main.tex` (`arXiv:2401.15722`):
  - Systematic Average Claim (Appendix , L2295–2362):
    `isSystematic_implies_rank_eq`, `natCard_systematicMatrices`, `avg_expTau_systematic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15722

section SystematicAverage

private lemma natCard_subtype_fiber {α β : Type*} [Finite α] (P : α → Prop)
    (s : Finset β) (f : α → β) (hf : ∀ a, P a → f a ∈ s) :
    Nat.card { a : α // P a } = ∑ b ∈ s, Nat.card { a : α // P a ∧ f a = b } := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) fun a ha ↦
    hf a (Finset.mem_filter.mp ha).2]
  refine Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card (Finset.ext fun a ↦ ?_)
  simp [Finset.mem_filter]

private lemma natCard_subtype_split {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card { a : α // P a } =
      Nat.card { a : α // P a ∧ Q a } + Nat.card { a : α // P a ∧ ¬ Q a } := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let e : { a : α // P a } ≃ { a : α // P a ∧ Q a } ⊕ { a : α // P a ∧ ¬ Q a } :=
    ⟨fun a ↦ if h : Q a.1 then Sum.inl ⟨a.1, a.2, h⟩ else Sum.inr ⟨a.1, a.2, h⟩,
     Sum.elim (fun a ↦ ⟨a.1, a.2.1⟩) (fun a ↦ ⟨a.1, a.2.1⟩),
     fun a ↦ by dsimp only; split_ifs <;> rfl,
     by rintro (⟨a, ha, hq⟩ | ⟨a, ha, hq⟩) <;> simp [hq]⟩
  rw [Nat.card_congr e, Nat.card_sum]

private noncomputable def equivSumCompl {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    Fin s ⊕ Fin (n - s) ≃ Fin n :=
  let e1 : Fin s ≃ { x : Fin n // x ∈ S } := (finCongr hS.symm).trans S.equivFin.symm
  let hSc : (Sᶜ : Finset (Fin n)).card = n - s := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let e2 : Fin (n - s) ≃ { x : Fin n // x ∈ Sᶜ } :=
    (finCongr hSc.symm).trans (Sᶜ).equivFin.symm
  (Equiv.sumCongr e1 e2).trans
    ⟨Sum.elim Subtype.val Subtype.val,
     fun x ↦ if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩,
     by rintro (⟨x, hx⟩ | ⟨x, hx⟩); · simp [hx]
        · have hx' : x ∉ S := Finset.mem_compl.mp hx; simp [hx'],
     fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]⟩

private lemma equivSumCompl_range_inl {n s : ℕ} (S : Finset (Fin n)) (hS : S.card = s) :
    Set.range (fun j ↦ equivSumCompl S hS (Sum.inl j)) = (S : Set (Fin n)) := by
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ ((finCongr hS.symm).trans S.equivFin.symm j).2, fun hx ↦ ?_⟩
  exact ⟨((finCongr hS.symm).trans S.equivFin.symm).symm ⟨x, hx⟩, by simp [equivSumCompl]⟩

private noncomputable def matrixSplitEquiv {F : Type*} {k n s : ℕ} (S : Finset (Fin n))
    (hS : S.card = s) :
    Matrix (Fin k) (Fin n) F ≃ Matrix (Fin k) (Fin s) F × Matrix (Fin k) (Fin (n - s)) F :=
  let e := equivSumCompl S hS
  ⟨fun G ↦ (Matrix.of fun r j ↦ G r (e (Sum.inl j)), Matrix.of fun r j ↦ G r (e (Sum.inr j))),
   fun p ↦ Matrix.of fun r x ↦ Sum.elim (p.1 r) (p.2 r) (e.symm x),
   fun G ↦ by
     ext r x
     simp only [Matrix.of_apply]
     cases h : e.symm x with
     | inl j =>
       have hx : x = e (Sum.inl j) := by rw [← h, e.apply_symm_apply]
       simp [hx]
     | inr j =>
       have hx : x = e (Sum.inr j) := by rw [← h, e.apply_symm_apply]
       simp [hx],
   fun p ↦ by ext1 <;> ext r j <;> simp⟩

private lemma spanCols_matrixSplitEquiv_fst {F : Type*} [Semiring F] {k n s : ℕ}
    (S : Finset (Fin n)) (hS : S.card = s) (G : Matrix (Fin k) (Fin n) F) :
    spanCols (matrixSplitEquiv S hS G).1 Set.univ = spanCols G (S : Set (Fin n)) := by
  rw [spanCols_univ, spanCols_def, ← equivSumCompl_range_inl S hS, ← Set.range_comp]
  rfl

private lemma intCast_qBinom_eq_zqBinom (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℤ) = zqBinom (q : ℤ) n (k : ℤ) := by
  rw [zqBinom_ofNat]
  simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) q n k

/-- Every systematic `k × n` matrix over a field `F` has full row rank `k`. -/
theorem isSystematic_implies_rank_eq {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} (hG : IsSystematic G) :
    G.rank = k := by
  classical
  have hkn : k ≤ n := hG.le
  have hone : G.submatrix id (Fin.castLE hkn) = 1 :=
    (isSystematicOn_iff_submatrix_eq_one G ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩).mp
      hG.isSystematicOn
  have hle1 : k ≤ G.rank := by
    have hr := G.rank_submatrix_le id (Fin.castLE hkn)
    rw [hone, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  exact le_antisymm G.rank_le_height hle1

private noncomputable def systematicEquivMatrix {F : Type*} [Zero F] [One F] {k n : ℕ}
    (hkn : k ≤ n) :
    { G : Matrix (Fin k) (Fin n) F // IsSystematic G } ≃ Matrix (Fin k) (Fin (n - k)) F where
  toFun G := Matrix.of fun r j ↦ G.1 r ⟨k + j.1, by omega⟩
  invFun R :=
    ⟨Matrix.of fun r c ↦
      if hc : c.1 < k then
        @ite F (r.1 = c.1) (Classical.propDecidable _) 1 0
      else
        R r ⟨c.1 - k, by omega⟩,
      by
        rw [isSystematic_def]
        refine ⟨hkn, ?_⟩
        rw [isSystematicOn_def]
        intro r c
        simp only [Function.Embedding.coeFn_mk, Matrix.of_apply, Fin.val_castLE, c.isLt,
          ↓reduceDIte, Fin.ext_iff]
        by_cases hrc : r.1 = c.1 <;> simp [hrc]⟩
  left_inv G := Subtype.ext (by
    ext r c
    simp only [Matrix.of_apply]
    by_cases hc : c.1 < k
    · simp only [hc, ↓reduceDIte]
      have hsys := (isSystematicOn_def G.1 _).mp G.2.isSystematicOn r ⟨c.1, hc⟩
      have hceq : (⟨c.1, lt_of_lt_of_le hc G.2.le⟩ : Fin n) = c := Fin.ext rfl
      change G.1 r (⟨c.1, lt_of_lt_of_le hc G.2.le⟩ : Fin n) = _ at hsys
      rw [hceq] at hsys
      rw [hsys]
      by_cases hrc : r.1 = c.1 <;> simp [hrc, Fin.ext_iff]
    · simp only [hc, ↓reduceDIte]
      have hceq : (⟨k + (c.1 - k), by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
      rw [hceq])
  right_inv R := by
    ext r j
    simp only [Matrix.of_apply]
    have hnot : ¬ k + j.1 < k := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp; omega)

/-- The number of systematic `k × n` generator matrices (`k ≤ n`) over a finite field `F` of
cardinality `q` is `q ^ (k * (n - k))`. -/
theorem natCard_systematicMatrices {F : Type*} [Field F] [Fintype F] {k n : ℕ}
    (hkn : k ≤ n) :
    Nat.card { G : Matrix (Fin k) (Fin n) F // IsSystematic G } =
      Fintype.card F ^ (k * (n - k)) := by
  rw [Nat.card_congr (systematicEquivMatrix hkn), Nat.card_eq_fintype_card]
  change Fintype.card (Fin k → Fin (n - k) → F) = _
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm (n - k) k]

private lemma spanCols_systematicEquivMatrix_eq {F : Type*} [Field F] {k n : ℕ} (hkn : k ≤ n)
    (G : { G : Matrix (Fin k) (Fin n) F // IsSystematic G })
    (A : Finset (Fin k)) (B : Finset (Fin (n - k))) :
    spanCols G.1 (((A.image (Fin.castLE hkn) ∪
        B.image (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))) : Finset (Fin n)) :
        Set (Fin n)) =
      stdBasisSpan F A ⊔ spanCols (systematicEquivMatrix hkn G) (B : Set (Fin (n - k))) := by
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, spanCols_def, Set.image_union,
    Submodule.span_union]
  congr 1
  · rw [stdBasisSpan_def, ← Set.image_comp]
    congr 1
    exact Set.image_congr fun j _ ↦ col_eq_stdBasisVec_of_isSystematicOn G.2.isSystematicOn j
  · rw [spanCols_def, ← Set.image_comp]
    rfl

private lemma natCard_sup_stdBasisSpan_eq {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (A : Finset (Fin k)) (u : ℕ) (V : Submodule F (Fin k → F)) (hAV : stdBasisSpan F A ≤ V) :
    (Nat.card { U : Submodule F (Fin k → F) //
        Module.finrank F U = u ∧ U ⊔ stdBasisSpan F A = V } : ℤ) =
      ∑ w ∈ Finset.Icc A.card (Module.finrank F V),
        qBinom (Fintype.card F : ℤ) (Module.finrank F V - A.card) (w - A.card) *
          (-1 : ℤ) ^ (Module.finrank F V - w) *
          (Fintype.card F : ℤ) ^ ((Module.finrank F V - w).choose 2) *
          qBinom (Fintype.card F : ℤ) w u := by
  classical
  have _ : Finite (Fin k → F) := Module.finite_of_finite F
  cases nonempty_fintype (Fin k → F)
  let E := stdBasisSpan F A
  have hdimE : Module.finrank F E = A.card := finrank_stdBasisSpan F A
  let f : Submodule F (Fin k → F) → ℤ := fun W ↦
    (Nat.card { U : Submodule F (Fin k → F) // Module.finrank F U = u ∧ U ⊔ E = W } : ℤ)
  let g : Submodule F (Fin k → F) → ℤ := fun X ↦
    (Nat.card { U : Submodule F (Fin k → F) // Module.finrank F U = u ∧ U ⊔ E ≤ X } : ℤ)
  have hfg : ∀ X : Submodule F (Fin k → F),
      g X = ∑ᶠ W : Submodule F (Fin k → F), (Set.Iic X).indicator f W := by
    intro X
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
    have hsum :
        (∑ W : Submodule F (Fin k → F), (Set.Iic X).indicator f W) =
          ∑ W ∈ Finset.univ with W ≤ X, f W := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun W _ ↦ by simp only [Set.indicator_apply, Set.mem_Iic]
    rw [hsum]
    have hpart := natCard_subtype_fiber
      (fun U : Submodule F (Fin k → F) ↦ Module.finrank F U = u ∧ U ⊔ E ≤ X)
      (Finset.univ.filter fun W : Submodule F (Fin k → F) ↦ W ≤ X) (fun U ↦ U ⊔ E)
      (fun _ hU ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU.2⟩)
    dsimp only [g]
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun W hW ↦ congrArg (Nat.cast : ℕ → ℤ) (Nat.card_congr ?_)
    have hWX : W ≤ X := (Finset.mem_filter.mp hW).2
    exact ⟨fun U ↦ ⟨U.1, U.2.1.1, U.2.2⟩,
      fun U ↦ ⟨U.1, ⟨U.2.1, by have hU := U.2.2; rw [hU]; exact hWX⟩, U.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hg_val : ∀ X : Submodule F (Fin k → F),
      g X = if E ≤ X then qBinom (Fintype.card F : ℤ) (Module.finrank F X) u else 0 := by
    intro X
    by_cases hEX : E ≤ X
    · simp only [hEX, ↓reduceIte]
      let eX :
          { U : Submodule F (Fin k → F) // Module.finrank F U = u ∧ U ⊔ E ≤ X } ≃
            { U : Submodule F (Fin k → F) // U ≤ X ∧ Module.finrank F U = u } :=
        ⟨fun U ↦ ⟨U.1, (sup_le_iff.mp U.2.2).1, U.2.1⟩,
         fun U ↦ ⟨U.1, U.2.2, sup_le U.2.1 hEX⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      dsimp only [g]
      rw [Nat.card_congr eX, Submodule.natCard_le_and_finrank_eq X u, Nat.card_eq_fintype_card,
        intCast_qBinom_eq_zqBinom, zqBinom_ofNat]
    · simp only [hEX, ↓reduceIte]
      have hempty :
          IsEmpty { U : Submodule F (Fin k → F) // Module.finrank F U = u ∧ U ⊔ E ≤ X } :=
        ⟨fun U ↦ hEX (le_sup_right.trans U.2.2)⟩
      dsimp only [g]
      rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero]
  have hinv := (Submodule.moebius_lower_inversion_iff f g).mp hfg V
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))] at hinv
  have hV : f V =
      ∑ W ∈ Finset.univ with E ≤ W ∧ W ≤ V,
        Submodule.mobiusCoeff F W V * qBinom (Fintype.card F : ℤ) (Module.finrank F W) u := by
    rw [hinv, Finset.sum_filter]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    rw [Set.indicator_apply, hg_val W]
    by_cases hWV : W ≤ V <;> by_cases hEW : E ≤ W <;> simp [Set.mem_Iic, hWV, hEW]
  change f V = _
  rw [hV, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun W : Submodule F (Fin k → F) ↦ E ≤ W ∧ W ≤ V)
    (t := Finset.Icc A.card (Module.finrank F V))
    (g := fun W : Submodule F (Fin k → F) ↦ Module.finrank F W)
    (fun W hW ↦ by
      rw [Finset.mem_filter] at hW
      exact Finset.mem_Icc.mpr
        ⟨hdimE ▸ Submodule.finrank_mono hW.2.1, Submodule.finrank_mono hW.2.2⟩)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [Finset.mem_Icc] at hw
  have hterm :
      ∀ W ∈ (Finset.univ.filter fun W : Submodule F (Fin k → F) ↦ E ≤ W ∧ W ≤ V).filter
          (fun W : Submodule F (Fin k → F) ↦ Module.finrank F W = w),
        Submodule.mobiusCoeff F W V * qBinom (Fintype.card F : ℤ) (Module.finrank F W) u =
          (-1 : ℤ) ^ (Module.finrank F V - w) *
            (Fintype.card F : ℤ) ^ ((Module.finrank F V - w).choose 2) *
            qBinom (Fintype.card F : ℤ) w u := fun W hW ↦ by
    rw [Finset.mem_filter, Finset.mem_filter] at hW
    rw [Submodule.mobiusCoeff_of_le hW.1.2.2, hW.2]
  have hcardW :
      ((Finset.univ.filter fun W : Submodule F (Fin k → F) ↦ E ≤ W ∧ W ≤ V).filter
          (fun W : Submodule F (Fin k → F) ↦ Module.finrank F W = w)).card =
        Nat.card { W : Submodule F (Fin k → F) //
          E ≤ W ∧ W ≤ V ∧ Module.finrank F W = Module.finrank F E + (w - A.card) } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun W ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdimE]
      exact ⟨fun ⟨⟨hEW, hWV⟩, hdim⟩ ↦ ⟨hEW, hWV, by omega⟩,
        fun ⟨hEW, hWV, hdim⟩ ↦ ⟨⟨hEW, hWV⟩, by omega⟩⟩)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcardW,
    Submodule.natCard_le_and_le_and_finrank_eq hAV (w - A.card), hdimE,
    Nat.card_eq_fintype_card, intCast_qBinom_eq_zqBinom, zqBinom_ofNat]
  ring

private lemma natCard_stdBasisSpan_notMem_finrank {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (A : Finset (Fin k)) {i : Fin k} (hiA : i ∉ A) (v : ℕ) :
    (Nat.card { V : Submodule F (Fin k → F) //
        stdBasisSpan F A ≤ V ∧ stdBasisVec (Fin k) F i ∉ V ∧ Module.finrank F V = v } : ℤ) =
      zqBinom (Fintype.card F : ℤ) (k - A.card) ((v : ℤ) - A.card) -
        zqBinom (Fintype.card F : ℤ) (k - A.card - 1) ((v : ℤ) - A.card - 1) := by
  have _ : Finite (Submodule F (Fin k → F)) := by
    have _ : Finite (Fin k → F) := Module.finite_of_finite F
    exact inferInstance
  have hsplit := natCard_subtype_split
    (fun V : Submodule F (Fin k → F) ↦ stdBasisSpan F A ≤ V ∧ Module.finrank F V = v)
    (fun V : Submodule F (Fin k → F) ↦ stdBasisVec (Fin k) F i ∈ V)
  let eTot :
      { V : Submodule F (Fin k → F) // stdBasisSpan F A ≤ V ∧ Module.finrank F V = v } ≃
        { V : Submodule F (Fin k → F) // Module.finrank F V = v ∧ A ⊆ stdBasisIndexSet V } :=
    ⟨fun V ↦ ⟨V.1, V.2.2, (stdBasisSpan_le_iff A V.1).mp V.2.1⟩,
     fun V ↦ ⟨V.1, (stdBasisSpan_le_iff A V.1).mpr V.2.2, V.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have htot :
      (Nat.card { V : Submodule F (Fin k → F) //
          stdBasisSpan F A ≤ V ∧ Module.finrank F V = v } : ℤ) =
        zqBinom (Fintype.card F : ℤ) (k - A.card) ((v : ℤ) - A.card) := by
    rcases lt_or_ge v A.card with hlt | hle
    · have hempty :
          IsEmpty { V : Submodule F (Fin k → F) //
            stdBasisSpan F A ≤ V ∧ Module.finrank F V = v } :=
        ⟨fun V ↦ by
          have h1 := Submodule.finrank_mono V.2.1
          rw [finrank_stdBasisSpan, V.2.2] at h1
          omega⟩
      rw [@Nat.card_of_isEmpty _ hempty, Nat.cast_zero, zqBinom_of_neg _ _ (by omega)]
    · let eSub :
          { V : Submodule F (Fin k → F) // Module.finrank F V = v ∧ A ⊆ stdBasisIndexSet V } ≃
            { V : Submodule F (Fin k → F) //
              stdBasisSpan F A ≤ V ∧ V ≤ ⊤ ∧
                Module.finrank F V = Module.finrank F (stdBasisSpan F A) + (v - A.card) } :=
        ⟨fun V ↦ ⟨V.1, (stdBasisSpan_le_iff A V.1).mpr V.2.2, le_top,
           by rw [V.2.1, finrank_stdBasisSpan]; omega⟩,
         fun V ↦ ⟨V.1, by
           rw [V.2.2.2, finrank_stdBasisSpan]
           omega, (stdBasisSpan_le_iff A V.1).mp V.2.1⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr (eTot.trans eSub),
        Submodule.natCard_le_and_le_and_finrank_eq le_top (v - A.card), finrank_top,
        Module.finrank_fin_fun, finrank_stdBasisSpan, Nat.card_eq_fintype_card,
        intCast_qBinom_eq_zqBinom, show ((v - A.card : ℕ) : ℤ) = (v : ℤ) - A.card by omega]
  let eMem :
      { V : Submodule F (Fin k → F) //
        (stdBasisSpan F A ≤ V ∧ Module.finrank F V = v) ∧ stdBasisVec (Fin k) F i ∈ V } ≃
      { V : Submodule F (Fin k → F) //
        stdBasisSpan F A ≤ V ∧ stdBasisVec (Fin k) F i ∈ V ∧ Module.finrank F V = v } :=
    ⟨fun V ↦ ⟨V.1, V.2.1.1, V.2.2, V.2.1.2⟩,
     fun V ↦ ⟨V.1, ⟨V.2.1, V.2.2.2⟩, V.2.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eNot :
      { V : Submodule F (Fin k → F) //
        (stdBasisSpan F A ≤ V ∧ Module.finrank F V = v) ∧ stdBasisVec (Fin k) F i ∉ V } ≃
      { V : Submodule F (Fin k → F) //
        stdBasisSpan F A ≤ V ∧ stdBasisVec (Fin k) F i ∉ V ∧ Module.finrank F V = v } :=
    ⟨fun V ↦ ⟨V.1, V.2.1.1, V.2.2, V.2.1.2⟩,
     fun V ↦ ⟨V.1, ⟨V.2.1, V.2.2.2⟩, V.2.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmem :
      (Nat.card { V : Submodule F (Fin k → F) //
          (stdBasisSpan F A ≤ V ∧ Module.finrank F V = v) ∧ stdBasisVec (Fin k) F i ∈ V } : ℤ) =
        zqBinom (Fintype.card F : ℤ) (k - A.card - 1) ((v : ℤ) - A.card - 1) := by
    rw [Nat.card_congr eMem, card_submodule_le_mem_finrank_eq v (stdBasisSpan F A) i]
    have hnot_mem : stdBasisVec (Fin k) F i ∉ stdBasisSpan F A :=
      fun h ↦ hiA ((stdBasisVec_mem_stdBasisSpan_iff F A i).mp h)
    simp only [hnot_mem, ↓reduceIte, finrank_stdBasisSpan]
  rw [Nat.card_congr eNot] at hsplit
  have hcast :
      (Nat.card { V : Submodule F (Fin k → F) //
          stdBasisSpan F A ≤ V ∧ Module.finrank F V = v } : ℤ) =
        (Nat.card { V : Submodule F (Fin k → F) //
          (stdBasisSpan F A ≤ V ∧ Module.finrank F V = v) ∧ stdBasisVec (Fin k) F i ∈ V } : ℤ) +
        (Nat.card { V : Submodule F (Fin k → F) //
          stdBasisSpan F A ≤ V ∧ stdBasisVec (Fin k) F i ∉ V ∧
            Module.finrank F V = v } : ℤ) := by
    exact_mod_cast hsplit
  linarith

private lemma natCard_matrix_join_stdBasisSpan_notMem {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (A : Finset (Fin k)) {i : Fin k} (hiA : i ∉ A) (b : ℕ) :
    (Nat.card { M : Matrix (Fin k) (Fin b) F //
        stdBasisVec (Fin k) F i ∉ spanCols M Set.univ ⊔ stdBasisSpan F A } : ℤ) =
      ∑ u ∈ Finset.range k, ∑ v ∈ Finset.range k,
        (zqBinom (Fintype.card F : ℤ) (k - A.card) ((v : ℤ) - A.card) -
          zqBinom (Fintype.card F : ℤ) (k - A.card - 1) ((v : ℤ) - A.card - 1)) *
        ∑ w ∈ Finset.Icc A.card v,
          qBinom (Fintype.card F : ℤ) (v - A.card) (w - A.card) * (-1 : ℤ) ^ (v - w) *
            (Fintype.card F : ℤ) ^ ((v - w).choose 2) * qBinom (Fintype.card F : ℤ) w u *
            phiSpanCount (Fintype.card F) u b := by
  classical
  have _ : Finite (Submodule F (Fin k → F)) := by
    have _ : Finite (Fin k → F) := Module.finite_of_finite F
    exact inferInstance
  let E := stdBasisSpan F A
  let inner : ℕ → ℤ := fun v' ↦
    ∑ u ∈ Finset.range k,
      (∑ w ∈ Finset.Icc A.card v',
        qBinom (Fintype.card F : ℤ) (v' - A.card) (w - A.card) * (-1 : ℤ) ^ (v' - w) *
          (Fintype.card F : ℤ) ^ ((v' - w).choose 2) * qBinom (Fintype.card F : ℤ) w u) *
        phiSpanCount (Fintype.card F) u b
  have hlt_k : ∀ W : Submodule F (Fin k → F),
      stdBasisVec (Fin k) F i ∉ W → Module.finrank F W < k := by
    intro W hnot
    by_contra hge
    have hle : Module.finrank F W ≤ k := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
    have htop : W = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    exact hnot (htop ▸ Submodule.mem_top)
  let Uset : Finset (Submodule F (Fin k → F)) :=
    Finset.univ.filter fun U ↦ stdBasisVec (Fin k) F i ∉ U ⊔ E
  let Vset : Finset (Submodule F (Fin k → F)) :=
    Finset.univ.filter fun V ↦ E ≤ V ∧ stdBasisVec (Fin k) F i ∉ V
  have hpartM := natCard_subtype_fiber
    (fun M : Matrix (Fin k) (Fin b) F ↦ stdBasisVec (Fin k) F i ∉ spanCols M Set.univ ⊔ E)
    Uset (fun M ↦ spanCols M Set.univ) (fun _ hM ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩)
  have hM_val : ∀ U ∈ Uset,
      (Nat.card { M : Matrix (Fin k) (Fin b) F //
          stdBasisVec (Fin k) F i ∉ spanCols M Set.univ ⊔ E ∧ spanCols M Set.univ = U } : ℤ) =
        phiSpanCount (Fintype.card F) (Module.finrank F U) b := by
    intro U hU
    have hnot : stdBasisVec (Fin k) F i ∉ U ⊔ E := by
      dsimp only [Uset] at hU
      exact (Finset.mem_filter.mp hU).2
    let e : { M : Matrix (Fin k) (Fin b) F //
          stdBasisVec (Fin k) F i ∉ spanCols M Set.univ ⊔ E ∧ spanCols M Set.univ = U } ≃
        { M : Matrix (Fin k) (Fin b) F // spanCols M Set.univ = U } :=
      ⟨fun M ↦ ⟨M.1, M.2.2⟩, fun M ↦ ⟨M.1, M.2.symm ▸ hnot, M.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, natCard_colSpan_eq_phiSpanCount, Fintype.card_fin]
  rw [hpartM, Nat.cast_sum, Finset.sum_congr rfl hM_val,
    ← Finset.sum_fiberwise_of_maps_to (t := Vset) (g := fun U ↦ U ⊔ E)
      (fun U hU ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_sup_right, (Finset.mem_filter.mp hU).2⟩)]
  have hV_inner : ∀ V ∈ Vset,
      (∑ U ∈ Uset.filter (fun U ↦ U ⊔ E = V),
        phiSpanCount (Fintype.card F) (Module.finrank F U) b) =
        inner (Module.finrank F V) := by
    intro V hV
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range k)
      (g := fun U : Submodule F (Fin k → F) ↦ Module.finrank F U)
      (fun U hU ↦ Finset.mem_range.mpr (hlt_k U fun hmem ↦ by
        dsimp only [Uset] at hU
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2
          (le_sup_left (a := U) (b := E) hmem)))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hconst : ∀ U ∈ (Uset.filter (fun U ↦ U ⊔ E = V)).filter
        (fun U : Submodule F (Fin k → F) ↦ Module.finrank F U = u),
        phiSpanCount (Fintype.card F) (Module.finrank F U) b =
          phiSpanCount (Fintype.card F) u b := fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2]
    have hEV : E ≤ V := (Finset.mem_filter.mp hV).2.1
    have hnotV : stdBasisVec (Fin k) F i ∉ V := (Finset.mem_filter.mp hV).2.2
    have hcardU :
        ((Uset.filter (fun U ↦ U ⊔ E = V)).filter
            (fun U : Submodule F (Fin k → F) ↦ Module.finrank F U = u)).card =
          Nat.card { U : Submodule F (Fin k → F) // Module.finrank F U = u ∧ U ⊔ E = V } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact congrArg Finset.card (Finset.ext fun U ↦ by
        simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨_, hUV⟩, hdim⟩ ↦ ⟨hdim, hUV⟩,
          fun ⟨hdim, hUV⟩ ↦ ⟨⟨hUV.symm ▸ hnotV, hUV⟩, hdim⟩⟩)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcardU,
      natCard_sup_stdBasisSpan_eq A u V hEV]
  rw [Finset.sum_congr rfl hV_inner, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range k)
    (g := fun V : Submodule F (Fin k → F) ↦ Module.finrank F V)
    (fun V hV ↦ Finset.mem_range.mpr (hlt_k V (Finset.mem_filter.mp hV).2.2))]
  have hV_outer : ∀ v ∈ Finset.range k,
      (∑ V ∈ Vset.filter (fun V : Submodule F (Fin k → F) ↦ Module.finrank F V = v),
        inner (Module.finrank F V)) =
        (zqBinom (Fintype.card F : ℤ) (k - A.card) ((v : ℤ) - A.card) -
          zqBinom (Fintype.card F : ℤ) (k - A.card - 1) ((v : ℤ) - A.card - 1)) *
        inner v := by
    intro v _
    have hconst : ∀ V ∈ Vset.filter (fun V : Submodule F (Fin k → F) ↦ Module.finrank F V = v),
        inner (Module.finrank F V) = inner v := fun V hV ↦ by
      rw [(Finset.mem_filter.mp hV).2]
    have hcardV :
        (Vset.filter (fun V : Submodule F (Fin k → F) ↦ Module.finrank F V = v)).card =
          Nat.card { V : Submodule F (Fin k → F) //
            E ≤ V ∧ stdBasisVec (Fin k) F i ∉ V ∧ Module.finrank F V = v } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact congrArg Finset.card (Finset.ext fun V ↦ by
        simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc])
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcardV,
      natCard_stdBasisSpan_notMem_finrank A hiA v]
  rw [Finset.sum_congr rfl hV_outer]
  simp only [inner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]

private lemma sum_powersetCard_systematic_notMem {F : Type*} [Field F] [Fintype F]
    {n k : ℕ} (hkn : k ≤ n) (i : Fin k) (s : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (Nat.card { G : Matrix (Fin k) (Fin n) F //
          IsSystematic G ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } : ℝ)) =
      ∑ a ∈ Finset.range k,
        ((k - 1).choose a : ℝ) * (zChoose (n - k) ((s : ℤ) - a) : ℝ) *
          (Fintype.card F : ℝ) ^ (k * (n - k - (s - a))) *
          ∑ u ∈ Finset.range k, ∑ v ∈ Finset.range k,
            ((zqBinom (Fintype.card F : ℤ) (k - a) ((v : ℤ) - a) -
                zqBinom (Fintype.card F : ℤ) (k - a - 1) ((v : ℤ) - a - 1) : ℤ) : ℝ) *
              ∑ w ∈ Finset.Icc a v,
                ((qBinom (Fintype.card F : ℤ) (v - a) (w - a) * (-1 : ℤ) ^ (v - w) *
                  (Fintype.card F : ℤ) ^ ((v - w).choose 2) *
                  qBinom (Fintype.card F : ℤ) w u *
                  phiSpanCount (Fintype.card F) u (s - a) : ℤ) : ℝ) := by
  classical
  let tail : ℕ → ℝ := fun a ↦
    ∑ u ∈ Finset.range k, ∑ v ∈ Finset.range k,
      ((zqBinom (Fintype.card F : ℤ) (k - a) ((v : ℤ) - a) -
          zqBinom (Fintype.card F : ℤ) (k - a - 1) ((v : ℤ) - a - 1) : ℤ) : ℝ) *
        ∑ w ∈ Finset.Icc a v,
          ((qBinom (Fintype.card F : ℤ) (v - a) (w - a) * (-1 : ℤ) ^ (v - w) *
            (Fintype.card F : ℤ) ^ ((v - w).choose 2) *
            qBinom (Fintype.card F : ℤ) w u *
            phiSpanCount (Fintype.card F) u (s - a) : ℤ) : ℝ)
  let i0 : Fin n := Fin.castLE hkn i
  have hdrop :
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, i0 ∈ S →
        Nat.card { G : Matrix (Fin k) (Fin n) F //
          IsSystematic G ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } = 0 := by
    intro S _ hi0S
    have hempty :
        IsEmpty { G : Matrix (Fin k) (Fin n) F //
          IsSystematic G ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } :=
      ⟨fun G ↦ G.2.2 (by
        have hcol := col_eq_stdBasisVec_of_isSystematicOn G.2.1.isSystematicOn i
        have hcol' : G.1.col i0 = stdBasisVec (Fin k) F i := by convert hcol
        have hmem := col_mem_spanCols G.1 (Finset.mem_coe.mpr hi0S)
        rw [hcol'] at hmem
        exact hmem)⟩
    exact @Nat.card_of_isEmpty _ hempty
  have hfilt :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          (Nat.card { G : Matrix (Fin k) (Fin n) F //
            IsSystematic G ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } : ℝ) =
        ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S ↦ i0 ∉ S),
          (Nat.card { G : Matrix (Fin k) (Fin n) F //
            IsSystematic G ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    by_cases hi0S : i0 ∈ S
    · simp only [hi0S, not_true_eq_false, ↓reduceIte]
      rw [hdrop S hS hi0S, Nat.cast_zero]
    · simp only [hi0S, not_false_eq_true, ↓reduceIte]
  let merge : Finset (Fin k) × Finset (Fin (n - k)) → Finset (Fin n) := fun p ↦
    p.1.image (Fin.castLE hkn) ∪
      p.2.image (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))
  let split : Finset (Fin n) → Finset (Fin k) × Finset (Fin (n - k)) := fun S ↦
    (Finset.univ.filter (fun j : Fin k ↦ Fin.castLE hkn j ∈ S),
     Finset.univ.filter (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n) ∈ S))
  have hdisj_merge :
      ∀ A : Finset (Fin k), ∀ B : Finset (Fin (n - k)),
        Disjoint (A.image (Fin.castLE hkn))
          (B.image (fun j : Fin (n - k) ↦ (⟨k + j.1, by omega⟩ : Fin n))) := by
    intro A B
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j2, _, hj2⟩ := Finset.mem_image.mp hxB
    have heq := congrArg Fin.val hj2
    dsimp only [Fin.val_castLE] at heq
    omega
  have hmerge_card : ∀ A B, (merge (A, B)).card = A.card + B.card := fun A B ↦ by
    dsimp only [merge]
    rw [Finset.card_union_of_disjoint (hdisj_merge A B),
      Finset.card_image_of_injective _ (Fin.castLE_injective hkn),
      Finset.card_image_of_injective _ (fun x y h ↦ Fin.ext (by
        have h' := congrArg Fin.val h; dsimp only at h'; omega))]
  have hsplit_merge : ∀ A B, split (merge (A, B)) = (A, B) := fun A B ↦ by
    ext j
    · simp only [split, merge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      refine ⟨?_, fun hj ↦ Or.inl ⟨j, hj, rfl⟩⟩
      rintro (⟨a, ha, hae⟩ | ⟨b, _, hbe⟩)
      · exact (Fin.castLE_injective hkn hae) ▸ ha
      · have heq := congrArg Fin.val hbe; dsimp only [Fin.val_castLE] at heq; omega
    · simp only [split, merge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      refine ⟨?_, fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
      rintro (⟨a, _, hae⟩ | ⟨b, hb, hbe⟩)
      · have heq := congrArg Fin.val hae; dsimp only [Fin.val_castLE] at heq; omega
      · have heq := congrArg Fin.val hbe; dsimp only at heq
        exact (Fin.ext (by omega) : b = j) ▸ hb
  have hmerge_split : ∀ S : Finset (Fin n), merge (split S) = S := fun S ↦ by
    ext x
    simp only [merge, split, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
    · by_cases hxk : x.1 < k
      · exact Or.inl ⟨⟨x.1, hxk⟩, hx, Fin.ext rfl⟩
      · have hx'' : (⟨k + (⟨x.1 - k, by omega⟩ : Fin (n - k)).1, by omega⟩ : Fin n) = x :=
          Fin.ext (by dsimp; omega)
        exact Or.inr ⟨⟨x.1 - k, by omega⟩, by rwa [hx''], hx''⟩
  let Pset : Finset (Finset (Fin k) × Finset (Fin (n - k))) :=
    ((Finset.univ.erase i).powerset ×ˢ (Finset.univ : Finset (Fin (n - k))).powerset).filter
      fun p ↦ p.1.card + p.2.card = s
  have hbij :
      ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S ↦ i0 ∉ S),
          (Nat.card { G : Matrix (Fin k) (Fin n) F //
            IsSystematic G ∧ stdBasisVec (Fin k) F i ∉ spanCols G (S : Set (Fin n)) } : ℝ) =
        ∑ p ∈ Pset,
          (Nat.card { G : Matrix (Fin k) (Fin n) F //
            IsSystematic G ∧
              stdBasisVec (Fin k) F i ∉ spanCols G (merge p : Set (Fin n)) } : ℝ) := by
    refine Finset.sum_bij (fun S _ ↦ split S)
      (fun S hS ↦ by
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, ?_⟩
        · intro j hj
          rw [Finset.mem_erase]
          refine ⟨fun hji ↦ hS.2 ?_, Finset.mem_univ _⟩
          have hjmem := (Finset.mem_filter.mp hj).2
          rwa [hji] at hjmem
        · rw [← hmerge_card, hmerge_split, hS.1.2])
      (fun S₁ _ S₂ _ h ↦ by rw [← hmerge_split S₁, h, hmerge_split S₂])
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
          Finset.subset_erase] at hp
        refine ⟨merge p, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [hmerge_card, hp.2]⟩,
           ?_⟩, hsplit_merge p.1 p.2⟩
        simp only [merge, Finset.mem_union, Finset.mem_image]
        rintro (⟨a, ha, hae⟩ | ⟨b, _, hbe⟩)
        · exact hp.1.1.2 (Fin.castLE_injective hkn hae ▸ ha)
        · have heq := congrArg Fin.val hbe
          have hiLt := i.isLt
          dsimp only [Fin.val_castLE, i0] at heq
          omega)
      (fun S _ ↦ by rw [hmerge_split])
  rw [hfilt, hbij, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range k) (g := fun p ↦ p.1.card)
    (fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      rw [Finset.mem_range]
      have hcard := Finset.card_le_card hp.1.1
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        at hcard
      have hkpos : 0 < k := i.pos
      omega)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_range] at ha
  change _ = _ * tail a
  by_cases hcond : a ≤ s ∧ s - a ≤ n - k
  · obtain ⟨has, hsank⟩ := hcond
    have hfilt_a :
        Pset.filter (fun p ↦ p.1.card = a) =
          (Finset.univ.erase i).powersetCard a ×ˢ
            (Finset.univ : Finset (Fin (n - k))).powersetCard (s - a) := by
      ext ⟨A, B⟩
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_powersetCard, Finset.subset_univ, and_true, true_and]
      exact ⟨fun ⟨⟨hA, hsum⟩, hca⟩ ↦ ⟨⟨hA, hca⟩, by omega⟩,
        fun ⟨⟨hA, hca⟩, hcb⟩ ↦ ⟨⟨hA, by omega⟩, hca⟩⟩
    have hAB_card :
        ∀ A ∈ (Finset.univ.erase i).powersetCard a,
        ∀ B ∈ (Finset.univ : Finset (Fin (n - k))).powersetCard (s - a),
          (Nat.card { G : Matrix (Fin k) (Fin n) F //
              IsSystematic G ∧
                stdBasisVec (Fin k) F i ∉ spanCols G (merge (A, B) : Set (Fin n)) } : ℝ) =
            (Fintype.card F : ℝ) ^ (k * (n - k - (s - a))) * tail a := by
      intro A hA B hB
      have hAc : A.card = a := (Finset.mem_powersetCard.mp hA).2
      have hiA : i ∉ A := fun hi ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA).1 hi)).1 rfl
      have hBc : B.card = s - a := (Finset.mem_powersetCard.mp hB).2
      let eMat := (systematicEquivMatrix (F := F) hkn).trans (matrixSplitEquiv B hBc)
      let eG :
          { G : Matrix (Fin k) (Fin n) F //
              IsSystematic G ∧
                stdBasisVec (Fin k) F i ∉ spanCols G (merge (A, B) : Set (Fin n)) } ≃
            { M : Matrix (Fin k) (Fin (s - a)) F //
              stdBasisVec (Fin k) F i ∉ spanCols M Set.univ ⊔ stdBasisSpan F A } ×
              Matrix (Fin k) (Fin ((n - k) - (s - a))) F :=
        ⟨fun G ↦
          let p := eMat ⟨G.1, G.2.1⟩
          ⟨⟨p.1, fun hm ↦ G.2.2 (by
            rw [spanCols_systematicEquivMatrix_eq hkn ⟨G.1, G.2.1⟩ A B,
              ← spanCols_matrixSplitEquiv_fst B hBc _, sup_comm]
            exact hm)⟩, p.2⟩,
         fun q ↦
          let G := eMat.symm (q.1.1, q.2)
          ⟨G.1, G.2, fun hm ↦ q.1.2 (by
            have hEq := eMat.apply_symm_apply (q.1.1, q.2)
            have hfst : (matrixSplitEquiv B hBc (systematicEquivMatrix hkn G)).1 = q.1.1 :=
              congrArg Prod.fst hEq
            rw [spanCols_systematicEquivMatrix_eq hkn G A B,
              ← spanCols_matrixSplitEquiv_fst B hBc _, hfst, sup_comm] at hm
            exact hm)⟩,
         fun G ↦ Subtype.ext (by
           dsimp only
           exact congrArg (fun R : { G : Matrix (Fin k) (Fin n) F // IsSystematic G } ↦ R.1)
             (eMat.symm_apply_apply ⟨G.1, G.2.1⟩)),
         fun ⟨⟨M, hnot⟩, N⟩ ↦ Prod.ext
           (Subtype.ext (by dsimp only; exact congrArg Prod.fst (eMat.apply_symm_apply (M, N))))
           (by dsimp only; exact congrArg Prod.snd (eMat.apply_symm_apply (M, N)))⟩
      have hZ := congrArg (Int.cast (R := ℝ))
        (natCard_matrix_join_stdBasisSpan_notMem (F := F) A hiA (s - a))
      push_cast at hZ
      rw [Nat.card_congr eG, Nat.card_prod, Nat.cast_mul,
        Nat.card_eq_fintype_card (α := Matrix (Fin k) (Fin ((n - k) - (s - a))) F)]
      change _ * (Fintype.card (Fin k → Fin (n - k - (s - a)) → F) : ℝ) = _
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm ((n - k) - (s - a)) k,
        Nat.cast_pow, hZ, hAc]
      dsimp only [tail]
      push_cast
      ring
    rw [hfilt_a, Finset.sum_product]
    have hinner :
        ∀ A ∈ (Finset.univ.erase i).powersetCard a,
          (∑ B ∈ (Finset.univ : Finset (Fin (n - k))).powersetCard (s - a),
            (Nat.card { G : Matrix (Fin k) (Fin n) F //
              IsSystematic G ∧
                stdBasisVec (Fin k) F i ∉ spanCols G (merge (A, B) : Set (Fin n)) } : ℝ)) =
            ((n - k).choose (s - a) : ℝ) *
              ((Fintype.card F : ℝ) ^ (k * (n - k - (s - a))) * tail a) := fun A hA ↦ by
      rw [Finset.sum_congr rfl fun B hB ↦ hAB_card A hA B hB, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show zChoose (n - k) ((s : ℤ) - a) = (n - k).choose (s - a) by
        rw [show (s : ℤ) - a = ((s - a : ℕ) : ℤ) by omega, zChoose_ofNat]]
    ring
  · have hemp : Pset.filter (fun p ↦ p.1.card = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hpa
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_powerset] at hp
      have hB : p.2.card ≤ n - k := by simpa using Finset.card_le_card hp.1.2
      omega
    have hzc0 : zChoose (n - k) ((s : ℤ) - a) = 0 := by
      rcases lt_or_ge s a with hsa | has
      · exact zChoose_of_neg _ (by omega)
      · exact zChoose_eq_zero_of_lt (by omega)
    rw [hemp, Finset.sum_empty, hzc0, Nat.cast_zero, mul_zero, zero_mul, zero_mul]

/-- Systematic Average Claim (`Appendix \ref{sec:apen}`): average expected random-access coverage
depth `expTau G i` over all systematic `k × n` generator matrices `G` over a finite field `F` of
cardinality `q`. -/
theorem avg_expTau_systematic {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hkn : k ≤ n) (i : Fin k) [NeZero n]
    [Fintype { G : Matrix (Fin k) (Fin n) F // IsSystematic G }] :
    (∑ G : { G : Matrix (Fin k) (Fin n) F // IsSystematic G }, expTau G.1 i) /
        ((Fintype.card F : ℝ) ^ (k * (n - k))) =
      ∑ s ∈ Finset.range n,
        (1 / ((Fintype.card F : ℝ) ^ (k * (n - k)) * ((n - 1).choose s : ℝ))) *
        ∑ a ∈ Finset.range k,
          ((k - 1).choose a : ℝ) * (zChoose (n - k) ((s : ℤ) - a) : ℝ) *
            (Fintype.card F : ℝ) ^ (k * (n - k - (s - a))) *
            ∑ u ∈ Finset.range k, ∑ v ∈ Finset.range k,
              ((zqBinom (Fintype.card F : ℤ) (k - a) ((v : ℤ) - a) -
                zqBinom (Fintype.card F : ℤ) (k - a - 1) ((v : ℤ) - a - 1) : ℤ) : ℝ) *
              ∑ w ∈ Finset.Icc a v,
                ((qBinom (Fintype.card F : ℤ) (v - a) (w - a) * (-1 : ℤ) ^ (v - w) *
                  (Fintype.card F : ℤ) ^ ((v - w).choose 2) *
                  qBinom (Fintype.card F : ℤ) w u *
                  phiSpanCount (Fintype.card F) u (s - a) : ℤ) : ℝ) := by
  have hsum := sum_expTau_subtype_eq (n := n) (k := k)
    (fun G : Matrix (Fin k) (Fin n) F ↦ IsSystematic G) i (fun G hG ↦ by
      let i0 : Fin n := Fin.castLE hkn i
      rw [← col_eq_stdBasisVec_of_isSystematicOn hG.isSystematicOn i]
      exact col_mem_spanCols G (Set.mem_univ i0))
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_powersetCard_systematic_notMem hkn i s]
  ring

end SystematicAverage

end Papers.arxiv_2401_15722
