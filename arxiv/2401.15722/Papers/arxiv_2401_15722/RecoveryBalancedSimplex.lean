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

public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2401_15722.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobiusExt
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_15722.AverageExpectation
import Papers.arxiv_2401_15722.GeneralFormulas
import Papers.arxiv_2401_15722.ProjectiveHyperplanes
import Papers.arxiv_2401_15722.RecoveryBalancedFamilies

/-!
# Recovery Balance of q-ary Projective Simplex Codes

Formalization of Proposition `\ref{prop:simpfi}` from Section `\ref{sec:rec_bal}` (`L1275–1307`)
of Gruica, Bar-Lev, Ravagnani, and Yaakobi (`arXiv:2401.15722`):

- Explicit `\widetilde{\alpha}_i(s)` recovery-set counts via subspace-lattice Möbius inversion
  (`alphaTilde_simplexCode`).
- Recovery balance of `q`-ary projective simplex codes over every finite field
  (`isRecoveryBalanced_simplexCode_qary`).
- Systematic minimax coverage depth `TMax G = finrank F V` (`TMax_simplexCode_of_isSystematic`).

## Main declarations

- `alphaTilde_simplexCode`, `isRecoveryBalanced_simplexCode_qary`,
  `TMax_simplexCode_of_isSystematic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15722

section SimplexCodes

private noncomputable def canonicalSimplexGenMatrix (F : Type*) [Field F] (k : ℕ) :
    Matrix (Fin k) (Projectivization F (Fin k → F)) F :=
  Matrix.of fun a p ↦ p.rep a

private lemma isGeneratorMatrix_canonicalSimplexGenMatrix (F : Type*) [Field F] (k : ℕ) :
    (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix (canonicalSimplexGenMatrix F k) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  constructor
  · intro w hw
    rw [TauCeti.mem_simplexCode] at hw; obtain ⟨φ, rfl⟩ := hw
    refine ⟨fun a ↦ φ (Pi.single a (1 : F)), ?_⟩
    ext p
    have hrep : p.rep = ∑ a : Fin k, p.rep a • Pi.single a (1 : F) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [Matrix.vecMul_eq_sum, TauCeti.projectiveEvalLinearMap_apply]
    conv_rhs => rw [hrep, map_sum]
    simp [canonicalSimplexGenMatrix, mul_comm]
  · intro c
    rw [TauCeti.mem_simplexCode]
    let φ : Module.Dual F (Fin k → F) :=
      { toFun := fun v ↦ ∑ a : Fin k, c a * v a
        map_add' := fun x y ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring }
    refine ⟨φ, funext fun p ↦ ?_⟩
    simp only [TauCeti.projectiveEvalLinearMap_apply, Matrix.vecMul_eq_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, canonicalSimplexGenMatrix, Matrix.of_apply]
    rfl

/-- Proposition `\ref{prop:simpfi}`: for the `q`-ary projective simplex code of dimension `k ≥ 1`,
`p : Projectivization F (Fin k → F)`, and `s ≥ 1`, `alphaTilde G p s` equals the Möbius-inverted
subspace count over `1 ≤ d ≤ s`. -/
theorem alphaTilde_simplexCode {F κ : Type*} [Field F] [Fintype F]
    [Fintype κ] {k : ℕ} {G : Matrix κ (Projectivization F (Fin k → F)) F}
    (hG : (TauCeti.simplexCode F (Fin k → F)).IsGeneratorMatrix G)
    (p : Projectivization F (Fin k → F)) {s : ℕ} (hs : 1 ≤ s) :
    ((alphaTilde G p s : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 s,
        qBinom (Fintype.card F : ℤ) (k - 1) (d - 1) *
          ∑ r ∈ Finset.Icc 1 d,
            qBinom (Fintype.card F : ℤ) d r *
              ((((Fintype.card F ^ r - 1) / (Fintype.card F - 1)).choose s) : ℤ) *
              (-1 : ℤ) ^ (d - r) * (Fintype.card F : ℤ) ^ ((d - r).choose 2) := by
  classical
  let V := Fin k → F
  let P := Projectivization F V
  let q := Fintype.card F
  let G₀ := canonicalSimplexGenMatrix F k
  have hG₀ := isGeneratorMatrix_canonicalSimplexGenMatrix F k
  rw [alphaTilde_eq_of_isGeneratorMatrix hG hG₀ p s]
  let _ : Fintype P := Fintype.ofFinite P
  let f : Submodule F V → ℤ := fun W : Submodule F V ↦
    (((Finset.univ : Finset (Finset P)).filter
      fun S : Finset P ↦ S.card = s ∧ spanCols G₀ (S : Set P) = W).card : ℤ)
  let g : Submodule F V → ℤ := fun U : Submodule F V ↦
    (((Finset.univ : Finset (Finset P)).filter
      fun S : Finset P ↦ S.card = s ∧ spanCols G₀ (S : Set P) ≤ U).card : ℤ)
  have hfg : ∀ U : Submodule F V,
      g U = ∑ᶠ W : Submodule F V, (Set.Iic U).indicator f W := fun U ↦ by
    dsimp only [g, f]
    rw [finsum_Iic_submodule_eq]
    exact_mod_cast card_filter_and_eq_sum_eq (fun S : Finset P ↦ S.card = s)
      (fun S : Finset P ↦ spanCols G₀ (S : Set P)) (· ≤ U)
  have hg_val : ∀ U : Submodule F V,
      g U = (((q ^ Module.finrank F U - 1) / (q - 1)).choose s : ℤ) := by
    intro U
    let A : Finset P := Finset.univ.filter fun r : P ↦ r.rep ∈ U
    have hfilt : ((Finset.univ : Finset (Finset P)).filter fun S : Finset P ↦
          S.card = s ∧ spanCols G₀ (S : Set P) ≤ U) = A.powersetCard s := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_iff, A, spanCols_def, Submodule.span_le]
      exact ⟨fun ⟨hc, hle⟩ ↦ ⟨fun r hr ↦ hle ⟨r, hr, rfl⟩, hc⟩,
        fun ⟨hs', hc⟩ ↦ ⟨hc, fun _ ⟨r, hr, h⟩ ↦ h ▸ hs' hr⟩⟩
    have hA_card : A.card = (q ^ Module.finrank F U - 1) / (q - 1) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact card_proj_mem_submodule U
    dsimp only [g]; rw [hfilt, Finset.card_powersetCard, hA_card]
  have hg_bot : g ⊥ = 0 := by
    rw [hg_val, finrank_bot, pow_zero, Nat.sub_self, Nat.zero_div,
      Nat.choose_eq_zero_of_lt hs, Nat.cast_zero]
  have hinv := (Submodule.moebius_lower_inversion_iff f g).mp hfg
  have hf_val : ∀ W : Submodule F V, 1 ≤ Module.finrank F W →
      f W = ∑ r ∈ Finset.Icc 1 (Module.finrank F W),
        qBinom (q : ℤ) (Module.finrank F W) r * (((q ^ r - 1) / (q - 1)).choose s : ℤ) *
          (-1 : ℤ) ^ (Module.finrank F W - r) *
          (q : ℤ) ^ ((Module.finrank F W - r).choose 2) := by
    intro W hW1
    let d := Module.finrank F W
    have hfW := hinv W
    rw [finsum_Iic_submodule_eq] at hfW
    have hmaps_U : Set.MapsTo (fun U : Submodule F V ↦ Module.finrank F U)
        ((Finset.univ : Finset (Submodule F V)).filter fun U : Submodule F V ↦ U ≤ W)
        (Finset.range (d + 1)) := by
      intro U hU
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_mono hU))
    rw [hfW, ← Finset.sum_fiberwise_of_maps_to hmaps_U]
    have hrange0 : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hr0 : (∑ U ∈ ((Finset.univ : Finset (Submodule F V)).filter
          fun U : Submodule F V ↦ U ≤ W).filter
          (fun U : Submodule F V ↦ Module.finrank F U = 0), Submodule.mobiusCoeff F U W • g U) =
        0 := by
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp (Finset.mem_filter.mp hU).2
      rw [smul_eq_mul, hUbot, hg_bot, mul_zero]
    rw [hrange0, Finset.sum_insert (by simp), hr0, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfilt_eq :
        (((Finset.univ : Finset (Submodule F V)).filter fun U : Submodule F V ↦ U ≤ W).filter
          fun U : Submodule F V ↦ Module.finrank F U = r) =
          (Finset.univ : Finset (Submodule F V)).filter
            fun U : Submodule F V ↦ U ≤ W ∧ Module.finrank F U = r := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfilt_eq]
    have hcon :
        (∑ U ∈ (Finset.univ : Finset (Submodule F V)).filter
              (fun U : Submodule F V ↦ U ≤ W ∧ Module.finrank F U = r),
            Submodule.mobiusCoeff F U W • g U) =
          ∑ _U ∈ (Finset.univ : Finset (Submodule F V)).filter
              (fun U : Submodule F V ↦ U ≤ W ∧ Module.finrank F U = r),
            ((((q ^ r - 1) / (q - 1)).choose s : ℤ) * (-1 : ℤ) ^ (d - r) *
              (q : ℤ) ^ ((d - r).choose 2)) := by
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      obtain ⟨hUW, hUr⟩ := (Finset.mem_filter.mp hU).2
      rw [smul_eq_mul, Submodule.mobiusCoeff_of_le hUW, hg_val U, hUr]; dsimp only [d]; ring
    have heq_cnt :
        (((Finset.univ : Finset (Submodule F V)).filter fun U : Submodule F V ↦
            U ≤ W ∧ Module.finrank F U = r).card : ℤ) =
          qBinom (q : ℤ) d r := by
      rw [Submodule.card_le_and_finrank_eq W r]
      simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) q d r
    rw [hcon, Finset.sum_const, nsmul_eq_mul, heq_cnt]; ring
  rw [alphaTilde_eq_card_finset]
  have hcol_p : G₀.col p = p.rep := rfl
  have hmaps_S : Set.MapsTo (fun S : Finset P ↦ spanCols G₀ (S : Set P))
      ((Finset.univ.powersetCard s).filter fun S : Finset P ↦
        G₀.col p ∈ spanCols G₀ (S : Set P))
      ((Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
        p.rep ∈ W ∧ 1 ≤ Module.finrank F W ∧ Module.finrank F W ≤ s) := by
    intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hS ⊢
    have hdim_pos : 1 ≤ Module.finrank F (spanCols G₀ (S : Set P)) := by
      rw [← not_lt, Nat.lt_one_iff, Submodule.finrank_eq_zero]; intro hbot
      rw [hbot, Submodule.mem_bot, hcol_p] at hS; exact p.rep_ne_zero hS.2
    have hdim_le : Module.finrank F (spanCols G₀ (S : Set P)) ≤ s := by
      rw [spanCols_def]
      exact (finrank_span_le_ncard _ (Set.toFinite _)).trans
        ((Set.ncard_image_le (Set.toFinite _)).trans
          (by simpa [Set.ncard_coe_finset] using hS.1.le))
    refine ⟨Finset.mem_univ _, ?_, hdim_pos, hdim_le⟩
    rw [← hcol_p]
    exact hS.2
  have hcard_S :
      ((Finset.univ.powersetCard s).filter
          fun S : Finset P ↦ G₀.col p ∈ spanCols G₀ (S : Set P)).card =
        ∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
            (fun W : Submodule F V ↦
              p.rep ∈ W ∧ 1 ≤ Module.finrank F W ∧ Module.finrank F W ≤ s),
          ((Finset.univ : Finset (Finset P)).filter fun S : Finset P ↦
            S.card = s ∧ spanCols G₀ (S : Set P) = W).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_S]
    refine Finset.sum_congr rfl fun W hW ↦ congrArg Finset.card (Finset.ext fun S ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, Finset.subset_univ,
      true_and] at hW ⊢
    exact ⟨fun ⟨⟨hc, _⟩, heq⟩ ↦ ⟨hc, heq⟩, fun ⟨hc, heq⟩ ↦ ⟨⟨hc, hcol_p ▸ heq.symm ▸ hW.1⟩, heq⟩⟩
  rw [hcard_S, Nat.cast_sum]
  have hmaps_W : Set.MapsTo (fun W : Submodule F V ↦ Module.finrank F W)
      ((Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
        p.rep ∈ W ∧ 1 ≤ Module.finrank F W ∧ Module.finrank F W ≤ s)
      (Finset.Icc 1 s) := by
    intro W hW
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
    exact Finset.mem_Icc.mpr ⟨hW.2.1, hW.2.2⟩
  change (∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
      (fun W : Submodule F V ↦
        p.rep ∈ W ∧ 1 ≤ Module.finrank F W ∧ Module.finrank F W ≤ s), f W) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_W]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  have hfilt_W :
      (((Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
          p.rep ∈ W ∧ 1 ≤ Module.finrank F W ∧ Module.finrank F W ≤ s).filter
        fun W : Submodule F V ↦ Module.finrank F W = d) =
        (Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
          p.rep ∈ W ∧ Module.finrank F W = d := by
    ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hp, _, _⟩, heq⟩ ↦ ⟨hp, heq⟩,
      fun ⟨hp, heq⟩ ↦ ⟨⟨hp, heq.symm ▸ hd.1, heq.symm ▸ hd.2⟩, heq⟩⟩
  rw [hfilt_W]
  have hcon :
      (∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
          (fun W : Submodule F V ↦ p.rep ∈ W ∧ Module.finrank F W = d),
          f W) =
        ∑ _W ∈ (Finset.univ : Finset (Submodule F V)).filter
            (fun W : Submodule F V ↦ p.rep ∈ W ∧ Module.finrank F W = d),
          ∑ r ∈ Finset.Icc 1 d,
            qBinom (q : ℤ) d r * (((q ^ r - 1) / (q - 1)).choose s : ℤ) *
              (-1 : ℤ) ^ (d - r) * (q : ℤ) ^ ((d - r).choose 2) := by
    refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hWd := (Finset.mem_filter.mp hW).2.2
    simpa [hWd] using hf_val W (hWd.symm ▸ hd.1)
  have hW_cnt :
      (((Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
          p.rep ∈ W ∧ Module.finrank F W = d).card : ℤ) =
        qBinom (q : ℤ) (k - 1) (d - 1) := by
    rcases le_or_gt d k with hdk | hkd
    · have heq_f :
          ((Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
              p.rep ∈ W ∧ Module.finrank F W = d) =
            (Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
              F ∙ p.rep ≤ W ∧ W ≤ ⊤ ∧
                Module.finrank F W = Module.finrank F ↥(F ∙ p.rep) + (d - 1) := by
        ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_top,
          Submodule.span_singleton_le_iff_mem, finrank_span_singleton p.rep_ne_zero]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [heq_f, Submodule.card_le_and_le_and_finrank_eq le_top (d - 1), finrank_top,
        finrank_span_singleton p.rep_ne_zero,
        show Module.finrank F V = k from Module.finrank_fin_fun F]
      simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) q (k - 1) (d - 1)
    · have hemp : ((Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
            p.rep ∈ W ∧ Module.finrank F W = d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro W _ ⟨_, hW⟩
        have hle : Module.finrank F W ≤ k := by
          simpa [V, Module.finrank_fin_fun] using Submodule.finrank_le W
        omega
      have hk0 : 0 < k := by
        simpa [V, Module.finrank_fin_fun] using
          (Module.finrank_pos_iff (R := F) (M := V)).mpr ⟨⟨p.rep, 0, p.rep_ne_zero⟩⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero,
        qBinom_eq_zero_of_lt (q : ℤ) (by omega : k - 1 < d - 1)]
  rw [hcon, Finset.sum_const, nsmul_eq_mul, hW_cnt]

/-- Proposition `\ref{prop:simpfi}`: for every finite field `F` and nontrivial finite-dimensional
`F`-vector space `V`, the projective simplex code `TauCeti.simplexCode F V` is recovery
balanced. -/
theorem isRecoveryBalanced_simplexCode_qary {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V] :
    have _ : Finite (Projectivization F V) :=
      @Projectivization.finite_of_finite F V _ _ _ (Module.finite_of_finite F)
    IsRecoveryBalanced (TauCeti.simplexCode F V) := by
  cases nonempty_fintype F
  have _ : Finite (Projectivization F V) :=
    @Projectivization.finite_of_finite F V _ _ _ (Module.finite_of_finite F)
  let k := Module.finrank F V
  have hk1 : 1 ≤ k := Module.finrank_pos
  have _ : Nontrivial (Fin k → F) :=
    Module.nontrivial_of_finrank_pos (R := F) (by rw [Module.finrank_fin_fun]; exact hk1)
  have hbal_fin : IsRecoveryBalanced (TauCeti.simplexCode F (Fin k → F)) := by
    refine isRecoveryBalanced_of_alphaTilde_const
      (canonicalGeneratorMatrix_isGeneratorMatrix (TauCeti.simplexCode F (Fin k → F))) ?_
    intro p p' s hs
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    exact Nat.cast_injective (R := ℤ)
      ((alphaTilde_simplexCode
        (canonicalGeneratorMatrix_isGeneratorMatrix (TauCeti.simplexCode F (Fin k → F)))
        p hs1).trans
        (alphaTilde_simplexCode
          (canonicalGeneratorMatrix_isGeneratorMatrix (TauCeti.simplexCode F (Fin k → F)))
          p' hs1).symm)
  let e : V ≃ₗ[F] (Fin k → F) := LinearEquiv.ofFinrankEq V (Fin k → F) (by simp [k])
  let eP := projEquivOfLinearEquiv e
  choose c hc_eq using projEquivOfLinearEquiv_rep e
  refine isRecoveryBalanced_of_monomial_rescale eP (fun p ↦ (c p)⁻¹) ?_ hbal_fin
  intro w
  rw [TauCeti.mem_simplexCode, TauCeti.mem_simplexCode]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp e.symm.toLinearMap, funext fun q ↦ ?_⟩
    rw [TauCeti.projectiveEvalLinearMap_apply, TauCeti.projectiveEvalLinearMap_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Units.val_inv_eq_inv_val, inv_inv]
    have he := congrArg e.symm (hc_eq (eP.symm q))
    rw [map_smul, e.symm_apply_apply, eP.apply_symm_apply] at he
    rw [← he, map_smul, smul_eq_mul]
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.comp e.toLinearMap, funext fun p ↦ ?_⟩
    have hp := congrFun hψ (eP p)
    rw [TauCeti.projectiveEvalLinearMap_apply, eP.symm_apply_apply] at hp
    rw [TauCeti.projectiveEvalLinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hmul := congrArg ((c p : F)⁻¹ * ·) hp
    have hq : ψ (e p.rep) = (c p : F)⁻¹ * ψ (eP p).rep := by
      rw [← hc_eq p, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (c p).ne_zero, one_mul]
    rw [hq, hmul]
    simp only [Units.val_inv_eq_inv_val, inv_inv, ← mul_assoc,
      inv_mul_cancel₀ (c p).ne_zero, one_mul]

/-- Proposition `\ref{prop:simpfi}`: for any systematic generator matrix `G` of the `q`-ary
projective simplex code `TauCeti.simplexCode F V`, `TMax G = Module.finrank F V`. -/
theorem TMax_simplexCode_of_isSystematic {F V κ : Type*} [Field F] [Finite F]
    [Fintype κ] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    {G : Matrix κ (Projectivization F V) F}
    (hG : (TauCeti.simplexCode F V).IsGeneratorMatrix G)
    {e : κ ↪ Projectivization F V} (hsys : IsSystematicOn G e) :
    have _ : Finite (Projectivization F V) :=
      @Projectivization.finite_of_finite F V _ _ _ (Module.finite_of_finite F)
    TMax G = (Module.finrank F V : ℝ) := by
  dsimp only
  have _ : Finite (Projectivization F V) :=
    @Projectivization.finite_of_finite F V _ _ _ (Module.finite_of_finite F)
  have hbal := isRecoveryBalanced_simplexCode_qary (F := F) (V := V)
  have hdim : Fintype.card κ = Module.finrank F V := by
    rw [TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG
      (linearIndependent_row_of_isSystematicOn hsys), TauCeti.finrank_simplexCode]
  rw [TMax_eq_of_isRecoveryBalanced_isSystematicOn hbal hG hsys, hdim]

end SimplexCodes

end Papers.arxiv_2401_15722
