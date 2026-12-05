module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gukyeong Bang, "The submodularity of the
   covolume function in global function fields", arXiv:2403.19453,
   https://arxiv.org/abs/2403.19453. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2403_19453.Basic
public import Papers.arxiv_2403_19453.DiscreteLattice
public import Papers.arxiv_2403_19453.Orthogonality
public import Papers.arxiv_2403_19453.PrimitiveExtension

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Submodularity of Relative Determinant and Covolume in Global Function Fields

Proof of the submodularity of the relative determinant and logarithmic covolume functions on
`Δ`-rational subspaces of `K_ν^n` when `R_ν` is a principal ideal domain, proved under standard
Lean axioms.

## Main declarations

- `norm_ιMulti_append_projAlong`, `norm_ιMulti_append_eq_mul_of_isOrthonormal`: exterior-power
  shear invariance and orthogonal block factorization.
- `isRBasis_map_projAlong_tail`, `isLatticeIn_map_projAlong`, `isRationalSubspace_map_projAlong`,
  `relDet_eq_relDet_projAlong_mul`: basis, lattice, rationality, and relative-determinant
  factorization under projection along an orthonormal basis prefix.
- `relDet_inf_mul_sup_le`, `relDet_inf_mul_sup_le_iff_covolume_inf_mul_sup_le`,
  `covolume_inf_mul_sup_le`, `latticeCovolume_inf_mul_sup_le`, `isSubmodularOn_log_relDet`,
  `isSubmodularOn_log_covolume`, `isSubmodularOn_log_latticeCovolume`: submodularity of relative
  determinants, algebraic/intrinsic covolumes, and their logarithms.

## Source correspondence

Formalizes Theorem 1.4 and its proof (including Claim 1) in Section 1 and
Section 3 of Gukyeong Bang, *The submodularity of the covolume function in global function fields*
(`arXiv:2403.19453`):
- Section 3 proof Claim 1: `relDet_eq_relDet_projAlong_mul`, `isLatticeIn_map_projAlong`,
  `isRationalSubspace_map_projAlong`
- Theorem 1.4 & Section 1 equivalence remark: `relDet_inf_mul_sup_le`,
  `relDet_inf_mul_sup_le_iff_covolume_inf_mul_sup_le`, `covolume_inf_mul_sup_le`,
  `latticeCovolume_inf_mul_sup_le`, `isSubmodularOn_log_covolume`,
  `isSubmodularOn_log_latticeCovolume`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Set TauCeti

namespace Papers.arxiv_2403_19453

/-! ### 1. Exterior-power shear invariance and orthogonal block factorization -/

section ExteriorFactorization

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Subtracting vectors in the span of `v` from `u` leaves the exterior-power norm
`‖v₀ ∧ ⋯ ∧ v_{i-1} ∧ u₀ ∧ ⋯ ∧ u_{s-1}‖` unchanged. -/
theorem norm_ιMulti_append_projAlong (ν : Place k K) {n i s : ℕ}
    (π : (Fin n → ν.Completion) →ₗ[ν.Completion] (Fin n → ν.Completion))
    (v : Fin i → Fin n → ν.Completion) (u : Fin s → Fin n → ν.Completion)
    (h : ∀ q : Fin s, u q - π (u q) ∈ Submodule.span ν.Completion (Set.range v)) :
    ‖exteriorPower.ιMulti ν.Completion (i + s) (Fin.append v u)‖ =
      ‖exteriorPower.ιMulti ν.Completion (i + s) (Fin.append v (π ∘ u))‖ := by
  have hcoeff : ∀ q : Fin s,
      ∃ c : Fin i → ν.Completion, ∑ p : Fin i, c p • v p = u q - π (u q) :=
    fun q ↦ (Submodule.mem_span_range_iff_exists_fun ν.Completion).mp (h q)
  choose C hC using hcoeff
  let MC : Matrix (Fin s) (Fin i) ν.Completion := Matrix.of C
  have hrow : (Matrix.of u - MC * Matrix.of v).row = π ∘ u := by
    ext q r
    have hqr : ∑ p : Fin i, C q p * v p r = u q r - π (u q) r := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hC q) r
    change u q r - ∑ p : Fin i, C q p * v p r = π (u q) r
    rw [hqr, sub_sub_cancel]
  rw [norm_ιMulti_eq_iSup_plucker, norm_ιMulti_eq_iSup_plucker]
  refine iSup_congr fun t ↦ ?_
  have hpl := Matrix.plucker_append_sub_mul (Matrix.of v) (Matrix.of u) MC t
  rw [hrow] at hpl
  exact congrArg norm hpl.symm

private lemma repr_eq_zero_of_mem_span_basis_image (ν : Place k K) {n : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (T : Finset (Fin n))
    {x : Fin n → ν.Completion} (hx : x ∈ Submodule.span ν.Completion (β '' (T : Set (Fin n))))
    {r : Fin n} (hr : r ∉ T) : β.repr x r = 0 := by
  refine Submodule.span_induction (p := fun y _ ↦ β.repr y r = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, hj, rfl⟩
    have hne : j ≠ r := fun h ↦ hr (h ▸ Finset.mem_coe.mp hj)
    simp [Module.Basis.repr_self, hne]
  · simp
  · intro a b _ _ ha hb; simp [ha, hb]
  · intro c a _ ha; simp [ha]

private lemma card_filter_lt_eq {n i : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter (fun r : Fin n ↦ r.1 < i)).card = i := by
  let f : Fin i → Fin n := fun p ↦ ⟨p.1, lt_of_lt_of_le p.2 hi⟩
  have hfinj : Function.Injective f := fun a b h ↦ Fin.ext (by simpa [f] using h)
  have himg : Finset.univ.image f = Finset.univ.filter (fun r : Fin n ↦ r.1 < i) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
    exact ⟨by rintro ⟨p, rfl⟩; exact p.2, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

private lemma plucker_append_eq_zero_of_not_subset (ν : Place k K) {n i s : ℕ} (hi : i ≤ n)
    {v : Fin i → Fin n → ν.Completion} {w : Fin s → Fin n → ν.Completion}
    (hv : ∀ p (r : Fin n), i ≤ r.1 → v p r = 0) (K : Set.powersetCard (Fin n) (i + s))
    (hsub : ¬ (Finset.univ.filter (fun r : Fin n ↦ r.1 < i) ⊆ K.1)) :
    TauCeti.plucker (Fin.append v w) K = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 < i)
  let eK := Set.powersetCard.ofFinEmbEquiv.symm K
  let A : Matrix (Fin (i + s)) (Fin (i + s)) ν.Completion :=
    Matrix.of fun a b ↦ Fin.append v w a (eK b)
  rw [TauCeti.plucker_apply]
  change A.det = 0
  let T : Finset (Fin (i + s)) := Finset.univ.filter (fun b : Fin (i + s) ↦ eK b ∈ S)
  have hT_sub : T.image eK ⊆ S ∩ K.1 := by
    intro r hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hb).2,
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K _).mp ⟨b, rfl⟩⟩
  have hSK_ssub : S ∩ K.1 ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
      fun heq ↦ hsub (show S ⊆ K.1 from heq ▸ Finset.inter_subset_right)⟩
  have hT_card : T.card < i := by
    calc T.card = (T.image eK).card := (Finset.card_image_of_injective T eK.injective).symm
      _ ≤ (S ∩ K.1).card := Finset.card_le_card hT_sub
      _ < S.card := Finset.card_lt_card hSK_ssub
      _ = i := card_filter_lt_eq hi
  let u : Fin i → T → ν.Completion := fun p t ↦ v p (eK t.1)
  have hnot_li : ¬ LinearIndependent ν.Completion u := fun hli ↦ by
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hc_sum, p₀, hp₀⟩ := hnot_li
  let c' : Fin (i + s) → ν.Completion := Fin.append c 0
  have hc'_ne : c' ≠ 0 := fun h0 ↦ hp₀ (by
    have := congrFun h0 (Fin.castAdd s p₀)
    simpa [c', Fin.append_left] using this)
  have hmul : A.transpose.mulVec c' = 0 := by
    ext b
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply,
      Fin.sum_univ_add, c', Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    by_cases hb : eK b ∈ S
    · have hbT : b ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
      have h0 := congrFun hc_sum ⟨b, hbT⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at h0
      simpa [mul_comm] using h0
    · have hge : i ≤ (eK b).1 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb
        exact hb
      exact Finset.sum_eq_zero fun p _ ↦ by rw [hv p (eK b) hge, zero_mul]
  rw [← Matrix.det_transpose]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c', hc'_ne, hmul⟩

private lemma plucker_append_eq_mul_of_subset (ν : Place k K) {n i s : ℕ} (hi : i ≤ n)
    {v : Fin i → Fin n → ν.Completion} {w : Fin s → Fin n → ν.Completion}
    (hv : ∀ p (r : Fin n), i ≤ r.1 → v p r = 0)
    (hw : ∀ q (r : Fin n), r.1 < i → w q r = 0)
    (Ks : Set.powersetCard (Fin n) (i + s))
    (hsub : Finset.univ.filter (fun r : Fin n ↦ r.1 < i) ⊆ Ks.1) :
    TauCeti.plucker (Fin.append v w) Ks =
      TauCeti.plucker v ⟨Finset.univ.filter (fun r : Fin n ↦ r.1 < i), card_filter_lt_eq hi⟩ *
        TauCeti.plucker w ⟨Ks.1 \ Finset.univ.filter (fun r : Fin n ↦ r.1 < i),
          show (Ks.1 \ Finset.univ.filter (fun r : Fin n ↦ r.1 < i)).card = s by
            rw [Finset.card_sdiff_of_subset hsub, Ks.2, card_filter_lt_eq hi,
              Nat.add_sub_cancel_left]⟩ := by
  let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 < i)
  let I₀ : Set.powersetCard (Fin n) i := ⟨S, card_filter_lt_eq hi⟩
  let hJcard : (Ks.1 \ S).card = s := by
    rw [Finset.card_sdiff_of_subset hsub, Ks.2, card_filter_lt_eq hi, Nat.add_sub_cancel_left]
  let J : Set.powersetCard (Fin n) s := ⟨Ks.1 \ S, hJcard⟩
  let eK := Set.powersetCard.ofFinEmbEquiv.symm Ks
  let eI := Set.powersetCard.ofFinEmbEquiv.symm I₀
  let eJ := Set.powersetCard.ofFinEmbEquiv.symm J
  have heI_lt : ∀ p : Fin i, (eI p).1 < i := fun p ↦ by
    have hm : eI p ∈ S :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I₀ _).mp ⟨p, rfl⟩
    exact (Finset.mem_filter.mp hm).2
  have heJ_ge : ∀ q : Fin s, i ≤ (eJ q).1 := fun q ↦ by
    have hm : eJ q ∈ Ks.1 \ S :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨q, rfl⟩
    have hnotS := (Finset.mem_sdiff.mp hm).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotS
    exact hnotS
  have happ_mem : ∀ r : Fin (i + s), Fin.append eI eJ r ∈ Ks.1 :=
    Fin.addCases
      (fun p ↦ by
        rw [Fin.append_left]
        exact hsub ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I₀ _).mp ⟨p, rfl⟩))
      (fun q ↦ by
        rw [Fin.append_right]
        exact (Finset.mem_sdiff.mp
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨q, rfl⟩)).1)
  have happ_mono : StrictMono (Fin.append (eI : Fin i → Fin n) (eJ : Fin s → Fin n)) := by
    intro a b hab
    refine Fin.addCases (motive := fun x ↦ x < b →
        Fin.append (eI : Fin i → Fin n) (eJ : Fin s → Fin n) x <
          Fin.append (eI : Fin i → Fin n) (eJ : Fin s → Fin n) b)
      (fun p hpb ↦ ?_) (fun q hqb ↦ ?_) a hab
    · refine Fin.addCases (motive := fun y ↦ Fin.castAdd s p < y →
          Fin.append (eI : Fin i → Fin n) (eJ : Fin s → Fin n) (Fin.castAdd s p) <
            Fin.append (eI : Fin i → Fin n) (eJ : Fin s → Fin n) y)
        (fun p' hpp' ↦ by
          rw [Fin.append_left, Fin.append_left]
          have hlt : p.1 < p'.1 := by
            have h := Fin.lt_def.mp hpp'
            simpa only [Fin.val_castAdd] using h
          exact eI.strictMono (Fin.lt_def.mpr hlt))
        (fun q' _ ↦ by
          rw [Fin.append_left, Fin.append_right]
          exact Fin.lt_def.mpr (lt_of_lt_of_le (heI_lt p) (heJ_ge q'))) b hpb
    · refine Fin.addCases (motive := fun y ↦ Fin.natAdd i q < y →
          Fin.append (eI : Fin i → Fin n) (eJ : Fin s → Fin n) (Fin.natAdd i q) <
            Fin.append (eI : Fin i → Fin n) (eJ : Fin s → Fin n) y)
        (fun p' hqp' ↦ by
          have hlt : i + q.1 < p'.1 := by
            have h := Fin.lt_def.mp hqp'
            simpa only [Fin.val_natAdd, Fin.val_castAdd] using h
          omega)
        (fun q' hqq' ↦ by
          rw [Fin.append_right, Fin.append_right]
          have hlt : i + q.1 < i + q'.1 := by
            have h := Fin.lt_def.mp hqq'
            simpa only [Fin.val_natAdd] using h
          exact eJ.strictMono (Fin.lt_def.mpr (by omega))) b hqb
  have heK_eq : ∀ r : Fin (i + s),
      eK r = Fin.append (eI : Fin i → Fin n) (eJ : Fin s → Fin n) r := fun r ↦ by
    have huniq := Finset.orderEmbOfFin_unique (s := Ks.1) Ks.2 happ_mem happ_mono
    have hK_emb := Set.powersetCard.ofFinEmbEquiv_symm_apply Ks
    exact (congrFun (congrArg DFunLike.coe hK_emb) r).trans (congrFun huniq r).symm
  let A : Matrix (Fin (i + s)) (Fin (i + s)) ν.Completion :=
    Matrix.of fun a b ↦ Fin.append v w a (eK b)
  let Mv : Matrix (Fin i) (Fin i) ν.Completion := Matrix.of fun p p' ↦ v p (eI p')
  let Mw : Matrix (Fin s) (Fin s) ν.Completion := Matrix.of fun q q' ↦ w q (eJ q')
  have hblocks : A.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks Mv 0 0 Mw := by
    ext a b
    rcases a with p | q <;> rcases b with p' | q'
    · simp [A, Mv, heK_eq]
    · simp [A, heK_eq, hv p (eJ q') (heJ_ge q')]
    · simp [A, heK_eq, hw q (eI p') (heI_lt p')]
    · simp [A, Mw, heK_eq]
  rw [TauCeti.plucker_apply, TauCeti.plucker_apply, TauCeti.plucker_apply]
  change A.det = Mv.det * Mw.det
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A, hblocks, Matrix.det_fromBlocks_zero₁₂]

private lemma norm_ιMulti_append_eq_mul_of_coord_split (ν : Place k K) {n i s : ℕ} (hi : i ≤ n)
    {v : Fin i → Fin n → ν.Completion} {w : Fin s → Fin n → ν.Completion}
    (hv : ∀ p (r : Fin n), i ≤ r.1 → v p r = 0)
    (hw : ∀ q (r : Fin n), r.1 < i → w q r = 0) :
    ‖exteriorPower.ιMulti ν.Completion (i + s) (Fin.append v w)‖ =
      ‖exteriorPower.ιMulti ν.Completion i v‖ * ‖exteriorPower.ιMulti ν.Completion s w‖ := by
  let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 < i)
  let I₀ : Set.powersetCard (Fin n) i := ⟨S, card_filter_lt_eq hi⟩
  have hpl_v_zero : ∀ I : Set.powersetCard (Fin n) i, I ≠ I₀ → TauCeti.plucker v I = 0 := by
    intro I hne
    have hnot_sub : ¬ (I.1 ⊆ S) := fun hsub ↦
      hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, card_filter_lt_eq hi])))
    obtain ⟨r, hrI, hrS⟩ := Finset.not_subset.mp hnot_sub
    have hge : i ≤ r.1 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hrS
      exact hrS
    obtain ⟨q, hq⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I r).mpr hrI
    rw [TauCeti.plucker_apply]
    exact Matrix.det_eq_zero_of_column_eq_zero q fun p ↦ by
      change v p (Set.powersetCard.ofFinEmbEquiv.symm I q) = 0
      rw [hq]; exact hv p r hge
  have hnorm_v : ‖exteriorPower.ιMulti ν.Completion i v‖ = ‖TauCeti.plucker v I₀‖ := by
    rw [norm_ιMulti_eq_iSup_plucker]
    have _ : Nonempty (Set.powersetCard (Fin n) i) := ⟨I₀⟩
    refine le_antisymm (ciSup_le fun I ↦ ?_)
      (le_ciSup (Finite.bddAbove_range fun I ↦ ‖TauCeti.plucker v I‖) I₀)
    by_cases hI : I = I₀
    · rw [hI]
    · rw [hpl_v_zero I hI, norm_zero]; exact norm_nonneg _
  have hpl_w_zero : ∀ J : Set.powersetCard (Fin n) s, ¬ Disjoint S J.1 →
      TauCeti.plucker w J = 0 := by
    intro J hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨r, hrS, hrJ⟩ := hnd
    have hlt : r.1 < i := (Finset.mem_filter.mp hrS).2
    obtain ⟨q, hq⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J r).mpr hrJ
    rw [TauCeti.plucker_apply]
    exact Matrix.det_eq_zero_of_column_eq_zero q fun p ↦ by
      change w p (Set.powersetCard.ofFinEmbEquiv.symm J q) = 0
      rw [hq]; exact hw p r hlt
  rw [hnorm_v, norm_ιMulti_eq_iSup_plucker, norm_ιMulti_eq_iSup_plucker]
  rcases isEmpty_or_nonempty (Set.powersetCard (Fin n) (i + s)) with hempty | hne
  · rw [Real.iSup_of_isEmpty]
    have hw0 : ∀ J : Set.powersetCard (Fin n) s, ‖TauCeti.plucker w J‖ = 0 := fun J ↦ by
      have hnd : ¬ Disjoint S J.1 := fun hdisj ↦ hempty.false ⟨S ∪ J.1,
        show (S ∪ J.1).card = i + s by
          rw [Finset.card_union_of_disjoint hdisj, card_filter_lt_eq hi, J.2]⟩
      rw [hpl_w_zero J hnd, norm_zero]
    simp_rw [hw0]
    rcases isEmpty_or_nonempty (Set.powersetCard (Fin n) s) with _ | _
    · rw [Real.iSup_of_isEmpty, mul_zero]
    · rw [ciSup_const, mul_zero]
  · have _ : Nonempty (Set.powersetCard (Fin n) (i + s)) := hne
    obtain ⟨K₀⟩ := hne
    have hle_n : i + s ≤ n := by
      have := Finset.card_le_univ K₀.1
      rwa [K₀.2, Fintype.card_fin] at this
    have _ : Nonempty (Set.powersetCard (Fin n) s) :=
      ⟨⟨Finset.univ.image (fun q : Fin s ↦ (⟨q.1, by omega⟩ : Fin n)),
        show (Finset.univ.image (fun q : Fin s ↦ (⟨q.1, by omega⟩ : Fin n))).card = s by
          rw [Finset.card_image_of_injective _ fun a b h ↦ Fin.ext (by simpa using h),
            Finset.card_fin]⟩⟩
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
    refine le_antisymm (ciSup_le fun Ks ↦ ?_) (ciSup_le fun J ↦ ?_)
    · by_cases hsub : S ⊆ Ks.1
      · rw [plucker_append_eq_mul_of_subset ν hi hv hw Ks hsub, norm_mul]
        exact le_ciSup (Finite.bddAbove_range fun J ↦
          ‖TauCeti.plucker v I₀‖ * ‖TauCeti.plucker w J‖)
          ⟨Ks.1 \ S, show (Ks.1 \ S).card = s by
            rw [Finset.card_sdiff_of_subset hsub, Ks.2, card_filter_lt_eq hi,
              Nat.add_sub_cancel_left]⟩
      · rw [plucker_append_eq_zero_of_not_subset ν hi hv Ks hsub, norm_zero]
        exact Real.iSup_nonneg fun J ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · by_cases hdisj : Disjoint S J.1
      · let Ks : Set.powersetCard (Fin n) (i + s) :=
          ⟨S ∪ J.1, show (S ∪ J.1).card = i + s by
            rw [Finset.card_union_of_disjoint hdisj, card_filter_lt_eq hi, J.2]⟩
        have hsub : S ⊆ Ks.1 := Finset.subset_union_left
        have hsdiff : (⟨Ks.1 \ S, show (Ks.1 \ S).card = s by
            rw [Finset.card_sdiff_of_subset hsub, Ks.2, card_filter_lt_eq hi,
              Nat.add_sub_cancel_left]⟩ : Set.powersetCard (Fin n) s) = J :=
          Subtype.ext (Finset.union_sdiff_cancel_left hdisj)
        have hpl := plucker_append_eq_mul_of_subset ν hi hv hw Ks hsub
        rw [hsdiff] at hpl
        rw [← norm_mul, ← hpl]
        exact le_ciSup (Finite.bddAbove_range fun Ks ↦
          ‖TauCeti.plucker (Fin.append v w) Ks‖) Ks
      · rw [hpl_w_zero J hdisj, norm_zero, mul_zero]
        exact Real.iSup_nonneg fun Ks ↦ norm_nonneg _

/-- Orthogonal block factorization for exterior powers: if `v` lies in the span of the first `i`
vectors of an orthonormal basis `β` and `w` lies in the span of the remaining `n - i` vectors,
then `‖v₀ ∧ ⋯ ∧ v_{i-1} ∧ w₀ ∧ ⋯ ∧ w_{s-1}‖ = ‖v₀ ∧ ⋯ ∧ v_{i-1}‖ * ‖w₀ ∧ ⋯ ∧ w_{s-1}‖`. -/
theorem norm_ιMulti_append_eq_mul_of_isOrthonormal (ν : Place k K) {n i s : ℕ}
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (hβ : IsOrthonormal ν β)
    (hi : i ≤ n) {v : Fin i → Fin n → ν.Completion} {w : Fin s → Fin n → ν.Completion}
    (hv : ∀ p : Fin i, v p ∈ Submodule.span ν.Completion
      (β '' ((Finset.univ.filter (fun r : Fin n ↦ r.1 < i) : Finset (Fin n)) : Set (Fin n))))
    (hw : ∀ q : Fin s, w q ∈ Submodule.span ν.Completion
      (β '' (((Finset.univ.filter (fun r : Fin n ↦ r.1 < i) : Finset (Fin n))ᶜ : Finset (Fin n)) :
        Set (Fin n)))) :
    ‖exteriorPower.ιMulti ν.Completion (i + s) (Fin.append v w)‖ =
      ‖exteriorPower.ιMulti ν.Completion i v‖ * ‖exteriorPower.ιMulti ν.Completion s w‖ := by
  obtain ⟨g, hg, hgv⟩ := mem_orthoGroup_of_isOrthonormal ν hβ
  have hg_inv : g⁻¹ ∈ orthoGroup ν n := (orthoGroup ν n).inv_mem hg
  have hmulVec_repr : ∀ x : Fin n → ν.Completion,
      (↑(g⁻¹) : Matrix (Fin n) (Fin n) ν.Completion).mulVec x = fun j ↦ β.repr x j := fun x ↦ by
    have hM : (g : Matrix (Fin n) (Fin n) ν.Completion).mulVec (fun j ↦ β.repr x j) = x := by
      have hsum : (g : Matrix (Fin n) (Fin n) ν.Completion).mulVec (fun j ↦ β.repr x j) =
          ∑ j : Fin n, β.repr x j • β j := by
        ext r
        simp [hgv, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hsum, β.sum_repr x]
    have hu : IsUnit (g : Matrix (Fin n) (Fin n) ν.Completion).det :=
      isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by
        rw [((mem_orthoGroup_iff ν g).mp hg).2]; exact zero_lt_one))
    conv_lhs => rw [← hM]
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  let v' : Fin i → Fin n → ν.Completion := fun p j ↦ β.repr (v p) j
  let w' : Fin s → Fin n → ν.Completion := fun q j ↦ β.repr (w q) j
  have hnorm_eq : ∀ {m : ℕ} (z : Fin m → Fin n → ν.Completion),
      ‖exteriorPower.ιMulti ν.Completion m z‖ =
        ‖exteriorPower.ιMulti ν.Completion m (fun p j ↦ β.repr (z p) j)‖ := fun z ↦ by
    rw [← norm_exteriorPower_map_eq_of_mem_orthoGroup ν hg_inv, exteriorPower.map_apply_ιMulti]
    congr 2
    ext p j
    exact congrFun (hmulVec_repr (z p)) j
  have happ : (fun r j ↦ β.repr (Fin.append v w r) j) = Fin.append v' w' := by
    ext r j
    exact Fin.addCases (fun p ↦ by simp [v', Fin.append_left])
      (fun q ↦ by simp [w', Fin.append_right]) r
  rw [hnorm_eq (Fin.append v w), happ, hnorm_eq v, hnorm_eq w]
  refine norm_ιMulti_append_eq_mul_of_coord_split ν hi ?_ ?_
  · intro p r hr
    exact repr_eq_zero_of_mem_span_basis_image ν β _ (hv p) (by simp [not_lt.mpr hr])
  · intro q r hr
    exact repr_eq_zero_of_mem_span_basis_image ν β _ (hw q) (by simp [hr])

end ExteriorFactorization

/-! ### 2. Projection factorization for lattices, rational subspaces, and relative determinants -/

section ProjectionFactorization

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- If `α₀` is an `R_ν`-basis of `Δ ⊓ K0` and `Fin.append α₀ u` is an `R_ν`-basis of `Δ ⊓ H` for
`K0 ≤ H`, then the projected tail `π ∘ u` is an `R_ν`-basis of `π(Δ) ⊓ π(H)`. -/
theorem isRBasis_map_projAlong_tail (ν : Place k K) {n i s : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)}
    {K0 H : Submodule ν.Completion (Fin n → ν.Completion)}
    (hK0 : IsRationalSubspace ν Δ K0) (hKH : K0 ≤ H)
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    (hS : Submodule.span ν.Completion (β '' (S : Set (Fin n))) = K0)
    {α₀ : Fin i → Fin n → ν.Completion}
    (hα₀ : IsRBasis ν (Δ ⊓ K0.restrictScalars ↥(affineRing ν)) α₀)
    {u : Fin s → Fin n → ν.Completion}
    (hαH : IsRBasis ν (Δ ⊓ H.restrictScalars ↥(affineRing ν)) (Fin.append α₀ u)) :
    IsRBasis ν
      ((Δ.map ((projAlong ν β S).restrictScalars ↥(affineRing ν))) ⊓
        (H.map (projAlong ν β S)).restrictScalars ↥(affineRing ν))
      (projAlong ν β S ∘ u) := by
  let π := projAlong ν β S
  let πR := π.restrictScalars ↥(affineRing ν)
  have hker : LinearMap.ker π = K0 := by rw [ker_projAlong, hS]
  have hspan_α₀ : Submodule.span ν.Completion (Set.range α₀) = K0 :=
    hα₀.span_eq.symm.trans ((isRationalSubspace_iff ν Δ K0).mp hK0).span_eq
  refine (isRBasis_iff ν _ _).mpr ⟨?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
    have hmem_ker : ∑ q : Fin s, a q • u q ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sum]
      simp_rw [map_smul]
      exact ha
    have hmem_span : ∑ q : Fin s, a q • u q ∈ Submodule.span ν.Completion (Set.range α₀) := by
      rw [hspan_α₀, ← hker]; exact hmem_ker
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ν.Completion).mp hmem_span
    have hcomb : ∑ r : Fin (i + s), Fin.append b (-a) r • Fin.append α₀ u r = 0 := by
      rw [Fin.sum_univ_add]
      simp_rw [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [← sub_eq_add_neg, hb, sub_self]
    intro q
    have hneg : -a q = 0 := by
      simpa [Fin.append_right] using
        Fintype.linearIndependent_iff.mp ((isRBasis_iff ν _ _).mp hαH).1 _ hcomb (Fin.natAdd i q)
    exact neg_eq_zero.mp hneg
  · rw [map_inf_of_ker_le ν β S (hker.symm ▸ hKH) Δ, ← ((isRBasis_iff ν _ _).mp hαH).2,
      Submodule.map_span]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨q, rfl⟩
      exact ⟨Fin.append α₀ u (Fin.natAdd i q), Set.mem_range_self _, by simp [Fin.append_right]⟩
    · rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
      refine Fin.addCases (fun p ↦ ?_) (fun q ↦ ?_) r
      · have hpK : α₀ p ∈ LinearMap.ker π := hker.symm ▸ (hα₀.mem_sublattice p).2
        have hzero : πR (Fin.append α₀ u (Fin.castAdd s p)) = 0 := by
          change π (Fin.append α₀ u (Fin.castAdd s p)) = 0
          rw [Fin.append_left]
          exact LinearMap.mem_ker.mp hpK
        rw [hzero]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨q, by simp [Fin.append_right]⟩

/-- Projecting a full lattice `Δ ⊆ K_ν^n` along a `Δ`-rational subspace `K0` spanned by a subset
of a basis `β` yields a lattice in `range (projAlong ν β S)`. -/
theorem isLatticeIn_map_projAlong (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ)
    {K0 : Submodule ν.Completion (Fin n → ν.Completion)} (hK0 : IsRationalSubspace ν Δ K0)
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    (hS : Submodule.span ν.Completion (β '' (S : Set (Fin n))) = K0) :
    IsLatticeIn ν (LinearMap.range (projAlong ν β S))
      (Δ.map ((projAlong ν β S).restrictScalars ↥(affineRing ν))) := by
  let π := projAlong ν β S
  let πR := π.restrictScalars ↥(affineRing ν)
  obtain ⟨i, α₀, hα₀⟩ :=
    ((isLatticeIn_iff ν K0 _).mp ((isRationalSubspace_iff ν Δ K0).mp hK0)).2.2.1
  have hprim : IsPrimitiveFamily ν
      (Δ ⊓ (⊤ : Submodule ν.Completion (Fin n → ν.Completion)).restrictScalars ↥(affineRing ν))
      α₀ :=
    isPrimitiveFamily_of_isRBasis_inter_subspace ν hα₀ le_top
  obtain ⟨s, u, hαtop⟩ := exists_isRBasis_extend_primitive hK ν
    ((isFullLattice_iff ν n Δ).mp hΔ) inf_le_left hprim
  have hu_raw := isRBasis_map_projAlong_tail ν hK0 le_top β S hS hα₀ hαtop
  have htop_eq : (Δ.map πR) ⊓
      ((⊤ : Submodule ν.Completion (Fin n → ν.Completion)).map π).restrictScalars
        ↥(affineRing ν) =
      Δ.map πR := by
    refine inf_eq_left.mpr ?_
    rintro _ ⟨d, _, rfl⟩
    exact ⟨d, trivial, rfl⟩
  have hu : IsRBasis ν (Δ.map πR) (π ∘ u) := by
    change IsRBasis ν ((Δ.map πR) ⊓
      ((⊤ : Submodule ν.Completion (Fin n → ν.Completion)).map π).restrictScalars
        ↥(affineRing ν)) (π ∘ u) at hu_raw
    rwa [htop_eq] at hu_raw
  have hspan : Submodule.span ν.Completion ((Δ.map πR : Submodule _ _) : Set _) =
      LinearMap.range π := by
    have hcoe : ((Δ.map πR : Submodule _ _) : Set (Fin n → ν.Completion)) =
        π '' (Δ : Set (Fin n → ν.Completion)) := rfl
    rw [hcoe, ← Submodule.map_span, ((isFullLattice_iff ν n Δ).mp hΔ).span_eq, Submodule.map_top]
  have hrk : s = Module.finrank ν.Completion (LinearMap.range π) := by
    rw [hu.card_eq_latticeRank, latticeRank_eq, hspan]
  refine isLatticeIn_of_isRBasis hK hu ?_ hrk
  rintro _ ⟨d, _, rfl⟩
  exact ⟨d, rfl⟩

/-- Projecting a `Δ`-rational subspace `H ≥ K0` along `K0` yields a `π(Δ)`-rational subspace. -/
theorem isRationalSubspace_map_projAlong (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ)
    {K0 H : Submodule ν.Completion (Fin n → ν.Completion)}
    (hK0 : IsRationalSubspace ν Δ K0) (hH : IsRationalSubspace ν Δ H) (hKH : K0 ≤ H)
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (S : Finset (Fin n))
    (hS : Submodule.span ν.Completion (β '' (S : Set (Fin n))) = K0) :
    IsRationalSubspace ν (Δ.map ((projAlong ν β S).restrictScalars ↥(affineRing ν)))
      (H.map (projAlong ν β S)) := by
  let π := projAlong ν β S
  let πR := π.restrictScalars ↥(affineRing ν)
  obtain ⟨i, α₀, hα₀⟩ :=
    ((isLatticeIn_iff ν K0 _).mp ((isRationalSubspace_iff ν Δ K0).mp hK0)).2.2.1
  have hprim : IsPrimitiveFamily ν (Δ ⊓ H.restrictScalars ↥(affineRing ν)) α₀ :=
    isPrimitiveFamily_of_isRBasis_inter_subspace ν hα₀ hKH
  obtain ⟨s, u, hαH⟩ := exists_isRBasis_extend_primitive hK ν
    ((isFullLattice_iff ν n Δ).mp hΔ) inf_le_left hprim
  have hu := isRBasis_map_projAlong_tail ν hK0 hKH β S hS hα₀ hαH
  have hker : LinearMap.ker π ≤ H := by rw [ker_projAlong, hS]; exact hKH
  let Λ := (Δ.map πR) ⊓ (H.map π).restrictScalars ↥(affineRing ν)
  have hΛ_eq : Λ = (Δ ⊓ H.restrictScalars ↥(affineRing ν)).map πR :=
    map_inf_of_ker_le ν β S hker Δ
  have hspan : Submodule.span ν.Completion (Λ : Set (Fin n → ν.Completion)) = H.map π := by
    have hcoe : (Λ : Set (Fin n → ν.Completion)) =
        π '' ((Δ ⊓ H.restrictScalars ↥(affineRing ν) : Submodule _ _) : Set _) := by
      rw [hΛ_eq]; rfl
    rw [hcoe, ← Submodule.map_span, ((isRationalSubspace_iff ν Δ H).mp hH).span_eq]
  have hrk : s = Module.finrank ν.Completion ↥(H.map π) := by
    rw [hu.card_eq_latticeRank, latticeRank_eq, hspan]
  exact (isRationalSubspace_iff ν (Δ.map πR) (H.map π)).mpr
    (isLatticeIn_of_isRBasis hK hu (fun _ hx ↦ hx.2) hrk)

/-- Factorization of relative determinants under orthogonal projection along a `Δ`-rational
subspace `K0 ≤ H`: `d_Δ(H) = d_{π(Δ)}(π(H)) * d_Δ(K0)`. -/
theorem relDet_eq_relDet_projAlong_mul (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n i : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ)
    {K0 H : Submodule ν.Completion (Fin n → ν.Completion)}
    (hK0 : IsRationalSubspace ν Δ K0) (hKH : K0 ≤ H)
    (β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion)) (hβ : IsOrthonormal ν β)
    (hi : i ≤ n)
    (hS : Submodule.span ν.Completion
      (β '' ((Finset.univ.filter (fun r : Fin n ↦ r.1 < i) : Finset (Fin n)) :
        Set (Fin n))) = K0) :
    relDet ν Δ H =
      relDet ν
          (Δ.map ((projAlong ν β (Finset.univ.filter (fun r : Fin n ↦ r.1 < i))).restrictScalars
            ↥(affineRing ν)))
          (H.map (projAlong ν β (Finset.univ.filter (fun r : Fin n ↦ r.1 < i)))) *
        relDet ν Δ K0 := by
  let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 < i)
  let π := projAlong ν β S
  let πR := π.restrictScalars ↥(affineRing ν)
  obtain ⟨m, α₀, hα₀⟩ :=
    ((isLatticeIn_iff ν K0 _).mp ((isRationalSubspace_iff ν Δ K0).mp hK0)).2.2.1
  have hdim_K0 : Module.finrank ν.Completion K0 = i := by
    have hrg : Set.range ((β : Fin n → Fin n → ν.Completion) ∘ ((↑) : S → Fin n)) =
        β '' (S : Set (Fin n)) := by
      ext x; simp
    rw [← hS, ← hrg, finrank_span_eq_card (β.linearIndependent.comp _ Subtype.val_injective),
      Fintype.card_coe, card_filter_lt_eq hi]
  have hm : m = i := by
    rw [hα₀.card_eq_latticeRank,
      ((isLatticeIn_iff ν K0 _).mp ((isRationalSubspace_iff ν Δ K0).mp hK0)).2.2.2, hdim_K0]
  subst hm
  have hprim : IsPrimitiveFamily ν (Δ ⊓ H.restrictScalars ↥(affineRing ν)) α₀ :=
    isPrimitiveFamily_of_isRBasis_inter_subspace ν hα₀ hKH
  obtain ⟨s, u, hαH⟩ := exists_isRBasis_extend_primitive hK ν
    ((isFullLattice_iff ν n Δ).mp hΔ) inf_le_left hprim
  have hu_proj := isRBasis_map_projAlong_tail ν hK0 hKH β S hS hα₀ hαH
  have hspan_α₀ : Submodule.span ν.Completion (Set.range α₀) = K0 :=
    hα₀.span_eq.symm.trans ((isRationalSubspace_iff ν Δ K0).mp hK0).span_eq
  have hshear : ∀ q : Fin s, u q - π (u q) ∈ Submodule.span ν.Completion (Set.range α₀) :=
    fun q ↦ by
      rw [hspan_α₀, ← hS, ← ker_projAlong ν β S]
      exact sub_projAlong_mem_ker ν β S (u q)
  have hα₀_mem : ∀ p : Fin m, α₀ p ∈ Submodule.span ν.Completion (β '' (S : Set (Fin n))) :=
    fun p ↦ hS.symm ▸ (hα₀.mem_sublattice p).2
  have hu_mem : ∀ q : Fin s, (π ∘ u) q ∈ Submodule.span ν.Completion
      (β '' ((Sᶜ : Finset (Fin n)) : Set (Fin n))) := fun q ↦ by
    rw [← range_projAlong ν β S]
    exact ⟨u q, rfl⟩
  rw [relDet_eq_norm_ιMulti hK ν hαH, relDet_eq_norm_ιMulti hK ν hu_proj,
    relDet_eq_norm_ιMulti hK ν hα₀, norm_ιMulti_append_projAlong ν π α₀ u hshear,
    norm_ιMulti_append_eq_mul_of_isOrthonormal ν β hβ hi hα₀_mem hu_mem, mul_comm]

end ProjectionFactorization

/-! ### 3. Submodularity of relative determinant and covolume -/

section MainSubmodularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Submodularity of the relative determinant on `Δ`-rational subspaces when `R_ν` is a principal
ideal domain: `d_Δ(L ⊓ M) * d_Δ(L ⊔ M) ≤ d_Δ(L) * d_Δ(M)`. -/
theorem relDet_inf_mul_sup_le (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ)
    {L M : Submodule ν.Completion (Fin n → ν.Completion)}
    (hL : IsRationalSubspace ν Δ L) (hM : IsRationalSubspace ν Δ M) :
    relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) ≤ relDet ν Δ L * relDet ν Δ M := by
  obtain ⟨hsup, hinf⟩ := isRationalSubspace_sup_and_inf hK ν
    ((isFullLattice_iff ν n Δ).mp hΔ) hL hM
  let i := Module.finrank ν.Completion ↥(L ⊓ M)
  have hi_le : i ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (L ⊓ M)
  rcases eq_or_lt_of_le hi_le with hi_eq | hi_lt
  · have hinf_top : L ⊓ M = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hi_eq)
    have hL_top : L = ⊤ := top_le_iff.mp (hinf_top ▸ inf_le_left)
    have hM_top : M = ⊤ := top_le_iff.mp (hinf_top ▸ inf_le_right)
    rw [hL_top, hM_top, top_inf_eq, top_sup_eq]
  · have _ : Nonempty (Fin n) := ⟨⟨0, Nat.zero_lt_of_lt hi_lt⟩⟩
    obtain ⟨v, _, hv_span, hv_norm, hv_wedge⟩ :=
      exists_isOrthonormalBasis_of_submodule ν (L ⊓ M)
        (rfl : Module.finrank ν.Completion ↥(L ⊓ M) = i)
    obtain ⟨g, hg, hgv⟩ := exists_mem_specialOrthoGroup_cols_prefix ν hi_lt hv_norm hv_wedge
    let c : Fin n → Fin n → ν.Completion :=
      fun j r ↦ (g : Matrix (Fin n) (Fin n) ν.Completion) r j
    have hc : IsOrthonormal ν c :=
      isOrthonormal_cols_of_mem_orthoGroup ν (specialOrthoGroup_le_orthoGroup ν n hg)
    let β : Module.Basis (Fin n) ν.Completion (Fin n → ν.Completion) :=
      basisOfLinearIndependentOfCardEqFinrank hc.linearIndependent
        (by rw [Module.finrank_fin_fun, Fintype.card_fin])
    have hβ_coe : (β : Fin n → Fin n → ν.Completion) = c := by
      ext j r; simp [β]
    have hβ : IsOrthonormal ν β := hβ_coe.symm ▸ hc
    let S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.1 < i)
    have hS_img : β '' (S : Set (Fin n)) = Set.range v := by
      ext y
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hlt : r.1 < i := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
        refine ⟨⟨r.1, hlt⟩, ?_⟩
        rw [← hgv ⟨r.1, hlt⟩]
        exact (congrFun hβ_coe r).symm
      · rintro ⟨j, rfl⟩
        refine ⟨⟨j.1, lt_trans j.2 hi_lt⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩), ?_⟩
        rw [congrFun hβ_coe ⟨j.1, lt_trans j.2 hi_lt⟩]
        exact hgv j
    have hS : Submodule.span ν.Completion (β '' (S : Set (Fin n))) = L ⊓ M := by
      rw [hS_img, hv_span]
    let π := projAlong ν β S
    let πR := π.restrictScalars ↥(affineRing ν)
    have hfac_L := relDet_eq_relDet_projAlong_mul hK ν hΔ hinf inf_le_left β hβ hi_le hS
    have hfac_M := relDet_eq_relDet_projAlong_mul hK ν hΔ hinf inf_le_right β hβ hi_le hS
    have hfac_sup := relDet_eq_relDet_projAlong_mul hK ν hΔ (H := L ⊔ M) hinf
      (inf_le_left.trans le_sup_left) β hβ hi_le hS
    have hL_rat : IsRationalSubspace ν (Δ.map πR) (L.map π) :=
      isRationalSubspace_map_projAlong hK ν hΔ hinf hL inf_le_left β S hS
    have hM_rat : IsRationalSubspace ν (Δ.map πR) (M.map π) :=
      isRationalSubspace_map_projAlong hK ν hΔ hinf hM inf_le_right β S hS
    have hsup_rat : IsRationalSubspace ν (Δ.map πR) ((L ⊔ M).map π) :=
      isRationalSubspace_map_projAlong hK ν hΔ hinf hsup (inf_le_left.trans le_sup_left) β S hS
    have hdisj : L.map π ⊓ M.map π = ⊥ :=
      map_inf_eq_bot_of_ker_eq_inf ν β S (by rw [ker_projAlong, hS])
    have hmap_sup : (L ⊔ M).map π = L.map π ⊔ M.map π := Submodule.map_sup L M π
    let s := Module.finrank ν.Completion ↥(L.map π)
    let t := Module.finrank ν.Completion ↥(M.map π)
    have hdim_sup : Module.finrank ν.Completion ↥((L ⊔ M).map π) = s + t := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (L.map π) (M.map π)
      rw [← hmap_sup, hdisj, finrank_bot, add_zero] at hmod
      exact hmod
    obtain ⟨s', x, hx⟩ :=
      ((isLatticeIn_iff ν (L.map π) _).mp ((isRationalSubspace_iff ν _ _).mp hL_rat)).2.2.1
    have hs' : s' = s := by
      rw [hx.card_eq_latticeRank,
        ((isLatticeIn_iff ν (L.map π) _).mp ((isRationalSubspace_iff ν _ _).mp hL_rat)).2.2.2]
    subst hs'
    obtain ⟨t', y, hy⟩ :=
      ((isLatticeIn_iff ν (M.map π) _).mp ((isRationalSubspace_iff ν _ _).mp hM_rat)).2.2.1
    have ht' : t' = t := by
      rw [hy.card_eq_latticeRank,
        ((isLatticeIn_iff ν (M.map π) _).mp ((isRationalSubspace_iff ν _ _).mp hM_rat)).2.2.2]
    subst ht'
    obtain ⟨r', z, hz⟩ :=
      ((isLatticeIn_iff ν ((L ⊔ M).map π) _).mp
        ((isRationalSubspace_iff ν _ _).mp hsup_rat)).2.2.1
    have hr' : r' = s + t := by
      rw [hz.card_eq_latticeRank,
        ((isLatticeIn_iff ν ((L ⊔ M).map π) _).mp
          ((isRationalSubspace_iff ν _ _).mp hsup_rat)).2.2.2,
        hdim_sup]
    subst hr'
    have hxy_li : LinearIndependent ν.Completion (Fin.append x y) := by
      refine Fintype.linearIndependent_iff.mpr fun a ha ↦ ?_
      rw [Fin.sum_univ_add] at ha
      simp_rw [Fin.append_left, Fin.append_right] at ha
      let vL := ∑ p : Fin s, a (Fin.castAdd t p) • x p
      let vM := ∑ q : Fin t, a (Fin.natAdd s q) • y q
      have ha' : vL + vM = 0 := ha
      have hvL_mem : vL ∈ L.map π :=
        Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hx.mem_sublattice p).2
      have hvM_mem : vM ∈ M.map π :=
        Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hy.mem_sublattice q).2
      have hvL_eq : vL = -vM := eq_neg_of_add_eq_zero_left ha'
      have hvL_inf : vL ∈ L.map π ⊓ M.map π := ⟨hvL_mem, hvL_eq ▸ (M.map π).neg_mem hvM_mem⟩
      rw [hdisj, Submodule.mem_bot] at hvL_inf
      have hvM_zero : vM = 0 := by
        rw [hvL_inf, zero_add] at ha'; exact ha'
      have haL : ∀ p : Fin s, a (Fin.castAdd t p) = 0 :=
        Fintype.linearIndependent_iff.mp ((isRBasis_iff ν _ _).mp hx).1 _ hvL_inf
      have haM : ∀ q : Fin t, a (Fin.natAdd s q) = 0 :=
        Fintype.linearIndependent_iff.mp ((isRBasis_iff ν _ _).mp hy).1 _ hvM_zero
      exact Fin.addCases haL haM
    have hxy_mem : ∀ r : Fin (s + t),
        Fin.append x y r ∈ (Δ.map πR) ⊓ ((L ⊔ M).map π).restrictScalars ↥(affineRing ν) :=
      Fin.addCases
        (fun p ↦ by
          rw [Fin.append_left]
          exact ⟨(hx.mem_sublattice p).1,
            Submodule.map_mono le_sup_left (hx.mem_sublattice p).2⟩)
        (fun q ↦ by
          rw [Fin.append_right]
          exact ⟨(hy.mem_sublattice q).1,
            Submodule.map_mono le_sup_right (hy.mem_sublattice q).2⟩)
    have hC_ex : ∀ r : Fin (s + t),
        ∃ row : Fin (s + t) → ↥(affineRing ν), ∑ l, row l • z l = Fin.append x y r := fun r ↦
      (Submodule.mem_span_range_iff_exists_fun ↥(affineRing ν)).mp
        (((isRBasis_iff ν _ _).mp hz).2.symm ▸ hxy_mem r)
    choose C hC using hC_ex
    let MC : Matrix (Fin (s + t)) (Fin (s + t)) ↥(affineRing ν) := Matrix.of C
    let MC_K : Matrix (Fin (s + t)) (Fin (s + t)) ν.Completion :=
      MC.map (algebraMap ↥(affineRing ν) ν.Completion)
    have hxy_eq : Fin.append x y = fun r ↦ ∑ l, MC_K r l • z l :=
      funext fun r ↦ (hC r).symm
    have hdet_coe : MC_K.det = (MC.det : ν.Completion) := by
      change (RingHom.mapMatrix (algebraMap ↥(affineRing ν) ν.Completion) MC).det = _
      rw [← RingHom.map_det]
      rfl
    have hnorm_xy : ‖exteriorPower.ιMulti ν.Completion (s + t) (Fin.append x y)‖ =
        ‖MC_K.det‖ * ‖exteriorPower.ιMulti ν.Completion (s + t) z‖ := by
      rw [hxy_eq, norm_ιMulti_smul_matrix]
    have hdet_ne : MC_K.det ≠ 0 := fun h0 ↦ by
      have hne : ‖exteriorPower.ιMulti ν.Completion (s + t) (Fin.append x y)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr ((exteriorPower.ιMulti_ne_zero_iff _).mpr hxy_li)
      rw [hnorm_xy, h0, norm_zero, zero_mul] at hne
      exact hne rfl
    have hdet_ge : 1 ≤ ‖MC_K.det‖ :=
      one_le_norm_of_mem_affineRing hK ν (hdet_coe ▸ MC.det.2) hdet_ne
    have hproj_le : relDet ν (Δ.map πR) ((L ⊔ M).map π) ≤
        relDet ν (Δ.map πR) (L.map π) * relDet ν (Δ.map πR) (M.map π) := by
      rw [relDet_eq_norm_ιMulti hK ν hz, relDet_eq_norm_ιMulti hK ν hx,
        relDet_eq_norm_ιMulti hK ν hy]
      calc ‖exteriorPower.ιMulti ν.Completion (s + t) z‖
          = 1 * ‖exteriorPower.ιMulti ν.Completion (s + t) z‖ := (one_mul _).symm
        _ ≤ ‖MC_K.det‖ * ‖exteriorPower.ιMulti ν.Completion (s + t) z‖ :=
            mul_le_mul_of_nonneg_right hdet_ge (norm_nonneg _)
        _ = ‖exteriorPower.ιMulti ν.Completion (s + t) (Fin.append x y)‖ := hnorm_xy.symm
        _ ≤ ‖exteriorPower.ιMulti ν.Completion s x‖ *
              ‖exteriorPower.ιMulti ν.Completion t y‖ := norm_ιMulti_append_le ν x y
    have hsq_nonneg : 0 ≤ relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊓ M) :=
      mul_nonneg (relDet_nonneg ν Δ (L ⊓ M)) (relDet_nonneg ν Δ (L ⊓ M))
    have hmul_le := mul_le_mul_of_nonneg_right hproj_le hsq_nonneg
    calc relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M)
        = relDet ν (Δ.map πR) ((L ⊔ M).map π) * (relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊓ M)) := by
          rw [hfac_sup]; ring
      _ ≤ (relDet ν (Δ.map πR) (L.map π) * relDet ν (Δ.map πR) (M.map π)) *
            (relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊓ M)) := hmul_le
      _ = relDet ν Δ L * relDet ν Δ M := by rw [hfac_L, hfac_M]; ring

/-- Equivalence between the relative-determinant and covolume forms of the submodularity
inequality, via `dim (L ⊔ M) + dim (L ⊓ M) = dim L + dim M`. -/
theorem relDet_inf_mul_sup_le_iff_covolume_inf_mul_sup_le [Finite k] (ν : Place k K) {n : ℕ}
    (Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion))
    (L M : Submodule ν.Completion (Fin n → ν.Completion)) :
    relDet ν Δ (L ⊓ M) * relDet ν Δ (L ⊔ M) ≤ relDet ν Δ L * relDet ν Δ M ↔
      covolume ν (L ⊓ M) (Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν)) *
          covolume ν (L ⊔ M) (Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν)) ≤
        covolume ν L (Δ ⊓ L.restrictScalars ↥(affineRing ν)) *
          covolume ν M (Δ ⊓ M.restrictScalars ↥(affineRing ν)) := by
  let q : ℝ := Nat.card k
  let g1 : ℤ := (TauCeti.genus k K : ℤ) - 1
  have hq_pos : 0 < q := Nat.cast_pos.mpr (Nat.card_pos (α := k))
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hdim : (Module.finrank ν.Completion ↥(L ⊔ M) : ℤ) +
      (Module.finrank ν.Completion ↥(L ⊓ M) : ℤ) =
      (Module.finrank ν.Completion L : ℤ) + (Module.finrank ν.Completion M : ℤ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq L M
  have hexp :
      g1 * (Module.finrank ν.Completion ↥(L ⊓ M) : ℤ) +
        g1 * (Module.finrank ν.Completion ↥(L ⊔ M) : ℤ) =
      g1 * (Module.finrank ν.Completion L : ℤ) + g1 * (Module.finrank ν.Completion M : ℤ) := by
    linear_combination g1 * hdim
  rw [covolume_eq, covolume_eq, covolume_eq, covolume_eq,
    relDet_inf_self, relDet_inf_self, relDet_inf_self, relDet_inf_self]
  change _ ↔
    (q ^ (g1 * (Module.finrank ν.Completion ↥(L ⊓ M) : ℤ)) * relDet ν Δ (L ⊓ M)) *
        (q ^ (g1 * (Module.finrank ν.Completion ↥(L ⊔ M) : ℤ)) * relDet ν Δ (L ⊔ M)) ≤
      (q ^ (g1 * (Module.finrank ν.Completion L : ℤ)) * relDet ν Δ L) *
        (q ^ (g1 * (Module.finrank ν.Completion M : ℤ)) * relDet ν Δ M)
  have hprod : ∀ (a b : ℤ) (x y : ℝ), (q ^ a * x) * (q ^ b * y) = q ^ (a + b) * (x * y) :=
    fun a b x y ↦ by rw [zpow_add₀ hq_ne]; ring
  rw [hprod, hprod, ← hexp, mul_le_mul_iff_right₀ (zpow_pos hq_pos _)]

/-- Submodularity of the algebraic covolume on `Δ`-rational subspaces when `R_ν` is a principal
ideal domain. -/
theorem covolume_inf_mul_sup_le [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ)
    {L M : Submodule ν.Completion (Fin n → ν.Completion)}
    (hL : IsRationalSubspace ν Δ L) (hM : IsRationalSubspace ν Δ M) :
    covolume ν (L ⊓ M) (Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν)) *
        covolume ν (L ⊔ M) (Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν)) ≤
      covolume ν L (Δ ⊓ L.restrictScalars ↥(affineRing ν)) *
        covolume ν M (Δ ⊓ M.restrictScalars ↥(affineRing ν)) :=
  (relDet_inf_mul_sup_le_iff_covolume_inf_mul_sup_le ν Δ L M).mp
    (relDet_inf_mul_sup_le hK ν hΔ hL hM)

/-- Submodularity of the intrinsic lattice covolume `Covol(L ∩ Δ)` on `Δ`-rational subspaces when
`R_ν` is a principal ideal domain. -/
theorem latticeCovolume_inf_mul_sup_le [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ)
    {L M : Submodule ν.Completion (Fin n → ν.Completion)}
    (hL : IsRationalSubspace ν Δ L) (hM : IsRationalSubspace ν Δ M) :
    latticeCovolume ν (Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν)) *
        latticeCovolume ν (Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν)) ≤
      latticeCovolume ν (Δ ⊓ L.restrictScalars ↥(affineRing ν)) *
        latticeCovolume ν (Δ ⊓ M.restrictScalars ↥(affineRing ν)) := by
  obtain ⟨hsup, hinf⟩ := isRationalSubspace_sup_and_inf hK ν
    ((isFullLattice_iff ν n Δ).mp hΔ) hL hM
  rw [← covolume_eq_latticeCovolume ((isRationalSubspace_iff ν Δ _).mp hinf),
    ← covolume_eq_latticeCovolume ((isRationalSubspace_iff ν Δ _).mp hsup),
    ← covolume_eq_latticeCovolume ((isRationalSubspace_iff ν Δ _).mp hL),
    ← covolume_eq_latticeCovolume ((isRationalSubspace_iff ν Δ _).mp hM)]
  exact covolume_inf_mul_sup_le hK ν hΔ hL hM

/-- The logarithm of the relative determinant `W ↦ log d_Δ(W)` is submodular on the collection of
`Δ`-rational subspaces when `R_ν` is a principal ideal domain. -/
theorem isSubmodularOn_log_relDet (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ) :
    IsSubmodularOn {W | IsRationalSubspace ν Δ W} (fun W ↦ Real.log (relDet ν Δ W)) := by
  rw [isSubmodularOn_def]
  intro L hL M hM _ _
  have h1 := relDet_pos ν Δ (L ⊔ M)
  have h2 := relDet_pos ν Δ (L ⊓ M)
  have h3 := relDet_pos ν Δ L
  have h4 := relDet_pos ν Δ M
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne']
  exact Real.log_le_log (mul_pos h1 h2)
    (by rw [mul_comm]; exact relDet_inf_mul_sup_le hK ν hΔ hL hM)

/-- The logarithm of the algebraic covolume `W ↦ log Covol_W(Δ ∩ W)` is submodular on the
collection of `Δ`-rational subspaces when `R_ν` is a principal ideal domain. -/
theorem isSubmodularOn_log_covolume [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ) :
    IsSubmodularOn {W | IsRationalSubspace ν Δ W}
      (fun W ↦ Real.log (covolume ν W (Δ ⊓ W.restrictScalars ↥(affineRing ν)))) := by
  rw [isSubmodularOn_def]
  intro L hL M hM _ _
  have h1 := covolume_pos ν (L ⊔ M) (Δ ⊓ (L ⊔ M).restrictScalars ↥(affineRing ν))
  have h2 := covolume_pos ν (L ⊓ M) (Δ ⊓ (L ⊓ M).restrictScalars ↥(affineRing ν))
  have h3 := covolume_pos ν L (Δ ⊓ L.restrictScalars ↥(affineRing ν))
  have h4 := covolume_pos ν M (Δ ⊓ M.restrictScalars ↥(affineRing ν))
  rw [← Real.log_mul h1.ne' h2.ne', ← Real.log_mul h3.ne' h4.ne']
  exact Real.log_le_log (mul_pos h1 h2)
    (by rw [mul_comm]; exact covolume_inf_mul_sup_le hK ν hΔ hL hM)

/-- The logarithm of the intrinsic lattice covolume `W ↦ log Covol(Δ ∩ W)` is submodular on the
collection of `Δ`-rational subspaces when `R_ν` is a principal ideal domain. -/
theorem isSubmodularOn_log_latticeCovolume [Finite k] (hK : IsFunctionField k K) (ν : Place k K)
    [IsPrincipalIdealRing ↥(affineRing ν)] {n : ℕ}
    {Δ : Submodule ↥(affineRing ν) (Fin n → ν.Completion)} (hΔ : IsFullLattice ν n Δ) :
    IsSubmodularOn {W | IsRationalSubspace ν Δ W}
      (fun W ↦ Real.log (latticeCovolume ν (Δ ⊓ W.restrictScalars ↥(affineRing ν)))) := by
  rw [isSubmodularOn_def]
  intro L hL M hM hsup hinf
  have hpos : ∀ {W : Submodule ν.Completion (Fin n → ν.Completion)},
      IsRationalSubspace ν Δ W → 0 < latticeCovolume ν (Δ ⊓ W.restrictScalars ↥(affineRing ν)) :=
    fun hW ↦ by
      rw [← covolume_eq_latticeCovolume ((isRationalSubspace_iff ν Δ _).mp hW)]
      exact covolume_pos ν _ _
  rw [← Real.log_mul (hpos hsup).ne' (hpos hinf).ne', ← Real.log_mul (hpos hL).ne' (hpos hM).ne']
  exact Real.log_le_log (mul_pos (hpos hsup) (hpos hinf))
    (by rw [mul_comm]; exact latticeCovolume_inf_mul_sup_le hK ν hΔ hL hM)

end MainSubmodularity

end Papers.arxiv_2403_19453
