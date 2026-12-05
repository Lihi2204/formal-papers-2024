module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.SignatureRings
public import PaperLib.Geometry.Convex.Polytope.SimplexVolume
public import PaperLib.Topology.Dimension.GeneralPosition
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate

import PaperLib.Geometry.Convex.Homothetic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.Matrix
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Signed Volume Words, Cone Minors, and Volume of Positive Configurations

Formalization of `vol_d` (`eq:signed vol`, L134), increment/cone-minor telescoping,
`(d!)⁻¹ ⟨S(X), vol_d⟩ = vol(conv(x))` (`L129–139`), `fig:2polytope` (L140–144), Zariski density
(`vol_d ∈ Inv^d_n(G)`), and antipode action (`L559`, `L679–686`) of Felix Lotter and Rosa Preiß,
*Cyclic polytopes through the lens of iterated integrals* (`arXiv:2412.11283v1`,
Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `signedVolAt`, `signedVolWord`, `signedVolAt_three`, `signedVolWord_three`, `signedVolWord_four`:
  antisymmetrized signed volume elements in `ShuffleTensorWords`.
- `plSig_signedVolWord_eq_sum_increments`, `sigPolyHom_signedVolWord_eq_sum_cone_minors`,
  `plSig_signedVolWord_eq_volume_of_isPositive`: exact increment/cone-minor expansion and
  `(d!)⁻¹ ⟨S(X), vol_d⟩ = vol(conv(x))` for positive configurations.
- `isPositive_permPts_finRotate_of_even`, `fig_two_polytope`, `isPositive_momentCurve`,
  `aeval_eq_zero_of_forall_isPositive`, `signedVolWord_mem_invWords_of_stabilizes`,
  `sigPolyHom_signedVolWord_antipode`: cyclic rotation invariance (`fig:2polytope`), Zariski
  density, and antipode sign `(-1)^d`.

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 129–144 (`eq:signed vol`,
`fig:2polytope`), lines 559–564 (antipode on `vol_d`), and lines 679–686 (`vol_3`, `vol_4`).

## Formalization Notes

None for the results proved here; see `README.md#formalization-notes` §7 for the `L559`
general antipode exponent typo.
-/

public section
namespace Papers.arxiv_2412_11283
open scoped BigOperators DirectSum RealInnerProductSpace
open Affine.Simplex (borderedVertexMatrix)
open PathSignature (polygonalSignature)
open TauCeti (ShuffleTensorWords TensorWords)
open Finset (mem_filter mem_univ mem_image mem_insert mem_singleton mem_Ici mem_Ioi mem_Iio
  mem_Ico card_image_of_injective sum_congr)

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Signed volume words `vol_k(a)` and `vol_d` -/
section SignedVolumeWords
open Equiv.Perm (decomposeFin'Symm)

/-- Antisymmetrized signed volume word `∑ σ ∈ S_k, sgn(σ) • a(σ 0)...a(σ (k-1))` (L686). -/
noncomputable def signedVolAt {d k : ℕ} (a : Fin k → Fin d) :
    ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • shuffleWord d (fun i ↦ a (σ i))

/-- Definitional unfolding of `signedVolAt`. -/
theorem signedVolAt_def {d k : ℕ} (a : Fin k → Fin d) : signedVolAt a =
    ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • shuffleWord d (fun i ↦ a (σ i)) := by rfl

/-- Underlying `TensorWords` element of `signedVolAt a`. -/
@[simp] theorem ofShuffle_signedVolAt {d k : ℕ} (a : Fin k → Fin d) : (signedVolAt a).ofShuffle =
    ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • tensorWord d (fun i ↦ a (σ i)) := by
  rw [signedVolAt_def]; change (ShuffleTensorWords.toShuffle ℝ _).symm _ = _; rw [map_sum]
  refine sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, map_zsmul,
    ShuffleTensorWords.toShuffle_symm_apply, ofShuffle_shuffleWord, ← Units.smul_def]

/-- **Signed volume word (`eq:signed vol`, L134)**: `vol_d = ∑ σ ∈ S_d, sgn(σ) σ(0)...σ(d-1)`. -/
noncomputable def signedVolWord (d : ℕ) :
    ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))) :=
  signedVolAt (id : Fin d → Fin d)

/-- Definitional unfolding of `signedVolWord`. -/
theorem signedVolWord_def (d : ℕ) :
    signedVolWord d = ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • shuffleWord d σ := by rfl

/-- Underlying `TensorWords` element of `signedVolWord d`. -/
@[simp] theorem ofShuffle_signedVolWord (d : ℕ) : (signedVolWord d).ofShuffle =
    ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • tensorWord d σ := ofShuffle_signedVolAt id

private lemma sum_perm_fin2 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ τ : Equiv.Perm (Fin 2), f τ = f (decomposeFin'Symm 0 1) + f (decomposeFin'Symm 1 1) := by
  rw [← Equiv.Perm.decomposeFin'.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [Equiv.Perm.decomposeFin'_symm]

private lemma sum_perm_fin3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ τ : Equiv.Perm (Fin 3), f τ =
      f (decomposeFin'Symm 0 (decomposeFin'Symm 0 1)) +
      f (decomposeFin'Symm 0 (decomposeFin'Symm 1 1)) +
      f (decomposeFin'Symm 1 (decomposeFin'Symm 0 1)) +
      f (decomposeFin'Symm 1 (decomposeFin'Symm 1 1)) +
      f (decomposeFin'Symm 2 (decomposeFin'Symm 0 1)) +
      f (decomposeFin'Symm 2 (decomposeFin'Symm 1 1)) := by
  rw [← Equiv.Perm.decomposeFin'.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Equiv.Perm.decomposeFin'_symm]; rw [sum_perm_fin2, sum_perm_fin2, sum_perm_fin2]
  ac_rfl

/-- Explicit 6-term expansion of `signedVolAt ![i, j, k]` (`vol_3(i, j, k)` at L686). -/
theorem signedVolAt_three {d : ℕ} (i j k : Fin d) : signedVolAt ![i, j, k] =
    shuffleWord d ![i, j, k] + shuffleWord d ![j, k, i] + shuffleWord d ![k, i, j] -
      shuffleWord d ![j, i, k] - shuffleWord d ![i, k, j] - shuffleWord d ![k, j, i] := by
  rw [signedVolAt_def, sum_perm_fin3]
  have hf (τ : Equiv.Perm (Fin 3)) : (fun m : Fin 3 ↦ ![i, j, k] (τ m)) =
      ![ ![i, j, k] (τ 0), ![i, j, k] (τ 1), ![i, j, k] (τ 2) ] := by ext m; fin_cases m <;> rfl
  simp only [hf, Equiv.Perm.sign_decomposeFin'Symm, Equiv.Perm.sign_one, Units.smul_def,
    ← Fin.succ_zero_eq_one, ← Fin.succ_one_eq_two, Equiv.Perm.decomposeFin'Symm_zero,
    Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_zero]
  norm_num; abel

/-- Explicit 6-term expansion of `signedVolWord 3` (L588). -/
theorem signedVolWord_three : signedVolWord 3 =
    shuffleWord 3 ![0, 1, 2] + shuffleWord 3 ![1, 2, 0] + shuffleWord 3 ![2, 0, 1] -
      shuffleWord 3 ![1, 0, 2] - shuffleWord 3 ![0, 2, 1] - shuffleWord 3 ![2, 1, 0] := by
  simpa [signedVolWord, show (![0, 1, 2] : Fin 3 → Fin 3) = id from by
    ext m; fin_cases m <;> rfl] using signedVolAt_three (0 : Fin 3) 1 2

/-- Explicit 24-term expansion of `signedVolWord 4` (L680–684). -/
theorem signedVolWord_four : signedVolWord 4 =
    shuffleWord 4 ![0, 1, 2, 3] - shuffleWord 4 ![0, 1, 3, 2] - shuffleWord 4 ![0, 2, 1, 3] +
    shuffleWord 4 ![0, 2, 3, 1] + shuffleWord 4 ![0, 3, 1, 2] - shuffleWord 4 ![0, 3, 2, 1] -
    shuffleWord 4 ![1, 0, 2, 3] + shuffleWord 4 ![1, 0, 3, 2] + shuffleWord 4 ![1, 2, 0, 3] -
    shuffleWord 4 ![1, 2, 3, 0] - shuffleWord 4 ![1, 3, 0, 2] + shuffleWord 4 ![1, 3, 2, 0] +
    shuffleWord 4 ![2, 0, 1, 3] - shuffleWord 4 ![2, 0, 3, 1] - shuffleWord 4 ![2, 1, 0, 3] +
    shuffleWord 4 ![2, 1, 3, 0] + shuffleWord 4 ![2, 3, 0, 1] - shuffleWord 4 ![2, 3, 1, 0] -
    shuffleWord 4 ![3, 0, 1, 2] + shuffleWord 4 ![3, 0, 2, 1] + shuffleWord 4 ![3, 1, 0, 2] -
    shuffleWord 4 ![3, 1, 2, 0] - shuffleWord 4 ![3, 2, 0, 1] + shuffleWord 4 ![3, 2, 1, 0] := by
  rw [signedVolWord_def, ← Equiv.Perm.decomposeFin'.symm.sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_four]; simp only [Equiv.Perm.decomposeFin'_symm]; iterate 3 rw [sum_perm_fin3]
  rw [sum_perm_fin3]
  have hf (τ : Equiv.Perm (Fin 4)) : (τ : Fin 4 → Fin 4) =
    ![τ 0, τ 1, τ 2, τ 3] := by ext m; fin_cases m <;> rfl
  simp only [hf, Equiv.Perm.sign_decomposeFin'Symm, Units.smul_def, ← Fin.succ_zero_eq_one,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl, ← Fin.succ_one_eq_two, Fin.succAbove,
    Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ, Fin.lt_def,
    Fin.val_castSucc, Fin.val_succ, Fin.val_zero]; norm_num; abel

end SignedVolumeWords

/-! ### 2. Increment determinant expansion of `plSig _ x (signedVolWord d).ofShuffle` -/
section IncrementExpansion

private abbrev PolyCut (m d : ℕ) :=
  { c : Fin (m + 1) → Fin (d + 1) // Monotone c ∧ c 0 = 0 ∧ c (Fin.last m) = Fin.last d }

private lemma sum_perm_swap_eq_zero {d : ℕ} (r₀ r₁ : Fin d) (hne : r₀ ≠ r₁)
    (g : Equiv.Perm (Fin d) → ℝ) (hg : ∀ σ, g (σ * Equiv.swap r₀ r₁) = g σ) :
    ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * g σ = 0 := by
  suffices h : (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * g σ) = -∑ σ, _ * g σ by linarith
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap r₀ r₁))]
  simp [Equiv.Perm.sign_swap hne, hg, Finset.sum_neg_distrib]

private lemma orderEmbOfFin_mem_iff {α : Type*} [LinearOrder α] (s : Finset α) {d : ℕ}
    (h : s.card = d) (y : α) : y ∈ s ↔ ∃ r : Fin d, s.orderEmbOfFin h r = y := by
  rw [← Finset.mem_coe, ← s.range_orderEmbOfFin h, Set.mem_range]

private def cutOfEmb {m d : ℕ} (f : Fin d ↪o Fin m) : PolyCut m d :=
  ⟨fun j ↦ ⟨(Finset.univ.filter fun t : Fin d ↦ (f t).1 < j.1).card, Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans (by simp))⟩,
    fun _ _ h ↦ Fin.le_def.mpr (Finset.card_le_card fun _ ht ↦
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.trans_le h⟩),
    Fin.ext (by simp), Fin.ext (by simp)⟩

private lemma cutOfEmb_step_lt {m d : ℕ} (f : Fin d ↪o Fin m) (i : Fin m) :
    ((cutOfEmb f).1 i.succ).1 - ((cutOfEmb f).1 i.castSucc).1 =
      if i ∈ Finset.univ.image f then 1 else 0 := by
  have heq : (Finset.univ.filter fun t : Fin d ↦ (f t).1 < i.1 + 1) = (Finset.univ.filter
      fun t : Fin d ↦ (f t).1 < i.1) ∪ Finset.univ.filter fun t : Fin d ↦ f t = i := by
    ext t; simp only [Finset.mem_union, mem_filter, mem_univ, true_and, Fin.ext_iff]; omega
  dsimp [cutOfEmb]; rw [heq, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
    fun _ _ h1 h2 ↦ (h2 ▸ h1).ne rfl), Nat.add_sub_cancel_left]; split_ifs with hi
  · obtain ⟨t₀, -, rfl⟩ := mem_image.mp hi; rw [show Finset.univ.filter (fun t ↦ f t = f t₀)
      = {t₀} by ext t; simp [f.injective.eq_iff], Finset.card_singleton]
  · rw [Finset.filter_eq_empty_iff.mpr fun t _ h ↦ hi (mem_image.mpr ⟨t, by simp, h⟩),
      Finset.card_empty]

private lemma polygonalSignature_signedVolWord (d m : ℕ) (x : Fin (m + 1) → Pt d) :
    polygonalSignature x (signedVolWord d).ofShuffle = ∑ f : Fin d ↪o Fin m,
      (Matrix.of fun i j : Fin d ↦ (x (f j).succ - x (f j).castSucc) i).det := by
  rw [ofShuffle_signedVolWord, map_sum]; simp only [Units.smul_def, map_zsmul, zsmul_eq_mul,
    tensorWord_def, PathSignature.pathSignature_polygonalPath_apply_eq_sum, coordDual_apply,
    Finset.mul_sum]; rw [Finset.sum_comm]
  let step1 : PolyCut m d → Prop := fun c ↦ ∀ i : Fin m, (c.1 i.succ).1 - (c.1 i.castSucc).1 ≤ 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (PolyCut m d)) step1,
    Finset.sum_eq_zero (s := Finset.univ.filter fun c : PolyCut m d ↦ ¬step1 c) fun c hc ↦ by
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, 1 < (c.1 i.succ).1 - (c.1 i.castSucc).1 := by
        simpa only [mem_filter, mem_univ, true_and, step1, not_forall, not_le] using hc
      have hle : (c.1 i₀.succ).1 ≤ d := Fin.le_def.mp (c.2.2.2 ▸ c.2.1 (Fin.le_last i₀.succ))
      let r₀ : Fin d := ⟨(c.1 i₀.castSucc).1, by omega⟩
      let r₁ : Fin d := ⟨(c.1 i₀.castSucc).1 + 1, by omega⟩
      refine sum_perm_swap_eq_zero r₀ r₁ (Fin.ne_of_val_ne (by dsimp [r₀, r₁]; omega)) _ fun σ ↦
        Finset.prod_congr rfl fun i _ ↦ congrArg _ ?_
      rcases eq_or_ne i i₀ with rfl | hi
      · let s0 : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1) := ⟨0, by omega⟩
        let s1 : Fin ((c.1 i.succ).1 - (c.1 i.castSucc).1) := ⟨1, by omega⟩
        refine (Fintype.prod_equiv (Equiv.swap s0 s1) _ _ fun r ↦ congrArg
          (x i.succ - x i.castSucc) (congrArg σ (Fin.ext ?_))).symm
        rcases eq_or_ne r s0 with rfl | hr0
        · rw [Equiv.swap_apply_left, show (⟨(c.1 i.castSucc).1 + s1.1, _⟩ : Fin d) = r₁ from rfl,
            Equiv.swap_apply_right]; rfl
        rcases eq_or_ne r s1 with rfl | hr1
        · rw [Equiv.swap_apply_right, show (⟨(c.1 i.castSucc).1 + s0.1, _⟩ : Fin d) = r₀ from rfl,
            Equiv.swap_apply_left]
        rw [Equiv.swap_apply_of_ne_of_ne hr0 hr1, Equiv.swap_apply_of_ne_of_ne
          (Fin.ne_of_val_ne fun _ ↦ hr0 (Fin.ext (by dsimp [r₀, s0] at *; omega)))
          (Fin.ne_of_val_ne fun _ ↦ hr1 (Fin.ext (by dsimp [r₁, s1] at *; omega)))]
      · have hle_i := Fin.le_def.mp (c.2.1 (Fin.castSucc_le_succ i))
        have hsep : (c.1 i.succ).1 ≤ r₀.1 ∨ r₁.1 < (c.1 i.castSucc).1 := (lt_or_gt_of_ne hi).imp
          (fun h ↦ Fin.le_def.mp (c.2.1 (Fin.le_def.mpr (by have : i.1 < i₀.1 := h; simp; omega) :
            i.succ ≤ i₀.castSucc))) (fun h ↦ by have := Fin.le_def.mp (c.2.1 (Fin.le_def.mpr
            (by have : i₀.1 < i.1 := h; simp; omega) : i₀.succ ≤ i.castSucc)); dsimp [r₁]; omega)
        exact Finset.prod_congr rfl fun r _ ↦ congrArg (x i.succ - x i.castSucc) <| congrArg σ <|
          Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by have := r.isLt; dsimp [r₀, r₁] at *; omega))
            (Fin.ne_of_val_ne (by have := r.isLt; dsimp [r₀, r₁] at *; omega)), add_zero]
  symm; refine Finset.sum_bij (fun f _ ↦ cutOfEmb f) (fun f _ ↦ mem_filter.mpr
      ⟨mem_univ _, fun i ↦ by rw [cutOfEmb_step_lt]; split_ifs <;> decide⟩)
    (fun f₁ _ f₂ _ heq ↦ ?_) (fun c hc ↦ ?_) (fun f _ ↦ ?_)
  · have himg : Finset.univ.image f₁ = Finset.univ.image f₂ := by
      ext i; have h1 := cutOfEmb_step_lt f₁ i; have h2 := cutOfEmb_step_lt f₂ i
      rw [show (cutOfEmb f₁).1 = (cutOfEmb f₂).1 from congrArg Subtype.val heq] at h1
      rw [h1] at h2; split_ifs at h2 <;> simp_all
    have hc : (Finset.univ.image f₁).card = d := by
      rw [card_image_of_injective _ f₁.injective, Finset.card_univ, Fintype.card_fin]
    exact (Finset.orderEmbOfFin_unique' hc fun i ↦ mem_image.mpr ⟨i, mem_univ i, rfl⟩).trans
      (Finset.orderEmbOfFin_unique' hc fun i ↦ himg ▸ mem_image.mpr ⟨i, mem_univ i, rfl⟩).symm
  · have hstep := (mem_filter.mp hc).2
    let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (c.1 i.castSucc).1 < (c.1 i.succ).1
    have hcard (j : Fin (m + 1)) : (c.1 j).1 = (S.filter fun i : Fin m ↦ i.1 < j.1).card := by
      induction j using Fin.induction with
      | zero => simpa using congrArg Fin.val c.2.2.1
      | succ k ih =>
        have hle := Fin.le_def.mp (c.2.1 k.castSucc_le_succ); have hlt1 := hstep k
        by_cases hk : k ∈ S
        · rw [show S.filter (fun i : Fin m ↦ i.1 < k.succ.1) =
              insert k (S.filter fun i : Fin m ↦ i.1 < k.castSucc.1) from by
            ext i; simp only [mem_insert, mem_filter, Fin.val_succ, Fin.val_castSucc]
            exact ⟨fun ⟨hi, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp h).elim (fun h ↦ Or.inr ⟨hi, h⟩)
              (fun h ↦ Or.inl (Fin.ext h)), fun h ↦ h.elim (fun h ↦ by
                subst h; exact ⟨hk, Nat.lt_succ_self _⟩) fun ⟨hi, h⟩ ↦ ⟨hi, Nat.lt_succ_of_lt h⟩⟩,
            Finset.card_insert_of_notMem (by simp), ← ih]; have := (mem_filter.mp hk).2; omega
        · rw [show S.filter (fun i : Fin m ↦ i.1 < k.succ.1) =
              S.filter fun i : Fin m ↦ i.1 < k.castSucc.1 from by
            ext i; simp only [mem_filter, Fin.val_succ, Fin.val_castSucc]
            exact and_congr_right fun hi ↦ ⟨fun h ↦ lt_of_le_of_ne (Nat.lt_succ_iff.mp h)
              fun h' ↦ hk (Fin.ext h' ▸ hi), Nat.lt_succ_of_lt⟩, ← ih]
          simp only [S, mem_filter, mem_univ, true_and] at hk; omega
    have hSc : S.card = d := by
      have hm := hcard (Fin.last m); rw [c.2.2.2, Fin.val_last, Fin.val_last,
        Finset.filter_true_of_mem fun (i : Fin m) _ ↦ i.isLt] at hm; exact hm.symm
    refine ⟨S.orderEmbOfFin hSc, mem_univ _, Subtype.ext (funext fun j ↦ Fin.ext ?_)⟩
    have himg : (Finset.univ.filter fun t : Fin d ↦ (S.orderEmbOfFin hSc t).1 < j.1).image
        (S.orderEmbOfFin hSc) = S.filter fun i : Fin m ↦ i.1 < j.1 := by
      ext i; simp only [mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨t, ht, he⟩ ↦ ⟨he ▸ S.orderEmbOfFin_mem hSc t, he ▸ ht⟩,
        fun ⟨hiS, hij⟩ ↦ let ⟨t, ht⟩ := (orderEmbOfFin_mem_iff S hSc i).mp hiS; ⟨t, ht ▸ hij, ht⟩⟩
    simpa [cutOfEmb, ← himg, card_image_of_injective _ (S.orderEmbOfFin hSc).injective]
      using (hcard j).symm
  · rw [Matrix.det_apply]; refine sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]; congr 1; symm
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Finset.univ.image f),
      Finset.prod_eq_one (s := Finset.univ.filter (· ∉ Finset.univ.image f)) fun i hi ↦ by
        have h0 := cutOfEmb_step_lt f i; rw [ite_eq_right (mem_filter.mp hi).2] at h0; simp [h0],
      mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_image fun a _ b _ h ↦ f.injective h]
    refine Finset.prod_congr rfl fun t _ ↦ ?_; have h1 := cutOfEmb_step_lt f (f t)
    rw [ite_eq_left (mem_image.mpr ⟨t, mem_univ t, rfl⟩)] at h1
    have hval : ((cutOfEmb f).1 (f t).castSucc).1 = t.1 := by
      have heq : (Finset.univ.filter fun s : Fin d ↦ (f s).1 < (f t).1) = Finset.Iio t := by
        ext s; simp only [mem_filter, mem_univ, true_and, mem_Iio]; exact f.lt_iff_lt
      dsimp [cutOfEmb]; rw [heq, Fin.card_Iio]
    have hfac : ((Nat.factorial (((cutOfEmb f).1 (f t).succ).1 -
        ((cutOfEmb f).1 (f t).castSucc).1) : ℝ)⁻¹) = 1 := by rw [h1]; norm_num
    rw [hfac, one_mul, Finset.prod_eq_single ⟨0, by omega⟩
      (fun z _ hz ↦ absurd (Fin.ext (by have := z.isLt; omega)) hz) (fun h ↦ absurd (mem_univ _) h)]
    change (x (f t).succ - x (f t).castSucc) (σ ⟨((cutOfEmb f).1 (f t).castSucc).1 + 0, _⟩) = _
    rw [show (⟨((cutOfEmb f).1 (f t).castSucc).1 + 0, _⟩ : Fin d) = t from Fin.ext (by simp [hval])]
    rfl

/-- **Increment determinant expansion of signed volume**: for all `d : ℕ` and `1 ≤ n`,
`plSig hn x (signedVolWord d).ofShuffle` equals the sum of `d × d` increment determinants. -/
theorem plSig_signedVolWord_eq_sum_increments (d : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    plSig hn x (signedVolWord d).ofShuffle = ∑ f : Fin d ↪o Fin (n - 1),
      (Matrix.of fun i j : Fin d ↦ (x ⟨(f j).1 + 1, by omega⟩ - x ⟨(f j).1, by omega⟩) i).det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [plSig_def]
  have hcast : ∀ (k : ℕ) (hk : k + 1 = m + 1), polygonalSignature
      (fun j : Fin (k + 1) ↦ x (j.cast hk)) (signedVolWord d).ofShuffle = ∑ f : Fin d ↪o Fin k,
      (Matrix.of fun i j : Fin d ↦ (x ⟨(f j).1 + 1, by omega⟩ - x ⟨(f j).1, by omega⟩) i).det := by
    rintro k hk; cases Nat.succ.inj hk; rw [polygonalSignature_signedVolWord]; rfl
  exact hcast (m + 1 - 1) (Nat.sub_add_cancel hn)

end IncrementExpansion

/-! ### 3. Cone-minor telescoping identity `plSig _ x vol_d = ∑ I, det(1 :: x₀, x_I)` -/
section ConeMinors

/-- Index sets `I ⊆ Fin n` of size `d` avoiding `0` satisfying Gale's evenness (`L322–328`). -/
noncomputable def galeZeroFacets (d n : ℕ) : Finset (Finset (Fin n)) := by
  classical exact Finset.univ.filter fun I : Finset (Fin n) ↦
    I.card = d ∧ (∀ hn : 0 < n, ⟨0, hn⟩ ∉ I) ∧ ∀ j ∉ I, Even (I.filter (j < ·)).card ↔ Even d

/-- Membership characterization for `galeZeroFacets`. -/
@[simp] theorem mem_galeZeroFacets_iff {d n : ℕ} {I : Finset (Fin n)} : I ∈ galeZeroFacets d n ↔
    I.card = d ∧ (∀ hn : 0 < n, ⟨0, hn⟩ ∉ I) ∧
      ∀ j ∉ I, Even (I.filter (j < ·)).card ↔ Even d := by
  rw [galeZeroFacets, mem_filter, and_iff_right (mem_univ I)]

private abbrev gEmb {d n : ℕ} (I : galeZeroFacets d n) : Fin d ↪o Fin n :=
  I.1.orderEmbOfFin (mem_galeZeroFacets_iff.mp I.2).1

private lemma image_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) {d : ℕ}
    (h : s.card = d) : Finset.univ.image (s.orderEmbOfFin h) = s := by
  ext y; simp only [mem_image, mem_univ, true_and]; exact (orderEmbOfFin_mem_iff s h y).symm

private lemma galeZeroFacets_sorted_prop {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    {I : Finset (Fin n)} (hImem : I ∈ galeZeroFacets d n)
    (hI : I.card = d := (mem_galeZeroFacets_iff.mp hImem).1) : let b := I.orderEmbOfFin hI
    0 < (b ⟨0, hd⟩).1 ∧
    (∀ s : ℕ, ∀ hs : 2 * s + 1 < d, (b ⟨2 * s + 1, hs⟩).1 = (b ⟨2 * s, by omega⟩).1 + 1) ∧
    (Odd d → (b ⟨d - 1, by omega⟩).1 = n - 1) := by
  intro b; obtain ⟨-, h0, hpar⟩ := mem_galeZeroFacets_iff.mp hImem
  refine ⟨Nat.pos_of_ne_zero fun hz ↦ h0 (by omega) ((orderEmbOfFin_mem_iff I hI ⟨0, by omega⟩).mpr
    ⟨⟨0, hd⟩, Fin.ext hz⟩), fun s hs ↦ by_contra fun hne ↦ ?_, fun hodd ↦ by_contra fun hne ↦ ?_⟩
  · have hlt : (b ⟨2 * s, by omega⟩).1 + 1 < (b ⟨2 * s + 1, hs⟩).1 := lt_of_le_of_ne
      (Nat.succ_le_of_lt (b.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega)))) (Ne.symm hne)
    let j : Fin n := ⟨(b ⟨2 * s, by omega⟩).1 + 1, by have := (b ⟨2 * s + 1, hs⟩).isLt; omega⟩
    have hj : j ∉ I := fun hjI ↦ by
      obtain ⟨r, hr⟩ := (orderEmbOfFin_mem_iff I hI j).mp hjI
      have h1 := b.lt_iff_lt.mp (hr.symm ▸ (Fin.lt_def.mpr (Nat.lt_succ_self _) :
        b ⟨2 * s, by omega⟩ < j))
      have h2 := b.lt_iff_lt.mp (hr.symm ▸ (Fin.lt_def.mpr hlt : j < b ⟨2 * s + 1, hs⟩))
      simp only [Fin.lt_def] at h1 h2; omega
    have hfilt : I.filter (j < ·) = (Finset.Ici (⟨2 * s + 1, hs⟩ : Fin d)).image b := by
      ext y; simp only [mem_filter, mem_image, mem_Ici]; refine ⟨?_, ?_⟩
      · rintro ⟨hyI, hjy⟩; obtain ⟨r, rfl⟩ := (orderEmbOfFin_mem_iff I hI y).mp hyI
        refine ⟨r, by_contra fun hlt' ↦ absurd (hjy.trans_le (b.monotone (Fin.le_def.mpr
          (by simp only [Fin.le_def] at hlt' ⊢; omega) : r ≤ ⟨2 * s, by omega⟩)))
          (not_lt.mpr (Fin.le_def.mpr (by simp [j]))), rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨I.orderEmbOfFin_mem hI r, lt_of_lt_of_le (Fin.lt_def.mpr hlt) (b.monotone hr)⟩
    have hbad := hpar j hj; rw [hfilt, card_image_of_injective _ b.injective, Fin.card_Ici,
      Fin.val_mk, Nat.even_sub (Nat.le_of_lt hs)] at hbad
    have : ¬ Even (2 * s + 1) := Nat.not_even_iff_odd.mpr ⟨s, rfl⟩; tauto
  · let j : Fin n := ⟨n - 1, by omega⟩
    have hlt (r : Fin d) : b r < j := lt_of_le_of_lt (b.monotone (Fin.le_def.mpr
      (by have := r.isLt; dsimp; omega) : r ≤ ⟨d - 1, by omega⟩))
      (Fin.lt_def.mpr (by have := (b ⟨d - 1, by omega⟩).isLt; dsimp [j]; omega))
    have hj : j ∉ I := fun hjI ↦ let ⟨r, hr⟩ := (orderEmbOfFin_mem_iff I hI j).mp hjI; (hlt r).ne hr
    have h0' : I.filter (j < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun y hyI ↦
      let ⟨r, hr⟩ := (orderEmbOfFin_mem_iff I hI y).mp hyI; hr ▸ not_lt.mpr (hlt r).le
    exact (Nat.not_even_iff_odd.mpr hodd) ((hpar j hj).mp (by simp [h0']))

private def mkGaleZeroVal {d n : ℕ} (f : Fin d ↪o Fin (n - 1)) (c : Fin d) : ℕ :=
  if Even c.1 then if hc1 : c.1 + 1 < d then (f ⟨c.1 + 1, hc1⟩).1 else n - 1 else (f c).1 + 1

private lemma mkGaleZeroVal_strictMono {d n : ℕ} (f : Fin d ↪o Fin (n - 1)) :
    StrictMono (mkGaleZeroVal f) := fun a b hab ↦ by
  have hf {u v : Fin d} (h : u < v) : (f u).1 < (f v).1 := f.lt_iff_lt.mpr h
  dsimp only [mkGaleZeroVal]; by_cases ha : Even a.1 <;> by_cases hb : Even b.1 <;>
    simp only [ha, hb, ↓reduceIte]
  · by_cases ha1 : a.1 + 1 < d <;> by_cases hb1 : b.1 + 1 < d <;> simp only [ha1, hb1, ↓reduceDIte]
    · exact hf (Fin.lt_def.mpr (by dsimp; omega))
    · exact (f ⟨a.1 + 1, ha1⟩).isLt
    · exfalso; have := b.isLt; omega
    · exfalso; obtain ⟨_, _⟩ := ha; obtain ⟨_, _⟩ := hb; have := b.isLt; omega
  · by_cases ha1 : a.1 + 1 < d <;> simp only [ha1, ↓reduceDIte]
    · rcases eq_or_lt_of_le (show a.1 + 1 ≤ b.1 from hab) with h | h
      · rw [show b = ⟨a.1 + 1, ha1⟩ from Fin.ext (by dsimp; exact h.symm)]; omega
      · exact Nat.lt_succ_of_lt (hf (Fin.lt_def.mpr (by dsimp; omega)))
    · exfalso; have := b.isLt; omega
  · by_cases hb1 : b.1 + 1 < d <;> simp only [hb1, ↓reduceDIte]
    · have := hf hab; have := hf (show b < ⟨b.1 + 1, hb1⟩ from Fin.lt_def.mpr (by dsimp; omega))
      omega
    · have := hf hab; have := (f b).isLt; omega
  · exact Nat.succ_lt_succ (hf hab)

private def mkGaleZeroEmb (d n : ℕ) (hn : d + 1 ≤ n) (f : Fin d ↪o Fin (n - 1)) :
    Fin d ↪o Fin n := OrderEmbedding.ofStrictMono (fun c ↦ ⟨mkGaleZeroVal f c, by
  dsimp only [mkGaleZeroVal]; split_ifs with hc hc1
  · exact Nat.lt_of_lt_pred (f ⟨c.1 + 1, hc1⟩).isLt
  · omega
  · exact Nat.succ_lt_of_lt_pred (f c).isLt⟩) (fun _ _ h ↦ mkGaleZeroVal_strictMono f h)

private lemma mkGaleZeroFacet_mem (d n : ℕ) (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (f : Fin d ↪o Fin (n - 1)) :
    Finset.univ.image (mkGaleZeroEmb d n hn f) ∈ galeZeroFacets d n := by
  classical
  let g := mkGaleZeroEmb d n hn f
  refine mem_galeZeroFacets_iff.mpr ⟨card_image_of_injective _ g.injective |>.trans
    (Fintype.card_fin d), fun _ h0 ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨c, -, hc0⟩ := mem_image.mp h0
    have hpos : 0 < mkGaleZeroVal f c := by
      dsimp only [mkGaleZeroVal]; split_ifs with hc hc1
      · have := f.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega) : ⟨0, hd⟩ < ⟨c.1 + 1, hc1⟩)
        omega
      all_goals omega
    exact absurd (congrArg Fin.val hc0) hpos.ne'
  · let S : Finset (Fin d) := Finset.univ.filter fun c : Fin d ↦ j < g c
    have hfilt : (Finset.univ.image g).filter (j < ·) = S.image g := by
      ext y; simp only [S, mem_filter, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨⟨c, hc⟩, hjy⟩ ↦ ⟨c, hc ▸ hjy, hc⟩, fun ⟨c, hc, hcy⟩ ↦ ⟨⟨c, hcy⟩, hcy ▸ hc⟩⟩
    rw [hfilt, card_image_of_injective _ g.injective]; by_cases hS : S.Nonempty
    · let c₀ := S.min' hS; have hc₀_mem : c₀ ∈ S := S.min'_mem hS
      have hc₀_even : Even c₀.1 := by_contra fun hodd ↦ by
        have h1 : 1 ≤ c₀.1 := Nat.pos_of_ne_zero fun hz ↦ hodd (hz ▸ Even.zero)
        let c₁ : Fin d := ⟨c₀.1 - 1, by omega⟩
        have hj_gt : g c₁ < j := lt_of_le_of_ne (not_lt.mp fun hlt ↦
          (S.min'_le c₁ (mem_filter.mpr ⟨mem_univ _, hlt⟩)).not_gt
            (Fin.lt_def.mpr (by dsimp [c₁]; omega)))
          fun heq ↦ hj (mem_image.mpr ⟨c₁, mem_univ _, heq⟩)
        obtain ⟨k, _⟩ := Nat.not_even_iff_odd.mp hodd
        have hg1 : (g c₁).1 = (f c₀).1 := by
          change mkGaleZeroVal f c₁ = _; rw [mkGaleZeroVal, ite_eq_left ⟨k, by dsimp [c₁]; omega⟩,
            dite_eq_left (by dsimp [c₁]; omega)]
          exact congrArg (fun k ↦ (f k).1) (Fin.ext (by dsimp [c₁]; omega))
        have hg0 : (g c₀).1 = (f c₀).1 + 1 := by
          change mkGaleZeroVal f c₀ = _; rw [mkGaleZeroVal, ite_eq_right hodd]
        have := (hj_gt : (g c₁).1 < j.1); have := ((mem_filter.mp hc₀_mem).2 : j.1 < (g c₀).1)
        omega
      have hS_eq : S = Finset.Ici c₀ := by
        ext c; simp only [S, mem_filter, mem_univ, true_and, mem_Ici]
        exact ⟨S.min'_le c ∘ fun hc ↦ mem_filter.mpr ⟨mem_univ _, hc⟩,
          fun hc ↦ lt_of_lt_of_le (mem_filter.mp hc₀_mem).2 (g.monotone hc)⟩
      rw [hS_eq, Fin.card_Ici, Nat.even_sub c₀.isLt.le]; exact iff_true_right hc₀_even
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      refine ⟨fun _ ↦ by_contra fun hodd ↦ ?_, fun _ ↦ Even.zero⟩
      obtain ⟨m, _⟩ := Nat.not_even_iff_odd.mp hodd; let cl : Fin d := ⟨d - 1, by omega⟩
      have hgl : g cl = ⟨n - 1, by omega⟩ := Fin.ext (by
        change mkGaleZeroVal f cl = _; rw [mkGaleZeroVal, ite_eq_left ⟨m, by dsimp [cl]; omega⟩,
          dite_eq_right (by dsimp [cl]; omega)])
      exact hS ⟨cl, mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne
        (by rw [hgl]; exact Fin.le_def.mpr (by have := j.isLt; dsimp; omega))
        fun heq ↦ hj (mem_image.mpr ⟨cl, mem_univ _, heq.symm⟩)⟩⟩

private lemma sub_eq_sum_Ico_inc {d n : ℕ} (x : Fin n → Pt d) {a b : ℕ} (hab : a ≤ b) (hb : b < n)
    (i : Fin d) : (x ⟨b, hb⟩ - x ⟨a, by omega⟩) i = ∑ p ∈ Finset.Ico a b,
      (if hp : p < n - 1 then (x ⟨p + 1, by omega⟩ - x ⟨p, by omega⟩) i else 0) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ← ih (by omega), dite_eq_left (by omega)]
    simp only [PiLp.sub_apply]; ring

private def galeLo {d n : ℕ} (I : galeZeroFacets d n) (c : Fin d) : ℕ :=
  if c.1 = 0 then 0 else (gEmb I ⟨c.1 - 1, by omega⟩).1

private def galeIco {d n : ℕ} (I : galeZeroFacets d n) (c : Fin d) : Finset ℕ :=
  Finset.Ico (galeLo I c) (gEmb I c).1

private lemma cone_minor_eq_sum_det {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (x : Fin n → Pt d) (I : galeZeroFacets d n) :
    (borderedVertexMatrix (Fin.cons (x ⟨0, by omega⟩) (x ∘ gEmb I))).det =
      ∑ r ∈ Fintype.piFinset (galeIco I), (Matrix.of fun i c : Fin d ↦
        (if hp : r c < n - 1 then x ⟨r c + 1, by omega⟩ - x ⟨r c, by omega⟩ else 0) i).det := by
  let incVec (p : ℕ) : Pt d := if hp : p < n - 1 then x ⟨p + 1, by omega⟩ - x ⟨p, by omega⟩ else 0
  let D : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun r c ↦ if r = c then 1 else if r.1 + 1 = c.1 then -1 else 0
  have hD_det : D.det = 1 := by
    rw [Matrix.BlockTriangular.det_eq_prod_diag (fun r c hrc ↦ by
      dsimp only [id] at hrc; dsimp [D]
      rw [ite_eq_right hrc.ne', ite_eq_right (by simp only [Fin.lt_def] at hrc; omega)])
      Function.injective_id]
    exact Finset.prod_eq_one fun i _ ↦ by simp [D]
  let b := gEmb I
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ (x (b j) - x ⟨0, by omega⟩) i
  rw [Affine.Simplex.det_borderedVertexMatrix_eq_det_sub]
  have hA : (Matrix.of fun i j : Fin d ↦ (Fin.cons (α := fun _ ↦ Pt d) (x ⟨0, by omega⟩) (x ∘ b)
      j.succ - Fin.cons (α := fun _ ↦ Pt d) (x ⟨0, by omega⟩) (x ∘ b) 0) i).det = (A * D).det := by
    rw [Matrix.det_mul, hD_det, mul_one]; exact congrArg Matrix.det (Matrix.ext fun _ _ ↦ rfl)
  have hAD (i c : Fin d) : (A * D) i c = ∑ p ∈ galeIco I c, incVec p i := by
    have hrow (r : Fin d) :
        D r c = (if r = c then 1 else 0) - (if r.1 + 1 = c.1 then 1 else 0) := by
      dsimp [D]; split_ifs with h1 h2; · exact absurd (congrArg Fin.val h1) (by omega)
      all_goals ring
    have hdiff : (A * D) i c = (x ⟨(b c).1, (b c).isLt⟩ -
        x ⟨galeLo I c, by dsimp [galeLo]; split_ifs <;> [omega; exact (b _).isLt]⟩) i := by
      simp only [Matrix.mul_apply, hrow, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      by_cases hc0 : c.1 = 0
      · rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega), sub_zero]
        simp [A, galeLo, hc0, b]
      · rw [Finset.sum_eq_single ⟨c.1 - 1, by omega⟩ (fun r _ hr ↦ ite_eq_right fun h ↦
            hr (Fin.ext (by dsimp; omega))) (fun h ↦ absurd (mem_univ _) h),
          ite_eq_left (by dsimp; omega)]
        simp only [A, Matrix.of_apply, galeLo, ite_eq_right hc0, PiLp.sub_apply, b, Fin.eta]; ring
    have hle : galeLo I c ≤ (b c).1 := by
      dsimp [galeLo]; split_ifs; · exact Nat.zero_le _
      · exact Fin.le_def.mp (b.monotone (Fin.le_def.mpr (by dsimp; omega)))
    rw [hdiff, sub_eq_sum_Ico_inc x hle (b c).isLt i]
    exact sum_congr rfl fun p _ ↦ by dsimp [incVec]; split_ifs <;> simp
  rw [hA, ← Matrix.det_transpose, show (A * D).transpose =
      fun c ↦ ∑ p ∈ galeIco I c, fun i ↦ incVec p i from
        funext fun c ↦ funext fun i ↦ by simp [hAD]]
  change (Matrix.detRowAlternating.toMultilinearMap
      fun c ↦ ∑ p ∈ galeIco I c, fun i ↦ incVec p i) = _
  rw [MultilinearMap.map_sum_finset]; refine sum_congr rfl fun r _ ↦ ?_
  rw [← Matrix.det_transpose (Matrix.of fun i c : Fin d ↦ (incVec (r c)) i)]; rfl

private def galeIncEmb {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n) (I : galeZeroFacets d n)
    (r : Fin d → ℕ) (hr : r ∈ Fintype.piFinset (galeIco I)) : Fin d ↪o Fin (n - 1) :=
  OrderEmbedding.ofStrictMono (fun c ↦ ⟨r c, by
    have hmem := (mem_Ico.mp (Fintype.mem_piFinset.mp hr c)).2
    rcases Nat.even_or_odd d with _ | hodd
    · have := (gEmb I c).isLt; omega
    · have hle := Fin.le_def.mp ((gEmb I).monotone
        (show c ≤ ⟨d - 1, by omega⟩ from Fin.le_def.mpr (by have := c.isLt; dsimp; omega)))
      rw [(galeZeroFacets_sorted_prop hd hn I.2).2.2 hodd] at hle; omega⟩) (fun a b hab ↦ by
    have ha := mem_Ico.mp (Fintype.mem_piFinset.mp hr a)
    have hb := mem_Ico.mp (Fintype.mem_piFinset.mp hr b); have hab' : a.1 < b.1 := hab
    have hb1 : (gEmb I a).1 ≤ galeLo I b := by
      dsimp [galeLo]; split_ifs with hb0; · omega
      · exact Fin.le_def.mp ((gEmb I).monotone
          (show a ≤ ⟨b.1 - 1, by omega⟩ from Fin.le_def.mpr (by dsimp; omega)))
    exact Fin.lt_def.mpr (by dsimp; omega))

private lemma galeIco_emb_eq {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (I : galeZeroFacets d n) (r : Fin d → ℕ) (hr : r ∈ Fintype.piFinset (galeIco I))
    (f : Fin d ↪o Fin (n - 1)) (hrf : ∀ c, r c = (f c).1) : gEmb I = mkGaleZeroEmb d n hn f := by
  let b := gEmb I; have hb_eq : ∀ u v : Fin d, u.1 = v.1 → (b u).1 = (b v).1 :=
    fun u v h ↦ congrArg (fun j ↦ (b j).1) (Fin.ext h)
  change b = mkGaleZeroEmb d n hn f; ext c; have hsp := galeZeroFacets_sorted_prop hd hn I.2
  change (b c).1 = mkGaleZeroVal f c; rw [mkGaleZeroVal]; split_ifs with hc hc1
  · obtain ⟨k, _⟩ := hc; have hrc := mem_Ico.mp (Fintype.mem_piFinset.mp hr ⟨c.1 + 1, hc1⟩)
    have hlo : galeLo I ⟨c.1 + 1, hc1⟩ = (b c).1 := by dsimp [galeLo]
    have h1 : (b ⟨c.1 + 1, hc1⟩).1 = (b c).1 + 1 := by
      rw [hb_eq ⟨c.1 + 1, hc1⟩ ⟨2 * k + 1, by omega⟩ (by dsimp; omega),
        hb_eq c ⟨2 * k, by omega⟩ (by dsimp; omega)]; exact hsp.2.1 k (by omega)
    rw [← hrf ⟨c.1 + 1, hc1⟩]; change galeLo I ⟨c.1 + 1, hc1⟩ ≤ r ⟨c.1 + 1, hc1⟩ ∧
      r ⟨c.1 + 1, hc1⟩ < (b ⟨c.1 + 1, hc1⟩).1 at hrc; omega
  · obtain ⟨k, _⟩ := hc; rw [hb_eq c ⟨d - 1, by omega⟩ (by have := c.isLt; dsimp; omega)]
    exact hsp.2.2 ⟨k, by have := c.isLt; omega⟩
  · obtain ⟨k, _⟩ := Nat.not_even_iff_odd.mp hc
    have hrc := mem_Ico.mp (Fintype.mem_piFinset.mp hr c)
    have hlo : galeLo I c = (b ⟨2 * k, by omega⟩).1 := by
      dsimp only [galeLo]; rw [ite_eq_right (by omega)]; exact hb_eq _ _ (by dsimp; omega)
    have h1 : (b c).1 = (b ⟨2 * k, by omega⟩).1 + 1 := by
      rw [hb_eq c ⟨2 * k + 1, by omega⟩ (by dsimp; omega)]; exact hsp.2.1 k (by omega)
    rw [← hrf c]; change galeLo I c ≤ r c ∧ r c < (b c).1 at hrc; omega

/-- **Telescoping cone-minor identity**: for `1 ≤ d`, `d + 1 ≤ n`, `plSig _ x vol_d` equals the
sum of bordered `(d + 1) × (d + 1)` minors `det(1 :: x₀, x_I)` over `I ∈ galeZeroFacets d n`. -/
theorem sigPolyHom_signedVolWord_eq_sum_cone_minors {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle =
      ∑ I : galeZeroFacets d n, (borderedVertexMatrix (Fin.cons (x ⟨0, by omega⟩)
        (x ∘ I.1.orderEmbOfFin (mem_galeZeroFacets_iff.mp I.2).1))).det := by
  simp_rw [cone_minor_eq_sum_det hd hn x]
  rw [Finset.sum_sigma', plSig_signedVolWord_eq_sum_increments d (by omega : 1 ≤ n) x]; symm
  refine Finset.sum_bij (fun p hp ↦ galeIncEmb hd hn p.1 p.2 (Finset.mem_sigma.mp hp).2)
    (fun _ _ ↦ mem_univ _) ?_ ?_ (fun p hp ↦ ?_)
  · rintro ⟨I₁, r₁⟩ h₁ ⟨I₂, r₂⟩ h₂ heq
    let f := galeIncEmb hd hn I₁ r₁ (Finset.mem_sigma.mp h₁).2
    have hr : r₁ = r₂ := funext fun c ↦ congrArg (fun g : Fin d ↪o Fin (n - 1) ↦ (g c).1) heq
    have hI := (galeIco_emb_eq hd hn I₁ r₁ (Finset.mem_sigma.mp h₁).2 f fun _ ↦ rfl).trans
      (galeIco_emb_eq hd hn I₂ r₂ (Finset.mem_sigma.mp h₂).2 f fun c ↦ hr ▸ rfl).symm
    have hIset : I₁ = I₂ := Subtype.ext (by
      rw [← image_orderEmbOfFin I₁.1 (mem_galeZeroFacets_iff.mp I₁.2).1,
        ← image_orderEmbOfFin I₂.1 (mem_galeZeroFacets_iff.mp I₂.2).1]
      exact congrArg (fun g : Fin d ↪o Fin n ↦ Finset.univ.image g) hI)
    subst hIset; subst hr; rfl
  · intro f _
    let I : galeZeroFacets d n :=
      ⟨Finset.univ.image (mkGaleZeroEmb d n hn f), mkGaleZeroFacet_mem d n hd hn f⟩
    have hord : gEmb I = mkGaleZeroEmb d n hn f := (Finset.orderEmbOfFin_unique'
      (mem_galeZeroFacets_iff.mp I.2).1 fun c ↦ mem_image.mpr ⟨c, mem_univ _, rfl⟩).symm
    refine ⟨⟨I, fun c ↦ (f c).1⟩, Finset.mem_sigma.mpr ⟨mem_univ _,
      Fintype.mem_piFinset.mpr fun c ↦ mem_Ico.mpr ⟨?_, ?_⟩⟩, RelEmbedding.ext fun _ ↦ Fin.ext rfl⟩
    · dsimp [galeLo]; split_ifs with hc0; · exact Nat.zero_le _
      · rw [hord]; change mkGaleZeroVal f _ ≤ _; rw [mkGaleZeroVal]; split_ifs with hc1' hc2
        · exact (congrArg (fun k ↦ (f k).1) (Fin.ext (by dsimp; omega))).le
        · exfalso; dsimp at hc2; omega
        · exact Nat.succ_le_of_lt (f.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega)))
    · rw [hord]; change _ < mkGaleZeroVal f c; rw [mkGaleZeroVal]; split_ifs
      · exact f.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
      · exact (f c).isLt
      · dsimp; omega
  · congr 1; ext i j
    have hlt : p.2 j < n - 1 := (galeIncEmb hd hn p.1 p.2 (Finset.mem_sigma.mp hp).2 j).isLt
    simp only [Matrix.of_apply, dite_eq_left hlt, PiLp.sub_apply]; rfl

end ConeMinors

/-! ### 4. Signed volume equals `d! * volume(conv(x))` for positive matrices -/
section PolytopeVolume

private lemma det_snoc_orderEmb_eq {d n : ℕ} (x : Fin n → Pt d) (emb : Fin d ↪o Fin n)
    {j : Fin n} (hj : j ∉ Set.range emb) :
    let S : Finset (Fin n) := insert j (Finset.univ.image emb)
    have hS : S.card = d + 1 := by
      rw [Finset.card_insert_of_notMem (by simpa [Set.mem_range] using hj),
        card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
    (borderedVertexMatrix (Fin.snoc (x ∘ emb) (x j))).det =
      (-1 : ℝ) ^ ((Finset.univ.image emb).filter (j < ·)).card *
        (borderedVertexMatrix (x ∘ S.orderEmbOfFin hS)).det := by
  classical
  intro S hS; let g := S.orderEmbOfFin hS
  obtain ⟨k, hk⟩ : ∃ k, g k = j := (orderEmbOfFin_mem_iff S hS j).mp (Finset.mem_insert_self _ _)
  let σ : Equiv.Perm (Fin (d + 1)) := k.cycleRange⁻¹ * finRotate (d + 1)
  have hg_emb : (fun i : Fin d ↦ g (k.succAbove i)) = emb := by
    let g' : Fin d ↪o Fin n := OrderEmbedding.ofStrictMono (fun i ↦ g (k.succAbove i))
      (g.strictMono.comp (Fin.strictMono_succAbove k))
    have hcard : (Finset.univ.image emb).card = d := by
      rw [card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
    exact congrArg DFunLike.coe <| (Finset.orderEmbOfFin_unique' (f := g') hcard fun i ↦
      (mem_insert.mp (S.orderEmbOfFin_mem hS (k.succAbove i))).elim
        (fun h ↦ absurd (g.injective (h.trans hk.symm)) (Fin.succAbove_ne k i)) fun h ↦ h).trans
      (Finset.orderEmbOfFin_unique' hcard fun i ↦ mem_image.mpr ⟨i, mem_univ i, rfl⟩).symm
  have hsnoc : Fin.snoc (x ∘ emb) (x j) = (x ∘ g) ∘ σ := funext fun r ↦
    Fin.lastCases (by simp [σ, Fin.snoc_last, hk]) (fun i ↦ by
      have hrot : finRotate (d + 1) i.castSucc = i.succ := by simp
      simp only [Function.comp_apply, Fin.snoc_castSucc, σ, Equiv.Perm.mul_apply, hrot,
        Equiv.Perm.inv_def, Fin.cycleRange_symm_succ]; rw [← hg_emb]) r
  have hsubmat : borderedVertexMatrix ((x ∘ g) ∘ σ) =
      (borderedVertexMatrix (x ∘ g)).submatrix id σ := by
    ext r c; refine Fin.cases (by simp) (fun _ ↦ by simp) r
  have hcard : ((Finset.univ.image emb).filter (j < ·)).card = d - k.1 := by
    have hfilt : (Finset.univ.image emb).filter (j < ·) = (Finset.Ioi k).image g := by
      ext y; simp only [mem_filter, mem_image, mem_univ, true_and, mem_Ioi]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨i, hi⟩, hjy⟩; obtain ⟨r, rfl⟩ := (orderEmbOfFin_mem_iff S hS y).mp
          (Finset.mem_insert_of_mem (hi ▸ mem_image.mpr ⟨i, mem_univ _, rfl⟩))
        exact ⟨r, g.lt_iff_lt.mp (hk.symm ▸ hjy), rfl⟩
      · rintro ⟨r, hr, rfl⟩
        rcases mem_insert.mp (S.orderEmbOfFin_mem hS r) with heq | himg
        · exact absurd (g.injective (heq.trans hk.symm)) hr.ne'
        · obtain ⟨i, _, hi⟩ := mem_image.mp himg; exact ⟨⟨i, hi⟩, hk ▸ g.lt_iff_lt.mpr hr⟩
    rw [hfilt, card_image_of_injective _ g.injective, Fin.card_Ioi]; omega
  rw [hsnoc, hsubmat, Matrix.det_permute' σ _, hcard, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
    Fin.sign_cycleRange, sign_finRotate, Nat.add_sub_cancel]
  push_cast; rw [← pow_add, show k.1 + d = (d - k.1) + 2 * k.1 by have := k.isLt; omega, pow_add,
    pow_mul]; norm_num; rfl

private lemma galeZeroFacets_one_iff {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin n)) :
    I ∈ galeZeroFacets 1 n ↔ I = {⟨n - 1, by omega⟩} := by
  refine ⟨fun hI ↦ ?_, fun h ↦ h ▸ mem_galeZeroFacets_iff.mpr ⟨Finset.card_singleton _,
    fun _ h0 ↦ by simp [Fin.ext_iff] at h0; omega, fun j hj ↦ ?_⟩⟩
  · have hcard : I.card = 1 := (mem_galeZeroFacets_iff.mp hI).1
    have h0 : I.orderEmbOfFin hcard 0 = ⟨n - 1, by omega⟩ :=
      Fin.ext (by convert (galeZeroFacets_sorted_prop le_rfl hn hI).2.2 (by decide))
    rw [← image_orderEmbOfFin I hcard, Finset.univ_unique, Finset.image_singleton,
      Fin.default_eq_zero, h0]
  · have hne : j.1 ≠ n - 1 := fun h ↦ hj (mem_singleton.mpr (Fin.ext h))
    rw [Finset.filter_singleton, ite_eq_left (Fin.lt_def.mpr (by have := j.isLt; dsimp; omega)),
      Finset.card_singleton]

private lemma exists_extreme_emb {d n : ℕ} (hd : 2 ≤ d) (hn : d + 1 ≤ n) (k : Fin n) :
    ∃ emb : Fin d ↪o Fin n, k ∈ Set.range emb ∧
      ∀ j ∉ Set.range emb, Even ((Finset.univ.image emb).filter (j < ·)).card := by
  classical
  by_cases hkd : k.1 < d
  · let emb : Fin d ↪o Fin n := OrderEmbedding.ofStrictMono (fun t ↦ ⟨t.1, by omega⟩) fun _ _ h ↦ h
    refine ⟨emb, ⟨⟨k.1, hkd⟩, Fin.ext rfl⟩, fun j hj ↦ ?_⟩
    have hj_ge : d ≤ j.1 := by by_contra hlt; exact hj ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
    rw [Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
      obtain ⟨t, _, rfl⟩ := mem_image.mp hy
      exact not_lt.mpr (Fin.le_def.mpr (by have := t.isLt; exact hj_ge.trans' this.le)),
      Finset.card_empty]; exact Even.zero
  · let r := d % 2; have hr : r ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt d two_pos)
    have hev : Even (d - r) := by rw [Nat.even_sub (Nat.mod_le d 2)]; simp [Nat.even_iff]
    let emb : Fin d ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun t ↦ if t.1 < r then ⟨t.1, by omega⟩ else ⟨k.1 - (d - 1) + t.1, by omega⟩) fun a b hab ↦
      by have : a.1 < b.1 := hab; dsimp only; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
    have hemb (t : Fin d) : (emb t).1 = if t.1 < r then t.1 else k.1 - (d - 1) + t.1 := by
      change (if t.1 < r then _ else _ : Fin n).1 = _; split_ifs <;> rfl
    refine ⟨emb, ⟨⟨d - 1, by omega⟩, Fin.ext (by
      rw [hemb, ite_eq_right (by dsimp; omega)]; dsimp; omega)⟩, fun j hj ↦ ?_⟩
    have hjr : r ≤ j.1 := by
      by_contra hlt
      exact hj ⟨⟨j.1, by omega⟩, Fin.ext (by rw [hemb, ite_eq_left (by dsimp; omega)])⟩
    rcases lt_or_gt_of_ne (show j.1 ≠ k.1 from fun h ↦ hj ⟨⟨d - 1, by omega⟩,
        Fin.ext (by rw [hemb, ite_eq_right (by dsimp; omega)]; dsimp; omega)⟩) with hjk | hkj
    · have hj_lt : j.1 < k.1 - (d - 1) + r := by
        by_contra hge; exact hj ⟨⟨j.1 - (k.1 - (d - 1)), by omega⟩,
          Fin.ext (by rw [hemb, ite_eq_right (by dsimp; omega)]; dsimp; omega)⟩
      have heq : (Finset.univ.image emb).filter (j < ·) =
          (Finset.Ici (⟨r, by omega⟩ : Fin d)).image emb := by
        ext y; simp only [mem_filter, mem_image, mem_univ, true_and, mem_Ici]; refine ⟨?_, ?_⟩
        · rintro ⟨⟨t, rfl⟩, hjt⟩; refine ⟨t, Fin.le_def.mpr (by_contra fun hlt ↦ by
            simp only [not_le] at hlt
            have : j.1 < (emb t).1 := hjt; rw [hemb, ite_eq_left hlt] at this; omega), rfl⟩
        · rintro ⟨t, ht, rfl⟩; refine ⟨⟨t, rfl⟩, Fin.lt_def.mpr ?_⟩
          have : r ≤ t.1 := Fin.le_def.mp ht; rw [hemb, ite_eq_right (by omega)]; omega
      rwa [heq, card_image_of_injective _ emb.injective, Fin.card_Ici, Fin.val_mk]
    · rw [Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
        obtain ⟨t, _, rfl⟩ := mem_image.mp hy; have := t.isLt
        exact not_lt.mpr (Fin.le_def.mpr (by rw [hemb]; split_ifs <;> omega)), Finset.card_empty]
      exact Even.zero

private def pairEmb {n : ℕ} {a b : Fin n} (hab : a < b) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hab

private lemma plSig_signedVolWord_eq_volume_one {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Pt 1}
    (hx : ∀ f : Fin 2 ↪o Fin n, 0 < (borderedVertexMatrix (x ∘ f)).det) :
    plSig (by omega : 1 ≤ n) x (signedVolWord 1).ofShuffle =
      (Nat.factorial 1 : ℝ) * MeasureTheory.volume.real (convexHull ℝ (Set.range x)) := by
  classical
  let x₀ := x ⟨0, by omega⟩; let xlast := x ⟨n - 1, by omega⟩
  let f01 := pairEmb
    (Fin.lt_def.mpr (by dsimp; omega) : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩)
  let s : Affine.Simplex ℝ (Pt 1) 1 :=
    ⟨x ∘ f01, (Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp (hx f01).ne'⟩
  have hgap : 0 < xlast 0 - x₀ 0 := by
    have h := hx f01
    rwa [Affine.Simplex.det_borderedVertexMatrix_eq_det_sub, Matrix.det_fin_one] at h
  have hmono (k : Fin n) : x₀ 0 ≤ x k 0 ∧ x k 0 ≤ xlast 0 := ⟨by
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · exact (congrArg (fun i ↦ x i 0) (Fin.ext hk0)).ge
    · have h := hx (pairEmb (Fin.lt_def.mpr hkpos : ⟨0, by omega⟩ < k))
      rw [Affine.Simplex.det_borderedVertexMatrix_eq_det_sub, Matrix.det_fin_one] at h
      exact sub_nonneg.mp h.le, by
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt k.isLt) with hk1 | hklt
    · exact (congrArg (fun i ↦ x i 0) (Fin.ext hk1)).le
    · have h := hx (pairEmb (Fin.lt_def.mpr hklt : k < ⟨n - 1, by omega⟩))
      rw [Affine.Simplex.det_borderedVertexMatrix_eq_det_sub, Matrix.det_fin_one] at h
      exact sub_nonneg.mp h.le⟩
  have hP_eq : convexHull ℝ (Set.range x) = s.closedSimplex := by
    refine Set.Subset.antisymm (convexHull_min (fun _ ⟨k, hk⟩ ↦ hk ▸ ?_) s.convex_closedSimplex)
      (by rw [s.closedSimplex_def]; exact convexHull_mono (Set.range_comp_subset_range f01 x))
    let t : ℝ := (x k 0 - x₀ 0) / (xlast 0 - x₀ 0)
    have hxk : (1 - t) • s.points 0 + t • s.points 1 = x k := by
      ext i; fin_cases i; change (1 - t) * x₀ 0 + t * xlast 0 = x k 0
      dsimp [t]; field_simp [hgap.ne']; ring
    exact hxk ▸ s.convex_closedSimplex (s.point_mem_closedSimplex 0) (s.point_mem_closedSimplex 1)
      (sub_nonneg.mpr ((div_le_one hgap).mpr (sub_le_sub_right (hmono k).2 _)))
      (div_nonneg (sub_nonneg.mpr (hmono k).1) hgap.le) (sub_add_cancel 1 t)
  rw [hP_eq, Affine.Simplex.volume_real_closedSimplex_eq_volume,
    Affine.Simplex.volume_eq_factorial_inv_abs_det_bordered, abs_of_pos (hx f01),
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, one_mul,
    sigPolyHom_signedVolWord_eq_sum_cone_minors le_rfl hn x]
  let I0 : galeZeroFacets 1 n := ⟨{⟨n - 1, by omega⟩}, (galeZeroFacets_one_iff hn _).mpr rfl⟩
  rw [Finset.sum_eq_single I0 (fun I _ hne ↦ absurd (Subtype.ext
    ((galeZeroFacets_one_iff hn _).mp I.2)) hne) (fun h ↦ absurd (mem_univ _) h)]
  have hlast : gEmb I0 0 = ⟨n - 1, by omega⟩ :=
    mem_singleton.mp (I0.1.orderEmbOfFin_mem (mem_galeZeroFacets_iff.mp I0.2).1 0)
  congr 1; ext r c; refine Fin.cases (by simp) (fun i ↦ ?_) r
  simp only [Affine.Simplex.borderedVertexMatrix_succ_apply, Function.comp_apply]
  fin_cases c; · rfl
  · change x (gEmb I0 0) i = x (f01 1) i; rw [hlast]; rfl

private lemma affineSpan_comp_orderEmb_eq_top {d n : ℕ} {x : Fin n → Pt d}
    (f : Fin (d + 1) ↪o Fin n) (hf : 0 < (borderedVertexMatrix (x ∘ f)).det) :
    affineSpan ℝ (Set.range (x ∘ f)) = ⊤ :=
  (((Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp
    hf.ne').affineSpan_eq_top_iff_card_eq_finrank_add_one (V := Pt d)).mpr
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- **Positive polytope signed-volume identity (L129–139)**: for `1 ≤ d`, `d + 1 ≤ n`, and any
positive configuration `x : Fin n → EuclideanSpace ℝ (Fin d)`,
`⟨S({x₀ → ... → x_{n-1}}), vol_d⟩ = d! · vol(conv(x))`. -/
theorem plSig_signedVolWord_eq_volume_of_isPositive {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ f : Fin (d + 1) ↪o Fin n,
      0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det) :
    plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle =
      (Nat.factorial d : ℝ) * MeasureTheory.volume.real (convexHull ℝ (Set.range x)) := by
  classical
  rcases eq_or_lt_of_le hd with rfl | hd2; · exact plSig_signedVolWord_eq_volume_one hn hx
  let P := convexHull ℝ (Set.range x); let V : Finset (Pt d) := Finset.univ.image x
  have hVcoe : (V : Set (Pt d)) = Set.range x := by ext z; simp [V]
  have hP_eq : P = convexHull ℝ (V : Set (Pt d)) := by rw [hVcoe]
  have hP : Convex.IsPolytope P := hP_eq ▸ Convex.isPolytope_convexHull_finset V
  have hI (I : galeZeroFacets d n) : I.1.card = d := (mem_galeZeroFacets_iff.mp I.2).1
  have hx_inj : Function.Injective x := fun i j hij ↦ by_contra fun hne ↦ by
    obtain ⟨t, hsub, htcard⟩ := Finset.exists_superset_card_eq (s := ({i, j} : Finset (Fin n)))
      (n := d + 1) (by rw [Finset.card_pair hne]; omega) (by rw [Fintype.card_fin]; exact hn)
    obtain ⟨a, ha⟩ := (orderEmbOfFin_mem_iff t htcard i).mp (hsub (mem_insert.mpr (Or.inl rfl)))
    obtain ⟨b, hb⟩ := (orderEmbOfFin_mem_iff t htcard j).mp
      (hsub (Finset.mem_insert_of_mem (mem_singleton.mpr rfl)))
    exact (hx (t.orderEmbOfFin htcard)).ne' (Matrix.det_zero_of_column_eq
      (fun heq ↦ hne (ha ▸ hb ▸ congrArg _ heq)) fun r ↦ Fin.cases (by simp) (fun _ ↦ by
        simp only [Affine.Simplex.borderedVertexMatrix_succ_apply, Function.comp_apply]
        rw [ha, hb, hij]) r)
  have hspan_top : affineSpan ℝ (Set.range x) = ⊤ := top_le_iff.mp
    (affineSpan_comp_orderEmb_eq_top (Fin.castLEOrderEmb hn) (hx _) ▸
      affineSpan_mono ℝ (Set.range_comp_subset_range (Fin.castLEOrderEmb hn) x))
  have hPint : (interior P).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan_top
  have hPdim : Module.finrank ℝ (vectorSpan ℝ P) = d := by
    rw [← direction_affineSpan, affineSpan_convexHull, hspan_top, AffineSubspace.direction_top,
      finrank_top, finrank_euclideanSpace_fin]
  have hdim : Convex.affineDim P = d := by rw [Convex.affineDim_def, hPdim]
  have hx_ext : Set.range x ⊆ P.extremePoints ℝ := by
    rintro _ ⟨k, rfl⟩; obtain ⟨emb, ⟨i₀, hi₀⟩, heven⟩ := exists_extreme_emb hd2 hn k
    have hsign : ∀ y ∈ V, y ∉ Set.range (x ∘ emb) →
        0 < (borderedVertexMatrix (Fin.snoc (x ∘ emb) y)).det := fun y hyV hyr ↦ by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hyV
      have hj : j ∉ Set.range emb := fun ⟨i, hi⟩ ↦ hyr ⟨i, congrArg x hi⟩
      rw [det_snoc_orderEmb_eq x emb hj, (heven j hj).neg_one_pow, one_mul]; exact hx _
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, j₀ ∉ Set.range emb := by
      by_contra hnone; push Not at hnone
      have hle := Fintype.card_le_of_surjective emb hnone; simp at hle; omega
    have haff_emb : AffineIndependent ℝ (x ∘ emb) := by
      have hsnoc := (Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp
        (hsign (x j₀) (mem_image.mpr ⟨j₀, mem_univ _, rfl⟩) fun ⟨i, hi⟩ ↦ hj₀ ⟨i, hx_inj hi⟩).ne'
      rw [show x ∘ emb = Fin.snoc (x ∘ emb) (x j₀) ∘ Fin.castSucc from by ext i; simp]
      exact hsnoc.comp_embedding Fin.castSuccEmb
    obtain ⟨u, c, -, hle, hxeq, hylt⟩ := (Convex.strictHalfspace_convexHull_iff_det_sign hd
      haff_emb (hVcoe ▸ Set.range_comp_subset_range emb x)).mp (Or.inl hsign)
    have hS_eq : Convex.supportFaceSet P u = convexHull ℝ (Set.range (x ∘ emb)) := by
      refine Set.Subset.antisymm ?_ (convexHull_min (fun _ ⟨i, hi⟩ ↦ hi ▸
        Convex.mem_supportFaceSet_iff.mpr ⟨subset_convexHull _ _ ⟨emb i, rfl⟩,
          fun y hyP ↦ hxeq i ▸ hle y (hP_eq ▸ hyP)⟩) (Convex.convex_supportFaceSet hP.convex u))
      rw [Convex.IsFace.eq_convexHull_extremePoints hP (Convex.isFace_supportFaceSet P u)]
      refine convexHull_mono fun z ⟨hzP, hzS⟩ ↦ by_contra fun hzr ↦ by
        have hzV : z ∈ V := by rw [hP_eq] at hzP; exact extremePoints_convexHull_subset hzP
        have hsup := (Convex.mem_supportFaceSet_iff.mp hzS).2 ((x ∘ emb) i₀)
          (subset_convexHull _ _ ⟨emb i₀, rfl⟩)
        linarith [hylt z hzV hzr, hsup, hxeq i₀]
    let eCast := (Fin.castOrderIso (Nat.sub_add_cancel hd)).toEquiv
    let s_emb : Affine.Simplex ℝ (Pt d) (d - 1) :=
      ⟨x ∘ emb ∘ eCast, haff_emb.comp_embedding ⟨eCast, eCast.injective⟩⟩
    have hmem_ext : x k ∈ (Convex.supportFaceSet P u).extremePoints ℝ := by
      rw [hS_eq, ← EquivLike.range_comp (x ∘ emb) eCast]
      change x k ∈ (convexHull ℝ (Set.range s_emb.points)).extremePoints ℝ
      rw [← s_emb.closedSimplex_def, PaperLib.Convex.extremePoints_closedSimplex]
      exact ⟨eCast.symm i₀, by simp [s_emb, hi₀]⟩
    rw [(Convex.isFace_supportFaceSet P u).extremePoints_eq] at hmem_ext; exact hmem_ext.1
  let consZeroFacet (I : galeZeroFacets d n) : Fin (d + 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (Fin.cons ⟨0, by omega⟩ (gEmb I)) fun a b hab ↦ Fin.cases
      (Fin.cases (fun h ↦ absurd h (lt_irrefl _)) (fun j _ ↦ Fin.lt_def.mpr (lt_of_lt_of_le
        (galeZeroFacets_sorted_prop hd hn I.2).1
        (Fin.le_def.mp ((gEmb I).monotone (Fin.le_def.mpr (Nat.zero_le j.1)))))) b)
      (fun _ ↦ Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _))
        (fun _ h ↦ (gEmb I).lt_iff_lt.mpr (Fin.succ_lt_succ_iff.mp h)) b) a hab
  let F_fn (I : galeZeroFacets d n) : Affine.Simplex ℝ (Pt d) (d - 1) :=
    ⟨x ∘ gEmb I ∘ Fin.cast (Nat.sub_add_cancel hd),
      ((Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp
        (hx (consZeroFacet I)).ne').comp_embedding ⟨Fin.succ ∘ Fin.cast (Nat.sub_add_cancel hd),
          fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using Fin.succ_injective _ h)⟩⟩
  have hF_range (I : galeZeroFacets d n) : Set.range (F_fn I).points = Set.range (x ∘ gEmb I) :=
    EquivLike.range_comp (x ∘ gEmb I) (Fin.castOrderIso (Nat.sub_add_cancel hd)).toEquiv
  have hF_prop (I : galeZeroFacets d n) :
      Convex.IsFacet P (F_fn I).closedSimplex ∧ x ⟨0, by omega⟩ ∉ (F_fn I).closedSimplex := by
    have hfac : Convex.IsFacet P (F_fn I).closedSimplex := by
      rw [Affine.Simplex.closedSimplex_def, hF_range]
      refine (Convex.isFacet_convexHull_range_iff_det_sign hd hdim hx_inj hx_ext
        (gEmb I).injective).mpr ?_
      have hj_det (j : Fin n) (hj : j ∉ Set.range (gEmb I)) : ∃ f : Fin (d + 1) ↪o Fin n,
          (borderedVertexMatrix (Fin.snoc (x ∘ gEmb I) (x j))).det =
            (-1 : ℝ) ^ d * (borderedVertexMatrix (x ∘ f)).det := by
        have hjI : j ∉ I.1 := fun h ↦ hj (let ⟨r, hr⟩ :=
          (orderEmbOfFin_mem_iff I.1 (hI I) j).mp h; ⟨r, hr⟩)
        have hfilt : ((Finset.univ.image (gEmb I)).filter (j < ·)).card =
            (I.1.filter (j < ·)).card := by rw [image_orderEmbOfFin I.1 (hI I)]
        have heq := det_snoc_orderEmb_eq x (gEmb I) hj; rw [hfilt] at heq
        exact ⟨_, heq.trans (congrArg (· * _)
          (neg_one_pow_congr ((mem_galeZeroFacets_iff.mp I.2).2.2 j hjI)))⟩
      rcases Nat.even_or_odd d with hd_ev | hd_od
      · exact Or.inl fun j hj ↦ by
          obtain ⟨f, hf⟩ := hj_det j hj; rw [hf, hd_ev.neg_one_pow, one_mul]; exact hx f
      · exact Or.inr fun j hj ↦ by
          obtain ⟨f, hf⟩ := hj_det j hj; rw [hf, hd_od.neg_one_pow, neg_one_mul]
          exact neg_lt_zero.mpr (hx f)
    refine ⟨hfac, fun hx0 ↦ ?_⟩
    have hx0_ext : x ⟨0, by omega⟩ ∈ (F_fn I).closedSimplex.extremePoints ℝ := by
      rw [hfac.isFace.extremePoints_eq]; exact ⟨hx_ext ⟨⟨0, by omega⟩, rfl⟩, hx0⟩
    rw [PaperLib.Convex.extremePoints_closedSimplex] at hx0_ext; obtain ⟨t, ht⟩ := hx0_ext
    have h0 : gEmb I (Fin.cast (Nat.sub_add_cancel hd) t) = ⟨0, by omega⟩ := hx_inj ht
    exact (mem_galeZeroFacets_iff.mp I.2).2.1 (by omega) (h0 ▸ I.1.orderEmbOfFin_mem (hI I) _)
  have hF_inj : Pairwise fun I J : galeZeroFacets d n ↦
      (F_fn I).closedSimplex ≠ (F_fn J).closedSimplex := fun I J hne heq ↦ hne <| Subtype.ext <| by
    have h := congrArg (·.extremePoints ℝ) heq
    simp only [PaperLib.Convex.extremePoints_closedSimplex, hF_range] at h
    ext y; simp only [orderEmbOfFin_mem_iff _ (hI _) y]
    exact ⟨fun ⟨i, hi⟩ ↦ let ⟨j, hj⟩ := (h ▸ ⟨i, congrArg x hi⟩ : x y ∈ Set.range (x ∘ gEmb J));
        ⟨j, hx_inj hj⟩,
      fun ⟨j, hj⟩ ↦ let ⟨i, hi⟩ := (h.symm ▸ ⟨j, congrArg x hj⟩ : x y ∈ Set.range (x ∘ gEmb I));
        ⟨i, hx_inj hi⟩⟩
  have hF_surj : ∀ Q, Convex.IsFacet P Q → x ⟨0, by omega⟩ ∉ Q →
      ∃ I : galeZeroFacets d n, Q = (F_fn I).closedSimplex := fun Q hQ hx0Q ↦ by
    let K : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ∈ Q
    have hQ_eq : Q = convexHull ℝ (x '' (K : Set (Fin n))) := by
      rw [Convex.IsFace.eq_convexHull_extremePoints hP hQ.isFace]; congr 1; ext z
      simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, K, mem_filter, mem_univ,
        true_and]
      refine ⟨fun ⟨hzP, hzQ⟩ ↦ ?_, fun ⟨i, hiQ, hi⟩ ↦ ⟨hx_ext ⟨i, hi⟩, hi ▸ hiQ⟩⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp (extremePoints_convexHull_subset (hP_eq ▸ hzP))
      exact ⟨i, hi ▸ hzQ, hi⟩
    have hQdim : Module.finrank ℝ (vectorSpan ℝ Q) = d - 1 := by
      have := hQ.finrank_vectorSpan; rw [hPdim] at this; omega
    have hK_le : K.card ≤ d := by_contra fun hlt ↦ by
      obtain ⟨T, hTK, hTcard⟩ := Finset.exists_subset_card_eq (n := d + 1) (not_le.mp hlt)
      have hQtop : affineSpan ℝ Q = ⊤ := top_le_iff.mp (affineSpan_comp_orderEmb_eq_top _
        (hx (T.orderEmbOfFin hTcard)) ▸ affineSpan_mono ℝ fun _ ⟨r, hr⟩ ↦
          hr ▸ (mem_filter.mp (hTK (T.orderEmbOfFin_mem hTcard r))).2)
      have : Module.finrank ℝ (vectorSpan ℝ Q) = d := by
        rw [← direction_affineSpan, hQtop, AffineSubspace.direction_top, finrank_top,
          finrank_euclideanSpace_fin]
      omega
    have hKne : K.Nonempty := by_contra fun hKe ↦ by
      rw [Finset.not_nonempty_iff_eq_empty.mp hKe, Finset.coe_empty, Set.image_empty,
        convexHull_empty] at hQ_eq; exact hQ_eq ▸ hQ.nonempty |>.some_mem
    have hK_ge : d ≤ K.card := by
      have hrangeK : Set.range (fun i : K ↦ x i.1) = x '' (K : Set (Fin n)) := by ext z; simp
      have hle : Module.finrank ℝ (vectorSpan ℝ Q) ≤ K.card - 1 := by
        rw [← direction_affineSpan, hQ_eq, affineSpan_convexHull, ← hrangeK, direction_affineSpan]
        exact finrank_vectorSpan_range_le ℝ (fun i : K ↦ x i.1)
          (by rw [Fintype.card_coe]; have := Finset.card_pos.mpr hKne; omega)
      omega
    have hKcard : K.card = d := le_antisymm hK_le hK_ge; let emb := K.orderEmbOfFin hKcard
    have hQ_emb : Q = convexHull ℝ (Set.range (x ∘ emb)) := by
      rw [hQ_eq]; congr 1; ext z; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
      exact ⟨fun ⟨i, hi, hzi⟩ ↦ let ⟨r, hr⟩ := (orderEmbOfFin_mem_iff K hKcard i).mp hi
          ⟨r, by dsimp [emb]; rw [hr, hzi]⟩, fun ⟨r, hr⟩ ↦ ⟨_, K.orderEmbOfFin_mem hKcard r, hr⟩⟩
    have hsign := (Convex.isFacet_convexHull_range_iff_det_sign hd hdim hx_inj hx_ext
      emb.injective).mp (hQ_emb ▸ hQ)
    have h0K : ⟨0, by omega⟩ ∉ K := fun h0 ↦ hx0Q (mem_filter.mp h0).2
    have hK0_card : (K.filter (⟨0, by omega⟩ < ·)).card = d := by
      rw [Finset.filter_true_of_mem fun y hy ↦ Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦
        h0K ((Fin.ext h0.symm : (⟨0, by omega⟩ : Fin n) = y) ▸ hy)), hKcard]
    have hKmem : K ∈ galeZeroFacets d n := mem_galeZeroFacets_iff.mpr ⟨hKcard, fun _ ↦ h0K, by
      have hrng (j : Fin n) (hj : j ∉ K) : j ∉ Set.range emb :=
        fun ⟨r, hr⟩ ↦ hj (hr ▸ K.orderEmbOfFin_mem hKcard r)
      have hfilt (j : Fin n) : ((Finset.univ.image emb).filter (j < ·)).card =
          (K.filter (j < ·)).card := by rw [image_orderEmbOfFin K hKcard]
      rcases hsign with hpos | hneg
      · have hev (j : Fin n) (hj : j ∉ K) : Even (K.filter (j < ·)).card := by_contra fun ho ↦ by
          have hlt := hpos j (hrng j hj)
          rw [det_snoc_orderEmb_eq x emb (hrng j hj), hfilt j,
            (Nat.not_even_iff_odd.mp ho).neg_one_pow, neg_one_mul] at hlt
          linarith [hx ((insert j (Finset.univ.image emb)).orderEmbOfFin (by
            rw [Finset.card_insert_of_notMem (by simpa [Set.mem_range] using hrng j hj),
              card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]))]
        exact fun j hj ↦ iff_of_true (hev j hj) (hK0_card ▸ hev ⟨0, by omega⟩ h0K)
      · have hod (j : Fin n) (hj : j ∉ K) : ¬ Even (K.filter (j < ·)).card := fun hev ↦ by
          have hlt := hneg j (hrng j hj)
          rw [det_snoc_orderEmb_eq x emb (hrng j hj), hfilt j, hev.neg_one_pow, one_mul] at hlt
          linarith [hx ((insert j (Finset.univ.image emb)).orderEmbOfFin (by
            rw [Finset.card_insert_of_notMem (by simpa [Set.mem_range] using hrng j hj),
              card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]))]
        exact fun j hj ↦ iff_of_false (hod j hj) (hK0_card ▸ hod ⟨0, by omega⟩ h0K)⟩
    exact ⟨⟨K, hKmem⟩, by rw [Affine.Simplex.closedSimplex_def, hQ_emb, hF_range]⟩
  rw [Convex.volume_real_cone_pulling_det hd hP hPint (subset_convexHull _ _ ⟨⟨0, by omega⟩, rfl⟩)
    F_fn hF_prop hF_inj hF_surj, Finset.mul_sum,
    sigPolyHom_signedVolWord_eq_sum_cone_minors hd hn x]
  refine sum_congr rfl fun I _ ↦ ?_
  have hcone : Convex.coneVertexPoints hd (x ⟨0, by omega⟩) (F_fn I) =
      Fin.cons (x ⟨0, by omega⟩) (x ∘ gEmb I) := funext fun i ↦ Fin.cases
    (by simp [Convex.coneVertexPoints_zero])
    (fun j ↦ by simp [Convex.coneVertexPoints_succ, F_fn, gEmb]) i
  have hpos : 0 < (borderedVertexMatrix (Convex.coneVertexPoints hd (x ⟨0, by omega⟩)
      (F_fn I))).det := by
    rw [hcone, show Fin.cons (x ⟨0, by omega⟩) (x ∘ gEmb I) = x ∘ ⇑(consZeroFacet I) from
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i]; exact hx (consZeroFacet I)
  rw [abs_of_pos hpos, hcone, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]

end PolytopeVolume

/-! ### 5. Cyclic pentagon invariance (`fig:2polytope`, L140–144) -/
section CyclicPentagon

/-- For even `d` and `1 ≤ n`, `finRotate n` preserves positivity of bordered minors. -/
theorem isPositive_permPts_finRotate_of_even {d n : ℕ} (hd : Even d) (hn : 1 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ f : Fin (d + 1) ↪o Fin n, 0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det) :
    ∀ f : Fin (d + 1) ↪o Fin n,
      0 < (Affine.Simplex.borderedVertexMatrix (permPts (finRotate n) x ∘ f)).det := by
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · exact fun _ ↦ by
      rw [Matrix.det_fin_one, Affine.Simplex.borderedVertexMatrix_zero_apply]; norm_num
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); intro f
  let g : Fin (d + 1) → Fin (m + 1) := fun i ↦ (finRotate (m + 1))⁻¹ (f i)
  by_cases hf0 : f 0 = 0
  · have hg0 : g 0 = Fin.last m := by
      dsimp [g]; rw [hf0]; exact (finRotate (m + 1)).symm_apply_eq.mpr finRotate_last.symm
    have hfj (j : Fin d) : f j.succ ≠ 0 := fun h ↦ (f.lt_iff_lt.mpr (Fin.succ_pos j)).ne' (hf0 ▸ h)
    have hm1 : 1 ≤ m := by
      have h01 := Fin.lt_def.mp (f.lt_iff_lt.mpr
        (Fin.lt_def.mpr Nat.zero_lt_one : (0 : Fin (d + 1)) < ⟨1, by omega⟩))
      have hlt := (f (⟨1, by omega⟩ : Fin (d + 1))).isLt
      rw [hf0, Fin.val_zero] at h01
      omega
    have hrot (i : Fin d) : finRotate (d + 1) i.castSucc = i.succ := by simp
    have hst : StrictMono (g ∘ finRotate (d + 1)) := fun a b hab ↦ Fin.lastCases (motive := fun b ↦
      a < b → (g ∘ finRotate (d + 1)) a < (g ∘ finRotate (d + 1)) b) (fun ha ↦ by
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr ha.ne
        change g (finRotate (d + 1) i.castSucc) < g (finRotate (d + 1) (Fin.last d))
        rw [finRotate_last, hrot i, hg0, Fin.lt_def]; simp only [g, Equiv.Perm.inv_def,
          coe_finRotate_symm_of_ne_zero (hfj i)]; have := (f i.succ).isLt; dsimp; omega)
      (fun j hb ↦ by
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (lt_trans hb (Fin.castSucc_lt_last j)).ne
        simp only [Function.comp_apply, hrot, g, Equiv.Perm.inv_def, Fin.lt_def,
          coe_finRotate_symm_of_ne_zero (hfj i), coe_finRotate_symm_of_ne_zero (hfj j)]
        have := f.lt_iff_lt.mpr (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp hb))
        have := Nat.pos_of_ne_zero fun h ↦ hfj i (Fin.ext h)
        have := Nat.pos_of_ne_zero fun h ↦ hfj j (Fin.ext h); omega) b hab
    let f' : Fin (d + 1) ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono (g ∘ finRotate (d + 1)) hst
    have hcomp : permPts (finRotate (m + 1)) x ∘ f = (x ∘ f') ∘ ⇑(finRotate (d + 1))⁻¹ := by
      ext r i; simp [permPts_apply, f', g]
    rw [hcomp, show borderedVertexMatrix ((x ∘ f') ∘ ⇑(finRotate (d + 1))⁻¹) =
        (borderedVertexMatrix (x ∘ f')).submatrix id ⇑(finRotate (d + 1))⁻¹ from by
      ext r c; refine Fin.cases (by simp) (fun _ ↦ by simp) r, Matrix.det_permute',
      Equiv.Perm.sign_inv, sign_finRotate, Nat.add_sub_cancel]; push_cast
    rw [hd.neg_one_pow, one_mul]; exact hx f'
  · have hfi (i : Fin (d + 1)) : f i ≠ 0 :=
      fun h ↦ hf0 (le_antisymm (h ▸ f.monotone (Fin.zero_le i)) (Fin.zero_le _))
    have hst : StrictMono g := fun a b hab ↦ by
      simp only [g, Equiv.Perm.inv_def, Fin.lt_def, coe_finRotate_symm_of_ne_zero (hfi a),
        coe_finRotate_symm_of_ne_zero (hfi b)]
      have := Nat.pos_of_ne_zero fun h ↦ hfi a (Fin.ext h); have := f.lt_iff_lt.mpr hab; omega
    rw [show permPts (finRotate (m + 1)) x ∘ f = x ∘ OrderEmbedding.ofStrictMono g hst from by
      ext r i; simp [permPts_apply, g]]; exact hx (OrderEmbedding.ofStrictMono g hst)

private lemma isPositive_permPts_finRotate_pow_of_even {d n : ℕ} (hd : Even d) (hn : 1 ≤ n)
    {x : Fin n → Pt d} (hx : ∀ f : Fin (d + 1) ↪o Fin n, 0 < (borderedVertexMatrix (x ∘ f)).det)
    (k : ℕ) : ∀ f : Fin (d + 1) ↪o Fin n,
      0 < (borderedVertexMatrix (permPts (finRotate n ^ k) x ∘ f)).det := by
  induction k with | zero => simpa using hx | succ k ih =>
    rw [pow_succ', permPts_mul]; exact isPositive_permPts_finRotate_of_even hd hn ih

/-- **Cyclic pentagon witness (`fig:2polytope`, L140–144)**: for `d = 2`, `n = 5`, every cyclic
shift `(finRotate 5) ^ k.val` (`k : ZMod 5`) of positive `x` has signed area `2 * vol(conv(x))`. -/
theorem fig_two_polytope {x : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ f : Fin 3 ↪o Fin 5, 0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det)
    (k : ZMod 5) : plSig (by decide : 1 ≤ 5) (permPts (finRotate 5 ^ k.val) x)
      (signedVolWord 2).ofShuffle = 2 * MeasureTheory.volume.real (convexHull ℝ (Set.range x)) := by
  have hx' := isPositive_permPts_finRotate_pow_of_even (by decide) (by decide) hx k.val
  rw [plSig_signedVolWord_eq_volume_of_isPositive (by decide) (by decide) hx',
    show permPts (finRotate 5 ^ k.val) x = x ∘ ⇑(finRotate 5 ^ k.val)⁻¹ from
      funext (permPts_apply _ x), EquivLike.range_comp]; norm_num

end CyclicPentagon

/-! ### 6. Zariski density, stabilizer invariance (`vol_d ∈ Inv^d_n(G)`), and antipode -/
section ZariskiAndAntipode

/-- On positive `x` with positive `permPts σ x`, `plSig _ (permPts σ x) vol_d = plSig _ x vol_d`. -/
theorem plSig_signedVolWord_permPts_eq_of_isPositive {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    {σ : Equiv.Perm (Fin n)} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ f : Fin (d + 1) ↪o Fin n, 0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det)
    (hσx : ∀ f : Fin (d + 1) ↪o Fin n,
      0 < (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det) :
    plSig (by omega : 1 ≤ n) (permPts σ x) (signedVolWord d).ofShuffle =
      plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle := by
  rw [plSig_signedVolWord_eq_volume_of_isPositive hd hn hσx,
    plSig_signedVolWord_eq_volume_of_isPositive hd hn hx,
    show permPts σ x = x ∘ ⇑σ⁻¹ from funext (permPts_apply σ x), EquivLike.range_comp]

/-- Every strictly increasing sampling of `EuclideanSpace.momentCurve d` is positive. -/
theorem isPositive_momentCurve {d n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) :
    ∀ f : Fin (d + 1) ↪o Fin n, 0 < (Affine.Simplex.borderedVertexMatrix
      (fun j ↦ EuclideanSpace.momentCurve d (t (f j)))).det := fun f ↦ by
  rw [show borderedVertexMatrix (fun j ↦ EuclideanSpace.momentCurve d (t (f j))) =
      (Matrix.vandermonde (t ∘ f)).transpose from by
    ext r c; refine Fin.cases ?_ (fun i ↦ ?_) r <;>
      simp [Matrix.vandermonde, EuclideanSpace.momentCurve_apply],
    Matrix.det_transpose, Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
    sub_pos.mpr (ht (f.lt_iff_lt.mpr (mem_Ioi.mp hj)))

/-- **Zariski density of positive matrices (L138)**: any polynomial `P ∈ ℝ[x₀, ..., x_{n-1}]`
vanishing on all positive configurations in `(ℝ^d)^n` is identically zero. -/
theorem aeval_eq_zero_of_forall_isPositive {d n : ℕ} (P : MvPolynomial (Fin n × Fin d) ℝ)
    (hP : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ f : Fin (d + 1) ↪o Fin n, 0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det) →
      MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x p.1 p.2) P = 0) : P = 0 := by
  let x₀ : Fin n → Pt d := fun i ↦ EuclideanSpace.momentCurve d (i.1 : ℝ)
  let Φ : (Fin n × Fin d → ℝ) → (Fin n → Pt d) :=
    fun z i ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ z (i, j))
  have hΦ : Continuous Φ := continuous_pi fun i ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun j ↦ continuous_apply _)
  let U : Set (Fin n → Pt d) :=
    ⋂ f : Fin (d + 1) ↪o Fin n, {x | 0 < (borderedVertexMatrix (x ∘ f)).det}
  have hU : IsOpen U := isOpen_iInter_of_finite fun f ↦ isOpen_lt continuous_const <|
    Continuous.matrix_det (continuous_matrix fun r c ↦ Fin.cases
      (by simp only [Affine.Simplex.borderedVertexMatrix_zero_apply]; exact continuous_const)
      (fun i ↦ by
        simp only [Affine.Simplex.borderedVertexMatrix_succ_apply]
        exact (PiLp.continuous_apply 2 _ i).comp (continuous_apply (f c))) r)
  let z₀ : Fin n × Fin d → ℝ := fun p ↦ x₀ p.1 p.2
  have hz₀ : z₀ ∈ Φ ⁻¹' U := Set.mem_iInter.mpr fun f ↦ by
    simpa [show Φ z₀ = x₀ from by ext i j; rfl, x₀, Function.comp_def] using
      isPositive_momentCurve (fun _ _ h ↦ Nat.cast_lt.mpr h) f
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp (hU.preimage hΦ) z₀ hz₀
  let s : Fin n × Fin d → Set ℝ := fun p ↦ if p ∈ I then u p else Set.univ
  have hs : ∀ p, (s p).Infinite := fun p ↦ by
    by_cases hp : p ∈ I
    · simp only [s, hp, ↓reduceIte]
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (hu p hp).1 (z₀ p) (hu p hp).2
      exact (Set.Ioo_infinite (by linarith : z₀ p - r < z₀ p + r)).mono fun y hy ↦
        hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    · simpa only [s, hp, ↓reduceIte] using Set.infinite_univ
  have hv : P ∈ MvPolynomial.vanishingIdeal ℝ (Set.univ.pi s) := fun z hz ↦ by
    have hzI : z ∈ (I : Set (Fin n × Fin d)).pi u :=
      fun p hp ↦ by simpa [s, Finset.mem_coe.mp hp] using hz p (Set.mem_univ p)
    simpa [Φ, MvPolynomial.aeval_eq_eval] using hP (Φ z) (Set.mem_iInter.mp (hsub hzI))
  rw [MvPolynomial.vanishingIdeal_pi_eq_bot hs] at hv; exact hv

/-- **`vol_d ∈ Inv^d_n(G)` (L138)**: if every `σ ∈ G` stabilizes positive configurations in
`(ℝ^d)^n` (`1 ≤ d`, `d + 1 ≤ n`), then `signedVolWord d ∈ invWords d n G`. -/
theorem signedVolWord_mem_invWords_of_stabilizes {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : ∀ σ ∈ G, ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (∀ f : Fin (d + 1) ↪o Fin n, 0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det) →
      ∀ f : Fin (d + 1) ↪o Fin n,
        0 < (Affine.Simplex.borderedVertexMatrix (permPts σ x ∘ f)).det) :
    signedVolWord d ∈ invWords d n G := by
  rw [mem_invWords_iff_permPolyEquiv]
  intro σ hσ; refine sub_eq_zero.mp (aeval_eq_zero_of_forall_isPositive _ fun x hx ↦ ?_)
  rw [map_sub, aeval_permPolyEquiv, aeval_sigPolyHom (by omega : 1 ≤ n),
    aeval_sigPolyHom (by omega : 1 ≤ n),
    plSig_signedVolWord_permPts_eq_of_isPositive hd hn hx (hG σ⁻¹ (G.inv_mem hσ) x hx), sub_self]

/-- **Antipode action on `vol_d` (L559)**:
`antipode (signedVolWord d) = (-1)^(d*(d+1)/2) • signedVolWord d`. -/
theorem sigPolyHom_signedVolWord_antipode (d : ℕ) :
    TauCeti.ShuffleTensorWords.antipode ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
        (signedVolWord d) = (-1 : ℝ) ^ (d * (d + 1) / 2) • signedVolWord d := by
  apply ShuffleTensorWords.ext; rw [ShuffleTensorWords.ofShuffle_antipode, ofShuffle_signedVolWord,
    map_sum, ShuffleTensorWords.ofShuffle_smul, ofShuffle_signedVolWord, Finset.smul_sum]
  have hterm (σ : Equiv.Perm (Fin d)) :
      TensorWords.antipode ℝ _ (Equiv.Perm.sign σ • tensorWord d σ) = (-1 : ℝ) ^ d •
        (Equiv.Perm.sign σ • tensorWord d ⇑(σ * (Fin.revPerm : Equiv.Perm (Fin d)))) := by
    rw [Units.smul_def, map_zsmul, tensorWord_def, TensorWords.antipode_of,
      PiTensorProduct.reindex_tprod, Fin.revPerm_symm, smul_comm, ← Units.smul_def, tensorWord_def]
    rfl
  simp_rw [hterm]; rw [← Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin d)))]
  refine sum_congr rfl fun τ _ ↦ ?_
  have hrev2 : (Fin.revPerm : Equiv.Perm (Fin d)) * Fin.revPerm = 1 := Equiv.ext Fin.rev_rev
  simp only [Equiv.coe_mulRight, mul_assoc, hrev2, mul_one, Equiv.Perm.sign_mul, Fin.sign_revPerm,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]; congr 1; push_cast
  have hexp : d + d.choose 2 = d * (d + 1) / 2 := by
    rw [Nat.choose_two_right]; rcases d with _ | k; · rfl
    simp only [Nat.add_sub_cancel]; rw [show (k + 1) * (k + 1 + 1) = 2 * (k + 1) + (k + 1) * k
      from by ring, Nat.mul_add_div zero_lt_two]
  rw [← hexp, pow_add]; ring

end ZariskiAndAntipode
end Papers.arxiv_2412_11283
