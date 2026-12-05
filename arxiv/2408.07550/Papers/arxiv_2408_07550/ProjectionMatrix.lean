module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawe{\l} Pielasa, Matou\v{s}
   \v{S}afr\'anek, Anatoli Shatsila, "Exact values of generic subrank", arXiv:2408.07550 (v1),
   https://arxiv.org/abs/2408.07550v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2408_07550.OrbitsAndBlocks
public import Papers.arxiv_2408_07550.UniqueMonomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slice Subspaces, Projection Matrix, Generic Full Rank, and Worked 24 × 24 Example

Formalizes the algebraic and Zariski-generic projection matrix theory of Pielasa, Šafránek,
and Shatsila, *Exact values of generic subrank*
(`Generic_subrank.tex`):

## Main declarations

- **Subspaces**: `goodTupleToFin`, `subrankComplementSpace`, `finrank_subrankComplementSpace`,
  `finrank_subrankComplementSpace_eq`, `exists_mem_and_notMem_subrankComplementSpace`, `sliceEmbed`,
  `sliceInsert`, `sliceInsert_span`, `sliceInsert_span_range`,
  `mem_sliceInsert_iff_piTensorProduct`, `mem_sliceInsert_finThree_iff`.
- **Projection matrix & transfer**: `projSymbolicMatrix`, `noRepeatInRowCol_projSymbolicMatrix`,
  `projMatrix`, `finrank_iSup_sliceInsert_sup_subrankComplementSpace`,
  `iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff`,
  `sliceInsert_finThree_sup_subrankComplementSpace_eq_top_iff`.
- **Generic full row rank**: `hasUniqueRowMonomial_projSymbolicMatrix_of_crossOutSeq`,
  `hasUniqueRowMonomial_projSymbolicMatrix_of_bound`, `ProjVarFin`, `supermegatheorem_projMatrix`,
  `supermegatheorem_subrankComplement`, `supertheorem_projMatrix`, `supertheorem_subrankComplement`.
- **Column-padding full column rank**: `exists_projMatrix_rank_eq_card_col`,
  `dense_projMatrix_rank_eq_card_col`.
- **Worked 24 × 24 example**: `card_goodTuple_three_four`, `card_projCol_three_four`,
  `occCount_projSymbolicMatrix_finThree`, `occCount_projSymbolicMatrix_exampleFour`, `mkVar4`,
  `crossedOutExampleSeq`, `hasUniqueRowMonomial_crossedOutExample`, `rank_projMatrix_exampleFour`.

## Source correspondence

- `W_r` (`212–214`), `W_r^{(k)}` (`552`): `goodTupleToFin`, `subrankComplementSpace`,
  `finrank_subrankComplementSpace`, `finrank_subrankComplementSpace_eq`.
- `\mathcal{X}[t]` (`215–216`, `557`): `sliceEmbed`, `sliceInsert`, `sliceInsert_span`,
  `mem_sliceInsert_iff_piTensorProduct`, `mem_sliceInsert_finThree_iff`.
- `Definition \ref{matrix}` (`235–245`), `Lemma \ref{transfer}` (`249–278`),
  `Lemma \ref{transfergen}` (`561–571`): `projSymbolicMatrix`, `projMatrix`,
  `finrank_iSup_sliceInsert_sup_subrankComplementSpace`,
  `iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff`,
  `sliceInsert_finThree_sup_subrankComplementSpace_eq_top_iff`.
- `Theorem \ref{supertheorem}` (`470–494`), `Theorem \ref{supermegatheorem}` (`596–604`):
  `supermegatheorem_projMatrix`, `supermegatheorem_subrankComplement`, `supertheorem_projMatrix`,
  `supertheorem_subrankComplement`.
- `Theorem \ref{dimension}` (`631–640`): `exists_projMatrix_rank_eq_card_col`,
  `dense_projMatrix_rank_eq_card_col`.
- `Example \ref{matrix4}` (`291–298`), `Example \ref{crossed_out_matrix}` (`519–530`):
  `occCount_projSymbolicMatrix_finThree`, `occCount_projSymbolicMatrix_exampleFour`,
  `crossedOutExampleSeq`, `hasUniqueRowMonomial_crossedOutExample`, `rank_projMatrix_exampleFour`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped TensorProduct

namespace Arxiv240807550

/-! ### Complement subspace `W_r^{(k)}` and slice-insertion subspaces `\mathcal{X}[t]` -/

section Subspaces

/-- Canonical coordinate embedding of a good tuple `p : GoodTuple k r` (when `[NeZero r]`)
into `Fin k → Fin r`, via `ZMod.val`. -/
def goodTupleToFin (k r : ℕ) [NeZero r] (p : GoodTuple k r) : Fin k → Fin r :=
  fun t ↦ ⟨(p.1 t).val, ZMod.val_lt _⟩

@[simp, grind =]
theorem goodTupleToFin_apply (k r : ℕ) [NeZero r] (p : GoodTuple k r) (t : Fin k) :
    goodTupleToFin k r p t = ⟨(p.1 t).val, ZMod.val_lt _⟩ := rfl

/-- `goodTupleToFin k r` is injective whenever `[NeZero r]`. -/
theorem goodTupleToFin_injective (k r : ℕ) [NeZero r] :
    Function.Injective (goodTupleToFin k r) := fun _ _ hpq ↦
  Subtype.ext <| funext fun t ↦ ZMod.val_injective r (congrArg Fin.val (congrFun hpq t))

/-- Complement subspace `W_r^{(k)} ≤ (Fin k → Fin r) → K`: tensors vanishing on all good-tuple
coordinates `goodTupleToFin k r p` when `0 < r`, and `⊤` when `r = 0`. -/
def subrankComplementSpace (K : Type*) [Field K] (k r : ℕ) :
    Submodule K ((Fin k → Fin r) → K) :=
  if hr : r = 0 then ⊤
  else
    let _ : NeZero r := ⟨hr⟩
    { carrier := {T | ∀ p : GoodTuple k r, T (goodTupleToFin k r p) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun hx hy p ↦ by simp [hx p, hy p]
      smul_mem' := fun c _ hx p ↦ by simp [hx p] }

@[simp]
theorem subrankComplementSpace_zero (K : Type*) [Field K] (k : ℕ) :
    subrankComplementSpace K k 0 = ⊤ := dite_eq_left rfl

@[simp, grind =]
theorem mem_subrankComplementSpace_iff (K : Type*) [Field K] {k r : ℕ} [NeZero r]
    (T : (Fin k → Fin r) → K) :
    T ∈ subrankComplementSpace K k r ↔ ∀ p : GoodTuple k r, T (goodTupleToFin k r p) = 0 := by
  simp [subrankComplementSpace, NeZero.ne r]

private def goodTupleRestrictLinearMap (K : Type*) [Field K] (k r : ℕ) [NeZero r] :
    ((Fin k → Fin r) → K) →ₗ[K] (GoodTuple k r → K) where
  toFun T p := T (goodTupleToFin k r p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ker_goodTupleRestrictLinearMap (K : Type*) [Field K] (k r : ℕ) [NeZero r] :
    LinearMap.ker (goodTupleRestrictLinearMap K k r) = subrankComplementSpace K k r := by
  ext T; simp [goodTupleRestrictLinearMap, funext_iff]

private theorem surjective_goodTupleRestrictLinearMap (K : Type*) [Field K] (k r : ℕ) [NeZero r] :
    Function.Surjective (goodTupleRestrictLinearMap K k r) := fun f ↦ by
  classical
  refine ⟨fun x ↦ if h : ∃ p, goodTupleToFin k r p = x then f h.choose else 0, funext fun p ↦ ?_⟩
  have hex : ∃ q, goodTupleToFin k r q = goodTupleToFin k r p := ⟨p, rfl⟩
  simp only [goodTupleRestrictLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hex, ↓reduceDIte]
  rw [goodTupleToFin_injective k r hex.choose_spec]

/-- Exact dimension `r^k - |P_r^{(k)}|` of `subrankComplementSpace K k r` when `[NeZero r]`. -/
theorem finrank_subrankComplementSpace (K : Type*) [Field K] (k r : ℕ) [NeZero r] :
    Module.finrank K (subrankComplementSpace K k r) = r ^ k - Fintype.card (GoodTuple k r) := by
  have hrn := (goodTupleRestrictLinearMap K k r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (surjective_goodTupleRestrictLinearMap K k r),
    ker_goodTupleRestrictLinearMap, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hrn
  omega

/-- For `3 ≤ k` and any `r : ℕ` (including `r = 0`),
`Module.finrank K (subrankComplementSpace K k r) = k * r ^ 2 - (k - 1) * r`. -/
theorem finrank_subrankComplementSpace_eq (K : Type*) [Field K] {k r : ℕ} (hk : 3 ≤ k) :
    Module.finrank K (subrankComplementSpace K k r) = k * r ^ 2 - (k - 1) * r := by
  rcases eq_or_ne r 0 with rfl | hr
  · have : IsEmpty (Fin k → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, by omega⟩)⟩
    rw [subrankComplementSpace_zero, finrank_top, Module.finrank_pi, Fintype.card_eq_zero]; simp
  · have _ : NeZero r := ⟨hr⟩
    rw [finrank_subrankComplementSpace]; have hadd := card_goodTuple_add k r hk; omega

/-- Witness showing `subrankComplementSpace K 3 3` is a proper nontrivial subspace:
`Pi.single ![0, 0, 0] 1` belongs to it while `Pi.single ![0, 1, 2] 1` does not. -/
theorem exists_mem_and_notMem_subrankComplementSpace (K : Type*) [Field K] :
    (∃ T ∈ subrankComplementSpace K 3 3, T ≠ 0) ∧
      ∃ T : (Fin 3 → Fin 3) → K, T ∉ subrankComplementSpace K 3 3 := by
  classical
  let z₀ : Fin 3 → Fin 3 := fun _ ↦ 0
  let z₁ : Fin 3 → Fin 3 := fun i ↦ ⟨i.val, i.isLt⟩
  refine ⟨⟨Pi.single z₀ (1 : K), ?_,
      fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h z₀)⟩,
    ⟨Pi.single z₁ (1 : K), fun h ↦ ?_⟩⟩
  · rw [mem_subrankComplementSpace_iff]; intro p
    by_cases h : goodTupleToFin 3 3 p = z₀
    · exfalso
      have hp0 : p.1 0 = 0 := by
        simpa [z₀] using congrArg (fun z : Fin 3 ↦ (z.val : ZMod 3)) (congrFun h 0)
      have hp1 : p.1 1 = 0 := by
        simpa [z₀] using congrArg (fun z : Fin 3 ↦ (z.val : ZMod 3)) (congrFun h 1)
      exact ((isGoodTuple_finThree_iff 3 p.1).1 p.2).1 (hp0.trans hp1.symm)
    · simp [Pi.single_eq_of_ne h]
  · let p : GoodTuple 3 3 := ⟨![0, 1, 2], (isGoodTuple_finThree_iff 3 _).2 (by decide)⟩
    have hgood : goodTupleToFin 3 3 p = z₁ := by ext i; fin_cases i <;> rfl
    have h0 := (mem_subrankComplementSpace_iff K _).1 h p
    rw [hgood, Pi.single_eq_same] at h0; exact one_ne_zero h0

private theorem subtypeNeLift_const_self {α : Type*} {k : ℕ} (t : Fin k)
    (u : {j : Fin k // j ≠ t} → α) (m : α) :
    Function.subtypeNeLift (M := fun _ ↦ α) t u m t = m :=
  Function.subtypeNeLift_self (M := fun _ ↦ α) t u m

private theorem subtypeNeLift_const_of_ne {α : Type*} {k : ℕ} (t : Fin k)
    (u : {j : Fin k // j ≠ t} → α) (m : α) {i : Fin k} (hi : i ≠ t) :
    Function.subtypeNeLift (M := fun _ ↦ α) t u m i = u ⟨i, hi⟩ :=
  Function.subtypeNeLift_of_neq (M := fun _ ↦ α) t u m i hi

/-- Linear embedding placing a complementary slice `x : ({j : Fin k // j ≠ t} → Fin r) → K`
into coordinate slice `m : Fin r` along direction `t : Fin k`. -/
def sliceEmbed (K : Type*) [Field K] {k r : ℕ} (t : Fin k) (m : Fin r) :
    (({j : Fin k // j ≠ t} → Fin r) → K) →ₗ[K] ((Fin k → Fin r) → K) where
  toFun x y := if y t = m then x (fun j ↦ y j.1) else 0
  map_add' x₁ x₂ := by ext y; by_cases h : y t = m <;> simp [h]
  map_smul' c x := by ext y; by_cases h : y t = m <;> simp [h]

@[simp, grind =]
theorem sliceEmbed_apply (K : Type*) [Field K] {k r : ℕ} (t : Fin k) (m : Fin r)
    (x : ({j : Fin k // j ≠ t} → Fin r) → K) (y : Fin k → Fin r) :
    sliceEmbed K t m x y = if y t = m then x (fun j ↦ y j.1) else 0 := rfl

@[grind =]
theorem sliceEmbed_subtypeNeLift_self (K : Type*) [Field K] {k r : ℕ} (t : Fin k) (m : Fin r)
    (x : ({j : Fin k // j ≠ t} → Fin r) → K) (u : {j : Fin k // j ≠ t} → Fin r) :
    sliceEmbed K t m x (Function.subtypeNeLift (M := fun _ ↦ Fin r) t u m) = x u := by
  simp only [sliceEmbed_apply, subtypeNeLift_const_self, ↓reduceIte]
  congr 1; funext j; exact subtypeNeLift_const_of_ne t u m j.2

theorem sliceEmbed_subtypeNeLift_ne (K : Type*) [Field K] {k r : ℕ} (t : Fin k) {m m' : Fin r}
    (hm : m' ≠ m) (x : ({j : Fin k // j ≠ t} → Fin r) → K)
    (u : {j : Fin k // j ≠ t} → Fin r) :
    sliceEmbed K t m x (Function.subtypeNeLift (M := fun _ ↦ Fin r) t u m') = 0 := by
  simp [sliceEmbed_apply, hm]

private theorem sum_sliceEmbed_eq (K : Type*) [Field K] {k r : ℕ} (t : Fin k)
    (T : (Fin k → Fin r) → K) :
    (∑ m : Fin r, sliceEmbed K t m (fun u ↦ T (Function.subtypeNeLift t u m))) = T := by
  ext y
  rw [Finset.sum_apply, Finset.sum_eq_single (y t)
    (fun m _ hm ↦ by simp [Ne.symm hm]) (fun hy ↦ absurd (Finset.mem_univ _) hy)]
  simp only [sliceEmbed_apply, ↓reduceIte]; congr 1; funext i
  by_cases hi : i = t
  · subst hi; exact subtypeNeLift_const_self i (fun j ↦ y j.1) (y i)
  · exact subtypeNeLift_const_of_ne t (fun j ↦ y j.1) (y t) hi

/-- Slice-insertion subspace `\mathcal{X}[t] ≤ (Fin k → Fin r) → K`: tensors all of whose
`t`-slices `u ↦ T (Function.subtypeNeLift t u m)` lie in `X`. -/
def sliceInsert (K : Type*) [Field K] {k r : ℕ} (t : Fin k)
    (X : Submodule K (({j : Fin k // j ≠ t} → Fin r) → K)) :
    Submodule K ((Fin k → Fin r) → K) where
  carrier := {T | ∀ m : Fin r, (fun u ↦ T (Function.subtypeNeLift t u m)) ∈ X}
  zero_mem' _ := X.zero_mem
  add_mem' hx hy m := X.add_mem (hx m) (hy m)
  smul_mem' c _ hx m := X.smul_mem c (hx m)

@[simp, grind =]
theorem mem_sliceInsert_iff (K : Type*) [Field K] {k r : ℕ} (t : Fin k)
    (X : Submodule K (({j : Fin k // j ≠ t} → Fin r) → K)) (T : (Fin k → Fin r) → K) :
    T ∈ sliceInsert K t X ↔ ∀ m : Fin r, (fun u ↦ T (Function.subtypeNeLift t u m)) ∈ X := Iff.rfl

theorem sliceInsert_eq_iSup_map (K : Type*) [Field K] {k r : ℕ} (t : Fin k)
    (X : Submodule K (({j : Fin k // j ≠ t} → Fin r) → K)) :
    sliceInsert K t X = ⨆ m : Fin r, X.map (sliceEmbed K t m) := by
  refine le_antisymm (fun T hT ↦ ?_) (iSup_le fun m ↦ ?_)
  · rw [← sum_sliceEmbed_eq K t T]
    exact Submodule.sum_mem _ fun m _ ↦ le_iSup (fun m ↦ X.map (sliceEmbed K t m)) m
      ⟨fun u ↦ T (Function.subtypeNeLift t u m), hT m, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ m'
    by_cases hm : m' = m
    · subst hm
      rw [show (fun u ↦ sliceEmbed K t m' x (Function.subtypeNeLift t u m')) = x from
        funext fun u ↦ sliceEmbed_subtypeNeLift_self K t m' x u]
      exact hx
    · rw [show (fun u ↦ sliceEmbed K t m x (Function.subtypeNeLift t u m')) = 0 from
        funext fun u ↦ sliceEmbed_subtypeNeLift_ne K t hm x u]
      exact X.zero_mem

/-- Spanning generators of `sliceInsert K t (Submodule.span K S)`. -/
theorem sliceInsert_span (K : Type*) [Field K] {k r : ℕ} (t : Fin k)
    (S : Set (({j : Fin k // j ≠ t} → Fin r) → K)) :
    sliceInsert K t (Submodule.span K S) =
      Submodule.span K {T | ∃ (m : Fin r), ∃ x ∈ S, T = sliceEmbed K t m x} := by
  rw [sliceInsert_eq_iSup_map]; simp_rw [Submodule.map_span]
  rw [← Submodule.span_iUnion]; congr 1; ext T; simp [eq_comm]

/-- Indexed generator version of `sliceInsert_span`. -/
theorem sliceInsert_span_range (K : Type*) [Field K] {k r : ℕ} (t : Fin k) {ι : Type*}
    (a : ι → ({j : Fin k // j ≠ t} → Fin r) → K) :
    sliceInsert K t (Submodule.span K (Set.range a)) =
      Submodule.span K (Set.range fun p : Fin r × ι ↦ sliceEmbed K t p.1 (a p.2)) := by
  rw [sliceInsert_span]; congr 1; ext T; simp [Prod.exists, eq_comm]

private theorem piFunEquiv_singleSlotInsertEquiv_tmul_aux (K : Type*) [Field K] {k r : ℕ}
    (t : Fin k) (f : Fin r → K) (z : ⨂[K] _ : ↑({t}ᶜ : Set (Fin k)), (Fin r → K))
    (y : Fin k → Fin r) :
    PiTensorProduct.piFunEquiv (R := K) (fun _ : Fin k ↦ Fin r)
        (PiTensorProduct.singleSlotInsertEquiv K (fun _ : Fin k ↦ (Fin r → K)) t (f ⊗ₜ[K] z)) y =
      f (y t) * PiTensorProduct.piFunEquiv (R := K)
        (fun _ : ↑({t}ᶜ : Set (Fin k)) ↦ Fin r) z (fun j ↦ y j.1) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c g =>
    rw [TensorProduct.tmul_smul, map_smul, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, PiTensorProduct.singleSlotInsertEquiv_tmul_tprod,
      PiTensorProduct.piFunEquiv_tprod_apply, PiTensorProduct.piFunEquiv_tprod_apply]
    let g' : {j : Fin k // j ≠ t} → Fin r → K := fun j ↦ g ⟨j.1, j.2⟩
    have hg' : Function.subtypeNeLift (M := fun _ ↦ Fin r → K) t g f =
        Function.subtypeNeLift (M := fun _ ↦ Fin r → K) t g' f := rfl
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun i ↦ Function.subtypeNeLift (M := fun _ ↦ Fin r → K) t g' f i (y i)) (Finset.mem_univ t)
    have hrest : (∏ i ∈ Finset.univ.erase t,
          Function.subtypeNeLift (M := fun _ ↦ Fin r → K) t g' f i (y i)) =
        ∏ j : ↑({t}ᶜ : Set (Fin k)), g j (y j.1) :=
      (Finset.prod_bij (fun (j : ↑({t}ᶜ : Set (Fin k))) _ ↦ j.1)
        (fun j _ ↦ Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.1 hi).1⟩, Finset.mem_univ _, rfl⟩)
        (fun j _ ↦ congrFun (Function.subtypeNeLift_of_neq
          (M := fun _ ↦ Fin r → K) t g' f j.1 j.2).symm (y j.1))).symm
    rw [hg', ← hsplit, Function.subtypeNeLift_self, hrest]; ring
  | add w₁ w₂ hw₁ hw₂ =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hw₁, hw₂]
    ring

private theorem piFunEquiv_singleSlotInsertEquiv_tmul (K : Type*) [Field K] {k r : ℕ}
    (t : Fin k) (f : Fin r → K) (z : ⨂[K] _ : {j : Fin k // j ≠ t}, (Fin r → K))
    (y : Fin k → Fin r) :
    PiTensorProduct.piFunEquiv (R := K) (fun _ : Fin k ↦ Fin r)
        (PiTensorProduct.singleSlotInsertEquiv K (fun _ : Fin k ↦ (Fin r → K)) t (f ⊗ₜ[K] z)) y =
      f (y t) * PiTensorProduct.piFunEquiv (R := K) (fun _ : {j : Fin k // j ≠ t} ↦ Fin r) z
        (fun j ↦ y j.1) :=
  piFunEquiv_singleSlotInsertEquiv_tmul_aux K t f z y

/-- Bridge between `sliceInsert K t X` and `PiTensorProduct.singleSlotInsertEquiv` via
`PiTensorProduct.piFunEquiv`: `T ∈ sliceInsert K t X` iff `(piFunEquiv _).symm T` lies in the
image of `(Fin r → K) ⊗[K] X'` under `singleSlotInsertEquiv`. -/
theorem mem_sliceInsert_iff_piTensorProduct (K : Type*) [Field K] {k r : ℕ} (t : Fin k)
    (X : Submodule K (({j : Fin k // j ≠ t} → Fin r) → K)) (T : (Fin k → Fin r) → K) :
    T ∈ sliceInsert K t X ↔
      (PiTensorProduct.piFunEquiv (R := K) (fun _ : Fin k ↦ Fin r)).symm T ∈
        LinearMap.range
          ((PiTensorProduct.singleSlotInsertEquiv K (fun _ : Fin k ↦ (Fin r → K)) t).toLinearMap
            ∘ₗ TensorProduct.map LinearMap.id
              (X.comap (PiTensorProduct.piFunEquiv (R := K)
                (fun _ : {j : Fin k // j ≠ t} ↦ Fin r)).toLinearMap).subtype) := by
  classical
  let E := PiTensorProduct.piFunEquiv (R := K) (fun _ : Fin k ↦ Fin r)
  let Ec := PiTensorProduct.piFunEquiv (R := K) (fun _ : {j : Fin k // j ≠ t} ↦ Fin r)
  let X' := X.comap Ec.toLinearMap
  constructor
  · intro hT
    have hsum : ∑ m : Fin r,
        PiTensorProduct.singleSlotInsertEquiv K (fun _ : Fin k ↦ (Fin r → K)) t
          (Pi.single m (1 : K) ⊗ₜ[K] Ec.symm (fun u ↦ T (Function.subtypeNeLift t u m))) =
        E.symm T := by
      apply E.injective; rw [map_sum, LinearEquiv.apply_symm_apply]
      conv_rhs => rw [← sum_sliceEmbed_eq K t T]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ext y
      rw [piFunEquiv_singleSlotInsertEquiv_tmul, Ec.apply_symm_apply]
      by_cases hy : y t = m <;> simp [hy, sliceEmbed_apply]
    rw [← hsum]
    refine Submodule.sum_mem _ fun m _ ↦ ⟨Pi.single m 1 ⊗ₜ[K] ⟨Ec.symm _, ?_⟩, rfl⟩
    change Ec (Ec.symm _) ∈ X; rw [Ec.apply_symm_apply]; exact hT m
  · let Φ : (Fin r → K) ⊗[K] X' →ₗ[K] (Fin k → Fin r) → K :=
      E.toLinearMap ∘ₗ
        ((PiTensorProduct.singleSlotInsertEquiv K (fun _ : Fin k ↦ (Fin r → K)) t).toLinearMap
          ∘ₗ TensorProduct.map LinearMap.id X'.subtype)
    have hmem : ∀ z : (Fin r → K) ⊗[K] X', ∀ m : Fin r,
        (fun u : {j : Fin k // j ≠ t} → Fin r ↦ Φ z (Function.subtypeNeLift t u m)) ∈ X := by
      intro z; induction z using TensorProduct.inductionOn with
      | tmul f w =>
        intro m
        have heq : (fun u ↦ Φ (f ⊗ₜ[K] w) (Function.subtypeNeLift t u m)) = f m • Ec w.1 := by
          ext u; change E (PiTensorProduct.singleSlotInsertEquiv K _ t (f ⊗ₜ[K] w.1)) _ = _
          rw [piFunEquiv_singleSlotInsertEquiv_tmul, subtypeNeLift_const_self]
          exact congrArg (fun v ↦ f m * Ec w.1 v)
            (funext fun j ↦ subtypeNeLift_const_of_ne t u m j.2)
        rw [heq]; exact X.smul_mem (f m) w.2
      | add z₁ z₂ hz₁ hz₂ =>
        intro m
        have hadd : (fun u ↦ Φ (z₁ + z₂) (Function.subtypeNeLift t u m)) =
            (fun u ↦ Φ z₁ (Function.subtypeNeLift t u m)) +
            (fun u ↦ Φ z₂ (Function.subtypeNeLift t u m)) := by ext u; simp [map_add]
        rw [hadd]; exact X.add_mem (hz₁ m) (hz₂ m)
    rintro ⟨z, hz⟩ m
    have hz' := congrArg E hz; rw [E.apply_symm_apply] at hz'
    rw [← hz']; exact hmem z m

/-- Explicit `k = 3` slice characterization for `X₁[1]`, `X₂[2]`, `X₃[3]`. -/
theorem mem_sliceInsert_finThree_iff (K : Type*) [Field K] {r : ℕ} (t : Fin 3)
    (X : Submodule K (({j : Fin 3 // j ≠ t} → Fin r) → K)) (T : (Fin 3 → Fin r) → K) :
    T ∈ sliceInsert K t X ↔
      match t with
      | 0 => ∀ i : Fin r, (fun u ↦ T ![i, u ⟨1, by decide⟩, u ⟨2, by decide⟩]) ∈ X
      | 1 => ∀ j : Fin r, (fun u ↦ T ![u ⟨0, by decide⟩, j, u ⟨2, by decide⟩]) ∈ X
      | 2 => ∀ k : Fin r, (fun u ↦ T ![u ⟨0, by decide⟩, u ⟨1, by decide⟩, k]) ∈ X := by
  fin_cases t <;> dsimp only <;> rw [mem_sliceInsert_iff] <;> refine forall_congr' fun m ↦ ?_ <;>
    exact iff_of_eq (congrArg (· ∈ X) (funext fun u ↦ congrArg T (funext fun i ↦ by
      fin_cases i <;> simp [subtypeNeLift_const_of_ne])))

end Subspaces

/-! ### Projection matrix `projMatrix` and `Lemma \ref{transfer}` / `Lemma \ref{transfergen}` -/

section Transfer

/-- Symbolic projection matrix `M₀` with entries in `Option (ProjVar k r n)`. -/
def projSymbolicMatrix (k r : ℕ) (n : Fin k → ℕ) :
    Matrix (GoodTuple k r) (ProjCol k r n) (Option (ProjVar k r n)) := Matrix.of projEntry

theorem projSymbolicMatrix_def (k r : ℕ) (n : Fin k → ℕ) :
    projSymbolicMatrix k r n = Matrix.of projEntry := rfl

@[simp, grind =]
theorem projSymbolicMatrix_apply (k r : ℕ) (n : Fin k → ℕ) (p : GoodTuple k r)
    (c : ProjCol k r n) : projSymbolicMatrix k r n p c = projEntry p c := rfl

/-- No variable appears more than once in any row or any column of `projSymbolicMatrix k r n`. -/
theorem noRepeatInRowCol_projSymbolicMatrix (k r : ℕ) (n : Fin k → ℕ) :
    NoRepeatInRowCol (projSymbolicMatrix k r n) :=
  ⟨fun _ _ _ _ h₁ h₂ ↦ projEntry_col_inj h₁ h₂, fun _ _ _ _ h₁ h₂ ↦ projEntry_row_inj h₁ h₂⟩

/-- Evaluated projection matrix `M` over `K` associated to a slice valuation `a`. -/
def projMatrix (K : Type*) [Zero K] (k r : ℕ) (n : Fin k → ℕ) (a : ProjVar k r n → K) :
    Matrix (GoodTuple k r) (ProjCol k r n) K := evalMatrix K (projSymbolicMatrix k r n) a

theorem projMatrix_def (K : Type*) [Zero K] (k r : ℕ) (n : Fin k → ℕ) (a : ProjVar k r n → K) :
    projMatrix K k r n a = evalMatrix K (projSymbolicMatrix k r n) a := rfl

@[simp, grind =]
theorem projMatrix_apply (K : Type*) [Zero K] (k r : ℕ) (n : Fin k → ℕ) (a : ProjVar k r n → K)
    (p : GoodTuple k r) (c : ProjCol k r n) :
    projMatrix K k r n a p c =
      if p.1 c.1 = c.2.1 then a ⟨c.1, c.2.2, fun j ↦ p.1 j.1⟩ else 0 := by
  by_cases h : p.1 c.1 = c.2.1
  · simp [projMatrix, h, (projEntry_eq_some_iff p c _).2 ⟨h, rfl⟩]
  · cases h' : projEntry p c with
    | none => simp [projMatrix, h, h']
    | some v => exact absurd ((projEntry_eq_some_iff p c v).1 h').1 h

/-- Exact dimension/rank identity relating `(⨆ t, sliceInsert K t (X t)) ⊔ W_r^{(k)}` and
`(projMatrix K k r n aFlat).rank` when `[NeZero r]`. -/
theorem finrank_iSup_sliceInsert_sup_subrankComplementSpace (K : Type*) [Field K] {k r : ℕ}
    [NeZero r] (n : Fin k → ℕ)
    (a : ∀ t : Fin k, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K) :
    let X : ∀ t : Fin k, Submodule K (({j : Fin k // j ≠ t} → Fin r) → K) :=
      fun t ↦ Submodule.span K (Set.range (a t))
    let aFlat : ProjVar k r n → K :=
      fun ⟨t, s, v⟩ ↦ a t s (fun j ↦ ⟨(v j).val, ZMod.val_lt _⟩)
    Module.finrank K ↥((⨆ t : Fin k, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r) =
      Module.finrank K (subrankComplementSpace K k r) + (projMatrix K k r n aFlat).rank := by
  intro X aFlat
  let S : Submodule K ((Fin k → Fin r) → K) := ⨆ t : Fin k, sliceInsert K t (X t)
  let W : Submodule K ((Fin k → Fin r) → K) := subrankComplementSpace K k r
  let res := goodTupleRestrictLinearMap K k r
  have hker_res : LinearMap.ker res = W := ker_goodTupleRestrictLinearMap K k r
  have hfin_ker :
      Module.finrank K (LinearMap.ker (res.domRestrict (S ⊔ W))) = Module.finrank K W := by
    rw [LinearMap.ker_domRestrict, hker_res]
    exact (Submodule.comapSubtypeEquivOfLe (le_sup_right : W ≤ S ⊔ W)).finrank_eq
  have hWbot : Submodule.map res W = ⊥ := (Submodule.eq_bot_iff _).2 fun y ⟨x, hx, hxy⟩ ↦
    hxy ▸ by rw [← LinearMap.mem_ker, hker_res]; exact hx
  have hmap_S :
      Submodule.map res S = Submodule.span K (Set.range (projMatrix K k r n aFlat).col) := by
    have hS_span : S = Submodule.span K (Set.range fun c : ProjCol k r n ↦
        sliceEmbed K c.1 ⟨c.2.1.val, ZMod.val_lt _⟩ (a c.1 c.2.2)) := by
      simp_rw [S, X, sliceInsert_span_range]; rw [← Submodule.span_iUnion]; congr 1; ext T
      simp only [Set.mem_iUnion, Set.mem_range]; constructor
      · rintro ⟨t, ⟨m, s⟩, rfl⟩
        exact ⟨⟨t, (m.val : ZMod r), s⟩, by congr 2; ext; simp [Nat.mod_eq_of_lt m.isLt]⟩
      · rintro ⟨⟨t, m, s⟩, rfl⟩; exact ⟨t, ⟨⟨m.val, ZMod.val_lt _⟩, s⟩, rfl⟩
    rw [hS_span, LinearMap.map_span, ← Set.range_comp]
    congr 1; refine congrArg Set.range (funext fun ⟨t, m, s⟩ ↦ funext fun p ↦ ?_)
    simp only [Function.comp_apply, res, goodTupleRestrictLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, sliceEmbed_apply, goodTupleToFin_apply, Matrix.col_apply, projMatrix_apply,
      aFlat]
    have hcond : (⟨(p.1 t).val, ZMod.val_lt _⟩ : Fin r) = ⟨m.val, ZMod.val_lt _⟩ ↔ p.1 t = m :=
      ⟨fun h ↦ ZMod.val_injective r (congrArg Fin.val h), fun h ↦ by simp [h]⟩
    by_cases h1 : p.1 t = m <;> simp [h1, mt hcond.1]
  have hrn := (res.domRestrict (S ⊔ W)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_sup, hWbot, sup_bot_eq, hmap_S,
    ← Matrix.rank_eq_finrank_span_cols, hfin_ker, add_comm] at hrn
  exact hrn.symm

/-- Equivalence between generation of `(Fin k → Fin r) → K` by `(⨆ t, sliceInsert K t (X t))`
together with `subrankComplementSpace K k r` and full row rank of `projMatrix K k r n aFlat`
(equivalently surjectivity of `mulVec`). -/
theorem iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff (K : Type*) [Field K] {k r : ℕ}
    [NeZero r] (n : Fin k → ℕ)
    (a : ∀ t : Fin k, Fin (n t - r) → ({j : Fin k // j ≠ t} → Fin r) → K) :
    let X : ∀ t : Fin k, Submodule K (({j : Fin k // j ≠ t} → Fin r) → K) :=
      fun t ↦ Submodule.span K (Set.range (a t))
    let aFlat : ProjVar k r n → K :=
      fun ⟨t, s, v⟩ ↦ a t s (fun j ↦ ⟨(v j).val, ZMod.val_lt _⟩)
    ((⨆ t : Fin k, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r = ⊤ ↔
        (projMatrix K k r n aFlat).rank = Fintype.card (GoodTuple k r)) ∧
      ((⨆ t : Fin k, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r = ⊤ ↔
        (projMatrix K k r n aFlat).mulVec.Surjective) := by
  intro X aFlat
  set S := (⨆ t : Fin k, sliceInsert K t (X t)) ⊔ subrankComplementSpace K k r
  have hfin := finrank_iSup_sliceInsert_sup_subrankComplementSpace K n a
  change Module.finrank K ↥S =
    Module.finrank K (subrankComplementSpace K k r) + (projMatrix K k r n aFlat).rank at hfin
  have hW := finrank_subrankComplementSpace K k r
  have hcard_le : Fintype.card (GoodTuple k r) ≤ r ^ k := by
    simpa [Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective _ (goodTupleToFin_injective k r)
  have hrank_le : (projMatrix K k r n aFlat).rank ≤ Fintype.card (GoodTuple k r) :=
    Matrix.rank_le_card_height _
  have htop_iff : S = ⊤ ↔ Module.finrank K ↥S = r ^ k :=
    ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin], fun h ↦ Submodule.eq_top_of_finrank_eq
      (by rw [h, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])⟩
  have h1 : S = ⊤ ↔ (projMatrix K k r n aFlat).rank = Fintype.card (GoodTuple k r) := by
    rw [htop_iff, hfin, hW]; exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  exact ⟨h1, h1.trans Matrix.mulVec_surjective_iff_rank_eq_card.symm⟩

private theorem iSup_finThree_eq {α : Type*} [CompleteLattice α] (f : Fin 3 → α) :
    (⨆ t : Fin 3, f t) = f 0 ⊔ f 1 ⊔ f 2 :=
  le_antisymm
    (iSup_le fun t ↦ by fin_cases t <;> simp [le_sup_of_le_left, le_sup_left, le_sup_right])
    (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))

/-- Three-tensor specialization (`k = 3`) of
`iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff`. -/
theorem sliceInsert_finThree_sup_subrankComplementSpace_eq_top_iff (K : Type*) [Field K] {r : ℕ}
    [NeZero r] (n : Fin 3 → ℕ)
    (a : ∀ t : Fin 3, Fin (n t - r) → ({j : Fin 3 // j ≠ t} → Fin r) → K) :
    let X : ∀ t : Fin 3, Submodule K (({j : Fin 3 // j ≠ t} → Fin r) → K) :=
      fun t ↦ Submodule.span K (Set.range (a t))
    let aFlat : ProjVar 3 r n → K :=
      fun ⟨t, s, v⟩ ↦ a t s (fun j ↦ ⟨(v j).val, ZMod.val_lt _⟩)
    (sliceInsert K 0 (X 0) ⊔ sliceInsert K 1 (X 1) ⊔ sliceInsert K 2 (X 2) ⊔
        subrankComplementSpace K 3 r = ⊤ ↔
      (projMatrix K 3 r n aFlat).rank = r * (r - 1) * (r - 2)) ∧
    (sliceInsert K 0 (X 0) ⊔ sliceInsert K 1 (X 1) ⊔ sliceInsert K 2 (X 2) ⊔
        subrankComplementSpace K 3 r = ⊤ ↔
      (projMatrix K 3 r n aFlat).mulVec.Surjective) := by
  intro X aFlat; have h := iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff K n a
  dsimp only at h
  rwa [iSup_finThree_eq (fun t ↦ sliceInsert K t (X t)), card_goodTuple_finThree r] at h

end Transfer

/-! ### `Theorem \ref{supermegatheorem}` & `Theorem \ref{supertheorem}` -/

section Supermegatheorem

private theorem crossOutStep_projSymbolicMatrix_eq (k r : ℕ) (n : Fin k → ℕ)
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) (v : ProjVar k r n) :
    crossOutStep (projSymbolicMatrix k r n) st v = projCrossOutStep st v := by
  refine Prod.ext (Finset.ext fun p ↦ ?_) (Finset.ext fun c ↦ ?_)
  · rw [mem_fst_crossOutStep_iff, fst_projCrossOutStep, Finset.mem_sdiff, mem_occRows_iff]
    simp only [projSymbolicMatrix_apply, not_and, not_exists]
    exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun _ c hc hm ↦ h c hc hm⟩,
      fun ⟨hp, h⟩ ↦ ⟨hp, fun c hc hm ↦ h hp c hc hm⟩⟩
  · rw [mem_snd_crossOutStep_iff, snd_projCrossOutStep, Finset.mem_sdiff, mem_occCols_iff]
    simp only [projSymbolicMatrix_apply, not_and, not_exists]
    exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun _ p hp hm ↦ h p hp hm⟩,
      fun ⟨hc, h⟩ ↦ ⟨hc, fun p hp hm ↦ h hc p hp hm⟩⟩

private theorem foldl_crossOutStep_eq_crossOutSeq (k r : ℕ) (n : Fin k → ℕ)
    (st : Finset (GoodTuple k r) × Finset (ProjCol k r n)) (vs : List (ProjVar k r n)) :
    vs.foldl (crossOutStep (projSymbolicMatrix k r n)) st = crossOutSeq st vs := by
  induction vs generalizing st with
  | nil => rfl
  | cons v vs ih => rw [List.foldl_cons, crossOutSeq_cons, crossOutStep_projSymbolicMatrix_eq, ih]

/-- Any duplicate-free `OrbitsAndBlocks.crossOutSeq` witness crossing out all rows produces a
`HasUniqueRowMonomial` witness for `projSymbolicMatrix k r n`. -/
theorem hasUniqueRowMonomial_projSymbolicMatrix_of_crossOutSeq {k r : ℕ} [NeZero r]
    {n : Fin k → ℕ} {vs : List (ProjVar k r n)} (hnodup : vs.Nodup)
    (hempty : (crossOutSeq (Finset.univ, Finset.univ) vs).1 = ∅) :
    HasUniqueRowMonomial (projSymbolicMatrix k r n)
      (crossOutExponents (projSymbolicMatrix k r n) (Finset.univ, Finset.univ) vs) :=
  hasUniqueRowMonomial_of_crossOutWitness (noRepeatInRowCol_projSymbolicMatrix k r n)
    (crossOutWitness_crossOutExponents _ _ vs hnodup
      (by rwa [foldl_crossOutStep_eq_crossOutSeq]))

/-- Existence of a unique row monomial for `projSymbolicMatrix k r n` under the dimension bound
`r^(k-1) + (k - 1) ≤ ∑ t, n t`. -/
theorem hasUniqueRowMonomial_projSymbolicMatrix_of_bound {k r : ℕ} [NeZero r] (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ t : Fin k, r ≤ n t)
    (hbound : r ^ (k - 1) + (k - 1) ≤ ∑ t : Fin k, n t) :
    ∃ p : ProjVar k r n → ℕ, HasUniqueRowMonomial (projSymbolicMatrix k r n) p := by
  obtain ⟨vs, _, hnodup, _, hempty, _⟩ := exists_crossOut_all_rows_of_bound hk hn hbound
  exact ⟨_, hasUniqueRowMonomial_projSymbolicMatrix_of_crossOutSeq hnodup hempty⟩

/-- Generic full row rank `Fintype.card (GoodTuple k r)` for `projMatrix K k r n` when `3 ≤ k`,
`[NeZero r]`, `∀ t, r ≤ n t`, and `r^(k-1) + (k - 1) ≤ ∑ t, n t`, over any infinite field `K`. -/
theorem supermegatheorem_projMatrix (K : Type*) [Field K] [Infinite K] {k r : ℕ} [NeZero r]
    (hk : 3 ≤ k) {n : Fin k → ℕ} (hn : ∀ t : Fin k, r ≤ n t)
    (hbound : r ^ (k - 1) + (k - 1) ≤ ∑ t : Fin k, n t) :
    (∃ P : MvPolynomial (ProjVar k r n) K, P ≠ 0 ∧
      ∀ a : ProjVar k r n → K, MvPolynomial.eval a P ≠ 0 →
        (projMatrix K k r n a).rank = Fintype.card (GoodTuple k r) ∧
        (projMatrix K k r n a).mulVec.Surjective) ∧
    (∃ U : Set (ProjVar k r n → K),
      @IsOpen (ProjVar k r n → K) (AlgebraicGeometry.affineZariskiTopology K _) U ∧
      U.Nonempty ∧ U ⊆ {a | (projMatrix K k r n a).rank = Fintype.card (GoodTuple k r)}) ∧
    @Dense (ProjVar k r n → K) (AlgebraicGeometry.affineZariskiTopology K _)
      {a | (projMatrix K k r n a).rank = Fintype.card (GoodTuple k r)} ∧
    {a | (projMatrix K k r n a).rank = Fintype.card (GoodTuple k r)}.Nonempty := by
  obtain ⟨p, hp⟩ := hasUniqueRowMonomial_projSymbolicMatrix_of_bound hk hn hbound
  simpa only [projMatrix_def] using
    rank_evalMatrix_eq_of_hasUniqueRowMonomial K (noRepeatInRowCol_projSymbolicMatrix k r n) hp

/-- Coordinate index type for slice generators `(t, s, v)` over `Fin r`
(well-defined at `r = 0`). -/
abbrev ProjVarFin (k r : ℕ) (n : Fin k → ℕ) : Type :=
  (t : Fin k) × Fin (n t - r) × ({j : Fin k // j ≠ t} → Fin r)

private def projVarEquivProjVarFin (k r : ℕ) [NeZero r] (n : Fin k → ℕ) :
    ProjVar k r n ≃ ProjVarFin k r n where
  toFun v := ⟨v.1, v.2.1, fun j ↦ ⟨(v.2.2 j).val, ZMod.val_lt _⟩⟩
  invFun v := ⟨v.1, v.2.1, fun j ↦ (v.2.2 j).val⟩
  left_inv := fun ⟨_, _, _⟩ ↦ by simp
  right_inv := fun ⟨_, _, f⟩ ↦ by
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and]
    funext j; ext; simp [Nat.mod_eq_of_lt (f j).isLt]

private theorem zariskiOpen_nonempty_dense_ne_zero {σ : Type*} (K : Type*) [Field K] [Infinite K]
    {P : MvPolynomial σ K} (hP : P ≠ 0) :
    @IsOpen (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
        {a | MvPolynomial.eval a P ≠ 0} ∧
      {a : σ → K | MvPolynomial.eval a P ≠ 0}.Nonempty ∧
      @Dense (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ)
        {a | MvPolynomial.eval a P ≠ 0} := by
  refine ⟨AlgebraicGeometry.isOpen_affineZariski_iff.2 ⟨Ideal.span {P}, by
      ext x; simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]⟩, ?_, ?_⟩
  · by_contra hU; rw [Set.not_nonempty_iff_eq_empty] at hU
    exact hP (MvPolynomial.funext fun x ↦ by_contra fun hx ↦ hU.subset (hx : x ∈ _))
  · rw [AlgebraicGeometry.dense_affineZariski_iff_vanishingIdeal_eq_bot, eq_bot_iff]
    intro Q hQ; rw [Ideal.mem_bot]
    refine (mul_eq_zero.mp (MvPolynomial.funext fun val ↦ ?_)).resolve_left hP
    by_cases hval : MvPolynomial.eval val P = 0
    · simp [hval]
    · simp [show MvPolynomial.eval val Q = 0 by simpa [MvPolynomial.aeval_def] using hQ val hval]

/-- Generic generation of `(Fin k → Fin r) → K` by `(⨆ t, sliceInsert K t (span (a t)))`
together with `subrankComplementSpace K k r` for `3 ≤ k`, `∀ t, r ≤ n t`, and
`r^(k-1) + (k - 1) ≤ ∑ t, n t` over any infinite field `K` (including `r = 0`). -/
theorem supermegatheorem_subrankComplement (K : Type*) [Field K] [Infinite K] {k r : ℕ}
    (hk : 3 ≤ k) {n : Fin k → ℕ} (hn : ∀ t : Fin k, r ≤ n t)
    (hbound : r ^ (k - 1) + (k - 1) ≤ ∑ t : Fin k, n t) :
    let locus : Set (ProjVarFin k r n → K) :=
      {a | (⨆ t : Fin k,
          sliceInsert K t (Submodule.span K (Set.range fun s v ↦ a ⟨t, s, v⟩))) ⊔
        subrankComplementSpace K k r = ⊤}
    (∃ P : MvPolynomial (ProjVarFin k r n) K, P ≠ 0 ∧
      ∀ a : ProjVarFin k r n → K, MvPolynomial.eval a P ≠ 0 → a ∈ locus) ∧
    (∃ U : Set (ProjVarFin k r n → K),
      @IsOpen (ProjVarFin k r n → K) (AlgebraicGeometry.affineZariskiTopology K _) U ∧
      U.Nonempty ∧ U ⊆ locus) ∧
    @Dense (ProjVarFin k r n → K) (AlgebraicGeometry.affineZariskiTopology K _) locus ∧
    locus.Nonempty := by
  intro locus; rcases eq_or_ne r 0 with rfl | hr
  · have hlocus : locus = Set.univ := by ext a; simp [locus, subrankComplementSpace_zero]
    refine ⟨⟨1, one_ne_zero, fun a _ ↦ by simp [hlocus]⟩,
      ⟨Set.univ, @isOpen_univ _ (AlgebraicGeometry.affineZariskiTopology K _),
        ⟨0, Set.mem_univ _⟩, hlocus ▸ Set.Subset.rfl⟩,
      hlocus ▸ @dense_univ _ (AlgebraicGeometry.affineZariskiTopology K _),
      hlocus ▸ ⟨0, Set.mem_univ _⟩⟩
  · have _ : NeZero r := ⟨hr⟩
    obtain ⟨⟨P₀, hP₀ne, hP₀⟩, _, _, _⟩ := supermegatheorem_projMatrix K hk hn hbound
    let e := projVarEquivProjVarFin k r n
    let P : MvPolynomial (ProjVarFin k r n) K := MvPolynomial.rename e P₀
    have hPne : P ≠ 0 :=
      fun h ↦ hP₀ne ((MvPolynomial.rename_injective e e.injective) (by simpa [P] using h))
    have hPsub : {a : ProjVarFin k r n → K | MvPolynomial.eval a P ≠ 0} ⊆ locus := fun a ha ↦ by
      have ha' : MvPolynomial.eval (a ∘ e) P₀ ≠ 0 := by simpa [P, MvPolynomial.eval_rename] using ha
      exact (iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff K n
        (fun t s v ↦ a ⟨t, s, v⟩)).1.2 (hP₀ (a ∘ e) ha').1
    obtain ⟨hUopen, hUne, hUdense⟩ := zariskiOpen_nonempty_dense_ne_zero K hPne
    exact ⟨⟨P, hPne, fun a ha ↦ hPsub ha⟩, ⟨_, hUopen, hUne, hPsub⟩,
      @Dense.mono _ (AlgebraicGeometry.affineZariskiTopology K _) _ _ hPsub hUdense,
      hUne.mono hPsub⟩

/-- Three-tensor specialization (`k = 3`) of `supermegatheorem_projMatrix`, yielding generic row
rank `r * (r - 1) * (r - 2)`. -/
theorem supertheorem_projMatrix (K : Type*) [Field K] [Infinite K] {r : ℕ} [NeZero r]
    {n : Fin 3 → ℕ} (hn0 : r ≤ n 0) (hn1 : r ≤ n 1) (hn2 : r ≤ n 2)
    (hbound : r ^ 2 + 2 ≤ n 0 + n 1 + n 2) :
    (∃ P : MvPolynomial (ProjVar 3 r n) K, P ≠ 0 ∧
      ∀ a : ProjVar 3 r n → K, MvPolynomial.eval a P ≠ 0 →
        (projMatrix K 3 r n a).rank = r * (r - 1) * (r - 2) ∧
        (projMatrix K 3 r n a).mulVec.Surjective) ∧
    (∃ U : Set (ProjVar 3 r n → K),
      @IsOpen (ProjVar 3 r n → K) (AlgebraicGeometry.affineZariskiTopology K _) U ∧
      U.Nonempty ∧ U ⊆ {a | (projMatrix K 3 r n a).rank = r * (r - 1) * (r - 2)}) ∧
    @Dense (ProjVar 3 r n → K) (AlgebraicGeometry.affineZariskiTopology K _)
      {a | (projMatrix K 3 r n a).rank = r * (r - 1) * (r - 2)} ∧
    {a | (projMatrix K 3 r n a).rank = r * (r - 1) * (r - 2)}.Nonempty := by
  have h := supermegatheorem_projMatrix K (k := 3) (by decide)
    (fun t ↦ by fin_cases t <;> assumption) (by simpa [Fin.sum_univ_three, add_assoc] using hbound)
  rwa [card_goodTuple_finThree r] at h

/-- Three-tensor specialization (`k = 3`) of `supermegatheorem_subrankComplement` (including
`r = 0`). -/
theorem supertheorem_subrankComplement (K : Type*) [Field K] [Infinite K] {r : ℕ}
    {n : Fin 3 → ℕ} (hn0 : r ≤ n 0) (hn1 : r ≤ n 1) (hn2 : r ≤ n 2)
    (hbound : r ^ 2 + 2 ≤ n 0 + n 1 + n 2) :
    let locus : Set (ProjVarFin 3 r n → K) :=
      {a | (sliceInsert K 0 (Submodule.span K (Set.range fun s v ↦ a ⟨0, s, v⟩)) ⊔
          sliceInsert K 1 (Submodule.span K (Set.range fun s v ↦ a ⟨1, s, v⟩)) ⊔
          sliceInsert K 2 (Submodule.span K (Set.range fun s v ↦ a ⟨2, s, v⟩))) ⊔
        subrankComplementSpace K 3 r = ⊤}
    (∃ P : MvPolynomial (ProjVarFin 3 r n) K, P ≠ 0 ∧
      ∀ a : ProjVarFin 3 r n → K, MvPolynomial.eval a P ≠ 0 → a ∈ locus) ∧
    (∃ U : Set (ProjVarFin 3 r n → K),
      @IsOpen (ProjVarFin 3 r n → K) (AlgebraicGeometry.affineZariskiTopology K _) U ∧
      U.Nonempty ∧ U ⊆ locus) ∧
    @Dense (ProjVarFin 3 r n → K) (AlgebraicGeometry.affineZariskiTopology K _) locus ∧
    locus.Nonempty := by
  have h := supermegatheorem_subrankComplement K (k := 3) (by decide)
    (fun t ↦ by fin_cases t <;> assumption) (by simpa [Fin.sum_univ_three, add_assoc] using hbound)
  simp_rw [iSup_finThree_eq (fun t ↦ sliceInsert K t (Submodule.span K (Set.range fun s v ↦ _)))]
    at h
  exact h

end Supermegatheorem

/-! ### Column-padding full column rank (`Theorem \ref{dimension}` column independence) -/

section ColumnPadding

/-- Column-padding full column rank: for `3 ≤ k`, `[NeZero r]`, `∀ t, r ≤ n t`, and
`∑ t, n t < r^(k-1) + (k - 1)`, over any infinite field `K`, there exists a valuation `a` and an
explicit square invertible minor `rowSel : ProjCol k r n ↪ GoodTuple k r` such that
`projMatrix K k r n a` has full column rank `Fintype.card (ProjCol k r n) = r * ∑ t, (n t - r)`. -/
theorem exists_projMatrix_rank_eq_card_col (K : Type*) [Field K] [Infinite K] {k r : ℕ}
    [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ} (hn : ∀ t : Fin k, r ≤ n t)
    (hbound : ∑ t : Fin k, n t < r ^ (k - 1) + (k - 1)) :
    ∃ (a : ProjVar k r n → K) (rowSel : ProjCol k r n ↪ GoodTuple k r),
      ((projMatrix K k r n a).submatrix rowSel id).det ≠ 0 ∧
      (projMatrix K k r n a).rank = Fintype.card (ProjCol k r n) ∧
      (projMatrix K k r n a).rank = r * ∑ t : Fin k, (n t - r) := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let d : ℕ := r ^ (k - 1) + (k - 1) - ∑ t : Fin k, n t
  let n' : Fin k → ℕ := Function.update n i₀ (n i₀ + d)
  have hle : ∀ t : Fin k, n t ≤ n' t := fun t ↦ by by_cases ht : t = i₀ <;> simp [n', ht]
  have hn' : ∀ t : Fin k, r ≤ n' t := fun t ↦ (hn t).trans (hle t)
  have hsum' : ∑ t : Fin k, n' t = r ^ (k - 1) + (k - 1) := by
    rw [← Finset.add_sum_erase Finset.univ n' (Finset.mem_univ i₀),
      show n' i₀ = n i₀ + d from Function.update_self ..,
      Finset.sum_congr rfl fun t ht ↦ Function.update_of_ne (Finset.mem_erase.1 ht).1 _ n,
      add_assoc, add_comm d _, ← add_assoc,
      Finset.add_sum_erase Finset.univ n (Finset.mem_univ i₀)]
    omega
  obtain ⟨_, _, _, ⟨a', ha'⟩⟩ := supermegatheorem_projMatrix K hk hn' hsum'.ge
  have hcard_sq : Fintype.card (GoodTuple k r) = Fintype.card (ProjCol k r n') := by
    have hrow := card_goodTuple_add k r hk; rw [card_projCol]
    have hsum_sub : ∑ t : Fin k, (n' t - r) + k * r = ∑ t : Fin k, n' t := by
      rw [← Finset.sum_congr rfl fun t _ ↦ Nat.sub_add_cancel (hn' t), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcol : r * ∑ t : Fin k, (n' t - r) + k * r ^ 2 = r * ∑ t : Fin k, n' t := by
      rw [← hsum_sub]; ring
    have hrpow : r * (r ^ (k - 1) + (k - 1)) = r ^ k + (k - 1) * r := by
      rw [mul_add, ← pow_succ', Nat.sub_add_cancel (by omega)]; ring
    rw [hsum', hrpow, ← hrow] at hcol; omega
  let M' := projMatrix K k r n' a'
  have hM'_inj : Function.Injective M'.mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hrn := M'.mulVecLin.finrank_range_add_finrank_ker; change M'.rank + _ = _ at hrn
    rw [ha'.trans hcard_sq, Module.finrank_pi] at hrn; omega
  let colEmb : ProjCol k r n ↪ ProjCol k r n' :=
    ⟨fun ⟨t, m, s⟩ ↦ ⟨t, m, Fin.castLE (Nat.sub_le_sub_right (hle t) r) s⟩, by
      rintro ⟨t₁, m₁, s₁⟩ ⟨t₂, m₂, s₂⟩ h; cases congrArg Sigma.fst h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
      rcases h with ⟨rfl, hs⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext (by simpa using congrArg Fin.val hs))))⟩
  let varEmb : ProjVar k r n ↪ ProjVar k r n' :=
    ⟨fun ⟨t, s, v⟩ ↦ ⟨t, Fin.castLE (Nat.sub_le_sub_right (hle t) r) s, v⟩, by
      rintro ⟨t₁, s₁, v₁⟩ ⟨t₂, s₂, v₂⟩ h; cases congrArg Sigma.fst h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at h
      rcases h with ⟨hs, rfl⟩
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by simpa using congrArg Fin.val hs)) rfl))⟩
  let M := projMatrix K k r n (fun v ↦ a' (varEmb v))
  have hsubmat : M = M'.submatrix id colEmb := by
    ext p ⟨t, m, s⟩; simp only [M, M']
    rw [projMatrix_apply, Matrix.submatrix_apply, id_eq, projMatrix_apply]
    split_ifs <;> first | rfl | contradiction
  have hM_inj : Function.Injective M.mulVec := fun x₁ x₂ hx ↦ by
    let extV : (ProjCol k r n → K) → (ProjCol k r n' → K) := fun x c' ↦
      if h : ∃ c : ProjCol k r n, colEmb c = c' then x h.choose else 0
    have hmul : ∀ x, M'.mulVec (extV x) = M.mulVec x := fun x ↦ by
      ext p; rw [hsubmat]; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image colEmb)) fun c' _ hc' ↦ by
        have hc'' : ¬ ∃ c, colEmb c = c' :=
          fun ⟨c, hc⟩ ↦ hc' (hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c))
        dsimp only [extV]; rw [dite_eq_right hc'', mul_zero],
        Finset.sum_image fun _ _ _ _ h ↦ colEmb.injective h]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hex : ∃ c₀, colEmb c₀ = colEmb c := ⟨c, rfl⟩
      simp only [extV, hex, ↓reduceDIte, colEmb.injective hex.choose_spec]
    have hxt := hM'_inj ((hmul x₁).trans (hx.trans (hmul x₂).symm))
    ext c; have hex : ∃ c₀, colEmb c₀ = colEmb c := ⟨c, rfl⟩
    simpa only [extV, hex, ↓reduceDIte, colEmb.injective hex.choose_spec] using
      congrFun hxt (colEmb c)
  have hM_rank : M.rank = Fintype.card (ProjCol k r n) := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hM_inj, Module.finrank_pi]
  have hM_span : Submodule.span K (Set.range M.row) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [← Matrix.rank_eq_finrank_span_row, hM_rank, Module.finrank_pi])
  obtain ⟨κ, f, hf_inj, hspan_f, hli_f⟩ := exists_linearIndependent' K M.row
  rw [hM_span] at hspan_f
  have : Finite κ := Finite.of_injective f hf_inj; let _ := Fintype.ofFinite κ
  have hcard_eq : Fintype.card κ = Fintype.card (ProjCol k r n) := by
    have h1 := (linearIndependent_iff_card_eq_finrank_span.1 hli_f).symm
    rw [Set.finrank, hspan_f, finrank_top, Module.finrank_pi] at h1; exact h1.symm
  let e : ProjCol k r n ≃ κ := Fintype.equivOfCardEq hcard_eq.symm
  let rowSel : ProjCol k r n ↪ GoodTuple k r := ⟨f ∘ e, hf_inj.comp e.injective⟩
  have hsub_rank : (M.submatrix rowSel id).rank = Fintype.card (ProjCol k r n) :=
    (hli_f.comp e e.injective).rank_matrix
  have hdet : (M.submatrix rowSel id).det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨v, hv0, hvmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have hinj : Function.Injective (M.submatrix rowSel id).mulVecLin :=
      LinearMap.injective_iff_surjective.2 (Matrix.mulVec_surjective_iff_rank_eq_card.2 hsub_rank)
    exact hv0 (hinj (by simpa using hvmul))
  exact ⟨fun v ↦ a' (varEmb v), rowSel, hdet, hM_rank, hM_rank.trans (card_projCol k r n)⟩

/-- Zariski-open and Zariski-dense full-column-rank locus for `projMatrix K k r n` when
`∑ t, n t < r^(k-1) + (k - 1)`. -/
theorem dense_projMatrix_rank_eq_card_col (K : Type*) [Field K] [Infinite K] {k r : ℕ}
    [NeZero r] (hk : 3 ≤ k) {n : Fin k → ℕ} (hn : ∀ t : Fin k, r ≤ n t)
    (hbound : ∑ t : Fin k, n t < r ^ (k - 1) + (k - 1)) :
    (∃ P : MvPolynomial (ProjVar k r n) K, P ≠ 0 ∧
      ∀ a : ProjVar k r n → K, MvPolynomial.eval a P ≠ 0 →
        (projMatrix K k r n a).rank = Fintype.card (ProjCol k r n) ∧
        (projMatrix K k r n a).vecMul.Surjective) ∧
    (∃ U : Set (ProjVar k r n → K),
      @IsOpen (ProjVar k r n → K) (AlgebraicGeometry.affineZariskiTopology K _) U ∧
      U.Nonempty ∧ U ⊆ {a | (projMatrix K k r n a).rank = Fintype.card (ProjCol k r n)}) ∧
    @Dense (ProjVar k r n → K) (AlgebraicGeometry.affineZariskiTopology K _)
      {a | (projMatrix K k r n a).rank = Fintype.card (ProjCol k r n)} := by
  classical
  obtain ⟨_, rowSel, hdet₀, _, _⟩ := exists_projMatrix_rank_eq_card_col K hk hn hbound
  set P : MvPolynomial (ProjVar k r n) K :=
    ((polyMatrix K (projSymbolicMatrix k r n)).submatrix rowSel id).det
  have heval : ∀ val : ProjVar k r n → K,
      ((projMatrix K k r n val).submatrix rowSel id).det = MvPolynomial.eval val P := fun val ↦ by
    dsimp only [P]; rw [(MvPolynomial.eval val).map_det _]
    congr 2; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      polyMatrix_apply, projMatrix_def, evalMatrix_apply]
    cases projSymbolicMatrix k r n (rowSel i) j <;> simp
  have hPne : P ≠ 0 := fun h0 ↦ hdet₀ (by rw [heval, h0, map_zero])
  have hfull : ∀ a : ProjVar k r n → K, MvPolynomial.eval a P ≠ 0 →
      (projMatrix K k r n a).rank = Fintype.card (ProjCol k r n) ∧
      (projMatrix K k r n a).vecMul.Surjective := fun a ha ↦ by
    have hrank : (projMatrix K k r n a).rank = Fintype.card (ProjCol k r n) :=
      le_antisymm (Matrix.rank_le_card_width _)
        ((Matrix.rank_of_det_ne_zero (heval a ▸ ha)) ▸
          Matrix.rank_submatrix_le (projMatrix K k r n a) rowSel id)
    exact ⟨hrank, Matrix.vecMul_surjective_iff_rank_eq_card.mpr hrank⟩
  obtain ⟨hUopen, hUne, hUdense⟩ := zariskiOpen_nonempty_dense_ne_zero K hPne
  have hUsub : {a : ProjVar k r n → K | MvPolynomial.eval a P ≠ 0} ⊆
      {a | (projMatrix K k r n a).rank = Fintype.card (ProjCol k r n)} := fun a ha ↦ (hfull a ha).1
  exact ⟨⟨P, hPne, hfull⟩, ⟨_, hUopen, hUne, hUsub⟩,
    @Dense.mono _ (AlgebraicGeometry.affineZariskiTopology K _) _ _ hUsub hUdense⟩

end ColumnPadding

/-! ### Worked `24 × 24` example (`Example \ref{matrix4}` & `Example \ref{crossed_out_matrix}`) -/

section ExampleFour

/-- For `k = 3`, `r = 4`, `GoodTuple 3 4` has cardinality `24`. -/
theorem card_goodTuple_three_four : Fintype.card (GoodTuple 3 4) = 24 := by
  rw [card_goodTuple_finThree]

/-- For `k = 3`, `r = 4`, `n = ![6, 6, 6]`, `ProjCol 3 4 ![6, 6, 6]` has cardinality `24`. -/
theorem card_projCol_three_four : Fintype.card (ProjCol 3 4 ![6, 6, 6]) = 24 := by
  rw [card_projCol, Fin.sum_univ_three]; decide

private theorem isGoodTuple_subtypeNeLift_finThree {r : ℕ} {t : Fin 3}
    {f : {j : Fin 3 // j ≠ t} → ZMod r} {j₁ j₂ : {j : Fin 3 // j ≠ t}} (hj : j₁ ≠ j₂)
    (hcov : ∀ j : {j : Fin 3 // j ≠ t}, j = j₁ ∨ j = j₂) (m : ZMod r) :
    IsGoodTuple 3 r (Function.subtypeNeLift (M := fun _ ↦ ZMod r) t f m) ↔
      m ≠ f j₁ ∧ m ≠ f j₂ ∧ f j₁ ≠ f j₂ := by
  let g := Function.subtypeNeLift (M := fun _ ↦ ZMod r) t f m
  have hgt : g t = m := subtypeNeLift_const_self t f m
  have hgj1 : g j₁.1 = f j₁ := subtypeNeLift_const_of_ne t f m j₁.2
  have hgj2 : g j₂.1 = f j₂ := subtypeNeLift_const_of_ne t f m j₂.2
  have hiff : IsGoodTuple 3 r g ↔ ∀ x y : Fin 3, x ≠ y → g x ≠ g y :=
    ⟨fun hg x y hxy ↦ by rw [isGoodTuple_finThree_iff] at hg; fin_cases x <;> fin_cases y <;>
        simp_all [Ne.symm],
     fun h ↦ (isGoodTuple_finThree_iff r g).2 ⟨h 0 1 (by decide), h 0 2 (by decide),
       h 1 2 (by decide)⟩⟩
  refine hiff.trans ⟨fun h ↦ ⟨hgt ▸ hgj1 ▸ h t j₁.1 j₁.2.symm, hgt ▸ hgj2 ▸ h t j₂.1 j₂.2.symm,
    hgj1 ▸ hgj2 ▸ h j₁.1 j₂.1 (fun e ↦ hj (Subtype.ext e))⟩, fun ⟨hma, hmb, hab⟩ x y hxy ↦ ?_⟩
  have hval (z : Fin 3) : (z = t ∧ g z = m) ∨ (z = j₁.1 ∧ g z = f j₁) ∨ (z = j₂.1 ∧ g z = f j₂) :=
    if hz : z = t then Or.inl ⟨hz, hz ▸ hgt⟩ else (hcov ⟨z, hz⟩).elim
      (fun h ↦ Or.inr (Or.inl ⟨congrArg Subtype.val h, by cases h; exact hgj1⟩))
      (fun h ↦ Or.inr (Or.inr ⟨congrArg Subtype.val h, by cases h; exact hgj2⟩))
  rcases hval x with ⟨hx, hxg⟩ | ⟨hx, hxg⟩ | ⟨hx, hxg⟩ <;>
    rcases hval y with ⟨hy, hyg⟩ | ⟨hy, hyg⟩ | ⟨hy, hyg⟩ <;> rw [hxg, hyg] <;>
    first | exact absurd (hx.trans hy.symm) hxy | exact hma | exact hmb | exact hab |
      exact hma.symm | exact hmb.symm | exact hab.symm

/-- For `k = 3`, every variable `v = ⟨t, s, f⟩ : ProjVar 3 r n` with injective off-slot entries
`f` occurs `r - 2` times in `projSymbolicMatrix 3 r n`, whereas a variable with repeated off-slot
entries occurs `0` times (and for `3 ≤ r`, `Function.Injective v.2.2` holds iff `v` occurs). -/
theorem occCount_projSymbolicMatrix_finThree {r : ℕ} [NeZero r] {n : Fin 3 → ℕ}
    (v : ProjVar 3 r n) :
    (Function.Injective v.2.2 →
      occCount (projSymbolicMatrix 3 r n) (Finset.univ, Finset.univ) v = r - 2) ∧
    (¬ Function.Injective v.2.2 →
      occCount (projSymbolicMatrix 3 r n) (Finset.univ, Finset.univ) v = 0) ∧
    (3 ≤ r → (Function.Injective v.2.2 ↔ ∃ p c, projEntry p c = some v)) := by
  classical
  rcases v with ⟨t, s, f⟩
  have hlift_eq : ∀ p : GoodTuple 3 r, (fun j : {j : Fin 3 // j ≠ t} ↦ p.1 j.1) = f →
      Function.subtypeNeLift (M := fun _ ↦ ZMod r) t f (p.1 t) = p.1 := fun p hf ↦ by
    ext i; by_cases hi : i = t
    · subst hi; exact subtypeNeLift_const_self _ _ _
    · rw [subtypeNeLift_const_of_ne _ _ _ hi, ← hf]
  have hbij : occCount (projSymbolicMatrix 3 r n) (Finset.univ, Finset.univ) ⟨t, s, f⟩ =
      (Finset.univ.filter fun m : ZMod r ↦
        IsGoodTuple 3 r (Function.subtypeNeLift (M := fun _ ↦ ZMod r) t f m)).card :=
    Finset.card_bij' (fun pc _ ↦ pc.1.1 t) (fun m hm ↦ (⟨_, (Finset.mem_filter.1 hm).2⟩, ⟨t, m, s⟩))
      (fun ⟨p, ⟨tc, mc, sc⟩⟩ hpc ↦ by
        obtain ⟨_, hveq⟩ := (projEntry_eq_some_iff p ⟨tc, mc, sc⟩ ⟨t, s, f⟩).1
          ((mem_occSet_iff _ _ _ _).1 hpc).2.2
        cases congrArg Sigma.fst hveq; refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hlift_eq p (by cases hveq; rfl)]; exact p.2)
      (fun m _ ↦ (mem_occSet_iff _ _ _ _).2 ⟨Finset.mem_univ _, Finset.mem_univ _,
        (projEntry_eq_some_iff _ _ _).2 ⟨subtypeNeLift_const_self t f m, Sigma.ext rfl
          (heq_of_eq (Prod.ext rfl (funext fun j ↦ subtypeNeLift_const_of_ne t f m j.2)))⟩⟩)
      (fun ⟨p, ⟨tc, mc, sc⟩⟩ hpc ↦ by
        obtain ⟨hpct, hveq⟩ := (projEntry_eq_some_iff p ⟨tc, mc, sc⟩ ⟨t, s, f⟩).1
          ((mem_occSet_iff _ _ _ _).1 hpc).2.2
        cases congrArg Sigma.fst hveq; obtain rfl : sc = s := by cases hveq; rfl
        exact Prod.ext (Subtype.ext (hlift_eq p (by cases hveq; rfl)))
          (Sigma.ext rfl (heq_of_eq (Prod.ext hpct rfl))))
      (fun m _ ↦ subtypeNeLift_const_self t f m)
  have hfin : ∀ j₁ j₂ : {j : Fin 3 // j ≠ t}, j₁ ≠ j₂ →
      (∀ j : {j : Fin 3 // j ≠ t}, j = j₁ ∨ j = j₂) →
      (Function.Injective f →
        occCount (projSymbolicMatrix 3 r n) (Finset.univ, Finset.univ) ⟨t, s, f⟩ = r - 2) ∧
      (¬ Function.Injective f →
        occCount (projSymbolicMatrix 3 r n) (Finset.univ, Finset.univ) ⟨t, s, f⟩ = 0) ∧
      (3 ≤ r → (Function.Injective f ↔ ∃ p c, projEntry p c = some ⟨t, s, f⟩)) := by
    intro j₁ j₂ hj hcov
    have hinj : Function.Injective f ↔ f j₁ ≠ f j₂ :=
      ⟨fun h heq ↦ hj (h heq), fun h x y hxy ↦ by
        rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl <;>
          first | rfl | exact False.elim (h hxy) | exact False.elim (h hxy.symm)⟩
    have hfilt : (Finset.univ.filter fun m : ZMod r ↦
        IsGoodTuple 3 r (Function.subtypeNeLift (M := fun _ ↦ ZMod r) t f m)) =
        if f j₁ = f j₂ then ∅ else Finset.univ \ {f j₁, f j₂} := by
      split_ifs with heq
      · exact Finset.filter_eq_empty_iff.2 fun m _ hm ↦
          (isGoodTuple_subtypeNeLift_finThree hj hcov m).1 hm |>.2.2 heq
      · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or,
          isGoodTuple_subtypeNeLift_finThree hj hcov]
        exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, heq⟩⟩
    rw [hbij, hfilt]
    refine ⟨fun hfi ↦ ?_, fun hfi ↦ by simp [not_ne_iff.1 (mt hinj.2 hfi)], fun hr3 ↦ ?_⟩
    · have hne := hinj.1 hfi
      simp [hne, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hne]
    · have hpos : (∃ p c, projEntry p c = some ⟨t, s, f⟩) ↔
          0 < occCount (projSymbolicMatrix 3 r n) (Finset.univ, Finset.univ) ⟨t, s, f⟩ := by
        change _ ↔ 0 < (occSet _ _ _).card; rw [Finset.card_pos]
        exact ⟨fun ⟨p, c, hpc⟩ ↦ ⟨(p, c), (mem_occSet_iff _ _ _ _).2 ⟨by simp, by simp, hpc⟩⟩,
          fun ⟨pc, hpc⟩ ↦ ⟨pc.1, pc.2, ((mem_occSet_iff _ _ _ _).1 hpc).2.2⟩⟩
      rw [hpos, hbij, hfilt]; by_cases hne : f j₁ = f j₂
      · simp [hinj, hne]
      · simp only [hne, ↓reduceIte, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, ZMod.card, Finset.card_pair hne]
        exact ⟨fun _ ↦ by omega, fun _ ↦ hinj.2 hne⟩
  fin_cases t <;> first
    | exact hfin ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) fun ⟨j, hj⟩ ↦ by
        fin_cases j <;> first | exact absurd rfl hj | exact Or.inl rfl | exact Or.inr rfl
    | exact hfin ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) fun ⟨j, hj⟩ ↦ by
        fin_cases j <;> first | exact absurd rfl hj | exact Or.inl rfl | exact Or.inr rfl
    | exact hfin ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) fun ⟨j, hj⟩ ↦ by
        fin_cases j <;> first | exact absurd rfl hj | exact Or.inl rfl | exact Or.inr rfl

/-- In the `k = 3, r = 4, n = ![6, 6, 6]` matrix, every occurring variable appears `2` times. -/
theorem occCount_projSymbolicMatrix_exampleFour (v : ProjVar 3 4 ![6, 6, 6])
    (hv : ∃ p c, projEntry p c = some v) :
    occCount (projSymbolicMatrix 3 4 ![6, 6, 6]) (Finset.univ, Finset.univ) v = 2 := by
  obtain ⟨h1, _, h3⟩ := occCount_projSymbolicMatrix_finThree (r := 4) (n := ![6, 6, 6]) v
  exact h1 ((h3 (by decide)).2 hv)

private theorem fin2_eq (t : Fin 3) : ![6, 6, 6] t - 4 = 2 := by fin_cases t <;> rfl
private def castFin2 {t : Fin 3} (s : Fin (![6, 6, 6] t - 4)) : Fin 2 := Fin.cast (fin2_eq t) s
private def uncastFin2 {t : Fin 3} (s : Fin 2) : Fin (![6, 6, 6] t - 4) :=
  Fin.cast (fin2_eq t).symm s

/-- Variable constructor for `ProjVar 3 4 ![6, 6, 6]`. -/
def mkVar4 (t : Fin 3) (s : Fin 2) (a b : ZMod 4) : ProjVar 3 4 ![6, 6, 6] :=
  ⟨t, Fin.cast (by fin_cases t <;> rfl) s, fun j ↦ match t with
    | 0 => if j.1 = 1 then a else b
    | 1 => if j.1 = 0 then a else b
    | 2 => if j.1 = 0 then a else b⟩

private abbrev Row34 := ZMod 4 × ZMod 4 × ZMod 4
private abbrev Col34 := Fin 3 × ZMod 4 × Fin 2
private abbrev VarKey34 := Fin 3 × Fin 2 × ZMod 4 × ZMod 4

/-- Explicit 22-variable crossing-out sequence for `projSymbolicMatrix 3 4 ![6, 6, 6]`,
representing residues `1, 2, 3, 4 mod 4` as `1, 2, 3, 0 : ZMod 4`. -/
def crossedOutExampleSeq : List (ProjVar 3 4 ![6, 6, 6]) :=
  [ mkVar4 0 0 2 3, mkVar4 0 0 3 0, mkVar4 0 0 0 1, mkVar4 0 1 3 0, mkVar4 0 1 0 1, mkVar4 0 1 1 2,
    mkVar4 1 0 0 3, mkVar4 1 0 1 0, mkVar4 1 0 2 1, mkVar4 1 0 3 2, mkVar4 2 0 0 2, mkVar4 2 0 1 3,
    mkVar4 2 0 2 0, mkVar4 2 0 3 1, mkVar4 1 1 2 3, mkVar4 1 1 3 0, mkVar4 1 1 0 1, mkVar4 1 1 1 2,
    mkVar4 2 1 3 2, mkVar4 2 1 0 3, mkVar4 2 1 1 0, mkVar4 2 1 2 1 ]

private def crossedOutKeys34 : List VarKey34 :=
  [ (0, 0, 2, 3), (0, 0, 3, 0), (0, 0, 0, 1), (0, 1, 3, 0), (0, 1, 0, 1), (0, 1, 1, 2),
    (1, 0, 0, 3), (1, 0, 1, 0), (1, 0, 2, 1), (1, 0, 3, 2), (2, 0, 0, 2), (2, 0, 1, 3),
    (2, 0, 2, 0), (2, 0, 3, 1), (1, 1, 2, 3), (1, 1, 3, 0), (1, 1, 0, 1), (1, 1, 1, 2),
    (2, 1, 3, 2), (2, 1, 0, 3), (2, 1, 1, 0), (2, 1, 2, 1) ]

private def mkVar4OfKey (k : VarKey34) : ProjVar 3 4 ![6, 6, 6] := mkVar4 k.1 k.2.1 k.2.2.1 k.2.2.2

private theorem mkVar4OfKey_inj : Function.Injective mkVar4OfKey := by
  rintro ⟨t₁, s₁, a₁, b₁⟩ ⟨t₂, s₂, a₂, b₂⟩ h
  obtain rfl : t₁ = t₂ := congrArg Sigma.fst h
  obtain rfl : s₁ = s₂ := Fin.ext (congrArg (fun v : ProjVar 3 4 ![6, 6, 6] ↦ v.2.1.val) h)
  have hf := congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.1 h).2)
  have hget (i : Fin 3) (hi : i ≠ t₁) := congrFun hf ⟨i, by dsimp [mkVar4OfKey, mkVar4]; exact hi⟩
  fin_cases t₁ <;> refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
    first | simpa [mkVar4OfKey, mkVar4] using hget 0 (by decide) |
      simpa [mkVar4OfKey, mkVar4] using hget 1 (by decide) |
      simpa [mkVar4OfKey, mkVar4] using hget 2 (by decide)

private def rowKey34 (p : GoodTuple 3 4) : Row34 := (p.1 0, p.1 1, p.1 2)
private def colKey34 (c : ProjCol 3 4 ![6, 6, 6]) : Col34 := (c.1, c.2.1, castFin2 c.2.2)

private def rowMatch34 (r : Row34) (c : Col34) (k : VarKey34) : Bool :=
  (c.1 == k.1) && (c.2.2 == k.2.1) &&
  if c.1.val = 0 then (r.1 == c.2.1) && (r.2.1 == k.2.2.1) && (r.2.2 == k.2.2.2)
  else if c.1.val = 1 then (r.2.1 == c.2.1) && (r.1 == k.2.2.1) && (r.2.2 == k.2.2.2)
  else (r.2.2 == c.2.1) && (r.1 == k.2.2.1) && (r.2.1 == k.2.2.2)

private theorem rowMatch34_iff (p : GoodTuple 3 4) (c : ProjCol 3 4 ![6, 6, 6]) (k : VarKey34) :
    rowMatch34 (rowKey34 p) (colKey34 c) k = true ↔ projEntry p c = some (mkVar4OfKey k) := by
  rcases k with ⟨t, s, a, b⟩; rcases c with ⟨tc, mc, sc⟩; rw [projEntry_eq_some_iff]
  fin_cases t <;> fin_cases tc <;>
    (dsimp only; simp only [rowMatch34, rowKey34, colKey34, castFin2, mkVar4OfKey, mkVar4,
      Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, funext_iff, true_and])
  all_goals first
    | (simp only [Bool.and_eq_true, beq_iff_eq]
       exact ⟨fun ⟨⟨ht, _⟩, _⟩ ↦ absurd ht (by decide), fun ⟨_, ht, _⟩ ↦ absurd ht (by decide)⟩)
    | (simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
        Bool.and_eq_true, beq_iff_eq, true_and, and_assoc]; constructor
       · rintro ⟨hs, hm, ha, hb⟩
         refine ⟨hm, Fin.ext (by simpa using (Fin.val_cast _ sc).symm.trans (congrArg Fin.val hs)),
           fun ⟨j, hj⟩ ↦ ?_⟩; fin_cases j <;> first | exact absurd rfl hj | simp_all
       · rintro ⟨hm, hs, hf⟩
         refine ⟨Fin.ext (by rw [Fin.val_cast]; simpa using congrArg Fin.val hs), hm, ?_, ?_⟩ <;>
           first | simpa using hf ⟨0, by decide⟩ | simpa using hf ⟨1, by decide⟩ |
             simpa using hf ⟨2, by decide⟩)

private def allVals4 : List (ZMod 4) := [0, 1, 2, 3]
private def allRows34 : List Row34 :=
  allVals4.flatMap fun a ↦ allVals4.flatMap fun b ↦ allVals4.filterMap fun c ↦
    if a ≠ b ∧ a ≠ c ∧ b ≠ c then some (a, b, c) else none
private def allCols34 : List Col34 :=
  [0, 1, 2].flatMap fun t ↦ allVals4.flatMap fun m ↦ [0, 1].map fun s ↦ (t, m, s)
private def listStep34 (st : List Row34 × List Col34) (k : VarKey34) : List Row34 × List Col34 :=
  (st.1.filter fun r ↦ !st.2.any (fun c ↦ rowMatch34 r c k),
   st.2.filter fun c ↦ !st.1.any (fun r ↦ rowMatch34 r c k))

private theorem listStep34_invariant (ks : List VarKey34)
    (fs : Finset (GoodTuple 3 4) × Finset (ProjCol 3 4 ![6, 6, 6])) (ls : List Row34 × List Col34)
    (hr : ∀ p, p ∈ fs.1 ↔ rowKey34 p ∈ ls.1) (hc : ∀ c, c ∈ fs.2 ↔ colKey34 c ∈ ls.2)
    (hgood : ∀ r ∈ ls.1, r.1 ≠ r.2.1 ∧ r.1 ≠ r.2.2 ∧ r.2.1 ≠ r.2.2) :
    ∀ p, p ∈ (crossOutSeq fs (ks.map mkVar4OfKey)).1 ↔ rowKey34 p ∈ (ks.foldl listStep34 ls).1 := by
  induction ks generalizing fs ls with
  | nil => simpa using hr
  | cons k ks ih =>
    simp only [List.map_cons, crossOutSeq_cons, List.foldl_cons]
    refine ih (projCrossOutStep fs (mkVar4OfKey k)) (listStep34 ls k) (fun p ↦ ?_) (fun c ↦ ?_)
      (fun r hmem ↦ hgood r (List.mem_filter.1 hmem).1)
    · rw [fst_projCrossOutStep, Finset.mem_sdiff, mem_occRows_iff, listStep34, List.mem_filter,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
      simp only [hr, not_and, not_exists]
      refine ⟨fun ⟨hp, hno⟩ ↦ ⟨hp, fun c' hc' hm ↦ ?_⟩, fun ⟨hp, hno⟩ ↦ ⟨hp, fun _ c hcm hm ↦
        hno (colKey34 c) ((hc c).1 hcm) ((rowMatch34_iff p c k).2 hm)⟩⟩
      let c : ProjCol 3 4 ![6, 6, 6] := ⟨c'.1, c'.2.1, uncastFin2 c'.2.2⟩
      have hck : colKey34 c = c' := Prod.ext rfl (Prod.ext rfl (Fin.ext rfl))
      exact hno hp c ((hc c).2 (hck ▸ hc')) ((rowMatch34_iff p c k).1 (hck ▸ hm))
    · rw [snd_projCrossOutStep, Finset.mem_sdiff, mem_occCols_iff, listStep34, List.mem_filter,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true]
      simp only [hc, not_and, not_exists]
      refine ⟨fun ⟨hc0, hno⟩ ↦ ⟨hc0, fun r hr1 hm ↦ ?_⟩, fun ⟨hc0, hno⟩ ↦ ⟨hc0, fun _ p hpm hm ↦
        hno (rowKey34 p) ((hr p).1 hpm) ((rowMatch34_iff p c k).2 hm)⟩⟩
      exact hno hc0 ⟨![r.1, r.2.1, r.2.2], (isGoodTuple_finThree_iff 4 _).2 (hgood r hr1)⟩
        ((hr _).2 hr1) ((rowMatch34_iff _ c k).1 hm)

/-- Unique row monomial witness for `projSymbolicMatrix 3 4 ![6, 6, 6]`. -/
theorem hasUniqueRowMonomial_crossedOutExample :
    HasUniqueRowMonomial (projSymbolicMatrix 3 4 ![6, 6, 6])
      (crossOutExponents (projSymbolicMatrix 3 4 ![6, 6, 6])
        (Finset.univ, Finset.univ) crossedOutExampleSeq) := by
  have hseq_eq : crossedOutExampleSeq = crossedOutKeys34.map mkVar4OfKey := rfl
  have hnodup : crossedOutExampleSeq.Nodup :=
    hseq_eq ▸ (by decide : crossedOutKeys34.Nodup).map mkVar4OfKey_inj
  have hvals : ∀ x : ZMod 4, x ∈ allVals4 := by decide
  have hr0 : ∀ p : GoodTuple 3 4, p ∈ (Finset.univ : Finset (GoodTuple 3 4)) ↔
      rowKey34 p ∈ allRows34 := fun p ↦ by
    simp only [Finset.mem_univ, true_iff, allRows34, List.mem_flatMap, List.mem_filterMap,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.ext_iff]
    exact ⟨p.1 0, hvals _, p.1 1, hvals _, p.1 2, hvals _,
      (isGoodTuple_finThree_iff 4 p.1).1 p.2, rfl, rfl, rfl⟩
  have hc0 : ∀ c : ProjCol 3 4 ![6, 6, 6], c ∈ (Finset.univ : Finset (ProjCol 3 4 ![6, 6, 6])) ↔
      colKey34 c ∈ allCols34 := fun ⟨t, m, s⟩ ↦ by
    have hcols : ∀ (t : Fin 3) (m : ZMod 4) (s : Fin 2), (t, m, s) ∈ allCols34 := by decide
    simpa [colKey34] using hcols t m (castFin2 s)
  have hempty_keys : (crossedOutKeys34.foldl listStep34 (allRows34, allCols34)).1 = [] := by decide
  have hempty : (crossedOutExampleSeq.foldl (crossOutStep (projSymbolicMatrix 3 4 ![6, 6, 6]))
      (Finset.univ, Finset.univ)).1 = ∅ := by
    rw [foldl_crossOutStep_eq_crossOutSeq, hseq_eq, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hinv := (listStep34_invariant crossedOutKeys34 (Finset.univ, Finset.univ)
      (allRows34, allCols34) hr0 hc0 (by decide) p).1 hp
    rw [hempty_keys] at hinv; simp at hinv
  exact hasUniqueRowMonomial_of_crossOutWitness (noRepeatInRowCol_projSymbolicMatrix 3 4 ![6, 6, 6])
    (crossOutWitness_crossOutExponents _ _ crossedOutExampleSeq hnodup hempty)

/-- Generic full rank `24` for `projMatrix K 3 4 ![6, 6, 6]` over any infinite field `K`. -/
theorem rank_projMatrix_exampleFour (K : Type*) [Field K] [Infinite K] :
    (∃ P : MvPolynomial (ProjVar 3 4 ![6, 6, 6]) K, P ≠ 0 ∧
      ∀ a : ProjVar 3 4 ![6, 6, 6] → K, MvPolynomial.eval a P ≠ 0 →
        (projMatrix K 3 4 ![6, 6, 6] a).rank = 24 ∧
        (projMatrix K 3 4 ![6, 6, 6] a).mulVec.Surjective) ∧
    (∃ U : Set (ProjVar 3 4 ![6, 6, 6] → K),
      @IsOpen (ProjVar 3 4 ![6, 6, 6] → K) (AlgebraicGeometry.affineZariskiTopology K _) U ∧
      U.Nonempty ∧ U ⊆ {a | (projMatrix K 3 4 ![6, 6, 6] a).rank = 24}) ∧
    @Dense (ProjVar 3 4 ![6, 6, 6] → K) (AlgebraicGeometry.affineZariskiTopology K _)
      {a | (projMatrix K 3 4 ![6, 6, 6] a).rank = 24} ∧
    {a | (projMatrix K 3 4 ![6, 6, 6] a).rank = 24}.Nonempty := by
  simpa only [projMatrix_def, card_goodTuple_three_four] using
    rank_evalMatrix_eq_of_hasUniqueRowMonomial K
      (noRepeatInRowCol_projSymbolicMatrix 3 4 ![6, 6, 6]) hasUniqueRowMonomial_crossedOutExample

end ExampleFour

end Arxiv240807550
