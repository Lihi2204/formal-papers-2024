module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyan Wan, "A matrix solution to any
   polygon equation", arXiv:2407.07131, https://arxiv.org/abs/2407.07131, DOI:
   https://doi.org/10.4310/ATMP.251120034604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Grassmannian.PluckerDuality
public import Papers.arxiv_2407_07131.Combinatorics

import Mathlib.LinearAlgebra.Lagrange

/-! # Vandermonde Grassmannians and Simplex Vectors for the Polygon Equation
For distinct $\zeta : \mathrm{Fin}\,n \to F$ over a field $F$, this module constructs the
$\lfloor n / 2 \rfloor \times n$ Vandermonde matrix $\mathcal{M}$ and open-torus Grassmannian
$L \subset F^n$, defines $g^{(n)}$, $f^{(n)}$, `simplexG`, and `simplexVector` on simplices,
proves orthogonality to $L$, proves linear independence and span dimension $\lfloor (n - 1) / 2
\rfloor$ for pivot-omitting simplices in characteristic zero ($n \ge 5$), and analyzes initial
triangulation vectors (ambient dependence for $n \ge 7$, independence for $n \in \{5, 6\}$, and
base-field $F_0$-independence over $\mathrm{Frac}(F_0[X_0, \dots, X_{n-1}])$ for $n \ge 5$).
## Main declarations
- `Papers.arxiv_2407_07131.vandermondeMatrix`, `Papers.arxiv_2407_07131.vandermondeSubspace`,
  `Papers.arxiv_2407_07131.vandermondeGrassmannian`
- `Papers.arxiv_2407_07131.moveToFront`, `Papers.arxiv_2407_07131.tupleG`,
  `Papers.arxiv_2407_07131.tupleF`, `Papers.arxiv_2407_07131.simplexG`,
  `Papers.arxiv_2407_07131.simplexVector`
- `Papers.arxiv_2407_07131.sum_simplexG_mul_pow_eq_zero`,
  `Papers.arxiv_2407_07131.sum_simplexVector_mul_pow_eq_zero`,
  `Papers.arxiv_2407_07131.simplexVector_mem_dotOrthogonal_vandermondeSubspace`
- `Papers.arxiv_2407_07131.linearIndependent_simplexVector_simplexOmitting`,
  `Papers.arxiv_2407_07131.span_simplexVector_simplexOmitting_eq_dotOrthogonal`
- `Papers.arxiv_2407_07131.genericZeta`,
  `Papers.arxiv_2407_07131.linearIndependent_initialTriangulation_simplexVector_iff`,
  `linearIndependent_baseField_initialTriangulation_simplexVector_genericZeta`
## Source correspondence
- `\label{eq:M}`, `\label{a:p-nonzero}` (`polygon.tex`, lines 537, 590–595); `\label{eq:vector}`,
  `\label{g}`, `\label{f}` (lines 597–683, 694); `\label{linear-independent}`, `\label{exactly}`
  (lines 688–726); `\label{f-polygon}` (lines 834–879). -/
@[expose] public section
namespace Papers.arxiv_2407_07131
open scoped Matrix
open Polynomial PaperLib
/-! ### 1. Vandermonde matrix and open-torus Grassmannian subspace -/
/-- The $\lfloor n / 2 \rfloor \times n$ Vandermonde matrix $\mathcal{M}$ with entry $\zeta_c^r$. -/
def vandermondeMatrix {n : ℕ} {F : Type*} [Semiring F] (ζ : Fin n → F) :
    Matrix (Fin (n / 2)) (Fin n) F := Matrix.of fun r c ↦ ζ c ^ (r : ℕ)
theorem vandermondeMatrix_def {n : ℕ} {F : Type*} [Semiring F] (ζ : Fin n → F) :
    vandermondeMatrix ζ = Matrix.of fun (r : Fin (n / 2)) (c : Fin n) ↦ ζ c ^ (r : ℕ) := rfl
@[simp, grind =] theorem vandermondeMatrix_apply {n : ℕ} {F : Type*} [Semiring F] (ζ : Fin n → F)
    (r : Fin (n / 2)) (c : Fin n) : vandermondeMatrix ζ r c = ζ c ^ (r : ℕ) := rfl
/-- The $F$-subspace $L \subseteq F^n$ spanned by the rows of `vandermondeMatrix ζ`. -/
def vandermondeSubspace {n : ℕ} {F : Type*} [CommRing F] (ζ : Fin n → F) :
    Submodule F (Fin n → F) := Submodule.span F (Set.range (vandermondeMatrix ζ).row)
theorem vandermondeSubspace_def {n : ℕ} {F : Type*} [CommRing F] (ζ : Fin n → F) :
    vandermondeSubspace ζ = Submodule.span F (Set.range (vandermondeMatrix ζ).row) := rfl
/-- Maximal Plücker coordinates of `vandermondeMatrix ζ` equal column Vandermonde determinants. -/
theorem plucker_vandermondeMatrix {n : ℕ} {F : Type*} [CommRing F] (ζ : Fin n → F)
    (I : Set.powersetCard (Fin n) (n / 2)) :
    TauCeti.plucker (vandermondeMatrix ζ).row I = ∏ i : Fin (n / 2), ∏ j ∈ Finset.Ioi i,
      (ζ (Set.powersetCard.ofFinEmbEquiv.symm I j) -
        ζ (Set.powersetCard.ofFinEmbEquiv.symm I i)) := by
  let τ := Set.powersetCard.ofFinEmbEquiv.symm I
  rw [← Matrix.pluckerMinor_ofFinEmbEquiv_symm, Matrix.pluckerMinor_def, show
    (vandermondeMatrix ζ).pluckerSubmatrix τ = (Matrix.vandermonde fun k : Fin (n / 2) ↦ ζ (τ k))ᵀ
    by ext r c; simp [Matrix.pluckerSubmatrix_apply, Matrix.vandermonde],
    Matrix.det_transpose, Matrix.det_vandermonde]
section VandermondeField
variable {n : ℕ} {F : Type*} [Field F] {ζ : Fin n → F}
/-- For injective `ζ : Fin n → F`, all Plücker coordinates of `vandermondeMatrix ζ` are units. -/
theorem inOpenTorusPlucker_vandermondeMatrix (hζ : Function.Injective ζ) :
    (vandermondeMatrix ζ).InOpenTorusPlucker := fun I ↦ by
  rw [plucker_vandermondeMatrix]; refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hζ.ne
      ((Set.powersetCard.ofFinEmbEquiv.symm I).strictMono (Finset.mem_Ioi.mp hj)).ne'))
/-- For injective `ζ : Fin n → F`, the rows of `vandermondeMatrix ζ` are linearly independent. -/
theorem linearIndependent_rows_vandermondeMatrix (hζ : Function.Injective ζ) :
    LinearIndependent F (vandermondeMatrix ζ).row := ((inOpenTorusPlucker_vandermondeMatrix
      hζ).inPluckerChart (Set.powersetCard.ofFinEmbEquiv (Fin.castLEOrderEmb
      (Nat.div_le_self n 2)))).linearIndependent_rows
/-- For injective `ζ : Fin n → F`, `vandermondeSubspace ζ` has dimension `n / 2`. -/
theorem finrank_vandermondeSubspace (hζ : Function.Injective ζ) :
    Module.finrank F (vandermondeSubspace ζ) = n / 2 := by
  rw [vandermondeSubspace_def, finrank_span_eq_card (linearIndependent_rows_vandermondeMatrix hζ),
    Fintype.card_fin]
/-- For injective `ζ : Fin n → F`, `vandermondeSubspace ζ` is an `(n / 2)`-plane in `Fin n → F`. -/
theorem isGrassmannianSubspace_vandermondeSubspace (hζ : Function.Injective ζ) :
    (vandermondeSubspace ζ).IsGrassmannianSubspace (n / 2) :=
  (Submodule.isGrassmannianSubspace_iff _ _).mpr ⟨inferInstance, finrank_vandermondeSubspace hζ⟩
/-- Bundled point of `Grassmannian F (n / 2) (Fin n → F)` spanned by `vandermondeMatrix ζ`. -/
def vandermondeGrassmannian (hζ : Function.Injective ζ) : Grassmannian F (n / 2) (Fin n → F) :=
  ⟨vandermondeSubspace ζ, isGrassmannianSubspace_vandermondeSubspace hζ⟩
theorem vandermondeGrassmannian_def (hζ : Function.Injective ζ) : vandermondeGrassmannian hζ =
    ⟨vandermondeSubspace ζ, isGrassmannianSubspace_vandermondeSubspace hζ⟩ := rfl
@[simp, grind =] theorem submodule_vandermondeGrassmannian (hζ : Function.Injective ζ) :
    (vandermondeGrassmannian hζ).submodule = vandermondeSubspace ζ := rfl
/-- `vandermondeGrassmannian hζ` belongs to `Grassmannian.InOpenTorus`. -/
theorem inOpenTorus_vandermondeGrassmannian (hζ : Function.Injective ζ) :
    (vandermondeGrassmannian hζ).InOpenTorus := ⟨vandermondeMatrix ζ, rfl,
      inOpenTorusPlucker_vandermondeMatrix hζ⟩
/-- The orthogonal complement of `vandermondeGrassmannian hζ` lies in `Grassmannian.InOpenTorus`. -/
theorem inOpenTorus_dotOrthogonalSub_vandermondeGrassmannian (hζ : Function.Injective ζ) :
    ((vandermondeGrassmannian hζ).dotOrthogonalSub (Nat.div_le_self n 2)).InOpenTorus :=
  (Grassmannian.inOpenTorus_dotOrthogonalSub_iff (Nat.div_le_self n 2) _).mpr
    (inOpenTorus_vandermondeGrassmannian hζ)
end VandermondeField
/-! ### 2. Tuple functions $g$, $f$ and order-free simplex vectors -/
/-- Move the `i`-th entry of `a : Fin k → α` to index `0` preserving relative tail order. -/
def moveToFront {k : ℕ} {α : Type*} (a : Fin k → α) (i : Fin k) : Fin k → α := fun j ↦
  if (j : ℕ) = 0 then a i
  else if (j : ℕ) ≤ (i : ℕ) then a ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else a j
theorem moveToFront_def {k : ℕ} {α : Type*} (a : Fin k → α) (i : Fin k) :
    moveToFront a i = fun (j : Fin k) ↦ if (j : ℕ) = 0 then a i
      else if (j : ℕ) ≤ (i : ℕ) then a ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ else a j := rfl
@[simp, grind =] theorem moveToFront_succ {m : ℕ} {α : Type*} (a : Fin (m + 1) → α)
    (i : Fin (m + 1)) : moveToFront a i = Fin.cons (a i) (a ∘ i.succAbove) := by
  ext j; refine Fin.cases (by simp [moveToFront]) (fun l ↦ ?_) j
  simp only [moveToFront, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.cons_succ,
    Function.comp_apply, Nat.add_sub_cancel]
  by_cases hli : (l : ℕ) + 1 ≤ (i : ℕ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hli h,
      Fin.succAbove_of_castSucc_lt i l (Fin.lt_def.mpr hli)]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hli,
      Fin.succAbove_of_le_castSucc i l (Fin.le_def.mpr (by change (i : ℕ) ≤ (l : ℕ); omega))]
/-- Tuple weight $g(a_0, \dots, a_m) = (\prod_{i=1}^m (\zeta_{a_0} - \zeta_{a_i}))^{-1}$. -/
def tupleG {n m : ℕ} {F : Type*} [Field F] (ζ : Fin n → F) (a : Fin (m + 1) → Fin n) : F :=
  (∏ i : Fin m, (ζ (a 0) - ζ (a i.succ)))⁻¹
theorem tupleG_def {n m : ℕ} {F : Type*} [Field F] (ζ : Fin n → F) (a : Fin (m + 1) → Fin n) :
    tupleG ζ a = (∏ i : Fin m, (ζ (a 0) - ζ (a i.succ)))⁻¹ := rfl
@[simp, grind =] theorem tupleG_cons {n m : ℕ} {F : Type*} [Field F] (ζ : Fin n → F) (x : Fin n)
    (tail : Fin m → Fin n) : tupleG ζ (Fin.cons x tail) = (∏ i : Fin m, (ζ x - ζ (tail i)))⁻¹ := by
  simp [tupleG]
/-- Symmetry of `tupleG` under arbitrary permutations of its tail arguments $a_1, \dots, a_m$. -/
theorem tupleG_perm_tail {n m : ℕ} {F : Type*} [Field F] (ζ : Fin n → F)
    (a : Fin (m + 1) → Fin n) (σ : Equiv.Perm (Fin m)) :
    tupleG ζ (Fin.cons (a 0) fun i ↦ a (σ i).succ) = tupleG ζ a := by
  rw [tupleG_cons, tupleG_def]
  exact congrArg Inv.inv (Equiv.prod_comp σ fun i ↦ ζ (a 0) - ζ (a i.succ))
/-- Tuple function $f^{(n)}$ summing `tupleG` over $(n / 2)$-subsets of tail indices ($3 \le n$). -/
noncomputable def tupleF {n : ℕ} {F : Type*} [Field F] (ζ : Fin n → F)
    (a : Fin (n - 2) → Fin n) : F :=
  if hn : 3 ≤ n then ∑ I : Set.powersetCard (Fin (n - 3)) (n / 2),
    tupleG ζ (Fin.cons (a ⟨0, by omega⟩) fun l : Fin (n / 2) ↦
      a ⟨(Set.powersetCard.ofFinEmbEquiv.symm I l : ℕ) + 1, by
        have := (Set.powersetCard.ofFinEmbEquiv.symm I l).isLt; omega⟩) else 0
theorem tupleF_def {n : ℕ} {F : Type*} [Field F] (ζ : Fin n → F) (a : Fin (n - 2) → Fin n) :
    tupleF ζ a = if hn : 3 ≤ n then ∑ I : Set.powersetCard (Fin (n - 3)) (n / 2),
      tupleG ζ (Fin.cons (a ⟨0, by omega⟩) fun l : Fin (n / 2) ↦
        a ⟨(Set.powersetCard.ofFinEmbEquiv.symm I l : ℕ) + 1, by
          have := (Set.powersetCard.ofFinEmbEquiv.symm I l).isLt; omega⟩) else 0 := rfl
private lemma powersetCard_self_singleton (m : ℕ) :
    (Finset.univ : Finset (Set.powersetCard (Fin m) m)) =
      {Set.powersetCard.ofFinEmbEquiv (RelEmbedding.refl (· ≤ ·))} := by
  let I₀ : Set.powersetCard (Fin m) m := Set.powersetCard.ofFinEmbEquiv (RelEmbedding.refl (· ≤ ·))
  ext I; simp [I₀, Subtype.ext_iff,
    Finset.eq_univ_of_card I.val ((Set.powersetCard.card_eq I).trans (Fintype.card_fin m).symm),
    Finset.eq_univ_of_card I₀.val ((Set.powersetCard.card_eq I₀).trans (Fintype.card_fin m).symm)]
/-- For $n = 5$, $f^{(5)}(a_0, a_1, a_2) = g^{(5)}(a_0, a_1, a_2)$. -/
theorem tupleF_five {F : Type*} [Field F] (ζ : Fin 5 → F) (a : Fin 3 → Fin 5) :
    tupleF ζ a = tupleG ζ a := by
  rw [tupleF_def]; simp only [show (3 : ℕ) ≤ 5 by decide, ↓reduceDIte,
    powersetCard_self_singleton 2, Finset.sum_singleton, Equiv.symm_apply_apply]
  exact congrArg (tupleG ζ) (funext (Fin.cases rfl fun _ ↦ rfl))
/-- For $n = 6$, $f^{(6)}(a_0, a_1, a_2, a_3) = g^{(6)}(a_0, a_1, a_2, a_3)$. -/
theorem tupleF_six {F : Type*} [Field F] (ζ : Fin 6 → F) (a : Fin 4 → Fin 6) :
    tupleF ζ a = tupleG ζ a := by
  rw [tupleF_def]; simp only [show (3 : ℕ) ≤ 6 by decide, ↓reduceDIte,
    powersetCard_self_singleton 3, Finset.sum_singleton, Equiv.symm_apply_apply]
  exact congrArg (tupleG ζ) (funext (Fin.cases rfl fun _ ↦ rfl))
private lemma powersetCard_pred_equiv (m : ℕ) :
    ∃ e : Fin (m + 1) ≃ Set.powersetCard (Fin (m + 1)) m,
      ∀ i : Fin (m + 1), Set.powersetCard.ofFinEmbEquiv.symm (e i) = i.succAboveOrderEmb := by
  let f : Fin (m + 1) → Set.powersetCard (Fin (m + 1)) m :=
    fun i ↦ Set.powersetCard.ofFinEmbEquiv i.succAboveOrderEmb
  have hc : ∀ i : Fin (m + 1), (f i).valᶜ = {i} := fun i ↦ by
    ext x; rw [Finset.mem_compl, Finset.mem_singleton, Set.powersetCard.mem_coe_iff,
      Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
    exact ⟨fun hx ↦ by
        by_contra hxi; obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hxi; exact hx ⟨y, rfl⟩,
      fun hx ↦ by subst hx; rintro ⟨y, hy⟩; exact Fin.succAbove_ne x y hy⟩
  have hinj : Function.Injective f := fun _ _ h ↦ Finset.singleton_injective
    (by have hci := congrArg (fun I : Set.powersetCard _ _ ↦ I.valᶜ) h; rwa [hc, hc] at hci)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    rw [← Nat.card_eq_fintype_card (α := Set.powersetCard (Fin (m + 1)) m), Set.powersetCard.card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Nat.choose_succ_self_right]⟩),
    fun _ ↦ Equiv.symm_apply_apply _ _⟩
/-- For $n = 7$, $f^{(7)}$ sums $g^{(6)}$ over omitting each of the $4$ tail entries. -/
theorem tupleF_seven {F : Type*} [Field F] (ζ : Fin 7 → F) (a : Fin 5 → Fin 7) :
    tupleF ζ a = ∑ i : Fin 4, tupleG ζ (a ∘ i.succ.succAbove) := by
  obtain ⟨e, he⟩ := powersetCard_pred_equiv 3
  rw [tupleF_def]; simp only [show (3 : ℕ) ≤ 7 by decide, ↓reduceDIte, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (tupleG ζ) (funext (Fin.cases
    (by simp [Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)]) fun l ↦ ?_))
  simp only [Fin.cons_succ, Function.comp_apply, he i, Fin.succAboveOrderEmb_apply,
    Fin.succ_succAbove_succ]; rfl
/-- For $n = 8$, $f^{(8)}$ sums $g^{(7)}$ over omitting each of the $5$ tail entries. -/
theorem tupleF_eight {F : Type*} [Field F] (ζ : Fin 8 → F) (a : Fin 6 → Fin 8) :
    tupleF ζ a = ∑ i : Fin 5, tupleG ζ (a ∘ i.succ.succAbove) := by
  obtain ⟨e, he⟩ := powersetCard_pred_equiv 4
  rw [tupleF_def]; simp only [show (3 : ℕ) ≤ 8 by decide, ↓reduceDIte, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (tupleG ζ) (funext (Fin.cases
    (by simp [Fin.succAbove_of_castSucc_lt i.succ 0 (Fin.succ_pos i)]) fun l ↦ ?_))
  simp only [Fin.cons_succ, Function.comp_apply, he i, Fin.succAboveOrderEmb_apply,
    Fin.succ_succAbove_succ]; rfl
/-- Order-free function $g^{(n)}$ extended by zero outside an $(n - 3)$-simplex `s : Simplex n`. -/
def simplexG {n : ℕ} {F : Type*} [Field F] (s : Simplex n) (ζ : Fin n → F) (x : Fin n) : F :=
  if x ∈ s.val then (∏ y ∈ s.val.erase x, (ζ x - ζ y))⁻¹ else 0
theorem simplexG_def {n : ℕ} {F : Type*} [Field F] (s : Simplex n) (ζ : Fin n → F) (x : Fin n) :
    simplexG s ζ x = if x ∈ s.val then (∏ y ∈ s.val.erase x, (ζ x - ζ y))⁻¹ else 0 := rfl
@[simp, grind =] theorem simplexG_of_mem {n : ℕ} {F : Type*} [Field F] {s : Simplex n}
    (ζ : Fin n → F) {x : Fin n} (hx : x ∈ s) :
    simplexG s ζ x = (∏ y ∈ s.val.erase x, (ζ x - ζ y))⁻¹ := by
  have hx' : x ∈ s.val := hx; simp [simplexG, hx']
@[simp, grind =] theorem simplexG_of_notMem {n : ℕ} {F : Type*} [Field F] {s : Simplex n}
    (ζ : Fin n → F) {x : Fin n} (hx : x ∉ s) : simplexG s ζ x = 0 := by
  have hx' : x ∉ s.val := hx; simp [simplexG, hx']
/-- Order-free vector $f^{(n)}_{a_1\cdots a_{n-2}} \in F^n$ associated to `s : Simplex n`. -/
def simplexVector {n : ℕ} {F : Type*} [Field F] (s : Simplex n) (ζ : Fin n → F) (x : Fin n) : F :=
  if x ∈ s.val then ∑ U ∈ (s.val.erase x).powersetCard (n / 2), (∏ y ∈ U, (ζ x - ζ y))⁻¹ else 0
theorem simplexVector_def {n : ℕ} {F : Type*} [Field F] (s : Simplex n) (ζ : Fin n → F)
    (x : Fin n) : simplexVector s ζ x = if x ∈ s.val then
      ∑ U ∈ (s.val.erase x).powersetCard (n / 2), (∏ y ∈ U, (ζ x - ζ y))⁻¹ else 0 := rfl
@[simp, grind =] theorem simplexVector_of_mem {n : ℕ} {F : Type*} [Field F] {s : Simplex n}
    (ζ : Fin n → F) {x : Fin n} (hx : x ∈ s) :
    simplexVector s ζ x = ∑ U ∈ (s.val.erase x).powersetCard (n / 2), (∏ y ∈ U, (ζ x - ζ y))⁻¹ := by
  have hx' : x ∈ s.val := hx; simp [simplexVector, hx']
@[simp, grind =] theorem simplexVector_of_notMem {n : ℕ} {F : Type*} [Field F] {s : Simplex n}
    (ζ : Fin n → F) {x : Fin n} (hx : x ∉ s) : simplexVector s ζ x = 0 := by
  have hx' : x ∉ s.val := hx; simp [simplexVector, hx']
/-- Bridge between `simplexVector` and `tupleF` along `ofFinEmbEquiv.symm s` ($3 \le n$). -/
theorem simplexVector_ofFinEmbEquiv_symm_apply {n : ℕ} (hn : 3 ≤ n) {F : Type*} [Field F]
    (s : Simplex n) (ζ : Fin n → F) (i : Fin (n - 2)) :
    simplexVector s ζ (Set.powersetCard.ofFinEmbEquiv.symm s i) =
      tupleF ζ (moveToFront (Set.powersetCard.ofFinEmbEquiv.symm s) i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let a : Fin (m + 1) ↪o Fin (m + 3) := Set.powersetCard.ofFinEmbEquiv.symm s
  have hai : a i ∈ s := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (a i)).mp ⟨i, rfl⟩
  rw [simplexVector_of_mem ζ hai, tupleF_def]; simp only [hn, ↓reduceDIte]
  let g : Fin m ↪o Fin (m + 3) := i.succAboveOrderEmb.trans a
  have hmap : Finset.univ.map g.toEmbedding = s.val.erase (a i) := by
    ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ ⟨fun h ↦ Fin.succAbove_ne i k (a.injective h),
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i.succAbove k, rfl⟩⟩,
      fun ⟨hne, hys⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s y).mpr hys
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = i ↦ hne (h ▸ rfl)); exact ⟨k, rfl⟩
  rw [← hmap, Finset.powersetCard_map, Finset.sum_map, moveToFront_succ]
  let e : Set.powersetCard (Fin m) ((m + 3) / 2) ≃
      (Finset.univ : Finset (Fin m)).powersetCard ((m + 3) / 2) :=
    ⟨fun I ↦ ⟨I.val, Finset.mem_powersetCard.mpr
       ⟨Finset.subset_univ _, Set.powersetCard.card_eq I⟩⟩,
     fun U ↦ ⟨U.val, Set.powersetCard.mem_iff.mpr (Finset.mem_powersetCard.mp U.2).2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Finset.sum_attach ((Finset.univ : Finset (Fin m)).powersetCard ((m + 3) / 2)),
    ← Finset.univ_eq_attach, ← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [tupleG_cons]; congr 1; change (∏ y ∈ I.val.map g.toEmbedding, (ζ (a i) - ζ y)) = _
  rw [Finset.prod_map, ← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm I
    (fun k ↦ ζ (a i) - ζ (g.toEmbedding k))]; exact Finset.prod_congr rfl fun _ _ ↦ rfl
/-! ### 3. Vanishing power sums for $g^{(n)}$ and $f^{(n)}$ -/
private lemma sum_inv_prod_sub_mul_pow_eq_zero {α : Type*} [DecidableEq α] {F : Type*} [Field F]
    {S : Finset α} {z : α → F} (hz : Set.InjOn z S) {m : ℕ} (hm : m + 1 < S.card) :
    ∑ x ∈ S, (∏ y ∈ S.erase x, (z x - z y))⁻¹ * z x ^ m = 0 := by
  have hcoeff := Lagrange.coeff_eq_sum hz (P := X ^ m) (by
    rw [degree_X_pow]; exact Nat.cast_lt.mpr (by omega))
  rw [coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega] at hcoeff
  simpa [div_eq_mul_inv, mul_comm] using hcoeff.symm
section PowerSums
variable {n : ℕ} {F : Type*} [Field F] {ζ : Fin n → F}
/-- Power-sum vanishing for `simplexG` on `s` ($3 \le n$, injective `ζ`, $m < n - 3$). -/
theorem sum_simplexG_mul_pow_eq_zero (hn : 3 ≤ n) (hζ : Function.Injective ζ) (s : Simplex n)
    {m : ℕ} (hm : m < n - 3) : ∑ x ∈ s.val, simplexG s ζ x * ζ x ^ m = 0 := by
  have hcard : s.val.card = n - 2 := Set.powersetCard.card_eq s
  exact (Finset.sum_congr rfl fun x hx ↦ by rw [simplexG_of_mem ζ hx]).trans
    (sum_inv_prod_sub_mul_pow_eq_zero hζ.injOn (by omega))
/-- Ambient-sum form of `sum_simplexG_mul_pow_eq_zero` over `Fin n`. -/
theorem sum_univ_simplexG_mul_pow_eq_zero (hn : 3 ≤ n) (hζ : Function.Injective ζ) (s : Simplex n)
    {m : ℕ} (hm : m < n - 3) : ∑ x : Fin n, simplexG s ζ x * ζ x ^ m = 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ s.val)
    (fun x _ hx ↦ by rw [simplexG_of_notMem ζ hx, zero_mul])]
  exact sum_simplexG_mul_pow_eq_zero hn hζ s hm
/-- Tuple-level form of power-sum vanishing for `tupleG` ($d < m$). -/
theorem sum_tupleG_mul_pow_eq_zero {m : ℕ} {a : Fin (m + 1) → Fin n}
    (ha : Function.Injective (ζ ∘ a)) {d : ℕ} (hd : d < m) :
    ∑ i : Fin (m + 1), tupleG ζ (Fin.cons (a i) (a ∘ i.succAbove)) * ζ (a i) ^ d = 0 := by
  have hz : Set.InjOn (ζ ∘ a) ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := ha.injOn
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (sum_inv_prod_sub_mul_pow_eq_zero hz (m := d) (by simp; omega))
  have herase : (Finset.univ : Finset (Fin (m + 1))).erase i =
      Finset.univ.map i.succAboveOrderEmb.toEmbedding := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    exact ⟨Fin.exists_succAbove_eq, fun ⟨y, hy⟩ ↦ hy ▸ Fin.succAbove_ne i y⟩
  rw [tupleG_cons]; congr 2; rw [herase, Finset.prod_map]; rfl
/-- Power-sum vanishing for `simplexVector` on `s` (injective `ζ`, $m < \lfloor n / 2 \rfloor$). -/
theorem sum_simplexVector_mul_pow_eq_zero (hζ : Function.Injective ζ) (s : Simplex n)
    {m : ℕ} (hm : m < n / 2) : ∑ x ∈ s.val, simplexVector s ζ x * ζ x ^ m = 0 := by
  have h1 : ∑ x ∈ s.val, simplexVector s ζ x * ζ x ^ m = ∑ x ∈ s.val,
      ∑ U ∈ (s.val.erase x).powersetCard (n / 2), (∏ y ∈ U, (ζ x - ζ y))⁻¹ * ζ x ^ m :=
    Finset.sum_congr rfl fun x hx ↦ by rw [simplexVector_of_mem ζ hx, Finset.sum_mul]
  have hswap : ∑ p ∈ s.val.sigma (fun x ↦ (s.val.erase x).powersetCard (n / 2)),
        (∏ y ∈ p.2, (ζ p.1 - ζ y))⁻¹ * ζ p.1 ^ m =
      ∑ q ∈ (s.val.powersetCard (n / 2 + 1)).sigma (fun W ↦ W),
        (∏ y ∈ q.1.erase q.2, (ζ q.2 - ζ y))⁻¹ * ζ q.2 ^ m := by
    refine Finset.sum_nbij' (fun p ↦ ⟨insert p.1 p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1.erase q.2⟩)
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun _ hq ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨hx, hU⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hUsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx
        (hUsub.trans (Finset.erase_subset _ _)), ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_erase.mp (hUsub h)).1 rfl), hUcard]
    · obtain ⟨hW, hx⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hWsub, hWcard⟩ := Finset.mem_powersetCard.mp hW
      refine Finset.mem_sigma.mpr ⟨hWsub hx, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase q.2 hWsub, by rw [Finset.card_erase_of_mem hx, hWcard]; omega⟩⟩
    · obtain ⟨_, hU⟩ := Finset.mem_sigma.mp hp; ext <;> simp [Finset.erase_insert
        (fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU).1 h)).1 rfl)]
    · obtain ⟨_, hx⟩ := Finset.mem_sigma.mp hq; ext <;> simp [Finset.insert_erase hx]
    · obtain ⟨_, hU⟩ := Finset.mem_sigma.mp hp; simp [Finset.erase_insert
        (fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU).1 h)).1 rfl)]
  rw [h1, Finset.sum_sigma', hswap, ← Finset.sum_sigma' (s.val.powersetCard (n / 2 + 1))
    (fun W ↦ W) (fun W x ↦ (∏ y ∈ W.erase x, (ζ x - ζ y))⁻¹ * ζ x ^ m)]
  refine Finset.sum_eq_zero fun W hW ↦ ?_
  have hWcard : W.card = n / 2 + 1 := (Finset.mem_powersetCard.mp hW).2
  exact sum_inv_prod_sub_mul_pow_eq_zero hζ.injOn (by omega)
/-- Ambient-sum form of `sum_simplexVector_mul_pow_eq_zero` over `Fin n`. -/
theorem sum_univ_simplexVector_mul_pow_eq_zero (hζ : Function.Injective ζ) (s : Simplex n)
    {m : ℕ} (hm : m < n / 2) : ∑ x : Fin n, simplexVector s ζ x * ζ x ^ m = 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ s.val)
    (fun x _ hx ↦ by rw [simplexVector_of_notMem ζ hx, zero_mul])]
  exact sum_simplexVector_mul_pow_eq_zero hζ s hm
/-- Tuple-level power-sum vanishing for `tupleF` ($3 \le n$, $m < \lfloor n / 2 \rfloor$). -/
theorem sum_tupleF_moveToFront_mul_pow_eq_zero (hn : 3 ≤ n) (hζ : Function.Injective ζ)
    {a : Fin (n - 2) ↪o Fin n} {m : ℕ} (hm : m < n / 2) :
    ∑ i : Fin (n - 2), tupleF ζ (moveToFront a i) * ζ (a i) ^ m = 0 := by
  let s : Simplex n := Set.powersetCard.ofFinEmbEquiv a
  have ha : Set.powersetCard.ofFinEmbEquiv.symm s = a := Equiv.symm_apply_apply _ a
  rw [show ∑ i : Fin (n - 2), tupleF ζ (moveToFront a i) * ζ (a i) ^ m =
      ∑ x ∈ s.val, simplexVector s ζ x * ζ x ^ m by
    rw [← Set.powersetCard.sum_comp_ofFinEmbEquiv_symm s (fun x ↦ simplexVector s ζ x * ζ x ^ m)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [simplexVector_ofFinEmbEquiv_symm_apply hn s ζ i, ha]]
  exact sum_simplexVector_mul_pow_eq_zero hζ s hm
/-- Every `simplexVector s ζ` lies in `Matrix.dotOrthogonal (vandermondeSubspace ζ)`. -/
theorem simplexVector_mem_dotOrthogonal_vandermondeSubspace (hζ : Function.Injective ζ)
    (s : Simplex n) : simplexVector s ζ ∈ Matrix.dotOrthogonal (vandermondeSubspace ζ) := by
  rw [Matrix.mem_dotOrthogonal_iff]; intro u hu; rw [vandermondeSubspace_def] at hu
  refine Submodule.span_induction ?_ (dotProduct_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [dotProduct_add, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [dotProduct_smul, hx, smul_zero]) hu
  rintro _ ⟨r, rfl⟩; simpa [dotProduct, Matrix.row_apply] using
    sum_univ_simplexVector_mul_pow_eq_zero hζ s r.isLt
end PowerSums
/-! ### 4. Pivot-omitting linear independence and span dimension -/
section PivotHelpers
private lemma hasseDeriv_succ_X_sub_C_mul {R : Type*} [CommRing R] (c : R) (P : R[X]) (k : ℕ) :
    hasseDeriv (k + 1) ((X - C c) * P) = (X - C c) * hasseDeriv (k + 1) P + hasseDeriv k P := by
  have h0 : (0, k + 1) ∈ Finset.antidiagonal (k + 1) := Finset.mem_antidiagonal.mpr (zero_add _)
  have h1 : (1, k) ∈ (Finset.antidiagonal (k + 1)).erase (0, k + 1) :=
    Finset.mem_erase.mpr ⟨by simp, Finset.mem_antidiagonal.mpr (Nat.one_add k)⟩
  rw [hasseDeriv_mul, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1,
    hasseDeriv_zero', hasseDeriv_one', show derivative (X - C c) = 1 by simp, one_mul]
  suffices ∑ ij ∈ ((Finset.antidiagonal (k + 1)).erase (0, k + 1)).erase (1, k),
      hasseDeriv ij.1 (X - C c) * hasseDeriv ij.2 P = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hij ↦ ?_
  obtain ⟨hne1, hij'⟩ := Finset.mem_erase.mp hij; obtain ⟨hne0, had⟩ := Finset.mem_erase.mp hij'
  have hsum : a + b = k + 1 := Finset.mem_antidiagonal.mp had
  have hge2 : 2 ≤ a := by
    by_contra hlt; rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · exact hne0 (Prod.ext rfl (by omega))
    · exact hne1 (Prod.ext rfl (by omega))
  rw [hasseDeriv_eq_zero_of_lt_natDegree _ _
    (lt_of_le_of_lt (natDegree_X_sub_C_le c) (by omega)), zero_mul]
private lemma eval_hasseDeriv_nodal {R : Type*} [CommRing R] {α : Type*} (S : Finset α)
    (g : α → R) (x : R) : ∀ {k : ℕ}, k ≤ S.card → (hasseDeriv k (Lagrange.nodal S g)).eval x =
      ∑ V ∈ S.powersetCard (S.card - k), ∏ u ∈ V, (x - g u) := by
  classical induction S using Finset.induction_on with
  | empty => intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; simp [Lagrange.nodal_empty]
  | insert a t hat ih =>
    intro k hk; have hcard_ins : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem hat
    cases k with
    | zero => rw [hasseDeriv_zero', Lagrange.eval_nodal, Nat.sub_zero, Finset.powersetCard_self,
        Finset.sum_singleton]
    | succ k' =>
      have hk' : k' ≤ t.card := by omega
      rw [Lagrange.nodal_insert_eq_nodal hat, hasseDeriv_succ_X_sub_C_mul, eval_add, eval_mul,
        eval_sub, eval_X, eval_C, show (insert a t).card - (k' + 1) = t.card - k' by omega]
      rcases hk'.eq_or_lt with rfl | hlt
      · have hdeg : (Lagrange.nodal t g).natDegree < t.card + 1 := by
          rw [Lagrange.nodal_eq]; exact lt_of_le_of_lt
            ((Polynomial.natDegree_prod_le t fun i ↦ X - C (g i)).trans
              (by simpa using Finset.sum_le_card_nsmul t _ 1 fun i _ ↦ natDegree_X_sub_C_le (g i)))
            (Nat.lt_succ_self _)
        rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg, eval_zero, mul_zero, zero_add,
          ih le_rfl, Nat.sub_self, Finset.powersetCard_zero, Finset.powersetCard_zero]
      · rw [ih (Nat.succ_le_of_lt hlt), ih hk', show t.card - k' = (t.card - (k' + 1)) + 1 by omega]
        set m := t.card - (k' + 1)
        have hdisj : Disjoint (t.powersetCard (m + 1)) ((t.powersetCard m).image (insert a)) :=
          Finset.disjoint_left.mpr fun V hV hVi ↦ by
            obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hVi
            exact hat ((Finset.mem_powersetCard.mp hV).1 (Finset.mem_insert_self a W))
        have hinj : Set.InjOn (insert a)
            ((t.powersetCard m : Finset (Finset α)) : Set (Finset α)) := fun W₁ h₁ W₂ h₂ heq ↦ by
          have ha₁ : a ∉ W₁ := fun h ↦ hat ((Finset.mem_powersetCard.mp h₁).1 h)
          have ha₂ : a ∉ W₂ := fun h ↦ hat ((Finset.mem_powersetCard.mp h₂).1 h)
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congrArg (·.erase a) heq
        rw [Finset.powersetCard_succ_insert hat m, Finset.sum_union hdisj, Finset.sum_image hinj,
          Finset.mul_sum, add_comm]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun W hW ↦ (Finset.prod_insert
          (f := fun u ↦ x - g u) fun h ↦ hat ((Finset.mem_powersetCard.mp hW).1 h)).symm)
private lemma coeff_nodal_erase_formula {F : Type*} [Field F] {α : Type*} [DecidableEq α]
    {U₀ : Finset α} {ζ : α → F} {r : α} (hr : r ∈ U₀) :
    ∀ {s : ℕ}, s ≤ U₀.card - 1 → (Lagrange.nodal (U₀.erase r) ζ).coeff (U₀.card - 1 - s) =
      ζ r ^ s + ∑ u ∈ Finset.range s, (Lagrange.nodal U₀ ζ).coeff (U₀.card - s + u) * ζ r ^ u := by
  have hpos : 1 ≤ U₀.card := Finset.card_pos.mpr ⟨r, hr⟩
  have hrec : ∀ j : ℕ, (Lagrange.nodal (U₀.erase r) ζ).coeff j =
      (Lagrange.nodal U₀ ζ).coeff (j + 1) + ζ r * (Lagrange.nodal (U₀.erase r) ζ).coeff (j + 1) :=
    fun j ↦ by
      have hc := congrArg (·.coeff (j + 1)) (Lagrange.nodal_eq_mul_nodal_erase (v := ζ) hr)
      rw [sub_mul, mul_comm X _, coeff_sub, coeff_mul_X, coeff_C_mul] at hc; linear_combination -hc
  intro s; induction s with
  | zero =>
    intro _; have hdeg : (Lagrange.nodal (U₀.erase r) ζ).natDegree = U₀.card - 1 := by
      rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hr]
    rw [Nat.sub_zero, ← hdeg, Lagrange.nodal_monic.coeff_natDegree]; simp
  | succ s ih =>
    intro hs
    rw [hrec (U₀.card - 1 - (s + 1)), show (U₀.card - 1 - (s + 1)) + 1 = U₀.card - 1 - s by omega,
      ih (by omega), Finset.sum_range_succ', show U₀.card - 1 - s = U₀.card - (s + 1) + 0 by omega,
      mul_add, ← pow_succ', Finset.mul_sum, Finset.sum_congr rfl fun x _ ↦ show
        ζ r * ((Lagrange.nodal U₀ ζ).coeff (U₀.card - s + x) * ζ r ^ x) =
          (Lagrange.nodal U₀ ζ).coeff (U₀.card - (s + 1) + (x + 1)) * ζ r ^ (x + 1) by
        rw [show U₀.card - s + x = U₀.card - (s + 1) + (x + 1) by omega, pow_succ']; ring]; ring
private lemma finrank_dotOrthogonal_vandermondeSubspace_sup_single {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] {ζ : Fin n → F} (hζ : Function.Injective ζ) (q : Fin n) :
    Module.finrank F (Matrix.dotOrthogonal (vandermondeSubspace ζ ⊔
      Submodule.span F {Pi.single q 1})) = (n - 1) / 2 := by
  have hsingle_ne : (Pi.single q (1 : F) : Fin n → F) ≠ 0 :=
    fun h ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h q)
  have hdisj : Disjoint (vandermondeSubspace ζ) (Submodule.span F {Pi.single q (1 : F)}) := by
    rw [Submodule.disjoint_span_singleton' hsingle_ne, vandermondeSubspace_def]; intro hmem
    obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    let P : F[X] := ∑ r : Fin (n / 2), C (α r) * X ^ (r : ℕ)
    have hdeg : P.degree < (Finset.univ.erase q).card := (degree_sum_le Finset.univ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun r _ ↦ (degree_C_mul_X_pow_le _ _).trans_lt
        (Nat.cast_lt.mpr (by rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ,
          Fintype.card_fin]; have := r.isLt; omega)))
    have hP0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (Finset.univ.erase q)
      hζ.injOn hdeg fun x hx ↦ by
        have hx' := congrFun hα x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
          vandermondeMatrix_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hx).1] at hx'
        simpa [P, eval_finsetSum] using hx'
    have hq := congrFun hα q; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.row_apply, vandermondeMatrix_apply, Pi.single_eq_same] at hq
    have hPq : P.eval (ζ q) = 1 := by simpa [P, eval_finsetSum] using hq
    rw [hP0, eval_zero] at hPq; exact zero_ne_one hPq
  have h := Submodule.finrank_sup_add_finrank_inf_eq (vandermondeSubspace ζ)
    (Submodule.span F {Pi.single q (1 : F)})
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_vandermondeSubspace hζ,
    finrank_span_singleton hsingle_ne] at h
  have horth := Matrix.finrank_add_finrank_dotOrthogonal
    (vandermondeSubspace ζ ⊔ Submodule.span F {Pi.single q 1})
  rw [h, Fintype.card_fin] at horth; omega
private lemma simplexVector_simplexOmitting_mem_dotOrthogonal_sup {n : ℕ} (hn : 2 ≤ n)
    {F : Type*} [Field F] {ζ : Fin n → F} (hζ : Function.Injective ζ) (q x : Fin n) (hqx : q ≠ x) :
    simplexVector (simplexOmitting hn q x hqx) ζ ∈
      Matrix.dotOrthogonal (vandermondeSubspace ζ ⊔ Submodule.span F {Pi.single q 1}) := by
  rw [Matrix.mem_dotOrthogonal_iff]; intro u hu
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
  rw [dotProduct_add, Matrix.mem_dotOrthogonal_iff.mp
    (simplexVector_mem_dotOrthogonal_vandermondeSubspace hζ _) v hv, zero_add]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; simp [dotProduct_smul]
end PivotHelpers
section PivotCharZero
variable {n : ℕ} {F : Type*} [Field F] [CharZero F] {ζ : Fin n → F}
/-- For $5 \le n$ and `[CharZero F]` with injective `ζ`, any $\lfloor (n - 1) / 2 \rfloor$ simplex
vectors omitting $q$ and distinct second vertices $b_m \ne q$ are linearly independent over $F$. -/
theorem linearIndependent_simplexVector_simplexOmitting (hn : 5 ≤ n) (hζ : Function.Injective ζ)
    (q : Fin n) (b : Fin ((n - 1) / 2) ↪ Fin n) (hb : ∀ m, q ≠ b m) :
    LinearIndependent F (fun m : Fin ((n - 1) / 2) ↦
      simplexVector (simplexOmitting (by omega) q (b m) (hb m)) ζ) := by
  classical
  have hn2 : 2 ≤ n := by omega
  let p := n / 2; let d := (n - 1) / 2; have hd2 : 2 ≤ d := by omega
  let U₀ : Finset (Fin n) := Finset.univ.erase q
  have hU₀_card : U₀.card = p + d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin]; omega
  have hb_mem : ∀ m : Fin d, b m ∈ U₀ := fun m ↦
    Finset.mem_erase.mpr ⟨(hb m).symm, Finset.mem_univ _⟩
  let A : F[X] := Lagrange.nodal U₀ ζ
  let Ar : Fin n → F[X] := fun r ↦ Lagrange.nodal (U₀.erase r) ζ
  let Q : Fin n → F[X] := fun r ↦ (X - C (ζ r)) * hasseDeriv (p + 1) (Ar r)
  have hQ_sub : ∀ r ∈ U₀, Q r = hasseDeriv (p + 1) A - hasseDeriv p (Ar r) := fun r hr ↦ by
    have hd := hasseDeriv_succ_X_sub_C_mul (ζ r) (Ar r) p
    rw [← Lagrange.nodal_eq_mul_nodal_erase hr] at hd; exact eq_sub_of_add_eq hd.symm
  have hQ_deg : ∀ r ∈ U₀, (Q r).natDegree ≤ d - 1 := fun r hr ↦ by
    rw [hQ_sub r hr]; refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_hasseDeriv_le A (p + 1)).trans ?_
      rw [Lagrange.natDegree_nodal, hU₀_card]; omega
    · refine (natDegree_hasseDeriv_le (Ar r) p).trans ?_
      rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hr, hU₀_card]; omega
  have hQ_eval : ∀ (r : Fin n) (hr : q ≠ r) (k : Fin n), k ∈ U₀ →
      simplexVector (simplexOmitting hn2 q r hr) ζ k * ∏ u ∈ U₀.erase k, (ζ k - ζ u) =
        (Q r).eval (ζ k) := by
    intro r hr k hk; have hrU : r ∈ U₀ := Finset.mem_erase.mpr ⟨hr.symm, Finset.mem_univ _⟩
    by_cases hkr : k = r
    · subst hkr; rw [simplexVector_of_notMem ζ (by simp), zero_mul]; simp [Q]
    · have hks : k ∈ simplexOmitting hn2 q r hr :=
        (mem_simplexOmitting_iff hn2 hr).mpr ⟨(Finset.mem_erase.mp hk).1, hkr⟩
      have hsval : (simplexOmitting hn2 q r hr).val = U₀.erase r := by
        ext z; simp only [coe_simplexOmitting, Finset.mem_compl, Finset.mem_insert,
          Finset.mem_singleton, not_or, U₀, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
      let W : Finset (Fin n) := (U₀.erase r).erase k
      have hprod_split : ∏ u ∈ U₀.erase k, (ζ k - ζ u) = (ζ k - ζ r) * ∏ u ∈ W, (ζ k - ζ u) := by
        rw [← Finset.mul_prod_erase (U₀.erase k) (fun u ↦ ζ k - ζ u)
          (Finset.mem_erase.mpr ⟨Ne.symm hkr, hrU⟩), Finset.erase_right_comm]
      have hW_card : W.card = p + d - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkr, hk⟩),
          Finset.card_erase_of_mem hrU, hU₀_card]; omega
      rw [simplexVector_of_mem ζ hks, show (simplexOmitting hn2 q r hr).val.erase k = W by
        rw [hsval], hprod_split, ← mul_assoc, mul_comm _ (ζ k - ζ r), mul_assoc, Finset.sum_mul]
      have hclear : ∑ U ∈ W.powersetCard p, (∏ y ∈ U, (ζ k - ζ y))⁻¹ * ∏ u ∈ W, (ζ k - ζ u) =
          ∑ U ∈ W.powersetCard p, ∏ u ∈ W \ U, (ζ k - ζ u) := Finset.sum_congr rfl fun U hU ↦ by
        have hUsub := (Finset.mem_powersetCard.mp hU).1
        rw [← Finset.prod_sdiff hUsub, mul_comm (∏ u ∈ W \ U, _), inv_mul_cancel_left₀
          (Finset.prod_ne_zero_iff.mpr fun y hy ↦
            sub_ne_zero.mpr (hζ.ne (Finset.mem_erase.mp (hUsub hy)).1.symm))]
      have hsdiff : ∀ {a b : ℕ}, a + b = p + d - 2 → ∀ S ∈ W.powersetCard a,
          W \ S ∈ W.powersetCard b := fun hab S hS ↦ by
        obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
          rw [Finset.card_sdiff_of_subset hs, hW_card, hc]; omega⟩
      have hcompl : ∑ U ∈ W.powersetCard p, ∏ u ∈ W \ U, (ζ k - ζ u) =
          ∑ V ∈ W.powersetCard (d - 2), ∏ u ∈ V, (ζ k - ζ u) :=
        Finset.sum_nbij' (W \ ·) (W \ ·) (hsdiff (by omega)) (hsdiff (by omega))
          (fun _ hU ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hU).1)
          (fun _ hV ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hV).1) (fun _ _ ↦ rfl)
      have hAr_card : (U₀.erase r).card = p + d - 1 := by
        rw [Finset.card_erase_of_mem hrU, hU₀_card]
      have heval_hd : (hasseDeriv (p + 1) (Ar r)).eval (ζ k) =
          ∑ V ∈ W.powersetCard (d - 2), ∏ u ∈ V, (ζ k - ζ u) := by
        rw [eval_hasseDeriv_nodal (U₀.erase r) ζ (ζ k) (by omega),
          show (U₀.erase r).card - (p + 1) = d - 2 by omega]
        refine (Finset.sum_subset (Finset.powersetCard_mono (Finset.erase_subset k _)) ?_).symm
        intro V hV hVW; rw [Finset.mem_powersetCard] at hV hVW
        exact Finset.prod_eq_zero (by by_contra hkV; exact hVW ⟨fun z hz ↦ Finset.mem_erase.mpr
          ⟨fun e ↦ hkV (e ▸ hz), hV.1 hz⟩, hV.2⟩) (sub_self _)
      rw [hclear, hcompl]; simp [Q, heval_hd]
  rw [Fintype.linearIndependent_iff]; intro c hc; let P : F[X] := ∑ m : Fin d, c m • Q (b m)
  have hP_deg : P.degree < U₀.card := (degree_le_natDegree.trans (Nat.cast_le.mpr
    ((natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun m _ ↦
      (natDegree_smul_le (c m) (Q (b m))).trans (hQ_deg (b m) (hb_mem m)))))).trans_lt
    (Nat.cast_lt.mpr (by omega))
  have hP_eval : ∀ k ∈ U₀, P.eval (ζ k) = 0 := fun k hk ↦ by
    have hck := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
    have hterm : ∑ m : Fin d, (c m • Q (b m)).eval (ζ k) =
        (∑ m : Fin d, c m * simplexVector (simplexOmitting hn2 q (b m) (hb m)) ζ k) *
          ∏ u ∈ U₀.erase k, (ζ k - ζ u) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by
        rw [eval_smul, smul_eq_mul, ← hQ_eval (b m) (hb m) k hk, mul_assoc]
    rw [eval_finsetSum, hterm, hck, zero_mul]
  have hP0 := Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero U₀ hζ.injOn hP_deg hP_eval
  have hcoeff_rel : ∀ t : ℕ, (((t + (p + 1)).choose (p + 1) : F) * A.coeff (t + p + 1)) *
      (∑ m : Fin d, c m) - ((t + p).choose p : F) * (∑ m : Fin d, c m * (Ar (b m)).coeff (t + p)) =
      0 := fun t ↦ by
    have ht0 : P.coeff t = 0 := by rw [hP0, coeff_zero]
    rw [finsetSum_coeff] at ht0
    rw [← ht0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [show (c m • Q (b m)).coeff t = c m * (Q (b m)).coeff t from smul_eq_mul _ _,
        hQ_sub (b m) (hb_mem m), coeff_sub, hasseDeriv_coeff,
        hasseDeriv_coeff, show t + (p + 1) = t + p + 1 by omega]; ring
  have hsum_c : ∑ m : Fin d, c m = 0 := by
    have ht := hcoeff_rel (d - 1)
    have hA_top : A.coeff (d - 1 + p + 1) = 1 :=
      (show d - 1 + p + 1 = A.natDegree by rw [Lagrange.natDegree_nodal]; omega) ▸
        Lagrange.nodal_monic.coeff_natDegree
    have hAr_top : ∀ m : Fin d, (Ar (b m)).coeff (d - 1 + p) = 1 := fun m ↦
      (show d - 1 + p = (Ar (b m)).natDegree by
        rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem (hb_mem m)]; omega) ▸
        Lagrange.nodal_monic.coeff_natDegree
    simp only [hA_top, mul_one, hAr_top, ← sub_mul] at ht
    refine (mul_eq_zero.mp ht).resolve_left ?_
    rw [show (d - 1 + (p + 1)).choose (p + 1) = (d - 1 + p).choose p + (d - 1 + p).choose (p + 1) by
      rw [show d - 1 + (p + 1) = (d - 1 + p) + 1 by omega, Nat.choose_succ_succ', add_comm],
      Nat.cast_add, add_sub_cancel_left]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hS_coeff : ∀ s < d, ∑ m : Fin d, c m * (Ar (b m)).coeff (U₀.card - 1 - s) = 0 := by
    intro s hs; have ht := hcoeff_rel (d - 1 - s)
    rw [hsum_c, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at ht
    have h0 := ht.resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left p _)).ne')
    rwa [show d - 1 - s + p = U₀.card - 1 - s by omega] at h0
  have hpow : ∀ s : ℕ, s < d → ∑ m : Fin d, c m * ζ (b m) ^ s = 0 := fun s ↦ by
    induction s using Nat.strongRecOn with | ind s ih =>
      intro hs; have hsc := hS_coeff s hs
      have hexp : ∑ m : Fin d, c m * (Ar (b m)).coeff (U₀.card - 1 - s) =
          (∑ m : Fin d, c m * ζ (b m) ^ s) + ∑ u ∈ Finset.range s,
            A.coeff (U₀.card - s + u) * (∑ m : Fin d, c m * ζ (b m) ^ u) := by
        have h1 : ∀ m : Fin d, c m * (Ar (b m)).coeff (U₀.card - 1 - s) = c m * ζ (b m) ^ s +
            ∑ u ∈ Finset.range s, A.coeff (U₀.card - s + u) * (c m * ζ (b m) ^ u) := fun m ↦ by
          rw [coeff_nodal_erase_formula (hb_mem m) (by omega), mul_add, Finset.mul_sum]
          exact congrArg (c m * ζ (b m) ^ s + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        simp_rw [h1, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      have hlow : ∑ u ∈ Finset.range s, A.coeff (U₀.card - s + u) *
          (∑ m : Fin d, c m * ζ (b m) ^ u) = 0 := Finset.sum_eq_zero fun u hu ↦ by
        rw [ih u (Finset.mem_range.mp hu) ((Finset.mem_range.mp hu).trans hs), mul_zero]
      rwa [hexp, hlow, add_zero] at hsc
  exact congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hζ.comp b.injective)
    fun i : Fin d ↦ hpow i.val i.isLt)
/-- Composition form along `a : Fin (n - 1) ↪o Fin n` and `j : Fin ((n - 1) / 2) ↪ Fin (n - 1)`. -/
theorem linearIndependent_simplexVector_simplexOmitting_comp (hn : 5 ≤ n)
    (hζ : Function.Injective ζ) (q : Fin n) (a : Fin (n - 1) ↪o Fin n) (ha : ∀ i, q ≠ a i)
    (j : Fin ((n - 1) / 2) ↪ Fin (n - 1)) : LinearIndependent F (fun m : Fin ((n - 1) / 2) ↦
      simplexVector (simplexOmitting (by omega) q (a (j m)) (ha (j m))) ζ) :=
  linearIndependent_simplexVector_simplexOmitting hn hζ q (j.trans a.toEmbedding) fun m ↦ ha (j m)
/-- Input simplex vectors of `m : PachnerMove n` are linearly independent ($5 \le n$, char zero). -/
theorem PachnerMove.linearIndependent_simplexVector_inSimplex (hn : 5 ≤ n)
    (hζ : Function.Injective ζ) (m : PachnerMove n) : LinearIndependent F
      (fun j : Fin ((n - 1) / 2) ↦ simplexVector (m.inSimplex (by omega) j) ζ) := by
  let b : Fin ((n - 1) / 2) ↪ Fin n := ⟨fun j ↦ m.bEnum j.rev,
    fun _ _ h ↦ Fin.rev_injective (m.bEnum.injective h)⟩
  rw [show (fun j : Fin ((n - 1) / 2) ↦ simplexVector (m.inSimplex (by omega) j) ζ) =
      fun j ↦ simplexVector (simplexOmitting (by omega) m.q (b j) (m.bEnum_ne_q j.rev).symm) ζ from
      funext fun j ↦ by rw [PachnerMove.inSimplex_def]; rfl]
  exact linearIndependent_simplexVector_simplexOmitting hn hζ m.q b fun j ↦
    (m.bEnum_ne_q j.rev).symm
/-- For $5 \le n$ and `[CharZero F]`, the $n - 1$ simplex vectors omitting $q$ span
$(L \oplus F e_q)^\perp \subseteq F^n$. -/
theorem span_simplexVector_simplexOmitting_eq_dotOrthogonal (hn : 5 ≤ n)
    (hζ : Function.Injective ζ) (q : Fin n) : Submodule.span F
      {simplexVector (simplexOmitting (by omega) q x hqx) ζ | (x : Fin n) (hqx : q ≠ x)} =
      Matrix.dotOrthogonal (vandermondeSubspace ζ ⊔ Submodule.span F {Pi.single q 1}) := by
  have hle : Submodule.span F {simplexVector (simplexOmitting (by omega) q x hqx) ζ |
      (x : Fin n) (hqx : q ≠ x)} ≤ Matrix.dotOrthogonal (vandermondeSubspace ζ ⊔
      Submodule.span F {Pi.single q 1}) := by
    rw [Submodule.span_le]; rintro _ ⟨x, hqx, rfl⟩
    exact simplexVector_simplexOmitting_mem_dotOrthogonal_sup (by omega) hζ q x hqx
  refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
  rw [finrank_dotOrthogonal_vandermondeSubspace_sup_single (by omega) hζ q]; let m₀ := pivotMove q
  have hsub := Submodule.span_mono (R := F)
    (s := Set.range fun j : Fin ((n - 1) / 2) ↦ simplexVector (m₀.inSimplex (by omega) j) ζ)
    (t := {simplexVector (simplexOmitting (by omega) q x hqx) ζ | (x : Fin n) (hqx : q ≠ x)})
    (by rintro _ ⟨j, rfl⟩; dsimp only; rw [PachnerMove.inSimplex_def]
        exact ⟨m₀.bEnum j.rev, (m₀.bEnum_ne_q j.rev).symm, rfl⟩)
  calc (n - 1) / 2 = Module.finrank F (Submodule.span F
        (Set.range fun j : Fin ((n - 1) / 2) ↦ simplexVector (m₀.inSimplex (by omega) j) ζ)) := by
        rw [finrank_span_eq_card (m₀.linearIndependent_simplexVector_inSimplex hn hζ),
          Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono hsub
/-- The $n - 1$ simplex vectors omitting $q$ span a subspace of `finrank = (n - 1) / 2`. -/
theorem finrank_span_simplexVector_simplexOmitting (hn : 5 ≤ n) (hζ : Function.Injective ζ)
    (q : Fin n) : Module.finrank F (Submodule.span F
      {simplexVector (simplexOmitting (by omega) q x hqx) ζ | (x : Fin n) (hqx : q ≠ x)}) =
      (n - 1) / 2 := by
  rw [span_simplexVector_simplexOmitting_eq_dotOrthogonal hn hζ q,
    finrank_dotOrthogonal_vandermondeSubspace_sup_single (by omega) hζ q]
/-- Input simplex vectors of `m : PachnerMove n` span $(L \oplus F e_{m.q})^\perp$. -/
theorem PachnerMove.span_simplexVector_inSimplex_eq_dotOrthogonal (hn : 5 ≤ n)
    (hζ : Function.Injective ζ) (m : PachnerMove n) : Submodule.span F
      (Set.range fun j : Fin ((n - 1) / 2) ↦ simplexVector (m.inSimplex (by omega) j) ζ) =
      Matrix.dotOrthogonal (vandermondeSubspace ζ ⊔ Submodule.span F {Pi.single m.q 1}) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩; dsimp only; rw [PachnerMove.inSimplex_def]
    exact simplexVector_simplexOmitting_mem_dotOrthogonal_sup (by omega) hζ m.q _ _
  · rw [finrank_span_eq_card (m.linearIndependent_simplexVector_inSimplex hn hζ), Fintype.card_fin,
      finrank_dotOrthogonal_vandermondeSubspace_sup_single (by omega) hζ m.q]
/-- Every output simplex vector of `m : PachnerMove n` lies in the `F`-span of its input vectors. -/
theorem PachnerMove.simplexVector_outSimplex_mem_span_inSimplex (hn : 5 ≤ n)
    (hζ : Function.Injective ζ) (m : PachnerMove n) (i : Fin (n / 2)) :
    simplexVector (m.outSimplex (by omega) i) ζ ∈ Submodule.span F
      (Set.range fun j : Fin ((n - 1) / 2) ↦ simplexVector (m.inSimplex (by omega) j) ζ) := by
  rw [m.span_simplexVector_inSimplex_eq_dotOrthogonal hn hζ, PachnerMove.outSimplex_def]
  exact simplexVector_simplexOmitting_mem_dotOrthogonal_sup (by omega) hζ m.q _ _
end PivotCharZero
/-! ### 5. Generic formal variables and analysis of initial-triangulation vectors -/
/-- Canonical formal variables $\zeta_i = X_i \in \mathrm{Frac}(F_0[X_0, \dots, X_{n-1}])$. -/
noncomputable def genericZeta (F₀ : Type*) [CommRing F₀] (n : ℕ) :
    Fin n → FractionRing (MvPolynomial (Fin n) F₀) :=
  fun i ↦ algebraMap (MvPolynomial (Fin n) F₀) _ (MvPolynomial.X i)
theorem genericZeta_def (F₀ : Type*) [CommRing F₀] (n : ℕ) :
    genericZeta F₀ n = fun i ↦ algebraMap (MvPolynomial (Fin n) F₀) _ (MvPolynomial.X i) := rfl
@[simp, grind =] theorem genericZeta_apply (F₀ : Type*) [CommRing F₀] (n : ℕ) (i : Fin n) :
    genericZeta F₀ n i = algebraMap (MvPolynomial (Fin n) F₀) _ (MvPolynomial.X i) := rfl
/-- Over any nontrivial commutative ring `F₀`, `genericZeta F₀ n` is injective. -/
theorem genericZeta_injective (F₀ : Type*) [CommRing F₀] [Nontrivial F₀] (n : ℕ) :
    Function.Injective (genericZeta F₀ n) := (IsLocalization.injective
      (FractionRing (MvPolynomial (Fin n) F₀)) le_rfl).comp MvPolynomial.X_injective
private noncomputable def initialPairEquiv {n : ℕ} (hn : 2 ≤ n) :
    {p : Fin ((n - 1) / 2) × Fin ((n - 1) / 2) // p.2 ≤ p.1} ≃ initialTriangulation n :=
  Equiv.ofBijective (fun p ↦ ⟨initialPairEmbed hn p, by rw [initialTriangulation_def]; simp [hn]⟩)
    ⟨fun _ _ h ↦ (initialPairEmbed hn).injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      rw [initialTriangulation_def] at hx; simp only [hn, ↓reduceDIte, Finset.mem_map,
        Finset.mem_univ, true_and] at hx; obtain ⟨p, rfl⟩ := hx; exact ⟨p, rfl⟩⟩
private lemma initialPairEmbed_eq_simplexOmitting {n : ℕ} (hn : 2 ≤ n)
    (p : {p : Fin ((n - 1) / 2) × Fin ((n - 1) / 2) // p.2 ≤ p.1}) : initialPairEmbed hn p =
      simplexOmitting hn ⟨n - 2 - 2 * p.1.1.val, by have := p.1.1.isLt; omega⟩
        ⟨n - 1 - 2 * p.1.2.val, by have := p.1.2.isLt; omega⟩
        (by have : p.1.2.val ≤ p.1.1.val := p.2; have := p.1.1.isLt
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega) := rfl
private lemma mem_initialPairEmbed_iff {n : ℕ} (hn : 2 ≤ n)
    (p : {p : Fin ((n - 1) / 2) × Fin ((n - 1) / 2) // p.2 ≤ p.1}) (x : Fin n) :
    x ∈ initialPairEmbed hn p ↔ x.val ≠ n - 2 - 2 * p.1.1.val ∧ x.val ≠ n - 1 - 2 * p.1.2.val := by
  rw [initialPairEmbed_eq_simplexOmitting, mem_simplexOmitting_iff]; simp [Fin.ext_iff]
/-- For $n \in \{5, 6\}$, `simplexVector s ζ` coincides entrywise with `simplexG s ζ`. -/
theorem simplexVector_eq_simplexG_of_le_six {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≤ 6)
    {F : Type*} [Field F] (s : Simplex n) (ζ : Fin n → F) : simplexVector s ζ = simplexG s ζ := by
  ext x; by_cases hx : x ∈ s
  · rw [simplexVector_of_mem ζ hx, simplexG_of_mem ζ hx, ← show (s.val.erase x).card = n / 2 by
      rw [Finset.card_erase_of_mem hx, Set.powersetCard.card_eq]; omega,
      Finset.powersetCard_self, Finset.sum_singleton]
  · rw [simplexVector_of_notMem ζ hx, simplexG_of_notMem ζ hx]
section InitialTriangulationAmbientField
variable {n : ℕ} {F : Type*} [Field F] {ζ : Fin n → F}
/-- The `F`-span of initial-triangulation simplex vectors has dimension at most `n - n / 2`. -/
theorem finrank_span_initialTriangulation_simplexVector_le (hζ : Function.Injective ζ) :
    Module.finrank F (Submodule.span F (Set.range fun s : initialTriangulation n ↦
      simplexVector s.1 ζ)) ≤ n - n / 2 := by
  have h := Matrix.finrank_add_finrank_dotOrthogonal (vandermondeSubspace ζ)
  rw [finrank_vandermondeSubspace hζ, Fintype.card_fin] at h
  exact (show Module.finrank F (Matrix.dotOrthogonal (vandermondeSubspace ζ)) = n - n / 2 by
    omega) ▸ Submodule.finrank_mono (by
      rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩
      exact simplexVector_mem_dotOrthogonal_vandermondeSubspace hζ s.1)
/-- **Ambient-field refutation ($n \ge 7$)**: initial-triangulation vectors are `F`-dependent. -/
theorem not_linearIndependent_initialTriangulation_simplexVector (hn : 7 ≤ n)
    (hζ : Function.Injective ζ) :
    ¬ LinearIndependent F (fun s : initialTriangulation n ↦ simplexVector s.1 ζ) := fun hli ↦ by
  have hle := finrank_span_initialTriangulation_simplexVector_le hζ
  rw [finrank_span_eq_card hli, Fintype.card_coe, card_initialTriangulation (by omega)] at hle
  set d := (n - 1) / 2
  have : 3 ≤ d := by omega
  have : n - n / 2 ≤ d + 1 := by omega
  have := Nat.mul_div_cancel' (Nat.even_mul_succ_self d).two_dvd
  nlinarith
/-- Lower-triangular index-pair form of ambient-field linear dependence ($n \ge 7$). -/
theorem not_linearIndependent_initialPairEmbed_simplexVector (hn : 7 ≤ n)
    (hζ : Function.Injective ζ) : ¬ LinearIndependent F
      (fun p : {p : Fin ((n - 1) / 2) × Fin ((n - 1) / 2) // p.2 ≤ p.1} ↦
        simplexVector (initialPairEmbed (by omega) p) ζ) :=
  mt (linearIndependent_equiv (initialPairEquiv (by omega))
    (f := fun s : initialTriangulation n ↦ simplexVector s.1 ζ)).mp
    (not_linearIndependent_initialTriangulation_simplexVector hn hζ)
private lemma simplexVector_ne_zero_of_mem_of_le_six (hn5 : 5 ≤ n) (hn6 : n ≤ 6)
    (hζ : Function.Injective ζ) {s : Simplex n} {x : Fin n} (hx : x ∈ s) :
    simplexVector s ζ x ≠ 0 := by
  rw [simplexVector_eq_simplexG_of_le_six hn5 hn6, simplexG_of_mem ζ hx]
  exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun y hy ↦
    sub_ne_zero.mpr (hζ.ne (Finset.mem_erase.mp hy).1.symm))
/-- **Sharp ambient-field repair ($n \in \{5, 6\}$)**: the $3$ initial vectors are independent. -/
theorem linearIndependent_initialTriangulation_simplexVector_of_le_six (hn5 : 5 ≤ n) (hn6 : n ≤ 6)
    (hζ : Function.Injective ζ) :
    LinearIndependent F (fun s : initialTriangulation n ↦ simplexVector s.1 ζ) := by
  have hn2 : 2 ≤ n := by omega
  refine (linearIndependent_equiv (initialPairEquiv hn2)
    (f := fun s : initialTriangulation n ↦ simplexVector s.1 ζ)).mp ?_
  change LinearIndependent F (fun p ↦ simplexVector (initialPairEmbed hn2 p) ζ)
  let Idx := {p : Fin ((n - 1) / 2) × Fin ((n - 1) / 2) // p.2 ≤ p.1}
  let p00 : Idx := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩
  let p10 : Idx := ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), Fin.le_def.mpr (Nat.zero_le 1)⟩
  let p11 : Idx := ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), le_rfl⟩
  have hcases : ∀ {P : Idx → Prop}, P p00 → P p10 → P p11 → ∀ q, P q := by
    intro P h00 h10 h11 ⟨⟨r, l⟩, hrl⟩; have := r.isLt; have := l.isLt; have : l.val ≤ r.val := hrl
    rcases (by omega : (r.val = 0 ∧ l.val = 0) ∨ (r.val = 1 ∧ l.val = 0) ∨
      (r.val = 1 ∧ l.val = 1)) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    exacts [by convert h00, by convert h10, by convert h11]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hcoord : ∀ (p₀ : Idx) (v : Fin n), v ∈ initialPairEmbed hn2 p₀ →
      (∀ q ≠ p₀, v ∉ initialPairEmbed hn2 q ∨ c q = 0) → c p₀ = 0 := fun p₀ v hvp hrest ↦ by
    have hv := congrFun hc v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
      Finset.sum_eq_zero fun q hq ↦ (hrest q (Finset.mem_erase.mp hq).1).elim
        (fun hnv ↦ by rw [simplexVector_of_notMem ζ hnv, mul_zero])
        (fun hcq ↦ by rw [hcq, zero_mul]), add_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_right (simplexVector_ne_zero_of_mem_of_le_six hn5 hn6 hζ hvp)
  have hc11 := hcoord p11 ⟨n - 1, by omega⟩ (by rw [mem_initialPairEmbed_iff]; dsimp [p11]; omega)
    (hcases (fun _ ↦ .inl (by rw [mem_initialPairEmbed_iff]; simp [p00]))
      (fun _ ↦ .inl (by rw [mem_initialPairEmbed_iff]; simp [p10])) (fun h ↦ absurd rfl h))
  have hc00 := hcoord p00 ⟨n - 4, by omega⟩ (by rw [mem_initialPairEmbed_iff]; dsimp [p00]; omega)
    (hcases (fun h ↦ absurd rfl h)
      (fun _ ↦ .inl (by rw [mem_initialPairEmbed_iff]; dsimp [p10]; omega)) (fun _ ↦ .inr hc11))
  have hc10 := hcoord p10 ⟨n - 2, by omega⟩ (by rw [mem_initialPairEmbed_iff]; dsimp [p10]; omega)
    (hcases (fun _ ↦ .inr hc00) (fun h ↦ absurd rfl h) (fun _ ↦ .inr hc11))
  exact hcases hc00 hc10 hc11
/-- Sharp characterization ($5 \le n$): initial vectors are `F`-independent iff $n \le 6$. -/
theorem linearIndependent_initialTriangulation_simplexVector_iff (hn : 5 ≤ n)
    (hζ : Function.Injective ζ) :
    LinearIndependent F (fun s : initialTriangulation n ↦ simplexVector s.1 ζ) ↔ n ≤ 6 :=
  ⟨fun hli ↦ by
      by_contra h
      exact not_linearIndependent_initialTriangulation_simplexVector (by omega) hζ hli,
    fun hn6 ↦ linearIndependent_initialTriangulation_simplexVector_of_le_six hn hn6 hζ⟩
/-- For $n \in \{5, 6\}$, the initial-triangulation simplex vectors span a $3$-plane. -/
theorem finrank_span_initialTriangulation_simplexVector_of_le_six (hn5 : 5 ≤ n) (hn6 : n ≤ 6)
    (hζ : Function.Injective ζ) : Module.finrank F
      (Submodule.span F (Set.range fun s : initialTriangulation n ↦ simplexVector s.1 ζ)) = 3 := by
  rw [finrank_span_eq_card
    (linearIndependent_initialTriangulation_simplexVector_of_le_six hn5 hn6 hζ),
    Fintype.card_coe, card_initialTriangulation (by omega), show (n - 1) / 2 = 2 by omega]
/-- For $n \in \{5, 6\}$, initial-triangulation simplex vectors span $L^\perp$. -/
theorem span_initialTriangulation_simplexVector_eq_dotOrthogonal_of_le_six (hn5 : 5 ≤ n)
    (hn6 : n ≤ 6) (hζ : Function.Injective ζ) : Submodule.span F
      (Set.range fun s : initialTriangulation n ↦ simplexVector s.1 ζ) =
      Matrix.dotOrthogonal (vandermondeSubspace ζ) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨s, rfl⟩; exact simplexVector_mem_dotOrthogonal_vandermondeSubspace hζ s.1
  · have horth := Matrix.finrank_add_finrank_dotOrthogonal (vandermondeSubspace ζ)
    rw [finrank_vandermondeSubspace hζ, Fintype.card_fin] at horth
    rw [finrank_span_initialTriangulation_simplexVector_of_le_six hn5 hn6 hζ]; omega
end InitialTriangulationAmbientField
/-- At $n = 5$, the $3$ initial-triangulation simplex vectors are linearly independent over `F`. -/
theorem linearIndependent_initialTriangulation_simplexVector_five {F : Type*} [Field F]
    {ζ : Fin 5 → F} (hζ : Function.Injective ζ) :
    LinearIndependent F (fun s : initialTriangulation 5 ↦ simplexVector s.1 ζ) :=
  linearIndependent_initialTriangulation_simplexVector_of_le_six (by decide) (by decide) hζ
/-- At $n = 6$, the $3$ initial-triangulation simplex vectors are linearly independent over `F`. -/
theorem linearIndependent_initialTriangulation_simplexVector_six {F : Type*} [Field F]
    {ζ : Fin 6 → F} (hζ : Function.Injective ζ) :
    LinearIndependent F (fun s : initialTriangulation 6 ↦ simplexVector s.1 ζ) :=
  linearIndependent_initialTriangulation_simplexVector_of_le_six (by decide) (by decide) hζ
/-- Ambient rational-function field linear dependence at `genericZeta F₀ n` for all $n \ge 7$. -/
theorem not_linearIndependent_initialTriangulation_simplexVector_genericZeta {n : ℕ} (hn : 7 ≤ n)
    (F₀ : Type*) [Field F₀] : ¬ LinearIndependent (FractionRing (MvPolynomial (Fin n) F₀))
      (fun s : initialTriangulation n ↦ simplexVector s.1 (genericZeta F₀ n)) :=
  not_linearIndependent_initialTriangulation_simplexVector hn (genericZeta_injective F₀ n)
/-- Concrete characteristic-zero refutation at $n = 7$ over $\mathbb{Q}$ ($i \mapsto i$). -/
theorem not_linearIndependent_initialTriangulation_simplexVector_seven_rat : ¬ LinearIndependent ℚ
    (fun s : initialTriangulation 7 ↦ simplexVector s.1 (fun i : Fin 7 ↦ (i : ℚ))) :=
  not_linearIndependent_initialTriangulation_simplexVector (by decide)
    fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
/-- Concrete characteristic-zero refutation at $n = 7$ at `genericZeta ℚ 7`. -/
theorem not_linearIndependent_initialTriangulation_simplexVector_genericZeta_seven :
    ¬ LinearIndependent (FractionRing (MvPolynomial (Fin 7) ℚ))
      (fun s : initialTriangulation 7 ↦ simplexVector s.1 (genericZeta ℚ 7)) :=
  not_linearIndependent_initialTriangulation_simplexVector_genericZeta (by decide) ℚ
section BaseFieldGenericZeta
private lemma sum_coeff_eq_zero_of_subset_eval {n : ℕ} {F₀ : Type*} [Field F₀] {ι : Type*}
    [Fintype ι] {s : ι → Simplex n} {c : ι → F₀}
    (hc : ∑ i : ι, c i • simplexVector (s i) (genericZeta F₀ n) = 0)
    (r₀ : Fin n) {S₀ : Finset (Fin n)} (hr₀ : r₀ ∉ S₀) (hS₀ : S₀.card = n / 2) :
    ∑ i : ι with insert r₀ S₀ ⊆ (s i).val, c i = 0 := by
  classical let R := MvPolynomial (Fin n) F₀; let K := FractionRing R
  let D : R := ∏ u ∈ Finset.univ.erase r₀, (MvPolynomial.X r₀ - MvPolynomial.X u)
  let N : Simplex n → R := fun t ↦ if r₀ ∈ t.val then ∑ U ∈ (t.val.erase r₀).powersetCard (n / 2),
    ∏ u ∈ (Finset.univ.erase r₀) \ U, (MvPolynomial.X r₀ - MvPolynomial.X u) else 0
  have hclear : ∀ t : Simplex n, simplexVector t (genericZeta F₀ n) r₀ * algebraMap R K D =
      algebraMap R K (N t) := fun t ↦ by
    by_cases hrt : r₀ ∈ t
    · have hrt' : r₀ ∈ t.val := hrt
      rw [simplexVector_of_mem _ hrt, Finset.sum_mul]; simp only [N, hrt', ↓reduceIte, map_sum]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hUsub : U ⊆ Finset.univ.erase r₀ := (Finset.mem_powersetCard.mp hU).1.trans
        (Finset.erase_subset_erase r₀ (Finset.subset_univ _))
      have hD : algebraMap R K D = algebraMap R K (∏ u ∈ (Finset.univ.erase r₀) \ U,
          (MvPolynomial.X r₀ - MvPolynomial.X u)) *
          ∏ u ∈ U, (genericZeta F₀ n r₀ - genericZeta F₀ n u) := by
        dsimp only [D]; rw [← Finset.prod_sdiff hUsub, map_mul, map_prod]; congr 1; rw [map_prod]
        exact Finset.prod_congr rfl fun _ _ ↦ map_sub _ _ _
      rw [hD, mul_comm (algebraMap R K _), inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.mpr
        fun u hu ↦ sub_ne_zero.mpr ((genericZeta_injective F₀ n).ne
          (Finset.mem_erase.mp (hUsub hu)).1.symm))]
    · have hrt' : r₀ ∉ t.val := hrt; rw [simplexVector_of_notMem _ hrt, zero_mul]; simp [N, hrt']
  have hK : algebraMap R K (∑ i : ι, c i • N (s i)) = 0 := by
    have hmul := congrArg (· * algebraMap R K D) (congrFun hc r₀)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, zero_mul, Finset.sum_mul] at hmul
    rw [map_sum]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmul
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F₀ R K,
      mul_assoc, hclear (s i)]
  have hR := (IsFractionRing.injective R K) (hK.trans (map_zero _).symm)
  let σ : Fin n → F₀ := fun v ↦ if v = r₀ ∨ v ∈ S₀ then 0 else -1
  have heval_zero : MvPolynomial.eval σ (∑ i : ι, c i • N (s i)) = 0 := by rw [hR, map_zero]
  rw [map_sum] at heval_zero
  have heval_N : ∀ t : Simplex n, MvPolynomial.eval σ (N t) =
      if insert r₀ S₀ ⊆ t.val then 1 else 0 := fun t ↦ by
    by_cases hrt : r₀ ∈ t.val
    · simp only [N, hrt, ↓reduceIte, map_sum]
      have hterm : ∀ U ∈ (t.val.erase r₀).powersetCard (n / 2), MvPolynomial.eval σ
          (∏ u ∈ (Finset.univ.erase r₀) \ U, (MvPolynomial.X r₀ - MvPolynomial.X u : R)) =
          if U = S₀ then 1 else 0 := fun U hU ↦ by
        rw [map_prod]; by_cases hUS : U = S₀
        · subst hUS; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          refine Finset.prod_eq_one fun u hu ↦ ?_; obtain ⟨hu_er, huS⟩ := Finset.mem_sdiff.mp hu
          have hur := (Finset.mem_erase.mp hu_er).1; simp [σ, hur, huS]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUS]
          have hcU := (Finset.mem_powersetCard.mp hU).2.trans hS₀.symm
          obtain ⟨u₀, hu₀S, hu₀U⟩ := Finset.not_subset.mp fun hsub ↦
            hUS (Finset.eq_of_subset_of_card_le hsub hcU.le).symm
          exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
            ⟨fun e ↦ hr₀ (e ▸ hu₀S), Finset.mem_univ _⟩, hu₀U⟩) (by simp [σ, hu₀S])
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem_iff : S₀ ∈ (t.val.erase r₀).powersetCard (n / 2) ↔ insert r₀ S₀ ⊆ t.val := by
        rw [Finset.mem_powersetCard, and_iff_left hS₀, Finset.insert_subset_iff, and_iff_right hrt]
        exact ⟨fun h z hz ↦ (Finset.mem_erase.mp (h hz)).2,
          fun h z hz ↦ Finset.mem_erase.mpr ⟨fun e ↦ hr₀ (e ▸ hz), h hz⟩⟩
      by_cases hsub : insert r₀ S₀ ⊆ t.val <;> simp [hmem_iff, hsub]
    · simp [N, hrt, show ¬ insert r₀ S₀ ⊆ t.val from fun h ↦ hrt (h (Finset.mem_insert_self _ _))]
  rwa [show (∑ i : ι, MvPolynomial.eval σ (c i • N (s i))) =
      ∑ i : ι with insert r₀ S₀ ⊆ (s i).val, c i by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
        heval_N (s i), mul_ite, mul_one, mul_zero]] at heval_zero
/-- **Sharp base-field repair ($n \ge 5$)**: over any characteristic-zero base field `F₀`, the
initial-triangulation simplex vectors at `genericZeta F₀ n` are `F₀`-linearly independent. -/
theorem linearIndependent_baseField_initialPairEmbed_simplexVector_genericZeta {n : ℕ}
    (hn : 5 ≤ n) (F₀ : Type*) [Field F₀] [CharZero F₀] : LinearIndependent F₀
      (fun p : {p : Fin ((n - 1) / 2) × Fin ((n - 1) / 2) // p.2 ≤ p.1} ↦
        simplexVector (initialPairEmbed (by omega) p) (genericZeta F₀ n)) := by
  classical
  have hn2 : 2 ≤ n := by omega
  let d := (n - 1) / 2; have hd2 : 2 ≤ d := by omega
  let Idx := {p : Fin d × Fin d // p.2 ≤ p.1}
  let evenV : Fin d → Fin n := fun k ↦ ⟨n - 2 - 2 * k.val, by have := k.isLt; omega⟩
  let oddV : Fin d → Fin n := fun l ↦ ⟨n - 1 - 2 * l.val, by have := l.isLt; omega⟩
  have heven_inj : Function.Injective evenV := fun k₁ k₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp [evenV] at hv; have := k₁.isLt; have := k₂.isLt; ext; omega
  have hodd_inj : Function.Injective oddV := fun l₁ l₂ h ↦ by
    have hv := congrArg Fin.val h; dsimp [oddV] at hv; have := l₁.isLt; have := l₂.isLt; ext; omega
  have heven_ne_odd : ∀ k l : Fin d, evenV k ≠ oddV l := fun k l h ↦ by
    have hv := congrArg Fin.val h; dsimp [evenV, oddV] at hv; have := k.isLt; have := l.isLt; omega
  let oddSet : Finset (Fin n) := Finset.univ.image oddV
  have hoddSet_card : oddSet.card = d := by
    rw [Finset.card_image_of_injective _ hodd_inj, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hrow_omit : ∀ (k₀ l₀ : Fin d), ∑ p : Idx with p.1.1 = k₀ ∧ p.1.2 ≠ l₀, c p = 0 := by
    intro k₀ l₀; let B : Finset (Fin n) := insert (evenV k₀) oddSet
    have hev_not_odd : evenV k₀ ∉ oddSet := by
      simp only [oddSet, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨l, hl⟩; exact heven_ne_odd k₀ l hl.symm
    have hB_card : B.card = d + 1 := by rw [Finset.card_insert_of_notMem hev_not_odd, hoddSet_card]
    let S₀ : Finset (Fin n) := Bᶜ; have hr₀_not_S₀ : oddV l₀ ∉ S₀ := by simp [S₀, B, oddSet]
    have hS₀_card : S₀.card = n / 2 := by rw [Finset.card_compl, Fintype.card_fin, hB_card]; omega
    have hextract := sum_coeff_eq_zero_of_subset_eval hc (oddV l₀) hr₀_not_S₀ hS₀_card
    have hfilter_eq : (Finset.univ.filter fun p : Idx ↦
        insert (oddV l₀) S₀ ⊆ (initialPairEmbed hn2 p).val) =
        Finset.univ.filter fun p : Idx ↦ p.1.1 = k₀ ∧ p.1.2 ≠ l₀ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [initialPairEmbed_eq_simplexOmitting, coe_simplexOmitting]
      have hnot_ins : ∀ z : Fin n, z ∉ insert (oddV l₀) S₀ ↔ z ∈ B ∧ z ≠ oddV l₀ := fun z ↦ by
        simp only [S₀, Finset.mem_insert, Finset.mem_compl, not_or, not_not]; tauto
      change insert (oddV l₀) S₀ ⊆ ({evenV p.1.1, oddV p.1.2} : Finset (Fin n))ᶜ ↔
        p.1.1 = k₀ ∧ p.1.2 ≠ l₀
      rw [Finset.subset_compl_comm, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_compl, Finset.mem_compl, hnot_ins, hnot_ins]
      have hev_B : evenV p.1.1 ∈ B ↔ p.1.1 = k₀ := by
        simp only [B, oddSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
          heven_inj.eq_iff]
        exact ⟨fun h ↦ h.elim id fun ⟨l, hl⟩ ↦ absurd hl.symm (heven_ne_odd p.1.1 l), .inl⟩
      rw [hev_B, and_iff_left (heven_ne_odd p.1.1 l₀), and_iff_right (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem oddV (Finset.mem_univ p.1.2))), hodd_inj.ne_iff]
    rwa [hfilter_eq] at hextract
  intro ⟨⟨k₀, l₀⟩, hlk₀⟩; by_cases hk0 : k₀.val = 0
  · have hsingle : (Finset.univ.filter fun p : Idx ↦ p.1.1 = k₀ ∧ p.1.2 ≠ ⟨1, hd2⟩) =
        {⟨(k₀, l₀), hlk₀⟩} := by
      ext ⟨⟨k, l⟩, hlk⟩
      have h1 : l.val ≤ k.val := hlk; have h2 : l₀.val ≤ k₀.val := hlk₀
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hk, _⟩ ↦ Subtype.ext (Prod.ext hk (Fin.ext (by
          have hk' : k.val = k₀.val := congrArg Fin.val hk; dsimp at h1 h2 hk' ⊢; omega))),
        fun h ↦ by cases h; exact ⟨rfl, Fin.ne_of_val_ne (by dsimp; omega)⟩⟩
    have hz := hrow_omit k₀ ⟨1, hd2⟩; rwa [hsingle, Finset.sum_singleton] at hz
  · let S : F₀ := ∑ p : Idx with p.1.1 = k₀, c p
    have hc_eq_S : ∀ l : Fin d, (hl : l ≤ k₀) → c ⟨(k₀, l), hl⟩ = S := fun l hl ↦ by
      have herase : (Finset.univ.filter (fun p : Idx ↦ p.1.1 = k₀)).erase ⟨(k₀, l), hl⟩ =
          Finset.univ.filter (fun p : Idx ↦ p.1.1 = k₀ ∧ p.1.2 ≠ l) := by
        ext ⟨⟨k', l'⟩, hlk'⟩; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact ⟨fun ⟨hne, hk⟩ ↦ ⟨hk, fun hl' ↦ hne (Subtype.ext (Prod.ext hk hl'))⟩,
          fun ⟨hk, hl'⟩ ↦ ⟨fun heq ↦ hl' (congrArg (fun x : Idx ↦ x.1.2) heq), hk⟩⟩
      have hsplit := Finset.add_sum_erase
        (Finset.univ.filter (fun p : Idx ↦ p.1.1 = k₀)) c (by simp : (⟨(k₀, l), hl⟩ : Idx) ∈ _)
      rwa [herase, hrow_omit k₀ l, add_zero] at hsplit
    let l_zero : Fin d := ⟨0, by omega⟩
    let F_nz := Finset.univ.filter fun p : Idx ↦ p.1.1 = k₀ ∧ p.1.2 ≠ l_zero
    have hz : ∑ p ∈ F_nz, c p = 0 := hrow_omit k₀ l_zero
    rw [show ∑ p ∈ F_nz, c p = ∑ _ ∈ F_nz, S from Finset.sum_congr rfl fun ⟨⟨k, l⟩, hlk⟩ hp ↦ by
      obtain ⟨rfl, _⟩ := (Finset.mem_filter.mp hp).2; exact hc_eq_S l hlk,
      Finset.sum_const, nsmul_eq_mul] at hz
    have hcard_pos : 0 < F_nz.card := Finset.card_pos.mpr
      ⟨⟨(k₀, ⟨1, hd2⟩), Fin.le_def.mpr (by dsimp; omega)⟩, by simp [F_nz, l_zero, Fin.ext_iff]⟩
    exact (hc_eq_S l₀ hlk₀).trans
      ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hcard_pos.ne'))
/-- Indexed over `s : initialTriangulation n`, the initial-triangulation simplex vectors at
`genericZeta F₀ n` are linearly independent over `[Field F₀] [CharZero F₀]` ($n \ge 5$). -/
theorem linearIndependent_baseField_initialTriangulation_simplexVector_genericZeta {n : ℕ}
    (hn : 5 ≤ n) (F₀ : Type*) [Field F₀] [CharZero F₀] : LinearIndependent F₀
      (fun s : initialTriangulation n ↦ simplexVector s.1 (genericZeta F₀ n)) :=
  (linearIndependent_equiv (initialPairEquiv (by omega))
    (f := fun s : initialTriangulation n ↦ simplexVector s.1 (genericZeta F₀ n))).mp
    (linearIndependent_baseField_initialPairEmbed_simplexVector_genericZeta hn F₀)
/-- Over `[Field F₀] [CharZero F₀]` ($n \ge 5$), the `F₀`-span of initial-triangulation simplex
vectors at `genericZeta F₀ n` has `F₀`-dimension
$\lfloor (n - 1) / 2 \rfloor (\lfloor (n - 1) / 2 \rfloor + 1) / 2$. -/
theorem finrank_baseField_span_initialTriangulation_simplexVector_genericZeta {n : ℕ}
    (hn : 5 ≤ n) (F₀ : Type*) [Field F₀] [CharZero F₀] : Module.finrank F₀ (Submodule.span F₀
      (Set.range fun s : initialTriangulation n ↦ simplexVector s.1 (genericZeta F₀ n))) =
      ((n - 1) / 2) * ((n - 1) / 2 + 1) / 2 := by
  rw [finrank_span_eq_card
    (linearIndependent_baseField_initialTriangulation_simplexVector_genericZeta hn F₀),
    Fintype.card_coe, card_initialTriangulation (by omega)]
end BaseFieldGenericZeta
end Papers.arxiv_2407_07131
