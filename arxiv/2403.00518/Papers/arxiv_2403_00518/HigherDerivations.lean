module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Mehak Iqbal, "Quadratic
   functions as solutions of polynomial equations", arXiv:2403.00518 (v1),
   https://arxiv.org/abs/2403.00518v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2403_00518.MultiAdditive

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.Pi
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order

/-!
# Higher-Order Derivations and Differential Operators

Formalizes higher-order derivations `𝒟_n(F, K)`, differential operators `𝒪_n(F, K)` and their
pointwise closure `cl(𝒪_n(F, K))`, Remark 4 on compositions of derivations in `𝒟_n \ 𝒟_{n-1}`,
and the counterexample showing that `D(1) = 0` is required in condition `(ii)` of Theorem 4, all
under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex`:
- Definition 4 and Remark 4 (`\label{pathologic}`, `main.tex:441–462`): `IsHigherDerivation`,
  `higherDerivations`, `isHigherDerivation_one_iff`, `compDerivationsOn_isHigherDerivation`,
  `compDerivationsOn_not_isHigherDerivation_pred`.
- Definition 5 (`main.tex:467–472`): `diffOpSubmodule`, `IsDiffOpAtMost`, `diffOpSet`,
  `diffOpNoConstSet`, `pointwiseClosure`, `mem_pointwiseClosure_iff`.
- Theorem 4 (`\label{theorem_KisLac}`, `main.tex:490–498`) erratum counterexample:
  `algebraMap_mem_pointwiseClosure_diffOpSet_and_not_isHigherDerivation`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2403_00518

/-! ### 1. Higher-Order Derivations (`𝒟_n(F, K)`) and Leibniz Defects -/

section HigherDerivations

variable {K : Type*} [Field K]

/-- The Leibniz defect `(x ↦ f (x * y) - (x : K) * f y - f x * (y : K))` of `f : F → K` at `y`. -/
def leibnizDefect (F : Subfield K) (f : F → K) (y x : F) : K :=
  f (x * y) - (x : K) * f y - f x * (y : K)

@[simp, grind =]
theorem leibnizDefect_apply (F : Subfield K) (f : F → K) (y x : F) :
    leibnizDefect F f y x = f (x * y) - (x : K) * f y - f x * (y : K) := by rfl

theorem leibnizDefect_comm (F : Subfield K) (f : F → K) (x y : F) :
    leibnizDefect F f y x = leibnizDefect F f x y := by
  simp only [leibnizDefect_apply, mul_comm x y]; ring

/-- The `k`-fold iterated Leibniz defect of `f : F → K` with repeated parameter `y : F`. -/
def iterLeibniz (F : Subfield K) : ℕ → F → (F → K) → (F → K)
  | 0, _, f => f
  | k + 1, y, f => leibnizDefect F (iterLeibniz F k y f) y

@[simp, grind =]
theorem iterLeibniz_zero (F : Subfield K) (y : F) (f : F → K) :
    iterLeibniz F 0 y f = f := by rfl

@[simp, grind =]
theorem iterLeibniz_succ (F : Subfield K) (k : ℕ) (y : F) (f : F → K) :
    iterLeibniz F (k + 1) y f = leibnizDefect F (iterLeibniz F k y f) y := by rfl

private theorem iterLeibniz_succ_inner (F : Subfield K) (k : ℕ) (y : F) (f : F → K) :
    iterLeibniz F (k + 1) y f = iterLeibniz F k y (leibnizDefect F f y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterLeibniz_succ, ih, iterLeibniz_succ]

private theorem iterLeibniz_add (F : Subfield K) (k : ℕ) (y : F) (f g : F → K) :
    iterLeibniz F k y (f + g) = iterLeibniz F k y f + iterLeibniz F k y g := by
  induction k with
  | zero => rfl
  | succ k ih => ext x; simp only [iterLeibniz_succ, ih, leibnizDefect_apply, Pi.add_apply]; ring

private theorem iterLeibniz_smul (F : Subfield K) (k : ℕ) (y : F) (c : K) (f : F → K) :
    iterLeibniz F k y (c • f) = c • iterLeibniz F k y f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x; simp only [iterLeibniz_succ, ih, leibnizDefect_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- A map `f : F → K` is a derivation of order `n` (in `𝒟_n(F, K)`) if `f = 0` when `n = 0`, and
when `n = m + 1`, `f` is additive and there exists a bi-derivation `B : F → F → K` of order `m`
satisfying `f (x * y) - x * f y - f x * y = B x y` for all `x, y : F`. -/
def IsHigherDerivation (F : Subfield K) : ℕ → (F → K) → Prop
  | 0, f => f = 0
  | n + 1, f =>
    (∀ x y : F, f (x + y) = f x + f y) ∧
      ∃ B : F → F → K,
        (∀ y : F, IsHigherDerivation F n (fun x ↦ B x y)) ∧
        (∀ x : F, IsHigherDerivation F n (fun y ↦ B x y)) ∧
        (∀ x y : F, f (x * y) - (x : K) * f y - f x * (y : K) = B x y)

/-- The set `𝒟_n(F, K)` of `K`-valued derivations of order `n` on a subfield `F` of `K`. -/
def higherDerivations (F : Subfield K) (n : ℕ) : Set (F → K) :=
  {f | IsHigherDerivation F n f}

@[simp, grind =]
theorem mem_higherDerivations_iff (F : Subfield K) {n : ℕ} {f : F → K} :
    f ∈ higherDerivations F n ↔ IsHigherDerivation F n f := Iff.rfl

@[simp, grind =]
theorem isHigherDerivation_zero_iff {F : Subfield K} {f : F → K} :
    IsHigherDerivation F 0 f ↔ f = 0 := Iff.rfl

theorem isHigherDerivation_succ_iff {F : Subfield K} {n : ℕ} {f : F → K} :
    IsHigherDerivation F (n + 1) f ↔
      (∀ x y : F, f (x + y) = f x + f y) ∧
        ∃ B : F → F → K,
          (∀ y : F, IsHigherDerivation F n (fun x ↦ B x y)) ∧
          (∀ x : F, IsHigherDerivation F n (fun y ↦ B x y)) ∧
          (∀ x y : F, f (x * y) - (x : K) * f y - f x * (y : K) = B x y) := Iff.rfl

theorem isHigherDerivation_succ_iff_leibniz {F : Subfield K} {n : ℕ} {f : F → K} :
    IsHigherDerivation F (n + 1) f ↔
      (∀ x y : F, f (x + y) = f x + f y) ∧
        ∀ y : F, IsHigherDerivation F n (leibnizDefect F f y) := by
  rw [isHigherDerivation_succ_iff]
  refine ⟨fun ⟨hadd, B, hBl, _, hBeq⟩ ↦ ⟨hadd, fun y ↦ ?_⟩,
    fun ⟨hadd, hB⟩ ↦ ⟨hadd, fun x y ↦ leibnizDefect F f y x, hB, fun x ↦ ?_, fun _ _ ↦ rfl⟩⟩
  · rw [show leibnizDefect F f y = fun x ↦ B x y from funext fun x ↦ hBeq x y]; exact hBl y
  · rw [show (fun y ↦ leibnizDefect F f y x) = leibnizDefect F f x from
      funext fun y ↦ leibnizDefect_comm F f x y]; exact hB x

theorem isHigherDerivation_one_iff {F : Subfield K} {f : F → K} :
    IsHigherDerivation F 1 f ↔
      (∀ x y : F, f (x + y) = f x + f y) ∧
        ∀ x y : F, f (x * y) = (x : K) * f y + f x * (y : K) := by
  rw [isHigherDerivation_succ_iff_leibniz]
  refine and_congr_right fun _ ↦ ⟨fun h x y ↦ ?_, fun h y ↦ ?_⟩
  · have hx := congr_fun (isHigherDerivation_zero_iff.mp (h y)) x
    simp only [leibnizDefect_apply, Pi.zero_apply] at hx; linear_combination hx
  · rw [isHigherDerivation_zero_iff]; ext x
    simp only [leibnizDefect_apply, Pi.zero_apply, h x y]; ring

theorem derivation_isHigherDerivation_one {F : Subfield K} (d : Derivation ℤ F K) :
    IsHigherDerivation F 1 d := by
  rw [isHigherDerivation_one_iff]
  refine ⟨fun x y ↦ _root_.map_add d x y, fun x y ↦ ?_⟩
  rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
  change (x : K) * d y + (y : K) * d x = (x : K) * d y + d x * (y : K); ring

theorem isHigherDerivation_one_iff_exists_derivation {F : Subfield K} {f : F → K} :
    IsHigherDerivation F 1 f ↔ ∃ d : Derivation ℤ F K, ∀ x : F, f x = d x := by
  constructor
  · intro hf
    obtain ⟨hadd, hmul⟩ := isHigherDerivation_one_iff.mp hf
    have h0 : f 0 = 0 := add_left_cancel (by rw [← hadd 0 0, add_zero, add_zero])
    let fm : F →+ K := { toFun := f, map_zero' := h0, map_add' := hadd }
    refine ⟨{ toLinearMap := AddMonoidHom.toIntLinearMap fm
              map_one_eq_zero' := ?_, leibniz' := ?_ }, fun _ ↦ rfl⟩
    · have h1 := hmul 1 1; simp only [mul_one, OneMemClass.coe_one, one_mul] at h1
      change f 1 = 0; linear_combination -h1
    · intro x y; change f (x * y) = (x : K) * f y + (y : K) * f x
      rw [hmul x y, mul_comm (y : K) (f x)]
  · rintro ⟨d, hd⟩; rw [funext hd]; exact derivation_isHigherDerivation_one d

theorem IsHigherDerivation.map_add {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) (x y : F) : f (x + y) = f x + f y := by
  cases n with
  | zero => rw [isHigherDerivation_zero_iff.mp hf]; simp
  | succ m => exact (isHigherDerivation_succ_iff_leibniz.mp hf).1 x y

theorem IsHigherDerivation.map_zero {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) : f 0 = 0 :=
  add_left_cancel (by rw [← hf.map_add 0 0, add_zero, add_zero])

/-- An order-`n` derivation viewed as an additive monoid homomorphism `F →+ K`. -/
def IsHigherDerivation.toAddMonoidHom {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) : F →+ K where
  toFun := f
  map_zero' := hf.map_zero
  map_add' := hf.map_add

@[simp]
theorem IsHigherDerivation.toAddMonoidHom_apply {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) (x : F) : hf.toAddMonoidHom x = f x := by rfl

theorem IsHigherDerivation.map_neg {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) (x : F) : f (-x) = -f x :=
  _root_.map_neg hf.toAddMonoidHom x

theorem IsHigherDerivation.map_sub {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) (x y : F) : f (x - y) = f x - f y :=
  _root_.map_sub hf.toAddMonoidHom x y

theorem IsHigherDerivation.map_one {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) : f 1 = 0 := by
  induction n generalizing f with
  | zero => rw [isHigherDerivation_zero_iff.mp hf]; rfl
  | succ m ih =>
    have h1 := ih ((isHigherDerivation_succ_iff_leibniz.mp hf).2 1)
    simp only [leibnizDefect_apply, mul_one, OneMemClass.coe_one, one_mul] at h1
    linear_combination -h1

theorem IsHigherDerivation.map_ratCast [CharZero K] {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) (q : ℚ) : f (q : F) = 0 := by
  rw [show (q : F) = q • (1 : F) from by rw [Rat.smul_def, mul_one],
    show f (q • (1 : F)) = q • f 1 from _root_.map_rat_smul hf.toAddMonoidHom q 1,
    hf.map_one, smul_zero]

theorem IsHigherDerivation.leibnizDefect {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F (n + 1) f) (y : F) :
    IsHigherDerivation F n (Papers.arxiv_2403_00518.leibnizDefect F f y) :=
  (isHigherDerivation_succ_iff_leibniz.mp hf).2 y

theorem IsHigherDerivation.iterLeibniz_eq_zero {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) (y : F) : iterLeibniz F n y f = 0 := by
  induction n generalizing f with
  | zero => exact isHigherDerivation_zero_iff.mp hf
  | succ m ih => rw [iterLeibniz_succ_inner]; exact ih (hf.leibnizDefect y)

@[simp]
theorem IsHigherDerivation.zero (F : Subfield K) (n : ℕ) : IsHigherDerivation F n 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [isHigherDerivation_succ_iff_leibniz]
    refine ⟨fun _ _ ↦ by simp, fun y ↦ ?_⟩
    rwa [show Papers.arxiv_2403_00518.leibnizDefect F (0 : F → K) y = 0 from by ext x; simp]

theorem IsHigherDerivation.add {F : Subfield K} {n : ℕ} {f g : F → K}
    (hf : IsHigherDerivation F n f) (hg : IsHigherDerivation F n g) :
    IsHigherDerivation F n (f + g) := by
  induction n generalizing f g with
  | zero => rw [isHigherDerivation_zero_iff.mp hf, isHigherDerivation_zero_iff.mp hg, add_zero]; rfl
  | succ m ih =>
    rw [isHigherDerivation_succ_iff_leibniz]
    refine ⟨fun x y ↦ by simp only [Pi.add_apply, hf.map_add, hg.map_add]; ring, fun y ↦ ?_⟩
    rw [show Papers.arxiv_2403_00518.leibnizDefect F (f + g) y =
        Papers.arxiv_2403_00518.leibnizDefect F f y +
          Papers.arxiv_2403_00518.leibnizDefect F g y from by
      ext x; simp only [leibnizDefect_apply, Pi.add_apply]; ring]
    exact ih (hf.leibnizDefect y) (hg.leibnizDefect y)

theorem IsHigherDerivation.smul {F : Subfield K} {n : ℕ} {f : F → K} (c : K)
    (hf : IsHigherDerivation F n f) : IsHigherDerivation F n (c • f) := by
  induction n generalizing f with
  | zero => rw [isHigherDerivation_zero_iff.mp hf, smul_zero]; rfl
  | succ m ih =>
    rw [isHigherDerivation_succ_iff_leibniz]
    refine ⟨fun x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, hf.map_add]; ring, fun y ↦ ?_⟩
    rw [show Papers.arxiv_2403_00518.leibnizDefect F (c • f) y =
        c • Papers.arxiv_2403_00518.leibnizDefect F f y from by
      ext x; simp only [leibnizDefect_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact ih (hf.leibnizDefect y)

theorem IsHigherDerivation.neg {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) : IsHigherDerivation F n (-f) := by
  have h := hf.smul (-1 : K); rwa [neg_one_smul] at h

theorem IsHigherDerivation.sub {F : Subfield K} {n : ℕ} {f g : F → K}
    (hf : IsHigherDerivation F n f) (hg : IsHigherDerivation F n g) :
    IsHigherDerivation F n (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsHigherDerivation.succ {F : Subfield K} {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) : IsHigherDerivation F (n + 1) f := by
  induction n generalizing f with
  | zero => rw [isHigherDerivation_zero_iff.mp hf]; exact IsHigherDerivation.zero F 1
  | succ m ih =>
    exact isHigherDerivation_succ_iff_leibniz.mpr ⟨hf.map_add, fun y ↦ ih (hf.leibnizDefect y)⟩

theorem IsHigherDerivation.mono {F : Subfield K} {m n : ℕ} (hmn : m ≤ n) {f : F → K}
    (hf : IsHigherDerivation F m f) : IsHigherDerivation F n f := by
  induction hmn with
  | refl => exact hf
  | step _ ih => exact ih.succ

theorem IsHigherDerivation.restrict {E F : Subfield K} (hEF : E ≤ F) {n : ℕ} {f : F → K}
    (hf : IsHigherDerivation F n f) : IsHigherDerivation E n (fun x : E ↦ f ⟨x.1, hEF x.2⟩) := by
  induction n generalizing f with
  | zero => rw [isHigherDerivation_zero_iff.mp hf]; rfl
  | succ m ih =>
    exact isHigherDerivation_succ_iff_leibniz.mpr
      ⟨fun x y ↦ hf.map_add ⟨x.1, hEF x.2⟩ ⟨y.1, hEF y.2⟩,
        fun y ↦ ih (hf.leibnizDefect ⟨y.1, hEF y.2⟩)⟩

theorem restrict_derivation_isHigherDerivation_one (F : Subfield K)
    (d : Derivation ℤ K K) : IsHigherDerivation F 1 (fun x : F ↦ d (x : K)) := by
  rw [isHigherDerivation_one_iff]
  refine ⟨fun x z ↦ by simp, fun x z ↦ ?_⟩
  simp only [Subfield.coe_mul, Derivation.leibniz, smul_eq_mul]; ring

private theorem leibnizDefect_comp_derivation (F : Subfield K) (d : Derivation ℤ K K)
    (g : F → K) (y : F) :
    leibnizDefect F (d ∘ g) y =
      (d ∘ leibnizDefect F g y) + (g y • fun x : F ↦ d (x : K)) + (d (y : K) • g) := by
  ext x
  have hmul : g (x * y) = leibnizDefect F g y x + (x : K) * g y + g x * (y : K) := by
    simp only [leibnizDefect_apply]; ring
  simp only [leibnizDefect_apply, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hmul, _root_.map_add, _root_.map_add, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul]; ring_nf

theorem IsHigherDerivation.comp_derivation {F : Subfield K} {n : ℕ} (d : Derivation ℤ K K)
    {g : F → K} (hg : IsHigherDerivation F n g) : IsHigherDerivation F (n + 1) (d ∘ g) := by
  induction n generalizing g with
  | zero =>
    rw [show d ∘ g = 0 from by ext x; simp [isHigherDerivation_zero_iff.mp hg]]
    exact IsHigherDerivation.zero F 1
  | succ m ih =>
    rw [isHigherDerivation_succ_iff_leibniz]
    refine ⟨fun x y ↦ by simp [Function.comp_apply, hg.map_add], fun y ↦ ?_⟩
    rw [leibnizDefect_comp_derivation]
    exact ((ih (hg.leibnizDefect y)).add
      (((restrict_derivation_isHigherDerivation_one F d).mono (Nat.succ_pos m)).smul (g y))).add
      (hg.smul (d (y : K)))

/-! ### 2. Compositions of Derivations and Remark 4 -/

/-- Composition `d₁ ∘ ⋯ ∘ dₖ : K → K` of a list of derivations on `K`, with `[]` equal to `id`. -/
def compDerivations : List (Derivation ℤ K K) → K → K
  | [] => id
  | d :: ds => d ∘ compDerivations ds

@[simp, grind =]
theorem compDerivations_nil : compDerivations (K := K) [] = id := by rfl

@[simp, grind =]
theorem compDerivations_cons (d : Derivation ℤ K K) (ds : List (Derivation ℤ K K)) :
    compDerivations (d :: ds) = d ∘ compDerivations ds := by rfl

theorem compDerivations_append (ds₁ ds₂ : List (Derivation ℤ K K)) (x : K) :
    compDerivations (ds₁ ++ ds₂) x = compDerivations ds₁ (compDerivations ds₂ x) := by
  induction ds₁ with | nil => rfl | cons d ds ih => simp [compDerivations_cons, ih]

/-- Restriction of `compDerivations ds` to a subfield `F` of `K`. -/
def compDerivationsOn (F : Subfield K) (ds : List (Derivation ℤ K K)) (x : F) : K :=
  compDerivations ds (x : K)

@[simp, grind =]
theorem compDerivationsOn_apply (F : Subfield K) (ds : List (Derivation ℤ K K)) (x : F) :
    compDerivationsOn F ds x = compDerivations ds (x : K) := by rfl

theorem compDerivationsOn_isHigherDerivation (F : Subfield K) {ds : List (Derivation ℤ K K)}
    (hds : ds ≠ []) : IsHigherDerivation F ds.length (compDerivationsOn F ds) := by
  match ds with
  | [] => exact absurd rfl hds
  | [d] => exact restrict_derivation_isHigherDerivation_one F d
  | d :: d' :: rest =>
    exact (compDerivationsOn_isHigherDerivation F (ds := d' :: rest)
      (List.cons_ne_nil _ _)).comp_derivation d

/-- Composition `(algebraMap F K) ∘ d₁ ∘ ⋯ ∘ dₖ : F → K` for derivations `dᵢ : Derivation ℤ F F`. -/
def compSelfDerivations (F : Subfield K) (ds : List (Derivation ℤ F F)) (x : F) : K :=
  (compDerivations (K := F) ds x : K)

theorem compSelfDerivations_isHigherDerivation (F : Subfield K) {ds : List (Derivation ℤ F F)}
    (hds : ds ≠ []) : IsHigherDerivation F ds.length (compSelfDerivations F ds) := by
  have hlift : ∀ {n : ℕ} {g : (⊤ : Subfield F) → F}, IsHigherDerivation (⊤ : Subfield F) n g →
      IsHigherDerivation F n (fun x : F ↦ (g ⟨x, trivial⟩ : K)) := by
    intro n; induction n with
    | zero => intro g hg; ext x; rw [isHigherDerivation_zero_iff.mp hg]; rfl
    | succ m ih =>
      intro g hg; rw [isHigherDerivation_succ_iff_leibniz]
      refine ⟨fun x y ↦ congrArg (fun z : F ↦ (z : K)) (hg.map_add ⟨x, trivial⟩ ⟨y, trivial⟩),
        fun y ↦ ?_⟩
      have hB := ih (hg.leibnizDefect ⟨y, trivial⟩)
      rwa [show (fun x : F ↦ (leibnizDefect (K := ↥F) (⊤ : Subfield F) g ⟨y, trivial⟩
          ⟨x, trivial⟩ : K)) = leibnizDefect F (fun x : F ↦ (g ⟨x, trivial⟩ : K)) y from by
        ext x; simp [leibnizDefect_apply]; rfl] at hB
  exact hlift (compDerivationsOn_isHigherDerivation (⊤ : Subfield F) hds)

private theorem iterLeibniz_comp_derivation {F : Subfield K} {k : ℕ} (hk : 1 ≤ k)
    (d : Derivation ℤ K K) {h : F → K} (hh : IsHigherDerivation F k h) (x y : F) :
    iterLeibniz F k x (d ∘ h) y =
      (k : K) * d (x : K) * iterLeibniz F (k - 1) x h y +
        iterLeibniz F (k - 1) x h x * d (y : K) := by
  induction k generalizing h with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [iterLeibniz_succ, iterLeibniz_zero, leibnizDefect_comp_derivation,
        isHigherDerivation_zero_iff.mp (hh.leibnizDefect x)]
      simp only [Nat.sub_self, iterLeibniz_zero, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
        Pi.zero_apply, map_zero, zero_add, smul_eq_mul, Nat.cast_one, one_mul]; ring
    | succ m =>
      have hle : 1 ≤ m + 1 := Nat.succ_pos m
      have hd_rest : IsHigherDerivation F (m + 1) (fun z : F ↦ d (z : K)) :=
        (restrict_derivation_isHigherDerivation_one F d).mono hle
      rw [iterLeibniz_succ_inner, leibnizDefect_comp_derivation, iterLeibniz_add, iterLeibniz_add,
        iterLeibniz_smul, iterLeibniz_smul, hd_rest.iterLeibniz_eq_zero x, smul_zero, add_zero]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih hle (hh.leibnizDefect x), Nat.add_sub_cancel, ← iterLeibniz_succ_inner F m x h,
        Nat.add_sub_cancel]; push_cast; ring

private theorem iterLeibniz_compDerivationsOn_self (F : Subfield K)
    {ds : List (Derivation ℤ K K)} (hds : ds ≠ []) (x : F) :
    iterLeibniz F (ds.length - 1) x (compDerivationsOn F ds) x =
      (ds.length.factorial : K) * (ds.map fun d ↦ d (x : K)).prod := by
  match ds with
  | [] => exact absurd rfl hds
  | [d] => simp [compDerivationsOn_apply]
  | d :: d' :: rest =>
    have hne : d' :: rest ≠ [] := List.cons_ne_nil _ _
    rw [show compDerivationsOn F (d :: d' :: rest) = d ∘ compDerivationsOn F (d' :: rest) from rfl,
      List.length_cons, Nat.add_sub_cancel,
      iterLeibniz_comp_derivation (by simp) d (compDerivationsOn_isHigherDerivation F hne) x x,
      iterLeibniz_compDerivationsOn_self F hne x]
    simp only [List.map_cons, List.prod_cons, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private theorem exists_forall_derivation_ne_zero [CharZero K] (F : Subfield K)
    (ds : List (Derivation ℤ K K)) (hds : ∀ d ∈ ds, ∃ x : F, d (x : K) ≠ 0) :
    ∃ x : F, ∀ d ∈ ds, d (x : K) ≠ 0 := by
  classical
  induction ds with
  | nil => exact ⟨0, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons d ds ih =>
    obtain ⟨a, ha⟩ := ih fun d' hd' ↦ hds d' (List.mem_cons_of_mem d hd')
    obtain ⟨b, hb⟩ := hds d List.mem_cons_self
    let s := Finset.range (ds.length + 2)
    let bad : Derivation ℤ K K → Finset ℕ := fun d' ↦ s.filter fun m ↦ d' ((a + m • b : F) : K) = 0
    have hcard_bad : ∀ d' ∈ (d :: ds).toFinset, (bad d').card ≤ 1 := by
      intro d' hd'; rw [Finset.card_le_one]; intro m₁ hm₁ m₂ hm₂
      have hval (m : ℕ) : d' ((a + m • b : F) : K) = d' (a : K) + (m : K) * d' (b : K) := by
        simp [nsmul_eq_mul]
      have h1 := hval m₁ ▸ (Finset.mem_filter.mp hm₁).2
      have h2 := hval m₂ ▸ (Finset.mem_filter.mp hm₂).2
      by_contra hne
      have hdb0 : d' (b : K) = 0 := (mul_eq_zero.mp (by linear_combination h1 - h2 :
        ((m₁ : K) - (m₂ : K)) * d' (b : K) = 0)).resolve_left
        (sub_ne_zero.mpr fun heq ↦ hne (Nat.cast_injective heq))
      have hda0 : d' (a : K) = 0 := by rwa [hdb0, mul_zero, add_zero] at h1
      rcases List.mem_cons.mp (List.mem_toFinset.mp hd') with rfl | hd'
      · exact hb hdb0
      · exact ha d' hd' hda0
    have hcard_lt : ((d :: ds).toFinset.biUnion bad).card < s.card :=
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard_bad)).trans_lt (by
        have h1 : (d :: ds).toFinset.card ≤ ds.length + 1 := List.toFinset_card_le (d :: ds)
        simp only [Finset.sum_const, smul_eq_mul, mul_one, s, Finset.card_range]; omega)
    obtain ⟨m, hm_s, hm_not⟩ := Finset.not_subset.mp
      fun hsub ↦ Nat.not_lt_of_ge (Finset.card_le_card hsub) hcard_lt
    exact ⟨a + m • b, fun d' hd' h0 ↦ hm_not <|
      Finset.mem_biUnion.mpr ⟨d', List.mem_toFinset.mpr hd', Finset.mem_filter.mpr ⟨hm_s, h0⟩⟩⟩

/-- If `d₁, …, dₙ : Derivation ℤ K K` are non-identically zero on `F`, then their composition
`d₁ ∘ ⋯ ∘ dₙ` on `F` does not lie in `𝒟_{n-1}(F, K)`. -/
theorem compDerivationsOn_not_isHigherDerivation_pred [CharZero K] (F : Subfield K)
    {ds : List (Derivation ℤ K K)} (hds : ds ≠ []) (hnz : ∀ d ∈ ds, ∃ x : F, d (x : K) ≠ 0) :
    ¬ IsHigherDerivation F (ds.length - 1) (compDerivationsOn F ds) := by
  intro hpred
  obtain ⟨x, hx⟩ := exists_forall_derivation_ne_zero F ds hnz
  have hzero := congr_fun (hpred.iterLeibniz_eq_zero x) x
  rw [iterLeibniz_compDerivationsOn_self F hds x] at hzero
  have hfac : (ds.length.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod : (ds.map fun d ↦ d (x : K)).prod ≠ 0 :=
    List.prod_ne_zero fun h0 ↦ let ⟨d, hd, hdx⟩ := List.mem_map.mp h0; hx d hd hdx
  exact mul_ne_zero hfac hprod hzero

/-! ### 3. Differential Operators (`𝒪_n(F, K)`) and Pointwise Closure -/

/-- Generators `d₁ ∘ ⋯ ∘ dₖ` (`k ≤ n`) of differential operators of order at most `n`. -/
def diffOpGenerators (F : Subfield K) (n : ℕ) : Set (F → K) :=
  {f | ∃ ds : List (Derivation ℤ K K), ds.length ≤ n ∧ f = compDerivationsOn F ds}

/-- Generators `d₁ ∘ ⋯ ∘ dₖ` (`1 ≤ k ≤ n`) of constant-free differential operators of order at
most `n`. -/
def diffOpNoConstGenerators (F : Subfield K) (n : ℕ) : Set (F → K) :=
  {f | ∃ ds : List (Derivation ℤ K K), 1 ≤ ds.length ∧ ds.length ≤ n ∧ f = compDerivationsOn F ds}

/-- The `F`-submodule `𝒪_n(F, K)` of differential operators of order at most `n` on `F`. -/
def diffOpSubmodule (F : Subfield K) (n : ℕ) : Submodule F (F → K) :=
  Submodule.span F (diffOpGenerators F n)

/-- The `F`-submodule of differential operators of order at most `n` with no `k = 0` term. -/
def diffOpNoConstSubmodule (F : Subfield K) (n : ℕ) : Submodule F (F → K) :=
  Submodule.span F (diffOpNoConstGenerators F n)

/-- Predicate asserting that `D : F → K` is a differential operator of order at most `n`. -/
def IsDiffOpAtMost (F : Subfield K) (n : ℕ) (D : F → K) : Prop :=
  D ∈ diffOpSubmodule F n

/-- The underlying set `𝒪_n(F, K)` of differential operators of order at most `n`. -/
def diffOpSet (F : Subfield K) (n : ℕ) : Set (F → K) :=
  (diffOpSubmodule F n : Set (F → K))

/-- The underlying set of constant-free differential operators of order at most `n`. -/
def diffOpNoConstSet (F : Subfield K) (n : ℕ) : Set (F → K) :=
  (diffOpNoConstSubmodule F n : Set (F → K))

@[simp, grind =]
theorem mem_diffOpSet_iff (F : Subfield K) {n : ℕ} {D : F → K} :
    D ∈ diffOpSet F n ↔ IsDiffOpAtMost F n D := Iff.rfl

@[simp, grind =]
theorem mem_diffOpNoConstSet_iff (F : Subfield K) {n : ℕ} {D : F → K} :
    D ∈ diffOpNoConstSet F n ↔ D ∈ diffOpNoConstSubmodule F n := Iff.rfl

theorem diffOpNoConstSubmodule_le_diffOpSubmodule (F : Subfield K) (n : ℕ) :
    diffOpNoConstSubmodule F n ≤ diffOpSubmodule F n :=
  Submodule.span_mono fun _ ⟨ds, _, hle, h⟩ ↦ ⟨ds, hle, h⟩

theorem diffOpNoConstSubmodule_mono (F : Subfield K) {m n : ℕ} (hmn : m ≤ n) :
    diffOpNoConstSubmodule F m ≤ diffOpNoConstSubmodule F n :=
  Submodule.span_mono fun _ ⟨ds, h1, hle, h⟩ ↦ ⟨ds, h1, hle.trans hmn, h⟩

theorem algebraMap_mem_diffOpSet (F : Subfield K) (n : ℕ) :
    (fun x : F ↦ (x : K)) ∈ diffOpSet F n :=
  Submodule.subset_span ⟨[], Nat.zero_le n, rfl⟩

theorem compDerivationsOn_mem_diffOpNoConstSubmodule (F : Subfield K) {n : ℕ}
    {ds : List (Derivation ℤ K K)} (hpos : 1 ≤ ds.length) (hle : ds.length ≤ n) :
    compDerivationsOn F ds ∈ diffOpNoConstSubmodule F n :=
  Submodule.subset_span ⟨ds, hpos, hle, rfl⟩

theorem diffOpNoConstSubmodule_smul_mem (F : Subfield K) {n : ℕ} (c : K) {D : F → K}
    (hD : D ∈ diffOpNoConstSubmodule F n) : c • D ∈ diffOpNoConstSubmodule F n := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
    rw [smul_add]; exact (diffOpNoConstSubmodule F n).add_mem hx hy) (fun a x _ hx ↦ ?_) hD
  · rintro _ ⟨ds, hpos, hle, rfl⟩
    cases ds with
    | nil => simp at hpos
    | cons d rest =>
      rw [show c • compDerivationsOn F (d :: rest) = compDerivationsOn F ((c • d) :: rest) from rfl]
      exact Submodule.subset_span ⟨(c • d) :: rest, by simp, by simpa using hle, rfl⟩
  · rw [show c • (a • x) = a • (c • x) from by
      ext z; change c * ((a : K) * x z) = (a : K) * (c * x z); ring]
    exact (diffOpNoConstSubmodule F n).smul_mem a hx

theorem diffOpNoConstSet_subset_higherDerivations (F : Subfield K) (n : ℕ) :
    diffOpNoConstSet F n ⊆ higherDerivations F n := by
  intro D hD
  refine Submodule.span_induction ?_ (IsHigherDerivation.zero F n) (fun _ _ _ _ hx hy ↦ hx.add hy)
    (fun a x _ hx ↦ ?_) hD
  · rintro _ ⟨ds, hpos, hle, rfl⟩
    exact (compDerivationsOn_isHigherDerivation F fun hnil ↦ by simp [hnil] at hpos).mono hle
  · rw [show a • x = (a : K) • x from by ext z; rfl]
    exact hx.smul (a : K)

theorem mem_diffOpSet_and_map_one_iff (F : Subfield K) {n : ℕ} {D : F → K} :
    (D ∈ diffOpSet F n ∧ D 1 = 0) ↔ D ∈ diffOpNoConstSet F n := by
  refine ⟨fun ⟨hD, h1⟩ ↦ ?_, fun hD ↦ ⟨diffOpNoConstSubmodule_le_diffOpSubmodule F n hD,
    (diffOpNoConstSet_subset_higherDerivations F n hD).map_one⟩⟩
  have hdecomp : ∃ a : F, ∃ E ∈ diffOpNoConstSubmodule F n,
      D = a • (fun x : F ↦ (x : K)) + E := by
    refine Submodule.span_induction ?_ ⟨0, 0, (diffOpNoConstSubmodule F n).zero_mem, by simp⟩
      (fun _ _ _ _ ⟨a₁, E₁, hE₁, h1'⟩ ⟨a₂, E₂, hE₂, h2'⟩ ↦
        ⟨a₁ + a₂, E₁ + E₂, (diffOpNoConstSubmodule F n).add_mem hE₁ hE₂, by
          rw [h1', h2', add_smul]; abel⟩)
      (fun b _ _ ⟨a, E, hE, h'⟩ ↦
        ⟨b * a, b • E, (diffOpNoConstSubmodule F n).smul_mem b hE, by
          rw [h', smul_add, mul_smul]⟩) hD
    rintro _ ⟨ds, hle, rfl⟩
    cases ds with
    | nil => exact ⟨1, 0, (diffOpNoConstSubmodule F n).zero_mem, by ext x; simp⟩
    | cons d rest =>
      exact ⟨0, compDerivationsOn F (d :: rest),
        compDerivationsOn_mem_diffOpNoConstSubmodule F (by simp) hle, by ext x; simp⟩
  obtain ⟨a, E, hE, rfl⟩ := hdecomp
  have hE1 : E 1 = 0 := (diffOpNoConstSet_subset_higherDerivations F n hE).map_one
  have ha0 : (a : K) = 0 := by
    have h1' : (a : K) * (1 : K) + E 1 = 0 := h1; rwa [mul_one, hE1, add_zero] at h1'
  have ha : a = 0 := Subtype.ext ha0; simpa [ha] using hE

end HigherDerivations

/-- The pointwise closure of a set of functions `α → β`, defined as the topological closure in
the product topology on `α → β` where `β` carries the discrete topology `⊥`. -/
def pointwiseClosure {α β : Type*} (S : Set (α → β)) : Set (α → β) :=
  @closure (α → β) (@Pi.topologicalSpace α (fun _ ↦ β) (fun _ ↦ ⊥)) S

theorem mem_pointwiseClosure_iff {α β : Type*} {S : Set (α → β)} {f : α → β} :
    f ∈ pointwiseClosure S ↔ ∀ s : Finset α, ∃ g ∈ S, ∀ x ∈ s, g x = f x := by
  let _ : TopologicalSpace β := ⊥
  have _ : DiscreteTopology β := ⟨rfl⟩
  have hbas : (𝓝 f).HasBasis Set.Finite (fun I ↦ {g : α → β | ∀ x ∈ I, g x = f x}) := by
    simpa [nhds_pi, nhds_discrete] using Filter.hasBasis_pi_pure f
  change f ∈ closure S ↔ _
  rw [mem_closure_iff_nhds_basis hbas]
  exact ⟨fun h s ↦ h s s.finite_toSet, fun h I hI ↦
    let ⟨g, hgS, hg⟩ := h hI.toFinset; ⟨g, hgS, fun x hx ↦ hg x (hI.mem_toFinset.mpr hx)⟩⟩

theorem subset_pointwiseClosure {α β : Type*} {S : Set (α → β)} : S ⊆ pointwiseClosure S :=
  fun f hf ↦ mem_pointwiseClosure_iff.mpr fun _ ↦ ⟨f, hf, fun _ _ ↦ rfl⟩

theorem pointwiseClosure_mono {α β : Type*} {S T : Set (α → β)} (hST : S ⊆ T) :
    pointwiseClosure S ⊆ pointwiseClosure T := fun _ hf ↦
  mem_pointwiseClosure_iff.mpr fun s ↦
    let ⟨g, hgS, hg⟩ := mem_pointwiseClosure_iff.mp hf s; ⟨g, hST hgS, hg⟩

theorem mem_pointwiseClosure_diffOpNoConstSet_iff {K : Type*} [Field K] (F : Subfield K) {n : ℕ}
    {D : F → K} :
    (D ∈ pointwiseClosure (diffOpSet F n) ∧ D 1 = 0) ↔
      D ∈ pointwiseClosure (diffOpNoConstSet F n) := by
  classical
  refine ⟨fun ⟨hD, h1⟩ ↦ mem_pointwiseClosure_iff.mpr fun s ↦ ?_, fun hD ↦
    ⟨pointwiseClosure_mono (diffOpNoConstSubmodule_le_diffOpSubmodule F n) hD, ?_⟩⟩
  · obtain ⟨E, hE, hEq⟩ := mem_pointwiseClosure_iff.mp hD (insert 1 s)
    exact ⟨E, (mem_diffOpSet_and_map_one_iff F).mp
      ⟨hE, (hEq 1 (Finset.mem_insert_self 1 s)).trans h1⟩,
      fun x hx ↦ hEq x (Finset.mem_insert_of_mem hx)⟩
  · obtain ⟨E, hE, hEq⟩ := mem_pointwiseClosure_iff.mp hD {1}
    rw [← hEq 1 (Finset.mem_singleton_self 1), ((mem_diffOpSet_and_map_one_iff F).mpr hE).2]

/-- The subfield inclusion `algebraMap F K` belongs to `𝒪_n(F, K) ⊆ cl(𝒪_n(F, K))` for every
`n : ℕ` (via the `k = 0` identity operator), yet is not a higher-order derivation of order `n`
since it maps `1` to `1 ≠ 0`. -/
theorem algebraMap_mem_pointwiseClosure_diffOpSet_and_not_isHigherDerivation
    {K : Type*} [Field K] (F : Subfield K) (n : ℕ) :
    (fun x : F ↦ (x : K)) ∈ pointwiseClosure (diffOpSet F n) ∧
      ¬ IsHigherDerivation F n (fun x : F ↦ (x : K)) :=
  ⟨subset_pointwiseClosure (algebraMap_mem_diffOpSet F n),
    fun h ↦ one_ne_zero (α := K) (by simpa using h.map_one)⟩


end Papers.arxiv_2403_00518
