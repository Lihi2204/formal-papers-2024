module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v2), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01634.DegenerateGroebner
public import Papers.arxiv_2401_01634.StraighteningHelpers
public import Papers.arxiv_2401_01634.TypeCKillingRootSystem

/-!
# Type $C_n$ ($\mathfrak{sp}_{2n}$) Symplectic Matrix Invariants and Raising Derivations

Constructs the $(2n) \times (2n)$ symplectic upper-triangular matrix encoding `typeCSymMatrix`,
defines the symplectic straightening starting roots `typeCStartRoot` and two-stage raising-operator
lists `typeCDiffOps` (`[FFLa2, Theorem 3.4]`, cited in `main.tex:137-138, 164, 208`), and proves the
exact polynomial derivation formulas on `MvPolynomial (TypeCPosRoot n) K` for Stage 1 (Levi short
case and long-root case) and Unified Stage 2.

## Main declarations

* `Papers.«arxiv-2401.01634».typeCSymMatrix` / `typeCSymRowSum`: anti-transpose-symmetric strictly
  upper-triangular $(2n) \times (2n)$ matrix encoding `t : TypeCPosRoot n →₀ ℕ`.
* `Papers.«arxiv-2401.01634».typeCStartRoot` / `typeCDiffOps`: starting root ($\alpha_{\ell, j}$ on
  the Levi $A_{n-1}$ subdiagram, $\alpha_{\ell, \overline{\ell}}$ on long-end violations) and
  two-stage raising-operator list $\partial_{\mathbf{s}}$.
* `Papers.«arxiv-2401.01634».typeC_simple_pow_start_and_diff`: simple-root power specialization.
* `Papers.«arxiv-2401.01634».negDeriv_typeC_short_stage1` / `negDeriv_typeC_long_stage1` /
  `negDeriv_typeC_stage2`: exact root-vector derivation laws on `MvPolynomial.X β`.

## Source correspondence

* Section 2.1 (`main.tex:128-140`), Section 2.2 (`\label{defn-gb}`, `main.tex:157-170`), and
  Section 3 (`\label{sec-main}`, `main.tex:205-212`) of `arXiv:2401.01634v2`, verified under
  standard Lean axioms.

## Formalization notes

* For long-end minimal violations (`typeCIsLong s hs = true`, degree
  $m_\ell + \dots + m_{n-1} + 1$), the starting root power in $I_\lambda$ is the long root
  $f_{\ell,\overline{\ell}}^{\deg \mathbf{s}}$ (`[FFLa2, Theorem 3.4]`), repairing the shorthand
  $f_{i,j}^{\deg \mathbf{s}}$ in `main.tex:164, 208` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open LieAlgebra.Symplectic
open MvPolynomial (monomial)
open TauCeti (positiveNilradical negativeNilradical borelSubalgebra posRoots)
open TauCeti.LieAlgebra.Symplectic (RootEntryIndex rootEntryBasis)
open TauCeti.GLSymplecticFin (RootSubgroupIndex)
open scoped Matrix MonomialOrder

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Part 1: Symplectic Matrix Invariant -/

section SymMatrix

/-- Anti-transpose reflection `x ↦ 2n - 1 - x` on `Fin (2 * n)`. -/
def spFlip {n : ℕ} (x : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * n - 1 - x.1, by omega⟩

@[simp] theorem spFlip_val {n : ℕ} (x : Fin (2 * n)) :
    (spFlip x).1 = 2 * n - 1 - x.1 :=
  id rfl

@[simp] theorem spFlip_spFlip {n : ℕ} (x : Fin (2 * n)) :
    spFlip (spFlip x) = x :=
  Fin.ext (by dsimp [spFlip]; have := x.isLt; omega)

/-- Equivalence `Fin (2 * n) ≃ Fin (2 * n)` given by `spFlip`. -/
def spFlipEquiv (n : ℕ) : Fin (2 * n) ≃ Fin (2 * n) where
  toFun := spFlip
  invFun := spFlip
  left_inv := spFlip_spFlip
  right_inv := spFlip_spFlip

@[simp] theorem spFlipEquiv_apply {n : ℕ} (x : Fin (2 * n)) :
    spFlipEquiv n x = spFlip x :=
  id rfl

/-- Primary matrix coordinate pair `(α.1.1, α.1.2 + 1)` in `Fin (2 * n) × Fin (2 * n)`. -/
def typeCPrimaryPair {n : ℕ} (α : TypeCPosRoot n) : Fin (2 * n) × Fin (2 * n) :=
  (⟨α.1.1.1, by have := α.1.1.isLt; omega⟩, ⟨α.1.2.1 + 1, by have := α.1.2.isLt; omega⟩)

theorem typeCPrimaryPair_def {n : ℕ} (α : TypeCPosRoot n) :
    typeCPrimaryPair α =
      (⟨α.1.1.1, by have := α.1.1.isLt; omega⟩, ⟨α.1.2.1 + 1, by have := α.1.2.isLt; omega⟩) :=
  id rfl

@[simp] theorem typeCPrimaryPair_fst_val {n : ℕ} (α : TypeCPosRoot n) :
    (typeCPrimaryPair α).1.1 = α.1.1.1 :=
  id rfl

@[simp] theorem typeCPrimaryPair_snd_val {n : ℕ} (α : TypeCPosRoot n) :
    (typeCPrimaryPair α).2.1 = α.1.2.1 + 1 :=
  id rfl

theorem typeCPrimaryPair_bounds {n : ℕ} (α : TypeCPosRoot n) :
    (typeCPrimaryPair α).1 < (typeCPrimaryPair α).2 ∧
      (typeCPrimaryPair α).1.1 + (typeCPrimaryPair α).2.1 ≤ 2 * n - 1 := by
  have h1 := Fin.le_def.mp α.2.1
  have h2 := Fin.le_def.mp α.2.2
  simp only [typeCLeftEnd_val, typeCRightEnd_val] at h1 h2
  refine ⟨Fin.lt_def.mpr ?_, ?_⟩ <;> dsimp [typeCPrimaryPair] <;> omega

theorem typeCPrimaryPair_injective {n : ℕ} :
    Function.Injective (@typeCPrimaryPair n) := fun α β h ↦ by
  have h1 : α.1.1.1 = β.1.1.1 := congrArg (fun p : Fin (2 * n) × Fin (2 * n) ↦ p.1.1) h
  have h2 : α.1.2.1 + 1 = β.1.2.1 + 1 := congrArg (fun p : Fin (2 * n) × Fin (2 * n) ↦ p.2.1) h
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext (Nat.succ_injective h2)))

/-- Primary upper-triangular `(2 * n) × (2 * n)` matrix reading `t α` on `typeCPrimaryPair α`. -/
def typeCPrimaryMat {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (i j : Fin (2 * n)) : ℕ :=
  if h : i < j ∧ i.1 + j.1 ≤ 2 * n - 1 then
    t ⟨(⟨i.1, by have := Fin.lt_def.mp h.1; omega⟩,
        ⟨j.1 - 1, by have := Fin.lt_def.mp h.1; omega⟩),
       ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; have := Fin.lt_def.mp h.1; omega,
        by simp only [Fin.le_def, typeCRightEnd_val]; have := Fin.lt_def.mp h.1; omega⟩⟩
  else 0

theorem typeCPrimaryMat_def {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (i j : Fin (2 * n)) :
    typeCPrimaryMat t i j =
      if h : i < j ∧ i.1 + j.1 ≤ 2 * n - 1 then
        t ⟨(⟨i.1, by have := Fin.lt_def.mp h.1; omega⟩,
            ⟨j.1 - 1, by have := Fin.lt_def.mp h.1; omega⟩),
           ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; have := Fin.lt_def.mp h.1; omega,
            by simp only [Fin.le_def, typeCRightEnd_val]; have := Fin.lt_def.mp h.1; omega⟩⟩
      else 0 :=
  id rfl

theorem typeCPrimaryMat_eq_zero_of_le {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) {i j : Fin (2 * n)}
    (hij : j ≤ i) : typeCPrimaryMat t i j = 0 :=
  dite_eq_right fun h ↦ not_lt_of_ge hij h.1

@[simp] theorem typeCPrimaryMat_zero {n : ℕ} (i j : Fin (2 * n)) :
    typeCPrimaryMat (0 : TypeCPosRoot n →₀ ℕ) i j = 0 := by
  unfold typeCPrimaryMat; split_ifs <;> rfl

theorem typeCPrimaryMat_add {n : ℕ} (t₁ t₂ : TypeCPosRoot n →₀ ℕ) (i j : Fin (2 * n)) :
    typeCPrimaryMat (t₁ + t₂) i j = typeCPrimaryMat t₁ i j + typeCPrimaryMat t₂ i j := by
  unfold typeCPrimaryMat; split_ifs <;> simp

@[simp] theorem typeCPrimaryMat_primaryPair {n : ℕ} (t : TypeCPosRoot n →₀ ℕ)
    (α : TypeCPosRoot n) :
    typeCPrimaryMat t (typeCPrimaryPair α).1 (typeCPrimaryPair α).2 = t α := by
  rw [typeCPrimaryMat, dite_eq_left (typeCPrimaryPair_bounds α)]
  exact congrArg t (Subtype.ext (Prod.ext (Fin.ext rfl)
    (Fin.ext (by dsimp [typeCPrimaryPair]))))

theorem typeCPrimaryMat_single {n : ℕ} (γ : TypeCPosRoot n) (k : ℕ) (i j : Fin (2 * n)) :
    typeCPrimaryMat (Finsupp.single γ k) i j =
      if (i, j) = typeCPrimaryPair γ then k else 0 := by
  by_cases hp : (i, j) = typeCPrimaryPair γ
  · rw [Prod.ext_iff] at hp
    rcases hp with ⟨rfl, rfl⟩
    simp [typeCPrimaryMat_primaryPair]
  · rw [ite_eq_right hp]
    unfold typeCPrimaryMat
    split_ifs with h
    · refine Finsupp.single_eq_of_ne ?_
      intro heq
      apply hp
      subst heq
      exact Prod.ext (Fin.ext rfl)
        (Fin.ext (by dsimp [typeCPrimaryPair]; have := Fin.lt_def.mp h.1; omega))
    · rfl

/-- Symplectic strictly upper-triangular `(2 * n) × (2 * n)` matrix attached to
`t : TypeCPosRoot n →₀ ℕ`. -/
def typeCSymMatrix {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (i j : Fin (2 * n)) : ℕ :=
  typeCPrimaryMat t i j + typeCPrimaryMat t (spFlip j) (spFlip i)

theorem typeCSymMatrix_def {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (i j : Fin (2 * n)) :
    typeCSymMatrix t i j = typeCPrimaryMat t i j + typeCPrimaryMat t (spFlip j) (spFlip i) :=
  id rfl

theorem typeCSymMatrix_eq_zero_of_le {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) {i j : Fin (2 * n)}
    (hij : j ≤ i) : typeCSymMatrix t i j = 0 := by
  have hflip : spFlip i ≤ spFlip j := by
    rw [Fin.le_def]; dsimp [spFlip]; have := Fin.le_def.mp hij; omega
  simp [typeCSymMatrix, typeCPrimaryMat_eq_zero_of_le t hij,
    typeCPrimaryMat_eq_zero_of_le t hflip]

theorem typeCSymMatrix_flip {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (i j : Fin (2 * n)) :
    typeCSymMatrix t (spFlip j) (spFlip i) = typeCSymMatrix t i j := by
  simp [typeCSymMatrix, add_comm]

theorem typeCSymMatrix_add {n : ℕ} (t₁ t₂ : TypeCPosRoot n →₀ ℕ) (i j : Fin (2 * n)) :
    typeCSymMatrix (t₁ + t₂) i j = typeCSymMatrix t₁ i j + typeCSymMatrix t₂ i j := by
  simp only [typeCSymMatrix, typeCPrimaryMat_add]; omega

/-- Row sum of `typeCSymMatrix t` at `i : Fin (2 * n)`. -/
def typeCSymRowSum {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (i : Fin (2 * n)) : ℕ :=
  ∑ j : Fin (2 * n), typeCSymMatrix t i j

theorem typeCSymRowSum_def {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (i : Fin (2 * n)) :
    typeCSymRowSum t i = ∑ j : Fin (2 * n), typeCSymMatrix t i j :=
  id rfl

theorem sum_col_typeCSymMatrix {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (j : Fin (2 * n)) :
    ∑ i : Fin (2 * n), typeCSymMatrix t i j = typeCSymRowSum t (spFlip j) := by
  have h1 : (∑ i : Fin (2 * n), typeCSymMatrix t i j) =
      ∑ i : Fin (2 * n), typeCSymMatrix t (spFlip j) (spFlipEquiv n i) :=
    Finset.sum_congr rfl fun i _ ↦ (typeCSymMatrix_flip t i j).symm
  rw [h1, (spFlipEquiv n).sum_comp (fun k ↦ typeCSymMatrix t (spFlip j) k)]
  rfl

@[simp] theorem typeCSymRowSum_zero {n : ℕ} (i : Fin (2 * n)) :
    typeCSymRowSum (0 : TypeCPosRoot n →₀ ℕ) i = 0 := by
  simp [typeCSymRowSum, typeCSymMatrix]

theorem typeCSymRowSum_add {n : ℕ} (t₁ t₂ : TypeCPosRoot n →₀ ℕ) (i : Fin (2 * n)) :
    typeCSymRowSum (t₁ + t₂) i = typeCSymRowSum t₁ i + typeCSymRowSum t₂ i := by
  simp only [typeCSymRowSum, typeCSymMatrix_add, Finset.sum_add_distrib]

theorem typeCSymRowSum_single {n : ℕ} (γ : TypeCPosRoot n) (k : ℕ) (i : Fin (2 * n)) :
    typeCSymRowSum (Finsupp.single γ k) i =
      (if i = (typeCPrimaryPair γ).1 then k else 0) +
        (if i = spFlip (typeCPrimaryPair γ).2 then k else 0) := by
  rw [typeCSymRowSum]
  simp only [typeCSymMatrix, Finset.sum_add_distrib]
  congr 1
  · simp_rw [typeCPrimaryMat_single, Prod.ext_iff, ite_and]
    by_cases hi : i = (typeCPrimaryPair γ).1
    · subst hi; simp
    · simp [hi]
  · simp_rw [← spFlipEquiv_apply]
    rw [(spFlipEquiv n).sum_comp
      (fun j ↦ typeCPrimaryMat (Finsupp.single γ k) j (spFlipEquiv n i))]
    simp_rw [spFlipEquiv_apply]
    have hiff : spFlip i = (typeCPrimaryPair γ).2 ↔ i = spFlip (typeCPrimaryPair γ).2 :=
      ⟨fun h ↦ by rw [← spFlip_spFlip i, h], fun h ↦ by rw [h, spFlip_spFlip]⟩
    by_cases hi : spFlip i = (typeCPrimaryPair γ).2
    · have hp_eq : ((typeCPrimaryPair γ).1, spFlip i) = typeCPrimaryPair γ := Prod.ext rfl hi
      rw [ite_eq_left (hiff.mp hi), Finset.sum_eq_single (typeCPrimaryPair γ).1
        (fun x _ hx ↦ by
          rw [typeCPrimaryMat_single, ite_eq_right (fun h ↦ hx (Prod.ext_iff.mp h).1)])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        typeCPrimaryMat_single, ite_eq_left hp_eq]
    · rw [ite_eq_right (mt hiff.mpr hi)]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [typeCPrimaryMat_single, ite_eq_right (fun h ↦ hi (Prod.ext_iff.mp h).2)]

theorem sum_typeCSymRowSum {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) :
    ∑ i : Fin (2 * n), typeCSymRowSum t i = 2 * t.degree := by
  induction t using Finsupp.induction with
  | zero => simp
  | single_add γ k t' _ _ ih =>
    simp_rw [typeCSymRowSum_add]
    rw [Finset.sum_add_distrib, ih, map_add, Finsupp.degree_single]
    simp_rw [typeCSymRowSum_single]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega

/-- Unbarred column sum $\sum_{a \le b} t_{\alpha_{a,b}}$ (`b : Fin n`, evaluated at
`typeCLeftEnd b`). -/
def typeCUnbarredColSum {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (b : Fin n) : ℕ :=
  ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCLeftEnd b), t γ

theorem typeCUnbarredColSum_def {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (b : Fin n) :
    typeCUnbarredColSum t b =
      ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCLeftEnd b), t γ :=
  id rfl

/-- Symplectic row multiplicity $\sum_{b'} t_{\alpha_{c,b'}} +
\sum_{u \le c} t_{\alpha_{u,\overline{c}}}$ at `c : Fin n`. -/
def typeCSymLeftMult {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (c : Fin n) : ℕ :=
  (∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.1 = c), t γ) +
    (∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCRightEnd c), t γ)

theorem typeCSymLeftMult_def {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (c : Fin n) :
    typeCSymLeftMult t c =
      (∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.1 = c), t γ) +
        (∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCRightEnd c), t γ) :=
  id rfl

theorem typeCSymRowSum_inl {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (c : Fin n) :
    typeCSymRowSum t ⟨c.1, by have := c.isLt; omega⟩ = typeCSymLeftMult t c := by
  induction t using Finsupp.induction with
  | zero => simp [typeCSymLeftMult]
  | single_add γ k t' _ _ ih =>
    rw [typeCSymRowSum_add, ih, typeCSymRowSum_single]
    have h1 : (⟨c.1, by have := c.isLt; omega⟩ : Fin (2 * n)) = (typeCPrimaryPair γ).1 ↔
        γ.1.1 = c := by
      simp [Fin.ext_iff, typeCPrimaryPair, eq_comm]
    have h2 : (⟨c.1, by have := c.isLt; omega⟩ : Fin (2 * n)) =
        spFlip (typeCPrimaryPair γ).2 ↔ γ.1.2 = typeCRightEnd c := by
      simp only [Fin.ext_iff, spFlip_val, typeCPrimaryPair, typeCRightEnd_val]
      have := γ.1.2.isLt; have := c.isLt; omega
    have hadd1 : (∑ x ∈ Finset.univ.filter (fun x : TypeCPosRoot n ↦ x.1.1 = c),
        (Finsupp.single γ k + t') x) =
        (if γ.1.1 = c then k else 0) +
          ∑ x ∈ Finset.univ.filter (fun x : TypeCPosRoot n ↦ x.1.1 = c), t' x := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
      congr 1
      by_cases hc : γ.1.1 = c
      · rw [ite_eq_left hc, Finset.sum_eq_single γ
          (fun x _ hx ↦ Finsupp.single_eq_of_ne hx)
          (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hc⟩) h)]
        simp
      · rw [ite_eq_right hc]
        exact Finset.sum_eq_zero fun x hx ↦
          Finsupp.single_eq_of_ne fun h ↦ hc (h ▸ (Finset.mem_filter.mp hx).2)
    have hadd2 : (∑ x ∈ Finset.univ.filter (fun x : TypeCPosRoot n ↦ x.1.2 = typeCRightEnd c),
        (Finsupp.single γ k + t') x) =
        (if γ.1.2 = typeCRightEnd c then k else 0) +
          ∑ x ∈ Finset.univ.filter (fun x : TypeCPosRoot n ↦ x.1.2 = typeCRightEnd c), t' x := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
      congr 1
      by_cases hc : γ.1.2 = typeCRightEnd c
      · rw [ite_eq_left hc, Finset.sum_eq_single γ
          (fun x _ hx ↦ Finsupp.single_eq_of_ne hx)
          (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hc⟩) h)]
        simp
      · rw [ite_eq_right hc]
        exact Finset.sum_eq_zero fun x hx ↦
          Finsupp.single_eq_of_ne fun h ↦ hc (h ▸ (Finset.mem_filter.mp hx).2)
    simp only [typeCSymLeftMult, h1, h2, hadd1, hadd2]
    omega

theorem typeCSymRowSum_inr {n : ℕ} (t : TypeCPosRoot n →₀ ℕ) (i : Fin (2 * n)) (hi : n ≤ i.1) :
    typeCSymRowSum t i =
      if _hb : i.1 < 2 * n - 1 then
        typeCUnbarredColSum t ⟨2 * n - 2 - i.1, by omega⟩
      else 0 := by
  induction t using Finsupp.induction with
  | zero => split_ifs <;> simp [typeCUnbarredColSum]
  | single_add γ k t' _ _ ih =>
    rw [typeCSymRowSum_add, ih, typeCSymRowSum_single]
    have hne1 : i ≠ (typeCPrimaryPair γ).1 := by
      intro h; have := Fin.ext_iff.mp h; dsimp [typeCPrimaryPair] at this
      have := γ.1.1.isLt; omega
    rw [ite_eq_right hne1, zero_add]
    by_cases hb : i.1 < 2 * n - 1
    · rw [dite_eq_left hb, dite_eq_left hb]
      let b : Fin n := ⟨2 * n - 2 - i.1, by omega⟩
      have hiff : i = spFlip (typeCPrimaryPair γ).2 ↔ γ.1.2 = typeCLeftEnd b := by
        simp only [Fin.ext_iff, spFlip_val, typeCPrimaryPair, typeCLeftEnd_val, b]
        have := γ.1.2.isLt; omega
      have hadd : typeCUnbarredColSum (Finsupp.single γ k + t') b =
          (if γ.1.2 = typeCLeftEnd b then k else 0) + typeCUnbarredColSum t' b := by
        simp only [typeCUnbarredColSum, Finsupp.add_apply, Finset.sum_add_distrib]
        congr 1
        by_cases hc : γ.1.2 = typeCLeftEnd b
        · rw [ite_eq_left hc, Finset.sum_eq_single γ
            (fun x _ hx ↦ Finsupp.single_eq_of_ne hx)
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hc⟩) h)]
          simp
        · rw [ite_eq_right hc]
          exact Finset.sum_eq_zero fun x hx ↦
            Finsupp.single_eq_of_ne fun h ↦ hc (h ▸ (Finset.mem_filter.mp hx).2)
      rw [hadd]
      by_cases hc : γ.1.2 = typeCLeftEnd b
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
    · rw [dite_eq_right hb, dite_eq_right hb]
      have hne2 : i ≠ spFlip (typeCPrimaryPair γ).2 := by
        intro h; have := Fin.ext_iff.mp h; dsimp [spFlip, typeCPrimaryPair] at this
        have := i.isLt; have := γ.1.2.isLt; omega
      rw [ite_eq_right hne2, add_zero]

theorem sum_unbarred_add_barred_eq_degree {n : ℕ} (s : TypeCPosRoot n →₀ ℕ) :
    (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 < n - 1), typeCUnbarredColSum s b) +
      (∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ n - 1 ≤ γ.1.2.1), s γ) =
      s.degree := by
  have hpart : (∑ γ : TypeCPosRoot n, s γ) = s.degree := by
    rw [Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ _)
      fun γ _ hnot ↦ Finsupp.notMem_support_iff.mp hnot).symm
  rw [← hpart, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun γ : TypeCPosRoot n ↦ γ.1.2.1 < n - 1)]
  congr 1
  · simp only [typeCUnbarredColSum]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext γ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        typeCLeftEnd_val]
      exact ⟨fun ⟨b, hb, hγb⟩ ↦ hγb ▸ hb, fun hlt ↦ ⟨⟨γ.1.2.1, by omega⟩, hlt, rfl⟩⟩
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun γ h₁ h₂ ↦ hne ?_
      have e₁ := (Finset.mem_filter.mp h₁).2
      have e₂ := (Finset.mem_filter.mp h₂).2
      exact Fin.ext (by simpa [Fin.ext_iff] using e₁.symm.trans e₂)
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext γ; simp [not_lt]

end SymMatrix

/-! ### Part 2: Universal Borel Criterion & `sp` Root-Vector Derivations -/

section SpDerivations

private theorem spRootFunctional_ne_zero_local (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) : spRootFunctional n K r ≠ 0 := by
  intro h0
  cases r with
  | positiveLong i =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp at h
  | negativeLong i =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp at h
  | difference i j hij =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp [hij.symm] at h
  | positiveSum i j hij =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp [hij.ne'] at h
  | negativeSum i j hij =>
    have h := DFunLike.congr_fun h0 (spCartanUnit n K i)
    simp [hij.ne'] at h

private theorem spRootEntryWeight_eq_spRootFunctional (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r : RootSubgroupIndex n) (h : spDiagonalCartan n K) :
    spRootEntryWeight n K r.rootEntryIndex h = spRootFunctional n K r h := by
  let B := rootEntryBasis (Fin n) K
  have hB : B r.rootEntryIndex = spRootVec n K r :=
    Subtype.ext ((RootSubgroupIndex.val_rootEntryBasis_rootEntryIndex r K).trans
      (val_spRootVec n K r).symm)
  have hm := spRootVec_mem_rootSpace n K r
  rw [rootSpace, mem_genWeightSpace, ← hB] at hm
  obtain ⟨k, hk⟩ := hm h
  let T : Module.End K (sp (Fin n) K) :=
    toEnd K (spDiagonalCartan n K) (sp (Fin n) K) h -
      spRootFunctional n K r h • (1 : Module.End K (sp (Fin n) K))
  let d : K := spRootEntryWeight n K r.rootEntryIndex h - spRootFunctional n K r h
  have hTv : T (B r.rootEntryIndex) = d • B r.rootEntryIndex := by
    dsimp only [T, d, B]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, toEnd_apply_apply,
      LieSubalgebra.coe_bracket_of_module, lie_spDiagonalCartan_rootEntryBasis, sub_smul]
  have hpow : ∀ m : ℕ, (T ^ m) (B r.rootEntryIndex) = (d ^ m) • B r.rootEntryIndex := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hTv, smul_smul, pow_succ]
  have hd0 : d ^ k • B r.rootEntryIndex = 0 := (hpow k).symm.trans hk
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hd0).resolve_right (B.ne_zero _)))

private theorem lie_spDiagonalCartan_spRootVec (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (h : spDiagonalCartan n K) (r : RootSubgroupIndex n) :
    ⁅(h : sp (Fin n) K), spRootVec n K r⁆ = spRootFunctional n K r h • spRootVec n K r := by
  have hB : rootEntryBasis (Fin n) K r.rootEntryIndex = spRootVec n K r :=
    Subtype.ext ((RootSubgroupIndex.val_rootEntryBasis_rootEntryIndex r K).trans
      (val_spRootVec n K r).symm)
  rw [← hB, lie_spDiagonalCartan_rootEntryBasis, spRootEntryWeight_eq_spRootFunctional]

/-- Any weight eigenvector `z : sp (Fin n) K` whose weight `μ` is either `0` or has a strictly
positive first nonzero coordinate on `spCartanUnit` lies in `borelSubalgebra`. -/
private theorem mem_borelSubalgebra_of_spWeight (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {z : sp (Fin n) K} {μ : Dual K (spDiagonalCartan n K)}
    (heig : ∀ h : spDiagonalCartan n K, ⁅(h : sp (Fin n) K), z⁆ = μ h • z)
    (hpos_wt : μ = 0 ∨ ∃ u : Fin n,
      (μ (spCartanUnit n K u) = 1 ∨ μ (spCartanUnit n K u) = 2) ∧
        ∀ a : Fin n, a < u → μ (spCartanUnit n K a) = 0) :
    z ∈ borelSubalgebra (spDiagonalCartan n K) (spKillingBase n K) := by
  set D := typeCTriangularLieData n K
  set B := rootEntryBasis (Fin n) K
  have hne_neg : ∀ r : RootSubgroupIndex n, ¬ IsSpPositiveSubgroup r →
      spRootFunctional n K r ≠ μ := fun r hr h_eq ↦ by
    rcases hpos_wt with rfl | ⟨u, hu_pos, hu_min⟩
    · exact spRootFunctional_ne_zero_local n K r h_eq
    · cases r with
      | positiveLong _ => exact hr (isSpPositiveSubgroup_positiveLong _)
      | positiveSum _ _ _ => exact hr (isSpPositiveSubgroup_positiveSum _)
      | negativeLong i =>
        have hv := DFunLike.congr_fun h_eq (spCartanUnit n K u)
        simp only [spRootFunctional_negativeLong, LinearMap.neg_apply, LinearMap.add_apply,
          spEpsilon_spCartanUnit] at hv
        rcases hu_pos with hu_eq | hu_eq <;> by_cases hiu : i = u <;>
          simp [hiu, hu_eq] at hv <;> norm_num at hv
      | negativeSum i j hij =>
        have hv := DFunLike.congr_fun h_eq (spCartanUnit n K u)
        simp only [spRootFunctional_negativeSum, LinearMap.neg_apply, LinearMap.add_apply,
          spEpsilon_spCartanUnit] at hv
        rcases hu_pos with hu_eq | hu_eq <;> by_cases hiu : i = u <;> by_cases hju : j = u <;>
          simp [hiu, hju, hu_eq] at hv <;> norm_num at hv
      | difference i j hij =>
        rw [isSpPositiveSubgroup_difference, not_lt] at hr
        have hji : j < i := lt_of_le_of_ne hr hij.symm
        have hv_u := DFunLike.congr_fun h_eq (spCartanUnit n K u)
        simp only [spRootFunctional_difference, LinearMap.sub_apply,
          spEpsilon_spCartanUnit] at hv_u
        have hiu : i = u := by
          by_contra hne_iu
          rcases hu_pos with hu_eq | hu_eq <;> by_cases hju : j = u <;>
            simp [hne_iu, hju, hu_eq] at hv_u <;> norm_num at hv_u
        subst hiu
        have hv_j := DFunLike.congr_fun h_eq (spCartanUnit n K j)
        rw [hu_min j hji] at hv_j
        simp [hij] at hv_j
  rw [← B.sum_repr z]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  by_cases hdiag : ∃ i : Fin n, p = .inl (i, i)
  · obtain ⟨i, rfl⟩ := hdiag
    have hBi : B (.inl (i, i)) = (spCartanUnit n K i).1 :=
      Subtype.ext ((TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl (Fin n) K i i).trans
        (val_spCartanUnit n K i).symm)
    rw [hBi]
    exact Submodule.smul_mem _ _ (TauCeti.le_borelSubalgebra _ _ (spCartanUnit n K i).2)
  · push Not at hdiag
    obtain ⟨r, rfl⟩ := RootSubgroupIndex.range_rootEntryIndex.ge hdiag
    by_cases hr_pos : IsSpPositiveSubgroup r
    · have hvec : B r.rootEntryIndex = D.rootVecE (subgroupToTypeC r hr_pos) := by
        apply Subtype.ext
        rw [RootSubgroupIndex.val_rootEntryBasis_rootEntryIndex r K,
          typeCTriangularLieData_rootVecE, typeCRootVecE_def,
          typeCToSubgroup_subgroupToTypeC, val_spRootVec]
      rw [hvec]
      exact Submodule.smul_mem _ _ (D.rootVecE_mem_borelSubalgebra _)
    · have hne_fn := hne_neg r hr_pos
      have hex_h : ∃ h : spDiagonalCartan n K, spRootFunctional n K r h ≠ μ h := by
        by_contra hall; push Not at hall
        exact hne_fn (LinearMap.ext hall)
      obtain ⟨h, hh_ne⟩ := hex_h
      have hcoord := DFunLike.congr_fun (congrArg B.repr (heig h)) r.rootEntryIndex
      conv_lhs at hcoord =>
        rw [← B.sum_repr z, lie_sum, map_sum, Finset.sum_apply']
      rw [Finset.sum_eq_single r.rootEntryIndex
        (fun q _ hqr ↦ by
          dsimp only [B]
          rw [lie_smul, lie_spDiagonalCartan_rootEntryBasis, map_smul, map_smul,
            (rootEntryBasis (Fin n) K).repr_self, Finsupp.smul_apply, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne hqr.symm, smul_zero, smul_zero])
        (fun habs ↦ absurd (Finset.mem_univ _) habs)] at hcoord
      dsimp only [B] at hcoord ⊢
      rw [lie_smul, lie_spDiagonalCartan_rootEntryBasis, spRootEntryWeight_eq_spRootFunctional,
        map_smul, map_smul, (rootEntryBasis (Fin n) K).repr_self, Finsupp.smul_apply,
        Finsupp.smul_apply, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ (spRootFunctional n K r h)] at hcoord
      have hc0 : (rootEntryBasis (Fin n) K).repr z r.rootEntryIndex = 0 := by
        have hsub : (spRootFunctional n K r h - μ h) *
            (rootEntryBasis (Fin n) K).repr z r.rootEntryIndex = 0 := by
          rw [sub_mul, hcoord, sub_self]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hh_ne)
      rw [hc0, zero_smul]
      exact (borelSubalgebra _ _).zero_mem

private theorem lie_spDiagonalCartan_bracket_rootVec (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (r₁ r₂ : RootSubgroupIndex n) (h : spDiagonalCartan n K) :
    ⁅(h : sp (Fin n) K), ⁅spRootVec n K r₁, spRootVec n K r₂⁆⁆ =
      (spRootFunctional n K r₁ h + spRootFunctional n K r₂ h) •
        ⁅spRootVec n K r₁, spRootVec n K r₂⁆ := by
  rw [leibniz_lie, lie_spDiagonalCartan_spRootVec, lie_spDiagonalCartan_spRootVec, smul_lie,
    lie_smul, ← add_smul]

/-- Starting root of the Type $C_n$ straightening operator:
* $\alpha_{\ell, j}$ (`j = typeCCanonicalRight s hs`) if `typeCIsLong s hs = false` (Levi case);
* $\alpha_{\ell, \overline{\ell}}$ (`typeCHighestSubRoot ℓ`) if `typeCIsLong s hs = true`
  (`[FFLa2, Theorem 3.4]`). -/
def typeCStartRoot {n : ℕ} [NeZero n] (s : TypeCPosRoot n →₀ ℕ) : TypeCPosRoot n :=
  if hs : s = 0 then typeCSimpleRoot 0
  else if typeCIsLong s hs then typeCHighestSubRoot (typeCMinLeft s hs)
  else
    ⟨(typeCMinLeft s hs, typeCLeftEnd (typeCCanonicalRight s hs)),
     ⟨(typeCLeftEnd_le_iff _ _).mpr (typeCMinLeft_le_typeCCanonicalRight hs),
      typeCLeftEnd_le_typeCRightEnd _ _⟩⟩

theorem typeCStartRoot_def {n : ℕ} [NeZero n] (s : TypeCPosRoot n →₀ ℕ) :
    typeCStartRoot s =
      if hs : s = 0 then typeCSimpleRoot 0
      else if typeCIsLong s hs then typeCHighestSubRoot (typeCMinLeft s hs)
      else
        ⟨(typeCMinLeft s hs, typeCLeftEnd (typeCCanonicalRight s hs)),
         ⟨(typeCLeftEnd_le_iff _ _).mpr (typeCMinLeft_le_typeCCanonicalRight hs),
          typeCLeftEnd_le_typeCRightEnd _ _⟩⟩ :=
  id rfl

/-- Short-end Stage 1 raising block for `b : Fin n` (`ℓ ≤ b < j`, `j.1 < n - 1`). -/
noncomputable def typeCShortStage1Block (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeCPosRoot n →₀ ℕ) (ℓ j b : Fin n) :
    List (positiveNilradical (spDiagonalCartan n K) (spKillingBase n K)) :=
  if h : ℓ ≤ b ∧ b < j ∧ j.1 < n - 1 then
    let b1 : Fin n := ⟨b.1 + 1, Nat.lt_of_le_of_lt h.2.1 j.isLt⟩
    let α_op : TypeCPosRoot n :=
      ⟨(b1, typeCLeftEnd j),
       ⟨(typeCLeftEnd_le_iff _ _).mpr h.2.1, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
    List.replicate (typeCUnbarredColSum s b)
      ⟨typeCRootVecE n K α_op,
        (typeCTriangularLieData_rootVecE n K α_op).symm ▸
          (typeCTriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
  else []

theorem typeCShortStage1Block_def (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeCPosRoot n →₀ ℕ) (ℓ j b : Fin n) :
    typeCShortStage1Block n K s ℓ j b =
      if h : ℓ ≤ b ∧ b < j ∧ j.1 < n - 1 then
        let b1 : Fin n := ⟨b.1 + 1, Nat.lt_of_le_of_lt h.2.1 j.isLt⟩
        let α_op : TypeCPosRoot n :=
          ⟨(b1, typeCLeftEnd j),
           ⟨(typeCLeftEnd_le_iff _ _).mpr h.2.1, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
        List.replicate (typeCUnbarredColSum s b)
          ⟨typeCRootVecE n K α_op,
            (typeCTriangularLieData_rootVecE n K α_op).symm ▸
              (typeCTriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
      else [] :=
  id rfl

/-- Long-end Stage 1 raising block for `b : Fin n` (`ℓ ≤ b`, `b.1 < n - 1`), applying
$e(\varepsilon_\ell + \varepsilon_{b+1})$. -/
noncomputable def typeCLongStage1Block (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeCPosRoot n →₀ ℕ) (ℓ b : Fin n) :
    List (positiveNilradical (spDiagonalCartan n K) (spKillingBase n K)) :=
  if h : ℓ ≤ b ∧ b.1 < n - 1 then
    let b1 : Fin n := ⟨b.1 + 1, by omega⟩
    let α_op : TypeCPosRoot n :=
      ⟨(ℓ, typeCRightEnd b1),
       ⟨typeCLeftEnd_le_typeCRightEnd ℓ b1,
        (typeCRightEnd_le_iff b1 ℓ).mpr (Nat.le_succ_of_le (Fin.le_def.mp h.1))⟩⟩
    List.replicate (typeCUnbarredColSum s b)
      ⟨typeCRootVecE n K α_op,
        (typeCTriangularLieData_rootVecE n K α_op).symm ▸
          (typeCTriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
  else []

theorem typeCLongStage1Block_def (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeCPosRoot n →₀ ℕ) (ℓ b : Fin n) :
    typeCLongStage1Block n K s ℓ b =
      if h : ℓ ≤ b ∧ b.1 < n - 1 then
        let b1 : Fin n := ⟨b.1 + 1, by omega⟩
        let α_op : TypeCPosRoot n :=
          ⟨(ℓ, typeCRightEnd b1),
           ⟨typeCLeftEnd_le_typeCRightEnd ℓ b1,
            (typeCRightEnd_le_iff b1 ℓ).mpr (Nat.le_succ_of_le (Fin.le_def.mp h.1))⟩⟩
        List.replicate (typeCUnbarredColSum s b)
          ⟨typeCRootVecE n K α_op,
            (typeCTriangularLieData_rootVecE n K α_op).symm ▸
              (typeCTriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
      else [] :=
  id rfl

/-- Unified Stage 2 raising block for `c : Fin n` (`ℓ < c`), applying $e(\varepsilon_\ell -
\varepsilon_c)$ with multiplicity `typeCSymLeftMult s c`. -/
noncomputable def typeCStage2Block (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeCPosRoot n →₀ ℕ) (ℓ c : Fin n) :
    List (positiveNilradical (spDiagonalCartan n K) (spKillingBase n K)) :=
  if h : ℓ < c then
    let c0 : Fin n := ⟨c.1 - 1, by have := c.isLt; omega⟩
    let α_op : TypeCPosRoot n :=
      ⟨(ℓ, typeCLeftEnd c0),
       ⟨by simp only [Fin.le_def, typeCLeftEnd_val, c0]; have := Fin.lt_def.mp h; omega,
        typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
    List.replicate (typeCSymLeftMult s c)
      ⟨typeCRootVecE n K α_op,
        (typeCTriangularLieData_rootVecE n K α_op).symm ▸
          (typeCTriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
  else []

theorem typeCStage2Block_def (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeCPosRoot n →₀ ℕ) (ℓ c : Fin n) :
    typeCStage2Block n K s ℓ c =
      if h : ℓ < c then
        let c0 : Fin n := ⟨c.1 - 1, by have := c.isLt; omega⟩
        let α_op : TypeCPosRoot n :=
          ⟨(ℓ, typeCLeftEnd c0),
           ⟨by simp only [Fin.le_def, typeCLeftEnd_val, c0]; have := Fin.lt_def.mp h; omega,
            typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
        List.replicate (typeCSymLeftMult s c)
          ⟨typeCRootVecE n K α_op,
            (typeCTriangularLieData_rootVecE n K α_op).symm ▸
              (typeCTriangularLieData n K).rootVecE_mem_positiveNilradical α_op⟩
      else [] :=
  id rfl

/-- Full Type $C_n$ differential operator list $\partial_{\mathbf{s}}$. -/
noncomputable def typeCDiffOps (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeCPosRoot n →₀ ℕ) :
    List (positiveNilradical (spDiagonalCartan n K) (spKillingBase n K)) :=
  if hs : s = 0 then []
  else
    let ℓ := typeCMinLeft s hs
    let stage2 := ((List.finRange n).map (typeCStage2Block n K s ℓ)).flatten
    let stage1 :=
      if typeCIsLong s hs then
        ((List.finRange n).map (typeCLongStage1Block n K s ℓ)).flatten
      else
        ((List.finRange n).map (typeCShortStage1Block n K s ℓ (typeCCanonicalRight s hs))).flatten
    stage2 ++ stage1

theorem typeCDiffOps_def (n : ℕ) (K : Type*) [Field K] [CharZero K]
    (s : TypeCPosRoot n →₀ ℕ) :
    typeCDiffOps n K s =
      if hs : s = 0 then []
      else
        let ℓ := typeCMinLeft s hs
        let stage2 := ((List.finRange n).map (typeCStage2Block n K s ℓ)).flatten
        let stage1 :=
          if typeCIsLong s hs then
            ((List.finRange n).map (typeCLongStage1Block n K s ℓ)).flatten
          else
            ((List.finRange n).map
              (typeCShortStage1Block n K s ℓ (typeCCanonicalRight s hs))).flatten
        stage2 ++ stage1 :=
  id rfl

theorem typeC_simple_pow_start_and_diff (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (m : Fin n → ℕ) (i : Fin n) :
    let s := (m i + 1) • Finsupp.single (typeCSimpleRoot i) 1
    s ∈ typeCMinimalViolations m ∧ typeCStartRoot s = typeCSimpleRoot i ∧
      typeCDiffOps n K s = [] := by
  intro s
  have hmin := smul_single_typeCSimpleRoot_mem_typeCMinimalViolations m i
  have hs_ne : s ≠ 0 := ne_zero_of_mem_typeCMinimalViolations hmin
  have hsupp : s.support = {typeCSimpleRoot i} := by
    ext α
    simp only [s, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mem_support_iff,
      Finsupp.single_apply, Finset.mem_singleton]
    by_cases hα : typeCSimpleRoot i = α
    · subst hα; simp
    · simp [hα, Ne.symm hα]
  have hL : typeCMinLeft s hs_ne = i := by simp [typeCMinLeft_def, hsupp]
  have hMR : typeCMaxRight s hs_ne = typeCLeftEnd i := by simp [typeCMaxRight_def, hsupp]
  refine ⟨hmin, ?_, ?_⟩
  · rw [typeCStartRoot, dite_eq_right hs_ne]
    by_cases hlong : n - 1 ≤ i.1
    · have hi_eq : i.1 = n - 1 := by have := i.isLt; omega
      have hbl : typeCIsLong s hs_ne = true := by simp [typeCIsLong_def, hMR, hlong]
      rw [ite_eq_left hbl, hL]
      exact ((typeCSimpleRoot_eq_typeCHighestSubRoot_iff i).mpr hi_eq).symm
    · have hbl : ¬ (typeCIsLong s hs_ne = true) := by simp [typeCIsLong_def, hMR, hlong]
      have hcan : typeCCanonicalRight s hs_ne = i := by
        simp [typeCCanonicalRight_def, hMR, hlong]
      rw [ite_eq_right hbl]
      apply Subtype.ext; apply Prod.ext
      · simp [hL]
      · simp [hcan]
  · have h2 : ∀ c : Fin n, typeCStage2Block n K s i c = [] := fun c ↦ by
      unfold typeCStage2Block
      split_ifs with hc
      · have h0 : typeCSymLeftMult s c = 0 := by
          simp only [typeCSymLeftMult]
          have h0a : ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.1 = c), s γ = 0 :=
            Finset.sum_eq_zero fun γ hγ ↦ by
              have hne : γ ≠ typeCSimpleRoot i := fun h ↦
                hc.ne (by simpa [h] using (Finset.mem_filter.mp hγ).2)
              simp [s, Finsupp.smul_single, Finsupp.single_eq_of_ne hne]
          have h0b : ∑ γ ∈ Finset.univ.filter
              (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCRightEnd c), s γ = 0 :=
            Finset.sum_eq_zero fun γ hγ ↦ by
              have hne : γ ≠ typeCSimpleRoot i := fun h ↦ by
                have heq := (Finset.mem_filter.mp hγ).2
                rw [h, typeCSimpleRoot_snd, Fin.ext_iff, typeCLeftEnd_val,
                  typeCRightEnd_val] at heq
                have := c.isLt; have := Fin.lt_def.mp hc; omega
              simp [s, Finsupp.smul_single, Finsupp.single_eq_of_ne hne]
          omega
        simp [h0]
      · rfl
    rw [typeCDiffOps, dite_eq_right hs_ne]
    simp only [hL]
    have hst2_nil : ((List.finRange n).map (typeCStage2Block n K s i)).flatten = [] := by
      simp [h2]
    rw [hst2_nil, List.nil_append]
    by_cases hbl : typeCIsLong s hs_ne = true
    · rw [ite_eq_left hbl]
      have hi_ge : n - 1 ≤ i.1 := by simpa [typeCIsLong_def, hMR] using hbl
      have h1L : ∀ b : Fin n, typeCLongStage1Block n K s i b = [] := fun b ↦
        dite_eq_right fun ⟨h1, h2⟩ ↦ by have := Fin.le_def.mp h1; omega
      simp [h1L]
    · rw [ite_eq_right hbl]
      have hi_lt : ¬ (n - 1 ≤ i.1) := by simpa [typeCIsLong_def, hMR] using hbl
      have hcan : typeCCanonicalRight s hs_ne = i := by
        simp [typeCCanonicalRight_def, hMR, hi_lt]
      rw [hcan]
      have h1S : ∀ b : Fin n, typeCShortStage1Block n K s i i b = [] := fun b ↦
        dite_eq_right fun ⟨h1, h2, _⟩ ↦ not_lt_of_ge h1 h2
      simp [h1S]

theorem negDeriv_typeC_short_stage1 (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {ℓ b j : Fin n} (hℓb : ℓ ≤ b) (hbj : b < j) (hj : j.1 < n - 1) :
    let D := typeCTriangularLieData n K
    let b1 : Fin n := ⟨b.1 + 1, Nat.lt_of_le_of_lt hbj j.isLt⟩
    let α_op : TypeCPosRoot n :=
      ⟨(b1, typeCLeftEnd j),
       ⟨(typeCLeftEnd_le_iff _ _).mpr hbj, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
    let α_top : TypeCPosRoot n :=
      ⟨(ℓ, typeCLeftEnd j),
       ⟨(typeCLeftEnd_le_iff _ _).mpr (hℓb.trans hbj.le), typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
    let α_dst : TypeCPosRoot n :=
      ⟨(ℓ, typeCLeftEnd b),
       ⟨(typeCLeftEnd_le_iff _ _).mpr hℓb, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
    ∀ β : TypeCPosRoot n, β.1.1 = ℓ → β.1.2 ≤ typeCLeftEnd j →
      negDeriv D (typeCRootVecE n K α_op) (MvPolynomial.X β) =
        (1 : K) • ((if β = α_top then 1 else 0 : ℕ) : K) • MvPolynomial.X α_dst := by
  intro D b1 α_op α_top α_dst β hβ1 hβ2
  have hb_lt : b.1 < n - 1 := Nat.lt_trans (Fin.lt_def.mp hbj) hj
  have hj_end : (typeCLeftEnd j).1 < n - 1 := by simp [hj]
  have hb_end : (typeCLeftEnd b).1 < n - 1 := by simp [hb_lt]
  have hβ_lt : β.1.2.1 < n - 1 := Nat.lt_of_le_of_lt (Fin.le_def.mp hβ2) hj_end
  let j1 : Fin n := ⟨j.1 + 1, by omega⟩
  have hop_sub : typeCToSubgroup α_op =
      .difference b1 j1 (by simp [Fin.ext_iff, b1, j1]; have := Fin.lt_def.mp hbj; omega) := by
    rw [typeCToSubgroup_def, dite_eq_left hj_end]
    congr 1; exact Fin.ext (by simp [α_op, j1])
  by_cases hβj : β.1.2 = typeCLeftEnd j
  · have hβ_eq : β = α_top := Subtype.ext (Prod.ext hβ1 hβj)
    subst hβ_eq
    rw [ite_eq_left rfl, Nat.cast_one, one_smul, ← typeCTriangularLieData_rootVecE]
    refine negDeriv_X_eq_smul_of_eq_smul_rootVecF D ?_
    have htop_sub : typeCToSubgroup α_top =
        .difference ℓ j1 (by
          simp [Fin.ext_iff, j1]; have := Fin.le_def.mp (hℓb.trans hbj.le); omega) := by
      rw [typeCToSubgroup_def, dite_eq_left hj_end]
      congr 1; exact Fin.ext (by simp [α_top, j1])
    have hdst_sub : typeCToSubgroup α_dst =
        .difference ℓ b1 (by simp [Fin.ext_iff, b1]; have := Fin.le_def.mp hℓb; omega) := by
      rw [typeCToSubgroup_def, dite_eq_left hb_end]
      congr 1; exact Fin.ext (by simp [α_dst, b1])
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeCTriangularLieData_rootVecE,
      typeCTriangularLieData_rootVecF, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
      typeCRootVecF_def, typeCRootVecF_def, hop_sub, htop_sub, hdst_sub, one_smul, val_spRootVec,
      val_spRootVec, val_spRootVec]
    have hne_b1_ℓ : b1 ≠ ℓ := by
      intro h; have := Fin.ext_iff.mp h; dsimp [b1] at this; have := Fin.le_def.mp hℓb; omega
    simp only [spRootOpposite_difference, RootSubgroupIndex.tangentMatrix_difference, sub_lie,
      lie_sub, Matrix.lie_single_single, reduceCtorEq, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
      hne_b1_ℓ, hne_b1_ℓ.symm, mul_one]
    abel
  · have hβ_ne : β ≠ α_top := fun h ↦ hβj (congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2) h)
    rw [ite_eq_right hβ_ne, Nat.cast_zero, zero_smul, smul_zero, ← typeCTriangularLieData_rootVecE]
    refine negDeriv_X_eq_zero_of_mem_borel D ?_
    let c1 : Fin n := ⟨β.1.2.1 + 1, by omega⟩
    have hβ_sub : typeCToSubgroup β =
        .difference ℓ c1 (by
          simp [Fin.ext_iff, c1]
          have := hβ1 ▸ Fin.le_def.mp β.2.1; simp only [typeCLeftEnd_val] at this; omega) := by
      rw [typeCToSubgroup_def, dite_eq_left hβ_lt]
      rcases β with ⟨⟨β1, β2⟩, hβp⟩
      dsimp only at hβ1 hβ_lt c1 ⊢
      subst hβ1; rfl
    have hbr0 : ⁅D.rootVecE α_op, D.rootVecF β⁆ = 0 := by
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, typeCTriangularLieData_rootVecE,
        typeCTriangularLieData_rootVecF, typeCRootVecE_def, typeCRootVecF_def, hop_sub, hβ_sub,
        val_spRootVec, val_spRootVec]
      have hjc : j1 ≠ c1 := fun h ↦ hβj <| Fin.ext <| by
        have := Fin.ext_iff.mp h; dsimp [j1, c1] at this; simp only [typeCLeftEnd_val]; omega
      have hℓb1 : ℓ ≠ b1 := fun h ↦ by
        have := Fin.ext_iff.mp h; dsimp [b1] at this; have := Fin.le_def.mp hℓb; omega
      simp [sub_lie, lie_sub, Matrix.lie_single_single, hjc, hjc.symm, hℓb1, hℓb1.symm]
    rw [hbr0]
    exact (borelSubalgebra _ _).zero_mem

theorem negDeriv_typeC_long_stage1 (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {ℓ b : Fin n} (hℓb : ℓ ≤ b) (hb : b.1 < n - 1) :
    let D := typeCTriangularLieData n K
    let b1 : Fin n := ⟨b.1 + 1, by omega⟩
    let α_op : TypeCPosRoot n :=
      ⟨(ℓ, typeCRightEnd b1),
       ⟨typeCLeftEnd_le_typeCRightEnd ℓ b1,
        (typeCRightEnd_le_iff b1 ℓ).mpr (Nat.le_succ_of_le (Fin.le_def.mp hℓb))⟩⟩
    let α_top : TypeCPosRoot n := typeCHighestSubRoot ℓ
    let α_dst : TypeCPosRoot n :=
      ⟨(ℓ, typeCLeftEnd b),
       ⟨(typeCLeftEnd_le_iff _ _).mpr hℓb, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
    ∀ β : TypeCPosRoot n, (β = α_top ∨ (β.1.1 = ℓ ∧ β.1.2.1 < n - 1)) →
      negDeriv D (typeCRootVecE n K α_op) (MvPolynomial.X β) =
        (1 : K) • ((if β = α_top then 1 else 0 : ℕ) : K) • MvPolynomial.X α_dst := by
  intro D b1 α_op α_top α_dst β hβ
  have hℓ_lt_b1 : ℓ < b1 := Fin.lt_def.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hℓb))
  have hop_sub : typeCToSubgroup α_op = .positiveSum ℓ b1 hℓ_lt_b1 := by
    have hnb : ¬ ((typeCRightEnd b1).1 < n - 1) := by
      simp only [typeCRightEnd_val]; have := b1.isLt; omega
    have hnlong : (typeCRightEnd b1).1 ≠ 2 * n - 2 - ℓ.1 := by
      simp only [typeCRightEnd_val]; have := Fin.lt_def.mp hℓ_lt_b1; have := b1.isLt; omega
    rw [typeCToSubgroup_def, dite_eq_right hnb, dite_eq_right hnlong]
    congr 1
    exact Fin.ext (by dsimp [α_op]; simp only [typeCRightEnd_val]; have := b1.isLt; omega)
  rcases hβ with rfl | ⟨hβ1, hβ2⟩
  · rw [ite_eq_left rfl, Nat.cast_one, one_smul, ← typeCTriangularLieData_rootVecE]
    refine negDeriv_X_eq_smul_of_eq_smul_rootVecF D ?_
    have htop_sub : typeCToSubgroup α_top = .positiveLong ℓ := by
      have hnb : ¬ ((typeCRightEnd ℓ).1 < n - 1) := by
        simp only [typeCRightEnd_val]; have := ℓ.isLt; omega
      rw [show α_top = typeCHighestSubRoot ℓ from rfl, typeCToSubgroup_def,
        typeCHighestSubRoot_def, dite_eq_right hnb, dite_eq_left (by simp)]
    have hdst_sub : typeCToSubgroup α_dst = .difference ℓ b1 hℓ_lt_b1.ne := by
      have hb_end : (typeCLeftEnd b).1 < n - 1 := by simp [hb]
      rw [typeCToSubgroup_def, dite_eq_left hb_end]
      congr 1; exact Fin.ext (by simp [α_dst, b1])
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeCTriangularLieData_rootVecE,
      typeCTriangularLieData_rootVecF, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
      typeCRootVecF_def, typeCRootVecF_def, hop_sub, htop_sub, hdst_sub, one_smul, val_spRootVec,
      val_spRootVec, val_spRootVec]
    simp only [spRootOpposite_positiveLong, spRootOpposite_difference,
      RootSubgroupIndex.tangentMatrix_positiveSum, RootSubgroupIndex.tangentMatrix_negativeLong,
      RootSubgroupIndex.tangentMatrix_difference, add_lie, Matrix.lie_single_single,
      ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, hℓ_lt_b1.ne, hℓ_lt_b1.ne', mul_one]
    abel
  · have hβ_ne : β ≠ α_top := fun h ↦ by
      rw [h, typeCHighestSubRoot_snd, typeCRightEnd_val] at hβ2
      have := ℓ.isLt; omega
    rw [ite_eq_right hβ_ne, Nat.cast_zero, zero_smul, smul_zero, ← typeCTriangularLieData_rootVecE]
    refine negDeriv_X_eq_zero_of_mem_borel D ?_
    let c1 : Fin n := ⟨β.1.2.1 + 1, by omega⟩
    have hℓ_lt_c1 : ℓ < c1 := Fin.lt_def.mpr <| by
      have := hβ1 ▸ Fin.le_def.mp β.2.1; simp only [typeCLeftEnd_val] at this; dsimp [c1]; omega
    have hβ_sub : typeCToSubgroup β = .difference ℓ c1 hℓ_lt_c1.ne := by
      rw [typeCToSubgroup_def, dite_eq_left hβ2]
      rcases β with ⟨⟨β1, β2⟩, hβp⟩; dsimp only at hβ1 hβ2 c1 ⊢; subst hβ1; rfl
    let r₁ := typeCToSubgroup α_op
    let r₂ := spRootOpposite (typeCToSubgroup β)
    rw [typeCTriangularLieData_rootVecE, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
      typeCRootVecF_def]
    refine mem_borelSubalgebra_of_spWeight n K
      (μ := spRootFunctional n K r₁ + spRootFunctional n K r₂)
      (fun h ↦ lie_spDiagonalCartan_bracket_rootVec n K r₁ r₂ h) (Or.inr ⟨min b1 c1, ?_, ?_⟩)
    · have hv : (spRootFunctional n K r₁ + spRootFunctional n K r₂)
          (spCartanUnit n K (min b1 c1)) =
          (if b1 = min b1 c1 then 1 else 0) + (if c1 = min b1 c1 then 1 else 0) := by
        have hℓ_ne : ℓ ≠ min b1 c1 := (lt_min hℓ_lt_b1 hℓ_lt_c1).ne
        simp [r₁, r₂, hop_sub, hβ_sub, hℓ_ne]
      rw [hv]
      rcases min_choice b1 c1 with hmin | hmin <;> rw [hmin]
      · by_cases hbc : c1 = b1
        · rw [hbc]; right; norm_num
        · left; simp [hbc]
      · by_cases hbc : b1 = c1
        · rw [hbc]; right; norm_num
        · left; simp [hbc]
    · intro a ha
      have ha_b1 : b1 ≠ a := (lt_of_lt_of_le ha (min_le_left b1 c1)).ne'
      have ha_c1 : c1 ≠ a := (lt_of_lt_of_le ha (min_le_right b1 c1)).ne'
      simp [r₁, r₂, hop_sub, hβ_sub, ha_b1, ha_c1]

/-- Combinatorial weight function for Unified Stage 2 at `c` (`ℓ < c`). -/
def typeCStage2Weight {n : ℕ} (ℓ c : Fin n) (β : TypeCPosRoot n) : ℕ :=
  if β.1.1 = ℓ then
    if β.1.2.1 < n - 1 then
      if c.1 ≤ β.1.2.1 then 1 else 0
    else if β.1.2 = typeCRightEnd c then 2
    else 1
  else 0

theorem typeCStage2Weight_def {n : ℕ} (ℓ c : Fin n) (β : TypeCPosRoot n) :
    typeCStage2Weight ℓ c β =
      if β.1.1 = ℓ then
        if β.1.2.1 < n - 1 then
          if c.1 ≤ β.1.2.1 then 1 else 0
        else if β.1.2 = typeCRightEnd c then 2
        else 1
      else 0 :=
  id rfl

/-- Combinatorial target map for Unified Stage 2 at `c` (`ℓ < c`). -/
def typeCStage2NextClean {n : ℕ} {ℓ c : Fin n} (hℓc : ℓ < c)
    (β : TypeCPosRoot n) : TypeCPosRoot n :=
  if hb : β.1.2.1 < n - 1 then
    if hcb : c.1 ≤ β.1.2.1 then
      ⟨(c, β.1.2),
       ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; exact hcb,
        by simp only [Fin.le_def, typeCRightEnd_val]; have := c.isLt; omega⟩⟩
    else β
  else if β.1.2 = typeCRightEnd ℓ then
    ⟨(ℓ, typeCRightEnd c), ⟨typeCLeftEnd_le_typeCRightEnd ℓ c,
      (typeCRightEnd_le_iff c ℓ).mpr hℓc.le⟩⟩
  else if β.1.2 = typeCRightEnd c then
    typeCHighestSubRoot c
  else
    let d : Fin n := ⟨2 * n - 2 - β.1.2.1, by have := β.1.1.isLt; have := β.1.2.isLt; omega⟩
    ⟨(min c d, typeCRightEnd (max c d)),
     ⟨typeCLeftEnd_le_typeCRightEnd _ _, (typeCRightEnd_le_iff _ _).mpr min_le_max⟩⟩

theorem typeCStage2NextClean_def {n : ℕ} {ℓ c : Fin n} (hℓc : ℓ < c)
    (β : TypeCPosRoot n) :
    typeCStage2NextClean hℓc β =
      if hb : β.1.2.1 < n - 1 then
        if hcb : c.1 ≤ β.1.2.1 then
          ⟨(c, β.1.2),
           ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; exact hcb,
            by simp only [Fin.le_def, typeCRightEnd_val]; have := c.isLt; omega⟩⟩
        else β
      else if β.1.2 = typeCRightEnd ℓ then
        ⟨(ℓ, typeCRightEnd c), ⟨typeCLeftEnd_le_typeCRightEnd ℓ c,
          (typeCRightEnd_le_iff c ℓ).mpr hℓc.le⟩⟩
      else if β.1.2 = typeCRightEnd c then
        typeCHighestSubRoot c
      else
        let d : Fin n := ⟨2 * n - 2 - β.1.2.1, by have := β.1.1.isLt; have := β.1.2.isLt; omega⟩
        ⟨(min c d, typeCRightEnd (max c d)),
         ⟨typeCLeftEnd_le_typeCRightEnd _ _, (typeCRightEnd_le_iff _ _).mpr min_le_max⟩⟩ :=
  id rfl

theorem negDeriv_typeC_stage2 (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {ℓ c : Fin n} (hℓc : ℓ < c) :
    let D := typeCTriangularLieData n K
    let c0 : Fin n := ⟨c.1 - 1, by have := c.isLt; omega⟩
    let α_op : TypeCPosRoot n :=
      ⟨(ℓ, typeCLeftEnd c0),
       ⟨by simp only [Fin.le_def, typeCLeftEnd_val, c0]; have := Fin.lt_def.mp hℓc; omega,
        typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
    let w₂ := typeCStage2Weight ℓ c
    let next₂ := typeCStage2NextClean hℓc
    ∀ β : TypeCPosRoot n, ℓ ≤ β.1.1 →
      negDeriv D (typeCRootVecE n K α_op) (MvPolynomial.X β) =
        (-1 : K) • ((w₂ β : K) • MvPolynomial.X (next₂ β)) := by
  intro D c0 α_op w₂ next₂ β hβ1
  have hop_sub : typeCToSubgroup α_op = .difference ℓ c hℓc.ne := by
    have hc0_lt : (typeCLeftEnd c0).1 < n - 1 := by
      simp only [typeCLeftEnd_val, c0]; have := c.isLt; have := Fin.lt_def.mp hℓc; omega
    rw [typeCToSubgroup_def, dite_eq_left hc0_lt]
    congr 1
    exact Fin.ext (by simp only [α_op, typeCLeftEnd_val, c0]; have := Fin.lt_def.mp hℓc; omega)
  by_cases hu : β.1.1 = ℓ
  · by_cases hb : β.1.2.1 < n - 1
    · by_cases hcb : c.1 ≤ β.1.2.1
      · have hw : w₂ β = 1 := by simp [w₂, typeCStage2Weight, hu, hb, hcb]
        have hnx : next₂ β = ⟨(c, β.1.2),
            ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; exact hcb,
             by simp only [Fin.le_def, typeCRightEnd_val]; have := c.isLt; omega⟩⟩ := by
          simp [next₂, typeCStage2NextClean, hb, hcb]
        rw [hw, hnx, Nat.cast_one, one_smul, ← typeCTriangularLieData_rootVecE]
        refine negDeriv_X_eq_smul_of_eq_smul_rootVecF D ?_
        let b1 : Fin n := ⟨β.1.2.1 + 1, by omega⟩
        have hℓ_lt_b1 : ℓ < b1 :=
          Fin.lt_def.mpr (Nat.lt_succ_of_le ((Fin.le_def.mp hℓc.le).trans hcb))
        have hc_lt_b1 : c < b1 := Fin.lt_def.mpr (Nat.lt_succ_of_le hcb)
        have hβ_sub : typeCToSubgroup β = .difference ℓ b1 hℓ_lt_b1.ne := by
          rw [typeCToSubgroup_def, dite_eq_left hb]
          rcases β with ⟨⟨β1, β2⟩, hβp⟩; dsimp only at hu hb b1 ⊢; subst hu; rfl
        have hdst_sub : typeCToSubgroup ⟨(c, β.1.2),
            ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; exact hcb,
             by simp only [Fin.le_def, typeCRightEnd_val]; have := c.isLt; omega⟩⟩ =
            .difference c b1 hc_lt_b1.ne := by
          rw [typeCToSubgroup_def, dite_eq_left hb]
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeCTriangularLieData_rootVecE,
          typeCTriangularLieData_rootVecF, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
          typeCRootVecF_def, typeCRootVecF_def, hop_sub, hβ_sub, hdst_sub, val_spRootVec,
          val_spRootVec, val_spRootVec]
        simp only [spRootOpposite_difference, RootSubgroupIndex.tangentMatrix_difference, sub_lie,
          lie_sub, Matrix.lie_single_single, reduceCtorEq, ↓reduceIte, Sum.inl.injEq,
          Sum.inr.injEq, hc_lt_b1.ne, hc_lt_b1.ne', mul_one, neg_smul, one_smul]
        abel
      · have hw : w₂ β = 0 := by simp [w₂, typeCStage2Weight, hu, hb, hcb]
        rw [hw, Nat.cast_zero, zero_smul, smul_zero, ← typeCTriangularLieData_rootVecE]
        refine negDeriv_X_eq_zero_of_mem_borel D ?_
        let b1 : Fin n := ⟨β.1.2.1 + 1, by omega⟩
        have hℓ_lt_b1 : ℓ < b1 := Fin.lt_def.mpr <| by
          have := hu ▸ Fin.le_def.mp β.2.1; simp only [typeCLeftEnd_val] at this; dsimp [b1]; omega
        have hb1_le_c : b1 ≤ c := Fin.le_def.mpr (by dsimp [b1]; omega)
        have hβ_sub : typeCToSubgroup β = .difference ℓ b1 hℓ_lt_b1.ne := by
          rw [typeCToSubgroup_def, dite_eq_left hb]
          rcases β with ⟨⟨β1, β2⟩, hβp⟩; dsimp only at hu hb b1 ⊢; subst hu; rfl
        let r₁ := typeCToSubgroup α_op
        let r₂ := spRootOpposite (typeCToSubgroup β)
        rw [typeCTriangularLieData_rootVecE, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
          typeCRootVecF_def]
        refine mem_borelSubalgebra_of_spWeight n K
          (μ := spRootFunctional n K r₁ + spRootFunctional n K r₂)
          (fun h ↦ lie_spDiagonalCartan_bracket_rootVec n K r₁ r₂ h) ?_
        by_cases hb1c : b1 = c
        · left; ext z; simp [r₁, r₂, hop_sub, hβ_sub, hb1c]
        · right
          have hb1_lt_c : b1 < c := lt_of_le_of_ne hb1_le_c hb1c
          refine ⟨b1, Or.inl ?_, fun a ha ↦ ?_⟩
          · simp [r₁, r₂, hop_sub, hβ_sub, hb1_lt_c.ne']
          · have hca : c ≠ a := (lt_trans ha hb1_lt_c).ne'
            simp [r₁, r₂, hop_sub, hβ_sub, ha.ne', hca]
    · by_cases hlong : β.1.2 = typeCRightEnd ℓ
      · have hne_c : typeCRightEnd ℓ ≠ typeCRightEnd c := fun h ↦ by
          have := Fin.ext_iff.mp h; simp only [typeCRightEnd_val] at this
          have := Fin.lt_def.mp hℓc; have := c.isLt; omega
        have hw : w₂ β = 1 := by
          rw [show w₂ β = typeCStage2Weight ℓ c β from rfl, typeCStage2Weight, ite_eq_left hu,
            ite_eq_right hb, ite_eq_right (hlong ▸ hne_c)]
        have hnx : next₂ β = ⟨(ℓ, typeCRightEnd c),
            ⟨typeCLeftEnd_le_typeCRightEnd ℓ c, (typeCRightEnd_le_iff c ℓ).mpr hℓc.le⟩⟩ := by
          rw [show next₂ β = typeCStage2NextClean hℓc β from rfl, typeCStage2NextClean,
            dite_eq_right hb, ite_eq_left hlong]
        rw [hw, hnx, Nat.cast_one, one_smul, ← typeCTriangularLieData_rootVecE]
        refine negDeriv_X_eq_smul_of_eq_smul_rootVecF D ?_
        have hβ_sub : typeCToSubgroup β = .positiveLong ℓ := by
          rw [typeCToSubgroup_def, dite_eq_right hb,
            dite_eq_left (by rw [hlong, hu, typeCRightEnd_val])]
          exact congrArg RootSubgroupIndex.positiveLong hu
        have hdst_sub : typeCToSubgroup ⟨(ℓ, typeCRightEnd c),
            ⟨typeCLeftEnd_le_typeCRightEnd ℓ c, (typeCRightEnd_le_iff c ℓ).mpr hℓc.le⟩⟩ =
            .positiveSum ℓ c hℓc := by
          have hnb_c : ¬ ((typeCRightEnd c).1 < n - 1) := by
            simp only [typeCRightEnd_val]; have := c.isLt; omega
          have hnlong_c : (typeCRightEnd c).1 ≠ 2 * n - 2 - ℓ.1 := by
            simp only [typeCRightEnd_val]; have := Fin.lt_def.mp hℓc; have := c.isLt; omega
          rw [typeCToSubgroup_def, dite_eq_right hnb_c, dite_eq_right hnlong_c]
          congr 1; exact Fin.ext (by simp only [typeCRightEnd_val]; have := c.isLt; omega)
        apply Subtype.ext
        rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeCTriangularLieData_rootVecE,
          typeCTriangularLieData_rootVecF, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
          typeCRootVecF_def, typeCRootVecF_def, hop_sub, hβ_sub, hdst_sub, val_spRootVec,
          val_spRootVec, val_spRootVec]
        simp only [spRootOpposite_positiveLong, spRootOpposite_positiveSum,
          RootSubgroupIndex.tangentMatrix_difference, RootSubgroupIndex.tangentMatrix_negativeLong,
          RootSubgroupIndex.tangentMatrix_negativeSum, sub_lie, Matrix.lie_single_single,
          reduceCtorEq, ↓reduceIte, mul_one, neg_smul, one_smul]
        abel
      · by_cases hrc : β.1.2 = typeCRightEnd c
        · have hw : w₂ β = 2 := by
            rw [show w₂ β = typeCStage2Weight ℓ c β from rfl, typeCStage2Weight, ite_eq_left hu,
              ite_eq_right hb, ite_eq_left hrc]
          have hnx : next₂ β = typeCHighestSubRoot c := by
            rw [show next₂ β = typeCStage2NextClean hℓc β from rfl, typeCStage2NextClean,
              dite_eq_right hb, ite_eq_right hlong, ite_eq_left hrc]
          rw [hw, hnx, smul_smul, ← typeCTriangularLieData_rootVecE]
          refine negDeriv_X_eq_smul_of_eq_smul_rootVecF D ?_
          have hβ_sub : typeCToSubgroup β = .positiveSum ℓ c hℓc := by
            have hnlong_β : β.1.2.1 ≠ 2 * n - 2 - β.1.1.1 := by
              rw [hrc, hu, typeCRightEnd_val]; have := Fin.lt_def.mp hℓc; have := c.isLt; omega
            rw [typeCToSubgroup_def, dite_eq_right hb, dite_eq_right hnlong_β]
            rcases β with ⟨⟨β1, β2⟩, hβp⟩
            dsimp only at hu hrc ⊢
            subst hu; subst hrc
            congr 1
            exact Fin.ext (by simp only [typeCRightEnd_val]; have := c.isLt; omega)
          have hdst_sub : typeCToSubgroup (typeCHighestSubRoot c) = .positiveLong c := by
            have hnb_c : ¬ ((typeCRightEnd c).1 < n - 1) := by
              simp only [typeCRightEnd_val]; have := c.isLt; omega
            rw [typeCToSubgroup_def, typeCHighestSubRoot_def, dite_eq_right hnb_c,
              dite_eq_left (by simp)]
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeCTriangularLieData_rootVecE,
            typeCTriangularLieData_rootVecF, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
            typeCRootVecF_def, typeCRootVecF_def, hop_sub, hβ_sub, hdst_sub, val_spRootVec,
            val_spRootVec, val_spRootVec]
          simp only [spRootOpposite_positiveSum, spRootOpposite_positiveLong,
            RootSubgroupIndex.tangentMatrix_difference,
            RootSubgroupIndex.tangentMatrix_negativeSum,
            RootSubgroupIndex.tangentMatrix_negativeLong, sub_lie, lie_add,
            Matrix.lie_single_single, reduceCtorEq, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
            hℓc.ne, hℓc.ne', mul_one, Nat.cast_ofNat]
          ext a b
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
            Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          ring
        · have hw : w₂ β = 1 := by
            rw [show w₂ β = typeCStage2Weight ℓ c β from rfl, typeCStage2Weight, ite_eq_left hu,
              ite_eq_right hb, ite_eq_right hrc]
          let d : Fin n := ⟨2 * n - 2 - β.1.2.1, by have := β.1.1.isLt; have := β.1.2.isLt; omega⟩
          have hℓ_lt_d : ℓ < d := by
            have hle := hu ▸ Fin.le_def.mp β.2.2
            simp only [typeCRightEnd_val] at hle
            have hne_val : β.1.2.1 ≠ 2 * n - 2 - ℓ.1 := fun h ↦
              hlong (Fin.ext (by simp [h]))
            exact Fin.lt_def.mpr (by dsimp [d]; omega)
          have hdc : d ≠ c := fun h ↦ hrc <| Fin.ext <| by
            have := Fin.ext_iff.mp h; dsimp [d] at this
            simp only [typeCRightEnd_val]; have := β.1.2.isLt; omega
          have hmin_lt_max : min c d < max c d := by
            rcases lt_or_gt_of_ne hdc.symm with hlt | hgt
            · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
            · rwa [min_eq_right hgt.le, max_eq_left hgt.le]
          have hnx : next₂ β = ⟨(min c d, typeCRightEnd (max c d)),
              ⟨typeCLeftEnd_le_typeCRightEnd _ _, (typeCRightEnd_le_iff _ _).mpr min_le_max⟩⟩ := by
            rw [show next₂ β = typeCStage2NextClean hℓc β from rfl, typeCStage2NextClean,
              dite_eq_right hb, ite_eq_right hlong, ite_eq_right hrc]
          rw [hw, hnx, Nat.cast_one, one_smul, ← typeCTriangularLieData_rootVecE]
          refine negDeriv_X_eq_smul_of_eq_smul_rootVecF D ?_
          have hβ_sub : typeCToSubgroup β = .positiveSum ℓ d hℓ_lt_d := by
            have hnlong_β : β.1.2.1 ≠ 2 * n - 2 - β.1.1.1 := fun h ↦
              hlong (Fin.ext (by simp [hu ▸ h]))
            rw [typeCToSubgroup_def, dite_eq_right hb, dite_eq_right hnlong_β]
            rcases β with ⟨⟨β1, β2⟩, hβp⟩
            dsimp only at hu d ⊢
            subst hu; rfl
          have hdst_sub : typeCToSubgroup ⟨(min c d, typeCRightEnd (max c d)),
              ⟨typeCLeftEnd_le_typeCRightEnd _ _, (typeCRightEnd_le_iff _ _).mpr min_le_max⟩⟩ =
              .positiveSum (min c d) (max c d) hmin_lt_max := by
            have hnb_m : ¬ ((typeCRightEnd (max c d)).1 < n - 1) := by
              simp only [typeCRightEnd_val]; have := (max c d).isLt; omega
            have hnlong_m : (typeCRightEnd (max c d)).1 ≠ 2 * n - 2 - (min c d).1 := by
              simp only [typeCRightEnd_val]
              have := Fin.lt_def.mp hmin_lt_max; have := (max c d).isLt; omega
            rw [typeCToSubgroup_def, dite_eq_right hnb_m, dite_eq_right hnlong_m]
            congr 1
            exact Fin.ext (by simp only [typeCRightEnd_val]; have := (max c d).isLt; omega)
          apply Subtype.ext
          rw [LieSubalgebra.coe_bracket, SetLike.val_smul, typeCTriangularLieData_rootVecE,
            typeCTriangularLieData_rootVecF, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
            typeCRootVecF_def, typeCRootVecF_def, hop_sub, hβ_sub, hdst_sub, val_spRootVec,
            val_spRootVec, val_spRootVec]
          simp only [spRootOpposite_positiveSum, RootSubgroupIndex.tangentMatrix_difference,
            RootSubgroupIndex.tangentMatrix_negativeSum, sub_lie, lie_add,
            Matrix.lie_single_single, reduceCtorEq, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
            hℓ_lt_d.ne, hℓ_lt_d.ne', mul_one, neg_smul, one_smul]
          rcases lt_or_gt_of_ne hdc.symm with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]; abel
          · rw [min_eq_right hgt.le, max_eq_left hgt.le]; abel
  · have hw : w₂ β = 0 := by simp [w₂, typeCStage2Weight, hu]
    rw [hw, Nat.cast_zero, zero_smul, smul_zero, ← typeCTriangularLieData_rootVecE]
    refine negDeriv_X_eq_zero_of_mem_borel D ?_
    have hℓ_lt_u : ℓ < β.1.1 := lt_of_le_of_ne hβ1 (Ne.symm hu)
    let r₁ := typeCToSubgroup α_op
    let r₂ := spRootOpposite (typeCToSubgroup β)
    have hr₂_le : ∀ a : Fin n, a ≤ ℓ → spRootFunctional n K r₂ (spCartanUnit n K a) = 0 := by
      intro a ha
      have ha_lt_β1 : a < β.1.1 := lt_of_le_of_lt ha hℓ_lt_u
      dsimp only [r₂]
      rw [typeCToSubgroup_def]
      split_ifs with hb hlong
      · have ha_ne2 : (⟨β.1.2.1 + 1, by omega⟩ : Fin n) ≠ a := by
          intro h; have := Fin.ext_iff.mp h; dsimp at this
          have h1 := Fin.le_def.mp β.2.1; simp only [typeCLeftEnd_val] at this h1
          have := Fin.lt_def.mp ha_lt_β1; omega
        simp [ha_lt_β1.ne', ha_ne2]
      · simp [ha_lt_β1.ne']
      · have ha_ne2 : (⟨2 * n - 2 - β.1.2.1,
            by have := β.1.1.isLt; have := β.1.2.isLt; omega⟩ : Fin n) ≠ a := by
          intro h; have := Fin.ext_iff.mp h; dsimp at this
          have h2 := Fin.le_def.mp β.2.2; simp only [typeCRightEnd_val] at h2
          have := Fin.lt_def.mp ha_lt_β1; have := β.1.2.isLt; omega
        simp [ha_lt_β1.ne', ha_ne2]
    rw [typeCTriangularLieData_rootVecE, typeCTriangularLieData_rootVecF, typeCRootVecE_def,
      typeCRootVecF_def]
    refine mem_borelSubalgebra_of_spWeight n K
      (μ := spRootFunctional n K r₁ + spRootFunctional n K r₂)
      (fun h ↦ lie_spDiagonalCartan_bracket_rootVec n K r₁ r₂ h)
      (Or.inr ⟨ℓ, Or.inl ?_, fun a ha ↦ ?_⟩)
    · rw [LinearMap.add_apply, hr₂_le ℓ le_rfl, add_zero]
      simp [r₁, hop_sub, hℓc.ne']
    · rw [LinearMap.add_apply, hr₂_le a ha.le, add_zero]
      simp [r₁, hop_sub, ha.ne', (lt_trans ha hℓc).ne']

end SpDerivations

end Papers.arxiv_2401_01634
