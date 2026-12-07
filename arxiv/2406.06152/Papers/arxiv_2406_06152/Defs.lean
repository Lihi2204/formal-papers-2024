module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and $M^\natural$-Convex Sets (`arXiv:2406.06152`, Sections 2.1 & 2.3)

Formalizes the basic notation (Section 2.1) and structural properties of two-dimensional
$M^\natural$-convex sets (Section 2.3) from Bérczi and Mendoza-Cadena, *On the Complexity of
Inverse Bivariate Multi-unit Assignment Valuation Problems* (`arXiv:2406.06152`):

- Positive and negative support sets $\mathrm{supp}^+(x)$ and $\mathrm{supp}^-(x)$, characteristic
  vectors $\chi_i$ and $\chi_0$, the triangular domain $T_\Phi$, the union closure
  $\mathcal{H}^\cup$, and the $\ell_1$- and $\ell_\infty$-norm distances on functions
  $T_\Phi \to \mathbb{R}$.
- General $n$-dimensional and two-dimensional $M^\natural$-convex sets (`IsMNaturalConvexSet`,
  `IsMNaturalConvexSet2D`) and **Proposition 2.1** (`prop:sets_as_ineq`): a bounded set
  $S \subseteq \mathbb{Z}^2$ is $M^\natural$-convex if and only if it is represented by a system of
  six hexagon inequalities $\lambda_1 \le x^1 \le \mu_1$, $\lambda_2 \le x^2 \le \mu_2$,
  $\lambda_0 \le x^1 + x^2 \le \mu_0$.
- Tight hexagon bounds, the six hexagon vertices, the six edge lengths $\ell_{\mathrm{UH}}(S)$,
  $\ell_{\mathrm{LH}}(S)$, $\ell_{\mathrm{LV}}(S)$, $\ell_{\mathrm{RV}}(S)$,
  $\ell_{\mathrm{URD}}(S)$, $\ell_{\mathrm{LLD}}(S)$, the Otsuka–Shioura edge-length difference
  identity
  $\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) = \ell_{\mathrm{LV}}(S) - \ell_{\mathrm{RV}}(S)
    = \frac{1}{\sqrt{2}}(\ell_{\mathrm{URD}}(S) - \ell_{\mathrm{LLD}}(S))$,
  the classification of $M^\natural$-convex sets into positive-type, negative-type, and zero-type.
-/

public section

namespace Papers.arxiv_2406_06152

/-! ### Section 2.1: Basic Notation -/

/-- Set of positive coordinate indices $\mathrm{supp}^+(x) = \{i \in [n] \mid x^i > 0\}$. -/
def suppPos {n : ℕ} (x : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ 0 < x i

lemma suppPos_def {n : ℕ} (x : Fin n → ℤ) :
    suppPos x = Finset.univ.filter fun i ↦ 0 < x i := by rfl

@[simp] lemma mem_suppPos_iff {n : ℕ} {x : Fin n → ℤ} {i : Fin n} :
    i ∈ suppPos x ↔ 0 < x i := by
  simp [suppPos]

/-- Set of negative coordinate indices $\mathrm{supp}^-(x) = \{i \in [n] \mid x^i < 0\}$. -/
def suppNeg {n : ℕ} (x : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i < 0

lemma suppNeg_def {n : ℕ} (x : Fin n → ℤ) :
    suppNeg x = Finset.univ.filter fun i ↦ x i < 0 := by rfl

@[simp] lemma mem_suppNeg_iff {n : ℕ} {x : Fin n → ℤ} {i : Fin n} :
    i ∈ suppNeg x ↔ x i < 0 := by
  simp [suppNeg]

/-- Characteristic vector $\chi_i \in \{0, 1\}^n$ for $i = \mathrm{some}\, k \in [n]$, and the
all-zero vector $\chi_0 = 0$ for $i = \mathrm{none}$. -/
def charVec {n : ℕ} (i : Option (Fin n)) (j : Fin n) : ℤ :=
  match i with
  | none => 0
  | some k => if j = k then 1 else 0

@[simp] lemma charVec_none {n : ℕ} (j : Fin n) : charVec (none : Option (Fin n)) j = 0 := by rfl

@[simp] lemma charVec_some_apply {n : ℕ} (k j : Fin n) :
    charVec (some k) j = if j = k then 1 else 0 := by rfl

/-- Triangular grid domain $T_\Phi = \{x \in \mathbb{Z}_{\ge 0}^2 \mid x^1 + x^2 \le \Phi\}$
as a subset of $\mathbb{Z}^2$. -/
def triangleSet (Φ : ℤ) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ Φ}

lemma triangleSet_def (Φ : ℤ) :
    triangleSet Φ = {x : ℤ × ℤ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ Φ} := by rfl

@[simp] lemma mem_triangleSet_iff {Φ : ℤ} {x : ℤ × ℤ} :
    x ∈ triangleSet Φ ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ Φ := by rfl

/-- Triangular grid domain $T_\Phi = \{x \in \mathbb{Z}_{\ge 0}^2 \mid x^1 + x^2 \le \Phi\}$
as a finite set (`Finset (ℤ × ℤ)`). -/
def triangleGrid (Φ : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 0 Φ) ×ˢ (Finset.Icc 0 Φ)).filter fun x ↦ x.1 + x.2 ≤ Φ

lemma triangleGrid_def (Φ : ℤ) :
    triangleGrid Φ = ((Finset.Icc 0 Φ) ×ˢ (Finset.Icc 0 Φ)).filter fun x ↦ x.1 + x.2 ≤ Φ := by rfl

@[simp] lemma mem_triangleGrid_iff {Φ : ℤ} {x : ℤ × ℤ} :
    x ∈ triangleGrid Φ ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ Φ := by
  simp only [triangleGrid, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

@[simp] lemma coe_triangleGrid (Φ : ℤ) :
    (triangleGrid Φ : Set (ℤ × ℤ)) = triangleSet Φ := by
  ext x
  simp

lemma zero_mem_triangleGrid {Φ : ℤ} (hΦ : 0 ≤ Φ) : (0, 0) ∈ triangleGrid Φ := by
  simp [hΦ]

lemma triangleGrid_nonempty {Φ : ℤ} (hΦ : 0 ≤ Φ) : (triangleGrid Φ).Nonempty :=
  ⟨(0, 0), zero_mem_triangleGrid hΦ⟩

/-- Cardinality upper bound $|T_\Phi| \le (\Phi + 1)^2$ for $\Phi \ge 0$. -/
theorem card_triangleGrid_le_sq_succ (Φ : ℕ) :
    (triangleGrid (Φ : ℤ)).card ≤ (Φ + 1) ^ 2 := by
  have hsub : triangleGrid (Φ : ℤ) ⊆ Finset.Icc 0 (Φ : ℤ) ×ˢ Finset.Icc 0 (Φ : ℤ) :=
    Finset.filter_subset _ _
  calc (triangleGrid (Φ : ℤ)).card
      ≤ (Finset.Icc 0 (Φ : ℤ) ×ˢ Finset.Icc 0 (Φ : ℤ)).card := Finset.card_le_card hsub
    _ = (Finset.Icc 0 (Φ : ℤ)).card * (Finset.Icc 0 (Φ : ℤ)).card := Finset.card_product _ _
    _ = (Φ + 1) ^ 2 := by
        rw [Int.card_Icc]
        have h : ((Φ : ℤ) + 1 - 0).toNat = Φ + 1 := by omega
        rw [h, sq]

/-- Union closure $\mathcal{H}^\cup = \{\bigcup_{H \in \mathcal{H}'} H \mid
\mathcal{H}' \subseteq \mathcal{H}\}$ of a family of sets $\mathcal{H}$. -/
def unionClosure {α : Type*} (H : Set (Set α)) : Set (Set α) :=
  {S : Set α | ∃ H' ⊆ H, S = ⋃₀ H'}

lemma unionClosure_def {α : Type*} (H : Set (Set α)) :
    unionClosure H = {S : Set α | ∃ H' ⊆ H, S = ⋃₀ H'} := by rfl

@[simp] lemma mem_unionClosure_iff {α : Type*} {H : Set (Set α)} {S : Set α} :
    S ∈ unionClosure H ↔ ∃ H' ⊆ H, S = ⋃₀ H' := by rfl

/-- Finite union closure $\mathcal{H}^\cup$ of a finite family of `Finset`s. -/
def finsetUnionClosure {α : Type*} [DecidableEq α] (H : Finset (Finset α)) : Finset (Finset α) :=
  H.powerset.image fun H' ↦ H'.biUnion id

lemma finsetUnionClosure_def {α : Type*} [DecidableEq α] (H : Finset (Finset α)) :
    finsetUnionClosure H = H.powerset.image fun H' ↦ H'.biUnion id := by rfl

@[simp] lemma mem_finsetUnionClosure_iff {α : Type*} [DecidableEq α]
    {H : Finset (Finset α)} {S : Finset α} :
    S ∈ finsetUnionClosure H ↔ ∃ H' ⊆ H, H'.biUnion id = S := by
  simp [finsetUnionClosure]

/-- The $\ell_1$-norm distance $\|f - g\|_1 = \sum_{x \in T_\Phi} |f(x) - g(x)|$ on $T_\Phi$. -/
def l1Dist (Φ : ℤ) (f g : ℤ × ℤ → ℝ) : ℝ :=
  ∑ x ∈ triangleGrid Φ, |f x - g x|

lemma l1Dist_def (Φ : ℤ) (f g : ℤ × ℤ → ℝ) :
    l1Dist Φ f g = ∑ x ∈ triangleGrid Φ, |f x - g x| := by rfl

lemma l1Dist_comm (Φ : ℤ) (f g : ℤ × ℤ → ℝ) : l1Dist Φ f g = l1Dist Φ g f := by
  simp only [l1Dist, abs_sub_comm]

lemma l1Dist_nonneg (Φ : ℤ) (f g : ℤ × ℤ → ℝ) : 0 ≤ l1Dist Φ f g :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] lemma l1Dist_self (Φ : ℤ) (f : ℤ × ℤ → ℝ) : l1Dist Φ f f = 0 := by
  simp [l1Dist]

lemma l1Dist_eq_zero_iff (Φ : ℤ) (f g : ℤ × ℤ → ℝ) :
    l1Dist Φ f g = 0 ↔ ∀ x ∈ triangleGrid Φ, f x = g x := by
  rw [l1Dist, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero]

/-- The $\ell_\infty$-norm distance $\|f - g\|_\infty = \max_{x \in T_\Phi} |f(x) - g(x)|$
on $T_\Phi$ (0 when $T_\Phi$ is empty). -/
def linfDist (Φ : ℤ) (f g : ℤ × ℤ → ℝ) : ℝ :=
  if h : (triangleGrid Φ).Nonempty then
    (triangleGrid Φ).sup' h fun x ↦ |f x - g x|
  else 0

lemma linfDist_of_nonempty {Φ : ℤ} (h : (triangleGrid Φ).Nonempty) (f g : ℤ × ℤ → ℝ) :
    linfDist Φ f g = (triangleGrid Φ).sup' h fun x ↦ |f x - g x| := by
  simp [linfDist, h]

lemma linfDist_comm (Φ : ℤ) (f g : ℤ × ℤ → ℝ) : linfDist Φ f g = linfDist Φ g f := by
  unfold linfDist
  split_ifs with h
  · congr 1; ext x; exact abs_sub_comm (f x) (g x)
  · rfl

lemma abs_sub_le_linfDist {Φ : ℤ} {f g : ℤ × ℤ → ℝ} {x : ℤ × ℤ} (hx : x ∈ triangleGrid Φ) :
    |f x - g x| ≤ linfDist Φ f g := by
  rw [linfDist_of_nonempty ⟨x, hx⟩]
  exact Finset.le_sup' (fun y ↦ |f y - g y|) hx

lemma linfDist_le_iff {Φ : ℤ} (hΦ : 0 ≤ Φ) {f g : ℤ × ℤ → ℝ} {t : ℝ} :
    linfDist Φ f g ≤ t ↔ ∀ x ∈ triangleGrid Φ, |f x - g x| ≤ t := by
  rw [linfDist_of_nonempty (triangleGrid_nonempty hΦ), Finset.sup'_le_iff]

lemma linfDist_nonneg (Φ : ℤ) (f g : ℤ × ℤ → ℝ) : 0 ≤ linfDist Φ f g := by
  unfold linfDist
  split_ifs with h
  · obtain ⟨x, hx⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun y ↦ |f y - g y|) hx)
  · exact le_rfl

@[simp] lemma linfDist_self (Φ : ℤ) (f : ℤ × ℤ → ℝ) : linfDist Φ f f = 0 := by
  unfold linfDist
  split_ifs with h
  · refine le_antisymm (Finset.sup'_le h _ fun x _ ↦ by simp) ?_
    obtain ⟨x, hx⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun y : ℤ × ℤ ↦ |f y - f y|) hx)
  · rfl

lemma linfDist_eq_zero_iff {Φ : ℤ} (hΦ : 0 ≤ Φ) (f g : ℤ × ℤ → ℝ) :
    linfDist Φ f g = 0 ↔ ∀ x ∈ triangleGrid Φ, f x = g x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · have hle := abs_sub_le_linfDist (f := f) (g := g) hx
    rw [h] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · refine le_antisymm ?_ (linfDist_nonneg Φ f g)
    rw [linfDist_le_iff hΦ]
    intro x hx
    simp [h x hx]

/-! ### Section 2.3: $M^\natural$-Convex Sets and Hexagon Representation -/

/-- Exchange property defining an $M^\natural$-convex set $S \subseteq \mathbb{Z}^n$:
for every $x, y \in S$ and $i \in \mathrm{supp}^+(x - y)$, there exists
$j \in \mathrm{supp}^-(x - y) \cup \{0\}$ such that both $x - \chi_i + \chi_j \in S$ and
$y + \chi_i - \chi_j \in S$. -/
def IsMNaturalConvexSet {n : ℕ} (S : Set (Fin n → ℤ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ suppPos (x - y),
    ∃ j : Option (Fin n),
      (∀ k, j = some k → k ∈ suppNeg (x - y)) ∧
      (x - charVec (some i) + charVec j) ∈ S ∧
      (y + charVec (some i) - charVec j) ∈ S

lemma isMNaturalConvexSet_def {n : ℕ} (S : Set (Fin n → ℤ)) :
    IsMNaturalConvexSet S =
      (∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ suppPos (x - y),
        ∃ j : Option (Fin n),
          (∀ k, j = some k → k ∈ suppNeg (x - y)) ∧
          (x - charVec (some i) + charVec j) ∈ S ∧
          (y + charVec (some i) - charVec j) ∈ S) := by rfl

/-- Two-dimensional $M^\natural$-convex set $S \subseteq \mathbb{Z}^2$:
for every $x, y \in S$:
- if $x^1 > y^1$, either $(x^1 - 1, x^2) \in S$ and $(y^1 + 1, y^2) \in S$, or $x^2 < y^2$ with
  $(x^1 - 1, x^2 + 1) \in S$ and $(y^1 + 1, y^2 - 1) \in S$;
- if $x^2 > y^2$, either $(x^1, x^2 - 1) \in S$ and $(y^1, y^2 + 1) \in S$, or $x^1 < y^1$ with
  $(x^1 + 1, x^2 - 1) \in S$ and $(y^1 - 1, y^2 + 1) \in S$. -/
def IsMNaturalConvexSet2D (S : Set (ℤ × ℤ)) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, y.1 < x.1 →
    ((x.1 - 1, x.2) ∈ S ∧ (y.1 + 1, y.2) ∈ S) ∨
    (x.2 < y.2 ∧ (x.1 - 1, x.2 + 1) ∈ S ∧ (y.1 + 1, y.2 - 1) ∈ S)) ∧
  (∀ x ∈ S, ∀ y ∈ S, y.2 < x.2 →
    ((x.1, x.2 - 1) ∈ S ∧ (y.1, y.2 + 1) ∈ S) ∨
    (x.1 < y.1 ∧ (x.1 + 1, x.2 - 1) ∈ S ∧ (y.1 - 1, y.2 + 1) ∈ S))

lemma isMNaturalConvexSet2D_def (S : Set (ℤ × ℤ)) :
    IsMNaturalConvexSet2D S =
      ((∀ x ∈ S, ∀ y ∈ S, y.1 < x.1 →
        ((x.1 - 1, x.2) ∈ S ∧ (y.1 + 1, y.2) ∈ S) ∨
        (x.2 < y.2 ∧ (x.1 - 1, x.2 + 1) ∈ S ∧ (y.1 + 1, y.2 - 1) ∈ S)) ∧
      (∀ x ∈ S, ∀ y ∈ S, y.2 < x.2 →
        ((x.1, x.2 - 1) ∈ S ∧ (y.1, y.2 + 1) ∈ S) ∨
        (x.1 < y.1 ∧ (x.1 + 1, x.2 - 1) ∈ S ∧ (y.1 - 1, y.2 + 1) ∈ S))) := by rfl

/-- Canonical equivalence $(\mathrm{Fin}\, 2 \to \mathbb{Z}) \simeq \mathbb{Z} \times \mathbb{Z}$.
-/
def vec2EquivProd : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun v := (v 0, v 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv v := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

@[simp] lemma vec2EquivProd_apply (v : Fin 2 → ℤ) : vec2EquivProd v = (v 0, v 1) := by rfl

@[simp] lemma vec2EquivProd_symm_zero (p : ℤ × ℤ) : vec2EquivProd.symm p 0 = p.1 := by rfl

@[simp] lemma vec2EquivProd_symm_one (p : ℤ × ℤ) : vec2EquivProd.symm p 1 = p.2 := by rfl

/-- Equivalence between `IsMNaturalConvexSet2D S` on $\mathbb{Z} \times \mathbb{Z}$ and the
general $n$-dimensional definition `IsMNaturalConvexSet` for $n = 2$. -/
theorem isMNaturalConvexSet2D_iff_isMNaturalConvexSet (S : Set (ℤ × ℤ)) :
    IsMNaturalConvexSet2D S ↔ IsMNaturalConvexSet (vec2EquivProd ⁻¹' S) := by
  constructor
  · rintro ⟨h1, h2⟩ x hx y hy i hi
    rw [mem_suppPos_iff, Pi.sub_apply, sub_pos] at hi
    fin_cases i
    · rcases h1 (vec2EquivProd x) hx (vec2EquivProd y) hy hi with ⟨hx', hy'⟩ | ⟨hlt, hx', hy'⟩
      · refine ⟨none, by simp, ?_, ?_⟩
        · simpa [vec2EquivProd, charVec] using hx'
        · simpa [vec2EquivProd, charVec] using hy'
      · refine ⟨some 1, ?_, ?_, ?_⟩
        · intro k hk; cases hk; rw [mem_suppNeg_iff, Pi.sub_apply, sub_neg]; exact hlt
        · simpa [vec2EquivProd, charVec] using hx'
        · simpa [vec2EquivProd, charVec] using hy'
    · rcases h2 (vec2EquivProd x) hx (vec2EquivProd y) hy hi with ⟨hx', hy'⟩ | ⟨hlt, hx', hy'⟩
      · refine ⟨none, by simp, ?_, ?_⟩
        · simpa [vec2EquivProd, charVec] using hx'
        · simpa [vec2EquivProd, charVec] using hy'
      · refine ⟨some 0, ?_, ?_, ?_⟩
        · intro k hk; cases hk; rw [mem_suppNeg_iff, Pi.sub_apply, sub_neg]; exact hlt
        · simpa [vec2EquivProd, charVec] using hx'
        · simpa [vec2EquivProd, charVec] using hy'
  · intro h
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · have hi : (0 : Fin 2) ∈ suppPos (vec2EquivProd.symm x - vec2EquivProd.symm y) := by
        rw [mem_suppPos_iff, Pi.sub_apply, sub_pos]; exact hxy
      obtain ⟨j, hj, hx', hy'⟩ := h _ hx _ hy 0 hi
      cases j with
      | none =>
        left
        exact ⟨by simpa [vec2EquivProd, charVec] using hx',
          by simpa [vec2EquivProd, charVec] using hy'⟩
      | some k =>
        have hk := hj k rfl
        rw [mem_suppNeg_iff, Pi.sub_apply, sub_neg] at hk
        fin_cases k
        · exact absurd hk (not_lt_of_gt hxy)
        · right
          exact ⟨hk, by simpa [vec2EquivProd, charVec] using hx',
            by simpa [vec2EquivProd, charVec] using hy'⟩
    · have hi : (1 : Fin 2) ∈ suppPos (vec2EquivProd.symm x - vec2EquivProd.symm y) := by
        rw [mem_suppPos_iff, Pi.sub_apply, sub_pos]; exact hxy
      obtain ⟨j, hj, hx', hy'⟩ := h _ hx _ hy 1 hi
      cases j with
      | none =>
        left
        exact ⟨by simpa [vec2EquivProd, charVec] using hx',
          by simpa [vec2EquivProd, charVec] using hy'⟩
      | some k =>
        have hk := hj k rfl
        rw [mem_suppNeg_iff, Pi.sub_apply, sub_neg] at hk
        fin_cases k
        · right
          exact ⟨hk, by simpa [vec2EquivProd, charVec] using hx',
            by simpa [vec2EquivProd, charVec] using hy'⟩
        · exact absurd hk (not_lt_of_gt hxy)

/-- Parameter bundle $(\lambda_1, \mu_1, \lambda_2, \mu_2, \lambda_0, \mu_0) \in \mathbb{Z}^6$
for the inequality representation of a two-dimensional $M^\natural$-convex set
(Proposition 2.1). -/
@[ext]
structure HexagonBounds where
  /-- Lower bound $\lambda_1$ on $x^1$. -/
  lam1 : ℤ
  /-- Upper bound $\mu_1$ on $x^1$. -/
  mu1 : ℤ
  /-- Lower bound $\lambda_2$ on $x^2$. -/
  lam2 : ℤ
  /-- Upper bound $\mu_2$ on $x^2$. -/
  mu2 : ℤ
  /-- Lower bound $\lambda_0$ on $x^1 + x^2$. -/
  lam0 : ℤ
  /-- Upper bound $\mu_0$ on $x^1 + x^2$. -/
  mu0 : ℤ
  deriving DecidableEq, Repr

/-- Set of integer points defined by the six hexagon inequalities
$\lambda_1 \le x^1 \le \mu_1$, $\lambda_2 \le x^2 \le \mu_2$,
$\lambda_0 \le x^1 + x^2 \le \mu_0$. -/
def hexagonSet (b : HexagonBounds) : Set (ℤ × ℤ) :=
  {x : ℤ × ℤ |
    b.lam1 ≤ x.1 ∧ x.1 ≤ b.mu1 ∧
    b.lam2 ≤ x.2 ∧ x.2 ≤ b.mu2 ∧
    b.lam0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ b.mu0}

lemma hexagonSet_def (b : HexagonBounds) :
    hexagonSet b =
      {x : ℤ × ℤ |
        b.lam1 ≤ x.1 ∧ x.1 ≤ b.mu1 ∧
        b.lam2 ≤ x.2 ∧ x.2 ≤ b.mu2 ∧
        b.lam0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ b.mu0} := by rfl

@[simp] lemma mem_hexagonSet_iff {b : HexagonBounds} {x : ℤ × ℤ} :
    x ∈ hexagonSet b ↔
      b.lam1 ≤ x.1 ∧ x.1 ≤ b.mu1 ∧
      b.lam2 ≤ x.2 ∧ x.2 ≤ b.mu2 ∧
      b.lam0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ b.mu0 := by rfl

/-- Finite set of integer points defined by the six hexagon inequalities. -/
def hexagonFinset (b : HexagonBounds) : Finset (ℤ × ℤ) :=
  ((Finset.Icc b.lam1 b.mu1) ×ˢ (Finset.Icc b.lam2 b.mu2)).filter
    fun x ↦ b.lam0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ b.mu0

lemma hexagonFinset_def (b : HexagonBounds) :
    hexagonFinset b =
      ((Finset.Icc b.lam1 b.mu1) ×ˢ (Finset.Icc b.lam2 b.mu2)).filter
        fun x ↦ b.lam0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ b.mu0 := by rfl

@[simp] lemma mem_hexagonFinset_iff {b : HexagonBounds} {x : ℤ × ℤ} :
    x ∈ hexagonFinset b ↔
      b.lam1 ≤ x.1 ∧ x.1 ≤ b.mu1 ∧
      b.lam2 ≤ x.2 ∧ x.2 ≤ b.mu2 ∧
      b.lam0 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ b.mu0 := by
  simp only [hexagonFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  tauto

@[simp] lemma coe_hexagonFinset (b : HexagonBounds) :
    (hexagonFinset b : Set (ℤ × ℤ)) = hexagonSet b := by
  ext x
  rw [Finset.mem_coe, mem_hexagonFinset_iff (b := b), mem_hexagonSet_iff (b := b)]

theorem finite_hexagonSet (b : HexagonBounds) : (hexagonSet b).Finite := by
  rw [← coe_hexagonFinset b]
  exact Finset.finite_toSet (hexagonFinset b)

/-- Every set of the form `hexagonSet b` is $M^\natural$-convex (backward direction of
Proposition 2.1). -/
theorem isMNaturalConvexSet2D_hexagonSet (b : HexagonBounds) :
    IsMNaturalConvexSet2D (hexagonSet b) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · simp only [mem_hexagonSet_iff] at hx hy ⊢
    by_cases hsum : y.1 + y.2 < x.1 + x.2
    · left; omega
    · right; omega
  · simp only [mem_hexagonSet_iff] at hx hy ⊢
    by_cases hsum : y.1 + y.2 < x.1 + x.2
    · left; omega
    · right; omega

/-- Tightness condition on `b : HexagonBounds`: every bound is achieved by `hexagonSet b`, which
is equivalent to the standard tightness inequalities
$\lambda_1 \le \mu_1$, $\lambda_2 \le \mu_2$, $\lambda_1 + \lambda_2 \le \lambda_0$,
$\lambda_0 \le \lambda_1 + \mu_2$, $\lambda_0 \le \mu_1 + \lambda_2$,
$\lambda_1 + \mu_2 \le \mu_0$, $\mu_1 + \lambda_2 \le \mu_0$,
$\mu_0 \le \mu_1 + \mu_2$, and $\lambda_0 \le \mu_0$. -/
def IsTightHexagonBounds (b : HexagonBounds) : Prop :=
  b.lam1 ≤ b.mu1 ∧ b.lam2 ≤ b.mu2 ∧ b.lam0 ≤ b.mu0 ∧
  b.lam1 + b.lam2 ≤ b.lam0 ∧ b.lam0 ≤ b.lam1 + b.mu2 ∧ b.lam0 ≤ b.mu1 + b.lam2 ∧
  b.lam1 + b.mu2 ≤ b.mu0 ∧ b.mu1 + b.lam2 ≤ b.mu0 ∧ b.mu0 ≤ b.mu1 + b.mu2

lemma isTightHexagonBounds_def (b : HexagonBounds) :
    IsTightHexagonBounds b =
      (b.lam1 ≤ b.mu1 ∧ b.lam2 ≤ b.mu2 ∧ b.lam0 ≤ b.mu0 ∧
      b.lam1 + b.lam2 ≤ b.lam0 ∧ b.lam0 ≤ b.lam1 + b.mu2 ∧ b.lam0 ≤ b.mu1 + b.lam2 ∧
      b.lam1 + b.mu2 ≤ b.mu0 ∧ b.mu1 + b.lam2 ≤ b.mu0 ∧ b.mu0 ≤ b.mu1 + b.mu2) := by rfl

/-- Tight bounds $(\lambda_1, \mu_1, \lambda_2, \mu_2, \lambda_0, \mu_0)$ of a nonempty finite set
$S \subseteq \mathbb{Z}^2$ defined as the componentwise and coordinate-sum minima and maxima
(Section 2.3, line 194). -/
def tightBounds (S : Finset (ℤ × ℤ)) (hS : S.Nonempty) : HexagonBounds where
  lam1 := (S.image Prod.fst).min' (hS.image _)
  mu1 := (S.image Prod.fst).max' (hS.image _)
  lam2 := (S.image Prod.snd).min' (hS.image _)
  mu2 := (S.image Prod.snd).max' (hS.image _)
  lam0 := (S.image fun x ↦ x.1 + x.2).min' (hS.image _)
  mu0 := (S.image fun x ↦ x.1 + x.2).max' (hS.image _)

lemma mem_hexagonFinset_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty)
    {x : ℤ × ℤ} (hx : x ∈ S) : x ∈ hexagonFinset (tightBounds S hS) := by
  rw [mem_hexagonFinset_iff]
  refine ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx),
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx),
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx),
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx),
    Finset.min'_le _ _ (Finset.mem_image_of_mem (fun y : ℤ × ℤ ↦ y.1 + y.2) hx),
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun y : ℤ × ℤ ↦ y.1 + y.2) hx)⟩

lemma exists_lam1_of_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    ∃ x ∈ S, x.1 = (tightBounds S hS).lam1 := by
  simpa [tightBounds] using Finset.min'_mem (S.image Prod.fst) (hS.image _)

lemma exists_mu1_of_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    ∃ x ∈ S, x.1 = (tightBounds S hS).mu1 := by
  simpa [tightBounds] using Finset.max'_mem (S.image Prod.fst) (hS.image _)

lemma exists_lam2_of_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    ∃ x ∈ S, x.2 = (tightBounds S hS).lam2 := by
  simpa [tightBounds] using Finset.min'_mem (S.image Prod.snd) (hS.image _)

lemma exists_mu2_of_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    ∃ x ∈ S, x.2 = (tightBounds S hS).mu2 := by
  simpa [tightBounds] using Finset.max'_mem (S.image Prod.snd) (hS.image _)

lemma exists_lam0_of_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    ∃ x ∈ S, x.1 + x.2 = (tightBounds S hS).lam0 := by
  simpa [tightBounds] using Finset.min'_mem (S.image fun y : ℤ × ℤ ↦ y.1 + y.2) (hS.image _)

lemma exists_mu0_of_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    ∃ x ∈ S, x.1 + x.2 = (tightBounds S hS).mu0 := by
  simpa [tightBounds] using Finset.max'_mem (S.image fun y : ℤ × ℤ ↦ y.1 + y.2) (hS.image _)

theorem isTightHexagonBounds_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    IsTightHexagonBounds (tightBounds S hS) := by
  obtain ⟨x1, hx1, h1⟩ := exists_lam1_of_tightBounds hS
  obtain ⟨y1, hy1, h2⟩ := exists_mu1_of_tightBounds hS
  obtain ⟨x2, hx2, h3⟩ := exists_lam2_of_tightBounds hS
  obtain ⟨y2, hy2, h4⟩ := exists_mu2_of_tightBounds hS
  obtain ⟨x0, hx0, h5⟩ := exists_lam0_of_tightBounds hS
  obtain ⟨y0, hy0, h6⟩ := exists_mu0_of_tightBounds hS
  have m1 := mem_hexagonFinset_tightBounds hS hx1
  have m2 := mem_hexagonFinset_tightBounds hS hy1
  have m3 := mem_hexagonFinset_tightBounds hS hx2
  have m4 := mem_hexagonFinset_tightBounds hS hy2
  have m5 := mem_hexagonFinset_tightBounds hS hx0
  have m6 := mem_hexagonFinset_tightBounds hS hy0
  rw [mem_hexagonFinset_iff] at m1 m2 m3 m4 m5 m6
  rw [isTightHexagonBounds_def]
  omega

/-! #### Internal exchange lemmas for Proposition 2.1 -/

private lemma exists_fst_eq_of_between {S : Set (ℤ × ℤ)} (hS : IsMNaturalConvexSet2D S)
    {k : ℤ} {x y : ℤ × ℤ} (hx : x ∈ S) (hy : y ∈ S) (hxk : x.1 ≤ k) (hky : k ≤ y.1) :
    ∃ z ∈ S, z.1 = k := by
  suffices ∀ (d : ℕ) (y : ℤ × ℤ), y ∈ S → k ≤ y.1 → (y.1 - k).toNat = d → ∃ z ∈ S, z.1 = k by
    exact this (y.1 - k).toNat y hy hky rfl
  intro d
  induction d with
  | zero =>
    intro y hy hky hd
    exact ⟨y, hy, by omega⟩
  | succ d ih =>
    intro y hy hky hd
    have hxy : x.1 < y.1 := by omega
    rcases hS.1 y hy x hx hxy with ⟨hy', _⟩ | ⟨_, hy', _⟩
    · exact ih (y.1 - 1, y.2) hy' (by omega) (by omega)
    · exact ih (y.1 - 1, y.2 + 1) hy' (by omega) (by omega)

private lemma vertical_segment_mem {S : Set (ℤ × ℤ)} (hS : IsMNaturalConvexSet2D S)
    {k a b : ℤ} (ha : (k, a) ∈ S) (hb : (k, b) ∈ S) {c : ℤ} (hac : a ≤ c) (hcb : c ≤ b) :
    (k, c) ∈ S := by
  suffices ∀ (d : ℕ) (b : ℤ), (k, b) ∈ S → c ≤ b → (b - c).toNat = d → (k, c) ∈ S by
    exact this (b - c).toNat b hb hcb rfl
  intro d
  induction d with
  | zero =>
    intro b hb hcb hd
    have : b = c := by omega
    rwa [← this]
  | succ d ih =>
    intro b hb hcb hd
    have hab : a < b := by omega
    rcases hS.2 (k, b) hb (k, a) ha hab with ⟨hb', _⟩ | ⟨hlt, _, _⟩
    · exact ih (b - 1) hb' (by omega) (by omega)
    · exact absurd hlt (lt_irrefl k)

private lemma step_up_of_snd_gt {S : Set (ℤ × ℤ)} (hS : IsMNaturalConvexSet2D S)
    {k b : ℤ} (hkb : (k, b) ∈ S) (hnot : (k, b + 1) ∉ S)
    {u : ℤ × ℤ} (hu : u ∈ S) (hub : b < u.2) :
    u.1 < k ∧ (k - 1, b + 1) ∈ S := by
  suffices ∀ (d : ℕ) (u : ℤ × ℤ), u ∈ S → b < u.2 → (k - u.1).toNat = d →
      u.1 < k ∧ (k - 1, b + 1) ∈ S by
    exact this (k - u.1).toNat u hu hub rfl
  intro d
  induction d with
  | zero =>
    intro u hu hub hd
    have huk : k ≤ u.1 := by omega
    suffices ∀ (m : ℕ) (u : ℤ × ℤ), u ∈ S → b < u.2 → k ≤ u.1 → (u.1 - k).toNat = m →
        False by
      exact False.elim (this (u.1 - k).toNat u hu hub huk rfl)
    intro m
    induction m with
    | zero =>
      intro u hu hub huk hm
      have hu1 : u.1 = k := by omega
      have hu' : (k, u.2) ∈ S := by rwa [← hu1]
      exact hnot (vertical_segment_mem hS hkb hu' (by omega) (by omega))
    | succ m ihm =>
      intro u hu hub huk hm
      have hku : k < u.1 := by omega
      rcases hS.1 u hu (k, b) hkb hku with ⟨hu', _⟩ | ⟨hlt, _, _⟩
      · exact ihm (u.1 - 1, u.2) hu' hub (by omega) (by omega)
      · omega
  | succ d _ =>
    intro u hu hub _
    have hlt : u.1 < k := by omega
    rcases hS.2 u hu (k, b) hkb hub with ⟨_, hk'⟩ | ⟨_, _, hk'⟩
    · exact absurd hk' hnot
    · exact ⟨hlt, hk'⟩

private lemma step_down_of_snd_lt {S : Set (ℤ × ℤ)} (hS : IsMNaturalConvexSet2D S)
    {k a : ℤ} (hka : (k, a) ∈ S) (hnot : (k, a - 1) ∉ S)
    {u : ℤ × ℤ} (hu : u ∈ S) (hua : u.2 < a) :
    k < u.1 ∧ (k + 1, a - 1) ∈ S := by
  suffices ∀ (d : ℕ) (u : ℤ × ℤ), u ∈ S → u.2 < a → (u.1 - k).toNat = d →
      k < u.1 ∧ (k + 1, a - 1) ∈ S by
    exact this (u.1 - k).toNat u hu hua rfl
  intro d
  induction d with
  | zero =>
    intro u hu hua hd
    have huk : u.1 ≤ k := by omega
    suffices ∀ (m : ℕ) (u : ℤ × ℤ), u ∈ S → u.2 < a → u.1 ≤ k → (k - u.1).toNat = m →
        False by
      exact False.elim (this (k - u.1).toNat u hu hua huk rfl)
    intro m
    induction m with
    | zero =>
      intro u hu hua huk hm
      have hu1 : u.1 = k := by omega
      have hu' : (k, u.2) ∈ S := by rwa [← hu1]
      exact hnot (vertical_segment_mem hS hu' hka (by omega) (by omega))
    | succ m ihm =>
      intro u hu hua huk hm
      have hku : u.1 < k := by omega
      rcases hS.1 (k, a) hka u hu hku with ⟨_, hu'⟩ | ⟨hlt, _, _⟩
      · exact ihm (u.1 + 1, u.2) hu' hua (by omega) (by omega)
      · omega
  | succ d _ =>
    intro u hu hua _
    have hlt : k < u.1 := by omega
    rcases hS.2 (k, a) hka u hu hua with ⟨hk', _⟩ | ⟨_, hk', _⟩
    · exact absurd hk' hnot
    · exact ⟨hlt, hk'⟩

private lemma not_exists_sum_gt_of_max_snd {S : Set (ℤ × ℤ)} (hS : IsMNaturalConvexSet2D S)
    {k b : ℤ} (hkb : (k, b) ∈ S) (hnot : (k, b + 1) ∉ S)
    {u : ℤ × ℤ} (hu : u ∈ S) (hub : b < u.2)
    {v : ℤ × ℤ} (hv : v ∈ S) (hsum : k + b < v.1 + v.2) : False := by
  have hk_up : (k - 1, b + 1) ∈ S := (step_up_of_snd_gt hS hkb hnot hu hub).2
  suffices ∀ (d : ℕ) (v : ℤ × ℤ), v ∈ S → k + b < v.1 + v.2 →
      (v.1 - k).natAbs + (v.2 - b).natAbs = d → False by
    exact this ((v.1 - k).natAbs + (v.2 - b).natAbs) v hv hsum rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hv hsum hd
    by_cases hv2 : b < v.2
    · have hvk : v.1 < k := (step_up_of_snd_gt hS hkb hnot hv hv2).1
      rcases hS.2 v hv (k, b) hkb hv2 with ⟨_, hk'⟩ | ⟨_, hv', _⟩
      · exact hnot hk'
      · exact ih (((v.1 + 1) - k).natAbs + ((v.2 - 1) - b).natAbs) (by omega)
          (v.1 + 1, v.2 - 1) hv' (by omega) rfl
    · have hvk : k < v.1 := by omega
      by_cases hv2_eq : v.2 = b
      · have hkp1 : (k + 1, b) ∈ S := by
          rcases hS.1 v hv (k, b) hkb hvk with ⟨_, hk'⟩ | ⟨hlt, _, _⟩
          · exact hk'
          · omega
        rcases hS.1 (k + 1, b) hkp1 (k - 1, b + 1) hk_up (by omega) with ⟨_, hk'⟩ | ⟨_, hk', _⟩
        · exact hnot (by simpa using hk')
        · exact hnot (by simpa using hk')
      · rcases hS.1 v hv (k, b) hkb hvk with ⟨hv', hk'⟩ | ⟨_, hv', _⟩
        · by_cases hsum' : k + b < (v.1 - 1) + v.2
          · exact ih (((v.1 - 1) - k).natAbs + (v.2 - b).natAbs) (by omega)
              (v.1 - 1, v.2) hv' hsum' rfl
          · have hkp1 : (k + 1, b) ∈ S := hk'
            rcases hS.1 (k + 1, b) hkp1 (k - 1, b + 1) hk_up (by omega) with
              ⟨_, hk''⟩ | ⟨_, hk'', _⟩
            · exact hnot (by simpa using hk'')
            · exact hnot (by simpa using hk'')
        · exact ih (((v.1 - 1) - k).natAbs + ((v.2 + 1) - b).natAbs) (by omega)
            (v.1 - 1, v.2 + 1) hv' (by omega) rfl

private lemma not_exists_sum_lt_of_min_snd {S : Set (ℤ × ℤ)} (hS : IsMNaturalConvexSet2D S)
    {k a : ℤ} (hka : (k, a) ∈ S) (hnot : (k, a - 1) ∉ S)
    {u : ℤ × ℤ} (hu : u ∈ S) (hua : u.2 < a)
    {v : ℤ × ℤ} (hv : v ∈ S) (hsum : v.1 + v.2 < k + a) : False := by
  have hk_dn : (k + 1, a - 1) ∈ S := (step_down_of_snd_lt hS hka hnot hu hua).2
  suffices ∀ (d : ℕ) (v : ℤ × ℤ), v ∈ S → v.1 + v.2 < k + a →
      (v.1 - k).natAbs + (v.2 - a).natAbs = d → False by
    exact this ((v.1 - k).natAbs + (v.2 - a).natAbs) v hv hsum rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hv hsum hd
    by_cases hv2 : v.2 < a
    · have hvk : k < v.1 := (step_down_of_snd_lt hS hka hnot hv hv2).1
      rcases hS.2 (k, a) hka v hv hv2 with ⟨hk', _⟩ | ⟨_, _, hv'⟩
      · exact hnot hk'
      · exact ih (((v.1 - 1) - k).natAbs + ((v.2 + 1) - a).natAbs) (by omega)
          (v.1 - 1, v.2 + 1) hv' (by omega) rfl
    · have hvk : v.1 < k := by omega
      by_cases hv2_eq : v.2 = a
      · have hkm1 : (k - 1, a) ∈ S := by
          rcases hS.1 (k, a) hka v hv hvk with ⟨hk', _⟩ | ⟨hlt, _, _⟩
          · exact hk'
          · omega
        rcases hS.1 (k + 1, a - 1) hk_dn (k - 1, a) hkm1 (by omega) with ⟨hk', _⟩ | ⟨_, _, hk'⟩
        · exact hnot (by simpa using hk')
        · exact hnot (by simpa using hk')
      · rcases hS.1 (k, a) hka v hv hvk with ⟨hk', hv'⟩ | ⟨_, _, hv'⟩
        · by_cases hsum' : (v.1 + 1) + v.2 < k + a
          · exact ih (((v.1 + 1) - k).natAbs + (v.2 - a).natAbs) (by omega)
              (v.1 + 1, v.2) hv' hsum' rfl
          · have hkm1 : (k - 1, a) ∈ S := hk'
            rcases hS.1 (k + 1, a - 1) hk_dn (k - 1, a) hkm1 (by omega) with
              ⟨hk'', _⟩ | ⟨_, _, hk''⟩
            · exact hnot (by simpa using hk'')
            · exact hnot (by simpa using hk'')
        · exact ih (((v.1 + 1) - k).natAbs + ((v.2 - 1) - a).natAbs) (by omega)
            (v.1 + 1, v.2 - 1) hv' (by omega) rfl

/-- For a nonempty finite $M^\natural$-convex set $S \subseteq \mathbb{Z}^2$, $S$ coincides with
the hexagon inequality set defined by its tight bounds (forward direction of Proposition 2.1). -/
theorem eq_hexagonFinset_tightBounds {S : Finset (ℤ × ℤ)} (hS : S.Nonempty)
    (hconv : IsMNaturalConvexSet2D (S : Set (ℤ × ℤ))) :
    S = hexagonFinset (tightBounds S hS) := by
  ext z
  refine ⟨mem_hexagonFinset_tightBounds hS, fun hz ↦ ?_⟩
  rw [mem_hexagonFinset_iff] at hz
  obtain ⟨x1, hx1, h1⟩ := exists_lam1_of_tightBounds hS
  obtain ⟨y1, hy1, h2⟩ := exists_mu1_of_tightBounds hS
  obtain ⟨x2, hx2, h3⟩ := exists_lam2_of_tightBounds hS
  obtain ⟨y2, hy2, h4⟩ := exists_mu2_of_tightBounds hS
  obtain ⟨x0, hx0, h5⟩ := exists_lam0_of_tightBounds hS
  obtain ⟨y0, hy0, h6⟩ := exists_mu0_of_tightBounds hS
  obtain ⟨w, hw, hw1⟩ := exists_fst_eq_of_between hconv hx1 hy1
    (by omega : x1.1 ≤ z.1) (by omega : z.1 ≤ y1.1)
  let Sz := S.filter fun p ↦ p.1 = z.1
  have hSz : Sz.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hw1⟩⟩
  obtain ⟨bmax, hbmax_eq⟩ : ∃ bmax, (Sz.image Prod.snd).max' (hSz.image _) = bmax := ⟨_, rfl⟩
  obtain ⟨amin, hamin_eq⟩ : ∃ amin, (Sz.image Prod.snd).min' (hSz.image _) = amin := ⟨_, rfl⟩
  have hbmax_mem : (z.1, bmax) ∈ S := by
    have hmem_img : bmax ∈ Sz.image Prod.snd :=
      hbmax_eq ▸ Finset.max'_mem (Sz.image Prod.snd) (hSz.image _)
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp hmem_img
    obtain ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp
    rwa [← hp1, ← hp2]
  have hamin_mem : (z.1, amin) ∈ S := by
    have hmem_img : amin ∈ Sz.image Prod.snd :=
      hamin_eq ▸ Finset.min'_mem (Sz.image Prod.snd) (hSz.image _)
    obtain ⟨p, hp, hp2⟩ := Finset.mem_image.mp hmem_img
    obtain ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp
    rwa [← hp1, ← hp2]
  have hbmax_not : (z.1, bmax + 1) ∉ (S : Set (ℤ × ℤ)) := by
    intro hmem
    have hSz_mem : (z.1, bmax + 1) ∈ Sz := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    have hle : bmax + 1 ≤ bmax :=
      hbmax_eq ▸ Finset.le_max' (Sz.image Prod.snd) (bmax + 1)
        (Finset.mem_image_of_mem Prod.snd hSz_mem)
    omega
  have hamin_not : (z.1, amin - 1) ∉ (S : Set (ℤ × ℤ)) := by
    intro hmem
    have hSz_mem : (z.1, amin - 1) ∈ Sz := Finset.mem_filter.mpr ⟨hmem, rfl⟩
    have hle : amin ≤ amin - 1 :=
      hamin_eq ▸ Finset.min'_le (Sz.image Prod.snd) (amin - 1)
        (Finset.mem_image_of_mem Prod.snd hSz_mem)
    omega
  have hle_bmax : z.2 ≤ bmax := by
    by_contra hlt
    push Not at hlt
    exact not_exists_sum_gt_of_max_snd hconv hbmax_mem hbmax_not
      hy2 (by omega : bmax < y2.2) hy0 (by omega : z.1 + bmax < y0.1 + y0.2)
  have hamin_le : amin ≤ z.2 := by
    by_contra hlt
    push Not at hlt
    exact not_exists_sum_lt_of_min_snd hconv hamin_mem hamin_not
      hx2 (by omega : x2.2 < amin) hx0 (by omega : x0.1 + x0.2 < z.1 + amin)
  exact vertical_segment_mem hconv hamin_mem hbmax_mem hamin_le hle_bmax

/-- **Proposition 2.1** (`prop:sets_as_ineq`, cited from Otsuka–Shioura 2023 Proposition 2.3):
A finite (bounded) set $S \subseteq \mathbb{Z}^2$ is $M^\natural$-convex if and only if it can be
represented by a system of inequalities of the form
$S = \{x \in \mathbb{Z}^2 \mid \lambda_1 \le x^1 \le \mu_1,\, \lambda_2 \le x^2 \le \mu_2,\,
\lambda_0 \le x^1 + x^2 \le \mu_0\}$. -/
theorem isMNaturalConvexSet2D_iff_exists_hexagonBounds {S : Set (ℤ × ℤ)} (hfin : S.Finite) :
    IsMNaturalConvexSet2D S ↔ ∃ b : HexagonBounds, S = hexagonSet b := by
  refine ⟨fun hconv ↦ ?_, ?_⟩
  · by_cases hne : S.Nonempty
    · let Sfin := hfin.toFinset
      have hSfin_ne : Sfin.Nonempty := hfin.toFinset_nonempty.mpr hne
      have hconv' : IsMNaturalConvexSet2D (Sfin : Set (ℤ × ℤ)) := by
        simpa [Sfin] using hconv
      refine ⟨tightBounds Sfin hSfin_ne, ?_⟩
      have heq := congrArg (fun T : Finset (ℤ × ℤ) ↦ (T : Set (ℤ × ℤ)))
        (eq_hexagonFinset_tightBounds hSfin_ne hconv')
      simpa [Sfin] using heq
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨⟨1, 0, 1, 0, 1, 0⟩, ?_⟩
      ext x
      simp only [hne, Set.mem_empty_iff_false, mem_hexagonSet_iff, false_iff]
      omega
  · rintro ⟨b, rfl⟩
    exact isMNaturalConvexSet2D_hexagonSet b

/-- Real embedding $\mathbb{Z} \times \mathbb{Z} \to \mathbb{R} \times \mathbb{R}$. -/
def intProdToReal (x : ℤ × ℤ) : ℝ × ℝ := ((x.1 : ℝ), (x.2 : ℝ))

@[simp] lemma intProdToReal_fst (x : ℤ × ℤ) : (intProdToReal x).1 = (x.1 : ℝ) := by rfl
@[simp] lemma intProdToReal_snd (x : ℤ × ℤ) : (intProdToReal x).2 = (x.2 : ℝ) := by rfl

/-- Real hexagon polyhedron in $\mathbb{R}^2$ cut out by the six inequalities of `b`. -/
def realHexagonSet (b : HexagonBounds) : Set (ℝ × ℝ) :=
  {x : ℝ × ℝ |
    (b.lam1 : ℝ) ≤ x.1 ∧ x.1 ≤ (b.mu1 : ℝ) ∧
    (b.lam2 : ℝ) ≤ x.2 ∧ x.2 ≤ (b.mu2 : ℝ) ∧
    (b.lam0 : ℝ) ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ (b.mu0 : ℝ)}

theorem convex_realHexagonSet (b : HexagonBounds) : Convex ℝ (realHexagonSet b) := by
  rintro x ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ y ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ a c ha hc hac
  have h_eq (v : ℝ) : a * v + c * v = v := by rw [← add_mul, hac, one_mul]
  change (b.lam1 : ℝ) ≤ a * x.1 + c * y.1 ∧ a * x.1 + c * y.1 ≤ (b.mu1 : ℝ) ∧
    (b.lam2 : ℝ) ≤ a * x.2 + c * y.2 ∧ a * x.2 + c * y.2 ≤ (b.mu2 : ℝ) ∧
    (b.lam0 : ℝ) ≤ (a * x.1 + c * y.1) + (a * x.2 + c * y.2) ∧
    (a * x.1 + c * y.1) + (a * x.2 + c * y.2) ≤ (b.mu0 : ℝ)
  refine ⟨by nlinarith [h_eq b.lam1], by nlinarith [h_eq b.mu1],
    by nlinarith [h_eq b.lam2], by nlinarith [h_eq b.mu2],
    by nlinarith [h_eq b.lam0], by nlinarith [h_eq b.mu0]⟩

/-- For any `S = hexagonSet b`, the integer points of the convex hull $\mathrm{conv}(S)$
coincide with $S$: $\mathrm{conv}(S) \cap \mathbb{Z}^2 = S$ (Section 2.3, line 194). -/
theorem conv_inter_int_eq_self (b : HexagonBounds) :
    {x : ℤ × ℤ | intProdToReal x ∈ convexHull ℝ (intProdToReal '' hexagonSet b)} =
      hexagonSet b := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_convexHull ℝ _ ⟨x, hx, rfl⟩⟩
  have hsub : intProdToReal '' hexagonSet b ⊆ realHexagonSet b := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_hexagonSet_iff] at hy
    dsimp [realHexagonSet, intProdToReal]
    exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2.1,
      by exact_mod_cast hy.2.2.1, by exact_mod_cast hy.2.2.2.1,
      by exact_mod_cast hy.2.2.2.2.1, by exact_mod_cast hy.2.2.2.2.2⟩
  have hx' : intProdToReal x ∈ realHexagonSet b :=
    convexHull_min hsub (convex_realHexagonSet b) hx
  dsimp [realHexagonSet, intProdToReal] at hx'
  rw [mem_hexagonSet_iff]
  exact ⟨by exact_mod_cast hx'.1, by exact_mod_cast hx'.2.1,
    by exact_mod_cast hx'.2.2.1, by exact_mod_cast hx'.2.2.2.1,
    by exact_mod_cast hx'.2.2.2.2.1, by exact_mod_cast hx'.2.2.2.2.2⟩

/-- The six vertices of a hexagon with tight bounds `b` (Section 2.3, line 196):
$(\lambda_1, \mu_2)$, $(\mu_0 - \mu_2, \mu_2)$, $(\mu_1, \mu_0 - \mu_1)$,
$(\mu_1, \lambda_2)$, $(\lambda_0 - \lambda_2, \lambda_2)$,
$(\lambda_1, \lambda_0 - \lambda_1)$. -/
def HexagonBounds.vertices (b : HexagonBounds) : Fin 6 → ℤ × ℤ
  | 0 => (b.lam1, b.mu2)
  | 1 => (b.mu0 - b.mu2, b.mu2)
  | 2 => (b.mu1, b.mu0 - b.mu1)
  | 3 => (b.mu1, b.lam2)
  | 4 => (b.lam0 - b.lam2, b.lam2)
  | 5 => (b.lam1, b.lam0 - b.lam1)

/-- Under tight bounds, all six vertices belong to `hexagonSet b`. -/
theorem vertices_mem_hexagonSet {b : HexagonBounds} (hb : IsTightHexagonBounds b) (i : Fin 6) :
    b.vertices i ∈ hexagonSet b := by
  rw [isTightHexagonBounds_def] at hb
  fin_cases i <;> simp only [HexagonBounds.vertices, mem_hexagonSet_iff] <;> omega

theorem vertices_mem_hexagonFinset {b : HexagonBounds} (hb : IsTightHexagonBounds b) (i : Fin 6) :
    b.vertices i ∈ hexagonFinset b := by
  rw [mem_hexagonFinset_iff, ← mem_hexagonSet_iff]
  exact vertices_mem_hexagonSet hb i

/-! ### Edge Lengths and Type Classification (Section 2.3, lines 199–235) -/

/-- Upper-horizontal edge length $\ell_{\mathrm{UH}}(S) = (\mu_0 - \mu_2) - \lambda_1$. -/
noncomputable def HexagonBounds.lenUH (b : HexagonBounds) : ℝ :=
  (((b.mu0 - b.mu2) - b.lam1 : ℤ) : ℝ)

/-- Lower-horizontal edge length $\ell_{\mathrm{LH}}(S) = \mu_1 - (\lambda_0 - \lambda_2)$. -/
noncomputable def HexagonBounds.lenLH (b : HexagonBounds) : ℝ :=
  ((b.mu1 - (b.lam0 - b.lam2) : ℤ) : ℝ)

/-- Left-vertical edge length $\ell_{\mathrm{LV}}(S) = \mu_2 - (\lambda_0 - \lambda_1)$. -/
noncomputable def HexagonBounds.lenLV (b : HexagonBounds) : ℝ :=
  ((b.mu2 - (b.lam0 - b.lam1) : ℤ) : ℝ)

/-- Right-vertical edge length $\ell_{\mathrm{RV}}(S) = (\mu_0 - \mu_1) - \lambda_2$. -/
noncomputable def HexagonBounds.lenRV (b : HexagonBounds) : ℝ :=
  (((b.mu0 - b.mu1) - b.lam2 : ℤ) : ℝ)

/-- Upper-right-diagonal edge length
$\ell_{\mathrm{URD}}(S) = \sqrt{2}(\mu_1 - (\mu_0 - \mu_2))$. -/
noncomputable def HexagonBounds.lenURD (b : HexagonBounds) : ℝ :=
  Real.sqrt 2 * ((b.mu1 - (b.mu0 - b.mu2) : ℤ) : ℝ)

/-- Lower-left-diagonal edge length
$\ell_{\mathrm{LLD}}(S) = \sqrt{2}((\lambda_0 - \lambda_2) - \lambda_1)$. -/
noncomputable def HexagonBounds.lenLLD (b : HexagonBounds) : ℝ :=
  Real.sqrt 2 * (((b.lam0 - b.lam2) - b.lam1 : ℤ) : ℝ)

/-- Integer type index $\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) =
(\mu_1 - (\lambda_0 - \lambda_2)) - ((\mu_0 - \mu_2) - \lambda_1) \in \mathbb{Z}$. -/
def HexagonBounds.typeIndex (b : HexagonBounds) : ℤ :=
  (b.mu1 - (b.lam0 - b.lam2)) - ((b.mu0 - b.mu2) - b.lam1)

lemma HexagonBounds.typeIndex_def (b : HexagonBounds) :
    b.typeIndex = (b.mu1 - (b.lam0 - b.lam2)) - ((b.mu0 - b.mu2) - b.lam1) := by rfl

@[simp] lemma HexagonBounds.lenLH_sub_lenUH (b : HexagonBounds) :
    b.lenLH - b.lenUH = (b.typeIndex : ℝ) := by
  simp only [lenLH, lenUH, typeIndex_def b, Int.cast_sub]

@[simp] lemma HexagonBounds.lenLV_sub_lenRV (b : HexagonBounds) :
    b.lenLV - b.lenRV = (b.typeIndex : ℝ) := by
  simp only [lenLV, lenRV, typeIndex_def b, Int.cast_sub]
  ring

/-- The Otsuka–Shioura edge-length difference identity (Section 2.3, line 234):
$\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) = \ell_{\mathrm{LV}}(S) - \ell_{\mathrm{RV}}(S)
  = \frac{1}{\sqrt{2}}(\ell_{\mathrm{URD}}(S) - \ell_{\mathrm{LLD}}(S))$. -/
theorem HexagonBounds.edge_length_diff_eq (b : HexagonBounds) :
    b.lenLH - b.lenUH = b.lenLV - b.lenRV ∧
    b.lenLV - b.lenRV = (1 / Real.sqrt 2) * (b.lenURD - b.lenLLD) := by
  refine ⟨by rw [lenLH_sub_lenUH, lenLV_sub_lenRV], ?_⟩
  rw [lenLV_sub_lenRV]
  unfold lenURD lenLLD typeIndex
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [← mul_sub, ← mul_assoc, one_div_mul_cancel hsqrt, one_mul]
  push_cast
  ring

/-- Positive-type hexagon bounds: $\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) > 0$. -/
def HexagonBounds.IsPositiveType (b : HexagonBounds) : Prop :=
  0 < b.lenLH - b.lenUH

/-- Negative-type hexagon bounds: $\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) < 0$. -/
def HexagonBounds.IsNegativeType (b : HexagonBounds) : Prop :=
  b.lenLH - b.lenUH < 0

/-- Zero-type hexagon bounds: $\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) = 0$. -/
def HexagonBounds.IsZeroType (b : HexagonBounds) : Prop :=
  b.lenLH - b.lenUH = 0

/-- Positive- or zero-type hexagon bounds:
$\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) \ge 0$. -/
def HexagonBounds.IsNonnegType (b : HexagonBounds) : Prop :=
  0 ≤ b.lenLH - b.lenUH

@[simp] lemma HexagonBounds.isPositiveType_iff (b : HexagonBounds) :
    b.IsPositiveType ↔ 0 < b.typeIndex := by
  rw [IsPositiveType, lenLH_sub_lenUH b, Int.cast_pos]

@[simp] lemma HexagonBounds.isNegativeType_iff (b : HexagonBounds) :
    b.IsNegativeType ↔ b.typeIndex < 0 := by
  rw [IsNegativeType, lenLH_sub_lenUH b, Int.cast_lt_zero]

@[simp] lemma HexagonBounds.isZeroType_iff (b : HexagonBounds) :
    b.IsZeroType ↔ b.typeIndex = 0 := by
  rw [IsZeroType, lenLH_sub_lenUH b, Int.cast_eq_zero]

@[simp] lemma HexagonBounds.isNonnegType_iff (b : HexagonBounds) :
    b.IsNonnegType ↔ 0 ≤ b.typeIndex := by
  rw [IsNonnegType, lenLH_sub_lenUH b]
  exact_mod_cast Iff.rfl

lemma HexagonBounds.isNonnegType_iff_positive_or_zero (b : HexagonBounds) :
    b.IsNonnegType ↔ b.IsPositiveType ∨ b.IsZeroType := by
  simp only [isNonnegType_iff b, isPositiveType_iff b, isZeroType_iff b]
  omega

/-- Edge lengths and type index of a nonempty finite set $S \subseteq \mathbb{Z}^2$ via its tight
bounds (0 when $S = \emptyset$). -/
def setTypeIndex (S : Finset (ℤ × ℤ)) : ℤ :=
  if hS : S.Nonempty then (tightBounds S hS).typeIndex else 0

/-- Upper-horizontal edge length $\ell_{\mathrm{UH}}(S)$ of a finite set $S$ (0 when empty). -/
noncomputable def setLenUH (S : Finset (ℤ × ℤ)) : ℝ :=
  if hS : S.Nonempty then (tightBounds S hS).lenUH else 0

/-- Lower-horizontal edge length $\ell_{\mathrm{LH}}(S)$ of a finite set $S$ (0 when empty). -/
noncomputable def setLenLH (S : Finset (ℤ × ℤ)) : ℝ :=
  if hS : S.Nonempty then (tightBounds S hS).lenLH else 0

/-- Left-vertical edge length $\ell_{\mathrm{LV}}(S)$ of a finite set $S$ (0 when empty). -/
noncomputable def setLenLV (S : Finset (ℤ × ℤ)) : ℝ :=
  if hS : S.Nonempty then (tightBounds S hS).lenLV else 0

/-- Right-vertical edge length $\ell_{\mathrm{RV}}(S)$ of a finite set $S$ (0 when empty). -/
noncomputable def setLenRV (S : Finset (ℤ × ℤ)) : ℝ :=
  if hS : S.Nonempty then (tightBounds S hS).lenRV else 0

/-- Upper-right-diagonal edge length $\ell_{\mathrm{URD}}(S)$ of a finite set $S$ (0 when empty). -/
noncomputable def setLenURD (S : Finset (ℤ × ℤ)) : ℝ :=
  if hS : S.Nonempty then (tightBounds S hS).lenURD else 0

/-- Lower-left-diagonal edge length $\ell_{\mathrm{LLD}}(S)$ of a finite set $S$ (0 when empty). -/
noncomputable def setLenLLD (S : Finset (ℤ × ℤ)) : ℝ :=
  if hS : S.Nonempty then (tightBounds S hS).lenLLD else 0

@[simp] lemma setLenLH_sub_setLenUH (S : Finset (ℤ × ℤ)) :
    setLenLH S - setLenUH S = (setTypeIndex S : ℝ) := by
  unfold setLenLH setLenUH setTypeIndex
  split_ifs with hS <;> simp

@[simp] lemma setLenLV_sub_setLenRV (S : Finset (ℤ × ℤ)) :
    setLenLV S - setLenRV S = (setTypeIndex S : ℝ) := by
  unfold setLenLV setLenRV setTypeIndex
  split_ifs with hS <;> simp

theorem set_edge_length_diff_eq (S : Finset (ℤ × ℤ)) :
    setLenLH S - setLenUH S = setLenLV S - setLenRV S ∧
    setLenLV S - setLenRV S = (1 / Real.sqrt 2) * (setLenURD S - setLenLLD S) := by
  unfold setLenLH setLenUH setLenLV setLenRV setLenURD setLenLLD
  split_ifs with hS
  · exact (tightBounds S hS).edge_length_diff_eq
  · simp

/-- Positive-type finite set $S \subseteq \mathbb{Z}^2$:
$\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) > 0$. -/
def IsPositiveTypeSet (S : Finset (ℤ × ℤ)) : Prop :=
  0 < setLenLH S - setLenUH S

/-- Negative-type finite set $S \subseteq \mathbb{Z}^2$:
$\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) < 0$. -/
def IsNegativeTypeSet (S : Finset (ℤ × ℤ)) : Prop :=
  setLenLH S - setLenUH S < 0

/-- Zero-type finite set $S \subseteq \mathbb{Z}^2$:
$\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) = 0$. -/
def IsZeroTypeSet (S : Finset (ℤ × ℤ)) : Prop :=
  setLenLH S - setLenUH S = 0

/-- Positive- or zero-type finite set $S \subseteq \mathbb{Z}^2$:
$\ell_{\mathrm{LH}}(S) - \ell_{\mathrm{UH}}(S) \ge 0$. -/
def IsNonnegTypeSet (S : Finset (ℤ × ℤ)) : Prop :=
  0 ≤ setLenLH S - setLenUH S

@[simp] lemma isPositiveTypeSet_iff (S : Finset (ℤ × ℤ)) :
    IsPositiveTypeSet S ↔ 0 < setTypeIndex S := by
  simp [IsPositiveTypeSet]

@[simp] lemma isNegativeTypeSet_iff (S : Finset (ℤ × ℤ)) :
    IsNegativeTypeSet S ↔ setTypeIndex S < 0 := by
  simp [IsNegativeTypeSet]

@[simp] lemma isZeroTypeSet_iff (S : Finset (ℤ × ℤ)) :
    IsZeroTypeSet S ↔ setTypeIndex S = 0 := by
  simp [IsZeroTypeSet]

@[simp] lemma isNonnegTypeSet_iff (S : Finset (ℤ × ℤ)) :
    IsNonnegTypeSet S ↔ 0 ≤ setTypeIndex S := by
  simp [IsNonnegTypeSet]

lemma isNonnegTypeSet_iff_positive_or_zero (S : Finset (ℤ × ℤ)) :
    IsNonnegTypeSet S ↔ IsPositiveTypeSet S ∨ IsZeroTypeSet S := by
  simp only [isNonnegTypeSet_iff, isPositiveTypeSet_iff, isZeroTypeSet_iff]
  omega

/-! ### Unit Triangles and Two-Dimensional $M^\natural$-Convex Sets -/

/-- Lower-left unit triangle $\triangle^\nabla(a, b) = \{(a, b), (a + 1, b), (a, b + 1)\}$. -/
def lowerTri (a b : ℤ) : Finset (ℤ × ℤ) :=
  {(a, b), (a + 1, b), (a, b + 1)}

/-- Upper-right unit triangle
$\triangle^\Delta(a, b) = \{(a + 1, b + 1), (a + 1, b), (a, b + 1)\}$. -/
def upperTri (a b : ℤ) : Finset (ℤ × ℤ) :=
  {(a + 1, b + 1), (a + 1, b), (a, b + 1)}

@[simp] lemma lowerTri_subset_iff {S : Finset (ℤ × ℤ)} {a b : ℤ} :
    lowerTri a b ⊆ S ↔ (a, b) ∈ S ∧ (a + 1, b) ∈ S ∧ (a, b + 1) ∈ S := by
  simp [lowerTri, Finset.insert_subset_iff]

@[simp] lemma upperTri_subset_iff {S : Finset (ℤ × ℤ)} {a b : ℤ} :
    upperTri a b ⊆ S ↔ (a + 1, b + 1) ∈ S ∧ (a + 1, b) ∈ S ∧ (a, b + 1) ∈ S := by
  simp [upperTri, Finset.insert_subset_iff]

lemma lowerTri_subset_hexagonFinset_iff {b : HexagonBounds} {x y : ℤ} :
    lowerTri x y ⊆ hexagonFinset b ↔
      b.lam1 ≤ x ∧ x ≤ b.mu1 - 1 ∧
      b.lam2 ≤ y ∧ y ≤ b.mu2 - 1 ∧
      b.lam0 ≤ x + y ∧ x + y ≤ b.mu0 - 1 := by
  rw [lowerTri_subset_iff, mem_hexagonFinset_iff, mem_hexagonFinset_iff, mem_hexagonFinset_iff]
  omega

lemma upperTri_subset_hexagonFinset_iff {b : HexagonBounds} {x y : ℤ} :
    upperTri x y ⊆ hexagonFinset b ↔
      b.lam1 ≤ x ∧ x ≤ b.mu1 - 1 ∧
      b.lam2 ≤ y ∧ y ≤ b.mu2 - 1 ∧
      b.lam0 - 1 ≤ x + y ∧ x + y ≤ b.mu0 - 2 := by
  rw [upperTri_subset_iff, mem_hexagonFinset_iff, mem_hexagonFinset_iff, mem_hexagonFinset_iff]
  omega

/-- A finite set $S \subseteq \mathbb{Z}^2$ is two-dimensional if it contains at least one
elementary unit triangle $\triangle^\nabla(a, b)$ or $\triangle^\Delta(a, b)$ (equivalently, its
affine hull in $\mathbb{R}^2$ is two-dimensional). -/
def IsTwoDimensional (S : Finset (ℤ × ℤ)) : Prop :=
  ∃ a b : ℤ, lowerTri a b ⊆ S ∨ upperTri a b ⊆ S

lemma isTwoDimensional_def (S : Finset (ℤ × ℤ)) :
    IsTwoDimensional S = (∃ a b : ℤ, lowerTri a b ⊆ S ∨ upperTri a b ⊆ S) := by rfl

lemma IsTwoDimensional.nonempty {S : Finset (ℤ × ℤ)} (h : IsTwoDimensional S) : S.Nonempty := by
  obtain ⟨a, b, h1 | h2⟩ := h
  · exact ⟨(a, b), (lowerTri_subset_iff.mp h1).1⟩
  · exact ⟨(a + 1, b + 1), (upperTri_subset_iff.mp h2).1⟩

/-- For tight hexagon bounds `b`, `hexagonFinset b` is two-dimensional if and only if
$\lambda_1 < \mu_1$, $\lambda_2 < \mu_2$, and $\lambda_0 < \mu_0$. -/
theorem isTwoDimensional_hexagonFinset_iff {b : HexagonBounds} (hb : IsTightHexagonBounds b) :
    IsTwoDimensional (hexagonFinset b) ↔
      b.lam1 < b.mu1 ∧ b.lam2 < b.mu2 ∧ b.lam0 < b.mu0 := by
  rw [isTightHexagonBounds_def] at hb
  refine ⟨?_, fun ⟨h1, h2, h0⟩ ↦ ?_⟩
  · rintro ⟨x, y, h | h⟩
    · rw [lowerTri_subset_hexagonFinset_iff] at h; omega
    · rw [upperTri_subset_hexagonFinset_iff] at h; omega
  · by_cases hcase : b.lam0 ≤ b.lam1 + b.lam2
    · refine ⟨b.lam1, b.lam2, Or.inl ?_⟩
      rw [lowerTri_subset_hexagonFinset_iff]; omega
    · refine ⟨b.lam1, b.lam0 - 1 - b.lam1, Or.inr ?_⟩
      rw [upperTri_subset_hexagonFinset_iff]; omega

theorem tightBounds_hexagonFinset {b : HexagonBounds} (hb : IsTightHexagonBounds b) :
    ∃ hne : (hexagonFinset b).Nonempty, tightBounds (hexagonFinset b) hne = b := by
  have hne : (hexagonFinset b).Nonempty := ⟨b.vertices 0, vertices_mem_hexagonFinset hb 0⟩
  refine ⟨hne, ?_⟩
  have h0 := vertices_mem_hexagonFinset hb 0
  have h1 := vertices_mem_hexagonFinset hb 1
  have h2 := vertices_mem_hexagonFinset hb 2
  have h3 := vertices_mem_hexagonFinset hb 3
  have h4 := vertices_mem_hexagonFinset hb 4
  ext
  · refine le_antisymm ?_ ?_
    · have := Finset.min'_le ((hexagonFinset b).image Prod.fst) (b.vertices 0).1
        (Finset.mem_image_of_mem Prod.fst h0)
      simpa [tightBounds, HexagonBounds.vertices] using this
    · simp only [tightBounds, Finset.le_min'_iff, Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩; exact (mem_hexagonFinset_iff.mp hx).1
  · refine le_antisymm ?_ ?_
    · simp only [tightBounds, Finset.max'_le_iff, Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩; exact (mem_hexagonFinset_iff.mp hx).2.1
    · have := Finset.le_max' ((hexagonFinset b).image Prod.fst) (b.vertices 2).1
        (Finset.mem_image_of_mem Prod.fst h2)
      simpa [tightBounds, HexagonBounds.vertices] using this
  · refine le_antisymm ?_ ?_
    · have := Finset.min'_le ((hexagonFinset b).image Prod.snd) (b.vertices 3).2
        (Finset.mem_image_of_mem Prod.snd h3)
      simpa [tightBounds, HexagonBounds.vertices] using this
    · simp only [tightBounds, Finset.le_min'_iff, Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩; exact (mem_hexagonFinset_iff.mp hx).2.2.1
  · refine le_antisymm ?_ ?_
    · simp only [tightBounds, Finset.max'_le_iff, Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩; exact (mem_hexagonFinset_iff.mp hx).2.2.2.1
    · have := Finset.le_max' ((hexagonFinset b).image Prod.snd) (b.vertices 0).2
        (Finset.mem_image_of_mem Prod.snd h0)
      simpa [tightBounds, HexagonBounds.vertices] using this
  · refine le_antisymm ?_ ?_
    · have := Finset.min'_le ((hexagonFinset b).image fun x ↦ x.1 + x.2)
        ((b.vertices 4).1 + (b.vertices 4).2)
        (Finset.mem_image_of_mem (fun x : ℤ × ℤ ↦ x.1 + x.2) h4)
      simpa [tightBounds, HexagonBounds.vertices] using this
    · simp only [tightBounds, Finset.le_min'_iff, Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩; exact (mem_hexagonFinset_iff.mp hx).2.2.2.2.1
  · refine le_antisymm ?_ ?_
    · simp only [tightBounds, Finset.max'_le_iff, Finset.mem_image]
      rintro _ ⟨x, hx, rfl⟩; exact (mem_hexagonFinset_iff.mp hx).2.2.2.2.2
    · have := Finset.le_max' ((hexagonFinset b).image fun x ↦ x.1 + x.2)
        ((b.vertices 1).1 + (b.vertices 1).2)
        (Finset.mem_image_of_mem (fun x : ℤ × ℤ ↦ x.1 + x.2) h1)
      simpa [tightBounds, HexagonBounds.vertices] using this

@[simp] lemma setTypeIndex_hexagonFinset {b : HexagonBounds} (hb : IsTightHexagonBounds b) :
    setTypeIndex (hexagonFinset b) = b.typeIndex := by
  obtain ⟨hne, htb⟩ := tightBounds_hexagonFinset hb
  simp [setTypeIndex, hne, htb]

lemma isTightHexagonBounds_triangleGrid {Φ : ℤ} (hΦ : 0 ≤ Φ) :
    IsTightHexagonBounds ⟨0, Φ, 0, Φ, 0, Φ⟩ := by
  dsimp [IsTightHexagonBounds]
  omega

@[simp] lemma hexagonFinset_triangleBounds (Φ : ℤ) :
    hexagonFinset ⟨0, Φ, 0, Φ, 0, Φ⟩ = triangleGrid Φ := by
  ext x
  simp only [mem_hexagonFinset_iff, mem_triangleGrid_iff]
  omega

@[simp] lemma setTypeIndex_triangleGrid {Φ : ℤ} (hΦ : 0 ≤ Φ) :
    setTypeIndex (triangleGrid Φ) = Φ := by
  rw [← hexagonFinset_triangleBounds Φ,
    setTypeIndex_hexagonFinset (isTightHexagonBounds_triangleGrid hΦ)]
  simp [HexagonBounds.typeIndex]

theorem isPositiveTypeSet_triangleGrid {Φ : ℤ} (hΦ : 0 < Φ) :
    IsPositiveTypeSet (triangleGrid Φ) := by
  rw [isPositiveTypeSet_iff, setTypeIndex_triangleGrid hΦ.le]
  exact hΦ

end Papers.arxiv_2406_06152
