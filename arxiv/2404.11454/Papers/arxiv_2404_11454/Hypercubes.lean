module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panna Gehér, Arsenii Sagdeev, Géza Tóth,
   "Canonical theorems in geometric Ramsey theory", arXiv:2404.11454,
   https://arxiv.org/abs/2404.11454, DOI: https://doi.org/10.5070/c65465673. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.GeometricRamsey

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Canonical Ramsey Theory for Hypercubes

Formalization of Section 2.2 (`Hypercubes -- proof of Theorem 4`: `\label{Prop1}`, and
`\label{cube}`) and Cheng--Xu's square theorem of
Panna Gehér, Arsenii Sagdeev, and Géza Tóth, *Canonical theorems in geometric Ramsey theory*
(`arXiv:2404.11454`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_11454.iteratedProdDim`, `Papers.arxiv_2404_11454.iteratedProdSet`:
  iterated Euclidean Cartesian products $A_1 \times \cdots \times A_m \subset \mathbb{R}^N$.
* `Papers.arxiv_2404_11454.simplexProd_ramseyArrow`,
  `Papers.arxiv_2404_11454.hypercube_ramseyArrow_two`: Proposition 3, showing
  $S_{n_1}(2) \times \cdots \times S_{n_m}(2) \xrightarrow{r} I^m(2)$ and
  $I^n(1) \xrightarrow{r} I^m(2)$.
* `Papers.arxiv_2404_11454.simplexPower_canonicalRamseyArrow_step`,
  `Papers.arxiv_2404_11454.hypercube_canonicalRamseyArrow_base`: Proposition 2,
  showing $S_d^m(2) \to_{\mathbf{MR}} (I(2), I^m(2))$ for $d > 4^m$ and
  $I^n(1) \to_{\mathbf{MR}} (I(2), I^m(2))$.
* `hypercube_asymmetric_canonical_ramsey`: Proposition 1, showing $I^n(1) \to_{\mathbf{MR}}
  (I^k(2^k), I^m(2^k))$.
* `Papers.arxiv_2404_11454.hypercube_canonical_ramsey_pow`,
  `Papers.arxiv_2404_11454.hypercube_canonical_ramsey_inv_pow`,
  `Papers.arxiv_2404_11454.hypercube_canonical_ramsey`,
  `Papers.arxiv_2404_11454.hypercube_canonical_ramsey_scaled`,
  `Papers.arxiv_2404_11454.unitSquare_canonical_ramsey`: Theorem 4
  $\mathbb{R}^n \to_{\mathbf{MR}} I^m(1)$ (and $\mathbb{R}^n \to_{\mathbf{MR}} I^m(a)$ for $a > 0$)
  and Cheng--Xu Theorem 3 for $I^2(1)$.
* `Papers.arxiv_2404_11454.hypercube_canonical_ramsey_three_witness`: concrete intended-domain
  witness for $I^3(1)$.

## Source correspondence

Corresponds to Sections 1 and 2.2 of `arXiv:2404.11454`
(`geher_sagdeev_toth_canonical_theorems_in_geometric_ramsey_theory.tex`):
* `\label{Prop3}`: `Papers.arxiv_2404_11454.simplexProd_ramseyArrow`,
  `Papers.arxiv_2404_11454.hypercube_ramseyArrow_two`.
* `\label{Prop2}`: `Papers.arxiv_2404_11454.simplexPower_canonicalRamseyArrow_step`,
  `Papers.arxiv_2404_11454.hypercube_canonicalRamseyArrow_base`.
* `\label{Prop1}`: `Papers.arxiv_2404_11454.hypercube_asymmetric_canonical_ramsey`.
* `\label{cube}`: `Papers.arxiv_2404_11454.hypercube_canonical_ramsey_pow`,
  `Papers.arxiv_2404_11454.hypercube_canonical_ramsey_inv_pow`,
  `Papers.arxiv_2404_11454.hypercube_canonical_ramsey`,
  `Papers.arxiv_2404_11454.hypercube_canonical_ramsey_scaled`.
* `\label{I2}`: `Papers.arxiv_2404_11454.unitSquare_canonical_ramsey`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11454

open Set

/-! ### 1. Metric and Scaling Helpers -/

section MetricHelpers

private lemma isIsometricCopy_range_of_dist_eq {ι X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : ι → X} {g : ι → Y} (hf : Function.Injective f)
    (hd : ∀ i j, dist (f i) (f j) = dist (g i) (g j)) :
    Metric.IsIsometricCopy (Set.range f) (Set.range g) := by
  have hg : Function.Injective g := fun i j hij ↦
    hf (dist_eq_zero.mp (by rw [hd, hij, dist_self]))
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  rw [Metric.isIsometricCopy_iff_dist]
  refine ⟨e, e.bijective, fun x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := x.2; obtain ⟨j, hj⟩ := y.2
  have hxi : (Equiv.ofInjective f hf).symm x = i :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext hi.symm)
  have hyj : (Equiv.ofInjective f hf).symm y = j :=
    (Equiv.ofInjective f hf).symm_apply_eq.mpr (Subtype.ext hj.symm)
  simp only [e, Equiv.trans_apply, hxi, hyj, Equiv.ofInjective_apply, Subtype.dist_eq,
    ← hi, ← hj, (hd i j).symm]

private lemma isIsometricCopy_image_of_scale_map {X₁ X₂ Y₁ Y₂ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂] {c : ℝ} {f : X₁ → X₂}
    (hfinj : Function.Injective f) (hf : ∀ x₁ x₂, dist (f x₁) (f x₂) = c * dist x₁ x₂)
    {g : Y₁ → Y₂} (hginj : Function.Injective g)
    (hg : ∀ y₁ y₂, dist (g y₁) (g y₂) = c * dist y₁ y₂) {A : Set X₁} {B : Set Y₁}
    (hAB : Metric.IsIsometricCopy A B) : Metric.IsIsometricCopy (f '' A) (g '' B) := by
  rw [Metric.isIsometricCopy_iff_dist] at hAB ⊢
  obtain ⟨φ, hφb, hφd⟩ := hAB
  let eX := Equiv.Set.image f A hfinj
  let eY := Equiv.Set.image g B hginj
  refine ⟨fun x ↦ eY (φ (eX.symm x)),
    eY.bijective.comp (hφb.comp eX.symm.bijective), fun x₁ x₂ ↦ ?_⟩
  have hx₁ : f (eX.symm x₁).1 = x₁.1 := congrArg Subtype.val (eX.apply_symm_apply x₁)
  have hx₂ : f (eX.symm x₂).1 = x₂.1 := congrArg Subtype.val (eX.apply_symm_apply x₂)
  have hd := hφd (eX.symm x₁) (eX.symm x₂)
  simp only [eY, Equiv.Set.image_apply, Subtype.dist_eq, hg] at hd ⊢
  rw [hd, ← hx₁, ← hx₂, hf]

private lemma isIsometricCopy_of_scale {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {s : ℝ} (hs : 0 < s)
    {A : Set X} {B : Set Y} (hAB : Metric.IsIsometricCopy A B) :
    Metric.IsIsometricCopy ((fun x : X ↦ s • x) '' A) ((fun y : Y ↦ s • y) '' B) :=
  isIsometricCopy_image_of_scale_map
    (smul_right_injective X hs.ne') (fun x₁ x₂ ↦ by rw [dist_smul₀, Real.norm_of_nonneg hs.le])
    (smul_right_injective Y hs.ne') (fun y₁ y₂ ↦ by rw [dist_smul₀, Real.norm_of_nonneg hs.le]) hAB

private lemma hasCanonicalRamseyArrow_of_scale {X Y Z : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] {s : ℝ} (hs : 0 < s) {C : Set X} {A : Set Y} {B : Set Z}
    (h : Metric.HasCanonicalRamseyArrow C A B) :
    Metric.HasCanonicalRamseyArrow ((fun x : X ↦ s • x) '' C)
      ((fun y : Y ↦ s • y) '' A) ((fun z : Z ↦ s • z) '' B) := by
  intro κ c
  rcases h.elim (fun x ↦ c ⟨s • x.1, ⟨x.1, x.2, rfl⟩⟩) with
    ⟨A', hAC, hcopyA, col, hcol⟩ | ⟨B', hBC, hcopyB, hinjB⟩
  · exact Or.inl ⟨(fun x : X ↦ s • x) '' A', Set.image_mono hAC,
      isIsometricCopy_of_scale hs hcopyA, col, by rintro _ ⟨x, hx, rfl⟩; exact hcol x hx⟩
  · exact Or.inr ⟨(fun x : X ↦ s • x) '' B', Set.image_mono hBC,
      isIsometricCopy_of_scale hs hcopyB, by
        rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hxy
        exact congrArg (fun x : X ↦ s • x) (hinjB x₁ hx₁ x₂ hx₂ hxy)⟩

private lemma hypercubeSet_scale_image (m : ℕ) {a s : ℝ} (_ha : 0 ≤ a) (hs : 0 < s) :
    (fun x : EuclideanSpace ℝ (Fin m) ↦ s • x) '' EuclideanSpace.hypercubeSet m a =
      EuclideanSpace.hypercubeSet m (s ^ 2 * a) := by
  have hsqrt : s * Real.sqrt a = Real.sqrt (s ^ 2 * a) := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  ext y; simp only [Set.mem_image, EuclideanSpace.mem_hypercubeSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩ i
    rcases hx i with h0 | h1
    · left; simp [h0]
    · right; simp [h1, hsqrt]
  · intro hy
    refine ⟨(s⁻¹) • y, fun i ↦ ?_, by simp [smul_smul, mul_inv_cancel₀ hs.ne']⟩
    rcases hy i with h0 | h1
    · left; simp [h0]
    · right; simp [h1, ← hsqrt, inv_mul_cancel_left₀ hs.ne']

end MetricHelpers

/-! ### 2. Iterated Cartesian Products and Simplices -/

section IteratedProducts

/-- Total ambient dimension `∑ i : Fin m, d i` defined recursively by splitting off the
last coordinate block. -/
@[expose] def iteratedProdDim {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  match m with
  | 0 => 0
  | m + 1 => iteratedProdDim (fun i : Fin m ↦ d (Fin.castSucc i)) + d (Fin.last m)

@[simp]
theorem iteratedProdDim_zero (d : Fin 0 → ℕ) : iteratedProdDim d = 0 := rfl

@[simp]
theorem iteratedProdDim_succ {m : ℕ} (d : Fin (m + 1) → ℕ) :
    iteratedProdDim d =
      iteratedProdDim (fun i : Fin m ↦ d (Fin.castSucc i)) + d (Fin.last m) := rfl

private lemma iteratedProdDim_const_one (m : ℕ) : iteratedProdDim (fun _ : Fin m ↦ 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iteratedProdDim_succ, ih]

/-- Iterated Cartesian product `A 0 × ... × A (m - 1) ⊆ EuclideanSpace ℝ (Fin (iteratedProdDim d))`
formed via `EuclideanSpace.prodSet`. -/
noncomputable def iteratedProdSet {m : ℕ} {d : Fin m → ℕ}
    (A : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d i)))) :
    Set (EuclideanSpace ℝ (Fin (iteratedProdDim d))) :=
  match m with
  | 0 => Set.univ
  | m + 1 => EuclideanSpace.prodSet
      (iteratedProdSet (fun i : Fin m ↦ A (Fin.castSucc i))) (A (Fin.last m))

@[simp]
theorem iteratedProdSet_zero {d : Fin 0 → ℕ}
    (A : ∀ i : Fin 0, Set (EuclideanSpace ℝ (Fin (d i)))) :
    iteratedProdSet A = Set.univ := by rfl

@[simp]
theorem iteratedProdSet_succ {m : ℕ} {d : Fin (m + 1) → ℕ}
    (A : ∀ i : Fin (m + 1), Set (EuclideanSpace ℝ (Fin (d i)))) :
    iteratedProdSet A = EuclideanSpace.prodSet
      (iteratedProdSet (fun i : Fin m ↦ A (Fin.castSucc i))) (A (Fin.last m)) := by rfl

private lemma prodSet_mono {m₁ m₂ : ℕ} {A₁ B₁ : Set (EuclideanSpace ℝ (Fin m₁))}
    {A₂ B₂ : Set (EuclideanSpace ℝ (Fin m₂))} (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) :
    EuclideanSpace.prodSet A₁ A₂ ⊆ EuclideanSpace.prodSet B₁ B₂ := by
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact ⟨x, h₁ hx, y, h₂ hy, rfl⟩

private lemma iteratedProdSet_mono {m : ℕ} {d : Fin m → ℕ}
    {A B : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d i)))} (hAB : ∀ i, A i ⊆ B i) :
    iteratedProdSet A ⊆ iteratedProdSet B := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih => exact prodSet_mono (ih fun i ↦ hAB (Fin.castSucc i)) (hAB (Fin.last m))

private lemma iteratedProdSet_hypercubeSet {m : ℕ} (d : Fin m → ℕ) (a : ℝ) :
    iteratedProdSet (fun i : Fin m ↦ EuclideanSpace.hypercubeSet (d i) a) =
      EuclideanSpace.hypercubeSet (iteratedProdDim d) a := by
  induction m with
  | zero => ext x; exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ trivial⟩
  | succ m ih =>
    simp only [iteratedProdSet, iteratedProdDim]
    rw [ih, EuclideanSpace.prodSet_hypercubeSet]

private lemma iteratedProdSet_simplex_subset_hypercube {m : ℕ} (d : Fin m → ℕ) :
    iteratedProdSet (fun i : Fin m ↦ EuclideanSpace.simplexSet (d i) 2) ⊆
      EuclideanSpace.hypercubeSet (iteratedProdDim d) 1 := by
  refine (iteratedProdSet_mono fun i ↦
    EuclideanSpace.simplexSet_two_subset_hypercubeSet_one (d i)).trans ?_
  rw [iteratedProdSet_hypercubeSet]

private lemma isIsometricCopy_iteratedProdSet {m : ℕ} {d₁ d₂ : Fin m → ℕ}
    {A : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d₁ i)))}
    {B : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d₂ i)))}
    (hAB : ∀ i, Metric.IsIsometricCopy (A i) (B i)) :
    Metric.IsIsometricCopy (iteratedProdSet A) (iteratedProdSet B) := by
  induction m with
  | zero => exact Metric.IsIsometricCopy.refl _
  | succ m ih =>
    exact EuclideanSpace.isIsometricCopy_prodSet
      (ih fun i ↦ hAB (Fin.castSucc i)) (hAB (Fin.last m))

private noncomputable def tupleToIteratedProd {m : ℕ} {d : Fin m → ℕ}
    (v : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    EuclideanSpace ℝ (Fin (iteratedProdDim d)) :=
  match m with
  | 0 => 0
  | m + 1 => EuclideanSpace.append (tupleToIteratedProd (fun i : Fin m ↦ v (Fin.castSucc i)))
      (v (Fin.last m))

private lemma tupleToIteratedProd_mem_iff {m : ℕ} {d : Fin m → ℕ}
    {A : ∀ i : Fin m, Set (EuclideanSpace ℝ (Fin (d i)))}
    (v : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    tupleToIteratedProd v ∈ iteratedProdSet A ↔ ∀ i : Fin m, v i ∈ A i := by
  induction m with
  | zero =>
    simp only [iteratedProdSet_zero, Set.mem_univ, true_iff]
    exact fun i ↦ Fin.elim0 i
  | succ m ih =>
    simp only [tupleToIteratedProd, iteratedProdSet_succ]
    have hL : (WithLp.toLp 2 fun i ↦
        EuclideanSpace.append (tupleToIteratedProd fun j : Fin m ↦ v (Fin.castSucc j))
          (v (Fin.last m)) (Fin.castAdd (d (Fin.last m)) i)) =
        tupleToIteratedProd fun j : Fin m ↦ v (Fin.castSucc j) := by ext i; simp
    have hR : (WithLp.toLp 2 fun j ↦
        EuclideanSpace.append (tupleToIteratedProd fun i : Fin m ↦ v (Fin.castSucc i))
          (v (Fin.last m))
          (Fin.natAdd (iteratedProdDim fun i : Fin m ↦ d (Fin.castSucc i)) j)) =
        v (Fin.last m) := by ext j; simp
    change EuclideanSpace.append (tupleToIteratedProd fun i : Fin m ↦ v (Fin.castSucc i))
        (v (Fin.last m)) ∈
        EuclideanSpace.prodSet (iteratedProdSet fun i : Fin m ↦ A (Fin.castSucc i))
          (A (Fin.last m)) ↔
      ∀ i : Fin (m + 1), v i ∈ A i
    rw [EuclideanSpace.mem_prodSet_iff, hL, hR, ih]
    exact ⟨fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i,
      fun h ↦ ⟨fun i ↦ h (Fin.castSucc i), h (Fin.last m)⟩⟩

private lemma dist_tupleToIteratedProd_sq {m : ℕ} {d : Fin m → ℕ}
    (u v : ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))) :
    dist (tupleToIteratedProd u) (tupleToIteratedProd v) ^ 2 =
      ∑ i : Fin m, dist (u i) (v i) ^ 2 := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, sq_eq_zero_iff, dist_eq_zero]
    rfl
  | succ m ih =>
    simp only [tupleToIteratedProd, Fin.sum_univ_castSucc]
    change dist (EuclideanSpace.append (tupleToIteratedProd fun i : Fin m ↦ u (Fin.castSucc i))
        (u (Fin.last m)))
        (EuclideanSpace.append (tupleToIteratedProd fun i : Fin m ↦ v (Fin.castSucc i))
        (v (Fin.last m))) ^ 2 =
      ∑ i : Fin m, dist (u (Fin.castSucc i)) (v (Fin.castSucc i)) ^ 2 +
        dist (u (Fin.last m)) (v (Fin.last m)) ^ 2
    rw [EuclideanSpace.dist_append_sq, ih]

private lemma isIsometricCopy_hypercubeSet_one_two_of_dist {X : Type*} [MetricSpace X]
    {u v : X} (hdist : dist u v = Real.sqrt 2) :
    Metric.IsIsometricCopy (EuclideanSpace.hypercubeSet 1 2) ({u, v} : Set X) := by
  let q₀ : EuclideanSpace ℝ (Fin 1) := 0
  let q₁ : EuclideanSpace ℝ (Fin 1) := !₂[Real.sqrt 2]
  have hdq : dist q₀ q₁ = Real.sqrt 2 :=
    (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp (by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one]
      simp [q₀, q₁, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hH_eq : EuclideanSpace.hypercubeSet 1 2 = Set.range ![q₀, q₁] := by
    rw [EuclideanSpace.hypercubeSet_eq_range 1 2]
    ext z; simp only [Set.mem_range, Matrix.range_cons, Matrix.range_empty, Set.union_empty]
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← hb]; cases hb0 : b 0
      · left; ext j; fin_cases j; simp [q₀, hb0]
      · right; ext j; fin_cases j; simp [q₁, hb0]
    · rcases h with rfl | rfl
      · exact ⟨fun _ ↦ false, by ext j; fin_cases j; simp [q₀]⟩
      · exact ⟨fun _ ↦ true, by ext j; fin_cases j; simp [q₁]⟩
  have hP_eq : ({u, v} : Set X) = Set.range ![u, v] := by
    ext z; simp [Matrix.range_cons, Matrix.range_empty, or_comm]
  rw [hH_eq, hP_eq]
  refine isIsometricCopy_range_of_dist_eq (fun i j h ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
      have hval : (0 : ℝ) = Real.sqrt 2 := by simpa [q₀, q₁] using h0
      exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne hval
    · exfalso
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
      simp [q₀, q₁] at h0
    · rfl
  · fin_cases i <;> fin_cases j <;> simp [dist_self, hdq, hdist, dist_comm]

private lemma isIsometricCopy_hypercubeSet_one_two_of_pair {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ EuclideanSpace.simplexSet d 2)
    (hcard : P.card = 2) :
    Metric.IsIsometricCopy (EuclideanSpace.hypercubeSet 1 2)
      (P : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact isIsometricCopy_hypercubeSet_one_two_of_dist
    (EuclideanSpace.dist_eq_sqrt_of_mem_simplexSet
      (by norm_num) (hsub (by simp)) (hsub (by simp)) huv)

end IteratedProducts

/-! ### 3. Proposition 3 — Ramsey Arrows for Simplices and Hypercubes -/

section Proposition3

private lemma two_mul_choose_two_le_sq (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, mul_comm 2, sq]
  exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

private lemma prod_choose_two_mul_le_pow {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (n : Fin m → ℕ)
    (h0 : r < n ⟨0, by omega⟩) :
    (∏ j : Fin m, (n j).choose 2) * r ≤ (∏ j : Fin m, n j) ^ r := by
  by_cases hzero : ∃ j : Fin m, n j = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hprod0 : (∏ j : Fin m, (n j).choose 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp [hprod0]
  · push Not at hzero
    have hn_pos : ∀ j : Fin m, 1 ≤ n j := fun j ↦ Nat.pos_of_ne_zero (hzero j)
    set N := ∏ j : Fin m, n j
    have h2m : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    have hprod_le : 2 * ∏ j : Fin m, (n j).choose 2 ≤ N ^ 2 := by
      calc 2 * ∏ j : Fin m, (n j).choose 2
          ≤ (∏ _j : Fin m, 2) * ∏ j : Fin m, (n j).choose 2 := by gcongr; simp [h2m]
        _ = ∏ j : Fin m, (2 * (n j).choose 2) := Finset.prod_mul_distrib.symm
        _ ≤ ∏ j : Fin m, (n j ^ 2) :=
            Finset.prod_le_prod fun j _ ↦ two_mul_choose_two_le_sq (n j)
        _ = N ^ 2 := by simp [N, Finset.prod_pow]
    by_cases hr2 : r = 2
    · subst hr2; linarith [Nat.mul_comm (∏ j : Fin m, (n j).choose 2) 2]
    · have hr3 : 3 ≤ r := by omega
      have hN_pos : 0 < N := Finset.prod_pos fun j _ ↦ hn_pos j
      have hN_ge : n ⟨0, by omega⟩ ≤ N :=
        Finset.single_le_prod (fun j _ ↦ hn_pos j) (Finset.mem_univ _)
      calc (∏ j : Fin m, (n j).choose 2) * r
          ≤ (2 * ∏ j : Fin m, (n j).choose 2) * r := Nat.mul_le_mul_right r (by omega)
        _ ≤ N ^ 2 * N := Nat.mul_le_mul hprod_le (by omega)
        _ = N ^ 3 := by ring
        _ ≤ N ^ r := Nat.pow_le_pow_right hN_pos hr3

private lemma tower_entry_pos {m r : ℕ} (n : Fin m → ℕ)
    (hn0 : ∀ hm : 0 < m, r < n ⟨0, hm⟩)
    (hni : ∀ i : Fin m, 0 < i.1 → (∏ j : Fin i, n ⟨j.1, j.2.trans i.2⟩) ^ r < n i)
    (i : Fin m) : 1 ≤ n i := by
  by_cases hi0 : i.1 = 0
  · have hm : 0 < m := Nat.zero_lt_of_lt i.2
    have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
    rw [hi_eq]; have := hn0 hm; omega
  · have := hni i (Nat.pos_of_ne_zero hi0); omega

private lemma simplexProd_exists_mono_pairCube {m r : ℕ} (hr : 1 ≤ r) (n : Fin m → ℕ)
    (hn0 : ∀ hm : 0 < m, r < n ⟨0, hm⟩)
    (hni : ∀ i : Fin m, 0 < i.1 → (∏ j : Fin i, n ⟨j.1, j.2.trans i.2⟩) ^ r < n i)
    (c : ↑(iteratedProdSet (fun i : Fin m ↦ EuclideanSpace.simplexSet (n i) 2)) → Fin r) :
    ∃ (P : ∀ i : Fin m, Finset (EuclideanSpace ℝ (Fin (n i)))) (col : Fin r)
      (hPsub : ∀ i, (P i : Set (EuclideanSpace ℝ (Fin (n i)))) ⊆
        EuclideanSpace.simplexSet (n i) 2),
      (∀ i, (P i).card = 2) ∧
      ∀ x (hx : x ∈ iteratedProdSet (fun i : Fin m ↦
          (P i : Set (EuclideanSpace ℝ (Fin (n i)))))),
        c ⟨x, iteratedProdSet_mono hPsub hx⟩ = col := by
  classical
  have hmemS : ∀ {k : ℕ} {v : (EuclideanSpace.simplexSet_finite k 2).toFinset},
      v.1 ∈ EuclideanSpace.simplexSet k 2 := fun {k} v ↦
    (EuclideanSpace.simplexSet_finite k 2).mem_toFinset.mp v.2
  induction m with
  | zero =>
    refine ⟨fun i ↦ Fin.elim0 i, c ⟨0, trivial⟩, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun x _ ↦ congrArg c (Subtype.ext (by ext i; exact Fin.elim0 i))⟩
  | succ m ih =>
    by_cases hr1 : r = 1
    · subst hr1
      have hn_ge2 : ∀ i : Fin (m + 1), 2 ≤ n i := fun i ↦ by
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, Nat.succ_pos m⟩ := Fin.ext hi0
          rw [hi_eq]; exact hn0 (Nat.succ_pos m)
        · have h1 := hni i (Nat.pos_of_ne_zero hi0)
          have hpow : 1 ≤ (∏ j : Fin i, n ⟨j.1, j.2.trans i.2⟩) ^ 1 := by
            rw [pow_one]
            exact Finset.one_le_prod fun j _ ↦
              tower_entry_pos n hn0 hni ⟨j.1, j.2.trans i.2⟩
          omega
      have hexP : ∀ i : Fin (m + 1),
          ∃ Q : Finset (EuclideanSpace ℝ (Fin (n i))),
            (Q : Set (EuclideanSpace ℝ (Fin (n i)))) ⊆ EuclideanSpace.simplexSet (n i) 2 ∧
              Q.card = 2 := fun i ↦ by
        have hfin := EuclideanSpace.simplexSet_finite (n i) 2
        have hcard : 2 ≤ hfin.toFinset.card := by
          rw [← Set.ncard_eq_toFinset_card _ hfin, EuclideanSpace.simplexSet_ncard _ (by norm_num)]
          exact hn_ge2 i
        obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hcard
        exact ⟨Q, fun x hx ↦ hfin.mem_toFinset.mp (hQsub hx), hQcard⟩
      choose P hPsub hPcard using hexP
      exact ⟨P, ⟨0, Nat.one_pos⟩, hPsub, hPcard, fun _ _ ↦ Fin.ext (Nat.lt_one_iff.mp (c _).2)⟩
    · have hr2 : 2 ≤ r := by omega
      let n' : Fin m → ℕ := fun i ↦ n (Fin.castSucc i)
      have hn'0 : ∀ hm : 0 < m, r < n' ⟨0, hm⟩ := fun _ ↦ hn0 (Nat.succ_pos m)
      have hn'i : ∀ i : Fin m, 0 < i.1 →
          (∏ j : Fin i, n' ⟨j.1, j.2.trans i.2⟩) ^ r < n' i := fun i hi ↦
        hni (Fin.castSucc i) hi
      let Vlast_fin := (EuclideanSpace.simplexSet_finite (n (Fin.last m)) 2).toFinset
      have hVlast_card : Fintype.card Vlast_fin = n (Fin.last m) := by
        rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _
          (EuclideanSpace.simplexSet_finite (n (Fin.last m)) 2),
          EuclideanSpace.simplexSet_ncard _ (by norm_num)]
      let SubFin (j : Fin m) :=
        ↥((EuclideanSpace.simplexSet_finite (n' j) 2).toFinset.powersetCard 2)
      have hSubFin_card : ∀ j : Fin m, Fintype.card (SubFin j) = (n' j).choose 2 := fun j ↦ by
        rw [Fintype.card_coe, Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card _
          (EuclideanSpace.simplexSet_finite (n' j) 2),
          EuclideanSpace.simplexSet_ncard _ (by norm_num)]
      have hslice : ∀ y : Vlast_fin, ∃ (Py : ∀ j : Fin m, SubFin j) (coly : Fin r),
          ∀ z (hz : z ∈ iteratedProdSet (fun j : Fin m ↦
              ((Py j).1 : Set (EuclideanSpace ℝ (Fin (n' j)))))),
            c ⟨EuclideanSpace.append z y.1,
              ⟨z, iteratedProdSet_mono
                (fun j w hw ↦ hmemS (v := ⟨w, (Finset.mem_powersetCard.mp (Py j).2).1 hw⟩)) hz,
               y.1, hmemS (v := y), rfl⟩⟩ = coly := fun y ↦ by
        obtain ⟨P₀, col₀, hP₀sub, hP₀card, hP₀col⟩ := ih n' hn'0 hn'i fun z ↦
          c ⟨EuclideanSpace.append z.1 y.1, ⟨z.1, z.2, y.1, hmemS (v := y), rfl⟩⟩
        refine ⟨fun j ↦ ⟨P₀ j, Finset.mem_powersetCard.mpr
          ⟨fun w hw ↦ (EuclideanSpace.simplexSet_finite (n' j) 2).mem_toFinset.mpr (hP₀sub j hw),
           hP₀card j⟩⟩,
          col₀, fun z hz ↦ hP₀col z hz⟩
      choose Py coly hPy_spec using hslice
      have hcard_lt : Fintype.card ((∀ j : Fin m, SubFin j) × Fin r) < Fintype.card Vlast_fin := by
        rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, hVlast_card]
        simp_rw [hSubFin_card]
        by_cases hm0 : m = 0
        · subst hm0; simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
          exact hn0 (Nat.succ_pos 0)
        · calc (∏ j : Fin m, (n' j).choose 2) * r
              ≤ (∏ j : Fin m, n' j) ^ r :=
                prod_choose_two_mul_le_pow (by omega) hr2 n' (hn'0 (by omega))
            _ < n (Fin.last m) := hni (Fin.last m) (Nat.pos_of_ne_zero hm0)
      obtain ⟨y₁, y₂, hy₁₂, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun y : Vlast_fin ↦ (Py y, coly y)) hcard_lt
      let Plast : Finset (EuclideanSpace ℝ (Fin (n (Fin.last m)))) := {y₁.1, y₂.1}
      let P : ∀ i : Fin (m + 1), Finset (EuclideanSpace ℝ (Fin (n i))) :=
        Fin.lastCases Plast (fun j ↦ (Py y₁ j).1)
      have hPsub : ∀ i, (P i : Set (EuclideanSpace ℝ (Fin (n i)))) ⊆
          EuclideanSpace.simplexSet (n i) 2 := by
        refine Fin.lastCases ?_ (fun j ↦ ?_)
        · intro w hw
          simp only [P, Fin.lastCases_last, Plast, Finset.mem_coe, Finset.mem_insert,
            Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact hmemS
        · simp only [P, Fin.lastCases_castSucc]
          intro w hw
          exact hmemS (v := ⟨w, (Finset.mem_powersetCard.mp (Py y₁ j).2).1 hw⟩)
      have hPcard : ∀ i, (P i).card = 2 := by
        refine Fin.lastCases ?_ (fun j ↦ ?_)
        · simp only [P, Fin.lastCases_last, Plast]
          exact Finset.card_pair fun h ↦ hy₁₂ (Subtype.ext h)
        · simp only [P, Fin.lastCases_castSucc]
          exact (Finset.mem_powersetCard.mp (Py y₁ j).2).2
      refine ⟨P, coly y₁, hPsub, hPcard, ?_⟩
      rintro x ⟨z, hz, w, hw, rfl⟩
      simp only [P, Fin.lastCases_last, Plast, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      have hz' : z ∈ iteratedProdSet (fun j : Fin m ↦
          ((Py y₁ j).1 : Set (EuclideanSpace ℝ (Fin (n' j))))) := by
        simpa [P] using hz
      have hPy_eq : Py y₁ = Py y₂ := congrArg Prod.fst heq
      have hcol_eq : coly y₁ = coly y₂ := congrArg Prod.snd heq
      rcases hw with rfl | rfl
      · exact hPy_spec y₁ z hz'
      · rw [hPy_eq] at hz'
        exact (hPy_spec y₂ z hz').trans hcol_eq.symm

/-- **Proposition 3 (technical statement)**: for any sequence `n : Fin m → ℕ`
satisfying `r < n 0` (when `0 < m`) and `(∏ j : Fin i, n ⟨j.1, j.2.trans i.2⟩) ^ r < n i` for all
`i : Fin m` with `0 < i.1`, the iterated product `S_{n_0}(2) × ... × S_{n_{m-1}}(2)` satisfies
`Metric.HasRamseyArrow ... (EuclideanSpace.hypercubeSet m 2) r`. -/
theorem simplexProd_ramseyArrow {m r : ℕ} (n : Fin m → ℕ)
    (hn0 : ∀ hm : 0 < m, r < n ⟨0, hm⟩)
    (hni : ∀ i : Fin m, 0 < i.1 → (∏ j : Fin i, n ⟨j.1, j.2.trans i.2⟩) ^ r < n i) :
    Metric.HasRamseyArrow
      (iteratedProdSet (fun i : Fin m ↦ EuclideanSpace.simplexSet (n i) 2))
      (EuclideanSpace.hypercubeSet m 2) r := by
  classical
  intro c
  by_cases hr0 : r = 0
  · subst hr0
    have hne : ∀ i : Fin m, (EuclideanSpace.simplexSet (n i) 2).Nonempty := fun i ↦ by
      apply Set.nonempty_of_ncard_ne_zero
      rw [EuclideanSpace.simplexSet_ncard (n i) (by norm_num)]
      exact Nat.ne_of_gt (tower_entry_pos n hn0 hni i)
    choose v₀ hv₀ using hne
    exact Fin.elim0 (c ⟨tupleToIteratedProd v₀, (tupleToIteratedProd_mem_iff v₀).mpr hv₀⟩)
  · obtain ⟨P, col, hPsub, hPcard, hPcol⟩ :=
      simplexProd_exists_mono_pairCube (Nat.pos_of_ne_zero hr0) n hn0 hni c
    refine ⟨iteratedProdSet (fun i : Fin m ↦
        (P i : Set (EuclideanSpace ℝ (Fin (n i))))),
      iteratedProdSet_mono hPsub, ?_, col, fun x hx ↦ hPcol x hx⟩
    have hcopy₁ : Metric.IsIsometricCopy
        (iteratedProdSet (fun _ : Fin m ↦ EuclideanSpace.hypercubeSet 1 2))
        (iteratedProdSet (fun i : Fin m ↦ (P i : Set (EuclideanSpace ℝ (Fin (n i)))))) :=
      isIsometricCopy_iteratedProdSet fun i ↦
        isIsometricCopy_hypercubeSet_one_two_of_pair (hPsub i) (hPcard i)
    rw [iteratedProdSet_hypercubeSet, iteratedProdDim_const_one] at hcopy₁
    exact hcopy₁

private def prop3Seq (r : ℕ) : ℕ → ℕ
  | 0 => r + 1
  | k + 1 => (∏ j : Fin (k + 1), prop3Seq r j.1) ^ r + 1

/-- **Proposition 3**: for all `r, m : ℕ`, there exists `n : ℕ` such that
$I^n(1) \xrightarrow{r} I^m(2)$. -/
theorem hypercube_ramseyArrow_two (r m : ℕ) :
    ∃ n : ℕ, Metric.HasRamseyArrow (EuclideanSpace.hypercubeSet n 1)
      (EuclideanSpace.hypercubeSet m 2) r := by
  let seq : Fin m → ℕ := fun i ↦ prop3Seq r i.1
  refine ⟨iteratedProdDim seq, (simplexProd_ramseyArrow seq (fun _ ↦ by simp [seq, prop3Seq])
    (fun i hi ↦ ?_)).mono_left (iteratedProdSet_simplex_subset_hypercube seq)⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext hk
  rw [hi_eq]; simp only [seq, prop3Seq]; exact Nat.lt_succ_self _

end Proposition3

/-! ### 4. Proposition 2 — Base Canonical Ramsey Arrow via Counting -/

section Proposition2

private lemma card_ne_pair (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card {p : α × α // p.1 ≠ p.2} = Fintype.card α * (Fintype.card α - 1) := by
  have h1 : Fintype.card {p : α × α // p.1 ≠ p.2} =
      (Finset.univ.offDiag : Finset (α × α)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, x.2⟩⟩,
      fun x ↦ ⟨x.1, (Finset.mem_offDiag.mp x.2).2.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [h1, Finset.offDiag_card, Finset.card_univ]
  cases Fintype.card α with
  | zero => rfl
  | succ n => simp [Nat.mul_succ]

private lemma card_subtype_ne {m : ℕ} (i₀ : Fin m) :
    Fintype.card {i : Fin m // i ≠ i₀} = m - 1 := by
  have h1 : Fintype.card {i : Fin m // i ≠ i₀} = (Finset.univ.erase i₀).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
      fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]

/-- **Proposition 2 (technical statement)**: for all `m, d : ℕ` with `4 ^ m < d`,
the `m`-fold Cartesian power $S_d^m(2)$ satisfies $S_d^m(2) \to_{\mathbf{MR}} (I(2), I^m(2))$. -/
theorem simplexPower_canonicalRamseyArrow_step {m d : ℕ} (hd : 4 ^ m < d) :
    Metric.HasCanonicalRamseyArrow
      (iteratedProdSet (fun _ : Fin m ↦ EuclideanSpace.simplexSet d 2))
      (EuclideanSpace.hypercubeSet 1 2) (EuclideanSpace.hypercubeSet m 2) := by
  classical
  let C := iteratedProdSet (fun _ : Fin m ↦ EuclideanSpace.simplexSet d 2)
  intro κ c
  by_cases hmono : ∃ (A' : Set (EuclideanSpace ℝ (Fin (iteratedProdDim (fun _ : Fin m ↦ d)))))
      (hAC : A' ⊆ C), Metric.IsIsometricCopy (EuclideanSpace.hypercubeSet 1 2) A' ∧
        ∃ col, ∀ x (hx : x ∈ A'), c ⟨x, hAC hx⟩ = col
  · exact Or.inl hmono
  · refine Or.inr ?_
    have hdiff_col : ∀ (u v : Fin m → EuclideanSpace ℝ (Fin d)) (i₀ : Fin m)
        (hu : ∀ i, u i ∈ EuclideanSpace.simplexSet d 2)
        (hv : ∀ i, v i ∈ EuclideanSpace.simplexSet d 2),
        (∀ i, i ≠ i₀ → u i = v i) → u i₀ ≠ v i₀ →
        c ⟨tupleToIteratedProd u, (tupleToIteratedProd_mem_iff u).mpr hu⟩ ≠
          c ⟨tupleToIteratedProd v, (tupleToIteratedProd_mem_iff v).mpr hv⟩ := by
      intro u v i₀ hu hv hagree hne hcol_eq
      apply hmono
      let pu := tupleToIteratedProd u; let pv := tupleToIteratedProd v
      have hdist_sq : dist pu pv ^ 2 = Real.sqrt 2 ^ 2 := by
        rw [dist_tupleToIteratedProd_sq, Real.sq_sqrt (by norm_num), Finset.sum_eq_single i₀]
        · rw [EuclideanSpace.dist_eq_sqrt_of_mem_simplexSet (by norm_num) (hu i₀) (hv i₀) hne,
            Real.sq_sqrt (by norm_num)]
        · intro i _ hi; rw [hagree i hi, dist_self]; norm_num
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have hdist : dist pu pv = Real.sqrt 2 :=
        (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp hdist_sq
      refine ⟨{pu, pv}, ?_, isIsometricCopy_hypercubeSet_one_two_of_dist hdist,
        c ⟨pu, (tupleToIteratedProd_mem_iff u).mpr hu⟩, ?_⟩
      · rintro _ (rfl | rfl)
        · exact (tupleToIteratedProd_mem_iff u).mpr hu
        · exact (tupleToIteratedProd_mem_iff v).mpr hv
      · rintro _ (rfl | rfl)
        · rfl
        · exact hcol_eq.symm
    let V := (EuclideanSpace.simplexSet_finite d 2).toFinset
    have hmemV : ∀ v : V, v.1 ∈ EuclideanSpace.simplexSet d 2 := fun v ↦
      (EuclideanSpace.simplexSet_finite d 2).mem_toFinset.mp v.2
    have hV_card : Fintype.card V = d := by
      rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _
        (EuclideanSpace.simplexSet_finite d 2), EuclideanSpace.simplexSet_ncard d (by norm_num)]
    let Pair := {p : V × V // p.1 ≠ p.2}
    have hPair_card : Fintype.card Pair = d * (d - 1) := by rw [card_ne_pair, hV_card]
    let pt (ω : Fin m → Pair) (ε : Fin m → Bool) :
        EuclideanSpace ℝ (Fin (iteratedProdDim (fun _ : Fin m ↦ d))) :=
      tupleToIteratedProd fun i ↦ if ε i then (ω i).1.2.1 else (ω i).1.1.1
    have hpt_mem : ∀ ω ε, pt ω ε ∈ C := fun ω ε ↦
      (tupleToIteratedProd_mem_iff _).mpr fun i ↦ by split_ifs <;> exact hmemV _
    have hex_rainbow :
        ∃ ω : Fin m → Pair, Function.Injective (fun ε ↦ c ⟨pt ω ε, hpt_mem ω ε⟩) := by
      by_contra hall
      simp only [Function.Injective] at hall
      push Not at hall
      let E := {p : (Fin m → Bool) × (Fin m → Bool) // p.1 ≠ p.2}
      let bad (e : E) : Finset (Fin m → Pair) :=
        Finset.univ.filter fun ω ↦ c ⟨pt ω e.1.1, hpt_mem ω e.1.1⟩ = c ⟨pt ω e.1.2, hpt_mem ω e.1.2⟩
      have huniv_sub :
          (Finset.univ : Finset (Fin m → Pair)) ⊆ Finset.univ.biUnion bad := fun ω _ ↦ by
        obtain ⟨ε₁, ε₂, hcol, hne⟩ := hall ω
        exact Finset.mem_biUnion.mpr ⟨⟨(ε₁, ε₂), hne⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩⟩
      have hbad_bound : ∀ e : E, (bad e).card ≤ (d * (d - 1)) ^ (m - 1) * d := fun e ↦ by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp e.2
        let Cod := (∀ i : {i : Fin m // i ≠ i₀}, Pair) × V
        let proj : (Fin m → Pair) → Cod := fun ω ↦
          (fun i ↦ ω i.1, if e.1.1 i₀ then (ω i₀).1.2 else (ω i₀).1.1)
        have hinjOn : Set.InjOn proj (bad e : Set (Fin m → Pair)) := by
          intro ω₁ hω₁ ω₂ hω₂ hproj
          have hrest : ∀ i : Fin m, i ≠ i₀ → ω₁ i = ω₂ i := fun i hi ↦
            congrFun (congrArg Prod.fst hproj) ⟨i, hi⟩
          have hv1 : (if e.1.1 i₀ then (ω₁ i₀).1.2 else (ω₁ i₀).1.1) =
              if e.1.1 i₀ then (ω₂ i₀).1.2 else (ω₂ i₀).1.1 := congrArg Prod.snd hproj
          have hpt1_eq : pt ω₁ e.1.1 = pt ω₂ e.1.1 := by
            dsimp only [pt]; congr 1; funext i; by_cases hi : i = i₀
            · subst hi
              cases hb1 : e.1.1 i <;> simp_all
            · rw [hrest i hi]
          have hcol12 : c ⟨pt ω₁ e.1.2, hpt_mem ω₁ e.1.2⟩ = c ⟨pt ω₂ e.1.2, hpt_mem ω₂ e.1.2⟩ := by
            rw [← (Finset.mem_filter.mp hω₁).2, ← (Finset.mem_filter.mp hω₂).2]
            congr 1; exact Subtype.ext hpt1_eq
          have hv2 : (if e.1.2 i₀ then (ω₁ i₀).1.2 else (ω₁ i₀).1.1) =
              if e.1.2 i₀ then (ω₂ i₀).1.2 else (ω₂ i₀).1.1 := by
            by_contra hv2_ne
            exact hdiff_col
              (fun i ↦ if e.1.2 i then (ω₁ i).1.2.1 else (ω₁ i).1.1.1)
              (fun i ↦ if e.1.2 i then (ω₂ i).1.2.1 else (ω₂ i).1.1.1) i₀
              (fun i ↦ by split_ifs <;> exact hmemV _)
              (fun i ↦ by split_ifs <;> exact hmemV _)
              (fun i hi ↦ by rw [hrest i hi])
              (fun hval ↦ hv2_ne (by
                cases hb2 : e.1.2 i₀
                · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hval ⊢
                  exact Subtype.ext hval
                · simp only [hb2, ↓reduceIte] at hval ⊢
                  exact Subtype.ext hval)) hcol12
          funext i; by_cases hi : i = i₀
          · subst hi
            cases hb : e.1.1 i <;> cases hb2 : e.1.2 i
            · exact absurd (hb.trans hb2.symm) hi₀
            · simp only [hb, hb2, Bool.false_eq_true, ↓reduceIte] at hv1 hv2
              exact Subtype.ext (Prod.ext hv1 hv2)
            · simp only [hb, hb2, Bool.false_eq_true, ↓reduceIte] at hv1 hv2
              exact Subtype.ext (Prod.ext hv2 hv1)
            · exact absurd (hb.trans hb2.symm) hi₀
          · exact hrest i hi
        calc (bad e).card ≤ Fintype.card Cod := Finset.card_le_card_of_injOn proj
              (fun _ _ ↦ Finset.mem_univ _) hinjOn
          _ = (d * (d - 1)) ^ (m - 1) * d := by
              simp only [Cod, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
                Finset.card_univ, card_subtype_ne, hPair_card, hV_card]
      have hcard_univ : Fintype.card (Fin m → Pair) ≤
          Fintype.card E * ((d * (d - 1)) ^ (m - 1) * d) := by
        calc Fintype.card (Fin m → Pair) = (Finset.univ : Finset (Fin m → Pair)).card :=
              (Finset.card_univ).symm
          _ ≤ (Finset.univ.biUnion bad).card := Finset.card_le_card huniv_sub
          _ ≤ ∑ e : E, (bad e).card := Finset.card_biUnion_le
          _ ≤ ∑ _e : E, ((d * (d - 1)) ^ (m - 1) * d) := Finset.sum_le_sum fun e _ ↦ hbad_bound e
          _ = Fintype.card E * ((d * (d - 1)) ^ (m - 1) * d) := by simp
      have hm1 : 1 ≤ m := by
        by_contra hm0; simp only [not_le, Nat.lt_one_iff] at hm0; subst hm0
        obtain ⟨_, _, _, hne⟩ := hall (fun i ↦ Fin.elim0 i)
        exact hne (funext fun i ↦ Fin.elim0 i)
      have hd2 : 2 ≤ d := by have : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by omega); omega
      have hE_card : Fintype.card E ≤ 2 ^ m * (2 ^ m - 1) := by
        rw [card_ne_pair]; simp [Fintype.card_bool, Fintype.card_fin]
      have hE_lt : Fintype.card E < d - 1 := by
        have h2m_ge2 : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
        have h4m : 2 ^ m * (2 ^ m - 1) + 2 ^ m = 4 ^ m := by
          calc 2 ^ m * (2 ^ m - 1) + 2 ^ m
              = 2 ^ m * (2 ^ m - 1 + 1) := by ring
            _ = 2 ^ m * 2 ^ m := by rw [Nat.sub_add_cancel (by omega)]
            _ = 4 ^ m := by rw [← Nat.mul_pow]
        omega
      have hfactor_pos : 0 < (d * (d - 1)) ^ (m - 1) * d :=
        Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by omega) (by omega))) (by omega)
      have hLHS : Fintype.card (Fin m → Pair) = (d - 1) * ((d * (d - 1)) ^ (m - 1) * d) := by
        rw [Fintype.card_fun, Fintype.card_fin, hPair_card]
        calc (d * (d - 1)) ^ m = (d * (d - 1)) ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm1]
          _ = (d * (d - 1)) ^ (m - 1) * (d * (d - 1)) := pow_succ _ _
          _ = (d - 1) * ((d * (d - 1)) ^ (m - 1) * d) := by ring
      have hstrict : Fintype.card E * ((d * (d - 1)) ^ (m - 1) * d) <
          Fintype.card (Fin m → Pair) := by
        rw [hLHS]; exact Nat.mul_lt_mul_of_pos_right hE_lt hfactor_pos
      omega
    obtain ⟨ω, hω_rainbow⟩ := hex_rainbow
    let cubePt (ε : Fin m → Bool) : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun i ↦ if ε i then Real.sqrt 2 else 0
    have hcube_inj : Function.Injective cubePt := fun ε₁ ε₂ h ↦ by
      ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h
      have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp_all [cubePt]
    have hpair_dist : ∀ p : Pair, dist p.1.1.1 p.1.2.1 = Real.sqrt 2 := fun p ↦
      EuclideanSpace.dist_eq_sqrt_of_mem_simplexSet (by norm_num) (hmemV p.1.1) (hmemV p.1.2)
        (fun h ↦ p.2 (Subtype.ext h))
    have hdist_eq :
        ∀ ε₁ ε₂ : Fin m → Bool, dist (cubePt ε₁) (cubePt ε₂) = dist (pt ω ε₁) (pt ω ε₂) := by
      intro ε₁ ε₂; refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_tupleToIteratedProd_sq, EuclideanSpace.dist_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases h1 : ε₁ i <;> cases h2 : ε₂ i
      · simp [cubePt, h1, h2]
      · simp only [cubePt, h1, h2, Bool.false_eq_true, ↓reduceIte, Real.dist_eq, zero_sub,
          abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hpair_dist, Real.sq_sqrt (by norm_num)]
      · simp only [cubePt, h1, h2, Bool.false_eq_true, ↓reduceIte, Real.dist_eq, sub_zero,
          abs_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [dist_comm, hpair_dist, Real.sq_sqrt (by norm_num)]
      · simp [cubePt, h1, h2]
    refine ⟨Set.range (pt ω), by rintro _ ⟨ε, rfl⟩; exact hpt_mem ω ε, ?_, ?_⟩
    · rw [EuclideanSpace.hypercubeSet_eq_range m 2]
      exact isIsometricCopy_range_of_dist_eq hcube_inj hdist_eq
    · rintro _ ⟨ε₁, rfl⟩ _ ⟨ε₂, rfl⟩ hcol_eq
      exact congrArg (pt ω) (hω_rainbow hcol_eq)

/-- **Proposition 2**: for every `m : ℕ`, there exists `n : ℕ` such that
$I^n(1) \to_{\mathbf{MR}} (I(2), I^m(2))$. -/
theorem hypercube_canonicalRamseyArrow_base (m : ℕ) :
    ∃ n : ℕ, Metric.HasCanonicalRamseyArrow (EuclideanSpace.hypercubeSet n 1)
      (EuclideanSpace.hypercubeSet 1 2) (EuclideanSpace.hypercubeSet m 2) :=
  ⟨iteratedProdDim (fun _ : Fin m ↦ 4 ^ m + 1),
    (simplexPower_canonicalRamseyArrow_step (Nat.lt_succ_self (4 ^ m))).mono_left
      (iteratedProdSet_simplex_subset_hypercube _)⟩

end Proposition2

/-! ### 5. Proposition 1, Theorem 4, Theorem 3 -/

section Proposition1AndCube

private noncomputable def diagBlockEmbed (n₂ s : ℕ) (x : EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin (n₂ * s)) :=
  WithLp.toLp 2 fun idx ↦ x (finProdFinEquiv.symm idx).1

private lemma diagBlockEmbed_mem_hypercube {n₂ s : ℕ} {x : EuclideanSpace ℝ (Fin n₂)}
    (hx : x ∈ EuclideanSpace.hypercubeSet n₂ 1) :
    diagBlockEmbed n₂ s x ∈ EuclideanSpace.hypercubeSet (n₂ * s) 1 := fun idx ↦
  hx (finProdFinEquiv.symm idx).1

private lemma dist_diagBlockEmbed (n₂ s : ℕ) (x y : EuclideanSpace ℝ (Fin n₂)) :
    dist (diagBlockEmbed n₂ s x) (diagBlockEmbed n₂ s y) = Real.sqrt s * dist x y := by
  refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s),
    EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin n₂ × Fin s ↦
      dist (diagBlockEmbed n₂ s x (finProdFinEquiv p))
        (diagBlockEmbed n₂ s y (finProdFinEquiv p)) ^ 2)
    (fun idx ↦ dist (diagBlockEmbed n₂ s x idx) (diagBlockEmbed n₂ s y idx) ^ 2)
    (fun _ ↦ rfl)]
  simp only [diagBlockEmbed, PiLp.toLp_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  simp [Finset.mul_sum]

private lemma isIsometricCopy_diagBlockEmbed_scale {d n₂ s : ℕ} (hs : 0 < s)
    {A : Set (EuclideanSpace ℝ (Fin d))} {A' : Set (EuclideanSpace ℝ (Fin n₂))}
    (hcopy : Metric.IsIsometricCopy A A') :
    Metric.IsIsometricCopy ((fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt s • z) '' A)
      (diagBlockEmbed n₂ s '' A') :=
  isIsometricCopy_image_of_scale_map
    (smul_right_injective _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)).ne')
    (fun x₁ x₂ ↦ by rw [dist_smul₀, Real.norm_of_nonneg (Real.sqrt_nonneg s)])
    (fun x y h ↦ by
      have hd0 : dist (diagBlockEmbed n₂ s x) (diagBlockEmbed n₂ s y) = 0 := by rw [h, dist_self]
      rw [dist_diagBlockEmbed] at hd0
      exact dist_eq_zero.mp
        ((mul_eq_zero.mp hd0).resolve_left (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)).ne'))
    (dist_diagBlockEmbed n₂ s) hcopy

private lemma hypercube_base_scaled_pow (m k : ℕ) :
    ∃ n' : ℕ, Metric.HasCanonicalRamseyArrow (EuclideanSpace.hypercubeSet n' 1)
      (EuclideanSpace.hypercubeSet 1 (2 ^ (k + 1)))
      (EuclideanSpace.hypercubeSet m (2 ^ (k + 1))) := by
  obtain ⟨n₂, hn₂⟩ := hypercube_canonicalRamseyArrow_base m
  let s := 2 ^ k
  have hs : 0 < s := Nat.two_pow_pos k
  have himg : ∀ d : ℕ, (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt s • z) ''
      EuclideanSpace.hypercubeSet d 2 = EuclideanSpace.hypercubeSet d (2 ^ (k + 1)) := fun d ↦ by
    rw [hypercubeSet_scale_image d (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)),
      Real.sq_sqrt (Nat.cast_nonneg s)]; norm_cast
  refine ⟨n₂ * s, fun κ c ↦ ?_⟩
  rcases hn₂.elim (fun x ↦ c ⟨diagBlockEmbed n₂ s x.1, diagBlockEmbed_mem_hypercube x.2⟩) with
    ⟨A', hAC, hcopyA, col, hcol⟩ | ⟨B', hBC, hcopyB, hinjB⟩
  · refine Or.inl ⟨diagBlockEmbed n₂ s '' A', by
      rintro _ ⟨x, hx, rfl⟩; exact diagBlockEmbed_mem_hypercube (hAC hx), ?_, col, ?_⟩
    · rw [← himg 1]; exact isIsometricCopy_diagBlockEmbed_scale hs hcopyA
    · rintro _ ⟨x, hx, rfl⟩; exact hcol x hx
  · refine Or.inr ⟨diagBlockEmbed n₂ s '' B', by
      rintro _ ⟨x, hx, rfl⟩; exact diagBlockEmbed_mem_hypercube (hBC hx), ?_, ?_⟩
    · rw [← himg m]; exact isIsometricCopy_diagBlockEmbed_scale hs hcopyB
    · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hxy
      exact congrArg (diagBlockEmbed n₂ s) (hinjB x₁ hx₁ x₂ hx₂ hxy)

/-- **Proposition 1**: for all `k, m : ℕ`, there exists `n : ℕ` such that
$I^n(1) \to_{\mathbf{MR}} (I^k(2^k), I^m(2^k))$. -/
theorem hypercube_asymmetric_canonical_ramsey (k m : ℕ) :
    ∃ n : ℕ, Metric.HasCanonicalRamseyArrow (EuclideanSpace.hypercubeSet n 1)
      (EuclideanSpace.hypercubeSet k (2 ^ k)) (EuclideanSpace.hypercubeSet m (2 ^ k)) := by
  classical
  induction k with
  | zero =>
    refine ⟨0, fun κ c ↦ Or.inl ⟨EuclideanSpace.hypercubeSet 0 1, Subset.rfl, ?_,
      c ⟨0, fun i ↦ Fin.elim0 i⟩, fun x _ ↦ ?_⟩⟩
    · have heq : EuclideanSpace.hypercubeSet 0 (2 ^ 0) = EuclideanSpace.hypercubeSet 0 1 := by
        ext x; simp
      rw [heq]; exact Metric.IsIsometricCopy.refl _
    · have hx0 : x = 0 := by ext i; exact Fin.elim0 i
      subst hx0; rfl
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simpa using hypercube_canonicalRamseyArrow_base m
    · obtain ⟨n', hn'⟩ := hypercube_base_scaled_pow m k
      obtain ⟨m', hm'⟩ := ih
      have hm'_scaled : Metric.HasCanonicalRamseyArrow (EuclideanSpace.hypercubeSet m' 2)
          (EuclideanSpace.hypercubeSet k (2 ^ (k + 1)))
          (EuclideanSpace.hypercubeSet m (2 ^ (k + 1))) := by
        have hstep := hasCanonicalRamseyArrow_of_scale
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) hm'
        rw [hypercubeSet_scale_image m' zero_le_one (Real.sqrt_pos.mpr (by norm_num)),
          hypercubeSet_scale_image k (by positivity) (Real.sqrt_pos.mpr (by norm_num)),
          hypercubeSet_scale_image m (by positivity) (Real.sqrt_pos.mpr (by norm_num)),
          Real.sq_sqrt (by norm_num)] at hstep
        have hpow_k : (2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) := by ring
        simpa [hpow_k] using hstep
      let Copies := {P : Set (EuclideanSpace ℝ (Fin n')) //
        P ⊆ EuclideanSpace.hypercubeSet n' 1 ∧
        Metric.IsIsometricCopy (EuclideanSpace.hypercubeSet 1 (2 ^ (k + 1))) P}
      have hpow_fin : Finite {P : Set (EuclideanSpace ℝ (Fin n')) |
          P ⊆ EuclideanSpace.hypercubeSet n' 1} :=
        (EuclideanSpace.hypercubeSet_finite n' 1).powerset
      have hCopies_fin : Finite Copies :=
        @Finite.of_injective Copies {P : Set (EuclideanSpace ℝ (Fin n')) |
          P ⊆ EuclideanSpace.hypercubeSet n' 1} hpow_fin
          (fun x ↦ ⟨x.1, x.2.1⟩) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      let _ : Fintype Copies := Fintype.ofFinite Copies
      let r' := Fintype.card Copies
      obtain ⟨n₃, hn₃⟩ := hypercube_ramseyArrow_two r' m'
      refine ⟨n₃ + n', fun κ c ↦ ?_⟩
      by_cases hex_rainbow : ∃ (x : EuclideanSpace ℝ (Fin n₃))
          (hx : x ∈ EuclideanSpace.hypercubeSet n₃ 1),
          ¬ ∃ (A' : Set (EuclideanSpace ℝ (Fin n'))) (hAC : A' ⊆ EuclideanSpace.hypercubeSet n' 1),
            Metric.IsIsometricCopy (EuclideanSpace.hypercubeSet 1 (2 ^ (k + 1))) A' ∧
            ∃ col, ∀ y (hy : y ∈ A'),
              c ⟨EuclideanSpace.append x y,
                (EuclideanSpace.prodSet_hypercubeSet n₃ n' 1) ▸ ⟨x, hx, y, hAC hy, rfl⟩⟩ = col
      · obtain ⟨x₀, hx₀, hno_mono⟩ := hex_rainbow
        let cx : ↑(EuclideanSpace.hypercubeSet n' 1) → κ := fun y ↦
          c ⟨EuclideanSpace.append x₀ y.1,
            (EuclideanSpace.prodSet_hypercubeSet n₃ n' 1) ▸ ⟨x₀, hx₀, y.1, y.2, rfl⟩⟩
        rcases hn'.elim cx with hmono_x | ⟨B', hBC, hcopyB, hinjB⟩
        · exact absurd hmono_x hno_mono
        · let lift : EuclideanSpace ℝ (Fin n') → EuclideanSpace ℝ (Fin (n₃ + n')) :=
            fun y ↦ EuclideanSpace.append x₀ y
          have hlift_iso : Isometry lift := Isometry.of_dist_eq fun y₁ y₂ ↦
            (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [lift, EuclideanSpace.dist_append_sq])
          refine Or.inr ⟨lift '' B', ?_, hcopyB.trans (hlift_iso.isIsometricCopy_image B'), ?_⟩
          · rintro _ ⟨y, hy, rfl⟩
            exact (EuclideanSpace.prodSet_hypercubeSet n₃ n' 1) ▸ ⟨x₀, hx₀, y, hBC hy, rfl⟩
          · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hcol
            exact congrArg lift (hinjB y₁ hy₁ y₂ hy₂ hcol)
      · push Not at hex_rainbow
        have hex_copy : ∀ x : ↑(EuclideanSpace.hypercubeSet n₃ 1), ∃ (P : Copies) (col : κ),
            ∀ y (hy : y ∈ P.1),
              c ⟨EuclideanSpace.append x.1 y, (EuclideanSpace.prodSet_hypercubeSet n₃ n' 1) ▸
                ⟨x.1, x.2, y, P.2.1 hy, rfl⟩⟩ = col := fun x ↦ by
          obtain ⟨A', hAC, hcopyA, col, hcol⟩ := hex_rainbow x.1 x.2
          exact ⟨⟨A', hAC, hcopyA⟩, col, hcol⟩
        choose Px colx hPx_spec using hex_copy
        obtain ⟨M', hM'_sub, hM'_copy, idx₀, hM'_mono⟩ :=
          hn₃ (fun x ↦ Fintype.equivFin Copies (Px x))
        let P₀ : Copies := (Fintype.equivFin Copies).symm idx₀
        have hPx_eq : ∀ x (hx : x ∈ M'), Px ⟨x, hM'_sub hx⟩ = P₀ := fun x hx ↦
          (Fintype.equivFin Copies).injective ((hM'_mono x hx).trans
            ((Fintype.equivFin Copies).apply_symm_apply idx₀).symm)
        obtain ⟨f₀, _, _⟩ := P₀.2.2
        let u₀ : EuclideanSpace ℝ (Fin n') := (f₀ ⟨0, fun _ ↦ Or.inl rfl⟩).1
        have hu₀ : u₀ ∈ P₀.1 := (f₀ ⟨0, fun _ ↦ Or.inl rfl⟩).2
        obtain ⟨fM, hfM_bij, hfM_iso⟩ := hM'_copy
        let liftBase (S : Set (EuclideanSpace ℝ (Fin m'))) : Set (EuclideanSpace ℝ (Fin n₃)) :=
          Subtype.val '' (fM ''
            {z : EuclideanSpace.hypercubeSet m' 2 | (z : EuclideanSpace ℝ (Fin m')) ∈ S})
        have htransport : ∀ {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin m'))},
            S ⊆ EuclideanSpace.hypercubeSet m' 2 →
            Metric.IsIsometricCopy (EuclideanSpace.hypercubeSet d (2 ^ (k + 1))) S →
            liftBase S ⊆ M' ∧
              Metric.IsIsometricCopy (EuclideanSpace.hypercubeSet d (2 ^ (k + 1)))
                (liftBase S) := by
          intro d S hS_sub hS_copy
          refine ⟨by rintro _ ⟨w, _, rfl⟩; exact w.2, ?_⟩
          have hS' : Metric.IsIsometricCopy S
              {z : EuclideanSpace.hypercubeSet m' 2 | (z : EuclideanSpace ℝ (Fin m')) ∈ S} :=
            ⟨fun z ↦ ⟨⟨z.1, hS_sub z.2⟩, z.2⟩,
             ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun w : {z : EuclideanSpace.hypercubeSet m' 2 |
               (z : EuclideanSpace ℝ (Fin m')) ∈ S} ↦ (w.1 : EuclideanSpace ℝ (Fin m'))) h),
              fun ⟨⟨z, _⟩, hz⟩ ↦ ⟨⟨z, hz⟩, rfl⟩⟩, fun _ _ ↦ rfl⟩
          exact hS_copy.trans (hS'.trans
            ((Metric.IsIsometricCopy.of_injOn hfM_iso hfM_bij.injective.injOn).trans
              (Metric.IsIsometricCopy.of_injOn isometry_subtype_coe
                (fun (_ : M') _ _ _ h ↦ Subtype.ext h))))
        rcases hm'_scaled.elim (fun z ↦ colx ⟨(fM z).1, hM'_sub (fM z).2⟩) with
          ⟨K', hK'_sub, hK'_copy, col_star, hK'_col⟩ |
          ⟨R', hR'_sub, hR'_copy, hR'_inj⟩
        · obtain ⟨hK_sub, hK_copy⟩ := htransport hK'_sub hK'_copy
          refine Or.inl ⟨EuclideanSpace.prodSet (liftBase K') P₀.1, ?_, ?_, col_star, ?_⟩
          · rintro _ ⟨x, hx, y, hy, rfl⟩
            exact (EuclideanSpace.prodSet_hypercubeSet n₃ n' 1) ▸
              ⟨x, hM'_sub (hK_sub hx), y, P₀.2.1 hy, rfl⟩
          · exact (EuclideanSpace.isIsometricCopy_hypercubeSet_prod k 1 (2 ^ (k + 1))).symm.trans
              (EuclideanSpace.isIsometricCopy_prodSet hK_copy P₀.2.2)
          · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, y, hy, rfl⟩
            have hy' : y ∈ (Px ⟨(fM z).1, hM'_sub (fM z).2⟩).1 := by
              rw [hPx_eq (fM z).1 (fM z).2]; exact hy
            exact (hPx_spec ⟨(fM z).1, hM'_sub (fM z).2⟩ y hy').trans (hK'_col z hz)
        · obtain ⟨hR_sub, hR_copy⟩ := htransport hR'_sub hR'_copy
          let lift₀ : EuclideanSpace ℝ (Fin n₃) → EuclideanSpace ℝ (Fin (n₃ + n')) :=
            fun x ↦ EuclideanSpace.append x u₀
          have hlift₀_iso : Isometry lift₀ := Isometry.of_dist_eq fun x₁ x₂ ↦
            (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [lift₀, EuclideanSpace.dist_append_sq])
          refine Or.inr ⟨lift₀ '' liftBase R', ?_,
            hR_copy.trans (hlift₀_iso.isIsometricCopy_image (liftBase R')), ?_⟩
          · rintro _ ⟨x, hx, rfl⟩
            exact (EuclideanSpace.prodSet_hypercubeSet n₃ n' 1) ▸
              ⟨x, hM'_sub (hR_sub hx), u₀, P₀.2.1 hu₀, rfl⟩
          · rintro _ ⟨_, ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩, rfl⟩
              _ ⟨_, ⟨_, ⟨z₂, hz₂, rfl⟩, rfl⟩, rfl⟩ hcol
            have hu₁ : u₀ ∈ (Px ⟨(fM z₁).1, hM'_sub (fM z₁).2⟩).1 := by
              rw [hPx_eq (fM z₁).1 (fM z₁).2]; exact hu₀
            have hu₂ : u₀ ∈ (Px ⟨(fM z₂).1, hM'_sub (fM z₂).2⟩).1 := by
              rw [hPx_eq (fM z₂).1 (fM z₂).2]; exact hu₀
            have hz12 : z₁ = z₂ := Subtype.ext (hR'_inj z₁.1 hz₁ z₂.1 hz₂
              ((hPx_spec _ u₀ hu₁).symm.trans (hcol.trans (hPx_spec _ u₀ hu₂))))
            subst hz12; rfl

/-- **Scaled hypercube canonical Ramsey theorem**: for every `m : ℕ`, there exists
`n : ℕ` such that $I^n(1) \to_{\mathbf{MR}} I^m(2^m)$. -/
theorem hypercube_canonical_ramsey_pow (m : ℕ) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (EuclideanSpace.hypercubeSet n 1)
      (EuclideanSpace.hypercubeSet m (2 ^ m)) :=
  hypercube_asymmetric_canonical_ramsey m m

/-- **Rescaled unit-hypercube canonical Ramsey theorem**: for every `m : ℕ`, there
exists `n : ℕ` such that $I^n(2^{-m}) \to_{\mathbf{MR}} I^m(1)$. -/
theorem hypercube_canonical_ramsey_inv_pow (m : ℕ) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (EuclideanSpace.hypercubeSet n ((2 ^ m : ℝ)⁻¹))
      (EuclideanSpace.hypercubeSet m 1) := by
  obtain ⟨n, hn⟩ := hypercube_canonical_ramsey_pow m
  let s := (Real.sqrt (2 ^ m))⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hstep := hasCanonicalRamseyArrow_of_scale hs hn
  have hs_sq : s ^ 2 * (2 ^ m : ℝ) = 1 := by
    simp only [s, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ m)]
    exact inv_mul_cancel₀ (by positivity)
  have hs_sq1 : s ^ 2 * 1 = (2 ^ m : ℝ)⁻¹ := by
    simp only [s, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ m), mul_one]
  rw [hypercubeSet_scale_image n zero_le_one hs,
    hypercubeSet_scale_image m (by positivity) hs, hs_sq1, hs_sq] at hstep
  exact ⟨n, hstep⟩

/-- **Theorem 4 (Canonical Ramsey theorem for hypercubes)**: for every `m : ℕ`,
there exists `n : ℕ` such that $\mathbb{R}^n \to_{\mathbf{MR}} I^m(1)$. -/
theorem hypercube_canonical_ramsey (m : ℕ) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.hypercubeSet m 1) := by
  obtain ⟨n, hn⟩ := hypercube_canonical_ramsey_inv_pow m
  exact ⟨n, hn.mono_left (Set.subset_univ _)⟩

/-- **Theorem 4 for arbitrary positive sidelength**: for every `a > 0` and `m : ℕ`,
there exists `n : ℕ` such that $\mathbb{R}^n \to_{\mathbf{MR}} I^m(a)$. -/
theorem hypercube_canonical_ramsey_scaled {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.hypercubeSet m a) := by
  obtain ⟨n, hn⟩ := hypercube_canonical_ramsey m
  let s := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hstep := hasCanonicalRamseyArrow_of_scale hs hn
  have huniv : (fun x : EuclideanSpace ℝ (Fin n) ↦ s • x) '' Set.univ = Set.univ :=
    Set.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨s⁻¹ • y, trivial,
      by simp [smul_smul, mul_inv_cancel₀ hs.ne']⟩⟩
  rw [huniv, hypercubeSet_scale_image m zero_le_one hs, mul_one, Real.sq_sqrt ha.le] at hstep
  exact ⟨n, hstep⟩

/-- **Cheng--Xu Theorem 3 (Canonical Ramsey theorem for the unit square)**: there
exists `n : ℕ` such that $\mathbb{R}^n \to_{\mathbf{MR}} I^2(1)$. -/
theorem unitSquare_canonical_ramsey :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.hypercubeSet 2 1) :=
  hypercube_canonical_ramsey 2

end Proposition1AndCube

/-! ### 6. Concrete Intended-Domain Witness -/

section Witnesses

/-- Intended-domain witness for `hypercube_canonical_ramsey` at `m = 3`: there exists `n : ℕ`
such that every coloring of $\mathbb{R}^n$ contains either a monochromatic or a rainbow isometric
copy of the 3-dimensional unit cube $I^3(1)$. -/
theorem hypercube_canonical_ramsey_three_witness :
    ∃ n : ℕ, Metric.HasCanonicalRamsey (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace.hypercubeSet 3 1) :=
  hypercube_canonical_ramsey 3

end Witnesses

end Papers.arxiv_2404_11454
