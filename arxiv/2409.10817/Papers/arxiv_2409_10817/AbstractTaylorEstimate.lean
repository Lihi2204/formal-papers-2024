module

public import Papers.arxiv_2409_10817.IteratedParaproductBounds

/-!
# Abstract Taylor Remainder Estimates for Iterated Paraproducts (`arXiv:2409.10817v1`, §2)

This module formalizes Definition 2.5 (`dfn:Omega`), Lemma 2.9 (`lmm2`), and Theorem 2.8
(`thm:abstractparaproduct`) of Masato Hoshino's *"A note on the Taylor estimates of iterated
paraproducts"* (`arXiv:2409.10817v1`) for any low-pass offset `N : ℕ`:

* `iteratedPoly`, `iteratedRemainder`: the polynomial $T_{[a, b)}(y, x)$ and remainder
  $\Omega_{[a, b)}(y, x)$ from Definition 2.5 (`dfn:Omega`).
* `iteratedPolyPiece`, `iteratedRemainderPieceBase`, `iteratedRemainderPiece`: the dyadic
  pieces $T_{[a, b)}^{\theta, j}(y, x)$ and $\Omega_{[a, b)}^{\theta, j}(y, x)$ (`main.tex`
  lines 469–472).
* `iteratedRemainderPiece_eq_sub`, `iteratedRemainderPiece_recurrence`: Lemma 2.9 (`eq:lmm1` and
  `eq:lmm2`).
* `iteratedRemainderPiece_uniform_bound`, `norm_iteratedRemainder_le`: the $\theta$-uniform dyadic
  estimate `(2.8)` (`\eqref{ineq:thetadependent}`) and Theorem 2.8 (`thm:abstractparaproduct`)
  via Lemma 2.10 (`tsum_bound_of_rpow_nbhd`).
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section IteratedRemainderDefs

variable {d : ℕ}

/-- Formal iterated Taylor polynomial
$T_{[a, b)}(y, x) := \sum_{|k| < \alpha_{[a, b)}} \frac{(y - x)^k}{k!} D_{[a, b)}^k(x)$. -/
@[expose]
def iteratedPoly (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (y x : CoordinateSpace d) : ℂ :=
  ∑ k ∈ multiIndexLt d (alphaSum α a b),
    ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DFunc N f α a b k x

/-- Definition unfolding of `iteratedPoly`. -/
theorem iteratedPoly_def (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (y x : CoordinateSpace d) :
    iteratedPoly N f α a b y x =
      ∑ k ∈ multiIndexLt d (alphaSum α a b),
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DFunc N f α a b k x :=
  rfl

/-- Dyadic Taylor polynomial piece
$T_{[a, b)}^{\theta, j}(y, x) := \sum_{|k| < \theta} \frac{(y - x)^k}{k!} D_{[a, b)}^{k, j}(x)$. -/
@[expose]
def iteratedPolyPiece (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (θ : ℝ) (j : ℕ) (y x : CoordinateSpace d) : ℂ :=
  ∑ k ∈ multiIndexLt d θ,
    ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DSeq N f α a b k j x

/-- Length-indexed recursive helper defining the iterated remainder $\Omega_{[a, b)}(y, x)$
for `b = a + len + 1`. -/
@[expose]
def iteratedRemainderLen (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ) :
    ℕ → ℕ → CoordinateSpace d → CoordinateSpace d → ℂ
  | a, 0, y, x => dyadicSum (f a) y - iteratedPoly N f α a (a + 1) y x
  | a, len + 1, y, x =>
      let b := a + len + 2
      dyadicSum (iteratedProd N f a b) y - iteratedPoly N f α a b y x -
        ∑ m ∈ (Finset.Ico (a + 1) b).attach,
          iteratedPoly N f α a m.1 y x *
            iteratedRemainderLen N f α m.1 (b - m.1 - 1) y x
termination_by _ len _ _ => len
decreasing_by
  have hm := Finset.mem_Ico.1 m.2; omega

/-- Iterated Taylor remainder $\Omega_{[a, b)}(y, x)$ on an interval `[a, b)`. -/
@[expose]
def iteratedRemainder (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (y x : CoordinateSpace d) : ℂ :=
  if a < b then iteratedRemainderLen N f α a (b - a - 1) y x else 0

/-- Length-indexed recursive helper defining the dyadic remainder piece
$\Omega_{[a, b)}^{\alpha_{[a, b)}, j}(y, x)$ for `b = a + len + 1`. -/
@[expose]
def iteratedRemainderPieceBaseLen (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ) :
    ℕ → ℕ → ℕ → CoordinateSpace d → CoordinateSpace d → ℂ
  | a, 0, j, y, x =>
      f a j y - iteratedPolyPiece N f α a (a + 1) (alphaSum α a (a + 1)) j y x
  | a, len + 1, j, y, x =>
      let b := a + len + 2
      iteratedProdLen N f a (len + 1) j y -
        iteratedPolyPiece N f α a b (alphaSum α a b) j y x -
        ∑ m ∈ (Finset.Ico (a + 1) b).attach,
          iteratedPoly N f α a m.1 y x *
            iteratedRemainderPieceBaseLen N f α m.1 (b - m.1 - 1) j y x
termination_by _ len _ _ _ => len
decreasing_by
  have hm := Finset.mem_Ico.1 m.2; omega

/-- Dyadic remainder piece $\Omega_{[a, b)}^{\alpha_{[a, b)}, j}(y, x)$ at the threshold regularity
$\alpha_{[a, b)}$. -/
@[expose]
def iteratedRemainderPieceBase (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b j : ℕ) (y x : CoordinateSpace d) : ℂ :=
  if a < b then iteratedRemainderPieceBaseLen N f α a (b - a - 1) j y x else 0

/-- General $\theta$-parameterized dyadic remainder piece $\Omega_{[a, b)}^{\theta, j}(y, x)$. -/
@[expose]
def iteratedRemainderPiece (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    (a b : ℕ) (θ : ℝ) (j : ℕ) (y x : CoordinateSpace d) : ℂ :=
  if a < b then
    iteratedProd N f a b j y - iteratedPolyPiece N f α a b θ j y x -
      ∑ m ∈ Finset.Ico (a + 1) b,
        iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x
  else 0

/-- Singleton unfolding of `iteratedRemainder` on `[a, a + 1)`. -/
theorem iteratedRemainder_singleton_def (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ)
    (α : ℕ → ℝ) (a : ℕ) (y x : CoordinateSpace d) :
    iteratedRemainder N f α a (a + 1) y x =
      dyadicSum (f a) y - iteratedPoly N f α a (a + 1) y x := by
  simp [iteratedRemainder, iteratedRemainderLen]

/-- On a singleton interval `[a, a + 1)`, `iteratedRemainder` coincides with the classical Taylor
remainder of `dyadicSum (f a)`. -/
theorem iteratedRemainder_singleton (N : ℕ) {R α : ℕ → ℝ} {a : ℕ} (hα : 0 < α a)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq (R a) (α a) ∞ ∞ (f a))
    (y x : CoordinateSpace d) :
    iteratedRemainder N f α a (a + 1) y x = taylorRemainder (α a) (dyadicSum (f a)) y x := by
  rw [iteratedRemainder_singleton_def, taylorRemainder_def, taylorPoly_def, iteratedPoly,
    alphaSum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [DFunc_singleton_eq N hα hf (mem_multiIndexLt_iff.1 hk) x]

/-- Recursive expansion of `iteratedRemainder` on intervals `[a, b)` of length at least `2`. -/
theorem iteratedRemainder_eq (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    {a b : ℕ} (hab : a + 1 < b) (y x : CoordinateSpace d) :
    iteratedRemainder N f α a b y x =
      dyadicSum (iteratedProd N f a b) y - iteratedPoly N f α a b y x -
        ∑ m ∈ Finset.Ico (a + 1) b,
          iteratedPoly N f α a m y x * iteratedRemainder N f α m b y x := by
  obtain ⟨len, rfl⟩ : ∃ len : ℕ, b = a + len + 2 := ⟨b - a - 2, by omega⟩
  have h1 : a < a + len + 2 := by omega
  have h2 : a + len + 2 - a - 1 = len + 1 := by omega
  have hL : iteratedRemainder N f α a (a + len + 2) y x =
      iteratedRemainderLen N f α a (len + 1) y x := by
    simp [iteratedRemainder, h1, h2]
  rw [hL, iteratedRemainderLen]
  congr 1
  rw [← Finset.sum_attach (Finset.Ico (a + 1) (a + len + 2))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm := (Finset.mem_Ico.1 m.2).2
  simp [iteratedRemainder, hm]

/-- On `[a, a + 1)`, `iteratedRemainderPieceBase` equals `taylorRemainder (α a) (f a j)`. -/
theorem iteratedRemainderPieceBase_singleton (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ)
    (α : ℕ → ℝ) (a j : ℕ) (y x : CoordinateSpace d) :
    iteratedRemainderPieceBase N f α a (a + 1) j y x =
      taylorRemainder (α a) (f a j) y x := by
  rw [iteratedRemainderPieceBase, ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_add_one a)),
    show a + 1 - a - 1 = 0 by omega, iteratedRemainderPieceBaseLen, taylorRemainder_def,
    taylorPoly_def, iteratedPolyPiece, alphaSum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [DSeq_singleton]

/-- Recursive expansion of `iteratedRemainderPieceBase` for `a + 1 < b`. -/
theorem iteratedRemainderPieceBase_eq (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) (α : ℕ → ℝ)
    {a b : ℕ} (hab : a + 1 < b) (j : ℕ) (y x : CoordinateSpace d) :
    iteratedRemainderPieceBase N f α a b j y x =
      iteratedProd N f a b j y - iteratedPolyPiece N f α a b (alphaSum α a b) j y x -
        ∑ m ∈ Finset.Ico (a + 1) b,
          iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x := by
  obtain ⟨len, rfl⟩ : ∃ len : ℕ, b = a + len + 2 := ⟨b - a - 2, by omega⟩
  have h1 : a < a + len + 2 := by omega
  have h2 : a + len + 2 - a - 1 = len + 1 := by omega
  have hL : iteratedRemainderPieceBase N f α a (a + len + 2) j y x =
      iteratedRemainderPieceBaseLen N f α a (len + 1) j y x := by
    simp [iteratedRemainderPieceBase, h1, h2]
  have hprod : iteratedProdLen N f a (len + 1) j y = iteratedProd N f a (a + len + 2) j y := by
    simp [iteratedProd_def, h1, h2]
  rw [hL, iteratedRemainderPieceBaseLen, hprod]
  congr 1
  rw [← Finset.sum_attach (Finset.Ico (a + 1) (a + len + 2))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm := (Finset.mem_Ico.1 m.2).2
  simp [iteratedRemainderPieceBase, hm]

/-- On `[a, a + 1)`, `iteratedRemainderPiece` equals `taylorRemainder θ (f a j)`. -/
theorem iteratedRemainderPiece_singleton (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ)
    (α : ℕ → ℝ) (a : ℕ) (θ : ℝ) (j : ℕ) (y x : CoordinateSpace d) :
    iteratedRemainderPiece N f α a (a + 1) θ j y x = taylorRemainder θ (f a j) y x := by
  simp only [iteratedRemainderPiece, Nat.lt_add_one, ite_eq_left_of_eq_true,
    iteratedProd_singleton, iteratedPolyPiece, Finset.Ico_self, Finset.sum_empty, sub_zero,
    taylorRemainder_def, taylorPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [DSeq_singleton]

/-- At `θ = alphaSum α a b`, `iteratedRemainderPiece` agrees with `iteratedRemainderPieceBase`. -/
theorem iteratedRemainderPiece_eq_base_self (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ)
    (α : ℕ → ℝ) {a b : ℕ} (hab : a < b) (j : ℕ) (y x : CoordinateSpace d) :
    iteratedRemainderPiece N f α a b (alphaSum α a b) j y x =
      iteratedRemainderPieceBase N f α a b j y x := by
  rcases (by omega : b = a + 1 ∨ a + 1 < b) with rfl | hab2
  · rw [iteratedRemainderPiece_singleton, iteratedRemainderPieceBase_singleton, alphaSum_singleton]
  · rw [iteratedRemainderPieceBase_eq N f α hab2 j y x, iteratedRemainderPiece,
      ite_eq_left_of_eq_true _ _ (eq_true hab)]

/-- For any `θ` in `(⌊alphaSum α a b⌋₊, ⌊alphaSum α a b⌋₊ + 1]`, `iteratedRemainderPiece` agrees
with `iteratedRemainderPieceBase`. -/
theorem iteratedRemainderPiece_eq_base_of_Ioc (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ)
    (α : ℕ → ℝ) {a b : ℕ} (hab : a < b)
    (h1 : (Nat.floor (alphaSum α a b) : ℝ) < alphaSum α a b)
    {θ : ℝ} (hθ1 : (Nat.floor (alphaSum α a b) : ℝ) < θ)
    (hθ2 : θ ≤ (Nat.floor (alphaSum α a b) : ℝ) + 1)
    (j : ℕ) (y x : CoordinateSpace d) :
    iteratedRemainderPiece N f α a b θ j y x =
      iteratedRemainderPieceBase N f α a b j y x := by
  have hα2 : alphaSum α a b ≤ (Nat.floor (alphaSum α a b) : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hlt_eq : multiIndexLt d θ = multiIndexLt d (alphaSum α a b) := by
    ext k
    rw [mem_multiIndexLt_iff_le hθ1 hθ2, mem_multiIndexLt_iff_le h1 hα2]
  rw [← iteratedRemainderPiece_eq_base_self N f α hab j y x]
  simp only [iteratedRemainderPiece, hab, ite_eq_left_of_eq_true, iteratedPolyPiece, hlt_eq]

end IteratedRemainderDefs

section Lemma29

variable {d : ℕ}

private theorem real_mul_monomial_choose (y x : CoordinateSpace d) {k k₁ : MultiIndex d}
    (hk₁ : k₁ ≤ k) :
    ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) * (MultiIndex.choose k k₁ : ℝ) =
      ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁) *
        (((k - k₁).factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp (k - k₁)) := by
  have hch : (MultiIndex.choose k k₁ : ℝ) =
      (k.factorial : ℝ) / ((k₁.factorial : ℝ) * ((k - k₁).factorial : ℝ)) :=
    MultiIndex.cast_choose_eq_div hk₁
  have hmon : MultiIndex.monomial (y - x).ofLp k =
      MultiIndex.monomial (y - x).ofLp k₁ * MultiIndex.monomial (y - x).ofLp (k - k₁) := by
    rw [← MultiIndex.monomial_add_right, add_comm, MultiIndex.sub_add_cancel hk₁]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero k
  have hk1_ne : (k₁.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero k₁
  have hk2_ne : ((k - k₁).factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero (k - k₁)
  rw [hch, hmon]
  field_simp

private theorem floor_le_floor_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Nat.floor x + Nat.floor y ≤ Nat.floor (x + y) := by
  refine Nat.le_floor ?_
  push_cast
  exact add_le_add (Nat.floor_le hx) (Nat.floor_le hy)

private theorem deg_le_floor_of_lt {n : ℕ} {x : ℝ} (h : (n : ℝ) < x) : n ≤ Nat.floor x := by
  have hlt : (n : ℝ) < (Nat.floor x : ℝ) + 1 := h.trans (Nat.lt_floor_add_one x)
  have hn : n < Nat.floor x + 1 := by exact_mod_cast hlt
  omega

private theorem floor_sub_deg_lt {α : ℕ → ℝ} {a m b : ℕ} (ham : a < m) (hmb : m < b)
    (hα : ∀ i ∈ Finset.Ico a b, 0 ≤ α i) {θ : ℝ}
    (hθ : (Nat.floor (alphaSum α a b) : ℝ) < θ) {k : MultiIndex d}
    (hk : (k.degree : ℝ) < alphaSum α a m) :
    (Nat.floor (alphaSum α m b) : ℝ) < θ - k.degree ∧ (k.degree : ℝ) < θ := by
  have h0_l : 0 ≤ alphaSum α a m :=
    Finset.sum_nonneg fun i hi ↦ hα i (Finset.Ico_subset_Ico_right hmb.le hi)
  have h0_r : 0 ≤ alphaSum α m b :=
    Finset.sum_nonneg fun i hi ↦ hα i (Finset.Ico_subset_Ico_left ham.le hi)
  have hsp : alphaSum α a m + alphaSum α m b = alphaSum α a b :=
    alphaSum_split α ham.le hmb.le
  have hk_fl : k.degree ≤ Nat.floor (alphaSum α a m) := deg_le_floor_of_lt hk
  have hfl_sum : Nat.floor (alphaSum α a m) + Nat.floor (alphaSum α m b) ≤
      Nat.floor (alphaSum α a b) := by
    rw [← hsp]
    exact floor_le_floor_add h0_l h0_r
  have hle_R : (k.degree : ℝ) + (Nat.floor (alphaSum α m b) : ℝ) ≤
      (Nat.floor (alphaSum α a b) : ℝ) := by
    exact_mod_cast (by omega : k.degree + Nat.floor (alphaSum α m b) ≤ Nat.floor (alphaSum α a b))
  refine ⟨by linarith, ?_⟩
  have hfl0 : (0 : ℝ) ≤ (Nat.floor (alphaSum α m b) : ℝ) := Nat.cast_nonneg _
  linarith

private theorem multiIndexLt_subset_of_floor_lt {x θ : ℝ} (h : (Nat.floor x : ℝ) < θ) :
    multiIndexLt d x ⊆ multiIndexLt d θ := by
  intro k hk
  rw [mem_multiIndexLt_iff] at hk ⊢
  have hk_fl : (k.degree : ℝ) ≤ (Nat.floor x : ℝ) := by
    exact_mod_cast deg_le_floor_of_lt hk
  exact hk_fl.trans_lt h

/-- Subinterval subtraction identity for the $\theta$-parameterized dyadic remainder piece:
$\Omega_{[a,b)}^{\theta,j}(y,x) = \Omega^\theta(f_{[a,b)}^j)(y,x) -
\sum_{m=a+1}^{b-1} \sum_{|k| < \alpha_{[a,m)}} \frac{(y-x)^k}{k!} D_{[a,m)}^k(x)
\Omega_{[m,b)}^{\theta - |k|, j}(y, x)$. -/
theorem iteratedRemainderPiece_eq_sub (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) {α : ℕ → ℝ}
    {a b : ℕ} (hab : a < b) (hα : ∀ i ∈ Finset.Ico a b, 0 < α i)
    {θ : ℝ} (hθ : (Nat.floor (alphaSum α a b) : ℝ) < θ) (j : ℕ) (y x : CoordinateSpace d) :
    iteratedRemainderPiece N f α a b θ j y x =
      taylorRemainder θ (iteratedProd N f a b j) y x -
        ∑ m ∈ Finset.Ico (a + 1) b,
          ∑ k ∈ multiIndexLt d (alphaSum α a m),
            ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
              (DFunc N f α a m k x *
                iteratedRemainderPiece N f α m b (θ - k.degree) j y x) := by
  rcases (by omega : b = a + 1 ∨ a + 1 < b) with rfl | hab2
  · rw [iteratedRemainderPiece_singleton, Finset.Ico_self, Finset.sum_empty, sub_zero,
      iteratedProd_singleton]
  · have hα0 : ∀ i ∈ Finset.Ico a b, 0 ≤ α i := fun i hi ↦ (hα i hi).le
    have hD_expand : iteratedPolyPiece N f α a b θ j y x =
        taylorPoly θ (iteratedProd N f a b j) y x -
          ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ k ∈ multiIndexLt d θ,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                  (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
                ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                  ((MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x)) := by
      rw [iteratedPolyPiece, taylorPoly_def]
      calc ∑ k ∈ multiIndexLt d θ,
            ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DSeq N f α a b k j x
          = ∑ k ∈ multiIndexLt d θ,
              (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                  partialDeriv k (iteratedProd N f a b j) x -
                ∑ m ∈ Finset.Ico (a + 1) b,
                  ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                      (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
                    ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                      ((MultiIndex.choose k k₁ : ℝ) •
                        (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [DSeq_eq N f α hab2 k j x, smul_sub, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.smul_sum]
        _ = _ := by
            rw [Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_comm
    have hdiff_m (m : ℕ) (hm : m ∈ Finset.Ico (a + 1) b) :
        ∑ k₁ ∈ multiIndexLt d (alphaSum α a m),
          ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁) •
            (DFunc N f α a m k₁ x *
              iteratedRemainderPiece N f α m b (θ - k₁.degree) j y x) -
        iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x =
        - ∑ k ∈ multiIndexLt d θ,
            ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                ((MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x)) := by
      have hm' := Finset.mem_Ico.1 hm
      have hmb : m < b := hm'.2
      have hsub_piece (k₁ : MultiIndex d) (hk₁ : k₁ ∈ multiIndexLt d (alphaSum α a m)) :
          iteratedRemainderPiece N f α m b (θ - k₁.degree) j y x -
            iteratedRemainderPieceBase N f α m b j y x =
          - ∑ ℓ ∈ (multiIndexLt d (θ - k₁.degree)).filter
                (fun ℓ ↦ alphaSum α m b ≤ (ℓ.degree : ℝ)),
              ((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ) •
                DSeq N f α m b ℓ j x := by
        rw [← iteratedRemainderPiece_eq_base_self N f α hmb j y x]
        simp only [iteratedRemainderPiece, hmb, ite_eq_left_of_eq_true, iteratedPolyPiece]
        have hfl := (floor_sub_deg_lt (by omega : a < m) hmb hα0 hθ
          (mem_multiIndexLt_iff.1 hk₁)).1
        have hsub : multiIndexLt d (alphaSum α m b) ⊆ multiIndexLt d (θ - k₁.degree) :=
          multiIndexLt_subset_of_floor_lt hfl
        have hpart := Finset.sum_filter_add_sum_filter_not (multiIndexLt d (θ - k₁.degree))
          (fun ℓ ↦ (ℓ.degree : ℝ) < alphaSum α m b)
          fun ℓ ↦ ((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ) •
            DSeq N f α m b ℓ j x
        have hflt_eq : (multiIndexLt d (θ - k₁.degree)).filter
            (fun ℓ ↦ (ℓ.degree : ℝ) < alphaSum α m b) = multiIndexLt d (alphaSum α m b) := by
          ext ℓ
          simp only [Finset.mem_filter, mem_multiIndexLt_iff, and_iff_right_iff_imp]
          intro hℓ
          exact mem_multiIndexLt_iff.1 (hsub (mem_multiIndexLt_iff.2 hℓ))
        simp only [not_lt] at hpart
        rw [hflt_eq] at hpart
        rw [← hpart]
        abel
      have hsplit : ∑ k₁ ∈ multiIndexLt d (alphaSum α a m),
            ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁) •
              (DFunc N f α a m k₁ x *
                iteratedRemainderPiece N f α m b (θ - k₁.degree) j y x) -
          iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x =
          - ∑ k₁ ∈ multiIndexLt d (alphaSum α a m),
              ∑ ℓ ∈ (multiIndexLt d (θ - k₁.degree)).filter
                  (fun ℓ ↦ alphaSum α m b ≤ (ℓ.degree : ℝ)),
                ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁) •
                  (DFunc N f α a m k₁ x *
                    (((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ) •
                      DSeq N f α m b ℓ j x)) := by
        rw [iteratedPoly, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
        calc _ = (((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁ : ℝ) : ℂ) *
                DFunc N f α a m k₁ x *
                  (iteratedRemainderPiece N f α m b (θ - k₁.degree) j y x -
                    iteratedRemainderPieceBase N f α m b j y x) := by
              simp only [Complex.real_smul]; ring
          _ = - ∑ ℓ ∈ (multiIndexLt d (θ - k₁.degree)).filter
                  (fun ℓ ↦ alphaSum α m b ≤ (ℓ.degree : ℝ)),
                ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁) •
                  (DFunc N f α a m k₁ x *
                    (((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ) •
                      DSeq N f α m b ℓ j x)) := by
              rw [hsub_piece k₁ hk₁, mul_neg, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              simp only [Complex.real_smul]; ring
      rw [hsplit]
      congr 1
      let S := (multiIndexLt d θ).sigma fun k ↦ (MultiIndex.iicFinset k).filter fun k₁ ↦
        (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)
      let T := (multiIndexLt d (alphaSum α a m)).sigma fun k₁ ↦
        (multiIndexLt d (θ - k₁.degree)).filter fun ℓ ↦ alphaSum α m b ≤ (ℓ.degree : ℝ)
      rw [Finset.sum_sigma', Finset.sum_sigma']
      symm
      refine Finset.sum_bij (fun z _ ↦ ⟨z.2, z.1 - z.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨k, k₁⟩ hz
        dsimp only [S, T] at hz ⊢
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_multiIndexLt_iff,
          MultiIndex.mem_iicFinset_iff] at hz ⊢
        have hdeg : k.degree = k₁.degree + (k - k₁).degree := by
          have := congrArg MultiIndex.degree (MultiIndex.sub_add_cancel hz.2.1)
          rw [MultiIndex.degree_add] at this; omega
        have hcast : (k.degree : ℝ) = (k₁.degree : ℝ) + ((k - k₁).degree : ℝ) := by
          exact_mod_cast hdeg
        exact ⟨hz.2.2.1, ⟨by linarith [hz.1], hz.2.2.2⟩⟩
      · rintro ⟨k, k₁⟩ hz₁ ⟨k', k₁'⟩ hz₂ heq
        simp only [Finset.mem_sigma, Finset.mem_filter,
          MultiIndex.mem_iicFinset_iff] at hz₁ hz₂
        have hfst : k₁ = k₁' := congrArg Sigma.fst heq
        subst hfst
        have hsnd : k - k₁ = k' - k₁ := by simpa using congrArg Sigma.snd heq
        have hk_eq : k = k' := by
          rw [← MultiIndex.sub_add_cancel hz₁.2.1, ← MultiIndex.sub_add_cancel hz₂.2.1, hsnd]
        subst hk_eq
        rfl
      · rintro ⟨k₁, ℓ⟩ hw
        simp only [Finset.mem_sigma, Finset.mem_filter, mem_multiIndexLt_iff,
          MultiIndex.mem_iicFinset_iff] at hw ⊢
        have hdeg : (k₁ + ℓ).degree = k₁.degree + ℓ.degree := MultiIndex.degree_add k₁ ℓ
        have hcast : ((k₁ + ℓ).degree : ℝ) = (k₁.degree : ℝ) + (ℓ.degree : ℝ) := by
          exact_mod_cast hdeg
        refine ⟨⟨k₁ + ℓ, k₁⟩, ⟨by linarith [hw.2.1], fun i ↦ Nat.le_add_right _ _,
          hw.1, ?_⟩, ?_⟩
        · rw [show k₁ + ℓ - k₁ = ℓ from funext fun i ↦ Nat.add_sub_cancel_left _ _]
          exact hw.2.2
        · exact congrArg (Sigma.mk k₁) (funext fun i ↦ Nat.add_sub_cancel_left _ _)
      · rintro ⟨k, k₁⟩ hz
        simp only [Finset.mem_sigma, Finset.mem_filter,
          MultiIndex.mem_iicFinset_iff] at hz
        have hreal := real_mul_monomial_choose y x hz.2.1
        have hrealC :
            ((((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k : ℝ) : ℂ) *
                (((MultiIndex.choose k k₁ : ℕ) : ℝ) : ℂ)) =
              ((((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁ : ℝ) : ℂ) *
                ((((k - k₁).factorial : ℝ)⁻¹ *
                  MultiIndex.monomial (y - x).ofLp (k - k₁) : ℝ) : ℂ)) := by
          exact_mod_cast hreal
        simp only [Complex.real_smul]
        linear_combination (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x) * hrealC
    rw [iteratedRemainderPiece, ite_eq_left_of_eq_true _ _ (eq_true hab), taylorRemainder_def,
      hD_expand]
    have hsum_rel : ∑ m ∈ Finset.Ico (a + 1) b,
          ∑ k₁ ∈ multiIndexLt d (alphaSum α a m),
            ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁) •
              (DFunc N f α a m k₁ x *
                iteratedRemainderPiece N f α m b (θ - k₁.degree) j y x) -
        ∑ m ∈ Finset.Ico (a + 1) b,
          iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x =
        - ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ k ∈ multiIndexLt d θ,
              ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                  (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
                ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                  ((MultiIndex.choose k k₁ : ℝ) •
                    (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl hdiff_m
    have hC : (∑ m ∈ Finset.Ico (a + 1) b,
          ∑ k ∈ multiIndexLt d θ,
            ∑ k₁ ∈ (MultiIndex.iicFinset k).filter (fun k₁ ↦
                (k₁.degree : ℝ) < alphaSum α a m ∧ alphaSum α m b ≤ ((k - k₁).degree : ℝ)),
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                ((MultiIndex.choose k k₁ : ℝ) •
                  (DFunc N f α a m k₁ x * DSeq N f α m b (k - k₁) j x))) =
        ∑ m ∈ Finset.Ico (a + 1) b,
            iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x -
          ∑ m ∈ Finset.Ico (a + 1) b,
            ∑ k₁ ∈ multiIndexLt d (alphaSum α a m),
              ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁) •
                (DFunc N f α a m k₁ x *
                  iteratedRemainderPiece N f α m b (θ - k₁.degree) j y x) := by
      rw [← neg_inj, ← hsum_rel]; ring
    rw [hC]
    ring

private theorem iteratedRemainderPiece_recurrence_aux (N : ℕ) (α : ℕ → ℝ) :
    ∀ len : ℕ, ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ} {a b : ℕ},
      a + 1 < b → b - a - 1 = len →
      (∀ i ∈ Finset.Ico a b, 0 < α i) →
      (∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j)) →
      ∀ {θ : ℝ}, (Nat.floor (alphaSum α a b) : ℝ) < θ →
      ∀ (j : ℕ) (y x : CoordinateSpace d),
        iteratedRemainderPiece N f α a b θ j y x =
          (∑ i ∈ Finset.range (j - N), iteratedRemainderPiece N f α a (b - 1) θ i y x) *
              f (b - 1) j y +
            ∑ k ∈ multiIndexLt d θ,
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                (CSeq N f α a (b - 1) k j x *
                  taylorRemainder (θ - k.degree) (f (b - 1) j) y x) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro f a b hab hlen hα hf_cd θ hθ j y x
    have hα_l : ∀ i ∈ Finset.Ico a (b - 1), 0 < α i := fun i hi ↦
      hα i (Finset.Ico_subset_Ico_right (by omega) hi)
    have hfloor_l : (Nat.floor (alphaSum α a (b - 1)) : ℝ) < θ := by
      have hsp : alphaSum α a (b - 1) + α (b - 1) = alphaSum α a b := by
        rw [alphaSum_def, alphaSum_def, ← Finset.sum_Ico_succ_top (by omega : a ≤ b - 1) α,
          show b - 1 + 1 = b by omega]
      have hle : alphaSum α a (b - 1) ≤ alphaSum α a b := by
        have hp := (hα (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)).le
        linarith
      have hfl : (Nat.floor (alphaSum α a (b - 1)) : ℝ) ≤ (Nat.floor (alphaSum α a b) : ℝ) := by
        exact_mod_cast Nat.floor_mono hle
      exact hfl.trans_lt hθ
    have hcd_prev : ∀ i : ℕ, ContDiff ℝ ∞ (iteratedProd N f a (b - 1) i) :=
      contDiff_iteratedProd N fun i hi j' ↦
        hf_cd i (Finset.Ico_subset_Ico_right (by omega) hi) j'
    have hcd_sum : ContDiff ℝ ∞ (partialSumLt N (iteratedProd N f a (b - 1)) j) :=
      ContDiff.sum fun i _ ↦ hcd_prev i
    have hcd_last : ContDiff ℝ ∞ (f (b - 1) j) :=
      hf_cd (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩) j
    have hprod_eq : iteratedProd N f a b j =
        fun z ↦ partialSumLt N (iteratedProd N f a (b - 1)) j z * f (b - 1) j z := by
      funext z
      have hlt : a < b - 1 := by omega
      have hpred : (b - 1) + 1 = b := by omega
      calc iteratedProd N f a b j z
          = iteratedProd N f a ((b - 1) + 1) j z := by rw [hpred]
        _ = bpairProd N (iteratedProd N f a (b - 1)) (f (b - 1)) j z := by
            rw [iteratedProd_succ N f hlt]
        _ = partialSumLt N (iteratedProd N f a (b - 1)) j z * f (b - 1) j z := rfl
    have hI : taylorRemainder θ (iteratedProd N f a b j) y x =
        (∑ i ∈ Finset.range (j - N), taylorRemainder θ (iteratedProd N f a (b - 1) i) y x) *
            f (b - 1) j y +
          ∑ k ∈ multiIndexLt d θ,
            ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
              (partialDeriv k (partialSumLt N (iteratedProd N f a (b - 1)) j) x *
                taylorRemainder (θ - k.degree) (f (b - 1) j) y x) := by
      rw [hprod_eq, taylorRemainder_mul θ (hcd_sum.of_le (by exact_mod_cast le_top))
        (hcd_last.of_le (by exact_mod_cast le_top)) y x]
      congr 2
      have hfn : partialSumLt N (iteratedProd N f a (b - 1)) j =
          ∑ i ∈ Finset.range (j - N), iteratedProd N f a (b - 1) i := by
        funext z; simp [partialSumLt_apply]
      rw [hfn, taylorRemainder_sum (Finset.range (j - N)) θ fun i _ ↦
        (hcd_prev i).of_le (by exact_mod_cast le_top)]
    have hII_m (m : ℕ) (hm : m ∈ Finset.Ico (a + 1) (b - 1)) :
        ∑ k ∈ multiIndexLt d (alphaSum α a m),
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (DFunc N f α a m k x *
              iteratedRemainderPiece N f α m b (θ - k.degree) j y x) =
        (∑ i ∈ Finset.range (j - N),
            ∑ k ∈ multiIndexLt d (alphaSum α a m),
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                (DFunc N f α a m k x *
                  iteratedRemainderPiece N f α m (b - 1) (θ - k.degree) i y x)) *
            f (b - 1) j y +
          ∑ p ∈ multiIndexLt d θ,
            ∑ k ∈ (MultiIndex.iicFinset p).filter (fun k ↦ (k.degree : ℝ) < alphaSum α a m),
              ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
                ((MultiIndex.choose p k : ℝ) •
                  (DFunc N f α a m k x * CSeq N f α m (b - 1) (p - k) j x *
                    taylorRemainder (θ - p.degree) (f (b - 1) j) y x)) := by
      have hm' := Finset.mem_Ico.1 hm
      have hα_m : ∀ i ∈ Finset.Ico m b, 0 < α i := fun i hi ↦
        hα i (Finset.Ico_subset_Ico_left (by omega) hi)
      have hf_m : ∀ i ∈ Finset.Ico m b, ∀ j' : ℕ, ContDiff ℝ ∞ (f i j') := fun i hi j' ↦
        hf_cd i (Finset.Ico_subset_Ico_left (by omega) hi) j'
      have hlt_m : b - m - 1 < len := by omega
      have h_inner (k : MultiIndex d) (hk : k ∈ multiIndexLt d (alphaSum α a m)) :
          iteratedRemainderPiece N f α m b (θ - k.degree) j y x =
            (∑ i ∈ Finset.range (j - N),
                iteratedRemainderPiece N f α m (b - 1) (θ - k.degree) i y x) *
                f (b - 1) j y +
              ∑ ℓ ∈ multiIndexLt d (θ - k.degree),
                ((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ) •
                  (CSeq N f α m (b - 1) ℓ j x *
                    taylorRemainder ((θ - k.degree) - ℓ.degree) (f (b - 1) j) y x) := by
        have hfl_m := (floor_sub_deg_lt (by omega : a < m) (by omega : m < b)
          (fun i hi ↦ (hα i hi).le) hθ (mem_multiIndexLt_iff.1 hk)).1
        exact ih (b - m - 1) hlt_m (by omega) rfl hα_m hf_m hfl_m j y x
      calc ∑ k ∈ multiIndexLt d (alphaSum α a m),
            ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
              (DFunc N f α a m k x *
                iteratedRemainderPiece N f α m b (θ - k.degree) j y x)
          = ∑ k ∈ multiIndexLt d (alphaSum α a m),
              (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                  (DFunc N f α a m k x *
                    ((∑ i ∈ Finset.range (j - N),
                        iteratedRemainderPiece N f α m (b - 1) (θ - k.degree) i y x) *
                      f (b - 1) j y)) +
                ∑ ℓ ∈ multiIndexLt d (θ - k.degree),
                  ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                    (DFunc N f α a m k x *
                      (((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ) •
                        (CSeq N f α m (b - 1) ℓ j x *
                          taylorRemainder ((θ - k.degree) - ℓ.degree) (f (b - 1) j) y x)))) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [h_inner k hk, mul_add, smul_add, Finset.mul_sum, Finset.smul_sum]
        _ = _ := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_mul]
              trans ∑ k ∈ multiIndexLt d (alphaSum α a m), ∑ i ∈ Finset.range (j - N),
                  ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                    (DFunc N f α a m k x *
                      (iteratedRemainderPiece N f α m (b - 1) (θ - k.degree) i y x *
                        f (b - 1) j y))
              · refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                simp only [Complex.real_smul]; ring
            · let S := (multiIndexLt d (alphaSum α a m)).sigma fun k ↦
                multiIndexLt d (θ - k.degree)
              let T := (multiIndexLt d θ).sigma fun p ↦
                (MultiIndex.iicFinset p).filter fun k ↦ (k.degree : ℝ) < alphaSum α a m
              rw [Finset.sum_sigma', Finset.sum_sigma']
              refine Finset.sum_bij (fun z _ ↦ ⟨z.1 + z.2, z.1⟩) ?_ ?_ ?_ ?_
              · rintro ⟨k, ℓ⟩ hz
                dsimp only [S, T] at hz ⊢
                simp only [Finset.mem_sigma, Finset.mem_filter, mem_multiIndexLt_iff,
                  MultiIndex.mem_iicFinset_iff] at hz ⊢
                have hdeg : (k + ℓ).degree = k.degree + ℓ.degree := MultiIndex.degree_add k ℓ
                have hcast : ((k + ℓ).degree : ℝ) = (k.degree : ℝ) + (ℓ.degree : ℝ) := by
                  exact_mod_cast hdeg
                exact ⟨by linarith [hz.2], fun i ↦ Nat.le_add_right _ _, hz.1⟩
              · rintro ⟨k, ℓ⟩ _ ⟨k', ℓ'⟩ _ heq
                have hfst : k + ℓ = k' + ℓ' := congrArg Sigma.fst heq
                have hsnd : k = k' := by simpa using congrArg Sigma.snd heq
                subst hsnd
                have hℓ : ℓ = ℓ' := by
                  ext i
                  have := congrArg (fun p : MultiIndex d ↦ p i) hfst
                  simp only [Pi.add_apply] at this; omega
                subst hℓ
                rfl
              · rintro ⟨p, k⟩ hw
                simp only [Finset.mem_sigma, Finset.mem_filter, mem_multiIndexLt_iff,
                  MultiIndex.mem_iicFinset_iff] at hw ⊢
                have hdeg : p.degree = k.degree + (p - k).degree := by
                  have := congrArg MultiIndex.degree (MultiIndex.sub_add_cancel hw.2.1)
                  rw [MultiIndex.degree_add] at this; omega
                have hcast : (p.degree : ℝ) = (k.degree : ℝ) + ((p - k).degree : ℝ) := by
                  exact_mod_cast hdeg
                exact ⟨⟨k, p - k⟩, ⟨hw.2.2, by linarith [hw.1]⟩,
                  congrArg (fun q ↦ Sigma.mk q k)
                    (by rw [add_comm, MultiIndex.sub_add_cancel hw.2.1])⟩
              · rintro ⟨k, ℓ⟩ _
                dsimp only
                have hk_le : k ≤ k + ℓ := fun i ↦ Nat.le_add_right _ _
                have hsub_eq : (k + ℓ) - k = ℓ := by
                  ext i; simp only [Pi.sub_apply, Pi.add_apply]; omega
                have hreal := real_mul_monomial_choose y x hk_le
                rw [hsub_eq] at hreal
                have hdeg : (k + ℓ).degree = k.degree + ℓ.degree := MultiIndex.degree_add k ℓ
                have hcast : ((k + ℓ).degree : ℝ) = (k.degree : ℝ) + (ℓ.degree : ℝ) := by
                  exact_mod_cast hdeg
                have hrealC :
                    ((((k + ℓ).factorial : ℝ)⁻¹ *
                        MultiIndex.monomial (y - x).ofLp (k + ℓ) : ℝ) : ℂ) *
                      (((MultiIndex.choose (k + ℓ) k : ℕ) : ℝ) : ℂ) =
                      ((((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k : ℝ) : ℂ) *
                        (((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ : ℝ) : ℂ)) := by
                  exact_mod_cast hreal
                simp only [Complex.real_smul, sub_sub]
                rw [← hcast, hsub_eq]
                linear_combination
                  (DFunc N f α a m k x * CSeq N f α m (b - 1) ℓ j x *
                    taylorRemainder (θ - ((k + ℓ).degree : ℝ)) (f (b - 1) j) y x) * (-hrealC)
    have hIco : Finset.Ico (a + 1) b = insert (b - 1) (Finset.Ico (a + 1) (b - 1)) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [iteratedRemainderPiece_eq_sub N f (by omega) hα hθ j y x, hI, hIco,
      Finset.sum_insert (by simp)]
    have hII_last :
        ∑ k ∈ multiIndexLt d (alphaSum α a (b - 1)),
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (DFunc N f α a (b - 1) k x *
              iteratedRemainderPiece N f α (b - 1) b (θ - k.degree) j y x) =
        ∑ p ∈ multiIndexLt d θ,
          ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
            ((if (p.degree : ℝ) < alphaSum α a (b - 1) then DFunc N f α a (b - 1) p x else 0) *
              taylorRemainder (θ - p.degree) (f (b - 1) j) y x) := by
      have hsub_lt : multiIndexLt d (alphaSum α a (b - 1)) ⊆ multiIndexLt d θ :=
        multiIndexLt_subset_of_floor_lt hfloor_l
      trans ∑ p ∈ multiIndexLt d θ,
          if (p.degree : ℝ) < alphaSum α a (b - 1) then
            ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
              (DFunc N f α a (b - 1) p x * taylorRemainder (θ - p.degree) (f (b - 1) j) y x)
          else 0
      · symm
        rw [← Finset.sum_filter]
        have hflt : (multiIndexLt d θ).filter (fun p ↦ (p.degree : ℝ) < alphaSum α a (b - 1)) =
            multiIndexLt d (alphaSum α a (b - 1)) := by
          ext p
          simp only [Finset.mem_filter, mem_multiIndexLt_iff, and_iff_right_iff_imp]
          intro hp; exact mem_multiIndexLt_iff.1 (hsub_lt (mem_multiIndexLt_iff.2 hp))
        rw [hflt]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsing : iteratedRemainderPiece N f α (b - 1) b (θ - k.degree) j y x =
            taylorRemainder (θ - k.degree) (f (b - 1) j) y x := by
          have hb_eq : b = (b - 1) + 1 := by omega
          conv_lhs => rw [hb_eq]
          exact iteratedRemainderPiece_singleton N f α (b - 1) (θ - k.degree) j y x
        rw [hsing]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> simp
    have hsum_II_m :
        ∑ m ∈ Finset.Ico (a + 1) (b - 1),
          ∑ k ∈ multiIndexLt d (alphaSum α a m),
            ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
              (DFunc N f α a m k x *
                iteratedRemainderPiece N f α m b (θ - k.degree) j y x) =
        (∑ i ∈ Finset.range (j - N),
            ∑ m ∈ Finset.Ico (a + 1) (b - 1),
              ∑ k ∈ multiIndexLt d (alphaSum α a m),
                ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                  (DFunc N f α a m k x *
                    iteratedRemainderPiece N f α m (b - 1) (θ - k.degree) i y x)) *
            f (b - 1) j y +
          ∑ p ∈ multiIndexLt d θ,
            ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
              ((∑ m ∈ Finset.Ico (a + 1) (b - 1),
                  ∑ k ∈ (MultiIndex.iicFinset p).filter
                      (fun k ↦ (k.degree : ℝ) < alphaSum α a m),
                    (MultiIndex.choose p k : ℝ) •
                      (DFunc N f α a m k x * CSeq N f α m (b - 1) (p - k) j x)) *
                taylorRemainder (θ - p.degree) (f (b - 1) j) y x) := by
      rw [Finset.sum_congr rfl hII_m, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_mul]
        congr 1
        exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Complex.real_smul]; ring
    rw [hII_last, hsum_II_m]
    have hterm1 : (∑ i ∈ Finset.range (j - N),
          taylorRemainder θ (iteratedProd N f a (b - 1) i) y x) * f (b - 1) j y -
        (∑ i ∈ Finset.range (j - N),
            ∑ m ∈ Finset.Ico (a + 1) (b - 1),
              ∑ k ∈ multiIndexLt d (alphaSum α a m),
                ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                  (DFunc N f α a m k x *
                    iteratedRemainderPiece N f α m (b - 1) (θ - k.degree) i y x)) *
            f (b - 1) j y =
        (∑ i ∈ Finset.range (j - N), iteratedRemainderPiece N f α a (b - 1) θ i y x) *
          f (b - 1) j y := by
      rw [← sub_mul, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (iteratedRemainderPiece_eq_sub N f (by omega) hα_l hfloor_l i y x).symm
    have hterm2 : ∑ p ∈ multiIndexLt d θ,
          ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
            (partialDeriv p (partialSumLt N (iteratedProd N f a (b - 1)) j) x *
              taylorRemainder (θ - p.degree) (f (b - 1) j) y x) -
        ∑ p ∈ multiIndexLt d θ,
          ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
            ((if (p.degree : ℝ) < alphaSum α a (b - 1) then DFunc N f α a (b - 1) p x else 0) *
              taylorRemainder (θ - p.degree) (f (b - 1) j) y x) -
        ∑ p ∈ multiIndexLt d θ,
          ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
            ((∑ m ∈ Finset.Ico (a + 1) (b - 1),
                ∑ k ∈ (MultiIndex.iicFinset p).filter
                    (fun k ↦ (k.degree : ℝ) < alphaSum α a m),
                  (MultiIndex.choose p k : ℝ) •
                    (DFunc N f α a m k x * CSeq N f α m (b - 1) (p - k) j x)) *
              taylorRemainder (θ - p.degree) (f (b - 1) j) y x) =
        ∑ p ∈ multiIndexLt d θ,
          ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
            (CSeq N f α a (b - 1) p j x * taylorRemainder (θ - p.degree) (f (b - 1) j) y x) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← smul_sub, ← smul_sub, ← sub_mul, ← sub_mul, CSeq_eq N f α (by omega : a < b - 1)]
    calc ((∑ i ∈ Finset.range (j - N),
            taylorRemainder θ (iteratedProd N f a (b - 1) i) y x) * f (b - 1) j y +
          ∑ p ∈ multiIndexLt d θ,
            ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
              (partialDeriv p (partialSumLt N (iteratedProd N f a (b - 1)) j) x *
                taylorRemainder (θ - p.degree) (f (b - 1) j) y x)) -
          (∑ p ∈ multiIndexLt d θ,
            ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
              ((if (p.degree : ℝ) < alphaSum α a (b - 1) then DFunc N f α a (b - 1) p x else 0) *
                taylorRemainder (θ - p.degree) (f (b - 1) j) y x) +
          ((∑ i ∈ Finset.range (j - N),
              ∑ m ∈ Finset.Ico (a + 1) (b - 1),
                ∑ k ∈ multiIndexLt d (alphaSum α a m),
                  ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                    (DFunc N f α a m k x *
                      iteratedRemainderPiece N f α m (b - 1) (θ - k.degree) i y x)) *
              f (b - 1) j y +
            ∑ p ∈ multiIndexLt d θ,
              ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
                ((∑ m ∈ Finset.Ico (a + 1) (b - 1),
                    ∑ k ∈ (MultiIndex.iicFinset p).filter
                        (fun k ↦ (k.degree : ℝ) < alphaSum α a m),
                      (MultiIndex.choose p k : ℝ) •
                        (DFunc N f α a m k x * CSeq N f α m (b - 1) (p - k) j x)) *
                  taylorRemainder (θ - p.degree) (f (b - 1) j) y x)))
        = ((∑ i ∈ Finset.range (j - N),
              taylorRemainder θ (iteratedProd N f a (b - 1) i) y x) * f (b - 1) j y -
            (∑ i ∈ Finset.range (j - N),
                ∑ m ∈ Finset.Ico (a + 1) (b - 1),
                  ∑ k ∈ multiIndexLt d (alphaSum α a m),
                    ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                      (DFunc N f α a m k x *
                        iteratedRemainderPiece N f α m (b - 1) (θ - k.degree) i y x)) *
                f (b - 1) j y) +
          (∑ p ∈ multiIndexLt d θ,
            ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
              (partialDeriv p (partialSumLt N (iteratedProd N f a (b - 1)) j) x *
                taylorRemainder (θ - p.degree) (f (b - 1) j) y x) -
            ∑ p ∈ multiIndexLt d θ,
              ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
                ((if (p.degree : ℝ) < alphaSum α a (b - 1) then DFunc N f α a (b - 1) p x else 0) *
                  taylorRemainder (θ - p.degree) (f (b - 1) j) y x) -
            ∑ p ∈ multiIndexLt d θ,
              ((p.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p) •
                ((∑ m ∈ Finset.Ico (a + 1) (b - 1),
                    ∑ k ∈ (MultiIndex.iicFinset p).filter
                        (fun k ↦ (k.degree : ℝ) < alphaSum α a m),
                      (MultiIndex.choose p k : ℝ) •
                        (DFunc N f α a m k x * CSeq N f α m (b - 1) (p - k) j x)) *
                  taylorRemainder (θ - p.degree) (f (b - 1) j) y x)) := by ring
      _ = _ := by rw [hterm1, hterm2]

/-- Recurrence formula for the $\theta$-parameterized dyadic remainder piece when `a + 1 < b` and
`θ > ⌊α_{[a, b)}⌋₊`:
$\Omega_{[a, b)}^{\theta, j}(y, x) = \Omega_{[a, b - 1)}^{\theta, < j - N}(y, x) f_{b - 1}^j(y) +
\sum_{|k| < \theta} \frac{(y - x)^k}{k!} C_{[a, b - 1)}^{k, j}(x)
\Omega^{\theta - |k|}(f_{b - 1}^j)(y, x)$. -/
theorem iteratedRemainderPiece_recurrence (N : ℕ) (f : ℕ → ℕ → CoordinateSpace d → ℂ) {α : ℕ → ℝ}
    {a b : ℕ} (hab : a + 1 < b) (hα : ∀ i ∈ Finset.Ico a b, 0 < α i)
    (hf_cd : ∀ i ∈ Finset.Ico a b, ∀ j : ℕ, ContDiff ℝ ∞ (f i j))
    {θ : ℝ} (hθ : (Nat.floor (alphaSum α a b) : ℝ) < θ) (j : ℕ) (y x : CoordinateSpace d) :
    iteratedRemainderPiece N f α a b θ j y x =
      (∑ i ∈ Finset.range (j - N), iteratedRemainderPiece N f α a (b - 1) θ i y x) *
          f (b - 1) j y +
        ∑ k ∈ multiIndexLt d θ,
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (CSeq N f α a (b - 1) k j x *
              taylorRemainder (θ - k.degree) (f (b - 1) j) y x) :=
  iteratedRemainderPiece_recurrence_aux N α (b - a - 1) hab rfl hα hf_cd hθ j y x

end Lemma29

section Theorem28

variable {d : ℕ}

private theorem norm_taylorRemainder_dyadicBlock_le (d : ℕ) {R α : ℝ} (hR : 0 < R)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℕ → CoordinateSpace d → ℂ}, IsDyadicBlockSeq R α ∞ ∞ f →
      ∀ {θ : ℝ}, (m : ℝ) < θ → θ < (m + 1 : ℝ) →
      ∀ (j : ℕ) (y x : CoordinateSpace d),
        ‖taylorRemainder θ (f j) y x‖ ≤
          C * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - θ))) * ‖y - x‖ ^ θ := by
  let Kb : ℕ → ℝ := fun n ↦ ∑ k ∈ multiIndexEq d n, bernsteinConst d k * R ^ n
  have hKb0 (n : ℕ) : 0 ≤ Kb n := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (bernsteinConst_nonneg d k) (pow_nonneg hR.le n)
  let C_pre : ℝ := ((d ^ m : ℝ) / (m.factorial : ℝ) + ((multiIndexEq d m).card : ℝ)) * Kb m
  let C_sup : ℝ := ((d ^ (m + 1) : ℝ) / ((m + 1 : ℕ).factorial : ℝ)) * Kb (m + 1)
  have hCpre0 : 0 ≤ C_pre := mul_nonneg (by positivity) (hKb0 m)
  have hCsup0 : 0 ≤ C_sup := mul_nonneg (by positivity) (hKb0 (m + 1))
  refine ⟨max C_pre C_sup, le_max_of_le_left hCpre0,
    fun {f} hf {θ} hθ₁ hθ₂ j y x ↦ ?_⟩
  have hbd (n : ℕ) (k : MultiIndex d) (hk : k ∈ multiIndexEq d n) (z : CoordinateSpace d) :
      ‖partialDeriv k (f j) z‖ ≤
        Kb n * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - n))) := by
    have hk_deg := mem_multiIndexEq_iff.1 hk
    have hpd := isDyadicBlockSeq_partialDerivSeq k hf
    have hle := (norm_dyadicBlock_le hpd.1 j z).trans
      (mul_le_mul_of_nonneg_left hpd.2 (by positivity))
    rw [hk_deg] at hle
    have hk_sum : bernsteinConst d k * R ^ n ≤ Kb n :=
      Finset.single_le_sum
        (fun k' _ ↦ mul_nonneg (bernsteinConst_nonneg d k') (pow_nonneg hR.le n)) hk
    have hdn0 : 0 ≤ dyadicNorm α ∞ ∞ f := dyadicNorm_nonneg _ _ _ _
    calc ‖partialDeriv k (f j) z‖
        ≤ (2 : ℝ) ^ (-((j : ℝ) * (α - n))) * (bernsteinConst d k * R ^ n * dyadicNorm α ∞ ∞ f) :=
          hle
      _ = (bernsteinConst d k * R ^ n) * dyadicNorm α ∞ ∞ f *
            (2 : ℝ) ^ (-((j : ℝ) * (α - n))) := by ring
      _ ≤ Kb n * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - n))) := by gcongr
  have h1 : ‖taylorRemainder θ (f j) y x‖ ≤
      (C_pre * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - m)))) * ‖y - x‖ ^ m :=
    (norm_taylorRemainder_le_pred_of_sup hθ₁ hθ₂.le
      ((hf.2.1 j).of_le (by exact_mod_cast le_top)) (hbd m) y x).trans_eq
      (by dsimp only [C_pre]; ring)
  have h2 : ‖taylorRemainder θ (f j) y x‖ ≤
      (C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))))) *
        ‖y - x‖ ^ (m + 1) :=
    (norm_taylorRemainder_le_of_sup hθ₁ hθ₂.le
      ((hf.2.1 j).of_le (by exact_mod_cast le_top)) (hbd (m + 1)) y x).trans_eq
      (by dsimp only [C_sup]; push_cast; ring)
  have hint := rpow_interp_bound hθ₁ hθ₂ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hCpre0 (dyadicNorm_nonneg _ _ _ _)) (by positivity))
    (mul_nonneg (mul_nonneg hCsup0 (dyadicNorm_nonneg _ _ _ _)) (by positivity))
    (norm_nonneg _) h1 h2
  have hc_sum : ((m + 1 : ℝ) - θ) + (θ - (m : ℝ)) = 1 := by ring
  have hc1 : 0 < (m + 1 : ℝ) - θ := sub_pos.2 hθ₂
  have hc2 : 0 < θ - (m : ℝ) := sub_pos.2 hθ₁
  have hA : (C_pre * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - m)))) ^
        ((m + 1 : ℝ) - θ) *
      (C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))))) ^
        (θ - (m : ℝ)) ≤
      max C_pre C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - θ))) := by
    rw [Real.mul_rpow (mul_nonneg hCpre0 (dyadicNorm_nonneg _ _ _ _)) (by positivity),
      Real.mul_rpow hCpre0 (dyadicNorm_nonneg _ _ _ _), ← Real.rpow_mul (by positivity),
      Real.mul_rpow (mul_nonneg hCsup0 (dyadicNorm_nonneg _ _ _ _)) (by positivity),
      Real.mul_rpow hCsup0 (dyadicNorm_nonneg _ _ _ _), ← Real.rpow_mul (by positivity)]
    have hC_prod : C_pre ^ ((m + 1 : ℝ) - θ) * C_sup ^ (θ - (m : ℝ)) ≤ max C_pre C_sup :=
      calc C_pre ^ ((m + 1 : ℝ) - θ) * C_sup ^ (θ - (m : ℝ))
          ≤ (max C_pre C_sup) ^ ((m + 1 : ℝ) - θ) * (max C_pre C_sup) ^ (θ - (m : ℝ)) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = (max C_pre C_sup) ^ (((m + 1 : ℝ) - θ) + (θ - (m : ℝ))) :=
            (Real.rpow_add' (le_max_of_le_left hCpre0) (by rw [hc_sum]; exact one_ne_zero)).symm
        _ = max C_pre C_sup := by rw [hc_sum, Real.rpow_one]
    have hdn_prod : (dyadicNorm α ∞ ∞ f) ^ ((m + 1 : ℝ) - θ) *
        (dyadicNorm α ∞ ∞ f) ^ (θ - (m : ℝ)) = dyadicNorm α ∞ ∞ f := by
      rw [← Real.rpow_add' (dyadicNorm_nonneg _ _ _ _) (by rw [hc_sum]; exact one_ne_zero),
        hc_sum, Real.rpow_one]
    have h2_prod : (2 : ℝ) ^ (-((j : ℝ) * (α - m)) * ((m + 1 : ℝ) - θ)) *
        (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))) * (θ - (m : ℝ))) =
        (2 : ℝ) ^ (-((j : ℝ) * (α - θ))) := by
      rw [← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    calc (C_pre ^ ((m + 1 : ℝ) - θ) * (dyadicNorm α ∞ ∞ f) ^ ((m + 1 : ℝ) - θ) *
          (2 : ℝ) ^ (-((j : ℝ) * (α - m)) * ((m + 1 : ℝ) - θ))) *
          (C_sup ^ (θ - (m : ℝ)) * (dyadicNorm α ∞ ∞ f) ^ (θ - (m : ℝ)) *
            (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))) * (θ - (m : ℝ))))
        = (C_pre ^ ((m + 1 : ℝ) - θ) * C_sup ^ (θ - (m : ℝ))) *
            ((dyadicNorm α ∞ ∞ f) ^ ((m + 1 : ℝ) - θ) *
              (dyadicNorm α ∞ ∞ f) ^ (θ - (m : ℝ))) *
            ((2 : ℝ) ^ (-((j : ℝ) * (α - m)) * ((m + 1 : ℝ) - θ)) *
              (2 : ℝ) ^ (-((j : ℝ) * (α - (m + 1 : ℕ))) * (θ - (m : ℝ)))) := by ring
      _ ≤ max C_pre C_sup * dyadicNorm α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - θ))) := by
          rw [hdn_prod, h2_prod]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_prod (dyadicNorm_nonneg _ _ _ _)) (by positivity)
  exact hint.trans (mul_le_mul_of_nonneg_right hA (by positivity))

private theorem pow_mul_rpow_sub_eq {r θ : ℝ} {n : ℕ} (hr : 0 ≤ r) (hn : (n : ℝ) < θ) :
    r ^ n * r ^ (θ - (n : ℝ)) = r ^ θ := by
  have hθ : 0 < θ := lt_of_le_of_lt (Nat.cast_nonneg n) hn
  have hsub : 0 < θ - (n : ℝ) := sub_pos.2 hn
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [Real.zero_rpow hsub.ne', mul_zero, Real.zero_rpow hθ.ne']
  · rw [← Real.rpow_natCast r n, ← Real.rpow_add hr_pos]
    congr 1; ring

private theorem iteratedRemainderPiece_uniform_bound_aux (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ : ℕ}
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀) :
    ∀ len : ℕ, ∀ {a b : ℕ} (M : ℕ) {θ_lo θ_hi : ℝ},
      a₀ ≤ a → a < b → b ≤ b₀ → b - a - 1 = len →
      (M : ℝ) < θ_lo → θ_lo ≤ θ_hi → θ_hi < (M + 1 : ℝ) →
      Nat.floor (alphaSum α a b) ≤ M →
      (a + 1 < b → alphaSum α a (b - 1) < θ_lo) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
          (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
          ∀ {θ : ℝ}, θ ∈ Set.Icc θ_lo θ_hi → ∀ (j : ℕ) (y x : CoordinateSpace d),
            ‖iteratedRemainderPiece N f α a b θ j y x‖ ≤
              C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro a b M θ_lo θ_hi ha0 hab hb0 hlen hM1 hθ_le hM2 hfloor hprev
    rcases (by omega : b = a + 1 ∨ a + 1 < b) with rfl | hab2
    · obtain ⟨C, hC0, hT⟩ :=
        norm_taylorRemainder_dyadicBlock_le d (hR a (Finset.mem_Ico.2 ⟨ha0, by omega⟩)) M
      refine ⟨C, hC0, fun {f} hf {θ} hθ j y x ↦ ?_⟩
      rw [iteratedRemainderPiece_singleton, Nat.Ico_succ_singleton, Finset.prod_singleton,
        alphaSum_singleton]
      exact hT (hf a (Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_add_one a⟩))
        (hM1.trans_le hθ.1) (hθ.2.trans_lt hM2) j y x
    · have hlt_prev : b - 1 - a - 1 < len := by omega
      have hα_last : 0 < α (b - 1) := hα (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hsum_split : alphaSum α a (b - 1) + α (b - 1) = alphaSum α a b := by
        rw [alphaSum_def, alphaSum_def, ← Finset.sum_Ico_succ_top (by omega : a ≤ b - 1) α,
          Nat.sub_add_cancel (by omega)]
      have hfloor_prev : Nat.floor (alphaSum α a (b - 1)) ≤ M :=
        (Nat.floor_mono (by linarith)).trans hfloor
      have hprev_prev : a + 1 < b - 1 → alphaSum α a (b - 1 - 1) < θ_lo := fun h2 ↦ by
        have hα_prev2 : 0 < α (b - 2) := hα (b - 2) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        have hsp2 : alphaSum α a (b - 2) + α (b - 2) = alphaSum α a (b - 1) := by
          rw [alphaSum_def, alphaSum_def, ← Finset.sum_Ico_succ_top (by omega : a ≤ b - 2) α,
            show b - 2 + 1 = b - 1 by omega]
        rw [show b - 1 - 1 = b - 2 by omega]
        linarith [hprev hab2]
      obtain ⟨C₁, hC₁0, h₁⟩ := ih (b - 1 - a - 1) hlt_prev M ha0 (by omega) (by omega)
        rfl hM1 hθ_le hM2 hfloor_prev hprev_prev
      let η_lo : ℝ := θ_lo - alphaSum α a (b - 1)
      have hη_lo : 0 < η_lo := sub_pos.2 (hprev hab2)
      have h2η_gt1 : (1 : ℝ) < (2 : ℝ) ^ η_lo := Real.one_lt_rpow one_lt_two hη_lo
      let K₁ : ℝ := ((2 : ℝ) ^ η_lo - 1)⁻¹ * C₁
      have hK₁0 : 0 ≤ K₁ := mul_nonneg (inv_nonneg.2 (sub_nonneg.2 h2η_gt1.le)) hC₁0
      let S : Finset (MultiIndex d) := multiIndexLt d (M + 1 : ℝ)
      choose C_C hCC0 hCC using fun k : MultiIndex d ↦
        norm_CSeq_le N ha0 (by omega : a < b - 1) (by omega : b - 1 ≤ b₀) hR hα hNI k
      choose C_T hCT0 hCT using fun k : MultiIndex d ↦
        norm_taylorRemainder_dyadicBlock_le d
          (hR (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) (M - k.degree)
      let K₂ : ℝ := ∑ k ∈ S, C_C k * C_T k
      have hK₂0 : 0 ≤ K₂ := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCC0 k) (hCT0 k)
      refine ⟨K₁ + K₂, add_nonneg hK₁0 hK₂0, fun {f} hf {θ} hθ j y x ↦ ?_⟩
      have hf_prev : ∀ i ∈ Finset.Ico a (b - 1), IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
        fun i hi ↦ hf i (Finset.Ico_subset_Ico_right (by omega) hi)
      have hlast := hf (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hα_ab : ∀ i ∈ Finset.Ico a b, 0 < α i :=
        fun i hi ↦ hα i (Finset.Ico_subset_Ico ha0 hb0 hi)
      have hf_cd : ∀ i ∈ Finset.Ico a b, ∀ j' : ℕ, ContDiff ℝ ∞ (f i j') :=
        fun i hi j' ↦ (hf i hi).2.1 j'
      have hθ_floor : (Nat.floor (alphaSum α a b) : ℝ) < θ := by
        have hfl_cast : (Nat.floor (alphaSum α a b) : ℝ) ≤ M := by exact_mod_cast hfloor
        exact hfl_cast.trans_lt (hM1.trans_le hθ.1)
      have hθ1 : (M : ℝ) < θ := hM1.trans_le hθ.1
      have hθ2 : θ < (M + 1 : ℝ) := hθ.2.trans_lt hM2
      have hP_eq : (∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
          dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1)) =
          ∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i) := by
        rw [← Finset.prod_Ico_succ_top (by omega : a ≤ b - 1)
          (fun i ↦ dyadicNorm (α i) ∞ ∞ (f i)), Nat.sub_add_cancel (by omega)]
      have hP0 : 0 ≤ ∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i) :=
        Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _
      have hP_prev0 : 0 ≤ ∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i) :=
        Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _
      have hdn_last0 : 0 ≤ dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1)) := dyadicNorm_nonneg _ _ _ _
      have hterm1 :
          ‖(∑ i ∈ Finset.range (j - N),
              iteratedRemainderPiece N f α a (b - 1) θ i y x) * f (b - 1) j y‖ ≤
          K₁ * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
            (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by
        let η : ℝ := θ - alphaSum α a (b - 1)
        have hη_ge : η_lo ≤ η := by dsimp only [η_lo, η]; linarith [hθ.1]
        have hη : 0 < η := lt_of_lt_of_le hη_lo hη_ge
        have h2_mono : (2 : ℝ) ^ η_lo - 1 ≤ (2 : ℝ) ^ η - 1 :=
          sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le one_le_two hη_ge) 1
        have hinv_le : ((2 : ℝ) ^ η - 1)⁻¹ ≤ ((2 : ℝ) ^ η_lo - 1)⁻¹ :=
          inv_anti₀ (sub_pos.2 h2η_gt1) h2_mono
        have hsum_pieces :
            ‖∑ i ∈ Finset.range (j - N), iteratedRemainderPiece N f α a (b - 1) θ i y x‖ ≤
            ((2 : ℝ) ^ η - 1)⁻¹ * C₁ *
              (∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
              (2 : ℝ) ^ ((j : ℝ) * η) * ‖y - x‖ ^ θ := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ i ∈ Finset.range (j - N), ‖iteratedRemainderPiece N f α a (b - 1) θ i y x‖
              ≤ ∑ i ∈ Finset.range (j - N),
                  (C₁ * (∏ t ∈ Finset.Ico a (b - 1), dyadicNorm (α t) ∞ ∞ (f t)) *
                    ‖y - x‖ ^ θ) * (2 : ℝ) ^ ((i : ℝ) * η) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                refine (h₁ hf_prev hθ i y x).trans_eq ?_
                have hexp : -((i : ℝ) * (alphaSum α a (b - 1) - θ)) = (i : ℝ) * η := by
                  dsimp only [η]; ring
                rw [hexp]; ring
            _ = (C₁ * (∏ t ∈ Finset.Ico a (b - 1), dyadicNorm (α t) ∞ ∞ (f t)) *
                  ‖y - x‖ ^ θ) * ∑ i ∈ Finset.range (j - N), (2 : ℝ) ^ ((i : ℝ) * η) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (C₁ * (∏ t ∈ Finset.Ico a (b - 1), dyadicNorm (α t) ∞ ∞ (f t)) *
                  ‖y - x‖ ^ θ) * (((2 : ℝ) ^ η - 1)⁻¹ * (2 : ℝ) ^ ((j : ℝ) * η)) :=
                mul_le_mul_of_nonneg_left (sum_rpow_range_lt_le hη N j)
                  (mul_nonneg (mul_nonneg hC₁0 hP_prev0) (by positivity))
            _ = _ := by ring
        have hfl_bd : ‖f (b - 1) j y‖ ≤
            (2 : ℝ) ^ (-((j : ℝ) * α (b - 1))) * dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1)) :=
          norm_dyadicBlock_le hlast j y
        have h2j : (2 : ℝ) ^ ((j : ℝ) * η) * (2 : ℝ) ^ (-((j : ℝ) * α (b - 1))) =
            (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) := by
          rw [← Real.rpow_add two_pos]
          congr 1
          dsimp only [η]; rw [← hsum_split]; ring
        rw [norm_mul]
        calc ‖∑ i ∈ Finset.range (j - N), iteratedRemainderPiece N f α a (b - 1) θ i y x‖ *
              ‖f (b - 1) j y‖
            ≤ (((2 : ℝ) ^ η - 1)⁻¹ * C₁ *
                (∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ ((j : ℝ) * η) * ‖y - x‖ ^ θ) *
                ((2 : ℝ) ^ (-((j : ℝ) * α (b - 1))) *
                  dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1))) :=
              mul_le_mul hsum_pieces hfl_bd (norm_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                  (inv_nonneg.2 (sub_nonneg.2 (Real.one_lt_rpow one_lt_two hη).le)) hC₁0)
                  hP_prev0) (by positivity)) (by positivity))
          _ = ((2 : ℝ) ^ η - 1)⁻¹ * C₁ *
                ((∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                  dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1))) *
                ((2 : ℝ) ^ ((j : ℝ) * η) * (2 : ℝ) ^ (-((j : ℝ) * α (b - 1)))) *
                ‖y - x‖ ^ θ := by ring
          _ = ((2 : ℝ) ^ η - 1)⁻¹ * C₁ *
                (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by
              rw [hP_eq, h2j]
          _ ≤ K₁ * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by
              have : ((2 : ℝ) ^ η - 1)⁻¹ * C₁ ≤ K₁ :=
                mul_le_mul_of_nonneg_right hinv_le hC₁0
              gcongr
      have hml_eq : multiIndexLt d θ = S := by
        ext k
        simp only [S, mem_multiIndexLt_iff]
        constructor
        · intro hk; exact hk.trans hθ2
        · intro hk
          have hk_nat : k.degree < M + 1 := by exact_mod_cast hk
          have hk_le : (k.degree : ℝ) ≤ M := by exact_mod_cast (by omega : k.degree ≤ M)
          exact hk_le.trans_lt hθ1
      have hterm2 :
          ‖∑ k ∈ multiIndexLt d θ,
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                (CSeq N f α a (b - 1) k j x *
                  taylorRemainder (θ - k.degree) (f (b - 1) j) y x)‖ ≤
          K₂ * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
            (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by
        rw [hml_eq]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ S, ‖((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                (CSeq N f α a (b - 1) k j x *
                  taylorRemainder (θ - k.degree) (f (b - 1) j) y x)‖
            ≤ ∑ k ∈ S, (C_C k * C_T k) *
                (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_lt : k.degree < M + 1 := by
                have := mem_multiIndexLt_iff.1 hk
                exact_mod_cast this
              have hkM : k.degree ≤ M := by omega
              have hk_lt_θ : (k.degree : ℝ) < θ := by
                have hk_le : (k.degree : ℝ) ≤ M := by exact_mod_cast hkM
                exact hk_le.trans_lt hθ1
              have hm1 : ((M - k.degree : ℕ) : ℝ) < θ - k.degree := by
                have hcast : ((M - k.degree : ℕ) : ℝ) = (M : ℝ) - k.degree := by
                  exact_mod_cast (by omega : (M - k.degree : ℤ) = M - k.degree)
                rw [hcast]; linarith
              have hm2 : θ - k.degree < ((M - k.degree : ℕ) + 1 : ℝ) := by
                have hcast : ((M - k.degree : ℕ) : ℝ) = (M : ℝ) - k.degree := by
                  exact_mod_cast (by omega : (M - k.degree : ℤ) = M - k.degree)
                rw [hcast]; linarith
              have hC_bd := hCC k hf_prev j x
              have hT_bd := hCT k hlast hm1 hm2 j y x
              have hfac_le : (k.factorial : ℝ)⁻¹ ≤ 1 := by
                rw [inv_le_one_iff₀]; exact Or.inr (by exact_mod_cast k.factorial_pos)
              have hmon : |MultiIndex.monomial (y - x).ofLp k| ≤ ‖y - x‖ ^ k.degree := by
                simpa [Real.norm_eq_abs] using norm_monomial_le (y - x) k
              have hyx_eq : ‖y - x‖ ^ k.degree * ‖y - x‖ ^ (θ - k.degree) = ‖y - x‖ ^ θ :=
                pow_mul_rpow_sub_eq (norm_nonneg _) hk_lt_θ
              have h2j : (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a (b - 1) - k.degree))) *
                  (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (θ - k.degree)))) =
                  (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) := by
                rw [← Real.rpow_add two_pos]
                congr 1; rw [← hsum_split]; ring
              rw [norm_smul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
              have hmul_CT : ‖CSeq N f α a (b - 1) k j x‖ *
                  ‖taylorRemainder (θ - k.degree) (f (b - 1) j) y x‖ ≤
                  (C_C k * (∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                    (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a (b - 1) - k.degree)))) *
                  (C_T k * dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1)) *
                    (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (θ - k.degree)))) *
                    ‖y - x‖ ^ (θ - k.degree)) :=
                mul_le_mul hC_bd hT_bd (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (hCC0 k) hP_prev0) (by positivity))
              calc (k.factorial : ℝ)⁻¹ * |MultiIndex.monomial (y - x).ofLp k| *
                    (‖CSeq N f α a (b - 1) k j x‖ *
                      ‖taylorRemainder (θ - k.degree) (f (b - 1) j) y x‖)
                  ≤ (1 * ‖y - x‖ ^ k.degree) *
                      ((C_C k * (∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                        (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a (b - 1) - k.degree)))) *
                      (C_T k * dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1)) *
                        (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (θ - k.degree)))) *
                        ‖y - x‖ ^ (θ - k.degree))) :=
                    mul_le_mul (mul_le_mul hfac_le hmon (abs_nonneg _) zero_le_one)
                      hmul_CT (by positivity) (by positivity)
                _ = (C_C k * C_T k) *
                      ((∏ i ∈ Finset.Ico a (b - 1), dyadicNorm (α i) ∞ ∞ (f i)) *
                        dyadicNorm (α (b - 1)) ∞ ∞ (f (b - 1))) *
                      ((2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a (b - 1) - k.degree))) *
                        (2 : ℝ) ^ (-((j : ℝ) * (α (b - 1) - (θ - k.degree))))) *
                      (‖y - x‖ ^ k.degree * ‖y - x‖ ^ (θ - k.degree)) := by ring
                _ = (C_C k * C_T k) *
                      (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                      (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by
                    rw [hP_eq, h2j, hyx_eq]
          _ = K₂ * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by
              dsimp only [K₂]; simp_rw [← Finset.sum_mul]
      rw [iteratedRemainderPiece_recurrence N f hab2 hα_ab hf_cd hθ_floor j y x]
      calc ‖(∑ i ∈ Finset.range (j - N), iteratedRemainderPiece N f α a (b - 1) θ i y x) *
              f (b - 1) j y +
            ∑ k ∈ multiIndexLt d θ, ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
              (CSeq N f α a (b - 1) k j x * taylorRemainder (θ - k.degree) (f (b - 1) j) y x)‖
          ≤ ‖(∑ i ∈ Finset.range (j - N), iteratedRemainderPiece N f α a (b - 1) θ i y x) *
                f (b - 1) j y‖ +
              ‖∑ k ∈ multiIndexLt d θ,
                ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                  (CSeq N f α a (b - 1) k j x *
                    taylorRemainder (θ - k.degree) (f (b - 1) j) y x)‖ := norm_add_le _ _
        _ ≤ K₁ * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ +
              K₂ * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
                (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ :=
            add_le_add hterm1 hterm2
        _ = (K₁ + K₂) * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
              (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ := by ring

/-- Uniform dyadic piece estimate: on any closed subinterval
`[θ_lo, θ_hi] ⊆ (⌊α_{[a, b)}⌋₊, ⌊α_{[a, b)}⌋₊ + 1)` with `α_{[a, b - 1)} < θ_lo` (when `a + 1 < b`),
`‖Ω_{[a, b)}^{\theta, j}(y, x)‖` is bounded uniformly by
`C * (∏_i ‖f_i‖_{α_i}) * 2^{-j(α_{[a, b)} - θ)} * ‖y - x‖^θ`. -/
theorem iteratedRemainderPiece_uniform_bound (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ a b : ℕ}
    (ha0 : a₀ ≤ a) (hab : a < b) (hb0 : b ≤ b₀)
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀)
    {θ_lo θ_hi : ℝ}
    (hθ1 : (Nat.floor (alphaSum α a b) : ℝ) < θ_lo) (hθ_le : θ_lo ≤ θ_hi)
    (hθ2 : θ_hi < (Nat.floor (alphaSum α a b) : ℝ) + 1)
    (hprev : a + 1 < b → alphaSum α a (b - 1) < θ_lo) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
        (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
        ∀ {θ : ℝ}, θ ∈ Set.Icc θ_lo θ_hi → ∀ (j : ℕ) (y x : CoordinateSpace d),
          ‖iteratedRemainderPiece N f α a b θ j y x‖ ≤
            C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
              (2 : ℝ) ^ (-((j : ℝ) * (alphaSum α a b - θ))) * ‖y - x‖ ^ θ :=
  iteratedRemainderPiece_uniform_bound_aux N hR hα hNI (b - a - 1) (Nat.floor (alphaSum α a b))
    ha0 hab hb0 rfl hθ1 hθ_le hθ2 le_rfl hprev

private theorem iteratedRemainderPieceBase_tsum_bound (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ a b : ℕ}
    (ha0 : a₀ ≤ a) (hab : a < b) (hb0 : b ≤ b₀)
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
        (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
        ∀ (y x : CoordinateSpace d),
          Summable (fun j : ℕ ↦ ‖iteratedRemainderPieceBase N f α a b j y x‖) ∧
          ‖∑' j : ℕ, iteratedRemainderPieceBase N f α a b j y x‖ ≤
            C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
              ‖y - x‖ ^ alphaSum α a b := by
  let M : ℕ := Nat.floor (alphaSum α a b)
  have hα_pos : 0 < alphaSum α a b :=
    alphaSum_pos (fun i hi ↦ hα i (Finset.Ico_subset_Ico ha0 hb0 hi)) hab
  have hM_ne : alphaSum α a b ≠ (M : ℝ) := hNI a b ha0 hab hb0 M
  have hM1 : (M : ℝ) < alphaSum α a b :=
    lt_of_le_of_ne (Nat.floor_le hα_pos.le) hM_ne.symm
  have hM2 : alphaSum α a b < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  let L : ℝ := if a + 1 < b then max (M : ℝ) (alphaSum α a (b - 1)) else (M : ℝ)
  have hL_lt : L < alphaSum α a b := by
    dsimp only [L]
    split_ifs with hab2
    · refine max_lt hM1 ?_
      have hα_last : 0 < α (b - 1) := hα (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hsp : alphaSum α a (b - 1) + α (b - 1) = alphaSum α a b := by
        rw [alphaSum_def, alphaSum_def, ← Finset.sum_Ico_succ_top (by omega : a ≤ b - 1) α,
          Nat.sub_add_cancel (by omega)]
      linarith
    · exact hM1
  have hML : (M : ℝ) ≤ L := by
    dsimp only [L]
    split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  let δ : ℝ := min (alphaSum α a b - L) ((M : ℝ) + 1 - alphaSum α a b) / 2
  have hδ1 : 0 < δ := half_pos (lt_min (sub_pos.2 hL_lt) (sub_pos.2 hM2))
  have hδ_le_L : δ ≤ (alphaSum α a b - L) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hδ_le_R : δ ≤ ((M : ℝ) + 1 - alphaSum α a b) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hδ2 : δ ≤ alphaSum α a b / 2 := by
    have h1 : (alphaSum α a b - L) / 2 ≤ (alphaSum α a b - (M : ℝ)) / 2 :=
      div_le_div_of_nonneg_right (sub_le_sub_left hML _) zero_le_two
    have h2 : (alphaSum α a b - (M : ℝ)) / 2 ≤ alphaSum α a b / 2 := by
      linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]
    exact (hδ_le_L.trans h1).trans h2
  have hθ_lo_M : (M : ℝ) < alphaSum α a b - δ := by linarith
  have hθ_hi_M : alphaSum α a b + δ < (M : ℝ) + 1 := by linarith
  have hprev : a + 1 < b → alphaSum α a (b - 1) < alphaSum α a b - δ := fun hab2 ↦ by
    have hle : alphaSum α a (b - 1) ≤ L := by
      dsimp only [L]; rw [ite_eq_left_of_eq_true _ _ (eq_true hab2)]; exact le_max_right _ _
    linarith
  obtain ⟨C₁, hC₁0, h₁⟩ := iteratedRemainderPiece_uniform_bound N ha0 hab hb0 hR hα hNI
    hθ_lo_M (by linarith) hθ_hi_M hprev
  have hr2 : (2 : ℝ) ^ (-(δ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨(2 / (1 - (2 : ℝ) ^ (-(δ / 2)))) * C₁,
    mul_nonneg (div_nonneg zero_le_two (sub_nonneg.2 hr2.le)) hC₁0, fun {f} hf y x ↦ ?_⟩
  have hP0 : 0 ≤ ∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i) :=
    Finset.prod_nonneg fun _ _ ↦ dyadicNorm_nonneg _ _ _ _
  have hΩ_bd : ∀ θ ∈ Set.Ioo (alphaSum α a b - δ) (alphaSum α a b + δ),
      ∀ (j : ℕ) (y x : CoordinateSpace d),
        ‖iteratedRemainderPieceBase N f α a b j y x‖ ≤
          (C₁ * ∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
            (2 : ℝ) ^ ((j : ℝ) * (θ - alphaSum α a b)) * ‖y - x‖ ^ θ := by
    intro θ hθ j y' x'
    have hθ1 : (M : ℝ) < θ := hθ_lo_M.trans hθ.1
    have hθ2 : θ ≤ (M : ℝ) + 1 := (hθ.2.trans hθ_hi_M).le
    rw [← iteratedRemainderPiece_eq_base_of_Ioc N f α hab hM1 hθ1 hθ2 j y' x']
    refine (h₁ hf ⟨hθ.1.le, hθ.2.le⟩ j y' x').trans_eq ?_
    have hexp : -((j : ℝ) * (alphaSum α a b - θ)) = (j : ℝ) * (θ - alphaSum α a b) := by ring
    rw [hexp]
  obtain ⟨hsumm, hbd⟩ := tsum_bound_of_rpow_nbhd (mul_nonneg hC₁0 hP0) hα_pos hδ1 hΩ_bd y x
  rw [min_eq_left hδ2] at hbd
  exact ⟨hsumm, hbd.trans_eq (by ring)⟩

private theorem iteratedRemainder_eq_tsum_piece_aux (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ : ℕ}
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀) :
    ∀ len : ℕ, ∀ {a b : ℕ}, a₀ ≤ a → a < b → b ≤ b₀ → b - a - 1 = len →
      ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
        (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
        ∀ (y x : CoordinateSpace d),
          iteratedRemainder N f α a b y x =
            ∑' j : ℕ, iteratedRemainderPieceBase N f α a b j y x := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro a b ha0 hab hb0 hlen f hf y x
    have hα_pos : 0 < alphaSum α a b :=
      alphaSum_pos (fun i hi ↦ hα i (Finset.Ico_subset_Ico ha0 hb0 hi)) hab
    have hsum_poly_term (k : MultiIndex d) (hk : k ∈ multiIndexLt d (alphaSum α a b)) :
        Summable (fun j : ℕ ↦
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            DSeq N f α a b k j x) := by
      have hDF := (DFunc_continuous_and_bound N ha0 hab hb0 hR hα hNI
        (mem_multiIndexLt_iff.1 hk)).choose_spec.choose_spec.2.2 hf
      exact (hDF.2.1 x).const_smul _
    have hpoly_tsum : iteratedPoly N f α a b y x =
        ∑' j : ℕ, iteratedPolyPiece N f α a b (alphaSum α a b) j y x := by
      simp only [iteratedPoly, iteratedPolyPiece]
      calc ∑ k ∈ multiIndexLt d (alphaSum α a b),
            ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DFunc N f α a b k x
          = ∑ k ∈ multiIndexLt d (alphaSum α a b),
              ∑' j : ℕ, ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                DSeq N f α a b k j x := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hDF := (DFunc_continuous_and_bound N ha0 hab hb0 hR hα hNI
              (mem_multiIndexLt_iff.1 hk)).choose_spec.choose_spec.2.2 hf
            exact (hDF.2.1 x).hasSum.const_smul _ |>.tsum_eq.symm
        _ = ∑' j : ℕ, ∑ k ∈ multiIndexLt d (alphaSum α a b),
              ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
                DSeq N f α a b k j x :=
            (Summable.tsum_finsetSum hsum_poly_term).symm
    have hsum_poly : Summable (fun j : ℕ ↦ iteratedPolyPiece N f α a b (alphaSum α a b) j y x) :=
      summable_sum hsum_poly_term
    have hprod_seq := isDyadicBlockSeq_iteratedProd N hab
      (fun i hi ↦ hα i (Finset.Ico_subset_Ico ha0 hb0 hi)) hf
    have hα_last : 0 < α (b - 1) := hα (b - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    have hr_last : (2 : ℝ) ^ (-(α (b - 1))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα_last)
    have hsum_prod : Summable (fun j : ℕ ↦ iteratedProd N f a b j y) := by
      refine ((summable_geometric_of_lt_one (by positivity) hr_last).mul_left
        (dyadicNorm (α (b - 1)) ∞ ∞ (iteratedProd N f a b))).of_norm_bounded fun j ↦ ?_
      refine (norm_dyadicBlock_le hprod_seq.1 j y).trans_eq ?_
      rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-α (b - 1)) (j : ℝ), mul_neg, mul_comm]
    rcases (by omega : b = a + 1 ∨ a + 1 < b) with rfl | hab2
    · rw [iteratedRemainder_singleton_def, dyadicSum_apply, hpoly_tsum,
        ← iteratedProd_singleton N f a]
      rw [← hsum_prod.tsum_sub hsum_poly]
      refine tsum_congr fun j ↦ ?_
      rw [iteratedRemainderPieceBase_singleton, taylorRemainder_def, taylorPoly_def,
        iteratedPolyPiece, alphaSum_singleton, iteratedProd_singleton]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [DSeq_singleton]
    · have hsum_tail_m (m : ℕ) (hm : m ∈ Finset.Ico (a + 1) b) :
          Summable (fun j : ℕ ↦
            iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x) := by
        have hm' := Finset.mem_Ico.1 hm
        have hf_m : ∀ i ∈ Finset.Ico m b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
          fun i hi ↦ hf i (Finset.Ico_subset_Ico_left (by omega) hi)
        obtain ⟨_, _, hbd⟩ :=
          iteratedRemainderPieceBase_tsum_bound N (by omega : a₀ ≤ m) hm'.2 hb0 hR hα hNI
        exact ((hbd hf_m y x).1.of_norm).mul_left _
      have htail_tsum :
          ∑ m ∈ Finset.Ico (a + 1) b,
            iteratedPoly N f α a m y x * iteratedRemainder N f α m b y x =
          ∑' j : ℕ, ∑ m ∈ Finset.Ico (a + 1) b,
            iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x := by
        calc ∑ m ∈ Finset.Ico (a + 1) b,
              iteratedPoly N f α a m y x * iteratedRemainder N f α m b y x
            = ∑ m ∈ Finset.Ico (a + 1) b,
                iteratedPoly N f α a m y x *
                  ∑' j : ℕ, iteratedRemainderPieceBase N f α m b j y x := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hm' := Finset.mem_Ico.1 hm
              have hlt : b - m - 1 < len := by omega
              have hf_m : ∀ i ∈ Finset.Ico m b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
                fun i hi ↦ hf i (Finset.Ico_subset_Ico_left (by omega) hi)
              rw [ih (b - m - 1) hlt (by omega) hm'.2 hb0 rfl hf_m y x]
          _ = ∑ m ∈ Finset.Ico (a + 1) b,
                ∑' j : ℕ, iteratedPoly N f α a m y x *
                  iteratedRemainderPieceBase N f α m b j y x := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hm' := Finset.mem_Ico.1 hm
              have hf_m : ∀ i ∈ Finset.Ico m b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i) :=
                fun i hi ↦ hf i (Finset.Ico_subset_Ico_left (by omega) hi)
              obtain ⟨_, _, hbd⟩ :=
                iteratedRemainderPieceBase_tsum_bound N (by omega : a₀ ≤ m) hm'.2 hb0 hR hα hNI
              exact ((hbd hf_m y x).1.of_norm.hasSum.mul_left _).tsum_eq.symm
          _ = ∑' j : ℕ, ∑ m ∈ Finset.Ico (a + 1) b,
                iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x :=
              (Summable.tsum_finsetSum hsum_tail_m).symm
      have hsum_tail : Summable (fun j : ℕ ↦ ∑ m ∈ Finset.Ico (a + 1) b,
          iteratedPoly N f α a m y x * iteratedRemainderPieceBase N f α m b j y x) :=
        summable_sum hsum_tail_m
      rw [iteratedRemainder_eq N f α hab2 y x, dyadicSum_apply, hpoly_tsum, htail_tsum,
        ← hsum_prod.tsum_sub hsum_poly, ← (hsum_prod.sub hsum_poly).tsum_sub hsum_tail]
      refine tsum_congr fun j ↦ ?_
      exact (iteratedRemainderPieceBase_eq N f α hab2 j y x).symm

/-- Series decomposition
$\Omega_{[a, b)}(y, x) = \sum_{j = 0}^\infty \Omega_{[a, b)}^{\alpha_{[a, b)}, j}(y, x)$
under the non-integrality hypothesis on `[a₀, b₀)`. -/
theorem iteratedRemainder_eq_tsum_piece (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ a b : ℕ}
    (ha0 : a₀ ≤ a) (hab : a < b) (hb0 : b ≤ b₀)
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀)
    {f : ℕ → ℕ → CoordinateSpace d → ℂ}
    (hf : ∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i))
    (y x : CoordinateSpace d) :
    iteratedRemainder N f α a b y x =
      ∑' j : ℕ, iteratedRemainderPieceBase N f α a b j y x :=
  iteratedRemainder_eq_tsum_piece_aux N hR hα hNI (b - a - 1) ha0 hab hb0 rfl hf y x

/-- Pointwise Taylor remainder estimate for abstract iterated paraproducts: under
`IsNonIntInterval α a₀ b₀`, for every subinterval `[a, b) ⊆ [a₀, b₀)` and all dyadic sequences
`f_i ∈ 𝔹^{α_i}`,
`‖Ω_{[a, b)}(y, x)‖ ≤ C * (∏_{i ∈ [a, b)} ‖f_i‖_{α_i}) * ‖y - x‖^{α_{[a, b)}}`. -/
theorem norm_iteratedRemainder_le (N : ℕ) {R α : ℕ → ℝ} {a₀ b₀ a b : ℕ}
    (ha0 : a₀ ≤ a) (hab : a < b) (hb0 : b ≤ b₀)
    (hR : ∀ i ∈ Finset.Ico a₀ b₀, 0 < R i)
    (hα : ∀ i ∈ Finset.Ico a₀ b₀, 0 < α i)
    (hNI : IsNonIntInterval α a₀ b₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℕ → ℕ → CoordinateSpace d → ℂ},
        (∀ i ∈ Finset.Ico a b, IsDyadicBlockSeq (R i) (α i) ∞ ∞ (f i)) →
        ∀ (y x : CoordinateSpace d),
          ‖iteratedRemainder N f α a b y x‖ ≤
            C * (∏ i ∈ Finset.Ico a b, dyadicNorm (α i) ∞ ∞ (f i)) *
              ‖y - x‖ ^ alphaSum α a b := by
  obtain ⟨C, hC0, hbd⟩ := iteratedRemainderPieceBase_tsum_bound N ha0 hab hb0 hR hα hNI
  refine ⟨C, hC0, fun {f} hf y x ↦ ?_⟩
  rw [iteratedRemainder_eq_tsum_piece N ha0 hab hb0 hR hα hNI hf y x]
  exact (hbd hf y x).2

end Theorem28

end Papers.arxiv_2409_10817
