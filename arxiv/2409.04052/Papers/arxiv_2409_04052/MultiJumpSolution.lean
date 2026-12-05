module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Stefanescu, "The atmospheric Ekman
   spiral for piecewise-uniform eddy viscosity", arXiv:2409.04052,
   https://arxiv.org/abs/2409.04052v1, DOI: https://doi.org/10.1088/1402-4896/ad6d1b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04052.OneJumpSolution

/-!
# Exact Solution for Multi-Jump Piecewise-Constant Eddy Viscosity

Exact complex Ekman wind velocity profile for an $N$-layer ($N = n + 1$) step-function eddy
viscosity $K(z) = \sum_{k=0}^{N-1} l_k^2 \mathbb{I}_{(a_k, a_{k+1})}(z)$ ($0 = a_0 < \dots < a_n$,
$l_k > 0$), following Eduard Stefanescu, *The atmospheric Ekman spiral for piecewise-uniform eddy
viscosity* (`arXiv:2409.04052v1`).

## Main declarations

* `EkmanSpiral.multiJumpLowerBound`, `EkmanSpiral.multiJumpOpenLayer`, `EkmanSpiral.multiJumpLayer`,
  `EkmanSpiral.multiJumpViscosity`, `EkmanSpiral.multiJumpPiecewiseAnsatz`.
* `EkmanSpiral.multiJumpUnknownEquiv`, `EkmanSpiral.multiJumpRhsVec`,
  `EkmanSpiral.multiJumpSystemMatrix`, `EkmanSpiral.multiJumpSystemMatrix_mulVec_eq_iff`,
  `EkmanSpiral.isUnit_multiJumpSystemMatrix_iff`, `EkmanSpiral.det_multiJumpSystemMatrix_ne_zero`.
* `EkmanSpiral.multiJumpLayerLambda`, `EkmanSpiral.multiJumpTopAmplitude`,
  `EkmanSpiral.multiJumpCoeffs`, `EkmanSpiral.existsUnique_multiJump_system`,
  `EkmanSpiral.exists_eps_existsUnique_multiJump_system`, `EkmanSpiral.multiJumpPsi`,
  `EkmanSpiral.isWeakEkmanSolution_multiJumpPsi`,
  `EkmanSpiral.eq_multiJumpPsi_of_isWeakEkmanSolution`.

## Source correspondence

* `arXiv:2409.04052v1`, Section 3 (`\label{ch3}`, line 280): `EkmanSpiral.multiJumpLowerBound`,
  `EkmanSpiral.multiJumpOpenLayer`, `EkmanSpiral.multiJumpViscosity`.
* `arXiv:2409.04052v1`, Sections 3.1.1–3.2 (`\label{318}`–`\label{324}`, lines 320–377):
  `EkmanSpiral.multiJumpPiecewiseAnsatz`, `EkmanSpiral.multiJumpSystemMatrix`,
  `EkmanSpiral.isUnit_multiJumpSystemMatrix_iff`,
  `EkmanSpiral.det_multiJumpSystemMatrix_ne_zero_iff`.
* `arXiv:2409.04052v1`, Sections 3.2.1–3.2.3 (`\label{4x4}`,
  lines 379–601): `EkmanSpiral.multiJumpLayerLambda`, `EkmanSpiral.multiJumpCoeffs`,
  `EkmanSpiral.existsUnique_multiJump_system`, `EkmanSpiral.multiJumpPsi`,
  `EkmanSpiral.eq_multiJumpPsi_of_isWeakEkmanSolution`.

## Formalization Notes

* In `arXiv:2409.04052v1`, Section 3.1.1, `\label{321}` (line 342) and `\label{323}` (line 351),
  the $(N - 1)$-st interface equations write $\beta_{N-1} = e^{\frac{(1 + i) a_{N-1}}{l_{N-1}}}$
  instead of $\hat{\beta}_{N-1} = e^{-\frac{(1 + i) a_{N-1}}{l_{N-1}}}$ from `\label{318}`
  (line 325) used in $\mathcal{M}$ on lines 367 and 371
  (`EkmanSpiral.multiJumpCoeffs_last_interface_ne_pos_exp_counterexample`).
-/

public section

namespace EkmanSpiral

open scoped Matrix

/-! ### Multi-jump layer geometry and step-function eddy viscosity -/

/-- Lower endpoint $a_k$ of layer $k \in \{0, \dots, n\}$: $a_0 = 0$ and $a_{j+1} = a(j)$. -/
def multiJumpLowerBound (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) : ℝ := Fin.cases 0 a k
theorem multiJumpLowerBound_def (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) :
    multiJumpLowerBound n a k = Fin.cases 0 a k := by rfl
@[simp, grind =] theorem multiJumpLowerBound_zero (n : ℕ) (a : Fin n → ℝ) :
    multiJumpLowerBound n a 0 = 0 := by rfl
@[simp, grind =] theorem multiJumpLowerBound_succ (n : ℕ) (a : Fin n → ℝ) (j : Fin n) :
    multiJumpLowerBound n a j.succ = a j := by simp [multiJumpLowerBound_def]
/-- Open $k$-th altitude layer $(a_k, a_{k+1})$ for $k < n$ and $(a_n, \infty)$ for $k = n$. -/
def multiJumpOpenLayer (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) : Set ℝ :=
  Fin.lastCases (Set.Ioi (multiJumpLowerBound n a (Fin.last n)))
    (fun j ↦ Set.Ioo (multiJumpLowerBound n a j.castSucc) (a j)) k
theorem multiJumpOpenLayer_def (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) :
    multiJumpOpenLayer n a k = Fin.lastCases (Set.Ioi (multiJumpLowerBound n a (Fin.last n)))
      (fun j ↦ Set.Ioo (multiJumpLowerBound n a j.castSucc) (a j)) k := by rfl
@[simp, grind =] theorem multiJumpOpenLayer_castSucc (n : ℕ) (a : Fin n → ℝ) (j : Fin n) :
    multiJumpOpenLayer n a j.castSucc = Set.Ioo (multiJumpLowerBound n a j.castSucc) (a j) := by
  simp [multiJumpOpenLayer_def]
@[simp, grind =] theorem multiJumpOpenLayer_last (n : ℕ) (a : Fin n → ℝ) :
    multiJumpOpenLayer n a (Fin.last n) = Set.Ioi (multiJumpLowerBound n a (Fin.last n)) := by
  simp [multiJumpOpenLayer_def]
/-- Openness of each open altitude layer `multiJumpOpenLayer n a k`. -/
theorem isOpen_multiJumpOpenLayer (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) :
    IsOpen (multiJumpOpenLayer n a k) := Fin.lastCases
  (by rw [multiJumpOpenLayer_last]; exact isOpen_Ioi)
  (fun j ↦ by rw [multiJumpOpenLayer_castSucc]; exact isOpen_Ioo) k
/-- Convexity of each open altitude layer `multiJumpOpenLayer n a k`. -/
theorem convex_multiJumpOpenLayer (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) :
    Convex ℝ (multiJumpOpenLayer n a k) := Fin.lastCases
  (by rw [multiJumpOpenLayer_last]; exact convex_Ioi _)
  (fun j ↦ by rw [multiJumpOpenLayer_castSucc]; exact convex_Ioo _ _) k
/-- Step-function eddy viscosity $K(z) = \sum_{k=0}^{n} l_k^2 \mathbb{I}_{(a_k, a_{k+1})}(z)$. -/
noncomputable def multiJumpViscosity (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) (z : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (multiJumpOpenLayer n a k).indicator (fun _ ↦ l k ^ 2) z
theorem multiJumpViscosity_def (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) (z : ℝ) :
    multiJumpViscosity n a l z =
      ∑ k : Fin (n + 1), (multiJumpOpenLayer n a k).indicator (fun _ ↦ l k ^ 2) z := by rfl

section LayerGeometry
variable {n : ℕ} {a : Fin n → ℝ}
/-- Strict monotonicity of `multiJumpLowerBound n a` for positive strictly increasing jumps. -/
theorem strictMono_multiJumpLowerBound (ha_pos : ∀ j : Fin n, 0 < a j) (ha_mono : StrictMono a) :
    StrictMono (multiJumpLowerBound n a) := fun k₁ k₂ ↦
  Fin.cases (Fin.cases (fun h0 ↦ (lt_irrefl 0 h0).elim) (fun j₂ _ ↦ by simpa using ha_pos j₂) k₂)
    (fun j₁ ↦ Fin.cases (fun h0 ↦ (Fin.not_lt_zero _ h0).elim)
      (fun j₂ hlt ↦ by simpa using ha_mono (Fin.succ_lt_succ_iff.mp hlt)) k₂) k₁
/-- Nonemptiness of `multiJumpOpenLayer n a k` for positive strictly increasing jump heights. -/
theorem multiJumpOpenLayer_nonempty (ha_pos : ∀ j : Fin n, 0 < a j) (ha_mono : StrictMono a)
    (k : Fin (n + 1)) : (multiJumpOpenLayer n a k).Nonempty :=
  Fin.lastCases (by rw [multiJumpOpenLayer_last]; exact ⟨_, lt_add_one _⟩) (fun j ↦ by
    rw [multiJumpOpenLayer_castSucc, Set.nonempty_Ioo, ← multiJumpLowerBound_succ n a j]
    exact strictMono_multiJumpLowerBound ha_pos ha_mono j.castSucc_lt_succ) k
/-- Pairwise disjointness of `multiJumpOpenLayer n a` for positive strictly increasing jumps. -/
theorem pairwise_disjoint_multiJumpOpenLayer (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) :
    Pairwise fun k₁ k₂ ↦ Disjoint (multiJumpOpenLayer n a k₁) (multiJumpOpenLayer n a k₂) := by
  have hlow : ∀ (k : Fin (n + 1)) (z : ℝ),
      z ∈ multiJumpOpenLayer n a k → multiJumpLowerBound n a k < z := fun k ↦
    Fin.lastCases (by rw [multiJumpOpenLayer_last]; exact fun _ h ↦ h)
      (fun j ↦ by rw [multiJumpOpenLayer_castSucc]; exact fun _ h ↦ h.1) k
  have hlt_disj (k₁ k₂ : Fin (n + 1)) (hk : k₁ < k₂) :
      Disjoint (multiJumpOpenLayer n a k₁) (multiJumpOpenLayer n a k₂) := by
    refine Fin.lastCases (fun hl ↦ (not_lt_of_ge (Fin.le_last k₂) hl).elim)
      (fun j₁ hlt ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_) k₁ hk
    rw [multiJumpOpenLayer_castSucc] at hz₁; have hlt_val : j₁.1 < k₂.1 := Fin.lt_def.mp hlt
    have hj_le : j₁.succ ≤ k₂ := Fin.le_iff_val_le_val.mpr (by rw [Fin.val_succ]; omega)
    have hle := (strictMono_multiJumpLowerBound ha_pos ha_mono).monotone hj_le
    rw [multiJumpLowerBound_succ] at hle; exact not_lt_of_ge (hle.trans (hlow k₂ z hz₂).le) hz₁.2
  exact fun k₁ k₂ hne ↦ (lt_or_gt_of_ne hne).elim (hlt_disj k₁ k₂) fun h ↦ (hlt_disj k₂ k₁ h).symm
/-- On `multiJumpOpenLayer n a k`, `multiJumpViscosity n a l` evaluates to $l_k^2$. -/
theorem multiJumpViscosity_of_mem_openLayer (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) (l : Fin (n + 1) → ℝ) {k : Fin (n + 1)} {z : ℝ}
    (hz : z ∈ multiJumpOpenLayer n a k) : multiJumpViscosity n a l z = l k ^ 2 := by
  rw [multiJumpViscosity_def, Finset.sum_eq_single k (fun m _ hmk ↦ Set.indicator_of_notMem
    (Set.disjoint_right.mp (pairwise_disjoint_multiJumpOpenLayer ha_pos ha_mono hmk) hz) _)
    (fun hk ↦ (hk (Finset.mem_univ k)).elim), Set.indicator_of_mem hz]
/-- At each jump height $z = a(j)$, `multiJumpViscosity n a l (a j)` evaluates to $0$. -/
theorem multiJumpViscosity_at_jump (ha_pos : ∀ j : Fin n, 0 < a j) (ha_mono : StrictMono a)
    (l : Fin (n + 1) → ℝ) (j : Fin n) : multiJumpViscosity n a l (a j) = 0 := by
  have hsmono := strictMono_multiJumpLowerBound ha_pos ha_mono
  rw [multiJumpViscosity_def]; refine Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem ?_ _
  refine Fin.lastCases (by
      rw [multiJumpOpenLayer_last, Set.mem_Ioi, ← multiJumpLowerBound_succ n a j]
      exact not_lt_of_ge (hsmono.monotone (Fin.le_last j.succ))) (fun i ↦ ?_) k
  rw [multiJumpOpenLayer_castSucc, Set.mem_Ioo, ← multiJumpLowerBound_succ n a j,
    ← multiJumpLowerBound_succ n a i]; rintro ⟨h1, h2⟩
  have hi1 := hsmono.lt_iff_lt.mp h1; have hi2 := hsmono.lt_iff_lt.mp h2
  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hi1
  rw [Fin.lt_def, Fin.val_succ, Fin.val_succ] at hi2; omega
end LayerGeometry

/-- Agreement of `multiJumpViscosity 1 ![h] ![1, l] z` with `oneJumpViscosity h l z` for $z > 0$. -/
theorem multiJumpViscosity_one_eq_oneJumpViscosity_of_pos (h l : ℝ) {z : ℝ} (hz : 0 < z) :
    multiJumpViscosity 1 ![h] ![1, l] z = oneJumpViscosity h l z := by
  rw [multiJumpViscosity_def, Fin.sum_univ_two, oneJumpViscosity_def,
    show multiJumpOpenLayer 1 ![h] 0 = Set.Ioo 0 h by
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, multiJumpOpenLayer_castSucc]; simp,
    show multiJumpOpenLayer 1 ![h] 1 = Set.Ioi h by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, multiJumpOpenLayer_last,
        show Fin.last 1 = (0 : Fin 1).succ from rfl, multiJumpLowerBound_succ]; simp]
  have hind0 : (Set.Ioo 0 h).indicator (fun _ ↦ (1 : ℝ) ^ 2) z =
      (Set.Ico 0 h).indicator (fun _ ↦ (1 : ℝ)) z := by
    by_cases hzh : z < h
    · rw [Set.indicator_of_mem (⟨hz, hzh⟩ : z ∈ Set.Ioo 0 h),
        Set.indicator_of_mem (⟨hz.le, hzh⟩ : z ∈ Set.Ico 0 h), one_pow]
    · rw [Set.indicator_of_notMem (fun hm : z ∈ Set.Ioo 0 h ↦ hzh hm.2),
        Set.indicator_of_notMem (fun hm : z ∈ Set.Ico 0 h ↦ hzh hm.2)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hind0 ⊢
  rw [hind0]

/-! ### $N$-layer piecewise Ekman ansatz -/

/-- Recursive $N$-layer ($N = n + 1$) piecewise Ekman velocity ansatz. -/
noncomputable def multiJumpPiecewiseAnsatz :
    (n : ℕ) → (Fin n → ℝ) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → Fin 2 → ℂ) → ℂ → ℝ → ℂ
  | 0, _, l, A, ψ_g, z => ekmanLayerAnsatz (l 0) (A 0 0) (A 0 1) ψ_g z
  | n + 1, a, l, A, ψ_g, z => if z < a 0 then ekmanLayerAnsatz (l 0) (A 0 0) (A 0 1) ψ_g z
      else multiJumpPiecewiseAnsatz n (fun j ↦ a j.succ) (fun k ↦ l k.succ) (fun k ↦ A k.succ) ψ_g z
@[simp, grind =] theorem multiJumpPiecewiseAnsatz_zero (a : Fin 0 → ℝ) (l : Fin 1 → ℝ)
    (A : Fin 1 → Fin 2 → ℂ) (ψ_g : ℂ) (z : ℝ) :
    multiJumpPiecewiseAnsatz 0 a l A ψ_g z = ekmanLayerAnsatz (l 0) (A 0 0) (A 0 1) ψ_g z := by rfl
theorem multiJumpPiecewiseAnsatz_succ (n : ℕ) (a : Fin (n + 1) → ℝ) (l : Fin (n + 2) → ℝ)
    (A : Fin (n + 2) → Fin 2 → ℂ) (ψ_g : ℂ) (z : ℝ) :
    multiJumpPiecewiseAnsatz (n + 1) a l A ψ_g z =
      if z < a 0 then ekmanLayerAnsatz (l 0) (A 0 0) (A 0 1) ψ_g z
      else multiJumpPiecewiseAnsatz n (fun j ↦ a j.succ) (fun k ↦ l k.succ)
        (fun k ↦ A k.succ) ψ_g z := by rfl
@[simp, grind =] theorem multiJumpPiecewiseAnsatz_succ_of_lt {n : ℕ} {a : Fin (n + 1) → ℝ}
    {l : Fin (n + 2) → ℝ} {A : Fin (n + 2) → Fin 2 → ℂ} {ψ_g : ℂ} {z : ℝ} (hz : z < a 0) :
    multiJumpPiecewiseAnsatz (n + 1) a l A ψ_g z =
      ekmanLayerAnsatz (l 0) (A 0 0) (A 0 1) ψ_g z := by
  rw [multiJumpPiecewiseAnsatz_succ]; simp [hz]
@[simp, grind =] theorem multiJumpPiecewiseAnsatz_succ_of_ge {n : ℕ} {a : Fin (n + 1) → ℝ}
    {l : Fin (n + 2) → ℝ} {A : Fin (n + 2) → Fin 2 → ℂ} {ψ_g : ℂ} {z : ℝ} (hz : a 0 ≤ z) :
    multiJumpPiecewiseAnsatz (n + 1) a l A ψ_g z = multiJumpPiecewiseAnsatz n (fun j ↦ a j.succ)
      (fun k ↦ l k.succ) (fun k ↦ A k.succ) ψ_g z := by
  rw [multiJumpPiecewiseAnsatz_succ]; simp [not_lt_of_ge hz]
/-- Pointwise agreement at $n = 1$ with `oneJumpPiecewiseAnsatz`. -/
theorem multiJumpPiecewiseAnsatz_one (h l : ℝ) (A₀ B₀ C₀ D₀ ψ_g : ℂ) (z : ℝ) :
    multiJumpPiecewiseAnsatz 1 ![h] ![1, l] ![![A₀, B₀], ![C₀, D₀]] ψ_g z =
      oneJumpPiecewiseAnsatz h l A₀ B₀ C₀ D₀ ψ_g z := by
  rw [multiJumpPiecewiseAnsatz_succ, multiJumpPiecewiseAnsatz_zero, oneJumpPiecewiseAnsatz_def]
  simp
/-- Half-open $k$-th altitude layer $[a_k, a_{k+1})$ ($k < n$) and $[a_n, \infty)$ ($k = n$). -/
def multiJumpLayer (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) : Set ℝ :=
  Fin.lastCases (Set.Ici (multiJumpLowerBound n a (Fin.last n)))
    (fun j ↦ Set.Ico (multiJumpLowerBound n a j.castSucc) (a j)) k
theorem multiJumpLayer_def (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) :
    multiJumpLayer n a k = Fin.lastCases (Set.Ici (multiJumpLowerBound n a (Fin.last n)))
      (fun j ↦ Set.Ico (multiJumpLowerBound n a j.castSucc) (a j)) k := by rfl
@[simp, grind =] theorem multiJumpLayer_castSucc (n : ℕ) (a : Fin n → ℝ) (j : Fin n) :
    multiJumpLayer n a j.castSucc = Set.Ico (multiJumpLowerBound n a j.castSucc) (a j) := by
  simp [multiJumpLayer_def]
@[simp, grind =] theorem multiJumpLayer_last (n : ℕ) (a : Fin n → ℝ) :
    multiJumpLayer n a (Fin.last n) = Set.Ici (multiJumpLowerBound n a (Fin.last n)) := by
  simp [multiJumpLayer_def]
/-- Inclusion of `multiJumpOpenLayer n a k` in `multiJumpLayer n a k`. -/
theorem multiJumpOpenLayer_subset_multiJumpLayer (n : ℕ) (a : Fin n → ℝ) (k : Fin (n + 1)) :
    multiJumpOpenLayer n a k ⊆ multiJumpLayer n a k := Fin.lastCases
  (by rw [multiJumpOpenLayer_last, multiJumpLayer_last]; exact Set.Ioi_subset_Ici_self)
  (fun j ↦ by
    rw [multiJumpOpenLayer_castSucc, multiJumpLayer_castSucc]; exact Set.Ioo_subset_Ico_self) k

private lemma multiJumpPiecewiseAnsatz_eq_of_bounds : ∀ (n : ℕ) {a : Fin n → ℝ}, StrictMono a →
    ∀ (l : Fin (n + 1) → ℝ) (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) (k : Fin (n + 1)) (z : ℝ),
      (∀ j : Fin n, j.succ = k → a j ≤ z) → (∀ i : Fin n, i.castSucc = k → z < a i) →
      multiJumpPiecewiseAnsatz n a l A ψ_g z = ekmanLayerAnsatz (l k) (A k 0) (A k 1) ψ_g z
  | 0, _, _, l, A, ψ_g, k, z, _, _ => by rw [Fin.eq_zero k, multiJumpPiecewiseAnsatz_zero]
  | n + 1, a, ha_mono, l, A, ψ_g, k, z, hlow, hupp => by
      refine Fin.cases (fun _ hupp0 ↦ multiJumpPiecewiseAnsatz_succ_of_lt (hupp0 0 rfl))
        (fun k' hlow' hupp' ↦ ?_) k hlow hupp
      rw [multiJumpPiecewiseAnsatz_succ_of_ge (Fin.cases (fun hl0 ↦ hl0 0 rfl)
        (fun j' hlj ↦ (ha_mono.monotone (Fin.zero_le _)).trans (hlj j'.succ rfl)) k' hlow')]
      exact multiJumpPiecewiseAnsatz_eq_of_bounds n (ha_mono.comp Fin.strictMono_succ)
        (fun i ↦ l i.succ) (fun i ↦ A i.succ) ψ_g k' z (fun j hj ↦ hlow' j.succ (congrArg _ hj))
        (fun i hi ↦ hupp' i.succ (by simpa only [Fin.castSucc_succ] using congrArg Fin.succ hi))

section AnsatzLayers
variable {n : ℕ} {a : Fin n → ℝ} {l : Fin (n + 1) → ℝ}
/-- For positive jump heights, the half-open layers `multiJumpLayer n a k` cover $[0, \infty)$. -/
theorem iUnion_multiJumpLayer (ha_pos : ∀ j : Fin n, 0 < a j) :
    (⋃ k : Fin (n + 1), multiJumpLayer n a k) = Set.Ici 0 := by
  have hle : ∀ (k : Fin (n + 1)) (z : ℝ),
      z ∈ multiJumpLayer n a k → multiJumpLowerBound n a k ≤ z := fun k ↦
    Fin.lastCases (by rw [multiJumpLayer_last]; exact fun _ h ↦ h)
      (fun j ↦ by rw [multiJumpLayer_castSucc]; exact fun _ h ↦ h.1) k
  ext z; simp only [Set.mem_iUnion, Set.mem_Ici]; refine ⟨fun ⟨k, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · exact (Fin.cases le_rfl (fun j ↦ (multiJumpLowerBound_succ n a j).symm ▸ (ha_pos j).le)
      k : 0 ≤ multiJumpLowerBound n a k).trans (hle k z hz)
  · classical
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ multiJumpLowerBound n a k ≤ z
    have h0S : (0 : Fin (n + 1)) ∈ S := by simp [S, hz]
    let km : Fin (n + 1) := S.max' ⟨0, h0S⟩
    have hkm_le : multiJumpLowerBound n a km ≤ z := (Finset.mem_filter.mp (S.max'_mem _)).2
    have hkm_eq : km = S.max' ⟨0, h0S⟩ := rfl
    refine ⟨km, ?_⟩; revert hkm_le hkm_eq
    refine Fin.lastCases (fun h _ ↦ by rwa [multiJumpLayer_last]) (fun j h hj_eq ↦ ?_) km
    rw [multiJumpLayer_castSucc]; exact ⟨h, lt_of_not_ge fun haj ↦
      not_lt_of_ge (hj_eq ▸ S.le_max' j.succ (by simp [S, haj])) j.castSucc_lt_succ⟩
/-- For `StrictMono a`, `multiJumpPiecewiseAnsatz` agrees with `ekmanLayerAnsatz` on layer $k$. -/
theorem multiJumpPiecewiseAnsatz_of_mem_multiJumpLayer (ha_mono : StrictMono a)
    (l : Fin (n + 1) → ℝ) (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) {k : Fin (n + 1)} {z : ℝ}
    (hz : z ∈ multiJumpLayer n a k) :
    multiJumpPiecewiseAnsatz n a l A ψ_g z = ekmanLayerAnsatz (l k) (A k 0) (A k 1) ψ_g z := by
  have hle : multiJumpLowerBound n a k ≤ z := by
    revert hz; exact Fin.lastCases (by rw [multiJumpLayer_last]; exact id)
      (fun m ↦ by rw [multiJumpLayer_castSucc]; exact And.left) k
  exact multiJumpPiecewiseAnsatz_eq_of_bounds n ha_mono l A ψ_g k z
    (fun j hj ↦ by rwa [← hj, multiJumpLowerBound_succ] at hle)
    (fun i hi ↦ by subst hi; rw [multiJumpLayer_castSucc] at hz; exact hz.2)
/-- Classical constant-layer Ekman ODE solvability of `multiJumpPiecewiseAnsatz` on open layers. -/
theorem isConstantLayerSolutionOn_multiJumpPiecewiseAnsatz (ha_mono : StrictMono a)
    {k : Fin (n + 1)} (hl : l k ≠ 0) (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) :
    IsConstantLayerSolutionOn (l k) ψ_g (multiJumpPiecewiseAnsatz n a l A ψ_g)
      (multiJumpOpenLayer n a k) :=
  (isConstantLayerSolutionOn_ekmanLayerAnsatz hl (A k 0) (A k 1) ψ_g _).congr
    (isOpen_multiJumpOpenLayer n a k) fun _ hz ↦ (multiJumpPiecewiseAnsatz_of_mem_multiJumpLayer
      ha_mono l A ψ_g (multiJumpOpenLayer_subset_multiJumpLayer n a k hz)).symm
/-- Classical `IsComplexEkmanSolutionOn` solvability of `multiJumpPiecewiseAnsatz`. -/
theorem isComplexEkmanSolutionOn_multiJumpPiecewiseAnsatz (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) {k : Fin (n + 1)} (hl : l k ≠ 0) (A : Fin (n + 1) → Fin 2 → ℂ)
    (ψ_g : ℂ) : IsComplexEkmanSolutionOn (multiJumpViscosity n a l) ψ_g
      (multiJumpPiecewiseAnsatz n a l A ψ_g) (multiJumpOpenLayer n a k) :=
  (isConstantLayerSolutionOn_iff_isComplexEkmanSolutionOn (isOpen_multiJumpOpenLayer n a k) hl
    (fun _ hz ↦ multiJumpViscosity_of_mem_openLayer ha_pos ha_mono l hz)).mp
    (isConstantLayerSolutionOn_multiJumpPiecewiseAnsatz ha_mono hl A ψ_g)
end AnsatzLayers

/-! ### $2N \times 2N$ boundary and interface matrix system -/

private def colIdx (n : ℕ) : (Fin (n + 1) × Fin 2) ≃ Fin (2 * (n + 1)) := Equiv.trans
  { toFun := fun km ↦ (km.1, if km.1 = Fin.last n then Equiv.swap 0 1 km.2 else km.2)
    invFun := fun km ↦ (km.1, if km.1 = Fin.last n then Equiv.swap 0 1 km.2 else km.2)
    left_inv := by rintro ⟨k, m⟩; dsimp only; split_ifs <;> simp
    right_inv := by rintro ⟨k, m⟩; dsimp only; split_ifs <;> simp }
  { toFun := fun km ↦ ⟨2 * km.1.1 + km.2.1, by have := km.1.2; have := km.2.2; omega⟩
    invFun := fun p ↦ (⟨p.1 / 2, by omega⟩, ⟨p.1 % 2, by omega⟩)
    left_inv := by rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩; ext <;> dsimp <;> omega
    right_inv := by rintro ⟨p, hp⟩; ext; dsimp; omega }
private lemma colIdx_val_bounds (n : ℕ) (k : Fin (n + 1)) (m : Fin 2) :
    2 * k.1 ≤ (colIdx n (k, m)).1 ∧ (colIdx n (k, m)).1 ≤ 2 * k.1 + 1 := by
  dsimp [colIdx]; have := m.2; have := (Equiv.swap 0 1 m).2; split_ifs <;> omega
private lemma colIdx_castSucc (n : ℕ) (j : Fin n) (m : Fin 2) :
    colIdx n (j.castSucc, m) = ⟨2 * j.1 + m.1, by have := m.2; omega⟩ := by
  have hne : j.castSucc ≠ Fin.last n := fun h ↦ by
    have := congrArg Fin.val h; simp [Fin.last] at this; omega
  ext; dsimp [colIdx]; simp [hne]
private lemma colIdx_last (n : ℕ) (m : Fin 2) : colIdx n (Fin.last n, m) =
    ⟨2 * n + (Equiv.swap 0 1 m).1, by have := (Equiv.swap 0 1 m).2; omega⟩ := by
  ext; dsimp [colIdx, Fin.last]; simp
/-- $\mathbb{C}$-linear equivalence flattening `A : Fin (n + 1) → Fin 2 → ℂ` into
$(A_{0,0}, A_{0,1}, \dots, A_{n-1,0}, A_{n-1,1}, A_{n,1}, A_{n,0})^T \in \mathbb{C}^{2(n + 1)}$. -/
def multiJumpUnknownEquiv (n : ℕ) : (Fin (n + 1) → Fin 2 → ℂ) ≃ₗ[ℂ] (Fin (2 * (n + 1)) → ℂ) where
  toFun A p := A ((colIdx n).symm p).1 ((colIdx n).symm p).2
  invFun v k m := v (colIdx n (k, m))
  left_inv A := by ext k m; simp
  right_inv v := by ext p; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] theorem multiJumpUnknownEquiv_apply_two_mul_castSucc (n : ℕ)
    (A : Fin (n + 1) → Fin 2 → ℂ) (j : Fin n) :
    multiJumpUnknownEquiv n A ⟨2 * j.1, by omega⟩ = A j.castSucc 0 := by
  rw [show (⟨2 * j.1, by omega⟩ : Fin _) = colIdx n (j.castSucc, 0) by rw [colIdx_castSucc]; rfl]
  exact congr_fun (congr_fun ((multiJumpUnknownEquiv n).left_inv A) _) 0
@[simp, grind =] theorem multiJumpUnknownEquiv_apply_two_mul_castSucc_add_one (n : ℕ)
    (A : Fin (n + 1) → Fin 2 → ℂ) (j : Fin n) :
    multiJumpUnknownEquiv n A ⟨2 * j.1 + 1, by omega⟩ = A j.castSucc 1 := by
  rw [show (⟨2 * j.1 + 1, by omega⟩ : Fin _) = colIdx n (j.castSucc, 1) by
    rw [colIdx_castSucc]; rfl]
  exact congr_fun (congr_fun ((multiJumpUnknownEquiv n).left_inv A) _) 1
@[simp, grind =] theorem multiJumpUnknownEquiv_apply_two_mul_last (n : ℕ)
    (A : Fin (n + 1) → Fin 2 → ℂ) :
    multiJumpUnknownEquiv n A ⟨2 * n, by omega⟩ = A (Fin.last n) 1 := by
  rw [show (⟨2 * n, by omega⟩ : Fin _) = colIdx n (Fin.last n, 1) by rw [colIdx_last]; simp]
  exact congr_fun (congr_fun ((multiJumpUnknownEquiv n).left_inv A) _) 1
@[simp, grind =] theorem multiJumpUnknownEquiv_apply_two_mul_last_add_one (n : ℕ)
    (A : Fin (n + 1) → Fin 2 → ℂ) :
    multiJumpUnknownEquiv n A ⟨2 * n + 1, by omega⟩ = A (Fin.last n) 0 := by
  rw [show (⟨2 * n + 1, by omega⟩ : Fin _) = colIdx n (Fin.last n, 0) by rw [colIdx_last]; simp]
  exact congr_fun (congr_fun ((multiJumpUnknownEquiv n).left_inv A) _) 0
@[simp, grind =] theorem multiJumpUnknownEquiv_symm_apply_castSucc_zero (n : ℕ)
    (v : Fin (2 * (n + 1)) → ℂ) (j : Fin n) :
    (multiJumpUnknownEquiv n).symm v j.castSucc 0 = v ⟨2 * j.1, by omega⟩ := by
  change v (colIdx n (j.castSucc, 0)) = _; rw [colIdx_castSucc]; rfl
@[simp, grind =] theorem multiJumpUnknownEquiv_symm_apply_castSucc_one (n : ℕ)
    (v : Fin (2 * (n + 1)) → ℂ) (j : Fin n) :
    (multiJumpUnknownEquiv n).symm v j.castSucc 1 = v ⟨2 * j.1 + 1, by omega⟩ := by
  change v (colIdx n (j.castSucc, 1)) = _; rw [colIdx_castSucc]; rfl
@[simp, grind =] theorem multiJumpUnknownEquiv_symm_apply_last_zero (n : ℕ)
    (v : Fin (2 * (n + 1)) → ℂ) :
    (multiJumpUnknownEquiv n).symm v (Fin.last n) 0 = v ⟨2 * n + 1, by omega⟩ := by
  change v (colIdx n (Fin.last n, 0)) = _; rw [colIdx_last]; rfl
@[simp, grind =] theorem multiJumpUnknownEquiv_symm_apply_last_one (n : ℕ)
    (v : Fin (2 * (n + 1)) → ℂ) :
    (multiJumpUnknownEquiv n).symm v (Fin.last n) 1 = v ⟨2 * n, by omega⟩ := by
  change v (colIdx n (Fin.last n, 1)) = _; rw [colIdx_last]; rfl
/-- Right-hand side vector $\mathbf{b} = (-\psi_g, 0, \dots, 0)^T \in \mathbb{C}^{2(n + 1)}$. -/
def multiJumpRhsVec (n : ℕ) (ψ_g : ℂ) (i : Fin (2 * (n + 1))) : ℂ := if i.1 = 0 then -ψ_g else 0
theorem multiJumpRhsVec_def (n : ℕ) (ψ_g : ℂ) (i : Fin (2 * (n + 1))) :
    multiJumpRhsVec n ψ_g i = if i.1 = 0 then -ψ_g else 0 := by rfl
theorem multiJumpRhsVec_zero (n : ℕ) (ψ_g : ℂ) :
    multiJumpRhsVec n ψ_g ⟨0, by omega⟩ = -ψ_g := by rfl
theorem multiJumpRhsVec_of_ne_zero (n : ℕ) (ψ_g : ℂ) {i : Fin (2 * (n + 1))} (hi : i.1 ≠ 0) :
    multiJumpRhsVec n ψ_g i = 0 := by simp [multiJumpRhsVec_def, hi]
@[simp, grind =] theorem multiJumpRhsVec_zero_ψg (n : ℕ) : multiJumpRhsVec n 0 = 0 := by
  ext i; simp [multiJumpRhsVec_def]

/-- The $2(n + 1) \times 2(n + 1)$ boundary, continuity, and flux system matrix $\mathcal{M}$. -/
noncomputable def multiJumpSystemMatrix (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) :
    Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℂ := Matrix.of fun i col ↦
  if hi0 : i.1 = 0 then if col.1 = 0 ∨ col.1 = 1 then 1 else 0
  else if hif : i.1 ≤ 2 * n then
    let r : Fin 2 := if i.1 ≤ n then 0 else 1
    let j : Fin n := if _ : i.1 ≤ n then ⟨i.1 - 1, by omega⟩ else ⟨i.1 - (n + 1), by omega⟩
    if col.1 = 2 * j.1 then leftJumpMatrix (a j) (l j.castSucc) r 0
    else if col.1 = 2 * j.1 + 1 then leftJumpMatrix (a j) (l j.castSucc) r 1
    else if j.1 + 1 < n then if col.1 = 2 * (j.1 + 1) then -rightJumpMatrix (a j) (l j.succ) r 0
      else if col.1 = 2 * (j.1 + 1) + 1 then -rightJumpMatrix (a j) (l j.succ) r 1 else 0
    else if col.1 = 2 * n then -rightJumpMatrix (a j) (l j.succ) r 1 else 0
  else if col.1 = 2 * n + 1 then 1 else 0
theorem multiJumpSystemMatrix_def (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (i col : Fin (2 * (n + 1))) : multiJumpSystemMatrix n a l i col =
    if hi0 : i.1 = 0 then if col.1 = 0 ∨ col.1 = 1 then 1 else 0
    else if hif : i.1 ≤ 2 * n then
      let r : Fin 2 := if i.1 ≤ n then 0 else 1
      let j : Fin n := if _ : i.1 ≤ n then ⟨i.1 - 1, by omega⟩ else ⟨i.1 - (n + 1), by omega⟩
      if col.1 = 2 * j.1 then leftJumpMatrix (a j) (l j.castSucc) r 0
      else if col.1 = 2 * j.1 + 1 then leftJumpMatrix (a j) (l j.castSucc) r 1
      else if j.1 + 1 < n then if col.1 = 2 * (j.1 + 1) then -rightJumpMatrix (a j) (l j.succ) r 0
        else if col.1 = 2 * (j.1 + 1) + 1 then -rightJumpMatrix (a j) (l j.succ) r 1 else 0
      else if col.1 = 2 * n then -rightJumpMatrix (a j) (l j.succ) r 1 else 0
    else if col.1 = 2 * n + 1 then 1 else 0 := by rfl
theorem multiJumpSystemMatrix_apply_zero (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (col : Fin (2 * (n + 1))) : multiJumpSystemMatrix n a l ⟨0, by omega⟩ col =
      if col.1 = 0 ∨ col.1 = 1 then 1 else 0 := by rfl
theorem multiJumpSystemMatrix_apply_cont (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (j : Fin n) (col : Fin (2 * (n + 1))) : multiJumpSystemMatrix n a l ⟨1 + j.1, by omega⟩ col =
      if col.1 = 2 * j.1 then alphaCoeff (a j) (l j.castSucc)
      else if col.1 = 2 * j.1 + 1 then alphaHatCoeff (a j) (l j.castSucc)
      else if j.1 + 1 < n then if col.1 = 2 * (j.1 + 1) then -betaCoeff (a j) (l j.succ)
        else if col.1 = 2 * (j.1 + 1) + 1 then -betaHatCoeff (a j) (l j.succ) else 0
      else if col.1 = 2 * n then -betaHatCoeff (a j) (l j.succ) else 0 := by
  rw [multiJumpSystemMatrix_def]; dsimp only
  simp only [show ¬ 1 + j.1 = 0 by omega, show 1 + j.1 ≤ 2 * n by omega, show 1 + j.1 ≤ n by omega,
    ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, leftJumpMatrix_apply_zero_zero,
    leftJumpMatrix_apply_zero_one, rightJumpMatrix_apply_zero_zero, rightJumpMatrix_apply_zero_one]
theorem multiJumpSystemMatrix_apply_flux (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (j : Fin n) (col : Fin (2 * (n + 1))) :
    multiJumpSystemMatrix n a l ⟨1 + n + j.1, by omega⟩ col =
      if col.1 = 2 * j.1 then (l j.castSucc : ℂ) * alphaCoeff (a j) (l j.castSucc)
      else if col.1 = 2 * j.1 + 1 then -(l j.castSucc : ℂ) * alphaHatCoeff (a j) (l j.castSucc)
      else if j.1 + 1 < n then
        if col.1 = 2 * (j.1 + 1) then -(l j.succ : ℂ) * betaCoeff (a j) (l j.succ)
        else if col.1 = 2 * (j.1 + 1) + 1 then (l j.succ : ℂ) * betaHatCoeff (a j) (l j.succ) else 0
      else if col.1 = 2 * n then (l j.succ : ℂ) * betaHatCoeff (a j) (l j.succ) else 0 := by
  rw [multiJumpSystemMatrix_def]; dsimp only
  simp only [show ¬ 1 + n + j.1 = 0 by omega, show 1 + n + j.1 ≤ 2 * n by omega,
    show ¬ 1 + n + j.1 ≤ n by omega, ↓reduceIte, ↓reduceDIte, show 1 + n + j.1 - (n + 1) = j.1 by
      omega, leftJumpMatrix_apply_one_zero, leftJumpMatrix_apply_one_one,
    rightJumpMatrix_apply_one_zero, rightJumpMatrix_apply_one_one, neg_mul, neg_neg]
theorem multiJumpSystemMatrix_apply_last (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (col : Fin (2 * (n + 1))) : multiJumpSystemMatrix n a l ⟨2 * n + 1, by omega⟩ col =
      if col.1 = 2 * n + 1 then 1 else 0 := by
  rw [multiJumpSystemMatrix_def]; dsimp only
  simp only [show ¬ 2 * n + 1 = 0 by omega, show ¬ 2 * n + 1 ≤ 2 * n by omega, ↓reduceDIte]

private lemma interfaceRow_lt (n : ℕ) (j : Fin n) (r : Fin 2) :
    1 + r.1 * n + j.1 < 2 * (n + 1) := by fin_cases r <;> dsimp <;> omega
private lemma systemMatrix_interface_colIdx (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (j : Fin n) (r : Fin 2) (k : Fin (n + 1)) (m : Fin 2) :
    multiJumpSystemMatrix n a l ⟨1 + r.1 * n + j.1, interfaceRow_lt n j r⟩ (colIdx n (k, m)) =
      if k = j.castSucc then leftJumpMatrix (a j) (l j.castSucc) r m
      else if k = j.succ then
        if k = Fin.last n ∧ m = 0 then 0 else -rightJumpMatrix (a j) (l j.succ) r m
      else 0 := by
  have hrow (col : Fin (2 * (n + 1))) :
      multiJumpSystemMatrix n a l ⟨1 + r.1 * n + j.1, interfaceRow_lt n j r⟩ col =
        if col.1 = 2 * j.1 then leftJumpMatrix (a j) (l j.castSucc) r 0
        else if col.1 = 2 * j.1 + 1 then leftJumpMatrix (a j) (l j.castSucc) r 1
        else if j.1 + 1 < n then if col.1 = 2 * (j.1 + 1) then -rightJumpMatrix (a j) (l j.succ) r 0
          else if col.1 = 2 * (j.1 + 1) + 1 then -rightJumpMatrix (a j) (l j.succ) r 1 else 0
        else if col.1 = 2 * n then -rightJumpMatrix (a j) (l j.succ) r 1 else 0 := by
    rw [multiJumpSystemMatrix_def]; fin_cases r <;> dsimp only
    · simp only [show ¬ 1 + 0 * n + j.1 = 0 by omega, show 1 + 0 * n + j.1 ≤ 2 * n by omega,
        show 1 + 0 * n + j.1 ≤ n by omega, ↓reduceIte, ↓reduceDIte,
        show 1 + 0 * n + j.1 - 1 = j.1 by omega, Fin.eta, Fin.zero_eta]
    · simp only [show ¬ 1 + 1 * n + j.1 = 0 by omega, show 1 + 1 * n + j.1 ≤ 2 * n by omega,
        show ¬ 1 + 1 * n + j.1 ≤ n by omega, ↓reduceIte, ↓reduceDIte,
        show 1 + 1 * n + j.1 - (n + 1) = j.1 by omega, Fin.eta, Fin.mk_one]
  rw [hrow]; by_cases hcs : k = j.castSucc
  · subst hcs; simp only [↓reduceIte, colIdx_castSucc]
    fin_cases m <;> dsimp <;> split_ifs <;> first | omega | rfl
  · by_cases hsu : k = j.succ
    · subst hsu; simp only [hcs, ↓reduceIte]; by_cases hlt : j.1 + 1 < n
      · let j' : Fin n := ⟨j.1 + 1, hlt⟩
        have hnl : j.succ ≠ Fin.last n := fun h ↦ by
          have := congrArg Fin.val h; dsimp [Fin.last] at this; omega
        simp only [hnl, false_and, ↓reduceIte]
        rw [show colIdx n (j.succ, m) = colIdx n (j'.castSucc, m) by rfl, colIdx_castSucc]
        fin_cases m <;> dsimp [j'] <;> split_ifs <;> first | omega | rfl
      · have hjs : j.succ = Fin.last n := by ext; dsimp [Fin.last]; omega
        rw [show colIdx n (j.succ, m) = colIdx n (Fin.last n, m) by rw [hjs], colIdx_last]
        simp only [hjs, true_and, hlt, ↓reduceIte]; fin_cases m
        · simp only [Fin.zero_eta, Equiv.swap_apply_left, Fin.val_one, ↓reduceIte]
          split_ifs <;> first | omega | rfl
        · simp only [Fin.mk_one, Equiv.swap_apply_right, Fin.val_zero, add_zero, one_ne_zero,
            ↓reduceIte]; split_ifs <;> first | omega | rfl
    · simp only [hcs, hsu, ↓reduceIte]; have := colIdx_val_bounds n k m
      have : k.1 ≠ j.1 := fun h ↦ hcs (Fin.ext h)
      have : k.1 ≠ j.1 + 1 := fun h ↦ hsu (Fin.ext h); split_ifs <;> first | omega | rfl

/-- Block-matrix characterization of $\mathcal{M}\mathbf{A} = \mathbf{b}$ via `leftJumpMatrix` and
`rightJumpMatrix`. -/
theorem multiJumpSystemMatrix_mulVec_eq_iff (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) :
    multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A = multiJumpRhsVec n ψ_g ↔
      A 0 0 + A 0 1 + ψ_g = 0 ∧ A (Fin.last n) 0 = 0 ∧
      ∀ j : Fin n, leftJumpMatrix (a j) (l j.castSucc) *ᵥ A j.castSucc =
        rightJumpMatrix (a j) (l j.succ) *ᵥ A j.succ := by
  have hsum (i : Fin (2 * (n + 1))) :
      (multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A) i =
      ∑ k : Fin (n + 1), (multiJumpSystemMatrix n a l i (colIdx n (k, 0)) * A k 0 +
        multiJumpSystemMatrix n a l i (colIdx n (k, 1)) * A k 1) := by
    rw [Matrix.mulVec, dotProduct, ← (colIdx n).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Fin.sum_univ_two]
    change _ * A ((colIdx n).symm (colIdx n (k, 0))).1 ((colIdx n).symm (colIdx n (k, 0))).2 +
      _ * A ((colIdx n).symm (colIdx n (k, 1))).1 ((colIdx n).symm (colIdx n (k, 1))).2 = _; simp
  have hr0 : (multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A) ⟨0, by omega⟩ =
      A 0 0 + A 0 1 := by
    rw [hsum, Finset.sum_eq_single 0]
    · rw [multiJumpSystemMatrix_apply_zero, multiJumpSystemMatrix_apply_zero]
      cases n with
      | zero => rw [show (0 : Fin 1) = Fin.last 0 from rfl, colIdx_last, colIdx_last]; simp
      | succ m => rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
          colIdx_castSucc, colIdx_castSucc]; simp
    · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hgt (m) : ¬ ((colIdx n (k, m)).1 = 0 ∨ (colIdx n (k, m)).1 = 1) := by
        have := colIdx_val_bounds n k m; omega
      rw [multiJumpSystemMatrix_apply_zero, multiJumpSystemMatrix_apply_zero]
      simp only [hgt 0, hgt 1, ↓reduceIte, zero_mul, add_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hrl : (multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A) ⟨2 * n + 1, by omega⟩ =
      A (Fin.last n) 0 := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨2 * n + 1, by omega⟩]
    · rw [multiJumpSystemMatrix_apply_last]; dsimp only; simp only [↓reduceIte, one_mul]
      exact multiJumpUnknownEquiv_apply_two_mul_last_add_one n A
    · intro col _ hne; have hc : ¬ col.1 = 2 * n + 1 := fun h ↦ hne (Fin.ext h)
      rw [multiJumpSystemMatrix_apply_last]; simp [hc]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hri (hlast : A (Fin.last n) 0 = 0) (j : Fin n) (r : Fin 2) :
      (multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A)
        ⟨1 + r.1 * n + j.1, interfaceRow_lt n j r⟩ =
      (leftJumpMatrix (a j) (l j.castSucc) *ᵥ A j.castSucc) r -
        (rightJumpMatrix (a j) (l j.succ) *ᵥ A j.succ) r := by
    have hne : j.castSucc ≠ j.succ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hterm (k : Fin (n + 1)) :
        multiJumpSystemMatrix n a l ⟨1 + r.1 * n + j.1, interfaceRow_lt n j r⟩ (colIdx n (k, 0)) *
          A k 0 + multiJumpSystemMatrix n a l ⟨1 + r.1 * n + j.1, interfaceRow_lt n j r⟩
            (colIdx n (k, 1)) * A k 1 =
        (if k = j.castSucc then (leftJumpMatrix (a j) (l j.castSucc) *ᵥ A j.castSucc) r else 0) +
          (if k = j.succ then -(rightJumpMatrix (a j) (l j.succ) *ᵥ A j.succ) r else 0) := by
      rw [systemMatrix_interface_colIdx, systemMatrix_interface_colIdx,
        Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases h1 : k = j.castSucc; · subst h1; simp [hne]
      by_cases h2 : k = j.succ
      · subst h2; simp only [h1, ↓reduceIte, zero_add]
        by_cases hl2 : j.succ = Fin.last n; · simp [hl2, hlast]
        · simp [hl2]; ring
      · simp [h1, h2]
    rw [hsum]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  refine ⟨fun h ↦ ?_, fun ⟨h0, hlast, hjump⟩ ↦ funext fun i ↦ ?_⟩
  · have h0 := congr_fun h ⟨0, by omega⟩; rw [hr0, multiJumpRhsVec_zero] at h0
    have hlast := congr_fun h ⟨2 * n + 1, by omega⟩
    rw [hrl, multiJumpRhsVec_of_ne_zero n ψ_g (by dsimp; omega)] at hlast
    refine ⟨by linear_combination h0, hlast, fun j ↦ funext fun r ↦ sub_eq_zero.mp ?_⟩
    have hr := congr_fun h ⟨1 + r.1 * n + j.1, interfaceRow_lt n j r⟩
    rwa [hri hlast j r, multiJumpRhsVec_of_ne_zero n ψ_g (by dsimp; omega)] at hr
  · by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hr0, multiJumpRhsVec_zero]; linear_combination h0
    · by_cases hic : i.1 ≤ n
      · let j : Fin n := ⟨i.1 - 1, by omega⟩
        rw [multiJumpRhsVec_of_ne_zero n ψ_g hi0,
          show i = ⟨1 + (0 : Fin 2).1 * n + j.1, interfaceRow_lt n j 0⟩ by ext; dsimp [j]; omega,
          hri hlast j 0, congr_fun (hjump j) 0, sub_self]
      · by_cases hif : i.1 ≤ 2 * n
        · let j : Fin n := ⟨i.1 - (n + 1), by omega⟩
          rw [multiJumpRhsVec_of_ne_zero n ψ_g hi0,
            show i = ⟨1 + (1 : Fin 2).1 * n + j.1, interfaceRow_lt n j 1⟩ by ext; dsimp [j]; omega,
            hri hlast j 1, congr_fun (hjump j) 1, sub_self]
        · rw [multiJumpRhsVec_of_ne_zero n ψ_g hi0,
            show i = ⟨2 * n + 1, by omega⟩ by ext; dsimp; omega, hrl]; exact hlast

/-- Scalar row-by-row characterization of $\mathcal{M}\mathbf{A} = \mathbf{b}$ with `betaHatCoeff`
on the uppermost interface. -/
theorem multiJumpSystemMatrix_mulVec_eq_scalar_iff (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) :
    multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A = multiJumpRhsVec n ψ_g ↔
      A 0 0 + A 0 1 + ψ_g = 0 ∧ A (Fin.last n) 0 = 0 ∧
      (∀ j : Fin n, alphaCoeff (a j) (l j.castSucc) * A j.castSucc 0 +
          alphaHatCoeff (a j) (l j.castSucc) * A j.castSucc 1 =
        if j.1 + 1 < n then
          betaCoeff (a j) (l j.succ) * A j.succ 0 + betaHatCoeff (a j) (l j.succ) * A j.succ 1
        else betaHatCoeff (a j) (l j.succ) * A j.succ 1) ∧
      (∀ j : Fin n, (l j.castSucc : ℂ) * alphaCoeff (a j) (l j.castSucc) * A j.castSucc 0 -
          (l j.castSucc : ℂ) * alphaHatCoeff (a j) (l j.castSucc) * A j.castSucc 1 =
        if j.1 + 1 < n then
          (l j.succ : ℂ) * betaCoeff (a j) (l j.succ) * A j.succ 0 -
            (l j.succ : ℂ) * betaHatCoeff (a j) (l j.succ) * A j.succ 1
        else -(l j.succ : ℂ) * betaHatCoeff (a j) (l j.succ) * A j.succ 1) := by
  rw [multiJumpSystemMatrix_mulVec_eq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hlast ↦ ?_
  simp only [funext_iff, Fin.forall_fin_two, forall_and, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, leftJumpMatrix_apply_zero_zero, leftJumpMatrix_apply_zero_one,
    rightJumpMatrix_apply_zero_zero, rightJumpMatrix_apply_zero_one, leftJumpMatrix_apply_one_zero,
    leftJumpMatrix_apply_one_one, rightJumpMatrix_apply_one_zero, rightJumpMatrix_apply_one_one]
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)
  · split_ifs with hlt; · rfl
    rw [show j.succ = Fin.last n by ext; dsimp [Fin.last]; omega, hlast, mul_zero, zero_add]
  · split_ifs with hlt
    · constructor <;> (intro h; linear_combination h)
    · rw [show j.succ = Fin.last n by ext; dsimp [Fin.last]; omega, hlast, mul_zero, zero_add]
      constructor <;> (intro h; linear_combination h)

/-! ### Explicit transfer-matrix solution, invertibility, and erratum counterexample -/

/-- Suffix transfer-matrix multiplier vector $\lambda_k = (\lambda_{k,0}, \lambda_{k,1})^T$. -/
noncomputable def multiJumpLayerLambda :
    (n : ℕ) → (Fin n → ℝ) → (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin 2 → ℂ
  | 0, _, _, _ => ![0, 1]
  | n + 1, a, l, k => Fin.cases (stepTransferMatrix (a 0) (l 0) (l 1) *ᵥ
      multiJumpLayerLambda n (fun j ↦ a j.succ) (fun i ↦ l i.succ) 0)
      (fun k' ↦ multiJumpLayerLambda n (fun j ↦ a j.succ) (fun i ↦ l i.succ) k') k
@[simp, grind =] theorem multiJumpLayerLambda_succ_succ (n : ℕ) (a : Fin (n + 1) → ℝ)
    (l : Fin (n + 2) → ℝ) (k : Fin (n + 1)) : multiJumpLayerLambda (n + 1) a l k.succ =
      multiJumpLayerLambda n (fun j ↦ a j.succ) (fun i ↦ l i.succ) k := by
  simp [multiJumpLayerLambda]
@[simp, grind =] theorem multiJumpLayerLambda_last (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) :
    multiJumpLayerLambda n a l (Fin.last n) = ![0, 1] := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [← Fin.succ_last, multiJumpLayerLambda_succ_succ]; exact ih _ _
/-- One-step downward transfer recurrence relating `multiJumpLayerLambda` across jump $j$. -/
theorem multiJumpLayerLambda_castSucc (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) (j : Fin n) :
    multiJumpLayerLambda n a l j.castSucc =
      stepTransferMatrix (a j) (l j.castSucc) (l j.succ) *ᵥ multiJumpLayerLambda n a l j.succ := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ _ ih =>
    refine Fin.cases (by rw [Fin.castSucc_zero, multiJumpLayerLambda_succ_succ]; rfl) (fun j' ↦ by
      rw [Fin.castSucc_succ, multiJumpLayerLambda_succ_succ, multiJumpLayerLambda_succ_succ]
      exact ih (fun i ↦ a i.succ) (fun i ↦ l i.succ) j') j
private lemma multiJumpLayerLambda_zero_eq_mulVec (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) :
    multiJumpLayerLambda n a l 0 = multiJumpTransferProduct n a l *ᵥ ![0, 1] := by
  induction n with
  | zero => simp [multiJumpLayerLambda]
  | succ _ ih =>
    simp [multiJumpLayerLambda, ih, multiJumpTransferProduct_succ_left, Matrix.mulVec_mulVec]
@[simp, grind =] theorem multiJumpLayerLambda_zero_apply_zero (n : ℕ) (a : Fin n → ℝ)
    (l : Fin (n + 1) → ℝ) : multiJumpLayerLambda n a l 0 0 = multiJumpLambda00 n a l := by
  rw [multiJumpLayerLambda_zero_eq_mulVec, multiJumpTransferProduct_mulVec_of_fst_eq_zero n a l rfl]
  simp
@[simp, grind =] theorem multiJumpLayerLambda_zero_apply_one (n : ℕ) (a : Fin n → ℝ)
    (l : Fin (n + 1) → ℝ) : multiJumpLayerLambda n a l 0 1 = multiJumpLambda01 n a l := by
  rw [multiJumpLayerLambda_zero_eq_mulVec, multiJumpTransferProduct_mulVec_of_fst_eq_zero n a l rfl]
  simp
private lemma jump_and_top_iff_eq_smul_layerLambda (n : ℕ) (a : Fin n → ℝ) {l : Fin (n + 1) → ℝ}
    (hl : ∀ j : Fin n, l j.castSucc ≠ 0) (A : Fin (n + 1) → Fin 2 → ℂ) :
    (A (Fin.last n) 0 = 0 ∧ ∀ j : Fin n,
      leftJumpMatrix (a j) (l j.castSucc) *ᵥ A j.castSucc =
        rightJumpMatrix (a j) (l j.succ) *ᵥ A j.succ) ↔
      ∀ k : Fin (n + 1), A k = A (Fin.last n) 1 • multiJumpLayerLambda n a l k := by
  constructor
  · induction n with
    | zero =>
      rintro ⟨hlast, _⟩ k; ext m; rw [Fin.eq_zero k]
      fin_cases m; · simpa [multiJumpLayerLambda, Fin.last] using hlast
      · simp [multiJumpLayerLambda]
    | succ d ih =>
      rintro ⟨hlast, hjump⟩
      have hrec := ih (fun j ↦ a j.succ) (l := fun i ↦ l i.succ)
        (fun j ↦ by simpa [Fin.castSucc_succ] using hl j.succ) (fun k' ↦ A k'.succ)
        ⟨by simpa [Fin.succ_last] using hlast,
          fun j ↦ by simpa [Fin.castSucc_succ] using hjump j.succ⟩
      intro k; refine Fin.cases ?_ (fun k' ↦ by simpa [Fin.succ_last] using hrec k') k
      have hj0 := hjump 0; simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hj0
      have h0 := (mulVec_leftJumpMatrix_eq_iff (by simpa using hl 0) (a 0) (l 1) (A 0) (A 1)).mp hj0
      have hA1 : A 1 = A (Fin.last (d + 1)) 1 •
          multiJumpLayerLambda d (fun j ↦ a j.succ) (fun i ↦ l i.succ) 0 := by
        simpa [Fin.succ_zero_eq_one, Fin.succ_last] using hrec 0
      rw [h0, hA1, Matrix.mulVec_smul]; rfl
  · intro hA
    refine ⟨by rw [hA (Fin.last n), multiJumpLayerLambda_last]; simp, fun j ↦ ?_⟩
    rw [mulVec_leftJumpMatrix_eq_iff (hl j), hA j.castSucc, hA j.succ,
      multiJumpLayerLambda_castSucc, Matrix.mulVec_smul]
/-- Top-layer decaying-mode amplitude $A_{n,1} = -\psi_g / (\lambda_{0,0} + \lambda_{0,1})$. -/
noncomputable def multiJumpTopAmplitude (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (ψ_g : ℂ) : ℂ := -ψ_g / (multiJumpLambda00 n a l + multiJumpLambda01 n a l)
theorem multiJumpTopAmplitude_def (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) (ψ_g : ℂ) :
    multiJumpTopAmplitude n a l ψ_g =
      -ψ_g / (multiJumpLambda00 n a l + multiJumpLambda01 n a l) := by rfl
@[simp, grind =] theorem multiJumpTopAmplitude_zero_right (n : ℕ) (a : Fin n → ℝ)
    (l : Fin (n + 1) → ℝ) : multiJumpTopAmplitude n a l 0 = 0 := by simp [multiJumpTopAmplitude_def]
/-- Closed-form amplitude table $A_{k,m} = \lambda_{k,m} A_{n,1}$ solving the $N$-layer system. -/
noncomputable def multiJumpCoeffs (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) (ψ_g : ℂ)
    (k : Fin (n + 1)) (m : Fin 2) : ℂ :=
  multiJumpLayerLambda n a l k m * multiJumpTopAmplitude n a l ψ_g
theorem multiJumpCoeffs_def (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) (ψ_g : ℂ)
    (k : Fin (n + 1)) (m : Fin 2) : multiJumpCoeffs n a l ψ_g k m =
      multiJumpLayerLambda n a l k m * multiJumpTopAmplitude n a l ψ_g := by rfl
@[simp, grind =] theorem multiJumpCoeffs_zero_right (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) (m : Fin 2) : multiJumpCoeffs n a l 0 k m = 0 := by simp [multiJumpCoeffs_def]
@[simp, grind =] theorem multiJumpCoeffs_last_zero (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (ψ_g : ℂ) : multiJumpCoeffs n a l ψ_g (Fin.last n) 0 = 0 := by simp [multiJumpCoeffs_def]
@[simp, grind =] theorem multiJumpCoeffs_last_one (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (ψ_g : ℂ) : multiJumpCoeffs n a l ψ_g (Fin.last n) 1 = multiJumpTopAmplitude n a l ψ_g := by
  simp [multiJumpCoeffs_def]

section AlgebraicSolvability
variable (n : ℕ) {a : Fin n → ℝ} {l : Fin (n + 1) → ℝ}
/-- Invertibility criterion for $\mathcal{M}$ when $l_0, \dots, l_{n-1} \ne 0$. -/
theorem isUnit_multiJumpSystemMatrix_iff (a : Fin n → ℝ) {l : Fin (n + 1) → ℝ}
    (hl : ∀ j : Fin n, l j.castSucc ≠ 0) : IsUnit (multiJumpSystemMatrix n a l) ↔
      multiJumpLambda00 n a l + multiJumpLambda01 n a l ≠ 0 := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; constructor
  · intro hinj hsum_zero
    let A := multiJumpLayerLambda n a l; have hA_last : A (Fin.last n) 1 = 1 := by simp [A]
    have hsys : multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A =
        multiJumpSystemMatrix n a l *ᵥ 0 := by
      rw [Matrix.mulVec_zero, ← multiJumpRhsVec_zero_ψg n, multiJumpSystemMatrix_mulVec_eq_iff]
      exact ⟨by simp [A, hsum_zero],
        (jump_and_top_iff_eq_smul_layerLambda n a hl A).mpr fun k ↦ by simp [A, hA_last]⟩
    have hA0 : A = 0 := (multiJumpUnknownEquiv n).map_eq_zero_iff.mp (hinj hsys)
    exact one_ne_zero (hA_last.symm.trans (by simp [hA0]))
  · intro hsum_ne v₁ v₂ hv
    let v := v₁ - v₂; let A := (multiJumpUnknownEquiv n).symm v
    have hv_eq : multiJumpUnknownEquiv n A = v := (multiJumpUnknownEquiv n).apply_symm_apply v
    obtain ⟨h0, hlast, hjump⟩ := (multiJumpSystemMatrix_mulVec_eq_iff n a l A 0).mp
      (by rw [hv_eq, multiJumpRhsVec_zero_ψg]; dsimp [v]; rw [Matrix.mulVec_sub, hv, sub_self])
    have hmul := (jump_and_top_iff_eq_smul_layerLambda n a hl A).mp ⟨hlast, hjump⟩
    have hd0 : (multiJumpLambda00 n a l + multiJumpLambda01 n a l) * A (Fin.last n) 1 = 0 := by
      have hs : A (Fin.last n) 1 * multiJumpLambda00 n a l +
          A (Fin.last n) 1 * multiJumpLambda01 n a l + 0 = 0 := by simpa [hmul 0] using h0
      linear_combination hs
    have hA_zero : A = 0 := funext fun k ↦ by
      simp [hmul k, (mul_eq_zero.mp hd0).resolve_left hsum_ne]
    exact sub_eq_zero.mp (hv_eq.symm.trans (by rw [hA_zero, map_zero]))
/-- Determinant non-vanishing criterion for $\mathcal{M}$ when $l_0, \dots, l_{n-1} \ne 0$. -/
theorem det_multiJumpSystemMatrix_ne_zero_iff (a : Fin n → ℝ) {l : Fin (n + 1) → ℝ}
    (hl : ∀ j : Fin n, l j.castSucc ≠ 0) : (multiJumpSystemMatrix n a l).det ≠ 0 ↔
      multiJumpLambda00 n a l + multiJumpLambda01 n a l ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, isUnit_multiJumpSystemMatrix_iff n a hl]
/-- Unconditional invertibility of `multiJumpSystemMatrix n a l` for positive parameters. -/
theorem isUnit_multiJumpSystemMatrix (ha_pos : ∀ j : Fin n, 0 < a j) (ha_mono : StrictMono a)
    (hl_pos : ∀ k : Fin (n + 1), 0 < l k) : IsUnit (multiJumpSystemMatrix n a l) :=
  (isUnit_multiJumpSystemMatrix_iff n a fun j ↦ (hl_pos j.castSucc).ne').mpr
    (multiJumpLambda00_add_multiJumpLambda01_ne_zero n ha_pos ha_mono hl_pos)
/-- Unconditional non-vanishing determinant `(multiJumpSystemMatrix n a l).det ≠ 0`. -/
theorem det_multiJumpSystemMatrix_ne_zero (ha_pos : ∀ j : Fin n, 0 < a j) (ha_mono : StrictMono a)
    (hl_pos : ∀ k : Fin (n + 1), 0 < l k) : (multiJumpSystemMatrix n a l).det ≠ 0 :=
  (det_multiJumpSystemMatrix_ne_zero_iff n a fun j ↦ (hl_pos j.castSucc).ne').mpr
    (multiJumpLambda00_add_multiJumpLambda01_ne_zero n ha_pos ha_mono hl_pos)
/-- Explicit solution characterization of $\mathcal{M}\mathbf{A} = \mathbf{b}$. -/
theorem multiJumpSystemMatrix_mulVec_eq_iff_eq_multiJumpCoeffs (a : Fin n → ℝ)
    {l : Fin (n + 1) → ℝ} (hl : ∀ j : Fin n, l j.castSucc ≠ 0)
    (hlam : multiJumpLambda00 n a l + multiJumpLambda01 n a l ≠ 0)
    (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) :
    multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A = multiJumpRhsVec n ψ_g ↔
      A = multiJumpCoeffs n a l ψ_g := by
  rw [multiJumpSystemMatrix_mulVec_eq_iff, jump_and_top_iff_eq_smul_layerLambda n a hl A]
  refine ⟨fun ⟨h0, hmul⟩ ↦ ?_, ?_⟩
  · have hd_eq : (multiJumpLambda00 n a l + multiJumpLambda01 n a l) * A (Fin.last n) 1 = -ψ_g := by
      have hs : A (Fin.last n) 1 * multiJumpLambda00 n a l +
          A (Fin.last n) 1 * multiJumpLambda01 n a l + ψ_g = 0 := by simpa [hmul 0] using h0
      linear_combination hs
    have hd : A (Fin.last n) 1 = multiJumpTopAmplitude n a l ψ_g :=
      mul_left_cancel₀ hlam (by rw [hd_eq, multiJumpTopAmplitude_def, mul_div_cancel₀ _ hlam])
    ext k m; simp [hmul k, hd, multiJumpCoeffs_def, mul_comm]
  · rintro rfl; refine ⟨?_, fun k ↦ by ext m; simp [multiJumpCoeffs_def, mul_comm]⟩
    rw [multiJumpCoeffs_def, multiJumpCoeffs_def, multiJumpLayerLambda_zero_apply_zero,
      multiJumpLayerLambda_zero_apply_one, ← add_mul, multiJumpTopAmplitude_def,
      mul_div_cancel₀ _ hlam, neg_add_cancel]
/-- Unique solvability of $\mathcal{M}\mathbf{A} = \mathbf{b}$ when the top transfer sum is
nonzero. -/
theorem existsUnique_multiJump_system_of_lambda_sum_ne_zero (a : Fin n → ℝ) {l : Fin (n + 1) → ℝ}
    (hl : ∀ j : Fin n, l j.castSucc ≠ 0)
    (hlam : multiJumpLambda00 n a l + multiJumpLambda01 n a l ≠ 0) (ψ_g : ℂ) :
    ∃! A, multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A = multiJumpRhsVec n ψ_g :=
  ⟨multiJumpCoeffs n a l ψ_g,
    (multiJumpSystemMatrix_mulVec_eq_iff_eq_multiJumpCoeffs n a hl hlam _ ψ_g).mpr rfl,
    fun A hA ↦ (multiJumpSystemMatrix_mulVec_eq_iff_eq_multiJumpCoeffs n a hl hlam A ψ_g).mp hA⟩
/-- Unconditional unique solvability of $\mathcal{M}\mathbf{A} = \mathbf{b}$ for every $n$. -/
theorem existsUnique_multiJump_system (ha_pos : ∀ j : Fin n, 0 < a j) (ha_mono : StrictMono a)
    (hl_pos : ∀ k : Fin (n + 1), 0 < l k) (ψ_g : ℂ) :
    ∃! A, multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A = multiJumpRhsVec n ψ_g :=
  existsUnique_multiJump_system_of_lambda_sum_ne_zero n a (fun j ↦ (hl_pos j.castSucc).ne')
    (multiJumpLambda00_add_multiJumpLambda01_ne_zero n ha_pos ha_mono hl_pos) ψ_g
/-- Small-jump unique-solvability corollary for $\mathcal{M}\mathbf{A} = \mathbf{b}$. -/
theorem exists_eps_existsUnique_multiJump_system (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) :
    ∃ ε : Fin n → ℝ, (∀ j : Fin n, 0 < ε j) ∧ ∀ l : Fin (n + 1) → ℝ, (∀ k, 0 < l k) →
      (∀ j : Fin n, |l j.succ - l j.castSucc| / |l j.succ + l j.castSucc| ≤ ε j) → ∀ ψ_g : ℂ,
        ∃! A, multiJumpSystemMatrix n a l *ᵥ multiJumpUnknownEquiv n A = multiJumpRhsVec n ψ_g := by
  obtain ⟨ε, hε_pos, hε_lam⟩ := exists_eps_multiJumpLambda00_add_multiJumpLambda01_ne_zero n
    ha_pos ha_mono
  exact ⟨ε, hε_pos, fun l hl_pos hrel ψ_g ↦ existsUnique_multiJump_system_of_lambda_sum_ne_zero n a
    (fun j ↦ (hl_pos j.castSucc).ne') (hε_lam l hl_pos hrel) ψ_g⟩
end AlgebraicSolvability

/-- Single-jump specialization of `multiJumpTopAmplitude` to `oneJumpD`. -/
theorem multiJumpTopAmplitude_one {h l' : ℝ} (hh : 0 < h) (hl' : 0 < l') (ψ_g : ℂ) :
    multiJumpTopAmplitude 1 ![h] ![1, l'] ψ_g = oneJumpD h l' ψ_g := by
  rw [multiJumpTopAmplitude_def, multiJumpLambda00_one, multiJumpLambda01_one,
    oneJumpD_eq_neg_div_lambda_sum hh hl' ψ_g]; simp
/-- Single-jump specialization of `multiJumpCoeffs` to `oneJumpA`–`oneJumpD`. -/
theorem multiJumpCoeffs_one {h l' : ℝ} (hh : 0 < h) (hl' : 0 < l') (ψ_g : ℂ) :
    multiJumpCoeffs 1 ![h] ![1, l'] ψ_g =
      ![![oneJumpA h l' ψ_g, oneJumpB h l' ψ_g], ![oneJumpC, oneJumpD h l' ψ_g]] := by
  ext k m; fin_cases k <;> fin_cases m
  · simpa [multiJumpCoeffs_def, multiJumpTopAmplitude_one hh hl' ψ_g] using
      (oneJumpA_eq_oneJumpLambda00_mul_oneJumpD hl'.ne' h ψ_g).symm
  · simpa [multiJumpCoeffs_def, multiJumpTopAmplitude_one hh hl' ψ_g] using
      (oneJumpB_eq_oneJumpLambda01_mul_oneJumpD hl'.ne' h ψ_g).symm
  · change multiJumpCoeffs 1 ![h] ![1, l'] ψ_g (Fin.last 1) 0 = oneJumpC
    rw [multiJumpCoeffs_last_zero, oneJumpC_eq_zero]
  · change multiJumpCoeffs 1 ![h] ![1, l'] ψ_g (Fin.last 1) 1 = oneJumpD h l' ψ_g
    rw [multiJumpCoeffs_last_one, multiJumpTopAmplitude_one hh hl' ψ_g]
/-- Counterexample at $(n, a, l, \psi_g) = (1, (1), (1, 2), 1)$ ($a_0 > 0$, $l_0, l_1 > 0$,
$l_0 \ne l_1$, $\psi_g \ne 0$) refuting the positive-exponent uppermost-interface relations. -/
theorem multiJumpCoeffs_last_interface_ne_pos_exp_counterexample :
    let A := multiJumpCoeffs 1 ![1] ![1, 2] 1
    alphaCoeff 1 1 * A 0 0 + alphaHatCoeff 1 1 * A 0 1 ≠ betaCoeff 1 2 * A 1 1 ∧
      (1 : ℂ) * alphaCoeff 1 1 * A 0 0 - (1 : ℂ) * alphaHatCoeff 1 1 * A 0 1 ≠
        -(2 : ℂ) * betaCoeff 1 2 * A 1 1 := by
  intro A
  have hbeta_ne : betaHatCoeff 1 2 ≠ betaCoeff 1 2 := fun heq ↦ by
    have hn := congrArg (‖·‖) heq; rw [norm_betaHatCoeff, norm_betaCoeff] at hn
    exact (Real.exp_lt_exp.mpr (by norm_num : -(1 / 2 : ℝ) < 1 / 2)).ne hn
  have ha_pos : ∀ j : Fin 1, 0 < (![1] : Fin 1 → ℝ) j := fun j ↦ by fin_cases j; norm_num
  have hl_pos : ∀ k : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> norm_num
  have hlam := multiJumpLambda00_add_multiJumpLambda01_ne_zero 1 ha_pos
    (Subsingleton.strictMono _) hl_pos
  obtain ⟨_, _, hcont, hflux⟩ := (multiJumpSystemMatrix_mulVec_eq_scalar_iff 1 ![1] ![1, 2] A 1).mp
    ((multiJumpSystemMatrix_mulVec_eq_iff_eq_multiJumpCoeffs 1 ![1]
      (fun j ↦ (hl_pos j.castSucc).ne') hlam A 1).mpr rfl)
  have hc0 := hcont 0; have hf0 := hflux 0; have hnlt : ¬ (0 : Fin 1).1 + 1 < 1 := by simp
  simp only [Fin.isValue, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hnlt, ↓reduceIte] at hc0 hf0
  have hA11_ne : A 1 1 ≠ 0 := by
    change multiJumpCoeffs 1 ![1] ![1, 2] 1 (Fin.last 1) 1 ≠ 0
    rw [multiJumpCoeffs_last_one, multiJumpTopAmplitude_def]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) hlam
  exact ⟨fun heq ↦ hbeta_ne (mul_right_cancel₀ hA11_ne (hc0 ▸ heq)),
    fun heq ↦ hbeta_ne (mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0)
      (mul_right_cancel₀ hA11_ne (hf0 ▸ heq)))⟩

/-! ### Full analytic weak-BVP existence and uniqueness -/

/-- Exact complex Ekman wind velocity profile $\psi(z)$ for step viscosity `multiJumpViscosity`. -/
noncomputable def multiJumpPsi (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) (ψ_g : ℂ)
    (z : ℝ) : ℂ := multiJumpPiecewiseAnsatz n a l (multiJumpCoeffs n a l ψ_g) ψ_g z
theorem multiJumpPsi_def (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) (ψ_g : ℂ) (z : ℝ) :
    multiJumpPsi n a l ψ_g z =
      multiJumpPiecewiseAnsatz n a l (multiJumpCoeffs n a l ψ_g) ψ_g z := by rfl
/-- Agreement at $n = 1$ between `multiJumpPsi 1 ![h] ![1, l'] ψ_g` and `oneJumpPsi h l' ψ_g`. -/
theorem multiJumpPsi_one_eq_oneJumpPsi {h l' : ℝ} (hh : 0 < h) (hl' : 0 < l') (ψ_g : ℂ) (z : ℝ) :
    multiJumpPsi 1 ![h] ![1, l'] ψ_g z = oneJumpPsi h l' ψ_g z := by
  rw [multiJumpPsi_def, multiJumpCoeffs_one hh hl' ψ_g, multiJumpPiecewiseAnsatz_one,
    oneJumpPsi_def]

private lemma ekmanMode_neg_eq_exp (l a : ℝ) :
    ekmanMode l (-a) = Complex.exp (-(((1 + Complex.I) * (a : ℂ)) / (l : ℂ))) := by
  rw [ekmanMode_def, Complex.ofReal_neg]; congr 1; ring
private lemma ansatz_eq_iff_jump_row_zero (a l₁ l₂ : ℝ) (u v : Fin 2 → ℂ) (ψ_g : ℂ) :
    ekmanLayerAnsatz l₁ (u 0) (u 1) ψ_g a = ekmanLayerAnsatz l₂ (v 0) (v 1) ψ_g a ↔
      (leftJumpMatrix a l₁ *ᵥ u) 0 = (rightJumpMatrix a l₂ *ᵥ v) 0 := by
  rw [ekmanLayerAnsatz_def, ekmanLayerAnsatz_def, add_left_inj, ekmanMode_neg_eq_exp,
    ekmanMode_neg_eq_exp, ekmanMode_def, ekmanMode_def, ← alphaCoeff_def, ← alphaHatCoeff_def,
    ← betaCoeff_def, ← betaHatCoeff_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two, leftJumpMatrix_apply_zero_zero,
    leftJumpMatrix_apply_zero_one, rightJumpMatrix_apply_zero_zero, rightJumpMatrix_apply_zero_one]
  constructor <;> (intro h; linear_combination h)
private lemma flux_eq_iff_jump_row_one {l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0) (a : ℝ)
    (u v : Fin 2 → ℂ) (ψ_g : ℂ) :
    (l₁ : ℂ) ^ 2 * deriv (ekmanLayerAnsatz l₁ (u 0) (u 1) ψ_g) a -
        (l₂ : ℂ) ^ 2 * deriv (ekmanLayerAnsatz l₂ (v 0) (v 1) ψ_g) a = 0 ↔
      (leftJumpMatrix a l₁ *ᵥ u) 1 = (rightJumpMatrix a l₂ *ᵥ v) 1 := by
  have h1I : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; norm_num at hre
  rw [sq_mul_deriv_ekmanLayerAnsatz hl₁, sq_mul_deriv_ekmanLayerAnsatz hl₂, ekmanMode_neg_eq_exp,
    ekmanMode_neg_eq_exp, ekmanMode_def, ekmanMode_def, ← alphaCoeff_def, ← alphaHatCoeff_def,
    ← betaCoeff_def, ← betaHatCoeff_def, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two, leftJumpMatrix_apply_one_zero, leftJumpMatrix_apply_one_one,
    rightJumpMatrix_apply_one_zero, rightJumpMatrix_apply_one_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by linear_combination (1 + Complex.I) * h⟩
  have hfac : (1 + Complex.I) * (((l₁ : ℂ) * alphaCoeff a l₁ * u 0 +
      -(l₁ : ℂ) * alphaHatCoeff a l₁ * u 1) -
      ((l₂ : ℂ) * betaCoeff a l₂ * v 0 + -(l₂ : ℂ) * betaHatCoeff a l₂ * v 1)) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h1I)
private lemma eq_ansatz_at_closure_point {s : Set ℝ} {ψ f : ℝ → ℂ} {x₀ : ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hf_cont : Continuous f) (hs_sub : s ⊆ Set.Ici 0)
    (hx₀_nonneg : 0 ≤ x₀) (hx₀_cl : x₀ ∈ closure s) (heq : ∀ z ∈ s, ψ z = f z) : ψ x₀ = f x₀ := by
  have hne : (nhdsWithin x₀ s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx₀_cl
  exact tendsto_nhds_unique ((hψ_cont x₀ hx₀_nonneg).mono hs_sub)
    (hf_cont.continuousAt.continuousWithinAt.congr'
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ (heq z hz).symm))
private lemma continuous_multiJumpPiecewiseAnsatz_of_match :
    ∀ (n : ℕ) {a : Fin n → ℝ}, StrictMono a →
      ∀ (l : Fin (n + 1) → ℝ) (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ),
        (∀ j : Fin n,
          ekmanLayerAnsatz (l j.castSucc) (A j.castSucc 0) (A j.castSucc 1) ψ_g (a j) =
            ekmanLayerAnsatz (l j.succ) (A j.succ 0) (A j.succ 1) ψ_g (a j)) →
        Continuous (multiJumpPiecewiseAnsatz n a l A ψ_g)
  | 0, _, _, l, A, ψ_g, _ => continuous_ekmanLayerAnsatz (l 0) (A 0 0) (A 0 1) ψ_g
  | m + 1, a, ha_mono, l, A, ψ_g, hmatch => by
      let ψ_tail := multiJumpPiecewiseAnsatz m (fun j ↦ a j.succ) (fun k ↦ l k.succ)
        (fun k ↦ A k.succ) ψ_g
      have hcont_tail := continuous_multiJumpPiecewiseAnsatz_of_match m
        (ha_mono.comp Fin.strictMono_succ) (fun k ↦ l k.succ) (fun k ↦ A k.succ) ψ_g
        (fun j ↦ by simpa [Fin.castSucc_succ] using hmatch j.succ)
      have hfun : multiJumpPiecewiseAnsatz (m + 1) a l A ψ_g = fun z ↦
          if a 0 ≤ z then ψ_tail z else ekmanLayerAnsatz (l 0) (A 0 0) (A 0 1) ψ_g z := by
        ext z; rcases lt_or_ge z (a 0) with hlt | hge
        · rw [multiJumpPiecewiseAnsatz_succ_of_lt hlt]; simp [not_le_of_gt hlt]
        · rw [multiJumpPiecewiseAnsatz_succ_of_ge hge]; simp [hge, ψ_tail]
      have hval_a0 : multiJumpPiecewiseAnsatz (m + 1) a l A ψ_g (a 0) =
          ekmanLayerAnsatz (l 1) (A 1 0) (A 1 1) ψ_g (a 0) :=
        multiJumpPiecewiseAnsatz_eq_of_bounds (m + 1) ha_mono l A ψ_g (0 : Fin (m + 1)).succ (a 0)
          (fun j hj ↦ (Fin.succ_inj.mp hj) ▸ le_rfl) (fun i hi ↦ ha_mono (Fin.lt_def.mpr (by
            have hi1 : i.1 = 1 := by
              simpa [Fin.val_castSucc, Fin.val_succ, Fin.val_zero] using congrArg Fin.val hi
            rw [Fin.val_zero, hi1]; exact zero_lt_one)))
      have h0 := hmatch 0; simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0; rw [hfun]
      refine Continuous.if_le hcont_tail (continuous_ekmanLayerAnsatz (l 0) (A 0 0) (A 0 1) ψ_g)
        continuous_const continuous_id fun z hz ↦ ?_
      rw [← hz, show ψ_tail (a 0) = multiJumpPiecewiseAnsatz (m + 1) a l A ψ_g (a 0) from
        (multiJumpPiecewiseAnsatz_succ_of_ge (a := a) le_rfl).symm, hval_a0, h0]

section AnalyticBVP
variable {n : ℕ} {a : Fin n → ℝ} {l : Fin (n + 1) → ℝ}
private lemma openLayer_subset_Ici_and_closure (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) (k : Fin (n + 1)) : multiJumpOpenLayer n a k ⊆ Set.Ici 0 ∧
      multiJumpLayer n a k ⊆ closure (multiJumpOpenLayer n a k) := by
  have hlb (i : Fin (n + 1)) : 0 ≤ multiJumpLowerBound n a i :=
    Fin.cases le_rfl (fun j ↦ (multiJumpLowerBound_succ n a j).symm ▸ (ha_pos j).le) i
  refine ⟨Fin.lastCases (by rw [multiJumpOpenLayer_last]; exact fun _ h ↦ (hlb _).trans h.le)
    (fun j ↦ by rw [multiJumpOpenLayer_castSucc]; exact fun _ h ↦ (hlb _).trans h.1.le) k,
    Fin.lastCases (by rw [multiJumpLayer_last, multiJumpOpenLayer_last, closure_Ioi])
      (fun j ↦ ?_) k⟩
  rw [multiJumpLayer_castSucc, multiJumpOpenLayer_castSucc]
  have hlt : multiJumpLowerBound n a j.castSucc < a j := by
    rw [← multiJumpLowerBound_succ n a j]
    exact strictMono_multiJumpLowerBound ha_pos ha_mono j.castSucc_lt_succ
  rw [closure_Ioo hlt.ne]; exact Set.Ico_subset_Icc_self
private lemma continuousOn_multiJumpPiecewiseAnsatz_iff (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) (l : Fin (n + 1) → ℝ) (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) :
    ContinuousOn (multiJumpPiecewiseAnsatz n a l A ψ_g) (Set.Ici 0) ↔ ∀ j : Fin n,
      ekmanLayerAnsatz (l j.castSucc) (A j.castSucc 0) (A j.castSucc 1) ψ_g (a j) =
        ekmanLayerAnsatz (l j.succ) (A j.succ 0) (A j.succ 1) ψ_g (a j) := by
  refine ⟨fun hcont j ↦ ?_, fun hmatch ↦
    (continuous_multiJumpPiecewiseAnsatz_of_match n ha_mono l A ψ_g hmatch).continuousOn⟩
  have hlt : multiJumpLowerBound n a j.castSucc < a j := by
    rw [← multiJumpLowerBound_succ n a j]
    exact strictMono_multiJumpLowerBound ha_pos ha_mono j.castSucc_lt_succ
  have hlow := eq_ansatz_at_closure_point (s := multiJumpOpenLayer n a j.castSucc) hcont
    (continuous_ekmanLayerAnsatz _ _ _ _)
    (openLayer_subset_Ici_and_closure ha_pos ha_mono j.castSucc).1 (ha_pos j).le
    (by rw [multiJumpOpenLayer_castSucc, closure_Ioo hlt.ne]; exact Set.right_mem_Icc.mpr hlt.le)
    (fun z hz ↦ multiJumpPiecewiseAnsatz_of_mem_multiJumpLayer ha_mono l A ψ_g
      (multiJumpOpenLayer_subset_multiJumpLayer n a j.castSucc hz))
  exact hlow.symm.trans (multiJumpPiecewiseAnsatz_eq_of_bounds n ha_mono l A ψ_g j.succ (a j)
    (fun i hi ↦ (Fin.succ_inj.mp hi) ▸ le_rfl) (fun i hi ↦ ha_mono (Fin.lt_def.mpr (by
      have := congrArg Fin.val hi; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega))))
private lemma weakPairing_multiJumpPiecewiseAnsatz (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) (hl_pos : ∀ k : Fin (n + 1), 0 < l k)
    (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) {φ : ℝ → ℂ} (hφ : IsEkmanTestFunction φ) :
    let ψ := multiJumpPiecewiseAnsatz n a l A ψ_g
    let f (k : Fin (n + 1)) := ekmanLayerAnsatz (l k) (A k 0) (A k 1) ψ_g
    let g (z : ℝ) := (multiJumpViscosity n a l z : ℂ) * deriv ψ z * deriv φ z +
      2 * Complex.I * (ψ z - ψ_g) * φ z
    MeasureTheory.IntegrableOn g (Set.Ioi 0) ∧ (∫ z in Set.Ioi 0, g z) =
      ∑ j : Fin n, ((l j.castSucc : ℂ) ^ 2 * deriv (f j.castSucc) (a j) -
        (l j.succ : ℂ) ^ 2 * deriv (f j.succ) (a j)) * φ (a j) := by
  intro ψ f g
  let gl (k : Fin (n + 1)) (z : ℝ) : ℂ :=
    ((l k : ℂ) ^ 2) * deriv (f k) z * deriv φ z + 2 * Complex.I * (f k z - ψ_g) * φ z
  obtain ⟨R₀, hR₀_pos, hvanish, hcutoff⟩ := hφ.exists_cutoff
  let R : ℝ := max R₀ (multiJumpLowerBound n a (Fin.last n) + 1)
  have hR₀ : R₀ ≤ R := le_max_left _ _
  have hbR : multiJumpLowerBound n a (Fin.last n) < R :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let pts (i : ℕ) : ℝ := if h : i < n + 1 then multiJumpLowerBound n a ⟨i, h⟩ else R
  have hpts_k (k : Fin (n + 1)) : pts k.1 = multiJumpLowerBound n a k := by
    dsimp only [pts]; simp only [k.2, ↓reduceDIte, Fin.eta]
  have hpts_n : pts (n + 1) = R := by simp [pts]
  have hpts0 : pts 0 = 0 := by simpa using hpts_k 0
  have hpts_step (k : Fin (n + 1)) :
      pts k.1 ≤ pts (k.1 + 1) ∧ Set.Ioo (pts k.1) (pts (k.1 + 1)) ⊆ multiJumpOpenLayer n a k :=
    Fin.lastCases (by
      rw [multiJumpOpenLayer_last, hpts_k, show (Fin.last n).1 + 1 = n + 1 from rfl, hpts_n]
      exact ⟨hbR.le, fun _ hz ↦ hz.1⟩) (fun j ↦ by
      have hj1 : pts (j.castSucc.1 + 1) = a j := by
        rw [show j.castSucc.1 + 1 = j.succ.1 from rfl, hpts_k, multiJumpLowerBound_succ]
      rw [hpts_k, hj1, multiJumpOpenLayer_castSucc]; refine ⟨?_, Set.Subset.rfl⟩
      rw [← multiJumpLowerBound_succ n a j]
      exact (strictMono_multiJumpLowerBound ha_pos ha_mono j.castSucc_lt_succ).le) k
  obtain ⟨hφ_diff, hφ'_cont⟩ := contDiff_one_iff_deriv.mp hφ.contDiff
  have hgl_cont (k : Fin (n + 1)) : Continuous (gl k) :=
    ((continuous_const.mul (Differentiable.continuous fun z ↦
      (hasDerivAt_deriv_ekmanLayerAnsatz (l k) (A k 0) (A k 1) ψ_g z).differentiableAt)).mul
      hφ'_cont).add ((continuous_const.mul
        ((continuous_ekmanLayerAnsatz _ _ _ _).sub continuous_const)).mul hφ_diff.continuous)
  have hae_step (k : Fin (n + 1)) : ∀ᵐ z : ℝ ∂MeasureTheory.volume,
      z ∈ Set.Ioc (pts k.1) (pts (k.1 + 1)) → g z = gl k z := by
    have hne : ∀ᵐ z : ℝ ∂MeasureTheory.volume, z ≠ pts (k.1 + 1) := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne] with z hne hz
    have hopen := (hpts_step k).2 ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩
    have hnhds : ψ =ᶠ[nhds z] f k :=
      Filter.eventuallyEq_of_mem ((isOpen_multiJumpOpenLayer n a k).mem_nhds hopen) fun w hw ↦
        multiJumpPiecewiseAnsatz_of_mem_multiJumpLayer ha_mono l A ψ_g
          (multiJumpOpenLayer_subset_multiJumpLayer n a k hw)
    dsimp [g, gl]; rw [hnhds.deriv_eq, hnhds.eq_of_nhds,
      multiJumpViscosity_of_mem_openLayer ha_pos ha_mono l hopen, Complex.ofReal_pow]
  have hivl (i : ℕ) (hi : i < n + 1) :
      IntervalIntegrable g MeasureTheory.volume (pts i) (pts (i + 1)) := by
    let k : Fin (n + 1) := ⟨i, hi⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hpts_step k).1]
    refine (hgl_cont k).integrableOn_Ioc.congr_fun_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_)
    filter_upwards [hae_step k] with z hz hmem using (hz hmem).symm
  have hint_Ioc : MeasureTheory.IntegrableOn g (Set.Ioc 0 R) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (hR₀_pos.le.trans hR₀), ← hpts0, ← hpts_n]
    exact IntervalIntegrable.trans_iterate hivl
  obtain ⟨hint_iff, hint_val⟩ := hcutoff hR₀
    (fun z ↦ (multiJumpViscosity n a l z : ℂ) * deriv ψ z) (fun z ↦ 2 * Complex.I * (ψ z - ψ_g))
  refine ⟨hint_iff.mpr hint_Ioc, ?_⟩; rw [hint_val]; change (∫ z in (0 : ℝ)..R, g z) = _
  rw [← hpts0, ← hpts_n, ← intervalIntegral.sum_integral_adjacent_intervals hivl,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ ∫ x in pts i..pts (i + 1), g x) (n + 1)]
  have hstep_ibp (k : Fin (n + 1)) : (∫ z in pts k.1..pts (k.1 + 1), g z) =
      ((l k : ℂ) ^ 2) * deriv (f k) (pts (k.1 + 1)) * φ (pts (k.1 + 1)) -
        ((l k : ℂ) ^ 2) * deriv (f k) (pts k.1) * φ (pts k.1) := by
    have hcongr : (∫ z in pts k.1..pts (k.1 + 1), g z) = ∫ z in pts k.1..pts (k.1 + 1), gl k z := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_step k] with z hz hmem
      rw [Set.uIoc_of_le (hpts_step k).1] at hmem; exact hz hmem
    rw [hcongr, intervalIntegral_ekmanLayerAnsatz_ibp (hl_pos k).ne' (A k 0) (A k 1) ψ_g
      hφ.contDiff (hpts_step k).1]; ring
  simp_rw [hstep_ibp, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc, Fin.val_last, hpts_n, (hvanish R hR₀).1, mul_zero, add_zero,
    Fin.sum_univ_succ, Fin.val_zero, hpts0, hφ.eval_zero, mul_zero, zero_add,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show pts (j.castSucc.1 + 1) = a j by
    rw [show j.castSucc.1 + 1 = j.succ.1 from rfl, hpts_k, multiJumpLowerBound_succ],
    show pts j.succ.1 = a j by rw [hpts_k, multiJumpLowerBound_succ]]; ring

/-- Weak BVP characterization of `multiJumpPiecewiseAnsatz` under positive parameters. -/
theorem isWeakEkmanSolution_multiJumpPiecewiseAnsatz_iff (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) (hl_pos : ∀ k : Fin (n + 1), 0 < l k)
    (A : Fin (n + 1) → Fin 2 → ℂ) (ψ_g : ℂ) :
    HasEkmanBoundaryConditions ψ_g (multiJumpPiecewiseAnsatz n a l A ψ_g) ∧
      IsWeakEkmanSolution (multiJumpViscosity n a l) ψ_g
        (multiJumpPiecewiseAnsatz n a l A ψ_g) ↔ A = multiJumpCoeffs n a l ψ_g := by
  have hlam := multiJumpLambda00_add_multiJumpLambda01_ne_zero n ha_pos ha_mono hl_pos
  rw [← multiJumpSystemMatrix_mulVec_eq_iff_eq_multiJumpCoeffs n a
    (fun j ↦ (hl_pos j.castSucc).ne') hlam A ψ_g,
    multiJumpSystemMatrix_mulVec_eq_iff, hasEkmanBoundaryConditions_iff, isWeakEkmanSolution_iff]
  have h0_iff : multiJumpPiecewiseAnsatz n a l A ψ_g 0 = 0 ↔ A 0 0 + A 0 1 + ψ_g = 0 := by
    cases n with
    | zero => rw [multiJumpPiecewiseAnsatz_zero, ekmanLayerAnsatz_zero]
    | succ m => rw [multiJumpPiecewiseAnsatz_succ_of_lt (ha_pos 0), ekmanLayerAnsatz_zero]
  have htend_iff :
      Filter.Tendsto (multiJumpPiecewiseAnsatz n a l A ψ_g) Filter.atTop (nhds ψ_g) ↔
        A (Fin.last n) 0 = 0 := by
    have hev : multiJumpPiecewiseAnsatz n a l A ψ_g =ᶠ[Filter.atTop]
        ekmanLayerAnsatz (l (Fin.last n)) (A (Fin.last n) 0) (A (Fin.last n) 1) ψ_g := by
      filter_upwards [Filter.eventually_ge_atTop (multiJumpLowerBound n a (Fin.last n))] with z hz
      exact multiJumpPiecewiseAnsatz_of_mem_multiJumpLayer ha_mono l A ψ_g
        (by rwa [multiJumpLayer_last])
    rw [Filter.tendsto_congr' hev, tendsto_ekmanLayerAnsatz_atTop_iff (hl_pos _) _ _ ψ_g]
  constructor
  · rintro ⟨⟨h0, htend⟩, ⟨hcont, hweak⟩⟩
    have hmatch := (continuousOn_multiJumpPiecewiseAnsatz_iff ha_pos ha_mono l A ψ_g).mp hcont
    refine ⟨h0_iff.mp h0, htend_iff.mp htend, fun j ↦ funext fun r ↦ ?_⟩; fin_cases r
    · exact (ansatz_eq_iff_jump_row_zero (a j) (l j.castSucc) (l j.succ)
        (A j.castSucc) (A j.succ) ψ_g).mp (hmatch j)
    · classical
      let D : Finset ℝ := insert (a j / 2) ((Finset.univ.erase j).image fun i ↦ |a i - a j|)
      let δ : ℝ := D.min' (Finset.insert_nonempty _ _)
      have hδ : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | hmem
        · exact half_pos (ha_pos j)
        · obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hmem
          exact abs_sub_pos.mpr (ha_mono.injective.ne (Finset.ne_of_mem_erase hiS))
      have hφ_test : IsEkmanTestFunction (quarticBump (a j) δ) :=
        isEkmanTestFunction_quarticBump hδ (lt_of_le_of_lt
          (D.min'_le _ (Finset.mem_insert_self _ _)) (half_lt_self (ha_pos j)))
      have hint0 := (hweak (quarticBump (a j) δ) hφ_test).2
      rw [(weakPairing_multiJumpPiecewiseAnsatz ha_pos ha_mono hl_pos A ψ_g hφ_test).2,
        Finset.sum_eq_single j (fun i _ hij ↦ by
          rw [quarticBump_of_abs_sub_ge hδ (D.min'_le _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)))),
            mul_zero]) (fun hj ↦ (hj (Finset.mem_univ j)).elim),
        quarticBump_self hδ, mul_one] at hint0
      exact (flux_eq_iff_jump_row_one (hl_pos j.castSucc).ne' (hl_pos j.succ).ne' (a j)
        (A j.castSucc) (A j.succ) ψ_g).mp hint0
  · rintro ⟨h0, hlast, hjump⟩
    refine ⟨⟨h0_iff.mpr h0, htend_iff.mpr hlast⟩, ⟨?_, fun φ hφ ↦ ?_⟩⟩
    · rw [continuousOn_multiJumpPiecewiseAnsatz_iff ha_pos ha_mono l A ψ_g]
      exact fun j ↦ (ansatz_eq_iff_jump_row_zero (a j) (l j.castSucc) (l j.succ)
        (A j.castSucc) (A j.succ) ψ_g).mpr (congr_fun (hjump j) 0)
    · obtain ⟨hint_on, hint_val⟩ :=
        weakPairing_multiJumpPiecewiseAnsatz ha_pos ha_mono hl_pos A ψ_g hφ
      exact ⟨hint_on, hint_val.trans (Finset.sum_eq_zero fun j _ ↦ by
        rw [(flux_eq_iff_jump_row_one (hl_pos j.castSucc).ne' (hl_pos j.succ).ne' (a j)
          (A j.castSucc) (A j.succ) ψ_g).mpr (congr_fun (hjump j) 1), zero_mul])⟩
/-- Ekman boundary conditions $\psi(0) = 0$ and $\lim_{z \to \infty} \psi(z) = \psi_g$. -/
theorem hasEkmanBoundaryConditions_multiJumpPsi (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) (hl_pos : ∀ k : Fin (n + 1), 0 < l k) (ψ_g : ℂ) :
    HasEkmanBoundaryConditions ψ_g (multiJumpPsi n a l ψ_g) := by
  rw [funext (multiJumpPsi_def n a l ψ_g)]
  exact ((isWeakEkmanSolution_multiJumpPiecewiseAnsatz_iff ha_pos ha_mono hl_pos _ ψ_g).mpr rfl).1
/-- Weak Ekman solvability of `multiJumpPsi n a l ψ_g` for step viscosity `multiJumpViscosity`. -/
theorem isWeakEkmanSolution_multiJumpPsi (ha_pos : ∀ j : Fin n, 0 < a j)
    (ha_mono : StrictMono a) (hl_pos : ∀ k : Fin (n + 1), 0 < l k) (ψ_g : ℂ) :
    IsWeakEkmanSolution (multiJumpViscosity n a l) ψ_g (multiJumpPsi n a l ψ_g) := by
  rw [funext (multiJumpPsi_def n a l ψ_g)]
  exact ((isWeakEkmanSolution_multiJumpPiecewiseAnsatz_iff ha_pos ha_mono hl_pos _ ψ_g).mpr rfl).2
/-- Global continuity of `multiJumpPsi n a l ψ_g` on $\mathbb{R}$. -/
theorem continuous_multiJumpPsi (ha_pos : ∀ j : Fin n, 0 < a j) (ha_mono : StrictMono a)
    (hl_pos : ∀ k : Fin (n + 1), 0 < l k) (ψ_g : ℂ) : Continuous (multiJumpPsi n a l ψ_g) := by
  have hcont_on := (isWeakEkmanSolution_multiJumpPsi ha_pos ha_mono hl_pos ψ_g).continuousOn
  rw [funext (multiJumpPsi_def n a l ψ_g)] at hcont_on ⊢
  exact continuous_multiJumpPiecewiseAnsatz_of_match n ha_mono l _ ψ_g
    ((continuousOn_multiJumpPiecewiseAnsatz_iff ha_pos ha_mono l _ ψ_g).mp hcont_on)
/-- Global uniqueness on $[0, \infty)$ for the $N$-layer Ekman weak boundary-value problem. -/
theorem eq_multiJumpPsi_of_isWeakEkmanSolution {ψ_g : ℂ} {ψ : ℝ → ℂ}
    (ha_pos : ∀ j : Fin n, 0 < a j) (ha_mono : StrictMono a) (hl_pos : ∀ k : Fin (n + 1), 0 < l k)
    (hbc : HasEkmanBoundaryConditions ψ_g ψ)
    (hweak : IsWeakEkmanSolution (multiJumpViscosity n a l) ψ_g ψ)
    (hlayers : ∀ k : Fin (n + 1),
      IsConstantLayerSolutionOn (l k) ψ_g ψ (multiJumpOpenLayer n a k)) :
    ∀ z ≥ 0, ψ z = multiJumpPsi n a l ψ_g z := by
  have hex (k : Fin (n + 1)) := (isConstantLayerSolutionOn_iff_existsUnique_ansatz (hl_pos k) ψ_g
    (isOpen_multiJumpOpenLayer n a k) (convex_multiJumpOpenLayer n a k)
    (multiJumpOpenLayer_nonempty ha_pos ha_mono k)).mp (hlayers k)
  let p (k : Fin (n + 1)) : ℂ × ℂ := (hex k).choose
  let A : Fin (n + 1) → Fin 2 → ℂ := fun k ↦ ![(p k).1, (p k).2]
  let ψ_ans := multiJumpPiecewiseAnsatz n a l A ψ_g
  have heq_Ici : ∀ z ∈ Set.Ici 0, ψ z = ψ_ans z := fun z hz ↦ by
    have hz_u : z ∈ ⋃ k : Fin (n + 1), multiJumpLayer n a k := by rwa [iUnion_multiJumpLayer ha_pos]
    obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hz_u
    obtain ⟨hsub, hcl⟩ := openLayer_subset_Ici_and_closure ha_pos ha_mono k
    exact (eq_ansatz_at_closure_point (s := multiJumpOpenLayer n a k) hweak.continuousOn
      (continuous_ekmanLayerAnsatz _ _ _ _) hsub hz (hcl hzk)
      (fun w hw ↦ by simpa [A, p] using (hex k).choose_spec.1 w hw)).trans
      (multiJumpPiecewiseAnsatz_of_mem_multiJumpLayer ha_mono l A ψ_g hzk).symm
  have hbc_ans : HasEkmanBoundaryConditions ψ_g ψ_ans := hasEkmanBoundaryConditions_iff.mpr
    ⟨(heq_Ici 0 (Set.mem_Ici.mpr le_rfl)).symm.trans hbc.eval_zero,
      hbc.tendsto_atTop.congr' (Filter.eventuallyEq_of_mem (Filter.eventually_ge_atTop 0) heq_Ici)⟩
  have hweak_ans : IsWeakEkmanSolution (multiJumpViscosity n a l) ψ_g ψ_ans :=
    isWeakEkmanSolution_iff.mpr ⟨hweak.continuousOn.congr fun z hz ↦ (heq_Ici z hz).symm,
      fun φ hφ ↦ by
        have hfun_eq : Set.EqOn
            (fun z ↦ (multiJumpViscosity n a l z : ℂ) * deriv ψ z * deriv φ z +
              2 * Complex.I * (ψ z - ψ_g) * φ z)
            (fun z ↦ (multiJumpViscosity n a l z : ℂ) * deriv ψ_ans z * deriv φ z +
              2 * Complex.I * (ψ_ans z - ψ_g) * φ z) (Set.Ioi 0) := fun z hz ↦ by
          have hnhds : ψ =ᶠ[nhds z] ψ_ans :=
            Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hz) fun w hw ↦ heq_Ici w hw.le
          dsimp; rw [hnhds.deriv_eq, heq_Ici z hz.le]
        exact ⟨(hweak.integrableOn hφ).congr_fun hfun_eq measurableSet_Ioi,
          (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfun_eq).symm.trans
            (hweak.integral_eq_zero hφ)⟩⟩
  have hA_eq := (isWeakEkmanSolution_multiJumpPiecewiseAnsatz_iff ha_pos ha_mono hl_pos A
    ψ_g).mp ⟨hbc_ans, hweak_ans⟩
  exact fun z hz ↦ (heq_Ici z hz).trans (by dsimp [ψ_ans]; rw [hA_eq, ← multiJumpPsi_def])
end AnalyticBVP

end EkmanSpiral

end
