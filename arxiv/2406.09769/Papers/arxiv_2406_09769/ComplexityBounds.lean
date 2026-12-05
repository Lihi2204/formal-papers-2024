module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Linjian Ma, Matthew Fishman, Miles Stoudenmire, Edgar Solomonik,
   "Approximate Contraction of Arbitrary Tensor Networks with a Flexible and Efficient Density
   Matrix Algorithm", arXiv:2406.09769 (v1), https://arxiv.org/abs/2406.09769, DOI
   10.22331/q-2024-12-27-1580, Quantum 8, 1580 (2024). Original paper copyright (c) 2024 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2406_09769.Defs

/-!
# Asymptotic Computational Cost Bounds and Case-1 Repairs (`arXiv:2406.09769v1`)

Asymptotic algorithmic complexity analyses and Case-1 repairs for `arXiv:2406.09769v1`:

1. **Asymptotic notation (`IsBigO`, `IsTheta`, `IsOmega`, `IsLittleO`)**: standard eventual
   asymptotic bounds on sequences `ℕ → ℝ` with algebraic closure properties.
2. **MPO-MPS algorithm comparison (`tab:compare`, `2d.tex:150-177, 252-253`) & Case-1 repairs**:
   asymptotic costs `zipUpCost`, `canonFullEnvCost`, and `dmMpoMpsCost` in Regime 1
   (`s ≪ a = Θ(r)`), counterexamples showing `s = Θ(a) ≪ r` alone fails in Row 1 Col 4
   (`zipUpCost`, `Θ(k^14)` vs `k^13`) and Row 3 Col 4 (`dmMpoMpsCost`, `Θ(k^16)` vs `k^15`)
   when `s = a = k^2, r = k^3`, Row 2 Col 4 (`canonFullEnvCost = Θ(N s^4 r^3)`), and the sharp
   repairs under `s = Θ(a)` and `s^2 = O(r)`.
3. **MPS adjacent-site swap cost (`background_swap.tex:20-23`)**: contraction cost `Θ(a b c x y)`,
   truncated rank bound `≤ min(min(a y, b x), min(c x y, γ))`, and low-rank approximation bound.
4. **Recursive tree form vs density matrix cost (`lem:same_cost`, `dm_appendix.tex:10-40`)**:
   single-step equivalence `Θ(∑_{u ∈ N(v)} s(E_T(v)) s(E_T(u, v)))` across binary-tree degrees
   `|N(v) \ {z}| ∈ {0, 1, 2}` and full recursive subtree cost equivalence `same_cost_tree`.
5. **Single-step density-matrix vs QR-SVD cost (`lem:step_dm`, `dm_appendix.tex:43-55`) & `alg:dm`
   line 102 Case-1 repair**: `Θ(a_v b_v^2)` analysis, counterexample to `w(A_v) = O(w(B_v))`
   (`b_v = k`, `a_v = k^2` triggers direct branch with cost `Θ(k^5)` vs `k^4`), and sharp repair
   branching on mode size `a_v ≤ b_v` (equivalently `w(A_v) ≤ w(B_v)`).
6. **Tree truncation cost equivalence & upper bound (`lem:same_cost_tree_approximation`,
   `thm:upper_bound`, `dm_appendix.tex:73-102`, `densitymatrix.tex:202-218`)**: derived recursive
   environment costs (`treeDmEnvCost`, `treeCanonEnvCost`), 3-step per-vertex equivalence
   `Θ(a_v b_v^2)`, candidate contraction path optimization (`DmContractionPath`,
   `DmStepContractionPaths`, `optStepDmCost`), `dm_upper_bound`, and a concrete witness.

## Main declarations

* `Papers.arxiv_2406_09769.IsBigO`, `Papers.arxiv_2406_09769.IsTheta`,
  `Papers.arxiv_2406_09769.IsOmega`, `Papers.arxiv_2406_09769.IsLittleO`.
* `Papers.arxiv_2406_09769.zipUpCost`, `Papers.arxiv_2406_09769.canonFullEnvCost`,
  `Papers.arxiv_2406_09769.dmMpoMpsCost`,
  `Papers.arxiv_2406_09769.tab_compare_row1_col4_counterexample`,
  `Papers.arxiv_2406_09769.zipUpCost_regime2_repair`,
  `Papers.arxiv_2406_09769.canonFullEnvCost_regime2`,
  `Papers.arxiv_2406_09769.tab_compare_row3_col4_counterexample`,
  `Papers.arxiv_2406_09769.dmMpoMpsCost_regime2_repair`.
* `Papers.arxiv_2406_09769.swapContractCost`, `Papers.arxiv_2406_09769.swapTruncRank`,
  `Papers.arxiv_2406_09769.swapApproxCost_isBigO`.
* `Papers.arxiv_2406_09769.canonFormStepCost`, `Papers.arxiv_2406_09769.densityMatrixStepCost`,
  `Papers.arxiv_2406_09769.childEdgeSizes`, `Papers.arxiv_2406_09769.canonFormTreeCost`,
  `Papers.arxiv_2406_09769.densityMatrixTreeCost`, `Papers.arxiv_2406_09769.same_cost_step`,
  `Papers.arxiv_2406_09769.same_cost_tree`.
* `Papers.arxiv_2406_09769.stepDmDirectCost`, `Papers.arxiv_2406_09769.stepDmQrSvdCost`,
  `Papers.arxiv_2406_09769.stepDmRepairedCost`,
  `Papers.arxiv_2406_09769.alg_dm_line102_counterexample`,
  `Papers.arxiv_2406_09769.alg_dm_step_cost_repair`.
* `Papers.arxiv_2406_09769.treeCanonEnvCost`, `Papers.arxiv_2406_09769.treeDmEnvCost`,
  `Papers.arxiv_2406_09769.DmContractionPath`,
  `Papers.arxiv_2406_09769.DmStepContractionPaths`,
  `Papers.arxiv_2406_09769.optStepDmCost`,
  `Papers.arxiv_2406_09769.same_cost_tree_approximation`,
  `Papers.arxiv_2406_09769.dm_upper_bound`,
  `Papers.arxiv_2406_09769.dm_upper_bound_witness`.

## Source correspondence

* `2d.tex:150-177, 252-253` (`tab:compare`): `zipUpCost`, `canonFullEnvCost`, `dmMpoMpsCost`,
  Regime 1 & Regime 2 bounds.
* `background_swap.tex:20-23`: `swapContractCost`, `swapTruncRank`, `swapApproxCost_isBigO`.
* `dm_appendix.tex:10-40` (`lem:same_cost`): `canonFormStepCost`, `densityMatrixStepCost`,
  `canonFormTreeCost`, `densityMatrixTreeCost`, `same_cost_step`, `same_cost_tree`.
* `dm_appendix.tex:43-55` (`lem:step_dm`) & `densitymatrix.tex:102` (`alg:dm` line 102):
  `stepDmDirectCost`, `stepDmQrSvdCost`, `stepDmRepairedCost`.
* `dm_appendix.tex:73-102` (`lem:same_cost_tree_approximation`) & `densitymatrix.tex:202-218`
  (`thm:upper_bound`): `treeCanonEnvCost`, `treeDmEnvCost`, `same_cost_tree_approximation`,
  `dm_upper_bound`.

## Formalization notes

* **Case-1 Note 1 (`tab:compare` Row 1 Col 4 & Row 3 Col 4, `2d.tex:158-159, 167-169, 253`)**:
  `s = Θ(a) ≪ r` alone does not imply `zipUpCost = Θ(N s^2 r^3)` or
  `dmMpoMpsCost = Θ(N s^3 r^3)` (`s = a = k^2, r = k^3` gives `Θ(k^14)` vs `k^13` and `Θ(k^16)`
  vs `k^15`); the sharp condition for both cells is `s = Θ(a)` and `s^2 = O(r)`.
* **Case-1 Note 2 (`alg:dm` line 102, `densitymatrix.tex:102`)**: branching on
  `w(A_v) = O(w(B_v))` (`log a_v = O(log b_v)`) selects the direct branch even when
  `a_v = k^2, b_v = k` (cost `Θ(k^5)` vs `Θ(a_v b_v^2) = Θ(k^4)`); branching on `a_v ≤ b_v`
  (`w(A_v) ≤ w(B_v)`) restores `Θ(a_v b_v^2)` in all cases.
-/

public section

namespace Papers.arxiv_2406_09769

/-! ### 1. Asymptotic Notation on `ℕ → ℝ` -/

/-- Eventual asymptotic upper bound `f = O(g)` as `n → ∞`. -/
def IsBigO (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → |f n| ≤ C * g n

theorem isBigO_iff_isBigOWith (f g : ℕ → ℝ) :
    IsBigO f g ↔ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → |f n| ≤ C * g n := Iff.rfl

/-- Eventual asymptotic tight bound `f = Θ(g)` as `n → ∞` (`2d.tex:174`). -/
def IsTheta (f g : ℕ → ℝ) : Prop :=
  IsBigO f g ∧ IsBigO g f

theorem IsTheta_def (f g : ℕ → ℝ) : IsTheta f g ↔ IsBigO f g ∧ IsBigO g f := Iff.rfl

@[simp] theorem IsTheta_iff {f g : ℕ → ℝ} : IsTheta f g ↔ IsBigO f g ∧ IsBigO g f := Iff.rfl

/-- Eventual asymptotic lower bound `f = Ω(g)` as `n → ∞`, defined as `g = O(f)`
(`dm_appendix.tex:54`). -/
def IsOmega (f g : ℕ → ℝ) : Prop :=
  IsBigO g f

theorem IsOmega_def (f g : ℕ → ℝ) : IsOmega f g ↔ IsBigO g f := Iff.rfl

@[simp] theorem IsOmega_iff {f g : ℕ → ℝ} : IsOmega f g ↔ IsBigO g f := Iff.rfl

/-- Eventual asymptotic strict domination `f ≪ g` (`f = o(g)`) as `n → ∞` (`2d.tex:156`). -/
def IsLittleO (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → |f n| ≤ ε * g n

theorem isLittleO_iff_forall_isBigOWith (f g : ℕ → ℝ) :
    IsLittleO f g ↔ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → |f n| ≤ ε * g n := Iff.rfl

private theorem isBigO_of_nonneg_le {f g : ℕ → ℝ} (C : ℝ) (hC : 0 < C) (N₀ : ℕ)
    (hf : ∀ n, N₀ ≤ n → 0 ≤ f n) (hfg : ∀ n, N₀ ≤ n → f n ≤ C * g n) : IsBigO f g :=
  ⟨C, hC, N₀, fun n hn ↦ by rw [abs_of_nonneg (hf n hn)]; exact hfg n hn⟩

private theorem isBigO_refl_of_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : IsBigO f f :=
  isBigO_of_nonneg_le 1 zero_lt_one 0 (fun n _ ↦ hf n) (fun n _ ↦ by linarith [hf n])

private theorem isTheta_refl_of_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : IsTheta f f :=
  ⟨isBigO_refl_of_nonneg hf, isBigO_refl_of_nonneg hf⟩

private theorem isTheta_of_eq {f g : ℕ → ℝ} (hfg : ∀ n, f n = g n) (hg : ∀ n, 0 ≤ g n) :
    IsTheta f g := by
  have hfn : f = g := funext hfg
  rw [hfn]; exact isTheta_refl_of_nonneg hg

private theorem isBigO_trans {f g h : ℕ → ℝ} (hfg : IsBigO f g) (hgh : IsBigO g h) :
    IsBigO f h := by
  rcases hfg with ⟨C₁, hC₁, N₁, h1⟩; rcases hgh with ⟨C₂, hC₂, N₂, h2⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  calc |f n| ≤ C₁ * g n := h1 n (le_of_max_le_left hn)
    _ ≤ C₁ * |g n| := mul_le_mul_of_nonneg_left (le_abs_self _) hC₁.le
    _ ≤ C₁ * (C₂ * h n) := mul_le_mul_of_nonneg_left (h2 n (le_of_max_le_right hn)) hC₁.le
    _ = C₁ * C₂ * h n := by ring

theorem IsTheta.symm {f g : ℕ → ℝ} (h : IsTheta f g) : IsTheta g f := ⟨h.2, h.1⟩

theorem IsTheta.trans {f g h : ℕ → ℝ} (hfg : IsTheta f g) (hgh : IsTheta g h) : IsTheta f h :=
  ⟨isBigO_trans hfg.1 hgh.1, isBigO_trans hgh.2 hfg.2⟩

private theorem isBigO_add {f₁ f₂ g : ℕ → ℝ} (h1 : IsBigO f₁ g) (h2 : IsBigO f₂ g) :
    IsBigO (fun n ↦ f₁ n + f₂ n) g := by
  rcases h1 with ⟨C₁, hC₁, N₁, h1⟩; rcases h2 with ⟨C₂, hC₂, N₂, h2⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  calc |f₁ n + f₂ n| ≤ |f₁ n| + |f₂ n| := abs_add_le _ _
    _ ≤ C₁ * g n + C₂ * g n :=
      add_le_add (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn))
    _ = (C₁ + C₂) * g n := by ring

private theorem isBigO_add_of_nonneg {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hg₁ : ∀ n, 0 ≤ g₁ n) (hg₂ : ∀ n, 0 ≤ g₂ n)
    (h1 : IsBigO f₁ g₁) (h2 : IsBigO f₂ g₂) :
    IsBigO (fun n ↦ f₁ n + f₂ n) (fun n ↦ g₁ n + g₂ n) := by
  rcases h1 with ⟨C₁, hC₁, N₁, h1⟩; rcases h2 with ⟨C₂, hC₂, N₂, h2⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), max N₁ N₂, fun n hn ↦ ?_⟩
  calc |f₁ n + f₂ n| ≤ |f₁ n| + |f₂ n| := abs_add_le _ _
    _ ≤ C₁ * g₁ n + C₂ * g₂ n :=
      add_le_add (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn))
    _ ≤ max C₁ C₂ * g₁ n + max C₁ C₂ * g₂ n := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg₁ n))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg₂ n))
    _ = max C₁ C₂ * (g₁ n + g₂ n) := by ring

private theorem isTheta_add_of_nonneg {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₁ : ∀ n, 0 ≤ f₁ n) (hf₂ : ∀ n, 0 ≤ f₂ n)
    (hg₁ : ∀ n, 0 ≤ g₁ n) (hg₂ : ∀ n, 0 ≤ g₂ n)
    (h1 : IsTheta f₁ g₁) (h2 : IsTheta f₂ g₂) :
    IsTheta (fun n ↦ f₁ n + f₂ n) (fun n ↦ g₁ n + g₂ n) :=
  ⟨isBigO_add_of_nonneg hg₁ hg₂ h1.1 h2.1, isBigO_add_of_nonneg hf₁ hf₂ h1.2 h2.2⟩

private theorem isTheta_finset_sum_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℕ → ℝ} (hf : ∀ i ∈ s, ∀ n, 0 ≤ f i n) (hg : ∀ i ∈ s, ∀ n, 0 ≤ g i n)
    (h : ∀ i ∈ s, IsTheta (f i) (g i)) :
    IsTheta (fun n ↦ ∑ i ∈ s, f i n) (fun n ↦ ∑ i ∈ s, g i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isTheta_refl_of_nonneg (fun _ ↦ le_rfl)
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    have hm {i} (hi : i ∈ s) : i ∈ insert x s := Finset.mem_insert_of_mem hi
    exact isTheta_add_of_nonneg (hf x (Finset.mem_insert_self _ _))
      (fun n ↦ Finset.sum_nonneg fun w hw ↦ hf w (hm hw) n)
      (hg x (Finset.mem_insert_self _ _))
      (fun n ↦ Finset.sum_nonneg fun w hw ↦ hg w (hm hw) n)
      (h x (Finset.mem_insert_self _ _))
      (ih (fun _ hi ↦ hf _ (hm hi)) (fun _ hi ↦ hg _ (hm hi)) (fun _ hi ↦ h _ (hm hi)))

private theorem isTheta_add_dominated {f₁ f₂ g : ℕ → ℝ}
    (hf₂ : ∀ n, 0 ≤ f₂ n) (hg : ∀ n, 0 ≤ g n)
    (h1 : IsTheta f₁ g) (h2 : IsBigO f₂ g) :
    IsTheta (fun n ↦ f₁ n + f₂ n) g := by
  refine ⟨isBigO_add h1.1 h2, ?_⟩
  rcases h1.2 with ⟨C, hC, N₀, h1b⟩
  refine ⟨C, hC, N₀, fun n hn ↦ ?_⟩
  have h1n : |g n| ≤ C * f₁ n := h1b n hn
  rw [abs_of_nonneg (hg n)] at h1n ⊢
  exact h1n.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hf₂ n)) hC.le)

private theorem isBigO_mul_of_nonneg {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hg₁ : ∀ n, 0 ≤ g₁ n) (h1 : IsBigO f₁ g₁) (h2 : IsBigO f₂ g₂) :
    IsBigO (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) := by
  rcases h1 with ⟨C₁, hC₁, N₁, h1⟩; rcases h2 with ⟨C₂, hC₂, N₂, h2⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  calc |f₁ n * f₂ n| = |f₁ n| * |f₂ n| := abs_mul _ _
    _ ≤ C₁ * g₁ n * (C₂ * g₂ n) := mul_le_mul (h1 n (le_of_max_le_left hn))
        (h2 n (le_of_max_le_right hn)) (abs_nonneg _) (mul_nonneg hC₁.le (hg₁ n))
    _ = C₁ * C₂ * (g₁ n * g₂ n) := by ring

private theorem isTheta_mul_of_nonneg {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₁ : ∀ n, 0 ≤ f₁ n) (hg₁ : ∀ n, 0 ≤ g₁ n)
    (h1 : IsTheta f₁ g₁) (h2 : IsTheta f₂ g₂) :
    IsTheta (fun n ↦ f₁ n * f₂ n) (fun n ↦ g₁ n * g₂ n) :=
  ⟨isBigO_mul_of_nonneg hg₁ h1.1 h2.1, isBigO_mul_of_nonneg hf₁ h1.2 h2.2⟩

private theorem isTheta_pow_of_nonneg {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (h : IsTheta f g) : ∀ d : ℕ, IsTheta (fun n ↦ f n ^ d) (fun n ↦ g n ^ d)
  | 0 => isTheta_refl_of_nonneg (fun _ ↦ by simp)
  | d + 1 => by
      simpa only [pow_succ'] using isTheta_mul_of_nonneg hf hg h (isTheta_pow_of_nonneg hf hg h d)

private theorem isBigO_div_of_pos {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₁ : ∀ n, 0 < f₁ n) (hf₂ : ∀ n, 0 < f₂ n) (hg₁ : ∀ n, 0 < g₁ n) (hg₂ : ∀ n, 0 < g₂ n)
    (h1 : IsBigO f₁ g₁) (h2 : IsBigO g₂ f₂) :
    IsBigO (fun n ↦ f₁ n / f₂ n) (fun n ↦ g₁ n / g₂ n) := by
  rcases h1 with ⟨C₁, hC₁, N₁, h1a⟩; rcases h2 with ⟨C₂, hC₂, N₂, h2b⟩
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have h1n : f₁ n ≤ C₁ * g₁ n := by simpa [abs_of_pos (hf₁ n)] using h1a n (le_of_max_le_left hn)
  have h2n : g₂ n ≤ C₂ * f₂ n := by simpa [abs_of_pos (hg₂ n)] using h2b n (le_of_max_le_right hn)
  rw [abs_of_pos (div_pos (hf₁ n) (hf₂ n)), div_le_iff₀ (hf₂ n)]
  have hne : g₂ n ≠ 0 := (hg₂ n).ne'
  calc f₁ n ≤ C₁ * g₁ n := h1n
    _ = C₁ * (g₁ n / g₂ n) * g₂ n := by field_simp [hne]
    _ ≤ C₁ * (g₁ n / g₂ n) * (C₂ * f₂ n) :=
      mul_le_mul_of_nonneg_left h2n (mul_nonneg hC₁.le (div_nonneg (hg₁ n).le (hg₂ n).le))
    _ = C₁ * C₂ * (g₁ n / g₂ n) * f₂ n := by ring

private theorem isTheta_div_of_pos {f₁ f₂ g₁ g₂ : ℕ → ℝ}
    (hf₁ : ∀ n, 0 < f₁ n) (hf₂ : ∀ n, 0 < f₂ n) (hg₁ : ∀ n, 0 < g₁ n) (hg₂ : ∀ n, 0 < g₂ n)
    (h1 : IsTheta f₁ g₁) (h2 : IsTheta f₂ g₂) :
    IsTheta (fun n ↦ f₁ n / f₂ n) (fun n ↦ g₁ n / g₂ n) :=
  ⟨isBigO_div_of_pos hf₁ hf₂ hg₁ hg₂ h1.1 h2.2, isBigO_div_of_pos hg₁ hg₂ hf₁ hf₂ h1.2 h2.1⟩

private theorem isLittleO_isBigO {f g : ℕ → ℝ} (h : IsLittleO f g) : IsBigO f g :=
  let ⟨N₀, hN₀⟩ := h 1 zero_lt_one; ⟨1, zero_lt_one, N₀, hN₀⟩

private theorem not_isBigO_pow_succ (d : ℕ) :
    ¬ IsBigO (fun k : ℕ ↦ (k : ℝ) ^ (d + 1)) (fun k : ℕ ↦ (k : ℝ) ^ d) := by
  rintro ⟨C, hC, N₀, hbound⟩
  let k : ℕ := max N₀ (Nat.ceil C + 1)
  have hk_gt_C : C < (k : ℝ) := by
    have h2 : (Nat.ceil C : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_max_right N₀ (Nat.ceil C + 1)
    linarith [Nat.le_ceil C]
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans hC hk_gt_C
  have hb := hbound k (le_max_left _ _)
  rw [abs_of_pos (pow_pos hk_pos (d + 1)), pow_succ'] at hb
  linarith [mul_lt_mul_of_pos_right hk_gt_C (pow_pos hk_pos d)]

private theorem not_isTheta_of_pow_succ_le {f g : ℕ → ℝ} (d : ℕ)
    (hf : ∀ k : ℕ, (k : ℝ) ^ (d + 1) ≤ f k) (hg : ∀ k : ℕ, 0 ≤ g k ∧ g k ≤ (k : ℝ) ^ d) :
    ¬ IsTheta f g := fun ⟨hbig, _⟩ ↦
  not_isBigO_pow_succ d (isBigO_trans (isBigO_of_nonneg_le 1 zero_lt_one 0
    (fun _ _ ↦ by positivity) (fun k _ ↦ by rw [one_mul]; exact hf k))
    (isBigO_trans hbig (isBigO_of_nonneg_le 1 zero_lt_one 0
      (fun k _ ↦ (hg k).1) (fun k _ ↦ by rw [one_mul]; exact (hg k).2))))

/-- MPS vs binary/comb tensor size advantage (`2d.tex:17`, `method.tex:137`): when the uncontracted
mode size `s` satisfies `s = o(r)`, the MPS tensor size `s * r^2` is `o(r^3)`. -/
theorem mpsTensorSize_isLittleO_treeTensorSize {s r : ℕ → ℝ}
    (hs : ∀ k, 0 ≤ s k) (hs_r : IsLittleO s r) :
    IsLittleO (fun k ↦ s k * r k ^ 2) (fun k ↦ r k ^ 3) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hs_r ε hε
  refine ⟨N₀, fun k hk ↦ ?_⟩
  have h1 := hN₀ k hk
  rw [abs_of_nonneg (hs k)] at h1
  rw [abs_of_nonneg (mul_nonneg (hs k) (sq_nonneg (r k)))]
  calc s k * r k ^ 2 ≤ (ε * r k) * r k ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ε * r k ^ 3 := by ring

/-! ### 2. `tab:compare` (`2d.tex:150-177, 252-253`) & Case-1 Erratum -/

/-- Operation count formula for the zip-up MPO-MPS algorithm (`tab:compare`, `2d.tex:158`). -/
def zipUpCost (N s a r : ℝ) : ℝ :=
  N * (s ^ 2 * a ^ 2 * r ^ 2 + s * a * r ^ 3)

theorem zipUpCost_def (N s a r : ℝ) :
    zipUpCost N s a r = N * (s ^ 2 * a ^ 2 * r ^ 2 + s * a * r ^ 3) := by simp only [zipUpCost]

@[simp] theorem zipUpCost_apply (N s a r : ℝ) :
    zipUpCost N s a r = N * (s ^ 2 * a ^ 2 * r ^ 2 + s * a * r ^ 3) := by simp only [zipUpCost]

/-- Operation count formula for canonicalization with full environment (`tab:compare`,
`2d.tex:162`). -/
def canonFullEnvCost (N s a r : ℝ) : ℝ :=
  N * (s ^ 2 * a ^ 2 * r ^ 2 + s * a ^ 3 * r ^ 3)

theorem canonFullEnvCost_def (N s a r : ℝ) :
    canonFullEnvCost N s a r = N * (s ^ 2 * a ^ 2 * r ^ 2 + s * a ^ 3 * r ^ 3) := by
  simp only [canonFullEnvCost]

@[simp] theorem canonFullEnvCost_apply (N s a r : ℝ) :
    canonFullEnvCost N s a r = N * (s ^ 2 * a ^ 2 * r ^ 2 + s * a ^ 3 * r ^ 3) := by
  simp only [canonFullEnvCost]

/-- Operation count formula for the density matrix MPO-MPS algorithm (`tab:compare`,
`2d.tex:167`). -/
def dmMpoMpsCost (N s a r : ℝ) : ℝ :=
  N * (s * a ^ 2 * r ^ 3 + s ^ 2 * a ^ 3 * r ^ 2 + s ^ 2 * a * r ^ 3)

theorem dmMpoMpsCost_def (N s a r : ℝ) :
    dmMpoMpsCost N s a r =
      N * (s * a ^ 2 * r ^ 3 + s ^ 2 * a ^ 3 * r ^ 2 + s ^ 2 * a * r ^ 3) := by
  simp only [dmMpoMpsCost]

@[simp] theorem dmMpoMpsCost_apply (N s a r : ℝ) :
    dmMpoMpsCost N s a r =
      N * (s * a ^ 2 * r ^ 3 + s ^ 2 * a ^ 3 * r ^ 2 + s ^ 2 * a * r ^ 3) := by
  simp only [dmMpoMpsCost]

private theorem isTheta_mul_left_eq {N f g h : ℕ → ℝ} (hN : ∀ k, 0 ≤ N k)
    (hh : ∀ k, 0 ≤ h k) (heq : ∀ k, N k * g k = h k) (hfg : IsTheta f g) :
    IsTheta (fun k ↦ N k * f k) h :=
  (isTheta_mul_of_nonneg hN hN (isTheta_refl_of_nonneg hN) hfg).trans (isTheta_of_eq heq hh)

private theorem isTheta_mul_left_pow_right {f g h x y : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) (hh : ∀ k, 0 ≤ h k)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k) (hxy : IsTheta x y) (d : ℕ)
    (heq : ∀ k, f k * y k ^ d * g k = h k) :
    IsTheta (fun k ↦ f k * x k ^ d * g k) h :=
  (isTheta_mul_of_nonneg (fun k ↦ mul_nonneg (hf k) (pow_nonneg (hx k) d))
    (fun k ↦ mul_nonneg (hf k) (pow_nonneg (hy k) d))
    (isTheta_mul_of_nonneg hf hf (isTheta_refl_of_nonneg hf)
      (isTheta_pow_of_nonneg hx hy hxy d))
    (isTheta_refl_of_nonneg hg)).trans (isTheta_of_eq heq hh)

/-- Regime 1 (`s ≪ a = Θ(r)`) for the zip-up algorithm (`tab:compare`, `2d.tex:158`): for
dimensions `s, r ≥ 1` and `N, a > 0`, `zipUpCost N s a r = Θ(N s^2 r^4)`. -/
theorem zipUpCost_regime1 {N s a r : ℕ → ℝ}
    (hN : ∀ k, 0 < N k) (hs : ∀ k, 1 ≤ s k) (ha : ∀ k, 0 < a k) (hr : ∀ k, 1 ≤ r k)
    (ha_r : IsTheta a r) :
    IsTheta (fun k ↦ zipUpCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k ^ 2 * r k ^ 4) := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ by linarith [hs k]
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (ha k).le
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by linarith [hr k]
  have h1 := isTheta_mul_left_pow_right (fun k ↦ sq_nonneg (s k)) (fun k ↦ sq_nonneg (r k))
    (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr0 k) 4)) ha0 hr0 ha_r 2 (fun _ ↦ by ring)
  have h2 : IsBigO (fun k ↦ s k * a k * r k ^ 3) (fun k ↦ s k ^ 2 * r k ^ 4) := by
    rcases ha_r.1 with ⟨C, hC, N₀, hCa⟩
    refine isBigO_of_nonneg_le C hC N₀ (fun k _ ↦ by
      have := hs0 k; have := ha0 k; have := hr0 k; positivity) (fun k hk ↦ ?_)
    have hak : a k ≤ C * r k := by simpa [abs_of_pos (ha k)] using hCa k hk
    have hsk : s k ≤ s k ^ 2 := by nlinarith [hs k]
    have := hs0 k; have := hr0 k
    calc s k * a k * r k ^ 3 ≤ s k * (C * r k) * r k ^ 3 := by gcongr
      _ = C * (s k * r k ^ 4) := by ring
      _ ≤ C * (s k ^ 2 * r k ^ 4) := by gcongr
  exact isTheta_mul_left_eq (fun k ↦ (hN k).le)
    (fun k ↦ by have := hN k; have := hr0 k; positivity) (fun _ ↦ by ring)
    (isTheta_add_dominated (fun k ↦ by have := hs0 k; have := ha0 k; have := hr0 k; positivity)
      (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr0 k) 4)) h1 h2)

/-- Regime 1 (`s ≪ a = Θ(r)`) for canonicalization with full environment (`tab:compare`,
`2d.tex:164`): `canonFullEnvCost N s a r = Θ(N s r^6)`. -/
theorem canonFullEnvCost_regime1 {N s a r : ℕ → ℝ}
    (hN : ∀ k, 0 < N k) (hs : ∀ k, 1 ≤ s k) (ha : ∀ k, 0 < a k) (hr : ∀ k, 1 ≤ r k)
    (hs_a : IsLittleO s a) (ha_r : IsTheta a r) :
    IsTheta (fun k ↦ canonFullEnvCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k * r k ^ 6) := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ by linarith [hs k]
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (ha k).le
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by linarith [hr k]
  have h1 := isTheta_mul_left_pow_right hs0 (fun k ↦ pow_nonneg (hr0 k) 3)
    (fun k ↦ mul_nonneg (hs0 k) (pow_nonneg (hr0 k) 6)) ha0 hr0 ha_r 3 (fun _ ↦ by ring)
  have h2 : IsBigO (fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2) (fun k ↦ s k * r k ^ 6) := by
    rcases isLittleO_isBigO hs_a with ⟨C₁, hC₁, N₁, hCs⟩
    rcases ha_r.1 with ⟨C₂, hC₂, N₂, hCa⟩
    refine isBigO_of_nonneg_le (C₁ * C₂ ^ 3) (mul_pos hC₁ (pow_pos hC₂ 3)) (max N₁ N₂)
      (fun _ _ ↦ by positivity) (fun k hk ↦ ?_)
    have hsk : s k ≤ C₁ * a k := by simpa [abs_of_nonneg (hs0 k)] using hCs k (le_of_max_le_left hk)
    have hak : a k ≤ C₂ * r k := by simpa [abs_of_pos (ha k)] using hCa k (le_of_max_le_right hk)
    have hsr : s k ≤ C₁ * C₂ * r k := by nlinarith [hC₁.le]
    have hr56 : r k ^ 5 ≤ r k ^ 6 := pow_le_pow_right₀ (hr k) (by norm_num)
    have := hs0 k; have := ha0 k; have := hr0 k
    calc s k ^ 2 * a k ^ 2 * r k ^ 2 = s k * s k * a k ^ 2 * r k ^ 2 := by ring
      _ ≤ s k * (C₁ * C₂ * r k) * (C₂ * r k) ^ 2 * r k ^ 2 := by gcongr
      _ = C₁ * C₂ ^ 3 * (s k * r k ^ 5) := by ring
      _ ≤ C₁ * C₂ ^ 3 * (s k * r k ^ 6) := by gcongr
  have hsum : IsTheta (fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2 + s k * a k ^ 3 * r k ^ 3)
      (fun k ↦ s k * r k ^ 6) := by
    simpa only [add_comm] using isTheta_add_dominated (f₁ := fun k ↦ s k * a k ^ 3 * r k ^ 3)
      (f₂ := fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2) (fun _ ↦ by positivity)
      (fun k ↦ mul_nonneg (hs0 k) (pow_nonneg (hr0 k) 6)) h1 h2
  exact isTheta_mul_left_eq (fun k ↦ (hN k).le)
    (fun k ↦ by have := hN k; have := hs0 k; have := hr0 k; positivity) (fun _ ↦ by ring) hsum

/-- Regime 1 (`s ≪ a = Θ(r)`) for the density matrix MPO-MPS algorithm (`tab:compare`,
`2d.tex:168, 252`): `dmMpoMpsCost N s a r = Θ(N s^2 r^5)`, achieving speedup ratio `Θ(r / s)`
over `canonFullEnvCost`. -/
theorem dmMpoMpsCost_regime1 {N s a r : ℕ → ℝ}
    (hN : ∀ k, 0 < N k) (hs : ∀ k, 1 ≤ s k) (ha : ∀ k, 0 < a k) (hr : ∀ k, 1 ≤ r k)
    (hs_a : IsLittleO s a) (ha_r : IsTheta a r) :
    IsTheta (fun k ↦ dmMpoMpsCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k ^ 2 * r k ^ 5) ∧
    IsTheta (fun k ↦ canonFullEnvCost (N k) (s k) (a k) (r k) /
        dmMpoMpsCost (N k) (s k) (a k) (r k))
      (fun k ↦ r k / s k) := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ by linarith [hs k]
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (ha k).le
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by linarith [hr k]
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by linarith [hs k]
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by linarith [hr k]
  have hmid := isTheta_mul_left_pow_right (fun k ↦ sq_nonneg (s k)) (fun k ↦ sq_nonneg (r k))
    (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr0 k) 5)) ha0 hr0 ha_r 3 (fun _ ↦ by ring)
  have ht1 : IsBigO (fun k ↦ s k * a k ^ 2 * r k ^ 3) (fun k ↦ s k ^ 2 * r k ^ 5) := by
    rcases ha_r.1 with ⟨C, hC, N₀, hCa⟩
    refine isBigO_of_nonneg_le (C ^ 2) (sq_pos_of_pos hC) N₀ (fun k _ ↦ by
      have := hs0 k; have := hr0 k; positivity) (fun k hk ↦ ?_)
    have hak : a k ≤ C * r k := by simpa [abs_of_pos (ha k)] using hCa k hk
    have hsk : s k ≤ s k ^ 2 := by nlinarith [hs k]
    have := hs0 k; have := ha0 k; have := hr0 k
    calc s k * a k ^ 2 * r k ^ 3 ≤ s k * (C * r k) ^ 2 * r k ^ 3 := by gcongr
      _ = C ^ 2 * (s k * r k ^ 5) := by ring
      _ ≤ C ^ 2 * (s k ^ 2 * r k ^ 5) := by gcongr
  have ht3 : IsBigO (fun k ↦ s k ^ 2 * a k * r k ^ 3) (fun k ↦ s k ^ 2 * r k ^ 5) := by
    rcases ha_r.1 with ⟨C, hC, N₀, hCa⟩
    refine isBigO_of_nonneg_le C hC N₀ (fun k _ ↦ by
      have := ha0 k; have := hr0 k; positivity) (fun k hk ↦ ?_)
    have hak : a k ≤ C * r k := by simpa [abs_of_pos (ha k)] using hCa k hk
    have hr45 : r k ^ 4 ≤ r k ^ 5 := pow_le_pow_right₀ (hr k) (by norm_num)
    have := hr0 k
    calc s k ^ 2 * a k * r k ^ 3 ≤ s k ^ 2 * (C * r k) * r k ^ 3 := by gcongr
      _ = C * (s k ^ 2 * r k ^ 4) := by ring
      _ ≤ C * (s k ^ 2 * r k ^ 5) := by gcongr
  have h12 : IsTheta (fun k ↦ s k * a k ^ 2 * r k ^ 3 + s k ^ 2 * a k ^ 3 * r k ^ 2)
      (fun k ↦ s k ^ 2 * r k ^ 5) := by
    simpa only [add_comm] using isTheta_add_dominated
      (fun k ↦ by have := hs0 k; have := hr0 k; positivity)
      (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr0 k) 5)) hmid ht1
  have hdm : IsTheta (fun k ↦ dmMpoMpsCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k ^ 2 * r k ^ 5) :=
    isTheta_mul_left_eq (fun k ↦ (hN k).le)
      (fun k ↦ by have := hN k; have := hr0 k; positivity) (fun _ ↦ by ring)
      (isTheta_add_dominated (fun k ↦ by have := ha0 k; have := hr0 k; positivity)
        (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr0 k) 5)) h12 ht3)
  refine ⟨hdm, (isTheta_div_of_pos
    (fun k ↦ by have := hN k; have := hs_pos k; have := ha k; have := hr_pos k
                simp only [canonFullEnvCost_apply]; positivity)
    (fun k ↦ by have := hN k; have := hs_pos k; have := ha k; have := hr_pos k
                simp only [dmMpoMpsCost_apply]; positivity)
    (fun k ↦ by have := hN k; have := hs_pos k; have := hr_pos k; positivity)
    (fun k ↦ by have := hN k; have := hs_pos k; have := hr_pos k; positivity)
    (canonFullEnvCost_regime1 hN hs ha hr hs_a ha_r) hdm).trans
    (isTheta_of_eq (fun k ↦ by
      have hNne := (hN k).ne'; have hsne := (hs_pos k).ne'; have hrne := (hr_pos k).ne'
      field_simp [hNne, hsne, hrne]) (fun k ↦ div_nonneg (hr0 k) (hs0 k)))⟩

private theorem isLittleO_sq_cube :
    IsLittleO (fun k : ℕ ↦ (k : ℝ) ^ 2) (fun k : ℕ ↦ (k : ℝ) ^ 3) := by
  intro ε hε
  refine ⟨Nat.ceil (1 / ε) + 1, fun k hk ↦ ?_⟩
  have hk_ge : 1 / ε ≤ (k : ℝ) := by
    have : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [Nat.le_ceil (1 / ε)]
  have h1 : 1 ≤ ε * (k : ℝ) := by linarith [(div_le_iff₀ hε).mp hk_ge]
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (k : ℝ)]

/-- **Case-1 Counterexample (`tab:compare` Row 1 Col 4, `2d.tex:158-159`)**:
Taking `N(k) = 1`, `s(k) = a(k) = k^2`, and `r(k) = k^3` satisfies `s = Θ(a)` and `s ≪ r`, yet
`zipUpCost` grows as `Θ(k^14)` rather than `Θ(N s^2 r^3) = Θ(k^13)`. -/
theorem tab_compare_row1_col4_counterexample :
    let N : ℕ → ℝ := fun _ ↦ 1
    let s : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2
    let r : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 3
    IsTheta s a ∧ IsLittleO s r ∧
      ¬ IsTheta (fun k ↦ zipUpCost (N k) (s k) (a k) (r k))
          (fun k ↦ N k * s k ^ 2 * r k ^ 3) := by
  dsimp only
  refine ⟨isTheta_refl_of_nonneg (fun _ ↦ sq_nonneg _), isLittleO_sq_cube,
    not_isTheta_of_pow_succ_le 13 (fun k ↦ ?_) (fun k ↦ ⟨by positivity, ?_⟩)⟩
  · simp only [zipUpCost_apply]; ring_nf; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 13]
  · ring_nf; exact le_rfl

/-- **Sharp Repair (`tab:compare` Row 1 Col 4, `2d.tex:158-159`)**:
Under `s = Θ(a)` and `s^2 = O(r)` (with `N, s, a, r > 0`),
`zipUpCost N s a r = Θ(N s^2 r^3)`. -/
theorem zipUpCost_regime2_repair {N s a r : ℕ → ℝ}
    (hN : ∀ k, 0 < N k) (hs : ∀ k, 0 < s k) (ha : ∀ k, 0 < a k) (hr : ∀ k, 0 < r k)
    (hs_a : IsTheta s a) (hs2_r : IsBigO (fun k ↦ s k ^ 2) r) :
    IsTheta (fun k ↦ zipUpCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k ^ 2 * r k ^ 3) := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ (hs k).le
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (ha k).le
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ (hr k).le
  have ha_s : IsTheta a s := hs_a.symm
  have ht2 : IsTheta (fun k ↦ s k * a k * r k ^ 3) (fun k ↦ s k ^ 2 * r k ^ 3) := by
    simpa only [pow_one] using isTheta_mul_left_pow_right hs0 (fun k ↦ pow_nonneg (hr0 k) 3)
      (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr0 k) 3)) ha0 hs0 ha_s 1 (fun _ ↦ by ring)
  have ht1 : IsBigO (fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2) (fun k ↦ s k ^ 2 * r k ^ 3) := by
    rcases ha_s.1 with ⟨C₁, hC₁, N₁, hCa⟩; rcases hs2_r with ⟨C₂, hC₂, N₂, hCs2⟩
    refine isBigO_of_nonneg_le (C₁ ^ 2 * C₂) (mul_pos (sq_pos_of_pos hC₁) hC₂) (max N₁ N₂)
      (fun _ _ ↦ by positivity) (fun k hk ↦ ?_)
    have hak : a k ≤ C₁ * s k := by simpa [abs_of_pos (ha k)] using hCa k (le_of_max_le_left hk)
    have hs2k : s k ^ 2 ≤ C₂ * r k := by
      simpa [abs_of_nonneg (sq_nonneg (s k))] using hCs2 k (le_of_max_le_right hk)
    have := ha0 k; have := hs0 k
    calc s k ^ 2 * a k ^ 2 * r k ^ 2 ≤ s k ^ 2 * (C₁ * s k) ^ 2 * r k ^ 2 := by gcongr
      _ = C₁ ^ 2 * (s k ^ 2 * (s k ^ 2 * r k ^ 2)) := by ring
      _ ≤ C₁ ^ 2 * (C₂ * r k * (s k ^ 2 * r k ^ 2)) := by gcongr
      _ = C₁ ^ 2 * C₂ * (s k ^ 2 * r k ^ 3) := by ring
  have hsum : IsTheta (fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2 + s k * a k * r k ^ 3)
      (fun k ↦ s k ^ 2 * r k ^ 3) := by
    simpa only [add_comm] using isTheta_add_dominated (f₁ := fun k ↦ s k * a k * r k ^ 3)
      (f₂ := fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2) (fun _ ↦ by positivity)
      (fun k ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr0 k) 3)) ht2 ht1
  exact isTheta_mul_left_eq (fun k ↦ (hN k).le)
    (fun k ↦ by have := hN k; have := hr0 k; positivity) (fun _ ↦ by ring) hsum

/-- Regime 2 (`s = Θ(a)`, with `r ≥ 1`) for canonicalization with full environment
(`tab:compare` Row 2 Col 4, `2d.tex:165`): `canonFullEnvCost N s a r = Θ(N s^4 r^3)`. -/
theorem canonFullEnvCost_regime2 {N s a r : ℕ → ℝ}
    (hN : ∀ k, 0 < N k) (hs : ∀ k, 0 < s k) (ha : ∀ k, 0 < a k) (hr : ∀ k, 1 ≤ r k)
    (hs_a : IsTheta s a) :
    IsTheta (fun k ↦ canonFullEnvCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k ^ 4 * r k ^ 3) := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ (hs k).le
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (ha k).le
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by linarith [hr k]
  have ha_s : IsTheta a s := hs_a.symm
  have hcan_main := isTheta_mul_left_pow_right hs0 (fun k ↦ pow_nonneg (hr0 k) 3)
    (fun k ↦ mul_nonneg (pow_nonneg (hs0 k) 4) (pow_nonneg (hr0 k) 3)) ha0 hs0 ha_s 3
    (fun _ ↦ by ring)
  have hcan_sub : IsBigO (fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2) (fun k ↦ s k ^ 4 * r k ^ 3) := by
    rcases ha_s.1 with ⟨C, hC, N₀, hCa⟩
    refine isBigO_of_nonneg_le (C ^ 2) (sq_pos_of_pos hC) N₀
      (fun _ _ ↦ by positivity) (fun k hk ↦ ?_)
    have hak : a k ≤ C * s k := by simpa [abs_of_pos (ha k)] using hCa k hk
    have hr23 : r k ^ 2 ≤ r k ^ 3 := pow_le_pow_right₀ (hr k) (by norm_num)
    have := ha0 k; have := hs0 k
    calc s k ^ 2 * a k ^ 2 * r k ^ 2 ≤ s k ^ 2 * (C * s k) ^ 2 * r k ^ 2 := by gcongr
      _ = C ^ 2 * (s k ^ 4 * r k ^ 2) := by ring
      _ ≤ C ^ 2 * (s k ^ 4 * r k ^ 3) := by gcongr
  have hcan_sum : IsTheta (fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2 + s k * a k ^ 3 * r k ^ 3)
      (fun k ↦ s k ^ 4 * r k ^ 3) := by
    simpa only [add_comm] using isTheta_add_dominated (f₁ := fun k ↦ s k * a k ^ 3 * r k ^ 3)
      (f₂ := fun k ↦ s k ^ 2 * a k ^ 2 * r k ^ 2) (fun _ ↦ by positivity)
      (fun k ↦ mul_nonneg (pow_nonneg (hs0 k) 4) (pow_nonneg (hr0 k) 3)) hcan_main hcan_sub
  exact isTheta_mul_left_eq (fun k ↦ (hN k).le)
    (fun k ↦ by have := hN k; have := hs0 k; have := hr0 k; positivity) (fun _ ↦ by ring)
    hcan_sum

/-- **Case-1 Counterexample (`tab:compare` Row 3 Col 4, `2d.tex:167-169, 253`)**:
Taking `N(k) = 1`, `s(k) = a(k) = k^2`, and `r(k) = k^3` satisfies `s = Θ(a)` and `s ≪ r`, yet
`dmMpoMpsCost` grows as `Θ(k^16)` rather than `Θ(N s^3 r^3) = Θ(k^15)`. -/
theorem tab_compare_row3_col4_counterexample :
    let N : ℕ → ℝ := fun _ ↦ 1
    let s : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 2
    let r : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 3
    IsTheta s a ∧ IsLittleO s r ∧
      ¬ IsTheta (fun k ↦ dmMpoMpsCost (N k) (s k) (a k) (r k))
          (fun k ↦ N k * s k ^ 3 * r k ^ 3) := by
  dsimp only
  refine ⟨isTheta_refl_of_nonneg (fun _ ↦ sq_nonneg _), isLittleO_sq_cube,
    not_isTheta_of_pow_succ_le 15 (fun k ↦ ?_) (fun k ↦ ⟨by positivity, ?_⟩)⟩
  · simp only [dmMpoMpsCost_apply]; ring_nf; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 15]
  · ring_nf; exact le_rfl

/-- **Sharp Repair (`tab:compare` Row 3 Col 4, `2d.tex:167-169, 253`)**:
Under `s = Θ(a)` and `s^2 = O(r)` (with `s, r ≥ 1`), `dmMpoMpsCost N s a r = Θ(N s^3 r^3)`,
`canonFullEnvCost N s a r = Θ(N s^4 r^3)`, and the speedup ratio is `Θ(s)`. -/
theorem dmMpoMpsCost_regime2_repair {N s a r : ℕ → ℝ}
    (hN : ∀ k, 0 < N k) (hs : ∀ k, 1 ≤ s k) (ha : ∀ k, 0 < a k) (hr : ∀ k, 1 ≤ r k)
    (hs_a : IsTheta s a) (hs2_r : IsBigO (fun k ↦ s k ^ 2) r) :
    IsTheta (fun k ↦ dmMpoMpsCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k ^ 3 * r k ^ 3) ∧
    IsTheta (fun k ↦ canonFullEnvCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k ^ 4 * r k ^ 3) ∧
    IsTheta (fun k ↦ canonFullEnvCost (N k) (s k) (a k) (r k) /
        dmMpoMpsCost (N k) (s k) (a k) (r k))
      s := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ by linarith [hs k]
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ (ha k).le
  have hr0 : ∀ k, 0 ≤ r k := fun k ↦ by linarith [hr k]
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by linarith [hs k]
  have hr_pos : ∀ k, 0 < r k := fun k ↦ by linarith [hr k]
  have ha_s : IsTheta a s := hs_a.symm
  have ht1 := isTheta_mul_left_pow_right hs0 (fun k ↦ pow_nonneg (hr0 k) 3)
    (fun k ↦ mul_nonneg (pow_nonneg (hs0 k) 3) (pow_nonneg (hr0 k) 3)) ha0 hs0 ha_s 2
    (fun _ ↦ by ring)
  have ht3 : IsBigO (fun k ↦ s k ^ 2 * a k * r k ^ 3) (fun k ↦ s k ^ 3 * r k ^ 3) := by
    rcases ha_s.1 with ⟨C, hC, N₀, hCa⟩
    refine isBigO_of_nonneg_le C hC N₀ (fun k _ ↦ by
      have := ha0 k; have := hr0 k; positivity) (fun k hk ↦ ?_)
    have hak : a k ≤ C * s k := by simpa [abs_of_pos (ha k)] using hCa k hk
    have := hr0 k
    calc s k ^ 2 * a k * r k ^ 3 ≤ s k ^ 2 * (C * s k) * r k ^ 3 := by gcongr
      _ = C * (s k ^ 3 * r k ^ 3) := by ring
  have ht2 : IsBigO (fun k ↦ s k ^ 2 * a k ^ 3 * r k ^ 2) (fun k ↦ s k ^ 3 * r k ^ 3) := by
    rcases ha_s.1 with ⟨C₁, hC₁, N₁, hCa⟩; rcases hs2_r with ⟨C₂, hC₂, N₂, hCs2⟩
    refine isBigO_of_nonneg_le (C₁ ^ 3 * C₂) (mul_pos (pow_pos hC₁ 3) hC₂) (max N₁ N₂)
      (fun k _ ↦ by have := ha0 k; positivity) (fun k hk ↦ ?_)
    have hak : a k ≤ C₁ * s k := by simpa [abs_of_pos (ha k)] using hCa k (le_of_max_le_left hk)
    have hs2k : s k ^ 2 ≤ C₂ * r k := by
      simpa [abs_of_nonneg (sq_nonneg (s k))] using hCs2 k (le_of_max_le_right hk)
    have := ha0 k; have := hs0 k
    calc s k ^ 2 * a k ^ 3 * r k ^ 2 ≤ s k ^ 2 * (C₁ * s k) ^ 3 * r k ^ 2 := by gcongr
      _ = C₁ ^ 3 * (s k ^ 2 * (s k ^ 3 * r k ^ 2)) := by ring
      _ ≤ C₁ ^ 3 * (C₂ * r k * (s k ^ 3 * r k ^ 2)) := by gcongr
      _ = C₁ ^ 3 * C₂ * (s k ^ 3 * r k ^ 3) := by ring
  have h12 := isTheta_add_dominated (fun k ↦ by have := ha0 k; positivity)
    (fun k ↦ mul_nonneg (pow_nonneg (hs0 k) 3) (pow_nonneg (hr0 k) 3)) ht1 ht2
  have hdm : IsTheta (fun k ↦ dmMpoMpsCost (N k) (s k) (a k) (r k))
      (fun k ↦ N k * s k ^ 3 * r k ^ 3) :=
    isTheta_mul_left_eq (fun k ↦ (hN k).le)
      (fun k ↦ by have := hN k; have := hs0 k; have := hr0 k; positivity) (fun _ ↦ by ring)
      (isTheta_add_dominated (fun k ↦ by have := ha0 k; have := hr0 k; positivity)
        (fun k ↦ mul_nonneg (pow_nonneg (hs0 k) 3) (pow_nonneg (hr0 k) 3)) h12 ht3)
  have hcan := canonFullEnvCost_regime2 hN hs_pos ha hr hs_a
  refine ⟨hdm, hcan, (isTheta_div_of_pos
    (fun k ↦ by have := hN k; have := hs_pos k; have := ha k; have := hr_pos k
                simp only [canonFullEnvCost_apply]; positivity)
    (fun k ↦ by have := hN k; have := hs_pos k; have := ha k; have := hr_pos k
                simp only [dmMpoMpsCost_apply]; positivity)
    (fun k ↦ by have := hN k; have := hs_pos k; have := hr_pos k; positivity)
    (fun k ↦ by have := hN k; have := hs_pos k; have := hr_pos k; positivity) hcan hdm).trans
    (isTheta_of_eq (fun k ↦ by
      have hNne := (hN k).ne'; have hsne := (hs_pos k).ne'; have hrne := (hr_pos k).ne'
      field_simp [hNne, hsne, hrne]) hs0)⟩

/-! ### 3. MPS Adjacent-Site Swap Cost (`background_swap.tex:20-23`) -/

/-- Contraction cost `(a * b * c * x * y : ℝ)` of merging two adjacent MPS sites with bond
dimensions `a, c, b` and physical mode dimensions `x, y` (`background_swap.tex:21`). -/
def swapContractCost (a c b x y : ℕ) : ℝ :=
  (a : ℝ) * (b : ℝ) * (c : ℝ) * (x : ℝ) * (y : ℝ)

@[simp] theorem swapContractCost_apply (a c b x y : ℕ) :
    swapContractCost a c b x y = (a : ℝ) * (b : ℝ) * (c : ℝ) * (x : ℝ) * (y : ℝ) := by
  simp only [swapContractCost]

/-- Dense contraction cost of two tensors with incident mode sizes `a * x * c` and `c * y * b`
sharing a single contracted edge of size `c > 0` equals `swapContractCost a c b x y`. -/
theorem swapContractCost_eq_dense_ratio {a c b x y : ℕ} (hc : 0 < c) :
    ((a * x * c : ℕ) : ℝ) * ((c * y * b : ℕ) : ℝ) / (c : ℝ) = swapContractCost a c b x y := by
  have hcne : (c : ℝ) ≠ 0 := (Nat.cast_pos.mpr hc).ne'
  simp only [swapContractCost_apply, Nat.cast_mul]
  field_simp [hcne]

/-- Truncated output rank bound `min(min(a * y, b * x), min(c * x * y, γ))` for splitting the
merged tensor of dimensions `(a * y) × (b * x)` with original bond `c` and rank cap `γ`
(`background_swap.tex:21-22`). -/
def swapTruncRank (a c b x y γ : ℕ) : ℕ :=
  min (min (a * y) (b * x)) (min (c * x * y) γ)

theorem swapTruncRank_le (a c b x y γ : ℕ) :
    swapTruncRank a c b x y γ ≤ a * y ∧
    swapTruncRank a c b x y γ ≤ b * x ∧
    swapTruncRank a c b x y γ ≤ c * x * y ∧
    swapTruncRank a c b x y γ ≤ γ := by
  unfold swapTruncRank
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem lowRankCost_nonneg (m n r : ℕ) : 0 ≤ lowRankCost m n r := by
  rw [lowRankCost_def]; positivity

private theorem qrCost_nonneg (m n : ℕ) : 0 ≤ qrCost m n := by
  rw [qrCost_def]; positivity

/-- Low-rank approximation cost bound `O(a * b * x * y * min(min(a * y, b * x), min(c * x * y, γ)))`
using `lowRankCost` from `Defs.lean` (`background_swap.tex:22`). -/
theorem swapApproxCost_isBigO {a c b x y γ r : ℕ → ℕ}
    (hr : ∀ k, r k ≤ swapTruncRank (a k) (c k) (b k) (x k) (y k) (γ k)) :
    IsBigO (fun k ↦ lowRankCost (a k * x k) (b k * y k) (r k))
      (fun k ↦ (a k : ℝ) * (b k : ℝ) * (x k : ℝ) * (y k : ℝ) *
        (swapTruncRank (a k) (c k) (b k) (x k) (y k) (γ k) : ℝ)) := by
  refine isBigO_of_nonneg_le 1 zero_lt_one 0 (fun _ _ ↦ lowRankCost_nonneg _ _ _) (fun k _ ↦ ?_)
  have hrk : (r k : ℝ) ≤ swapTruncRank (a k) (c k) (b k) (x k) (y k) (γ k) :=
    Nat.cast_le.mpr (hr k)
  calc lowRankCost (a k * x k) (b k * y k) (r k)
      = (a k : ℝ) * (b k : ℝ) * (x k : ℝ) * (y k : ℝ) * (r k : ℝ) := by
        simp only [lowRankCost_def, Nat.cast_mul]; ring
    _ ≤ 1 * ((a k : ℝ) * (b k : ℝ) * (x k : ℝ) * (y k : ℝ) *
          (swapTruncRank (a k) (c k) (b k) (x k) (y k) (γ k) : ℝ)) := by rw [one_mul]; gcongr

/-! ### 4. `lem:same_cost` (`dm_appendix.tex:10-40`) -/

/-- Step cost of constructing `canonical_form_T(v, z)` from `canonical_form_T(u, v)` for
`u ∈ N(v) \ {z}` via contractions with non-orthogonal cores `R_u` followed by QR orthogonalization
along `E_T(v, z)` (`dm_appendix.tex:21-26`). -/
def canonFormStepCost (s_v : ℝ) (s_neighbors : List ℝ) (s_vz : ℝ) : ℝ :=
  (s_neighbors.map (fun s_u ↦ s_v * s_u)).sum + s_v * s_vz

/-- Step cost of constructing `density_matrix_T(v, z)` from `density_matrix_T(u, v)` for
`u ∈ N(v) \ {z}` by sequential contractions (`dm_appendix.tex:28-35`). -/
noncomputable def densityMatrixStepCost (s_v : ℝ) (s_neighbors : List ℝ) (s_vz : ℝ) : ℝ :=
  match s_neighbors with
  | [] => s_v * s_v / (s_v / s_vz)
  | [s_u] => s_v * s_u + s_v * s_vz
  | [s_u1, s_u2] => s_v * s_u1 + s_v * s_u2 + s_v * s_vz
  | _ => (s_neighbors.map (fun s_u ↦ s_v * s_u)).sum + s_v * s_vz

/-- **Lemma (`lem:same_cost`, `dm_appendix.tex:10-40`)**:
For every vertex degree `|N(v) \ {z}| ∈ {0, 1, 2}` in a binary embedding tree, forming
`canonical_form_T(v, z)` and forming `density_matrix_T(v, z)` incur the exact same step cost
`∑_{u ∈ N(v)} s(E_T(v)) s(E_T(u, v))`, and therefore share the same asymptotic complexity. -/
theorem same_cost_step_eq {s_v s_vz : ℝ} (hs_v : s_v ≠ 0) (hs_vz : s_vz ≠ 0)
    (s_neighbors : List ℝ) (hdeg : s_neighbors.length ≤ 2) :
    canonFormStepCost s_v s_neighbors s_vz =
      (s_neighbors.map (fun s_u ↦ s_v * s_u)).sum + s_v * s_vz ∧
    densityMatrixStepCost s_v s_neighbors s_vz =
      (s_neighbors.map (fun s_u ↦ s_v * s_u)).sum + s_v * s_vz := by
  refine ⟨rfl, ?_⟩
  rcases s_neighbors with _ | ⟨s_u1, _ | ⟨s_u2, _ | ⟨s_u3, rest⟩⟩⟩
  · simp only [densityMatrixStepCost, List.map_nil, List.sum_nil, zero_add]
    field_simp [hs_v, hs_vz]
  · simp [densityMatrixStepCost]
  · simp only [densityMatrixStepCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
  · simp at hdeg

theorem same_cost_step {s_v s_vz : ℕ → ℝ} (s_neighbors : ℕ → List ℝ)
    (hs_v : ∀ k, 0 < s_v k) (hs_vz : ∀ k, 0 < s_vz k)
    (hnonneg : ∀ k, ∀ x ∈ s_neighbors k, 0 ≤ x)
    (hdeg : ∀ k, (s_neighbors k).length ≤ 2) :
    IsTheta (fun k ↦ canonFormStepCost (s_v k) (s_neighbors k) (s_vz k))
      (fun k ↦ ((s_neighbors k).map (fun s_u ↦ s_v k * s_u)).sum + s_v k * s_vz k) ∧
    IsTheta (fun k ↦ densityMatrixStepCost (s_v k) (s_neighbors k) (s_vz k))
      (fun k ↦ ((s_neighbors k).map (fun s_u ↦ s_v k * s_u)).sum + s_v k * s_vz k) := by
  have hnonneg_sum : ∀ k,
      0 ≤ ((s_neighbors k).map (fun s_u ↦ s_v k * s_u)).sum + s_v k * s_vz k := fun k ↦
    add_nonneg (List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact mul_nonneg (hs_v k).le (hnonneg k x hx)) (mul_nonneg (hs_v k).le (hs_vz k).le)
  have heq : ∀ k,
      canonFormStepCost (s_v k) (s_neighbors k) (s_vz k) =
        ((s_neighbors k).map (fun s_u ↦ s_v k * s_u)).sum + s_v k * s_vz k ∧
      densityMatrixStepCost (s_v k) (s_neighbors k) (s_vz k) =
        ((s_neighbors k).map (fun s_u ↦ s_v k * s_u)).sum + s_v k * s_vz k :=
    fun k ↦ same_cost_step_eq (hs_v k).ne' (hs_vz k).ne' (s_neighbors k) (hdeg k)
  exact ⟨isTheta_of_eq (fun k ↦ (heq k).1) hnonneg_sum,
    isTheta_of_eq (fun k ↦ (heq k).2) hnonneg_sum⟩

private lemma edgeSide_child_subset_erase {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    {T : SimpleGraph V_T} (hT : T.IsTree) {v z c : V_T}
    (hvc : T.Adj v c) (hcz : c ≠ z) :
    T.edgeSide c v ⊆ (T.edgeSide v z).erase v := fun w hw ↦ by
  have hbridge : T.IsBridge s(c, v) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hvc.symm
  refine Finset.mem_erase.mpr ⟨fun h ↦ hbridge.notMem_edgeSide (h ▸ hw), ?_⟩
  obtain ⟨q⟩ := SimpleGraph.mem_edgeSide.mp hw
  have hwalk : ∀ {a b : V_T} (p : (T.deleteEdges {s(c, v)}).Walk a b),
      a ∈ T.edgeSide c v → a ∈ T.edgeSide v z → b ∈ T.edgeSide v z := by
    intro a b p; induction p with
    | nil => exact fun _ ha ↦ ha
    | @cons a d b had _ ih =>
      intro ha_cv ha_vz
      obtain ⟨had_adj, had_ne⟩ := SimpleGraph.deleteEdges_adj.mp had
      have hd_cv : d ∈ T.edgeSide c v := (had_adj.mem_edgeSide_iff had_ne).mp ha_cv
      refine ih hd_cv ((had_adj.mem_edgeSide_iff fun heq ↦ ?_).mp ha_vz)
      rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left v z) with rfl | rfl
      exacts [hbridge.notMem_edgeSide ha_cv, hbridge.notMem_edgeSide hd_cv]
  exact hwalk q (T.self_mem_edgeSide c v)
    ((hvc.mem_edgeSide_iff fun h ↦ hcz (Sym2.congr_right.mp h)).mp (T.self_mem_edgeSide v z))

private lemma edgeSide_card_lt_of_ne {V_T : Type*} [Fintype V_T]
    {T : SimpleGraph V_T} (hT : T.IsTree) {v z c : V_T}
    (hvc : T.Adj v c) (hcz : c ≠ z) :
    (T.edgeSide c v).card < (T.edgeSide v z).card := by
  classical
  exact lt_of_le_of_lt (Finset.card_le_card (edgeSide_child_subset_erase hT hvc hcz))
    (Finset.card_erase_lt_of_mem (T.self_mem_edgeSide v z))

/-- List of edge bond sizes `s_edge k ⟨s(v, u), hu⟩` for `u ∈ N(v) \ {z}`. -/
noncomputable def childEdgeSizes {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (s_edge : ℕ → T.edgeSet → ℝ)
    (v z : V_T) (k : ℕ) : List ℝ :=
  ((T.neighborFinset v).erase z).attach.toList.map fun u ↦
    s_edge k ⟨s(v, u.1), T.mem_edgeSet.mpr ((T.mem_neighborFinset v u.1).mp
      (Finset.mem_of_mem_erase u.2))⟩

private theorem childEdgeSizes_length_le {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    {T : SimpleGraph V_T} [DecidableRel T.Adj] (s_edge : ℕ → T.edgeSet → ℝ)
    {v z : V_T} (hdeg : T.degree v ≤ 3) (hvz : T.Adj v z) (k : ℕ) :
    (childEdgeSizes T s_edge v z k).length ≤ 2 := by
  simp only [childEdgeSizes, List.length_map, Finset.length_toList, Finset.card_attach]
  have hz : z ∈ T.neighborFinset v := (T.mem_neighborFinset v z).mpr hvz
  rw [Finset.card_erase_of_mem hz, T.card_neighborFinset_eq_degree]; omega

private theorem childEdgeSizes_nonneg {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    {T : SimpleGraph V_T} [DecidableRel T.Adj] {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_edge : ∀ k e, 0 < s_edge k e) (v z : V_T) (k : ℕ) :
    ∀ x ∈ childEdgeSizes T s_edge v z k, 0 ≤ x := by
  intro x hx; simp only [childEdgeSizes, List.mem_map, Finset.mem_toList] at hx
  rcases hx with ⟨_, _, rfl⟩; exact (hs_edge k _).le

private theorem canonFormStepCost_nonneg {s_v s_vz : ℝ} (hs_v : 0 ≤ s_v) (hs_vz : 0 ≤ s_vz)
    {s_neighbors : List ℝ} (hnonneg : ∀ x ∈ s_neighbors, 0 ≤ x) :
    0 ≤ canonFormStepCost s_v s_neighbors s_vz := by
  unfold canonFormStepCost
  refine add_nonneg (List.sum_nonneg fun y hy ↦ ?_) (mul_nonneg hs_v hs_vz)
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact mul_nonneg hs_v (hnonneg x hx)

private theorem densityMatrixStepCost_nonneg {s_v s_vz : ℝ} (hs_v : 0 ≤ s_v)
    (hs_vz : 0 ≤ s_vz) {s_neighbors : List ℝ} (hnonneg : ∀ x ∈ s_neighbors, 0 ≤ x) :
    0 ≤ densityMatrixStepCost s_v s_neighbors s_vz := by
  rcases s_neighbors with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, rest⟩⟩⟩ <;> simp only [densityMatrixStepCost]
  · positivity
  · have := hnonneg s₁ (by simp); positivity
  · have := hnonneg s₁ (by simp); have := hnonneg s₂ (by simp); positivity
  · refine add_nonneg (List.sum_nonneg fun y hy ↦ ?_) (mul_nonneg hs_v hs_vz)
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact mul_nonneg hs_v (hnonneg x hx)

private noncomputable def treeCostRec {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (step : ℝ → List ℝ → ℝ → ℝ) (s_vert : ℕ → V_T → ℝ) (s_edge : ℕ → T.edgeSet → ℝ)
    (v z : V_T) (hvz : T.Adj v z) (k : ℕ) : ℝ :=
  step (s_vert k v) (childEdgeSizes T s_edge v z k) (s_edge k ⟨s(v, z), hvz⟩) +
    ∑ u : {u : T.neighborSet v // u.1 ≠ z},
      treeCostRec T hT step s_vert s_edge u.1.1 v
        ((T.mem_neighborSet v u.1.1).mp u.1.2).symm k
termination_by (T.edgeSide v z).card
decreasing_by
  exact edgeSide_card_lt_of_ne hT ((T.mem_neighborSet v u.1.1).mp u.1.2) u.2

private theorem treeCostRec_eq {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (step : ℝ → List ℝ → ℝ → ℝ) (s_vert : ℕ → V_T → ℝ) (s_edge : ℕ → T.edgeSet → ℝ)
    (v z : V_T) (hvz : T.Adj v z) (k : ℕ) :
    treeCostRec T hT step s_vert s_edge v z hvz k =
      step (s_vert k v) (childEdgeSizes T s_edge v z k) (s_edge k ⟨s(v, z), hvz⟩) +
        ∑ u : {u : T.neighborSet v // u.1 ≠ z},
          treeCostRec T hT step s_vert s_edge u.1.1 v
            ((T.mem_neighborSet v u.1.1).mp u.1.2).symm k := by
  rw [treeCostRec]

private theorem treeCostRec_nonneg {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    {step : ℝ → List ℝ → ℝ → ℝ} {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (k : ℕ) (hstep : ∀ (v z : V_T) (hvz : T.Adj v z),
      0 ≤ step (s_vert k v) (childEdgeSizes T s_edge v z k) (s_edge k ⟨s(v, z), hvz⟩))
    (v z : V_T) (hvz : T.Adj v z) :
    0 ≤ treeCostRec T hT step s_vert s_edge v z hvz k := by
  suffices h : ∀ m (v z : V_T) (hvz : T.Adj v z), (T.edgeSide v z).card = m →
      0 ≤ treeCostRec T hT step s_vert s_edge v z hvz k from h _ v z hvz rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v z hvz hcard; rw [treeCostRec_eq]
    refine add_nonneg (hstep v z hvz) (Finset.sum_nonneg fun u _ ↦ ih _ ?_ u.1.1 v _ rfl)
    rw [← hcard]; exact edgeSide_card_lt_of_ne hT ((T.mem_neighborSet v u.1.1).mp u.1.2) u.2

/-- Recursive cost of forming `canonical_form_T(v, z)` across the entire `v`-branch
`T.edgeSide v z` (`lem:same_cost`, `dm_appendix.tex:19-26`). -/
noncomputable def canonFormTreeCost {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (s_vert : ℕ → V_T → ℝ) (s_edge : ℕ → T.edgeSet → ℝ)
    (v z : V_T) (hvz : T.Adj v z) (k : ℕ) : ℝ :=
  treeCostRec T hT canonFormStepCost s_vert s_edge v z hvz k

theorem canonFormTreeCost_eq {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (s_vert : ℕ → V_T → ℝ) (s_edge : ℕ → T.edgeSet → ℝ)
    (v z : V_T) (hvz : T.Adj v z) (k : ℕ) :
    canonFormTreeCost T hT s_vert s_edge v z hvz k =
      canonFormStepCost (s_vert k v) (childEdgeSizes T s_edge v z k) (s_edge k ⟨s(v, z), hvz⟩) +
        ∑ u : {u : T.neighborSet v // u.1 ≠ z},
          canonFormTreeCost T hT s_vert s_edge u.1.1 v
            ((T.mem_neighborSet v u.1.1).mp u.1.2).symm k :=
  treeCostRec_eq T hT canonFormStepCost s_vert s_edge v z hvz k

/-- Recursive cost of forming `density_matrix_T(v, z)` across the entire `v`-branch
`T.edgeSide v z` (`lem:same_cost`, `dm_appendix.tex:28-37`). -/
noncomputable def densityMatrixTreeCost {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (s_vert : ℕ → V_T → ℝ) (s_edge : ℕ → T.edgeSet → ℝ)
    (v z : V_T) (hvz : T.Adj v z) (k : ℕ) : ℝ :=
  treeCostRec T hT densityMatrixStepCost s_vert s_edge v z hvz k

theorem densityMatrixTreeCost_eq {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (s_vert : ℕ → V_T → ℝ) (s_edge : ℕ → T.edgeSet → ℝ)
    (v z : V_T) (hvz : T.Adj v z) (k : ℕ) :
    densityMatrixTreeCost T hT s_vert s_edge v z hvz k =
      densityMatrixStepCost (s_vert k v) (childEdgeSizes T s_edge v z k)
          (s_edge k ⟨s(v, z), hvz⟩) +
        ∑ u : {u : T.neighborSet v // u.1 ≠ z},
          densityMatrixTreeCost T hT s_vert s_edge u.1.1 v
            ((T.mem_neighborSet v u.1.1).mp u.1.2).symm k :=
  treeCostRec_eq T hT densityMatrixStepCost s_vert s_edge v z hvz k

private theorem canonFormTreeCost_nonneg {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_vert : ∀ k v, 0 < s_vert k v) (hs_edge : ∀ k e, 0 < s_edge k e)
    (v z : V_T) (hvz : T.Adj v z) (k : ℕ) :
    0 ≤ canonFormTreeCost T hT s_vert s_edge v z hvz k :=
  treeCostRec_nonneg T hT k (fun u w _ ↦ canonFormStepCost_nonneg (hs_vert k u).le
    (hs_edge k _).le (childEdgeSizes_nonneg hs_edge u w k)) v z hvz

private theorem densityMatrixTreeCost_nonneg {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_vert : ∀ k v, 0 < s_vert k v) (hs_edge : ∀ k e, 0 < s_edge k e)
    (v z : V_T) (hvz : T.Adj v z) (k : ℕ) :
    0 ≤ densityMatrixTreeCost T hT s_vert s_edge v z hvz k :=
  treeCostRec_nonneg T hT k (fun u w _ ↦ densityMatrixStepCost_nonneg (hs_vert k u).le
    (hs_edge k _).le (childEdgeSizes_nonneg hs_edge u w k)) v z hvz

/-- **Recursive Tree-Level Lemma (`lem:same_cost`, `dm_appendix.tex:10-40`)**:
For any finite binary embedding tree `T` (`T.degree v ≤ 3`) and any adjacent vertices `v, z`,
forming `canonical_form_T(v, z)` and forming `density_matrix_T(v, z)` recursively have the same
asymptotic computational complexity `Θ`. -/
theorem same_cost_tree {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ v : V_T, T.degree v ≤ 3)
    {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_vert : ∀ k v, 0 < s_vert k v) (hs_edge : ∀ k e, 0 < s_edge k e)
    (v z : V_T) (hvz : T.Adj v z) :
    IsTheta (canonFormTreeCost T hT s_vert s_edge v z hvz)
      (densityMatrixTreeCost T hT s_vert s_edge v z hvz) := by
  suffices h : ∀ m (v z : V_T) (hvz : T.Adj v z), (T.edgeSide v z).card = m →
      IsTheta (canonFormTreeCost T hT s_vert s_edge v z hvz)
        (densityMatrixTreeCost T hT s_vert s_edge v z hvz) from h _ v z hvz rfl
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v z hvz hcard
    have hstep_pair := same_cost_step (s_v := fun k ↦ s_vert k v)
      (s_vz := fun k ↦ s_edge k ⟨s(v, z), hvz⟩) (childEdgeSizes T s_edge v z)
      (fun k ↦ hs_vert k v) (fun k ↦ hs_edge k _)
      (fun k ↦ childEdgeSizes_nonneg hs_edge v z k)
      (fun k ↦ childEdgeSizes_length_le s_edge (hdeg v) hvz k)
    have hsum := isTheta_finset_sum_of_nonneg
      (Finset.univ : Finset {u : T.neighborSet v // u.1 ≠ z})
      (f := fun u ↦ canonFormTreeCost T hT s_vert s_edge u.1.1 v
        ((T.mem_neighborSet v u.1.1).mp u.1.2).symm)
      (g := fun u ↦ densityMatrixTreeCost T hT s_vert s_edge u.1.1 v
        ((T.mem_neighborSet v u.1.1).mp u.1.2).symm)
      (fun u _ k ↦ canonFormTreeCost_nonneg T hT hs_vert hs_edge _ _ _ k)
      (fun u _ k ↦ densityMatrixTreeCost_nonneg T hT hs_vert hs_edge _ _ _ k)
      (fun u _ ↦ ih _ (hcard ▸ edgeSide_card_lt_of_ne hT
        ((T.mem_neighborSet v u.1.1).mp u.1.2) u.2) u.1.1 v _ rfl)
    have hcomb := isTheta_add_of_nonneg
      (fun k ↦ canonFormStepCost_nonneg (hs_vert k v).le (hs_edge k _).le
        (childEdgeSizes_nonneg hs_edge v z k))
      (fun k ↦ Finset.sum_nonneg fun u _ ↦ canonFormTreeCost_nonneg T hT hs_vert hs_edge _ _ _ k)
      (fun k ↦ densityMatrixStepCost_nonneg (hs_vert k v).le (hs_edge k _).le
        (childEdgeSizes_nonneg hs_edge v z k))
      (fun k ↦ Finset.sum_nonneg fun u _ ↦
        densityMatrixTreeCost_nonneg T hT hs_vert hs_edge _ _ _ k)
      (hstep_pair.1.trans hstep_pair.2.symm) hsum
    rw [funext (canonFormTreeCost_eq T hT s_vert s_edge v z hvz),
      funext (densityMatrixTreeCost_eq T hT s_vert s_edge v z hvz)]
    exact hcomb

/-! ### 5. `lem:step_dm` (`dm_appendix.tex:43-55`) & `alg:dm` Line 102 Case-1 Erratum -/

/-- Direct density-matrix branch cost `a_v b_v^2 + a_v^2 b_v + lowRankCost a_v a_v r`
(`alg:dm` lines 103-104, `dm_appendix.tex:48-51`). -/
noncomputable def stepDmDirectCost (a_v b_v r : ℕ) : ℝ :=
  (a_v : ℝ) * (b_v : ℝ) ^ 2 + (a_v : ℝ) ^ 2 * (b_v : ℝ) + lowRankCost a_v a_v r

/-- QR-SVD branch cost `qrCost a_v b_v + b_v^3 + a_v b_v r` (`alg:dm` lines 107-111,
`dm_appendix.tex:54`). -/
noncomputable def stepDmQrSvdCost (a_v b_v r : ℕ) : ℝ :=
  qrCost a_v b_v + (b_v : ℝ) ^ 3 + (a_v : ℝ) * (b_v : ℝ) * (r : ℝ)

/-- Repaired `alg:dm` step cost branching on mode size `a_v ≤ b_v` (equivalently
`w(A_v) ≤ w(B_v)`). -/
noncomputable def stepDmRepairedCost (a_v b_v r : ℕ) : ℝ :=
  if a_v ≤ b_v then stepDmDirectCost a_v b_v r else stepDmQrSvdCost a_v b_v r

private theorem stepDmDirectCost_nonneg (a_v b_v r : ℕ) : 0 ≤ stepDmDirectCost a_v b_v r := by
  unfold stepDmDirectCost; have := lowRankCost_nonneg a_v a_v r; positivity

private theorem stepDmQrSvdCost_nonneg (a_v b_v r : ℕ) : 0 ≤ stepDmQrSvdCost a_v b_v r := by
  unfold stepDmQrSvdCost; have := qrCost_nonneg a_v b_v; positivity

private theorem stepDmRepairedCost_nonneg (a_v b_v r : ℕ) : 0 ≤ stepDmRepairedCost a_v b_v r := by
  unfold stepDmRepairedCost; split_ifs
  exacts [stepDmDirectCost_nonneg a_v b_v r, stepDmQrSvdCost_nonneg a_v b_v r]

/-- **Lemma (`lem:step_dm`, `dm_appendix.tex:43-55`)**:
For `r ≤ min(a_v, b_v)` with `a_v, b_v ≥ 1`:
1. When `a_v = O(b_v)`, the direct branch `stepDmDirectCost a_v b_v r` is `Θ(a_v b_v^2)`.
2. When `a_v = Ω(b_v)`, the QR-SVD branch `stepDmQrSvdCost a_v b_v r` is `Θ(a_v b_v^2)`. -/
theorem stepDm_branches_isTheta {a_v b_v r : ℕ → ℕ}
    (hb : ∀ k, 1 ≤ b_v k) (hr : ∀ k, r k ≤ min (a_v k) (b_v k)) :
    (IsBigO (fun k ↦ (a_v k : ℝ)) (fun k ↦ (b_v k : ℝ)) →
      IsTheta (fun k ↦ stepDmDirectCost (a_v k) (b_v k) (r k))
        (fun k ↦ (a_v k : ℝ) * (b_v k : ℝ) ^ 2)) ∧
    (IsOmega (fun k ↦ (a_v k : ℝ)) (fun k ↦ (b_v k : ℝ)) →
      IsTheta (fun k ↦ stepDmQrSvdCost (a_v k) (b_v k) (r k))
        (fun k ↦ (a_v k : ℝ) * (b_v k : ℝ) ^ 2)) := by
  constructor
  · rintro ⟨C, hC, N₀, hCa⟩
    refine ⟨isBigO_of_nonneg_le (1 + 2 * C) (by linarith) N₀
        (fun _ _ ↦ stepDmDirectCost_nonneg _ _ _) (fun k hk ↦ ?_),
      isBigO_of_nonneg_le 1 zero_lt_one 0 (fun _ _ ↦ by positivity) (fun k _ ↦ ?_)⟩
    · have ha0 : (0 : ℝ) ≤ a_v k := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ b_v k := Nat.cast_nonneg _
      have hak : (a_v k : ℝ) ≤ C * b_v k := by simpa [abs_of_nonneg ha0] using hCa k hk
      have hrk : (r k : ℝ) ≤ b_v k := Nat.cast_le.mpr (le_trans (hr k) (min_le_right _ _))
      have h1 : (a_v k : ℝ) ^ 2 * b_v k ≤ a_v k * (C * b_v k) * b_v k := by rw [sq]; gcongr
      have h2 : (a_v k : ℝ) * a_v k * r k ≤ a_v k * (C * b_v k) * b_v k := by gcongr
      simp only [stepDmDirectCost, lowRankCost_def]; linarith
    · simp only [stepDmDirectCost, lowRankCost_def, one_mul]
      linarith [show (0 : ℝ) ≤ (a_v k : ℝ) ^ 2 * b_v k + (a_v k : ℝ) * a_v k * r k by positivity]
  · rintro ⟨C, hC, N₀, hCb⟩
    let C' := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨isBigO_of_nonneg_le (2 + C') (by linarith) N₀
        (fun _ _ ↦ stepDmQrSvdCost_nonneg _ _ _) (fun k hk ↦ ?_),
      isBigO_of_nonneg_le C' hC'_pos N₀ (fun _ _ ↦ by positivity) (fun k hk ↦ ?_)⟩
    · have ha0 : (0 : ℝ) ≤ a_v k := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ b_v k := Nat.cast_nonneg _
      have hbk : (b_v k : ℝ) ≤ C' * a_v k := by
        simpa [abs_of_nonneg hb0] using
          le_trans (hCb k hk) (mul_le_mul_of_nonneg_right (le_max_left C 1) ha0)
      have hrk : (r k : ℝ) ≤ b_v k := Nat.cast_le.mpr (le_trans (hr k) (min_le_right _ _))
      have h1 : (a_v k : ℝ) * b_v k * min (a_v k : ℝ) (b_v k) ≤ a_v k * b_v k ^ 2 := by
        rw [sq, ← mul_assoc]; gcongr; exact min_le_right _ _
      have h2 : (b_v k : ℝ) ^ 3 ≤ C' * (a_v k * b_v k ^ 2) := by
        rw [show (b_v k : ℝ) ^ 3 = b_v k * b_v k ^ 2 by ring, ← mul_assoc]; gcongr
      have h3 : (a_v k : ℝ) * b_v k * r k ≤ a_v k * b_v k ^ 2 := by
        rw [sq, ← mul_assoc]; gcongr
      simp only [stepDmQrSvdCost, qrCost_def]; linarith
    · have ha0 : (0 : ℝ) ≤ a_v k := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ b_v k := Nat.cast_nonneg _
      have hbk : (b_v k : ℝ) ≤ C' * a_v k := by
        simpa [abs_of_nonneg hb0] using
          le_trans (hCb k hk) (mul_le_mul_of_nonneg_right (le_max_left C 1) ha0)
      have hmin_ge : (b_v k : ℝ) ≤ C' * min (a_v k : ℝ) (b_v k) := by
        rcases le_total (a_v k : ℝ) (b_v k) with hle | hle
        · rw [min_eq_left hle]; exact hbk
        · rw [min_eq_right hle]
          have hb1 : (1 : ℝ) ≤ b_v k := Nat.one_le_cast.mpr (hb k)
          nlinarith [le_max_right C 1]
      have hmul : (a_v k : ℝ) * b_v k ^ 2 ≤
          C' * ((a_v k : ℝ) * b_v k * min (a_v k : ℝ) (b_v k)) := by
        rw [sq, ← mul_assoc, mul_left_comm C']; gcongr
      simp only [stepDmQrSvdCost, qrCost_def]
      linarith [mul_nonneg hC'_pos.le
        (show (0 : ℝ) ≤ (b_v k : ℝ) ^ 3 + (a_v k : ℝ) * b_v k * r k by positivity)]

/-- **Case-1 Counterexample (`alg:dm` line 102, `densitymatrix.tex:102`)**:
With logarithmic edge weight `w(E) = log s(E)` (`definition.tex:7-8`), taking `b_v(k) = k` and
`a_v(k) = k^2` satisfies `w(A_v) = 2 w(B_v) = O(w(B_v))` (triggering the direct branch at
`alg:dm` line 102), yet the direct density-matrix cost is `Θ(k^5)` whereas `a_v b_v^2 = k^4`. -/
theorem alg_dm_line102_counterexample :
    let a_v : ℕ → ℕ := fun k ↦ k ^ 2
    let b_v : ℕ → ℕ := fun k ↦ k
    IsBigO (fun k ↦ Real.log (a_v k : ℝ)) (fun k ↦ Real.log (b_v k : ℝ)) ∧
      ¬ IsTheta (fun k ↦ stepDmDirectCost (a_v k) (b_v k) 1)
          (fun k ↦ (a_v k : ℝ) * (b_v k : ℝ) ^ 2) := by
  dsimp only
  refine ⟨⟨2, two_pos, 1, fun k hk ↦ ?_⟩,
    not_isTheta_of_pow_succ_le 4 (fun k ↦ ?_) (fun k ↦ ⟨by positivity, ?_⟩)⟩
  · dsimp only
    have hlog_nonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hk)
    have hlog_sq : Real.log ((k ^ 2 : ℕ) : ℝ) = 2 * Real.log (k : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlog_sq, abs_of_nonneg (mul_nonneg zero_le_two hlog_nonneg)]
  · simp only [stepDmDirectCost, lowRankCost_def, Nat.cast_pow, Nat.cast_one]
    ring_nf; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 4]
  · simp only [Nat.cast_pow]; ring_nf; exact le_rfl

/-- **Sharp Repair (`alg:dm` line 102, `densitymatrix.tex:102`)**:
Branching on mode size `a_v ≤ b_v` (equivalently `w(A_v) ≤ w(B_v)`) guarantees
`stepDmRepairedCost a_v b_v r = Θ(a_v b_v^2)` unconditionally for all `1 ≤ a_v, b_v` and
`r ≤ min(a_v, b_v)`. -/
theorem alg_dm_step_cost_repair {a_v b_v r : ℕ → ℕ}
    (ha : ∀ k, 1 ≤ a_v k) (hb : ∀ k, 1 ≤ b_v k)
    (hr : ∀ k, r k ≤ min (a_v k) (b_v k)) :
    (∀ k, Real.log (a_v k : ℝ) ≤ Real.log (b_v k : ℝ) ↔ a_v k ≤ b_v k) ∧
    IsTheta (fun k ↦ stepDmRepairedCost (a_v k) (b_v k) (r k))
      (fun k ↦ (a_v k : ℝ) * (b_v k : ℝ) ^ 2) := by
  refine ⟨fun k ↦ ?_, ⟨isBigO_of_nonneg_le 3 (by norm_num) 0
      (fun k _ ↦ stepDmRepairedCost_nonneg _ _ _) (fun k _ ↦ ?_),
    isBigO_of_nonneg_le 1 zero_lt_one 0 (fun _ _ ↦ by positivity) (fun k _ ↦ ?_)⟩⟩
  · rw [Real.log_le_log_iff (Nat.cast_pos.mpr (ha k)) (Nat.cast_pos.mpr (hb k)), Nat.cast_le]
  · unfold stepDmRepairedCost
    have ha0 : (0 : ℝ) ≤ a_v k := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ b_v k := Nat.cast_nonneg _
    have hrk : (r k : ℝ) ≤ b_v k := Nat.cast_le.mpr (le_trans (hr k) (min_le_right _ _))
    split_ifs with hle
    · have hak : (a_v k : ℝ) ≤ b_v k := Nat.cast_le.mpr hle
      have h1 : (a_v k : ℝ) ^ 2 * b_v k ≤ a_v k * b_v k ^ 2 := by rw [sq, sq, ← mul_assoc]; gcongr
      have h2 : (a_v k : ℝ) * a_v k * r k ≤ a_v k * b_v k ^ 2 := by rw [sq, ← mul_assoc]; gcongr
      simp only [stepDmDirectCost, lowRankCost_def]; linarith
    · have hbk : (b_v k : ℝ) ≤ a_v k := Nat.cast_le.mpr (Nat.le_of_not_le hle)
      have h1 : (a_v k : ℝ) * b_v k * min (a_v k : ℝ) (b_v k) ≤ a_v k * b_v k ^ 2 := by
        rw [sq, ← mul_assoc]; gcongr; exact min_le_right _ _
      have h2 : (b_v k : ℝ) ^ 3 ≤ a_v k * b_v k ^ 2 := by
        rw [show (b_v k : ℝ) ^ 3 = b_v k * b_v k ^ 2 by ring]; gcongr
      have h3 : (a_v k : ℝ) * b_v k * r k ≤ a_v k * b_v k ^ 2 := by rw [sq, ← mul_assoc]; gcongr
      simp only [stepDmQrSvdCost, qrCost_def]; linarith
  · unfold stepDmRepairedCost; split_ifs with hle
    · simp only [stepDmDirectCost, lowRankCost_def, one_mul]
      linarith [show (0 : ℝ) ≤ (a_v k : ℝ) ^ 2 * b_v k + (a_v k : ℝ) * a_v k * r k by positivity]
    · have hgt : (b_v k : ℝ) ≤ a_v k := Nat.cast_le.mpr (Nat.le_of_not_le hle)
      simp only [stepDmQrSvdCost, qrCost_def, min_eq_right hgt, one_mul]
      linarith [show (0 : ℝ) ≤ (b_v k : ℝ) ^ 3 + (a_v k : ℝ) * b_v k * r k by positivity,
        show (a_v k : ℝ) * b_v k * b_v k = a_v k * b_v k ^ 2 by ring]

/-! ### 6. `lem:same_cost_tree_approximation` (`dm_appendix.tex:73-102`) & `thm:upper_bound`
(`densitymatrix.tex:202-218`) -/

/-- Three-step per-vertex update cost of `alg:canonize` (`dm_appendix.tex:88-90, 99`):
forming `canonical_form_T(u, v)`, contracting `M_v` with `R_u` and performing rank-`r`
truncation, and absorbing `R̂_u` into `M_u`. -/
noncomputable def canonizeVertexCost (envCost absorbCost : ℝ) (a_v b_v r : ℕ) : ℝ :=
  envCost + ((a_v : ℝ) * (b_v : ℝ) ^ 2 + lowRankCost a_v b_v r) + absorbCost

/-- Three-step per-vertex update cost of `alg:dm` on pre-contracted tree partitions
(`dm_appendix.tex:93, 100-101`): forming `density_matrix_T(u, v)`, computing `U_v` and
`U_v^T M_v`, and absorbing `U_v^T M_v` into `M_u`. -/
noncomputable def treeDmVertexCost (envCost absorbCost : ℝ) (a_v b_v r : ℕ) : ℝ :=
  envCost + (stepDmRepairedCost a_v b_v r + (a_v : ℝ) * (b_v : ℝ) * (r : ℝ)) + absorbCost

private theorem canonizeVertexCost_nonneg {envCost absorbCost : ℝ}
    (henv : 0 ≤ envCost) (habsorb : 0 ≤ absorbCost) (a_v b_v r : ℕ) :
    0 ≤ canonizeVertexCost envCost absorbCost a_v b_v r := by
  unfold canonizeVertexCost; have := lowRankCost_nonneg a_v b_v r; positivity

private theorem treeDmVertexCost_nonneg {envCost absorbCost : ℝ}
    (henv : 0 ≤ envCost) (habsorb : 0 ≤ absorbCost) (a_v b_v r : ℕ) :
    0 ≤ treeDmVertexCost envCost absorbCost a_v b_v r := by
  unfold treeDmVertexCost; have := stepDmRepairedCost_nonneg a_v b_v r; positivity

/-- Recursive canonical-form environment cost `canonical_form_T(parent(v), v)` at vertex `v`
of a tree `T` rooted at `o` (`0` at `o`, `dm_appendix.tex:88`). -/
noncomputable def treeCanonEnvCost {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (s_vert : ℕ → V_T → ℝ) (s_edge : ℕ → T.edgeSet → ℝ) (o : V_T) (k : ℕ) (v : V_T) : ℝ :=
  if hv : v = o then 0
  else canonFormTreeCost T hT s_vert s_edge (hT.treeParent o v) v (hT.adj_treeParent hv) k

/-- Recursive density-matrix environment cost `density_matrix_T(parent(v), v)` at vertex `v` of a
tree `T` rooted at `o` (`0` at `o`, `dm_appendix.tex:93`). -/
noncomputable def treeDmEnvCost {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (s_vert : ℕ → V_T → ℝ) (s_edge : ℕ → T.edgeSet → ℝ) (o : V_T) (k : ℕ) (v : V_T) : ℝ :=
  if hv : v = o then 0
  else densityMatrixTreeCost T hT s_vert s_edge (hT.treeParent o v) v (hT.adj_treeParent hv) k

private theorem treeCanonEnvCost_nonneg {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_vert : ∀ k v, 0 < s_vert k v) (hs_edge : ∀ k e, 0 < s_edge k e)
    (o : V_T) (k : ℕ) (v : V_T) :
    0 ≤ treeCanonEnvCost T hT s_vert s_edge o k v := by
  by_cases hv : v = o
  · simp [treeCanonEnvCost, hv]
  · simp only [treeCanonEnvCost, hv, ↓reduceDIte]
    exact canonFormTreeCost_nonneg T hT hs_vert hs_edge _ _ _ k

private theorem treeDmEnvCost_nonneg {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_vert : ∀ k v, 0 < s_vert k v) (hs_edge : ∀ k e, 0 < s_edge k e)
    (o : V_T) (k : ℕ) (v : V_T) :
    0 ≤ treeDmEnvCost T hT s_vert s_edge o k v := by
  by_cases hv : v = o
  · simp [treeDmEnvCost, hv]
  · simp only [treeDmEnvCost, hv, ↓reduceDIte]
    exact densityMatrixTreeCost_nonneg T hT hs_vert hs_edge _ _ _ k

theorem treeDmEnvCost_isTheta_treeCanonEnvCost {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg : ∀ v : V_T, T.degree v ≤ 3)
    {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_vert : ∀ k v, 0 < s_vert k v) (hs_edge : ∀ k e, 0 < s_edge k e)
    (o v : V_T) :
    IsTheta (fun k ↦ treeDmEnvCost T hT s_vert s_edge o k v)
      (fun k ↦ treeCanonEnvCost T hT s_vert s_edge o k v) := by
  by_cases hv : v = o
  · simp only [treeDmEnvCost, treeCanonEnvCost, hv, ↓reduceDIte]
    exact isTheta_refl_of_nonneg (fun _ ↦ le_rfl)
  · simp only [treeDmEnvCost, treeCanonEnvCost, hv, ↓reduceDIte]
    exact (same_cost_tree T hT hdeg hs_vert hs_edge (hT.treeParent o v) v
      (hT.adj_treeParent hv)).symm

/-- **Lemma (`lem:same_cost_tree_approximation`, `dm_appendix.tex:73-102`)**:
On a binary embedding tree `T` (`T.degree v ≤ 3`) rooted at `o`, with positive vertex/edge
scaling `s_vert`, `s_edge` and rank cap `r_v ≤ min(a_v, b_v)`, the 3-step per-vertex update
costs of `alg:dm` and `alg:canonize` (using recursive environment costs `treeDmEnvCost` and
`treeCanonEnvCost` from `lem:same_cost`) are asymptotically equal at every vertex `v` and across
`V_T`. -/
theorem same_cost_tree_approximation {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree) (o : V_T)
    (hdeg : ∀ v : V_T, T.degree v ≤ 3)
    {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_vert : ∀ k v, 0 < s_vert k v) (hs_edge : ∀ k e, 0 < s_edge k e)
    {a_v b_v r : ℕ → V_T → ℕ}
    (ha : ∀ k v, 1 ≤ a_v k v) (hb : ∀ k v, 1 ≤ b_v k v)
    (hr : ∀ k v, r k v ≤ min (a_v k v) (b_v k v))
    {absorbCost : ℕ → V_T → ℝ} (habsorb : ∀ k v, 0 ≤ absorbCost k v) :
    (∀ v, IsTheta
      (fun k ↦ treeDmVertexCost (treeDmEnvCost T hT s_vert s_edge o k v)
        (absorbCost k v) (a_v k v) (b_v k v) (r k v))
      (fun k ↦ canonizeVertexCost (treeCanonEnvCost T hT s_vert s_edge o k v)
        (absorbCost k v) (a_v k v) (b_v k v) (r k v))) ∧
    IsTheta
      (fun k ↦ ∑ v : V_T,
        treeDmVertexCost (treeDmEnvCost T hT s_vert s_edge o k v)
          (absorbCost k v) (a_v k v) (b_v k v) (r k v))
      (fun k ↦ ∑ v : V_T,
        canonizeVertexCost (treeCanonEnvCost T hT s_vert s_edge o k v)
          (absorbCost k v) (a_v k v) (b_v k v) (r k v)) := by
  have hv : ∀ v, IsTheta
      (fun k ↦ treeDmVertexCost (treeDmEnvCost T hT s_vert s_edge o k v)
        (absorbCost k v) (a_v k v) (b_v k v) (r k v))
      (fun k ↦ canonizeVertexCost (treeCanonEnvCost T hT s_vert s_edge o k v)
        (absorbCost k v) (a_v k v) (b_v k v) (r k v)) := fun v ↦ by
    have hmul_sub : IsBigO (fun k ↦ (a_v k v : ℝ) * (b_v k v : ℝ) * (r k v : ℝ))
        (fun k ↦ (a_v k v : ℝ) * (b_v k v : ℝ) ^ 2) :=
      isBigO_of_nonneg_le 1 zero_lt_one 0 (fun _ _ ↦ by positivity) (fun k _ ↦ by
        have hrk : (r k v : ℝ) ≤ b_v k v :=
          Nat.cast_le.mpr (le_trans (hr k v) (min_le_right _ _))
        rw [one_mul, sq, ← mul_assoc]; gcongr)
    have hs2_dm := isTheta_add_dominated (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (alg_dm_step_cost_repair (fun k ↦ ha k v) (fun k ↦ hb k v) (fun k ↦ hr k v)).2 hmul_sub
    have hs2_can : IsTheta
        (fun k ↦ (a_v k v : ℝ) * (b_v k v : ℝ) ^ 2 + lowRankCost (a_v k v) (b_v k v) (r k v))
        (fun k ↦ (a_v k v : ℝ) * (b_v k v : ℝ) ^ 2) := by
      simpa only [lowRankCost_def] using isTheta_add_dominated (fun _ ↦ by positivity)
        (fun _ ↦ by positivity) (isTheta_refl_of_nonneg (fun _ ↦ by positivity)) hmul_sub
    have h12 := isTheta_add_of_nonneg
      (fun k ↦ treeDmEnvCost_nonneg T hT hs_vert hs_edge o k v)
      (fun k ↦ add_nonneg (stepDmRepairedCost_nonneg _ _ _) (by positivity))
      (fun k ↦ treeCanonEnvCost_nonneg T hT hs_vert hs_edge o k v)
      (fun k ↦ add_nonneg (by positivity) (lowRankCost_nonneg _ _ _))
      (treeDmEnvCost_isTheta_treeCanonEnvCost T hT hdeg hs_vert hs_edge o v)
      (hs2_dm.trans hs2_can.symm)
    exact isTheta_add_of_nonneg
      (fun k ↦ add_nonneg (treeDmEnvCost_nonneg T hT hs_vert hs_edge o k v)
        (add_nonneg (stepDmRepairedCost_nonneg _ _ _) (by positivity)))
      (habsorb · v)
      (fun k ↦ add_nonneg (treeCanonEnvCost_nonneg T hT hs_vert hs_edge o k v)
        (add_nonneg (by positivity) (lowRankCost_nonneg _ _ _)))
      (habsorb · v) h12 (isTheta_refl_of_nonneg (habsorb · v))
  refine ⟨hv, isTheta_finset_sum_of_nonneg Finset.univ
    (fun v _ k ↦ treeDmVertexCost_nonneg
      (treeDmEnvCost_nonneg T hT hs_vert hs_edge o k v) (habsorb k v) _ _ _)
    (fun v _ k ↦ canonizeVertexCost_nonneg
      (treeCanonEnvCost_nonneg T hT hs_vert hs_edge o k v) (habsorb k v) _ _ _)
    (fun v _ ↦ hv v)⟩

/-- Candidate contraction path at a vertex step `v` of `alg:dm` (`densitymatrix.tex:188,
210-214`): either `.precontractFirst` (contracting `T(v)` into `M_v` first, then performing the
tree density-matrix step along `\eqref{eq:dm_cache}`), or `.interleaved cost hnonneg`. -/
inductive DmContractionPath : Type
  | precontractFirst : DmContractionPath
  | interleaved (cost : ℝ) (hnonneg : 0 ≤ cost) : DmContractionPath

/-- Computational cost of a `DmContractionPath` given partition pre-contraction cost
`precontract` and tree-level density-matrix step cost `treeDm`. -/
def DmContractionPath.cost (precontract treeDm : ℝ) : DmContractionPath → ℝ
  | .precontractFirst => precontract + treeDm
  | .interleaved c _ => c

@[simp] theorem DmContractionPath.cost_precontractFirst (precontract treeDm : ℝ) :
    DmContractionPath.cost precontract treeDm .precontractFirst = precontract + treeDm := by
  simp only [DmContractionPath.cost]

@[simp] theorem DmContractionPath.cost_interleaved (precontract treeDm c : ℝ) (hc : 0 ≤ c) :
    DmContractionPath.cost precontract treeDm (.interleaved c hc) = c := by
  simp only [DmContractionPath.cost]

/-- Admissible family of contraction paths considered at a vertex step of `alg:dm`
(`densitymatrix.tex:188, 210-214`), always containing `.precontractFirst`. -/
@[ext]
structure DmStepContractionPaths where
  /-- Set of valid contraction paths at this step. -/
  paths : Set DmContractionPath
  /-- Pre-contracting `T(v)` into `M_v` first and then following `\eqref{eq:dm_cache}` is always
  a valid contraction path (`densitymatrix.tex:210-211`). -/
  precontract_mem : DmContractionPath.precontractFirst ∈ paths

/-- Set of candidate costs induced by `P : DmStepContractionPaths` at `(precontract, treeDm)`. -/
def DmStepContractionPaths.pathCosts (P : DmStepContractionPaths)
    (precontract treeDm : ℝ) : Set ℝ :=
  DmContractionPath.cost precontract treeDm '' P.paths

/-- Optimal contraction path cost over `P : DmStepContractionPaths`, defined as the infimum of
costs over all candidate paths in `P` (`densitymatrix.tex:188, 211`). -/
noncomputable def optStepDmCost (precontract treeDm : ℝ)
    (P : DmStepContractionPaths) : ℝ :=
  sInf (P.pathCosts precontract treeDm)

private theorem dmPathCosts_nonempty (P : DmStepContractionPaths) (precontract treeDm : ℝ) :
    (P.pathCosts precontract treeDm).Nonempty :=
  ⟨precontract + treeDm, .precontractFirst, P.precontract_mem, by simp⟩

private theorem dmPathCosts_nonneg (P : DmStepContractionPaths) {precontract treeDm : ℝ}
    (hpre : 0 ≤ precontract) (htree : 0 ≤ treeDm) :
    ∀ c ∈ P.pathCosts precontract treeDm, 0 ≤ c := by
  rintro c ⟨p, _, rfl⟩
  cases p with
  | precontractFirst =>
    simpa only [DmContractionPath.cost_precontractFirst] using add_nonneg hpre htree
  | interleaved cost hcost =>
    simpa only [DmContractionPath.cost_interleaved] using hcost

theorem optStepDmCost_nonneg (P : DmStepContractionPaths) {precontract treeDm : ℝ}
    (hpre : 0 ≤ precontract) (htree : 0 ≤ treeDm) :
    0 ≤ optStepDmCost precontract treeDm P :=
  le_csInf (dmPathCosts_nonempty P precontract treeDm) (dmPathCosts_nonneg P hpre htree)

theorem optStepDmCost_le_precontract (P : DmStepContractionPaths) {precontract treeDm : ℝ}
    (hpre : 0 ≤ precontract) (htree : 0 ≤ treeDm) :
    optStepDmCost precontract treeDm P ≤ precontract + treeDm :=
  csInf_le ⟨0, fun _ hc ↦ dmPathCosts_nonneg P hpre htree _ hc⟩
    ⟨.precontractFirst, P.precontract_mem, by simp⟩

/-- **Theorem (`thm:upper_bound`, `densitymatrix.tex:202-218`)**:
For any binary embedding tree `T = (V_T, E_T)` (`T.degree v ≤ 3`) rooted at `o`, since
contracting each partition `T(v)` into `M_v` prior to the density-matrix contractions is always an
admissible contraction path (`P.precontract_mem`), the optimal `alg:dm` cost `∑ v, optStepDmCost`
is asymptotically upper-bounded by the total canonicalization-based cost
`∑ v, (precontractCost + canonizeVertexCost)`. -/
theorem dm_upper_bound {V_T : Type*} [Fintype V_T] [DecidableEq V_T]
    (T : SimpleGraph V_T) [DecidableRel T.Adj] (hT : T.IsTree) (o : V_T)
    (hdeg : ∀ v : V_T, T.degree v ≤ 3)
    {s_vert : ℕ → V_T → ℝ} {s_edge : ℕ → T.edgeSet → ℝ}
    (hs_vert : ∀ k v, 0 < s_vert k v) (hs_edge : ∀ k e, 0 < s_edge k e)
    {a_v b_v r : ℕ → V_T → ℕ}
    (ha : ∀ k v, 1 ≤ a_v k v) (hb : ∀ k v, 1 ≤ b_v k v)
    (hr : ∀ k v, r k v ≤ min (a_v k v) (b_v k v))
    {precontractCost absorbCost : ℕ → V_T → ℝ}
    (hpre : ∀ k v, 0 ≤ precontractCost k v) (habsorb : ∀ k v, 0 ≤ absorbCost k v)
    (paths : ℕ → V_T → DmStepContractionPaths) :
    IsBigO
      (fun k ↦ ∑ v : V_T, optStepDmCost (precontractCost k v)
        (treeDmVertexCost (treeDmEnvCost T hT s_vert s_edge o k v)
          (absorbCost k v) (a_v k v) (b_v k v) (r k v))
        (paths k v))
      (fun k ↦ ∑ v : V_T, (precontractCost k v +
        canonizeVertexCost (treeCanonEnvCost T hT s_vert s_edge o k v)
          (absorbCost k v) (a_v k v) (b_v k v) (r k v))) := by
  let dmV k v := treeDmVertexCost (treeDmEnvCost T hT s_vert s_edge o k v)
    (absorbCost k v) (a_v k v) (b_v k v) (r k v)
  let canV k v := canonizeVertexCost (treeCanonEnvCost T hT s_vert s_edge o k v)
    (absorbCost k v) (a_v k v) (b_v k v) (r k v)
  let preSum k := ∑ v : V_T, precontractCost k v
  have hpre0 : ∀ k, 0 ≤ preSum k := fun k ↦ Finset.sum_nonneg fun v _ ↦ hpre k v
  have hdm0 : ∀ k v, 0 ≤ dmV k v := fun k v ↦
    treeDmVertexCost_nonneg (treeDmEnvCost_nonneg T hT hs_vert hs_edge o k v) (habsorb k v) _ _ _
  have hcan0 : ∀ k v, 0 ≤ canV k v := fun k v ↦
    canonizeVertexCost_nonneg (treeCanonEnvCost_nonneg T hT hs_vert hs_edge o k v)
      (habsorb k v) _ _ _
  have hboth := isTheta_add_of_nonneg hpre0 (fun k ↦ Finset.sum_nonneg fun v _ ↦ hdm0 k v)
    hpre0 (fun k ↦ Finset.sum_nonneg fun v _ ↦ hcan0 k v) (isTheta_refl_of_nonneg hpre0)
    (same_cost_tree_approximation T hT o hdeg hs_vert hs_edge ha hb hr habsorb).2
  refine isBigO_trans (isBigO_of_nonneg_le 1 zero_lt_one 0
      (fun k _ ↦ Finset.sum_nonneg fun v _ ↦ optStepDmCost_nonneg (paths k v) (hpre k v) (hdm0 k v))
      (fun k _ ↦ by
        rw [one_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun v _ ↦
          optStepDmCost_le_precontract (paths k v) (hpre k v) (hdm0 k v)))
    (isBigO_trans hboth.1 (isBigO_of_nonneg_le 1 zero_lt_one 0
      (fun k _ ↦ add_nonneg (hpre0 k) (Finset.sum_nonneg fun v _ ↦ hcan0 k v))
      (fun k _ ↦ by rw [one_mul, Finset.sum_add_distrib])))

/-- Unconditional non-degenerate witness on `SimpleGraph.pathGraph 3` (with root `0` and a
strictly cheaper interleaved path at vertex `1`) instantiating `same_cost_tree`,
`same_cost_tree_approximation`, `optStepDmCost`, and `dm_upper_bound`. -/
theorem dm_upper_bound_witness :
    let T := SimpleGraph.pathGraph 3
    let hT : T.IsTree := SimpleGraph.isTree_pathGraph_add_one 2
    let s_vert : ℕ → Fin 3 → ℝ := fun k _ ↦ (k : ℝ) + 2
    let s_edge : ℕ → T.edgeSet → ℝ := fun k _ ↦ (k : ℝ) + 1
    let a_v : ℕ → Fin 3 → ℕ := fun k _ ↦ k + 2
    let b_v : ℕ → Fin 3 → ℕ := fun k _ ↦ k + 1
    let r : ℕ → Fin 3 → ℕ := fun k _ ↦ k + 1
    let precontractCost : ℕ → Fin 3 → ℝ := fun k _ ↦ ((k : ℝ) + 1) ^ 3
    let absorbCost : ℕ → Fin 3 → ℝ := fun k _ ↦ ((k : ℝ) + 1) ^ 2
    let paths : ℕ → Fin 3 → DmStepContractionPaths := fun k v ↦
      if v = 1 then
        ⟨{.precontractFirst, .interleaved (((k : ℝ) + 1) ^ 2) (by positivity)}, by simp⟩
      else ⟨{.precontractFirst}, rfl⟩
    let h12 : T.Adj 1 2 := by simp [T, SimpleGraph.pathGraph_adj]
    IsTheta (canonFormTreeCost T hT s_vert s_edge 1 2 h12)
      (densityMatrixTreeCost T hT s_vert s_edge 1 2 h12) ∧
    (∀ k, optStepDmCost (precontractCost k 1)
        (treeDmVertexCost (treeDmEnvCost T hT s_vert s_edge 0 k 1)
          (absorbCost k 1) (a_v k 1) (b_v k 1) (r k 1))
        (paths k 1) ≤ ((k : ℝ) + 1) ^ 2 ∧
      ((k : ℝ) + 1) ^ 2 < precontractCost k 1 +
        treeDmVertexCost (treeDmEnvCost T hT s_vert s_edge 0 k 1)
          (absorbCost k 1) (a_v k 1) (b_v k 1) (r k 1)) ∧
    IsBigO
      (fun k ↦ ∑ v : Fin 3, optStepDmCost (precontractCost k v)
        (treeDmVertexCost (treeDmEnvCost T hT s_vert s_edge 0 k v)
          (absorbCost k v) (a_v k v) (b_v k v) (r k v))
        (paths k v))
      (fun k ↦ ∑ v : Fin 3, (precontractCost k v +
        canonizeVertexCost (treeCanonEnvCost T hT s_vert s_edge 0 k v)
          (absorbCost k v) (a_v k v) (b_v k v) (r k v))) := by
  intro T hT s_vert s_edge a_v b_v r precontractCost absorbCost paths h12
  have hdeg : ∀ v : Fin 3, T.degree v ≤ 3 := fun v ↦ by
    have hlt := T.degree_lt_card_verts v; simp only [Fintype.card_fin] at hlt; omega
  have hs_vert : ∀ k v, 0 < s_vert k v := fun k _ ↦ by positivity
  have hs_edge : ∀ k e, 0 < s_edge k e := fun k _ ↦ by positivity
  have ha : ∀ k v, 1 ≤ a_v k v := fun k _ ↦ by dsimp [a_v]; omega
  have hb : ∀ k v, 1 ≤ b_v k v := fun k _ ↦ by dsimp [b_v]; omega
  have hr : ∀ k v, r k v ≤ min (a_v k v) (b_v k v) := fun k _ ↦ by simp [a_v, b_v, r]
  have hpre : ∀ k v, 0 ≤ precontractCost k v := fun k _ ↦ by positivity
  have habsorb : ∀ k v, 0 ≤ absorbCost k v := fun k _ ↦ by positivity
  refine ⟨same_cost_tree T hT hdeg hs_vert hs_edge 1 2 h12, fun k ↦ ⟨?_, ?_⟩,
    dm_upper_bound T hT 0 hdeg hs_vert hs_edge ha hb hr hpre habsorb paths⟩
  · exact csInf_le ⟨0, fun _ hc ↦ dmPathCosts_nonneg (paths k 1) (hpre k 1)
      (treeDmVertexCost_nonneg (treeDmEnvCost_nonneg T hT hs_vert hs_edge 0 k 1)
        (habsorb k 1) _ _ _) _ hc⟩
      ⟨.interleaved (((k : ℝ) + 1) ^ 2) (by positivity), by simp [paths], by simp⟩
  · have henv0 := treeDmEnvCost_nonneg T hT hs_vert hs_edge 0 k 1
    have hstep0 := stepDmRepairedCost_nonneg (a_v k 1) (b_v k 1) (r k 1)
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
    have hprod : (0 : ℝ) ≤ (a_v k 1 : ℝ) * (b_v k 1 : ℝ) * (r k 1 : ℝ) := by positivity
    simp only [treeDmVertexCost]
    dsimp only [precontractCost, absorbCost]
    linarith

end Papers.arxiv_2406_09769
