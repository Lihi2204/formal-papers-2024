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

public import PaperLib.Optimization.LinearProgramming.MixedForm
public import Papers.arxiv_2406_06152.Defs

/-!
# $M^\natural$-Concave Functions and Inverse LP Formulation (`arXiv:2406.06152`, Sections 2.4 & 3.3)

Formalizes $M^\natural$-concave functions, their local inequality and maximizer-set
characterizations (Section 2.4), and the polynomial-time linear programming formulation for
`Inverse-M^\natural-concave-Function` under the $\ell_1$- and $\ell_\infty$-norms (Section 3.3):

- **Section 2.4**:
  - General $n$-dimensional and bivariate $M^\natural$-concavity (`IsMNaturalConcaveOn`,
    `IsMNaturalConcave`).
  - **Proposition 2.2** (`prop:MN_concave_function_ineq_characterization`): a bivariate function
    $f : T_\Phi \to \mathbb{R}$ is $M^\natural$-concave if and only if the three local inequalities
    hold for all $(k, h) \in T_{\Phi - 2}$.
  - Maximizer sets $D_f(p) \subseteq T_\Phi$ (`maximizerFinset`, `maximizerSet`), $M^\natural$-
    convexity of $D_f(p)$ for every $p \in \mathbb{R}^2$, the family of two-dimensional maximizer
    sets $\mathcal{D}_f$ (`twoDimMaximizerFamily`), and uniqueness of the slope vector $p \in
    \mathbb{R}^2$ for any two-dimensional maximizer set $D \in \mathcal{D}_f$
    (`unique_slope_of_twoDimMaximizer`).
- **Section 3.3**:
  - `Inverse-M^\natural-concave-Function` optimization problem (`IsInverseMNaturalOptimalL1`,
    `IsInverseMNaturalOptimalLinf`).
  - **Theorem 3.5** (`thm:LP_MN_function`): formulation of `Inverse-M^\natural-concave-Function` as
    a linear program on `LinearProgramming.IsMixedLPPrimalFeasible` and
    `LinearProgramming.IsMixedLPPrimalOptimal` for both the $\ell_1$- and $\ell_\infty$-norm
    objectives, with variable and constraint count bounds ($|T_\Phi|$ base variables and
    $3|T_{\Phi - 2}|$ base constraints, increased by at most $|T_\Phi|$ variables and $2|T_\Phi|$
    constraints), exact optimality equivalence, and existence of optimal solutions.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_06152

/-! ### Section 2.4: $M^\natural$-Concave Functions and Proposition 2.2 -/

/-- Exchange property ($\mathrm{M}^\natural\text{-EXC}$) defining an $M^\natural$-concave function
$f : S \to \mathbb{R}$ on an effective domain $S \subseteq \mathbb{Z}^n$ (Section 2.4, line 243):
for every $x, y \in S$ and $i \in \mathrm{supp}^+(x - y)$, there exists
$j \in \mathrm{supp}^-(x - y) \cup \{0\}$ such that $x - \chi_i + \chi_j \in S$,
$y + \chi_i - \chi_j \in S$, and
$f(x) + f(y) \le f(x - \chi_i + \chi_j) + f(y + \chi_i - \chi_j)$. -/
def IsMNaturalConcaveOn {n : ℕ} (S : Set (Fin n → ℤ)) (f : (Fin n → ℤ) → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ suppPos (x - y),
    ∃ j : Option (Fin n),
      (∀ k, j = some k → k ∈ suppNeg (x - y)) ∧
      (x - charVec (some i) + charVec j) ∈ S ∧
      (y + charVec (some i) - charVec j) ∈ S ∧
      f x + f y ≤ f (x - charVec (some i) + charVec j) + f (y + charVec (some i) - charVec j)

lemma isMNaturalConcaveOn_def {n : ℕ} (S : Set (Fin n → ℤ)) (f : (Fin n → ℤ) → ℝ) :
    IsMNaturalConcaveOn S f =
      (∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ suppPos (x - y),
        ∃ j : Option (Fin n),
          (∀ k, j = some k → k ∈ suppNeg (x - y)) ∧
          (x - charVec (some i) + charVec j) ∈ S ∧
          (y + charVec (some i) - charVec j) ∈ S ∧
          f x + f y ≤
            f (x - charVec (some i) + charVec j) + f (y + charVec (some i) - charVec j)) := by rfl

/-- The effective domain of any $M^\natural$-concave function is an $M^\natural$-convex set. -/
theorem IsMNaturalConcaveOn.isMNaturalConvexSet {n : ℕ} {S : Set (Fin n → ℤ)}
    {f : (Fin n → ℤ) → ℝ} (hf : IsMNaturalConcaveOn S f) : IsMNaturalConvexSet S := by
  rw [isMNaturalConvexSet_def]
  intro x hx y hy i hi
  obtain ⟨j, hj, hx', hy', _⟩ := hf x hx y hy i hi
  exact ⟨j, hj, hx', hy'⟩

/-- Bivariate $M^\natural$-concavity of $f : T_\Phi \to \mathbb{R}$ (extended by $-\infty$ outside
$T_\Phi$, Section 2.4, line 250). -/
def IsMNaturalConcave (Φ : ℤ) (f : ℤ × ℤ → ℝ) : Prop :=
  (∀ x ∈ triangleGrid Φ, ∀ y ∈ triangleGrid Φ, y.1 < x.1 →
    ((x.1 - 1, x.2) ∈ triangleGrid Φ ∧ (y.1 + 1, y.2) ∈ triangleGrid Φ ∧
      f x + f y ≤ f (x.1 - 1, x.2) + f (y.1 + 1, y.2)) ∨
    (x.2 < y.2 ∧ (x.1 - 1, x.2 + 1) ∈ triangleGrid Φ ∧ (y.1 + 1, y.2 - 1) ∈ triangleGrid Φ ∧
      f x + f y ≤ f (x.1 - 1, x.2 + 1) + f (y.1 + 1, y.2 - 1))) ∧
  (∀ x ∈ triangleGrid Φ, ∀ y ∈ triangleGrid Φ, y.2 < x.2 →
    ((x.1, x.2 - 1) ∈ triangleGrid Φ ∧ (y.1, y.2 + 1) ∈ triangleGrid Φ ∧
      f x + f y ≤ f (x.1, x.2 - 1) + f (y.1, y.2 + 1)) ∨
    (x.1 < y.1 ∧ (x.1 + 1, x.2 - 1) ∈ triangleGrid Φ ∧ (y.1 - 1, y.2 + 1) ∈ triangleGrid Φ ∧
      f x + f y ≤ f (x.1 + 1, x.2 - 1) + f (y.1 - 1, y.2 + 1)))

lemma isMNaturalConcave_def (Φ : ℤ) (f : ℤ × ℤ → ℝ) :
    IsMNaturalConcave Φ f =
      ((∀ x ∈ triangleGrid Φ, ∀ y ∈ triangleGrid Φ, y.1 < x.1 →
        ((x.1 - 1, x.2) ∈ triangleGrid Φ ∧ (y.1 + 1, y.2) ∈ triangleGrid Φ ∧
          f x + f y ≤ f (x.1 - 1, x.2) + f (y.1 + 1, y.2)) ∨
        (x.2 < y.2 ∧ (x.1 - 1, x.2 + 1) ∈ triangleGrid Φ ∧
          (y.1 + 1, y.2 - 1) ∈ triangleGrid Φ ∧
          f x + f y ≤ f (x.1 - 1, x.2 + 1) + f (y.1 + 1, y.2 - 1))) ∧
      (∀ x ∈ triangleGrid Φ, ∀ y ∈ triangleGrid Φ, y.2 < x.2 →
        ((x.1, x.2 - 1) ∈ triangleGrid Φ ∧ (y.1, y.2 + 1) ∈ triangleGrid Φ ∧
          f x + f y ≤ f (x.1, x.2 - 1) + f (y.1, y.2 + 1)) ∨
        (x.1 < y.1 ∧ (x.1 + 1, x.2 - 1) ∈ triangleGrid Φ ∧
          (y.1 - 1, y.2 + 1) ∈ triangleGrid Φ ∧
          f x + f y ≤ f (x.1 + 1, x.2 - 1) + f (y.1 - 1, y.2 + 1)))) := by rfl

/-- Equivalence between `IsMNaturalConcave Φ f` and the general $n$-dimensional definition
`IsMNaturalConcaveOn` on $T_\Phi \subseteq \mathbb{Z}^2$. -/
theorem isMNaturalConcave_iff_isMNaturalConcaveOn (Φ : ℤ) (f : ℤ × ℤ → ℝ) :
    IsMNaturalConcave Φ f ↔
      IsMNaturalConcaveOn (vec2EquivProd ⁻¹' triangleSet Φ) (f ∘ vec2EquivProd) := by
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  constructor
  · rintro ⟨h1, h2⟩ x hx y hy i hi
    have hx' : vec2EquivProd x ∈ triangleGrid Φ := by
      rw [mem_triangleGrid_iff]; simpa using hx
    have hy' : vec2EquivProd y ∈ triangleGrid Φ := by
      rw [mem_triangleGrid_iff]; simpa using hy
    rw [mem_suppPos_iff, Pi.sub_apply, sub_pos] at hi
    rcases hfin2 i with rfl | rfl
    · rcases h1 (vec2EquivProd x) hx' (vec2EquivProd y) hy' (by simpa using hi) with
        ⟨hx1, hy1, hle⟩ | ⟨hlt, hx1, hy1, hle⟩
      · refine ⟨none, by simp, ?_, ?_, ?_⟩
        · rw [mem_triangleGrid_iff] at hx1; simpa using hx1
        · rw [mem_triangleGrid_iff] at hy1; simpa using hy1
        · simpa using hle
      · refine ⟨some 1, ?_, ?_, ?_, ?_⟩
        · intro k hk; cases hk; rw [mem_suppNeg_iff, Pi.sub_apply, sub_neg]; simpa using hlt
        · rw [mem_triangleGrid_iff] at hx1; simpa using hx1
        · rw [mem_triangleGrid_iff] at hy1; simpa using hy1
        · simpa using hle
    · rcases h2 (vec2EquivProd x) hx' (vec2EquivProd y) hy' (by simpa using hi) with
        ⟨hx1, hy1, hle⟩ | ⟨hlt, hx1, hy1, hle⟩
      · refine ⟨none, by simp, ?_, ?_, ?_⟩
        · rw [mem_triangleGrid_iff] at hx1; simpa using hx1
        · rw [mem_triangleGrid_iff] at hy1; simpa using hy1
        · simpa using hle
      · refine ⟨some 0, ?_, ?_, ?_, ?_⟩
        · intro k hk; cases hk; rw [mem_suppNeg_iff, Pi.sub_apply, sub_neg]; simpa using hlt
        · rw [mem_triangleGrid_iff] at hx1; simpa using hx1
        · rw [mem_triangleGrid_iff] at hy1; simpa using hy1
        · simpa using hle
  · intro h
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · have hx' : vec2EquivProd.symm x ∈ vec2EquivProd ⁻¹' triangleSet Φ := by
        simpa using (mem_triangleGrid_iff.mp hx)
      have hy' : vec2EquivProd.symm y ∈ vec2EquivProd ⁻¹' triangleSet Φ := by
        simpa using (mem_triangleGrid_iff.mp hy)
      have hi : (0 : Fin 2) ∈ suppPos (vec2EquivProd.symm x - vec2EquivProd.symm y) := by
        rw [mem_suppPos_iff, Pi.sub_apply, sub_pos]; simpa using hxy
      obtain ⟨j, hj, hx1, hy1, hle⟩ := h _ hx' _ hy' 0 hi
      cases j with
      | none =>
        left
        refine ⟨?_, ?_, ?_⟩
        · rw [mem_triangleGrid_iff]; simpa using hx1
        · rw [mem_triangleGrid_iff]; simpa using hy1
        · simpa using hle
      | some k =>
        have hk := hj k rfl
        rw [mem_suppNeg_iff, Pi.sub_apply, sub_neg] at hk
        rcases hfin2 k with rfl | rfl
        · simp only [vec2EquivProd_symm_zero] at hk
          exact absurd hk (not_lt_of_gt hxy)
        · right
          simp only [vec2EquivProd_symm_one] at hk
          refine ⟨hk, ?_, ?_, ?_⟩
          · rw [mem_triangleGrid_iff]; simpa using hx1
          · rw [mem_triangleGrid_iff]; simpa using hy1
          · simpa using hle
    · have hx' : vec2EquivProd.symm x ∈ vec2EquivProd ⁻¹' triangleSet Φ := by
        simpa using (mem_triangleGrid_iff.mp hx)
      have hy' : vec2EquivProd.symm y ∈ vec2EquivProd ⁻¹' triangleSet Φ := by
        simpa using (mem_triangleGrid_iff.mp hy)
      have hi : (1 : Fin 2) ∈ suppPos (vec2EquivProd.symm x - vec2EquivProd.symm y) := by
        rw [mem_suppPos_iff, Pi.sub_apply, sub_pos]; simpa using hxy
      obtain ⟨j, hj, hx1, hy1, hle⟩ := h _ hx' _ hy' 1 hi
      cases j with
      | none =>
        left
        refine ⟨?_, ?_, ?_⟩
        · rw [mem_triangleGrid_iff]; simpa using hx1
        · rw [mem_triangleGrid_iff]; simpa using hy1
        · simpa using hle
      | some k =>
        have hk := hj k rfl
        rw [mem_suppNeg_iff, Pi.sub_apply, sub_neg] at hk
        rcases hfin2 k with rfl | rfl
        · right
          simp only [vec2EquivProd_symm_zero] at hk
          refine ⟨hk, ?_, ?_, ?_⟩
          · rw [mem_triangleGrid_iff]; simpa using hx1
          · rw [mem_triangleGrid_iff]; simpa using hy1
          · simpa using hle
        · simp only [vec2EquivProd_symm_one] at hk
          exact absurd hk (not_lt_of_gt hxy)

/-- The three local inequality conditions of Proposition 2.2
(`prop:MN_concave_function_ineq_characterization`) for all $k, h \in \mathbb{Z}_{\ge 0}$ with
$k + h \le \Phi - 2$:
1. $f(k, h) + f(k + 1, h + 1) \le f(k + 1, h) + f(k, h + 1)$,
2. $f(k, h + 1) + f(k + 2, h) \le f(k + 1, h + 1) + f(k + 1, h)$,
3. $f(k + 1, h) + f(k, h + 2) \le f(k + 1, h + 1) + f(k, h + 1)$. -/
def SatisfiesLocalMNaturalIneq (Φ : ℤ) (f : ℤ × ℤ → ℝ) : Prop :=
  ∀ k h : ℤ, 0 ≤ k → 0 ≤ h → k + h ≤ Φ - 2 →
    f (k, h) + f (k + 1, h + 1) ≤ f (k + 1, h) + f (k, h + 1) ∧
    f (k, h + 1) + f (k + 2, h) ≤ f (k + 1, h + 1) + f (k + 1, h) ∧
    f (k + 1, h) + f (k, h + 2) ≤ f (k + 1, h + 1) + f (k, h + 1)

lemma satisfiesLocalMNaturalIneq_def (Φ : ℤ) (f : ℤ × ℤ → ℝ) :
    SatisfiesLocalMNaturalIneq Φ f =
      (∀ k h : ℤ, 0 ≤ k → 0 ≤ h → k + h ≤ Φ - 2 →
        f (k, h) + f (k + 1, h + 1) ≤ f (k + 1, h) + f (k, h + 1) ∧
        f (k, h + 1) + f (k + 2, h) ≤ f (k + 1, h + 1) + f (k + 1, h) ∧
        f (k + 1, h) + f (k, h + 2) ≤ f (k + 1, h + 1) + f (k, h + 1)) := by rfl

/-- First marginal difference in coordinate 1: $\Delta_1 f(k, h) = f(k + 1, h) - f(k, h)$. -/
def delta1 (f : ℤ × ℤ → ℝ) (k h : ℤ) : ℝ :=
  f (k + 1, h) - f (k, h)

lemma delta1_def (f : ℤ × ℤ → ℝ) (k h : ℤ) :
    delta1 f k h = f (k + 1, h) - f (k, h) := by rfl

/-- First marginal difference in coordinate 2: $\Delta_2 f(k, h) = f(k, h + 1) - f(k, h)$. -/
def delta2 (f : ℤ × ℤ → ℝ) (k h : ℤ) : ℝ :=
  f (k, h + 1) - f (k, h)

lemma delta2_def (f : ℤ × ℤ → ℝ) (k h : ℤ) :
    delta2 f k h = f (k, h + 1) - f (k, h) := by rfl

/-- Diagonal difference: $\Delta_{12} f(k, h) = f(k + 1, h) - f(k, h + 1)$. -/
def delta12 (f : ℤ × ℤ → ℝ) (k h : ℤ) : ℝ :=
  f (k + 1, h) - f (k, h + 1)

lemma delta12_def (f : ℤ × ℤ → ℝ) (k h : ℤ) :
    delta12 f k h = f (k + 1, h) - f (k, h + 1) := by rfl

lemma delta12_eq_delta1_sub_delta2 (f : ℤ × ℤ → ℝ) (k h : ℤ) :
    delta12 f k h = delta1 f k h - delta2 f k h := by
  unfold delta12 delta1 delta2
  ring

/-! #### Monotonicity of marginal differences from the three local inequalities -/

lemma delta1_step_snd {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 2) :
    delta1 f k (h + 1) ≤ delta1 f k h := by
  have h1 := (hf k h hk hh hkh).1
  unfold delta1; linarith

lemma delta1_step_diag {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 2) :
    delta1 f (k + 1) h ≤ delta1 f k (h + 1) := by
  have h2 := (hf k h hk hh hkh).2.1
  unfold delta1
  rw [show k + 1 + 1 = k + 2 by ring]
  linarith

lemma delta1_step_fst {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 2) :
    delta1 f (k + 1) h ≤ delta1 f k h :=
  (delta1_step_diag hf hk hh hkh).trans (delta1_step_snd hf hk hh hkh)

lemma delta2_step_fst {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 2) :
    delta2 f (k + 1) h ≤ delta2 f k h := by
  have h1 := (hf k h hk hh hkh).1
  unfold delta2; linarith

lemma delta2_step_diag {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 2) :
    delta2 f k (h + 1) ≤ delta2 f (k + 1) h := by
  have h3 := (hf k h hk hh hkh).2.2
  unfold delta2
  rw [show h + 1 + 1 = h + 2 by ring]
  linarith

lemma delta2_step_snd {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 2) :
    delta2 f k (h + 1) ≤ delta2 f k h :=
  (delta2_step_diag hf hk hh hkh).trans (delta2_step_fst hf hk hh hkh)

lemma delta12_step_fst {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 2) :
    delta12 f (k + 1) h ≤ delta12 f k h := by
  have h2 := (hf k h hk hh hkh).2.1
  unfold delta12
  rw [show k + 1 + 1 = k + 2 by ring]
  linarith

lemma delta12_step_snd {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (hk : 0 ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 2) :
    delta12 f k h ≤ delta12 f k (h + 1) := by
  have h3 := (hf k h hk hh hkh).2.2
  unfold delta12
  rw [show h + 1 + 1 = h + 2 by ring]
  linarith

private lemma int_anti_of_step {φ : ℤ → ℝ} {a b U : ℤ}
    (hstep : ∀ x : ℤ, a ≤ x → x ≤ U - 1 → φ (x + 1) ≤ φ x)
    (hab : a ≤ b) (hbU : b ≤ U) : φ b ≤ φ a := by
  suffices ∀ (d : ℕ) (b : ℤ), a ≤ b → b ≤ U → (b - a).toNat = d → φ b ≤ φ a by
    exact this (b - a).toNat b hab hbU rfl
  intro d
  induction d with
  | zero =>
    intro b hab _ hd
    have : b = a := by omega
    rw [this]
  | succ d ih =>
    intro b hab hbU hd
    have hs := hstep (b - 1) (by omega) (by omega)
    rw [show b - 1 + 1 = b by ring] at hs
    exact hs.trans (ih (b - 1) (by omega) (by omega) (by omega))

private lemma int_mono_of_step {φ : ℤ → ℝ} {a b U : ℤ}
    (hstep : ∀ x : ℤ, a ≤ x → x ≤ U - 1 → φ x ≤ φ (x + 1))
    (hab : a ≤ b) (hbU : b ≤ U) : φ a ≤ φ b := by
  have := int_anti_of_step (φ := fun x ↦ -φ x)
    (fun x hx1 hx2 ↦ neg_le_neg (hstep x hx1 hx2)) hab hbU
  linarith

lemma delta1_anti_snd {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h1 h2 : ℤ} (hk : 0 ≤ k) (hh1 : 0 ≤ h1) (hh : h1 ≤ h2) (hkh : k + h2 ≤ Φ - 1) :
    delta1 f k h2 ≤ delta1 f k h1 :=
  int_anti_of_step (U := Φ - 1 - k)
    (fun x hx1 hx2 ↦ delta1_step_snd hf hk (by omega) (by omega)) hh (by omega)

lemma delta1_anti_fst {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k1 k2 h : ℤ} (hk1 : 0 ≤ k1) (hh : 0 ≤ h) (hk : k1 ≤ k2) (hkh : k2 + h ≤ Φ - 1) :
    delta1 f k2 h ≤ delta1 f k1 h :=
  int_anti_of_step (φ := fun x ↦ delta1 f x h) (U := Φ - 1 - h)
    (fun x hx1 hx2 ↦ delta1_step_fst hf (k := x) (h := h) (by omega) hh (by omega)) hk (by omega)

lemma delta1_anti_diag {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (d : ℕ) (hk : 0 ≤ k) (hh : (d : ℤ) ≤ h) (hkh : k + h ≤ Φ - 1) :
    delta1 f (k + d) (h - d) ≤ delta1 f k h := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    have hstep := delta1_step_diag hf (by omega : 0 ≤ k + d) (by omega : 0 ≤ h - d - 1)
      (by omega : (k + d) + (h - d - 1) ≤ Φ - 2)
    have heq1 : k + (d : ℤ) + 1 = k + ((d : ℤ) + 1) := by ring
    have heq2 : h - (d : ℤ) - 1 + 1 = h - (d : ℤ) := by ring
    have heq3 : h - (d : ℤ) - 1 = h - ((d : ℤ) + 1) := by ring
    rw [heq1, heq2, heq3] at hstep
    exact hstep.trans (ih (by omega))

/-- Master monotonicity of $\Delta_1 f$: if $k_1 \le k_2$ and $k_1 + h_1 \le k_2 + h_2$, then
$\Delta_1 f(k_2, h_2) \le \Delta_1 f(k_1, h_1)$. -/
theorem delta1_le {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k1 h1 k2 h2 : ℤ} (hk1 : 0 ≤ k1) (hh1 : 0 ≤ h1) (hh2 : 0 ≤ h2)
    (hk : k1 ≤ k2) (hsum : k1 + h1 ≤ k2 + h2) (hkh2 : k2 + h2 ≤ Φ - 1) :
    delta1 f k2 h2 ≤ delta1 f k1 h1 := by
  by_cases hh : h1 ≤ h2
  · exact (delta1_anti_snd hf (by omega) hh1 hh hkh2).trans
      (delta1_anti_fst hf hk1 hh1 hk (by omega))
  · push Not at hh
    let d := (h1 - h2).toNat
    have hd : (d : ℤ) = h1 - h2 := Int.toNat_of_nonneg (by omega)
    have h1_step := delta1_anti_fst hf (by omega : 0 ≤ k1 + (h1 - h2)) hh2
      (by omega : k1 + (h1 - h2) ≤ k2) hkh2
    have h2_step := delta1_anti_diag hf d hk1 (by omega : (d : ℤ) ≤ h1) (by omega : k1 + h1 ≤ Φ - 1)
    rw [hd, show h1 - (h1 - h2) = h2 by ring] at h2_step
    exact h1_step.trans h2_step

lemma delta2_anti_fst {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k1 k2 h : ℤ} (hk1 : 0 ≤ k1) (hh : 0 ≤ h) (hk : k1 ≤ k2) (hkh : k2 + h ≤ Φ - 1) :
    delta2 f k2 h ≤ delta2 f k1 h :=
  int_anti_of_step (φ := fun x ↦ delta2 f x h) (U := Φ - 1 - h)
    (fun x hx1 hx2 ↦ delta2_step_fst hf (k := x) (h := h) (by omega) hh (by omega)) hk (by omega)

lemma delta2_anti_snd {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h1 h2 : ℤ} (hk : 0 ≤ k) (hh1 : 0 ≤ h1) (hh : h1 ≤ h2) (hkh : k + h2 ≤ Φ - 1) :
    delta2 f k h2 ≤ delta2 f k h1 :=
  int_anti_of_step (U := Φ - 1 - k)
    (fun x hx1 hx2 ↦ delta2_step_snd hf hk (by omega) (by omega)) hh (by omega)

lemma delta2_anti_diag {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h : ℤ} (d : ℕ) (hk : (d : ℤ) ≤ k) (hh : 0 ≤ h) (hkh : k + h ≤ Φ - 1) :
    delta2 f (k - d) (h + d) ≤ delta2 f k h := by
  induction d with
  | zero => simp
  | succ d ih =>
    push_cast
    have hstep := delta2_step_diag hf (by omega : 0 ≤ k - d - 1) (by omega : 0 ≤ h + d)
      (by omega : (k - d - 1) + (h + d) ≤ Φ - 2)
    have heq1 : k - (d : ℤ) - 1 + 1 = k - (d : ℤ) := by ring
    have heq2 : h + (d : ℤ) + 1 = h + ((d : ℤ) + 1) := by ring
    have heq3 : k - (d : ℤ) - 1 = k - ((d : ℤ) + 1) := by ring
    rw [heq1, heq2, heq3] at hstep
    exact hstep.trans (ih (by omega))

/-- Master monotonicity of $\Delta_2 f$: if $h_1 \le h_2$ and $k_1 + h_1 \le k_2 + h_2$, then
$\Delta_2 f(k_2, h_2) \le \Delta_2 f(k_1, h_1)$. -/
theorem delta2_le {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k1 h1 k2 h2 : ℤ} (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hh1 : 0 ≤ h1)
    (hh : h1 ≤ h2) (hsum : k1 + h1 ≤ k2 + h2) (hkh2 : k2 + h2 ≤ Φ - 1) :
    delta2 f k2 h2 ≤ delta2 f k1 h1 := by
  by_cases hk : k1 ≤ k2
  · exact (delta2_anti_fst hf hk1 (by omega) hk hkh2).trans
      (delta2_anti_snd hf hk1 hh1 hh (by omega))
  · push Not at hk
    let d := (k1 - k2).toNat
    have hd : (d : ℤ) = k1 - k2 := Int.toNat_of_nonneg (by omega)
    have h1_step := delta2_anti_snd hf hk2 (by omega : 0 ≤ h1 + (k1 - k2))
      (by omega : h1 + (k1 - k2) ≤ h2) hkh2
    have h2_step := delta2_anti_diag hf d (by omega : (d : ℤ) ≤ k1) hh1 (by omega : k1 + h1 ≤ Φ - 1)
    rw [hd, show k1 - (k1 - k2) = k2 by ring] at h2_step
    exact h1_step.trans h2_step

lemma delta12_anti_fst {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k1 k2 h : ℤ} (hk1 : 0 ≤ k1) (hh : 0 ≤ h) (hk : k1 ≤ k2) (hkh : k2 + h ≤ Φ - 1) :
    delta12 f k2 h ≤ delta12 f k1 h :=
  int_anti_of_step (φ := fun x ↦ delta12 f x h) (U := Φ - 1 - h)
    (fun x hx1 hx2 ↦ delta12_step_fst hf (k := x) (h := h) (by omega) hh (by omega)) hk (by omega)

lemma delta12_mono_snd {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k h1 h2 : ℤ} (hk : 0 ≤ k) (hh1 : 0 ≤ h1) (hh : h1 ≤ h2) (hkh : k + h2 ≤ Φ - 1) :
    delta12 f k h1 ≤ delta12 f k h2 :=
  int_mono_of_step (U := Φ - 1 - k)
    (fun x hx1 hx2 ↦ delta12_step_snd hf hk (by omega) (by omega)) hh (by omega)

/-- Master monotonicity of $\Delta_{12} f$: if $k_1 \le k_2$ and $h_2 \le h_1$, then
$\Delta_{12} f(k_2, h_2) \le \Delta_{12} f(k_1, h_1)$. -/
theorem delta12_le {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : SatisfiesLocalMNaturalIneq Φ f)
    {k1 h1 k2 h2 : ℤ} (hk1 : 0 ≤ k1) (hh2 : 0 ≤ h2)
    (hk : k1 ≤ k2) (hh : h2 ≤ h1) (hkh2 : k2 + h2 ≤ Φ - 1) (hkh1 : k1 + h1 ≤ Φ - 1) :
    delta12 f k2 h2 ≤ delta12 f k1 h1 :=
  (delta12_anti_fst hf hk1 hh2 hk hkh2).trans (delta12_mono_snd hf hk1 hh2 hh hkh1)

/-- **Proposition 2.2** (`prop:MN_concave_function_ineq_characterization`, cited from
Otsuka–Shioura 2023 Proposition 2.2):
A bivariate function $f : T_\Phi \to \mathbb{R}$ is $M^\natural$-concave if and only if for every
$k, h \in \mathbb{Z}_{\ge 0}$ with $k + h \le \Phi - 2$:
$f(k, h) + f(k + 1, h + 1) \le f(k + 1, h) + f(k, h + 1)$,
$f(k, h + 1) + f(k + 2, h) \le f(k + 1, h + 1) + f(k + 1, h)$, and
$f(k + 1, h) + f(k, h + 2) \le f(k + 1, h + 1) + f(k, h + 1)$. -/
theorem isMNaturalConcave_iff_satisfiesLocalMNaturalIneq (Φ : ℤ) (f : ℤ × ℤ → ℝ) :
    IsMNaturalConcave Φ f ↔ SatisfiesLocalMNaturalIneq Φ f := by
  refine ⟨fun ⟨h1, h2⟩ k h hk hh hkh ↦ ?_, fun hf ↦ ⟨?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hx : (k + 1, h + 1) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
      have hy : (k, h) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
      rcases h1 (k + 1, h + 1) hx (k, h) hy (by omega) with ⟨_, _, hle⟩ | ⟨hlt, _, _, _⟩
      · have heq : k + 1 - 1 = k := by ring
        rw [heq] at hle; linarith
      · omega
    · have hx : (k + 2, h) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
      have hy : (k, h + 1) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
      rcases h1 (k + 2, h) hx (k, h + 1) hy (by omega) with ⟨_, _, hle⟩ | ⟨_, _, _, hle⟩
      · have heq : k + 2 - 1 = k + 1 := by ring
        rw [heq] at hle; linarith
      · have heq1 : k + 2 - 1 = k + 1 := by ring
        have heq2 : h + 1 - 1 = h := by ring
        rw [heq1, heq2] at hle; linarith
    · have hx : (k, h + 2) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
      have hy : (k + 1, h) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
      rcases h2 (k, h + 2) hx (k + 1, h) hy (by omega) with ⟨_, _, hle⟩ | ⟨_, _, _, hle⟩
      · have heq : h + 2 - 1 = h + 1 := by ring
        rw [heq] at hle; linarith
      · have heq1 : h + 2 - 1 = h + 1 := by ring
        have heq2 : k + 1 - 1 = k := by ring
        rw [heq1, heq2] at hle; linarith
  · intro x hx y hy hxy
    rw [mem_triangleGrid_iff] at hx hy
    by_cases hsum : y.1 + y.2 < x.1 + x.2
    · left
      refine ⟨by rw [mem_triangleGrid_iff]; omega, by rw [mem_triangleGrid_iff]; omega, ?_⟩
      have hle := delta1_le hf (k1 := y.1) (h1 := y.2) (k2 := x.1 - 1) (h2 := x.2)
        hy.1 hy.2.1 hx.2.1 (by omega) (by omega) (by omega)
      unfold delta1 at hle
      have heq : x.1 - 1 + 1 = x.1 := by ring
      rw [heq] at hle; linarith
    · right
      refine ⟨by omega, by rw [mem_triangleGrid_iff]; omega,
        by rw [mem_triangleGrid_iff]; omega, ?_⟩
      have hle := delta12_le hf (k1 := y.1) (h1 := y.2 - 1) (k2 := x.1 - 1) (h2 := x.2)
        hy.1 hx.2.1 (by omega) (by omega) (by omega) (by omega)
      unfold delta12 at hle
      have heq1 : x.1 - 1 + 1 = x.1 := by ring
      have heq2 : y.2 - 1 + 1 = y.2 := by ring
      rw [heq1, heq2] at hle; linarith
  · intro x hx y hy hxy
    rw [mem_triangleGrid_iff] at hx hy
    by_cases hsum : y.1 + y.2 < x.1 + x.2
    · left
      refine ⟨by rw [mem_triangleGrid_iff]; omega, by rw [mem_triangleGrid_iff]; omega, ?_⟩
      have hle := delta2_le hf (k1 := y.1) (h1 := y.2) (k2 := x.1) (h2 := x.2 - 1)
        hy.1 hx.1 hy.2.1 (by omega) (by omega) (by omega)
      unfold delta2 at hle
      have heq : x.2 - 1 + 1 = x.2 := by ring
      rw [heq] at hle; linarith
    · right
      refine ⟨by omega, by rw [mem_triangleGrid_iff]; omega,
        by rw [mem_triangleGrid_iff]; omega, ?_⟩
      have hle := delta12_le hf (k1 := x.1) (h1 := x.2 - 1) (k2 := y.1 - 1) (h2 := y.2)
        hx.1 hy.2.1 (by omega) (by omega) (by omega) (by omega)
      unfold delta12 at hle
      have heq1 : y.1 - 1 + 1 = y.1 := by ring
      have heq2 : x.2 - 1 + 1 = x.2 := by ring
      rw [heq1, heq2] at hle; linarith

/-! ### Maximizer Sets $D_f(p)$ and Slope Vectors (Section 2.4, lines 261–266) -/

/-- Pairing $\langle p, x \rangle = p^1 x^1 + p^2 x^2$ for $p \in \mathbb{R}^2$ and
$x \in \mathbb{Z}^2$. -/
def slopePair (p : ℝ × ℝ) (x : ℤ × ℤ) : ℝ :=
  p.1 * (x.1 : ℝ) + p.2 * (x.2 : ℝ)

lemma slopePair_def (p : ℝ × ℝ) (x : ℤ × ℤ) :
    slopePair p x = p.1 * (x.1 : ℝ) + p.2 * (x.2 : ℝ) := by rfl

@[simp] lemma slopePair_zero_right (p : ℝ × ℝ) : slopePair p (0, 0) = 0 := by
  simp [slopePair]

@[simp] lemma slopePair_zero_left (x : ℤ × ℤ) : slopePair (0, 0) x = 0 := by
  simp [slopePair]

/-- Tilted function $f_p(x) = f(x) - \langle p, x \rangle$. -/
def tiltedVal (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) (x : ℤ × ℤ) : ℝ :=
  f x - slopePair p x

lemma tiltedVal_def (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) (x : ℤ × ℤ) :
    tiltedVal f p x = f x - slopePair p x := by rfl

@[simp] lemma delta1_tiltedVal (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) (k h : ℤ) :
    delta1 (tiltedVal f p) k h = delta1 f k h - p.1 := by
  unfold delta1 tiltedVal slopePair
  push_cast; ring

@[simp] lemma delta2_tiltedVal (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) (k h : ℤ) :
    delta2 (tiltedVal f p) k h = delta2 f k h - p.2 := by
  unfold delta2 tiltedVal slopePair
  push_cast; ring

@[simp] lemma delta12_tiltedVal (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) (k h : ℤ) :
    delta12 (tiltedVal f p) k h = delta12 f k h - (p.1 - p.2) := by
  unfold delta12 tiltedVal slopePair
  push_cast; ring

@[simp] theorem satisfiesLocalMNaturalIneq_tiltedVal_iff (Φ : ℤ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    SatisfiesLocalMNaturalIneq Φ (tiltedVal f p) ↔ SatisfiesLocalMNaturalIneq Φ f := by
  refine ⟨fun h k l hk hl hkl ↦ ?_, fun h k l hk hl hkl ↦ ?_⟩ <;>
  · obtain ⟨h1, h2, h3⟩ := h k l hk hl hkl
    dsimp only [tiltedVal, slopePair] at h1 h2 h3 ⊢
    push_cast at h1 h2 h3 ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

@[simp] theorem isMNaturalConcave_tiltedVal_iff (Φ : ℤ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    IsMNaturalConcave Φ (tiltedVal f p) ↔ IsMNaturalConcave Φ f := by
  rw [isMNaturalConcave_iff_satisfiesLocalMNaturalIneq,
    isMNaturalConcave_iff_satisfiesLocalMNaturalIneq,
    satisfiesLocalMNaturalIneq_tiltedVal_iff]

/-- Maximizer set $D_f(p) = \{x \in T_\Phi \mid \forall y \in T_\Phi,\,
f(x) - \langle p, x \rangle \ge f(y) - \langle p, y \rangle\}$ as a `Finset (ℤ × ℤ)`
(Equation (1), line 263). -/
noncomputable def maximizerFinset (Φ : ℤ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  (triangleGrid Φ).filter fun x ↦ ∀ y ∈ triangleGrid Φ, tiltedVal f p y ≤ tiltedVal f p x

/-- Maximizer set $D_f(p) \subseteq T_\Phi$ as a `Set (ℤ × ℤ)`. -/
def maximizerSet (Φ : ℤ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {x ∈ triangleSet Φ | ∀ y ∈ triangleSet Φ, tiltedVal f p y ≤ tiltedVal f p x}

@[simp] lemma mem_maximizerFinset_iff {Φ : ℤ} {f : ℤ × ℤ → ℝ} {p : ℝ × ℝ} {x : ℤ × ℤ} :
    x ∈ maximizerFinset Φ f p ↔
      x ∈ triangleGrid Φ ∧ ∀ y ∈ triangleGrid Φ, tiltedVal f p y ≤ tiltedVal f p x := by
  simp [maximizerFinset]

@[simp] lemma coe_maximizerFinset (Φ : ℤ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    (maximizerFinset Φ f p : Set (ℤ × ℤ)) = maximizerSet Φ f p := by
  ext x
  simp [maximizerSet]

lemma maximizerFinset_subset_triangleGrid (Φ : ℤ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    maximizerFinset Φ f p ⊆ triangleGrid Φ :=
  Finset.filter_subset _ _

theorem maximizerFinset_nonempty {Φ : ℤ} (hΦ : 0 ≤ Φ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    (maximizerFinset Φ f p).Nonempty := by
  have hne := triangleGrid_nonempty hΦ
  obtain ⟨x, hx, hmax⟩ := (triangleGrid Φ).exists_max_image (tiltedVal f p) hne
  exact ⟨x, mem_maximizerFinset_iff.mpr ⟨hx, hmax⟩⟩

/-- For any $M^\natural$-concave function $f : T_\Phi \to \mathbb{R}$ and slope vector
$p \in \mathbb{R}^2$, the maximizer set $D_f(p)$ is an $M^\natural$-convex set
(Section 2.4, line 265, forward direction of Otsuka–Shioura Proposition 2.5). -/
theorem IsMNaturalConcave.isMNaturalConvexSet2D_maximizerSet {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (p : ℝ × ℝ) :
    IsMNaturalConvexSet2D (maximizerSet Φ f p) := by
  have hfp : IsMNaturalConcave Φ (tiltedVal f p) :=
    (isMNaturalConcave_tiltedVal_iff Φ f p).mpr hf
  rw [← coe_maximizerFinset, isMNaturalConvexSet2D_def]
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_maximizerFinset_iff] at hx hy ⊢
    rcases hfp.1 x hx.1 y hy.1 hxy with ⟨hx', hy', hle⟩ | ⟨hlt, hx', hy', hle⟩
    · left
      have h1 := hx.2 (x.1 - 1, x.2) hx'
      have h2 := hy.2 (y.1 + 1, y.2) hy'
      exact ⟨⟨hx', fun z hz ↦ (hx.2 z hz).trans (by linarith)⟩,
        ⟨hy', fun z hz ↦ (hy.2 z hz).trans (by linarith)⟩⟩
    · right
      have h1 := hx.2 (x.1 - 1, x.2 + 1) hx'
      have h2 := hy.2 (y.1 + 1, y.2 - 1) hy'
      exact ⟨hlt, ⟨hx', fun z hz ↦ (hx.2 z hz).trans (by linarith)⟩,
        ⟨hy', fun z hz ↦ (hy.2 z hz).trans (by linarith)⟩⟩
  · simp only [Finset.mem_coe, mem_maximizerFinset_iff] at hx hy ⊢
    rcases hfp.2 x hx.1 y hy.1 hxy with ⟨hx', hy', hle⟩ | ⟨hlt, hx', hy', hle⟩
    · left
      have h1 := hx.2 (x.1, x.2 - 1) hx'
      have h2 := hy.2 (y.1, y.2 + 1) hy'
      exact ⟨⟨hx', fun z hz ↦ (hx.2 z hz).trans (by linarith)⟩,
        ⟨hy', fun z hz ↦ (hy.2 z hz).trans (by linarith)⟩⟩
    · right
      have h1 := hx.2 (x.1 + 1, x.2 - 1) hx'
      have h2 := hy.2 (y.1 - 1, y.2 + 1) hy'
      exact ⟨hlt, ⟨hx', fun z hz ↦ (hx.2 z hz).trans (by linarith)⟩,
        ⟨hy', fun z hz ↦ (hy.2 z hz).trans (by linarith)⟩⟩

/-- Unique slope vector $p^\nabla_f(a, b) = (\Delta_1 f(a, b), \Delta_2 f(a, b))$ of $f$ on the
lower-left unit triangle $\triangle^\nabla(a, b)$. -/
def lowerTriSlope (f : ℤ × ℤ → ℝ) (a b : ℤ) : ℝ × ℝ :=
  (delta1 f a b, delta2 f a b)

lemma lowerTriSlope_def (f : ℤ × ℤ → ℝ) (a b : ℤ) :
    lowerTriSlope f a b = (delta1 f a b, delta2 f a b) := by rfl

/-- Unique slope vector $p^\Delta_f(a, b) = (\Delta_1 f(a, b + 1), \Delta_2 f(a + 1, b))$ of $f$ on
the upper-right unit triangle $\triangle^\Delta(a, b)$. -/
def upperTriSlope (f : ℤ × ℤ → ℝ) (a b : ℤ) : ℝ × ℝ :=
  (delta1 f a (b + 1), delta2 f (a + 1) b)

lemma upperTriSlope_def (f : ℤ × ℤ → ℝ) (a b : ℤ) :
    upperTriSlope f a b = (delta1 f a (b + 1), delta2 f (a + 1) b) := by rfl

private lemma tiltedVal_le_of_zero_delta_lower {Φ : ℤ} {g : ℤ × ℤ → ℝ}
    (hg : SatisfiesLocalMNaturalIneq Φ g) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ Φ - 1) (hd1 : delta1 g a b = 0) (hd2 : delta2 g a b = 0)
    {y : ℤ × ℤ} (hy : y ∈ triangleGrid Φ) : g y ≤ g (a, b) := by
  suffices ∀ (d : ℕ) (y : ℤ × ℤ), y ∈ triangleGrid Φ →
      (y.1 - a).natAbs + (y.2 - b).natAbs = d → g y ≤ g (a, b) by
    exact this ((y.1 - a).natAbs + (y.2 - b).natAbs) y hy rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro y hy hd
    rw [mem_triangleGrid_iff] at hy
    by_cases hyeq : y.1 = a ∧ y.2 = b
    · have hy_ab : y = (a, b) := Prod.ext hyeq.1 hyeq.2
      rw [hy_ab]
    · by_cases hsum : a + b < y.1 + y.2
      · by_cases hy1 : a < y.1
        · have hstep := delta1_le hg (k1 := a) (h1 := b) (k2 := y.1 - 1) (h2 := y.2)
            ha hb hy.2.1 (by omega) (by omega) (by omega)
          rw [hd1] at hstep; unfold delta1 at hstep
          have heq : y.1 - 1 + 1 = y.1 := by ring
          rw [heq] at hstep
          have hprev := ih (((y.1 - 1) - a).natAbs + (y.2 - b).natAbs) (by omega)
            (y.1 - 1, y.2) (by rw [mem_triangleGrid_iff]; omega) rfl
          linarith
        · have hy2 : b < y.2 := by omega
          have hstep := delta2_le hg (k1 := a) (h1 := b) (k2 := y.1) (h2 := y.2 - 1)
            ha hy.1 hb (by omega) (by omega) (by omega)
          rw [hd2] at hstep; unfold delta2 at hstep
          have heq : y.2 - 1 + 1 = y.2 := by ring
          rw [heq] at hstep
          have hprev := ih ((y.1 - a).natAbs + ((y.2 - 1) - b).natAbs) (by omega)
            (y.1, y.2 - 1) (by rw [mem_triangleGrid_iff]; omega) rfl
          linarith
      · by_cases hy1 : y.1 < a
        · have hstep := delta1_le hg (k1 := y.1) (h1 := y.2) (k2 := a) (h2 := b)
            hy.1 hy.2.1 hb (by omega) (by omega) hab
          rw [hd1] at hstep; unfold delta1 at hstep
          have hprev := ih (((y.1 + 1) - a).natAbs + (y.2 - b).natAbs) (by omega)
            (y.1 + 1, y.2) (by rw [mem_triangleGrid_iff]; omega) rfl
          linarith
        · have hy2 : y.2 < b := by omega
          have hstep := delta2_le hg (k1 := y.1) (h1 := y.2) (k2 := a) (h2 := b)
            hy.1 ha hy.2.1 (by omega) (by omega) hab
          rw [hd2] at hstep; unfold delta2 at hstep
          have hprev := ih ((y.1 - a).natAbs + ((y.2 + 1) - b).natAbs) (by omega)
            (y.1, y.2 + 1) (by rw [mem_triangleGrid_iff]; omega) rfl
          linarith

private lemma tiltedVal_le_of_zero_delta_upper {Φ : ℤ} {g : ℤ × ℤ → ℝ}
    (hg : SatisfiesLocalMNaturalIneq Φ g) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ Φ - 2) (hd1 : delta1 g a (b + 1) = 0) (hd2 : delta2 g (a + 1) b = 0)
    {y : ℤ × ℤ} (hy : y ∈ triangleGrid Φ) : g y ≤ g (a + 1, b + 1) := by
  suffices ∀ (d : ℕ) (y : ℤ × ℤ), y ∈ triangleGrid Φ →
      (y.1 - (a + 1)).natAbs + (y.2 - (b + 1)).natAbs = d → g y ≤ g (a + 1, b + 1) by
    exact this ((y.1 - (a + 1)).natAbs + (y.2 - (b + 1)).natAbs) y hy rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro y hy hd
    rw [mem_triangleGrid_iff] at hy
    by_cases hyeq : y.1 = a + 1 ∧ y.2 = b + 1
    · have hy_ab : y = (a + 1, b + 1) := Prod.ext hyeq.1 hyeq.2
      rw [hy_ab]
    · by_cases hsum : a + b + 1 < y.1 + y.2
      · by_cases hy1 : a + 1 < y.1
        · have hstep := delta1_le hg (k1 := a) (h1 := b + 1) (k2 := y.1 - 1) (h2 := y.2)
            ha (by omega) hy.2.1 (by omega) (by omega) (by omega)
          rw [hd1] at hstep; unfold delta1 at hstep
          have heq : y.1 - 1 + 1 = y.1 := by ring
          rw [heq] at hstep
          have hprev := ih (((y.1 - 1) - (a + 1)).natAbs + (y.2 - (b + 1)).natAbs) (by omega)
            (y.1 - 1, y.2) (by rw [mem_triangleGrid_iff]; omega) rfl
          linarith
        · have hy2 : b + 1 < y.2 := by omega
          have hstep := delta2_le hg (k1 := a + 1) (h1 := b) (k2 := y.1) (h2 := y.2 - 1)
            (by omega) hy.1 hb (by omega) (by omega) (by omega)
          rw [hd2] at hstep; unfold delta2 at hstep
          have heq : y.2 - 1 + 1 = y.2 := by ring
          rw [heq] at hstep
          have hprev := ih ((y.1 - (a + 1)).natAbs + ((y.2 - 1) - (b + 1)).natAbs) (by omega)
            (y.1, y.2 - 1) (by rw [mem_triangleGrid_iff]; omega) rfl
          linarith
      · by_cases hy1 : y.1 < a + 1
        · have hstep := delta1_le hg (k1 := y.1) (h1 := y.2) (k2 := a) (h2 := b + 1)
            hy.1 hy.2.1 (by omega) (by omega) (by omega) (by omega)
          rw [hd1] at hstep; unfold delta1 at hstep
          have hprev := ih (((y.1 + 1) - (a + 1)).natAbs + (y.2 - (b + 1)).natAbs) (by omega)
            (y.1 + 1, y.2) (by rw [mem_triangleGrid_iff]; omega) rfl
          linarith
        · have hy2 : y.2 < b + 1 := by omega
          have hstep := delta2_le hg (k1 := y.1) (h1 := y.2) (k2 := a + 1) (h2 := b)
            hy.1 (by omega) hy.2.1 (by omega) (by omega) (by omega)
          rw [hd2] at hstep; unfold delta2 at hstep
          have hprev := ih ((y.1 - (a + 1)).natAbs + ((y.2 + 1) - (b + 1)).natAbs) (by omega)
            (y.1, y.2 + 1) (by rw [mem_triangleGrid_iff]; omega) rfl
          linarith

/-- For an $M^\natural$-concave function $f : T_\Phi \to \mathbb{R}$ and $(a, b) \in T_{\Phi - 1}$,
the lower-left unit triangle $\triangle^\nabla(a, b)$ is contained in $D_f(p)$ if and only if
$p = p^\nabla_f(a, b) = (\Delta_1 f(a, b), \Delta_2 f(a, b))$. -/
theorem lowerTri_subset_maximizerFinset_iff {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Φ - 1)
    (p : ℝ × ℝ) :
    lowerTri a b ⊆ maximizerFinset Φ f p ↔ p = lowerTriSlope f a b := by
  have hab_mem : (a, b) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
  have ha1_mem : (a + 1, b) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
  have hb1_mem : (a, b + 1) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
  refine ⟨fun hsub ↦ ?_, fun hp ↦ ?_⟩
  · rw [lowerTri_subset_iff] at hsub
    obtain ⟨h0, h1, h2⟩ := hsub
    rw [mem_maximizerFinset_iff] at h0 h1 h2
    have hle1 := h0.2 (a + 1, b) ha1_mem
    have hge1 := h1.2 (a, b) hab_mem
    have hle2 := h0.2 (a, b + 1) hb1_mem
    have hge2 := h2.2 (a, b) hab_mem
    unfold tiltedVal slopePair lowerTriSlope delta1 delta2 at *
    push_cast at *
    ext <;> linarith
  · subst hp
    have hg : SatisfiesLocalMNaturalIneq Φ (tiltedVal f (lowerTriSlope f a b)) := by
      rw [satisfiesLocalMNaturalIneq_tiltedVal_iff,
        ← isMNaturalConcave_iff_satisfiesLocalMNaturalIneq]
      exact hf
    have hd1 : delta1 (tiltedVal f (lowerTriSlope f a b)) a b = 0 := by
      simp [lowerTriSlope]
    have hd2 : delta2 (tiltedVal f (lowerTriSlope f a b)) a b = 0 := by
      simp [lowerTriSlope]
    have heq1 : tiltedVal f (lowerTriSlope f a b) (a + 1, b) =
        tiltedVal f (lowerTriSlope f a b) (a, b) := by
      unfold delta1 at hd1; linarith
    have heq2 : tiltedVal f (lowerTriSlope f a b) (a, b + 1) =
        tiltedVal f (lowerTriSlope f a b) (a, b) := by
      unfold delta2 at hd2; linarith
    have hmax : ∀ y ∈ triangleGrid Φ,
        tiltedVal f (lowerTriSlope f a b) y ≤ tiltedVal f (lowerTriSlope f a b) (a, b) :=
      fun y hy ↦ tiltedVal_le_of_zero_delta_lower hg ha hb hab hd1 hd2 hy
    rw [lowerTri_subset_iff, mem_maximizerFinset_iff, mem_maximizerFinset_iff,
      mem_maximizerFinset_iff]
    refine ⟨⟨hab_mem, hmax⟩, ⟨ha1_mem, fun y hy ↦ ?_⟩, ⟨hb1_mem, fun y hy ↦ ?_⟩⟩
    · rw [heq1]; exact hmax y hy
    · rw [heq2]; exact hmax y hy

/-- For an $M^\natural$-concave function $f : T_\Phi \to \mathbb{R}$ and $(a, b) \in T_{\Phi - 2}$,
the upper-right unit triangle $\triangle^\Delta(a, b)$ is contained in $D_f(p)$ if and only if
$p = p^\Delta_f(a, b) = (\Delta_1 f(a, b + 1), \Delta_2 f(a + 1, b))$. -/
theorem upperTri_subset_maximizerFinset_iff {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Φ - 2)
    (p : ℝ × ℝ) :
    upperTri a b ⊆ maximizerFinset Φ f p ↔ p = upperTriSlope f a b := by
  have hab11_mem : (a + 1, b + 1) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
  have ha1_mem : (a + 1, b) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
  have hb1_mem : (a, b + 1) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
  refine ⟨fun hsub ↦ ?_, fun hp ↦ ?_⟩
  · rw [upperTri_subset_iff] at hsub
    obtain ⟨h0, h1, h2⟩ := hsub
    rw [mem_maximizerFinset_iff] at h0 h1 h2
    have hle1 := h0.2 (a, b + 1) hb1_mem
    have hge1 := h2.2 (a + 1, b + 1) hab11_mem
    have hle2 := h0.2 (a + 1, b) ha1_mem
    have hge2 := h1.2 (a + 1, b + 1) hab11_mem
    unfold tiltedVal slopePair upperTriSlope delta1 delta2 at *
    push_cast at *
    ext <;> linarith
  · subst hp
    have hg : SatisfiesLocalMNaturalIneq Φ (tiltedVal f (upperTriSlope f a b)) := by
      rw [satisfiesLocalMNaturalIneq_tiltedVal_iff,
        ← isMNaturalConcave_iff_satisfiesLocalMNaturalIneq]
      exact hf
    have hd1 : delta1 (tiltedVal f (upperTriSlope f a b)) a (b + 1) = 0 := by
      simp [upperTriSlope]
    have hd2 : delta2 (tiltedVal f (upperTriSlope f a b)) (a + 1) b = 0 := by
      simp [upperTriSlope]
    have heq1 : tiltedVal f (upperTriSlope f a b) (a, b + 1) =
        tiltedVal f (upperTriSlope f a b) (a + 1, b + 1) := by
      unfold delta1 at hd1; linarith
    have heq2 : tiltedVal f (upperTriSlope f a b) (a + 1, b) =
        tiltedVal f (upperTriSlope f a b) (a + 1, b + 1) := by
      unfold delta2 at hd2; linarith
    have hmax : ∀ y ∈ triangleGrid Φ,
        tiltedVal f (upperTriSlope f a b) y ≤
          tiltedVal f (upperTriSlope f a b) (a + 1, b + 1) :=
      fun y hy ↦ tiltedVal_le_of_zero_delta_upper hg ha hb hab hd1 hd2 hy
    rw [upperTri_subset_iff, mem_maximizerFinset_iff, mem_maximizerFinset_iff,
      mem_maximizerFinset_iff]
    refine ⟨⟨hab11_mem, hmax⟩, ⟨ha1_mem, fun y hy ↦ ?_⟩, ⟨hb1_mem, fun y hy ↦ ?_⟩⟩
    · rw [heq2]; exact hmax y hy
    · rw [heq1]; exact hmax y hy

/-- Any two-dimensional subset $D \subseteq T_\Phi$ admits at most one slope vector $p \in
\mathbb{R}^2$ on which $f(x) - \langle p, x \rangle$ is constant on $D$. -/
theorem unique_slope_of_isTwoDimensional_on {f : ℤ × ℤ → ℝ} {D : Finset (ℤ × ℤ)}
    (hD : IsTwoDimensional D) {p1 p2 : ℝ × ℝ} {c1 c2 : ℝ}
    (hp1 : ∀ x ∈ D, tiltedVal f p1 x = c1) (hp2 : ∀ x ∈ D, tiltedVal f p2 x = c2) :
    p1 = p2 := by
  rw [isTwoDimensional_def] at hD
  obtain ⟨a, b, h | h⟩ := hD
  · rw [lowerTri_subset_iff] at h
    have e01 := hp1 (a, b) h.1; have e11 := hp1 (a + 1, b) h.2.1
    have e21 := hp1 (a, b + 1) h.2.2
    have e02 := hp2 (a, b) h.1; have e12 := hp2 (a + 1, b) h.2.1
    have e22 := hp2 (a, b + 1) h.2.2
    unfold tiltedVal slopePair at *
    push_cast at *
    ext <;> linarith
  · rw [upperTri_subset_iff] at h
    have e01 := hp1 (a + 1, b + 1) h.1; have e11 := hp1 (a + 1, b) h.2.1
    have e21 := hp1 (a, b + 1) h.2.2
    have e02 := hp2 (a + 1, b + 1) h.1; have e12 := hp2 (a + 1, b) h.2.1
    have e22 := hp2 (a, b + 1) h.2.2
    unfold tiltedVal slopePair at *
    push_cast at *
    ext <;> linarith

/-- Uniqueness of the slope vector $p \in \mathbb{R}^2$ of a two-dimensional maximizer set
$D = D_f(p)$ (Section 2.4, line 265). -/
theorem unique_slope_of_twoDimMaximizer {Φ : ℤ} {f : ℤ × ℤ → ℝ} {D : Finset (ℤ × ℤ)}
    (hD : IsTwoDimensional D) {p1 p2 : ℝ × ℝ}
    (hp1 : D = maximizerFinset Φ f p1) (hp2 : D = maximizerFinset Φ f p2) :
    p1 = p2 := by
  obtain ⟨x0, hx0⟩ := hD.nonempty
  have hconst1 : ∀ x ∈ D, tiltedVal f p1 x = tiltedVal f p1 x0 := fun x hx ↦ by
    have hx' := mem_maximizerFinset_iff.mp (hp1 ▸ hx)
    have hx0' := mem_maximizerFinset_iff.mp (hp1 ▸ hx0)
    exact le_antisymm (hx0'.2 x hx'.1) (hx'.2 x0 hx0'.1)
  have hconst2 : ∀ x ∈ D, tiltedVal f p2 x = tiltedVal f p2 x0 := fun x hx ↦ by
    have hx' := mem_maximizerFinset_iff.mp (hp2 ▸ hx)
    have hx0' := mem_maximizerFinset_iff.mp (hp2 ▸ hx0)
    exact le_antisymm (hx0'.2 x hx'.1) (hx'.2 x0 hx0'.1)
  exact unique_slope_of_isTwoDimensional_on hD hconst1 hconst2

/-- Finite set of all slope vectors of elementary unit triangles in $T_\Phi$. -/
noncomputable def activeSlopes (Φ : ℤ) (f : ℤ × ℤ → ℝ) : Finset (ℝ × ℝ) :=
  (triangleGrid (Φ - 1)).image (fun x ↦ lowerTriSlope f x.1 x.2) ∪
  (triangleGrid (Φ - 2)).image (fun x ↦ upperTriSlope f x.1 x.2)

lemma mem_activeSlopes_of_isTwoDimensional_maximizerFinset {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) {p : ℝ × ℝ}
    (h2d : IsTwoDimensional (maximizerFinset Φ f p)) :
    p ∈ activeSlopes Φ f := by
  rw [isTwoDimensional_def] at h2d
  obtain ⟨a, b, h | h⟩ := h2d
  · have hsub : lowerTri a b ⊆ triangleGrid Φ :=
      h.trans (maximizerFinset_subset_triangleGrid Φ f p)
    rw [lowerTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff,
      mem_triangleGrid_iff] at hsub
    have hab : (a, b) ∈ triangleGrid (Φ - 1) := by rw [mem_triangleGrid_iff]; omega
    have hp := (lowerTri_subset_maximizerFinset_iff hf (by omega) (by omega) (by omega) p).mp h
    rw [activeSlopes, Finset.mem_union]
    left
    exact Finset.mem_image.mpr ⟨(a, b), hab, hp.symm⟩
  · have hsub : upperTri a b ⊆ triangleGrid Φ :=
      h.trans (maximizerFinset_subset_triangleGrid Φ f p)
    rw [upperTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff,
      mem_triangleGrid_iff] at hsub
    have hab : (a, b) ∈ triangleGrid (Φ - 2) := by rw [mem_triangleGrid_iff]; omega
    have hp := (upperTri_subset_maximizerFinset_iff hf (by omega) (by omega) (by omega) p).mp h
    rw [activeSlopes, Finset.mem_union]
    right
    exact Finset.mem_image.mpr ⟨(a, b), hab, hp.symm⟩

/-- The family $\mathcal{D}_f$ of two-dimensional maximizer sets of $f : T_\Phi \to \mathbb{R}$
(Section 2.4, line 265). -/
noncomputable def twoDimMaximizerFamily (Φ : ℤ) (f : ℤ × ℤ → ℝ) : Finset (Finset (ℤ × ℤ)) :=
  ((activeSlopes Φ f).image (maximizerFinset Φ f)).filter fun D ↦
    @decide (IsTwoDimensional D) (Classical.propDecidable _)

theorem mem_twoDimMaximizerFamily_iff {Φ : ℤ} {f : ℤ × ℤ → ℝ} (hf : IsMNaturalConcave Φ f)
    {D : Finset (ℤ × ℤ)} :
    D ∈ twoDimMaximizerFamily Φ f ↔
      IsTwoDimensional D ∧ ∃ p : ℝ × ℝ, D = maximizerFinset Φ f p := by
  simp only [twoDimMaximizerFamily, Finset.mem_filter, Finset.mem_image, decide_eq_true_eq]
  refine ⟨fun ⟨⟨p, _, hp⟩, h2d⟩ ↦ ⟨h2d, p, hp.symm⟩, fun ⟨h2d, p, hp⟩ ↦ ⟨⟨p, ?_, hp.symm⟩, h2d⟩⟩
  exact mem_activeSlopes_of_isTwoDimensional_maximizerFinset hf (hp ▸ h2d)

/-! ### Section 3.3: `Inverse-M^\natural-concave-Function` and Theorem 3.5 (`thm:LP_MN_function`) -/

/-- Optimality predicate for `Inverse-M^\natural-concave-Function` under the $\ell_1$-norm
(Section 3.3, line 418): $f : T_\Phi \to \mathbb{R}$ is $M^\natural$-concave and minimizes
$\|f - g\|_1$ over all $M^\natural$-concave functions on $T_\Phi$. -/
def IsInverseMNaturalOptimalL1 (Φ : ℤ) (g f : ℤ × ℤ → ℝ) : Prop :=
  IsMNaturalConcave Φ f ∧
    ∀ f' : ℤ × ℤ → ℝ, IsMNaturalConcave Φ f' → l1Dist Φ f g ≤ l1Dist Φ f' g

lemma isInverseMNaturalOptimalL1_def (Φ : ℤ) (g f : ℤ × ℤ → ℝ) :
    IsInverseMNaturalOptimalL1 Φ g f =
      (IsMNaturalConcave Φ f ∧
        ∀ f' : ℤ × ℤ → ℝ, IsMNaturalConcave Φ f' → l1Dist Φ f g ≤ l1Dist Φ f' g) := by
  rfl

/-- Optimality predicate for `Inverse-M^\natural-concave-Function` under the $\ell_\infty$-norm
(Section 3.3, line 418): $f : T_\Phi \to \mathbb{R}$ is $M^\natural$-concave and minimizes
$\|f - g\|_\infty$ over all $M^\natural$-concave functions on $T_\Phi$. -/
def IsInverseMNaturalOptimalLinf (Φ : ℤ) (g f : ℤ × ℤ → ℝ) : Prop :=
  IsMNaturalConcave Φ f ∧
    ∀ f' : ℤ × ℤ → ℝ, IsMNaturalConcave Φ f' → linfDist Φ f g ≤ linfDist Φ f' g

lemma isInverseMNaturalOptimalLinf_def (Φ : ℤ) (g f : ℤ × ℤ → ℝ) :
    IsInverseMNaturalOptimalLinf Φ g f =
      (IsMNaturalConcave Φ f ∧
        ∀ f' : ℤ × ℤ → ℝ, IsMNaturalConcave Φ f' → linfDist Φ f g ≤ linfDist Φ f' g) := by
  rfl

/-- Index type of the $3|T_{\Phi - 2}|$ linear inequality constraints encoding $M^\natural$-
concavity in Theorem 3.5 (lines 428–430). -/
abbrev MNaturalIneqIdx (Φ : ℤ) : Type :=
  Fin 3 × triangleGrid (Φ - 2)

theorem card_mNaturalIneqIdx (Φ : ℤ) :
    Fintype.card (MNaturalIneqIdx Φ) = 3 * (triangleGrid (Φ - 2)).card := by
  simp [MNaturalIneqIdx]

/-- Matrix $A_{\mathrm{MN}} \in \mathbb{R}^{(3|T_{\Phi - 2}|) \times |T_\Phi|}$ encoding the three
local $M^\natural$-concavity inequalities in the form $A_{\mathrm{MN}} f \ge 0$:
- row $(0, (k, h))$: $f(k + 1, h) + f(k, h + 1) - f(k, h) - f(k + 1, h + 1) \ge 0$,
- row $(1, (k, h))$: $f(k + 1, h + 1) + f(k + 1, h) - f(k, h + 1) - f(k + 2, h) \ge 0$,
- row $(2, (k, h))$: $f(k + 1, h + 1) + f(k, h + 1) - f(k + 1, h) - f(k, h + 2) \ge 0$. -/
def mNaturalIneqMatrix (Φ : ℤ) : Matrix (MNaturalIneqIdx Φ) (triangleGrid Φ) ℝ :=
  fun ⟨r, ⟨⟨k, h⟩, _⟩⟩ ⟨x, _⟩ ↦
    match r with
    | 0 =>
      (if x = (k + 1, h) then 1 else 0) + (if x = (k, h + 1) then 1 else 0) -
      (if x = (k, h) then 1 else 0) - (if x = (k + 1, h + 1) then 1 else 0)
    | 1 =>
      (if x = (k + 1, h + 1) then 1 else 0) + (if x = (k + 1, h) then 1 else 0) -
      (if x = (k, h + 1) then 1 else 0) - (if x = (k + 2, h) then 1 else 0)
    | 2 =>
      (if x = (k + 1, h + 1) then 1 else 0) + (if x = (k, h + 1) then 1 else 0) -
      (if x = (k + 1, h) then 1 else 0) - (if x = (k, h + 2) then 1 else 0)

private lemma sum_ite_mem_triangleGrid {Φ : ℤ} (f : ℤ × ℤ → ℝ) {p : ℤ × ℤ}
    (hp : p ∈ triangleGrid Φ) :
    (∑ x : triangleGrid Φ, (if x.1 = p then (1 : ℝ) else 0) * f x.1) = f p := by
  have : (∑ x : triangleGrid Φ, (if x.1 = p then (1 : ℝ) else 0) * f x.1) =
      ∑ x : triangleGrid Φ, if x = ⟨p, hp⟩ then f p else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : x.1 = p
    · have hx : x = ⟨p, hp⟩ := Subtype.ext h
      simp [hx]
    · have hx : x ≠ ⟨p, hp⟩ := fun h' ↦ h (congrArg Subtype.val h')
      simp [h, hx]
  rw [this]
  simp

theorem mulVec_mNaturalIneqMatrix_nonneg_iff (Φ : ℤ) (f : ℤ × ℤ → ℝ) :
    (∀ i : MNaturalIneqIdx Φ,
      0 ≤ (mNaturalIneqMatrix Φ *ᵥ fun x : triangleGrid Φ ↦ f x.1) i) ↔
    IsMNaturalConcave Φ f := by
  rw [isMNaturalConcave_iff_satisfiesLocalMNaturalIneq]
  have eval_row : ∀ (k h : ℤ) (hkh : (k, h) ∈ triangleGrid (Φ - 2)),
      (mNaturalIneqMatrix Φ *ᵥ fun x : triangleGrid Φ ↦ f x.1) ⟨0, ⟨(k, h), hkh⟩⟩ =
        f (k + 1, h) + f (k, h + 1) - f (k, h) - f (k + 1, h + 1) ∧
      (mNaturalIneqMatrix Φ *ᵥ fun x : triangleGrid Φ ↦ f x.1) ⟨1, ⟨(k, h), hkh⟩⟩ =
        f (k + 1, h + 1) + f (k + 1, h) - f (k, h + 1) - f (k + 2, h) ∧
      (mNaturalIneqMatrix Φ *ᵥ fun x : triangleGrid Φ ↦ f x.1) ⟨2, ⟨(k, h), hkh⟩⟩ =
        f (k + 1, h + 1) + f (k, h + 1) - f (k + 1, h) - f (k, h + 2) := by
    intro k h hkh
    rw [mem_triangleGrid_iff] at hkh
    have m00 : (k, h) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
    have m10 : (k + 1, h) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
    have m01 : (k, h + 1) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
    have m11 : (k + 1, h + 1) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
    have m20 : (k + 2, h) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
    have m02 : (k, h + 2) ∈ triangleGrid Φ := by rw [mem_triangleGrid_iff]; omega
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, mNaturalIneqMatrix, sub_mul, add_mul,
        Finset.sum_sub_distrib, Finset.sum_add_distrib,
        sum_ite_mem_triangleGrid f m00, sum_ite_mem_triangleGrid f m10,
        sum_ite_mem_triangleGrid f m01, sum_ite_mem_triangleGrid f m11,
        sum_ite_mem_triangleGrid f m20, sum_ite_mem_triangleGrid f m02]
  refine ⟨fun h k l hk hl hkl ↦ ?_, fun hf ⟨r, ⟨⟨k, l⟩, hkl⟩⟩ ↦ ?_⟩
  · have hmem : (k, l) ∈ triangleGrid (Φ - 2) := by rw [mem_triangleGrid_iff]; omega
    obtain ⟨e0, e1, e2⟩ := eval_row k l hmem
    have h0 := h ⟨0, ⟨(k, l), hmem⟩⟩
    have h1 := h ⟨1, ⟨(k, l), hmem⟩⟩
    have h2 := h ⟨2, ⟨(k, l), hmem⟩⟩
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨e0, e1, e2⟩ := eval_row k l hkl
    rw [mem_triangleGrid_iff] at hkl
    obtain ⟨h0, h1, h2⟩ := hf k l hkl.1 hkl.2.1 hkl.2.2
    fin_cases r
    · change 0 ≤ (mNaturalIneqMatrix Φ *ᵥ fun x : triangleGrid Φ ↦ f x.1) ⟨0, ⟨(k, l), _⟩⟩
      rw [e0]; linarith
    · change 0 ≤ (mNaturalIneqMatrix Φ *ᵥ fun x : triangleGrid Φ ↦ f x.1) ⟨1, ⟨(k, l), _⟩⟩
      rw [e1]; linarith
    · change 0 ≤ (mNaturalIneqMatrix Φ *ᵥ fun x : triangleGrid Φ ↦ f x.1) ⟨2, ⟨(k, l), _⟩⟩
      rw [e2]; linarith

/-- Variable index type for the linearized $\ell_1$-norm LP of Theorem 3.5:
$|T_\Phi|$ function variables $f(x)$ plus $|T_\Phi|$ auxiliary absolute-deviation
variables $z(x)$. -/
abbrev InverseMNL1Var (Φ : ℤ) : Type :=
  triangleGrid Φ ⊕ triangleGrid Φ

/-- Inequality constraint index type for the linearized $\ell_1$-norm and $\ell_\infty$-norm LPs of
Theorem 3.5: $3|T_{\Phi - 2}|$ local $M^\natural$-concavity constraints plus $2|T_\Phi|$ norm
linearization constraints $z(x) - f(x) \ge -g(x)$ and $z(x) + f(x) \ge g(x)$. -/
abbrev InverseMNLPIneq (Φ : ℤ) : Type :=
  MNaturalIneqIdx Φ ⊕ (Bool × triangleGrid Φ)

/-- Variable index type for the linearized $\ell_\infty$-norm LP of Theorem 3.5:
$|T_\Phi|$ function variables $f(x)$ plus $1$ auxiliary bound variable $t$. -/
abbrev InverseMNLinfVar (Φ : ℤ) : Type :=
  triangleGrid Φ ⊕ Unit

theorem card_inverseMNL1Var (Φ : ℤ) :
    Fintype.card (InverseMNL1Var Φ) = (triangleGrid Φ).card + (triangleGrid Φ).card := by
  simp [InverseMNL1Var]

theorem card_inverseMNLinfVar (Φ : ℤ) :
    Fintype.card (InverseMNLinfVar Φ) = (triangleGrid Φ).card + 1 := by
  simp [InverseMNLinfVar]

theorem card_inverseMNLPIneq (Φ : ℤ) :
    Fintype.card (InverseMNLPIneq Φ) =
      3 * (triangleGrid (Φ - 2)).card + 2 * (triangleGrid Φ).card := by
  simp [InverseMNLPIneq]

/-- Inequality matrix $A_{\ell_1}$ for the $\ell_1$-norm LP formulation of
`Inverse-M^\natural-concave-Function` (Theorem 3.5). -/
def inverseMNL1Matrix (Φ : ℤ) : Matrix (InverseMNLPIneq Φ) (InverseMNL1Var Φ) ℝ
  | Sum.inl i, Sum.inl x => mNaturalIneqMatrix Φ i x
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (false, y), Sum.inl x => if x = y then -1 else 0
  | Sum.inr (false, y), Sum.inr x => if x = y then 1 else 0
  | Sum.inr (true, y), Sum.inl x => if x = y then 1 else 0
  | Sum.inr (true, y), Sum.inr x => if x = y then 1 else 0

/-- Right-hand side vector $b_{\ell_1}$ for the $\ell_1$-norm LP formulation of
`Inverse-M^\natural-concave-Function` (Theorem 3.5). -/
def inverseMNL1Rhs (Φ : ℤ) (g : ℤ × ℤ → ℝ) : InverseMNLPIneq Φ → ℝ
  | Sum.inl _ => 0
  | Sum.inr (false, y) => -g y.1
  | Sum.inr (true, y) => g y.1

/-- Objective vector $c_{\ell_1}$ for the $\ell_1$-norm LP formulation of
`Inverse-M^\natural-concave-Function` (Theorem 3.5): $\sum_{x \in T_\Phi} z(x)$. -/
def inverseMNL1Obj (Φ : ℤ) : InverseMNL1Var Φ → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Inequality matrix $A_{\ell_\infty}$ for the $\ell_\infty$-norm LP formulation of
`Inverse-M^\natural-concave-Function` (Theorem 3.5). -/
def inverseMNLinfMatrix (Φ : ℤ) : Matrix (InverseMNLPIneq Φ) (InverseMNLinfVar Φ) ℝ
  | Sum.inl i, Sum.inl x => mNaturalIneqMatrix Φ i x
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (false, y), Sum.inl x => if x = y then -1 else 0
  | Sum.inr (false, _), Sum.inr () => 1
  | Sum.inr (true, y), Sum.inl x => if x = y then 1 else 0
  | Sum.inr (true, _), Sum.inr () => 1

/-- Objective vector $c_{\ell_\infty}$ for the $\ell_\infty$-norm LP formulation of
`Inverse-M^\natural-concave-Function` (Theorem 3.5): $t$. -/
def inverseMNLinfObj (Φ : ℤ) : InverseMNLinfVar Φ → ℝ
  | Sum.inl _ => 0
  | Sum.inr () => 1

theorem isMixedLPPrimalFeasible_inverseMNL1_iff (Φ : ℤ) (g f z : ℤ × ℤ → ℝ) :
    LinearProgramming.IsMixedLPPrimalFeasible
      (0 : Matrix Empty (InverseMNL1Var Φ) ℝ) 0
      (inverseMNL1Matrix Φ) (inverseMNL1Rhs Φ g)
      (Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun x : triangleGrid Φ ↦ z x.1)) ↔
    IsMNaturalConcave Φ f ∧ ∀ x ∈ triangleGrid Φ, |f x - g x| ≤ z x := by
  rw [LinearProgramming.isMixedLPPrimalFeasible_iff]
  have hEq : (0 : Matrix Empty (InverseMNL1Var Φ) ℝ) *ᵥ
      Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun x : triangleGrid Φ ↦ z x.1) = 0 := by
    ext i; exact Empty.elim i
  simp only [hEq, true_and, Sum.forall]
  have hMN : (∀ i : MNaturalIneqIdx Φ,
      inverseMNL1Rhs Φ g (Sum.inl i) ≤
        (inverseMNL1Matrix Φ *ᵥ
          Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun x : triangleGrid Φ ↦ z x.1))
          (Sum.inl i)) ↔ IsMNaturalConcave Φ f := by
    rw [← mulVec_mNaturalIneqMatrix_nonneg_iff Φ f]
    refine forall_congr' fun i ↦ ?_
    simp [Matrix.mulVec, dotProduct, inverseMNL1Matrix, inverseMNL1Rhs]
  rw [hMN]
  refine and_congr_right fun _ ↦ ?_
  have hfalse : ∀ y : triangleGrid Φ,
      (inverseMNL1Matrix Φ *ᵥ
        Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun x : triangleGrid Φ ↦ z x.1))
        (Sum.inr (false, y)) = -f y.1 + z y.1 := fun y ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseMNL1Matrix,
      Sum.elim_inl, Sum.elim_inr]
    have h1 : (∑ x : triangleGrid Φ, (if x = y then (-1 : ℝ) else 0) * f x.1) = -f y.1 := by
      simp
    have h2 : (∑ x : triangleGrid Φ, (if x = y then (1 : ℝ) else 0) * z x.1) = z y.1 := by
      simp
    rw [h1, h2]
  have htrue : ∀ y : triangleGrid Φ,
      (inverseMNL1Matrix Φ *ᵥ
        Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun x : triangleGrid Φ ↦ z x.1))
        (Sum.inr (true, y)) = f y.1 + z y.1 := fun y ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseMNL1Matrix,
      Sum.elim_inl, Sum.elim_inr]
    have h1 : (∑ x : triangleGrid Φ, (if x = y then (1 : ℝ) else 0) * f x.1) = f y.1 := by
      simp
    have h2 : (∑ x : triangleGrid Φ, (if x = y then (1 : ℝ) else 0) * z x.1) = z y.1 := by
      simp
    rw [h1, h2]
  constructor
  · intro h x hx
    have h1 := h (false, ⟨x, hx⟩)
    have h2 := h (true, ⟨x, hx⟩)
    rw [hfalse, inverseMNL1Rhs] at h1
    rw [htrue, inverseMNL1Rhs] at h2
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  · rintro habs ⟨b, y⟩
    cases b
    · rw [hfalse, inverseMNL1Rhs]
      have := (abs_sub_le_iff.mp (habs y.1 y.2)).1
      linarith
    · rw [htrue, inverseMNL1Rhs]
      have := (abs_sub_le_iff.mp (habs y.1 y.2)).2
      linarith

theorem isMixedLPPrimalFeasible_inverseMNLinf_iff {Φ : ℤ} (hΦ : 0 ≤ Φ)
    (g f : ℤ × ℤ → ℝ) (t : ℝ) :
    LinearProgramming.IsMixedLPPrimalFeasible
      (0 : Matrix Empty (InverseMNLinfVar Φ) ℝ) 0
      (inverseMNLinfMatrix Φ) (inverseMNL1Rhs Φ g)
      (Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun _ : Unit ↦ t)) ↔
    IsMNaturalConcave Φ f ∧ linfDist Φ f g ≤ t := by
  rw [LinearProgramming.isMixedLPPrimalFeasible_iff, linfDist_le_iff hΦ]
  have hEq : (0 : Matrix Empty (InverseMNLinfVar Φ) ℝ) *ᵥ
      Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun _ : Unit ↦ t) = 0 := by
    ext i; exact Empty.elim i
  simp only [hEq, true_and, Sum.forall]
  have hMN : (∀ i : MNaturalIneqIdx Φ,
      inverseMNL1Rhs Φ g (Sum.inl i) ≤
        (inverseMNLinfMatrix Φ *ᵥ
          Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun _ : Unit ↦ t))
          (Sum.inl i)) ↔ IsMNaturalConcave Φ f := by
    rw [← mulVec_mNaturalIneqMatrix_nonneg_iff Φ f]
    refine forall_congr' fun i ↦ ?_
    simp [Matrix.mulVec, dotProduct, inverseMNLinfMatrix, inverseMNL1Rhs]
  rw [hMN]
  refine and_congr_right fun _ ↦ ?_
  have hfalse : ∀ y : triangleGrid Φ,
      (inverseMNLinfMatrix Φ *ᵥ
        Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun _ : Unit ↦ t))
        (Sum.inr (false, y)) = -f y.1 + t := fun y ↦ by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseMNLinfMatrix]
  have htrue : ∀ y : triangleGrid Φ,
      (inverseMNLinfMatrix Φ *ᵥ
        Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun _ : Unit ↦ t))
        (Sum.inr (true, y)) = f y.1 + t := fun y ↦ by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, inverseMNLinfMatrix]
  constructor
  · intro h x hx
    have h1 := h (false, ⟨x, hx⟩)
    have h2 := h (true, ⟨x, hx⟩)
    rw [hfalse, inverseMNL1Rhs] at h1
    rw [htrue, inverseMNL1Rhs] at h2
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  · rintro habs ⟨b, y⟩
    cases b
    · rw [hfalse, inverseMNL1Rhs]
      have := (abs_sub_le_iff.mp (habs y.1 y.2)).1
      linarith
    · rw [htrue, inverseMNL1Rhs]
      have := (abs_sub_le_iff.mp (habs y.1 y.2)).2
      linarith

/-- **Theorem 3.5 ($\ell_1$-norm)** (`thm:LP_MN_function`, Section 3.3, lines 421–433):
`Inverse-M^\natural-concave-Function` under the $\ell_1$-norm is equivalent to the linear program
$\min c_{\ell_1}^\top (f, z)$ subject to $A_{\ell_1}(f, z) \ge b_{\ell_1}$ (which adds
$|T_\Phi| \le |T_\Phi|$ variables and $2|T_\Phi| \le 2|T_\Phi|$ constraints to the
$3|T_{\Phi - 2}|$-constraint $M^\natural$-concavity system), and admits an optimal solution. -/
theorem inverseMNaturalConcave_lp_l1 (Φ : ℤ) (g : ℤ × ℤ → ℝ) :
    (Fintype.card (InverseMNL1Var Φ) - Fintype.card (triangleGrid Φ) ≤
      (triangleGrid Φ).card) ∧
    (Fintype.card (InverseMNLPIneq Φ) - Fintype.card (MNaturalIneqIdx Φ) ≤
      2 * (triangleGrid Φ).card) ∧
    (∀ f : ℤ × ℤ → ℝ,
      IsInverseMNaturalOptimalL1 Φ g f ↔
        LinearProgramming.IsMixedLPPrimalOptimal
          (0 : Matrix Empty (InverseMNL1Var Φ) ℝ) 0
          (inverseMNL1Matrix Φ) (inverseMNL1Rhs Φ g) (inverseMNL1Obj Φ)
          (Sum.elim (fun x : triangleGrid Φ ↦ f x.1)
            (fun x : triangleGrid Φ ↦ |f x.1 - g x.1|))) ∧
    (∃ f : ℤ × ℤ → ℝ, IsInverseMNaturalOptimalL1 Φ g f) := by
  have hobj : ∀ f z : ℤ × ℤ → ℝ,
      inverseMNL1Obj Φ ⬝ᵥ
        Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun x : triangleGrid Φ ↦ z x.1) =
      ∑ x ∈ triangleGrid Φ, z x := fun f z ↦ by
    simp only [dotProduct, Fintype.sum_sum_type, inverseMNL1Obj, Sum.elim_inl, Sum.elim_inr,
      zero_mul, one_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.univ_eq_attach, Finset.sum_attach]
  have hopt_iff : ∀ f : ℤ × ℤ → ℝ,
      IsInverseMNaturalOptimalL1 Φ g f ↔
        LinearProgramming.IsMixedLPPrimalOptimal
          (0 : Matrix Empty (InverseMNL1Var Φ) ℝ) 0
          (inverseMNL1Matrix Φ) (inverseMNL1Rhs Φ g) (inverseMNL1Obj Φ)
          (Sum.elim (fun x : triangleGrid Φ ↦ f x.1)
            (fun x : triangleGrid Φ ↦ |f x.1 - g x.1|)) := fun f ↦ by
    rw [LinearProgramming.isMixedLPPrimalOptimal_iff,
      isMixedLPPrimalFeasible_inverseMNL1_iff Φ g f (fun p ↦ |f p - g p|),
      hobj f (fun p ↦ |f p - g p|)]
    refine ⟨fun ⟨hf, hmin⟩ ↦ ⟨⟨hf, fun _ _ ↦ le_rfl⟩, fun w hw ↦ ?_⟩,
      fun ⟨⟨hf, _⟩, hmin⟩ ↦ ⟨hf, fun f' hf' ↦ ?_⟩⟩
    · let f' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inl ⟨x, hx⟩) else 0
      let z' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inr ⟨x, hx⟩) else 0
      have hw_eq : w = Sum.elim (fun x : triangleGrid Φ ↦ f' x.1)
          (fun x : triangleGrid Φ ↦ z' x.1) := by
        ext (x | x)
        · simp only [Sum.elim_inl, f', x.2, ↓reduceDIte]
        · simp only [Sum.elim_inr, z', x.2, ↓reduceDIte]
      rw [hw_eq, isMixedLPPrimalFeasible_inverseMNL1_iff Φ g f' z'] at hw
      rw [hw_eq, hobj f' z']
      calc (∑ x ∈ triangleGrid Φ, |f x - g x|)
          = l1Dist Φ f g := (l1Dist_def Φ f g).symm
        _ ≤ l1Dist Φ f' g := hmin f' hw.1
        _ = ∑ x ∈ triangleGrid Φ, |f' x - g x| := l1Dist_def Φ f' g
        _ ≤ ∑ x ∈ triangleGrid Φ, z' x := Finset.sum_le_sum fun x hx ↦ hw.2 x hx
    · have hfeas' : LinearProgramming.IsMixedLPPrimalFeasible
          (0 : Matrix Empty (InverseMNL1Var Φ) ℝ) 0
          (inverseMNL1Matrix Φ) (inverseMNL1Rhs Φ g)
          (Sum.elim (fun x : triangleGrid Φ ↦ f' x.1)
            (fun x : triangleGrid Φ ↦ |f' x.1 - g x.1|)) := by
        rw [isMixedLPPrimalFeasible_inverseMNL1_iff Φ g f' (fun p ↦ |f' p - g p|)]
        exact ⟨hf', fun _ _ ↦ le_rfl⟩
      have hle := hmin _ hfeas'
      rw [hobj f' (fun p ↦ |f' p - g p|)] at hle
      rw [l1Dist_def, l1Dist_def]
      exact hle
  refine ⟨by simp, by simp, hopt_iff, ?_⟩
  have hfeas0 : ∃ w : InverseMNL1Var Φ → ℝ,
      LinearProgramming.IsMixedLPPrimalFeasible
        (0 : Matrix Empty (InverseMNL1Var Φ) ℝ) 0
        (inverseMNL1Matrix Φ) (inverseMNL1Rhs Φ g) w := by
    refine ⟨Sum.elim (fun x : triangleGrid Φ ↦ (0 : ℝ))
      (fun x : triangleGrid Φ ↦ |(0 : ℝ) - g x.1|), ?_⟩
    rw [isMixedLPPrimalFeasible_inverseMNL1_iff Φ g (fun _ ↦ 0) (fun p ↦ |0 - g p|)]
    refine ⟨?_, fun _ _ ↦ le_rfl⟩
    rw [isMNaturalConcave_iff_satisfiesLocalMNaturalIneq]
    intro _ _ _ _ _; simp
  have hbdd : BddBelow ((inverseMNL1Obj Φ ⬝ᵥ ·) ''
      {w | LinearProgramming.IsMixedLPPrimalFeasible
        (0 : Matrix Empty (InverseMNL1Var Φ) ℝ) 0
        (inverseMNL1Matrix Φ) (inverseMNL1Rhs Φ g) w}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    change LinearProgramming.IsMixedLPPrimalFeasible _ _ _ _ w at hw
    let f' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inl ⟨x, hx⟩) else 0
    let z' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inr ⟨x, hx⟩) else 0
    have hw_eq : w = Sum.elim (fun x : triangleGrid Φ ↦ f' x.1)
        (fun x : triangleGrid Φ ↦ z' x.1) := by
      ext (x | x)
      · simp only [Sum.elim_inl, f', x.2, ↓reduceDIte]
      · simp only [Sum.elim_inr, z', x.2, ↓reduceDIte]
    rw [hw_eq, isMixedLPPrimalFeasible_inverseMNL1_iff Φ g f' z'] at hw
    dsimp only
    rw [hw_eq, hobj f' z']
    exact Finset.sum_nonneg fun x hx ↦ (abs_nonneg _).trans (hw.2 x hx)
  obtain ⟨w, _, _, hw_opt, _⟩ :=
    LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow hfeas0 hbdd
  let f : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inl ⟨x, hx⟩) else 0
  let z : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inr ⟨x, hx⟩) else 0
  have hw_eq : w = Sum.elim (fun x : triangleGrid Φ ↦ f x.1)
      (fun x : triangleGrid Φ ↦ z x.1) := by
    ext (x | x)
    · simp only [Sum.elim_inl, f, x.2, ↓reduceDIte]
    · simp only [Sum.elim_inr, z, x.2, ↓reduceDIte]
  have hw_feas := hw_opt.isMixedLPPrimalFeasible
  rw [hw_eq, isMixedLPPrimalFeasible_inverseMNL1_iff Φ g f z] at hw_feas
  refine ⟨f, hw_feas.1, fun f' hf' ↦ ?_⟩
  have hfeas' : LinearProgramming.IsMixedLPPrimalFeasible
      (0 : Matrix Empty (InverseMNL1Var Φ) ℝ) 0
      (inverseMNL1Matrix Φ) (inverseMNL1Rhs Φ g)
      (Sum.elim (fun x : triangleGrid Φ ↦ f' x.1)
        (fun x : triangleGrid Φ ↦ |f' x.1 - g x.1|)) := by
    rw [isMixedLPPrimalFeasible_inverseMNL1_iff Φ g f' (fun p ↦ |f' p - g p|)]
    exact ⟨hf', fun _ _ ↦ le_rfl⟩
  have hle := hw_opt.le_dotProduct hfeas'
  rw [hw_eq, hobj f z, hobj f' (fun p ↦ |f' p - g p|)] at hle
  rw [l1Dist_def, l1Dist_def]
  exact (Finset.sum_le_sum fun x hx ↦ hw_feas.2 x hx).trans hle

/-- **Theorem 3.5 ($\ell_\infty$-norm)** (`thm:LP_MN_function`, Section 3.3, lines 421–433):
`Inverse-M^\natural-concave-Function` under the $\ell_\infty$-norm ($\Phi > 0$) is equivalent to
the linear program $\min c_{\ell_\infty}^\top (f, t)$ subject to
$A_{\ell_\infty}(f, t) \ge b_{\ell_1}$ (which adds $1 \le |T_\Phi|$ variable and
$2|T_\Phi| \le 2|T_\Phi|$ constraints to the $3|T_{\Phi - 2}|$-constraint $M^\natural$-concavity
system), and admits an optimal solution. -/
theorem inverseMNaturalConcave_lp_linf {Φ : ℤ} (hΦ : 0 < Φ) (g : ℤ × ℤ → ℝ) :
    (Fintype.card (InverseMNLinfVar Φ) - Fintype.card (triangleGrid Φ) ≤
      (triangleGrid Φ).card) ∧
    (Fintype.card (InverseMNLPIneq Φ) - Fintype.card (MNaturalIneqIdx Φ) ≤
      2 * (triangleGrid Φ).card) ∧
    (∀ f : ℤ × ℤ → ℝ,
      IsInverseMNaturalOptimalLinf Φ g f ↔
        LinearProgramming.IsMixedLPPrimalOptimal
          (0 : Matrix Empty (InverseMNLinfVar Φ) ℝ) 0
          (inverseMNLinfMatrix Φ) (inverseMNL1Rhs Φ g) (inverseMNLinfObj Φ)
          (Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun _ : Unit ↦ linfDist Φ f g))) ∧
    (∃ f : ℤ × ℤ → ℝ, IsInverseMNaturalOptimalLinf Φ g f) := by
  have hcard_pos : 1 ≤ (triangleGrid Φ).card :=
    Finset.card_pos.mpr (triangleGrid_nonempty hΦ.le)
  have hobj : ∀ (f : ℤ × ℤ → ℝ) (t : ℝ),
      inverseMNLinfObj Φ ⬝ᵥ
        Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun _ : Unit ↦ t) = t := fun f t ↦ by
    simp [dotProduct, Fintype.sum_sum_type, inverseMNLinfObj]
  have hopt_iff : ∀ f : ℤ × ℤ → ℝ,
      IsInverseMNaturalOptimalLinf Φ g f ↔
        LinearProgramming.IsMixedLPPrimalOptimal
          (0 : Matrix Empty (InverseMNLinfVar Φ) ℝ) 0
          (inverseMNLinfMatrix Φ) (inverseMNL1Rhs Φ g) (inverseMNLinfObj Φ)
          (Sum.elim (fun x : triangleGrid Φ ↦ f x.1)
            (fun _ : Unit ↦ linfDist Φ f g)) := fun f ↦ by
    rw [LinearProgramming.isMixedLPPrimalOptimal_iff,
      isMixedLPPrimalFeasible_inverseMNLinf_iff hΦ.le g f (linfDist Φ f g),
      hobj f (linfDist Φ f g)]
    refine ⟨fun ⟨hf, hmin⟩ ↦ ⟨⟨hf, le_rfl⟩, fun w hw ↦ ?_⟩,
      fun ⟨⟨hf, _⟩, hmin⟩ ↦ ⟨hf, fun f' hf' ↦ ?_⟩⟩
    · let f' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inl ⟨x, hx⟩) else 0
      let t' : ℝ := w (Sum.inr ())
      have hw_eq : w = Sum.elim (fun x : triangleGrid Φ ↦ f' x.1) (fun _ : Unit ↦ t') := by
        ext (x | ⟨⟩)
        · simp only [Sum.elim_inl, f', x.2, ↓reduceDIte]
        · rfl
      rw [hw_eq, isMixedLPPrimalFeasible_inverseMNLinf_iff hΦ.le g f' t'] at hw
      rw [hw_eq, hobj f' t']
      exact (hmin f' hw.1).trans hw.2
    · have hfeas' : LinearProgramming.IsMixedLPPrimalFeasible
          (0 : Matrix Empty (InverseMNLinfVar Φ) ℝ) 0
          (inverseMNLinfMatrix Φ) (inverseMNL1Rhs Φ g)
          (Sum.elim (fun x : triangleGrid Φ ↦ f' x.1)
            (fun _ : Unit ↦ linfDist Φ f' g)) := by
        rw [isMixedLPPrimalFeasible_inverseMNLinf_iff hΦ.le g f' (linfDist Φ f' g)]
        exact ⟨hf', le_rfl⟩
      have hle := hmin _ hfeas'
      rw [hobj f' (linfDist Φ f' g)] at hle
      exact hle
  refine ⟨by simp [hcard_pos], by simp, hopt_iff, ?_⟩
  have hfeas0 : ∃ w : InverseMNLinfVar Φ → ℝ,
      LinearProgramming.IsMixedLPPrimalFeasible
        (0 : Matrix Empty (InverseMNLinfVar Φ) ℝ) 0
        (inverseMNLinfMatrix Φ) (inverseMNL1Rhs Φ g) w := by
    refine ⟨Sum.elim (fun x : triangleGrid Φ ↦ (0 : ℝ))
      (fun _ : Unit ↦ linfDist Φ (fun _ ↦ 0) g), ?_⟩
    rw [isMixedLPPrimalFeasible_inverseMNLinf_iff hΦ.le g (fun _ ↦ 0) (linfDist Φ (fun _ ↦ 0) g)]
    refine ⟨?_, le_rfl⟩
    rw [isMNaturalConcave_iff_satisfiesLocalMNaturalIneq]
    intro _ _ _ _ _; simp
  have hbdd : BddBelow ((inverseMNLinfObj Φ ⬝ᵥ ·) ''
      {w | LinearProgramming.IsMixedLPPrimalFeasible
        (0 : Matrix Empty (InverseMNLinfVar Φ) ℝ) 0
        (inverseMNLinfMatrix Φ) (inverseMNL1Rhs Φ g) w}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    change LinearProgramming.IsMixedLPPrimalFeasible _ _ _ _ w at hw
    let f' : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inl ⟨x, hx⟩) else 0
    let t' : ℝ := w (Sum.inr ())
    have hw_eq : w = Sum.elim (fun x : triangleGrid Φ ↦ f' x.1) (fun _ : Unit ↦ t') := by
      ext (x | ⟨⟩)
      · simp only [Sum.elim_inl, f', x.2, ↓reduceDIte]
      · rfl
    rw [hw_eq, isMixedLPPrimalFeasible_inverseMNLinf_iff hΦ.le g f' t'] at hw
    dsimp only
    rw [hw_eq, hobj f' t']
    exact (linfDist_nonneg Φ f' g).trans hw.2
  obtain ⟨w, _, _, hw_opt, _⟩ :=
    LinearProgramming.exists_isMixedLPPrimalOptimal_and_dualOptimal_of_bddBelow hfeas0 hbdd
  let f : ℤ × ℤ → ℝ := fun x ↦ if hx : x ∈ triangleGrid Φ then w (Sum.inl ⟨x, hx⟩) else 0
  let t : ℝ := w (Sum.inr ())
  have hw_eq : w = Sum.elim (fun x : triangleGrid Φ ↦ f x.1) (fun _ : Unit ↦ t) := by
    ext (x | ⟨⟩)
    · simp only [Sum.elim_inl, f, x.2, ↓reduceDIte]
    · rfl
  have hw_feas := hw_opt.isMixedLPPrimalFeasible
  rw [hw_eq, isMixedLPPrimalFeasible_inverseMNLinf_iff hΦ.le g f t] at hw_feas
  refine ⟨f, hw_feas.1, fun f' hf' ↦ ?_⟩
  have hfeas' : LinearProgramming.IsMixedLPPrimalFeasible
      (0 : Matrix Empty (InverseMNLinfVar Φ) ℝ) 0
      (inverseMNLinfMatrix Φ) (inverseMNL1Rhs Φ g)
      (Sum.elim (fun x : triangleGrid Φ ↦ f' x.1) (fun _ : Unit ↦ linfDist Φ f' g)) := by
    rw [isMixedLPPrimalFeasible_inverseMNLinf_iff hΦ.le g f' (linfDist Φ f' g)]
    exact ⟨hf', le_rfl⟩
  have hle := hw_opt.le_dotProduct hfeas'
  rw [hw_eq, hobj f t, hobj f' (linfDist Φ f' g)] at hle
  exact hw_feas.2.trans hle

end Papers.arxiv_2406_06152
