module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.NCVaRDecomp

/-!
# NCVaR Bellman Operator Properties P1–P4 (Lemma 1)

Formalization of Lemma 1 from Section 4 of
Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk* (`arXiv:2405.01718v1`):

* **P1 (Monotonicity)**: `ncvarBellmanActionVal_mono`, `ncvarBellmanOp_mono`,
  `normNCVaRBellmanActionVal_mono`, `normNCVaRBellmanOp_mono`.
* **P2 (Translation invariance)**: `ncvarBellmanActionVal_add_const`, `ncvarBellmanOp_add_const`,
  `normNCVaRBellmanActionVal_add_const`, `normNCVaRBellmanOp_add_const`.
* **P3 ($\gamma$-Contraction)**: `abs_ncvarBellmanActionVal_sub_le`,
  `abs_ncvarBellmanOp_sub_le`, `abs_normNCVaRBellmanActionVal_sub_le`,
  `abs_normNCVaRBellmanOp_sub_le`.
* **P4 (Perspective concavity preservation)**: `concaveOn_mul_ncvarBellmanActionVal`,
  `concaveOn_mul_ncvarBellmanOp`, `concaveOn_mul_normNCVaRBellmanActionVal`,
  `concaveOn_mul_normNCVaRBellmanOp`, `concaveOn_xi_ncvarBellmanActionVal`,
  `concaveOn_xi_normNCVaRBellmanActionVal`.

## Source correspondence

* Section 4: Lemma 1 (`\label{lem:EBOprop}`, `\eqref{eq:EBO}`).
-/

public section

open Filter MeasureTheory Set ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_01718

section BellmanOperatorProperties

private lemma normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal_comp {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (x : S) (y : ℝ) (a : A) :
    normNCVaRBellmanActionVal P C κ γ V x y a =
      ncvarBellmanActionVal P C κ γ (fun x' u ↦ V x' (u / κ x a)) x y a := by
  rw [normNCVaRBellmanActionVal_apply, ncvarBellmanActionVal_apply]

private lemma mul_mem_Ioc_of_mem_ncvarXiSet {S : Type*} [Fintype S] {y κxa : ℝ} (hy : 0 < y)
    {p : S → ℝ} {ξ : S → ℝ} (hξ : ξ ∈ ncvarXiSet y κxa p) {x' : S} (hne : ξ x' ≠ 0) :
    y * ξ x' ∈ Set.Ioc 0 κxa :=
  ⟨mul_pos hy (lt_of_le_of_ne ((mem_ncvarXiSet_iff.mp hξ).1 x').1 (Ne.symm hne)),
    (mul_mem_Icc_of_mem_ncvarXiSet hy hξ x').2⟩

private lemma bddAbove_ncvarXiSet_image {S : Type*} [Fintype S] {y κxa : ℝ} (hy : 0 < y)
    {p : S → ℝ} (hp : IsProbDist p) {V : S → ℝ → ℝ}
    (hV_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc 0 κxa, V x' y' ≤ M) :
    BddAbove ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (y * ξ x') * p x') ''
      ncvarXiSet y κxa p) := by
  rcases hV_bdd with ⟨M, hM⟩; refine ⟨max M 0, ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
  have hξ' := mem_ncvarXiSet_iff.mp hξ
  calc ∑ x' : S, ξ x' * V x' (y * ξ x') * p x'
      ≤ ∑ x' : S, ξ x' * max M 0 * p x' := by
        refine Finset.sum_le_sum fun x' _ ↦ ?_
        by_cases hξ0 : ξ x' = 0
        · simp [hξ0]
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((hM x' _ (mul_mem_Ioc_of_mem_ncvarXiSet hy hξ hξ0)).trans (le_max_left M 0))
              (hξ'.1 x').1) (hp.nonneg x')
    _ = (∑ x' : S, ξ x' * p x') * max M 0 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
    _ = max M 0 := by rw [hξ'.2, one_mul]

/-- **Lemma 1, Property P1 (Monotonicity of `ncvarBellmanActionVal`)**: if $0 \le \gamma$,
$0 < y \le \kappa(x, a)$, and $V_1(x', y') \le V_2(x', y')$ for all $x' \in S$ and
$y' \in (0, \kappa(x, a)]$, with $V_2$ bounded above on $S \times (0, \kappa(x, a)]$, then
`ncvarBellmanActionVal P C κ γ V₁ x y a ≤ ncvarBellmanActionVal P C κ γ V₂ x y a`. -/
theorem ncvarBellmanActionVal_mono {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} {y : ℝ} {a : A} (hy : 0 < y) (hyκ : y ≤ κ x a)
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc 0 (κ x a), V₁ x' y' ≤ V₂ x' y')
    (hV₂_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc 0 (κ x a), V₂ x' y' ≤ M) :
    ncvarBellmanActionVal P C κ γ V₁ x y a ≤ ncvarBellmanActionVal P C κ γ V₂ x y a := by
  set p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  have hne : (ncvarXiSet y (κ x a) p).Nonempty := (nonempty_ncvarXiSet_iff hy hp).mpr hyκ
  have hbdd₂ := bddAbove_ncvarXiSet_image hy hp hV₂_bdd
  rw [ncvarBellmanActionVal_apply, ncvarBellmanActionVal_apply]
  have hsup : sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V₁ x' (y * ξ x') * p x') ''
      ncvarXiSet y (κ x a) p) ≤
        sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V₂ x' (y * ξ x') * p x') ''
          ncvarXiSet y (κ x a) p) := by
    refine csSup_le (hne.image _) ?_; rintro _ ⟨ξ, hξ, rfl⟩
    have hξ' := mem_ncvarXiSet_iff.mp hξ
    refine (Finset.sum_le_sum fun x' _ ↦ ?_).trans (le_csSup hbdd₂ ⟨ξ, hξ, rfl⟩)
    by_cases hξ0 : ξ x' = 0
    · simp [hξ0]
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hV x' _ (mul_mem_Ioc_of_mem_ncvarXiSet hy hξ hξ0))
          (hξ'.1 x').1) (hp.nonneg x')
  linarith [mul_le_mul_of_nonneg_left hsup hγ]

/-- **Lemma 1, Property P1 (Monotonicity of `ncvarBellmanOp`)**: if $0 \le \gamma$, $0 < y$,
$\forall a,\, y \le \kappa(x, a)$, and $V_1(x', y') \le V_2(x', y')$ on each interval
$(0, \kappa(x, a)]$, then `ncvarBellmanOp P C κ γ V₁ x y ≤ ncvarBellmanOp P C κ γ V₂ x y`. -/
theorem ncvarBellmanOp_mono {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a)
    (hV : ∀ a x', ∀ y' ∈ Set.Ioc 0 (κ x a), V₁ x' y' ≤ V₂ x' y')
    (hV₂_bdd : ∀ a, ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc 0 (κ x a), V₂ x' y' ≤ M) :
    ncvarBellmanOp P C κ γ V₁ x y ≤ ncvarBellmanOp P C κ γ V₂ x y := by
  rw [ncvarBellmanOp_apply, ncvarBellmanOp_apply]
  refine Finset.le_inf' Finset.univ_nonempty _ fun a ha ↦
    (Finset.inf'_le (fun a' ↦ ncvarBellmanActionVal P C κ γ V₁ x y a') ha).trans
      (ncvarBellmanActionVal_mono P C κ hγ hy (hyκ a) (hV a) (hV₂_bdd a))

/-- **Lemma 1, Property P1 (Monotonicity of `normNCVaRBellmanActionVal`)**: if $0 \le \gamma$,
$0 < y \le \kappa(x, a)$, and $V_1(x', y') \le V_2(x', y')$ for all $x' \in S$ and
$y' \in (0, 1]$, with $V_2$ bounded above on $S \times (0, 1]$, then
`normNCVaRBellmanActionVal P C κ γ V₁ x y a ≤ normNCVaRBellmanActionVal P C κ γ V₂ x y a`. -/
theorem normNCVaRBellmanActionVal_mono {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} {y : ℝ} {a : A} (hy : 0 < y) (hyκ : y ≤ κ x a)
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, V₁ x' y' ≤ V₂ x' y')
    (hV₂_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, V₂ x' y' ≤ M) :
    normNCVaRBellmanActionVal P C κ γ V₁ x y a ≤ normNCVaRBellmanActionVal P C κ γ V₂ x y a := by
  have hκ_pos : 0 < κ x a := hy.trans_le hyκ; rcases hV₂_bdd with ⟨M, hM⟩
  rw [normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal_comp,
    normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal_comp]
  exact ncvarBellmanActionVal_mono P C κ hγ hy hyκ
    (fun x' u hu ↦ hV x' (u / κ x a) ⟨div_pos hu.1 hκ_pos, (div_le_one hκ_pos).mpr hu.2⟩)
    ⟨M, fun x' u hu ↦ hM x' (u / κ x a) ⟨div_pos hu.1 hκ_pos, (div_le_one hκ_pos).mpr hu.2⟩⟩

/-- **Lemma 1, Property P1 (Monotonicity of `normNCVaRBellmanOp`)**: if $0 \le \gamma$, $0 < y$,
$\forall a,\, y \le \kappa(x, a)$, and $V_1(x', y') \le V_2(x', y')$ for all $x' \in S$ and
$y' \in (0, 1]$, with $V_2$ bounded above on $S \times (0, 1]$, then
`normNCVaRBellmanOp P C κ γ V₁ x y ≤ normNCVaRBellmanOp P C κ γ V₂ x y`. -/
theorem normNCVaRBellmanOp_mono {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a)
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, V₁ x' y' ≤ V₂ x' y')
    (hV₂_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, V₂ x' y' ≤ M) :
    normNCVaRBellmanOp P C κ γ V₁ x y ≤ normNCVaRBellmanOp P C κ γ V₂ x y := by
  rw [normNCVaRBellmanOp_apply, normNCVaRBellmanOp_apply]
  refine Finset.le_inf' Finset.univ_nonempty _ fun a ha ↦
    (Finset.inf'_le (fun a' ↦ normNCVaRBellmanActionVal P C κ γ V₁ x y a') ha).trans
      (normNCVaRBellmanActionVal_mono P C κ hγ hy (hyκ a) hV hV₂_bdd)

private lemma finset_inf'_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) : s.inf' hs (fun a ↦ f a + c) = s.inf' hs f + c := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun a ha ↦ by linarith [Finset.inf'_le f ha])
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  rw [hmin]; exact Finset.inf'_le (fun a ↦ f a + c) ha₀

/-- **Lemma 1, Property P2 (Translation Invariance of `ncvarBellmanActionVal`)**: adding a constant
$c \in \mathbb{R}$ to $V$ shifts `ncvarBellmanActionVal` by $\gamma c$. -/
theorem ncvarBellmanActionVal_add_const {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (c : ℝ) {x : S} {y : ℝ} {a : A} (hy : 0 < y) (hyκ : y ≤ κ x a)
    (hV_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc 0 (κ x a), V x' y' ≤ M) :
    ncvarBellmanActionVal P C κ γ (fun x' y' ↦ V x' y' + c) x y a =
      ncvarBellmanActionVal P C κ γ V x y a + γ * c := by
  set p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  have hne : (ncvarXiSet y (κ x a) p).Nonempty := (nonempty_ncvarXiSet_iff hy hp).mpr hyκ
  have hbdd := bddAbove_ncvarXiSet_image hy hp hV_bdd
  have hbdd_c : BddAbove ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * (V x' (y * ξ x') + c) * p x') ''
      ncvarXiSet y (κ x a) p) := by
    rcases hV_bdd with ⟨M, hM⟩
    exact bddAbove_ncvarXiSet_image (V := fun x' y' ↦ V x' y' + c) hy hp
      ⟨M + c, fun x' y' hy' ↦ by linarith [hM x' y' hy']⟩
  have hshift : ∀ ξ ∈ ncvarXiSet y (κ x a) p,
      (∑ x' : S, ξ x' * (V x' (y * ξ x') + c) * p x') =
        (∑ x' : S, ξ x' * V x' (y * ξ x') * p x') + c := fun ξ hξ ↦ by
    rw [mem_ncvarXiSet_iff] at hξ
    calc ∑ x' : S, ξ x' * (V x' (y * ξ x') + c) * p x'
        = (∑ x' : S, ξ x' * V x' (y * ξ x') * p x') + (∑ x' : S, ξ x' * p x') * c := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x' _ ↦ by ring
      _ = (∑ x' : S, ξ x' * V x' (y * ξ x') * p x') + c := by rw [hξ.2, one_mul]
  have hsup : sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * (V x' (y * ξ x') + c) * p x') ''
      ncvarXiSet y (κ x a) p) =
        sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (y * ξ x') * p x') ''
          ncvarXiSet y (κ x a) p) + c := by
    refine le_antisymm (csSup_le (hne.image _) ?_) ?_
    · rintro _ ⟨ξ, hξ, rfl⟩; dsimp only; rw [hshift ξ hξ]; linarith [le_csSup hbdd ⟨ξ, hξ, rfl⟩]
    · have hle : sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * V x' (y * ξ x') * p x') ''
          ncvarXiSet y (κ x a) p) ≤
            sSup ((fun ξ : S → ℝ ↦ ∑ x' : S, ξ x' * (V x' (y * ξ x') + c) * p x') ''
              ncvarXiSet y (κ x a) p) - c := by
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨ξ, hξ, rfl⟩; rw [le_sub_iff_add_le]; dsimp only; rw [← hshift ξ hξ]
        exact le_csSup hbdd_c ⟨ξ, hξ, rfl⟩
      linarith
  rw [ncvarBellmanActionVal_apply, ncvarBellmanActionVal_apply, hsup]; ring

/-- **Lemma 1, Property P2 (Translation Invariance of `ncvarBellmanOp`)**: adding a constant
$c \in \mathbb{R}$ to $V$ shifts `ncvarBellmanOp` by $\gamma c$. -/
theorem ncvarBellmanOp_add_const {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (c : ℝ) {x : S} {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a)
    (hV_bdd : ∀ a, ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc 0 (κ x a), V x' y' ≤ M) :
    ncvarBellmanOp P C κ γ (fun x' y' ↦ V x' y' + c) x y =
      ncvarBellmanOp P C κ γ V x y + γ * c := by
  rw [ncvarBellmanOp_apply, ncvarBellmanOp_apply]
  have hcongr : (fun a : A ↦ ncvarBellmanActionVal P C κ γ (fun x' y' ↦ V x' y' + c) x y a) =
      fun a : A ↦ ncvarBellmanActionVal P C κ γ V x y a + γ * c :=
    funext fun a ↦ ncvarBellmanActionVal_add_const P C κ γ V c hy (hyκ a) (hV_bdd a)
  rw [hcongr, finset_inf'_add_const]

/-- **Lemma 1, Property P2 (Translation Invariance of `normNCVaRBellmanActionVal`)**: adding a
constant $c \in \mathbb{R}$ to $V$ shifts `normNCVaRBellmanActionVal` by $\gamma c$. -/
theorem normNCVaRBellmanActionVal_add_const {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (c : ℝ) {x : S} {y : ℝ} {a : A} (hy : 0 < y) (hyκ : y ≤ κ x a)
    (hV_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, V x' y' ≤ M) :
    normNCVaRBellmanActionVal P C κ γ (fun x' y' ↦ V x' y' + c) x y a =
      normNCVaRBellmanActionVal P C κ γ V x y a + γ * c := by
  have hκ_pos : 0 < κ x a := hy.trans_le hyκ
  rcases hV_bdd with ⟨M, hM⟩
  rw [normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal_comp,
    normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal_comp]
  exact ncvarBellmanActionVal_add_const P C κ γ (fun x' u ↦ V x' (u / κ x a)) c hy hyκ
    ⟨M, fun x' u hu ↦ hM x' (u / κ x a) ⟨div_pos hu.1 hκ_pos, (div_le_one hκ_pos).mpr hu.2⟩⟩

/-- **Lemma 1, Property P2 (Translation Invariance of `normNCVaRBellmanOp`)**: adding a constant
$c \in \mathbb{R}$ to $V$ shifts `normNCVaRBellmanOp` by $\gamma c$. -/
theorem normNCVaRBellmanOp_add_const {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) (γ : ℝ)
    (V : S → ℝ → ℝ) (c : ℝ) {x : S} {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a)
    (hV_bdd : ∃ M : ℝ, ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, V x' y' ≤ M) :
    normNCVaRBellmanOp P C κ γ (fun x' y' ↦ V x' y' + c) x y =
      normNCVaRBellmanOp P C κ γ V x y + γ * c := by
  rw [normNCVaRBellmanOp_apply, normNCVaRBellmanOp_apply]
  have hcongr : (fun a : A ↦ normNCVaRBellmanActionVal P C κ γ (fun x' y' ↦ V x' y' + c) x y a) =
      fun a : A ↦ normNCVaRBellmanActionVal P C κ γ V x y a + γ * c :=
    funext fun a ↦ normNCVaRBellmanActionVal_add_const P C κ γ V c hy (hyκ a) hV_bdd
  rw [hcongr, finset_inf'_add_const]

/-- **Lemma 1, Property P3 ($\gamma$-Contraction of `ncvarBellmanActionVal`)**: if $0 \le \gamma$,
$0 \le D$, $0 < y \le \kappa(x, a)$, and $|V_1(x', y') - V_2(x', y')| \le D$ for all $x' \in S$
and $y' \in (0, \kappa(x, a)]$, then
$| \mathrm{ncvarBellmanActionVal}\,V_1 - \mathrm{ncvarBellmanActionVal}\,V_2 | \le \gamma D$. -/
theorem abs_ncvarBellmanActionVal_sub_le {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} {y : ℝ} {a : A} (hy : 0 < y) (hyκ : y ≤ κ x a)
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc 0 (κ x a), |V₁ x' y' - V₂ x' y'| ≤ D) :
    |ncvarBellmanActionVal P C κ γ V₁ x y a -
      ncvarBellmanActionVal P C κ γ V₂ x y a| ≤ γ * D := by
  set p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  have hne : (ncvarXiSet y (κ x a) p).Nonempty := (nonempty_ncvarXiSet_iff hy hp).mpr hyκ
  let f₁ : (S → ℝ) → ℝ := fun ξ ↦ ∑ x' : S, ξ x' * V₁ x' (y * ξ x') * p x'
  let f₂ : (S → ℝ) → ℝ := fun ξ ↦ ∑ x' : S, ξ x' * V₂ x' (y * ξ x') * p x'
  have hdiff : ∀ ξ ∈ ncvarXiSet y (κ x a) p, |f₁ ξ - f₂ ξ| ≤ D := fun ξ hξ ↦ by
    have hξ' := mem_ncvarXiSet_iff.mp hξ
    dsimp only [f₁, f₂]; rw [← Finset.sum_sub_distrib]
    calc |∑ x' : S, (ξ x' * V₁ x' (y * ξ x') * p x' - ξ x' * V₂ x' (y * ξ x') * p x')|
        ≤ ∑ x' : S, |ξ x' * V₁ x' (y * ξ x') * p x' - ξ x' * V₂ x' (y * ξ x') * p x'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x' : S, ξ x' * D * p x' := by
          refine Finset.sum_le_sum fun x' _ ↦ ?_
          by_cases hξ0 : ξ x' = 0
          · simp [hξ0]
          · rw [show ξ x' * V₁ x' (y * ξ x') * p x' - ξ x' * V₂ x' (y * ξ x') * p x' =
              (ξ x' * p x') * (V₁ x' (y * ξ x') - V₂ x' (y * ξ x')) by ring,
              abs_mul, abs_of_nonneg (mul_nonneg (hξ'.1 x').1 (hp.nonneg x')),
              show ξ x' * D * p x' = (ξ x' * p x') * D by ring]
            exact mul_le_mul_of_nonneg_left
              (hV x' _ (mul_mem_Ioc_of_mem_ncvarXiSet hy hξ hξ0))
              (mul_nonneg (hξ'.1 x').1 (hp.nonneg x'))
      _ = (∑ x' : S, ξ x' * p x') * D := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x' _ ↦ by ring
      _ = D := by rw [hξ'.2, one_mul]
  have hbdd_iff : BddAbove (f₁ '' ncvarXiSet y (κ x a) p) ↔
      BddAbove (f₂ '' ncvarXiSet y (κ x a) p) := by
    constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨M + D, ?_⟩ <;> rintro _ ⟨ξ, hξ, rfl⟩
    · linarith [hM ⟨ξ, hξ, rfl⟩,
        (le_abs_self (f₂ ξ - f₁ ξ)).trans (abs_sub_comm (f₁ ξ) (f₂ ξ) ▸ hdiff ξ hξ)]
    · linarith [hM ⟨ξ, hξ, rfl⟩, (le_abs_self (f₁ ξ - f₂ ξ)).trans (hdiff ξ hξ)]
  rw [ncvarBellmanActionVal_apply, ncvarBellmanActionVal_apply]
  change |(C x a + γ * sSup (f₁ '' ncvarXiSet y (κ x a) p)) -
    (C x a + γ * sSup (f₂ '' ncvarXiSet y (κ x a) p))| ≤ γ * D
  rw [show (C x a + γ * sSup (f₁ '' ncvarXiSet y (κ x a) p)) -
      (C x a + γ * sSup (f₂ '' ncvarXiSet y (κ x a) p)) =
      γ * (sSup (f₁ '' ncvarXiSet y (κ x a) p) - sSup (f₂ '' ncvarXiSet y (κ x a) p)) by ring,
    abs_mul, abs_of_nonneg hγ]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  by_cases hbdd₁ : BddAbove (f₁ '' ncvarXiSet y (κ x a) p)
  · have hbdd₂ : BddAbove (f₂ '' ncvarXiSet y (κ x a) p) := hbdd_iff.mp hbdd₁
    rw [abs_sub_le_iff]
    constructor <;> rw [sub_le_iff_le_add] <;> refine csSup_le (hne.image _) ?_ <;>
      rintro _ ⟨ξ, hξ, rfl⟩
    · linarith [(le_abs_self (f₁ ξ - f₂ ξ)).trans (hdiff ξ hξ), le_csSup hbdd₂ ⟨ξ, hξ, rfl⟩]
    · linarith [(le_abs_self (f₂ ξ - f₁ ξ)).trans (abs_sub_comm (f₁ ξ) (f₂ ξ) ▸ hdiff ξ hξ),
        le_csSup hbdd₁ ⟨ξ, hξ, rfl⟩]
  · have hbdd₂ : ¬ BddAbove (f₂ '' ncvarXiSet y (κ x a) p) := fun h ↦ hbdd₁ (hbdd_iff.mpr h)
    rw [Real.sSup_of_not_bddAbove hbdd₁, Real.sSup_of_not_bddAbove hbdd₂, sub_self, abs_zero]
    exact hD

private lemma abs_inf'_sub_inf'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {B : ℝ} (hfg : ∀ a ∈ s, |f a - g a| ≤ B) :
    |s.inf' hs f - s.inf' hs g| ≤ B := by
  rw [abs_sub_le_iff]; constructor <;> rw [sub_le_iff_le_add]
  · obtain ⟨a₂, ha₂, hmin₂⟩ := Finset.exists_mem_eq_inf' hs g; rw [hmin₂]
    exact (Finset.inf'_le f ha₂).trans
      (by linarith [(le_abs_self (f a₂ - g a₂)).trans (hfg a₂ ha₂)])
  · obtain ⟨a₁, ha₁, hmin₁⟩ := Finset.exists_mem_eq_inf' hs f; rw [hmin₁]
    exact (Finset.inf'_le g ha₁).trans
      (by linarith [(le_abs_self (g a₁ - f a₁)).trans (abs_sub_comm (f a₁) (g a₁) ▸ hfg a₁ ha₁)])

/-- **Lemma 1, Property P3 ($\gamma$-Contraction of `ncvarBellmanOp`)**: if $0 \le \gamma$,
$0 \le D$, $0 < y$, $\forall a,\, y \le \kappa(x, a)$, and $|V_1(x', y') - V_2(x', y')| \le D$ on
each interval $(0, \kappa(x, a)]$, then
$|\mathrm{ncvarBellmanOp}\,P\,C\,\kappa\,\gamma\,V_1\,x\,y -
\mathrm{ncvarBellmanOp}\,P\,C\,\kappa\,\gamma\,V_2\,x\,y| \le \gamma D$. -/
theorem abs_ncvarBellmanOp_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a)
    (hV : ∀ a x', ∀ y' ∈ Set.Ioc 0 (κ x a), |V₁ x' y' - V₂ x' y'| ≤ D) :
    |ncvarBellmanOp P C κ γ V₁ x y - ncvarBellmanOp P C κ γ V₂ x y| ≤ γ * D := by
  rw [ncvarBellmanOp_apply, ncvarBellmanOp_apply]
  exact abs_inf'_sub_inf'_le Finset.univ_nonempty fun a _ ↦
    abs_ncvarBellmanActionVal_sub_le P C κ hγ hD hy (hyκ a) (hV a)

/-- **Lemma 1, Property P3 ($\gamma$-Contraction of `normNCVaRBellmanActionVal`)**: if
$0 \le \gamma$, $0 \le D$, $0 < y \le \kappa(x, a)$, and $|V_1(x', y') - V_2(x', y')| \le D$ for
all $x' \in S$ and $y' \in (0, 1]$, then
$|\mathrm{normNCVaRBellmanActionVal}\,V_1 - \mathrm{normNCVaRBellmanActionVal}\,V_2| \le \gamma D$.
-/
theorem abs_normNCVaRBellmanActionVal_sub_le {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} {y : ℝ} {a : A} (hy : 0 < y) (hyκ : y ≤ κ x a)
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, |V₁ x' y' - V₂ x' y'| ≤ D) :
    |normNCVaRBellmanActionVal P C κ γ V₁ x y a -
      normNCVaRBellmanActionVal P C κ γ V₂ x y a| ≤ γ * D := by
  have hκ_pos : 0 < κ x a := hy.trans_le hyκ
  rw [normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal_comp,
    normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal_comp]
  exact abs_ncvarBellmanActionVal_sub_le P C κ hγ hD hy hyκ
    fun x' u hu ↦ hV x' (u / κ x a) ⟨div_pos hu.1 hκ_pos, (div_le_one hκ_pos).mpr hu.2⟩

/-- **Lemma 1, Property P3 ($\gamma$-Contraction of `normNCVaRBellmanOp`)**: if $0 \le \gamma$,
$0 \le D$, $0 < y$, $\forall a,\, y \le \kappa(x, a)$, and $|V_1(x', y') - V_2(x', y')| \le D$ for
all $x' \in S$ and $y' \in (0, 1]$, then
$|\mathrm{normNCVaRBellmanOp}\,P\,C\,\kappa\,\gamma\,V_1\,x\,y -
\mathrm{normNCVaRBellmanOp}\,P\,C\,\kappa\,\gamma\,V_2\,x\,y| \le \gamma D$. -/
theorem abs_normNCVaRBellmanOp_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ D : ℝ} (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    {V₁ V₂ : S → ℝ → ℝ} {x : S} {y : ℝ} (hy : 0 < y) (hyκ : ∀ a, y ≤ κ x a)
    (hV : ∀ x' : S, ∀ y' ∈ Set.Ioc (0 : ℝ) 1, |V₁ x' y' - V₂ x' y'| ≤ D) :
    |normNCVaRBellmanOp P C κ γ V₁ x y - normNCVaRBellmanOp P C κ γ V₂ x y| ≤ γ * D := by
  rw [normNCVaRBellmanOp_apply, normNCVaRBellmanOp_apply]
  exact abs_inf'_sub_inf'_le Finset.univ_nonempty fun a _ ↦
    abs_normNCVaRBellmanActionVal_sub_le P C κ hγ hD hy (hyκ a) hV

private lemma mul_sSup_eq_sSup_mul_of_nonneg {A : Set ℝ} (hA_ne : A.Nonempty)
    (hA_bdd : BddAbove A) {y : ℝ} (hy : 0 < y) :
    y * sSup A = sSup ((fun v ↦ y * v) '' A) := by
  have himg_bdd : BddAbove ((fun v ↦ y * v) '' A) := by
    rcases hA_bdd with ⟨M, hM⟩
    refine ⟨y * M, ?_⟩; rintro _ ⟨v, hv, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hv) hy.le
  refine le_antisymm ?_ ?_
  · rw [← le_div_iff₀' hy]
    exact csSup_le hA_ne fun v hv ↦ (le_div_iff₀' hy).mpr (le_csSup himg_bdd ⟨v, hv, rfl⟩)
  · refine csSup_le (hA_ne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hA_bdd hv) hy.le

private lemma concaveOn_finset_inf'_local {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, ConcaveOn ℝ D (g i)) :
    ConcaveOn ℝ D (fun y ↦ s.inf' hs (fun i ↦ g i y)) := by
  have hD : Convex ℝ D := by obtain ⟨i₀, hi₀⟩ := hs; exact (hg i₀ hi₀).1
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; refine Finset.le_inf' hs _ fun i hi ↦ ?_
  have hconc := (hg i hi).2 hx hy ha hb hab; simp only [smul_eq_mul] at hconc
  exact (add_le_add (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ g j x) hi) ha)
    (mul_le_mul_of_nonneg_left (Finset.inf'_le (fun j ↦ g j y) hi) hb)).trans hconc

private lemma concaveOn_mono_Icc {B₀ B₁ : ℝ} {f : ℝ → ℝ} (hle : B₀ ≤ B₁)
    (hf : ConcaveOn ℝ (Set.Icc 0 B₁) f) : ConcaveOn ℝ (Set.Icc 0 B₀) f :=
  ⟨convex_Icc 0 B₀, fun _ hx _ hy _ _ ha hb hab ↦
    hf.2 ⟨hx.1, hx.2.trans hle⟩ ⟨hy.1, hy.2.trans hle⟩ ha hb hab⟩

private lemma finset_inf'_mul_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {y : ℝ} (hy : 0 ≤ y) :
    s.inf' hs (fun a ↦ y * f a) = y * s.inf' hs f := by
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun a ha ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le f ha) hy)
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' hs f
  rw [hmin]; exact Finset.inf'_le (fun a ↦ y * f a) ha₀

private lemma bddAbove_Icc_of_concaveOn_local {B : ℝ} {f : ℝ → ℝ} (hB0 : 0 ≤ B)
    (hf : ConcaveOn ℝ (Set.Icc 0 B) f) :
    ∃ M : ℝ, ∀ u ∈ Set.Icc 0 B, f u ≤ M := by
  refine ⟨2 * (|f (B / 2)| + |f 0| + |f B|), fun u hu ↦ ?_⟩
  rcases le_total (f u) 0 with hle0 | hge0
  · exact hle0.trans (by positivity)
  rcases eq_or_lt_of_le hB0 with hBeq | hB_pos
  · have hu0 : u = 0 := le_antisymm (hu.2.trans hBeq.symm.le) hu.1
    subst hu0; linarith [le_abs_self (f 0), abs_nonneg (f (B / 2)), abs_nonneg (f B)]
  · rcases le_total u (B / 2) with hu_le | hu_ge
    · have hBu : 0 < B - u := by linarith
      set t : ℝ := (B / 2) / (B - u)
      have ht_half : (1 / 2 : ℝ) ≤ t := by
        rw [le_div_iff₀ hBu, one_div, inv_mul_le_iff₀ (by norm_num)]; linarith [hu.1]
      have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hBu).mpr (by linarith [hu.1]))
      have hconc := hf.2 hu ⟨hB_pos.le, le_rfl⟩ (by linarith) h1t0 (add_sub_cancel t 1)
      have hcomb : t • u + (1 - t) • B = B / 2 := by simp only [smul_eq_mul, t]; field_simp; ring
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (f B)) h1t0,
        mul_le_mul_of_nonneg_right (by linarith : 1 - t ≤ 1) (abs_nonneg (f B)),
        mul_le_mul_of_nonneg_right ht_half hge0, le_abs_self (f (B / 2)), abs_nonneg (f 0)]
    · have hu_pos : 0 < u := by linarith
      set s : ℝ := (B / 2) / u
      have hs_half : (1 / 2 : ℝ) ≤ s := by
        rw [le_div_iff₀ hu_pos, one_div, inv_mul_le_iff₀ (by norm_num)]; linarith [hu.2]
      have h1s0 : 0 ≤ 1 - s := sub_nonneg.mpr ((div_le_one hu_pos).mpr (by linarith))
      have hconc := hf.2 hu ⟨le_rfl, hB_pos.le⟩ (by linarith) h1s0 (add_sub_cancel s 1)
      have hcomb : s • u + (1 - s) • (0 : ℝ) = B / 2 := by
        simp only [smul_eq_mul, mul_zero, add_zero, s]; field_simp
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (f 0)) h1s0,
        mul_le_mul_of_nonneg_right (by linarith : 1 - s ≤ 1) (abs_nonneg (f 0)),
        mul_le_mul_of_nonneg_right hs_half hge0, le_abs_self (f (B / 2)), abs_nonneg (f B)]

/-- **Lemma 1, Property P4 (Perspective Concavity Preservation of `ncvarBellmanActionVal`)**:
if $0 \le \gamma$, $0 \le \kappa(x, a) \le B$, and
$u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is concave on $[0, B]$ for every $x' \in S$, then
$y \mapsto \mathbf{1}_{y \ne 0} y \cdot
\mathrm{ncvarBellmanActionVal}\,P\,C\,\kappa\,\gamma\,V\,x\,y\,a$
is concave on $[0, \kappa(x, a)]$. -/
theorem concaveOn_mul_ncvarBellmanActionVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ B : ℝ} (hγ : 0 ≤ γ)
    {V : S → ℝ → ℝ} {x : S} {a : A} (hκ0 : 0 ≤ κ x a) (hκB : κ x a ≤ B)
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 B) (fun u ↦ if u = 0 then 0 else u * V x' u)) :
    ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun y ↦ if y = 0 then 0 else y * ncvarBellmanActionVal P C κ γ V x y a) := by
  set p : S → ℝ := fun x' ↦ (P x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  let W : S → ℝ → ℝ := fun x' u ↦ if u = 0 then 0 else u * V x' u
  have hsum_κ : (∑ x' : S, p x' * κ x a) = κ x a := by
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have hW_conc := concaveOn_weightedBoxSup hp (fun _ ↦ hκ0) (fun _ ↦ hκB) hV
  rw [hsum_κ] at hW_conc
  have hlin_conc : ConcaveOn ℝ (Set.Icc 0 (κ x a)) (fun y ↦ C x a * y) := by
    refine ⟨convex_Icc 0 (κ x a), fun y₁ _ y₂ _ _ _ _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]; linarith
  have hcomb_conc : ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun y ↦ C x a * y + γ * sSup ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
        weightedBoxConstraint p (fun _ ↦ κ x a) y)) := by
    refine ⟨convex_Icc 0 (κ x a), fun y₁ hy₁ y₂ hy₂ α β hα hβ hαβ ↦ ?_⟩
    have h1 := hlin_conc.2 hy₁ hy₂ hα hβ hαβ
    have h2 := mul_le_mul_of_nonneg_left (hW_conc.2 hy₁ hy₂ hα hβ hαβ) hγ
    simp only [smul_eq_mul] at h1 h2 ⊢; linarith
  refine hcomb_conc.congr fun y hy ↦ ?_
  rcases hy.1.eq_or_lt with rfl | hy_pos
  · simp only [↓reduceIte, mul_zero, zero_add]
    have hset0 : ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
        weightedBoxConstraint p (fun _ ↦ κ x a) 0) = {0} := by
      ext val; simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, ⟨hu_bounds, hu_sum⟩, rfl⟩
        have hterm0 : ∀ x' : S, p x' * u x' = 0 := fun x' ↦
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun x'' _ ↦ mul_nonneg (hp.nonneg x'') (hu_bounds x'').1)).mp hu_sum
            x' (Finset.mem_univ x')
        refine Finset.sum_eq_zero fun x' _ ↦ ?_
        rcases mul_eq_zero.mp (hterm0 x') with hp0 | hu0 <;> simp [W, *]
      · rintro rfl; exact ⟨fun _ ↦ 0, ⟨fun _ ↦ ⟨le_rfl, hκ0⟩, by simp⟩, by simp [W]⟩
    rw [hset0, csSup_singleton, mul_zero]
  · simp only [hy_pos.ne', ↓reduceIte, ncvarBellmanActionVal_apply]
    have hne : (ncvarXiSet y (κ x a) p).Nonempty := (nonempty_ncvarXiSet_iff hy_pos hp).mpr hy.2
    have himg_eq : ((fun v ↦ y * v) '' ((fun ξ : S → ℝ ↦
        ∑ x' : S, ξ x' * V x' (y * ξ x') * p x') '' ncvarXiSet y (κ x a) p)) =
          ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
            weightedBoxConstraint p (fun _ ↦ κ x a) y) := by
      ext val; simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
        refine ⟨(ncvarXiSetEquivWeightedBox hy_pos (κ x a) p ⟨ξ, hξ⟩).1,
          (ncvarXiSetEquivWeightedBox hy_pos (κ x a) p ⟨ξ, hξ⟩).2, ?_⟩
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
        dsimp only [W]; rw [ncvarXiSetEquivWeightedBox_apply]
        by_cases hξ0 : ξ x' = 0
        · simp [hξ0]
        · simp only [mul_ne_zero hy_pos.ne' hξ0, ↓reduceIte]; ring
      · rintro ⟨u, hu, rfl⟩
        let ξ_sub := (ncvarXiSetEquivWeightedBox hy_pos (κ x a) p).symm ⟨u, hu⟩
        refine ⟨∑ x' : S, ξ_sub.1 x' * V x' (y * ξ_sub.1 x') * p x',
          ⟨ξ_sub.1, ξ_sub.2, rfl⟩, ?_⟩
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
        have hu_eq : y * ξ_sub.1 x' = u x' := by
          dsimp only [ξ_sub]; rw [ncvarXiSetEquivWeightedBox_symm_apply]
          exact mul_div_cancel₀ (u x') hy_pos.ne'
        dsimp only [W]
        by_cases hu0 : u x' = 0
        · have hξ0 : ξ_sub.1 x' = 0 := by
            dsimp only [ξ_sub]; rw [ncvarXiSetEquivWeightedBox_symm_apply]; simp [hu0]
          simp [hu0, hξ0]
        · simp only [hu0, ↓reduceIte, hu_eq]
          rw [show y * (ξ_sub.1 x' * V x' (u x') * p x') =
            (y * ξ_sub.1 x') * V x' (u x') * p x' by ring, hu_eq]; ring
    choose M hM using fun x' ↦ bddAbove_Icc_of_concaveOn_local (hκ0.trans hκB) (hV x')
    have hbdd_u : BddAbove ((fun u : S → ℝ ↦ ∑ x' : S, p x' * W x' (u x')) ''
        weightedBoxConstraint p (fun _ ↦ κ x a) y) := by
      refine ⟨∑ x' : S, p x' * M x', ?_⟩; rintro _ ⟨u, hu, rfl⟩
      exact Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
        (hM x' (u x') ⟨(hu.1 x').1, (hu.1 x').2.trans hκB⟩) (hp.nonneg x')
    have hbdd_xi : BddAbove ((fun ξ : S → ℝ ↦
        ∑ x' : S, ξ x' * V x' (y * ξ x') * p x') '' ncvarXiSet y (κ x a) p) := by
      rcases hbdd_u with ⟨Mu, hMu⟩; refine ⟨Mu / y, ?_⟩; rintro _ ⟨ξ, hξ, rfl⟩
      rw [le_div_iff₀' hy_pos]; rw [← himg_eq] at hMu; exact hMu ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    rw [mul_add, ← mul_assoc, mul_comm y γ, mul_assoc,
      mul_sSup_eq_sSup_mul_of_nonneg (hne.image _) hbdd_xi hy_pos, himg_eq]; ring

/-- **Lemma 1, Property P4 (Perspective Concavity Preservation of `ncvarBellmanOp`)**:
if $0 \le \gamma$, $0 \le B_0 \le \kappa(x, a) \le B$ for all $a \in A$, and
$u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is concave on $[0, B]$ for every $x' \in S$, then
$y \mapsto \mathbf{1}_{y \ne 0} y \cdot \mathrm{ncvarBellmanOp}\,P\,C\,\kappa\,\gamma\,V\,x\,y$
is concave on $[0, B_0]$. -/
theorem concaveOn_mul_ncvarBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ B₀ B : ℝ} (hγ : 0 ≤ γ)
    {V : S → ℝ → ℝ} {x : S} (hB₀ : 0 ≤ B₀) (hB₀κ : ∀ a, B₀ ≤ κ x a) (hκB : ∀ a, κ x a ≤ B)
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 B) (fun u ↦ if u = 0 then 0 else u * V x' u)) :
    ConcaveOn ℝ (Set.Icc 0 B₀)
      (fun y ↦ if y = 0 then 0 else y * ncvarBellmanOp P C κ γ V x y) := by
  have ha_conc : ∀ a ∈ (Finset.univ : Finset A),
      ConcaveOn ℝ (Set.Icc 0 B₀)
        (fun y ↦ if y = 0 then 0 else y * ncvarBellmanActionVal P C κ γ V x y a) :=
    fun a _ ↦ concaveOn_mono_Icc (hB₀κ a)
      (concaveOn_mul_ncvarBellmanActionVal P C κ hγ (hB₀.trans (hB₀κ a)) (hκB a) hV)
  refine (concaveOn_finset_inf'_local Finset.univ_nonempty ha_conc).congr fun y hy ↦ ?_
  rcases hy.1.eq_or_lt with rfl | hy_pos
  · simp
  · simp only [hy_pos.ne', ↓reduceIte, ncvarBellmanOp_apply]
    exact finset_inf'_mul_of_nonneg Finset.univ_nonempty _ hy_pos.le

/-- **Lemma 1, Property P4 (Perspective Concavity Preservation of `normNCVaRBellmanActionVal`)**:
if $0 \le \gamma$, $0 < \kappa(x, a)$, and $u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is concave
on $[0, 1]$ for every $x' \in S$, then
$y \mapsto \mathbf{1}_{y \ne 0} y \cdot
\mathrm{normNCVaRBellmanActionVal}\,P\,C\,\kappa\,\gamma\,V\,x\,y\,a$
is concave on $[0, \kappa(x, a)]$. -/
theorem concaveOn_mul_normNCVaRBellmanActionVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {V : S → ℝ → ℝ} {x : S} {a : A} (hκ_pos : 0 < κ x a)
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 1) (fun u ↦ if u = 0 then 0 else u * V x' u)) :
    ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun y ↦ if y = 0 then 0 else y * normNCVaRBellmanActionVal P C κ γ V x y a) := by
  have heq : (fun y ↦ if y = 0 then 0 else y * normNCVaRBellmanActionVal P C κ γ V x y a) =
      fun y ↦ if y = 0 then 0 else
        y * ncvarBellmanActionVal P C κ γ (fun x' u ↦ V x' (u / κ x a)) x y a := by
    ext y; rw [normNCVaRBellmanActionVal_eq_ncvarBellmanActionVal_comp]
  rw [heq]
  refine concaveOn_mul_ncvarBellmanActionVal P C κ hγ hκ_pos.le le_rfl fun x' ↦ ?_
  let W : ℝ → ℝ := fun v ↦ if v = 0 then 0 else v * V x' v
  have hscaled : (fun u : ℝ ↦ if u = 0 then 0 else u * V x' (u / κ x a)) =
      fun u : ℝ ↦ κ x a * W (u / κ x a) := by
    ext u; dsimp only [W]
    by_cases hu0 : u = 0
    · simp [hu0]
    · simp only [hu0, div_ne_zero hu0 hκ_pos.ne', ↓reduceIte]
      rw [← mul_assoc, mul_div_cancel₀ _ hκ_pos.ne']
  rw [hscaled]
  refine ⟨convex_Icc 0 (κ x a), fun u₁ hu₁ u₂ hu₂ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  have hconc := (hV x').2 ⟨div_nonneg hu₁.1 hκ_pos.le, (div_le_one hκ_pos).mpr hu₁.2⟩
    ⟨div_nonneg hu₂.1 hκ_pos.le, (div_le_one hκ_pos).mpr hu₂.2⟩ hα hβ hαβ
  simp only [smul_eq_mul] at hconc
  rw [show α * (u₁ / κ x a) + β * (u₂ / κ x a) = (α * u₁ + β * u₂) / κ x a by ring] at hconc
  linarith [mul_le_mul_of_nonneg_left hconc hκ_pos.le]

/-- **Lemma 1, Property P4 (Perspective Concavity Preservation of `normNCVaRBellmanOp`)**:
if $0 \le \gamma$, `IsDecisionDependentBudget κ Kmax`, and
$u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is concave on $[0, 1]$ for every $x' \in S$, then for
every $x \in S$,
$y \mapsto \mathbf{1}_{y \ne 0} y \cdot \mathrm{normNCVaRBellmanOp}\,P\,C\,\kappa\,\gamma\,V\,x\,y$
is concave on $[0, 1]$. -/
theorem concaveOn_mul_normNCVaRBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (C : S → A → ℝ) {κ : S → A → ℝ} {Kmax γ : ℝ} (hγ : 0 ≤ γ)
    (hκ : IsDecisionDependentBudget κ Kmax) {V : S → ℝ → ℝ} (x : S)
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 1) (fun u ↦ if u = 0 then 0 else u * V x' u)) :
    ConcaveOn ℝ (Set.Icc 0 1)
      (fun y ↦ if y = 0 then 0 else y * normNCVaRBellmanOp P C κ γ V x y) := by
  have ha_conc : ∀ a ∈ (Finset.univ : Finset A),
      ConcaveOn ℝ (Set.Icc 0 1)
        (fun y ↦ if y = 0 then 0 else y * normNCVaRBellmanActionVal P C κ γ V x y a) :=
    fun a _ ↦ concaveOn_mono_Icc (hκ.one_le x a)
      (concaveOn_mul_normNCVaRBellmanActionVal P C κ hγ (hκ.pos x a) hV)
  refine (concaveOn_finset_inf'_local Finset.univ_nonempty ha_conc).congr fun y hy ↦ ?_
  rcases hy.1.eq_or_lt with rfl | hy_pos
  · simp
  · simp only [hy_pos.ne', ↓reduceIte, normNCVaRBellmanOp_apply]
    exact finset_inf'_mul_of_nonneg Finset.univ_nonempty _ hy_pos.le

/-- **Inner-$\xi$ concavity for `ncvarBellmanActionVal`**: when $0 \le \gamma$, $0 < y$, and the
perspective function $u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is concave on $[0, \kappa(x, a)]$
for every $x' \in S$, the objective
$$\xi \mapsto C(x, a) + \gamma \sum_{x' \in S} \xi(x') V(x', y \xi(x')) P(x' \mid x, a)$$
is concave on the perturbation set $\mathrm{ncvarXiSet}\,y\,\kappa(x, a)\,P(\cdot \mid x, a)$. -/
theorem concaveOn_xi_ncvarBellmanActionVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {V : S → ℝ → ℝ} {x : S} {y : ℝ} {a : A} (hy : 0 < y)
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun u ↦ if u = 0 then 0 else u * V x' u)) :
    ConcaveOn ℝ (ncvarXiSet y (κ x a) fun x' ↦ (P x a x').toReal)
      (fun ξ : S → ℝ ↦
        C x a + γ * ∑ x' : S, ξ x' * V x' (y * ξ x') * (P x a x').toReal) := by
  let p : S → ℝ := fun x' ↦ (P x a x').toReal
  let W : S → ℝ → ℝ := fun x' u ↦ if u = 0 then 0 else u * V x' u
  refine ⟨convex_ncvarXiSet y (κ x a) p, fun ξ₁ hξ₁ ξ₂ hξ₂ α β hα hβ hαβ ↦ ?_⟩
  have hmem : ∀ {ξ : S → ℝ}, ξ ∈ ncvarXiSet y (κ x a) p →
      ∀ x' : S, y * ξ x' ∈ Set.Icc 0 (κ x a) := fun hξ x' ↦ by
    have hξ' := mem_ncvarXiSet_iff.mp hξ
    exact ⟨mul_nonneg hy.le (hξ'.1 x').1,
      (mul_le_mul_of_nonneg_left (hξ'.1 x').2 hy.le).trans_eq (mul_div_cancel₀ _ hy.ne')⟩
  have hterm : ∀ (ξ : S → ℝ) (x' : S),
      ξ x' * V x' (y * ξ x') * p x' = (p x' / y) * W x' (y * ξ x') := fun ξ x' ↦ by
    dsimp only [W]
    by_cases h0 : ξ x' = 0
    · simp [h0]
    · simp only [mul_ne_zero hy.ne' h0, ↓reduceIte]
      have hy0 : y ≠ 0 := hy.ne'
      field_simp
  have hsum : α * (∑ x' : S, ξ₁ x' * V x' (y * ξ₁ x') * p x') +
      β * (∑ x' : S, ξ₂ x' * V x' (y * ξ₂ x') * p x') ≤
      ∑ x' : S, (α • ξ₁ + β • ξ₂) x' * V x' (y * (α • ξ₁ + β • ξ₂) x') * p x' := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x' _ ↦ ?_
    rw [hterm ξ₁ x', hterm ξ₂ x', hterm (α • ξ₁ + β • ξ₂) x']
    have hconc := (hV x').2 (hmem hξ₁ x') (hmem hξ₂ x') hα hβ hαβ
    simp only [smul_eq_mul] at hconc
    have hcomb : α * (y * ξ₁ x') + β * (y * ξ₂ x') =
        y * ((α • ξ₁ + β • ξ₂) x') := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hcomb] at hconc
    have hp0 : 0 ≤ p x' / y := div_nonneg ENNReal.toReal_nonneg hy.le
    have hmul := mul_le_mul_of_nonneg_left hconc hp0
    dsimp only [W] at hmul ⊢; linarith
  simp only [smul_eq_mul]
  have hmul_γ := mul_le_mul_of_nonneg_left hsum hγ
  linarith [show α * C x a + β * C x a = C x a by rw [← add_mul, hαβ, one_mul]]

/-- **Inner-$\xi$ concavity for `normNCVaRBellmanActionVal`**: when $0 \le \gamma$, $0 < y$,
$0 < \kappa(x, a)$, and $u \mapsto \mathbf{1}_{u \ne 0} u V(x', u)$ is concave on $[0, 1]$ for
every $x' \in S$, the objective
$$\xi \mapsto C(x, a) + \gamma \sum_{x' \in S} \xi(x') V(x', y \xi(x') / \kappa(x, a))
P(x' \mid x, a)$$
is concave on $\mathrm{ncvarXiSet}\,y\,\kappa(x, a)\,P(\cdot \mid x, a)$. -/
theorem concaveOn_xi_normNCVaRBellmanActionVal {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (C : S → A → ℝ) (κ : S → A → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {V : S → ℝ → ℝ} {x : S} {y : ℝ} {a : A} (hy : 0 < y) (hκ : 0 < κ x a)
    (hV : ∀ x' : S, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun u ↦ if u = 0 then 0 else u * V x' u)) :
    ConcaveOn ℝ (ncvarXiSet y (κ x a) fun x' ↦ (P x a x').toReal)
      (fun ξ : S → ℝ ↦
        C x a + γ * ∑ x' : S, ξ x' * V x' (y * ξ x' / κ x a) * (P x a x').toReal) := by
  have hV' : ∀ x' : S, ConcaveOn ℝ (Set.Icc 0 (κ x a))
      (fun u ↦ if u = 0 then 0 else u * V x' (u / κ x a)) := fun x' ↦ by
    let W : ℝ → ℝ := fun v ↦ if v = 0 then 0 else v * V x' v
    have hscaled : (fun u : ℝ ↦ if u = 0 then 0 else u * V x' (u / κ x a)) =
        fun u : ℝ ↦ κ x a * W (u / κ x a) := by
      ext u; dsimp only [W]
      by_cases hu0 : u = 0
      · simp [hu0]
      · simp only [hu0, div_ne_zero hu0 hκ.ne', ↓reduceIte]
        rw [← mul_assoc, mul_div_cancel₀ _ hκ.ne']
    rw [hscaled]
    refine ⟨convex_Icc 0 (κ x a), fun u₁ hu₁ u₂ hu₂ α β hα hβ hαβ ↦ ?_⟩
    simp only [smul_eq_mul]
    have hconc := (hV x').2 ⟨div_nonneg hu₁.1 hκ.le, (div_le_one hκ).mpr hu₁.2⟩
      ⟨div_nonneg hu₂.1 hκ.le, (div_le_one hκ).mpr hu₂.2⟩ hα hβ hαβ
    simp only [smul_eq_mul] at hconc
    rw [show α * (u₁ / κ x a) + β * (u₂ / κ x a) = (α * u₁ + β * u₂) / κ x a by ring] at hconc
    linarith [mul_le_mul_of_nonneg_left hconc hκ.le]
  simpa only [mul_div_assoc] using concaveOn_xi_ncvarBellmanActionVal P C κ hγ hy hV'

end BellmanOperatorProperties

end Papers.arxiv_2405_01718
