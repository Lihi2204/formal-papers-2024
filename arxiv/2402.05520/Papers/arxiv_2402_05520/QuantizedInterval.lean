module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Aguilar, Katrine von Bornemann
   Hjelmborg, Frederic Latremoliere, "Domains of quantum metrics on AF algebras",
   arXiv:2402.05520, https://arxiv.org/abs/2402.05520. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Papers.arxiv_2402_05520.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Quantized Interval AF Algebra and Orthogonal Basis

This module formalizes the quantized interval $\overline{\mathbb{N}}$ and Section 3 results
(`main3.tex:340-362` and `423-580`) of *Domains of quantum metrics on AF algebras*
(`arXiv:2402.05520`) by Konrad Aguilar, Katrine von Bornemann Hjelmborg, and Frédéric
Latrémolière:

* **The quantized interval $\overline{\mathbb{N}}$ and filtration $\mathcal{C}_n$**
  (`main3.tex:340-348`): compactness of
  $\overline{\mathbb{N}} = \{1 / 2^k : k \in \mathbb{N}\} \cup \{0\} \subseteq \mathbb{R}$,
  characterization of continuity on $\overline{\mathbb{N}}$, closed unital $*$-subalgebras
  $\mathcal{C}_n \subseteq C(\overline{\mathbb{N}}, \mathbb{C})$, monotonicity, and density of
  $\bigcup_{n \in \mathbb{N}} \mathcal{C}_n$.
* **Characteristic and orthogonal basis functions** (`main3.tex:429, 438-455`):
  $\chi_n$, $\chi_{n_c}$, and $\varphi_n$, together with Equations (3.1), self-adjointness, and
  unit-norm properties.
* **Proposition 3.2 (`\label{p:tracial-state}`, `main3.tex:424-433`)**: faithful tracial states
  $\tau_v$ on $C(\overline{\mathbb{N}}, \mathbb{C})$ induced by positive normalized $\ell^1$
  weights $v$.
* **Lemma 3.3 (`\label{l:chi-vhi}`, `main3.tex:457-487`)**: expansion of $\chi_n$ in the basis
  $\{\varphi_0, \ldots, \varphi_n\}$.
* **Proposition 3.4 (`\label{p:vhi-span}`, `main3.tex:490-508`)**:
  $\mathcal{C}_n = \mathrm{span}_{\mathbb{C}}\{\varphi_0, \ldots, \varphi_{n-1}\}$.
* **Proposition 3.5 (`\label{p:best-sequence}`, `main3.tex:513-540`)**: characterization of the
  unique geometric weight sequence $v_n = 2^{-n}$ making $\tau_v(\varphi_n) = 0$ for all
  $n \ge 1$.
* **Lemma 3.6 (`\label{l:ortholemma}`, `main3.tex:544-572`)**: multiplication table for
  $\varphi_n \varphi_m$.
* **Theorem 3.7 (`\label{t:ortho-basis}`, `main3.tex:574-579`)**: orthogonality, linear
  independence, and finite-dimensional orthogonal basis structure of $\mathcal{C}_n$ with respect
  to $\tau_v$ for $v_n = 2^{-n}$.
-/

public section

open scoped ComplexOrder

namespace Papers.arxiv_2402_05520

/-! ### 1. The Quantized Interval and Stage Subalgebras -/

section QuantizedIntervalSpace

/-- The quantized interval subset
$\overline{\mathbb{N}} = \{1 / 2^k : k \in \mathbb{N}\} \cup \{0\} \subseteq \mathbb{R}$. -/
noncomputable def QuantizedIntervalSet : Set ℝ :=
  (Set.range fun k : ℕ ↦ (1 / 2 ^ k : ℝ)) ∪ {0}

/-- Definitional unfolding of `QuantizedIntervalSet`. -/
theorem quantizedIntervalSet_def :
    QuantizedIntervalSet = (Set.range fun k : ℕ ↦ (1 / 2 ^ k : ℝ)) ∪ {0} := by
  rfl

/-- Membership characterization for `QuantizedIntervalSet`. -/
@[simp, grind =]
theorem mem_quantizedIntervalSet_iff {r : ℝ} :
    r ∈ QuantizedIntervalSet ↔ (∃ k : ℕ, (1 / 2 ^ k : ℝ) = r) ∨ r = 0 := by
  rfl

/-- The quantized interval $\overline{\mathbb{N}}$ endowed with the subspace topology from
$\mathbb{R}$. -/
abbrev QuantizedInterval : Type := ↥QuantizedIntervalSet

/-- The accumulation point $0 \in \overline{\mathbb{N}}$. -/
def quantizedZero : QuantizedInterval :=
  ⟨0, Or.inr rfl⟩

/-- The isolated point $1 / 2^k \in \overline{\mathbb{N}}$ for $k \in \mathbb{N}$ (corresponding
to $1 / 2^{n - 1}$ for $n = k + 1 \ge 1$). -/
noncomputable def quantizedInvPow (k : ℕ) : QuantizedInterval :=
  ⟨1 / 2 ^ k, Or.inl ⟨k, rfl⟩⟩

/-- Real value of `quantizedZero`. -/
@[simp, grind =]
theorem coe_quantizedZero : (quantizedZero : ℝ) = 0 := by
  rfl

/-- Real value of `quantizedInvPow k`. -/
@[simp, grind =]
theorem coe_quantizedInvPow (k : ℕ) : (quantizedInvPow k : ℝ) = 1 / 2 ^ k := by
  rfl

/-- Every point `quantizedInvPow k` is distinct from `quantizedZero`. -/
theorem quantizedInvPow_ne_quantizedZero (k : ℕ) : quantizedInvPow k ≠ quantizedZero := by
  intro h
  have hval : (1 / 2 ^ k : ℝ) = 0 := congrArg Subtype.val h
  have hpos : (0 : ℝ) < 1 / 2 ^ k := by positivity
  linarith

/-- The sequence `k ↦ (quantizedInvPow k : ℝ)` is strictly decreasing. -/
theorem quantizedInvPow_strictAnti : StrictAnti (fun k : ℕ ↦ (quantizedInvPow k : ℝ)) := by
  intro j k hjk
  simp only [coe_quantizedInvPow]
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ one_lt_two hjk)

/-- The point constructor `quantizedInvPow` is injective. -/
theorem quantizedInvPow_injective : Function.Injective quantizedInvPow :=
  fun _ _ h ↦ quantizedInvPow_strictAnti.injective (congrArg Subtype.val h)

/-- Order comparison between points `quantizedInvPow j` and `quantizedInvPow k`. -/
theorem quantizedInvPow_le_iff {j k : ℕ} :
    (quantizedInvPow j : ℝ) ≤ (quantizedInvPow k : ℝ) ↔ k ≤ j :=
  quantizedInvPow_strictAnti.le_iff_ge

/-- Strict order comparison between points `quantizedInvPow j` and `quantizedInvPow k`. -/
theorem quantizedInvPow_lt_iff {j k : ℕ} :
    (quantizedInvPow j : ℝ) < (quantizedInvPow k : ℝ) ↔ k < j :=
  quantizedInvPow_strictAnti.lt_iff_gt

/-- Every element of `QuantizedInterval` is either `quantizedInvPow k` for some `k` or
`quantizedZero`. -/
theorem quantizedInterval_cases (x : QuantizedInterval) :
    (∃ k : ℕ, x = quantizedInvPow k) ∨ x = quantizedZero := by
  rcases x with ⟨r, ⟨k, rfl⟩ | rfl⟩
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr rfl

/-- Every point of `QuantizedInterval` is nonnegative as a real number. -/
theorem quantizedInterval_coe_nonneg (x : QuantizedInterval) : 0 ≤ (x : ℝ) := by
  rcases quantizedInterval_cases x with ⟨k, rfl⟩ | rfl
  · simp only [coe_quantizedInvPow]; positivity
  · simp

/-- Every point of `QuantizedInterval` is at most $1$ as a real number. -/
theorem quantizedInterval_coe_le_one (x : QuantizedInterval) : (x : ℝ) ≤ 1 := by
  rcases quantizedInterval_cases x with ⟨k, rfl⟩ | rfl
  · simp only [coe_quantizedInvPow]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  · simp

private theorem tendsto_inv_two_pow :
    Filter.Tendsto (fun k : ℕ ↦ (1 / 2 ^ k : ℝ)) Filter.atTop (nhds 0) := by
  have h : (fun k : ℕ ↦ (1 / 2 ^ k : ℝ)) = fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k) := by
    ext k; simp [one_div, inv_pow]
  rw [h]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The sequence `quantizedInvPow k` converges to `quantizedZero` as `k → ∞`. -/
theorem tendsto_quantizedInvPow :
    Filter.Tendsto quantizedInvPow Filter.atTop (nhds quantizedZero) := by
  rw [tendsto_subtype_rng]
  exact tendsto_inv_two_pow

/-- `QuantizedIntervalSet` is a closed subset of $\mathbb{R}$. -/
theorem isClosed_quantizedIntervalSet : IsClosed QuantizedIntervalSet := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ hx (Or.inr h)
  have habs : 0 < |x| / 2 := half_pos (abs_pos.mpr hx0)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_inv_two_pow (|x| / 2) habs
  let S : Finset ℝ := insert 0 ((Finset.range N).image fun k : ℕ ↦ (1 / 2 ^ k : ℝ))
  have hxS : x ∉ (S : Set ℝ) := by
    intro hmem
    simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
      Set.mem_image, Set.mem_Iio] at hmem
    rcases hmem with rfl | ⟨k, _, rfl⟩
    · exact hx0 rfl
    · exact hx (Or.inl ⟨k, rfl⟩)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp S.finite_toSet.isClosed.isOpen_compl x hxS
  refine ⟨min r₁ (|x| / 2), lt_min hr₁ habs, fun y hy hmem ↦ ?_⟩
  have hy₁ : y ∈ Metric.ball x r₁ := Metric.ball_subset_ball (min_le_left _ _) hy
  have hy₂ : dist y x < |x| / 2 := Metric.ball_subset_ball (min_le_right _ _) hy
  rcases hmem with ⟨k, rfl⟩ | rfl
  · by_cases hk : k < N
    · exact hball₁ hy₁ (by simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_range,
        Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]; exact Or.inr ⟨k, hk, rfl⟩)
    · have hdist0 : dist (1 / 2 ^ k : ℝ) 0 < |x| / 2 := hN k (Nat.le_of_not_lt hk)
      rw [Real.dist_eq, sub_zero] at hdist0
      rw [Real.dist_eq] at hy₂
      have htri : |x| ≤ |(1 / 2 ^ k : ℝ) - x| + |(1 / 2 ^ k : ℝ)| := by
        simpa [abs_sub_comm] using abs_sub_le x (1 / 2 ^ k : ℝ) 0
      linarith
  · exact hball₁ hy₁ (by simp [S])

/-- `QuantizedIntervalSet` is compact in $\mathbb{R}$. -/
theorem isCompact_quantizedIntervalSet : IsCompact QuantizedIntervalSet := by
  refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_quantizedIntervalSet fun r hr ↦ ?_
  exact ⟨quantizedInterval_coe_nonneg ⟨r, hr⟩, quantizedInterval_coe_le_one ⟨r, hr⟩⟩

/-- Compactness instance for the quantized interval `QuantizedInterval`. -/
instance instCompactSpaceQuantizedInterval : CompactSpace QuantizedInterval :=
  isCompact_iff_compactSpace.mp isCompact_quantizedIntervalSet

/-- Every point `quantizedInvPow k` is an isolated point of `QuantizedInterval`. -/
theorem isOpen_singleton_quantizedInvPow (k : ℕ) :
    IsOpen ({quantizedInvPow k} : Set QuantizedInterval) := by
  have heq : ({quantizedInvPow k} : Set QuantizedInterval) =
      Subtype.val ⁻¹' Set.Ioo (1 / 2 ^ (k + 1) : ℝ) (3 / 2 ^ (k + 1)) := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro rfl
      simp only [coe_quantizedInvPow]
      have hpos : (0 : ℝ) < 1 / 2 ^ (k + 1) := by positivity
      have h2 : (1 / 2 ^ k : ℝ) = 2 * (1 / 2 ^ (k + 1)) := by rw [pow_succ]; ring
      have h3 : (3 / 2 ^ (k + 1) : ℝ) = 3 * (1 / 2 ^ (k + 1)) := by ring
      constructor <;> linarith
    · rintro ⟨hlo, hhi⟩
      rcases quantizedInterval_cases x with ⟨j, rfl⟩ | rfl
      · simp only [coe_quantizedInvPow] at hlo hhi
        have hjk : j < k + 1 := quantizedInvPow_lt_iff.mp hlo
        have hkj : k ≤ j := by
          by_contra hlt
          have hle : j + 1 ≤ k := by omega
          have h1 : (1 / 2 ^ (k - 1) : ℝ) ≤ 1 / 2 ^ j :=
            quantizedInvPow_le_iff.mpr (by omega)
          have h2 : (1 / 2 ^ (k - 1) : ℝ) = 4 * (1 / 2 ^ (k + 1)) := by
            have hk1 : k + 1 = (k - 1) + 2 := by omega
            rw [hk1, pow_add]; ring
          have h3 : (3 / 2 ^ (k + 1) : ℝ) = 3 * (1 / 2 ^ (k + 1)) := by ring
          have hpos : (0 : ℝ) < 1 / 2 ^ (k + 1) := by positivity
          linarith
        have : j = k := by omega
        rw [this]
      · simp only [coe_quantizedZero] at hlo
        have hpos : (0 : ℝ) < 1 / 2 ^ (k + 1) := by positivity
        linarith
  rw [heq]
  exact isOpen_Ioo.preimage continuous_subtype_val

/-- A function `f : QuantizedInterval → Y` is continuous if and only if
`f (quantizedInvPow k) → f quantizedZero` as `k → ∞`. -/
theorem continuous_quantizedInterval_iff {Y : Type*} [TopologicalSpace Y]
    (f : QuantizedInterval → Y) :
    Continuous f ↔
      Filter.Tendsto (fun k : ℕ ↦ f (quantizedInvPow k)) Filter.atTop
        (nhds (f quantizedZero)) := by
  constructor
  · intro hf
    exact hf.continuousAt.tendsto.comp tendsto_quantizedInvPow
  · intro h
    rw [continuous_iff_continuousAt]
    intro x
    rcases quantizedInterval_cases x with ⟨k, rfl⟩ | rfl
    · rw [ContinuousAt, tendsto_nhds]
      intro U _ hfx
      exact Filter.mem_of_superset ((isOpen_singleton_quantizedInvPow k).mem_nhds rfl)
        (by rintro _ rfl; exact hfx)
    · rw [ContinuousAt, tendsto_nhds]
      intro U hU h0U
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually (hU.mem_nhds h0U))
      let V : Set QuantizedInterval := Subtype.val ⁻¹' Metric.ball (0 : ℝ) (1 / 2 ^ N)
      have h0V : quantizedZero ∈ V := by
        simp only [V, Set.mem_preimage, Metric.mem_ball, coe_quantizedZero, dist_self]; positivity
      refine Filter.mem_of_superset
        ((Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds h0V) fun y hy ↦ ?_
      rcases quantizedInterval_cases y with ⟨k, rfl⟩ | rfl
      · simp only [Set.mem_preimage, Metric.mem_ball, coe_quantizedInvPow, Real.dist_eq,
          sub_zero] at hy
        rw [abs_of_pos (by positivity)] at hy
        exact hN k (quantizedInvPow_lt_iff.mp hy).le
      · exact h0U

/-- The stage unital $*$-subalgebra $\mathcal{C}_n \subseteq C(\overline{\mathbb{N}}, \mathbb{C})$
consisting of functions constant on $\{x \in \overline{\mathbb{N}} : x \le 1 / 2^{n-1}\}$
(`\label{eq:cn}`, `main3.tex:346-348`). -/
def quantizedStageSubalgebra (n : ℕ) : StarSubalgebra ℂ C(QuantizedInterval, ℂ) where
  carrier := {f : C(QuantizedInterval, ℂ) |
    ∀ x : QuantizedInterval, (x : ℝ) ≤ 1 / 2 ^ (n - 1) →
      f (quantizedInvPow (n - 1)) = f x}
  mul_mem' {f g} hf hg x hx := by simp only [ContinuousMap.mul_apply, hf x hx, hg x hx]
  one_mem' _ _ := by simp
  add_mem' {f g} hf hg x hx := by simp only [ContinuousMap.add_apply, hf x hx, hg x hx]
  zero_mem' _ _ := by simp
  algebraMap_mem' _ _ _ := by simp
  star_mem' {f} hf x hx := by simp only [ContinuousMap.star_apply, hf x hx]

/-- Membership characterization for `quantizedStageSubalgebra n`. -/
@[simp, grind =]
theorem mem_quantizedStageSubalgebra_iff {n : ℕ} {f : C(QuantizedInterval, ℂ)} :
    f ∈ quantizedStageSubalgebra n ↔
      ∀ x : QuantizedInterval, (x : ℝ) ≤ 1 / 2 ^ (n - 1) →
        f (quantizedInvPow (n - 1)) = f x := by
  rfl

/-- `quantizedStageSubalgebra 0` is the scalar subalgebra $\mathbb{C} \mathds{1}$. -/
theorem quantizedStageSubalgebra_zero_eq_bot : quantizedStageSubalgebra 0 = ⊥ := by
  ext f
  simp only [mem_quantizedStageSubalgebra_iff, Nat.zero_sub, pow_zero, div_one,
    StarSubalgebra.mem_bot, Set.mem_range]
  exact ⟨fun hf ↦ ⟨f (quantizedInvPow 0), by ext x; exact hf x (quantizedInterval_coe_le_one x)⟩,
    fun ⟨_, hc⟩ x _ ↦ by rw [← hc]; rfl⟩

/-- `quantizedStageSubalgebra 1` is the scalar subalgebra $\mathbb{C} \mathds{1}$. -/
theorem quantizedStageSubalgebra_one_eq_bot : quantizedStageSubalgebra 1 = ⊥ := by
  ext f
  simp only [mem_quantizedStageSubalgebra_iff, Nat.sub_self, pow_zero, div_one,
    StarSubalgebra.mem_bot, Set.mem_range]
  exact ⟨fun hf ↦ ⟨f (quantizedInvPow 0), by ext x; exact hf x (quantizedInterval_coe_le_one x)⟩,
    fun ⟨_, hc⟩ x _ ↦ by rw [← hc]; rfl⟩

/-- The filtration `n ↦ quantizedStageSubalgebra n` is monotone. -/
theorem monotone_quantizedStageSubalgebra : Monotone quantizedStageSubalgebra := by
  intro m n hmn f hf
  rw [mem_quantizedStageSubalgebra_iff] at hf ⊢
  intro x hx
  have hpow : (1 / 2 ^ (n - 1) : ℝ) ≤ 1 / 2 ^ (m - 1) :=
    quantizedInvPow_le_iff.mpr (Nat.sub_le_sub_right hmn 1)
  rw [← hf (quantizedInvPow (n - 1)) hpow, hf x (hx.trans hpow)]

/-- Each stage subalgebra `quantizedStageSubalgebra n` is norm-closed in
$C(\overline{\mathbb{N}}, \mathbb{C})$. -/
theorem isClosed_quantizedStageSubalgebra (n : ℕ) :
    IsClosed ((quantizedStageSubalgebra n : StarSubalgebra ℂ C(QuantizedInterval, ℂ)) :
      Set C(QuantizedInterval, ℂ)) := by
  have heval : ∀ x : QuantizedInterval, Continuous (fun f : C(QuantizedInterval, ℂ) ↦ f x) :=
    fun x ↦ (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (f - g) x).continuous
  have heq : ((quantizedStageSubalgebra n : StarSubalgebra ℂ C(QuantizedInterval, ℂ)) :
      Set C(QuantizedInterval, ℂ)) =
      ⋂ (x : QuantizedInterval) (_ : (x : ℝ) ≤ 1 / 2 ^ (n - 1)),
        {f : C(QuantizedInterval, ℂ) | f (quantizedInvPow (n - 1)) = f x} := by
    ext f; simp
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_eq (heval _) (heval _)

/-- The union $\bigcup_{n \in \mathbb{N}} \mathcal{C}_n$ is norm-dense in
$C(\overline{\mathbb{N}}, \mathbb{C})$ (`main3.tex:345`). -/
theorem dense_iUnion_quantizedStageSubalgebra :
    Dense (⋃ n : ℕ, (quantizedStageSubalgebra n : Set C(QuantizedInterval, ℂ))) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    ((continuous_quantizedInterval_iff f).mp f.continuous) (ε / 2) (half_pos hε)
  let gFun : QuantizedInterval → ℂ := fun x ↦
    if (x : ℝ) ≤ 1 / 2 ^ N then f (quantizedInvPow N) else f x
  have hg_cont : Continuous gFun := by
    rw [continuous_quantizedInterval_iff]
    have h0 : gFun quantizedZero = f (quantizedInvPow N) :=
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp only [coe_quantizedZero]; positivity) h
    rw [h0]
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
    exact ite_eq_left_iff.mpr fun h ↦ absurd (quantizedInvPow_le_iff.mpr hk) h
  let g : C(QuantizedInterval, ℂ) := ⟨gFun, hg_cont⟩
  refine ⟨g, ?_, ?_⟩
  · rw [Metric.mem_ball, ContinuousMap.dist_lt_iff hε]
    intro x
    change dist (gFun x) (f x) < ε
    by_cases hx : (x : ℝ) ≤ 1 / 2 ^ N
    · have hgx : gFun x = f (quantizedInvPow N) := ite_eq_left_iff.mpr fun h ↦ absurd hx h
      rw [hgx]
      rcases quantizedInterval_cases x with ⟨k, rfl⟩ | rfl
      · calc dist (f (quantizedInvPow N)) (f (quantizedInvPow k))
          _ ≤ dist (f (quantizedInvPow N)) (f quantizedZero) +
              dist (f quantizedZero) (f (quantizedInvPow k)) := dist_triangle _ _ _
          _ = dist (f (quantizedInvPow N)) (f quantizedZero) +
              dist (f (quantizedInvPow k)) (f quantizedZero) := by
              rw [dist_comm (f quantizedZero)]
          _ < ε / 2 + ε / 2 := add_lt_add (hN N le_rfl) (hN k (quantizedInvPow_le_iff.mp hx))
          _ = ε := add_halves ε
      · exact (hN N le_rfl).trans (half_lt_self hε)
    · have hgx : gFun x = f x := ite_eq_right_iff.mpr fun h ↦ absurd h hx
      rw [hgx, dist_self]
      exact hε
  · refine Set.mem_iUnion.mpr ⟨N + 1, ?_⟩
    rw [SetLike.mem_coe, mem_quantizedStageSubalgebra_iff]
    intro x hx
    simp only [Nat.add_sub_cancel] at hx ⊢
    change gFun (quantizedInvPow N) = gFun x
    dsimp only [gFun]
    rw [ite_self, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

end QuantizedIntervalSpace

/-! ### 2. Characteristic Functions, Tail Indicators, and Basis Functions -/

section BasisFunctions

/-- The indicator function $\chi_n \in C(\overline{\mathbb{N}}, \mathbb{C})$ with $\chi_0 = 0$
and $\chi_{k+1} = \chi_{\{1 / 2^k\}}$ (`main3.tex:429, 455`). -/
noncomputable def chiFunc : ℕ → C(QuantizedInterval, ℂ)
  | 0 => 0
  | k + 1 =>
    ⟨fun x ↦ if x = quantizedInvPow k then 1 else 0, by
      rw [continuous_quantizedInterval_iff]
      have h0 : (if quantizedZero = quantizedInvPow k then (1 : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (quantizedInvPow_ne_quantizedZero k)
      rw [h0]
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun j hj ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ by have := quantizedInvPow_injective h; omega⟩

/-- $\chi_0 = 0$. -/
@[simp, grind =]
theorem chiFunc_zero : chiFunc 0 = 0 := by
  rfl

/-- Pointwise formula for `chiFunc (k + 1)`. -/
@[simp, grind =]
theorem chiFunc_succ_apply (k : ℕ) (x : QuantizedInterval) :
    chiFunc (k + 1) x = if x = quantizedInvPow k then 1 else 0 := by
  rfl

/-- Every indicator function `chiFunc n` vanishes at `quantizedZero`. -/
@[simp, grind =]
theorem chiFunc_apply_quantizedZero (n : ℕ) : chiFunc n quantizedZero = 0 := by
  cases n with
  | zero => simp
  | succ k => simp [(quantizedInvPow_ne_quantizedZero k).symm]

/-- Evaluation of `chiFunc n` at `quantizedInvPow k`. -/
theorem chiFunc_apply_quantizedInvPow (n k : ℕ) :
    chiFunc n (quantizedInvPow k) = if n = k + 1 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [chiFunc_succ_apply, quantizedInvPow_injective.eq_iff, Nat.add_right_cancel_iff]
    split_ifs <;> first | omega | rfl

/-- The indicator functions `chiFunc n` are self-adjoint. -/
theorem isSelfAdjoint_chiFunc (n : ℕ) : IsSelfAdjoint (chiFunc n) := by
  ext x
  cases n with
  | zero => simp
  | succ k =>
    simp only [ContinuousMap.star_apply, chiFunc_succ_apply]
    split_ifs <;> simp

/-- The tail characteristic function $\chi_{n_c} = 1 - \sum_{j=0}^{n-1} \chi_j$
(`main3.tex:452, 472, 570`). -/
noncomputable def chiTailFunc (n : ℕ) : C(QuantizedInterval, ℂ) :=
  1 - ∑ j ∈ Finset.range n, chiFunc j

/-- Definitional unfolding of `chiTailFunc`. -/
theorem chiTailFunc_def (n : ℕ) :
    chiTailFunc n = 1 - ∑ j ∈ Finset.range n, chiFunc j := by
  rfl

/-- Pointwise evaluation of `chiTailFunc n` for all $n \in \mathbb{N}$:
$\chi_{n_c}(x) = 1$ if $x \le 1 / 2^{n-1}$ and $0$ otherwise. -/
theorem chiTailFunc_apply (n : ℕ) (x : QuantizedInterval) :
    chiTailFunc n x = if (x : ℝ) ≤ 1 / 2 ^ (n - 1) then 1 else 0 := by
  rw [chiTailFunc_def]
  simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.coe_sum,
    Finset.sum_apply]
  rcases quantizedInterval_cases x with ⟨k, rfl⟩ | rfl
  · simp only [chiFunc_apply_quantizedInvPow, coe_quantizedInvPow]
    have hsum : (∑ j ∈ Finset.range n, if j = k + 1 then (1 : ℂ) else 0) =
        if k + 1 < n then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    rw [hsum]
    have hle : (1 / 2 ^ k : ℝ) ≤ 1 / 2 ^ (n - 1) ↔ ¬ (k + 1 < n) := by
      rw [show (1 / 2 ^ k : ℝ) = (quantizedInvPow k : ℝ) from rfl,
        show (1 / 2 ^ (n - 1) : ℝ) = (quantizedInvPow (n - 1) : ℝ) from rfl,
        quantizedInvPow_le_iff]
      omega
    split_ifs with h1 h2 h2
    · exact absurd h1 (hle.mp h2)
    · ring
    · ring
    · exact absurd (hle.mpr h1) h2
  · simp only [chiFunc_apply_quantizedZero, Finset.sum_const_zero, sub_zero, coe_quantizedZero]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h).symm

/-- The orthogonal basis functions $\varphi_n \in C(\overline{\mathbb{N}}, \mathbb{C})$
(`main3.tex:438-446`): $\varphi_0 = \mathds{1}$ and for $n \ge 1$, $\varphi_n$ takes values
$0$, $-1$, $1$ on $x > 1 / 2^{n-1}$, $x = 1 / 2^{n-1}$, and $x < 1 / 2^{n-1}$ respectively. -/
noncomputable def phiFunc : ℕ → C(QuantizedInterval, ℂ)
  | 0 => 1
  | k + 1 =>
    ⟨fun x ↦
        if (1 / 2 ^ k : ℝ) < (x : ℝ) then 0
        else if (x : ℝ) = 1 / 2 ^ k then -1 else 1, by
      rw [continuous_quantizedInterval_iff]
      have h0 :
          (if (1 / 2 ^ k : ℝ) < (quantizedZero : ℝ) then (0 : ℂ)
           else if (quantizedZero : ℝ) = 1 / 2 ^ k then -1 else 1) = 1 := by
        have hpos : (0 : ℝ) < 1 / 2 ^ k := by positivity
        simp only [coe_quantizedZero]
        split_ifs <;> first | linarith | rfl
      rw [h0]
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun j hj ↦ ?_
      have hlt : (quantizedInvPow j : ℝ) < (quantizedInvPow k : ℝ) :=
        quantizedInvPow_lt_iff.mpr hj
      simp only [coe_quantizedInvPow] at hlt ⊢
      split_ifs <;> first | linarith | rfl⟩

/-- $\varphi_0 = \mathds{1}$ (`main3.tex:445`). -/
@[simp, grind =]
theorem phiFunc_zero : phiFunc 0 = 1 := by
  rfl

/-- Pointwise evaluation of `phiFunc (k + 1)`. -/
@[simp, grind =]
theorem phiFunc_succ_apply (k : ℕ) (x : QuantizedInterval) :
    phiFunc (k + 1) x =
      if (1 / 2 ^ k : ℝ) < (x : ℝ) then 0
      else if (x : ℝ) = 1 / 2 ^ k then -1 else 1 := by
  rfl

/-- Every basis function `phiFunc n` evaluates to $1$ at `quantizedZero`. -/
@[simp, grind =]
theorem phiFunc_apply_quantizedZero (n : ℕ) : phiFunc n quantizedZero = 1 := by
  cases n with
  | zero => simp
  | succ k =>
    have hpos : (0 : ℝ) < 1 / 2 ^ k := by positivity
    simp only [phiFunc_succ_apply, coe_quantizedZero]
    split_ifs <;> first | linarith | rfl

/-- Evaluation of `phiFunc j` at `quantizedInvPow m`. -/
theorem phiFunc_apply_quantizedInvPow (j m : ℕ) :
    phiFunc j (quantizedInvPow m) =
      if j ≤ m then 1 else if j = m + 1 then -1 else 0 := by
  cases j with
  | zero => simp
  | succ t =>
    simp only [phiFunc_succ_apply, coe_quantizedInvPow]
    rcases lt_trichotomy t m with hlt | rfl | hgt
    · have h1 : (1 / 2 ^ m : ℝ) < 1 / 2 ^ t := quantizedInvPow_lt_iff.mpr hlt
      split_ifs <;> first | linarith | omega | rfl
    · simp
    · have h1 : (1 / 2 ^ t : ℝ) < 1 / 2 ^ m := quantizedInvPow_lt_iff.mpr hgt
      split_ifs <;> first | linarith | omega | rfl

/-- **Equation (3.1a) (`\label{eq:phi}`, `main3.tex:450-451`)**:
$\varphi_n = \mathds{1} - \chi_n - \sum_{j=0}^n \chi_j$ for all $n \in \mathbb{N}_0$. -/
theorem phiFunc_eq_one_sub_chiFunc_sub_sum (n : ℕ) :
    phiFunc n = 1 - chiFunc n - ∑ j ∈ Finset.range (n + 1), chiFunc j := by
  ext x
  cases n with
  | zero => simp
  | succ k =>
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, ContinuousMap.coe_sum,
      Finset.sum_apply]
    rcases quantizedInterval_cases x with ⟨m, rfl⟩ | rfl
    · rw [phiFunc_apply_quantizedInvPow]
      simp only [chiFunc_apply_quantizedInvPow]
      have hsum : (∑ j ∈ Finset.range (k + 2), if j = m + 1 then (1 : ℂ) else 0) =
          if m + 1 < k + 2 then 1 else 0 := by
        simp [Finset.sum_ite_eq']
      rw [hsum]
      split_ifs <;> first | omega | ring
    · rw [phiFunc_apply_quantizedZero, chiFunc_apply_quantizedZero]
      simp only [chiFunc_apply_quantizedZero, Finset.sum_const_zero, sub_zero]

/-- **Equation (3.1b) (`\label{eq:phi}`, `main3.tex:452`)**:
$\varphi_n = \chi_{n_c} - 2 \chi_n$ for all $n \ge 1$. -/
theorem phiFunc_eq_chiTailFunc_sub_two_chiFunc {n : ℕ} (hn : 1 ≤ n) :
    phiFunc n = chiTailFunc n - 2 • chiFunc n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [phiFunc_eq_one_sub_chiFunc_sub_sum, chiTailFunc_def, Finset.sum_range_succ, two_nsmul]
  abel

/-- Every basis function `phiFunc n` is self-adjoint. -/
theorem isSelfAdjoint_phiFunc (n : ℕ) : IsSelfAdjoint (phiFunc n) := by
  ext x
  cases n with
  | zero => simp
  | succ k =>
    simp only [ContinuousMap.star_apply, phiFunc_succ_apply]
    split_ifs <;> simp

/-- Every basis function `phiFunc n` has supremum norm $1$. -/
theorem norm_phiFunc (n : ℕ) : ‖phiFunc n‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    cases n with
    | zero => simp
    | succ k =>
      simp only [phiFunc_succ_apply]
      split_ifs <;> simp
  · calc (1 : ℝ) = ‖phiFunc n quantizedZero‖ := by simp
      _ ≤ ‖phiFunc n‖ := ContinuousMap.norm_coe_le_norm (phiFunc n) quantizedZero

end BasisFunctions

/-! ### 3. Proposition 3.2: Faithful Tracial States from Positive $\ell^1$ Weights -/

section WeightedTracialState

private theorem summable_weighted_eval (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) (f : C(QuantizedInterval, ℂ)) :
    Summable (fun k : ℕ ↦ (v (k + 1) : ℂ) * f (quantizedInvPow k)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ v (k + 1) * ‖f‖)
    (hv_sum.summable.mul_right ‖f‖) fun k ↦ ?_
  have hv_nonneg : 0 ≤ v (k + 1) := (hv_pos (k + 1) (Nat.succ_pos k)).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_nonneg]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f (quantizedInvPow k)) hv_nonneg

/-- The positive linear functional $\tau_v(f) = \sum_{n=1}^\infty v_n f(1 / 2^{n-1})$ on
$C(\overline{\mathbb{N}}, \mathbb{C})$ associated to a positive normalized sequence $v \in \ell^1$
(Proposition 3.2, `main3.tex:424-433`). -/
noncomputable def weightedTracialFunctional (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) : C(QuantizedInterval, ℂ) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ ∑' k : ℕ, (v (k + 1) : ℂ) * f (quantizedInvPow k)
      map_add' := fun f g ↦ by
        simp only [ContinuousMap.add_apply, mul_add]
        exact (summable_weighted_eval v hv_pos hv_sum f).tsum_add
          (summable_weighted_eval v hv_pos hv_sum g)
      map_smul' := fun c f ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : (fun k : ℕ ↦ (v (k + 1) : ℂ) * (c * f (quantizedInvPow k))) =
            fun k : ℕ ↦ c * ((v (k + 1) : ℂ) * f (quantizedInvPow k)) := by
          ext k; ring
        rw [h, tsum_mul_left] }
    (fun f hf ↦ by
      have hterm : ∀ k : ℕ,
          (v (k + 1) : ℂ) * f (quantizedInvPow k) =
            ((v (k + 1) * (f (quantizedInvPow k)).re : ℝ) : ℂ) := by
        intro k
        have hfk : 0 ≤ f (quantizedInvPow k) := hf (quantizedInvPow k)
        rw [Complex.nonneg_iff] at hfk
        apply Complex.ext
        · simp
        · simp [hfk.2.symm]
      change 0 ≤ ∑' k : ℕ, (v (k + 1) : ℂ) * f (quantizedInvPow k)
      simp_rw [hterm]
      rw [← Complex.ofReal_tsum, Complex.nonneg_iff]
      refine ⟨tsum_nonneg fun k ↦ ?_, rfl⟩
      have hfk : 0 ≤ f (quantizedInvPow k) := hf (quantizedInvPow k)
      rw [Complex.nonneg_iff] at hfk
      exact mul_nonneg (hv_pos (k + 1) (Nat.succ_pos k)).le hfk.1)

/-- Evaluation formula for `weightedTracialFunctional`. -/
@[simp, grind =]
theorem weightedTracialFunctional_apply (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) (f : C(QuantizedInterval, ℂ)) :
    weightedTracialFunctional v hv_pos hv_sum f =
      ∑' k : ℕ, (v (k + 1) : ℂ) * f (quantizedInvPow k) := by
  rfl

/-- The weak-$*$ state $\tau_v \in S(C(\overline{\mathbb{N}}, \mathbb{C}))$ induced by
`weightedTracialFunctional`. -/
noncomputable def weightedTracialState (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) : WeakDual ℂ C(QuantizedInterval, ℂ) :=
  weakDualOfPositiveLinearMap (weightedTracialFunctional v hv_pos hv_sum)

/-- Evaluation formula for `weightedTracialState`. -/
@[simp, grind =]
theorem weightedTracialState_apply (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) (f : C(QuantizedInterval, ℂ)) :
    weightedTracialState v hv_pos hv_sum f =
      weightedTracialFunctional v hv_pos hv_sum f :=
  weakDualOfPositiveLinearMap_apply _ _

/-- **Proposition 3.2 (tracial state, `main3.tex:424-433`)**:
`weightedTracialFunctional v hv_pos hv_sum` is a tracial state on
$C(\overline{\mathbb{N}}, \mathbb{C})$. -/
theorem weightedTracialFunctional_isTracialState (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) :
    (weightedTracialFunctional v hv_pos hv_sum).IsTracialState := by
  rw [PositiveLinearMap.isTracialState_iff]
  refine ⟨?_, fun f g ↦ by rw [mul_comm]⟩
  simp only [weightedTracialFunctional_apply, ContinuousMap.one_apply, mul_one]
  rw [← Complex.ofReal_tsum, hv_sum.tsum_eq, Complex.ofReal_one]

/-- **Proposition 3.2 (state space membership, `main3.tex:429`)**:
`weightedTracialState v hv_pos hv_sum` belongs to `TauCeti.stateSpace C(QuantizedInterval, ℂ)`. -/
theorem weightedTracialState_mem_stateSpace (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) :
    weightedTracialState v hv_pos hv_sum ∈ TauCeti.stateSpace C(QuantizedInterval, ℂ) :=
  IsTracialState_mem_stateSpace (weightedTracialFunctional_isTracialState v hv_pos hv_sum)

/-- **Proposition 3.2 (faithfulness, `main3.tex:429-433`)**:
`weightedTracialFunctional v hv_pos hv_sum` is faithful on
$C(\overline{\mathbb{N}}, \mathbb{C})$. -/
theorem weightedTracialFunctional_isFaithful (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) :
    (weightedTracialFunctional v hv_pos hv_sum).IsFaithful := by
  rw [PositiveLinearMap.isFaithful_iff]
  intro f hf
  have hterm : ∀ k : ℕ,
      (v (k + 1) : ℂ) * (star f * f) (quantizedInvPow k) =
        ((v (k + 1) * ‖f (quantizedInvPow k)‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hnonneg : ∀ j : ℕ, 0 ≤ v (j + 1) * ‖f (quantizedInvPow j)‖ ^ 2 := fun j ↦
    mul_nonneg (hv_pos (j + 1) (Nat.succ_pos j)).le (sq_nonneg _)
  have hsum_real : Summable (fun k : ℕ ↦ v (k + 1) * ‖f (quantizedInvPow k)‖ ^ 2) :=
    Summable.of_nonneg_of_le hnonneg
      (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _)
          (ContinuousMap.norm_coe_le_norm f (quantizedInvPow k)) 2)
        (hv_pos (k + 1) (Nat.succ_pos k)).le)
      (hv_sum.summable.mul_right (‖f‖ ^ 2))
  have htsum_zero : ∑' k : ℕ, v (k + 1) * ‖f (quantizedInvPow k)‖ ^ 2 = 0 := by
    rw [weightedTracialFunctional_apply] at hf
    simp_rw [hterm] at hf
    rw [← Complex.ofReal_tsum] at hf
    exact Complex.ofReal_eq_zero.mp hf
  have hall_zero : ∀ k : ℕ, f (quantizedInvPow k) = 0 := by
    intro k
    have hle : v (k + 1) * ‖f (quantizedInvPow k)‖ ^ 2 ≤
        ∑' j : ℕ, v (j + 1) * ‖f (quantizedInvPow j)‖ ^ 2 :=
      hsum_real.le_tsum k fun j _ ↦ hnonneg j
    have hk0 : v (k + 1) * ‖f (quantizedInvPow k)‖ ^ 2 = 0 :=
      le_antisymm (hle.trans_eq htsum_zero) (hnonneg k)
    have hsq : ‖f (quantizedInvPow k)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hk0).resolve_left (hv_pos (k + 1) (Nat.succ_pos k)).ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hzero : f quantizedZero = 0 := by
    have htend := (continuous_quantizedInterval_iff f).mp f.continuous
    have htend0 : Filter.Tendsto (fun k : ℕ ↦ f (quantizedInvPow k)) Filter.atTop (nhds 0) := by
      simp_rw [hall_zero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique htend htend0
  ext x
  rcases quantizedInterval_cases x with ⟨k, rfl⟩ | rfl
  · exact hall_zero k
  · exact hzero

/-- **Proposition 3.2 (evaluation on $\chi_n$, `main3.tex:429`)**:
$\tau_v(\chi_n) = v_n$ for all $n \ge 1$. -/
theorem weightedTracialFunctional_chiFunc (v : ℕ → ℝ) (hv_pos : ∀ n ≥ 1, 0 < v n)
    (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) {n : ℕ} (hn : 1 ≤ n) :
    weightedTracialFunctional v hv_pos hv_sum (chiFunc n) = (v n : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [weightedTracialFunctional_apply]
  have hterm : (fun k : ℕ ↦ (v (k + 1) : ℂ) * chiFunc (m + 1) (quantizedInvPow k)) =
      fun k : ℕ ↦ if k = m then (v (m + 1) : ℂ) else 0 := by
    ext k
    rw [chiFunc_apply_quantizedInvPow]
    split_ifs with h1 h2 h2
    · subst h2; simp
    · omega
    · omega
    · simp
  rw [hterm, tsum_ite_eq]

end WeightedTracialState

/-! ### 4. Lemma 3.3: Expanding $\chi_n$ in Terms of $\varphi_0, \ldots, \varphi_n$ -/

section ChiExpansion

private theorem sum_range_inv_two_pow_succ (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 ^ (k + 1) : ℂ) = 1 - 1 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hne]
    ring

/-- **Lemma 3.3 (`\label{l:chi-vhi}`, `main3.tex:457-487`)**: For all $n \in \mathbb{N}_0$,
$$\chi_n = \frac{1}{2^{n+1}}(\varphi_0 - 2^{n+1} \varphi_n) +
  \sum_{k=0}^n \frac{1}{2^{k+1}} \varphi_{n - k}.$$ -/
theorem chiFunc_eq_linear_combination_phiFunc (n : ℕ) :
    chiFunc n =
      (1 / 2 ^ (n + 1) : ℂ) • (phiFunc 0 - ((2 : ℂ) ^ (n + 1)) • phiFunc n) +
        ∑ k ∈ Finset.range (n + 1), (1 / 2 ^ (k + 1) : ℂ) • phiFunc (n - k) := by
  cases n with
  | zero =>
    ext x
    simp only [zero_add, chiFunc_zero, ContinuousMap.zero_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.sub_apply, phiFunc_zero, ContinuousMap.one_apply,
      Finset.range_one, Finset.sum_singleton, Nat.sub_self, smul_eq_mul]
    ring
  | succ r =>
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      phiFunc_zero, ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    have hcancel :
        (1 / 2 ^ (r + 1 + 1) : ℂ) * (1 - (2 : ℂ) ^ (r + 1 + 1) * phiFunc (r + 1) x) =
          1 / 2 ^ (r + 2) - phiFunc (r + 1) x := by
      have hne : (2 : ℂ) ^ (r + 2) ≠ 0 := pow_ne_zero (r + 2) (by norm_num)
      field_simp [hne]
    rw [hcancel]
    rcases quantizedInterval_cases x with ⟨m, rfl⟩ | rfl
    · rw [chiFunc_apply_quantizedInvPow]
      rcases lt_trichotomy r m with hlt | rfl | hgt
      · have hphi_r : phiFunc (r + 1) (quantizedInvPow m) = 1 := by
          rw [phiFunc_apply_quantizedInvPow]; split_ifs <;> first | omega | rfl
        have hsum : (∑ k ∈ Finset.range (r + 2),
            (1 / 2 ^ (k + 1) : ℂ) * phiFunc (r + 1 - k) (quantizedInvPow m)) =
            ∑ k ∈ Finset.range (r + 2), (1 / 2 ^ (k + 1) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [phiFunc_apply_quantizedInvPow]; split_ifs <;> first | omega | ring
        rw [ite_eq_right_iff.mpr (by omega), hphi_r, hsum, sum_range_inv_two_pow_succ]
        ring
      · have hphi_r : phiFunc (r + 1) (quantizedInvPow r) = -1 := by
          rw [phiFunc_apply_quantizedInvPow]; split_ifs <;> first | omega | rfl
        have hsum_split :
            (∑ k ∈ Finset.range (r + 2),
              (1 / 2 ^ (k + 1) : ℂ) * phiFunc (r + 1 - k) (quantizedInvPow r)) =
            (∑ k ∈ Finset.range (r + 1), (1 / 2 ^ (k + 2) : ℂ)) + (1 / 2 : ℂ) * (-1) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, hphi_r, zero_add, pow_one]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [phiFunc_apply_quantizedInvPow]; split_ifs <;> first | omega | ring
        have htail : ∑ k ∈ Finset.range (r + 1), (1 / 2 ^ (k + 2) : ℂ) =
            (1 / 2 : ℂ) * (1 - 1 / 2 ^ (r + 1)) := by
          have hfac : ∀ k : ℕ, (1 / 2 ^ (k + 2) : ℂ) = (1 / 2 : ℂ) * (1 / 2 ^ (k + 1)) :=
            fun k ↦ by rw [pow_succ']; ring
          simp_rw [hfac, ← Finset.mul_sum, sum_range_inv_two_pow_succ]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hphi_r, hsum_split, htail, pow_succ']
        have hne : (2 : ℂ) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (by norm_num)
        field_simp [hne]
        ring
      · have hphi_r : phiFunc (r + 1) (quantizedInvPow m) = 0 := by
          rw [phiFunc_apply_quantizedInvPow]; split_ifs <;> first | omega | rfl
        have hsum :
            (∑ k ∈ Finset.range (r + 2),
              (1 / 2 ^ (k + 1) : ℂ) * phiFunc (r + 1 - k) (quantizedInvPow m)) =
            -(1 / 2 ^ (r - m + 1) : ℂ) +
              ∑ t ∈ Finset.range (m + 1), (1 / 2 ^ (r - m + 2 + t) : ℂ) := by
          have hsplit : r + 2 = (r - m + 1) + (m + 1) := by omega
          rw [hsplit, Finset.sum_range_add]
          have hfirst :
              (∑ k ∈ Finset.range (r - m + 1),
                (1 / 2 ^ (k + 1) : ℂ) * phiFunc (r + 1 - k) (quantizedInvPow m)) =
              -(1 / 2 ^ (r - m + 1) : ℂ) := by
            rw [Finset.sum_range_succ]
            have hzeros :
                (∑ k ∈ Finset.range (r - m),
                  (1 / 2 ^ (k + 1) : ℂ) * phiFunc (r + 1 - k) (quantizedInvPow m)) = 0 := by
              refine Finset.sum_eq_zero fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              rw [phiFunc_apply_quantizedInvPow]; split_ifs <;> first | omega | ring
            rw [hzeros, zero_add, phiFunc_apply_quantizedInvPow]
            split_ifs <;> first | omega | ring
          have hsecond :
              (∑ t ∈ Finset.range (m + 1),
                (1 / 2 ^ (r - m + 1 + t + 1) : ℂ) *
                  phiFunc (r + 1 - (r - m + 1 + t)) (quantizedInvPow m)) =
              ∑ t ∈ Finset.range (m + 1), (1 / 2 ^ (r - m + 2 + t) : ℂ) := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [Finset.mem_range] at ht
            rw [phiFunc_apply_quantizedInvPow]
            have hexp : r - m + 1 + t + 1 = r - m + 2 + t := by omega
            rw [hexp]; split_ifs <;> first | omega | ring
          rw [hfirst, hsecond]
        have htail :
            ∑ t ∈ Finset.range (m + 1), (1 / 2 ^ (r - m + 2 + t) : ℂ) =
              (1 / 2 ^ (r - m + 1) : ℂ) * (1 - 1 / 2 ^ (m + 1)) := by
          have hfac : ∀ t : ℕ,
              (1 / 2 ^ (r - m + 2 + t) : ℂ) =
                (1 / 2 ^ (r - m + 1) : ℂ) * (1 / 2 ^ (t + 1)) := fun t ↦ by
            have hexp : r - m + 2 + t = (r - m + 1) + (t + 1) := by omega
            rw [hexp, pow_add]; ring
          simp_rw [hfac, ← Finset.mul_sum, sum_range_inv_two_pow_succ]
        rw [ite_eq_right_iff.mpr (by omega), hphi_r, hsum, htail]
        have hexp : r + 2 = (r - m + 1) + (m + 1) := by omega
        rw [hexp, pow_add]
        have h1 : (2 : ℂ) ^ (r - m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [h1, h2]
        ring
    · simp only [chiFunc_apply_quantizedZero, phiFunc_apply_quantizedZero, mul_one,
        sum_range_inv_two_pow_succ]
      ring

end ChiExpansion

/-! ### 5. Proposition 3.4: Spanning Property of $\varphi_0, \ldots, \varphi_{n-1}$ -/

section StageSpan

/-- For every $k < n$, the basis function `phiFunc k` belongs to `quantizedStageSubalgebra n`. -/
theorem phiFunc_mem_quantizedStageSubalgebra {n k : ℕ} (hk : k < n) :
    phiFunc k ∈ quantizedStageSubalgebra n := by
  rw [mem_quantizedStageSubalgebra_iff]
  intro x hx
  cases k with
  | zero => simp
  | succ j =>
    simp only [phiFunc_succ_apply, coe_quantizedInvPow]
    have hlt1 : (1 / 2 ^ (n - 1) : ℝ) < 1 / 2 ^ j := quantizedInvPow_lt_iff.mpr (by omega)
    have hlt2 : (x : ℝ) < 1 / 2 ^ j := hx.trans_lt hlt1
    split_ifs <;> first | linarith | rfl

/-- **Proposition 3.4 (`\label{p:vhi-span}`, `main3.tex:490-508`)**: For all $n \ge 1$,
$\mathcal{C}_n = \mathrm{span}_{\mathbb{C}}\{\varphi_0, \varphi_1, \ldots, \varphi_{n-1}\}$. -/
theorem quantizedStageSubalgebra_toSubmodule_eq_span_phiFunc {n : ℕ} (hn : 1 ≤ n) :
    (quantizedStageSubalgebra n).toSubalgebra.toSubmodule =
      Submodule.span ℂ (phiFunc '' (Finset.range n : Set ℕ)) := by
  apply le_antisymm
  · intro f hf
    have hmem : ∀ j < n, phiFunc j ∈ Submodule.span ℂ (phiFunc '' (Finset.range n : Set ℕ)) :=
      fun j hj ↦ Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj), rfl⟩
    have hchi_mem : ∀ j < n,
        chiFunc j ∈ Submodule.span ℂ (phiFunc '' (Finset.range n : Set ℕ)) := by
      intro j hj
      rw [chiFunc_eq_linear_combination_phiFunc j]
      refine Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem 0 hn)
          (Submodule.smul_mem _ _ (hmem j hj))))
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hmem (j - k) (by omega)))
    have hdecomp : f = f (quantizedInvPow (n - 1)) • phiFunc 0 +
        ∑ k ∈ Finset.range (n - 1),
          (f (quantizedInvPow k) - f (quantizedInvPow (n - 1))) • chiFunc (k + 1) := by
      ext x
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, phiFunc_zero,
        ContinuousMap.one_apply, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul, mul_one]
      by_cases hx : (x : ℝ) ≤ 1 / 2 ^ (n - 1)
      · have hsum0 : (∑ k ∈ Finset.range (n - 1),
            (f (quantizedInvPow k) - f (quantizedInvPow (n - 1))) * chiFunc (k + 1) x) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hne : x ≠ quantizedInvPow k := by
            intro heq
            rw [heq, coe_quantizedInvPow] at hx
            have := quantizedInvPow_le_iff.mp hx
            omega
          simp [hne]
        rw [hsum0, add_zero, hf x hx]
      · rcases quantizedInterval_cases x with ⟨m, rfl⟩ | rfl
        · have hm : m < n - 1 := by
            have : ¬ (n - 1 ≤ m) := fun h ↦ hx (quantizedInvPow_le_iff.mpr h)
            omega
          have hsum :
              (∑ k ∈ Finset.range (n - 1),
                (f (quantizedInvPow k) - f (quantizedInvPow (n - 1))) *
                  chiFunc (k + 1) (quantizedInvPow m)) =
              f (quantizedInvPow m) - f (quantizedInvPow (n - 1)) := by
            rw [Finset.sum_eq_single m]
            · rw [chiFunc_apply_quantizedInvPow]; simp
            · intro k _ hkm
              rw [chiFunc_apply_quantizedInvPow]
              rw [ite_eq_right_iff.mpr (by omega), mul_zero]
            · intro hnot
              exact absurd (Finset.mem_range.mpr hm) hnot
          rw [hsum]
          ring
        · exfalso
          exact hx (by simp only [coe_quantizedZero]; positivity)
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 0 hn))
      (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (hchi_mem (k + 1) (by rw [Finset.mem_range] at hk; omega)))
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hk
    exact phiFunc_mem_quantizedStageSubalgebra hk

end StageSpan

/-! ### 6. Proposition 3.5: Uniqueness of the Dyadic Weight Sequence -/

section DyadicWeight

/-- **Proposition 3.5 (`\label{p:best-sequence}`, `main3.tex:513-540`)**: For a positive
normalized $\ell^1$ sequence $v = (v_n)_{n \ge 1}$, the associated tracial state $\tau_v$
vanishes on all $\varphi_n$ ($n \ge 1$) if and only if $v_n = 2^{-n}$ for all $n \ge 1$. -/
theorem forall_weightedTracialFunctional_phiFunc_eq_zero_iff (v : ℕ → ℝ)
    (hv_pos : ∀ n ≥ 1, 0 < v n) (hv_sum : HasSum (fun k : ℕ ↦ v (k + 1)) 1) :
    (∀ n : ℕ, 1 ≤ n → weightedTracialFunctional v hv_pos hv_sum (phiFunc n) = 0) ↔
      (∀ n : ℕ, 1 ≤ n → v n = (2 : ℝ) ^ (-(n : ℤ))) := by
  have hτ1 : weightedTracialFunctional v hv_pos hv_sum 1 = 1 :=
    (weightedTracialFunctional_isTracialState v hv_pos hv_sum).map_one
  constructor
  · intro hφ n hn
    have hval : (v n : ℂ) = weightedTracialFunctional v hv_pos hv_sum (chiFunc n) :=
      (weightedTracialFunctional_chiFunc v hv_pos hv_sum hn).symm
    rw [chiFunc_eq_linear_combination_phiFunc n, map_add, map_smul, map_sub, map_smul,
      map_sum] at hval
    have hsum :
        (∑ k ∈ Finset.range (n + 1),
          weightedTracialFunctional v hv_pos hv_sum
            ((1 / 2 ^ (k + 1) : ℂ) • phiFunc (n - k))) =
        (1 / 2 ^ (n + 1) : ℂ) := by
      rw [Finset.sum_range_succ]
      have hprev :
          (∑ k ∈ Finset.range n,
            weightedTracialFunctional v hv_pos hv_sum
              ((1 / 2 ^ (k + 1) : ℂ) • phiFunc (n - k))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [map_smul, hφ (n - k) (by omega), smul_zero]
      rw [hprev, zero_add, Nat.sub_self, map_smul, phiFunc_zero, hτ1, smul_eq_mul, mul_one]
    rw [hsum, phiFunc_zero, hτ1, hφ n hn, smul_zero, sub_zero, smul_eq_mul, mul_one] at hval
    have hsimp : (1 / 2 ^ (n + 1) : ℂ) + 1 / 2 ^ (n + 1) = (((2 : ℝ) ^ (-(n : ℤ)) : ℝ) : ℂ) := by
      rw [zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
        pow_succ']
      have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      field_simp [hne]
      ring
    exact Complex.ofReal_injective (hval.trans hsimp)
  · intro hv n hn
    rw [phiFunc_eq_one_sub_chiFunc_sub_sum n, map_sub, map_sub, map_sum, hτ1,
      weightedTracialFunctional_chiFunc v hv_pos hv_sum hn, hv n hn]
    have hsum :
        (∑ j ∈ Finset.range (n + 1),
          weightedTracialFunctional v hv_pos hv_sum (chiFunc j)) =
        ∑ k ∈ Finset.range n, (1 / 2 ^ (k + 1) : ℂ) := by
      rw [Finset.sum_range_succ']
      simp only [chiFunc_zero, map_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [weightedTracialFunctional_chiFunc v hv_pos hv_sum (Nat.succ_pos k),
        hv (k + 1) (Nat.succ_pos k), zpow_neg, zpow_natCast, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_ofNat, one_div]
    rw [hsum, sum_range_inv_two_pow_succ, zpow_neg, zpow_natCast, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat, one_div]
    ring

/-- The canonical dyadic weight sequence $v_n = 2^{-n}$ (`main3.tex:541`). -/
noncomputable def dyadicWeight (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ))

/-- Definitional unfolding of `dyadicWeight`. -/
theorem dyadicWeight_def (n : ℕ) : dyadicWeight n = (2 : ℝ) ^ (-(n : ℤ)) := by
  rfl

/-- Fraction form `dyadicWeight n = 1 / 2 ^ n`. -/
theorem dyadicWeight_eq_inv_pow (n : ℕ) : dyadicWeight n = 1 / 2 ^ n := by
  rw [dyadicWeight_def, zpow_neg, zpow_natCast, one_div]

/-- Every dyadic weight `dyadicWeight n` ($n \ge 1$) is strictly positive. -/
theorem dyadicWeight_pos : ∀ n ≥ 1, 0 < dyadicWeight n := fun n _ ↦ by
  rw [dyadicWeight_eq_inv_pow]; positivity

/-- The dyadic weights satisfy $\sum_{k=0}^\infty 2^{-(k+1)} = 1$. -/
theorem hasSum_dyadicWeight : HasSum (fun k : ℕ ↦ dyadicWeight (k + 1)) 1 := by
  have h : (fun k : ℕ ↦ dyadicWeight (k + 1)) = fun k : ℕ ↦ (1 : ℝ) / 2 / 2 ^ k := by
    ext k; rw [dyadicWeight_eq_inv_pow, pow_succ']; ring
  rw [h]
  exact hasSum_geometric_two' (1 : ℝ)

/-- The canonical dyadic faithful tracial functional $\tau_v$ on
$C(\overline{\mathbb{N}}, \mathbb{C})$ for $v_n = 2^{-n}$. -/
noncomputable def dyadicTracialFunctional : C(QuantizedInterval, ℂ) →ₚ[ℂ] ℂ :=
  weightedTracialFunctional dyadicWeight dyadicWeight_pos hasSum_dyadicWeight

/-- Definitional unfolding of `dyadicTracialFunctional`. -/
theorem dyadicTracialFunctional_def :
    dyadicTracialFunctional =
      weightedTracialFunctional dyadicWeight dyadicWeight_pos hasSum_dyadicWeight := by
  rfl

/-- Evaluation formula for `dyadicTracialFunctional`. -/
@[simp, grind =]
theorem dyadicTracialFunctional_apply (f : C(QuantizedInterval, ℂ)) :
    dyadicTracialFunctional f =
      ∑' k : ℕ, (dyadicWeight (k + 1) : ℂ) * f (quantizedInvPow k) := by
  rfl

/-- Evaluation of `dyadicTracialFunctional` on `chiFunc n` for $n \ge 1$. -/
theorem dyadicTracialFunctional_chiFunc {n : ℕ} (hn : 1 ≤ n) :
    dyadicTracialFunctional (chiFunc n) = (1 / 2 ^ n : ℂ) := by
  rw [dyadicTracialFunctional_def, weightedTracialFunctional_chiFunc _ _ _ hn,
    dyadicWeight_eq_inv_pow]
  push_cast
  rfl

/-- The canonical dyadic tracial state $\tau_v \in S(C(\overline{\mathbb{N}}, \mathbb{C}))$ for
$v_n = 2^{-n}$. -/
noncomputable def dyadicTracialState : WeakDual ℂ C(QuantizedInterval, ℂ) :=
  weightedTracialState dyadicWeight dyadicWeight_pos hasSum_dyadicWeight

/-- Definitional unfolding of `dyadicTracialState`. -/
theorem dyadicTracialState_def :
    dyadicTracialState =
      weightedTracialState dyadicWeight dyadicWeight_pos hasSum_dyadicWeight := by
  rfl

/-- Evaluation formula for `dyadicTracialState`. -/
@[simp, grind =]
theorem dyadicTracialState_apply (f : C(QuantizedInterval, ℂ)) :
    dyadicTracialState f = dyadicTracialFunctional f :=
  weightedTracialState_apply dyadicWeight dyadicWeight_pos hasSum_dyadicWeight f

/-- `dyadicTracialFunctional` is a tracial state on $C(\overline{\mathbb{N}}, \mathbb{C})$. -/
theorem dyadicTracialFunctional_isTracialState : dyadicTracialFunctional.IsTracialState :=
  weightedTracialFunctional_isTracialState dyadicWeight dyadicWeight_pos hasSum_dyadicWeight

/-- `dyadicTracialFunctional` is faithful on $C(\overline{\mathbb{N}}, \mathbb{C})$. -/
theorem dyadicTracialFunctional_isFaithful : dyadicTracialFunctional.IsFaithful :=
  weightedTracialFunctional_isFaithful dyadicWeight dyadicWeight_pos hasSum_dyadicWeight

/-- `dyadicTracialState` belongs to `TauCeti.stateSpace C(QuantizedInterval, ℂ)`. -/
theorem dyadicTracialState_mem_stateSpace :
    dyadicTracialState ∈ TauCeti.stateSpace C(QuantizedInterval, ℂ) :=
  weightedTracialState_mem_stateSpace dyadicWeight dyadicWeight_pos hasSum_dyadicWeight

/-- Under the dyadic weight sequence $v_n = 2^{-n}$, $\tau_v(\varphi_n) = 0$ for all $n \ge 1$. -/
theorem dyadicTracialFunctional_phiFunc_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    dyadicTracialFunctional (phiFunc n) = 0 :=
  (forall_weightedTracialFunctional_phiFunc_eq_zero_iff dyadicWeight dyadicWeight_pos
    hasSum_dyadicWeight).mpr (fun _ _ ↦ rfl) n hn

end DyadicWeight

/-! ### 7. Lemma 3.6: Multiplication Table for $\varphi_n$ -/

section PhiMultiplication

private theorem phiFunc_mul_phiFunc_of_lt {m n : ℕ} (hmn : m < n) :
    phiFunc n * phiFunc m = phiFunc n := by
  cases m with
  | zero => simp
  | succ j =>
    cases n with
    | zero => omega
    | succ k =>
      ext x
      simp only [ContinuousMap.mul_apply, phiFunc_succ_apply]
      have hpow : (1 / 2 ^ k : ℝ) < 1 / 2 ^ j :=
        quantizedInvPow_lt_iff.mpr (Nat.succ_lt_succ_iff.mp hmn)
      split_ifs <;> first | linarith | ring

/-- **Lemma 3.6 (distinct indices, `main3.tex:544-563`)**:
If $m \ne n$, then $\varphi_n \varphi_m = \varphi_{\max(m, n)}$. -/
theorem phiFunc_mul_phiFunc_of_ne {n m : ℕ} (hmn : m ≠ n) :
    phiFunc n * phiFunc m = phiFunc (max m n) := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [max_eq_right hlt.le]
    exact phiFunc_mul_phiFunc_of_lt hlt
  · rw [max_eq_left hgt.le, mul_comm]
    exact phiFunc_mul_phiFunc_of_lt hgt

/-- **Lemma 3.6 (equal indices, `main3.tex:564-572`)**:
For all $n \in \mathbb{N}_0$, $\varphi_n \varphi_n = \chi_{n_c}$. -/
theorem phiFunc_mul_self (n : ℕ) : phiFunc n * phiFunc n = chiTailFunc n := by
  ext x
  cases n with
  | zero => simp [chiTailFunc_def]
  | succ k =>
    simp only [ContinuousMap.mul_apply, phiFunc_succ_apply, chiTailFunc_apply,
      Nat.add_sub_cancel]
    split_ifs <;> first | linarith | ring

/-- **Lemma 3.6 (`\label{l:ortholemma}`, `main3.tex:544-572`)**: For all $n, m \in \mathbb{N}_0$,
$\varphi_n \varphi_m = \varphi_{\max(m, n)}$ if $m \ne n$ and $\chi_{n_c}$ if $m = n$. -/
theorem phiFunc_mul_phiFunc (n m : ℕ) :
    phiFunc n * phiFunc m = if m ≠ n then phiFunc (max m n) else chiTailFunc n := by
  split_ifs with hmn
  · exact phiFunc_mul_phiFunc_of_ne hmn
  · rw [not_ne_iff.mp hmn, phiFunc_mul_self]

end PhiMultiplication

/-! ### 8. Theorem 3.7: Orthogonal Basis for $\mathcal{C}_n$ -/

section OrthogonalBasis

/-- **Theorem 3.7 (pairwise orthogonality, `main3.tex:574-579`)**:
For $j \ne k$, $\tau_v(\varphi_j^* \varphi_k) = 0$ with respect to the dyadic tracial state. -/
theorem dyadicTracialFunctional_star_phiFunc_mul_phiFunc_of_ne {j k : ℕ} (hjk : j ≠ k) :
    dyadicTracialFunctional (star (phiFunc j) * phiFunc k) = 0 := by
  rw [(isSelfAdjoint_phiFunc j).star_eq, phiFunc_mul_phiFunc_of_ne (Ne.symm hjk)]
  exact dyadicTracialFunctional_phiFunc_eq_zero (by omega)

/-- Evaluation of `dyadicTracialFunctional` on `chiTailFunc k`:
$\tau_v(\chi_{k_c}) = 1 / 2^{k-1}$. -/
theorem dyadicTracialFunctional_chiTailFunc (k : ℕ) :
    dyadicTracialFunctional (chiTailFunc k) = (1 / 2 ^ (k - 1) : ℂ) := by
  rw [chiTailFunc_def, map_sub, map_sum, dyadicTracialFunctional_isTracialState.map_one]
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Finset.sum_range_succ']
    simp only [chiFunc_zero, map_zero, add_zero]
    have hsum :
        (∑ j ∈ Finset.range m, dyadicTracialFunctional (chiFunc (j + 1))) =
          ∑ j ∈ Finset.range m, (1 / 2 ^ (j + 1) : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dyadicTracialFunctional, weightedTracialFunctional_chiFunc _ _ _ (Nat.succ_pos j),
        dyadicWeight_eq_inv_pow]
      push_cast
      rfl
    rw [hsum, sum_range_inv_two_pow_succ]
    ring

/-- **Theorem 3.7 (diagonal norm-square, `main3.tex:574-579`)**:
For all $k \in \mathbb{N}$, $\tau_v(\varphi_k^* \varphi_k) = 1 / 2^{k-1}$ (in particular,
$\tau_v(\varphi_0^* \varphi_0) = 1$ and $\tau_v(\varphi_k^* \varphi_k) \ne 0$). -/
theorem dyadicTracialFunctional_star_phiFunc_mul_self (k : ℕ) :
    dyadicTracialFunctional (star (phiFunc k) * phiFunc k) = (1 / 2 ^ (k - 1) : ℂ) := by
  rw [(isSelfAdjoint_phiFunc k).star_eq, phiFunc_mul_self, dyadicTracialFunctional_chiTailFunc]

/-- The diagonal inner product $\tau_v(\varphi_0^* \varphi_0)$ equals $1$. -/
theorem dyadicTracialFunctional_star_phiFunc_mul_self_zero :
    dyadicTracialFunctional (star (phiFunc 0) * phiFunc 0) = 1 := by
  rw [dyadicTracialFunctional_star_phiFunc_mul_self]
  simp

/-- Every basis element `phiFunc k` has nonzero $\tau_v$-norm-square. -/
theorem dyadicTracialFunctional_star_phiFunc_mul_self_ne_zero (k : ℕ) :
    dyadicTracialFunctional (star (phiFunc k) * phiFunc k) ≠ 0 := by
  rw [dyadicTracialFunctional_star_phiFunc_mul_self]
  exact div_ne_zero one_ne_zero (pow_ne_zero _ (by norm_num))

/-- The family `phiFunc : ℕ → C(QuantizedInterval, ℂ)` is linearly independent over
$\mathbb{C}$. -/
theorem linearIndependent_phiFunc : LinearIndependent ℂ phiFunc := by
  rw [linearIndependent_iff']
  intro s c hc j hj
  have h0 : dyadicTracialFunctional (star (phiFunc j) * ∑ i ∈ s, c i • phiFunc i) = 0 := by
    rw [hc, mul_zero, map_zero]
  rw [Finset.mul_sum, map_sum] at h0
  have hsum :
      (∑ i ∈ s, dyadicTracialFunctional (star (phiFunc j) * c i • phiFunc i)) =
        c j * dyadicTracialFunctional (star (phiFunc j) * phiFunc j) := by
    rw [Finset.sum_eq_single j]
    · rw [mul_smul_comm, map_smul, smul_eq_mul]
    · intro i _ hij
      rw [mul_smul_comm, map_smul, smul_eq_mul,
        dyadicTracialFunctional_star_phiFunc_mul_phiFunc_of_ne (Ne.symm hij), mul_zero]
    · intro hnot
      exact absurd hj hnot
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0).resolve_right
    (dyadicTracialFunctional_star_phiFunc_mul_self_ne_zero j)

/-- **Theorem 3.7 (`\label{t:ortho-basis}`, `main3.tex:574-579`)**: For each $n \ge 1$, the tuple
$(\varphi_0, \varphi_1, \ldots, \varphi_{n-1})$ forms an orthogonal $\mathbb{C}$-basis of the
stage subalgebra $\mathcal{C}_n$. -/
noncomputable def orthogonalBasis_quantizedStageSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    Module.Basis (Fin n) ℂ (quantizedStageSubalgebra n) :=
  Module.Basis.mk
    (v := fun i : Fin n ↦
      (⟨phiFunc i.1, phiFunc_mem_quantizedStageSubalgebra i.2⟩ : quantizedStageSubalgebra n))
    ((linearIndependent_phiFunc.comp Fin.val Fin.val_injective).of_comp
      (quantizedStageSubalgebra n).toSubalgebra.toSubmodule.subtype)
    (by
      intro x _
      have hx : (x : C(QuantizedInterval, ℂ)) ∈
          Submodule.span ℂ (phiFunc '' (Finset.range n : Set ℕ)) := by
        rw [← quantizedStageSubalgebra_toSubmodule_eq_span_phiFunc hn]
        exact x.2
      have hsub : Submodule.map (quantizedStageSubalgebra n).toSubalgebra.toSubmodule.subtype
          (Submodule.span ℂ (Set.range fun i : Fin n ↦
            (⟨phiFunc i.1, phiFunc_mem_quantizedStageSubalgebra i.2⟩ :
              quantizedStageSubalgebra n))) =
          Submodule.span ℂ (phiFunc '' (Finset.range n : Set ℕ)) := by
        rw [Submodule.map_span]
        congr 1
        ext y
        simp only [Set.mem_image, Set.mem_range, Finset.mem_coe, Finset.mem_range,
          Submodule.coe_subtype]
        exact ⟨fun ⟨_, ⟨i, hi⟩, hy⟩ ↦ ⟨i.1, i.2, hy ▸ congrArg Subtype.val hi⟩,
          fun ⟨k, hk, hy⟩ ↦ ⟨⟨phiFunc k, phiFunc_mem_quantizedStageSubalgebra hk⟩,
            ⟨⟨k, hk⟩, rfl⟩, hy⟩⟩
      rw [← hsub, Submodule.mem_map] at hx
      rcases hx with ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx])

/-- Coercion of the $i$-th basis vector of `orthogonalBasis_quantizedStageSubalgebra hn` to
$C(\overline{\mathbb{N}}, \mathbb{C})$ equals `phiFunc i.1`. -/
@[simp, grind =]
theorem orthogonalBasis_quantizedStageSubalgebra_apply {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (orthogonalBasis_quantizedStageSubalgebra hn i : C(QuantizedInterval, ℂ)) = phiFunc i.1 := by
  simp [orthogonalBasis_quantizedStageSubalgebra]

/-- Distinct basis vectors in `orthogonalBasis_quantizedStageSubalgebra hn` are pairwise
orthogonal with respect to $\langle f, g \rangle_{\tau_v} = \tau_v(f^* g)$. -/
theorem orthogonalBasis_quantizedStageSubalgebra_orthogonal {n : ℕ} (hn : 1 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    dyadicTracialFunctional
      (star (orthogonalBasis_quantizedStageSubalgebra hn i : C(QuantizedInterval, ℂ)) *
        (orthogonalBasis_quantizedStageSubalgebra hn j : C(QuantizedInterval, ℂ))) = 0 := by
  simp only [orthogonalBasis_quantizedStageSubalgebra_apply]
  exact dyadicTracialFunctional_star_phiFunc_mul_phiFunc_of_ne (Fin.val_ne_of_ne hij)

/-- Every stage subalgebra `quantizedStageSubalgebra n` is finite-dimensional over
$\mathbb{C}$. -/
theorem finiteDimensional_quantizedStageSubalgebra (n : ℕ) :
    FiniteDimensional ℂ (quantizedStageSubalgebra n) := by
  cases n with
  | zero =>
    have heq : quantizedStageSubalgebra 0 = quantizedStageSubalgebra 1 := by
      rw [quantizedStageSubalgebra_zero_eq_bot, quantizedStageSubalgebra_one_eq_bot]
    rw [heq]
    exact Module.Finite.of_basis (orthogonalBasis_quantizedStageSubalgebra le_rfl)
  | succ m =>
    exact Module.Finite.of_basis (orthogonalBasis_quantizedStageSubalgebra (Nat.succ_pos m))

/-- For every $n \ge 1$, the complex dimension of `quantizedStageSubalgebra n` is $n$. -/
theorem finrank_quantizedStageSubalgebra {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℂ (quantizedStageSubalgebra n) = n := by
  rw [Module.finrank_eq_card_basis (orthogonalBasis_quantizedStageSubalgebra hn),
    Fintype.card_fin]

end OrthogonalBasis

end Papers.arxiv_2402_05520
