module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inkee Jung, Siu-Cheong Lau, "Logifold: A
   Geometrical Foundation of Ensemble Machine Learning", arXiv:2407.16177 (v2),
   https://arxiv.org/abs/2407.16177. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Papers.arxiv_2407_16177.LinearLogifold

/-!
# Ensemble Machine Learning and Theoretical Accuracy Limitation

Formalization of Section III of Inkee Jung and Siu-Cheong Lau, *Logifold: A Geometrical Foundation
of Ensemble Machine Learning* (`arXiv:2407.16177v2`, `submission.tex`), under standard Lean axioms.

We construct the alternating dyadic dataset $f : (0, 1] \to \{0, 1\}$, formalize 1D interval
classifiers (`IntervalClassifier N`, realizing `Fin 2`-valued linear logical functions) and general
binary classifiers with at most $N$ discontinuities (`HasAtMostNDiscontinuities N`), and prove the
exact sharp accuracy bound $\mu(\{x \in (0, 1] : f(x) = g_{\mathcal{F}}(x)\}) \le
1 - \frac{2}{3} \cdot 2^{-2N}$ via $M_{\mathcal{F}} \le 2N - 1$ and an inductive miss-measure
bound $\ge \frac{1}{3} \cdot 2^{-(k + M)}$. From this we derive Theorem III.1 (with $\delta =
2^{-4N}$ for $N > 0$ and $\delta = 3 \cdot 2^{-3N}$ for $N \ge 3$), exact sharpness $5 / 6$ at
$N = 1$, and compiling counterexamples for the proof's floor-threshold disjunction and the constant
$3$ in the proof of Theorem III.1 and Remark III.2 at $N = 1$.
-/

public section

namespace Papers.arxiv_2407_16177

open Set MeasureTheory
open scoped ENNReal

/-! ### Characteristic indicator function and dyadic intervals -/

/-- Characteristic function $I_E : \mathbb{R} \to \mathbb{R}$ taking value $1$ on $E$ and $0$
outside $E$. -/
noncomputable def charIndicator (E : Set ℝ) (x : ℝ) : ℝ := E.indicator (fun _ ↦ (1 : ℝ)) x
@[simp] lemma charIndicator_of_mem {E : Set ℝ} {x : ℝ} (hx : x ∈ E) : charIndicator E x = 1 :=
  Set.indicator_of_mem hx _
@[simp] lemma charIndicator_of_notMem {E : Set ℝ} {x : ℝ} (hx : x ∉ E) : charIndicator E x = 0 :=
  Set.indicator_of_notMem hx _
lemma measurable_charIndicator {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (charIndicator E) := measurable_const.indicator hE

/-- The $n$-th dyadic interval $E_n = (2^{-n-1}, 2^{-n}] \subseteq (0, 1]$. -/
noncomputable def dyadicInterval (n : ℕ) : Set ℝ :=
  Set.Ioc ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))
lemma measurableSet_dyadicInterval (n : ℕ) : MeasurableSet (dyadicInterval n) := measurableSet_Ioc

/-- Every dyadic interval $E_n = (2^{-n-1}, 2^{-n}]$ is contained in $(0, 1]$. -/
lemma dyadicInterval_subset_Ioc (n : ℕ) : dyadicInterval n ⊆ Set.Ioc 0 1 := fun _ hx ↦
  ⟨lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hx.1,
    le_trans hx.2 (zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))⟩

/-- Distinct dyadic intervals $E_m$ and $E_n$ are disjoint. -/
lemma disjoint_dyadicInterval_of_ne {m n : ℕ} (h : m ≠ n) :
    Disjoint (dyadicInterval m) (dyadicInterval n) := by
  wlog hlt : m < n generalizing m n
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  rw [Set.disjoint_left]; intro x hxm hxn
  linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(n : ℤ) ≤ -(m + 1 : ℤ)),
    hxm.1, hxn.2]

/-- The countable union of the dyadic intervals $E_n = (2^{-n-1}, 2^{-n}]$ equals $(0, 1]$. -/
lemma iUnion_dyadicInterval : (⋃ n : ℕ, dyadicInterval n) = Set.Ioc 0 1 := by
  classical
  refine Set.Subset.antisymm (iUnion_subset dyadicInterval_subset_Ioc) fun x hx ↦ ?_
  have hex : ∃ n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) < x := by
    obtain ⟨M, hM⟩ := exists_nat_gt x⁻¹
    have hpow : (M : ℝ) < (2 : ℝ) ^ (M + 1) := by
      exact_mod_cast lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self M))
    refine ⟨M, ?_⟩
    rw [show -(M + 1 : ℤ) = -((M + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    exact (inv_lt_comm₀ hx.1 (pow_pos (by norm_num) (M + 1))).1 (lt_trans hM hpow)
  let n := Nat.find hex
  refine mem_iUnion.2 ⟨n, Nat.find_spec hex, ?_⟩
  cases hn : n with
  | zero => simpa using hx.2
  | succ m =>
    have hmin := Nat.find_min hex (show m < n by omega); push Not at hmin
    simpa [Nat.cast_succ] using hmin

private lemma two_zpow_neg_succ (n : ℕ) :
    (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [show (-((n + 1 : ℕ) : ℤ)) = (-1 : ℤ) + -(n : ℤ) by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
private lemma two_zpow_sub_succ (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) - (2 : ℝ) ^ (-(n + 1 : ℤ)) = (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
  have h := two_zpow_neg_succ n
  rw [show (-((n + 1 : ℕ) : ℤ)) = -(n + 1 : ℤ) by omega] at h; linarith

/-- The Lebesgue measure of $E_n = (2^{-n-1}, 2^{-n}]$ is $2^{-n-1}$. -/
lemma volume_dyadicInterval (n : ℕ) :
    volume (dyadicInterval n) = ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℤ))) := by
  rw [dyadicInterval, Real.volume_Ioc, two_zpow_sub_succ]
private lemma volume_open_dyadic (n : ℕ) :
    volume (Set.Ioo ((2 : ℝ) ^ (-(n + 1 : ℤ))) ((2 : ℝ) ^ (-(n : ℤ)))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(n + 1 : ℤ))) := by
  rw [Real.volume_Ioo, two_zpow_sub_succ]

private lemma tsum_two_zpow_step2 (m : ℕ) :
    ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((m + 2 * j : ℕ) + 1 : ℤ))) =
      ENNReal.ofReal ((2 / 3 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by
  have hterm : ∀ j : ℕ, (2 : ℝ) ^ (-((m + 2 * j : ℕ) + 1 : ℤ)) =
      (2 : ℝ) ^ (-(m + 1 : ℤ)) * ((1 / 4 : ℝ) ^ j) := fun j ↦ by
    rw [show (-((m + 2 * j : ℕ) + 1 : ℤ)) = (-(m + 1 : ℤ)) + (-2 : ℤ) * (j : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul, zpow_natCast]; congr 1; norm_num
  have hsum : HasSum (fun j : ℕ ↦ (2 : ℝ) ^ (-((m + 2 * j : ℕ) + 1 : ℤ)))
      ((2 : ℝ) ^ (-(m + 1 : ℤ)) * (1 - 1 / 4 : ℝ)⁻¹) := by
    simpa only [← hterm] using
      (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left
        ((2 : ℝ) ^ (-(m + 1 : ℤ)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum.summable, hsum.tsum_eq]
  congr 1; have h := two_zpow_neg_succ m
  rw [show (-((m + 1 : ℕ) : ℤ)) = -(m + 1 : ℤ) by omega] at h; linarith
private lemma volume_iUnion_dyadicInterval_step2 (m : ℕ) :
    volume (⋃ j : ℕ, dyadicInterval (m + 2 * j)) =
      ENNReal.ofReal ((2 / 3 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by
  rw [measure_iUnion (fun _ _ hij ↦ disjoint_dyadicInterval_of_ne (by omega))
    (fun _ ↦ measurableSet_dyadicInterval _)]
  simpa only [volume_dyadicInterval] using tsum_two_zpow_step2 m
private lemma volume_iUnion_open_dyadic_step2 (m : ℕ) :
    volume (⋃ j : ℕ, Set.Ioo ((2 : ℝ) ^ (-((m + 2 * j : ℕ) + 1 : ℤ)))
        ((2 : ℝ) ^ (-((m + 2 * j : ℕ) : ℤ)))) =
      ENNReal.ofReal ((2 / 3 : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) := by
  rw [measure_iUnion
    (fun i j hij ↦ (disjoint_dyadicInterval_of_ne (m := m + 2 * i) (n := m + 2 * j) (by omega)).mono
      Ioo_subset_Ioc_self Ioo_subset_Ioc_self) (fun _ ↦ measurableSet_Ioo)]
  simpa only [volume_open_dyadic] using tsum_two_zpow_step2 m

/-! ### Alternating dyadic target dataset -/

/-- The alternating dyadic dataset function $f : \mathbb{R} \to \mathbb{R}$ defined on $(0, 1]$ by
$f(x) = \sum_{n=0}^{\infty} \frac{(-1)^n + 1}{2} I_{E_n}(x)$. -/
noncomputable def dyadicTarget (x : ℝ) : ℝ :=
  ∑' n : ℕ, (((-1 : ℝ) ^ n + 1) / 2) * charIndicator (dyadicInterval n) x

/-- On the $n$-th dyadic interval $E_n$, `dyadicTarget` evaluates to $\frac{(-1)^n + 1}{2}$. -/
lemma dyadicTarget_apply_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval n) :
    dyadicTarget x = ((-1 : ℝ) ^ n + 1) / 2 := by
  unfold dyadicTarget; rw [tsum_eq_single n]
  · simp [charIndicator_of_mem hx]
  · intro m hmn
    simp [charIndicator_of_notMem (Set.disjoint_left.1 (disjoint_dyadicInterval_of_ne hmn.symm) hx)]
/-- On even dyadic intervals $E_{2m}$, the target function $f$ takes value $1$. -/
lemma dyadicTarget_even {m : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval (2 * m)) :
    dyadicTarget x = 1 := by rw [dyadicTarget_apply_of_mem hx, pow_mul]; norm_num
/-- On odd dyadic intervals $E_{2m+1}$, the target function $f$ takes value $0$. -/
lemma dyadicTarget_odd {m : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval (2 * m + 1)) :
    dyadicTarget x = 0 := by rw [dyadicTarget_apply_of_mem hx, pow_add, pow_mul]; norm_num

/-- The alternating dyadic target function `dyadicTarget` is Borel measurable. -/
lemma measurable_dyadicTarget : Measurable dyadicTarget := by
  refine measurable_of_tendsto_metrizable (f := fun M x ↦
    ∑ n ∈ Finset.range M, (((-1 : ℝ) ^ n + 1) / 2) * charIndicator (dyadicInterval n) x)
    (fun M ↦ Finset.measurable_sum (Finset.range M) fun n _ ↦
      measurable_const.mul (measurable_charIndicator (measurableSet_dyadicInterval n)))
    (tendsto_pi_nhds.2 fun x ↦ ?_)
  by_cases hex : ∃ n : ℕ, x ∈ dyadicInterval n
  · rcases hex with ⟨n, hxn⟩
    have hzero : ∀ m ≠ n, (((-1 : ℝ) ^ m + 1) / 2) * charIndicator (dyadicInterval m) x = 0 :=
      fun m hmn ↦ by
        simp [charIndicator_of_notMem
          (Set.disjoint_left.1 (disjoint_dyadicInterval_of_ne hmn.symm) hxn)]
    rw [show dyadicTarget x = _ from tsum_eq_single n hzero]
    exact tendsto_atTop_of_eventually_const (i₀ := n + 1) fun M hM ↦ Finset.sum_eq_single n
      (fun b _ hbn ↦ hzero b hbn) (fun hnM ↦ (hnM (Finset.mem_range.2 (by omega))).elim)
  · have hzero : ∀ m : ℕ, (((-1 : ℝ) ^ m + 1) / 2) * charIndicator (dyadicInterval m) x = 0 :=
      fun m ↦ by simp [charIndicator_of_notMem (fun hm ↦ hex ⟨m, hm⟩)]
    rw [show dyadicTarget x = 0 by unfold dyadicTarget; simp [hzero]]
    exact tendsto_atTop_of_eventually_const (i₀ := 0) fun M _ ↦ by simp [hzero]

/-! ### 1D linear logical classifiers and general bounded-discontinuity classifiers -/

/-- A one-dimensional linear logical classifier on $(0, 1]$ of model size at most $N$: a partition
of $(0, 1]$ into at most $N + 1$ half-open interval chambers $A_j = (\alpha_{j+1}, \alpha_j]$
determined by endpoints $0 = \alpha_{N+1} \le \alpha_N \le \cdots \le \alpha_1 \le \alpha_0 = 1$,
together with a binary label $\mathrm{val}_j \in \{0, 1\}$ on each chamber. -/
structure IntervalClassifier (N : ℕ) where
  /-- Decreasing boundary endpoints $1 = \alpha_0 \ge \alpha_1 \ge \cdots \ge \alpha_{N+1} = 0$. -/
  α : Fin (N + 2) → ℝ
  /-- Leftmost index boundary $\alpha_0 = 1$. -/
  α_zero : α 0 = 1
  /-- Rightmost index boundary $\alpha_{N+1} = 0$. -/
  α_last : α (Fin.last (N + 1)) = 0
  /-- Antitone endpoint condition $\alpha_{j+1} \le \alpha_j$ for $0 \le j \le N$. -/
  α_antitone : ∀ j : Fin (N + 1), α j.succ ≤ α j.castSucc
  /-- Predicted binary value on each chamber $A_j = (\alpha_{j+1}, \alpha_j]$. -/
  val : Fin (N + 1) → ℝ
  /-- Each chamber prediction takes value $0$ or $1$. -/
  val_binary : ∀ j : Fin (N + 1), val j = 0 ∨ val j = 1

/-- The $j$-th interval chamber $A_j = (\alpha_{j+1}, \alpha_j]$ of a 1D classifier `C`. -/
def IntervalClassifier.chamber {N : ℕ} (C : IntervalClassifier N) (j : Fin (N + 1)) : Set ℝ :=
  Set.Ioc (C.α j.succ) (C.α j.castSucc)
/-- Evaluate a 1D interval classifier $C$ at $x \in \mathbb{R}$ via
$\sum_{j=0}^{N} \mathrm{val}_j \cdot I_{A_j}(x)$. -/
noncomputable def IntervalClassifier.eval {N : ℕ} (C : IntervalClassifier N) (x : ℝ) : ℝ :=
  ∑ j : Fin (N + 1), C.val j * charIndicator (C.chamber j) x
/-- Evaluate a 1D interval classifier $C$ on $\mathbb{R}^1$ with finite binary codomain `Fin 2`. -/
noncomputable def IntervalClassifier.evalFin2 {N : ℕ} (C : IntervalClassifier N)
    (x : Fin 1 → ℝ) : Fin 2 :=
  let _ := Classical.propDecidable; if C.eval (x 0) = 1 then 1 else 0
/-- Construct an alternating 1D interval classifier with chamber labels
$\mathrm{val}_j = \frac{(-1)^j + 1}{2} \in \{0, 1\}$. -/
noncomputable def IntervalClassifier.alternating {N : ℕ} (α : Fin (N + 2) → ℝ)
    (α_zero : α 0 = 1) (α_last : α (Fin.last (N + 1)) = 0)
    (α_antitone : ∀ j : Fin (N + 1), α j.succ ≤ α j.castSucc) : IntervalClassifier N where
  α := α; α_zero := α_zero; α_last := α_last; α_antitone := α_antitone
  val := fun j ↦ ((-1 : ℝ) ^ (j : ℕ) + 1) / 2
  val_binary := fun j ↦ by
    rcases Nat.even_or_odd (j : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · right; rw [hk, ← two_mul, pow_mul]; norm_num
    · left; rw [hk, pow_add, pow_mul]; norm_num

lemma IntervalClassifier.α_le_of_le {N : ℕ} (C : IntervalClassifier N)
    {i k : Fin (N + 2)} (h : i ≤ k) : C.α k ≤ C.α i := by
  let f : ℕ → ℝ := fun m ↦ if hm : m < N + 2 then C.α ⟨m, hm⟩ else 0
  have hf : Antitone f := antitone_nat_of_succ_le fun m ↦ by
    dsimp [f]; split_ifs with h1 h2 h2
    · exact C.α_antitone ⟨m, by omega⟩
    · omega
    · rw [show (⟨m, h2⟩ : Fin (N + 2)) = Fin.last (N + 1) by ext; dsimp; omega, C.α_last]
    · exact le_rfl
  simpa [f, i.2, k.2] using hf h
lemma IntervalClassifier.α_le_one {N : ℕ} (C : IntervalClassifier N) (i : Fin (N + 2)) :
    C.α i ≤ 1 := C.α_zero ▸ C.α_le_of_le (Fin.zero_le i)
/-- Distinct chambers $A_{j_1}$ and $A_{j_2}$ of an `IntervalClassifier` are disjoint. -/
lemma IntervalClassifier.disjoint_chamber_of_ne {N : ℕ} (C : IntervalClassifier N)
    {j₁ j₂ : Fin (N + 1)} (h : j₁ ≠ j₂) : Disjoint (C.chamber j₁) (C.chamber j₂) := by
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this h.symm (lt_of_le_of_ne (not_lt.1 hlt) h.symm)).symm
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  linarith [C.α_le_of_le (show j₁.succ ≤ j₂.castSucc from hlt), hx₁.1, hx₂.2]

/-- The chambers $A_0, \ldots, A_N$ of an `IntervalClassifier N` partition $(0, 1]$. -/
lemma IntervalClassifier.iUnion_chamber {N : ℕ} (C : IntervalClassifier N) :
    (⋃ j : Fin (N + 1), C.chamber j) = Set.Ioc 0 1 := by
  classical
  ext x; simp only [mem_iUnion, IntervalClassifier.chamber]
  refine ⟨fun ⟨j, hx⟩ ↦ ⟨lt_of_le_of_lt (C.α_last ▸ C.α_le_of_le (Fin.le_last _)) hx.1,
      le_trans hx.2 (C.α_le_one _)⟩, fun hx ↦ ?_⟩
  let S := Finset.univ.filter (fun k : Fin (N + 2) ↦ x ≤ C.α k)
  have h0 : (0 : Fin (N + 2)) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, C.α_zero ▸ hx.2⟩
  let kmax := S.max' ⟨0, h0⟩
  have hkne : kmax.1 ≠ N + 1 := fun h ↦ by
    have : C.α kmax = 0 := (Fin.ext h : kmax = Fin.last (N + 1)) ▸ C.α_last
    linarith [hx.1, (Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0⟩)).2]
  refine ⟨⟨kmax.1, by omega⟩, ?_, (Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0⟩)).2⟩
  by_contra hnot; push Not at hnot
  have hle := Finset.le_max' S ⟨kmax.1 + 1, by omega⟩
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩)
  change kmax.1 + 1 ≤ kmax.1 at hle; omega

lemma IntervalClassifier.eval_of_mem_chamber {N : ℕ} (C : IntervalClassifier N)
    {j : Fin (N + 1)} {x : ℝ} (hx : x ∈ C.chamber j) : C.eval x = C.val j := by
  unfold IntervalClassifier.eval; rw [Finset.sum_eq_single j]
  · simp [charIndicator_of_mem hx]
  · intro k _ hkj
    simp [charIndicator_of_notMem (Set.disjoint_left.1 (C.disjoint_chamber_of_ne hkj.symm) hx)]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
lemma IntervalClassifier.exists_mem_chamber {N : ℕ} (C : IntervalClassifier N)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : ∃ j : Fin (N + 1), x ∈ C.chamber j :=
  mem_iUnion.1 (C.iUnion_chamber.symm ▸ hx)
lemma IntervalClassifier.eval_eq_zero_or_one {N : ℕ} (C : IntervalClassifier N)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : C.eval x = 0 ∨ C.eval x = 1 := by
  obtain ⟨j, hj⟩ := C.exists_mem_chamber hx; rw [C.eval_of_mem_chamber hj]; exact C.val_binary j
/-- The real coercion of `C.evalFin2 x` coincides with `C.eval (x 0)` on $(0, 1]$. -/
lemma IntervalClassifier.evalFin2_coe_eq_eval {N : ℕ} (C : IntervalClassifier N)
    {x : Fin 1 → ℝ} (hx : x 0 ∈ Set.Ioc 0 1) : ((C.evalFin2 x : ℕ) : ℝ) = C.eval (x 0) := by
  unfold IntervalClassifier.evalFin2; rcases C.eval_eq_zero_or_one hx with h | h <;> simp [h]

private noncomputable def IntervalClassifier.thresholdAffine {N : ℕ}
    (C : IntervalClassifier N) : (Fin 1 → ℝ) →ᵃ[ℝ] (Fin (N + 2) → ℝ) :=
  AffineMap.const ℝ (Fin 1 → ℝ) C.α +
    ({ toFun := fun (x : Fin 1 → ℝ) (_ : Fin (N + 2)) ↦ -x 0
       map_add' := fun _ _ ↦ by ext; simp [add_comm]
       map_smul' := fun _ _ ↦ by ext; simp } : (Fin 1 → ℝ) →ₗ[ℝ] (Fin (N + 2) → ℝ)).toAffineMap

/-- Every `IntervalClassifier N` defines a 1D `Fin 2`-valued linear logical function on $(0, 1]$. -/
theorem IntervalClassifier.isLinearLogicalFunction {N : ℕ} (C : IntervalClassifier N) :
    IsLinearLogicalFunction {x : Fin 1 → ℝ | x 0 ∈ Set.Ioc 0 1} C.evalFin2 := by
  classical
  let assign : SignPattern (N + 2) → Fin 2 := fun σ ↦
    if (∑ j : Fin (N + 1),
        if (σ j.succ = false ∧ σ j.castSucc = true) then C.val j else 0) = 1 then 1 else 0
  let G := LinearLogicalGraph.ofChamberAssignment C.thresholdAffine assign
  have heq : G.eval = C.evalFin2 := funext fun x ↦ by
    rw [LinearLogicalGraph.ofChamberAssignment_eval]; unfold IntervalClassifier.evalFin2
    dsimp [assign]
    rw [show (∑ j : Fin (N + 1), if (affineSignPattern C.thresholdAffine x j.succ = false ∧
          affineSignPattern C.thresholdAffine x j.castSucc = true) then C.val j else 0) =
          C.eval (x 0) by
      unfold IntervalClassifier.eval; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : (affineSignPattern C.thresholdAffine x j.succ = false ∧
          affineSignPattern C.thresholdAffine x j.castSucc = true) ↔ x 0 ∈ C.chamber j := by
        rw [affineSignPattern_apply_eq_false_iff, affineSignPattern_apply_eq_true_iff]
        change (C.α j.succ + -x 0 < 0 ∧ 0 ≤ C.α j.castSucc + -x 0) ↔
          (C.α j.succ < x 0 ∧ x 0 ≤ C.α j.castSucc)
        constructor <;> intro h <;> constructor <;> linarith
      by_cases hxj : x 0 ∈ C.chamber j
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hmem.2 hxj)).elim), charIndicator_of_mem hxj, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hxj (hmem.1 h)).elim),
          charIndicator_of_notMem hxj, mul_zero]]
  rw [← heq]; exact LinearLogicalGraph.isLinearLogicalFunction_eval _ G

/-- A real-valued function `g` is constant on every open interval inside $(0, 1] \setminus S$. -/
def IsConstantOnOpenIntervalsOff (g : ℝ → ℝ) (S : Finset ℝ) : Prop :=
  ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ Set.Ioc (0 : ℝ) 1 \ (S : Set ℝ) →
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, g x = g y

/-- A binary classifier `g : ℝ → ℝ` on $(0, 1]$ has at most `N` discontinuities if it takes values
in $\{0, 1\}$ on $(0, 1]$ and is constant on every open interval avoiding some finite set of at
most `N` points. -/
def HasAtMostNDiscontinuities (N : ℕ) (g : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioc (0 : ℝ) 1, g x = 0 ∨ g x = 1) ∧
  ∃ S : Finset ℝ, S.card ≤ N ∧ IsConstantOnOpenIntervalsOff g S

/-- Every `IntervalClassifier N` has at most `N` discontinuities on $(0, 1]$. -/
lemma IntervalClassifier.hasAtMostNDiscontinuities {N : ℕ} (C : IntervalClassifier N) :
    HasAtMostNDiscontinuities N C.eval := by
  classical
  refine ⟨fun _ hx ↦ C.eval_eq_zero_or_one hx,
    Finset.univ.image (fun k : Fin N ↦ C.α k.succ.castSucc),
    Finset.card_image_le.trans (by simp), fun a b _ hab x hx y hy ↦ ?_⟩
  by_contra hne
  obtain ⟨j₁, hj₁⟩ := C.exists_mem_chamber (hab hx).1
  obtain ⟨j₂, hj₂⟩ := C.exists_mem_chamber (hab hy).1
  have hjne : j₁ ≠ j₂ := fun heq ↦
    hne ((C.eval_of_mem_chamber hj₁).trans (heq ▸ (C.eval_of_mem_chamber hj₂).symm))
  wlog hlt : j₂ < j₁ generalizing x y j₁ j₂
  · exact this y hy x hx (fun h ↦ hne h.symm) j₂ hj₂ j₁ hj₁ hjne.symm
      (lt_of_le_of_ne (not_lt.1 hlt) hjne)
  have hmemIoo : C.α j₁.castSucc ∈ Set.Ioo a b := ⟨lt_of_lt_of_le hx.1 hj₁.2,
    lt_of_le_of_lt (C.α_le_of_le (show j₂.succ ≤ j₁.castSucc from hlt)) (lt_trans hj₂.1 hy.2)⟩
  let k : Fin N := ⟨(j₁ : ℕ) - 1, by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt; omega⟩
  have hk : k.succ = j₁ := by ext; dsimp [k]; have := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt; omega
  exact (hab hmemIoo).2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ k, by rw [hk]⟩))

/-! ### Majority threshold, ensemble predictors, vote counts, and consistency -/

/-- Majority threshold function $\sigma : \mathbb{R} \to \{0, 1\}$, equal to $1$ on
$[1 / 2, \infty)$ and $0$ on $(-\infty, 1 / 2)$. -/
noncomputable def majorityThreshold (y : ℝ) : ℝ := charIndicator (Set.Ici (1 / 2 : ℝ)) y
lemma majorityThreshold_of_ge {y : ℝ} (hy : (1 / 2 : ℝ) ≤ y) : majorityThreshold y = 1 :=
  charIndicator_of_mem hy
lemma majorityThreshold_of_lt {y : ℝ} (hy : y < (1 / 2 : ℝ)) : majorityThreshold y = 0 :=
  charIndicator_of_notMem (not_le.2 hy)

/-- Ensemble predictor $g_{\mathcal{F}}(x) = \sigma\left(\frac{1}{K} \sum_{i=1}^K f_i(x)\right)$
for a general finite family of real-valued classifiers. -/
noncomputable def genEnsemblePredictor {K : ℕ} (F : Fin K → ℝ → ℝ) (x : ℝ) : ℝ :=
  majorityThreshold ((1 / (K : ℝ)) * ∑ i : Fin K, F i x)
/-- Vote count $M_t(x)$ of classifiers predicting label $t$ at $x$ for a general family `F`. -/
noncomputable def genVoteCount {K : ℕ} (F : Fin K → ℝ → ℝ) (t : ℝ) (x : ℝ) : ℕ :=
  let _ := Classical.propDecidable; (Finset.univ.filter (fun i : Fin K ↦ F i x = t)).card
/-- Consistency $\frac{\max(M_0(x), M_1(x))}{K}$ of a general ensemble family `F` at $x$. -/
noncomputable def genEnsembleConsistency {K : ℕ} (F : Fin K → ℝ → ℝ) (x : ℝ) : ℝ :=
  (max (genVoteCount F 0 x) (genVoteCount F 1 x) : ℝ) / (K : ℝ)

/-- Ensemble predictor $g_{\mathcal{F}}(x) = \sigma\left(\frac{1}{K} \sum_{i=1}^K f_i(x)\right)$
for a finite family of 1D interval classifiers. -/
noncomputable def ensemblePredictor {K N : ℕ} (F : Fin K → IntervalClassifier N) (x : ℝ) : ℝ :=
  genEnsemblePredictor (fun i ↦ (F i).eval) x
/-- Vote count $M_t(x)$ of interval classifiers predicting label $t$ at $x$. -/
noncomputable def voteCount {K N : ℕ} (F : Fin K → IntervalClassifier N) (t : ℝ) (x : ℝ) : ℕ :=
  genVoteCount (fun i ↦ (F i).eval) t x
/-- Consistency $\frac{\max(M_0(x), M_1(x))}{K}$ of an interval-classifier ensemble `F` at $x$. -/
noncomputable def ensembleConsistency {K N : ℕ} (F : Fin K → IntervalClassifier N) (x : ℝ) : ℝ :=
  genEnsembleConsistency (fun i ↦ (F i).eval) x

@[simp] lemma genEnsemblePredictor_eval {K N : ℕ} (F : Fin K → IntervalClassifier N) (x : ℝ) :
    genEnsemblePredictor (fun i ↦ (F i).eval) x = ensemblePredictor F x := by rfl
@[simp] lemma genVoteCount_eval {K N : ℕ} (F : Fin K → IntervalClassifier N) (t x : ℝ) :
    genVoteCount (fun i ↦ (F i).eval) t x = voteCount F t x := by rfl
@[simp] lemma genEnsembleConsistency_eval {K N : ℕ} (F : Fin K → IntervalClassifier N) (x : ℝ) :
    genEnsembleConsistency (fun i ↦ (F i).eval) x = ensembleConsistency F x := by rfl

lemma genVoteCount_zero_add_one {K : ℕ} (F : Fin K → ℝ → ℝ) {x : ℝ}
    (hbin : ∀ i : Fin K, F i x = 0 ∨ F i x = 1) : genVoteCount F 0 x + genVoteCount F 1 x = K := by
  classical
  dsimp only [genVoteCount]
  rw [show (Finset.univ.filter (fun i : Fin K ↦ F i x = 1)) =
      Finset.univ.filter (fun i : Fin K ↦ ¬ F i x = 0) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hbin i with h | h <;> simp [h],
    Finset.card_filter_add_card_filter_not, Finset.card_fin]
lemma gen_sum_eq_voteCount_one {K : ℕ} (F : Fin K → ℝ → ℝ) {x : ℝ}
    (hbin : ∀ i : Fin K, F i x = 0 ∨ F i x = 1) :
    ∑ i : Fin K, F i x = (genVoteCount F 1 x : ℝ) := by
  classical
  calc ∑ i : Fin K, F i x = ∑ i : Fin K, (if F i x = 1 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by rcases hbin i with h | h <;> simp [h]
    _ = (genVoteCount F 1 x : ℝ) := by simp [genVoteCount]
lemma voteCount_zero_add_voteCount_one {K N : ℕ} (F : Fin K → IntervalClassifier N)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) : voteCount F 0 x + voteCount F 1 x = K :=
  genVoteCount_zero_add_one (fun i ↦ (F i).eval) fun i ↦ (F i).eval_eq_zero_or_one hx

/-! ### Vote margin and switch variation lemmas -/

/-- Under consistency $> 3 / 4$ at a binary-valued point $x$, either $M_1(x) > \frac{3}{4}K$ and
$g_{\mathcal{F}}(x) = 1$, or $M_1(x) < \frac{1}{4}K$ and $g_{\mathcal{F}}(x) = 0$. -/
lemma gen_voteCount_one_gt_or_lt_of_consistency_gt {K : ℕ} (F : Fin K → ℝ → ℝ)
    (hK : 0 < K) {x : ℝ} (hbin : ∀ i : Fin K, F i x = 0 ∨ F i x = 1)
    (hcons : (3 / 4 : ℝ) < genEnsembleConsistency F x) :
    (genEnsemblePredictor F x = 1 ∧ (3 / 4 : ℝ) * K < (genVoteCount F 1 x : ℝ)) ∨
      (genEnsemblePredictor F x = 0 ∧ (genVoteCount F 1 x : ℝ) < (1 / 4 : ℝ) * K) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hsum : (genVoteCount F 0 x : ℝ) + (genVoteCount F 1 x : ℝ) = (K : ℝ) := by
    exact_mod_cast genVoteCount_zero_add_one F hbin
  unfold genEnsembleConsistency at hcons; rw [lt_div_iff₀ hKpos] at hcons
  rcases le_total (genVoteCount F 0 x : ℝ) (genVoteCount F 1 x : ℝ) with hle | hle
  · left; rw [max_eq_right hle] at hcons; refine ⟨?_, hcons⟩
    unfold genEnsemblePredictor; rw [gen_sum_eq_voteCount_one F hbin]
    exact majorityThreshold_of_ge (by rw [one_div_mul_eq_div, le_div_iff₀ hKpos]; linarith)
  · right; rw [max_eq_left hle] at hcons; refine ⟨?_, by linarith⟩
    unfold genEnsemblePredictor; rw [gen_sum_eq_voteCount_one F hbin]
    exact majorityThreshold_of_lt (by rw [one_div_mul_eq_div, div_lt_iff₀ hKpos]; linarith)

/-- Across any prediction switch of a high-consistency general ensemble, $M_1$ changes by strictly
more than $K / 2$. -/
lemma gen_half_card_lt_abs_voteCount_sub_of_predictor_ne {K : ℕ}
    (F : Fin K → ℝ → ℝ) (hK : 0 < K) {y z : ℝ}
    (hy : ∀ i : Fin K, F i y = 0 ∨ F i y = 1) (hz : ∀ i : Fin K, F i z = 0 ∨ F i z = 1)
    (hcy : (3 / 4 : ℝ) < genEnsembleConsistency F y)
    (hcz : (3 / 4 : ℝ) < genEnsembleConsistency F z)
    (hne : genEnsemblePredictor F y ≠ genEnsemblePredictor F z) :
    (K : ℝ) / 2 < |(genVoteCount F 1 y : ℝ) - (genVoteCount F 1 z : ℝ)| := by
  rcases gen_voteCount_one_gt_or_lt_of_consistency_gt F hK hy hcy with ⟨hy1, _⟩ | ⟨hy0, _⟩ <;>
    rcases gen_voteCount_one_gt_or_lt_of_consistency_gt F hK hz hcz with ⟨hz1, _⟩ | ⟨hz0, _⟩
  · exact (hne (hy1.trans hz1.symm)).elim
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith)]; linarith
  · exact (hne (hy0.trans hz0.symm)).elim

/-- Across any prediction switch of a high-consistency general ensemble, strictly more than $K / 2$
classifiers change value. -/
lemma gen_card_lt_two_mul_filter_ne_of_predictor_ne {K : ℕ}
    (F : Fin K → ℝ → ℝ) (hK : 0 < K) {y z : ℝ}
    [DecidablePred fun i : Fin K ↦ F i y ≠ F i z]
    (hy : ∀ i : Fin K, F i y = 0 ∨ F i y = 1) (hz : ∀ i : Fin K, F i z = 0 ∨ F i z = 1)
    (hcy : (3 / 4 : ℝ) < genEnsembleConsistency F y)
    (hcz : (3 / 4 : ℝ) < genEnsembleConsistency F z)
    (hne : genEnsemblePredictor F y ≠ genEnsemblePredictor F z) :
    K < 2 * (Finset.univ.filter (fun i : Fin K ↦ F i y ≠ F i z)).card := by
  have hdiff := gen_half_card_lt_abs_voteCount_sub_of_predictor_ne F hK hy hz hcy hcz hne
  have hle : |(genVoteCount F 1 y : ℝ) - (genVoteCount F 1 z : ℝ)| ≤
      ((Finset.univ.filter (fun i : Fin K ↦ F i y ≠ F i z)).card : ℝ) := by
    rw [← gen_sum_eq_voteCount_one F hy, ← gen_sum_eq_voteCount_one F hz, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    rw [Finset.sum_congr rfl fun i _ ↦ (by
      rcases hy i with h | h <;> rcases hz i with h' | h' <;> simp [h, h'] :
        |F i y - F i z| = if F i y ≠ F i z then (1 : ℝ) else 0), Finset.sum_boole]
  exact_mod_cast (by linarith :
    (K : ℝ) < 2 * ((Finset.univ.filter (fun i : Fin K ↦ F i y ≠ F i z)).card : ℝ))

/-! ### Discontinuity count bound $M_{\mathcal{F}} \le 2N - 1$ and sharp miss-measure lemma -/

/-- Step A: Any high-consistency finite ensemble of $K > 0$ general binary classifiers on $(0, 1]$,
each with at most $N > 0$ discontinuities, agrees outside a finite set `E` with a measurable
function `g'` that is constant on open intervals avoiding a finite set `T ⊆ (0, 1)` of cardinality
at most $2N - 1$. -/
theorem exists_measurable_approx_atMost_two_mul_sub_one_discontinuities {K N : ℕ}
    (F : Fin K → ℝ → ℝ) (hN : 0 < N) (hK : 0 < K)
    (hF : ∀ i : Fin K, HasAtMostNDiscontinuities N (F i))
    (hcons : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < genEnsembleConsistency F x) :
    ∃ (g' : ℝ → ℝ) (E T : Finset ℝ),
      Measurable g' ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, x ∉ (E : Set ℝ) → g' x = genEnsemblePredictor F x) ∧
      T.card ≤ 2 * N - 1 ∧ (∀ t ∈ T, t ∈ Set.Ioo (0 : ℝ) 1) ∧
      IsConstantOnOpenIntervalsOff g' T := by
  classical
  choose S hScard hSconst using fun i : Fin K ↦ (hF i).2
  let B : Finset ℝ := (Finset.univ.biUnion S).filter (fun t ↦ 0 < t ∧ t < 1)
  let r : ℕ := B.card; let e : Fin r ≃o B := B.orderIsoOfFin rfl
  let b : Fin (r + 2) → ℝ := fun k ↦
    if hk0 : k.1 = 0 then 0 else if hkr : k.1 ≤ r then (e ⟨k.1 - 1, by omega⟩ : ℝ) else 1
  have he_mem : ∀ m : Fin r, 0 < (e m : ℝ) ∧ (e m : ℝ) < 1 :=
    fun m ↦ (Finset.mem_filter.1 (e m).2).2
  have hb_zero : b 0 = 0 := by simp [b]
  have hb_last : b (Fin.last (r + 1)) = 1 := by simp [b]
  have hb_inner : ∀ m : Fin r, b ⟨m.1 + 1, by omega⟩ = (e m : ℝ) := fun m ↦ by
    simp [b, show m.1 + 1 ≤ r by omega]
  have hb_strict : StrictMono b := fun j k hjk ↦ by
    have hlt : j.1 < k.1 := hjk; dsimp [b]
    split_ifs <;> first
      | omega | exact (he_mem _).1 | exact (he_mem _).2
      | exact e.strictMono (Fin.mk_lt_mk.2 (by omega)) | norm_num
  have hb_bounds : ∀ k : Fin (r + 2), 0 ≤ b k ∧ b k ≤ 1 := fun k ↦
    ⟨hb_zero ▸ hb_strict.monotone (Fin.zero_le k), hb_last ▸ hb_strict.monotone (Fin.le_last k)⟩
  have hmem_S_idx : ∀ {k₁ k₂ : Fin (r + 2)} {i : Fin K} {x : ℝ},
      x ∈ Set.Ioo (b k₁) (b k₂) → x ∈ S i →
      ∃ m : Fin r, x = (e m : ℝ) ∧ k₁.1 < m.1 + 1 ∧ m.1 + 1 < k₂.1 := by
    intro k₁ k₂ i x hx hxS
    have hxB : x ∈ B := Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hxS⟩,
      lt_of_le_of_lt (hb_bounds _).1 hx.1, lt_of_lt_of_le hx.2 (hb_bounds _).2⟩
    let m : Fin r := e.symm ⟨x, hxB⟩
    have hxe : x = (e m : ℝ) := (congrArg Subtype.val (e.apply_symm_apply ⟨x, hxB⟩)).symm
    rw [← show b ⟨m.1 + 1, by omega⟩ = x by rw [hb_inner m, hxe]] at hx
    exact ⟨m, hxe, hb_strict.lt_iff_lt.1 hx.1, hb_strict.lt_iff_lt.1 hx.2⟩
  let mid : Fin (r + 1) → ℝ := fun j ↦ (b j.castSucc + b j.succ) / 2
  have hmid_mem : ∀ j : Fin (r + 1), mid j ∈ Set.Ioo (b j.castSucc) (b j.succ) := fun j ↦
    ⟨by dsimp [mid]; linarith [hb_strict (Fin.castSucc_lt_succ (i := j))],
      by dsimp [mid]; linarith [hb_strict (Fin.castSucc_lt_succ (i := j))]⟩
  have hmid_Ioc : ∀ j : Fin (r + 1), mid j ∈ Set.Ioc (0 : ℝ) 1 := fun j ↦
    ⟨lt_of_le_of_lt (hb_bounds _).1 (hmid_mem j).1,
      le_of_lt (lt_of_lt_of_le (hmid_mem j).2 (hb_bounds _).2)⟩
  let v : Fin (r + 1) → ℝ := fun j ↦ genEnsemblePredictor F (mid j)
  have hconst_cell : ∀ (j : Fin (r + 1)) (x : ℝ),
      x ∈ Set.Ioo (b j.castSucc) (b j.succ) → genEnsemblePredictor F x = v j := fun j x hx ↦ by
    dsimp [v, genEnsemblePredictor]; congr 2
    refine Finset.sum_congr rfl fun i _ ↦ hSconst i _ _ (hb_strict Fin.castSucc_lt_succ)
      (fun z hz ↦ ⟨⟨lt_of_le_of_lt (hb_bounds _).1 hz.1,
        le_of_lt (lt_of_lt_of_le hz.2 (hb_bounds _).2)⟩,
        fun hzS ↦ by obtain ⟨_, _, h1, h2⟩ := hmem_S_idx hz hzS; dsimp at h1 h2; omega⟩)
      x hx (mid j) (hmid_mem j)
  let J : Finset (Fin r) := Finset.univ.filter (fun m : Fin r ↦ v m.castSucc ≠ v m.succ)
  let T : Finset ℝ := J.image (fun m : Fin r ↦ (e m : ℝ))
  have hT_card : T.card ≤ 2 * N - 1 := by
    have hJ_lower : ∀ m ∈ J,
        K + 1 ≤ 2 * (Finset.univ.filter (fun i : Fin K ↦ (e m : ℝ) ∈ S i)).card := fun m hm ↦ by
      have hlt := gen_card_lt_two_mul_filter_ne_of_predictor_ne F hK
        (fun i ↦ (hF i).1 _ (hmid_Ioc m.castSucc)) (fun i ↦ (hF i).1 _ (hmid_Ioc m.succ))
        (hcons _ (hmid_Ioc m.castSucc)) (hcons _ (hmid_Ioc m.succ)) (Finset.mem_filter.1 hm).2
      have hsub : (Finset.univ.filter (fun i : Fin K ↦ F i (mid m.castSucc) ≠ F i (mid m.succ))) ⊆
          (Finset.univ.filter (fun i : Fin K ↦ (e m : ℝ) ∈ S i)) := fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ i, ?_⟩; by_contra hnotS
        exact hi.2 (hSconst i (b ⟨m.1, by omega⟩) (b ⟨m.1 + 2, by omega⟩)
          (hb_strict (Fin.mk_lt_mk.2 (by omega))) (fun x hx ↦
            ⟨⟨lt_of_le_of_lt (hb_bounds _).1 hx.1, le_of_lt (lt_of_lt_of_le hx.2 (hb_bounds _).2)⟩,
              fun hxS ↦ by
                obtain ⟨m', hxe, h1, h2⟩ := hmem_S_idx hx hxS
                have hm' : m' = m := Fin.ext (by dsimp at h1 h2; omega)
                exact hnotS ((hxe.trans (congrArg (fun k : Fin r ↦ (e k : ℝ)) hm')) ▸ hxS)⟩)
          _ ⟨(hmid_mem m.castSucc).1, lt_trans (hmid_mem m.castSucc).2
              (hb_strict (Fin.mk_lt_mk.2 (by simp)))⟩
          _ ⟨lt_trans (hb_strict (Fin.mk_lt_mk.2 (by simp))) (hmid_mem m.succ).1,
              (hmid_mem m.succ).2⟩)
      have := Finset.card_le_card hsub; omega
    have hsum_lower : J.card * (K + 1) ≤
        2 * ∑ i : Fin K, (J.filter (fun m : Fin r ↦ (e m : ℝ) ∈ S i)).card := by
      rw [← show (∑ m ∈ J, (Finset.univ.filter (fun i : Fin K ↦ (e m : ℝ) ∈ S i)).card) =
          ∑ i : Fin K, (J.filter (fun m : Fin r ↦ (e m : ℝ) ∈ S i)).card by
        simp only [Finset.card_filter]; exact Finset.sum_comm, Finset.mul_sum]
      exact (by simp : J.card * (K + 1) = ∑ _m ∈ J, (K + 1)).trans_le (Finset.sum_le_sum hJ_lower)
    have hsum_upper : (∑ i : Fin K, (J.filter (fun m : Fin r ↦ (e m : ℝ) ∈ S i)).card) ≤ K * N :=
      calc _ ≤ ∑ i : Fin K, (S i).card := Finset.sum_le_sum fun i _ ↦
            Finset.card_le_card_of_injOn (fun m : Fin r ↦ (e m : ℝ))
              (fun _ hm ↦ (Finset.mem_filter.1 hm).2) (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
        _ ≤ ∑ _i : Fin K, N := Finset.sum_le_sum fun i _ ↦ hScard i
        _ = K * N := by simp
    have hJlt : J.card < 2 * N := by nlinarith
    exact (Finset.card_image_le : T.card ≤ J.card).trans (by omega)
  let g' : ℝ → ℝ := fun x ↦
    ∑ j : Fin (r + 1), v j * charIndicator (Set.Ioc (b j.castSucc) (b j.succ)) x
  have hcell_disj : ∀ {j₁ j₂ : Fin (r + 1)}, j₁ ≠ j₂ →
      Disjoint (Set.Ioc (b j₁.castSucc) (b j₁.succ)) (Set.Ioc (b j₂.castSucc) (b j₂.succ)) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)).symm
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    linarith [hb_strict.monotone (show j₁.succ ≤ j₂.castSucc from hlt), hx₁.2, hx₂.1]
  have hg'_on_cell : ∀ (j : Fin (r + 1)) (x : ℝ),
      x ∈ Set.Ioc (b j.castSucc) (b j.succ) → g' x = v j := fun j x hx ↦ by
    dsimp [g']; rw [Finset.sum_eq_single j]
    · simp [charIndicator_of_mem hx]
    · intro k _ hkj; simp [charIndicator_of_notMem (Set.disjoint_left.1 (hcell_disj hkj.symm) hx)]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hcover : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      ∃ j : Fin (r + 1), x ∈ Set.Ioc (b j.castSucc) (b j.succ) := fun x hx ↦ by
    let Sx := Finset.univ.filter (fun k : Fin (r + 2) ↦ b k < x)
    have h0 : (0 : Fin (r + 2)) ∈ Sx := Finset.mem_filter.2 ⟨Finset.mem_univ _, hb_zero ▸ hx.1⟩
    let kmax := Sx.max' ⟨0, h0⟩
    have hkne : kmax.1 ≠ r + 1 := fun h ↦ by
      have : b kmax = 1 := (Fin.ext h : kmax = Fin.last (r + 1)) ▸ hb_last
      linarith [hx.2, (Finset.mem_filter.1 (Finset.max'_mem Sx ⟨0, h0⟩)).2]
    refine ⟨⟨kmax.1, by omega⟩, (Finset.mem_filter.1 (Finset.max'_mem Sx ⟨0, h0⟩)).2, ?_⟩
    by_contra hnot; push Not at hnot
    have hle := Finset.le_max' Sx ⟨kmax.1 + 1, by omega⟩
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩)
    change kmax.1 + 1 ≤ kmax.1 at hle; omega
  refine ⟨g', insert (1 : ℝ) B, T, Finset.measurable_sum Finset.univ fun _ _ ↦
      measurable_const.mul (measurable_charIndicator measurableSet_Ioc),
    ?_, hT_card, fun t ht ↦ by rcases Finset.mem_image.1 ht with ⟨m, _, rfl⟩; exact he_mem m, ?_⟩
  · intro x hx hxE; obtain ⟨j, hj⟩ := hcover x hx
    have hne_right : x ≠ b j.succ := fun hxeq ↦ by
      by_cases hjr : j.1 < r
      · exact hxE (Finset.mem_coe.2 (Finset.mem_insert_of_mem (by
          rw [hxeq, show j.succ = ⟨j.1 + 1, by omega⟩ from rfl, hb_inner ⟨j.1, hjr⟩]
          exact (e ⟨j.1, hjr⟩).2)))
      · exact hxE (Finset.mem_coe.2 ((by
          rw [hxeq, show j.succ = Fin.last (r + 1) by ext; dsimp; omega, hb_last] : x = 1) ▸
          Finset.mem_insert_self 1 B))
    rw [hg'_on_cell j x hj, hconst_cell j x ⟨hj.1, lt_of_le_of_ne hj.2 hne_right⟩]
  · intro a b₀ _ hab x hx y hy
    obtain ⟨j₁, hj₁⟩ := hcover x (hab hx).1; obtain ⟨j₂, hj₂⟩ := hcover y (hab hy).1
    rw [hg'_on_cell j₁ x hj₁, hg'_on_cell j₂ y hj₂]
    wlog hle : j₁ ≤ j₂ generalizing x y j₁ j₂
    · exact (this y hy x hx j₂ hj₂ j₁ hj₁ (le_of_not_ge hle)).symm
    have hstep : ∀ (d : ℕ) (hd : j₁.1 + d ≤ j₂.1), v j₁ = v ⟨j₁.1 + d, by omega⟩ := fun d ↦ by
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd; rw [ih (by omega)]
        let m : Fin r := ⟨j₁.1 + d, by omega⟩
        have hbm : b ⟨m.1 + 1, by omega⟩ ∈ Set.Ioo a b₀ :=
          ⟨lt_of_lt_of_le hx.1 (le_trans hj₁.2
              (hb_strict.monotone (Fin.mk_le_mk.2 (by dsimp [m]; omega)))),
            lt_trans (lt_of_le_of_lt
              (hb_strict.monotone (Fin.mk_le_mk.2 (by dsimp [m]; omega))) hj₂.1) hy.2⟩
        by_contra hne; exact (hab hbm).2 (Finset.mem_coe.2 (hb_inner m ▸
          Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, hne⟩, rfl⟩))
    simpa [Nat.add_sub_of_le (Fin.le_def.1 hle)] using hstep (j₂.1 - j₁.1) (by omega)

private lemma dyadicTarget_ne_succ_val {n : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval (n + 1)) :
    dyadicTarget x ≠ ((-1 : ℝ) ^ n + 1) / 2 := by
  rw [dyadicTarget_apply_of_mem hx, pow_succ]
  intro h; exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0) (by linarith)

private lemma miss_measure_ge_zero (k : ℕ) (g : ℝ → ℝ)
    (hconst : ∀ x ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))),
      ∀ y ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))), g x = g y) :
    ENNReal.ofReal ((1 / 3 : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) ≤
      volume {x ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))) | dyadicTarget x ≠ g x} := by
  classical
  let x₀ : ℝ := (2 : ℝ) ^ (-(k + 1 : ℤ))
  have hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))) :=
    ⟨zpow_pos (by norm_num) _, zpow_lt_zpow_right₀ (by norm_num) (by omega)⟩
  let s : ℕ := if g x₀ = ((-1 : ℝ) ^ k + 1) / 2 then 1 else 0
  have hsub : (⋃ j : ℕ, Set.Ioo ((2 : ℝ) ^ (-((k + s + 2 * j : ℕ) + 1 : ℤ)))
      ((2 : ℝ) ^ (-((k + s + 2 * j : ℕ) : ℤ)))) ⊆
      {x ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))) | dyadicTarget x ≠ g x} := fun x hx ↦ by
    rcases mem_iUnion.1 hx with ⟨j, hxj⟩
    have hpos : (0 : ℝ) < x := lt_trans (zpow_pos (by norm_num) _) hxj.1
    have hlt : x < (2 : ℝ) ^ (-(k : ℤ)) :=
      lt_of_lt_of_le hxj.2 (zpow_le_zpow_right₀ (by norm_num) (by omega))
    refine ⟨⟨hpos, le_of_lt hlt⟩, ?_⟩
    rw [hconst x ⟨hpos, hlt⟩ x₀ hx₀, dyadicTarget_apply_of_mem (Ioo_subset_Ioc_self hxj)]
    by_cases hc : g x₀ = ((-1 : ℝ) ^ k + 1) / 2
    · rw [show s = 1 by simp [s, hc], hc, show (-1 : ℝ) ^ (k + 1 + 2 * j) = -((-1 : ℝ) ^ k) by
        rw [pow_add, pow_add, pow_mul]; norm_num]
      intro heq; exact pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0) (by linarith)
    · rw [show s = 0 by simp [s, hc], add_zero, show (-1 : ℝ) ^ (k + 2 * j) = (-1 : ℝ) ^ k by
        rw [pow_add, pow_mul]; norm_num]
      exact Ne.symm hc
  calc ENNReal.ofReal ((1 / 3 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
      ≤ ENNReal.ofReal ((2 / 3 : ℝ) * (2 : ℝ) ^ (-((k + s : ℕ) : ℤ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((k + s : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by dsimp [s]; split_ifs <;> omega)
        rw [two_zpow_neg_succ] at hle; linarith
    _ = _ := (volume_iUnion_open_dyadic_step2 (k + s)).symm
    _ ≤ _ := measure_mono hsub

private lemma miss_measure_of_open_dyadic_miss {k M s : ℕ} {g : ℝ → ℝ} (hs : s ≤ 1)
    (hmiss : ∀ x ∈ Set.Ioo ((2 : ℝ) ^ (-((k + s + 1 : ℕ) : ℤ)))
        ((2 : ℝ) ^ (-((k + s : ℕ) : ℤ))), dyadicTarget x ≠ g x) :
    ENNReal.ofReal ((1 / 3 : ℝ) * (2 : ℝ) ^ (-((k + (M + 1) : ℕ) : ℤ))) ≤
      volume {x ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))) | dyadicTarget x ≠ g x} := by
  calc ENNReal.ofReal ((1 / 3 : ℝ) * (2 : ℝ) ^ (-((k + (M + 1) : ℕ) : ℤ)))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((k + s : ℕ) + 1 : ℤ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((k + s : ℕ) + 1 : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 := two_zpow_neg_succ (k + 1)
        have h3 : (2 : ℝ) ^ (-((k + (M + 1) : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((k + 1 : ℕ) : ℤ))]
    _ = volume (Set.Ioo ((2 : ℝ) ^ (-((k + s + 1 : ℕ) : ℤ)))
          ((2 : ℝ) ^ (-((k + s : ℕ) : ℤ)))) := by
        rw [show (-((k + s + 1 : ℕ) : ℤ)) = -((k + s : ℕ) + 1 : ℤ) by omega, volume_open_dyadic]
    _ ≤ volume {x ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))) | dyadicTarget x ≠ g x} :=
        measure_mono fun x hx ↦ ⟨⟨lt_trans (zpow_pos (by norm_num) _) hx.1,
          le_of_lt (lt_of_lt_of_le hx.2 (zpow_le_zpow_right₀ (by norm_num) (by omega)))⟩,
          hmiss x hx⟩

/-- Step B: Exact inductive miss-measure bound. Any function `g` that is constant on open
subintervals of $(0, 2^{-k}) \setminus T$ with $|T| \le M$ disagrees with `dyadicTarget` on a
subset of $(0, 2^{-k}]$ of Lebesgue measure at least $\frac{1}{3} \cdot 2^{-(k + M)}$. -/
theorem miss_measure_ge_of_const_on_open_intervals_off (M : ℕ) :
    ∀ (k : ℕ) (g : ℝ → ℝ) (T : Finset ℝ),
      T.card ≤ M →
      (∀ t ∈ T, t ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ)))) →
      (∀ a b : ℝ, a < b →
        Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))) \ (T : Set ℝ) →
        ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, g x = g y) →
      ENNReal.ofReal ((1 / 3 : ℝ) * (2 : ℝ) ^ (-((k + M : ℕ) : ℤ))) ≤
        volume {x ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))) | dyadicTarget x ≠ g x} := by
  classical
  induction M with
  | zero =>
    intro k g T hTcard _ hconst
    have hTe : T = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hTcard); subst hTe
    simpa using miss_measure_ge_zero k g fun x hx y hy ↦
      hconst 0 ((2 : ℝ) ^ (-(k : ℤ))) (zpow_pos (by norm_num) _) (by simp) x hx y hy
  | succ M ih =>
    intro k g T hTcard hTmem hconst
    have hpow_step : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(k : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    by_cases hge : ∃ t ∈ T, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ t
    · rcases hge with ⟨t₀, ht₀, _⟩
      let T' : Finset ℝ := T.filter (fun s ↦ s < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
      have hss : T' ⊂ T := Finset.ssubset_iff_subset_ne.2
        ⟨Finset.filter_subset _ _, fun heq ↦ by linarith [(Finset.mem_filter.1 (heq ▸ ht₀)).2]⟩
      rw [show (k + (M + 1) : ℕ) = (k + 1) + M by omega]
      exact (ih (k + 1) g T' (by have := Finset.card_lt_card hss; omega)
        (fun t ht ↦ ⟨(hTmem t (Finset.mem_filter.1 ht).1).1, (Finset.mem_filter.1 ht).2⟩)
        (fun a b hab hsub ↦ hconst a b hab fun z hz ↦
          ⟨⟨(hsub hz).1.1, lt_trans (hsub hz).1.2 hpow_step⟩, fun hzT ↦ (hsub hz).2
            (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hzT, (hsub hz).1.2⟩))⟩)).trans
        (measure_mono fun _ hx ↦ ⟨⟨hx.1.1, le_trans hx.1.2 (le_of_lt hpow_step)⟩, hx.2⟩)
    · push Not at hge
      by_cases hTe : T = ∅
      · subst hTe
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (miss_measure_ge_zero k g fun x hx y hy ↦
          hconst 0 ((2 : ℝ) ^ (-(k : ℤ))) (zpow_pos (by norm_num) _) (by simp) x hx y hy)
        linarith [zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
          (by omega : -((k + (M + 1) : ℕ) : ℤ) ≤ -(k : ℤ))]
      · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.2 hTe
        let tmax : ℝ := T.max' hTne
        have htmax_mem : tmax ∈ T := Finset.max'_mem T hTne
        have htmax_pos : 0 < tmax := (hTmem tmax htmax_mem).1
        have htmax_lt : tmax < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := hge tmax htmax_mem
        have htmax_lt_k : tmax < (2 : ℝ) ^ (-(k : ℤ)) := lt_trans htmax_lt hpow_step
        let x₁ : ℝ := (tmax + (2 : ℝ) ^ (-(k : ℤ))) / 2
        have hg_right : ∀ x ∈ Set.Ioo tmax ((2 : ℝ) ^ (-(k : ℤ))), g x = g x₁ := fun x hx ↦
          hconst tmax _ htmax_lt_k (fun z hz ↦ ⟨⟨lt_trans htmax_pos hz.1, hz.2⟩,
            fun hzT ↦ by linarith [Finset.le_max' T z (Finset.mem_coe.1 hzT), hz.1]⟩)
            x hx x₁ ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
        by_cases hc : g x₁ = ((-1 : ℝ) ^ k + 1) / 2
        · by_cases hle2 : tmax ≤ (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ))
          · refine miss_measure_of_open_dyadic_miss (s := 1) le_rfl fun x hx ↦ ?_
            rw [hg_right x ⟨lt_of_le_of_lt hle2 hx.1, lt_trans hx.2 hpow_step⟩, hc]
            exact dyadicTarget_ne_succ_val
              ⟨by rw [show (-(↑(k + 1) + 1 : ℤ)) = -((k + 1 + 1 : ℕ) : ℤ) by omega]; exact hx.1,
                le_of_lt (by rw [show (-(↑(k + 1) : ℤ)) = -((k + 1 : ℕ) : ℤ) by omega]; exact hx.2)⟩
          · push Not at hle2; let T' : Finset ℝ := T.erase tmax
            have hT'card : T'.card ≤ M := by
              change (T.erase tmax).card ≤ M; rw [Finset.card_erase_of_mem htmax_mem]; omega
            have hT'lt : ∀ t ∈ T', t < tmax := fun t ht ↦ lt_of_le_of_ne
              (Finset.le_max' T t (Finset.mem_erase.1 ht).2) (Finset.mem_erase.1 ht).1
            have hT'mem : ∀ t ∈ T', t ∈ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) :=
              fun t ht ↦ ⟨(hTmem t (Finset.mem_of_mem_erase ht)).1, lt_trans (hT'lt t ht) htmax_lt⟩
            let tprev : ℝ := if hT'ne : T'.Nonempty then T'.max' hT'ne else 0
            have htprev_nn : 0 ≤ tprev := by
              dsimp [tprev]; split_ifs with hT'ne
              · exact le_of_lt (hT'mem _ (Finset.max'_mem T' hT'ne)).1
              · exact le_rfl
            have htprev_lt : tprev < tmax := by
              dsimp [tprev]; split_ifs with hT'ne
              · exact hT'lt _ (Finset.max'_mem T' hT'ne)
              · exact htmax_pos
            let x₂ : ℝ := (tprev + tmax) / 2
            let g' : ℝ → ℝ := fun x ↦ if x < tmax then g x else g x₂
            have hconst' : ∀ a b : ℝ, a < b →
                Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) \ (T' : Set ℝ) →
                ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, g' x = g' y := fun a b hab hsub x hx y hy ↦ by
              by_cases hb : b ≤ tmax
              · simp only [g', lt_of_lt_of_le hx.2 hb, lt_of_lt_of_le hy.2 hb, ↓reduceIte]
                exact hconst a b hab (fun z hz ↦
                  ⟨⟨(hsub hz).1.1, lt_trans (hsub hz).1.2 hpow_step⟩, fun hzT ↦ (hsub hz).2
                    (Finset.mem_coe.2 (Finset.mem_erase.2
                      ⟨ne_of_lt (lt_of_lt_of_le hz.2 hb), Finset.mem_coe.1 hzT⟩))⟩) x hx y hy
              · push Not at hb
                have ha_ge : tprev ≤ a := by
                  by_contra hlt_a; push Not at hlt_a
                  have htp := hsub ⟨hlt_a, lt_trans htprev_lt hb⟩
                  dsimp [tprev] at htp; split_ifs at htp with hT'ne
                  · exact htp.2 (Finset.mem_coe.2 (Finset.max'_mem T' hT'ne))
                  · linarith [htp.1.1]
                have hval : ∀ z ∈ Set.Ioo a b, g' z = g x₂ := fun z hz ↦ by
                  dsimp [g']; split_ifs with hzlt
                  · exact hconst tprev tmax htprev_lt (fun w hw ↦
                      ⟨⟨lt_of_le_of_lt htprev_nn hw.1, lt_trans hw.2 htmax_lt_k⟩, fun hwT ↦ by
                        have hwT' : w ∈ T' :=
                          Finset.mem_erase.2 ⟨ne_of_lt hw.2, Finset.mem_coe.1 hwT⟩
                        have hle : w ≤ tprev := by
                          have hT'ne : T'.Nonempty := ⟨w, hwT'⟩
                          simp only [tprev, hT'ne, ↓reduceDIte]; exact Finset.le_max' T' w hwT'
                        linarith [hw.1]⟩)
                      z ⟨lt_of_le_of_lt ha_ge hz.1, hzlt⟩
                      x₂ ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
                  · rfl
                rw [hval x hx, hval y hy]
            have hmiss_sub :
                {x ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) | dyadicTarget x ≠ g' x} ⊆
                  {x ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-(k : ℤ))) | dyadicTarget x ≠ g x} ∪
                    ({tmax, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} : Set ℝ) := fun x hx ↦ by
              rcases lt_trichotomy x tmax with hlt | heq | hgt
              · exact Or.inl ⟨⟨hx.1.1, le_trans hx.1.2 (le_of_lt hpow_step)⟩,
                  by simpa [g', hlt] using hx.2⟩
              · exact Or.inr (Or.inl heq)
              · by_cases hxend : x = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
                · exact Or.inr (Or.inr hxend)
                · left; refine ⟨⟨hx.1.1, le_trans hx.1.2 (le_of_lt hpow_step)⟩, ?_⟩
                  rw [hg_right x ⟨hgt, lt_of_le_of_lt hx.1.2 hpow_step⟩, hc]
                  exact dyadicTarget_ne_succ_val
                    ⟨by rw [show (-(↑(k + 1) + 1 : ℤ)) = -((k + 2 : ℕ) : ℤ) by omega]
                        exact lt_trans hle2 hgt,
                      by rw [show (-(↑(k + 1) : ℤ)) = -((k + 1 : ℕ) : ℤ) by omega]; exact hx.1.2⟩
            have hfin0 : volume ({tmax, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} : Set ℝ) = 0 :=
              Set.Finite.measure_zero (Set.toFinite _) volume
            rw [show (k + (M + 1) : ℕ) = (k + 1) + M by omega]
            calc _ ≤ volume {x ∈ Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) |
                    dyadicTarget x ≠ g' x} := ih (k + 1) g' T' hT'card hT'mem hconst'
              _ ≤ volume (_ ∪ ({tmax, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} : Set ℝ)) :=
                  measure_mono hmiss_sub
              _ ≤ _ + volume ({tmax, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))} : Set ℝ) :=
                  measure_union_le _ _
              _ = _ := by rw [hfin0, add_zero]
        · refine miss_measure_of_open_dyadic_miss (s := 0) (Nat.zero_le 1) fun x hx ↦ ?_
          rw [dyadicTarget_apply_of_mem ⟨by
                rw [show (-(↑k + 1 : ℤ)) = -((k + 0 + 1 : ℕ) : ℤ) by omega]; exact hx.1,
              le_of_lt (by simpa using hx.2)⟩,
            hg_right x ⟨lt_trans htmax_lt (by simpa using hx.1), by simpa using hx.2⟩]
          exact Ne.symm hc

/-! ### Sharp accuracy limitation and Theorem III.1 -/

/-- Exact sharp accuracy limitation for general classifiers with at most $N > 0$ discontinuities:
any finite ensemble of size $K > 0$ with consistency $> 3 / 4$ on $(0, 1]$ achieves accuracy
measure at most $1 - \frac{2}{3} \cdot 2^{-2N}$. -/
theorem general_ensemble_accuracy_le_sharp {K N : ℕ}
    (F : Fin K → ℝ → ℝ) (hN : 0 < N) (hK : 0 < K)
    (hF : ∀ i : Fin K, HasAtMostNDiscontinuities N (F i))
    (hcons : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < genEnsembleConsistency F x) :
    volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = genEnsemblePredictor F x} ≤
      ENNReal.ofReal (1 - (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 * (N : ℤ)))) := by
  obtain ⟨g', E, T, hg'_meas, hg'_eq, hTcard, hTmem, hTconst⟩ :=
    exists_measurable_approx_atMost_two_mul_sub_one_discontinuities F hN hK hF hcons
  have hmiss := miss_measure_ge_of_const_on_open_intervals_off (2 * N - 1) 0 g' T hTcard
    (by simpa using hTmem) fun a b hab hsub x hx y hy ↦ hTconst a b hab
      (fun z hz ↦ ⟨Ioo_subset_Ioc_self (by simpa using (hsub hz).1), (hsub hz).2⟩) x hx y hy
  rw [show (1 / 3 : ℝ) * (2 : ℝ) ^ (-((0 + (2 * N - 1) : ℕ) : ℤ)) =
      (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 * (N : ℤ))) by
    rw [show (-((0 + (2 * N - 1) : ℕ) : ℤ)) = 1 + (-(2 * (N : ℤ))) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num; ring] at hmiss
  let Mset : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x ≠ g' x}
  let Aset : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = g' x}
  have hmiss' : ENNReal.ofReal ((2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 * (N : ℤ)))) ≤ volume Mset := by
    simpa [Mset] using hmiss
  have hMsub : Mset ⊆ Set.Ioc (0 : ℝ) 1 := fun _ hx ↦ hx.1
  have hMfin : volume Mset ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt (measure_mono hMsub) <| by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hvol_A : volume Aset ≤ ENNReal.ofReal (1 - (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 * (N : ℤ)))) := by
    rw [show Aset = Set.Ioc (0 : ℝ) 1 \ Mset by
          ext x; simp only [Aset, Mset, mem_ofPred_eq, mem_sdiff]; tauto,
      measure_sdiff hMsub (measurableSet_Ioc.inter
        (measurableSet_eq_fun measurable_dyadicTarget hg'_meas).compl).nullMeasurableSet hMfin,
      Real.volume_Ioc, sub_zero]
    exact (tsub_le_tsub_left hmiss' _).trans_eq (ENNReal.ofReal_sub 1 (by positivity)).symm
  calc volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = genEnsemblePredictor F x}
      ≤ volume (Aset ∪ (E : Set ℝ)) := measure_mono fun x hx ↦
        if hxE : x ∈ (E : Set ℝ) then Or.inr hxE
        else Or.inl ⟨hx.1, hx.2.trans (hg'_eq x hx.1 hxE).symm⟩
    _ ≤ volume Aset + volume (E : Set ℝ) := measure_union_le _ _
    _ = volume Aset := by rw [Set.Finite.measure_zero (Finset.finite_toSet E) volume, add_zero]
    _ ≤ _ := hvol_A

/-- Exact sharp accuracy limitation for `IntervalClassifier N`:
$\mu(\{x \in (0, 1] : f(x) = g_{\mathcal{F}}(x)\}) \le 1 - \frac{2}{3} \cdot 2^{-2N}$. -/
theorem ensemble_accuracy_le_sharp {K N : ℕ}
    (F : Fin K → IntervalClassifier N) (hN : 0 < N) (hK : 0 < K)
    (hcons : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < ensembleConsistency F x) :
    volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} ≤
      ENNReal.ofReal (1 - (2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 * (N : ℤ)))) :=
  general_ensemble_accuracy_le_sharp (fun i ↦ (F i).eval) hN hK
    (fun i ↦ (F i).hasAtMostNDiscontinuities) hcons

/-- Explicit $1 - 2^{-4N}$ bound for Theorem III.1 for all $N > 0$ and $K > 0$. -/
theorem ensemble_accuracy_le_one_sub_two_zpow {K N : ℕ}
    (F : Fin K → IntervalClassifier N) (hN : 0 < N) (hK : 0 < K)
    (hcons : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < ensembleConsistency F x) :
    volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} ≤
      ENNReal.ofReal (1 - (2 : ℝ) ^ (-(4 * (N : ℤ)))) := by
  refine le_trans (ensemble_accuracy_le_sharp F hN hK hcons) (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (2 : ℝ) ^ (-(4 * (N : ℤ))) = (2 : ℝ) ^ (-(2 * (N : ℤ))) * (2 : ℝ) ^ (-(2 * (N : ℤ))) :=
    by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
  have h2 : (2 : ℝ) ^ (-(2 * (N : ℤ))) ≤ (1 / 4 : ℝ) :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(2 * (N : ℤ)) ≤ -2)).trans (by norm_num)
  nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(2 * (N : ℤ)))]

/-- Explicit $1 - 3 \cdot 2^{-3N}$ bound: holds for all $N \ge 3$ and $K > 0$. -/
theorem ensemble_accuracy_le_one_sub_three_mul_two_zpow_three {K N : ℕ}
    (F : Fin K → IntervalClassifier N) (hN : 3 ≤ N) (hK : 0 < K)
    (hcons : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < ensembleConsistency F x) :
    volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} ≤
      ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-(3 * (N : ℤ)))) := by
  refine le_trans (ensemble_accuracy_le_sharp F (by omega) hK hcons) (ENNReal.ofReal_le_ofReal ?_)
  have h1 : (2 : ℝ) ^ (-(3 * (N : ℤ))) = (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ (-(2 * (N : ℤ))) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
  have h2 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (1 / 8 : ℝ) :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(N : ℤ) ≤ -3)).trans (by norm_num)
  nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-(2 * (N : ℤ)))]

/-- Theorem III.1 for `IntervalClassifier N`: for any $N > 0$, there exists $\delta > 0$ such
that any high-consistency finite ensemble has accuracy measure at most $1 - \delta$. -/
theorem ensemble_accuracy_le_one_sub_delta {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : ℕ}, 0 < K →
      ∀ F : Fin K → IntervalClassifier N,
        (∀ x ∈ Set.Ioc 0 1, (3 / 4 : ℝ) < ensembleConsistency F x) →
        volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} ≤
          ENNReal.ofReal (1 - δ) :=
  ⟨(2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 * (N : ℤ))), by positivity,
    fun hK F hcons ↦ ensemble_accuracy_le_sharp F hN hK hcons⟩

/-- Theorem III.1 for general binary classifiers with at most $N > 0$ discontinuities on $(0, 1]$.
-/
theorem general_ensemble_accuracy_le_one_sub_delta {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : ℕ}, 0 < K →
      ∀ F : Fin K → ℝ → ℝ,
        (∀ i : Fin K, HasAtMostNDiscontinuities N (F i)) →
        (∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < genEnsembleConsistency F x) →
        volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = genEnsemblePredictor F x} ≤
          ENNReal.ofReal (1 - δ) :=
  ⟨(2 / 3 : ℝ) * (2 : ℝ) ^ (-(2 * (N : ℤ))), by positivity,
    fun hK F hF hcons ↦ general_ensemble_accuracy_le_sharp F hN hK hF hcons⟩

/-- Corollary of Theorem III.1 specialized to families of alternating classifiers
`IntervalClassifier.alternating`. -/
theorem alternating_ensemble_accuracy_le_one_sub_delta {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {K : ℕ}, 0 < K →
      ∀ (α : Fin K → Fin (N + 2) → ℝ)
        (h0 : ∀ i : Fin K, α i 0 = 1)
        (hlast : ∀ i : Fin K, α i (Fin.last (N + 1)) = 0)
        (hanti : ∀ (i : Fin K) (j : Fin (N + 1)), α i j.succ ≤ α i j.castSucc),
        let F : Fin K → IntervalClassifier N := fun i ↦
          IntervalClassifier.alternating (α i) (h0 i) (hlast i) (hanti i)
        (∀ x ∈ Set.Ioc 0 1, (3 / 4 : ℝ) < ensembleConsistency F x) →
        volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} ≤
          ENNReal.ofReal (1 - δ) := by
  obtain ⟨δ, hδ, hthm⟩ := ensemble_accuracy_le_one_sub_delta hN
  exact ⟨δ, hδ, fun hK α h0 hlast hanti hcons ↦ hthm hK _ hcons⟩

/-! ### Non-vacuity, sharpness at $N = 1$, and compiling counterexamples -/

/-- Canonical alternating 1D interval classifier of size $N$ with dyadic endpoints
$\alpha_k = 2^{-k}$ ($0 \le k \le N$) and $\alpha_{N+1} = 0$. -/
noncomputable def IntervalClassifier.dyadicAlternating (N : ℕ) : IntervalClassifier N :=
  IntervalClassifier.alternating
    (fun k : Fin (N + 2) ↦ if k = Fin.last (N + 1) then 0 else (2 : ℝ) ^ (-(k : ℤ)))
    (by simp [show (0 : Fin (N + 2)) ≠ Fin.last (N + 1) from
      fun h ↦ absurd (congrArg Fin.val h) (by simp)])
    (by simp) (fun j ↦ by
      have hcast : j.castSucc ≠ Fin.last (N + 1) := Fin.castSucc_ne_last j
      by_cases hsucc : j.succ = Fin.last (N + 1)
      · simp only [hsucc, hcast, ↓reduceIte]; positivity
      · simp only [hsucc, hcast, ↓reduceIte]
        exact zpow_le_zpow_right₀ (by norm_num) (by change -((j : ℤ) + 1) ≤ -(j : ℤ); omega))

/-- Intended-domain non-vacuity for Theorem III.1: for every $N$ and $K > 0$, the constant
ensemble of `IntervalClassifier.dyadicAlternating N` achieves consistency $1 > 3 / 4$. -/
theorem exists_alternating_ensemble_with_consistency_gt_three_quarters
    (N K : ℕ) (hK : 0 < K) :
    ∃ F : Fin K → IntervalClassifier N,
      (∀ i : Fin K, F i = IntervalClassifier.dyadicAlternating N) ∧
      ∀ x ∈ Set.Ioc 0 1, (3 / 4 : ℝ) < ensembleConsistency F x := by
  let F : Fin K → IntervalClassifier N := fun _ ↦ IntervalClassifier.dyadicAlternating N
  refine ⟨F, fun _ ↦ rfl, fun x hx ↦ ?_⟩
  have hsum := voteCount_zero_add_voteCount_one F hx
  have hmax : (max (voteCount F 0 x) (voteCount F 1 x) : ℝ) = (K : ℝ) := by
    exact_mod_cast (show max (voteCount F 0 x) (voteCount F 1 x) = K by
      rcases (IntervalClassifier.dyadicAlternating N).eval_eq_zero_or_one hx with h0 | h1
      · rw [show voteCount F 0 x = K by simp [voteCount, genVoteCount, F, h0]]; omega
      · rw [show voteCount F 1 x = K by simp [voteCount, genVoteCount, F, h1]]; omega)
  simp only [ensembleConsistency, genEnsembleConsistency, genVoteCount_eval]
  rw [hmax, div_self (ne_of_gt (Nat.cast_pos.2 hK))]; norm_num

/-- Sharpness at $N = 1$: the singleton ensemble `fun _ ↦ IntervalClassifier.dyadicAlternating 1`
has consistency $> 3 / 4$ on $(0, 1]$ and exact accuracy measure $5 / 6$, matching the sharp bound
$1 - \frac{2}{3} \cdot 2^{-2} = 5 / 6$. -/
theorem dyadicAlternating_one_accuracy_eq :
    let F : Fin 1 → IntervalClassifier 1 := fun _ ↦ IntervalClassifier.dyadicAlternating 1
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < ensembleConsistency F x) ∧
    volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} =
      ENNReal.ofReal (5 / 6 : ℝ) := by
  let C : IntervalClassifier 1 := IntervalClassifier.dyadicAlternating 1
  let F : Fin 1 → IntervalClassifier 1 := fun _ ↦ C
  have hcons : ∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < ensembleConsistency F x := by
    obtain ⟨F', hF', hc⟩ :=
      exists_alternating_ensemble_with_consistency_gt_three_quarters 1 1 Nat.one_pos
    exact (funext hF' : F' = F) ▸ hc
  have hpred : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ensemblePredictor F x = C.eval x := fun x hx ↦ by
    unfold ensemblePredictor genEnsemblePredictor; simp only [F, Nat.cast_one, div_one, one_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rcases C.eval_eq_zero_or_one hx with h0 | h1
    · rw [h0]; exact majorityThreshold_of_lt (by norm_num)
    · rw [h1]; exact majorityThreshold_of_ge (by norm_num)
  have hch0 : C.chamber 0 = dyadicInterval 0 := by
    ext x; simp [C, IntervalClassifier.chamber, IntervalClassifier.dyadicAlternating,
      IntervalClassifier.alternating, dyadicInterval]
  have hch1 : C.chamber 1 = Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-1 : ℤ)) := by
    ext x; simp [C, IntervalClassifier.chamber, IntervalClassifier.dyadicAlternating,
      IntervalClassifier.alternating, show (Fin.succ (1 : Fin 2) : Fin 3) = Fin.last 2 from rfl]
  have hmem1 : ∀ {n : ℕ} {x : ℝ}, 1 ≤ n → x ∈ dyadicInterval n → x ∈ C.chamber 1 :=
    fun hn hxn ↦ hch1.symm ▸ ⟨lt_trans (zpow_pos (by norm_num) _) hxn.1,
      le_trans hxn.2 (zpow_le_zpow_right₀ (by norm_num) (by omega))⟩
  have hval0 : C.val 0 = 1 := by
    simp [C, IntervalClassifier.dyadicAlternating, IntervalClassifier.alternating]
  have hval1 : C.val 1 = 0 := by
    simp [C, IntervalClassifier.dyadicAlternating, IntervalClassifier.alternating]
  have hmiss_eq : {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x ≠ ensemblePredictor F x} =
      ⋃ j : ℕ, dyadicInterval (2 + 2 * j) := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨hx, hne⟩ ↦ ?_, fun ⟨j, hxj⟩ ↦ ?_⟩
    · rw [← iUnion_dyadicInterval] at hx; rcases mem_iUnion.1 hx with ⟨n, hxn⟩
      rw [hpred x (dyadicInterval_subset_Ioc n hxn)] at hne
      cases n with
      | zero => exact (hne ((dyadicTarget_even (m := 0) hxn).trans
          (by rw [C.eval_of_mem_chamber (hch0.symm ▸ hxn), hval0]))).elim
      | succ n =>
        rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m - 1, by rwa [show 2 + 2 * (m - 1) = n + 1 by omega]⟩
        · exact (hne ((dyadicTarget_odd (m := m) (hm ▸ hxn)).trans
            (by rw [C.eval_of_mem_chamber (hmem1 (by omega) hxn), hval1]))).elim
    · refine ⟨dyadicInterval_subset_Ioc _ hxj, ?_⟩
      rw [hpred x (dyadicInterval_subset_Ioc _ hxj), C.eval_of_mem_chamber (hmem1 (by omega) hxj),
        dyadicTarget_even (m := j + 1) ((show 2 + 2 * j = 2 * (j + 1) by omega) ▸ hxj), hval1]
      norm_num
  have hmiss_vol : volume (⋃ j : ℕ, dyadicInterval (2 + 2 * j)) = ENNReal.ofReal (1 / 6 : ℝ) := by
    rw [volume_iUnion_dyadicInterval_step2 2]; congr 1; norm_num
  refine ⟨hcons, ?_⟩
  rw [show {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} =
        Set.Ioc (0 : ℝ) 1 \ (⋃ j : ℕ, dyadicInterval (2 + 2 * j)) by
        rw [← hmiss_eq]; ext x; simp only [mem_ofPred_eq, mem_sdiff]; tauto,
    measure_sdiff (iUnion_subset fun _ ↦ dyadicInterval_subset_Ioc _)
      (MeasurableSet.iUnion fun _ ↦ measurableSet_dyadicInterval _).nullMeasurableSet
      (by simp [hmiss_vol]), Real.volume_Ioc, sub_zero, hmiss_vol,
    ← ENNReal.ofReal_sub 1 (by norm_num)]
  congr 1; norm_num

/-- Compiling counterexample showing that for $N = 1$, the constant $3$ in both
$1 - 3 \cdot 2^{-3N}$ and $1 - 3 \cdot 2^{-2N}$ fails under `majorityThreshold`:
`fun _ ↦ IntervalClassifier.dyadicAlternating 1` achieves exact accuracy $5 / 6 > 5 / 8, 1 / 4$.
-/
theorem counterexample_proof_and_remark_constant :
    ∃ (F : Fin 1 → IntervalClassifier 1),
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < ensembleConsistency F x) ∧
      ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-(3 * (1 : ℤ)))) <
        volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} ∧
      ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-(2 * (1 : ℤ)))) <
        volume {x ∈ Set.Ioc (0 : ℝ) 1 | dyadicTarget x = ensemblePredictor F x} := by
  obtain ⟨hcons, hvol⟩ := dyadicAlternating_one_accuracy_eq
  refine ⟨fun _ ↦ IntervalClassifier.dyadicAlternating 1, hcons, ?_, ?_⟩ <;>
    (rw [hvol]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))

/-- Disproof helper for the literal threshold display: the sum
$I_{\{y \ge 1/2\}}(y) + I_{\{y < 1/2\}}(y)$ identically equals `1` for every `y : ℝ`. -/
lemma literalThreshold_eq_one (y : ℝ) :
    charIndicator (Set.Ici (1 / 2 : ℝ)) y + charIndicator (Set.Iio (1 / 2 : ℝ)) y = 1 := by
  by_cases hy : (1 / 2 : ℝ) ≤ y
  · rw [charIndicator_of_mem hy, charIndicator_of_notMem (not_lt.2 hy), add_zero]
  · rw [charIndicator_of_notMem hy, charIndicator_of_mem (lt_of_not_ge hy), zero_add]

/-- Compiling counterexample showing that under the literal threshold display
$\sigma_{\mathrm{lit}}(y) = I_{\{y \ge 1/2\}}(y) + I_{\{y < 1/2\}}(y) \equiv 1$, the non-degenerate
alternating classifier family `IntervalClassifier.dyadicAlternating 1` ($N = 1, K = 1$, strictly
decreasing endpoints $1 > 1/2 > 0$) has consistency $1 > 3 / 4$ and agreement measure
$2 / 3 > 1 - 3 \cdot 2^{-3} = 5 / 8$. -/
theorem counterexample_literalThreshold_accuracy :
    ∃ (F : Fin 1 → IntervalClassifier 1),
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < ensembleConsistency F x) ∧
      ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-(3 * (1 : ℤ)))) <
        volume {x ∈ Set.Ioc (0 : ℝ) 1 |
          dyadicTarget x =
            charIndicator (Set.Ici (1 / 2 : ℝ))
              ((1 / (1 : ℝ)) * ∑ i : Fin 1, (F i).eval x) +
            charIndicator (Set.Iio (1 / 2 : ℝ))
              ((1 / (1 : ℝ)) * ∑ i : Fin 1, (F i).eval x)} := by
  let F : Fin 1 → IntervalClassifier 1 := fun _ ↦ IntervalClassifier.dyadicAlternating 1
  refine ⟨F, fun x hx ↦ ?_, ?_⟩
  · have hsum := voteCount_zero_add_voteCount_one F hx
    have hmax : max (voteCount F 0 x : ℝ) (voteCount F 1 x : ℝ) = 1 := by
      exact_mod_cast (by omega : max (voteCount F 0 x) (voteCount F 1 x) = 1)
    simp only [ensembleConsistency, genEnsembleConsistency, genVoteCount_eval]; rw [hmax]; norm_num
  · calc ENNReal.ofReal (1 - 3 * (2 : ℝ) ^ (-(3 * (1 : ℤ))))
        = ENNReal.ofReal (5 / 8 : ℝ) := by congr 1; norm_num
      _ < ENNReal.ofReal ((2 / 3 : ℝ) * (2 : ℝ) ^ (-(0 : ℤ))) :=
          (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
      _ = volume (⋃ j : ℕ, dyadicInterval (0 + 2 * j)) :=
          (volume_iUnion_dyadicInterval_step2 0).symm
      _ ≤ _ := measure_mono fun x hx ↦ by
          rcases mem_iUnion.1 hx with ⟨j, hxj⟩
          rw [mem_ofPred_eq, literalThreshold_eq_one]
          exact ⟨dyadicInterval_subset_Ioc _ hxj, dyadicTarget_even (m := j) (by simpa using hxj)⟩

/-- Compiling counterexample refuting the literal floor-threshold disjunction on proof line 305
($U_i > \frac{3}{4}\lfloor K / 4 \rfloor$ or $U_i \le \frac{1}{4}\lfloor K / 4 \rfloor$): for
$K = 8$ and $N = 1$, taking one copy of `IntervalClassifier.dyadicAlternating 1` together with
seven flipped copies (all having strictly decreasing breakpoints $1 > 1/2 > 0$) yields consistency
$7 / 8 > 3 / 4$ everywhere on $(0, 1]$ and ensemble discontinuity at $1 / 2$, yet on the interval
$(1 / 2, 1]$ the vote count $U_0 = 1$ violates both
$1 > \frac{3}{4}\lfloor 8 / 4 \rfloor = \frac{3}{2}$ and
$1 \le \frac{1}{4}\lfloor 8 / 4 \rfloor = \frac{1}{2}$. -/
theorem counterexample_proof_floor_threshold :
    ∃ (F : Fin 8 → IntervalClassifier 1),
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, (3 / 4 : ℝ) < ensembleConsistency F x) ∧
      (∀ x ∈ Set.Ioc (1 / 2 : ℝ) 1,
        ensemblePredictor F x = 0 ∧
        ¬ ((3 / 4 : ℝ) * (Int.floor ((8 : ℝ) / 4) : ℝ) < (voteCount F 1 x : ℝ)) ∧
        ¬ ((voteCount F 1 x : ℝ) ≤ (1 / 4 : ℝ) * (Int.floor ((8 : ℝ) / 4) : ℝ))) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), ensemblePredictor F x = 1) := by
  let C₁ : IntervalClassifier 1 := IntervalClassifier.dyadicAlternating 1
  let C₀ : IntervalClassifier 1 :=
    { α := C₁.α
      α_zero := C₁.α_zero
      α_last := C₁.α_last
      α_antitone := C₁.α_antitone
      val := fun j ↦ if j = 0 then 0 else 1
      val_binary := fun j ↦ by by_cases h : j = 0 <;> simp [h] }
  let F : Fin 8 → IntervalClassifier 1 := fun i ↦ if i = 0 then C₁ else C₀
  have hch0 : C₁.chamber 0 = Set.Ioc (1 / 2 : ℝ) 1 := by
    ext x
    simp only [C₁, IntervalClassifier.chamber, IntervalClassifier.dyadicAlternating,
      IntervalClassifier.alternating, Set.mem_Ioc]
    have h0 : (0 : Fin 3) ≠ Fin.last 2 := by decide
    have h1 : (1 : Fin 3) ≠ Fin.last 2 := by decide
    norm_num [h0, h1]
  have hch1 : C₁.chamber 1 = Set.Ioc (0 : ℝ) (1 / 2) := by
    ext x
    simp [C₁, IntervalClassifier.chamber, IntervalClassifier.dyadicAlternating,
      IntervalClassifier.alternating, show (Fin.succ (1 : Fin 2) : Fin 3) = Fin.last 2 from rfl]
  have hC₁_hi : ∀ x ∈ Set.Ioc (1 / 2 : ℝ) 1, C₁.eval x = 1 := fun x hx ↦ by
    rw [C₁.eval_of_mem_chamber (hch0.symm ▸ hx)]
    simp [C₁, IntervalClassifier.dyadicAlternating, IntervalClassifier.alternating]
  have hC₁_lo : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), C₁.eval x = 0 := fun x hx ↦ by
    rw [C₁.eval_of_mem_chamber (hch1.symm ▸ hx)]
    simp [C₁, IntervalClassifier.dyadicAlternating, IntervalClassifier.alternating]
  have hC₀_hi : ∀ x ∈ Set.Ioc (1 / 2 : ℝ) 1, C₀.eval x = 0 := fun x hx ↦ by
    have hx' : x ∈ C₀.chamber 0 := hch0.symm ▸ hx
    rw [C₀.eval_of_mem_chamber hx']; simp [C₀]
  have hC₀_lo : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), C₀.eval x = 1 := fun x hx ↦ by
    have hx' : x ∈ C₀.chamber 1 := hch1.symm ▸ hx
    rw [C₀.eval_of_mem_chamber hx']; simp [C₀]
  have hv1_hi : ∀ x ∈ Set.Ioc (1 / 2 : ℝ) 1, voteCount F 1 x = 1 := fun x hx ↦ by
    have hfilt : (Finset.univ.filter fun i : Fin 8 ↦ (F i).eval x = 1) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, F]
      by_cases hi : i = 0
      · simp [hi, hC₁_hi x hx]
      · simp [hi, hC₀_hi x hx]
    simpa [voteCount, genVoteCount] using congrArg Finset.card hfilt
  have hv1_lo : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / 2), voteCount F 1 x = 7 := fun x hx ↦ by
    have hfilt : (Finset.univ.filter fun i : Fin 8 ↦ (F i).eval x = 1) =
        Finset.univ.erase (0 : Fin 8) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true, F]
      by_cases hi : i = 0
      · simp [hi, hC₁_lo x hx]
      · simp [hi, hC₀_lo x hx]
    simpa [voteCount, genVoteCount] using congrArg Finset.card hfilt
  have hfloor : Int.floor ((8 : ℝ) / 4) = 2 := by
    rw [show (8 : ℝ) / 4 = ((2 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
  refine ⟨F, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsum := voteCount_zero_add_voteCount_one F hx
    by_cases hle : x ≤ 1 / 2
    · have h1 := hv1_lo x ⟨hx.1, hle⟩
      have h0 : voteCount F 0 x = 1 := by omega
      simp only [ensembleConsistency, genEnsembleConsistency, genVoteCount_eval, h0, h1]
      norm_num
    · have h1 := hv1_hi x ⟨lt_of_not_ge hle, hx.2⟩
      have h0 : voteCount F 0 x = 7 := by omega
      simp only [ensembleConsistency, genEnsembleConsistency, genVoteCount_eval, h0, h1]
      norm_num
  · have h1 := hv1_hi x hx
    have hIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_trans (by norm_num) hx.1, hx.2⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold ensemblePredictor genEnsemblePredictor
      rw [gen_sum_eq_voteCount_one (fun i ↦ (F i).eval) (fun i ↦ (F i).eval_eq_zero_or_one hIoc),
        genVoteCount_eval, h1]
      exact majorityThreshold_of_lt (by norm_num)
    · rw [hfloor, h1]; norm_num
    · rw [hfloor, h1]; norm_num
  · have h1 := hv1_lo x hx
    have hIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, le_trans hx.2 (by norm_num)⟩
    unfold ensemblePredictor genEnsemblePredictor
    rw [gen_sum_eq_voteCount_one (fun i ↦ (F i).eval) (fun i ↦ (F i).eval_eq_zero_or_one hIoc),
      genVoteCount_eval, h1]
    exact majorityThreshold_of_ge (by norm_num)

/-! ### Dyadic target dataset as a linear logifold (Section III, line 258) -/

/-- The alternating dyadic target dataset $f : (0, 1] \to \{0, 1\}$ encoded with finite codomain
`Fin 2` on `exampleUnitDomain` ($\{x \in \mathbb{R}^1 : x_0 \in (0, 1]\}$). -/
noncomputable def dyadicTargetFin2 (x : exampleUnitDomain) : Fin 2 :=
  if dyadicTarget (x.1 0) = 1 then 1 else 0

lemma dyadicTargetFin2_coe_eq (x : exampleUnitDomain) :
    ((dyadicTargetFin2 x : ℕ) : ℝ) = dyadicTarget (x.1 0) := by
  have hx : x.1 0 ∈ Set.Ioc (0 : ℝ) 1 := (mem_exampleUnitDomain_iff x.1).1 x.2
  rw [← iUnion_dyadicInterval] at hx
  rcases mem_iUnion.1 hx with ⟨n, hxn⟩
  unfold dyadicTargetFin2
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : dyadicTarget (x.1 0) = 1 := dyadicTarget_even (by simpa [two_mul] using hxn)
    simp [h1]
  · have h0 : dyadicTarget (x.1 0) = 0 := dyadicTarget_odd hxn
    simp [h0]

lemma measurable_dyadicTargetFin2 : Measurable dyadicTargetFin2 := by
  have hcomp : Measurable (fun x : exampleUnitDomain ↦ dyadicTarget (x.1 0)) :=
    measurable_dyadicTarget.comp
      ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).measurable
  exact measurable_const.ite (hcomp (measurableSet_singleton 1)) measurable_const

/-- Instantiation of Section II-A (`linearLogifold_of_measurable_graph`) on the alternating dyadic
dataset $f : (0, 1] \to \{0, 1\}$ (Section III, line 258: "a simple example of a logifold"). -/
noncomputable def dyadicTargetLinearLogifold :
    LinearLogifold.{0, 0, 0} (functionGraph exampleUnitDomain dyadicTargetFin2)
      (graphMeasure exampleUnitDomain dyadicTargetFin2) :=
  linearLogifold_of_measurable_graph
    measurableSet_exampleUnitDomain
    (by rw [volume_exampleUnitDomain]; exact zero_lt_one)
    (by rw [volume_exampleUnitDomain]; exact ENNReal.one_lt_top)
    measurable_dyadicTargetFin2

end Papers.arxiv_2407_16177
