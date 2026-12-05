module

/- Source paper attribution (adapted work):
Sultan Aitzhan, David M. Ambrose, "Local well-posedness of the Benjamin-Ono equation with
spatially quasiperiodic data", arXiv:2412.12457 (2024-12-16), https://arxiv.org/abs/2412.12457.
Copyright © 2024 Sultan Aitzhan, David M. Ambrose. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2412_12457.Distributions

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Divergence of Quasiperiodic Fourier Series in Tempered Distributions

Formalizes Section 2 Proposition 2 (lines 212–357) of Aitzhan–Ambrose (`arXiv:2412.12457`):
for $N \ge 2$, $s \le (N - 1)/2$, and non-resonant $\alpha \in \mathbb{R}^N$, there exist a
norm-bounded sequence $\{f_n\} \subset H^s_{qp}$ and $\phi \in \mathcal{D}(\mathbb{R},
\mathbb{C})$ such that $\langle f_n, \mathcal{F}_x^{-1}\phi \rangle =
\langle \mathcal{F}_x f_n, \phi \rangle \to \infty$.

The hypothesis $N \ge 2$ is mathematically essential: for $N = 1$,
$2|\alpha_0| \le |\alpha_0 k_0| \le 4|\alpha_0|$ is finite and every periodic $H^s$ series defines
a tempered distribution. All results are proved under standard Lean axioms.

## Main declarations

* `stripBump`, `stripTestFunction`: bump $\phi \in \mathcal{D}(\mathbb{R}, \mathbb{C})$ equal to
  $1$ on $[2|\alpha_0|, 4|\alpha_0|]$ and $0$ outside $(|\alpha_0|, 5|\alpha_0|)$.
* `stripFinset`, `divergentWeight`, `divergentSeq`: Hermitian-symmetric trigonometric
  polynomials on $2|\alpha_0| \le |\alpha \cdot k| \le 4|\alpha_0|$ with weight
  $\langle k \rangle^{1 - N} (\log \langle k \rangle)^{-1}$.
* `bddAbove_norm_divergentSeq`, `tendsto_integral_divergentSeq`, `tendsto_tsum_divergentSeq`,
  `exists_divergent_qpSobolev_seq`: uniform norm bound and distributional divergence.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ContDiff Distributions FourierTransform Real SchwartzMap

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Smooth Compactly Supported Strip Test Function -/

/-- Real smooth bump function centered at $3|a|$ with inner radius $|a|$ and outer radius $2|a|$,
localizing frequencies to $[2|a|, 4|a|]$. -/
def stripBump {a : ℝ} (ha : a ≠ 0) : ContDiffBump (3 * |a|) where
  rIn := |a|
  rOut := 2 * |a|
  rIn_pos := abs_pos.mpr ha
  rIn_lt_rOut := by linarith [abs_pos.mpr ha]

/-- Smooth compactly supported test function $\phi \in \mathcal{D}(\mathbb{R}, \mathbb{C})$
equal to $1$ on $[2|a|, 4|a|]$ and vanishing outside $(|a|, 5|a|)$. -/
def stripTestFunction {a : ℝ} (ha : a ≠ 0) : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) where
  toFun := Complex.ofRealCLM ∘ (stripBump ha)
  contDiff' := (Complex.ofRealCLM.contDiff (n := ∞)).comp (stripBump ha).contDiff
  hasCompactSupport' := (stripBump ha).hasCompactSupport.comp_left Complex.ofRealCLM.map_zero
  tsupport_subset' := Set.subset_univ _

@[simp] lemma stripTestFunction_apply {a : ℝ} (ha : a ≠ 0) (ξ : ℝ) :
    stripTestFunction ha ξ = ((stripBump ha ξ : ℝ) : ℂ) := by rfl

lemma stripTestFunction_eq_one {a : ℝ} (ha : a ≠ 0) {ξ : ℝ}
    (hlo : 2 * |a| ≤ ξ) (hhi : ξ ≤ 4 * |a|) : stripTestFunction ha ξ = 1 := by
  rw [stripTestFunction_apply, (stripBump ha).one_of_mem_closedBall (Metric.mem_closedBall.mpr
    (by rw [Real.dist_eq, stripBump, abs_le]; exact ⟨by linarith, by linarith⟩)),
    Complex.ofReal_one]

lemma stripTestFunction_eq_zero_of_le {a : ℝ} (ha : a ≠ 0) {ξ : ℝ} (hξ : ξ ≤ |a|) :
    stripTestFunction ha ξ = 0 := by
  rw [stripTestFunction_apply, (stripBump ha).zero_of_le_dist (by
    rw [Real.dist_eq, stripBump]
    exact (show 2 * |a| ≤ -(ξ - 3 * |a|) by linarith).trans (neg_le_abs _)), Complex.ofReal_zero]

lemma stripTestFunction_eq_zero_of_ge {a : ℝ} (ha : a ≠ 0) {ξ : ℝ} (hξ : 5 * |a| ≤ ξ) :
    stripTestFunction ha ξ = 0 := by
  rw [stripTestFunction_apply, (stripBump ha).zero_of_le_dist (by
    rw [Real.dist_eq, stripBump]
    exact (show 2 * |a| ≤ ξ - 3 * |a| by linarith).trans (le_abs_self _)), Complex.ofReal_zero]

/-! ### Truncated Divergent Sequence in $H^s_{qp}$ -/

/-- Finite Hermitian-symmetric box of nonzero lattice vectors $k \in \mathbb{Z}^N$ in the
frequency strip $2|\alpha_0| \le |\alpha \cdot k| \le 4|\alpha_0|$ with $\max_i |k_i| \le n$. -/
def stripFinset {N : ℕ} (hN : 2 ≤ N) (α : Fin N → ℝ) (n : ℕ) : Finset (Fin N → ℤ) := by
  classical
  let a := α ⟨0, by omega⟩
  exact (Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc (-(n : ℤ)) (n : ℤ))).filter fun k ↦
    k ≠ 0 ∧ 2 * |a| ≤ |freqDot α k| ∧ |freqDot α k| ≤ 4 * |a|

@[simp] lemma mem_stripFinset_iff {N : ℕ} (hN : 2 ≤ N) (α : Fin N → ℝ) (n : ℕ)
    (k : Fin N → ℤ) :
    k ∈ stripFinset hN α n ↔ (∀ i : Fin N, |k i| ≤ (n : ℤ)) ∧ k ≠ 0 ∧
      2 * |α ⟨0, by omega⟩| ≤ |freqDot α k| ∧ |freqDot α k| ≤ 4 * |α ⟨0, by omega⟩| := by
  classical
  simp only [stripFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

lemma neg_mem_stripFinset_iff {N : ℕ} (hN : 2 ≤ N) (α : Fin N → ℝ) (n : ℕ) (k : Fin N → ℤ) :
    -k ∈ stripFinset hN α n ↔ k ∈ stripFinset hN α n := by
  simp only [mem_stripFinset_iff, Pi.neg_apply, abs_neg, neg_ne_zero, freqDot_neg]

/-- Positive-frequency half of `stripFinset`: $2|\alpha_0| \le \alpha \cdot k \le 4|\alpha_0|$. -/
def stripPosFinset {N : ℕ} (hN : 2 ≤ N) (α : Fin N → ℝ) (n : ℕ) : Finset (Fin N → ℤ) := by
  classical
  exact (stripFinset hN α n).filter fun k ↦ 2 * |α ⟨0, by omega⟩| ≤ freqDot α k

@[simp] lemma mem_stripPosFinset_iff {N : ℕ} (hN : 2 ≤ N) (α : Fin N → ℝ) (n : ℕ)
    (k : Fin N → ℤ) :
    k ∈ stripPosFinset hN α n ↔ k ∈ stripFinset hN α n ∧ 2 * |α ⟨0, by omega⟩| ≤ freqDot α k := by
  classical
  simp only [stripPosFinset, Finset.mem_filter]

/-- Fourier weight $\langle k \rangle^{1 - N} (\log \langle k \rangle)^{-1}$. -/
def divergentWeight {N : ℕ} (k : Fin N → ℤ) : ℝ :=
  jpBracket k ^ (1 - (N : ℝ)) * (Real.log (jpBracket k))⁻¹

lemma divergentWeight_def {N : ℕ} (k : Fin N → ℤ) :
    divergentWeight k = jpBracket k ^ (1 - (N : ℝ)) * (Real.log (jpBracket k))⁻¹ := by rfl

lemma sqrt_two_le_jpBracket_of_ne_zero {N : ℕ} {k : Fin N → ℤ} (hk : k ≠ 0) :
    Real.sqrt 2 ≤ jpBracket k := by
  have h1 := one_le_latticeNorm_of_ne_zero hk
  rw [jpBracket_def]
  exact Real.sqrt_le_sqrt (by rw [← latticeNorm_sq]; nlinarith [latticeNorm_nonneg k])

lemma one_lt_jpBracket_of_ne_zero {N : ℕ} {k : Fin N → ℤ} (hk : k ≠ 0) : 1 < jpBracket k :=
  ((Real.lt_sqrt zero_le_one).mpr (by norm_num)).trans_le (sqrt_two_le_jpBracket_of_ne_zero hk)

lemma divergentWeight_nonneg {N : ℕ} (k : Fin N → ℤ) : 0 ≤ divergentWeight k :=
  divergentWeight_def k ▸ mul_nonneg (jpBracket_rpow_pos k _).le
    (inv_nonneg.mpr (Real.log_nonneg (one_le_jpBracket k)))

lemma divergentWeight_neg {N : ℕ} (k : Fin N → ℤ) : divergentWeight (-k) = divergentWeight k := by
  simp only [divergentWeight_def, jpBracket_neg]

/-- Sequence $\{f_n\}_{n \in \mathbb{N}} \subset H^s_{qp}$ of Hermitian-symmetric
trigonometric polynomials supported on `stripFinset hN α n`. -/
def divergentSeq {N : ℕ} (s : ℝ) (hN : 2 ≤ N) (α : Fin N → ℝ) (n : ℕ) : QPSobolev N s := by
  classical
  exact QPSobolev.ofFinset (stripFinset hN α n)
    (fun k ↦ if k ∈ stripFinset hN α n then ((divergentWeight k : ℝ) : ℂ) else 0)
    (fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
    (fun k ↦ by
      by_cases hk : k ∈ stripFinset hN α n
      · have hnk := (neg_mem_stripFinset_iff hN α n k).mpr hk
        simp [hk, hnk, divergentWeight_neg]
      · simp [hk, mt (neg_mem_stripFinset_iff hN α n k).mp hk])

lemma divergentSeq_coeff_of_mem {N : ℕ} {s : ℝ} {hN : 2 ≤ N} {α : Fin N → ℝ} {n : ℕ}
    {k : Fin N → ℤ} (hk : k ∈ stripFinset hN α n) :
    (divergentSeq s hN α n).coeff k = ((divergentWeight k : ℝ) : ℂ) := by
  classical
  rw [divergentSeq, QPSobolev.ofFinset_coeff]; exact ite_eq_left_iff.mpr fun h ↦ absurd hk h

lemma divergentSeq_coeff_of_notMem {N : ℕ} {s : ℝ} {hN : 2 ≤ N} {α : Fin N → ℝ} {n : ℕ}
    {k : Fin N → ℤ} (hk : k ∉ stripFinset hN α n) :
    (divergentSeq s hN α n).coeff k = 0 := by
  classical
  rw [divergentSeq, QPSobolev.ofFinset_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk

lemma divergentSeq_norm_sq_eq {N : ℕ} (s : ℝ) (hN : 2 ≤ N) (α : Fin N → ℝ) (n : ℕ) :
    ‖divergentSeq s hN α n‖ ^ 2 =
      ∑ k ∈ stripFinset hN α n, jpBracket k ^ (2 * s) * divergentWeight k ^ 2 := by
  rw [QPSobolev.norm_sq_eq, tsum_eq_sum]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [divergentSeq_coeff_of_mem hk, Complex.norm_real,
        Real.norm_of_nonneg (divergentWeight_nonneg k)]
  · exact fun k hk ↦ by rw [divergentSeq_coeff_of_notMem hk, norm_zero, sq, mul_zero, mul_zero]

/-! ### Uniform $H^s_{qp}$ Norm Bound for $s \le (N - 1)/2$ -/

private lemma two_pow_mul_rpow_neg (d j : ℕ) :
    ((2 : ℝ) ^ j) ^ d * ((2 : ℝ) ^ j) ^ (-(d : ℝ)) = 1 := by
  rw [← Real.rpow_natCast _ d, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]

private def stripFiber (a β : ℝ) : Finset ℤ :=
  Finset.Icc ⌊(3 * |a| - β) / a - 1⌋ (⌊(3 * |a| - β) / a - 1⌋ + 2) ∪
    Finset.Icc ⌊(-3 * |a| - β) / a - 1⌋ (⌊(-3 * |a| - β) / a - 1⌋ + 2)

private lemma card_stripFiber_le (a β : ℝ) : (stripFiber a β).card ≤ 6 :=
  (Finset.card_union_le _ _).trans (by rw [Int.card_Icc, Int.card_Icc]; omega)

private lemma mem_stripFiber_of_abs_le {a β : ℝ} (ha : a ≠ 0) {k₀ : ℤ}
    (hlo : 2 * |a| ≤ |a * (k₀ : ℝ) + β|) (hhi : |a * (k₀ : ℝ) + β| ≤ 4 * |a|) :
    k₀ ∈ stripFiber a β := by
  have hnear : ∀ c : ℝ, abs ((a * (k₀ : ℝ) + β) - c) ≤ |a| →
      k₀ ∈ Finset.Icc ⌊(c - β) / a - 1⌋ (⌊(c - β) / a - 1⌋ + 2) := fun c hc ↦ by
    rw [show (a * (k₀ : ℝ) + β) - c = a * ((k₀ : ℝ) - (c - β) / a) by
      have := mul_div_cancel₀ (c - β) ha; linarith, abs_mul] at hc
    have hle1 := abs_le.mp <|
      le_of_mul_le_mul_left (hc.trans_eq (mul_one |a|).symm) (abs_pos.mpr ha)
    have hlt : k₀ < ⌊(c - β) / a - 1⌋ + 3 := by
      exact_mod_cast (by push_cast; linarith [Int.lt_floor_add_one ((c - β) / a - 1)] :
        (k₀ : ℝ) < ((⌊(c - β) / a - 1⌋ + 3 : ℤ) : ℝ))
    exact Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (Int.floor_le _).trans (by linarith : (c - β) / a - 1 ≤ k₀), by omega⟩
  rw [stripFiber, Finset.mem_union]
  rcases le_or_gt 0 (a * (k₀ : ℝ) + β) with hnn | hneg
  · rw [abs_of_nonneg hnn] at hlo hhi
    exact Or.inl (hnear (3 * |a|) (abs_le.mpr ⟨by linarith, by linarith⟩))
  · rw [abs_of_neg hneg] at hlo hhi
    exact Or.inr (hnear (-3 * |a|) (abs_le.mpr ⟨by linarith, by linarith⟩))

private def latticeSupNorm {d : ℕ} (k' : Fin d → ℤ) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (k' i).natAbs

private lemma latticeSupNorm_pos {d : ℕ} {k' : Fin d → ℤ} (hk' : k' ≠ 0) :
    0 < latticeSupNorm k' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk'
  exact (Int.natAbs_pos.mpr hi).trans_le
    (Finset.le_sup (f := fun j ↦ (k' j).natAbs) (Finset.mem_univ i))

private def upperShell (d m : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(2 ^ (m + 1) : ℤ)) (2 ^ (m + 1) : ℤ)).filter
    fun k' ↦ 2 ^ m ≤ latticeSupNorm k' ∧ latticeSupNorm k' < 2 ^ (m + 1)

private lemma mem_upperShell_log {d : ℕ} {k' : Fin d → ℤ} (hk' : k' ≠ 0) :
    k' ∈ upperShell d (Nat.log 2 (latticeSupNorm k')) := by
  have hhi := Nat.lt_pow_succ_log_self one_lt_two (latticeSupNorm k')
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
    Finset.mem_Icc.mpr (abs_le.mp ?_), Nat.pow_log_le_self 2 (latticeSupNorm_pos hk').ne', hhi⟩
  have hi := (Finset.le_sup (f := fun j : Fin d ↦ (k' j).natAbs) (Finset.mem_univ i)).trans hhi.le
  simpa using (by rw [← Int.natCast_natAbs]; exact_mod_cast hi :
    |k' i| ≤ ((2 ^ (Nat.log 2 (latticeSupNorm k') + 1) : ℕ) : ℤ))

private lemma card_upperShell_le (d m : ℕ) : (upperShell d m).card ≤ 5 ^ d * (2 ^ m) ^ d := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_; rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod fun _ _ ↦ ?_).trans_eq
    (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow])
  rw [Int.card_Icc]; exact Int.toNat_le.mpr (by
    push_cast [pow_succ]; linarith [(one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2) : (1 : ℤ) ≤ 2 ^ m)])

private lemma two_pow_le_jpBracket_of_mem_upperShell {d m : ℕ} (hd : 1 ≤ d)
    {k' : Fin d → ℤ} (hk' : k' ∈ upperShell d m) : (2 : ℝ) ^ m ≤ jpBracket k' := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin d))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun j ↦ (k' j).natAbs)
  have hz : (2 : ℝ) ^ m ≤ |(k' i : ℝ)| := by
    exact_mod_cast (by rw [← Int.natCast_natAbs]; exact_mod_cast
      ((Finset.mem_filter.mp hk').2.1.trans_eq hi) : ((2 ^ m : ℕ) : ℤ) ≤ |k' i|)
  refine (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)).symm.trans_le
    (jpBracket_def k' ▸ Real.sqrt_le_sqrt ?_)
  rw [latticeNormSq_def]
  exact le_add_of_nonneg_of_le zero_le_one (((pow_le_pow_left₀ (by positivity) hz 2).trans_eq
    (sq_abs _)).trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (k' j : ℝ)) (Finset.mem_univ i)))

/-- The Sobolev norm $\|f_n\|_{H^s_{qp}}$ of the divergence sequence is uniformly bounded in $n$
whenever $N \ge 2$ and $s \le (N - 1)/2$. -/
theorem bddAbove_norm_divergentSeq {N : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hs : s ≤ ((N : ℝ) - 1) / 2) {α : Fin N → ℝ} (hα : IsNonresonant α) :
    BddAbove (Set.range fun n ↦ ‖divergentSeq s hN α n‖) := by
  classical
  cases N with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    have ha := hα.entry_ne_zero 0
    have hs_le : 2 * s + 2 * (1 - ((d + 1 : ℕ) : ℝ)) ≤ -(d : ℝ) := by push_cast at hs ⊢; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnat_inv_sq : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ 2)⁻¹) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    set M₀ : ℝ := 6 * (Real.log (Real.sqrt 2))⁻¹ ^ 2
    set M₁ : ℝ := (24 * (5 : ℝ) ^ d / (Real.log 2) ^ 2) * ∑' m : ℕ, ((m + 1 : ℝ) ^ 2)⁻¹
    refine ⟨Real.sqrt (M₀ + M₁), ?_⟩
    rintro _ ⟨n, rfl⟩; refine Real.le_sqrt_of_sq_le ?_; rw [divergentSeq_norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not (stripFinset hN α n) (fun k ↦ Fin.tail k = 0)]
    have hterm_eq (k : Fin (d + 1) → ℤ) : jpBracket k ^ (2 * s) * divergentWeight k ^ 2 =
        jpBracket k ^ (2 * s + 2 * (1 - ((d + 1 : ℕ) : ℝ))) *
          (Real.log (jpBracket k))⁻¹ ^ 2 := by
      rw [divergentWeight_def, mul_pow, ← mul_assoc, ← jpBracket_rpow_two_mul,
        ← Real.rpow_add (jpBracket_pos k)]
    have hS0 : ∑ k ∈ stripFinset hN α n with Fin.tail k = 0,
        jpBracket k ^ (2 * s) * divergentWeight k ^ 2 ≤ M₀ := by
      set S₀ := (stripFinset hN α n).filter (fun k ↦ Fin.tail k = 0)
      have hcard : S₀.card ≤ 6 := (Finset.card_le_card_of_injOn (t := stripFiber (α 0) 0)
        (fun k ↦ k 0)
        (fun k hk ↦ by
          rw [Finset.mem_coe, Finset.mem_filter, mem_stripFinset_iff] at hk
          have hdot : freqDot α k = α 0 * (k 0 : ℝ) + 0 := by
            rw [freqDot_def, Fin.sum_univ_succ]
            simp [show ∀ i : Fin d, k i.succ = 0 from fun i ↦ congrFun hk.2 i]
          exact mem_stripFiber_of_abs_le ha
            (by simpa [hdot] using hk.1.2.2.1) (by simpa [hdot] using hk.1.2.2.2))
        (fun k₁ hk₁ k₂ hk₂ h0 ↦ by
          dsimp only at h0; rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
          rw [← Fin.cons_self_tail k₁, ← Fin.cons_self_tail k₂, h0, hk₁.2, hk₂.2])).trans
        (card_stripFiber_le (α 0) 0)
      refine (Finset.sum_le_sum (g := fun _ ↦ (Real.log (Real.sqrt 2))⁻¹ ^ 2)
        fun k hk ↦ ?_).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _))
      rw [Finset.mem_filter, mem_stripFinset_iff] at hk; rw [hterm_eq]
      have hjp := Real.rpow_le_one_of_one_le_of_nonpos (one_le_jpBracket k)
        (hs_le.trans (neg_nonpos.mpr (Nat.cast_nonneg d)))
      have hlog := pow_le_pow_left₀ (inv_nonneg.mpr (Real.log_nonneg (one_le_jpBracket k)))
        (inv_anti₀ (Real.log_pos ((Real.lt_sqrt zero_le_one).mpr (by norm_num)))
          (Real.log_le_log (by positivity) (sqrt_two_le_jpBracket_of_ne_zero hk.1.2.1))) 2
      simpa using mul_le_mul hjp hlog (sq_nonneg _) zero_le_one
    have hS1 : ∑ k ∈ stripFinset hN α n with ¬Fin.tail k = 0,
        jpBracket k ^ (2 * s) * divergentWeight k ^ 2 ≤ M₁ := by
      set S₁ := (stripFinset hN α n).filter (fun k ↦ ¬Fin.tail k = 0)
      let β : (Fin d → ℤ) → ℝ := fun k' ↦ ∑ i : Fin d, α i.succ * (k' i : ℝ)
      let toTriple : (Fin (d + 1) → ℤ) → Σ _m : ℕ, Σ _k' : Fin d → ℤ, ℤ :=
        fun k ↦ ⟨Nat.log 2 (latticeSupNorm (Fin.tail k)), Fin.tail k, k 0⟩
      let sb : ℕ → ℝ := fun m ↦
        (4 / (Real.log 2) ^ 2) * ((2 : ℝ) ^ m) ^ (-(d : ℝ)) * ((m + 1 : ℝ) ^ 2)⁻¹
      let T : Finset (Σ _m : ℕ, Σ _k' : Fin d → ℤ, ℤ) :=
        (Finset.range (n + 1)).sigma fun m ↦
          (upperShell d m).sigma fun k' ↦ stripFiber (α 0) (β k')
      have htoTriple_inj : Function.Injective toTriple := fun k₁ k₂ h12 ↦ by
        rw [← Fin.cons_self_tail k₁, ← Fin.cons_self_tail k₂]
        exact congrArg₂ Fin.cons (congrArg (fun p ↦ p.2.2) h12) (congrArg (fun p ↦ p.2.1) h12)
      have himg_sub : S₁.image toTriple ⊆ T := fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
        rw [Finset.mem_filter, mem_stripFinset_iff] at hk; set k' := Fin.tail k
        have hsup : latticeSupNorm k' ≤ n := Finset.sup_le fun i _ ↦ by
          exact_mod_cast (by rw [Int.natCast_natAbs]; exact hk.1.1 i.succ :
            ((k i.succ).natAbs : ℤ) ≤ (n : ℤ))
        have hdot : freqDot α k = α 0 * (k 0 : ℝ) + β k' := by
          rw [freqDot_def, Fin.sum_univ_succ]; rfl
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ((Nat.lt_two_pow_self.trans_le
          (Nat.pow_log_le_self 2 (latticeSupNorm_pos hk.2).ne')).trans_le
          (hsup.trans (Nat.le_succ n))), Finset.mem_sigma.mpr ⟨mem_upperShell_log hk.2,
          mem_stripFiber_of_abs_le ha
            (by simpa [hdot] using hk.1.2.2.1) (by simpa [hdot] using hk.1.2.2.2)⟩⟩
      have hpt_le : ∀ k ∈ S₁, jpBracket k ^ (2 * s) * divergentWeight k ^ 2 ≤
          sb (toTriple k).1 := fun k hk ↦ by
        rw [Finset.mem_filter] at hk
        set k' := Fin.tail k; set m := Nat.log 2 (latticeSupNorm k')
        have hk'_mem : k' ∈ upperShell d m := mem_upperShell_log hk.2
        have hjp_k'_le_k : jpBracket k' ≤ jpBracket k := by
          rw [jpBracket_def, jpBracket_def, latticeNormSq_def, latticeNormSq_def,
            Fin.sum_univ_succ]; dsimp only [k', Fin.tail]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (k 0 : ℝ)])
        have hbase_le : (2 : ℝ) ^ (((m : ℝ) + 1) / 2) ≤ jpBracket k' := by
          cases hm : m with
          | zero => simpa [hm, Real.sqrt_eq_rpow] using sqrt_two_le_jpBracket_of_ne_zero hk.2
          | succ m' =>
            exact ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              push_cast; linarith : ((↑(m' + 1) : ℝ) + 1) / 2 ≤ (m' + 1 : ℕ))).trans_eq
              (Real.rpow_natCast _ _)).trans
              (two_pow_le_jpBracket_of_mem_upperShell hd (hm ▸ hk'_mem))
        have hlog_le : (Real.log (jpBracket k))⁻¹ ≤ (2 / Real.log 2) * ((m + 1 : ℝ))⁻¹ := by
          have hinv := inv_anti₀ (Real.log_pos (Real.one_lt_rpow one_lt_two
            (by positivity : 0 < ((m : ℝ) + 1) / 2)))
            (Real.log_le_log (by positivity) (hbase_le.trans hjp_k'_le_k))
          rw [Real.log_rpow zero_lt_two _] at hinv
          exact hinv.trans_eq (by field_simp [hlog2_pos.ne'])
        have hlog_sq : (Real.log (jpBracket k))⁻¹ ^ 2 ≤
            (4 / (Real.log 2) ^ 2) * ((m + 1 : ℝ) ^ 2)⁻¹ :=
          (pow_le_pow_left₀ (inv_nonneg.mpr (Real.log_nonneg (one_le_jpBracket k))) hlog_le 2)
            |>.trans_eq (by rw [mul_pow, div_pow, inv_pow]; norm_num)
        have hd_np : -(d : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg d)
        have hjp_pow_le := (jpBracket_mono_rpow k hs_le).trans
          ((Real.rpow_le_rpow_of_nonpos (jpBracket_pos k') hjp_k'_le_k hd_np).trans
            (Real.rpow_le_rpow_of_nonpos (by positivity)
              (two_pow_le_jpBracket_of_mem_upperShell hd hk'_mem) hd_np))
        rw [hterm_eq]
        exact (mul_le_mul hjp_pow_le hlog_sq (sq_nonneg _)
          (Real.rpow_nonneg (by positivity) _)).trans_eq (by dsimp only [toTriple, sb]; ring)
      have hsum_T : ∑ p ∈ T, sb p.1 ≤ M₁ := by
        dsimp only [T]; rw [Finset.sum_sigma]
        refine (Finset.sum_le_sum (g := fun m : ℕ ↦
            (24 * (5 : ℝ) ^ d / (Real.log 2) ^ 2) * ((m + 1 : ℝ) ^ 2)⁻¹) fun m _ ↦ ?_).trans ?_
        · dsimp only; rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sigma]
          have hcard_nat : (∑ k' ∈ upperShell d m, (stripFiber (α 0) (β k')).card) ≤
              6 * (5 ^ d * (2 ^ m) ^ d) :=
            (Finset.sum_le_sum fun k' _ ↦ card_stripFiber_le (α 0) (β k')).trans
              (by simpa [mul_comm] using Nat.mul_le_mul_right 6 (card_upperShell_le d m))
          have hcard : ((∑ k' ∈ upperShell d m, (stripFiber (α 0) (β k')).card : ℕ) : ℝ) ≤
              6 * ((5 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ d) := by exact_mod_cast hcard_nat
          refine (mul_le_mul_of_nonneg_right hcard (by dsimp only [sb]; positivity)).trans_eq ?_
          dsimp only [sb]; linear_combination ((24 * (5 : ℝ) ^ d / (Real.log 2) ^ 2) *
            ((m + 1 : ℝ) ^ 2)⁻¹) * two_pow_mul_rpow_neg d m
        · rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (hnat_inv_sq.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
      exact (Finset.sum_le_sum hpt_le).trans <|
        (Finset.sum_image fun k₁ _ k₂ _ h ↦ htoTriple_inj h).symm.trans_le <|
          (Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p _ _ ↦ by
            dsimp only [sb]; positivity).trans hsum_T
    linarith

/-! ### Divergence of the Distributional Pairing (Proposition 2) -/

/-- Exact formula for both $\langle f_n, \mathcal{F}_x^{-1}\phi \rangle$ and
$\langle \mathcal{F}_x f_n, \phi \rangle$ against the strip bump test function $\phi$. -/
theorem divergentSeq_pairing_eq {N : ℕ} (s : ℝ) (hN : 2 ≤ N) {α : Fin N → ℝ}
    (hα : IsNonresonant α) (n : ℕ) :
    let ha : α ⟨0, by omega⟩ ≠ 0 := hα.entry_ne_zero ⟨0, by omega⟩
    let ϕ := stripTestFunction ha
    (∫ x : ℝ, ((divergentSeq s hN α n).eval α x : ℂ) *
        spatialFourierInvCLM (testFunctionToSchwartz ϕ) x) =
      ((∑ k ∈ stripPosFinset hN α n, divergentWeight k : ℝ) : ℂ) ∧
    (∑' k : Fin N → ℤ, (divergentSeq s hN α n).coeff k *
        spatialFourier (spatialFourierInvCLM (testFunctionToSchwartz ϕ)) (freqDot α k)) =
      ((∑ k ∈ stripPosFinset hN α n, divergentWeight k : ℝ) : ℂ) := by
  intro ha ϕ
  have hint_eq := QPSobolev.integral_eval_mul_eq_tsum α (divergentSeq s hN α n)
    (summable_of_ne_finset_zero (s := stripFinset hN α n) fun k hk ↦ by
      rw [divergentSeq_coeff_of_notMem hk, norm_zero])
    (spatialFourierInvCLM (testFunctionToSchwartz ϕ))
  have htsum_eq :
      ∑' k : Fin N → ℤ, (divergentSeq s hN α n).coeff k *
          spatialFourier (spatialFourierInvCLM (testFunctionToSchwartz ϕ)) (freqDot α k) =
        ((∑ k ∈ stripPosFinset hN α n, divergentWeight k : ℝ) : ℂ) := by
    simp_rw [spatialFourier_spatialFourierInvCLM, testFunctionToSchwartz_apply]
    rw [tsum_eq_sum (s := stripPosFinset hN α n)]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mem_stripPosFinset_iff] at hk
      rw [divergentSeq_coeff_of_mem hk.1, stripTestFunction_eq_one ha hk.2
        ((le_abs_self _).trans ((mem_stripFinset_iff hN α n k).mp hk.1).2.2.2), mul_one]
    · intro k hk
      by_cases hkS : k ∈ stripFinset hN α n
      · have hst := (mem_stripFinset_iff hN α n k).mp hkS
        have hlt : freqDot α k < 0 := not_le.mp fun hnn ↦
          hk ((mem_stripPosFinset_iff hN α n k).mpr
            ⟨hkS, hst.2.2.1.trans_eq (abs_of_nonneg hnn)⟩)
        rw [stripTestFunction_eq_zero_of_le ha
          (by rw [abs_of_neg hlt] at hst; linarith [abs_pos.mpr ha, hst.2.2.1]), mul_zero]
      · rw [divergentSeq_coeff_of_notMem hkS, zero_mul]
  exact ⟨hint_eq.trans htsum_eq, htsum_eq⟩

private def lowerLiftK0 {d : ℕ} (α : Fin (d + 1) → ℝ) (k' : Fin d → ℤ) : ℤ :=
  ⌊(3 * |α 0| - ∑ i : Fin d, α i.succ * (k' i : ℝ)) / α 0⌋

private def lowerLiftVec {d : ℕ} (α : Fin (d + 1) → ℝ) (k' : Fin d → ℤ) : Fin (d + 1) → ℤ :=
  Fin.cons (lowerLiftK0 α k') k'

private lemma lowerLiftVec_injective {d : ℕ} (α : Fin (d + 1) → ℝ) :
    Function.Injective (lowerLiftVec α) := fun _ _ h ↦ by
  simpa [lowerLiftVec, Fin.tail_cons] using congrArg Fin.tail h

private lemma lowerLiftVec_freqDot_mem {d : ℕ} {α : Fin (d + 1) → ℝ} (ha : α 0 ≠ 0)
    (k' : Fin d → ℤ) :
    2 * |α 0| ≤ freqDot α (lowerLiftVec α k') ∧ freqDot α (lowerLiftVec α k') ≤ 4 * |α 0| := by
  set β : ℝ := ∑ i : Fin d, α i.succ * (k' i : ℝ); set u : ℝ := (3 * |α 0| - β) / α 0
  have hfloor : |(⌊u⌋ : ℝ) - u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor u], by linarith [Int.floor_le u]⟩
  have hdiff : abs ((α 0 * (⌊u⌋ : ℝ) + β) - 3 * |α 0|) ≤ |α 0| := by
    rw [show (α 0 * (⌊u⌋ : ℝ) + β) - 3 * |α 0| = α 0 * ((⌊u⌋ : ℝ) - u) by
      have := mul_div_cancel₀ (3 * |α 0| - β) ha; linarith, abs_mul]
    exact (mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)).trans_eq (mul_one _)
  have hdot : freqDot α (lowerLiftVec α k') = α 0 * (⌊u⌋ : ℝ) + β := by
    rw [freqDot_def, Fin.sum_univ_succ]; rfl
  rw [abs_le] at hdiff; rw [hdot]; exact ⟨by linarith, by linarith⟩

private lemma lowerLiftK0_abs_le {d : ℕ} {α : Fin (d + 1) → ℝ} (ha : α 0 ≠ 0) (k' : Fin d → ℤ)
    {R : ℕ} (hR : 1 ≤ R) (hk' : ∀ i : Fin d, |k' i| ≤ (R : ℤ)) :
    |(lowerLiftK0 α k' : ℝ)| ≤ (4 + (∑ i : Fin d, |α i.succ|) / |α 0|) * (R : ℝ) := by
  set β : ℝ := ∑ i : Fin d, α i.succ * (k' i : ℝ)
  set Sα : ℝ := ∑ i : Fin d, |α i.succ|; set u : ℝ := (3 * |α 0| - β) / α 0
  have ha_pos := abs_pos.mpr ha
  have hβ : |β| ≤ Sα * (R : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk' i) (abs_nonneg _))
      |>.trans_eq (Finset.sum_mul _ _ _).symm)
  have hu : |u| ≤ 3 + (Sα / |α 0|) * (R : ℝ) := by
    rw [abs_div, div_le_iff₀ ha_pos]
    exact (show abs (3 * |α 0| - β) ≤ 3 * |α 0| + |β| by
      simpa [abs_mul, abs_abs] using abs_sub (3 * |α 0|) β).trans
      ((add_le_add_right hβ _).trans_eq (by field_simp [ha_pos.ne']))
  have htri := abs_add_le ((⌊u⌋ : ℝ) - u) u; rw [sub_add_cancel] at htri
  have hfl : |(⌊u⌋ : ℝ) - u| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor u], by linarith [Int.floor_le u]⟩
  exact (show |(⌊u⌋ : ℝ)| ≤ 4 + (Sα / |α 0|) * (R : ℝ) by linarith).trans
    (by nlinarith [show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR])

private def lowerBlock (d : ℕ) [NeZero d] (j : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i : Fin d ↦
    if i = 0 then Finset.Ico (2 ^ j : ℤ) (2 ^ (j + 1) : ℤ) else Finset.Ico 0 (2 ^ (j + 1) : ℤ)

private lemma mem_lowerBlock_iff {d : ℕ} [NeZero d] {j : ℕ} (k' : Fin d → ℤ) :
    k' ∈ lowerBlock d j ↔ (2 ^ j : ℤ) ≤ k' 0 ∧ k' 0 < (2 ^ (j + 1) : ℤ) ∧
      ∀ i : Fin d, 0 ≤ k' i ∧ k' i < (2 ^ (j + 1) : ℤ) := by
  simp only [lowerBlock, Fintype.mem_piFinset]
  constructor
  · intro h
    have h0 : (2 ^ j : ℤ) ≤ k' 0 ∧ k' 0 < (2 ^ (j + 1) : ℤ) := by simpa using h 0
    refine ⟨h0.1, h0.2, fun i ↦ ?_⟩
    have hi := h i
    split_ifs at hi
    · rw [Finset.mem_Ico] at hi
      exact ⟨le_trans (by positivity) hi.1, hi.2⟩
    · rwa [Finset.mem_Ico] at hi
  · rintro ⟨h0lo, h0hi, hall⟩ i
    split_ifs with hiz
    · subst hiz; exact Finset.mem_Ico.mpr ⟨h0lo, h0hi⟩
    · exact Finset.mem_Ico.mpr (hall i)

private lemma card_lowerBlock_ge (d : ℕ) [NeZero d] (j : ℕ) :
    (2 ^ j) ^ d ≤ (lowerBlock d j).card := by
  rw [lowerBlock, Fintype.card_piFinset]
  refine (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] :
    (2 ^ j) ^ d = ∏ _ : Fin d, 2 ^ j).trans_le (Finset.prod_le_prod fun i _ ↦ ?_)
  split_ifs <;> rw [Int.card_Ico]
  · rw [show (2 ^ (j + 1) : ℤ) - (2 ^ j : ℤ) = ((2 ^ j : ℕ) : ℤ) by push_cast [pow_succ]; ring,
      Int.toNat_natCast]
  · rw [sub_zero, show (2 ^ (j + 1) : ℤ) = ((2 ^ (j + 1) : ℕ) : ℤ) by push_cast; rfl,
      Int.toNat_natCast]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma pairwiseDisjoint_lowerBlock (d : ℕ) [NeZero d] :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (lowerBlock d) := by
  have hlt : ∀ {a b : ℕ}, a < b → Disjoint (lowerBlock d a) (lowerBlock d b) := fun {a b} hab ↦
    Finset.disjoint_left.mpr fun k' hk₁ hk₂ ↦ by
      rw [mem_lowerBlock_iff] at hk₁ hk₂
      have hpow : (2 ^ (a + 1) : ℤ) ≤ 2 ^ b := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (a + 1) ≤ 2 ^ b)
      linarith [hk₁.2.1, hk₂.1]
  exact fun _ _ _ _ hj ↦ (lt_or_gt_of_ne hj).elim hlt (fun h ↦ (hlt h).symm)

/-- Divergence of $\langle f_n, \mathcal{F}_x^{-1}\phi \rangle \to \infty$ as $n \to \infty$
when $N \ge 2$ and $\alpha$ is non-resonant. -/
theorem tendsto_integral_divergentSeq {N : ℕ} (s : ℝ) (hN : 2 ≤ N) {α : Fin N → ℝ}
    (hα : IsNonresonant α) :
    Tendsto
      (fun n ↦ (∫ x : ℝ, ((divergentSeq s hN α n).eval α x : ℂ) *
        spatialFourierInvCLM (testFunctionToSchwartz
          (stripTestFunction (hα.entry_ne_zero ⟨0, by omega⟩))) x).re)
      atTop atTop := by
  classical
  cases N with
  | zero => omega
  | succ d =>
    have hd : 1 ≤ d := by omega
    have _ : NeZero d := ⟨by omega⟩
    have ha := hα.entry_ne_zero 0
    simp_rw [fun n ↦ (congrArg Complex.re (divergentSeq_pairing_eq s hN hα n).1).trans
      (Complex.ofReal_re _)]
    set Sα : ℝ := ∑ i : Fin d, |α i.succ|; set C₁ : ℕ := Nat.ceil (4 + Sα / |α 0|) + 1
    set Kα : ℝ := 2 * Real.sqrt (1 + (4 + Sα / |α 0|) ^ 2 + (d : ℝ))
    have hKα_ge2 : 2 ≤ Kα := by
      dsimp only [Kα]; linarith [Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 1 + (4 + Sα / |α 0|) ^ 2 + d
        by linarith [sq_nonneg (4 + Sα / |α 0|), Nat.cast_nonneg (α := ℝ) d])]
    have hKα_pos : 0 < Kα := by linarith
    have hlogK_pos : 0 < Real.log Kα := Real.log_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    set cα : ℝ := Kα ^ (-(d : ℝ)) / (Real.log Kα + Real.log 2)
    have hcα_pos : 0 < cα := by positivity
    have hstep : ∀ j : ℕ, cα * ((j : ℝ) + 1)⁻¹ ≤
        ∑ k' ∈ lowerBlock d j, divergentWeight (lowerLiftVec α k') := fun j ↦ by
      have hpt : ∀ k' ∈ lowerBlock d j, cα * ((2 : ℝ) ^ j) ^ (-(d : ℝ)) * ((j : ℝ) + 1)⁻¹ ≤
          divergentWeight (lowerLiftVec α k') := fun k' hk' ↦ by
        rw [mem_lowerBlock_iff] at hk'
        have hk'_abs : ∀ i : Fin d, |k' i| ≤ (2 ^ (j + 1) : ℤ) := fun i ↦ abs_le.mpr
          ⟨by linarith [(hk'.2.2 i).1, pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) (j + 1)],
            (hk'.2.2 i).2.le⟩
        have hR : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow (j + 1) 2 (by norm_num)
        have hjp_le : jpBracket (lowerLiftVec α k') ≤ Kα * (2 : ℝ) ^ j := by
          have hsq_le : jpBracket (lowerLiftVec α k') ^ 2 ≤ (Kα * (2 : ℝ) ^ j) ^ 2 := by
            rw [jpBracket_sq, latticeNormSq_def, Fin.sum_univ_succ]
            have hk0_sq : ((lowerLiftVec α k') 0 : ℝ) ^ 2 ≤
                (4 + Sα / |α 0|) ^ 2 * ((2 : ℝ) ^ (j + 1)) ^ 2 := by
              simpa [lowerLiftVec, mul_pow, sq_abs] using
                pow_le_pow_left₀ (abs_nonneg _) (lowerLiftK0_abs_le ha k' hR hk'_abs) 2
            have hlat_sq : ∑ i : Fin d, ((lowerLiftVec α k') i.succ : ℝ) ^ 2 ≤
                (d : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ 2 :=
              (Finset.sum_le_sum fun i _ ↦ by
                simpa [lowerLiftVec, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
                  (by exact_mod_cast hk'_abs i : |(k' i : ℝ)| ≤ (2 : ℝ) ^ (j + 1)) 2).trans_eq
                (by simp [nsmul_eq_mul])
            have hK_sq : (Kα * (2 : ℝ) ^ j) ^ 2 =
                ((2 : ℝ) ^ (j + 1)) ^ 2 +
                  (4 + Sα / |α 0|) ^ 2 * ((2 : ℝ) ^ (j + 1)) ^ 2 +
                  (d : ℝ) * ((2 : ℝ) ^ (j + 1)) ^ 2 := by
              have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + (4 + Sα / |α 0|) ^ 2 + (d : ℝ))
              dsimp only [Kα]; rw [pow_succ]; linear_combination ((2 : ℝ) ^ j) ^ 2 * 4 * hsq
            have h1_le : (1 : ℝ) ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 :=
              one_le_pow₀ (by exact_mod_cast hR : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1))
            linarith
          exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq_le)
        have hne : lowerLiftVec α k' ≠ 0 := fun h0 ↦ by
          have h1 := (lowerLiftVec_freqDot_mem ha k').1; rw [h0, freqDot_zero] at h1
          linarith [abs_pos.mpr ha]
        have hlog_le : Real.log (jpBracket (lowerLiftVec α k')) ≤
            (Real.log Kα + Real.log 2) * ((j : ℝ) + 1) :=
          ((Real.log_le_log (jpBracket_pos _) hjp_le).trans_eq (by
            rw [Real.log_mul hKα_pos.ne' (by positivity), Real.log_pow])).trans
            (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
        have hjp_rpow : (Kα * (2 : ℝ) ^ j) ^ (-(d : ℝ)) ≤
            jpBracket (lowerLiftVec α k') ^ (1 - ((d + 1 : ℕ) : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (jpBracket_pos _) hjp_le
            (neg_nonpos.mpr (Nat.cast_nonneg d))).trans_eq (by congr 1; push_cast; ring)
        rw [divergentWeight_def]
        refine (le_of_eq (by
          dsimp only [cα]; rw [Real.mul_rpow hKα_pos.le (by positivity), mul_inv]; ring)).trans
          (mul_le_mul hjp_rpow (inv_anti₀ (Real.log_pos
            (one_lt_jpBracket_of_ne_zero hne)) hlog_le) (by positivity)
            (jpBracket_rpow_pos _ _).le)
      exact (by push_cast; linear_combination (cα * ((j : ℝ) + 1)⁻¹) *
        (two_pow_mul_rpow_neg d j).symm : cα * ((j : ℝ) + 1)⁻¹ = ((2 ^ j) ^ d : ℕ) *
          (cα * ((2 : ℝ) ^ j) ^ (-(d : ℝ)) * ((j : ℝ) + 1)⁻¹)).trans_le <|
        (mul_le_mul_of_nonneg_right (by exact_mod_cast card_lowerBlock_ge d j :
          (((2 ^ j) ^ d : ℕ) : ℝ) ≤ (lowerBlock d j).card) (by positivity)).trans <| by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hpt
    rw [tendsto_atTop_atTop]; intro B
    have hhar : Tendsto (fun J : ℕ ↦ ∑ j ∈ Finset.range J, ((j : ℝ) + 1)⁻¹) atTop atTop := by
      simpa [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp hhar (B / cα)
    have hC1 : 1 ≤ C₁ := by dsimp only [C₁]; omega
    refine ⟨C₁ * 2 ^ J, fun n hn ↦ ?_⟩; set U := (Finset.range J).biUnion (lowerBlock d)
    have hsub : U.image (lowerLiftVec α) ⊆ stripPosFinset hN α n := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨k', hk', rfl⟩
      rcases Finset.mem_biUnion.mp hk' with ⟨j, hj_mem, hk'_block⟩
      rw [mem_lowerBlock_iff] at hk'_block
      have hj_le : 2 ^ (j + 1) ≤ 2 ^ J :=
        Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt (Finset.mem_range.mp hj_mem))
      have hk'_abs : ∀ i : Fin d, |k' i| ≤ (2 ^ J : ℤ) := fun i ↦ abs_le.mpr
        ⟨by linarith [(hk'_block.2.2 i).1, pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) J],
          (hk'_block.2.2 i).2.le.trans (by exact_mod_cast hj_le)⟩
      have hk0_le : |(lowerLiftK0 α k' : ℝ)| ≤ (C₁ : ℝ) * ((2 ^ J : ℕ) : ℝ) :=
        (lowerLiftK0_abs_le ha k' (Nat.one_le_pow J 2 (by norm_num)) hk'_abs).trans
          (mul_le_mul_of_nonneg_right (by
            have := Nat.le_ceil (4 + Sα / |α 0|); dsimp only [C₁]; push_cast; linarith)
            (Nat.cast_nonneg _))
      have hbox : ∀ i : Fin (d + 1), |lowerLiftVec α k' i| ≤ (n : ℤ) :=
        Fin.cases ((Int.cast_le (R := ℝ)).mp (by
          simpa [lowerLiftVec, Int.cast_abs, Nat.cast_mul] using
            hk0_le.trans (by exact_mod_cast hn)))
          fun i' ↦ (hk'_abs i').trans
            (by exact_mod_cast (Nat.le_mul_of_pos_left (2 ^ J) hC1).trans hn)
      have hdot := lowerLiftVec_freqDot_mem ha k'
      rw [mem_stripPosFinset_iff, mem_stripFinset_iff]
      refine ⟨⟨hbox, fun h0 ↦ by simp [h0, freqDot_zero] at hdot; linarith [abs_pos.mpr ha],
        hdot.1.trans (le_abs_self _), ?_⟩, hdot.1⟩
      rw [abs_of_nonneg (by linarith [abs_nonneg (α 0), hdot.1])]; exact hdot.2
    have hBJ : B ≤ cα * ∑ j ∈ Finset.range J, ((j : ℝ) + 1)⁻¹ := by
      simpa [mul_div_cancel₀ _ hcα_pos.ne'] using
        mul_le_mul_of_nonneg_left (hJ J le_rfl) hcα_pos.le
    exact (hBJ.trans_eq (Finset.mul_sum _ _ _)).trans <|
      (Finset.sum_le_sum fun j _ ↦ hstep j).trans_eq
        (Finset.sum_biUnion fun j₁ _ j₂ _ hj ↦
          pairwiseDisjoint_lowerBlock d (Set.mem_univ j₁) (Set.mem_univ j₂) hj).symm |>.trans <|
      (Finset.sum_image fun _ _ _ _ h ↦ lowerLiftVec_injective α h).symm.trans_le <|
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ divergentWeight_nonneg k

/-- Divergence of $\langle \mathcal{F}_x f_n, \phi \rangle \to \infty$ as $n \to \infty$ when
$N \ge 2$ and $\alpha$ is non-resonant. -/
theorem tendsto_tsum_divergentSeq {N : ℕ} (s : ℝ) (hN : 2 ≤ N) {α : Fin N → ℝ}
    (hα : IsNonresonant α) :
    Tendsto
      (fun n ↦ (∑' k : Fin N → ℤ, (divergentSeq s hN α n).coeff k *
        spatialFourier (spatialFourierInvCLM (testFunctionToSchwartz
          (stripTestFunction (hα.entry_ne_zero ⟨0, by omega⟩)))) (freqDot α k)).re)
      atTop atTop :=
  (tendsto_congr fun n ↦ congrArg Complex.re
    ((divergentSeq_pairing_eq s hN hα n).1.trans
      (divergentSeq_pairing_eq s hN hα n).2.symm)).mp
    (tendsto_integral_divergentSeq s hN hα)

/-- Section 2 Proposition 2 of Aitzhan–Ambrose (`arXiv:2412.12457`): when $N \ge 2$,
$s \le (N - 1)/2$, and $\alpha \in \mathbb{R}^N$ is non-resonant, there exist a norm-bounded
sequence $\{f_n\} \subset H^s_{qp}$ and a test function $\phi \in \mathcal{D}(\mathbb{R},
\mathbb{C})$ such that $\langle f_n, \mathcal{F}_x^{-1} \phi \rangle =
\langle \mathcal{F}_x f_n, \phi \rangle \to \infty$ as $n \to \infty$. -/
theorem exists_divergent_qpSobolev_seq {N : ℕ} {s : ℝ} (hN : 2 ≤ N)
    (hs : s ≤ ((N : ℝ) - 1) / 2) {α : Fin N → ℝ} (hα : IsNonresonant α) :
    ∃ (f : ℕ → QPSobolev N s) (ϕ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)),
      BddAbove (Set.range fun n ↦ ‖f n‖) ∧
      Tendsto (fun n ↦ (∫ x : ℝ, ((f n).eval α x : ℂ) *
        spatialFourierInvCLM (testFunctionToSchwartz ϕ) x).re) atTop atTop ∧
      Tendsto (fun n ↦ (∑' k : Fin N → ℤ, (f n).coeff k *
        spatialFourier (spatialFourierInvCLM (testFunctionToSchwartz ϕ))
          (freqDot α k)).re) atTop atTop :=
  ⟨divergentSeq s hN α, stripTestFunction (hα.entry_ne_zero ⟨0, by omega⟩),
    bddAbove_norm_divergentSeq hN hs hα,
    tendsto_integral_divergentSeq s hN hα,
    tendsto_tsum_divergentSeq s hN hα⟩

end Papers.arxiv_2412_12457

end
