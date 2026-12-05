module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan, Juan-José Minãna, Oscar
   Valero, "On fixed point theory in partially ordered sets and an application to asymptotic
   complexity of algorithms", arXiv:2401.13400 (v1), https://arxiv.org/abs/2401.13400, DOI:
   https://doi.org/10.1007/s13398-019-00691-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13400.DivideAndConquer
public import Mathlib.Data.PNat.Interval

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Divide-and-Conquer Recurrences and Theorem `R` (Section 3)

Formalization of the probabilistic divide-and-conquer recurrence, its unification under
`compTech` and `compTech2`
(`probRecOp_from_compTech`), the randomized-Quicksort-style non-vacuity benchmark
(`probRec_benchmark`), and the direct derivation of `prop_useful` from `prop_completeness`,
`prop_usefullemma`, and `lemma_least` (`prop_useful_from_completeness`) from Section 3 of Estevan,
Miñana, and Valero, *"On fixed point theory in partially ordered sets and an application to
asymptotic complexity of algorithms"*, `arXiv:2401.13400v1`, under standard Lean axioms.

## Main declarations

- **Probabilistic divide-and-conquer recurrence**:
  `Papers.arxiv_2401_13400.probRecBase`,
  `Papers.arxiv_2401_13400.probRecOp`,
  `Papers.arxiv_2401_13400.mem_fixedPoints_probRecOp_iff`,
  `Papers.arxiv_2401_13400.probRecSubspace_leftSmythComplete`,
  `Papers.arxiv_2401_13400.probRecOp_monotone`,
  `Papers.arxiv_2401_13400.probRecBase_le_probRecOp`,
  `Papers.arxiv_2401_13400.probRecOp_isOrbitallyOrderContinuousAt`,
  `Papers.arxiv_2401_13400.probRecOp_from_compTech`,
  `Papers.arxiv_2401_13400.probRecOp_existsUnique_fixedPoint`,
  `Papers.arxiv_2401_13400.probRecOp_isBigO`,
  `Papers.arxiv_2401_13400.probRec_theoremR`,
  `Papers.arxiv_2401_13400.probRec_benchmark`.
- **Completeness derivation of `prop_useful`**:
  `Papers.arxiv_2401_13400.prop_useful_from_completeness`.

## Source correspondence

- `main.tex` (Section 3, lines 819–861 & 935–956):
  - `\label{probabilistic}` (lines 821–829) and `\label{RecProb}` (lines 831–839):
    `probRecBase`, `probRecOp`, `mem_fixedPoints_probRecOp_iff`.
  - `\label{R}` (lines 853–861) and proof argument (lines 935–953):
    `probRecSubspace_leftSmythComplete`, `probRecOp_monotone`, `probRecBase_le_probRecOp`,
    `probRecOp_isOrbitallyOrderContinuousAt`, `probRecOp_from_compTech`,
    `probRecOp_existsUnique_fixedPoint`, `probRecOp_isBigO`, `probRec_theoremR`.
  - Remark at line 956 (`prop_useful` from `prop_completeness`, `prop_usefullemma`, and
    `lemma_least`): `prop_useful_from_completeness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set PaperLib
open scoped ENNReal Topology

namespace Papers.arxiv_2401_13400

/-! ### Probabilistic Divide-and-Conquer Recurrences and Theorem `R` -/

section ProbabilisticRecurrence

private lemma probRecTop_summable (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i) :
    (∑' n : ℕ+, (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) *
      (if n < k then ENNReal.ofReal (c n) else ⊤)⁻¹) ≠ ⊤ := by
  let s : Finset ℕ+ := (Finset.range (k : ℕ)).map ⟨Nat.succPNat, Nat.succPNat_injective⟩
  have hsupp : ∀ n : ℕ+, n ∉ s →
      (2 : ℝ≥0∞)⁻¹ ^ (n : ℕ) * (if n < k then ENNReal.ofReal (c n) else ⊤)⁻¹ = 0 := by
    intro n hn
    have hnot : ¬ (n < k) := by
      intro hnk
      apply hn
      rw [Finset.mem_map]
      refine ⟨(n : ℕ) - 1, Finset.mem_range.mpr ?_, ?_⟩
      · have hnk' : (n : ℕ) < (k : ℕ) := hnk
        have hnpos : 0 < (n : ℕ) := n.pos
        omega
      · apply PNat.eq; simp [Nat.sub_add_cancel n.pos]
    simp [hnot]
  rw [tsum_eq_sum hsupp]
  refine ENNReal.sum_ne_top.mpr fun n _ ↦ ?_
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)) ?_
  split_ifs with hnk
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hc n hnk)).ne'
  · simp

/-- Canonical lower bound $g_h \in \mathcal{C}_{c_1, \dots, c_{k-1}}$ (line 935) equal to $c_n$
for $1 \le n < k$ and $h(n)$ for $n \ge k$. -/
def probRecBase (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) : Metric.ComplexitySpace.probRecSubspace k c :=
  ⟨{ toFun := fun n ↦ if n < k then ENNReal.ofReal (c n) else h n
     pos' := fun n ↦ by
       split_ifs with hnk
       · exact ENNReal.ofReal_pos.mpr (hc n hnk)
       · exact h.pos n
     summable' := by
       exact tsum_inv_ne_top_of_inv_le_add _
         { toFun := fun n ↦ if n < k then ENNReal.ofReal (c n) else ⊤
           pos' := fun n ↦ by
             split_ifs with hnk
             · exact ENNReal.ofReal_pos.mpr (hc n hnk)
             · exact ENNReal.zero_lt_top
           summable' := probRecTop_summable k c hc } h fun n ↦ by
             split_ifs with hnk
             · simp [hnk]
             · exact le_add_of_nonneg_left (by positivity) },
   fun i hik ↦ by simp [hik]⟩

@[simp]
theorem probRecBase_apply_lt (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) {n : ℕ+} (hn : n < k) :
    (probRecBase k c hc h : Metric.ComplexitySpace) n = ENNReal.ofReal (c n) := by
  simp [probRecBase, hn]

@[simp]
theorem probRecBase_apply_ge (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) {n : ℕ+} (hn : k ≤ n) :
    (probRecBase k c hc h : Metric.ComplexitySpace) n = h n := by
  simp [probRecBase, not_lt.mpr hn]

/-- Probabilistic divide-and-conquer recurrence operator
$\Phi_T : \mathcal{C}_{c_1, \dots, c_{k-1}} \to \mathcal{C}_{c_1, \dots, c_{k-1}}$ defined by
$\Phi_T(f)(n) = c_n$ for $1 \le n < k$ and
$\Phi_T(f)(n) = \sum_{i=1}^{n-1} v_i(n) f(i) + h(n)$ for $n \ge k$. -/
noncomputable def probRecOp (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (v : ℕ+ → ℕ+ → ℝ)
    (f : Metric.ComplexitySpace.probRecSubspace k c) :
    Metric.ComplexitySpace.probRecSubspace k c :=
  ⟨{ toFun := fun n ↦
       if n < k then ENNReal.ofReal (c n)
       else
         (∑ i ∈ Finset.Ico (1 : ℕ+) n,
           ENNReal.ofReal (v i n) * (f : Metric.ComplexitySpace) i) + h n
     pos' := fun n ↦ by
       split_ifs with hnk
       · exact ENNReal.ofReal_pos.mpr (hc n hnk)
       · exact lt_of_lt_of_le (h.pos n) le_add_self
     summable' := by
       exact tsum_inv_ne_top_of_inv_le_add _
         { toFun := fun n ↦ if n < k then ENNReal.ofReal (c n) else ⊤
           pos' := fun n ↦ by
             split_ifs with hnk
             · exact ENNReal.ofReal_pos.mpr (hc n hnk)
             · exact ENNReal.zero_lt_top
           summable' := probRecTop_summable k c hc } h fun n ↦ by
             split_ifs with hnk
             · simp [hnk]
             · exact (ENNReal.inv_le_inv' le_add_self).trans
                 (le_add_of_nonneg_left (by positivity)) },
   fun i hik ↦ by simp [hik]⟩

@[simp]
theorem probRecOp_apply_lt (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (v : ℕ+ → ℕ+ → ℝ)
    (f : Metric.ComplexitySpace.probRecSubspace k c) {n : ℕ+} (hn : n < k) :
    (probRecOp k c hc h v f : Metric.ComplexitySpace) n = ENNReal.ofReal (c n) := by
  simp [probRecOp, hn]

theorem probRecOp_apply_ge (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (v : ℕ+ → ℕ+ → ℝ)
    (f : Metric.ComplexitySpace.probRecSubspace k c) {n : ℕ+} (hn : k ≤ n) :
    (probRecOp k c hc h v f : Metric.ComplexitySpace) n =
      (∑ i ∈ Finset.Ico (1 : ℕ+) n,
        ENNReal.ofReal (v i n) * (f : Metric.ComplexitySpace) i) + h n := by
  dsimp only [probRecOp, Metric.ComplexitySpace.coe_mk]
  rw [ite_eq_right (not_lt.mpr hn)]

/-- Fixed-point characterization for `probRecOp`: $f \in \mathcal{C}_{c_1, \dots, c_{k-1}}$ is
a fixed point of `probRecOp` if and only if $f$ satisfies the probabilistic divide-and-conquer
recurrence `\label{probabilistic}` for all $n \ge k$ (alongside $f(i) = c_i$ for $1 \le i < k$).
-/
theorem mem_fixedPoints_probRecOp_iff (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (v : ℕ+ → ℕ+ → ℝ)
    (f : Metric.ComplexitySpace.probRecSubspace k c) :
    f ∈ Function.fixedPoints (probRecOp k c hc h v) ↔
      ∀ n : ℕ+, k ≤ n →
        (f : Metric.ComplexitySpace) n =
          (∑ i ∈ Finset.Ico (1 : ℕ+) n,
            ENNReal.ofReal (v i n) * (f : Metric.ComplexitySpace) i) + h n := by
  rw [Function.mem_fixedPoints_iff, Subtype.ext_iff, DFunLike.ext_iff]
  constructor
  · intro hfix n hn
    simpa only [probRecOp_apply_ge k c hc h v f hn] using (hfix n).symm
  · intro hrec n
    rcases lt_or_ge n k with hnk | hkn
    · rw [probRecOp_apply_lt k c hc h v f hnk, f.2 n hnk]
    · rw [probRecOp_apply_ge k c hc h v f hkn, hrec n hkn]

/-- Part 1 of Theorem `R`: $(\mathcal{C}_{c_1, \dots, c_{k-1}}, d_{\mathcal{C}})$ is left Smyth
complete. -/
theorem probRecSubspace_leftSmythComplete (k : ℕ+) (c : ℕ+ → ℝ) :
    Metric.IsLeftSmythComplete
      (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
        (Metric.ComplexitySpace.probRecSubspace k c)) :=
  Metric.ComplexitySpace.isLeftSmythComplete_restrict_of_isClosed
    (Metric.ComplexitySpace.isClosed_probRecSubspace k c)

/-- Part 2(a) of Theorem `R`: `probRecOp` is monotone on
$(\mathcal{C}_{c_1, \dots, c_{k-1}}, \preceq_{d_{\mathcal{C}}})$. -/
theorem probRecOp_monotone (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (v : ℕ+ → ℕ+ → ℝ) :
    Monotone (probRecOp k c hc h v) := by
  intro f g hfg n
  rcases lt_or_ge n k with hnk | hkn
  · simp [probRecOp_apply_lt, hnk]
  · rw [probRecOp_apply_ge k c hc h v f hkn, probRecOp_apply_ge k c hc h v g hkn]
    refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) (h n)
    exact mul_le_mul_of_nonneg_left (hfg i) (by positivity)

/-- Lower bound property (line 935): $g_h \preceq_{d_{\mathcal{C}}} \Phi_T(f)$ for all
$f \in \mathcal{C}_{c_1, \dots, c_{k-1}}$. -/
theorem probRecBase_le_probRecOp (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (v : ℕ+ → ℕ+ → ℝ)
    (f : Metric.ComplexitySpace.probRecSubspace k c) :
    probRecBase k c hc h ≤ probRecOp k c hc h v f := by
  intro n
  rcases lt_or_ge n k with hnk | hkn
  · simp [hnk]
  · rw [probRecBase_apply_ge k c hc h hkn, probRecOp_apply_ge k c hc h v f hkn]
    exact le_add_self

private lemma probRecBase_le_probRecOp_of_two_le (k : ℕ+) (hk : 2 ≤ k)
    (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (v : ℕ+ → ℕ+ → ℝ)
    (f : Metric.ComplexitySpace.probRecSubspace k c) :
    probRecBase k c hc h ≤ probRecOp k c hc h v f := by
  intro n
  rcases eq_or_lt_of_le (one_le : 1 ≤ n) with rfl | _
  · have h1k : (1 : ℕ+) < k := hk
    rw [probRecBase_apply_lt k c hc h h1k, probRecOp_apply_lt k c hc h v f h1k]
  · rcases lt_or_ge n k with hnk | hkn
    · rw [probRecBase_apply_lt k c hc h hnk, probRecOp_apply_lt k c hc h v f hnk]
    · rw [probRecBase_apply_ge k c hc h hkn, probRecOp_apply_ge k c hc h v f hkn]
      exact le_add_self

private lemma probRecOp_iterate_ne_top (k : ℕ+) (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤) (v : ℕ+ → ℕ+ → ℝ) :
    ∀ (m : ℕ) (n : ℕ+),
      (((probRecOp k c hc h v)^[m] (probRecBase k c hc h) :
        Metric.ComplexitySpace.probRecSubspace k c) : Metric.ComplexitySpace) n ≠ ⊤ := by
  intro m
  induction m with
  | zero =>
    intro n
    rcases lt_or_ge n k with hnk | hkn
    · rw [Function.iterate_zero_apply, probRecBase_apply_lt k c hc h hnk]
      exact ENNReal.ofReal_ne_top
    · rw [Function.iterate_zero_apply, probRecBase_apply_ge k c hc h hkn]
      exact hh n
  | succ j ih =>
    intro n
    rw [Function.iterate_succ_apply']
    rcases lt_or_ge n k with hnk | hkn
    · rw [probRecOp_apply_lt k c hc h v _ hnk]
      exact ENNReal.ofReal_ne_top
    · rw [probRecOp_apply_ge k c hc h v _ hkn]
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun i _ ↦ ?_, hh n⟩
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih i)

private lemma probRecOp_iterate_stabilize (k : ℕ+) (c : ℕ+ → ℝ)
    (hc : ∀ i : ℕ+, i < k → 0 < c i) (h : Metric.ComplexitySpace) (v : ℕ+ → ℕ+ → ℝ) :
    ∀ (n : ℕ+) (m : ℕ), (n : ℕ) ≤ m →
      (((probRecOp k c hc h v)^[m] (probRecBase k c hc h) :
        Metric.ComplexitySpace.probRecSubspace k c) : Metric.ComplexitySpace) n =
        (((probRecOp k c hc h v)^[(n : ℕ)] (probRecBase k c hc h) :
          Metric.ComplexitySpace.probRecSubspace k c) : Metric.ComplexitySpace) n := by
  suffices hnat : ∀ (N : ℕ) (hN : 0 < N) (m : ℕ), N ≤ m →
      (((probRecOp k c hc h v)^[m] (probRecBase k c hc h) :
        Metric.ComplexitySpace.probRecSubspace k c) : Metric.ComplexitySpace) ⟨N, hN⟩ =
        (((probRecOp k c hc h v)^[N] (probRecBase k c hc h) :
          Metric.ComplexitySpace.probRecSubspace k c) : Metric.ComplexitySpace) ⟨N, hN⟩ from
    fun n m hnm ↦ hnat n.1 n.2 m hnm
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN m hNm
    obtain ⟨m', rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le hN hNm))
    obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
    have hN'_lt : N' < N := by omega
    have hN'_le_m' : N' ≤ m' := by omega
    let n : ℕ+ := ⟨N, hN⟩
    have h_iter_n : (probRecOp k c hc h v)^[N] (probRecBase k c hc h) =
        probRecOp k c hc h v ((probRecOp k c hc h v)^[N'] (probRecBase k c hc h)) := by
      rw [hN', Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply', h_iter_n]
    rcases lt_or_ge n k with hnk | hkn
    · rw [probRecOp_apply_lt k c hc h v _ hnk, probRecOp_apply_lt k c hc h v _ hnk]
    · rw [probRecOp_apply_ge k c hc h v _ hkn, probRecOp_apply_ge k c hc h v _ hkn]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      congr 1
      have hin : (i : ℕ) < N := (Finset.mem_Ico.mp hi).2
      have hi_le_m' : (i : ℕ) ≤ m' := by omega
      have hi_le_N' : (i : ℕ) ≤ N' := by omega
      have heq1 := ih i.1 hin i.2 m' hi_le_m'
      have heq2 := ih i.1 hin i.2 N' hi_le_N'
      have hi_eta : (⟨i.1, i.2⟩ : ℕ+) = i := rfl
      rw [hi_eta] at heq1 heq2
      exact heq1.trans heq2.symm

/-- Orbital order continuity of `probRecOp` at `probRecBase k c hc h` (lines 938–947). -/
theorem probRecOp_isOrbitallyOrderContinuousAt (k : ℕ+) (hk : 2 ≤ k)
    (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    (v : ℕ+ → ℕ+ → ℝ) (hv : ∀ i n : ℕ+, 0 < v i n)
    (K : ℝ) (hK : 0 < K)
    (hvK : ∀ n : ℕ+, k ≤ n → (∑ i ∈ Finset.Ico (1 : ℕ+) n, v i n) ≤ K) :
    IsOrbitallyOrderContinuousAt (probRecOp k c hc h v) (probRecBase k c hc h) := by
  let Φ := probRecOp k c hc h v
  let g₀ := probRecBase k c hc h
  let u : ℕ → Metric.ComplexitySpace.probRecSubspace k c := fun m ↦ Φ^[m] g₀
  have hmono_Φ : Monotone Φ := probRecOp_monotone k c hc h v
  have hg₀ : g₀ ≤ Φ g₀ := probRecBase_le_probRecOp_of_two_le k hk c hc h v g₀
  obtain ⟨fStar, hfStar_tend, hfStar_ub⟩ :=
    prop_useful (probRecSubspace_leftSmythComplete k c) hmono_Φ hg₀
  let dR := Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
    (Metric.ComplexitySpace.probRecSubspace k c)
  have hmono_fwd : Monotone fun m ↦ Metric.toForwardZeroDist dR (u m) := fun m₁ m₂ hm ↦
    (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso _).symm.monotone
      (hmono_Φ.monotone_iterate_of_le_map hg₀ hm)
  have hlub_fStar : IsLUB (Set.range u) fStar := by
    change IsLUB
      (Set.range
        (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso
          (Metric.ComplexitySpace.probRecSubspace k c) ∘
          fun m ↦ Metric.toForwardZeroDist dR (u m)))
      (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso
        (Metric.ComplexitySpace.probRecSubspace k c)
        (Metric.toForwardZeroDist dR fStar))
    rw [Set.range_comp]
    exact (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso _).isLUB_image.mpr
      (Metric.isLUB_of_tendsto_symmetrizeDist_of_monotone hmono_fwd hfStar_tend)
  have h_eq_stabilize : ∀ n : ℕ+,
      (fStar : Metric.ComplexitySpace) n = (u (n : ℕ) : Metric.ComplexitySpace) n := fun n ↦ by
    have htend_eval : Filter.Tendsto (fun m : ℕ ↦ (u m : Metric.ComplexitySpace) n)
        Filter.atTop (nhds ((fStar : Metric.ComplexitySpace) n)) := by
      have hsymm : Filter.Tendsto (fun m : ℕ ↦ (u m : Metric.ComplexitySpace)) Filter.atTop
          (@nhds Metric.ComplexitySpace
            (Metric.weakMetricTopology (Metric.symmetrizeDist Metric.ComplexitySpace.dist))
            (fStar : Metric.ComplexitySpace)) :=
        (Metric.tendsto_nhds_weakMetricTopology_iff
          (Metric.isQuasiPseudometric_symmetrizeDist
            (Metric.IsT0QuasiMetric.isQuasiPseudometric (d := Metric.ComplexitySpace.dist)))).mpr
          ((Metric.tendsto_nhds_weakMetricTopology_iff
            (Metric.isQuasiPseudometric_symmetrizeDist
              (Metric.IsT0QuasiMetric.isQuasiPseudometric (d := dR)))).mp hfStar_tend)
      exact Metric.ComplexitySpace.tendsto_eval_of_tendsto_symmetrizeDist hsymm n
    have htend_const : Filter.Tendsto (fun m : ℕ ↦ (u m : Metric.ComplexitySpace) n)
        Filter.atTop (nhds ((u (n : ℕ) : Metric.ComplexitySpace) n)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨(n : ℕ), fun m hm ↦
          (probRecOp_iterate_stabilize k c hc h v n m hm).symm⟩)
    exact tendsto_nhds_unique htend_eval htend_const
  have hfStar_ne_top : ∀ n : ℕ+, (fStar : Metric.ComplexitySpace) n ≠ ⊤ := fun n ↦ by
    rw [h_eq_stabilize n]
    exact probRecOp_iterate_ne_top k c hc h hh v (n : ℕ) n
  have hΦfStar_le : Φ fStar ≤ fStar := by
    intro n
    rcases lt_or_ge n k with hnk | hkn
    · rw [probRecOp_apply_lt k c hc h v fStar hnk, fStar.2 n hnk]
    · have hΦn_ne_top : (Φ fStar : Metric.ComplexitySpace) n ≠ ⊤ := by
        rw [probRecOp_apply_ge k c hc h v fStar hkn]
        exact ENNReal.add_ne_top.mpr
          ⟨ENNReal.sum_ne_top.mpr fun i _ ↦
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfStar_ne_top i), hh n⟩
      rw [← ENNReal.toReal_le_toReal hΦn_ne_top (hfStar_ne_top n)]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let m := (n : ℕ)
      have hcoord_le : ∀ i ∈ Finset.Ico (1 : ℕ+) n,
          ((fStar : Metric.ComplexitySpace) i).toReal ≤
            ((u m : Metric.ComplexitySpace) i).toReal + ε / K := fun i hi ↦ by
        have him : (i : ℕ) ≤ m := le_of_lt (Finset.mem_Ico.mp hi).2
        have heq_i : (fStar : Metric.ComplexitySpace) i = (u m : Metric.ComplexitySpace) i :=
          (h_eq_stabilize i).trans (probRecOp_iterate_stabilize k c hc h v i m him).symm
        rw [heq_i]
        exact le_add_of_nonneg_right (div_pos hε hK).le
      have hΦ_eq : ((Φ fStar : Metric.ComplexitySpace) n).toReal =
          (∑ i ∈ Finset.Ico (1 : ℕ+) n,
            v i n * ((fStar : Metric.ComplexitySpace) i).toReal) + (h n).toReal := by
        rw [probRecOp_apply_ge k c hc h v fStar hkn,
          ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun i _ ↦
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfStar_ne_top i)) (hh n),
          ENNReal.toReal_sum fun i _ ↦
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfStar_ne_top i)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hv i n).le]
      have hum1_eq : ((u (m + 1) : Metric.ComplexitySpace) n).toReal =
          (∑ i ∈ Finset.Ico (1 : ℕ+) n,
            v i n * ((u m : Metric.ComplexitySpace) i).toReal) + (h n).toReal := by
        have hum_succ : u (m + 1) = Φ (u m) := Function.iterate_succ_apply' Φ m g₀
        rw [hum_succ, probRecOp_apply_ge k c hc h v (u m) hkn,
          ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun i _ ↦
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (probRecOp_iterate_ne_top k c hc h hh v m i)) (hh n),
          ENNReal.toReal_sum fun i _ ↦
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (probRecOp_iterate_ne_top k c hc h hh v m i)]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hv i n).le]
      have hum1_le : ((u (m + 1) : Metric.ComplexitySpace) n).toReal ≤
          ((fStar : Metric.ComplexitySpace) n).toReal :=
        ENNReal.toReal_mono (hfStar_ne_top n) (hfStar_ub ⟨m + 1, rfl⟩ n)
      calc ((Φ fStar : Metric.ComplexitySpace) n).toReal
          = (∑ i ∈ Finset.Ico (1 : ℕ+) n,
              v i n * ((fStar : Metric.ComplexitySpace) i).toReal) + (h n).toReal := hΦ_eq
        _ ≤ (∑ i ∈ Finset.Ico (1 : ℕ+) n,
              v i n * (((u m : Metric.ComplexitySpace) i).toReal + ε / K)) + (h n).toReal := by
            refine add_le_add_left (Finset.sum_le_sum fun i hi ↦ ?_) ((h n).toReal)
            exact mul_le_mul_of_nonneg_left (hcoord_le i hi) (hv i n).le
        _ = ((∑ i ∈ Finset.Ico (1 : ℕ+) n,
              v i n * ((u m : Metric.ComplexitySpace) i).toReal) + (h n).toReal) +
              (∑ i ∈ Finset.Ico (1 : ℕ+) n, v i n) * (ε / K) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            ring
        _ ≤ ((fStar : Metric.ComplexitySpace) n).toReal + K * (ε / K) := by
            refine add_le_add (hum1_eq ▸ hum1_le) ?_
            exact mul_le_mul_of_nonneg_right (hvK n hkn) (div_pos hε hK).le
        _ = ((fStar : Metric.ComplexitySpace) n).toReal + ε := by
            rw [mul_div_cancel₀ ε hK.ne']
        _ = ((fStar : Metric.ComplexitySpace) n).toReal + ε := rfl
  have hlub_shifted : IsLUB (Set.range fun m : ℕ ↦ Φ^[m + 1] g₀) (Φ fStar) := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨m, rfl⟩
      change Φ^[m + 1] g₀ ≤ Φ fStar
      rw [Function.iterate_succ_apply']
      exact hmono_Φ (hfStar_ub ⟨m, rfl⟩)
    · refine hΦfStar_le.trans (hlub_fStar.2 ?_)
      rintro _ ⟨m, rfl⟩
      cases m with
      | zero => exact hg₀.trans (hb ⟨0, rfl⟩)
      | succ j => exact hb ⟨j, rfl⟩
  intro w hw
  have hw_eq : w = fStar := hw.unique hlub_fStar
  rw [hw_eq]
  exact hlub_shifted

private lemma probRecOp_fixedPoint_ne_top (k : ℕ+) (c : ℕ+ → ℝ)
    (hc : ∀ i : ℕ+, i < k → 0 < c i) (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    (v : ℕ+ → ℕ+ → ℝ) {fStar : Metric.ComplexitySpace.probRecSubspace k c}
    (hfStar : fStar ∈ Function.fixedPoints (probRecOp k c hc h v)) :
    ∀ n : ℕ+, (fStar : Metric.ComplexitySpace) n ≠ ⊤ := by
  have hrec := (mem_fixedPoints_probRecOp_iff k c hc h v fStar).mp hfStar
  suffices hnat : ∀ m : ℕ, (hm : 0 < m) → (fStar : Metric.ComplexitySpace) ⟨m, hm⟩ ≠ ⊤ from
    fun n ↦ hnat n.1 n.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let x : ℕ+ := ⟨m, hm⟩
    rcases lt_or_ge x k with hxk | hkx
    · rw [fStar.2 x hxk]
      exact ENNReal.ofReal_ne_top
    · change (fStar : Metric.ComplexitySpace) x ≠ ⊤
      rw [hrec x hkx]
      refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun i hi ↦ ?_, hh x⟩
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ih i.1 (Finset.mem_Ico.mp hi).2 i.2)

/-- Unification of Theorem `R` under `compTech` and `compTech2` (lines 952–953): if
$f \in \mathcal{C}_{c_1, \dots, c_{k-1}}$ satisfies $\Phi_T(f) \preceq_{d_{\mathcal{C}}} f$,
then $g_h \preceq_{d_{\mathcal{C}}} \Phi_T(f) \preceq_{d_{\mathcal{C}}} f$, so `compTech2`
yields a fixed point $f^\star \in \mathcal{C}_{c_1, \dots, c_{k-1}}$ with
$f^\star \in \Omega(g_h) \cap \mathcal{O}(f)$. -/
theorem probRecOp_from_compTech (k : ℕ+) (hk : 2 ≤ k)
    (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    (v : ℕ+ → ℕ+ → ℝ) (hv : ∀ i n : ℕ+, 0 < v i n)
    (K : ℝ) (hK : 0 < K)
    (hvK : ∀ n : ℕ+, k ≤ n → (∑ i ∈ Finset.Ico (1 : ℕ+) n, v i n) ≤ K)
    {f : Metric.ComplexitySpace.probRecSubspace k c}
    (hf : probRecOp k c hc h v f ≤ f) :
    ∃ fStar ∈ Function.fixedPoints (probRecOp k c hc h v),
      Metric.ComplexitySpace.IsBigOmega (fStar : Metric.ComplexitySpace)
          (probRecBase k c hc h : Metric.ComplexitySpace) ∧
        Metric.ComplexitySpace.IsBigO (fStar : Metric.ComplexitySpace)
          (f : Metric.ComplexitySpace) := by
  let g₀ := probRecBase k c hc h
  have hg₀ : g₀ ≤ probRecOp k c hc h v g₀ :=
    probRecBase_le_probRecOp_of_two_le k hk c hc h v g₀
  have hgf : g₀ ≤ f := (probRecBase_le_probRecOp_of_two_le k hk c hc h v f).trans hf
  exact compTech2 (Metric.ComplexitySpace.isClosed_probRecSubspace k c)
    (probRecOp_monotone k c hc h v) hg₀
    (probRecOp_isOrbitallyOrderContinuousAt k hk c hc h hh v hv K hK hvK)
    hgf hf

/-- Part 2(b) of Theorem `R`: `probRecOp` admits a unique fixed point
$f_T \in \mathcal{C}_{c_1, \dots, c_{k-1}}$, so $\mathrm{Fix}(\Phi_T) = \{f_T\}$ and $f_T$ is
the unique solution to `\label{probabilistic}`. -/
theorem probRecOp_existsUnique_fixedPoint (k : ℕ+) (hk : 2 ≤ k)
    (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    (v : ℕ+ → ℕ+ → ℝ) (hv : ∀ i n : ℕ+, 0 < v i n)
    (K : ℝ) (hK : 0 < K)
    (hvK : ∀ n : ℕ+, k ≤ n → (∑ i ∈ Finset.Ico (1 : ℕ+) n, v i n) ≤ K) :
    ∃! fT : Metric.ComplexitySpace.probRecSubspace k c,
      fT ∈ Function.fixedPoints (probRecOp k c hc h v) ∧
        ∀ n : ℕ+, (fT : Metric.ComplexitySpace) n ≠ ⊤ := by
  have hR_closed := Metric.ComplexitySpace.isClosed_probRecSubspace k c
  let _ : Order.IsSeqChainComplete (Metric.ComplexitySpace.probRecSubspace k c) :=
    Metric.ComplexitySpace.isSeqChainComplete_of_isClosed hR_closed
  obtain ⟨fT, hfT, _, _, _, _⟩ := monotdcpo_witness
    (probRecOp_monotone k c hc h v)
    (probRecBase_le_probRecOp_of_two_le k hk c hc h v (probRecBase k c hc h))
    (probRecOp_isOrbitallyOrderContinuousAt k hk c hc h hh v hv K hK hvK)
  have huniq_raw : ∀ f₁ f₂ : Metric.ComplexitySpace.probRecSubspace k c,
      f₁ ∈ Function.fixedPoints (probRecOp k c hc h v) →
      f₂ ∈ Function.fixedPoints (probRecOp k c hc h v) → f₁ = f₂ := by
    intro f₁ f₂ hf₁ hf₂
    have hrec₁ := (mem_fixedPoints_probRecOp_iff k c hc h v f₁).mp hf₁
    have hrec₂ := (mem_fixedPoints_probRecOp_iff k c hc h v f₂).mp hf₂
    ext n
    suffices hnat : ∀ m : ℕ, (hm : 0 < m) →
        (f₁ : Metric.ComplexitySpace) ⟨m, hm⟩ = (f₂ : Metric.ComplexitySpace) ⟨m, hm⟩ from
      hnat n.1 n.2
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let x : ℕ+ := ⟨m, hm⟩
      rcases lt_or_ge x k with hxk | hkx
      · rw [f₁.2 x hxk, f₂.2 x hxk]
      · change (f₁ : Metric.ComplexitySpace) x = (f₂ : Metric.ComplexitySpace) x
        rw [hrec₁ x hkx, hrec₂ x hkx]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        congr 1
        exact ih i.1 (Finset.mem_Ico.mp hi).2 i.2
  exact ⟨fT, ⟨hfT, probRecOp_fixedPoint_ne_top k c hc h hh v hfT⟩,
    fun y hy ↦ huniq_raw y fT hy.1 hfT⟩

/-- Part 3 of Theorem `R`: if $f \in \mathcal{C}_{c_1, \dots, c_{k-1}}$ satisfies
$\Phi_T(f) \preceq_{d_{\mathcal{C}}} f$, then $f_T \in \mathcal{O}(f)$. -/
theorem probRecOp_isBigO (k : ℕ+) (hk : 2 ≤ k)
    (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    (v : ℕ+ → ℕ+ → ℝ) (hv : ∀ i n : ℕ+, 0 < v i n)
    (K : ℝ) (hK : 0 < K)
    (hvK : ∀ n : ℕ+, k ≤ n → (∑ i ∈ Finset.Ico (1 : ℕ+) n, v i n) ≤ K)
    {fT f : Metric.ComplexitySpace.probRecSubspace k c}
    (hfT : fT ∈ Function.fixedPoints (probRecOp k c hc h v))
    (hf : probRecOp k c hc h v f ≤ f) :
    Metric.ComplexitySpace.IsBigO (fT : Metric.ComplexitySpace) (f : Metric.ComplexitySpace) := by
  obtain ⟨fStar, hfStar, _, hO⟩ :=
    probRecOp_from_compTech k hk c hc h hh v hv K hK hvK hf
  obtain ⟨_, _, huniq⟩ :=
    probRecOp_existsUnique_fixedPoint k hk c hc h hh v hv K hK hvK
  have heq : fT = fStar :=
    (huniq fT ⟨hfT, probRecOp_fixedPoint_ne_top k c hc h hh v hfT⟩).trans
      (huniq fStar ⟨hfStar, probRecOp_fixedPoint_ne_top k c hc h hh v hfStar⟩).symm
  rwa [heq]

/-- Combined statement of Theorem `R` for probabilistic divide-and-conquer
recurrences: left Smyth completeness of $\mathcal{C}_{c_1, \dots, c_{k-1}}$, monotonicity and
unique fixed point $f_T$ with $\mathrm{Fix}(\Phi_T) = \{f_T\}$, and asymptotic upper bound
$f_T \in \mathcal{O}(f)$ from any post-fixed point $\Phi_T(f) \preceq_{d_{\mathcal{C}}} f$. -/
theorem probRec_theoremR (k : ℕ+) (hk : 2 ≤ k)
    (c : ℕ+ → ℝ) (hc : ∀ i : ℕ+, i < k → 0 < c i)
    (h : Metric.ComplexitySpace) (hh : ∀ n : ℕ+, h n ≠ ⊤)
    (v : ℕ+ → ℕ+ → ℝ) (hv : ∀ i n : ℕ+, 0 < v i n)
    (K : ℝ) (hK : 0 < K)
    (hvK : ∀ n : ℕ+, k ≤ n → (∑ i ∈ Finset.Ico (1 : ℕ+) n, v i n) ≤ K) :
    Metric.IsLeftSmythComplete
        (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist
          (Metric.ComplexitySpace.probRecSubspace k c)) ∧
      Monotone (probRecOp k c hc h v) ∧
      ∃! fT : Metric.ComplexitySpace.probRecSubspace k c,
        Function.fixedPoints (probRecOp k c hc h v) = {fT} ∧
          (∀ n : ℕ+, (fT : Metric.ComplexitySpace) n ≠ ⊤) ∧
          (∀ f : Metric.ComplexitySpace.probRecSubspace k c,
            probRecOp k c hc h v f ≤ f →
            Metric.ComplexitySpace.IsBigO
              (fT : Metric.ComplexitySpace) (f : Metric.ComplexitySpace)) := by
  refine ⟨probRecSubspace_leftSmythComplete k c, probRecOp_monotone k c hc h v, ?_⟩
  obtain ⟨fT, ⟨hfT, hfin⟩, huniq⟩ :=
    probRecOp_existsUnique_fixedPoint k hk c hc h hh v hv K hK hvK
  have hsing : Function.fixedPoints (probRecOp k c hc h v) = {fT} := by
    ext y
    rw [Set.mem_singleton_iff]
    exact ⟨fun hy ↦ huniq y ⟨hy, probRecOp_fixedPoint_ne_top k c hc h hh v hy⟩,
      fun hy ↦ hy ▸ hfT⟩
  refine ⟨fT, ⟨hsing, hfin, fun f hf ↦
    probRecOp_isBigO k hk c hc h hh v hv K hK hvK hfT hf⟩, fun y hy ↦ ?_⟩
  have hy_mem : y ∈ Function.fixedPoints (probRecOp k c hc h v) := by
    rw [hy.1]
    exact Set.mem_singleton y
  exact huniq y ⟨hy_mem, hy.2.1⟩

private lemma sum_Ico_one_nat (m : ℕ) :
    (∑ i ∈ Finset.Ico 1 m, (i : ℝ)) ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
    · simp
    · have h1j : 1 ≤ j := hj
      rw [Finset.sum_Ico_succ_top h1j]
      simp only [Nat.cast_succ]
      linarith

/-- Non-vacuity benchmark for Theorem `R`: for $k = 2$, $c_1 = 1$, $v_i(n) = 1 / n$ (satisfying
$0 < v_i(n)$ and $\sum_{i=1}^{n-1} v_i(n) = (n - 1) / n \le 1 = K$), and $h(n) = 1$, the linear
function $f(n) = n \in \mathcal{C}_1$ satisfies $\Phi_T(f) \preceq_{d_{\mathcal{C}}} f$, yielding
$f_T \in \mathcal{O}(n)$. -/
theorem probRec_benchmark :
    ∃ fT : Metric.ComplexitySpace.probRecSubspace 2 (fun _ : ℕ+ ↦ (1 : ℝ)),
      Function.fixedPoints
          (probRecOp 2 (fun _ : ℕ+ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one)
            (Metric.ComplexitySpace.const 1 zero_lt_one)
            (fun (_ : ℕ+) (n : ℕ+) ↦ (1 : ℝ) / (n : ℝ))) = {fT} ∧
        Metric.ComplexitySpace.IsBigO (fT : Metric.ComplexitySpace)
          (Metric.ComplexitySpace.ofLowerBound (fun n : ℕ+ ↦ ENNReal.ofReal (n : ℝ))
            1 zero_lt_one fun n ↦
              ENNReal.ofReal_le_ofReal (by exact_mod_cast (one_le : 1 ≤ n))) := by
  let c : ℕ+ → ℝ := fun _ ↦ 1
  have hc : ∀ i : ℕ+, i < 2 → 0 < c i := fun _ _ ↦ zero_lt_one
  let v : ℕ+ → ℕ+ → ℝ := fun _ n ↦ 1 / (n : ℝ)
  have hv : ∀ i n : ℕ+, 0 < v i n := fun _ n ↦ by positivity
  have hvK : ∀ n : ℕ+, 2 ≤ n → (∑ i ∈ Finset.Ico (1 : ℕ+) n, v i n) ≤ 1 := fun n _ ↦ by
    simp only [v, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.Ico (1 : ℕ+) n).card ≤ (n : ℕ) := by
      have himg : (Finset.Ico (1 : ℕ+) n).image PNat.val ⊆ Finset.Ico 1 (n : ℕ) := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2⟩
      have hcard_eq : (Finset.Ico (1 : ℕ+) n).card =
          ((Finset.Ico (1 : ℕ+) n).image PNat.val).card :=
        (Finset.card_image_of_injective _ PNat.coe_injective).symm
      rw [hcard_eq]
      exact (Finset.card_le_card himg).trans (by simp)
    have hcard_real : ((Finset.Ico (1 : ℕ+) n).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [mul_one_div, div_le_one hn_pos]
    exact hcard_real
  obtain ⟨_, _, fT, ⟨hsing, _, hO⟩, _⟩ := probRec_theoremR
    2 le_rfl c hc (Metric.ComplexitySpace.const 1 zero_lt_one) (fun _ ↦ ENNReal.ofReal_ne_top)
    v hv 1 zero_lt_one hvK
  let upperFun : Metric.ComplexitySpace :=
    Metric.ComplexitySpace.ofLowerBound (fun n : ℕ+ ↦ ENNReal.ofReal (n : ℝ))
      1 zero_lt_one fun n ↦ ENNReal.ofReal_le_ofReal (by exact_mod_cast (one_le : 1 ≤ n))
  let upper : Metric.ComplexitySpace.probRecSubspace 2 c :=
    ⟨upperFun, fun i hi ↦ by
      have hi1 : i = 1 := le_antisymm (PNat.lt_add_one_iff.mp hi) one_le
      subst hi1
      simp [upperFun, c]⟩
  refine ⟨fT, hsing, hO upper fun n ↦ ?_⟩
  rcases lt_or_ge n 2 with hn2 | h2n
  · have hn1 : n = 1 := le_antisymm (PNat.lt_add_one_iff.mp hn2) one_le
    subst hn1
    simp [upper, upperFun, c]
  · rw [probRecOp_apply_ge 2 c hc (Metric.ComplexitySpace.const 1 zero_lt_one) v upper h2n]
    simp only [upper, upperFun, Metric.ComplexitySpace.ofLowerBound_apply,
      Metric.ComplexitySpace.const_apply, v]
    have hsum_eq :
        (∑ i ∈ Finset.Ico (1 : ℕ+) n,
          ENNReal.ofReal ((1 : ℝ) / (n : ℝ)) * ENNReal.ofReal (i : ℝ)) =
          ENNReal.ofReal (∑ i ∈ Finset.Ico (1 : ℕ+) n, ((1 : ℝ) / (n : ℝ)) * (i : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity)]
    rw [hsum_eq, ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_nat :
        (∑ i ∈ Finset.Ico (1 : ℕ+) n, ((1 : ℝ) / (n : ℝ)) * (i : ℝ)) ≤
          ((n : ℝ) - 1) / 2 := by
      rw [← Finset.mul_sum]
      have himg : (∑ i ∈ Finset.Ico (1 : ℕ+) n, (i : ℝ)) =
          ∑ i ∈ Finset.Ico 1 (n : ℕ), (i : ℝ) := by
        refine Finset.sum_bij (fun i _ ↦ (i : ℕ))
          (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2⟩)
          (fun i₁ i₂ _ _ h ↦ PNat.eq h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_Ico.mp hi).1⟩,
            Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, (Finset.mem_Ico.mp hi).2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [himg]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc ((1 : ℝ) / (n : ℝ)) * ∑ i ∈ Finset.Ico 1 (n : ℕ), (i : ℝ)
          ≤ ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
            mul_le_mul_of_nonneg_left (sum_Ico_one_nat (n : ℕ)) (by positivity)
        _ = ((n : ℝ) - 1) / 2 := by field_simp
    have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
    linarith

/-- Derivation of `prop_useful` (least upper bound and $\tau(d_{\mathcal{C}}^s)$-limit of
monotone iterates in a left Smyth complete subspace $R \subseteq \mathcal{C}$) directly from
`prop_completeness`, `prop_usefullemma`, and `lemma_least` (line 956). -/
theorem prop_useful_from_completeness {R : Set Metric.ComplexitySpace}
    (hR : Metric.IsLeftSmythComplete (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R))
    {Φ : R → R} (hΦ : Monotone Φ) {g : R} (hg : g ≤ Φ g) :
    ∃ f : R,
      Filter.Tendsto (fun n : ℕ ↦ Φ^[n] g) Filter.atTop
        (@nhds R (Metric.weakMetricTopology
          (Metric.symmetrizeDist (Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R)))
          f) ∧
      IsLUB (Set.range fun n : ℕ ↦ Φ^[n] g) f := by
  let dR := Metric.restrictQuasiMetric Metric.ComplexitySpace.dist R
  have _ : Metric.IsSpecChainComplete dR := prop_completeness (Or.inl hR)
  have _ : Order.IsSeqChainComplete (Metric.ForwardZeroDist dR) := prop_usefullemma
  have hmono_fwd : Monotone fun n : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[n] g) := fun m n hmn ↦
    (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).symm.monotone
      (hΦ.monotone_iterate_of_le_map hg hmn)
  obtain ⟨f, hf⟩ := Metric.IsSpecChainComplete.exists_tendsto_of_monotone
    (fun n : ℕ ↦ Φ^[n] g) hmono_fwd
  have hlub_fwd : IsLUB (Set.range fun n : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[n] g))
      (Metric.toForwardZeroDist dR f) :=
    lemma_least hmono_fwd hf
  have hlub_R : IsLUB (Set.range fun n : ℕ ↦ Φ^[n] g) f := by
    change IsLUB
      (Set.range
        (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R ∘
          fun n : ℕ ↦ Metric.toForwardZeroDist dR (Φ^[n] g)))
      (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R (Metric.toForwardZeroDist dR f))
    rw [Set.range_comp]
    exact (Metric.ComplexitySpace.forwardZeroDistRestrictOrderIso R).isLUB_image.mpr hlub_fwd
  exact ⟨f, hf, hlub_R⟩

end ProbabilisticRecurrence

end Papers.arxiv_2401_13400
