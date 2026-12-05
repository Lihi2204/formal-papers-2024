module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.PiLex
public import Papers.arxiv_2405_19071.MixturesAndModels
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of Discretized Lower Bounds for Online Bin Stretching

This module formalizes under standard Lean axioms the convergence theorem of Lhomme, Catusse, and
Brauner (`arXiv:2405.19071v1`) showing that the randomized minimax lower bounds on discretized
instances converge along dyadic granularities `g = 2 ^ k` to the exact randomized competitive value
of the continuous online bin stretching game.

## Main declarations

* `Papers.arxiv_2405_19071.sublim`, `Papers.arxiv_2405_19071.IsCompact.sublim_inter_nonempty`,
  `Papers.arxiv_2405_19071.IsCompact.sublim_nonempty`,
  `Papers.arxiv_2405_19071.isClosed_sublim`,
  `Papers.arxiv_2405_19071.IsCompact.isCompact_sublim`, `Papers.arxiv_2405_19071.SimplexBlock`,
  `Papers.arxiv_2405_19071.isCompact_simplexBlock`,
  `Papers.arxiv_2405_19071.IsCompact.exists_isLeast_piLex`: sublimits, Bolzano–Weierstrass
  nonemptiness and compactness, simplex products, and lexicographic minima on `Fin N → ℝ`.
* `Papers.arxiv_2405_19071.PosDiscretizedInstances`,
  `Papers.arxiv_2405_19071.PosDiscretizedInstances_finite`,
  `Papers.arxiv_2405_19071.randGameValue_restrict_posDiscretized_eq_discretized`,
  `Papers.arxiv_2405_19071.discretizedInstances_dyadic_mono`,
  `Papers.arxiv_2405_19071.dyadicGameValue_mono`: finite strictly positive `k / g` instances,
  game-value equivalence with nonnegative `k / g` instances, and dyadic monotonicity.
* `Papers.arxiv_2405_19071.DyadicInstances`, `Papers.arxiv_2405_19071.diagBehavioralAlg`,
  `Papers.arxiv_2405_19071.partialExpectedPayoff`,
  `Papers.arxiv_2405_19071.expectedPayoff_sub_le_of_stepProb_close`,
  `Papers.arxiv_2405_19071.dyadicRoundStep`, `Papers.arxiv_2405_19071.dyadicRoundList`,
  `Papers.arxiv_2405_19071.roundInputAlg`,
  `Papers.arxiv_2405_19071.tendsto_discretized_randGameValue_dyadic`,
  `Papers.arxiv_2405_19071.tendsto_posDiscretized_randGameValue_dyadic`,
  `Papers.arxiv_2405_19071.randGameValue_mem_sublim_discretized`,
  `Papers.arxiv_2405_19071.randGameValue_mem_sublim_posDiscretized`: diagonal behavioral limit,
  backward-induction perturbation bound, online dyadic floor rounding, and dyadic/subsequential
  convergence to `(onlineBinStretchingGame m).randGameValue`.

## Source correspondence

* Section 4.1, Theorem 4.2 (`source_2.tex`, lines 658–670) & Appendix B, Definition B.1 and
  Theorem B.2 (`source_2.tex`, lines 1001–1188). Note: line 1088 writes open `(0, 1)` where closed
  `[0, 1]` is intended so `H_i` is compact and contains boundary probabilities `0` and `1`.

## Formalization Notes

None; routine closed-interval `[0, 1]` probability bounds in `H_i` ensure compactness as stated.
-/

public section

namespace Papers.arxiv_2405_19071

open Filter MeasureTheory Topology

/-! ### Sublimits, Compactness, Simplex Blocks, and Lexicographic Minima -/

/-- Set of all limits of convergent subsequences of a sequence `u : ℕ → X`. -/
def sublim {X : Type*} [TopologicalSpace X] (u : ℕ → X) : Set X :=
  {l | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds l)}
theorem sublim_def {X : Type*} [TopologicalSpace X] (u : ℕ → X) :
    sublim u = {l | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds l)} := by rfl
@[simp, grind =] theorem mem_sublim_iff {X : Type*} [TopologicalSpace X] {u : ℕ → X} {l : X} :
    l ∈ sublim u ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (nhds l) := by rfl
/-- Every limit of `u` belongs to `sublim u` via `φ = id`. -/
theorem mem_sublim_of_tendsto {X : Type*} [TopologicalSpace X] {u : ℕ → X} {l : X}
    (hu : Tendsto u atTop (nhds l)) : l ∈ sublim u := ⟨id, strictMono_id, hu⟩
/-- Taking a subsequence shrinks `sublim`. -/
theorem sublim_comp_subset {X : Type*} [TopologicalSpace X] (u : ℕ → X) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) : sublim (u ∘ ψ) ⊆ sublim u :=
  fun _ ⟨φ, hφ, hlim⟩ ↦ ⟨ψ ∘ φ, hψ.comp hφ, hlim⟩
/-- Bolzano–Weierstrass theorem: a sequence in a compact set `K` has a sublimit in `K`. -/
theorem IsCompact.sublim_inter_nonempty {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {K : Set X} (hK : IsCompact K) {u : ℕ → X}
    (hu : ∀ n : ℕ, u n ∈ K) : (sublim u ∩ K).Nonempty :=
  let ⟨l, hlK, φ, hφ, hlim⟩ := hK.tendsto_subseq hu; ⟨l, ⟨φ, hφ, hlim⟩, hlK⟩
/-- Bolzano–Weierstrass nonemptiness of `sublim u` for sequences in a compact set. -/
theorem IsCompact.sublim_nonempty {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {K : Set X} (hK : IsCompact K) {u : ℕ → X} (hu : ∀ n : ℕ, u n ∈ K) : (sublim u).Nonempty :=
  (IsCompact.sublim_inter_nonempty hK hu).mono Set.inter_subset_left
/-- If every `u n` lies in a closed set `K`, then `sublim u ⊆ K`. -/
theorem IsClosed.sublim_subset {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsClosed K) {u : ℕ → X} (hu : ∀ n : ℕ, u n ∈ K) : sublim u ⊆ K :=
  fun _ ⟨φ, _, hlim⟩ ↦ hK.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ hu (φ n))

private noncomputable def diagSubseqAux {X : Type*} [PseudoMetricSpace X] (u v : ℕ → X)
    (hex : ∀ n N : ℕ, ∃ k : ℕ, N < k ∧ dist (u k) (v n) < 1 / ((n : ℝ) + 1)) : ℕ → ℕ
  | 0 => Classical.choose (hex 0 0)
  | n + 1 => Classical.choose (hex (n + 1) (diagSubseqAux u v hex n))

/-- In any pseudometric space, `sublim u` is closed. -/
theorem isClosed_sublim {X : Type*} [PseudoMetricSpace X] (u : ℕ → X) : IsClosed (sublim u) := by
  rw [← isSeqClosed_iff_isClosed]; intro v l hv hlim
  have hex : ∀ n N : ℕ, ∃ k : ℕ, N < k ∧ dist (u k) (v n) < 1 / ((n : ℝ) + 1) := fun n N ↦ by
    obtain ⟨φ, hφ, hφlim⟩ := hv n
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hφlim (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ (max M (N + 1)),
      Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (le_max_right M (N + 1))) (hφ.id_le _),
      hM _ (le_max_left M (N + 1))⟩
  let ψ : ℕ → ℕ := diagSubseqAux u v hex
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    (Classical.choose_spec (hex (n + 1) (ψ n))).1
  have hψ_dist : ∀ n : ℕ, dist (u (ψ n)) (v n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ n => exact (Classical.choose_spec (hex (n + 1) (ψ n))).2
  refine ⟨ψ, hψ_mono, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : dist (u (ψ n)) (v n) < ε / 2 :=
    (hψ_dist n).trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right N₁ N₂) hn) 1)) hN₂)
  calc
    dist (u (ψ n)) l ≤ dist (u (ψ n)) (v n) + dist (v n) l := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (hN₁ n (le_trans (le_max_left N₁ N₂) hn))
    _ = ε := add_halves ε

/-- In a metric space, if `u` takes values in a compact set `K`, then `sublim u` is compact. -/
theorem IsCompact.isCompact_sublim {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {u : ℕ → X} (hu : ∀ n : ℕ, u n ∈ K) : IsCompact (sublim u) :=
  IsCompact.of_isClosed_subset hK (isClosed_sublim u) (IsClosed.sublim_subset hK.isClosed hu)

private theorem continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i : ι, Continuous (f i)) : Continuous (fun x : X ↦ ∑ i : ι, f i x) := by
  classical
  have hmem : ∀ s : Finset ι, Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hmem Finset.univ

/-- Space of row-stochastic probability tables `ι → Fin m → ℝ`. -/
def ProbKernelSpace (ι : Type*) (m : ℕ) : Set (ι → Fin m → ℝ) :=
  {x | (∀ s d, 0 ≤ x s d ∧ x s d ≤ 1) ∧ ∀ s : ι, ∑ d : Fin m, x s d = 1}

/-- By Tychonoff's theorem, `ProbKernelSpace ι m` is compact for any index type `ι`. -/
theorem isCompact_probKernelSpace (ι : Type*) (m : ℕ) :
    IsCompact (ProbKernelSpace ι m) := by
  let box : Set (ι → Fin m → ℝ) :=
    Set.pi Set.univ fun _ : ι ↦ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed {x : ι → Fin m → ℝ | ∀ s : ι, ∑ d : Fin m, x s d = 1} := by
    have hEq : {x : ι → Fin m → ℝ | ∀ s : ι, ∑ d : Fin m, x s d = 1} =
        ⋂ s : ι, {x | ∑ d : Fin m, x s d = 1} := by ext x; simp
    exact hEq ▸ isClosed_iInter fun s ↦ isClosed_eq
      (continuous_sum_univ fun d ↦ (continuous_apply d).comp (continuous_apply s)) continuous_const
  have heq : ProbKernelSpace ι m =
      box ∩ {x : ι → Fin m → ℝ | ∀ s : ι, ∑ d : Fin m, x s d = 1} := by
    ext x; simp only [ProbKernelSpace, box, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi,
      Set.mem_Icc]
  exact heq ▸ hbox.inter_right hclosed

/-- Product of `M` probability simplices on `Fin m`. -/
abbrev SimplexBlock (M m : ℕ) : Set (Fin M → Fin m → ℝ) := ProbKernelSpace (Fin M) m

@[simp, grind =] theorem mem_simplexBlock_iff {M m : ℕ} {x : Fin M → Fin m → ℝ} :
    x ∈ SimplexBlock M m ↔
      (∀ s d, 0 ≤ x s d ∧ x s d ≤ 1) ∧ ∀ s : Fin M, ∑ d : Fin m, x s d = 1 := by rfl

/-- Compactness of `SimplexBlock M m`. -/
theorem isCompact_simplexBlock (M m : ℕ) : IsCompact (SimplexBlock M m) :=
  isCompact_probKernelSpace (Fin M) m

/-- Step probability table space `(Fin i → Fin m) → Fin m → ℝ` at move `i`. -/
abbrev StepProbSpace (m i : ℕ) : Set ((Fin i → Fin m) → Fin m → ℝ) :=
  ProbKernelSpace (Fin i → Fin m) m

theorem isCompact_stepProbSpace (m i : ℕ) : IsCompact (StepProbSpace m i) :=
  isCompact_probKernelSpace (Fin i → Fin m) m

/-- Every nonempty compact subset of `Fin N → ℝ` attains a minimum with respect to `Pi.Lex`. -/
theorem IsCompact.exists_isLeast_piLex :
    ∀ {N : ℕ} {K : Set (Fin N → ℝ)}, IsCompact K → K.Nonempty →
      ∃ x ∈ K, ∀ y ∈ K, toLex x ≤ toLex y
  | 0, K, _, ⟨x, hx⟩ => ⟨x, hx, fun y _ ↦ by rw [Subsingleton.elim x y]⟩
  | N + 1, K, hK, hne => by
    let π₀ : (Fin (N + 1) → ℝ) → ℝ := fun x ↦ x 0
    have hK₀_compact : IsCompact (π₀ '' K) := hK.image (continuous_apply 0)
    let c₀ : ℝ := sInf (π₀ '' K)
    have hc₀_mem : c₀ ∈ π₀ '' K := hK₀_compact.sInf_mem (hne.image π₀)
    have hc₀_le : ∀ y ∈ K, c₀ ≤ y 0 := fun y hy ↦ csInf_le hK₀_compact.bddBelow ⟨y, hy, rfl⟩
    let slice : Set (Fin (N + 1) → ℝ) := K ∩ {x | x 0 = c₀}
    have hslice_compact : IsCompact slice :=
      hK.inter_right (isClosed_eq (continuous_apply 0) continuous_const)
    have hslice_ne : slice.Nonempty := let ⟨x₀, hx₀K, hx₀0⟩ := hc₀_mem; ⟨x₀, hx₀K, hx₀0⟩
    have hcont_tail : Continuous (Fin.tail : (Fin (N + 1) → ℝ) → (Fin N → ℝ)) :=
      continuous_pi fun j ↦ continuous_apply j.succ
    obtain ⟨yStar, ⟨xStar, ⟨hxStarK, hxStar0⟩, htailEq⟩, hmin'⟩ :=
      IsCompact.exists_isLeast_piLex (hslice_compact.image hcont_tail) (hslice_ne.image Fin.tail)
    change xStar 0 = c₀ at hxStar0
    refine ⟨xStar, hxStarK, fun y hyK ↦ ?_⟩
    rcases lt_or_eq_of_le (hc₀_le y hyK) with hlt | heq
    · have hlt' : xStar 0 < y 0 := by rw [hxStar0]; exact hlt
      exact le_of_lt (show toLex xStar < toLex y from
        ⟨0, fun i hi ↦ absurd hi (Fin.not_lt_zero i), hlt'⟩)
    · have hle_tail := htailEq ▸ hmin' (Fin.tail y) ⟨y, ⟨hyK, heq.symm⟩, rfl⟩
      rcases lt_or_eq_of_le hle_tail with ⟨j, hj_eq, hj_lt⟩ | heq_tail
      · refine le_of_lt (show toLex xStar < toLex y from
          ⟨j.succ, fun i hi ↦ ?_, by simpa [Fin.tail] using hj_lt⟩)
        cases i using Fin.cases with
        | zero => exact hxStar0.trans heq
        | succ i' => simpa [Fin.tail] using hj_eq i' (Fin.succ_lt_succ_iff.mp hi)
      · have hEq_all : xStar = y := funext fun i ↦ Fin.cases (hxStar0.trans heq)
          (fun i' ↦ by simpa [Fin.tail] using congrFun (ofLex_inj.mp heq_tail) i') i
        rw [hEq_all]

/-! ### Positive vs. Nonnegative Discretized Instances, Finiteness, and Dyadic Monotonicity -/

/-- Strictly positive discretized bin stretching instances with granularity `g`. -/
def PosDiscretizedInstances (m g : ℕ) : Set (List ℝ) :=
  {I | FitsInUnitBins m I ∧ ∀ x ∈ I, ∃ k : ℕ, 1 ≤ k ∧ x = (k : ℝ) / (g : ℝ)}

theorem posDiscretizedInstances_def (m g : ℕ) :
    PosDiscretizedInstances m g =
      {I | FitsInUnitBins m I ∧ ∀ x ∈ I, ∃ k : ℕ, 1 ≤ k ∧ x = (k : ℝ) / (g : ℝ)} := by rfl

@[simp, grind =] theorem mem_posDiscretizedInstances_iff {m g : ℕ} {I : List ℝ} :
    I ∈ PosDiscretizedInstances m g ↔
      FitsInUnitBins m I ∧ ∀ x ∈ I, ∃ k : ℕ, 1 ≤ k ∧ x = (k : ℝ) / (g : ℝ) := by rfl

theorem fitsInUnitBins_nil (m : ℕ) : FitsInUnitBins m [] :=
  ⟨fun _ h ↦ absurd h List.not_mem_nil, ⟨fun k ↦ Fin.elim0 k, fun _ ↦ by norm_num⟩⟩
theorem nil_mem_discretizedInstances (m g : ℕ) : ([] : List ℝ) ∈ DiscretizedInstances m g :=
  ⟨fitsInUnitBins_nil m, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem nil_mem_posDiscretizedInstances (m g : ℕ) : ([] : List ℝ) ∈ PosDiscretizedInstances m g :=
  ⟨fitsInUnitBins_nil m, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem posDiscretizedInstances_subset_discretizedInstances (m g : ℕ) :
    PosDiscretizedInstances m g ⊆ DiscretizedInstances m g :=
  fun _ hI ↦ ⟨hI.1, fun x hx ↦ let ⟨k, _, hk⟩ := hI.2 x hx; ⟨k, hk⟩⟩
theorem posDiscretizedInstances_subset (m g : ℕ) :
    PosDiscretizedInstances m g ⊆ (onlineBinStretchingGame m).instances := fun _ hI ↦ hI.1

private theorem FitsInUnitBins.of_emb_le {m : ℕ} {I J : List ℝ} (hI : FitsInUnitBins m I)
    (hJ₀ : ∀ x ∈ J, 0 ≤ x) (e : Fin J.length ↪ Fin I.length)
    (hle : ∀ r : Fin J.length, J[r.1] ≤ I[(e r).1]) : FitsInUnitBins m J := by
  obtain ⟨assign, hbin⟩ := hI.2
  refine ⟨hJ₀, ⟨fun r ↦ assign (e r), fun b ↦ ?_⟩⟩
  have h1 : (∑ r : Fin J.length, if assign (e r) = b then J[r.1] else 0) ≤
      ∑ r : Fin J.length, if assign (e r) = b then I[(e r).1] else 0 :=
    Finset.sum_le_sum fun r _ ↦ by split_ifs; exacts [hle r, le_rfl]
  have h2 : (∑ r : Fin J.length, if assign (e r) = b then I[(e r).1] else 0) =
      ∑ k ∈ Finset.univ.image e, if assign k = b then I[k.1] else 0 :=
    (Finset.sum_image (f := fun k : Fin I.length ↦ if assign k = b then I[k.1] else 0)
      fun _ _ _ _ h ↦ e.injective h).symm
  refine h1.trans (h2.le.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ ↦ ?_).trans (hbin b)))
  split_ifs; exacts [hI.1 _ (List.getElem_mem _), le_rfl]

/-- Characterization of `PosDiscretizedInstances m g` for `g > 0`: numerators lie in `1..g`. -/
theorem mem_posDiscretizedInstances_iff_Icc {m g : ℕ} (hg : 0 < g) {I : List ℝ} :
    I ∈ PosDiscretizedInstances m g ↔
      FitsInUnitBins m I ∧ ∀ x ∈ I, ∃ k ∈ Set.Icc 1 g, x = (k : ℝ) / (g : ℝ) := by
  refine ⟨fun ⟨hfit, hitems⟩ ↦ ⟨hfit, fun x hx ↦ ?_⟩,
    fun ⟨hfit, hitems⟩ ↦ ⟨hfit, fun x hx ↦ let ⟨k, hk, hxk⟩ := hitems x hx; ⟨k, hk.1, hxk⟩⟩⟩
  obtain ⟨k, hk₁, rfl⟩ := hitems x hx
  have hkr : (k : ℝ) ≤ (g : ℝ) := (div_le_one (Nat.cast_pos.mpr hg)).mp (hfit.mem_Icc hx).2
  exact ⟨k, ⟨hk₁, by exact_mod_cast hkr⟩, rfl⟩

private theorem finite_lists_of_length_eq {α : Type*} {S : Set α} (hS : S.Finite) (n : ℕ) :
    {I : List α | I.length = n ∧ ∀ x ∈ I, x ∈ S}.Finite := by
  let _ : Finite S := hS.to_subtype
  refine (Set.finite_range (fun v : Fin n → S ↦ List.ofFn fun j ↦ (v j).1)).subset fun I ⟨hl, hm⟩ ↦
    ⟨fun j : Fin n ↦ ⟨I[j.1]'(by omega), hm _ (List.getElem_mem _)⟩, by
      apply List.ext_getElem <;> simp [hl]⟩

/-- Discretized instances of granularity `g > 0` and fixed length `n` form a finite set. -/
theorem finite_discretizedInstances_length_eq (m : ℕ) {g : ℕ} (hg : 0 < g) (n : ℕ) :
    {I ∈ DiscretizedInstances m g | I.length = n}.Finite := by
  refine (finite_lists_of_length_eq ((Set.finite_Icc 0 g).image
    fun k : ℕ ↦ (k : ℝ) / (g : ℝ)) n).subset fun I ⟨⟨hfit, hitems⟩, hlen⟩ ↦ ⟨hlen, fun x hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hitems x hx
  have hkr : (k : ℝ) ≤ (g : ℝ) := (div_le_one (Nat.cast_pos.mpr hg)).mp (hfit.mem_Icc hx).2
  exact ⟨k, ⟨Nat.zero_le k, by exact_mod_cast hkr⟩, rfl⟩

/-- Finiteness of `PosDiscretizedInstances m g` for every `g > 0`. -/
theorem PosDiscretizedInstances_finite (m : ℕ) {g : ℕ} (hg : 0 < g) :
    (PosDiscretizedInstances m g).Finite := by
  refine ((Set.finite_Iic (m * g)).biUnion fun n _ ↦
    finite_discretizedInstances_length_eq m hg n).subset fun I hI ↦ ?_
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hitem_lb : ∀ j : Fin I.length, 1 / (g : ℝ) ≤ I[j.1] := fun j ↦ by
    obtain ⟨k, hk₁, hEq⟩ := hI.2 I[j.1] (List.getElem_mem _)
    rw [hEq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hk₁) hg_pos.le
  have hsum_lb : (I.length : ℝ) * (1 / (g : ℝ)) ≤ ∑ j : Fin I.length, I[j.1] := by
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hitem_lb j
  have hmul := mul_le_mul_of_nonneg_right (hsum_lb.trans hI.1.sum_le) hg_pos.le
  have hcancel : (I.length : ℝ) * (1 / (g : ℝ)) * (g : ℝ) = (I.length : ℝ) := by field_simp
  rw [hcancel, ← Nat.cast_mul] at hmul
  exact Set.mem_biUnion (Nat.cast_le.mp hmul)
    ⟨posDiscretizedInstances_subset_discretizedInstances m g hI, rfl⟩

private theorem onlineBinStretching_restrict_bddAbove {m : ℕ} [NeZero m]
    {S : Set (List ℝ)} (hsub : S ⊆ (onlineBinStretchingGame m).instances)
    (A : BehavioralOnlineAlg ℝ (Fin m)) :
    BddAbove ((fun I ↦ ((onlineBinStretchingGame m).restrict S).expectedPayoff A I) ''
      ((onlineBinStretchingGame m).restrict S).instances) :=
  (onlineBinStretchingGame_rand_bddAbove A).mono (Set.image_mono hsub)

private theorem onlineBinStretching_restrict_bddBelow {m : ℕ} [NeZero m]
    {S : Set (List ℝ)} (hnil : ([] : List ℝ) ∈ S)
    (hsub : S ⊆ (onlineBinStretchingGame m).instances) :
    BddBelow (Set.range ((onlineBinStretchingGame m).restrict S).randWorstCase) := by
  refine ⟨0, ?_⟩; rintro _ ⟨A, rfl⟩
  have hint := integral_mono (integrable_const (0 : ℝ))
    ((onlineBinStretchingGame m).integrable_payoff_run A [])
    fun ω ↦ stretchingPayoff_nonneg (fitsInUnitBins_nil m) (A.run [] ω)
  have h0 : 0 ≤ ((onlineBinStretchingGame m).restrict S).expectedPayoff A [] := by
    simpa [RequestAnswerGame.expectedPayoff_def] using hint
  exact h0.trans (le_csSup (onlineBinStretching_restrict_bddAbove hsub A) ⟨[], hnil, rfl⟩)

private theorem expectedPayoff_eq_sum_prod_len {m s : ℕ}
    (A : BehavioralOnlineAlg ℝ (Fin m)) (I : List ℝ) (hs : I.length = s) :
    (onlineBinStretchingGame m).expectedPayoff A I =
      ∑ D : Fin s → Fin m,
        (∏ r : Fin s,
          A.stepProb r.1 ((fun j : Fin (r.1 + 1) ↦ I[j.1]'(by omega)),
            (fun j : Fin r.1 ↦ D ⟨j.1, by omega⟩)) (D r)) *
          stretchingPayoff m I (List.ofFn D) := by
  subst hs; rw [(onlineBinStretchingGame m).expectedPayoff_eq_sum_prod]
  simp only [onlineBinStretchingGame_payoff, stepHistoryOfFn_def]

private theorem binLoad_ofFn_len {m s : ℕ} (I : List ℝ) (hs : I.length = s)
    (D : Fin s → Fin m) (b : Fin m) :
    binLoad I (List.ofFn D) b = ∑ k : Fin s, if D k = b then I[k.1]'(by omega) else 0 := by
  subst hs; rw [binLoad_def]
  have hmin : min I.length (List.ofFn D).length = I.length := by simp
  rw [← (finCongr hmin.symm).sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [finCongr_apply, Fin.val_cast, List.getElem_ofFn]

private noncomputable def compressStepHistory {m i : ℕ} (S : Finset (Fin i))
    (h : StepHistory ℝ (Fin m) i) : StepHistory ℝ (Fin m) S.card :=
  let emb := S.orderEmbOfFin rfl
  (fun r : Fin (S.card + 1) ↦
      if hr : r.1 < S.card then h.1 (emb ⟨r.1, hr⟩).castSucc else h.1 (Fin.last i),
   fun r : Fin S.card ↦ h.2 (emb r))

private theorem measurable_compressStepHistory {m i : ℕ} (S : Finset (Fin i)) :
    Measurable (compressStepHistory (m := m) S) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun r ↦ ?_)
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  change Measurable fun h : StepHistory ℝ (Fin m) i ↦
    if hr : r.1 < S.card then h.1 (S.orderEmbOfFin rfl ⟨r.1, hr⟩).castSucc else h.1 (Fin.last i)
  split_ifs <;> exact (measurable_pi_apply _).comp measurable_fst

private noncomputable def filterPosAlg {m : ℕ} [NeZero m]
    (A : BehavioralOnlineAlg ℝ (Fin m)) : BehavioralOnlineAlg ℝ (Fin m) where
  step i q :=
    if q.1.1 (Fin.last i) ≤ 0 then 0
    else
      let S := @Finset.filter (Fin i) (fun j ↦ 0 < q.1.1 j.castSucc)
        (fun _ ↦ Classical.propDecidable _) Finset.univ
      A.step S.card (compressStepHistory S q.1, q.2)
  measurable_step i := by
    classical
    have hcurr_le : MeasurableSet
        {q : StepHistory ℝ (Fin m) i × SamplePoint | q.1.1 (Fin.last i) ≤ 0} :=
      measurableSet_le ((measurable_pi_apply (Fin.last i)).comp
        (measurable_fst.comp measurable_fst)) measurable_const
    let whichS : StepHistory ℝ (Fin m) i × SamplePoint → Finset (Fin i) := fun q ↦
      @Finset.filter (Fin i) (fun j ↦ 0 < q.1.1 j.castSucc)
        (fun _ ↦ Classical.propDecidable _) Finset.univ
    let posBranch : StepHistory ℝ (Fin m) i × SamplePoint → Fin m :=
      fun q ↦ A.step (whichS q).card (compressStepHistory (whichS q) q.1, q.2)
    have hpos_meas : Measurable posBranch := fun U hU ↦ by
      have hpre : posBranch ⁻¹' U = ⋃ S : Finset (Fin i), {q | whichS q = S} ∩
          ((fun q : StepHistory ℝ (Fin m) i × SamplePoint ↦
            A.step S.card (compressStepHistory S q.1, q.2)) ⁻¹' U) := by ext q; simp [posBranch]
      rw [hpre]
      refine MeasurableSet.iUnion fun S ↦ MeasurableSet.inter ?_
        (((A.measurable_step S.card).comp
          (((measurable_compressStepHistory S).comp measurable_fst).prodMk measurable_snd)) hU)
      have hcell : {q : StepHistory ℝ (Fin m) i × SamplePoint | whichS q = S} =
          ⋂ j : Fin i, if j ∈ S then {q | 0 < q.1.1 j.castSucc}
            else {q | q.1.1 j.castSucc ≤ 0} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, whichS,
          @Finset.mem_filter (Fin i) _ (fun _ ↦ Classical.propDecidable _),
          Finset.mem_univ, true_and]
        refine ⟨fun hEq j ↦ ?_, fun hall j ↦ ?_⟩
        · split_ifs with hj
          · exact (hEq j).mpr hj
          · exact le_of_not_gt fun hpos ↦ hj ((hEq j).mp hpos)
        · have hj := hall j; split_ifs at hj with hmem
          · exact ⟨fun _ ↦ hmem, fun _ ↦ hj⟩
          · exact ⟨fun hpos ↦ absurd hpos (not_lt.mpr hj), fun hbad ↦ absurd hbad hmem⟩
      rw [hcell]; refine MeasurableSet.iInter fun j ↦ ?_
      have hcoord : Measurable (fun q : StepHistory ℝ (Fin m) i × SamplePoint ↦ q.1.1 j.castSucc) :=
        (measurable_pi_apply j.castSucc).comp (measurable_fst.comp measurable_fst)
      split_ifs; exacts [measurableSet_lt measurable_const hcoord,
        measurableSet_le hcoord measurable_const]
    exact Measurable.ite hcurr_le measurable_const hpos_meas

private noncomputable def posIdxFinset (I : List ℝ) : Finset (Fin I.length) :=
  @Finset.filter (Fin I.length) (fun k ↦ 0 < I[k.1])
    (fun _ ↦ Classical.propDecidable _) Finset.univ

private theorem mem_posIdxFinset {I : List ℝ} {k : Fin I.length} :
    k ∈ posIdxFinset I ↔ 0 < I[k.1] := by
  simp [posIdxFinset, @Finset.mem_filter (Fin I.length) _ (fun _ ↦ Classical.propDecidable _)]

private noncomputable def posSublist (I : List ℝ) : List ℝ :=
  List.ofFn fun r : Fin (posIdxFinset I).card ↦ I[((posIdxFinset I).orderEmbOfFin rfl r).1]

private theorem posSublist_length (I : List ℝ) :
    (posSublist I).length = (posIdxFinset I).card := List.length_ofFn

private theorem getElem_posSublist (I : List ℝ) (r : ℕ) (hr : r < (posIdxFinset I).card) :
    (posSublist I)[r]'(by rw [posSublist_length]; exact hr) =
      I[((posIdxFinset I).orderEmbOfFin rfl ⟨r, hr⟩).1] := by simp [posSublist]

private theorem posSublist_mem_posDiscretized {m g : ℕ} (hg : 0 < g) {I : List ℝ}
    (hI : I ∈ DiscretizedInstances m g) : posSublist I ∈ PosDiscretizedInstances m g := by
  let emb := (posIdxFinset I).orderEmbOfFin rfl
  have hmem_pos : ∀ r : Fin (posIdxFinset I).card, 0 < I[(emb r).1] := fun r ↦
    mem_posIdxFinset.mp (Finset.orderEmbOfFin_mem (posIdxFinset I) rfl r)
  have hfit : FitsInUnitBins m (posSublist I) := by
    refine hI.1.of_emb_le (fun x hx ↦ ?_)
      ⟨fun r ↦ emb ⟨r.1, by simpa [posSublist_length] using r.2⟩,
       fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val (emb.injective h))⟩ fun r ↦ ?_
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
      have hr' : r < (posIdxFinset I).card := by simpa [posSublist_length] using hr
      rw [getElem_posSublist I r hr']; exact (hmem_pos ⟨r, hr'⟩).le
    · have hr' : r.1 < (posIdxFinset I).card := by simpa [posSublist_length] using r.2
      rw [getElem_posSublist I r.1 hr']; exact le_rfl
  refine (mem_posDiscretizedInstances_iff_Icc hg).mpr ⟨hfit, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
  have hr' : r < (posIdxFinset I).card := by simpa [posSublist_length] using hr
  rw [getElem_posSublist I r hr']
  have hpos : 0 < I[(emb ⟨r, hr'⟩).1] := hmem_pos ⟨r, hr'⟩
  obtain ⟨k, hxk⟩ := hI.2 I[(emb ⟨r, hr'⟩).1] (List.getElem_mem _)
  have hk_ne : k ≠ 0 := by rintro rfl; rw [Nat.cast_zero, zero_div] at hxk; linarith
  have hkr : (k : ℝ) ≤ (g : ℝ) :=
    (div_le_one (Nat.cast_pos.mpr hg)).mp (hxk ▸ (hI.1.mem_Icc (List.getElem_mem _)).2)
  exact ⟨k, ⟨Nat.one_le_iff_ne_zero.mpr hk_ne, by exact_mod_cast hkr⟩, hxk⟩

private theorem expectedPayoff_filterPosAlg_eq {m : ℕ} [NeZero m]
    (A : BehavioralOnlineAlg ℝ (Fin m)) {I : List ℝ} (hI : ∀ x ∈ I, 0 ≤ x) :
    (onlineBinStretchingGame m).expectedPayoff (filterPosAlg A) I =
      (onlineBinStretchingGame m).expectedPayoff A (posSublist I) := by
  classical
  let emb := (posIdxFinset I).orderEmbOfFin rfl
  let iso := (posIdxFinset I).orderIsoOfFin rfl
  have hemb_symm : ∀ (k : Fin I.length) (hk : k ∈ posIdxFinset I), emb (iso.symm ⟨k, hk⟩) = k :=
    fun k hk ↦ congrArg Subtype.val (iso.apply_symm_apply ⟨k, hk⟩)
  let extDec : (Fin (posIdxFinset I).card → Fin m) → (Fin I.length → Fin m) := fun D' k ↦
    if hk : k ∈ posIdxFinset I then D' (iso.symm ⟨k, hk⟩) else 0
  have hext_emb : ∀ (D' : Fin (posIdxFinset I).card → Fin m) (r : Fin (posIdxFinset I).card),
      extDec D' (emb r) = D' r := fun D' r ↦ by
    have hmem : emb r ∈ posIdxFinset I := Finset.orderEmbOfFin_mem (posIdxFinset I) rfl r
    dsimp [extDec]; rw [dite_eq_left hmem]
    have hsub : (⟨emb r, hmem⟩ : posIdxFinset I) = iso r := Subtype.ext rfl
    rw [hsub, OrderIso.symm_apply_apply]
  have hext_inj : Function.Injective extDec := fun _ _ hEq ↦
    funext fun r ↦ by simpa [hext_emb] using congrFun hEq (emb r)
  let histAt (D : Fin I.length → Fin m) (k : Fin I.length) : StepHistory ℝ (Fin m) k.1 :=
    ((fun j : Fin (k.1 + 1) ↦ I[j.1]'(by omega)), (fun j : Fin k.1 ↦ D ⟨j.1, by omega⟩))
  let histPos (D' : Fin (posIdxFinset I).card → Fin m) (r : Fin (posIdxFinset I).card) :
      StepHistory ℝ (Fin m) r.1 :=
    ((fun j : Fin (r.1 + 1) ↦ (posSublist I)[j.1]'(by rw [posSublist_length]; omega)),
     (fun j : Fin r.1 ↦ D' ⟨j.1, by omega⟩))
  have hnonpos_prob : ∀ (D : Fin I.length → Fin m) (k : Fin I.length) (d : Fin m),
      k ∉ posIdxFinset I →
      (filterPosAlg A).stepProb k.1 (histAt D k) d = if d = 0 then 1 else 0 := fun D k d hk ↦ by
    have hle : I[k.1] ≤ 0 := not_lt.mp (mem_posIdxFinset.not.mp hk)
    rw [BehavioralOnlineAlg.stepProb_def]
    split_ifs with hd
    · have hset : {ω : SamplePoint | (filterPosAlg A).step k.1 (histAt D k, ω) = d} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, filterPosAlg, histAt,
          Fin.val_last, hd]
        exact ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hle)
      rw [hset, samplePointMeasure_real_univ]
    · have hset : {ω : SamplePoint | (filterPosAlg A).step k.1 (histAt D k, ω) = d} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, filterPosAlg,
          histAt, Fin.val_last]
        rw [ite_eq_left_iff.mpr fun hbad ↦ False.elim (hbad hle)]; exact Ne.symm hd
      rw [hset, measureReal_empty]
  have hpos_prob : ∀ (D' : Fin (posIdxFinset I).card → Fin m) (r : Fin (posIdxFinset I).card),
      (filterPosAlg A).stepProb (emb r).1 (histAt (extDec D') (emb r)) (extDec D' (emb r)) =
        A.stepProb r.1 (histPos D' r) (D' r) := fun D' r ↦ by
    let k := emb r
    have hk_not_le : ¬ I[k.1] ≤ 0 :=
      not_le.mpr (mem_posIdxFinset.mp (Finset.orderEmbOfFin_mem (posIdxFinset I) rfl r))
    let h := histAt (extDec D') k
    let Sk : Finset (Fin k.1) := @Finset.filter (Fin k.1) (fun j ↦ 0 < h.1 j.castSucc)
      (fun _ ↦ Classical.propDecidable _) Finset.univ
    let gMap : Fin r.1 → Fin k.1 := fun q ↦
      ⟨(emb ⟨q.1, lt_trans q.2 r.2⟩).1,
       emb.lt_iff_lt.mpr (show (⟨q.1, lt_trans q.2 r.2⟩ : Fin (posIdxFinset I).card) < r from q.2)⟩
    have hg_strict : StrictMono gMap := fun q₁ q₂ hlt ↦
      emb.lt_iff_lt.mpr (show (⟨q₁.1, _⟩ : Fin (posIdxFinset I).card) < ⟨q₂.1, _⟩ from hlt)
    have hg_mem : ∀ q : Fin r.1, gMap q ∈ Sk := fun q ↦ by
      simp only [Sk, @Finset.mem_filter (Fin k.1) _ (fun _ ↦ Classical.propDecidable _),
        Finset.mem_univ, true_and, h, histAt, gMap, Fin.val_castSucc]
      exact mem_posIdxFinset.mp (Finset.orderEmbOfFin_mem (posIdxFinset I) rfl _)
    have hSk_eq_img : Sk = Finset.univ.image gMap := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun hj ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ hg_mem q⟩
      simp only [Sk, @Finset.mem_filter (Fin k.1) _ (fun _ ↦ Classical.propDecidable _),
        Finset.mem_univ, true_and, h, histAt, Fin.val_castSucc] at hj
      let jFull : Fin I.length := ⟨j.1, lt_trans j.2 k.2⟩
      let qIso := iso.symm ⟨jFull, mem_posIdxFinset.mpr hj⟩
      have hemb_q : emb qIso = jFull := hemb_symm jFull (mem_posIdxFinset.mpr hj)
      have hq_lt : qIso < r := by
        rw [← emb.lt_iff_lt, hemb_q]
        exact j.2
      exact ⟨⟨qIso.1, hq_lt⟩, Fin.ext (by simpa [gMap] using congrArg Fin.val hemb_q)⟩
    have hcard_Sk : Sk.card = r.1 := by
      rw [hSk_eq_img, Finset.card_image_of_injective _ hg_strict.injective, Finset.card_fin]
    have hemb_Sk : ∀ q : Fin Sk.card, Sk.orderEmbOfFin rfl q = gMap ⟨q.1, by omega⟩ := by
      let fMap : Fin Sk.card → Fin k.1 := fun q ↦ gMap ⟨q.1, by omega⟩
      have hf_mem : ∀ q : Fin Sk.card, fMap q ∈ Sk := fun q ↦ hg_mem ⟨q.1, by omega⟩
      have hf_strict : StrictMono fMap := fun a b hab ↦
        hg_strict (show (⟨a.1, _⟩ : Fin r.1) < ⟨b.1, _⟩ from hab)
      have huniq := Finset.orderEmbOfFin_unique (s := Sk) (h := rfl) hf_mem hf_strict
      exact fun q ↦ (congrFun huniq q).symm
    have hstep_eq : ∀ ω : SamplePoint,
        (filterPosAlg A).step k.1 (h, ω) = A.step r.1 (histPos D' r, ω) := fun ω ↦ by
      have hbranch : (filterPosAlg A).step k.1 (h, ω) =
          A.step Sk.card (compressStepHistory Sk h, ω) := by
        dsimp [filterPosAlg]; exact ite_eq_right_iff.mpr fun hbad ↦ False.elim (hk_not_le hbad)
      rw [hbranch]
      have hcongr_step : ∀ (i₁ i₂ : ℕ) (_ : i₁ = i₂)
          (h₁ : StepHistory ℝ (Fin m) i₁) (h₂ : StepHistory ℝ (Fin m) i₂),
          (∀ j : Fin (i₁ + 1), h₁.1 j = h₂.1 ⟨j.1, by omega⟩) →
          (∀ j : Fin i₁, h₁.2 j = h₂.2 ⟨j.1, by omega⟩) →
          A.step i₁ (h₁, ω) = A.step i₂ (h₂, ω) := by
        rintro i₁ _ rfl h₁ h₂ hr₁ hd₁; congr 2; ext j; exacts [hr₁ j, congrArg Fin.val (hd₁ j)]
      refine hcongr_step Sk.card r.1 hcard_Sk _ _ (fun j ↦ ?_) (fun j ↦ ?_)
      · dsimp [compressStepHistory, histPos]
        by_cases hj : j.1 < Sk.card
        · rw [dite_eq_left hj, hemb_Sk ⟨j.1, hj⟩, getElem_posSublist I j.1 (by omega)]; rfl
        · rw [dite_eq_right hj]
          have hj_eq : j.1 = r.1 := by omega
          simp only [h, histAt, Fin.val_last, hj_eq]; rw [getElem_posSublist I r.1 r.2]
      · dsimp [compressStepHistory, histPos]; rw [hemb_Sk j]; exact hext_emb D' ⟨j.1, by omega⟩
    simp only [BehavioralOnlineAlg.stepProb_def, hext_emb D' r]
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; rw [hstep_eq ω]
  have hpayoff_eq : ∀ D' : Fin (posIdxFinset I).card → Fin m,
      stretchingPayoff m I (List.ofFn (extDec D')) =
        stretchingPayoff m (posSublist I) (List.ofFn D') := fun D' ↦ by
    simp only [stretchingPayoff_of_pos]; congr 1; funext b
    rw [binLoad_ofFn_len I rfl (extDec D') b,
      binLoad_ofFn_len (posSublist I) (posSublist_length I) D' b]
    have himg : (∑ r : Fin (posIdxFinset I).card,
        if D' r = b then (posSublist I)[r.1]'(by rw [posSublist_length]; exact r.2) else 0) =
        ∑ k ∈ Finset.univ.image emb, (if extDec D' k = b then I[k.1] else 0) := by
      rw [Finset.sum_image (fun x _ y _ h ↦ emb.injective h)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hext_emb D' r, getElem_posSublist I r.1 r.2]
    rw [himg]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_).symm
    have hk_not_S : k ∉ posIdxFinset I := fun hkS ↦
      hk_not (Finset.mem_image.mpr ⟨iso.symm ⟨k, hkS⟩, Finset.mem_univ _, hemb_symm k hkS⟩)
    have hzero_I : I[k.1] = 0 :=
      le_antisymm (not_lt.mp (mem_posIdxFinset.not.mp hk_not_S)) (hI _ (List.getElem_mem _))
    simp [hzero_I]
  rw [expectedPayoff_eq_sum_prod_len (filterPosAlg A) I rfl,
    expectedPayoff_eq_sum_prod_len A (posSublist I) (posSublist_length I)]
  have hprod_ext : ∀ D' : Fin (posIdxFinset I).card → Fin m,
      (∏ k : Fin I.length,
        (filterPosAlg A).stepProb k.1 (histAt (extDec D') k) (extDec D' k)) =
        ∏ r : Fin (posIdxFinset I).card, A.stepProb r.1 (histPos D' r) (D' r) := fun D' ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin I.length))
      (fun k ↦ k ∈ posIdxFinset I)]
    have hnot_one : (∏ k ∈ Finset.univ.filter (fun k : Fin I.length ↦ k ∉ posIdxFinset I),
        (filterPosAlg A).stepProb k.1 (histAt (extDec D') k) (extDec D' k)) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        rw [hnonpos_prob _ k _ hk']
        simp [extDec, hk']
    rw [hnot_one, mul_one]
    have hfilter_eq : Finset.univ.filter (fun k : Fin I.length ↦ k ∈ posIdxFinset I) =
        Finset.univ.image emb := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hkS ↦ ⟨iso.symm ⟨k, hkS⟩, hemb_symm k hkS⟩,
        fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem (posIdxFinset I) rfl r⟩
    rw [hfilter_eq, Finset.prod_image (fun x _ y _ h ↦ emb.injective h)]
    exact Finset.prod_congr rfl fun r _ ↦ hpos_prob D' r
  have hlhs :
      (∑ D : Fin I.length → Fin m,
        (∏ k : Fin I.length, (filterPosAlg A).stepProb k.1 (histAt D k) (D k)) *
          stretchingPayoff m I (List.ofFn D)) =
        ∑ D ∈ Finset.univ.image extDec,
          (∏ k : Fin I.length, (filterPosAlg A).stepProb k.1 (histAt D k) (D k)) *
            stretchingPayoff m I (List.ofFn D) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun D _ hnot ↦ ?_).symm
    have hex_bad : ∃ k : Fin I.length, k ∉ posIdxFinset I ∧ D k ≠ 0 := by
      by_contra hall; push Not at hall
      refine hnot (Finset.mem_image.mpr ⟨fun r ↦ D (emb r), Finset.mem_univ _, funext fun k ↦ ?_⟩)
      dsimp [extDec]; by_cases hkS : k ∈ posIdxFinset I
      · rw [dite_eq_left hkS, hemb_symm k hkS]
      · rw [dite_eq_right hkS, hall k hkS]
    obtain ⟨k, hkS, hDk⟩ := hex_bad
    have h0 : (filterPosAlg A).stepProb k.1 (histAt D k) (D k) = 0 := by
      rw [hnonpos_prob D k (D k) hkS]
      simp [hDk]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, zero_mul]
  rw [hlhs, Finset.sum_image (fun x _ y _ h ↦ hext_inj h)]
  exact Finset.sum_congr rfl fun D' _ ↦ by rw [hprod_ext D', hpayoff_eq D']

/-- Restricting online bin stretching to strictly positive `k / g` instances (`1 ≤ k ≤ g`) yields
the exact same randomized game value as nonnegative `k / g` instances (`0 ≤ k ≤ g`). -/
theorem randGameValue_restrict_posDiscretized_eq_discretized {m g : ℕ} [NeZero m] (hg : 0 < g) :
    ((onlineBinStretchingGame m).restrict (PosDiscretizedInstances m g)).randGameValue =
      ((onlineBinStretchingGame m).restrict (DiscretizedInstances m g)).randGameValue := by
  let G_pos := (onlineBinStretchingGame m).restrict (PosDiscretizedInstances m g)
  let G_disc := (onlineBinStretchingGame m).restrict (DiscretizedInstances m g)
  apply le_antisymm
  · change (G_disc.restrict (PosDiscretizedInstances m g)).randGameValue ≤ G_disc.randGameValue
    exact G_disc.randGameValue_restrict_mono ⟨[], nil_mem_posDiscretizedInstances m g⟩
      (posDiscretizedInstances_subset_discretizedInstances m g)
      (onlineBinStretching_restrict_bddAbove (discretizedInstances_subset m g))
      (onlineBinStretching_restrict_bddBelow (nil_mem_posDiscretizedInstances m g)
        (posDiscretizedInstances_subset m g))
  · let A₀ : BehavioralOnlineAlg ℝ (Fin m) := ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const⟩
    refine le_csInf ⟨G_pos.randWorstCase A₀, A₀, rfl⟩ ?_; rintro _ ⟨A, rfl⟩
    have hle_wc : G_disc.randWorstCase (filterPosAlg A) ≤ G_pos.randWorstCase A :=
      G_disc.randWorstCase_le (filterPosAlg A) ⟨[], nil_mem_discretizedInstances m g⟩ fun I hI ↦ by
        change (onlineBinStretchingGame m).expectedPayoff (filterPosAlg A) I ≤ G_pos.randWorstCase A
        rw [expectedPayoff_filterPosAlg_eq A hI.1.1]
        exact le_csSup (onlineBinStretching_restrict_bddAbove
          (posDiscretizedInstances_subset m g) A)
          ⟨posSublist I, posSublist_mem_posDiscretized hg hI, rfl⟩
    exact (G_disc.randGameValue_le_randWorstCase (filterPosAlg A)
      (onlineBinStretching_restrict_bddBelow (nil_mem_discretizedInstances m g)
        (discretizedInstances_subset m g))).trans hle_wc

/-- Divisibility monotonicity of `DiscretizedInstances`. -/
theorem discretizedInstances_dvd_mono (m : ℕ) {g₁ g₂ : ℕ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hdvd : g₁ ∣ g₂) : DiscretizedInstances m g₁ ⊆ DiscretizedInstances m g₂ := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left hg₂).ne'
  have hg₁_ne : (g₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg₁.ne'
  exact fun _ ⟨hfit, hitems⟩ ↦
    ⟨hfit, fun x hx ↦ let ⟨k, hxk⟩ := hitems x hx; ⟨k * c, by rw [hxk]; push_cast; field_simp⟩⟩

/-- Divisibility monotonicity of `PosDiscretizedInstances`. -/
theorem posDiscretizedInstances_dvd_mono (m : ℕ) {g₁ g₂ : ℕ} (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hdvd : g₁ ∣ g₂) : PosDiscretizedInstances m g₁ ⊆ PosDiscretizedInstances m g₂ := by
  obtain ⟨c, rfl⟩ := hdvd
  have hc_pos : 0 < c := Nat.pos_of_mul_pos_left hg₂
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hg₁_ne : (g₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg₁.ne'
  exact fun _ ⟨hfit, hitems⟩ ↦ ⟨hfit, fun x hx ↦
    let ⟨k, hk₁, hxk⟩ := hitems x hx
    ⟨k * c, Nat.mul_pos hk₁ hc_pos, by rw [hxk]; push_cast; field_simp⟩⟩

/-- Dyadic nesting `DiscretizedInstances m (2 ^ k₁) ⊆ DiscretizedInstances m (2 ^ k₂)`. -/
theorem discretizedInstances_dyadic_mono (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    DiscretizedInstances m (2 ^ k₁) ⊆ DiscretizedInstances m (2 ^ k₂) :=
  discretizedInstances_dvd_mono m (by positivity) (by positivity) (Nat.pow_dvd_pow 2 hk)

/-- Dyadic nesting `PosDiscretizedInstances m (2 ^ k₁) ⊆ PosDiscretizedInstances m (2 ^ k₂)`. -/
theorem posDiscretizedInstances_dyadic_mono (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    PosDiscretizedInstances m (2 ^ k₁) ⊆ PosDiscretizedInstances m (2 ^ k₂) :=
  posDiscretizedInstances_dvd_mono m (by positivity) (by positivity) (Nat.pow_dvd_pow 2 hk)

/-- Sequence `v*_{2^k}` of randomized minimax values on dyadic discretizations. -/
noncomputable def dyadicGameValue (m k : ℕ) : ℝ :=
  ((onlineBinStretchingGame m).restrict (DiscretizedInstances m (2 ^ k))).randGameValue
theorem dyadicGameValue_def (m k : ℕ) : dyadicGameValue m k =
    ((onlineBinStretchingGame m).restrict (DiscretizedInstances m (2 ^ k))).randGameValue := by rfl

/-- Monotonicity of `k ↦ dyadicGameValue m k`. -/
theorem dyadicGameValue_mono {m : ℕ} [NeZero m] : Monotone (dyadicGameValue m) := fun k₁ k₂ hk ↦ by
  let G₂ := (onlineBinStretchingGame m).restrict (DiscretizedInstances m (2 ^ k₂))
  change (G₂.restrict (DiscretizedInstances m (2 ^ k₁))).randGameValue ≤ G₂.randGameValue
  exact G₂.randGameValue_restrict_mono ⟨[], nil_mem_discretizedInstances m (2 ^ k₁)⟩
    (discretizedInstances_dyadic_mono m hk)
    (onlineBinStretching_restrict_bddAbove (discretizedInstances_subset m (2 ^ k₂)))
    (onlineBinStretching_restrict_bddBelow (nil_mem_discretizedInstances m (2 ^ k₁))
      (discretizedInstances_subset m (2 ^ k₁)))

/-- Every dyadic lower bound `dyadicGameValue m k` is at most
`(onlineBinStretchingGame m).randGameValue`. -/
theorem dyadicGameValue_le_randGameValue {m : ℕ} [NeZero m] (k : ℕ) :
    dyadicGameValue m k ≤ (onlineBinStretchingGame m).randGameValue :=
  (onlineBinStretchingGame m).randGameValue_restrict_mono
    ⟨[], nil_mem_discretizedInstances m (2 ^ k)⟩ (discretizedInstances_subset m (2 ^ k))
    onlineBinStretchingGame_rand_bddAbove
    (onlineBinStretching_restrict_bddBelow (nil_mem_discretizedInstances m (2 ^ k))
      (discretizedInstances_subset m (2 ^ k)))

/-- Trivial upper bound `(onlineBinStretchingGame m).randGameValue ≤ m`. -/
theorem randGameValue_onlineBinStretching_le_bins {m : ℕ} [NeZero m] :
    (onlineBinStretchingGame m).randGameValue ≤ (m : ℝ) := by
  let A₀ : BehavioralOnlineAlg ℝ (Fin m) := ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const⟩
  refine ((onlineBinStretchingGame m).randGameValue_le_randWorstCase A₀
    (onlineBinStretching_restrict_bddBelow (S := (onlineBinStretchingGame m).instances)
      (fitsInUnitBins_nil m) subset_rfl)).trans
    ((onlineBinStretchingGame m).randWorstCase_le A₀ ⟨[], fitsInUnitBins_nil m⟩ fun I hI ↦ ?_)
  have hint := integral_mono ((onlineBinStretchingGame m).integrable_payoff_run A₀ I)
    (integrable_const (m : ℝ)) fun ω ↦ stretchingPayoff_le_bins hI (A₀.run I ω)
  simpa [RequestAnswerGame.expectedPayoff_def, integral_const, smul_eq_mul] using hint

/-! ### Step 1 & Step 2: Diagonal Behavioral Limit and Perturbation Bound -/

/-- Union `⋃ k : ℕ, DiscretizedInstances m (2 ^ k)` of all dyadic discretized instances. -/
def DyadicInstances (m : ℕ) : Set (List ℝ) := ⋃ k : ℕ, DiscretizedInstances m (2 ^ k)
theorem dyadicInstances_def (m : ℕ) :
    DyadicInstances m = ⋃ k : ℕ, DiscretizedInstances m (2 ^ k) := by rfl
@[simp, grind =] theorem mem_dyadicInstances_iff {m : ℕ} {I : List ℝ} :
    I ∈ DyadicInstances m ↔ ∃ k : ℕ, I ∈ DiscretizedInstances m (2 ^ k) := Set.mem_iUnion
theorem dyadicInstances_subset (m : ℕ) :
    DyadicInstances m ⊆ (onlineBinStretchingGame m).instances :=
  fun _ hI ↦ let ⟨_, hk⟩ := mem_dyadicInstances_iff.mp hI; hk.1

/-- Taking a prefix preserves `FitsInUnitBins`. -/
theorem FitsInUnitBins.take {m : ℕ} {I : List ℝ} (hI : FitsInUnitBins m I) (r : ℕ) :
    FitsInUnitBins m (I.take r) :=
  hI.of_emb_le (fun x hx ↦ hI.1 x (List.mem_of_mem_take hx))
    ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (List.length_take_le' r I)⟩,
     fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    fun _ ↦ by simp only [List.getElem_take]; exact le_rfl

theorem mem_discretizedInstances_take {m g : ℕ} {I : List ℝ}
    (hI : I ∈ DiscretizedInstances m g) (r : ℕ) : I.take r ∈ DiscretizedInstances m g :=
  ⟨hI.1.take r, fun x hx ↦ hI.2 x (List.mem_of_mem_take hx)⟩
theorem mem_dyadicInstances_take {m : ℕ} {I : List ℝ} (hI : I ∈ DyadicInstances m) (r : ℕ) :
    I.take r ∈ DyadicInstances m :=
  let ⟨k, hk⟩ := mem_dyadicInstances_iff.mp hI
  mem_dyadicInstances_iff.mpr ⟨k, mem_discretizedInstances_take hk r⟩

/-- Countability of `DiscretizedInstances m g` for `g > 0`. -/
theorem countable_discretizedInstances (m : ℕ) {g : ℕ} (hg : 0 < g) :
    (DiscretizedInstances m g).Countable := by
  have hunion : DiscretizedInstances m g =
      ⋃ n : ℕ, {I ∈ DiscretizedInstances m g | I.length = n} := by ext I; simp
  rw [hunion]
  exact Set.countable_iUnion fun n ↦ (finite_discretizedInstances_length_eq m hg n).countable

/-- Countability of `DyadicInstances m` and its fixed-length slices. -/
theorem countable_dyadicInstances (m : ℕ) : (DyadicInstances m).Countable :=
  Set.countable_iUnion fun _ ↦ countable_discretizedInstances m (by positivity)
theorem countable_dyadicInstances_length_eq (m n : ℕ) :
    {I ∈ DyadicInstances m | I.length = n}.Countable :=
  (countable_dyadicInstances m).mono fun _ h ↦ h.1

private theorem countable_dyadicReqTuples (m n : ℕ) :
    {req : Fin n → ℝ | List.ofFn req ∈ DyadicInstances m}.Countable :=
  (countable_dyadicInstances m).preimage fun _ _ hEq ↦
    funext fun j ↦ by simpa using congrArg (fun l ↦ l[j.1]?) hEq

private theorem measurable_of_countable_support {X Y : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    {S : Set X} (hS : S.Countable) {f : X → Y} {y₀ : Y} (hconst : ∀ x ∉ S, f x = y₀) :
    Measurable f := fun U _ ↦ by
  classical
  have hsplit : f ⁻¹' U = ((f ⁻¹' U) ∩ S) ∪ ((f ⁻¹' U) ∩ Sᶜ) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
    exact ⟨fun h ↦ if hx : x ∈ S then Or.inl ⟨h, hx⟩ else Or.inr ⟨h, hx⟩,
      fun h ↦ h.elim And.left And.left⟩
  rw [hsplit]; refine MeasurableSet.union ((hS.mono Set.inter_subset_right).measurableSet) ?_
  by_cases hy₀ : y₀ ∈ U
  · have hEq : (f ⁻¹' U) ∩ Sᶜ = Sᶜ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨And.right, fun hx ↦ ⟨hconst x hx ▸ hy₀, hx⟩⟩
    rw [hEq]; exact hS.measurableSet.compl
  · have hEq : (f ⁻¹' U) ∩ Sᶜ = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hU hx ↦ hy₀ (hconst x hx ▸ hU)
    rw [hEq]; exact MeasurableSet.empty

private noncomputable def chooseSublimLexMin {m i : ℕ}
    (u : ℕ → (Fin i → Fin m) → Fin m → ℝ) (hu : ∀ r : ℕ, u r ∈ StepProbSpace m i) :
    {P : (Fin i → Fin m) → Fin m → ℝ // P ∈ sublim u ∧ P ∈ StepProbSpace m i} := by
  let N := Fintype.card ((Fin i → Fin m) × Fin m)
  let eIdx : Fin N ≃ (Fin i → Fin m) × Fin m :=
    (Fintype.equivFin ((Fin i → Fin m) × Fin m)).symm
  let flatten : ((Fin i → Fin m) → Fin m → ℝ) → (Fin N → ℝ) :=
    fun P idx ↦ P (eIdx idx).1 (eIdx idx).2
  let unflatten : (Fin N → ℝ) → ((Fin i → Fin m) → Fin m → ℝ) :=
    fun v D d ↦ v (eIdx.symm (D, d))
  have hcont_flat : Continuous flatten :=
    continuous_pi fun idx ↦ (continuous_apply (eIdx idx).2).comp (continuous_apply (eIdx idx).1)
  have hK_sub := IsCompact.isCompact_sublim (isCompact_stepProbSpace m i) hu
  have hne_sub := IsCompact.sublim_nonempty (isCompact_stepProbSpace m i) hu
  have hsub_space := IsClosed.sublim_subset (isCompact_stepProbSpace m i).isClosed hu
  have hex := IsCompact.exists_isLeast_piLex (hK_sub.image hcont_flat) (hne_sub.image flatten)
  let vStar : Fin N → ℝ := Classical.choose hex
  refine ⟨unflatten vStar, ?_⟩
  obtain ⟨P₀, hP₀_sub, hP₀_eq⟩ := (Classical.choose_spec hex).1
  have hunflat_eq : unflatten vStar = P₀ := by
    dsimp [vStar]; rw [← hP₀_eq]; funext D d; simp [unflatten, flatten]
  exact hunflat_eq ▸ ⟨hP₀_sub, hsub_space hP₀_sub⟩

private noncomputable def enumInfinite (S : Set ℕ) (hS : S.Infinite) : ℕ → ℕ
  | 0 => hS.nonempty.some
  | r + 1 => (hS.sdiff (Set.finite_le_nat (enumInfinite S hS r))).nonempty.some
private theorem enumInfinite_mem (S : Set ℕ) (hS : S.Infinite) : ∀ r, enumInfinite S hS r ∈ S
  | 0 => hS.nonempty.some_mem
  | r + 1 => ((hS.sdiff (Set.finite_le_nat (enumInfinite S hS r))).nonempty.some_mem).1
private theorem enumInfinite_strictMono (S : Set ℕ) (hS : S.Infinite) :
    StrictMono (enumInfinite S hS) :=
  strictMono_nat_of_lt_succ fun r ↦
    not_le.mp ((hS.sdiff (Set.finite_le_nat (enumInfinite S hS r))).nonempty.some_mem).2

private noncomputable def stepTol (m : ℕ) (ε : ℝ) (i : ℕ) : ℝ :=
  ε / ((m : ℝ) ^ 2 * (2 : ℝ) ^ (i + 1))
private theorem stepTol_pos {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    0 < stepTol m ε i := by
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  unfold stepTol; positivity

private noncomputable def selectStepLim {m : ℕ} (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m))
    (prev : {S : Set ℕ // S.Infinite}) (i : ℕ) (req : Fin (i + 1) → ℝ) :
    {P : (Fin i → Fin m) → Fin m → ℝ //
      P ∈ sublim (fun r D d ↦ (A_seq (enumInfinite prev.1 prev.2 r)).stepProb i (req, D) d) ∧
      P ∈ StepProbSpace m i} :=
  chooseSublimLexMin
    (fun r D d ↦ (A_seq (enumInfinite prev.1 prev.2 r)).stepProb i (req, D) d) fun r ↦
    ⟨fun D d ↦ ⟨(A_seq (enumInfinite prev.1 prev.2 r)).stepProb_nonneg i (req, D) d,
      (A_seq (enumInfinite prev.1 prev.2 r)).stepProb_le_one i (req, D) d⟩,
     fun D ↦ (A_seq (enumInfinite prev.1 prev.2 r)).sum_stepProb_eq_one i (req, D)⟩

private noncomputable def diagPrefixData (m : ℕ) [NeZero m] (ε : ℝ) (hε : 0 < ε)
    (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m)) :
    (n : ℕ) → (Fin n → ℝ) → {S : Set ℕ // S.Infinite}
  | 0, _ => ⟨Set.univ, Set.infinite_univ⟩
  | i + 1, req =>
    let prev := diagPrefixData m ε hε A_seq i (Fin.init req)
    let sel := selectStepLim A_seq prev i req
    ⟨{j ∈ prev.1 | ∀ (D : Fin i → Fin m) (d : Fin m),
        |sel.1 D d - (A_seq j).stepProb i (req, D) d| ≤ stepTol m ε i}, by
      obtain ⟨φ, hφ_mono, hφ_lim⟩ := sel.2.1
      have hcoord_ev : ∀ (D : Fin i → Fin m) (d : Fin m),
          ∀ᶠ r in atTop,
            |sel.1 D d - (A_seq (enumInfinite prev.1 prev.2 (φ r))).stepProb i (req, D) d| ≤
              stepTol m ε i := fun D d ↦ by
        have htend := (((continuous_apply d).comp (continuous_apply D)).tendsto sel.1).comp hφ_lim
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (stepTol m ε i) (stepTol_pos hε i)
        refine eventually_atTop.mpr ⟨N, fun r hr ↦ ?_⟩
        have hlt := hN r hr; rw [Real.dist_eq, abs_sub_comm] at hlt; exact hlt.le
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (eventually_all.mpr fun D ↦ eventually_all.mpr fun d ↦ hcoord_ev D d)
      have hinj := ((enumInfinite_strictMono prev.1 prev.2).comp hφ_mono).injective
      refine ((Set.Ici_infinite N).image hinj.injOn).mono fun j hj ↦ ?_
      rcases hj with ⟨r, hr, rfl⟩
      exact ⟨enumInfinite_mem prev.1 prev.2 (φ r), hN r hr⟩⟩

private noncomputable def diagLimProb (m : ℕ) [NeZero m] (ε : ℝ) (hε : 0 < ε)
    (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m)) (i : ℕ) (req : Fin (i + 1) → ℝ) :
    (Fin i → Fin m) → Fin m → ℝ :=
  (selectStepLim A_seq (diagPrefixData m ε hε A_seq i (Fin.init req)) i req).1
private theorem diagLimProb_mem_stepProbSpace {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε)
    (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m)) (i : ℕ) (req : Fin (i + 1) → ℝ) :
    diagLimProb m ε hε A_seq i req ∈ StepProbSpace m i :=
  (selectStepLim A_seq (diagPrefixData m ε hε A_seq i (Fin.init req)) i req).2.2
private theorem diagPrefixData_subset_init {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε)
    (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m)) (i : ℕ) (req : Fin (i + 1) → ℝ) :
    (diagPrefixData m ε hε A_seq (i + 1) req).1 ⊆
      (diagPrefixData m ε hε A_seq i (Fin.init req)).1 := fun _ hj ↦ hj.1
private theorem diagPrefixData_close {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε)
    (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m)) (i : ℕ) (req : Fin (i + 1) → ℝ)
    {j : ℕ} (hj : j ∈ (diagPrefixData m ε hε A_seq (i + 1) req).1)
    (D : Fin i → Fin m) (d : Fin m) :
    |diagLimProb m ε hε A_seq i req D d - (A_seq j).stepProb i (req, D) d| ≤ stepTol m ε i :=
  hj.2 D d

/-- Diagonal behavioral online algorithm `A^{∞,ε}`: samples decisions via `sampleFin` from
`diagLimProb` on dyadic request prefixes and defaults to bin `0` off `DyadicInstances m`. -/
noncomputable def diagBehavioralAlg (m : ℕ) [NeZero m] (ε : ℝ) (hε : 0 < ε)
    (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m)) : BehavioralOnlineAlg ℝ (Fin m) where
  step i q :=
    sampleFin m (@ite _ (List.ofFn q.1.1 ∈ DyadicInstances m) (Classical.propDecidable _)
      (diagLimProb m ε hε A_seq i q.1.1 q.1.2) (fun d ↦ if d = 0 then 1 else 0)) q.2
  measurable_step i := by
    let pFun : StepHistory ℝ (Fin m) i → Fin m → ℝ := fun h ↦
      @ite _ (List.ofFn h.1 ∈ DyadicInstances m) (Classical.propDecidable _)
        (diagLimProb m ε hε A_seq i h.1 h.2) (fun d ↦ if d = 0 then 1 else 0)
    refine measurable_sampleFin_joint pFun fun d ↦ ?_
    have hS_count : ({req : Fin (i + 1) → ℝ | List.ofFn req ∈ DyadicInstances m} ×ˢ
        (Set.univ : Set (Fin i → Fin m))).Countable :=
      (countable_dyadicReqTuples m (i + 1)).prod Set.countable_univ
    refine measurable_of_countable_support hS_count (y₀ := if d = 0 then 1 else 0) fun h hh ↦ ?_
    have hnot : List.ofFn h.1 ∉ DyadicInstances m := fun hmem ↦ hh ⟨hmem, trivial⟩
    dsimp [pFun]
    rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hbad ↦
      False.elim (hnot hbad)]

private theorem diagBehavioralAlg_stepProb_dyadic {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε)
    (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m)) (i : ℕ) (h : StepHistory ℝ (Fin m) i)
    (hmem : List.ofFn h.1 ∈ DyadicInstances m) (d : Fin m) :
    (diagBehavioralAlg m ε hε A_seq).stepProb i h d =
      diagLimProb m ε hε A_seq i h.1 h.2 d := by
  have hP := diagLimProb_mem_stepProbSpace hε A_seq i h.1
  rw [BehavioralOnlineAlg.stepProb_def]
  have hset : {ω : SamplePoint | (diagBehavioralAlg m ε hε A_seq).step i (h, ω) = d} =
      {ω : SamplePoint | sampleFin m (diagLimProb m ε hε A_seq i h.1 h.2) ω = d} := by
    ext ω; simp only [Set.mem_ofPred_eq, diagBehavioralAlg]
    rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hbad ↦
      False.elim (hbad hmem)]
  exact hset ▸ samplePointMeasure_real_sampleFin _ (fun j ↦ (hP.1 h.2 j).1) (hP.2 h.2) d

private def concatDec {m len : ℕ} (r rem : ℕ) (hlen : r + rem = len)
    (D : Fin r → Fin m) (E : Fin rem → Fin m) : Fin len → Fin m :=
  fun j ↦ if hj : j.1 < r then D ⟨j.1, hj⟩ else E ⟨j.1 - r, by omega⟩

private noncomputable def suffixExpectedPayoff (m : ℕ) (A : BehavioralOnlineAlg ℝ (Fin m))
    (I : List ℝ) : (rem : ℕ) → (r : ℕ) → (r + rem = I.length) → (Fin r → Fin m) → ℝ
  | 0, r, _, D => stretchingPayoff m I (List.ofFn fun j : Fin I.length ↦ D ⟨j.1, by omega⟩)
  | rem + 1, r, _, D =>
    ∑ d : Fin m, A.stepProb r ((fun j : Fin (r + 1) ↦ I[j.1]'(by omega)), D) d *
      suffixExpectedPayoff m A I rem (r + 1) (by omega) (Fin.snoc D d)

/-- Partial expected payoff `e_{r, D}(I)` from step `r ≤ I.length` given prior decisions
`D : Fin r → Fin m`. -/
noncomputable def partialExpectedPayoff (m : ℕ) (A : BehavioralOnlineAlg ℝ (Fin m))
    (I : List ℝ) (r : ℕ) (hr : r ≤ I.length) (D : Fin r → Fin m) : ℝ :=
  suffixExpectedPayoff m A I (I.length - r) r (Nat.add_sub_of_le hr) D

private theorem suffixExpectedPayoff_bounds {m : ℕ} [NeZero m]
    (A : BehavioralOnlineAlg ℝ (Fin m)) {I : List ℝ} (hI : FitsInUnitBins m I) :
    ∀ (rem r : ℕ) (hlen : r + rem = I.length) (D : Fin r → Fin m),
      0 ≤ suffixExpectedPayoff m A I rem r hlen D ∧
        suffixExpectedPayoff m A I rem r hlen D ≤ (m : ℝ)
  | 0, _, _, _ => ⟨stretchingPayoff_nonneg hI _, stretchingPayoff_le_bins hI _⟩
  | rem + 1, r, hlen, D => by
    let req : Fin (r + 1) → ℝ := fun j ↦ I[j.1]'(by omega)
    refine ⟨Finset.sum_nonneg fun d _ ↦ mul_nonneg (A.stepProb_nonneg r (req, D) d)
      (suffixExpectedPayoff_bounds A hI rem (r + 1) (by omega) (Fin.snoc D d)).1, ?_⟩
    calc
      (∑ d : Fin m, A.stepProb r (req, D) d *
          suffixExpectedPayoff m A I rem (r + 1) (by omega) (Fin.snoc D d))
        ≤ ∑ d : Fin m, A.stepProb r (req, D) d * (m : ℝ) :=
            Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
              (suffixExpectedPayoff_bounds A hI rem (r + 1) (by omega) (Fin.snoc D d)).2
              (A.stepProb_nonneg r (req, D) d)
      _ = (m : ℝ) := by rw [← Finset.sum_mul, A.sum_stepProb_eq_one, one_mul]

private theorem suffixExpectedPayoff_eq_sum_prod {m : ℕ}
    (A : BehavioralOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    ∀ (rem r : ℕ) (hlen : r + rem = I.length) (D : Fin r → Fin m),
      suffixExpectedPayoff m A I rem r hlen D =
        ∑ E : Fin rem → Fin m,
          (∏ q : Fin rem,
            A.stepProb (r + q.1)
              ((fun j : Fin (r + q.1 + 1) ↦ I[j.1]'(by omega)),
               (fun j : Fin (r + q.1) ↦ concatDec r rem hlen D E ⟨j.1, by omega⟩)) (E q)) *
            stretchingPayoff m I (List.ofFn (concatDec r rem hlen D E))
  | 0, r, hlen, D => by
    have huniq : (Finset.univ : Finset (Fin 0 → Fin m)) = {Fin.elim0} := by
      ext E
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim E Fin.elim0
    rw [huniq, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, suffixExpectedPayoff]
    congr 2; funext j; have hj : j.1 < r := by omega
    simp [concatDec, hj]
  | rem + 1, r, hlen, D => by
    dsimp [suffixExpectedPayoff]
    simp_rw [suffixExpectedPayoff_eq_sum_prod A I rem (r + 1) (by omega), Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let eCons : Fin m × (Fin rem → Fin m) ≃ (Fin (rem + 1) → Fin m) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun E ↦ (E 0, Fin.tail E)
        left_inv := fun p ↦ by cases p; ext <;> simp
        right_inv := fun E ↦ Fin.cons_self_tail E }
    rw [← eCons.sum_comp]; refine Finset.sum_congr rfl fun ⟨d, E'⟩ _ ↦ ?_; dsimp [eCons]
    have hconcat : concatDec r (rem + 1) hlen D (Fin.cons d E') =
        concatDec (r + 1) rem (by omega) (Fin.snoc D d) E' := by
      funext j; dsimp [concatDec]
      rcases lt_trichotomy j.1 r with hlt | heq | hgt
      · rw [dite_eq_left hlt, dite_eq_left (by omega)]
        simp [Fin.snoc, hlt]
      · have hlt' : j.1 < r + 1 := by omega
        rw [dite_eq_right (by omega), dite_eq_left hlt']
        have hsub0 : (⟨j.1 - r, by omega⟩ : Fin (rem + 1)) = 0 := Fin.ext (by simp [heq])
        have hlast : (⟨j.1, hlt'⟩ : Fin (r + 1)) = Fin.last r := Fin.ext heq
        rw [hsub0, hlast, Fin.cons_zero, Fin.snoc_last]
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have hsucc : (⟨j.1 - r, by omega⟩ : Fin (rem + 1)) =
            (⟨j.1 - (r + 1), by omega⟩ : Fin rem).succ := Fin.ext (by simp; omega)
        rw [hsucc, Fin.cons_succ]
    simp only [hconcat, Fin.prod_univ_succ]; rw [← mul_assoc]; congr 1; congr 1
    · simp only [Fin.val_zero, Fin.cons_zero]
      have hh : ((fun j : Fin (r + 1) ↦ I[j.1]'(by omega)), D) =
          ((fun j : Fin (r + 0 + 1) ↦ I[j.1]'(by omega)),
           fun j : Fin (r + 0) ↦ concatDec (len := I.length) (r + 1) rem (by omega)
             (Fin.snoc D d) E' ⟨j.1, by omega⟩) :=
        Prod.ext rfl (funext fun j ↦ by
          dsimp [concatDec]; rw [dite_eq_left (by omega)]; simp [Fin.snoc, j.2])
      rw [hh]; rfl
    · refine Finset.prod_congr rfl fun q _ ↦ ?_
      simp only [Fin.val_succ, Fin.cons_succ]
      have hcongr : ∀ (i₁ i₂ : ℕ) (_ : i₁ = i₂) (_ : i₂ < I.length),
          A.stepProb i₁ ((fun j : Fin (i₁ + 1) ↦ I[j.1]'(by omega)),
            (fun j : Fin i₁ ↦ concatDec (len := I.length) (r + 1) rem (by omega)
              (Fin.snoc D d) E' ⟨j.1, by omega⟩)) (E' q) =
          A.stepProb i₂ ((fun j : Fin (i₂ + 1) ↦ I[j.1]'(by omega)),
            (fun j : Fin i₂ ↦ concatDec (len := I.length) (r + 1) rem (by omega)
              (Fin.snoc D d) E' ⟨j.1, by omega⟩)) (E' q) := by rintro i₁ _ rfl _; rfl
      exact hcongr (r + 1 + q.1) (r + (q.1 + 1)) (by omega) (by omega)

/-- At step `r = 0`, `partialExpectedPayoff` equals `(onlineBinStretchingGame m).expectedPayoff`. -/
theorem partialExpectedPayoff_zero_eq_expectedPayoff {m : ℕ}
    (A : BehavioralOnlineAlg ℝ (Fin m)) (I : List ℝ) :
    partialExpectedPayoff m A I 0 (Nat.zero_le _) Fin.elim0 =
      (onlineBinStretchingGame m).expectedPayoff A I := by
  rw [partialExpectedPayoff, suffixExpectedPayoff_eq_sum_prod,
    expectedPayoff_eq_sum_prod_len A I rfl]
  simp only [Nat.sub_zero]; refine Finset.sum_congr rfl fun E _ ↦ ?_
  have hconcat : concatDec 0 I.length (Nat.zero_add _) Fin.elim0 E = E :=
    funext fun j ↦ by simp [concatDec]
  rw [hconcat]; congr 1; refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hz : ∀ (a b : ℕ) (_ : a = b) (_ : b < I.length),
      A.stepProb a ((fun j : Fin (a + 1) ↦ I[j.1]'(by omega)),
        (fun j : Fin a ↦ E ⟨j.1, by omega⟩)) (E q) =
      A.stepProb b ((fun j : Fin (b + 1) ↦ I[j.1]'(by omega)),
        (fun j : Fin b ↦ E ⟨j.1, by omega⟩)) (E q) := by rintro a _ rfl _; rfl
  exact hz (0 + q.1) q.1 (Nat.zero_add q.1) q.2
private theorem suffixExpectedPayoff_sub_le {m : ℕ} [NeZero m]
    (A B : BehavioralOnlineAlg ℝ (Fin m)) {I : List ℝ} (hI : FitsInUnitBins m I)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ (r : ℕ) (hr : r < I.length) (D : Fin r → Fin m) (d : Fin m),
      |A.stepProb r ((fun j : Fin (r + 1) ↦ I[j.1]'(by omega)), D) d -
        B.stepProb r ((fun j : Fin (r + 1) ↦ I[j.1]'(by omega)), D) d| ≤ stepTol m ε r) :
    ∀ (rem r : ℕ) (hlen : r + rem = I.length) (D : Fin r → Fin m),
      |suffixExpectedPayoff m A I rem r hlen D - suffixExpectedPayoff m B I rem r hlen D| ≤
        ε / (2 : ℝ) ^ r
  | 0, _, _, _ => by simp only [suffixExpectedPayoff, sub_self, abs_zero]; positivity
  | rem + 1, r, hlen, D => by
    let req : Fin (r + 1) → ℝ := fun j ↦ I[j.1]'(by omega)
    let pA : Fin m → ℝ := A.stepProb r (req, D); let pB : Fin m → ℝ := B.stepProb r (req, D)
    let eA : Fin m → ℝ := fun d ↦ suffixExpectedPayoff m A I rem (r + 1) (by omega) (Fin.snoc D d)
    let eB : Fin m → ℝ := fun d ↦ suffixExpectedPayoff m B I rem (r + 1) (by omega) (Fin.snoc D d)
    have heA_bds : ∀ d : Fin m, 0 ≤ eA d ∧ eA d ≤ (m : ℝ) := fun d ↦
      suffixExpectedPayoff_bounds A hI rem (r + 1) (by omega) (Fin.snoc D d)
    have hih : ∀ d : Fin m, |eA d - eB d| ≤ ε / (2 : ℝ) ^ (r + 1) := fun d ↦
      suffixExpectedPayoff_sub_le A B hI hε hclose rem (r + 1) (by omega) (Fin.snoc D d)
    change |(∑ d : Fin m, pA d * eA d) - ∑ d : Fin m, pB d * eB d| ≤ ε / (2 : ℝ) ^ r
    have hsum_split : (∑ d : Fin m, pA d * eA d) - (∑ d : Fin m, pB d * eB d) =
        (∑ d : Fin m, pB d * (eA d - eB d)) + ∑ d : Fin m, (pA d - pB d) * eA d := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_split]; refine (abs_add_le _ _).trans ?_
    have hterm₁ : |∑ d : Fin m, pB d * (eA d - eB d)| ≤ ε / (2 : ℝ) ^ (r + 1) := by
      calc
        _ ≤ ∑ d : Fin m, pB d * |eA d - eB d| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ ↦ by
                rw [abs_mul, abs_of_nonneg (B.stepProb_nonneg r (req, D) d)]))
        _ ≤ ∑ d : Fin m, pB d * (ε / (2 : ℝ) ^ (r + 1)) := Finset.sum_le_sum fun d _ ↦
              mul_le_mul_of_nonneg_left (hih d) (B.stepProb_nonneg r (req, D) d)
        _ = ε / (2 : ℝ) ^ (r + 1) := by rw [← Finset.sum_mul, B.sum_stepProb_eq_one, one_mul]
    have hterm₂ : |∑ d : Fin m, (pA d - pB d) * eA d| ≤ ε / (2 : ℝ) ^ (r + 1) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      calc
        _ ≤ ∑ d : Fin m, |pA d - pB d| * eA d :=
              (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ ↦ by
                rw [abs_mul, abs_of_nonneg (heA_bds d).1]))
        _ ≤ ∑ _ : Fin m, stepTol m ε r * (m : ℝ) := Finset.sum_le_sum fun d _ ↦
              mul_le_mul (hclose r (by omega) D d) (heA_bds d).2 (heA_bds d).1
                (by unfold stepTol; positivity)
        _ = (m : ℝ) * (stepTol m ε r * (m : ℝ)) := by simp
        _ = ε / (2 : ℝ) ^ (r + 1) := by unfold stepTol; field_simp
    have hsum_halves : ε / (2 : ℝ) ^ (r + 1) + ε / (2 : ℝ) ^ (r + 1) = ε / (2 : ℝ) ^ r := by
      rw [pow_succ]; ring
    linarith
/-- Full expected-payoff perturbation bound: if `A` and `B` have step probabilities within
`ε / (m^2 * 2^(r + 1))` along prefixes of a valid instance `I`, then their expected payoffs on `I`
differ by at most `ε`. -/
theorem expectedPayoff_sub_le_of_stepProb_close {m : ℕ} [NeZero m]
    (A B : BehavioralOnlineAlg ℝ (Fin m)) {I : List ℝ} (hI : FitsInUnitBins m I)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ (r : ℕ) (hr : r < I.length) (D : Fin r → Fin m) (d : Fin m),
      |A.stepProb r ((fun j : Fin (r + 1) ↦ I[j.1]'(by omega)), D) d -
        B.stepProb r ((fun j : Fin (r + 1) ↦ I[j.1]'(by omega)), D) d| ≤
        ε / ((m : ℝ) ^ 2 * (2 : ℝ) ^ (r + 1))) :
    |(onlineBinStretchingGame m).expectedPayoff A I -
      (onlineBinStretchingGame m).expectedPayoff B I| ≤ ε := by
  rw [← partialExpectedPayoff_zero_eq_expectedPayoff A I,
    ← partialExpectedPayoff_zero_eq_expectedPayoff B I]
  simpa [partialExpectedPayoff] using
    suffixExpectedPayoff_sub_le A B hI hε hclose I.length 0 (Nat.zero_add _) Fin.elim0
private theorem diagPrefixData_subset_prefix {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε)
    (A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m)) (I : List ℝ) {k : ℕ} (hk : k ≤ I.length) :
    (diagPrefixData m ε hε A_seq I.length (fun j ↦ I[j.1])).1 ⊆
      (diagPrefixData m ε hε A_seq k (fun j ↦ I[j.1]'(lt_of_lt_of_le j.2 hk))).1 := by
  have hstep : ∀ (d : ℕ) (hd : k + d ≤ I.length),
      (diagPrefixData m ε hε A_seq (k + d) (fun j ↦ I[j.1]'(lt_of_lt_of_le j.2 hd))).1 ⊆
        (diagPrefixData m ε hε A_seq k (fun j ↦ I[j.1]'(lt_of_lt_of_le j.2 hk))).1 := fun d hd ↦ by
    induction d with
    | zero => exact subset_rfl
    | succ d ih =>
      have hd' : k + d ≤ I.length := by omega
      have hinit : Fin.init (fun j : Fin (k + (d + 1)) ↦ I[j.1]'(lt_of_lt_of_le j.2 hd)) =
          fun j : Fin (k + d) ↦ I[j.1]'(lt_of_lt_of_le j.2 hd') := rfl
      exact (diagPrefixData_subset_init hε A_seq (k + d) _).trans (hinit ▸ ih hd')
  have hsub := hstep (I.length - k) (by omega)
  have hcongr : ∀ (n₁ n₂ : ℕ) (_ : n₁ = n₂) (h₁ : n₁ ≤ I.length) (h₂ : n₂ ≤ I.length),
      (diagPrefixData m ε hε A_seq n₁ (fun j ↦ I[j.1]'(lt_of_lt_of_le j.2 h₁))).1 =
        (diagPrefixData m ε hε A_seq n₂ (fun j ↦ I[j.1]'(lt_of_lt_of_le j.2 h₂))).1 := by
    rintro n₁ _ rfl _ _; rfl
  rwa [hcongr (k + (I.length - k)) I.length (Nat.add_sub_of_le hk) (by omega) le_rfl] at hsub
/-- Existence of a `1 / (k + 1)`-optimal behavioral algorithm sequence and resulting `(L + ε)`
competitiveness of `diagBehavioralAlg` across all `DyadicInstances m`. -/
theorem exists_diagBehavioralAlg_competitive_dyadic {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε) :
    ∃ A_inf : BehavioralOnlineAlg ℝ (Fin m), ∀ I ∈ DyadicInstances m,
      (onlineBinStretchingGame m).expectedPayoff A_inf I ≤ (⨆ k : ℕ, dyadicGameValue m k) + ε := by
  let L : ℝ := ⨆ k : ℕ, dyadicGameValue m k
  have hbabove_L : BddAbove (Set.range (dyadicGameValue m)) :=
    ⟨(onlineBinStretchingGame m).randGameValue, fun _ ⟨k, hk⟩ ↦
      hk ▸ dyadicGameValue_le_randGameValue k⟩
  have hex_seq : ∀ k : ℕ, ∃ A : BehavioralOnlineAlg ℝ (Fin m),
      ((onlineBinStretchingGame m).restrict (DiscretizedInstances m (2 ^ k))).randWorstCase A ≤
        dyadicGameValue m k + 1 / ((k : ℝ) + 1) := fun k ↦ by
    let Gk := (onlineBinStretchingGame m).restrict (DiscretizedInstances m (2 ^ k))
    let A₀ : BehavioralOnlineAlg ℝ (Fin m) := ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const⟩
    have hne : (Set.range Gk.randWorstCase).Nonempty := ⟨Gk.randWorstCase A₀, A₀, rfl⟩
    obtain ⟨_, ⟨A, rfl⟩, hA⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right Gk.randGameValue (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨A, hA.le⟩
  let A_seq : ℕ → BehavioralOnlineAlg ℝ (Fin m) := fun k ↦ Classical.choose (hex_seq k)
  have hA_seq : ∀ k : ℕ,
      ((onlineBinStretchingGame m).restrict (DiscretizedInstances m (2 ^ k))).randWorstCase
        (A_seq k) ≤ L + 1 / ((k : ℝ) + 1) := fun k ↦
    (Classical.choose_spec (hex_seq k)).trans (add_le_add_left (le_ciSup hbabove_L k) _)
  refine ⟨diagBehavioralAlg m ε hε A_seq, fun I hI ↦ ?_⟩
  have hfit : FitsInUnitBins m I := dyadicInstances_subset m hI
  obtain ⟨k₀, hk₀⟩ := mem_dyadicInstances_iff.mp hI
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hη
  let GI := diagPrefixData m ε hε A_seq I.length (fun j ↦ I[j.1])
  obtain ⟨j, hjGI, hj_not_lt⟩ := (GI.2.sdiff (Set.finite_lt_nat (max k₀ K₁))).nonempty
  have hjK : max k₀ K₁ ≤ j := not_lt.mp hj_not_lt
  have hIj : I ∈ DiscretizedInstances m (2 ^ j) :=
    discretizedInstances_dyadic_mono m (le_trans (le_max_left k₀ K₁) hjK) hk₀
  have hAj_bound : (onlineBinStretchingGame m).expectedPayoff (A_seq j) I ≤ L + η := by
    have h1 : (onlineBinStretchingGame m).expectedPayoff (A_seq j) I ≤
        ((onlineBinStretchingGame m).restrict
          (DiscretizedInstances m (2 ^ j))).randWorstCase (A_seq j) :=
      le_csSup
        (onlineBinStretching_restrict_bddAbove (discretizedInstances_subset m (2 ^ j)) (A_seq j))
        ⟨I, hIj, rfl⟩
    have h2 : 1 / ((j : ℝ) + 1) ≤ η :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right k₀ K₁) hjK) 1)).trans hK₁.le
    have h3 := hA_seq j; linarith
  have hclose : ∀ (r : ℕ) (hr : r < I.length) (D : Fin r → Fin m) (d : Fin m),
      |(diagBehavioralAlg m ε hε A_seq).stepProb r
          ((fun q : Fin (r + 1) ↦ I[q.1]'(by omega)), D) d -
        (A_seq j).stepProb r ((fun q : Fin (r + 1) ↦ I[q.1]'(by omega)), D) d| ≤
        ε / ((m : ℝ) ^ 2 * (2 : ℝ) ^ (r + 1)) := fun r hr D d ↦ by
    let req_r : Fin (r + 1) → ℝ := fun q ↦ I[q.1]'(by omega)
    have hofFn_take : List.ofFn req_r = I.take (r + 1) := by
      apply List.ext_getElem
      · simp [List.length_take_of_le (Nat.succ_le_of_lt hr)]
      · intro q _ _; simp only [List.getElem_ofFn, List.getElem_take, req_r]
    rw [diagBehavioralAlg_stepProb_dyadic hε A_seq r (req_r, D)
      (hofFn_take ▸ mem_dyadicInstances_take hI (r + 1)) d]
    exact diagPrefixData_close hε A_seq r req_r
      (diagPrefixData_subset_prefix hε A_seq I (Nat.succ_le_of_lt hr) hjGI) D d
  have hdiff := expectedPayoff_sub_le_of_stepProb_close
    (diagBehavioralAlg m ε hε A_seq) (A_seq j) hfit hε.le hclose
  linarith [le_abs_self ((onlineBinStretchingGame m).expectedPayoff
    (diagBehavioralAlg m ε hε A_seq) I - (onlineBinStretchingGame m).expectedPayoff (A_seq j) I)]

/-! ### Step 3: Online Dyadic Floor Rounding and Main Convergence Theorems -/

/-- Base exponent `i₀ = ⌈log₂(2 / δ)⌉` guaranteeing `2 / δ ≤ 2 ^ i₀`. -/
noncomputable def dyadicBaseExp (δ : ℝ) : ℕ := Nat.clog 2 ⌈2 / δ⌉₊
theorem two_div_le_pow_dyadicBaseExp (δ : ℝ) : 2 / δ ≤ (2 : ℝ) ^ dyadicBaseExp δ := by
  calc
    2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil (2 / δ)
    _ ≤ ((2 ^ Nat.clog 2 ⌈2 / δ⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈2 / δ⌉₊
    _ = (2 : ℝ) ^ dyadicBaseExp δ := by simp [dyadicBaseExp]

/-- Stepwise online dyadic floor rounding `T^δ_i(y)` at `0`-indexed step `i`. -/
noncomputable def dyadicRoundStep (i₀ i : ℕ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else (⌊(2 : ℝ) ^ (i₀ + i + 1) * min y 1⌋₊ : ℝ) / (2 : ℝ) ^ (i₀ + i + 1)
theorem dyadicRoundStep_def (i₀ i : ℕ) (y : ℝ) : dyadicRoundStep i₀ i y =
    if y ≤ 0 then 0
    else (⌊(2 : ℝ) ^ (i₀ + i + 1) * min y 1⌋₊ : ℝ) / (2 : ℝ) ^ (i₀ + i + 1) := by rfl

/-- On `[0, 1]`, `dyadicRoundStep i₀ i y = ⌊2^(i₀ + i + 1) * y⌋₊ / 2^(i₀ + i + 1)`. -/
theorem dyadicRoundStep_of_mem_Icc (i₀ i : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    dyadicRoundStep i₀ i y =
      (⌊(2 : ℝ) ^ (i₀ + i + 1) * y⌋₊ : ℝ) / (2 : ℝ) ^ (i₀ + i + 1) := by
  dsimp [dyadicRoundStep]
  by_cases hle : y ≤ 0
  · have hy0 : y = 0 := le_antisymm hle hy.1; subst hy0; simp
  · rw [ite_eq_right_iff.mpr fun hbad ↦ False.elim (hle hbad), min_eq_left hy.2]

/-- Borel measurability of `dyadicRoundStep i₀ i : ℝ → ℝ`. -/
theorem measurable_dyadicRoundStep (i₀ i : ℕ) : Measurable (dyadicRoundStep i₀ i) := by
  have hmono : Monotone (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) := fun _ _ h ↦ Nat.cast_le.mpr (Nat.floor_mono h)
  have hcont : Continuous (fun y : ℝ ↦ (2 : ℝ) ^ (i₀ + i + 1) * min y 1) :=
    continuous_const.mul (continuous_id.min continuous_const)
  exact Measurable.ite measurableSet_Iic measurable_const
    ((hmono.measurable.comp hcont.measurable).div_const _)

/-- Nonnegativity and downward-rounding bounds for `dyadicRoundStep` on `[0, 1]`. -/
theorem dyadicRoundStep_bounds (i₀ i : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ dyadicRoundStep i₀ i y ∧ dyadicRoundStep i₀ i y ≤ y := by
  rw [dyadicRoundStep_of_mem_Icc i₀ i hy]
  let P : ℝ := (2 : ℝ) ^ (i₀ + i + 1); have hP : 0 < P := by positivity
  have hfl : (⌊P * y⌋₊ : ℝ) ≤ y * P := by
    rw [mul_comm y P]; exact Nat.floor_le (mul_nonneg hP.le hy.1)
  exact ⟨by positivity, (div_le_iff₀ hP).mpr hfl⟩

/-- Stepwise approximation error `y - dyadicRoundStep i₀ i y ≤ δ / 2^(i + 1)` on `[0, 1]`. -/
theorem sub_dyadicRoundStep_le {i₀ : ℕ} {δ : ℝ} (hδ : 0 < δ) (hi₀ : 2 / δ ≤ (2 : ℝ) ^ i₀)
    (i : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    y - dyadicRoundStep i₀ i y ≤ δ / (2 : ℝ) ^ (i + 1) := by
  rw [dyadicRoundStep_of_mem_Icc i₀ i hy]
  let P : ℝ := (2 : ℝ) ^ (i₀ + i + 1); have hP : 0 < P := by positivity
  have hlt : P * y < (⌊P * y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (P * y)
  have hdiff_le : y - (⌊P * y⌋₊ : ℝ) / P ≤ 1 / P := by
    rw [le_div_iff₀ hP, sub_mul, div_mul_cancel₀ _ hP.ne', mul_comm]; linarith
  have hinv_i₀ : 1 / (2 : ℝ) ^ i₀ ≤ δ / 2 := by
    have h := (div_le_iff₀ hδ).mp hi₀
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
  have hP_eq : 1 / P = (1 / (2 : ℝ) ^ i₀) / (2 : ℝ) ^ (i + 1) := by
    dsimp [P]; rw [Nat.add_assoc, pow_add]; field_simp
  calc
    y - (⌊P * y⌋₊ : ℝ) / P ≤ 1 / P := hdiff_le
    _ = (1 / (2 : ℝ) ^ i₀) / (2 : ℝ) ^ (i + 1) := hP_eq
    _ ≤ (δ / 2) / (2 : ℝ) ^ (i + 1) := div_le_div_of_nonneg_right hinv_i₀ (by positivity)
    _ ≤ δ / (2 : ℝ) ^ (i + 1) := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Online listwise dyadic floor rounding `T^δ(I)`. -/
noncomputable def dyadicRoundList (i₀ : ℕ) (I : List ℝ) : List ℝ :=
  List.ofFn fun k : Fin I.length ↦ dyadicRoundStep i₀ k.1 I[k.1]
theorem dyadicRoundList_def (i₀ : ℕ) (I : List ℝ) :
    dyadicRoundList i₀ I = List.ofFn fun k : Fin I.length ↦ dyadicRoundStep i₀ k.1 I[k.1] := by rfl
@[simp, grind =] theorem dyadicRoundList_length (i₀ : ℕ) (I : List ℝ) :
    (dyadicRoundList i₀ I).length = I.length := by simp [dyadicRoundList]
@[simp, grind =] theorem getElem_dyadicRoundList (i₀ : ℕ) (I : List ℝ) (k : ℕ) (hk : k < I.length) :
    (dyadicRoundList i₀ I)[k]'(by simp [hk]) = dyadicRoundStep i₀ k I[k] := by
  simp [dyadicRoundList]
theorem dyadicRoundList_eq_mapIdx (i₀ : ℕ) (I : List ℝ) :
    dyadicRoundList i₀ I = I.mapIdx (dyadicRoundStep i₀) := by
  apply List.ext_getElem <;> simp [dyadicRoundList]

private theorem sum_inv_two_pow_succ_le_one (n : ℕ) :
    (∑ k : Fin n, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1)) ≤ 1 := by
  have heq : ∀ s : ℕ,
      (∑ k : Fin s, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1)) = 1 - (2 : ℝ)⁻¹ ^ s := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, inv_pow, inv_pow]; field_simp; ring
  rw [heq n]; have hnonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
  linarith

/-- If `FitsInUnitBins m I`, then `dyadicRoundList i₀ I` lies in
`DiscretizedInstances m (2 ^ (i₀ + I.length))`. -/
theorem dyadicRoundList_mem_discretized {m : ℕ} (i₀ : ℕ) {I : List ℝ}
    (hI : FitsInUnitBins m I) :
    dyadicRoundList i₀ I ∈ DiscretizedInstances m (2 ^ (i₀ + I.length)) := by
  have hfit : FitsInUnitBins m (dyadicRoundList i₀ I) := by
    refine hI.of_emb_le (fun x hx ↦ ?_)
      ⟨fun k ↦ ⟨k.1, by simpa using k.2⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      fun k ↦ ?_
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk' : k < I.length := by simpa using hk
      rw [getElem_dyadicRoundList i₀ I k hk']
      exact (dyadicRoundStep_bounds i₀ k (hI.mem_Icc (List.getElem_mem hk'))).1
    · have hk' : k.1 < I.length := by simpa using k.2
      rw [getElem_dyadicRoundList i₀ I k.1 hk']
      exact (dyadicRoundStep_bounds i₀ k.1 (hI.mem_Icc (List.getElem_mem hk'))).2
  refine ⟨hfit, fun x hx ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < I.length := by simpa using hk
  rw [getElem_dyadicRoundList i₀ I k hk',
    dyadicRoundStep_of_mem_Icc i₀ k (hI.mem_Icc (List.getElem_mem hk'))]
  let num := ⌊(2 : ℝ) ^ (i₀ + k + 1) * I[k]⌋₊; let diff := (i₀ + I.length) - (i₀ + k + 1)
  have hexp : i₀ + k + 1 + diff = i₀ + I.length := by omega
  have hpow_ne : ((2 : ℝ) ^ diff) ≠ 0 := by positivity
  refine ⟨num * 2 ^ diff, ?_⟩
  calc
    (num : ℝ) / (2 : ℝ) ^ (i₀ + k + 1)
      = ((num : ℝ) * (2 : ℝ) ^ diff) / ((2 : ℝ) ^ (i₀ + k + 1) * (2 : ℝ) ^ diff) :=
          (mul_div_mul_right (num : ℝ) ((2 : ℝ) ^ (i₀ + k + 1)) hpow_ne).symm
    _ = ((num * 2 ^ diff : ℕ) : ℝ) / ((2 ^ (i₀ + I.length) : ℕ) : ℝ) := by
          rw [← pow_add, hexp]; push_cast; rfl

theorem dyadicRoundList_mem_dyadicInstances {m : ℕ} (i₀ : ℕ) {I : List ℝ}
    (hI : FitsInUnitBins m I) : dyadicRoundList i₀ I ∈ DyadicInstances m :=
  mem_dyadicInstances_iff.mpr ⟨i₀ + I.length, dyadicRoundList_mem_discretized i₀ hI⟩

/-- L1 approximation bound `∑ k, |I[k] - (dyadicRoundList i₀ I)[k]| ≤ δ` on valid instances. -/
theorem sum_abs_sub_dyadicRoundList_le {m i₀ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hi₀ : 2 / δ ≤ (2 : ℝ) ^ i₀) {I : List ℝ} (hI : FitsInUnitBins m I) :
    (∑ k : Fin I.length, |I[k.1] - (dyadicRoundList i₀ I)[k.1]'(by simp)|) ≤ δ := by
  calc
    (∑ k : Fin I.length, |I[k.1] - (dyadicRoundList i₀ I)[k.1]'(by simp)|)
      = ∑ k : Fin I.length, (I[k.1] - dyadicRoundStep i₀ k.1 I[k.1]) :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hb := (dyadicRoundStep_bounds i₀ k.1 (hI.mem_Icc (List.getElem_mem k.2))).2
            rw [getElem_dyadicRoundList i₀ I k.1 k.2, abs_of_nonneg (by linarith)]
    _ ≤ ∑ k : Fin I.length, δ * ((1 : ℝ) / (2 : ℝ) ^ (k.1 + 1)) :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa [div_eq_mul_inv, mul_one_div] using
              sub_dyadicRoundStep_le hδ hi₀ k.1 (hI.mem_Icc (List.getElem_mem k.2))
    _ = δ * ∑ k : Fin I.length, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_succ_le_one I.length) hδ.le
    _ = δ := mul_one δ

/-- Makespan perturbation bound under online dyadic floor rounding. -/
theorem stretchingPayoff_le_dyadicRoundList_add {m i₀ : ℕ} [NeZero m] {δ : ℝ} (hδ : 0 < δ)
    (hi₀ : 2 / δ ≤ (2 : ℝ) ^ i₀) {I : List ℝ} (hI : FitsInUnitBins m I) (D : List (Fin m)) :
    stretchingPayoff m I D ≤ stretchingPayoff m (dyadicRoundList i₀ I) D + δ := by
  refine stretchingPayoff_le fun b ↦ ?_
  have hload_diff : binLoad I D b - binLoad (dyadicRoundList i₀ I) D b ≤ δ := by
    rw [binLoad_def, binLoad_def]
    have hmin_eq : min (dyadicRoundList i₀ I).length D.length = min I.length D.length := by simp
    let n := min I.length D.length; have hhn : n ≤ I.length := min_le_left _ _
    have hrw :
        (∑ k : Fin (min (dyadicRoundList i₀ I).length D.length),
          if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
            (dyadicRoundList i₀ I)[k.1]'(lt_of_lt_of_le k.2 (min_le_left _ _)) else 0) =
          ∑ k : Fin n, if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
            dyadicRoundStep i₀ k.1 (I[k.1]'(lt_of_lt_of_le k.2 hhn)) else 0 := by
      rw [← (finCongr hmin_eq.symm).sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk' : k.1 < I.length := lt_of_lt_of_le k.2 hhn
      simp only [finCongr_apply, Fin.val_cast, getElem_dyadicRoundList i₀ I k.1 hk']
    rw [hrw, ← Finset.sum_sub_distrib]
    let e : Fin n ↪ Fin I.length :=
      ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 hhn⟩,
       fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hle₁ :
        (∑ k : Fin n,
          ((if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
              I[k.1]'(lt_of_lt_of_le k.2 hhn) else 0) -
            (if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
              dyadicRoundStep i₀ k.1 (I[k.1]'(lt_of_lt_of_le k.2 hhn)) else 0))) ≤
          ∑ k ∈ Finset.univ.image e, |I[k.1] - (dyadicRoundList i₀ I)[k.1]'(by simp)| := by
      rw [Finset.sum_image (fun x _ y _ h ↦ e.injective h)]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk' : k.1 < I.length := lt_of_lt_of_le k.2 hhn
      change ((if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then I[k.1]'hk' else 0) -
          (if D[k.1]'(lt_of_lt_of_le k.2 (min_le_right _ _)) = b then
            dyadicRoundStep i₀ k.1 (I[k.1]'hk') else 0)) ≤
        |I[k.1]'hk' - (dyadicRoundList i₀ I)[k.1]'(by simp [hk'])|
      rw [getElem_dyadicRoundList i₀ I k.1 hk']
      split_ifs; exacts [le_abs_self _, by rw [sub_zero]; exact abs_nonneg _]
    exact hle₁.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ abs_nonneg _).trans (sum_abs_sub_dyadicRoundList_le hδ hi₀ hI))
  linarith [binLoad_le_stretchingPayoff (dyadicRoundList i₀ I) D b]

/-- Behavioral online algorithm `roundInputAlg i₀ B` (`A^{∞,ε,δ}`) obtained by pre-composing each
arriving request coordinate with `dyadicRoundStep i₀`. -/
noncomputable def roundInputAlg {m : ℕ} (i₀ : ℕ)
    (B : BehavioralOnlineAlg ℝ (Fin m)) : BehavioralOnlineAlg ℝ (Fin m) where
  step i q := B.step i (((fun j : Fin (i + 1) ↦ dyadicRoundStep i₀ j.1 (q.1.1 j)), q.1.2), q.2)
  measurable_step i := by
    have hreq : Measurable (fun q : StepHistory ℝ (Fin m) i × SamplePoint ↦
        fun j : Fin (i + 1) ↦ dyadicRoundStep i₀ j.1 (q.1.1 j)) :=
      measurable_pi_iff.mpr fun j ↦
        (measurable_dyadicRoundStep i₀ j.1).comp
          ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
    have hhist : Measurable (fun q : StepHistory ℝ (Fin m) i × SamplePoint ↦
        ((fun j : Fin (i + 1) ↦ dyadicRoundStep i₀ j.1 (q.1.1 j)), q.1.2)) :=
      hreq.prodMk (measurable_snd.comp measurable_fst)
    exact (B.measurable_step i).comp (hhist.prodMk measurable_snd)

private theorem sum_prod_stepProb_len {m s : ℕ}
    (B : BehavioralOnlineAlg ℝ (Fin m)) (I : List ℝ) (hs : I.length = s) :
    (∑ D : Fin s → Fin m,
      ∏ k : Fin s, B.stepProb k.1 ((fun j : Fin (k.1 + 1) ↦ I[j.1]'(by omega)),
        (fun j : Fin k.1 ↦ D ⟨j.1, by omega⟩)) (D k)) = 1 := by
  subst hs
  let G_one : RequestAnswerGame ℝ (Fin m) := { instances := Set.univ, payoff := fun _ _ ↦ 1 }
  have h1 : G_one.expectedPayoff B I = 1 := by
    simp [RequestAnswerGame.expectedPayoff_def, G_one, integral_const, smul_eq_mul]
  have h2 := G_one.expectedPayoff_eq_sum_prod B I
  simp only [G_one, mul_one, stepHistoryOfFn_def] at h2; linarith

/-- Expected payoff perturbation bound for `roundInputAlg i₀ B`. -/
theorem expectedPayoff_roundInputAlg_le {m i₀ : ℕ} [NeZero m] {δ : ℝ} (hδ : 0 < δ)
    (hi₀ : 2 / δ ≤ (2 : ℝ) ^ i₀) (B : BehavioralOnlineAlg ℝ (Fin m))
    {I : List ℝ} (hI : FitsInUnitBins m I) :
    (onlineBinStretchingGame m).expectedPayoff (roundInputAlg i₀ B) I ≤
      (onlineBinStretchingGame m).expectedPayoff B (dyadicRoundList i₀ I) + δ := by
  let I' := dyadicRoundList i₀ I
  let histI (D : Fin I.length → Fin m) (k : Fin I.length) : StepHistory ℝ (Fin m) k.1 :=
    ((fun j : Fin (k.1 + 1) ↦ I[j.1]'(by omega)), (fun j : Fin k.1 ↦ D ⟨j.1, by omega⟩))
  let histI' (D : Fin I.length → Fin m) (k : Fin I.length) : StepHistory ℝ (Fin m) k.1 :=
    ((fun j : Fin (k.1 + 1) ↦ I'[j.1]'(by simp [I']; omega)),
     (fun j : Fin k.1 ↦ D ⟨j.1, by omega⟩))
  rw [expectedPayoff_eq_sum_prod_len (roundInputAlg i₀ B) I rfl,
    expectedPayoff_eq_sum_prod_len B I' (dyadicRoundList_length i₀ I)]
  have hprob_eq : ∀ (D : Fin I.length → Fin m) (k : Fin I.length),
      (roundInputAlg i₀ B).stepProb k.1 (histI D k) (D k) =
        B.stepProb k.1 (histI' D k) (D k) := fun D k ↦ by
    have hhist : ((fun j : Fin (k.1 + 1) ↦ dyadicRoundStep i₀ j.1 (I[j.1]'(by omega))),
        (fun j : Fin k.1 ↦ D ⟨j.1, by omega⟩)) = histI' D k := by
      ext j; exacts [(getElem_dyadicRoundList i₀ I j.1 (by omega)).symm, rfl]
    simp only [BehavioralOnlineAlg.stepProb_def, roundInputAlg, histI, hhist]
  calc
    (∑ D : Fin I.length → Fin m,
        (∏ k : Fin I.length, (roundInputAlg i₀ B).stepProb k.1 (histI D k) (D k)) *
          stretchingPayoff m I (List.ofFn D))
      ≤ ∑ D : Fin I.length → Fin m,
          (∏ k : Fin I.length, B.stepProb k.1 (histI' D k) (D k)) *
            (stretchingPayoff m I' (List.ofFn D) + δ) := Finset.sum_le_sum fun D _ ↦ by
          rw [Finset.prod_congr rfl fun k _ ↦ hprob_eq D k]
          exact mul_le_mul_of_nonneg_left
            (stretchingPayoff_le_dyadicRoundList_add hδ hi₀ hI (List.ofFn D))
            (Finset.prod_nonneg fun _ _ ↦ B.stepProb_nonneg _ _ _)
    _ = (∑ D : Fin I.length → Fin m,
          (∏ k : Fin I.length, B.stepProb k.1 (histI' D k) (D k)) *
            stretchingPayoff m I' (List.ofFn D)) + δ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [sum_prod_stepProb_len B I' (dyadicRoundList_length i₀ I), one_mul]

/-- Exact equality `⨆ k : ℕ, dyadicGameValue m k = (onlineBinStretchingGame m).randGameValue`. -/
theorem iSup_dyadicGameValue_eq_randGameValue {m : ℕ} [NeZero m] :
    (⨆ k : ℕ, dyadicGameValue m k) = (onlineBinStretchingGame m).randGameValue := by
  let L : ℝ := ⨆ k : ℕ, dyadicGameValue m k
  apply le_antisymm (ciSup_le dyadicGameValue_le_randGameValue)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨A_inf, hA_inf⟩ := exists_diagBehavioralAlg_competitive_dyadic (m := m) (half_pos hη)
  let i₀ := dyadicBaseExp (η / 2); let A_ext := roundInputAlg i₀ A_inf
  have hcomp : (onlineBinStretchingGame m).IsCompetitiveRand A_ext (L + η) := fun I hI ↦ by
    have h1 := expectedPayoff_roundInputAlg_le (half_pos hη)
      (two_div_le_pow_dyadicBaseExp (η / 2)) A_inf hI
    have h2 := hA_inf (dyadicRoundList i₀ I) (dyadicRoundList_mem_dyadicInstances i₀ hI)
    linarith [add_halves η]
  exact ((onlineBinStretchingGame m).randGameValue_le_randWorstCase A_ext
    (onlineBinStretching_restrict_bddBelow (S := (onlineBinStretchingGame m).instances)
      (fitsInUnitBins_nil m) subset_rfl)).trans
    ((onlineBinStretchingGame m).randWorstCase_le A_ext ⟨[], fitsInUnitBins_nil m⟩ hcomp)

/-- Dyadic convergence of the randomized minimax values on `DiscretizedInstances m (2 ^ k)` to the
continuous randomized game value `(onlineBinStretchingGame m).randGameValue`. -/
theorem tendsto_discretized_randGameValue_dyadic {m : ℕ} [NeZero m] :
    Tendsto (fun k : ℕ ↦
      ((onlineBinStretchingGame m).restrict (DiscretizedInstances m (2 ^ k))).randGameValue)
      atTop (nhds (onlineBinStretchingGame m).randGameValue) := by
  have hbabove : BddAbove (Set.range (dyadicGameValue m)) :=
    ⟨(onlineBinStretchingGame m).randGameValue, fun _ ⟨k, hk⟩ ↦
      hk ▸ dyadicGameValue_le_randGameValue k⟩
  have htend := tendsto_atTop_ciSup dyadicGameValue_mono hbabove
  rwa [iSup_dyadicGameValue_eq_randGameValue] at htend

/-- Dyadic convergence of the finite-LP randomized minimax values on
`PosDiscretizedInstances m (2 ^ k)` to `(onlineBinStretchingGame m).randGameValue`. -/
theorem tendsto_posDiscretized_randGameValue_dyadic {m : ℕ} [NeZero m] :
    Tendsto (fun k : ℕ ↦
      ((onlineBinStretchingGame m).restrict (PosDiscretizedInstances m (2 ^ k))).randGameValue)
      atTop (nhds (onlineBinStretchingGame m).randGameValue) := by
  have hfun : (fun k : ℕ ↦
        ((onlineBinStretchingGame m).restrict (PosDiscretizedInstances m (2 ^ k))).randGameValue) =
      (fun k : ℕ ↦
        ((onlineBinStretchingGame m).restrict (DiscretizedInstances m (2 ^ k))).randGameValue) :=
    funext fun _ ↦ randGameValue_restrict_posDiscretized_eq_discretized (by positivity)
  exact hfun ▸ tendsto_discretized_randGameValue_dyadic

private theorem strictMono_two_pow : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)

/-- Subsequential convergence in `g : ℕ`: `(onlineBinStretchingGame m).randGameValue` belongs to
the sublimit of the discretized randomized game values via the dyadic subsequence `k ↦ 2 ^ k`. -/
theorem randGameValue_mem_sublim_discretized {m : ℕ} [NeZero m] :
    (onlineBinStretchingGame m).randGameValue ∈ sublim (fun g : ℕ ↦
      ((onlineBinStretchingGame m).restrict (DiscretizedInstances m g)).randGameValue) :=
  ⟨fun k ↦ 2 ^ k, strictMono_two_pow, tendsto_discretized_randGameValue_dyadic⟩

/-- Subsequential convergence in `g : ℕ` for strictly positive finite-LP discretizations
`PosDiscretizedInstances m g`. -/
theorem randGameValue_mem_sublim_posDiscretized {m : ℕ} [NeZero m] :
    (onlineBinStretchingGame m).randGameValue ∈ sublim (fun g : ℕ ↦
      ((onlineBinStretchingGame m).restrict (PosDiscretizedInstances m g)).randGameValue) :=
  ⟨fun k ↦ 2 ^ k, strictMono_two_pow, tendsto_posDiscretized_randGameValue_dyadic⟩

end Papers.arxiv_2405_19071
