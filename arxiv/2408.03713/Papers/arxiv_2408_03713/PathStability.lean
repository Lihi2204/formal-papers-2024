module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li,
   "Mixed Hegselmann-Krause Dynamics on infinite graphs", arXiv:2408.03713 (v1),
   https://arxiv.org/abs/2408.03713. Original paper copyright (c) 2024 Hsin-Lun Li, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2408_03713.Model

/-!
# Mixed Hegselmann-Krause Dynamics on the One-Sided Infinite Path

Path-profile invariance, opinion-order invariance, and one-dimensional asymptotic stability for
group-interaction mixed Hegselmann-Krause dynamics on the one-sided infinite path `ℕ+`.

## Main declarations

- **One-sided infinite path**: `pnatPathGraph`, `pnatPathGraph_def`, `pnatPathGraph_adj`,
  `instLocallyFinitePNatPathGraph`, `pnatPathGraph_connected`,
  `closedSocialNeighbors_pnatPathGraph_one`, `closedSocialNeighbors_pnatPathGraph_succ`,
  `closedSocialNeighbors_pnatPathGraph_of_two_le`.
- **Edge-difference identities**: `mixedHKStep_pnatPathGraph_one_sub_two`,
  `mixedHKStep_pnatPathGraph_succ_sub`.
- **Profile and order invariance**: `hkProfileGraph_mixedHKStep_pnatPathGraph`,
  `hkProfileGraph_mixedHKTrajectory_pnatPathGraph`, `monotone_mixedHKStep_pnatPathGraph`,
  `antitone_mixedHKStep_pnatPathGraph`, `antitone_mixedHKTrajectory_pnatPathGraph`.
- **One-dimensional asymptotic stability**:
  - `not_tendsto_mixedHKTrajectory_pnatPathGraph_neg_nat`: counterexample `x₀(i) = -i` showing that
    without a lower bound on initial opinions (and a non-vanishing update weight), opinions can
    diverge to `-∞` despite satisfying every hypothesis of Theorem 2.1.
  - `tendsto_mixedHKTrajectory_pnatPathGraph_of_antitone_bddBelow`: sharp repaired theorem proving
    that when `x(s)` is antitone and bounded below and `∀ i, ∃ δ > 0, ∀ t ≥ s, α_i(t) ≤ 1 - δ`,
    all agents converge to a common finite limit `c`.
  - `oneDivPNat`, `tendsto_mixedHKTrajectory_pnatPathGraph_oneDivPNat`, and
    `mixedHKTrajectory_oneDivPNat_two_lt` (`x 2 2 = 31 / 54 < 11 / 18 = x 1 2`).
- **One-sided path countable Lyapunov counterexample**:
  `not_exists_real_lyapunov_pnatPathGraph_alt`.

## Source correspondence

- `main.tex` (`arXiv:2408.03713v1`), lines 127–161: Lemma
  `\label{path preserving}` and edge-difference expansions `\eqref{Edge12}`–`\eqref{Edge23}`.
- `main.tex` (`arXiv:2408.03713v1`), lines 164–170: Lemma
  `\label{order preserving}`.
- `main.tex` (`arXiv:2408.03713v1`), lines 103–105, 224–238:
  Theorem `\label{Thm: 1-dim asymptotic stability}` and the `x_i(0) = 1 / i` example.
-/

public section

namespace Papers.arxiv_2408_03713

/-! ### 1. The one-sided infinite path graph on `ℕ+` -/

section PNatPathGraph

/-- The one-sided infinite path graph on `ℕ+` with edges `{i, i + 1}` for all `i ≥ 1`. -/
def pnatPathGraph : SimpleGraph ℕ+ where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Explicit structure definition of `pnatPathGraph`. -/
theorem pnatPathGraph_def :
    pnatPathGraph =
      { Adj := fun i j : ℕ+ ↦ i.val + 1 = j.val ∨ j.val + 1 = i.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by omega⟩ } := by rfl

/-- Adjacency in `pnatPathGraph`: `i` and `j` are adjacent iff their values differ by `1`. -/
@[simp, grind =]
theorem pnatPathGraph_adj {i j : ℕ+} :
    pnatPathGraph.Adj i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by rfl

/-- Every vertex `i : ℕ+` is adjacent to `i + 1` in `pnatPathGraph`. -/
theorem pnatPathGraph_adj_self_add_one (i : ℕ+) : pnatPathGraph.Adj i (i + 1) :=
  Or.inl rfl

private theorem pnat_sub_one_val {i : ℕ+} (hi : 2 ≤ i) : (i - 1 : ℕ+).val = i.val - 1 := by
  have hval : 2 ≤ i.val := hi
  have hlt : (1 : ℕ+) < i := by change 1 < i.val; omega
  rw [PNat.sub_coe, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
  rfl

/-- Every vertex `i ≥ 2` in `ℕ+` is adjacent to `i - 1` in `pnatPathGraph`. -/
theorem pnatPathGraph_adj_sub_one_self {i : ℕ+} (hi : 2 ≤ i) : pnatPathGraph.Adj (i - 1) i := by
  rw [pnatPathGraph_adj]; left
  have hival : 2 ≤ i.val := hi
  rw [pnat_sub_one_val hi]
  omega

/-- Local finiteness of `pnatPathGraph`: every vertex has at most two neighbors. -/
instance instLocallyFinitePNatPathGraph : pnatPathGraph.LocallyFinite := fun i ↦
  Fintype.ofFinset (if hi : 1 < i.val then {i + 1, i - 1} else {i + 1}) fun j ↦ by
    split_ifs with hi
    · simp only [SimpleGraph.mem_neighborSet, pnatPathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, ← PNat.coe_inj, PNat.add_coe, PNat.val_ofNat,
        pnat_sub_one_val (show 2 ≤ i from hi)]
      have hj : 1 ≤ j.val := j.2
      omega
    · simp only [SimpleGraph.mem_neighborSet, pnatPathGraph_adj, Finset.mem_singleton,
        ← PNat.coe_inj, PNat.add_coe, PNat.val_ofNat]
      have hi1 : 1 ≤ i.val := i.2
      have hj : 1 ≤ j.val := j.2
      omega

private theorem pnatPathGraph_reachable_one_succ (n : ℕ) :
    pnatPathGraph.Reachable 1 n.succPNat := by
  induction n with
  | zero => exact SimpleGraph.Reachable.refl 1
  | succ n ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    exact Or.inl rfl

/-- The one-sided infinite path `pnatPathGraph` is connected. -/
theorem pnatPathGraph_connected : pnatPathGraph.Connected where
  preconnected u v := by
    have hu : u = (u.val - 1).succPNat :=
      PNat.eq (by simp only [Nat.succPNat_coe]; have h : 1 ≤ u.val := u.2; omega)
    have hv : v = (v.val - 1).succPNat :=
      PNat.eq (by simp only [Nat.succPNat_coe]; have h : 1 ≤ v.val := v.2; omega)
    rw [hu, hv]
    exact (pnatPathGraph_reachable_one_succ (u.val - 1)).symm.trans
      (pnatPathGraph_reachable_one_succ (v.val - 1))

/-- The closed social neighborhood of `1` in `pnatPathGraph` is `{1, 2}`. -/
theorem closedSocialNeighbors_pnatPathGraph_one :
    closedSocialNeighbors pnatPathGraph 1 = {1, 2} := by
  ext j
  rw [mem_closedSocialNeighbors, pnatPathGraph_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton, ← PNat.coe_inj, PNat.val_ofNat]
  have hj : 1 ≤ (j : ℕ) := j.2
  omega

/-- For `i ≥ 2` in `ℕ+`, the closed social neighborhood of `i` in `pnatPathGraph` is
`{i - 1, i, i + 1}`. -/
theorem closedSocialNeighbors_pnatPathGraph_of_two_le {i : ℕ+} (hi : 2 ≤ i) :
    closedSocialNeighbors pnatPathGraph i = {i - 1, i, i + 1} := by
  ext j
  rw [mem_closedSocialNeighbors, pnatPathGraph_adj]
  simp only [Finset.mem_insert, Finset.mem_singleton, ← PNat.coe_inj, pnat_sub_one_val hi,
    PNat.add_coe, PNat.val_ofNat]
  have hival : 2 ≤ (i : ℕ) := hi
  have hj : 1 ≤ (j : ℕ) := j.2
  omega

/-- The closed social neighborhood of `⟨n + 1, _⟩` (`1 ≤ n`) in `pnatPathGraph` is
`{⟨n, hn⟩, ⟨n + 1, _⟩, ⟨n + 2, _⟩}`. -/
theorem closedSocialNeighbors_pnatPathGraph_succ (n : ℕ) (hn : 1 ≤ n) :
    closedSocialNeighbors pnatPathGraph (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) =
      {(⟨n, hn⟩ : ℕ+), (⟨n + 1, Nat.succ_pos n⟩ : ℕ+),
        (⟨n + 2, Nat.succ_pos (n + 1)⟩ : ℕ+)} := by
  let v : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hv2 : 2 ≤ v := by change 2 ≤ n + 1; omega
  change closedSocialNeighbors pnatPathGraph v =
    {(⟨n, hn⟩ : ℕ+), v, (⟨n + 2, Nat.succ_pos (n + 1)⟩ : ℕ+)}
  rw [closedSocialNeighbors_pnatPathGraph_of_two_le hv2]
  have hsub : v - 1 = (⟨n, hn⟩ : ℕ+) :=
    PNat.eq (by rw [pnat_sub_one_val hv2]; change n + 1 - 1 = n; omega)
  have hadd : v + 1 = (⟨n + 2, Nat.succ_pos (n + 1)⟩ : ℕ+) := rfl
  rw [hsub, hadd]
  rfl

end PNatPathGraph

/-! ### 2. Exact algebraic edge-difference identities on `pnatPathGraph` -/

section EdgeDifferenceIdentities

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mixedHKStep_pnatPathGraph_apply_one {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → E}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) :
    mixedHKStep pnatPathGraph pnatPathGraph ε α x 1 =
      α 1 • x 1 + ((1 - α 1) / 2) • (x 1 + x 2) := by
  rw [mixedHKStep_apply, hkUpdateNeighbors_eq_closedSocialNeighbors_of_profile_eq hprof 1,
    closedSocialNeighbors_pnatPathGraph_one]
  have h12 : (1 : ℕ+) ≠ 2 := by decide
  rw [Finset.card_pair h12, Finset.sum_pair h12]
  norm_num

private theorem mixedHKStep_pnatPathGraph_apply_of_two_le {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → E}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) {i : ℕ+} (hi : 2 ≤ i) :
    mixedHKStep pnatPathGraph pnatPathGraph ε α x i =
      α i • x i + ((1 - α i) / 3) • (x (i - 1) + x i + x (i + 1)) := by
  rw [mixedHKStep_apply, hkUpdateNeighbors_eq_closedSocialNeighbors_of_profile_eq hprof i,
    closedSocialNeighbors_pnatPathGraph_of_two_le hi]
  have hival : 2 ≤ i.val := hi
  have h1 : (i - 1 : ℕ+) ≠ i := by
    intro h; have := congrArg PNat.val h
    rw [pnat_sub_one_val hi] at this; omega
  have h2 : (i - 1 : ℕ+) ≠ i + 1 := by
    intro h; have := congrArg PNat.val h
    rw [pnat_sub_one_val hi, PNat.add_coe, PNat.val_ofNat] at this; omega
  have h3 : i ≠ i + 1 := by
    intro h; have := congrArg PNat.val h
    rw [PNat.add_coe, PNat.val_ofNat] at this; omega
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3,
    Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair h3]
  norm_num [add_assoc]

/-- Exact algebraic edge-difference formula at `(1, 2)` under group interaction on `pnatPathGraph`
when `hkProfileGraph pnatPathGraph ε x = pnatPathGraph` (`\eqref{Edge12}`). -/
theorem mixedHKStep_pnatPathGraph_one_sub_two {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → E}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) :
    mixedHKStep pnatPathGraph pnatPathGraph ε α x 1 -
        mixedHKStep pnatPathGraph pnatPathGraph ε α x 2 =
      ((1 + 3 * α 1 + 2 * α 2) / 6) • x 1 +
        ((1 - 3 * α 1 - 4 * α 2) / 6) • x 2 -
        ((1 - α 2) / 3) • x 3 := by
  have h2ge : (2 : ℕ+) ≤ 2 := le_rfl
  rw [mixedHKStep_pnatPathGraph_apply_one hprof,
    mixedHKStep_pnatPathGraph_apply_of_two_le hprof h2ge]
  have hsub2 : (2 : ℕ+) - 1 = 1 := by decide
  have hadd2 : (2 : ℕ+) + 1 = 3 := by decide
  rw [hsub2, hadd2]
  module

/-- Exact algebraic edge-difference formula at `(i, i + 1)` (`i ≥ 2`) under group interaction on
`pnatPathGraph` when `hkProfileGraph pnatPathGraph ε x = pnatPathGraph` (`\eqref{Edge23}`). -/
theorem mixedHKStep_pnatPathGraph_succ_sub {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → E}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) {i : ℕ+} (hi : 2 ≤ i) :
    mixedHKStep pnatPathGraph pnatPathGraph ε α x i -
        mixedHKStep pnatPathGraph pnatPathGraph ε α x (i + 1) =
      ((1 - α i) / 3) • x (i - 1) +
        ((2 * α i + α (i + 1)) / 3) • x i -
        ((α i + 2 * α (i + 1)) / 3) • x (i + 1) -
        ((1 - α (i + 1)) / 3) • x (i + 2) := by
  have hi1 : 2 ≤ i + 1 := hi.trans (Nat.le_add_right i.val 1)
  rw [mixedHKStep_pnatPathGraph_apply_of_two_le hprof hi,
    mixedHKStep_pnatPathGraph_apply_of_two_le hprof hi1]
  have hival : 2 ≤ i.val := hi
  have hsub_add : i + 1 - 1 = i := PNat.eq (by
    rw [pnat_sub_one_val hi1, PNat.add_coe, PNat.val_ofNat]; omega)
  have hadd_add : i + 1 + 1 = i + 2 := PNat.eq (by simp [PNat.add_coe, add_assoc])
  rw [hsub_add, hadd_add]
  module

end EdgeDifferenceIdentities

/-! ### 3. Path-profile invariance -/

section PathPreserving

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem norm_sub_succ_le_of_profile_eq {ε : ℝ} {x : ℕ+ → E}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) (k : ℕ+) :
    ‖x k - x (k + 1)‖ ≤ ε := by
  have hadj : (hkProfileGraph pnatPathGraph ε x).Adj k (k + 1) := by
    rw [hprof]; exact pnatPathGraph_adj_self_add_one k
  exact (hkProfileGraph_adj.mp hadj).2

private theorem norm_one_sub_two_step_le {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → E}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) :
    ‖mixedHKStep pnatPathGraph pnatPathGraph ε α x 1 -
      mixedHKStep pnatPathGraph pnatPathGraph ε α x 2‖ ≤ ε := by
  have h12 : ‖x 1 - x 2‖ ≤ ε := norm_sub_succ_le_of_profile_eq hprof 1
  have h23 : ‖x 2 - x 3‖ ≤ ε := by
    simpa [show (2 : ℕ+) + 1 = 3 by decide] using norm_sub_succ_le_of_profile_eq hprof 2
  have h13 : ‖x 1 - x 3‖ ≤ 2 * ε := by
    calc ‖x 1 - x 3‖ = ‖(x 1 - x 2) + (x 2 - x 3)‖ := by abel_nf
      _ ≤ ‖x 1 - x 2‖ + ‖x 2 - x 3‖ := norm_add_le _ _
      _ ≤ ε + ε := add_le_add h12 h23
      _ = 2 * ε := by ring
  have hε : 0 ≤ ε := (norm_nonneg _).trans h12
  have hα1 := hα 1
  have hα2 := hα 2
  rw [mixedHKStep_pnatPathGraph_one_sub_two hprof]
  by_cases hcase : 3 * α 1 + 4 * α 2 < 1
  · set c₁ := (1 + 3 * α 1 + 2 * α 2) / 6
    set c₂ := (1 - 3 * α 1 - 4 * α 2) / 6
    have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; linarith [hα1.1, hα2.1]
    have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; linarith
    have heq : c₁ • x 1 + c₂ • x 2 - ((1 - α 2) / 3) • x 3 =
        c₁ • (x 1 - x 3) + c₂ • (x 2 - x 3) := by dsimp [c₁, c₂]; module
    rw [heq]
    calc ‖c₁ • (x 1 - x 3) + c₂ • (x 2 - x 3)‖
        ≤ ‖c₁ • (x 1 - x 3)‖ + ‖c₂ • (x 2 - x 3)‖ := norm_add_le _ _
      _ = c₁ * ‖x 1 - x 3‖ + c₂ * ‖x 2 - x 3‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
      _ ≤ c₁ * (2 * ε) + c₂ * ε :=
          add_le_add (mul_le_mul_of_nonneg_left h13 hc₁) (mul_le_mul_of_nonneg_left h23 hc₂)
      _ = ((1 + α 1) / 2) * ε := by dsimp [c₁, c₂]; ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith [hα1.2]) hε
      _ = ε := one_mul ε
  · push Not at hcase
    set d₁ := -(1 - 3 * α 1 - 4 * α 2) / 6
    set d₂ := (1 - α 2) / 3
    have hd₁ : 0 ≤ d₁ := by dsimp [d₁]; linarith
    have hd₂ : 0 ≤ d₂ := by dsimp [d₂]; linarith [hα2.2]
    have heq : ((1 + 3 * α 1 + 2 * α 2) / 6) • x 1 +
        ((1 - 3 * α 1 - 4 * α 2) / 6) • x 2 - d₂ • x 3 =
        d₁ • (x 1 - x 2) + d₂ • (x 1 - x 3) := by dsimp [d₁, d₂]; module
    rw [heq]
    calc ‖d₁ • (x 1 - x 2) + d₂ • (x 1 - x 3)‖
        ≤ ‖d₁ • (x 1 - x 2)‖ + ‖d₂ • (x 1 - x 3)‖ := norm_add_le _ _
      _ = d₁ * ‖x 1 - x 2‖ + d₂ * ‖x 1 - x 3‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hd₁, Real.norm_of_nonneg hd₂]
      _ ≤ d₁ * ε + d₂ * (2 * ε) :=
          add_le_add (mul_le_mul_of_nonneg_left h12 hd₁) (mul_le_mul_of_nonneg_left h13 hd₂)
      _ = ((1 + α 1) / 2) * ε := by dsimp [d₁, d₂]; ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (by linarith [hα1.2]) hε
      _ = ε := one_mul ε

private theorem norm_succ_sub_step_le {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → E}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) {i : ℕ+} (hi : 2 ≤ i) :
    ‖mixedHKStep pnatPathGraph pnatPathGraph ε α x i -
      mixedHKStep pnatPathGraph pnatPathGraph ε α x (i + 1)‖ ≤ ε := by
  have hival : 2 ≤ i.val := hi
  have hsub_add' : (i - 1 : ℕ+) + 1 = i := PNat.eq (by
    rw [PNat.add_coe, PNat.val_ofNat, pnat_sub_one_val hi]; omega)
  have hadd_add : i + 1 + 1 = i + 2 := PNat.eq (by simp [PNat.add_coe, add_assoc])
  have h01 : ‖x (i - 1) - x i‖ ≤ ε := by
    simpa [hsub_add'] using norm_sub_succ_le_of_profile_eq hprof (i - 1)
  have h12 : ‖x i - x (i + 1)‖ ≤ ε := norm_sub_succ_le_of_profile_eq hprof i
  have h23 : ‖x (i + 1) - x (i + 2)‖ ≤ ε := by
    simpa [hadd_add] using norm_sub_succ_le_of_profile_eq hprof (i + 1)
  have h02 : ‖x (i - 1) - x (i + 1)‖ ≤ 2 * ε := by
    calc ‖x (i - 1) - x (i + 1)‖ = ‖(x (i - 1) - x i) + (x i - x (i + 1))‖ := by abel_nf
      _ ≤ ‖x (i - 1) - x i‖ + ‖x i - x (i + 1)‖ := norm_add_le _ _
      _ ≤ ε + ε := add_le_add h01 h12
      _ = 2 * ε := by ring
  have h13 : ‖x i - x (i + 2)‖ ≤ 2 * ε := by
    calc ‖x i - x (i + 2)‖ = ‖(x i - x (i + 1)) + (x (i + 1) - x (i + 2))‖ := by abel_nf
      _ ≤ ‖x i - x (i + 1)‖ + ‖x (i + 1) - x (i + 2)‖ := norm_add_le _ _
      _ ≤ ε + ε := add_le_add h12 h23
      _ = 2 * ε := by ring
  have h03 : ‖x (i - 1) - x (i + 2)‖ ≤ 3 * ε := by
    calc ‖x (i - 1) - x (i + 2)‖ = ‖(x (i - 1) - x i) + (x i - x (i + 2))‖ := by abel_nf
      _ ≤ ‖x (i - 1) - x i‖ + ‖x i - x (i + 2)‖ := norm_add_le _ _
      _ ≤ ε + 2 * ε := add_le_add h01 h13
      _ = 3 * ε := by ring
  have hαi := hα i
  have hαi1 := hα (i + 1)
  rw [mixedHKStep_pnatPathGraph_succ_sub hprof hi]
  by_cases hcase : α (i + 1) ≤ α i
  · set c₁ := (1 - α i) / 3
    set c₂ := (α i - α (i + 1)) / 3
    set c₃ := (α i + 2 * α (i + 1)) / 3
    have hc₁ : 0 ≤ c₁ := by dsimp [c₁]; linarith [hαi.2]
    have hc₂ : 0 ≤ c₂ := by dsimp [c₂]; linarith
    have hc₃ : 0 ≤ c₃ := by dsimp [c₃]; linarith [hαi.1, hαi1.1]
    have heq : c₁ • x (i - 1) + ((2 * α i + α (i + 1)) / 3) • x i -
        c₃ • x (i + 1) - ((1 - α (i + 1)) / 3) • x (i + 2) =
        c₁ • (x (i - 1) - x (i + 2)) + c₂ • (x i - x (i + 2)) + c₃ • (x i - x (i + 1)) := by
      dsimp [c₁, c₂, c₃]; module
    rw [heq]
    calc ‖c₁ • (x (i - 1) - x (i + 2)) + c₂ • (x i - x (i + 2)) + c₃ • (x i - x (i + 1))‖
        ≤ ‖c₁ • (x (i - 1) - x (i + 2)) + c₂ • (x i - x (i + 2))‖ +
            ‖c₃ • (x i - x (i + 1))‖ := norm_add_le _ _
      _ ≤ ‖c₁ • (x (i - 1) - x (i + 2))‖ + ‖c₂ • (x i - x (i + 2))‖ +
            ‖c₃ • (x i - x (i + 1))‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = c₁ * ‖x (i - 1) - x (i + 2)‖ + c₂ * ‖x i - x (i + 2)‖ + c₃ * ‖x i - x (i + 1)‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hc₁,
            Real.norm_of_nonneg hc₂, Real.norm_of_nonneg hc₃]
      _ ≤ c₁ * (3 * ε) + c₂ * (2 * ε) + c₃ * ε :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h03 hc₁)
            (mul_le_mul_of_nonneg_left h13 hc₂)) (mul_le_mul_of_nonneg_left h12 hc₃)
      _ = ε := by dsimp [c₁, c₂, c₃]; ring
  · push Not at hcase
    set d₁ := (1 - α (i + 1)) / 3
    set d₂ := (α (i + 1) - α i) / 3
    set d₃ := (α (i + 1) + 2 * α i) / 3
    have hd₁ : 0 ≤ d₁ := by dsimp [d₁]; linarith [hαi1.2]
    have hd₂ : 0 ≤ d₂ := by dsimp [d₂]; linarith
    have hd₃ : 0 ≤ d₃ := by dsimp [d₃]; linarith [hαi.1, hαi1.1]
    have heq : ((1 - α i) / 3) • x (i - 1) + ((2 * α i + α (i + 1)) / 3) • x i -
        ((α i + 2 * α (i + 1)) / 3) • x (i + 1) - d₁ • x (i + 2) =
        d₁ • (x (i - 1) - x (i + 2)) + d₂ • (x (i - 1) - x (i + 1)) +
          d₃ • (x i - x (i + 1)) := by
      dsimp [d₁, d₂, d₃]; module
    rw [heq]
    calc ‖d₁ • (x (i - 1) - x (i + 2)) + d₂ • (x (i - 1) - x (i + 1)) +
          d₃ • (x i - x (i + 1))‖
        ≤ ‖d₁ • (x (i - 1) - x (i + 2)) + d₂ • (x (i - 1) - x (i + 1))‖ +
            ‖d₃ • (x i - x (i + 1))‖ := norm_add_le _ _
      _ ≤ ‖d₁ • (x (i - 1) - x (i + 2))‖ + ‖d₂ • (x (i - 1) - x (i + 1))‖ +
            ‖d₃ • (x i - x (i + 1))‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = d₁ * ‖x (i - 1) - x (i + 2)‖ + d₂ * ‖x (i - 1) - x (i + 1)‖ +
            d₃ * ‖x i - x (i + 1)‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hd₁,
            Real.norm_of_nonneg hd₂, Real.norm_of_nonneg hd₃]
      _ ≤ d₁ * (3 * ε) + d₂ * (2 * ε) + d₃ * ε :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left h03 hd₁)
            (mul_le_mul_of_nonneg_left h02 hd₂)) (mul_le_mul_of_nonneg_left h12 hd₃)
      _ = ε := by dsimp [d₁, d₂, d₃]; ring

/-- Path-profile invariance (Lemma `\label{path preserving}`): under group interaction on
`pnatPathGraph`, if `hkProfileGraph pnatPathGraph ε x = pnatPathGraph` and `α i ∈ [0, 1]` for all
`i`, then `hkProfileGraph pnatPathGraph ε (mixedHKStep pnatPathGraph pnatPathGraph ε α x)` still
equals `pnatPathGraph`. -/
theorem hkProfileGraph_mixedHKStep_pnatPathGraph {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → E}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) :
    hkProfileGraph pnatPathGraph ε (mixedHKStep pnatPathGraph pnatPathGraph ε α x) =
      pnatPathGraph := by
  have hadj_succ : ∀ k : ℕ+,
      ‖mixedHKStep pnatPathGraph pnatPathGraph ε α x k -
        mixedHKStep pnatPathGraph pnatPathGraph ε α x (k + 1)‖ ≤ ε := by
    intro k
    by_cases hk1 : k = 1
    · subst hk1; exact norm_one_sub_two_step_le hprof hα
    · have hk2 : 2 ≤ k := by
        change 2 ≤ k.val
        have hne : k.val ≠ 1 := fun h ↦ hk1 (PNat.eq h)
        have hpos : 1 ≤ k.val := k.2
        omega
      exact norm_succ_sub_step_le hprof hα hk2
  ext i j
  simp only [hkProfileGraph_adj, pnatPathGraph_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with h1 | h2
  · have hj : j = i + 1 := PNat.eq h1.symm
    subst hj; exact hadj_succ i
  · have hi : i = j + 1 := PNat.eq h2.symm
    subst hi; rw [norm_sub_rev]; exact hadj_succ j

/-- Trajectory path-profile invariance: if `hkProfileGraph pnatPathGraph ε (x s) = pnatPathGraph`
and `α k i ∈ [0, 1]` for all `k ≥ s`, then `hkProfileGraph pnatPathGraph ε (x t) = pnatPathGraph`
for every `t ≥ s`. -/
theorem hkProfileGraph_mixedHKTrajectory_pnatPathGraph {ε : ℝ} {α : ℕ → ℕ+ → ℝ} {x₀ : ℕ+ → E}
    {s t : ℕ} (hst : s ≤ t)
    (hprof : hkProfileGraph pnatPathGraph ε
      (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ s) = pnatPathGraph)
    (hα : ∀ k ≥ s, ∀ i, α k i ∈ Set.Icc (0 : ℝ) 1) :
    hkProfileGraph pnatPathGraph ε
        (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ t) =
      pnatPathGraph := by
  induction hst with
  | refl => exact hprof
  | @step k hk ih =>
    rw [mixedHKTrajectory_succ]
    exact hkProfileGraph_mixedHKStep_pnatPathGraph ih (hα k hk)

end PathPreserving

/-! ### 4. Order preservation on `pnatPathGraph` -/

section OrderPreserving

private theorem monotone_pnat_of_le_succ {f : ℕ+ → ℝ} (h : ∀ i : ℕ+, f i ≤ f (i + 1)) :
    Monotone f := by
  have hshift : ∀ (d : ℕ) (i : ℕ+), f i ≤ f (i.val - 1 + d).succPNat := by
    intro d
    induction d with
    | zero =>
      intro i
      have hi : (i.val - 1 + 0).succPNat = i :=
        PNat.eq (by simp only [Nat.succPNat_coe]; have hpos : 1 ≤ i.val := i.2; omega)
      rw [hi]
    | succ d ih =>
      intro i
      have hsucc : (i.val - 1 + (d + 1)).succPNat = (i.val - 1 + d).succPNat + 1 :=
        PNat.eq (by simp only [Nat.succPNat_coe, PNat.add_coe, PNat.val_ofNat]; omega)
      rw [hsucc]
      exact (ih i).trans (h _)
  intro i j hij
  have hij_val : i.val ≤ j.val := hij
  have hj : j = (i.val - 1 + (j.val - i.val)).succPNat :=
    PNat.eq (by simp only [Nat.succPNat_coe]; have hpos : 1 ≤ i.val := i.2; omega)
  rw [hj]
  exact hshift (j.val - i.val) i

private theorem hkProfileGraph_neg {V E : Type*} [SeminormedAddCommGroup E]
    (Gtilde : SimpleGraph V) (ε : ℝ) (x : V → E) :
    hkProfileGraph Gtilde ε (-x) = hkProfileGraph Gtilde ε x := by
  ext i j
  simp only [hkProfileGraph_adj, Pi.neg_apply, neg_sub_neg, norm_sub_rev]

private theorem mixedHKStep_neg {V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (G : SimpleGraph V) [G.LocallyFinite] (Gtilde : SimpleGraph V) (ε : ℝ) (α : V → ℝ)
    (x : V → E) :
    mixedHKStep G Gtilde ε α (-x) = -mixedHKStep G Gtilde ε α x := by
  ext i
  have hN : hkUpdateNeighbors G Gtilde ε (-x) i = hkUpdateNeighbors G Gtilde ε x i := by
    ext j
    simp only [mem_hkUpdateNeighbors, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
  simp only [mixedHKStep_apply, Pi.neg_apply, hN, Finset.sum_neg_distrib, smul_neg, neg_add]

/-- Order preservation for nondecreasing opinions (Lemma `\label{order preserving}`): if
`hkProfileGraph pnatPathGraph ε x = pnatPathGraph`, `Monotone x`, and `α i ∈ [0, 1]`, then
`mixedHKStep pnatPathGraph pnatPathGraph ε α x` is `Monotone`. -/
theorem monotone_mixedHKStep_pnatPathGraph {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → ℝ}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) (hmono : Monotone x)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (mixedHKStep pnatPathGraph pnatPathGraph ε α x) := by
  refine monotone_pnat_of_le_succ fun k ↦ ?_
  rw [← sub_nonpos]
  by_cases hk1 : k = 1
  · subst hk1
    have h12_eq : (1 : ℕ+) + 1 = 2 := by decide
    rw [h12_eq, mixedHKStep_pnatPathGraph_one_sub_two hprof]
    have hx12 : x 1 - x 2 ≤ 0 := sub_nonpos.mpr (hmono (by decide))
    have hx23 : x 2 - x 3 ≤ 0 := sub_nonpos.mpr (hmono (by decide))
    have hx13 : x 1 - x 3 ≤ 0 := sub_nonpos.mpr (hmono (by decide))
    have hα1 := hα 1
    have hα2 := hα 2
    by_cases hcase : 3 * α 1 + 4 * α 2 < 1
    · have hc₁ : 0 ≤ (1 + 3 * α 1 + 2 * α 2) / 6 := by linarith [hα1.1, hα2.1]
      have hc₂ : 0 ≤ (1 - 3 * α 1 - 4 * α 2) / 6 := by linarith
      have heq : ((1 + 3 * α 1 + 2 * α 2) / 6) • x 1 +
          ((1 - 3 * α 1 - 4 * α 2) / 6) • x 2 - ((1 - α 2) / 3) • x 3 =
          ((1 + 3 * α 1 + 2 * α 2) / 6) * (x 1 - x 3) +
            ((1 - 3 * α 1 - 4 * α 2) / 6) * (x 2 - x 3) := by
        simp only [smul_eq_mul]; ring
      rw [heq]
      nlinarith
    · push Not at hcase
      have hd₁ : 0 ≤ -(1 - 3 * α 1 - 4 * α 2) / 6 := by linarith
      have hd₂ : 0 ≤ (1 - α 2) / 3 := by linarith [hα2.2]
      have heq : ((1 + 3 * α 1 + 2 * α 2) / 6) • x 1 +
          ((1 - 3 * α 1 - 4 * α 2) / 6) • x 2 - ((1 - α 2) / 3) • x 3 =
          (-(1 - 3 * α 1 - 4 * α 2) / 6) * (x 1 - x 2) +
            ((1 - α 2) / 3) * (x 1 - x 3) := by
        simp only [smul_eq_mul]; ring
      rw [heq]
      nlinarith
  · have hk2 : 2 ≤ k := by
      change 2 ≤ k.val
      have hne : k.val ≠ 1 := fun h ↦ hk1 (PNat.eq h)
      have hpos : 1 ≤ k.val := k.2
      omega
    rw [mixedHKStep_pnatPathGraph_succ_sub hprof hk2]
    have hle01 : k - 1 ≤ k := by
      change (k - 1 : ℕ+).val ≤ k.val
      rw [pnat_sub_one_val hk2]; omega
    have hle12 : k ≤ k + 1 := Nat.le_add_right k.val 1
    have hle23 : k + 1 ≤ k + 2 := by change k.val + 1 ≤ k.val + 2; omega
    have h01 : x (k - 1) - x k ≤ 0 := sub_nonpos.mpr (hmono hle01)
    have h12 : x k - x (k + 1) ≤ 0 := sub_nonpos.mpr (hmono hle12)
    have h23 : x (k + 1) - x (k + 2) ≤ 0 := sub_nonpos.mpr (hmono hle23)
    have h02 : x (k - 1) - x (k + 1) ≤ 0 := by linarith
    have h13 : x k - x (k + 2) ≤ 0 := by linarith
    have h03 : x (k - 1) - x (k + 2) ≤ 0 := by linarith
    have hαk := hα k
    have hαk1 := hα (k + 1)
    by_cases hcase : α (k + 1) ≤ α k
    · have hc₁ : 0 ≤ (1 - α k) / 3 := by linarith [hαk.2]
      have hc₂ : 0 ≤ (α k - α (k + 1)) / 3 := by linarith
      have hc₃ : 0 ≤ (α k + 2 * α (k + 1)) / 3 := by linarith [hαk.1, hαk1.1]
      have heq : ((1 - α k) / 3) • x (k - 1) + ((2 * α k + α (k + 1)) / 3) • x k -
          ((α k + 2 * α (k + 1)) / 3) • x (k + 1) - ((1 - α (k + 1)) / 3) • x (k + 2) =
          ((1 - α k) / 3) * (x (k - 1) - x (k + 2)) +
            ((α k - α (k + 1)) / 3) * (x k - x (k + 2)) +
            ((α k + 2 * α (k + 1)) / 3) * (x k - x (k + 1)) := by
        simp only [smul_eq_mul]; ring
      rw [heq]
      nlinarith
    · push Not at hcase
      have hd₁ : 0 ≤ (1 - α (k + 1)) / 3 := by linarith [hαk1.2]
      have hd₂ : 0 ≤ (α (k + 1) - α k) / 3 := by linarith
      have hd₃ : 0 ≤ (α (k + 1) + 2 * α k) / 3 := by linarith [hαk.1, hαk1.1]
      have heq : ((1 - α k) / 3) • x (k - 1) + ((2 * α k + α (k + 1)) / 3) • x k -
          ((α k + 2 * α (k + 1)) / 3) • x (k + 1) - ((1 - α (k + 1)) / 3) • x (k + 2) =
          ((1 - α (k + 1)) / 3) * (x (k - 1) - x (k + 2)) +
            ((α (k + 1) - α k) / 3) * (x (k - 1) - x (k + 1)) +
            ((α (k + 1) + 2 * α k) / 3) * (x k - x (k + 1)) := by
        simp only [smul_eq_mul]; ring
      rw [heq]
      nlinarith

/-- Order preservation for nonincreasing opinions: if
`hkProfileGraph pnatPathGraph ε x = pnatPathGraph`, `Antitone x`, and `α i ∈ [0, 1]`, then
`mixedHKStep pnatPathGraph pnatPathGraph ε α x` is `Antitone`. -/
theorem antitone_mixedHKStep_pnatPathGraph {ε : ℝ} {α : ℕ+ → ℝ} {x : ℕ+ → ℝ}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) (hanti : Antitone x)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (mixedHKStep pnatPathGraph pnatPathGraph ε α x) := by
  have hmono_neg : Monotone (-x) := fun _ _ hij ↦ neg_le_neg (hanti hij)
  have hprof_neg : hkProfileGraph pnatPathGraph ε (-x) = pnatPathGraph := by
    rwa [hkProfileGraph_neg]
  have hstep_mono := monotone_mixedHKStep_pnatPathGraph hprof_neg hmono_neg hα
  rw [mixedHKStep_neg] at hstep_mono
  exact fun _ _ hij ↦ neg_le_neg_iff.mp (hstep_mono hij)

/-- Trajectory order preservation for nonincreasing opinions: if
`hkProfileGraph pnatPathGraph ε (x s) = pnatPathGraph`, `Antitone (x s)`, and `α k i ∈ [0, 1]`
for all `k ≥ s`, then `Antitone (x t)` for every `t ≥ s`. -/
theorem antitone_mixedHKTrajectory_pnatPathGraph {ε : ℝ} {α : ℕ → ℕ+ → ℝ} {x₀ : ℕ+ → ℝ}
    {s t : ℕ} (hst : s ≤ t)
    (hprof : hkProfileGraph pnatPathGraph ε
      (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ s) = pnatPathGraph)
    (hanti : Antitone (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ s))
    (hα : ∀ k ≥ s, ∀ i, α k i ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ t) := by
  induction hst with
  | refl => exact hanti
  | @step k hk ih =>
    rw [mixedHKTrajectory_succ]
    exact antitone_mixedHKStep_pnatPathGraph
      (hkProfileGraph_mixedHKTrajectory_pnatPathGraph hk hprof hα) ih (hα k hk)

end OrderPreserving

/-! ### 5. One-dimensional asymptotic stability on `pnatPathGraph` -/

section AsymptoticStability

private theorem mixedHKStep_pnatPathGraph_zero_one {ε : ℝ} {x : ℕ+ → ℝ}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) :
    mixedHKStep pnatPathGraph pnatPathGraph ε (fun _ ↦ 0) x 1 = (x 1 + x 2) / 2 := by
  rw [mixedHKStep_pnatPathGraph_apply_one hprof]; simp only [sub_zero, smul_eq_mul]; ring

private theorem mixedHKStep_pnatPathGraph_zero_of_two_le {ε : ℝ} {x : ℕ+ → ℝ}
    (hprof : hkProfileGraph pnatPathGraph ε x = pnatPathGraph) {i : ℕ+} (hi : 2 ≤ i) :
    mixedHKStep pnatPathGraph pnatPathGraph ε (fun _ ↦ 0) x i =
      (x (i - 1) + x i + x (i + 1)) / 3 := by
  rw [mixedHKStep_pnatPathGraph_apply_of_two_le hprof hi]
  simp only [sub_zero, smul_eq_mul]
  ring

private theorem neg_nat_trajectory_add_val_nonpos
    (hprof : hkProfileGraph pnatPathGraph 1 (fun i : ℕ+ ↦ -(i.val : ℝ)) = pnatPathGraph) :
    ∀ (t : ℕ) (i : ℕ+),
      mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 1 (fun _ _ ↦ 0)
        (fun j : ℕ+ ↦ -(j.val : ℝ)) t i + (i.val : ℝ) ≤ 0 := by
  have hprof0 : hkProfileGraph pnatPathGraph 1
      (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 1 (fun _ _ ↦ 0)
        (fun j : ℕ+ ↦ -(j.val : ℝ)) 0) = pnatPathGraph := by
    rw [mixedHKTrajectory_zero]; exact hprof
  have hprof_t : ∀ n : ℕ, hkProfileGraph pnatPathGraph 1
      (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 1 (fun _ _ ↦ 0)
        (fun j : ℕ+ ↦ -(j.val : ℝ)) n) = pnatPathGraph := fun n ↦
    hkProfileGraph_mixedHKTrajectory_pnatPathGraph (Nat.zero_le n) hprof0
      (fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩)
  intro t
  induction t with
  | zero =>
    intro i
    rw [mixedHKTrajectory_zero]
    simp
  | succ t ih =>
    intro i
    rw [mixedHKTrajectory_succ]
    by_cases hi1 : i = 1
    · subst hi1
      rw [mixedHKStep_pnatPathGraph_zero_one (hprof_t t)]
      have h1 := ih 1
      have h2 := ih 2
      simp only [PNat.val_ofNat, Nat.cast_one, Nat.cast_ofNat] at h1 h2 ⊢
      linarith
    · have hi2 : 2 ≤ i := by
        change 2 ≤ i.val
        have hne : i.val ≠ 1 := fun h ↦ hi1 (PNat.eq h)
        have hpos : 1 ≤ i.val := i.2
        omega
      rw [mixedHKStep_pnatPathGraph_zero_of_two_le (hprof_t t) hi2]
      have h0 := ih (i - 1)
      have h1 := ih i
      have h2 := ih (i + 1)
      have hival : 2 ≤ i.val := hi2
      have hsub_val : ((i - 1 : ℕ+).val : ℝ) = (i.val : ℝ) - 1 := by
        rw [pnat_sub_one_val hi2, Nat.cast_sub (by omega), Nat.cast_one]
      have hadd_val : ((i + 1 : ℕ+).val : ℝ) = (i.val : ℝ) + 1 := by
        simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
      rw [hsub_val] at h0
      rw [hadd_val] at h2
      linarith

/-- Counterexample to the literal statement of Theorem `\label{Thm: 1-dim asymptotic stability}`
(`main.tex`, lines 103–105 & 224–232): for `x₀(i) = -i`, `ε = 1`,
and synchronous group interaction `α_i(t) = 0`, all hypotheses of Theorem 2.1 hold (`G ∩ 𝒢(0) = G`,
`x₀` nonincreasing, and `Δ x₀` constant `-1` hence nondecreasing), yet `x_1(t)` does not converge
to any finite limit `L : ℝ`. -/
theorem not_tendsto_mixedHKTrajectory_pnatPathGraph_neg_nat :
    let x₀ : ℕ+ → ℝ := fun i ↦ -(i.val : ℝ)
    hkProfileGraph pnatPathGraph 1 x₀ = pnatPathGraph ∧
      Antitone x₀ ∧
      Monotone (fun i : ℕ+ ↦ x₀ (i + 1) - x₀ i) ∧
      ¬ ∃ L : ℝ, Filter.Tendsto
        (fun t ↦ mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 1
          (fun _ _ ↦ 0) x₀ t 1)
        Filter.atTop (nhds L) := by
  dsimp only
  have hprof : hkProfileGraph pnatPathGraph 1 (fun i : ℕ+ ↦ -(i.val : ℝ)) = pnatPathGraph := by
    ext i j
    simp only [hkProfileGraph_adj, pnatPathGraph_adj, Real.norm_eq_abs]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with h1 | h2
    · have hj : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast h1.symm
      rw [hj, abs_of_nonneg (by linarith)]
      linarith
    · have hi : (i.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast h2.symm
      rw [hi, abs_of_nonpos (by linarith)]
      linarith
  have hanti : Antitone (fun i : ℕ+ ↦ -(i.val : ℝ)) := fun i j hij ↦
    neg_le_neg (Nat.cast_le.mpr hij)
  have hdiff : Monotone (fun i : ℕ+ ↦ -((i + 1).val : ℝ) - -(i.val : ℝ)) := by
    intro i j _
    simp only [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨hprof, hanti, hdiff, ?_⟩
  rintro ⟨L, hL⟩
  set x := mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 1
    (fun _ _ ↦ 0) (fun i : ℕ+ ↦ -(i.val : ℝ))
  have hzero : x 0 = fun i : ℕ+ ↦ -(i.val : ℝ) :=
    mixedHKTrajectory_zero pnatPathGraph (fun _ ↦ pnatPathGraph) 1
      (fun _ _ ↦ 0) (fun i : ℕ+ ↦ -(i.val : ℝ))
  have hsucc : ∀ t : ℕ, x (t + 1) =
      mixedHKStep pnatPathGraph pnatPathGraph 1 (fun _ ↦ 0) (x t) :=
    fun t ↦ mixedHKTrajectory_succ pnatPathGraph (fun _ ↦ pnatPathGraph) 1
      (fun _ _ ↦ 0) (fun i : ℕ+ ↦ -(i.val : ℝ)) t
  have hprof0 : hkProfileGraph pnatPathGraph 1 (x 0) = pnatPathGraph := by
    rw [hzero]; exact hprof
  have hprof_t : ∀ t : ℕ, hkProfileGraph pnatPathGraph 1 (x t) = pnatPathGraph := fun t ↦
    hkProfileGraph_mixedHKTrajectory_pnatPathGraph (Nat.zero_le t) hprof0
      (fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩)
  have htend_all : ∀ n : ℕ, Filter.Tendsto (fun t ↦ x t n.succPNat)
      Filter.atTop (nhds L) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact hL
      · have h1 : Filter.Tendsto (fun t ↦ x t 1) Filter.atTop (nhds L) := ih 0 (by omega)
        have h1_shift : Filter.Tendsto (fun t ↦ x (t + 1) 1) Filter.atTop (nhds L) :=
          (Filter.tendsto_add_atTop_iff_nat 1).mpr h1
        have heq : (fun t ↦ x t (1 : ℕ).succPNat) =
            fun t ↦ 2 * x (t + 1) 1 - x t 1 := by
          ext t
          have hstep : x (t + 1) 1 = (x t 1 + x t 2) / 2 := by
            rw [hsucc t, mixedHKStep_pnatPathGraph_zero_one (hprof_t t)]
          change x t 2 = 2 * x (t + 1) 1 - x t 1
          linarith
        rw [heq]
        simpa [two_mul] using (h1_shift.const_mul 2).sub h1
      · have hk0 := ih n (by omega)
        have hk1 := ih (n + 1) (by omega)
        have hk1_shift : Filter.Tendsto
            (fun t ↦ x (t + 1) (n + 1).succPNat) Filter.atTop (nhds L) :=
          (Filter.tendsto_add_atTop_iff_nat 1).mpr hk1
        have heq : (fun t ↦ x t (n + 2).succPNat) =
            fun t ↦ 3 * x (t + 1) (n + 1).succPNat -
              x t n.succPNat - x t (n + 1).succPNat := by
          ext t
          let k : ℕ+ := (n + 1).succPNat
          have hk2 : 2 ≤ k := by change 2 ≤ n + 1 + 1; omega
          have hstep : x (t + 1) k = (x t (k - 1) + x t k + x t (k + 1)) / 3 := by
            rw [hsucc t, mixedHKStep_pnatPathGraph_zero_of_two_le (hprof_t t) hk2]
          have hkm1 : k - 1 = n.succPNat := PNat.eq (by
            rw [pnat_sub_one_val hk2]; change n + 1 + 1 - 1 = n + 1; omega)
          have hkp1 : k + 1 = (n + 2).succPNat := PNat.eq (by
            rw [PNat.add_coe, PNat.val_ofNat]; change n + 1 + 1 + 1 = n + 2 + 1; omega)
          rw [hkm1, hkp1] at hstep
          linarith
        rw [heq]
        have hlim : 3 * L - L - L = L := by ring
        rw [← hlim]
        exact ((hk1_shift.const_mul 3).sub hk0).sub hk1
  have hnonpos := neg_nat_trajectory_add_val_nonpos hprof
  let N : ℕ := Nat.floor (-L) + 1
  let i₀ : ℕ+ := N.succPNat
  have hlim_i₀ : Filter.Tendsto (fun t ↦ x t i₀ + (i₀.val : ℝ))
      Filter.atTop (nhds (L + (i₀.val : ℝ))) :=
    (htend_all N).add tendsto_const_nhds
  have hle_zero : L + (i₀.val : ℝ) ≤ 0 :=
    le_of_tendsto' hlim_i₀ fun t ↦ hnonpos t i₀
  have hlt : -L < (Nat.floor (-L) : ℝ) + 1 := Nat.lt_floor_add_one (-L)
  have hN_val : (N : ℝ) = (Nat.floor (-L) : ℝ) + 1 := by simp [N]
  have hi₀_val : (i₀.val : ℝ) = (N : ℝ) + 1 := by simp [i₀]
  linarith

/-- Sharp repaired Theorem `\label{Thm: 1-dim asymptotic stability}`: under group interaction on
`pnatPathGraph`, if `hkProfileGraph pnatPathGraph ε (x s) = pnatPathGraph`, `x(s)` is `Antitone`
and `BddBelow`, `α_i(t) ∈ [0, 1]` for all `t ≥ s`, and each agent `i` has non-vanishing update
weight (`∃ δ > 0, ∀ t ≥ s, α_i(t) ≤ 1 - δ`), then `x_1(t)` is antitone and bounded below for
`t ≥ s`, and `x_i(t)` converges as `t → ∞` to `c = sInf {x_1(t) | t ≥ s}` for every `i : ℕ+`. -/
theorem tendsto_mixedHKTrajectory_pnatPathGraph_of_antitone_bddBelow
    {ε : ℝ} {α : ℕ → ℕ+ → ℝ} {x₀ : ℕ+ → ℝ} {s : ℕ}
    (hprof : hkProfileGraph pnatPathGraph ε
      (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ s) = pnatPathGraph)
    (hanti : Antitone (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ s))
    (hbdd : BddBelow (Set.range (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ s)))
    (hα : ∀ t ≥ s, ∀ i, α t i ∈ Set.Icc (0 : ℝ) 1)
    (hα_bound : ∀ i : ℕ+, ∃ δ > 0, ∀ t ≥ s, α t i ≤ 1 - δ) :
    let x := mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀
    let c := sInf ((fun t ↦ x t 1) '' Set.Ici s)
    ∀ i : ℕ+, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds c) := by
  dsimp only
  set x := mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀
  set c := sInf ((fun t ↦ x t 1) '' Set.Ici s)
  have hsucc : ∀ t : ℕ, x (t + 1) = mixedHKStep pnatPathGraph pnatPathGraph ε (α t) (x t) :=
    fun t ↦ mixedHKTrajectory_succ pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ t
  obtain ⟨M, hM⟩ := hbdd
  have hprof_t : ∀ t ≥ s, hkProfileGraph pnatPathGraph ε (x t) = pnatPathGraph := fun t ht ↦
    hkProfileGraph_mixedHKTrajectory_pnatPathGraph ht hprof hα
  have hanti_t : ∀ t ≥ s, Antitone (x t) := fun t ht ↦
    antitone_mixedHKTrajectory_pnatPathGraph ht hprof hanti hα
  have hM_t : ∀ t ≥ s, ∀ i : ℕ+, M ≤ x t i := by
    intro t ht i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hshift : x (s + k) =
        mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) ε (fun m ↦ α (s + m)) (x s) k :=
      mixedHKTrajectory_add pnatPathGraph (fun _ ↦ pnatPathGraph) ε α x₀ s k
    have hmem : x (s + k) i ∈ convexHull ℝ (Set.range (x s)) := by
      rw [hshift]
      exact mixedHKTrajectory_apply_mem_convexHull pnatPathGraph (fun _ ↦ pnatPathGraph) ε
        (fun m i' ↦ hα (s + m) (Nat.le_add_right s m) i') (x s) k i
    have hsub : convexHull ℝ (Set.range (x s)) ⊆ Set.Ici M :=
      convexHull_min (fun _ hy ↦ hM hy) (convex_Ici M)
    exact hsub hmem
  have hstep1 : ∀ t ≥ s, x (t + 1) 1 ≤ x t 1 := by
    intro t ht
    rw [hsucc t, mixedHKStep_pnatPathGraph_apply_one (hprof_t t ht)]
    have h21 : x t 2 ≤ x t 1 := hanti_t t ht (by decide)
    have h1m : 0 ≤ (1 - α t 1) / 2 := by linarith [(hα t ht 1).2]
    simp only [smul_eq_mul]
    nlinarith
  have hanti1 : Antitone (fun k : ℕ ↦ x (s + k) 1) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    rw [Nat.add_succ]
    exact hstep1 (s + k) (Nat.le_add_right s k)
  have hbdd1 : BddBelow (Set.range (fun k : ℕ ↦ x (s + k) 1)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM_t (s + k) (Nat.le_add_right s k) 1
  have hrange1 : Set.range (fun k : ℕ ↦ x (s + k) 1) = (fun t ↦ x t 1) '' Set.Ici s := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_Ici]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨s + k, Nat.le_add_right s k, hk⟩, fun ⟨t, ht, hy⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact ⟨k, hy⟩
  have hc_eq : (⨅ k : ℕ, x (s + k) 1) = c := by
    change sInf (Set.range (fun k : ℕ ↦ x (s + k) 1)) = c
    rw [hrange1]
  have htend_shift : Filter.Tendsto (fun k : ℕ ↦ x (k + s) 1) Filter.atTop (nhds c) := by
    have hlim := tendsto_atTop_ciInf hanti1 hbdd1
    rw [hc_eq] at hlim
    simpa only [Nat.add_comm s] using hlim
  have htend1 : Filter.Tendsto (fun t ↦ x t 1) Filter.atTop (nhds c) :=
    (Filter.tendsto_add_atTop_iff_nat s).mp htend_shift
  have htend_nat : ∀ n : ℕ, Filter.Tendsto (fun t ↦ x t n.succPNat)
      Filter.atTop (nhds c) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · exact htend1
      · have h1 : Filter.Tendsto (fun t ↦ x t 1) Filter.atTop (nhds c) := ih 0 (by omega)
        have h1_shift : Filter.Tendsto (fun t ↦ x (t + 1) 1) Filter.atTop (nhds c) :=
          (Filter.tendsto_add_atTop_iff_nat 1).mpr h1
        obtain ⟨δ, hδ_pos, hδ⟩ := hα_bound 1
        have hdiff_tend : Filter.Tendsto (fun t ↦ x t 1 - x t 2) Filter.atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (by simpa using (h1.sub h1_shift).const_mul (2 / δ)) ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop s] with t ht
            exact sub_nonneg.mpr (hanti_t t ht (by decide))
          · filter_upwards [Filter.eventually_ge_atTop s] with t ht
            have hstep : x (t + 1) 1 = α t 1 * x t 1 + ((1 - α t 1) / 2) * (x t 1 + x t 2) := by
              rw [hsucc t, mixedHKStep_pnatPathGraph_apply_one (hprof_t t ht)]
              simp only [smul_eq_mul]
            have hrel : ((1 - α t 1) / 2) * (x t 1 - x t 2) = x t 1 - x (t + 1) 1 := by linarith
            have hnonneg : 0 ≤ x t 1 - x t 2 := sub_nonneg.mpr (hanti_t t ht (by decide))
            have hrate : δ / 2 ≤ (1 - α t 1) / 2 := by linarith [hδ t ht]
            have hmul : (δ / 2) * (x t 1 - x t 2) ≤ x t 1 - x (t + 1) 1 := by nlinarith
            calc x t 1 - x t 2 = (2 / δ) * ((δ / 2) * (x t 1 - x t 2)) := by field_simp
              _ ≤ (2 / δ) * (x t 1 - x (t + 1) 1) :=
                  mul_le_mul_of_nonneg_left hmul (by positivity)
        have heq : (fun t ↦ x t (1 : ℕ).succPNat) =
            fun t ↦ x t 1 - (x t 1 - x t 2) := by
          ext t; change x t 2 = x t 1 - (x t 1 - x t 2); ring
        rw [heq]
        simpa using h1.sub hdiff_tend
      · let k : ℕ+ := (n + 1).succPNat
        have hk0 := ih n (by omega)
        have hk1 : Filter.Tendsto (fun t ↦ x t k) Filter.atTop (nhds c) :=
          ih (n + 1) (by omega)
        have hk1_shift : Filter.Tendsto (fun t ↦ x (t + 1) k) Filter.atTop (nhds c) :=
          (Filter.tendsto_add_atTop_iff_nat 1).mpr hk1
        obtain ⟨δ, hδ_pos, hδ⟩ := hα_bound k
        have hk2 : 2 ≤ k := by change 2 ≤ n + 1 + 1; omega
        have hkm1 : k - 1 = n.succPNat := PNat.eq (by
          rw [pnat_sub_one_val hk2]; change n + 1 + 1 - 1 = n + 1; omega)
        have hkp1 : k + 1 = (n + 2).succPNat := PNat.eq (by
          rw [PNat.add_coe, PNat.val_ofNat]; change n + 1 + 1 + 1 = n + 2 + 1; omega)
        have hdiff_tend : Filter.Tendsto (fun t ↦ x t k - x t (k + 1)) Filter.atTop (nhds 0) := by
          have hrhs : Filter.Tendsto
              (fun t ↦ (3 / δ) * ((x t k - x (t + 1) k) + (3 : ℝ)⁻¹ * (x t (k - 1) - x t k)))
              Filter.atTop (nhds 0) := by
            rw [hkm1]
            simpa using ((hk1.sub hk1_shift).add
              ((hk0.sub hk1).const_mul ((3 : ℝ)⁻¹))).const_mul (3 / δ)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop s] with t ht
            exact sub_nonneg.mpr (hanti_t t ht (Nat.le_add_right k.val 1))
          · filter_upwards [Filter.eventually_ge_atTop s] with t ht
            have hstep : x (t + 1) k =
                α t k * x t k + ((1 - α t k) / 3) * (x t (k - 1) + x t k + x t (k + 1)) := by
              rw [hsucc t, mixedHKStep_pnatPathGraph_apply_of_two_le (hprof_t t ht) hk2]
              simp only [smul_eq_mul]
            have hrel : ((1 - α t k) / 3) * (x t k - x t (k + 1)) =
                (x t k - x (t + 1) k) + ((1 - α t k) / 3) * (x t (k - 1) - x t k) := by
              linarith
            have hnonneg1 : 0 ≤ x t k - x t (k + 1) :=
              sub_nonneg.mpr (hanti_t t ht (Nat.le_add_right k.val 1))
            have hle_km1 : k - 1 ≤ k := by
              change (k - 1 : ℕ+).val ≤ k.val
              rw [pnat_sub_one_val hk2]; omega
            have hnonneg0 : 0 ≤ x t (k - 1) - x t k :=
              sub_nonneg.mpr (hanti_t t ht hle_km1)
            have hrate_lo : δ / 3 ≤ (1 - α t k) / 3 := by linarith [hδ t ht]
            have hrate_hi : (1 - α t k) / 3 ≤ 1 / 3 := by linarith [(hα t ht k).1]
            have hmul_lo : (δ / 3) * (x t k - x t (k + 1)) ≤
                ((1 - α t k) / 3) * (x t k - x t (k + 1)) := by nlinarith
            have hmul_hi : ((1 - α t k) / 3) * (x t (k - 1) - x t k) ≤
                (1 / 3) * (x t (k - 1) - x t k) := by nlinarith
            calc x t k - x t (k + 1)
                = (3 / δ) * ((δ / 3) * (x t k - x t (k + 1))) := by field_simp
              _ ≤ (3 / δ) * ((x t k - x (t + 1) k) + (3 : ℝ)⁻¹ * (x t (k - 1) - x t k)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have heq : (fun t ↦ x t (n + 2).succPNat) =
            fun t ↦ x t k - (x t k - x t (k + 1)) := by
          ext t; rw [← hkp1]; ring
        rw [heq]
        simpa using hk1.sub hdiff_tend
  intro i
  have hi : i = (i.val - 1).succPNat :=
    PNat.eq (by simp only [Nat.succPNat_coe]; have hpos : 1 ≤ i.val := i.2; omega)
  rw [hi]
  exact htend_nat (i.val - 1)

/-! ### 6. The `x_i(0) = 1 / i` benchmark and `t = 2` non-monotonicity check -/

/-- Harmonic initial opinion profile `x₀(i) = 1 / i` on `ℕ+`
(`main.tex`, lines 233–238). -/
noncomputable def oneDivPNat (i : ℕ+) : ℝ := 1 / (i.val : ℝ)

/-- Explicit function-level definition of `oneDivPNat`. -/
theorem oneDivPNat_def : oneDivPNat = fun i : ℕ+ ↦ 1 / (i.val : ℝ) := by rfl

/-- Pointwise evaluation formula for `oneDivPNat`. -/
@[simp, grind =]
theorem oneDivPNat_apply (i : ℕ+) : oneDivPNat i = 1 / (i.val : ℝ) := by rfl

/-- For `ε = 1 / 2`, `hkProfileGraph pnatPathGraph (1 / 2) oneDivPNat = pnatPathGraph`. -/
theorem hkProfileGraph_pnatPathGraph_oneDivPNat :
    hkProfileGraph pnatPathGraph (1 / 2) oneDivPNat = pnatPathGraph := by
  have hadj_succ : ∀ k : ℕ+, ‖oneDivPNat k - oneDivPNat (k + 1)‖ ≤ 1 / 2 := by
    intro k
    simp only [oneDivPNat_apply, PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one,
      Real.norm_eq_abs]
    have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := Nat.one_le_cast.mpr k.2
    have hpos : 0 < (k.val : ℝ) * ((k.val : ℝ) + 1) := by positivity
    have hsub : 1 / (k.val : ℝ) - 1 / ((k.val : ℝ) + 1) =
        1 / ((k.val : ℝ) * ((k.val : ℝ) + 1)) := by field_simp; ring
    rw [hsub, abs_of_pos (div_pos zero_lt_one hpos)]
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  ext i j
  simp only [hkProfileGraph_adj, pnatPathGraph_adj]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with h1 | h2
  · have hj : j = i + 1 := PNat.eq h1.symm
    subst hj; exact hadj_succ i
  · have hi : i = j + 1 := PNat.eq h2.symm
    subst hi; rw [norm_sub_rev]; exact hadj_succ j

/-- `oneDivPNat` is `Antitone` (`1 / j ≤ 1 / i` for `i ≤ j`). -/
theorem antitone_oneDivPNat : Antitone oneDivPNat := by
  intro i j hij
  simp only [oneDivPNat_apply]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr i.2) (Nat.cast_le.mpr hij)

/-- The first differences `Δ(oneDivPNat)(i) = 1 / (i + 1) - 1 / i` are `Monotone`. -/
theorem monotone_firstDiff_oneDivPNat :
    Monotone (fun i : ℕ+ ↦ oneDivPNat (i + 1) - oneDivPNat i) := by
  intro i j hij
  simp only [oneDivPNat_apply, PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
  have hi_pos : 0 < (i.val : ℝ) * ((i.val : ℝ) + 1) := by
    have : (0 : ℝ) < i.val := Nat.cast_pos.mpr i.2; positivity
  have hj_pos : 0 < (j.val : ℝ) * ((j.val : ℝ) + 1) := by
    have : (0 : ℝ) < j.val := Nat.cast_pos.mpr j.2; positivity
  have hi_eq : 1 / ((i.val : ℝ) + 1) - 1 / (i.val : ℝ) =
      -(1 / ((i.val : ℝ) * ((i.val : ℝ) + 1))) := by field_simp; ring
  have hj_eq : 1 / ((j.val : ℝ) + 1) - 1 / (j.val : ℝ) =
      -(1 / ((j.val : ℝ) * ((j.val : ℝ) + 1))) := by field_simp; ring
  rw [hi_eq, hj_eq, neg_le_neg_iff]
  have hij' : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
  exact one_div_le_one_div_of_le hi_pos (by nlinarith)

/-- `Set.range oneDivPNat` is bounded below by `0`. -/
theorem bddBelow_range_oneDivPNat : BddBelow (Set.range oneDivPNat) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  simp only [oneDivPNat_apply]
  positivity

/-- Asymptotic convergence on the `x₀(i) = 1 / i`, `ε = 1 / 2` benchmark: whenever
`α_i(t) ∈ [0, 1]` and `∀ i, ∃ δ > 0, ∀ t, α_i(t) ≤ 1 - δ`, every opinion `x_i(t)` converges as
`t → ∞` to a common limit `c ∈ [0, 1]`. -/
theorem tendsto_mixedHKTrajectory_pnatPathGraph_oneDivPNat {α : ℕ → ℕ+ → ℝ}
    (hα : ∀ t i, α t i ∈ Set.Icc (0 : ℝ) 1)
    (hα_bound : ∀ i : ℕ+, ∃ δ > 0, ∀ t, α t i ≤ 1 - δ) :
    let x := mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2) α oneDivPNat
    let c := sInf ((fun t ↦ x t 1) '' Set.Ici 0)
    (∀ i : ℕ+, Filter.Tendsto (fun t ↦ x t i) Filter.atTop (nhds c)) ∧ 0 ≤ c ∧ c ≤ 1 := by
  dsimp only
  have hprof0 : hkProfileGraph pnatPathGraph (1 / 2)
      (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2) α oneDivPNat 0) =
      pnatPathGraph := by
    rw [mixedHKTrajectory_zero]; exact hkProfileGraph_pnatPathGraph_oneDivPNat
  have hanti0 : Antitone
      (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2) α oneDivPNat 0) := by
    rw [mixedHKTrajectory_zero]; exact antitone_oneDivPNat
  have hbdd0 : BddBelow (Set.range
      (mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2) α oneDivPNat 0)) := by
    rw [mixedHKTrajectory_zero]; exact bddBelow_range_oneDivPNat
  have hconv := tendsto_mixedHKTrajectory_pnatPathGraph_of_antitone_bddBelow
    (s := 0) (ε := 1 / 2) (α := α) (x₀ := oneDivPNat)
    hprof0 hanti0 hbdd0
    (fun t _ i ↦ hα t i) (fun i ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := hα_bound i
      exact ⟨δ, hδ_pos, fun t _ ↦ hδ t⟩)
  set x := mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2) α oneDivPNat
  set c := sInf ((fun t ↦ x t 1) '' Set.Ici 0)
  have hzero : x 0 = oneDivPNat :=
    mixedHKTrajectory_zero pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2) α oneDivPNat
  refine ⟨hconv, ?_, ?_⟩
  · have hmem : ∀ t : ℕ, x t 1 ∈ Set.Icc (0 : ℝ) 1 := by
      intro t
      have hhull := mixedHKTrajectory_apply_mem_convexHull pnatPathGraph (fun _ ↦ pnatPathGraph)
        (1 / 2) hα oneDivPNat t 1
      have hsub : convexHull ℝ (Set.range oneDivPNat) ⊆ Set.Icc (0 : ℝ) 1 := by
        refine convexHull_min ?_ (convex_Icc 0 1)
        rintro _ ⟨i, rfl⟩
        simp only [oneDivPNat_apply, Set.mem_Icc]
        have hi1 : (1 : ℝ) ≤ (i.val : ℝ) := Nat.one_le_cast.mpr i.2
        exact ⟨by positivity, div_le_one_of_le₀ hi1 (by positivity)⟩
      exact hsub hhull
    exact ge_of_tendsto' (hconv 1) fun t ↦ (hmem t).1
  · have h0 : x 0 1 ∈ (fun t ↦ x t 1) '' Set.Ici 0 := ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hbdd : BddBelow ((fun t ↦ x t 1) '' Set.Ici 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, -, rfl⟩
      have hhull := mixedHKTrajectory_apply_mem_convexHull pnatPathGraph (fun _ ↦ pnatPathGraph)
        (1 / 2) hα oneDivPNat t 1
      have hsub : convexHull ℝ (Set.range oneDivPNat) ⊆ Set.Ici (0 : ℝ) :=
        convexHull_min (fun _ ⟨i, hi⟩ ↦ hi ▸ by simp [oneDivPNat_apply]) (convex_Ici 0)
      exact hsub hhull
    calc c ≤ x 0 1 := csInf_le hbdd h0
      _ = 1 := by rw [hzero]; simp [oneDivPNat_apply]

/-- Non-monotonicity in time for `i > 1` on the `x₀(i) = 1 / i`, `ε = 1 / 2`, `α = 0` trajectory:
`x 1 2 = 11 / 18` while `x 2 2 = 31 / 54 < 11 / 18` (contrasting with the claim on line 231 of
`main.tex` that `(x_i(t))_{t ≥ s}` is nondecreasing for all
`i > 1`). -/
theorem mixedHKTrajectory_oneDivPNat_two_lt :
    let x := mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2)
      (fun _ _ ↦ 0) oneDivPNat
    x 2 2 = 31 / 54 ∧ x 1 2 = 11 / 18 ∧ x 2 2 < x 1 2 := by
  dsimp only
  set x := mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2)
    (fun _ _ ↦ 0) oneDivPNat
  have hzero : x 0 = oneDivPNat :=
    mixedHKTrajectory_zero pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2)
      (fun _ _ ↦ 0) oneDivPNat
  have hsucc : ∀ t : ℕ, x (t + 1) =
      mixedHKStep pnatPathGraph pnatPathGraph (1 / 2) (fun _ ↦ 0) (x t) :=
    fun t ↦ mixedHKTrajectory_succ pnatPathGraph (fun _ ↦ pnatPathGraph) (1 / 2)
      (fun _ _ ↦ 0) oneDivPNat t
  have hprof0 : hkProfileGraph pnatPathGraph (1 / 2) (x 0) = pnatPathGraph := by
    rw [hzero]; exact hkProfileGraph_pnatPathGraph_oneDivPNat
  have hprof1 : hkProfileGraph pnatPathGraph (1 / 2) (x 1) = pnatPathGraph :=
    hkProfileGraph_mixedHKTrajectory_pnatPathGraph (Nat.zero_le 1) hprof0
      (fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩)
  have hx01 : x 0 1 = 1 := by rw [hzero]; simp [oneDivPNat_apply]
  have hx02 : x 0 2 = 1 / 2 := by rw [hzero]; simp [oneDivPNat_apply]
  have hx03 : x 0 3 = 1 / 3 := by rw [hzero]; simp [oneDivPNat_apply]
  have hx04 : x 0 4 = 1 / 4 := by rw [hzero]; simp [oneDivPNat_apply]
  have hx11 : x 1 1 = 3 / 4 := by
    rw [hsucc 0, mixedHKStep_pnatPathGraph_zero_one hprof0, hx01, hx02]
    norm_num
  have hx12 : x 1 2 = 11 / 18 := by
    have h2 : (2 : ℕ+) ≤ 2 := le_rfl
    rw [hsucc 0, mixedHKStep_pnatPathGraph_zero_of_two_le hprof0 h2]
    have hsub : (2 : ℕ+) - 1 = 1 := by decide
    have hadd : (2 : ℕ+) + 1 = 3 := by decide
    rw [hsub, hadd, hx01, hx02, hx03]
    norm_num
  have hx13 : x 1 3 = 13 / 36 := by
    have h3 : (2 : ℕ+) ≤ 3 := by decide
    rw [hsucc 0, mixedHKStep_pnatPathGraph_zero_of_two_le hprof0 h3]
    have hsub : (3 : ℕ+) - 1 = 2 := by decide
    have hadd : (3 : ℕ+) + 1 = 4 := by decide
    rw [hsub, hadd, hx02, hx03, hx04]
    norm_num
  have hx22 : x 2 2 = 31 / 54 := by
    have h2 : (2 : ℕ+) ≤ 2 := le_rfl
    rw [hsucc 1, mixedHKStep_pnatPathGraph_zero_of_two_le hprof1 h2]
    have hsub : (2 : ℕ+) - 1 = 1 := by decide
    have hadd : (2 : ℕ+) + 1 = 3 := by decide
    rw [hsub, hadd, hx11, hx12, hx13]
    norm_num
  exact ⟨hx22, hx12, by linarith⟩

/-- Counterexample to the unconditioned countable Lyapunov lemma directly on the one-sided
infinite path `pnatPathGraph` (`V = ℕ+`): for `x₀(i) = (-1) ^ i` and `ε = 2` under synchronous
group interaction, there is no finite real sequence `Z : ℕ → ℝ` dominating
`Z (t + 1) + 4 * ∑ i ∈ s, ‖x t i - x (t + 1) i‖ ^ 2` across all finite subsets `s : Finset ℕ+`. -/
theorem not_exists_real_lyapunov_pnatPathGraph_alt :
    let x₀ : ℕ+ → ℝ := fun i ↦ (-1 : ℝ) ^ i.val
    ¬ ∃ Z : ℕ → ℝ, (∀ t, 0 ≤ Z t) ∧ ∀ (t : ℕ) (s : Finset ℕ+),
      Z (t + 1) + 4 * ∑ i ∈ s,
        ‖mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 2 (fun _ _ ↦ (0 : ℝ)) x₀ t i -
          mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 2
            (fun _ _ ↦ (0 : ℝ)) x₀ (t + 1) i‖ ^ 2 ≤ Z t := by
  dsimp only
  let x₀ : ℕ+ → ℝ := fun i ↦ (-1 : ℝ) ^ i.val
  have hprof : hkProfileGraph pnatPathGraph 2 x₀ = pnatPathGraph := by
    ext i j
    simp only [hkProfileGraph_adj, Real.norm_eq_abs]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    calc |x₀ i - x₀ j| ≤ |x₀ i| + |x₀ j| := abs_sub _ _
      _ = 2 := by simp only [x₀, abs_pow, abs_neg, abs_one, one_pow]; norm_num
  rintro ⟨Z, hZ0, hZ⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (Z 0 / (64 / 9))
  let s : Finset ℕ+ := (Finset.Ico 1 (N + 1)).image Nat.succPNat
  have hbound : ∑ i ∈ s,
      ‖mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 2 (fun _ _ ↦ (0 : ℝ)) x₀ 0 i -
        mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 2
          (fun _ _ ↦ (0 : ℝ)) x₀ 1 i‖ ^ 2 = (N : ℝ) * (16 / 9 : ℝ) := by
    have hterm : ∀ i ∈ s,
        ‖mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 2 (fun _ _ ↦ (0 : ℝ)) x₀ 0 i -
          mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 2
            (fun _ _ ↦ (0 : ℝ)) x₀ 1 i‖ ^ 2 = 16 / 9 := by
      intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      let k : ℕ+ := n.succPNat
      have hk2 : 2 ≤ k := by change 2 ≤ n + 1; omega
      have hN_eq : hkUpdateNeighbors pnatPathGraph pnatPathGraph 2 x₀ k =
          closedSocialNeighbors pnatPathGraph k :=
        hkUpdateNeighbors_eq_closedSocialNeighbors_of_profile_eq hprof k
      have hclosed : closedSocialNeighbors pnatPathGraph k = {k - 1, k, k + 1} :=
        closedSocialNeighbors_pnatPathGraph_of_two_le hk2
      have hkm1 : k - 1 = (⟨n, hn1⟩ : ℕ+) := PNat.eq (by
        have hsub : (k - 1 : ℕ+).val = k.val - 1 := by
          have hlt : (1 : ℕ+) < k := by change 1 < n + 1; omega
          rw [PNat.sub_coe, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]; rfl
        rw [hsub]; change n + 1 - 1 = n; omega)
      have h1 : (k - 1 : ℕ+) ≠ k := by
        intro h; have := congrArg PNat.val h
        rw [hkm1] at this; change n = n + 1 at this; omega
      have h2 : (k - 1 : ℕ+) ≠ k + 1 := by
        intro h; have := congrArg PNat.val h
        rw [hkm1] at this; change n = n + 1 + 1 at this; omega
      have hne1 : k - 1 ∉ ({k, k + 1} : Finset ℕ+) := by simp [h1, h2]
      have hne2 : k ∉ ({k + 1} : Finset ℕ+) := by
        simp only [Finset.mem_singleton, ← PNat.coe_inj, PNat.add_coe, PNat.val_ofNat]
        change n + 1 ≠ n + 1 + 1; omega
      have hx1 : mixedHKTrajectory pnatPathGraph (fun _ ↦ pnatPathGraph) 2
          (fun _ _ ↦ (0 : ℝ)) x₀ 1 k = (-1 / 3 : ℝ) * (-1 : ℝ) ^ (n + 1) := by
        rw [mixedHKTrajectory_succ, mixedHKTrajectory_zero, mixedHKStep_apply, hN_eq, hclosed,
          Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
          Finset.card_singleton, Finset.sum_insert hne1, Finset.sum_insert hne2,
          Finset.sum_singleton, hkm1]
        have hx_km1 : x₀ (⟨n, hn1⟩ : ℕ+) = (-1 : ℝ) ^ n := rfl
        have hx_k : x₀ k = (-1 : ℝ) ^ (n + 1) := rfl
        have hx_kp1 : x₀ (k + 1) = (-1 : ℝ) ^ (n + 2) := rfl
        rw [hx_km1, hx_k, hx_kp1, pow_succ (-1 : ℝ) n, pow_succ (-1 : ℝ) (n + 1),
          pow_succ (-1 : ℝ) n]
        push_cast; simp only [smul_eq_mul]; ring
      rw [mixedHKTrajectory_zero, hx1, Real.norm_eq_abs, sq_abs]
      have hx0 : x₀ k = (-1 : ℝ) ^ (n + 1) := rfl
      rw [hx0]
      have hdiff : (-1 : ℝ) ^ (n + 1) - (-1 / 3 : ℝ) * (-1 : ℝ) ^ (n + 1) =
          (4 / 3 : ℝ) * (-1 : ℝ) ^ (n + 1) := by ring
      have hsq : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
      rw [hdiff, mul_pow, hsq]; norm_num
    have hcard : s.card = N := by
      rw [Finset.card_image_of_injective _ Nat.succPNat_injective, Nat.card_Ico]; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
  have h0 := hZ 0 s
  rw [hbound] at h0
  have hZ1 := hZ0 1
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 64 / 9)] at hN
  linarith

end AsymptoticStability

end Papers.arxiv_2408_03713
