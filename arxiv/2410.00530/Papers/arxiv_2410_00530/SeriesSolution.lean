module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2410_00530.DecayPaths
public import Papers.arxiv_2410_00530.Defs

import Papers.arxiv_2410_00530.Variational

/-!
# Explicit Series Solution for the Undiscounted Global Eikonal Equation

This module constructs the explicit path-series value function `u₀` for the undiscounted global
Eikonal equation `G[u] = ℓ` with `⨅ x, u x = 0` on a metric space, proves equality with the
antitone-restricted path series, establishes the one-step Bellman dynamic programming identity,
proves that `u₀` solves the undiscounted global Eikonal equation under `(H₀)`, and shows that `u₀`
dominates every subsolution, following Sections 3.1 and 4.2 of Lê and Tapia-García
(`arXiv:2410.00530v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».seriesSolutionENN`,
  `Papers.«arxiv-2410.00530».antitoneSeriesSolutionENN`,
  `Papers.«arxiv-2410.00530».seriesSolution`, `Papers.«arxiv-2410.00530».antitoneSeriesSolution`:
  path-series value functions over admissible and antitone decay paths, with real `sInf`
  characterizations `seriesSolution_eq_sInf` and `antitoneSeriesSolution_eq_sInf`.
- `Papers.«arxiv-2410.00530».seriesSolutionENN_eq_antitoneSeriesSolutionENN`,
  `Papers.«arxiv-2410.00530».seriesSolution_eq_antitoneSeriesSolution`: equality of unrestricted
  and antitone-restricted series value functions.
- `Papers.«arxiv-2410.00530».seriesSolutionENN_bellman`,
  `Papers.«arxiv-2410.00530».seriesSolution_bellman`: one-step Bellman dynamic programming
  identities.
- `Papers.«arxiv-2410.00530».isRealSolution_zero_seriesSolution`,
  `Papers.«arxiv-2410.00530».isSolution_zero_seriesSolutionENN`: explicit series solution under
  `(H₀)`.
- `Papers.«arxiv-2410.00530».le_seriesSolutionENN_of_isSubsolutionENN`,
  `Papers.«arxiv-2410.00530».le_seriesSolution_of_isRealSubsolution`: domination of arbitrary
  subsolutions by the series value function.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 1: explicit series formula `\label{u_ley}`.
- Section 3.1 (`\label{subsec: exist}`): Proposition `\label{prop.solu_series}` (including
  `\label{eqn.series}` and dynamic programming identity).
- Section 4.2: undiscounted subsolution domination in Corollary `\label{cor: Perron}`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section Helpers

private lemma ennreal_sum_le_tsum (f : ℕ → ℝ≥0∞) (s : Finset ℕ) :
    (∑ k ∈ s, f k) ≤ ∑' n, f n := by
  rw [ENNReal.tsum_eq_iSup_nat]
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun k hk ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  exact (Finset.sum_le_sum_of_subset hsub).trans
    (le_iSup (fun N ↦ ∑ k ∈ Finset.range N, f k) (s.sup id + 1))

private lemma ennreal_le_tsum (f : ℕ → ℝ≥0∞) (k : ℕ) : f k ≤ ∑' n, f n := by
  simpa using ennreal_sum_le_tsum f {k}

private lemma ennreal_tsum_le_tsum {f g : ℕ → ℝ≥0∞} (h : ∀ n, f n ≤ g n) :
    (∑' n, f n) ≤ ∑' n, g n := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  exact iSup_mono fun N ↦ Finset.sum_le_sum fun k _ ↦ h k

private lemma ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑ k ∈ Finset.range m, f k) + (∑' n, f (n + m)) = ∑' n, f n := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  have hshift (N : ℕ) : (∑ k ∈ Finset.range m, f k) + ∑ k ∈ Finset.range N, f (k + m) =
      ∑ k ∈ Finset.range (m + N), f k := by
    rw [Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm])
  refine le_antisymm ?_ ?_
  · set S := ⨆ K, ∑ k ∈ Finset.range K, f k
    by_cases hS : S = ⊤
    · rw [hS]; exact le_top
    · set a := ∑ k ∈ Finset.range m, f k
      have ha_le : a ≤ S := le_iSup (fun K ↦ ∑ k ∈ Finset.range K, f k) m
      have ha_ne : a ≠ ⊤ := (ha_le.trans_lt (lt_top_iff_ne_top.2 hS)).ne
      have hbd : (⨆ N, ∑ k ∈ Finset.range N, f (k + m)) ≤ S - a := iSup_le fun N ↦ by
        refine (ENNReal.add_le_add_iff_left ha_ne).1 ?_
        rw [add_tsub_cancel_of_le ha_le, hshift N]
        exact le_iSup (fun K ↦ ∑ k ∈ Finset.range K, f k) (m + N)
      exact (add_le_add le_rfl hbd).trans_eq (add_tsub_cancel_of_le ha_le)
  · refine iSup_le fun K ↦ ?_
    calc ∑ k ∈ Finset.range K, f k
        ≤ ∑ k ∈ Finset.range (m + K), f k :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left K m))
      _ = (∑ k ∈ Finset.range m, f k) + ∑ k ∈ Finset.range K, f (k + m) := (hshift K).symm
      _ ≤ (∑ k ∈ Finset.range m, f k) + ⨆ N, ∑ k ∈ Finset.range N, f (k + m) :=
          add_le_add le_rfl (le_iSup (fun N ↦ ∑ k ∈ Finset.range N, f (k + m)) K)

private lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) : (∑' n, f n) = f 0 + ∑' n, f (n + 1) := by
  rw [← ennreal_sum_add_tsum_nat_add f 1, Finset.sum_range_one]


private lemma dist_le_sum_Ico {X : Type*} [MetricSpace X] (γ : ℕ → X) {a b : ℕ} (hab : a ≤ b) :
    dist (γ a) (γ b) ≤ ∑ j ∈ Finset.Ico a b, dist (γ j) (γ (j + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d)]
    linarith [ih (Nat.le_add_right a d), dist_triangle (γ a) (γ (a + d)) (γ (a + d + 1))]


private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : (∑' n, ENNReal.ofReal (f n)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le hf (c := (∑' n, ENNReal.ofReal (f n)).toReal) fun s ↦ ?_
  have hle : ENNReal.ofReal (∑ n ∈ s, f n) ≤ ∑' n, ENNReal.ofReal (f n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf n]; exact ennreal_sum_le_tsum _ s
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    (hle.trans_eq (ENNReal.ofReal_toReal h).symm)

private lemma tsum_eq_top_of_eq_top_of_tendsto_zero {X : Type*} [MetricSpace X]
    {ℓ : X → ℝ≥0∞} {γ : ℕ → X} (h0 : ℓ (γ 0) = ⊤) (hlim : Tendsto (ℓ ∘ γ) atTop (𝓝 0)) :
    (∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1))) = ⊤ := by
  classical
  have hex : ∃ n, ℓ (γ n) ≠ ⊤ :=
    let ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists; ⟨n, hn.ne_top⟩
  have hm0 : Nat.find hex ≠ 0 := fun hm0 ↦ Nat.find_spec hex (by rw [hm0]; exact h0)
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hℓk : ℓ (γ k) = ⊤ := not_ne_iff.1 (Nat.find_min hex (by omega))
  have hℓk1 : ℓ (γ (k + 1)) ≠ ⊤ := by have hs := Nat.find_spec hex; rwa [hk_eq] at hs
  have hne : γ k ≠ γ (k + 1) := fun heq ↦ hℓk1 (heq ▸ hℓk)
  have hterm : ℓ (γ k) * edist (γ k) (γ (k + 1)) = ⊤ := by
    rw [hℓk, ENNReal.top_mul (edist_pos.2 hne).ne']
  exact top_unique (hterm ▸ ennreal_le_tsum (fun n ↦ ℓ (γ n) * edist (γ n) (γ (n + 1))) k)


end Helpers

section SeriesValue

variable {X : Type*} [MetricSpace X]

/-! ### Series value functions, finiteness, and real `sInf` formulas -/

/-- Series value function for extended nonnegative data `ℓ : X → ℝ≥0∞`: infimum of
`∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1))` over all admissible decay paths
`γ ∈ decayPathsENN ℓ x`. -/
noncomputable def seriesSolutionENN (ℓ : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨅ γ : decayPathsENN ℓ x, ∑' n, ℓ (γ.1 n) * edist (γ.1 n) (γ.1 (n + 1))

theorem seriesSolutionENN_def (ℓ : X → ℝ≥0∞) (x : X) :
    seriesSolutionENN ℓ x =
      ⨅ γ : decayPathsENN ℓ x, ∑' n, ℓ (γ.1 n) * edist (γ.1 n) (γ.1 (n + 1)) := by rfl

/-- Antitone-path series value function for extended nonnegative data `ℓ : X → ℝ≥0∞`: infimum of
`∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1))` over all antitone decay paths
`γ ∈ antitoneDecayPathsENN ℓ x`. -/
noncomputable def antitoneSeriesSolutionENN (ℓ : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨅ γ : antitoneDecayPathsENN ℓ x, ∑' n, ℓ (γ.1 n) * edist (γ.1 n) (γ.1 (n + 1))

theorem antitoneSeriesSolutionENN_def (ℓ : X → ℝ≥0∞) (x : X) :
    antitoneSeriesSolutionENN ℓ x =
      ⨅ γ : antitoneDecayPathsENN ℓ x, ∑' n, ℓ (γ.1 n) * edist (γ.1 n) (γ.1 (n + 1)) := by rfl

/-- Explicit series candidate `u₀` for the undiscounted global Eikonal equation with real-valued
data `ℓ : X → ℝ`. -/
noncomputable def seriesSolution (ℓ : X → ℝ) (x : X) : ℝ :=
  (seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x).toReal

theorem seriesSolution_def (ℓ : X → ℝ) (x : X) :
    seriesSolution ℓ x = (seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x).toReal := by rfl

/-- Antitone-path series candidate `û₀` for the undiscounted global Eikonal equation with
real-valued data `ℓ : X → ℝ`. -/
noncomputable def antitoneSeriesSolution (ℓ : X → ℝ) (x : X) : ℝ :=
  (antitoneSeriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x).toReal

theorem antitoneSeriesSolution_def (ℓ : X → ℝ) (x : X) :
    antitoneSeriesSolution ℓ x =
      (antitoneSeriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x).toReal := by rfl

theorem seriesSolution_nonneg (ℓ : X → ℝ) (x : X) : 0 ≤ seriesSolution ℓ x := ENNReal.toReal_nonneg

theorem antitoneSeriesSolution_nonneg (ℓ : X → ℝ) (x : X) : 0 ≤ antitoneSeriesSolution ℓ x :=
  ENNReal.toReal_nonneg

theorem seriesSolutionENN_le_tsum {ℓ : X → ℝ≥0∞} {x : X} {γ : ℕ → X} (hγ : γ ∈ decayPathsENN ℓ x) :
    seriesSolutionENN ℓ x ≤ ∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1)) :=
  iInf_le _ (⟨γ, hγ⟩ : decayPathsENN ℓ x)

theorem antitoneSeriesSolutionENN_le_tsum {ℓ : X → ℝ≥0∞} {x : X} {γ : ℕ → X}
    (hγ : γ ∈ antitoneDecayPathsENN ℓ x) :
    antitoneSeriesSolutionENN ℓ x ≤ ∑' n, ℓ (γ n) * edist (γ n) (γ (n + 1)) :=
  iInf_le _ (⟨γ, hγ⟩ : antitoneDecayPathsENN ℓ x)

/-- Replacing admissible decay paths by antitone decay paths leaves `seriesSolutionENN`
unchanged. -/
theorem seriesSolutionENN_eq_antitoneSeriesSolutionENN (ℓ : X → ℝ≥0∞) :
    seriesSolutionENN ℓ = antitoneSeriesSolutionENN ℓ := by
  funext x; refine le_antisymm ?_ ?_
  · rw [antitoneSeriesSolutionENN_def]
    exact le_iInf fun η ↦ seriesSolutionENN_le_tsum
      (antitoneDecayPathsENN_subset_decayPathsENN ℓ x η.2)
  · rw [seriesSolutionENN_def]; refine le_iInf fun γ ↦ ?_
    have hγ := mem_decayPathsENN_iff.1 γ.2
    obtain ⟨η, hη0, hanti, hlim, hle⟩ := exists_antitone_decay_pathENN_le hγ.2
    exact (antitoneSeriesSolutionENN_le_tsum
      (mem_antitoneDecayPathsENN_iff.2 ⟨hη0.trans hγ.1, hanti, hlim⟩)).trans hle

/-- Replacing admissible decay paths by antitone decay paths leaves `seriesSolution` unchanged. -/
theorem seriesSolution_eq_antitoneSeriesSolution (ℓ : X → ℝ) :
    seriesSolution ℓ = antitoneSeriesSolution ℓ := by
  funext x; rw [seriesSolution_def, antitoneSeriesSolution_def,
    seriesSolutionENN_eq_antitoneSeriesSolutionENN]

/-- At any zero of `ℓ : X → ℝ≥0∞`, `seriesSolutionENN ℓ` vanishes. -/
theorem seriesSolutionENN_eq_zero_of_eq_zero {ℓ : X → ℝ≥0∞} {x : X} (hx : ℓ x = 0) :
    seriesSolutionENN ℓ x = 0 := by
  have hmem : (fun _ : ℕ ↦ x) ∈ decayPathsENN ℓ x :=
    mem_decayPathsENN_iff.2 ⟨rfl, by simp [Function.comp_def, hx]⟩
  exact nonpos_iff_eq_zero.1 ((seriesSolutionENN_le_tsum hmem).trans_eq (by simp))

/-- At any zero of `ℓ : X → ℝ`, `seriesSolution ℓ` vanishes. -/
theorem seriesSolution_eq_zero_of_eq_zero {ℓ : X → ℝ} {x : X} (hx : ℓ x = 0) :
    seriesSolution ℓ x = 0 := by
  rw [seriesSolution_def, seriesSolutionENN_eq_zero_of_eq_zero (by simp [hx])]; simp

/-- At any point where `ℓ x = ⊤`, every decay path must eventually leave `{y | ℓ y = ⊤}` with a
positive step, forcing `seriesSolutionENN ℓ x = ⊤`. -/
theorem seriesSolutionENN_eq_top_of_eq_top {ℓ : X → ℝ≥0∞} {x : X} (hx : ℓ x = ⊤) :
    seriesSolutionENN ℓ x = ⊤ :=
  eq_top_iff.2 <| seriesSolutionENN_def ℓ x ▸
    le_iInf fun γ ↦
      let hγ := mem_decayPathsENN_iff.1 γ.2
      (tsum_eq_top_of_eq_top_of_tendsto_zero (hγ.1.symm ▸ hx) hγ.2).ge

/-- Under `HasCriticalDecaySeqENN ℓ`, `seriesSolutionENN ℓ x` is finite at every point where
`ℓ x ≠ ⊤`. -/
theorem seriesSolutionENN_lt_top_of_ne_top {ℓ : X → ℝ≥0∞} (hH : HasCriticalDecaySeqENN ℓ)
    {x : X} (hx : ℓ x ≠ ⊤) : seriesSolutionENN ℓ x < ⊤ := by
  obtain ⟨z, hz_sum, hz_lim⟩ := hasCriticalDecaySeqENN_iff.1 hH
  refine (seriesSolutionENN_le_tsum (cons_mem_decayPathsENN x hz_lim)).trans_lt ?_
  rw [ennreal_tsum_eq_zero_add]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hx.lt_top (edist_lt_top x (z 0)), hz_sum⟩

/-- Under `HasCriticalDecaySeqENN ℓ`, `seriesSolutionENN ℓ x < ⊤` if and only if `ℓ x < ⊤`. -/
theorem seriesSolutionENN_lt_top_iff {ℓ : X → ℝ≥0∞} (hH : HasCriticalDecaySeqENN ℓ) (x : X) :
    seriesSolutionENN ℓ x < ⊤ ↔ ℓ x < ⊤ :=
  ⟨fun h ↦ by by_contra! ht; exact h.ne (seriesSolutionENN_eq_top_of_eq_top (top_unique ht)),
    fun h ↦ seriesSolutionENN_lt_top_of_ne_top hH h.ne⟩

/-- Under `HasCriticalDecaySeq ℓ` and `0 ≤ ℓ`, `seriesSolutionENN` for `ENNReal.ofReal ∘ ℓ` is
finite at every point. -/
theorem seriesSolutionENN_ofReal_lt_top {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    (hH : HasCriticalDecaySeq ℓ) (x : X) :
    seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x < ⊤ :=
  seriesSolutionENN_lt_top_of_ne_top ((hasCriticalDecaySeqENN_ofReal_iff hℓ).2 hH)
    ENNReal.ofReal_ne_top

/-- Under `HasCriticalDecaySeq ℓ` and `0 ≤ ℓ`, `ENNReal.ofReal (seriesSolution ℓ x)` recovers
`seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x`. -/
theorem ofReal_seriesSolution {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    (hH : HasCriticalDecaySeq ℓ) (x : X) :
    ENNReal.ofReal (seriesSolution ℓ x) =
      seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x := by
  rw [seriesSolution_def, ENNReal.ofReal_toReal (seriesSolutionENN_ofReal_lt_top hℓ hH x).ne]

/-- Under `HasCriticalDecaySeq ℓ` and `0 ≤ ℓ`, `ENNReal.ofReal (antitoneSeriesSolution ℓ x)`
recovers `antitoneSeriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x`. -/
theorem ofReal_antitoneSeriesSolution {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    (hH : HasCriticalDecaySeq ℓ) (x : X) :
    ENNReal.ofReal (antitoneSeriesSolution ℓ x) =
      antitoneSeriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) x := by
  rw [← seriesSolution_eq_antitoneSeriesSolution, ← seriesSolutionENN_eq_antitoneSeriesSolutionENN]
  exact ofReal_seriesSolution hℓ hH x

private lemma toReal_iInf_tsum_eq_sInf {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    {P : Set (ℕ → X)} {Q : Set (ℕ → X)} (hPQ : P = Q) :
    (⨅ γ : P, ∑' n, ENNReal.ofReal (ℓ (γ.1 n)) * edist (γ.1 n) (γ.1 (n + 1))).toReal =
      sInf ((fun γ ↦ ∑' n, ℓ (γ n) * dist (γ n) (γ (n + 1))) ''
        {γ ∈ Q | Summable (fun n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1)))}) := by
  let a : (ℕ → X) → ℕ → ℝ := fun γ n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1))
  have ha_nonneg (γ : ℕ → X) (n : ℕ) : 0 ≤ a γ n := mul_nonneg (hℓ _) dist_nonneg
  have hterm (γ : ℕ → X) (n : ℕ) :
      ENNReal.ofReal (ℓ (γ n)) * edist (γ n) (γ (n + 1)) = ENNReal.ofReal (a γ n) := by
    rw [edist_dist, ← ENNReal.ofReal_mul (hℓ (γ n))]
  simp only [hterm]
  let A : Set (ℕ → X) := {γ ∈ Q | Summable (a γ)}
  by_cases hA : A.Nonempty
  · obtain ⟨γ₀, hγ₀Q, hγ₀_sum⟩ := hA
    let S : Set ℝ := (fun γ ↦ ∑' n, a γ n) '' A
    have hS_ne : S.Nonempty := ⟨∑' n, a γ₀ n, γ₀, ⟨hγ₀Q, hγ₀_sum⟩, rfl⟩
    have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact tsum_nonneg (ha_nonneg γ)⟩
    set I := ⨅ γ : P, ∑' n, ENNReal.ofReal (a γ.1 n)
    have hI_lt : I < ⊤ := (iInf_le _ (⟨γ₀, hPQ ▸ hγ₀Q⟩ : P)).trans_lt
      ((ENNReal.ofReal_tsum_of_nonneg (ha_nonneg γ₀) hγ₀_sum).symm ▸ ENNReal.ofReal_lt_top)
    refine le_antisymm (le_csInf hS_ne ?_) ?_
    · rintro _ ⟨γ, ⟨hγQ, hγ_sum⟩, rfl⟩
      have hle : I ≤ ENNReal.ofReal (∑' n, a γ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (ha_nonneg γ) hγ_sum).symm ▸
          iInf_le _ (⟨γ, hPQ ▸ hγQ⟩ : P)
      exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (ha_nonneg γ))).1
        ((ENNReal.ofReal_toReal hI_lt.ne).symm ▸ hle)
    · have hle : ENNReal.ofReal (sInf S) ≤ I := le_iInf fun γ ↦ by
        by_cases htop : (∑' n, ENNReal.ofReal (a γ.1 n)) = ⊤
        · rw [htop]; exact le_top
        · have hsum := summable_of_tsum_ofReal_ne_top (ha_nonneg γ.1) htop
          rw [← ENNReal.ofReal_tsum_of_nonneg (ha_nonneg γ.1) hsum]
          exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨γ.1, ⟨hPQ ▸ γ.2, hsum⟩, rfl⟩)
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
        (hle.trans_eq (ENNReal.ofReal_toReal hI_lt.ne).symm)
  · rw [not_nonempty_iff_eq_empty] at hA
    change (⨅ γ : P, ∑' n, ENNReal.ofReal (a γ.1 n)).toReal = sInf ((fun γ ↦ ∑' n, a γ n) '' A)
    have hI_top : (⨅ γ : P, ∑' n, ENNReal.ofReal (a γ.1 n)) = ⊤ := eq_top_iff.2 (le_iInf fun γ ↦ by
      by_contra! hlt
      have hmem : γ.1 ∈ A := ⟨hPQ ▸ γ.2, summable_of_tsum_ofReal_ne_top (ha_nonneg γ.1) hlt.ne⟩
      rw [hA] at hmem; exact hmem)
    rw [hI_top, hA]; simp

/-- Real `sInf` characterization of `seriesSolution ℓ x` over admissible decay paths with summable
weighted step series. -/
theorem seriesSolution_eq_sInf {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y) (x : X) :
    seriesSolution ℓ x =
      sInf ((fun γ ↦ ∑' n, ℓ (γ n) * dist (γ n) (γ (n + 1))) ''
        {γ ∈ decayPaths ℓ x | Summable (fun n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1)))}) :=
  toReal_iInf_tsum_eq_sInf hℓ (decayPathsENN_ofReal_eq hℓ x)

/-- Real `sInf` characterization of `antitoneSeriesSolution ℓ x` over antitone decay paths with
summable weighted step series. -/
theorem antitoneSeriesSolution_eq_sInf {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y) (x : X) :
    antitoneSeriesSolution ℓ x =
      sInf ((fun γ ↦ ∑' n, ℓ (γ n) * dist (γ n) (γ (n + 1))) ''
        {γ ∈ antitoneDecayPaths ℓ x | Summable (fun n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1)))}) :=
  toReal_iInf_tsum_eq_sInf hℓ (antitoneDecayPathsENN_ofReal_eq hℓ x)

/-- Under `HasCriticalDecaySeq ℓ` and `0 ≤ ℓ`, every point `x : X` admits at least one decay path
with summable weighted step series. -/
theorem summable_decayPaths_nonempty {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    (hH : HasCriticalDecaySeq ℓ) (x : X) :
    {γ ∈ decayPaths ℓ x | Summable (fun n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1)))}.Nonempty := by
  have hlt := seriesSolutionENN_ofReal_lt_top hℓ hH x
  rw [seriesSolutionENN_def, iInf_lt_iff] at hlt
  obtain ⟨γ, hγ_lt⟩ := hlt
  refine ⟨γ.1, (mem_decayPathsENN_ofReal_iff hℓ).1 γ.2,
    summable_of_tsum_ofReal_ne_top (fun n ↦ mul_nonneg (hℓ _) dist_nonneg) ?_⟩
  have heq : (∑' n, ENNReal.ofReal (ℓ (γ.1 n) * dist (γ.1 n) (γ.1 (n + 1)))) =
      ∑' n, ENNReal.ofReal (ℓ (γ.1 n)) * edist (γ.1 n) (γ.1 (n + 1)) := by
    congr 1 with n; rw [edist_dist, ENNReal.ofReal_mul (hℓ (γ.1 n))]
  exact heq ▸ hγ_lt.ne

/-- Every admissible decay path `γ ∈ decayPaths ℓ x` with summable weighted steps upper-bounds
`seriesSolution ℓ x`. -/
theorem seriesSolution_le_tsum {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y) {x : X} {γ : ℕ → X}
    (hγ : γ ∈ decayPaths ℓ x) (hsum : Summable (fun n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1)))) :
    seriesSolution ℓ x ≤ ∑' n, ℓ (γ n) * dist (γ n) (γ (n + 1)) := by
  rw [seriesSolution_eq_sInf hℓ x]
  refine csInf_le ⟨0, ?_⟩ ⟨γ, ⟨hγ, hsum⟩, rfl⟩
  rintro _ ⟨η, _, rfl⟩; exact tsum_nonneg fun n ↦ mul_nonneg (hℓ _) dist_nonneg

/-- Under `HasCriticalDecaySeq ℓ` and `0 ≤ ℓ`, for any `x : X` and `ε > 0`, there exists a decay
path `γ ∈ decayPaths ℓ x` with summable weighted steps and sum strictly below
`seriesSolution ℓ x + ε`. -/
theorem exists_decayPath_tsum_lt_add {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    (hH : HasCriticalDecaySeq ℓ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ ∈ decayPaths ℓ x, Summable (fun n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1))) ∧
      (∑' n, ℓ (γ n) * dist (γ n) (γ (n + 1))) < seriesSolution ℓ x + ε := by
  let A := {γ ∈ decayPaths ℓ x | Summable (fun n ↦ ℓ (γ n) * dist (γ n) (γ (n + 1)))}
  have hS_ne : ((fun γ ↦ ∑' n, ℓ (γ n) * dist (γ n) (γ (n + 1))) '' A).Nonempty :=
    (summable_decayPaths_nonempty hℓ hH x).image _
  have hlt : sInf ((fun γ ↦ ∑' n, ℓ (γ n) * dist (γ n) (γ (n + 1))) '' A) <
      seriesSolution ℓ x + ε := by rw [← seriesSolution_eq_sInf hℓ x]; linarith
  obtain ⟨_, ⟨γ, ⟨hγ, hsum⟩, rfl⟩, hγ_lt⟩ := (csInf_lt_iff ⟨0, by
    rintro _ ⟨η, _, rfl⟩; exact tsum_nonneg fun n ↦ mul_nonneg (hℓ _) dist_nonneg⟩ hS_ne).1 hlt
  exact ⟨γ, hγ, hsum, hγ_lt⟩

/-- Pointwise monotonicity of `seriesSolutionENN` with respect to the weight `ℓ : X → ℝ≥0∞`. -/
theorem seriesSolutionENN_mono {ℓ₁ ℓ₂ : X → ℝ≥0∞} (h : ∀ y, ℓ₁ y ≤ ℓ₂ y) (x : X) :
    seriesSolutionENN ℓ₁ x ≤ seriesSolutionENN ℓ₂ x := by
  rw [seriesSolutionENN_def]; refine le_iInf fun γ ↦ ?_
  have hγ := mem_decayPathsENN_iff.1 γ.2
  have hlim₁ : Tendsto (ℓ₁ ∘ γ.1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hγ.2
      (fun _ ↦ bot_le) (fun n ↦ h (γ.1 n))
  exact (seriesSolutionENN_le_tsum (mem_decayPathsENN_iff.2 ⟨hγ.1, hlim₁⟩)).trans
    (ennreal_tsum_le_tsum fun n ↦ mul_le_mul_of_nonneg_right (h (γ.1 n)) zero_le)

/-- Pointwise monotonicity of `seriesSolution` for nonnegative data under `HasCriticalDecaySeq` on
the majorant. -/
theorem seriesSolution_mono {ℓ₁ ℓ₂ : X → ℝ} (hℓ₁ : ∀ y, 0 ≤ ℓ₁ y)
    (h : ∀ y, ℓ₁ y ≤ ℓ₂ y) (hH₂ : HasCriticalDecaySeq ℓ₂) (x : X) :
    seriesSolution ℓ₁ x ≤ seriesSolution ℓ₂ x := by
  have hℓ₂ : ∀ y, 0 ≤ ℓ₂ y := fun y ↦ (hℓ₁ y).trans (h y)
  exact ENNReal.toReal_mono (seriesSolutionENN_ofReal_lt_top hℓ₂ hH₂ x).ne
    (seriesSolutionENN_mono (fun y ↦ ENNReal.ofReal_le_ofReal (h y)) x)

/-- Restricting `seriesSolutionENN ℓ` to the effective domain `{y | ℓ y ≠ ⊤}` agrees with the
series value function computed intrinsically on the subtype `{y | ℓ y ≠ ⊤}`. -/
theorem seriesSolutionENN_subtype_ne_top (ℓ : X → ℝ≥0∞) (x : {y : X | ℓ y ≠ ⊤}) :
    seriesSolutionENN (ℓ ∘ Subtype.val) x = seriesSolutionENN ℓ x.1 := by
  refine le_antisymm ?_ ?_
  · rw [seriesSolutionENN_def]; refine le_iInf fun γ ↦ ?_
    have hγ := mem_decayPathsENN_iff.1 γ.2
    by_cases hall : ∀ n, ℓ (γ.1 n) ≠ ⊤
    · let γ' : ℕ → {y : X | ℓ y ≠ ⊤} := fun n ↦ ⟨γ.1 n, hall n⟩
      exact (seriesSolutionENN_le_tsum (γ := γ')
        (mem_decayPathsENN_iff.2 ⟨Subtype.ext hγ.1, hγ.2⟩)).trans_eq rfl
    · push Not at hall; obtain ⟨n₀, hn₀⟩ := hall
      have hshift := mem_decayPathsENN_iff.1 (decayPathsENN_shift γ.2 n₀)
      have h0 : (fun m ↦ ℓ (γ.1 (m + n₀))) 0 = ⊤ := by simpa using hn₀
      have htail_top :
          (∑' m, ℓ (γ.1 (m + n₀)) * edist (γ.1 (m + n₀)) (γ.1 (m + n₀ + 1))) = ⊤ := by
        simpa only [Nat.add_right_comm] using
          tsum_eq_top_of_eq_top_of_tendsto_zero (ℓ := ℓ) (γ := fun m ↦ γ.1 (m + n₀)) h0 hshift.2
      rw [← ennreal_sum_add_tsum_nat_add (fun n ↦ ℓ (γ.1 n) * edist (γ.1 n) (γ.1 (n + 1))) n₀,
        htail_top, add_top]
      exact le_top
  · rw [seriesSolutionENN_def]; refine le_iInf fun γ ↦ ?_
    have hγ := mem_decayPathsENN_iff.1 γ.2
    exact (seriesSolutionENN_le_tsum (γ := Subtype.val ∘ γ.1)
      (mem_decayPathsENN_iff.2 ⟨congrArg Subtype.val hγ.1, hγ.2⟩)).trans_eq rfl

/-- If `ℓ : X → ℝ≥0∞` satisfies `HasCriticalDecaySeqENN ℓ`, then its restriction to the effective
domain `{y | ℓ y ≠ ⊤}` also satisfies `HasCriticalDecaySeqENN`. -/
theorem hasCriticalDecaySeqENN_subtype_ne_top {ℓ : X → ℝ≥0∞} (hH : HasCriticalDecaySeqENN ℓ) :
    HasCriticalDecaySeqENN (ℓ ∘ Subtype.val : {y : X | ℓ y ≠ ⊤} → ℝ≥0∞) := by
  obtain ⟨z, hz_sum, hz_lim⟩ := hasCriticalDecaySeqENN_iff.1 hH
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz_lim.eventually (gt_mem_nhds zero_lt_one))
  let z' : ℕ → {y : X | ℓ y ≠ ⊤} :=
    fun k ↦ ⟨z (k + N), (hN (k + N) (Nat.le_add_left N k)).ne_top⟩
  rw [hasCriticalDecaySeqENN_iff]
  refine ⟨z', ?_, (tendsto_add_atTop_iff_nat N).2 hz_lim⟩
  have hle : (∑' k, ℓ (z (k + N)) * edist (z (k + N)) (z (k + N + 1))) ≤
      ∑' n, ℓ (z n) * edist (z n) (z (n + 1)) := by
    rw [← ennreal_sum_add_tsum_nat_add (fun n ↦ ℓ (z n) * edist (z n) (z (n + 1))) N]
    exact le_add_self
  simpa only [z', Function.comp_apply, Subtype.edist_mk_mk, Nat.add_right_comm] using
    hle.trans_lt hz_sum

/-- If `ℓ : X → ℝ≥0∞` satisfies `HasCriticalDecaySeqENN ℓ`, then `y ↦ (ℓ y.1).toReal` on the
effective domain `{y | ℓ y ≠ ⊤}` satisfies `HasCriticalDecaySeq`. -/
theorem hasCriticalDecaySeq_subtype_ne_top {ℓ : X → ℝ≥0∞} (hH : HasCriticalDecaySeqENN ℓ) :
    HasCriticalDecaySeq (fun y : {y : X | ℓ y ≠ ⊤} ↦ (ℓ y.1).toReal) := by
  refine (hasCriticalDecaySeqENN_ofReal_iff (fun _ ↦ ENNReal.toReal_nonneg)).1 ?_
  have heq : (fun y : {y : X | ℓ y ≠ ⊤} ↦ ENNReal.ofReal (ℓ y.1).toReal) = ℓ ∘ Subtype.val :=
    funext fun y ↦ ENNReal.ofReal_toReal y.2
  rw [heq]; exact hasCriticalDecaySeqENN_subtype_ne_top hH

end SeriesValue

section BellmanAndSolution

variable {X : Type*} [MetricSpace X]

/-! ### Bellman dynamic programming identity and solution theorem -/

/-- One-step Bellman dynamic programming identity for `seriesSolutionENN`: for every `x : X`,
`seriesSolutionENN ℓ x = ⨅ y : X, (seriesSolutionENN ℓ y + ℓ x * edist x y)`. -/
theorem seriesSolutionENN_bellman (ℓ : X → ℝ≥0∞) (x : X) :
    seriesSolutionENN ℓ x = ⨅ y : X, (seriesSolutionENN ℓ y + ℓ x * edist x y) := by
  refine le_antisymm (le_iInf fun y ↦ tsub_le_iff_right.1 ?_) ?_
  · rw [seriesSolutionENN_def ℓ y]; refine le_iInf fun η ↦ tsub_le_iff_right.2 ?_
    have hη := mem_decayPathsENN_iff.1 η.2
    let γ : ℕ → X := fun n ↦ Nat.casesOn n x η.1
    have h0 : γ 0 = x := rfl
    have hsucc (n : ℕ) : γ (n + 1) = η.1 n := rfl
    refine (seriesSolutionENN_le_tsum (cons_mem_decayPathsENN x hη.2)).trans_eq ?_
    rw [ennreal_tsum_eq_zero_add (fun n ↦ ℓ (γ n) * edist (γ n) (γ (n + 1))), add_comm]
    simp only [h0, hsucc, hη.1]
  · rw [seriesSolutionENN_def ℓ x]; refine le_iInf fun γ ↦ ?_
    have hγ := mem_decayPathsENN_iff.1 γ.2
    have hγ' : (fun n ↦ γ.1 (n + 1)) ∈ decayPathsENN ℓ (γ.1 1) := decayPathsENN_shift γ.2 1
    calc ⨅ y, (seriesSolutionENN ℓ y + ℓ x * edist x y)
        ≤ seriesSolutionENN ℓ (γ.1 1) + ℓ x * edist x (γ.1 1) :=
          iInf_le (fun y ↦ seriesSolutionENN ℓ y + ℓ x * edist x y) (γ.1 1)
      _ ≤ (∑' n, ℓ (γ.1 (n + 1)) * edist (γ.1 (n + 1)) (γ.1 (n + 1 + 1))) +
            ℓ (γ.1 0) * edist (γ.1 0) (γ.1 1) := by
          rw [hγ.1]; exact add_le_add (seriesSolutionENN_le_tsum hγ') le_rfl
      _ = ∑' n, ℓ (γ.1 n) * edist (γ.1 n) (γ.1 (n + 1)) := by
          rw [add_comm,
            ← ennreal_tsum_eq_zero_add (fun n ↦ ℓ (γ.1 n) * edist (γ.1 n) (γ.1 (n + 1)))]

/-- Multi-step Bellman inequality for `seriesSolutionENN` along any finite path prefix. -/
theorem seriesSolutionENN_le_sum_range_add (ℓ : X → ℝ≥0∞) (γ : ℕ → X) (m : ℕ) :
    seriesSolutionENN ℓ (γ 0) ≤
      (∑ j ∈ Finset.range m, ℓ (γ j) * edist (γ j) (γ (j + 1))) + seriesSolutionENN ℓ (γ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : seriesSolutionENN ℓ (γ m) ≤
        seriesSolutionENN ℓ (γ (m + 1)) + ℓ (γ m) * edist (γ m) (γ (m + 1)) :=
      seriesSolutionENN_bellman ℓ (γ m) ▸ iInf_le _ (γ (m + 1))
    rw [Finset.sum_range_succ, add_assoc]
    exact ih.trans (add_le_add le_rfl (hstep.trans_eq (add_comm _ _)))

/-- One-step Bellman dynamic programming identity for `seriesSolution` under `HasCriticalDecaySeq ℓ`
and `0 ≤ ℓ`. -/
theorem seriesSolution_bellman {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    (hH : HasCriticalDecaySeq ℓ) (x : X) :
    seriesSolution ℓ x = ⨅ y : X, (seriesSolution ℓ y + ℓ x * dist x y) := by
  obtain ⟨z₀, _, _⟩ := hasCriticalDecaySeq_iff.1 hH; have : Nonempty X := ⟨z₀ 0⟩
  let ℓ' : X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (ℓ z)
  have hrhs_ofReal (y : X) : ENNReal.ofReal (seriesSolution ℓ y + ℓ x * dist x y) =
      seriesSolutionENN ℓ' y + ℓ' x * edist x y := by
    rw [ENNReal.ofReal_add (seriesSolution_nonneg ℓ y) (mul_nonneg (hℓ x) dist_nonneg),
      ofReal_seriesSolution hℓ hH y, edist_dist, ENNReal.ofReal_mul (hℓ x)]
  have hbell := seriesSolutionENN_bellman ℓ' x
  rw [← ofReal_seriesSolution hℓ hH x] at hbell; simp only [← hrhs_ofReal] at hbell
  have hbdd : BddBelow (range fun y : X ↦ seriesSolution ℓ y + ℓ x * dist x y) := by
    refine ⟨0, ?_⟩; rintro _ ⟨y, rfl⟩
    exact add_nonneg (seriesSolution_nonneg ℓ y) (mul_nonneg (hℓ x) dist_nonneg)
  refine le_antisymm (le_ciInf fun y ↦ (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (seriesSolution_nonneg ℓ y) (mul_nonneg (hℓ x) dist_nonneg))).1
    (hbell ▸ iInf_le _ y)) ?_
  have hle : ENNReal.ofReal (⨅ y : X, (seriesSolution ℓ y + ℓ x * dist x y)) ≤
      ENNReal.ofReal (seriesSolution ℓ x) :=
    hbell ▸ le_iInf fun y ↦ ENNReal.ofReal_le_ofReal (ciInf_le hbdd y)
  exact (ENNReal.ofReal_le_ofReal_iff (seriesSolution_nonneg ℓ x)).1 hle

/-- Multi-step Bellman inequality for `seriesSolution` along any finite path prefix. -/
theorem seriesSolution_le_sum_range_add {ℓ : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    (hH : HasCriticalDecaySeq ℓ) (γ : ℕ → X) (m : ℕ) :
    seriesSolution ℓ (γ 0) ≤
      (∑ j ∈ Finset.range m, ℓ (γ j) * dist (γ j) (γ (j + 1))) + seriesSolution ℓ (γ m) := by
  have h := seriesSolutionENN_le_sum_range_add (fun y ↦ ENNReal.ofReal (ℓ y)) γ m
  rw [← ofReal_seriesSolution hℓ hH (γ 0), ← ofReal_seriesSolution hℓ hH (γ m)] at h
  have hsum : (∑ j ∈ Finset.range m,
      ENNReal.ofReal (ℓ (γ j)) * edist (γ j) (γ (j + 1))) =
      ENNReal.ofReal (∑ j ∈ Finset.range m, ℓ (γ j) * dist (γ j) (γ (j + 1))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hℓ _) dist_nonneg]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [edist_dist, ENNReal.ofReal_mul (hℓ _)]
  rw [hsum, ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hℓ _) dist_nonneg)
    (seriesSolution_nonneg ℓ (γ m))] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hℓ _) dist_nonneg)
    (seriesSolution_nonneg ℓ (γ m)))).1 h

/-- Any nonnegative function `ℓ : X → ℝ` satisfying `HasCriticalDecaySeq ℓ` has greatest lower
bound `0`. -/
theorem HasCriticalDecaySeq.isGLB_zero {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x)
    (hH : HasCriticalDecaySeq ℓ) : IsGLB (range ℓ) 0 := by
  refine ⟨by rintro _ ⟨x, rfl⟩; exact hℓ x, fun b hb ↦ ?_⟩
  by_contra! hb0; obtain ⟨z, _, hz_lim⟩ := hasCriticalDecaySeq_iff.1 hH
  obtain ⟨n, hn⟩ := (hz_lim.eventually (gt_mem_nhds hb0)).exists
  exact (not_lt_of_ge (hb (mem_range_self (z n)))) hn

/-- Under `HasCriticalDecaySeqENN ℓ`, `seriesSolutionENN ℓ` is a pointwise subsolution of the
undiscounted global Eikonal equation with extended nonnegative data `ℓ`. -/
theorem isSubsolutionENN_zero_seriesSolutionENN {ℓ : X → ℝ≥0∞}
    (hH : HasCriticalDecaySeqENN ℓ) : IsSubsolutionENN 0 ℓ (seriesSolutionENN ℓ) := by
  rw [isSubsolutionENN_iff]; refine ⟨?_, fun x ↦ ?_⟩
  · obtain ⟨z, hz_sum, hz_lim⟩ := hasCriticalDecaySeqENN_iff.1 hH
    by_contra hc0
    set c := ⨅ y, seriesSolutionENN ℓ y
    let f : ℕ → ℝ≥0∞ := fun n ↦ ℓ (z n) * edist (z n) (z (n + 1))
    have hc_le (N : ℕ) : c ≤ ∑' k, f (k + N) := by
      have hzN : (fun k ↦ z (k + N)) ∈ decayPathsENN ℓ (z N) :=
        mem_decayPathsENN_iff.2 ⟨by simp, (tendsto_add_atTop_iff_nat N).2 hz_lim⟩
      have h1 : seriesSolutionENN ℓ (z N) ≤ ∑' k, f (k + N) := by
        simpa only [f, Nat.add_right_comm] using seriesSolutionENN_le_tsum hzN
      exact (iInf_le (seriesSolutionENN ℓ) (z N)).trans h1
    have hc0_le : c ≤ ∑' n, f n := (hc_le 0).trans_eq (by simp)
    have hS_pos : 0 < ∑' n, f n := (pos_iff_ne_zero.2 hc0).trans_le hc0_le
    have hc_ne_top : c ≠ ⊤ := (hc0_le.trans_lt hz_sum).ne
    have hiSup : (∑' n, f n) - c / 2 < ⨆ N, ∑ k ∈ Finset.range N, f k :=
      ENNReal.tsum_eq_iSup_nat ▸
        ENNReal.sub_lt_self hz_sum.ne hS_pos.ne' (ENNReal.div_pos hc0 (by simp)).ne'
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 hiSup
    have hpart_ne_top : (∑ k ∈ Finset.range N, f k) ≠ ⊤ :=
      ((ennreal_sum_le_tsum f (Finset.range N)).trans_lt hz_sum).ne
    have htail_le : (∑' k, f (k + N)) ≤ c / 2 := (ENNReal.add_le_add_iff_left hpart_ne_top).1 <| by
      rw [ennreal_sum_add_tsum_nat_add f N]; exact tsub_le_iff_right.1 hN.le
    exact (not_le_of_gt (ENNReal.half_lt_self hc0 hc_ne_top)) ((hc_le N).trans htail_le)
  · simp only [ENNReal.ofReal_zero, zero_mul, zero_add]
    by_cases hx : ℓ x = ⊤
    · rw [hx]; exact le_top
    · rw [globalSlopeENN_le_iff_le_add (seriesSolutionENN_lt_top_of_ne_top hH hx).ne]
      intro y; rw [seriesSolutionENN_bellman ℓ x]; exact iInf_le _ y

/-- Under `HasCriticalDecaySeq ℓ` and `0 ≤ ℓ`, `seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y))`
is an `ℝ≥0∞`-valued subsolution of `G[u] = ℓ`. -/
theorem isSubsolution_zero_seriesSolutionENN {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x)
    (hH : HasCriticalDecaySeq ℓ) :
    IsSubsolution 0 ℓ (seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y))) :=
  isSubsolution_iff_isSubsolutionENN.2
    (isSubsolutionENN_zero_seriesSolutionENN ((hasCriticalDecaySeqENN_ofReal_iff hℓ).2 hH))

/-- Under `HasCriticalDecaySeq ℓ` and `0 ≤ ℓ`, `seriesSolution ℓ` is a real-valued subsolution of
`G[u] = ℓ`. -/
theorem isRealSubsolution_zero_seriesSolution {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x)
    (hH : HasCriticalDecaySeq ℓ) : IsRealSubsolution 0 ℓ (seriesSolution ℓ) := by
  refine (isSubsolution_ofReal_iff le_rfl (seriesSolution_nonneg ℓ)).1 ?_
  rw [funext (ofReal_seriesSolution hℓ hH)]; exact isSubsolution_zero_seriesSolutionENN hℓ hH

/-- Under `HasCriticalDecaySeq ℓ` and `0 ≤ ℓ`, `seriesSolution ℓ` is lower semicontinuous. -/
theorem lowerSemicontinuous_seriesSolution {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x)
    (hH : HasCriticalDecaySeq ℓ) : LowerSemicontinuous (seriesSolution ℓ) :=
  (isRealSubsolution_zero_seriesSolution hℓ hH).lowerSemicontinuous

/-- Under lower semicontinuity of `ℓ`, `0 ≤ ℓ`, and `HasCriticalDecaySeq ℓ`, `seriesSolution ℓ` is
a real-valued supersolution of the undiscounted global Eikonal equation `G[u] = ℓ`. -/
theorem isRealSupersolution_zero_seriesSolution {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    IsRealSupersolution 0 ℓ (seriesSolution ℓ) := by
  have hsub := isRealSubsolution_zero_seriesSolution hℓ hH
  have hsub_pair := isRealSubsolution_iff.1 hsub
  rw [isRealSupersolution_iff]; refine ⟨hsub.lowerSemicontinuous, hsub_pair.1, fun x ↦ ?_⟩
  simp only [zero_mul, ENNReal.ofReal_zero, zero_add]
  set Gx := globalSlope (fun y ↦ (seriesSolution ℓ y : EReal)) x
  have hGx_ne_top : Gx ≠ ⊤ := by
    have hle := hsub_pair.2 x; simp only [zero_mul, ENNReal.ofReal_zero, zero_add] at hle
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
  set M := Gx.toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hLip : ∀ y, seriesSolution ℓ x - seriesSolution ℓ y ≤ M * dist x y :=
    (globalSlope_coe_le_iff hM_nonneg).1 (by rw [ENNReal.ofReal_toReal hGx_ne_top])
  rw [← ENNReal.ofReal_toReal hGx_ne_top]; refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt; classical
  let a : ℝ := (M + ℓ x) / 2
  have hMa : M < a := by change M < (M + ℓ x) / 2; linarith
  have haℓ : a < ℓ x := by change (M + ℓ x) / 2 < ℓ x; linarith
  have ha_pos : 0 < a := hM_nonneg.trans_lt hMa
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1
    ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ_lsc x)) a haℓ)
  let σ : ℝ := (a - M) * δ / 2
  have hσ_pos : 0 < σ := div_pos (mul_pos (sub_pos.2 hMa) hδ_pos) zero_lt_two
  obtain ⟨γ, hγ_mem, hsum, htsum_lt⟩ := exists_decayPath_tsum_lt_add hℓ hH x hσ_pos
  have hγ_pair := mem_decayPaths_iff.1 hγ_mem
  have hex_out : ∃ n, γ n ∉ Metric.ball x δ :=
    let ⟨n, hn⟩ := (hγ_pair.2.eventually (gt_mem_nhds ha_pos)).exists
    ⟨n, fun hmem ↦ (not_lt_of_ge hn.le) (hball hmem)⟩
  let m := Nat.find hex_out
  have hdist_ge : δ ≤ dist x (γ m) := by
    have hm_out : γ m ∉ Metric.ball x δ := Nat.find_spec hex_out
    rwa [Metric.mem_ball, dist_comm, not_lt] at hm_out
  have hin_ball : ∀ j < m, a ≤ ℓ (γ j) := fun j hj ↦
    (hball (not_not.1 (Nat.find_min hex_out hj))).le
  have htail_sum : Summable (fun n ↦ ℓ (γ (n + m)) * dist (γ (n + m)) (γ (n + 1 + m))) := by
    simpa only [Nat.add_right_comm] using (summable_nat_add_iff m).2 hsum
  have htail_ge : seriesSolution ℓ (γ m) ≤
      ∑' k, ℓ (γ (k + m)) * dist (γ (k + m)) (γ (k + m + 1)) := by
    simpa only [Nat.add_right_comm] using
      seriesSolution_le_tsum hℓ (decayPaths_shift hγ_mem m) htail_sum
  have hpref_ge : a * dist x (γ m) ≤
      ∑ j ∈ Finset.range m, ℓ (γ j) * dist (γ j) (γ (j + 1)) := by
    calc a * dist x (γ m) = a * dist (γ 0) (γ m) := by rw [hγ_pair.1]
      _ ≤ a * ∑ j ∈ Finset.Ico 0 m, dist (γ j) (γ (j + 1)) :=
          mul_le_mul_of_nonneg_left (dist_le_sum_Ico γ (Nat.zero_le m)) ha_pos.le
      _ = ∑ j ∈ Finset.range m, a * dist (γ j) (γ (j + 1)) := by
          rw [Nat.Ico_zero_eq_range, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range m, ℓ (γ j) * dist (γ j) (γ (j + 1)) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right (hin_ball j (Finset.mem_range.1 hj)) dist_nonneg
  have hcomb : a * dist x (γ m) + seriesSolution ℓ (γ m) < seriesSolution ℓ x + σ :=
    (add_le_add hpref_ge htail_ge).trans_lt ((hsum.sum_add_tsum_nat_add m).trans_lt htsum_lt)
  have h1 : (a - M) * δ ≤ (a - M) * dist x (γ m) :=
    mul_le_mul_of_nonneg_left hdist_ge (sub_pos.2 hMa).le
  have h2 : (a - M) * dist x (γ m) < σ := by linarith [hLip (γ m)]
  change (a - M) * dist x (γ m) < (a - M) * δ / 2 at h2
  nlinarith

/-- Explicit series solution theorem for the undiscounted global Eikonal equation: if `ℓ : X → ℝ`
is lower semicontinuous, nonnegative, and satisfies `HasCriticalDecaySeq ℓ`, then
`seriesSolution ℓ` is a finite real-valued solution of `G[u] = ℓ` with `IsGLB (range u) 0`. -/
theorem isRealSolution_zero_seriesSolution {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    IsRealSolution 0 ℓ (seriesSolution ℓ) :=
  isRealSolution_iff.2 ⟨isRealSubsolution_zero_seriesSolution hℓ hH,
    isRealSupersolution_zero_seriesSolution hℓ_lsc hℓ hH⟩

/-- Extended-nonnegative counterpart of `isRealSolution_zero_seriesSolution`: under lower
semicontinuity of `ℓ`, `0 ≤ ℓ`, and `HasCriticalDecaySeq ℓ`,
`seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y))` solves `IsSolution 0 ℓ`. -/
theorem isSolution_zero_seriesSolutionENN {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    IsSolution 0 ℓ (seriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y))) := by
  rw [← funext (ofReal_seriesSolution hℓ hH),
    isSolution_ofReal_iff le_rfl (seriesSolution_nonneg ℓ)]
  exact isRealSolution_zero_seriesSolution hℓ_lsc hℓ hH

/-- Antitone-path counterpart of `isRealSolution_zero_seriesSolution`: under lower semicontinuity
of `ℓ`, `0 ≤ ℓ`, and `HasCriticalDecaySeq ℓ`, `antitoneSeriesSolution ℓ` solves
`IsRealSolution 0 ℓ`. -/
theorem isRealSolution_zero_antitoneSeriesSolution {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    IsRealSolution 0 ℓ (antitoneSeriesSolution ℓ) :=
  seriesSolution_eq_antitoneSeriesSolution ℓ ▸ isRealSolution_zero_seriesSolution hℓ_lsc hℓ hH

/-- Antitone-path counterpart of `isSolution_zero_seriesSolutionENN`: under lower semicontinuity of
`ℓ`, `0 ≤ ℓ`, and `HasCriticalDecaySeq ℓ`,
`antitoneSeriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y))` solves `IsSolution 0 ℓ`. -/
theorem isSolution_zero_antitoneSeriesSolutionENN {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    IsSolution 0 ℓ (antitoneSeriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y))) :=
  seriesSolutionENN_eq_antitoneSeriesSolutionENN (fun y ↦ ENNReal.ofReal (ℓ y)) ▸
    isSolution_zero_seriesSolutionENN hℓ_lsc hℓ hH

/-- `seriesSolutionENN ℓ` pointwise dominates every `ℝ≥0∞`-valued subsolution of the undiscounted
global Eikonal equation associated with `ℓ`. -/
theorem le_seriesSolutionENN_of_isSubsolutionENN {ℓ u : X → ℝ≥0∞}
    (hu : IsSubsolutionENN 0 ℓ u) (x : X) :
    u x ≤ seriesSolutionENN ℓ x := by
  by_cases htop : seriesSolutionENN ℓ x = ⊤
  · rw [htop]; exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by simp)
    have hlt : seriesSolutionENN ℓ x < seriesSolutionENN ℓ x + (ε : ℝ≥0∞) / 2 :=
      ENNReal.lt_add_right htop hε'.ne'
    rw [seriesSolutionENN_def] at hlt
    obtain ⟨γ, hγ_lt⟩ := iInf_lt_iff.1 hlt
    have hγ := mem_decayPathsENN_iff.1 γ.2
    obtain ⟨η, hη0, hanti, hlim, hη_le⟩ := exists_antitone_decay_pathENN_le hγ.2
    have hη_sum_lt : (∑' k, ℓ (η k) * edist (η k) (η (k + 1))) <
        seriesSolutionENN ℓ x + (ε : ℝ≥0∞) / 2 := hη_le.trans_lt hγ_lt
    have hu_pair := isSubsolutionENN_iff.1 hu
    have hu_slope (k : ℕ) : globalSlopeENN u (η k) ≤ ℓ (η k) := by simpa using hu_pair.2 (η k)
    have hu_lim : Tendsto (fun k ↦ globalSlopeENN u (η k)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ bot_le) hu_slope
    have hu_tsum : (∑' k, globalSlopeENN u (η (k + 1)) * edist (η k) (η (k + 1))) < ⊤ := by
      refine (ennreal_tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_right
        ((hu_slope (k + 1)).trans (hanti (Nat.le_succ k))) zero_le).trans_lt ?_
      exact hη_sum_lt.trans_le le_top
    have hliminf : liminf (u ∘ η) atTop = 0 :=
      (liminf_eq_iInf_of_tendsto_globalSlopeENN_zero hu_lim hu_tsum).trans hu_pair.1
    have hex_k : ∃ k, u (η k) < (ε : ℝ≥0∞) / 2 := by
      by_contra! hall
      have hge : (ε : ℝ≥0∞) / 2 ≤ liminf (u ∘ η) atTop := by
        rw [liminf_eq]; exact le_sSup (Eventually.of_forall hall)
      exact (not_le_of_gt hε') (hliminf ▸ hge)
    obtain ⟨k, hk⟩ := hex_k
    have htele (m : ℕ) : u (η 0) ≤ u (η m) +
        ∑ j ∈ Finset.range m, ℓ (η j) * edist (η j) (η (j + 1)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : u (η m) ≤ u (η (m + 1)) + ℓ (η m) * edist (η m) (η (m + 1)) :=
          (le_add_globalSlopeENN_mul_edist u (η m) (η (m + 1))).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hu_slope m) zero_le))
        exact (ih.trans (add_le_add hstep le_rfl)).trans_eq (by rw [Finset.sum_range_succ]; ac_rfl)
    calc u x = u (η 0) := by rw [hη0.trans hγ.1]
      _ ≤ u (η k) + ∑ j ∈ Finset.range k, ℓ (η j) * edist (η j) (η (j + 1)) := htele k
      _ ≤ (ε : ℝ≥0∞) / 2 + (seriesSolutionENN ℓ x + (ε : ℝ≥0∞) / 2) :=
          add_le_add hk.le ((ennreal_sum_le_tsum _ _).trans hη_sum_lt.le)
      _ = seriesSolutionENN ℓ x + ε := by
          rw [add_comm ((ε : ℝ≥0∞) / 2), add_assoc, ENNReal.add_halves]

/-- Under `0 ≤ ℓ` and `HasCriticalDecaySeq ℓ`, `seriesSolution ℓ` pointwise dominates every
real-valued subsolution of the undiscounted global Eikonal equation associated with `ℓ`. -/
theorem le_seriesSolution_of_isRealSubsolution {ℓ v : X → ℝ} (hℓ : ∀ y, 0 ≤ ℓ y)
    (hH : HasCriticalDecaySeq ℓ) (hv : IsRealSubsolution 0 ℓ v) (x : X) :
    v x ≤ seriesSolution ℓ x := by
  have hENN := le_seriesSolutionENN_of_isSubsolutionENN
    (isSubsolution_iff_isSubsolutionENN.1 ((isSubsolution_ofReal_iff le_rfl hv.nonneg).2 hv)) x
  rw [← ofReal_seriesSolution hℓ hH x] at hENN
  exact (ENNReal.ofReal_le_ofReal_iff (seriesSolution_nonneg ℓ x)).1 hENN

end BellmanAndSolution

end Papers.arxiv_2410_00530
