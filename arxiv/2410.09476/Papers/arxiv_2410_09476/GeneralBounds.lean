module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenka Kopfová, Josef Tkadlec, "Colonization
   times in Moran process on graphs", arXiv:2410.09476 (v1), https://arxiv.org/abs/2410.09476.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2410_09476.PhaseBounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Section 2: General Colonization Bounds

This module formalizes Section 2 (*General bounds*) and the corresponding main-text theorems of
Lenka Kopfová and Josef Tkadlec, *"Colonization times in Moran process on graphs"*
(`arXiv:2410.09476v1`):
1. **General cubic upper bound (`\label{thm:directed_upper_bound}` / `\label{thm:upper bound}`)**:
   `T(D, v) ≤ n³ / 2 - n² / 2` and `T(D) ≤ n³ / 2 - n² / 2` on loopless finite digraphs.
2. **Backward digraph `B_n`**:
   `backwardDigraph n` achieves `T(B_n, 0) = T(B_n) = n³ / 2 - n² / 2` for every `n ≥ 1`.
3. **Half-path DAG `HP_{2k}`**: `halfPathDigraph k` has `T(HP_{2k}, 0) = (2k)³ / 4 + o((2k)²)`.
4. **General `Ω(n log n)` lower bound**: `T(D, v) ≥ n · H_{n - 1} ≥ n · log n`.

## Main declarations

* `Papers.arxiv_2410_09476.IsStartingState.inv_card_mul_ncard_le_continuousGainProb`,
  `colonizationTime_le_cubic`, `maxColonizationTime_le_cubic`,
  `maxColonizationTime_toDigraph_le_cubic`, `realTime_le_sq_div_two`
* `Papers.arxiv_2410_09476.backwardDigraph`, `colonizationTime_backwardDigraph`,
  `maxColonizationTime_backwardDigraph`, `exists_digraph_colonizationTime_eq_cubic`
* `Papers.arxiv_2410_09476.halfPathDigraph`, `isAcyclic_halfPathDigraph`,
  `le_colonizationTime_halfPathDigraph`, `colonizationTime_halfPathDigraph_le`,
  `colonizationTime_halfPathDigraph_sub_isLittleO`,
  `exists_acyclic_digraph_colonizationTime_asymptotic`
* `Papers.arxiv_2410_09476.card_mul_harmonic_le_colonizationTime`,
  `card_mul_log_le_colonizationTime`, `isBigO_card_mul_log_colonizationTime`

## Source correspondence

* `arxiv.tex`, lines 290–306, 504–512, and 645–744.

## Formalization Notes

* Proof of `\label{thm:backward}` (`arxiv.tex`, line 695): writes
  `n² · (n - 1) / 2 = n³ / 2 + o(n²)`, whereas `n² · (n - 1) / 2 - n³ / 2 = -n² / 2 ≠ o(n²)`
  under the paper's `o(·)` convention (witnessed in
  `errata_backwardDigraph_sub_cubic_not_isLittleO`); the exact value `n³ / 2 - n² / 2` is proved
  in `colonizationTime_backwardDigraph`.
-/

public section

namespace Papers.arxiv_2410_09476

open Asymptotics Filter
open scoped ENNReal NNReal

section GeneralUpperBound

variable {V : Type*} [Fintype V]

private lemma ncard_lt_card_of_ne_univ {X : Set V} (hne : X ≠ Set.univ) :
    X.ncard < Fintype.card V := by
  have hlt := Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne) (Set.toFinite Set.univ)
  rwa [(Set.ncard_univ V).trans Nat.card_eq_fintype_card] at hlt

private noncomputable def stagePotential (g : ℕ → ℝ) (X : Set V) : ℝ :=
  ∑ k ∈ Finset.Ico X.ncard (Fintype.card V), g k

private lemma stagePotential_univ (g : ℕ → ℝ) : stagePotential g (Set.univ : Set V) = 0 := by
  simp [stagePotential, (Set.ncard_univ V).trans Nat.card_eq_fintype_card]

private lemma stagePotential_insert_of_notMem (g : ℕ → ℝ) {X : Set V} {w : V}
    (hne : X ≠ Set.univ) (hw : w ∉ X) :
    stagePotential g X = g X.ncard + stagePotential g (insert w X) := by
  have hlt := ncard_lt_card_of_ne_univ hne
  have hins := Set.ncard_insert_of_notMem hw (Set.toFinite X)
  have hIco : Finset.Ico X.ncard (Fintype.card V) =
      insert X.ncard (Finset.Ico (X.ncard + 1) (Fintype.card V)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  simp only [stagePotential, hins, hIco]; rw [Finset.sum_insert (by simp)]

private lemma sum_continuousExpandProb_mul_stagePotential {D : Digraph V} {X : Set V}
    (g : ℕ → ℝ) (hne : X ≠ Set.univ) :
    ∑ w : V, continuousExpandProb D X w * stagePotential g (insert w X) =
      continuousGainProb D X * (stagePotential g X - g X.ncard) := by
  rw [continuousGainProb_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ X
  · simp [continuousExpandProb_of_mem hw]
  · have hpot := stagePotential_insert_of_notMem (V := V) g hne hw; congr 1; linarith

private lemma sum_Ico_one_cast_eq (n : ℕ) :
    (n : ℝ) * (∑ k ∈ Finset.Ico 1 n, (k : ℝ)) = (n : ℝ) ^ 3 / 2 - (n : ℝ) ^ 2 / 2 := by
  suffices ∀ m : ℕ, ∑ k ∈ Finset.Ico 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 by
    rw [this n]; ring
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m; · simp
    have hsplit : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]; push_cast; ring

private lemma exists_adj_of_continuousExpandProb_pos {D : Digraph V} {X : Set V} {w : V}
    (hw : w ∉ X) (hpos : 0 < continuousExpandProb D X w) : ∃ u ∈ X, D.Adj u w := by
  rw [continuousExpandProb_of_notMem hw, inMutantWeight_def] at hpos
  have hsum_pos := pos_of_mul_pos_right hpos (by positivity)
  by_contra! hall
  have h0 : ∑ u : V, {u : V | u ∈ X ∧ D.Adj u w}.indicator (fun u ↦ (D.outDegree u : ℝ)⁻¹) u = 0 :=
    Finset.sum_eq_zero fun u _ ↦
      Set.indicator_of_notMem (fun h : u ∈ X ∧ D.Adj u w ↦ hall u h.1 h.2) _
  linarith

private lemma continuousExpandProb_eq_of_unique_inMutant {D : Digraph V} {X : Set V} {u₀ w : V}
    (hw : w ∉ X) (huniq : ∀ u : V, (u ∈ X ∧ D.Adj u w) ↔ u = u₀) :
    continuousExpandProb D X w = (Fintype.card V : ℝ)⁻¹ * (D.outDegree u₀ : ℝ)⁻¹ := by
  rw [continuousExpandProb_of_notMem hw, inMutantWeight_def]; congr 1; rw [Finset.sum_eq_single u₀]
  · simp [(huniq u₀).mpr rfl]
  · intro u _ hu; have hnot : ¬ (u ∈ X ∧ D.Adj u w) := fun h ↦ hu ((huniq u).mp h); simp [hnot]
  · simp

private lemma continuousExpandProb_eq_zero_of_no_inMutant {D : Digraph V} {X : Set V} {w : V}
    (hno : w ∉ X → ∀ u ∈ X, ¬ D.Adj u w) : continuousExpandProb D X w = 0 := by
  by_cases hw : w ∈ X
  · exact continuousExpandProb_of_mem hw
  · by_contra hne
    obtain ⟨u, huX, hadj⟩ := exists_adj_of_continuousExpandProb_pos hw
      (lt_of_le_of_ne (continuousExpandProb_nonneg D X w) (Ne.symm hne))
    exact hno hw u huX hadj

/-- **Stage gain probability lower bound on loopless digraphs**:
in any non-fixated starting state `M` on a loopless digraph `D`, `P_k ≥ 1 / (n · |M|)`. -/
theorem IsStartingState.inv_card_mul_ncard_le_continuousGainProb {D : Digraph V} {M : Set V}
    (hloop : D.IsLoopless) (hM : IsStartingState D M) (hne : M ≠ Set.univ) :
    ((Fintype.card V : ℝ) * (M.ncard : ℝ))⁻¹ ≤ continuousGainProb D M := by
  obtain ⟨u, w, he⟩ := hM.exists_isActiveEdge hne
  rcases isActiveEdge_iff.mp he with ⟨hu, hw, hadj⟩
  have ha_pos : 1 ≤ activeOutDegree D M u := activeOutDegree_def D M u ▸
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, mem_activeOutNeighborSet_iff.mpr ⟨hw, hadj⟩⟩
  have hsub : D.outNeighborSet u ⊆ activeOutNeighborSet D M u ∪ (M \ {u}) := fun x hx ↦ by
    rw [Digraph.mem_outNeighborSet_iff] at hx; by_cases hxM : x ∈ M
    · exact Or.inr ⟨hxM, fun hxu ↦ hloop.not_adj_self u (hxu ▸ hx)⟩
    · exact Or.inl (mem_activeOutNeighborSet_iff.mpr ⟨hxM, hx⟩)
  have hdiff : (M \ {u}).ncard + 1 = M.ncard :=
    (Set.ncard_insert_of_notMem (show u ∉ M \ {u} from fun h ↦ h.2 rfl) (Set.toFinite _)).symm.trans
      (congrArg Set.ncard (Set.insert_sdiff_self_of_mem hu))
  have hout_le : D.outDegree u + 1 ≤ activeOutDegree D M u + M.ncard := by
    have h1 := Digraph.outDegree_eq_ncard D u ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 := activeOutDegree_def D M u ▸ Set.ncard_union_le (activeOutNeighborSet D M u) (M \ {u})
    omega
  have hd_pos : (0 : ℝ) < D.outDegree u := by
    exact_mod_cast Digraph.outDegree_pos_iff.mpr ⟨w, hadj⟩
  have hk_ge_one : (1 : ℝ) ≤ M.ncard := by exact_mod_cast (by omega : 1 ≤ M.ncard)
  have ha_ge_one : (1 : ℝ) ≤ activeOutDegree D M u := by exact_mod_cast ha_pos
  have hd_le_real : (D.outDegree u : ℝ) + 1 ≤ (activeOutDegree D M u : ℝ) + (M.ncard : ℝ) := by
    exact_mod_cast hout_le
  have hdiv : (M.ncard : ℝ)⁻¹ ≤ (activeOutDegree D M u : ℝ) / (D.outDegree u : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hd_pos]; nlinarith
  rw [continuousGainProb_eq_sum_activeOutDegree, mul_inv]
  refine mul_le_mul_of_nonneg_left (hdiv.trans ?_) (by positivity)
  simpa [Set.indicator_of_mem hu] using Finset.single_le_sum
    (f := fun x : V ↦ M.indicator (fun x ↦ (activeOutDegree D M x : ℝ) / (D.outDegree x : ℝ)) x)
    (fun x _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x) (Finset.mem_univ u)

private lemma colonizationTimeFrom_le_cubic_sum {D : Digraph V} {M : Set V}
    (hloop : D.IsLoopless) (hM : IsStartingState D M) :
    colonizationTimeFrom D M ≤
      (Fintype.card V : ℝ) * ∑ k ∈ Finset.Ico M.ncard (Fintype.card V), (k : ℝ) := by
  let g : ℕ → ℝ := fun k ↦ (Fintype.card V : ℝ) * (k : ℝ)
  have hle : hittingTimeFrom D {Set.univ} M ≤ stagePotential g M := by
    refine hittingTimeFrom_le_of_step (I := Set.univ) rfl hM trivial (fun _ _ _ _ _ _ _ ↦ trivial)
      (fun X _ _ hXB ↦ by rw [Set.mem_singleton_iff.mp hXB, stagePotential_univ])
      (fun X _ hsub hXB ↦ ?_)
    have hne : X ≠ Set.univ := Set.mem_singleton_iff.not.mp hXB
    have hX : IsStartingState D X := hM.mono hsub
    obtain ⟨u₀, _, he₀⟩ := hX.exists_isActiveEdge hne
    have : Nonempty V := ⟨u₀⟩
    have hX_pos : (0 : ℝ) < X.ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite X)).mpr ⟨u₀, (isActiveEdge_iff.mp he₀).1⟩
    have hnk_pos : 0 < (Fintype.card V : ℝ) * (X.ncard : ℝ) :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hX_pos
    have hprod : 1 ≤ continuousGainProb D X * ((Fintype.card V : ℝ) * (X.ncard : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right
        (hX.inv_card_mul_ncard_le_continuousGainProb hloop hne) hnk_pos.le
      rwa [inv_mul_cancel₀ hnk_pos.ne'] at h
    rw [sum_continuousExpandProb_mul_stagePotential g hne]; dsimp only [g]; linarith
  rw [colonizationTimeFrom_eq_hittingTimeFrom]; simpa [stagePotential, g, Finset.mul_sum] using hle

/-- Extended-real cubic upper bound `T(D, {v}) ≤ n³ / 2 - n² / 2` in `ℝ≥0∞` for starting `v`
(`\label{thm:directed_upper_bound}`, `arxiv.tex:L290-293`). -/
theorem colonizationTimeENNReal_le_cubic {D : Digraph V} {v : V}
    (hloop : D.IsLoopless) (hv : IsStartingState D {v}) :
    colonizationTimeENNReal D {v} ≤
      ENNReal.ofReal ((Fintype.card V : ℝ) ^ 3 / 2 - (Fintype.card V : ℝ) ^ 2 / 2) := by
  have hfin : colonizationTimeENNReal D {v} ≠ ⊤ := (colonizationTimeENNReal_lt_top_iff.mpr hv).ne
  have hreal := colonizationTimeFrom_le_cubic_sum hloop hv
  rw [Set.ncard_singleton, sum_Ico_one_cast_eq] at hreal
  rw [← ENNReal.ofReal_toReal hfin, ← colonizationTimeFrom_def]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **General cubic upper bound** (`\label{thm:directed_upper_bound}`, `arxiv.tex:L290-293`):
on any loopless finite digraph `D` and starting vertex `v`, `T(D, v) ≤ n³ / 2 - n² / 2`. -/
theorem colonizationTime_le_cubic {D : Digraph V} {v : V} (hloop : D.IsLoopless)
    (hv : IsStartingState D {v}) :
    colonizationTime D v ≤ (Fintype.card V : ℝ) ^ 3 / 2 - (Fintype.card V : ℝ) ^ 2 / 2 := by
  rw [colonizationTime_def]
  have h := colonizationTimeFrom_le_cubic_sum hloop hv
  rwa [Set.ncard_singleton, sum_Ico_one_cast_eq] at h

/-- Classic-Moran corollary `T_L(D, v) ≤ n³ / 2 - n² / 2` on loopless finite digraphs
(`\label{thm:directed_upper_bound}`, `arxiv.tex:L650`). -/
theorem classicColonizationTime_le_cubic {D : Digraph V} {v : V} (hloop : D.IsLoopless)
    (hv : IsStartingState D {v}) :
    classicColonizationTime D v ≤ (Fintype.card V : ℝ) ^ 3 / 2 - (Fintype.card V : ℝ) ^ 2 / 2 :=
  (classicColonizationTime_le_colonizationTime D v).trans (colonizationTime_le_cubic hloop hv)

/-- **General cubic upper bound on worst-case colonization time**
(`\label{thm:directed_upper_bound}`, `arxiv.tex:L290-293`):
for any loopless finite digraph `D` admitting a starting vertex, `T(D) ≤ n³ / 2 - n² / 2`. -/
theorem maxColonizationTime_le_cubic {D : Digraph V} (hloop : D.IsLoopless)
    (hstart : ∃ v : V, IsStartingState D {v}) :
    maxColonizationTime D ≤ (Fintype.card V : ℝ) ^ 3 / 2 - (Fintype.card V : ℝ) ^ 2 / 2 := by
  rw [maxColonizationTime_def]; obtain ⟨v₀, hv₀⟩ := hstart
  refine csSup_le ⟨colonizationTime D v₀, v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩; exact colonizationTime_le_cubic hloop hv

/-- Worst-case classic-Moran cubic upper bound `T_L(D) ≤ n³ / 2 - n² / 2`. -/
theorem maxClassicColonizationTime_le_cubic {D : Digraph V} (hloop : D.IsLoopless)
    (hstart : ∃ v : V, IsStartingState D {v}) :
    maxClassicColonizationTime D ≤ (Fintype.card V : ℝ) ^ 3 / 2 - (Fintype.card V : ℝ) ^ 2 / 2 :=
  (maxClassicColonizationTime_le_maxColonizationTime D hstart).trans
    (maxColonizationTime_le_cubic hloop hstart)

/-- Undirected connected-graph specialization `T(G) ≤ n³ / 2 - n² / 2`
(`\label{thm:directed_upper_bound}`, `arxiv.tex:L290-293`). -/
theorem maxColonizationTime_toDigraph_le_cubic {G : SimpleGraph V}
    (hconn : G.Connected) :
    maxColonizationTime G.toDigraph ≤
      (Fintype.card V : ℝ) ^ 3 / 2 - (Fintype.card V : ℝ) ^ 2 / 2 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hconn.nonempty
  exact maxColonizationTime_le_cubic G.isLoopless_toDigraph
    ⟨v₀, forall_isStartingState_toDigraph_singleton_iff_connected.mpr hconn v₀⟩

/-- Undirected connected-graph specialization `T_L(G) ≤ n³ / 2 - n² / 2`. -/
theorem maxClassicColonizationTime_toDigraph_le_cubic {G : SimpleGraph V}
    (hconn : G.Connected) :
    maxClassicColonizationTime G.toDigraph ≤
      (Fintype.card V : ℝ) ^ 3 / 2 - (Fintype.card V : ℝ) ^ 2 / 2 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hconn.nonempty
  exact maxClassicColonizationTime_le_cubic G.isLoopless_toDigraph
    ⟨v₀, forall_isStartingState_toDigraph_singleton_iff_connected.mpr hconn v₀⟩

/-- **Real-time upper bound on loopless finite digraphs** (`arxiv.tex:L492`): for any starting
vertex `v` of a loopless finite digraph `D`, `R(D, v) ≤ n² / 2 - n / 2`. -/
theorem realTime_le_sq_div_two {D : Digraph V} {v : V} (hloop : D.IsLoopless)
    (hv : IsStartingState D {v}) :
    realTime D v ≤ (Fintype.card V : ℝ) ^ 2 / 2 - (Fintype.card V : ℝ) / 2 := by
  have : Nonempty V := ⟨v⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcol := colonizationTime_le_cubic hloop hv
  rw [colonizationTime_eq_card_mul_realTime hv] at hcol
  have hrhs : (Fintype.card V : ℝ) *
      ((Fintype.card V : ℝ) ^ 2 / 2 - (Fintype.card V : ℝ) / 2) =
      (Fintype.card V : ℝ) ^ 3 / 2 - (Fintype.card V : ℝ) ^ 2 / 2 := by ring
  exact le_of_mul_le_mul_left (hcol.trans_eq hrhs.symm) hn_pos

/-- **General harmonic lower bound `T(D, v) ≥ n · H_{n - 1}`** (`arxiv.tex:L734-737`): for any
starting vertex `v` on a finite digraph `D`, `n · H_{n - 1} ≤ T(D, v)`. -/
theorem card_mul_harmonic_le_colonizationTime {D : Digraph V} {v : V}
    (hv : IsStartingState D {v}) :
    (Fintype.card V : ℝ) * (harmonic (Fintype.card V - 1) : ℝ) ≤ colonizationTime D v := by
  have : Nonempty V := ⟨v⟩
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  let g : ℕ → ℝ := fun j ↦ (Fintype.card V : ℝ) * (j : ℝ)⁻¹
  have hge : stagePotential g ({v} : Set V) ≤ hittingTimeFrom D {Set.univ} {v} := by
    refine le_hittingTimeFrom_of_step (I := Set.univ) rfl hv trivial (fun _ _ _ _ _ _ _ ↦ trivial)
      (fun X _ _ hXB ↦ by rw [Set.mem_singleton_iff.mp hXB, stagePotential_univ])
      (fun X _ hsub hXB ↦ ?_)
    have hne : X ≠ Set.univ := Set.mem_singleton_iff.not.mp hXB
    have hX_pos : (0 : ℝ) < X.ncard := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite X)).mpr ⟨v, hsub (Set.mem_singleton v)⟩
    have hV_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn_pos
    have h1 := mul_le_mul_of_nonneg_right (continuousGainProb_le_card_div D X)
      (show 0 ≤ (Fintype.card V : ℝ) * (X.ncard : ℝ)⁻¹ by positivity)
    have hcancel : (X.ncard : ℝ) / (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) * (X.ncard : ℝ)⁻¹) = 1 := by field_simp [hX_pos.ne', hV_pos.ne']
    rw [sum_continuousExpandProb_mul_stagePotential g hne]; dsimp only [g]; linarith
  have hIco_eq : Finset.Ico 1 (Fintype.card V) = Finset.Icc 1 (Fintype.card V - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [colonizationTime_def, colonizationTimeFrom_eq_hittingTimeFrom]
  refine le_trans ?_ hge
  simp only [stagePotential, Set.ncard_singleton, g, ← Finset.mul_sum, hIco_eq,
    harmonic_eq_sum_Icc]; push_cast; exact le_rfl

/-- **General logarithmic lower bound `T(D, v) ≥ n · log n`** (`arxiv.tex:L734-737`): for any
starting vertex `v` on a finite digraph `D`, `n · log n ≤ T(D, v)`. -/
theorem card_mul_log_le_colonizationTime {D : Digraph V} {v : V} (hv : IsStartingState D {v}) :
    (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) ≤ colonizationTime D v := by
  have : Nonempty V := ⟨v⟩
  have hlog : Real.log (Fintype.card V : ℝ) ≤ (harmonic (Fintype.card V - 1) : ℝ) := by
    simpa [Nat.sub_add_cancel Fintype.card_pos] using log_add_one_le_harmonic (Fintype.card V - 1)
  exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
    (card_mul_harmonic_le_colonizationTime hv)

end GeneralUpperBound

section FinDigraphBounds

private def finPrefix (N m : ℕ) : Set (Fin N) := {x : Fin N | x.val < m}
private lemma mem_finPrefix_iff {N m : ℕ} {x : Fin N} : x ∈ finPrefix N m ↔ x.val < m := .rfl
private lemma finPrefix_zero (N : ℕ) : finPrefix N 0 = ∅ := by ext x; simp [finPrefix]
private lemma finPrefix_self (N : ℕ) : finPrefix N N = Set.univ := by ext x; simp [finPrefix]
private lemma finPrefix_one {N : ℕ} (hN : 0 < N) : finPrefix N 1 = {⟨0, hN⟩} := by
  ext x; simp only [finPrefix, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]; omega
private lemma finPrefix_succ {N m : ℕ} (hm : m < N) :
    finPrefix N (m + 1) = insert ⟨m, hm⟩ (finPrefix N m) := by
  ext x; simp only [finPrefix, Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
private lemma ncard_finPrefix {N m : ℕ} (hm : m ≤ N) : (finPrefix N m).ncard = m := by
  induction m with
  | zero => simp [finPrefix_zero]
  | succ m ih =>
    rw [finPrefix_succ hm, Set.ncard_insert_of_notMem (by simp [finPrefix]) (Set.toFinite _),
      ih (by omega)]
private lemma ncard_compl_finPrefix {N m : ℕ} (hm : m ≤ N) : ((finPrefix N m)ᶜ).ncard = N - m := by
  have hsum : (finPrefix N m).ncard + ((finPrefix N m)ᶜ).ncard = N := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl (finPrefix N m)
  rw [ncard_finPrefix hm] at hsum; omega

/-- **Backward graph `B_n`** on `Fin n` (Definition 8, `arxiv.tex:L675-683`) with forward path
`(i, i + 1)` and all backward arcs `(j, i)` (`i < j`). -/
def backwardDigraph (n : ℕ) : Digraph (Fin n) where Adj x y := x ≠ y ∧ y.val ≤ x.val + 1

lemma backwardDigraph_def (n : ℕ) :
    backwardDigraph n = ⟨fun x y ↦ x ≠ y ∧ y.val ≤ x.val + 1⟩ := by unfold backwardDigraph; rfl

@[simp] theorem backwardDigraph_adj (n : ℕ) (x y : Fin n) :
    (backwardDigraph n).Adj x y ↔ x ≠ y ∧ y.val ≤ x.val + 1 := .rfl

/-- `backwardDigraph n` is loopless. -/
theorem isLoopless_backwardDigraph (n : ℕ) : (backwardDigraph n).IsLoopless := fun _ hx ↦ hx.1 rfl

/-- Vertex `0` is a starting vertex of `backwardDigraph n` for every `n ≥ 1`. -/
theorem isStartingState_backwardDigraph_zero {n : ℕ} (hn : 0 < n) :
    IsStartingState (backwardDigraph n) {⟨0, hn⟩} := by
  rw [isStartingState_singleton_iff]
  have hreach : ∀ m : ℕ, (hm : m < n) →
      Relation.ReflTransGen (backwardDigraph n).Adj ⟨0, hn⟩ ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro _; exact .refl
    | succ m ih => intro hm; exact (ih (by omega)).tail (by simp [Fin.ext_iff])
  exact fun u ↦ hreach u.val u.isLt

private lemma outDegree_backwardDigraph_pred {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (backwardDigraph n).outDegree ⟨k - 1, by omega⟩ = k := by
  let u₀ : Fin n := ⟨k - 1, by omega⟩
  have hu₀_val : u₀.val = k - 1 := rfl
  have hset : (backwardDigraph n).outNeighborSet u₀ = finPrefix n (k + 1) \ {u₀} := by
    ext y; simp only [Digraph.mem_outNeighborSet_iff, backwardDigraph_adj, Set.mem_sdiff,
      mem_finPrefix_iff, Set.mem_singleton_iff, Fin.ext_iff, hu₀_val]; omega
  have hu₀_mem : u₀ ∈ finPrefix n (k + 1) := by rw [mem_finPrefix_iff, hu₀_val]; omega
  have hcard : (finPrefix n (k + 1) \ {u₀}).ncard + 1 = (finPrefix n (k + 1)).ncard := by
    rw [← Set.ncard_insert_of_notMem (show u₀ ∉ finPrefix n (k + 1) \ {u₀} from fun h ↦ h.2 rfl)
      (Set.toFinite _), Set.insert_sdiff_self_of_mem hu₀_mem]
  have hpref := ncard_finPrefix (N := n) (m := k + 1) (by omega)
  rw [Digraph.outDegree_eq_ncard, hset]; omega

private lemma continuousExpandProb_backwardDigraph_prefix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (w : Fin n) :
    continuousExpandProb (backwardDigraph n) (finPrefix n k) w =
      if w = ⟨k, hkn⟩ then ((n : ℝ) * (k : ℝ))⁻¹ else 0 := by
  let u₀ : Fin n := ⟨k - 1, by omega⟩; let w₀ : Fin n := ⟨k, hkn⟩
  have hu₀_val : u₀.val = k - 1 := rfl; have hw₀_val : w₀.val = k := rfl
  split_ifs with hw₀
  · subst hw₀; have hw_not : w₀ ∉ finPrefix n k := by rw [mem_finPrefix_iff, hw₀_val]; omega
    rw [continuousExpandProb_eq_of_unique_inMutant (u₀ := u₀) hw_not,
      Fintype.card_fin, outDegree_backwardDigraph_pred hk1 hkn, mul_inv]
    intro u; simp only [mem_finPrefix_iff, backwardDigraph_adj, Fin.ext_iff, hu₀_val, hw₀_val]
    omega
  · refine continuousExpandProb_eq_zero_of_no_inMutant fun hw u hu ⟨_, hle⟩ ↦ hw₀ ?_
    rw [mem_finPrefix_iff] at hw hu; ext; rw [hw₀_val]; omega

/-- In stage `k` (`1 ≤ k < n`) on `backwardDigraph n`, vertex `k - 1` is the unique active vertex
of prefix `{0, ..., k - 1}` (Definition 6, `arxiv.tex:L601-604` and `arxiv.tex:L693`). -/
theorem isActiveVertex_backwardDigraph_prefix {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (u : Fin n) :
    IsActiveVertex (backwardDigraph n) {x : Fin n | x.val < k} u ↔ u = ⟨k - 1, by omega⟩ := by
  rw [isActiveVertex_iff]
  constructor
  · rintro ⟨hu, w, hw, _, hle⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hu hw
    ext
    dsimp
    omega
  · rintro rfl
    refine ⟨by simp; omega, ⟨k, hkn⟩, by simp, ?_⟩
    simp [Fin.ext_iff]
    omega

/-- **Exact colonization time of the backward graph** (`arxiv.tex:L304-306`, `arxiv.tex:L685`):
`T(B_n, 0) = n³ / 2 - n² / 2` for every `n ≥ 1`. -/
theorem colonizationTime_backwardDigraph {n : ℕ} (hn : 0 < n) :
    colonizationTime (backwardDigraph n) ⟨0, hn⟩ = (n : ℝ) ^ 3 / 2 - (n : ℝ) ^ 2 / 2 := by
  let I : Set (Set (Fin n)) := {X | ∃ k, 1 ≤ k ∧ k ≤ n ∧ X = finPrefix n k}
  let g : ℕ → ℝ := fun k ↦ (n : ℝ) * (k : ℝ)
  have heq : hittingTimeFrom (backwardDigraph n) {Set.univ} {⟨0, hn⟩} =
      stagePotential g ({⟨0, hn⟩} : Set (Fin n)) := by
    refine hittingTimeFrom_eq_of_step (I := I) rfl
      (isStartingState_backwardDigraph_zero hn) ⟨1, le_rfl, hn, (finPrefix_one hn).symm⟩
      (fun X hXI _ hXB w _ hpos ↦ ?_)
      (fun X _ _ hXB ↦ by rw [Set.mem_singleton_iff.mp hXB, stagePotential_univ])
      (fun X hXI _ hXB ↦ ?_)
    · rcases hXI with ⟨k, hk1, hkn, rfl⟩
      have hkl : k < n := lt_of_le_of_ne hkn fun h ↦
        hXB (Set.mem_singleton_iff.mpr (h ▸ finPrefix_self n))
      rw [continuousExpandProb_backwardDigraph_prefix hk1 hkl w] at hpos
      split_ifs at hpos with hw₀
      · subst hw₀; exact ⟨k + 1, by omega, by omega, (finPrefix_succ hkl).symm⟩
      · exact (lt_irrefl (0 : ℝ) hpos).elim
    · rcases hXI with ⟨k, hk1, hkn, rfl⟩
      have hne : finPrefix n k ≠ Set.univ := Set.mem_singleton_iff.not.mp hXB
      have hkl : k < n := lt_of_le_of_ne hkn fun h ↦ hne (h ▸ finPrefix_self n)
      have hgain : continuousGainProb (backwardDigraph n) (finPrefix n k) = ((n : ℝ) * (k : ℝ))⁻¹ :=
        by rw [continuousGainProb_def]; simp [continuousExpandProb_backwardDigraph_prefix hk1 hkl]
      have hnk_ne : (n : ℝ) * (k : ℝ) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr (by omega))
      rw [sum_continuousExpandProb_mul_stagePotential g hne, hgain, ncard_finPrefix hkn]
      dsimp only [g]; rw [mul_sub, inv_mul_cancel₀ hnk_ne]; ring
  rw [colonizationTime_def, colonizationTimeFrom_eq_hittingTimeFrom, heq]
  simp only [stagePotential, Set.ncard_singleton, Fintype.card_fin, g]
  rw [← Finset.mul_sum, sum_Ico_one_cast_eq]

/-- Worst-case colonization time of `backwardDigraph n` equals `n³ / 2 - n² / 2`
(`arxiv.tex:L304-306`). -/
theorem maxColonizationTime_backwardDigraph {n : ℕ} (hn : 0 < n) :
    maxColonizationTime (backwardDigraph n) = (n : ℝ) ^ 3 / 2 - (n : ℝ) ^ 2 / 2 :=
  le_antisymm
    (by simpa [Fintype.card_fin] using maxColonizationTime_le_cubic (isLoopless_backwardDigraph n)
          ⟨⟨0, hn⟩, isStartingState_backwardDigraph_zero hn⟩)
    (by rw [← colonizationTime_backwardDigraph hn, maxColonizationTime_def]
        exact le_csSup (Set.toFinite _).bddAbove
          ⟨⟨0, hn⟩, isStartingState_backwardDigraph_zero hn, rfl⟩)

/-- **Tightness of the general cubic upper bound** (`arxiv.tex:L304-306`): for every `n ≥ 1`, there
exist a loopless digraph `B_n` on `Fin n` and a starting vertex `v` achieving colonization time
`n³ / 2 - n² / 2`. -/
theorem exists_digraph_colonizationTime_eq_cubic {n : ℕ} (hn : 0 < n) :
    ∃ (D : Digraph (Fin n)) (v : Fin n), D.IsLoopless ∧ IsStartingState D {v} ∧
      colonizationTime D v = (n : ℝ) ^ 3 / 2 - (n : ℝ) ^ 2 / 2 :=
  ⟨backwardDigraph n, ⟨0, hn⟩, isLoopless_backwardDigraph n,
    isStartingState_backwardDigraph_zero hn, colonizationTime_backwardDigraph hn⟩

/-- **Half-path directed acyclic graph `HP_{2k}`** on `Fin (2 * k)`
(Definition 9, `arxiv.tex:L700-710`):
path `0 → 1 → ⋯ → k - 1` on the first half plus all arcs `(i, j)` with `i < k ≤ j`. -/
def halfPathDigraph (k : ℕ) : Digraph (Fin (2 * k)) where
  Adj x y := (x.val + 1 = y.val ∧ y.val < k) ∨ (x.val < k ∧ k ≤ y.val)

lemma halfPathDigraph_def (k : ℕ) :
    halfPathDigraph k = ⟨fun x y ↦ (x.val + 1 = y.val ∧ y.val < k) ∨ (x.val < k ∧ k ≤ y.val)⟩ := by
  unfold halfPathDigraph; rfl

@[simp] theorem halfPathDigraph_adj (k : ℕ) (x y : Fin (2 * k)) :
    (halfPathDigraph k).Adj x y ↔ (x.val + 1 = y.val ∧ y.val < k) ∨ (x.val < k ∧ k ≤ y.val) := .rfl

/-- `halfPathDigraph k` is a directed acyclic graph for every `k : ℕ`. -/
theorem isAcyclic_halfPathDigraph (k : ℕ) : (halfPathDigraph k).IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega)⟩

/-- Vertex `0` is a starting vertex of `halfPathDigraph k` whenever `0 < k`. -/
theorem isStartingState_halfPathDigraph_zero {k : ℕ} (hk : 0 < k) :
    IsStartingState (halfPathDigraph k) {⟨0, by omega⟩} := by
  rw [isStartingState_singleton_iff]
  have hfirst : ∀ m : ℕ, (hm : m < k) →
      Relation.ReflTransGen (halfPathDigraph k).Adj ⟨0, by omega⟩ ⟨m, by omega⟩ := by
    intro m; induction m with
    | zero => intro _; exact .refl
    | succ m ih => intro hm; exact (ih (by omega)).tail (Or.inl ⟨rfl, hm⟩)
  exact fun u ↦ if hu : u.val < k then hfirst u.val hu
    else Relation.ReflTransGen.single (Or.inr ⟨hk, not_lt.mp hu⟩)

private lemma outDegree_halfPathDigraph_of_succ_lt {k : ℕ} {u : Fin (2 * k)} (hu : u.val + 1 < k) :
    (halfPathDigraph k).outDegree u = k + 1 := by
  let v₁ : Fin (2 * k) := ⟨u.val + 1, by omega⟩
  have hset : (halfPathDigraph k).outNeighborSet u = insert v₁ ((finPrefix (2 * k) k)ᶜ) := by
    ext y; simp only [Digraph.mem_outNeighborSet_iff, halfPathDigraph_adj, Set.mem_insert_iff,
      Set.mem_compl_iff, mem_finPrefix_iff, Fin.ext_iff, v₁]; omega
  rw [Digraph.outDegree_eq_ncard, hset,
    Set.ncard_insert_of_notMem (by simp [mem_finPrefix_iff, v₁, hu]) (Set.toFinite _),
    ncard_compl_finPrefix (by omega)]; omega

private lemma outDegree_halfPathDigraph_le_of_lt {k : ℕ} {u : Fin (2 * k)} (hu : u.val < k) :
    (halfPathDigraph k).outDegree u ≤ k + 1 := by
  by_cases hu' : u.val + 1 < k
  · exact (outDegree_halfPathDigraph_of_succ_lt hu').le
  · have hset : (halfPathDigraph k).outNeighborSet u = (finPrefix (2 * k) k)ᶜ := by
      ext y; simp only [Digraph.mem_outNeighborSet_iff, halfPathDigraph_adj, Set.mem_compl_iff,
        mem_finPrefix_iff]; omega
    rw [Digraph.outDegree_eq_ncard, hset, ncard_compl_finPrefix (by omega)]; omega

private lemma halfPathDigraph_eq_of_adj_inter {k m : ℕ} {X : Set (Fin (2 * k))}
    {u w : Fin (2 * k)} (hXint : X ∩ finPrefix (2 * k) k = finPrefix (2 * k) m)
    (huX : u ∈ X) (hwX : w ∉ X) (hwk : w.val < k) (hadj : (halfPathDigraph k).Adj u w) :
    w.val = m ∧ u.val + 1 = m := by
  have hu_succ : u.val + 1 = w.val := by
    rcases (halfPathDigraph_adj k u w).mp hadj with ⟨h1, _⟩ | ⟨_, h2⟩; exacts [h1, by omega]
  have hu_mem : u ∈ X ∩ finPrefix (2 * k) k := ⟨huX, by rw [mem_finPrefix_iff]; omega⟩
  rw [hXint, mem_finPrefix_iff] at hu_mem
  have hw_ge : m ≤ w.val := by
    by_contra hlt; have hmem : w ∈ finPrefix (2 * k) m := Nat.lt_of_not_ge hlt
    rw [← hXint] at hmem; exact hwX hmem.1
  omega

private lemma insert_inter_finPrefix_of_lt {k : ℕ} {X : Set (Fin (2 * k))} {w : Fin (2 * k)}
    (hwk : w.val < k) : insert w X ∩ finPrefix (2 * k) k = insert w (X ∩ finPrefix (2 * k) k) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, mem_finPrefix_iff]
  exact ⟨fun ⟨hx, hxk⟩ ↦ hx.elim Or.inl (fun h ↦ Or.inr ⟨h, hxk⟩),
    fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hwk⟩) (fun ⟨hxX, hxk⟩ ↦ ⟨Or.inr hxX, hxk⟩)⟩

private lemma insert_inter_finPrefix_of_not_lt {k : ℕ} {X : Set (Fin (2 * k))} {w : Fin (2 * k)}
    (hwk : ¬ w.val < k) : insert w X ∩ finPrefix (2 * k) k = X ∩ finPrefix (2 * k) k := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, mem_finPrefix_iff]
  exact ⟨fun ⟨hx, hxk⟩ ↦ ⟨hx.resolve_left (fun h ↦ hwk (h ▸ hxk)), hxk⟩,
    fun ⟨hxX, hxk⟩ ↦ ⟨Or.inr hxX, hxk⟩⟩

private lemma hittingTimeFrom_firstHalf_halfPathDigraph {k : ℕ} (hk : 0 < k) :
    hittingTimeFrom (halfPathDigraph k) {X | finPrefix (2 * k) k ⊆ X} {⟨0, by omega⟩} =
      (2 * (k : ℝ)) ^ 3 / 4 - 2 * (k : ℝ) := by
  let B₁ : Set (Set (Fin (2 * k))) := {X | finPrefix (2 * k) k ⊆ X}
  let I₁ : Set (Set (Fin (2 * k))) :=
    {X | ∃ m, 1 ≤ m ∧ m ≤ k ∧ X ∩ finPrefix (2 * k) k = finPrefix (2 * k) m}
  let c : ℝ := (2 * (k : ℝ)) * ((k : ℝ) + 1)
  let Φ₁ : Set (Fin (2 * k)) → ℝ := fun X ↦ ((k : ℝ) - ((X ∩ finPrefix (2 * k) k).ncard : ℝ)) * c
  have hM₀I₁ : ({⟨0, by omega⟩} : Set (Fin (2 * k))) ∈ I₁ := ⟨1, le_rfl, hk, by
    ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, mem_finPrefix_iff, Fin.ext_iff]
    omega⟩
  have heq : hittingTimeFrom (halfPathDigraph k) B₁ {⟨0, by omega⟩} = Φ₁ {⟨0, by omega⟩} := by
    refine hittingTimeFrom_eq_of_step (B := B₁) (I := I₁) (Set.subset_univ _)
      (isStartingState_halfPathDigraph_zero hk) hM₀I₁ (fun X hXI _ _ w hw hpos ↦ ?_)
      (fun X _ _ hXB ↦ by simp [Φ₁, Set.inter_eq_self_of_subset_right hXB,
        ncard_finPrefix (N := 2 * k) (m := k) (by omega)])
      (fun X hXI _ hXB ↦ ?_)
    · rcases hXI with ⟨m, hm1, hmk, hXint⟩
      by_cases hwk : w.val < k
      · obtain ⟨u, huX, hadj⟩ := exists_adj_of_continuousExpandProb_pos hw hpos
        obtain ⟨hwm, _⟩ := halfPathDigraph_eq_of_adj_inter hXint huX hw hwk hadj
        have hw_eq : w = ⟨m, by omega⟩ := Fin.ext hwm
        refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [insert_inter_finPrefix_of_lt hwk, hXint, hw_eq, ← finPrefix_succ (by omega)]
      · exact ⟨m, hm1, hmk, (insert_inter_finPrefix_of_not_lt hwk).trans hXint⟩
    · rcases hXI with ⟨m, hm1, hmk, hXint⟩
      have hmlt : m < k := lt_of_le_of_ne hmk fun h ↦ hXB fun x hx ↦
        ((Set.ext_iff.mp hXint x).mpr (h ▸ hx)).1
      let w₀ : Fin (2 * k) := ⟨m, by omega⟩; let u₀ : Fin (2 * k) := ⟨m - 1, by omega⟩
      suffices ∑ w : Fin (2 * k),
          continuousExpandProb (halfPathDigraph k) X w * (Φ₁ X - Φ₁ (insert w X)) = 1 by
        have hsplit : ∑ w : Fin (2 * k), continuousExpandProb (halfPathDigraph k) X w *
              (Φ₁ X - Φ₁ (insert w X)) =
            continuousGainProb (halfPathDigraph k) X * Φ₁ X -
              ∑ w : Fin (2 * k), continuousExpandProb (halfPathDigraph k) X w * Φ₁ (insert w X) :=
          by simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← continuousGainProb_def]
        linarith
      rw [Finset.sum_eq_single w₀]
      · have hw₀_not : w₀ ∉ X := fun hw₀X ↦ Nat.lt_irrefl m
          ((Set.ext_iff.mp hXint w₀).mp ⟨hw₀X, hmlt⟩)
        have hins_int : insert w₀ X ∩ finPrefix (2 * k) k = finPrefix (2 * k) (m + 1) := by
          rw [insert_inter_finPrefix_of_lt hmlt, hXint, finPrefix_succ (by omega)]
        have hΦ_diff : Φ₁ X - Φ₁ (insert w₀ X) = c := by
          dsimp only [Φ₁]; rw [hXint, hins_int, ncard_finPrefix (by omega),
            ncard_finPrefix (by omega)]; push_cast; ring
        have hexp_w₀ : continuousExpandProb (halfPathDigraph k) X w₀ = c⁻¹ := by
          rw [continuousExpandProb_eq_of_unique_inMutant (u₀ := u₀) hw₀_not, Fintype.card_fin,
            outDegree_halfPathDigraph_of_succ_lt (by dsimp [u₀]; omega)]
          · simp only [c, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, mul_inv]
          · intro u
            refine ⟨fun ⟨huX, hadj⟩ ↦ ?_, fun h ↦ h ▸ ⟨((Set.ext_iff.mp hXint u₀).mpr
              (by simp only [mem_finPrefix_iff, u₀]; omega)).1,
                Or.inl ⟨by dsimp [u₀, w₀]; omega, hmlt⟩⟩⟩
            obtain ⟨_, hu_eq⟩ := halfPathDigraph_eq_of_adj_inter hXint huX hw₀_not hmlt hadj
            ext; dsimp only [u₀]; omega
        have hc_ne : c ≠ 0 := by
          dsimp only [c]; have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
        rw [hΦ_diff, hexp_w₀, inv_mul_cancel₀ hc_ne]
      · intro w _ hw_ne; by_cases hwk : w.val < k
        · simp [continuousExpandProb_eq_zero_of_no_inMutant fun hwX u huX hadj ↦ hw_ne
            (Fin.ext (halfPathDigraph_eq_of_adj_inter hXint huX hwX hwk hadj).1)]
        · simp [Φ₁, insert_inter_finPrefix_of_not_lt hwk]
      · simp
  have hinter0 : ({⟨0, by omega⟩} : Set (Fin (2 * k))) ∩ finPrefix (2 * k) k = {⟨0, by omega⟩} :=
    Set.inter_eq_self_of_subset_left
      (Set.singleton_subset_iff.mpr (by simp [mem_finPrefix_iff, hk]))
  rw [heq]; dsimp only [Φ₁, c]; rw [hinter0, Set.ncard_singleton]; push_cast; ring

/-- **Cubic lower bound for the half-path DAG**:
for every `k ≥ 1`, `(2k)³ / 4 - 2k ≤ T(HP_{2k}, 0)`. -/
theorem le_colonizationTime_halfPathDigraph {k : ℕ} (hk : 0 < k) :
    (2 * (k : ℝ)) ^ 3 / 4 - 2 * (k : ℝ) ≤ colonizationTime (halfPathDigraph k) ⟨0, by omega⟩ := by
  rw [← hittingTimeFrom_firstHalf_halfPathDigraph hk, colonizationTime_def,
    colonizationTimeFrom_eq_hittingTimeFrom]
  exact hittingTimeFrom_mono_target
    (fun X hX ↦ by rw [Set.mem_singleton_iff.mp hX]; exact Set.subset_univ _)
    (isStartingState_halfPathDigraph_zero hk) rfl

private lemma harmonic_mono_real {a b : ℕ} (hab : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  exact_mod_cast (by
    rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      fun _ _ _ ↦ by positivity : harmonic a ≤ harmonic b)

private lemma harmonic_nonneg_real (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  simpa using harmonic_mono_real (Nat.zero_le n)

private lemma hittingTimeFrom_secondHalf_halfPathDigraph_le {k : ℕ} (hk : 0 < k)
    {Z : Set (Fin (2 * k))} (hZ : finPrefix (2 * k) k ⊆ Z) :
    hittingTimeFrom (halfPathDigraph k) {Set.univ} Z ≤ 2 * ((k : ℝ) + 1) * (harmonic k : ℝ) := by
  have hZ_start : IsStartingState (halfPathDigraph k) Z :=
    (isStartingState_halfPathDigraph_zero hk).mono
      (Set.singleton_subset_iff.mpr (hZ (by simp [mem_finPrefix_iff, hk])))
  let Φ₂ : Set (Fin (2 * k)) → ℝ := fun Y ↦ 2 * ((k : ℝ) + 1) * (harmonic (Yᶜ).ncard : ℝ)
  have hle_Z : hittingTimeFrom (halfPathDigraph k) {Set.univ} Z ≤ Φ₂ Z := by
    refine hittingTimeFrom_le_of_step (I := Set.univ) rfl hZ_start trivial
      (fun _ _ _ _ _ _ _ ↦ trivial)
      (fun Y _ _ hYB ↦ by simp [Φ₂, Set.mem_singleton_iff.mp hYB]) (fun Y _ hsub hYB ↦ ?_)
    have hY_ne : Y ≠ Set.univ := Set.mem_singleton_iff.not.mp hYB
    have hY_first : finPrefix (2 * k) k ⊆ Y := hZ.trans hsub
    have hr_pos_nat : 0 < (Yᶜ).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (Set.nonempty_compl.mpr hY_ne)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos_nat.ne'
    have hgain_lb : ((Yᶜ).ncard : ℝ) / (2 * ((k : ℝ) + 1)) ≤
        continuousGainProb (halfPathDigraph k) Y := by
      rw [continuousGainProb_eq_sum_activeOutDegree, Fintype.card_fin]
      let F : Finset (Fin (2 * k)) := Finset.univ.filter (fun u : Fin (2 * k) ↦ u.val < k)
      have hF_card : F.card = k := by
        rw [← Set.ncard_coe_finset, show (F : Set (Fin (2 * k))) = finPrefix (2 * k) k by
          ext u; simp [F, finPrefix], ncard_finPrefix (by omega)]
      have hterm : ∀ u ∈ F, ((Yᶜ).ncard : ℝ) / ((k : ℝ) + 1) ≤
          Y.indicator (fun u ↦ (activeOutDegree (halfPathDigraph k) Y u : ℝ) /
            ((halfPathDigraph k).outDegree u : ℝ)) u := fun u huF ↦ by
        have huk : u.val < k := (Finset.mem_filter.mp huF).2
        rw [Set.indicator_of_mem (hY_first huk)]
        have hact_eq : activeOutNeighborSet (halfPathDigraph k) Y u = Yᶜ := by
          ext w; simp only [mem_activeOutNeighborSet_iff, halfPathDigraph_adj, Set.mem_compl_iff]
          exact ⟨fun h ↦ h.1, fun hwY ↦ ⟨hwY, Or.inr ⟨huk,
            by by_contra hwk; exact hwY (hY_first (Nat.lt_of_not_ge hwk))⟩⟩⟩
        have hd_pos : 0 < (halfPathDigraph k).outDegree u :=
          Digraph.outDegree_pos_iff.mpr ⟨⟨k, by omega⟩, Or.inr ⟨huk, le_rfl⟩⟩
        rw [activeOutDegree_def, hact_eq]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hd_pos)
          (by exact_mod_cast outDegree_halfPathDigraph_le_of_lt huk)
      have hsum_ge : (k : ℝ) * (((Yᶜ).ncard : ℝ) / ((k : ℝ) + 1)) ≤
          ∑ u : Fin (2 * k), Y.indicator (fun u ↦ (activeOutDegree (halfPathDigraph k) Y u : ℝ) /
            ((halfPathDigraph k).outDegree u : ℝ)) u :=
        (by simp [hF_card] : (k : ℝ) * _ = ∑ _ ∈ F, _).trans_le <|
          (Finset.sum_le_sum hterm).trans <|
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
              fun x _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x
      calc ((Yᶜ).ncard : ℝ) / (2 * ((k : ℝ) + 1))
          = ((2 * k : ℕ) : ℝ)⁻¹ * ((k : ℝ) * (((Yᶜ).ncard : ℝ) / ((k : ℝ) + 1))) := by
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'; push_cast; field_simp [hk_ne]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have hsum_ins : ∑ w : Fin (2 * k), continuousExpandProb (halfPathDigraph k) Y w *
          Φ₂ (insert w Y) =
        continuousGainProb (halfPathDigraph k) Y *
          (Φ₂ Y - 2 * ((k : ℝ) + 1) * ((Yᶜ).ncard : ℝ)⁻¹) := by
      rw [continuousGainProb_def, Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ Y
      · simp [continuousExpandProb_of_mem hw]
      · have hc : ((insert w Y)ᶜ).ncard = m := by have := ncard_compl_insert_add_one hw; omega
        have hh : (harmonic (Yᶜ).ncard : ℝ) = (harmonic m : ℝ) + ((Yᶜ).ncard : ℝ)⁻¹ := by
          rw [hm, harmonic_succ]; push_cast; rfl
        congr 1; dsimp only [Φ₂]; rw [hc, hh]; ring
    rw [hsum_ins]
    have hr_pos : (0 : ℝ) < (Yᶜ).ncard := by exact_mod_cast hr_pos_nat
    have hk1_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hgain_lb
      (show 0 ≤ 2 * ((k : ℝ) + 1) * ((Yᶜ).ncard : ℝ)⁻¹ by positivity)
    have hcancel : ((Yᶜ).ncard : ℝ) / (2 * ((k : ℝ) + 1)) *
        (2 * ((k : ℝ) + 1) * ((Yᶜ).ncard : ℝ)⁻¹) = 1 := by field_simp [hr_pos.ne', hk1_pos.ne']
    linarith
  have hcompl_le : (Zᶜ).ncard ≤ k :=
    (Set.ncard_le_ncard (Set.compl_subset_compl.mpr hZ) (Set.toFinite _)).trans_eq
      (by rw [ncard_compl_finPrefix (by omega)]; omega)
  exact hle_Z.trans (mul_le_mul_of_nonneg_left (harmonic_mono_real hcompl_le) (by positivity))

/-- **Explicit upper bound for the half-path DAG**:
for every `k ≥ 1`, `T(HP_{2k}, 0) ≤ (2k)³ / 4 - 2k + 2(k + 1) H_k`. -/
theorem colonizationTime_halfPathDigraph_le {k : ℕ} (hk : 0 < k) :
    colonizationTime (halfPathDigraph k) ⟨0, by omega⟩ ≤
      (2 * (k : ℝ)) ^ 3 / 4 - 2 * (k : ℝ) + 2 * ((k : ℝ) + 1) * (harmonic k : ℝ) := by
  rw [colonizationTime_def, colonizationTimeFrom_eq_hittingTimeFrom,
    ← hittingTimeFrom_firstHalf_halfPathDigraph hk]
  exact hittingTimeFrom_le_hittingTimeFrom_add
    (Set.subset_univ _) rfl (fun _ _ hX hXY ↦ hX.trans hXY)
    (isStartingState_halfPathDigraph_zero hk) (mul_nonneg (by positivity) (harmonic_nonneg_real k))
    (fun Z hZ _ ↦ hittingTimeFrom_secondHalf_halfPathDigraph_le hk hZ)

/-- On `halfPathDigraph k` (`0 < k`), vertex `0` is the unique singleton starting state, so
`T(HP_{2k}) = T(HP_{2k}, 0)`. -/
theorem maxColonizationTime_halfPathDigraph {k : ℕ} (hk : 0 < k) :
    maxColonizationTime (halfPathDigraph k) =
      colonizationTime (halfPathDigraph k) ⟨0, by omega⟩ := by
  have hv₀ := isStartingState_halfPathDigraph_zero hk
  have huniq : {v : Fin (2 * k) | IsStartingState (halfPathDigraph k) {v}} =
      {⟨0, by omega⟩} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ hv₀⟩
    have hsrc : (halfPathDigraph k).IsSource ⟨0, by omega⟩ := fun x hx ↦ by
      rcases (halfPathDigraph_adj k x _).mp hx with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · simp at h2
        omega
    exact hsrc.eq_of_reflTransGen ((isStartingState_singleton_iff.mp hv) ⟨0, by omega⟩)
  rw [maxColonizationTime_def, huniq, Set.image_singleton, csSup_singleton]

/-- **Asymptotic colonization time of the half-path DAG** (`arxiv.tex:L712-714`):
`T(HP_{2(k + 1)}, 0) - (2(k + 1))³ / 4 = o((2(k + 1))²)` as `k → ∞`. -/
theorem colonizationTime_halfPathDigraph_sub_isLittleO :
    (fun k : ℕ ↦ colonizationTime (halfPathDigraph (k + 1)) ⟨0, by omega⟩ -
      ((2 * (k + 1) : ℕ) : ℝ) ^ 3 / 4) =o[atTop] (fun k : ℕ ↦ ((2 * (k + 1) : ℕ) : ℝ) ^ 2) := by
  have hlog_o : (fun k : ℕ ↦ Real.log ((k + 1 : ℕ) : ℝ)) =o[atTop]
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) :=
    ((isLittleO_log_rpow_atTop (r := 1) one_pos).comp_tendsto
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr' EventuallyEq.rfl
      (Eventually.of_forall fun k ↦ Real.rpow_one ((k + 1 : ℕ) : ℝ))
  rw [isLittleO_iff]; intro c hc
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlog_o.def (half_pos hc))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (3 / c)
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  let m : ℝ := ((k + 1 : ℕ) : ℝ)
  have hm_ge_one : 1 ≤ m := by dsimp [m]; exact_mod_cast (Nat.succ_pos k : 1 ≤ k + 1)
  have hlow := le_colonizationTime_halfPathDigraph (Nat.succ_pos k)
  have hhigh := colonizationTime_halfPathDigraph_le (Nat.succ_pos k)
  have hharm : (harmonic (k + 1) : ℝ) ≤ 1 + Real.log m := harmonic_le_one_add_log (k + 1)
  have hharm_nn : 0 ≤ (harmonic (k + 1) : ℝ) := harmonic_nonneg_real (k + 1)
  have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm_ge_one
  have hcast3 : ((2 * (k + 1) : ℕ) : ℝ) ^ 3 = (2 * m) ^ 3 := by dsimp only [m]; push_cast; ring
  have hcast2 : ((2 * (k + 1) : ℕ) : ℝ) ^ 2 = 4 * m ^ 2 := by dsimp only [m]; push_cast; ring
  have habs : |colonizationTime (halfPathDigraph (k + 1)) ⟨0, by omega⟩ -
        ((2 * (k + 1) : ℕ) : ℝ) ^ 3 / 4| ≤ 6 * m + 4 * m * Real.log m := by
    rw [hcast3, abs_le]
    have h2m1 : 2 * (m + 1) * (harmonic (k + 1) : ℝ) ≤ 4 * m * (1 + Real.log m) :=
      (mul_le_mul_of_nonneg_right (by linarith) hharm_nn).trans
        (mul_le_mul_of_nonneg_left hharm (by linarith))
    constructor <;> dsimp only [m] at h2m1 hlog_nn hm_ge_one ⊢ <;> linarith
  have hlog_bound : Real.log m ≤ c / 2 * m := by
    have h1 : ‖Real.log m‖ ≤ c / 2 * ‖m‖ := hN₁ k (le_of_max_le_left hk)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
      abs_of_nonneg (by linarith)] at h1
  have hm_ge_div : 3 / c ≤ m := hN₂.trans <|
    (show (N₂ : ℝ) ≤ (k : ℝ) by exact_mod_cast le_of_max_le_right hk).trans
      (by dsimp [m]; push_cast; linarith)
  have h3_le : 3 ≤ m * c := (div_le_iff₀ hc).mp hm_ge_div
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hcast2, abs_of_nonneg (by nlinarith : 0 ≤ 4 * m ^ 2)]
  nlinarith

/-- **Cubic-colonization theorem for directed acyclic graphs** (`arxiv.tex:L712-714`): for
`n = 2(k + 1)`, the half-path DAGs achieve `T(D_k, v_k) = n³ / 4 + o(n²)`. -/
theorem exists_acyclic_digraph_colonizationTime_asymptotic :
    ∃ (D : ∀ k : ℕ, Digraph (Fin (2 * (k + 1)))) (v : ∀ k : ℕ, Fin (2 * (k + 1))),
      (∀ k : ℕ, (D k).IsAcyclic) ∧ (∀ k : ℕ, IsStartingState (D k) {v k}) ∧
      (fun k : ℕ ↦ colonizationTime (D k) (v k) - ((2 * (k + 1) : ℕ) : ℝ) ^ 3 / 4) =o[atTop]
        (fun k : ℕ ↦ ((2 * (k + 1) : ℕ) : ℝ) ^ 2) :=
  ⟨fun k ↦ halfPathDigraph (k + 1), fun _ ↦ ⟨0, by omega⟩,
    fun k ↦ isAcyclic_halfPathDigraph (k + 1),
    fun _ ↦ isStartingState_halfPathDigraph_zero (Nat.succ_pos _),
    colonizationTime_halfPathDigraph_sub_isLittleO⟩

/-- **Asymptotic `Ω(n log n)` lower bound** (`arxiv.tex:L734-737`):
for any sequence of finite digraphs `D k` on `W k` and starting vertices `v k`,
`|W k| · log |W k| = O(T(D k, v k))`. -/
theorem isBigO_card_mul_log_colonizationTime {W : ℕ → Type*} [∀ k, Fintype (W k)]
    (D : ∀ k : ℕ, Digraph (W k)) (v : ∀ k : ℕ, W k) (hv : ∀ k : ℕ, IsStartingState (D k) {v k}) :
    (fun k : ℕ ↦ (Fintype.card (W k) : ℝ) * Real.log (Fintype.card (W k) : ℝ)) =O[atTop]
      (fun k : ℕ ↦ colonizationTime (D k) (v k)) := by
  refine IsBigO.of_bound' (Eventually.of_forall fun k ↦ ?_)
  have : Nonempty (W k) := ⟨v k⟩
  have h1 : (1 : ℝ) ≤ Fintype.card (W k) := by exact_mod_cast Fintype.card_pos
  have hlhs_nn : 0 ≤ (Fintype.card (W k) : ℝ) * Real.log (Fintype.card (W k) : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg h1)
  have hle := card_mul_log_le_colonizationTime (hv k)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs_nn, abs_of_nonneg (hlhs_nn.trans hle)]
  exact hle

/-- Exact polynomial gap `T(B_n, 0) - n³ / 2 = -n² / 2` for `n ≥ 1`, and disproof that the
difference is `o(n²)`, witnessing the imprecise asymptotic remainder in `arxiv.tex:L695` for the
proof of `arxiv.tex:L304-306`. -/
theorem errata_backwardDigraph_sub_cubic_not_isLittleO :
    (∀ (n : ℕ) (hn : 0 < n),
      colonizationTime (backwardDigraph n) ⟨0, hn⟩ - (n : ℝ) ^ 3 / 2 = -(n : ℝ) ^ 2 / 2) ∧
    ¬ ((fun n : ℕ ↦ colonizationTime (backwardDigraph (n + 1)) ⟨0, Nat.succ_pos n⟩ -
        ((n + 1 : ℕ) : ℝ) ^ 3 / 2) =o[atTop] (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  refine ⟨fun n hn ↦ by rw [colonizationTime_backwardDigraph hn]; ring, fun ho ↦ ?_⟩
  rw [isLittleO_iff] at ho
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ho (show (0 : ℝ) < 1 / 4 by norm_num))
  have hbound := hN N le_rfl
  have heq : colonizationTime (backwardDigraph (N + 1)) ⟨0, Nat.succ_pos N⟩ -
      ((N + 1 : ℕ) : ℝ) ^ 3 / 2 = -(((N + 1 : ℕ) : ℝ) ^ 2) / 2 := by
    rw [colonizationTime_backwardDigraph (Nat.succ_pos N)]
    ring
  rw [heq, norm_div, norm_neg, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity)] at hbound
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
  linarith

end FinDigraphBounds

end Papers.arxiv_2410_09476
