module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Alvarez, Antoni López-Martínez,
   Alfred Peris, "Recurrence in collective dynamics: From the hyperspace to fuzzy dynamical
   systems", arXiv:2406.15826, https://arxiv.org/abs/2406.15826, DOI:
   https://doi.org/10.1016/j.fss.2025.109296. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15826.HyperspaceRecurrence
public import PaperLib.Topology.Hyperspace.Fuzzy.SkorokhodMetric

/-!
# Section 4: Recurrence in the Hyperspace of Normal Fuzzy Sets

This module formalizes the Section 2.2 hyperspace and Zadeh-extension bridges and Section 4 of
Alvarez, López-Martínez, and Peris (`arXiv:2406.15826`,
`main.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), establishing the four-way characterization of topological
$(\ell, \mathcal{A})$-recurrence across finite products $f_{(N)}$, the compact hyperspace
hyperextension $\overline{f}$, and Zadeh's extension $\widehat{f}$ in both the supremum metric
$d_\infty$ and the Skorokhod metric $d_0$.

## Main declarations

- `Papers.arxiv_2406_15826.hausdorffDist_sup_le_max`,
  `Papers.arxiv_2406_15826.hausdorffDist_finset_sup'_le`: sub-maxativity of Hausdorff distance
  on `TopologicalSpace.NonemptyCompacts X` under binary and finite suprema.
- `Papers.arxiv_2406_15826.zadehMap_levelCut_eq`,
  `Papers.arxiv_2406_15826.zadehMap_levelCompact_eq`,
  `Papers.arxiv_2406_15826.zadehMap_iterate_eq`,
  `Papers.arxiv_2406_15826.zadehMap_ofCompact_eq`,
  `Papers.arxiv_2406_15826.skorokhodDist_le_supDist_and_ofCompact`,
  `Papers.arxiv_2406_15826.proposition_Zadeh`: algebraic and metric properties of Zadeh's
  extension $\widehat{f}$ on `FuzzySet.NormalFuzzySet X`.
- `Papers.arxiv_2406_15826.lemma_eps_pisos`: finite $\varepsilon$-approximation partition of
  `unitInterval` for the level cuts of a normal fuzzy set.
- `Papers.arxiv_2406_15826.theorem_F_rec`: four-way equivalence of topological
  $(\ell, \mathcal{A})$-recurrence for all finite products $f_{(N)}$ ($N > 0$), $\overline{f}$ on
  `TopologicalSpace.NonemptyCompacts X`, $\widehat{f}$ on `FuzzySet.FuzzySupSpace X`, and
  $\widehat{f}$ on `FuzzySet.FuzzySkorokhodSpace X`.
- `Papers.arxiv_2406_15826.corollary_F_rec_topological`,
  `Papers.arxiv_2406_15826.corollary_F_rec_multiple`,
  `Papers.arxiv_2406_15826.corollary_F_rec_furstenberg`: specializations of `theorem_F_rec` to
  topological recurrence, multiple recurrence, and topological $\mathcal{A}$-recurrence.
- `Papers.arxiv_2406_15826.exists_nontrivial_isMultiplyRecurrent_fuzzyZadeh`,
  `Papers.arxiv_2406_15826.not_isTopologicallyRecurrent_fuzzySkorokhod_add_one_real`: concrete
  nontrivial positive and negative fuzzy recurrence witnesses on `unitInterval` and `ℝ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.15826`, Section 2.2 and
Section 4 `\label{Sec_4:F(X)}`):
- `\label{Pro:Hausdorff}`: `Papers.arxiv_2406_15826.hausdorffDist_sup_le_max`,
  `Papers.arxiv_2406_15826.hausdorffDist_finset_sup'_le`.
- `\label{Pro:Zadeh}`: `Papers.arxiv_2406_15826.proposition_Zadeh` (with individual lemmas
  `Papers.arxiv_2406_15826.zadehMap_levelCut_eq`,
  `Papers.arxiv_2406_15826.zadehMap_levelCompact_eq`,
  `Papers.arxiv_2406_15826.zadehMap_iterate_eq`,
  `Papers.arxiv_2406_15826.zadehMap_ofCompact_eq`,
  `Papers.arxiv_2406_15826.skorokhodDist_le_supDist_and_ofCompact`).
- `\label{Lem:eps.pisos}`: `Papers.arxiv_2406_15826.lemma_eps_pisos`.
- `\label{The:F.rec}`: `Papers.arxiv_2406_15826.theorem_F_rec`.
- `\label{Cor:F.rec}`: `Papers.arxiv_2406_15826.corollary_F_rec_topological`,
  `Papers.arxiv_2406_15826.corollary_F_rec_multiple`,
  `Papers.arxiv_2406_15826.corollary_F_rec_furstenberg`.

## Formalization Notes

- In `\label{The:F.rec}`, the source restricts to positive integers $\ell \in \mathbb{N}_{\ge 1}$;
  `theorem_F_rec` holds for all `ℓ : ℕ` without requiring `0 < ℓ`.
- In `\label{Lem:eps.pisos}` and `\eqref{eq:eps.pisos}`, the index range is written
  $1 \le i \le N - 1$ in the first clause while the second sentence immediately invokes the
  $i = 0$ case $\alpha \in (0, \alpha_1]$; `lemma_eps_pisos` indexes over `i : Fin N`, covering
  all $0 \le i \le N - 1$ uniformly.
-/

public section

namespace Papers.arxiv_2406_15826

open Set Function TopologicalSpace

section HyperspaceAndZadehBridges

private lemma exists_mem_sup_dist_le {X : Type*} [MetricSpace X]
    (A B C D : NonemptyCompacts X) {r : ℝ} (hAC : dist A C < r) (hBD : dist B D < r) :
    ∀ x ∈ ((A ⊔ B : NonemptyCompacts X) : Set X),
      ∃ y ∈ ((C ⊔ D : NonemptyCompacts X) : Set X), dist x y ≤ r := by
  rw [NonemptyCompacts.coe_sup, NonemptyCompacts.coe_sup]
  rintro x (hxA | hxB)
  · rw [NonemptyCompacts.dist_eq] at hAC
    obtain ⟨y, hyC, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hxA hAC (edist_ne_top A C)
    exact ⟨y, Or.inl hyC, hxy.le⟩
  · rw [NonemptyCompacts.dist_eq] at hBD
    obtain ⟨y, hyD, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt hxB hBD (edist_ne_top B D)
    exact ⟨y, Or.inr hyD, hxy.le⟩

/-- Sub-maxativity of the Hausdorff metric on `NonemptyCompacts X` under binary union:
$d_H(A \cup B, C \cup D) \le \max\{d_H(A, C), d_H(B, D)\}$. -/
theorem hausdorffDist_sup_le_max {X : Type*} [MetricSpace X]
    (A B C D : NonemptyCompacts X) :
    dist (A ⊔ B) (C ⊔ D) ≤ max (dist A C) (dist B D) := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hr_pos : 0 < max (dist A C) (dist B D) + η :=
    add_pos_of_nonneg_of_pos (le_trans dist_nonneg (le_max_left _ _)) hη
  have hAC : dist A C < max (dist A C) (dist B D) + η :=
    lt_add_of_le_of_pos (le_max_left _ _) hη
  have hBD : dist B D < max (dist A C) (dist B D) + η :=
    lt_add_of_le_of_pos (le_max_right _ _) hη
  rw [NonemptyCompacts.dist_eq]
  exact Metric.hausdorffDist_le_of_mem_dist hr_pos.le
    (exists_mem_sup_dist_le A B C D hAC hBD)
    (exists_mem_sup_dist_le C D A B ((dist_comm C A).trans_lt hAC) ((dist_comm D B).trans_lt hBD))

/-- Finite `Finset.sup'` generalization of Hausdorff sub-maxativity: for any nonempty finite index
set `s`, `dist (s.sup' hs A) (s.sup' hs B) ≤ s.sup' hs fun i ↦ dist (A i) (B i)`. -/
theorem hausdorffDist_finset_sup'_le {X ι : Type*} [MetricSpace X] {s : Finset ι}
    (hs : s.Nonempty) (A B : ι → NonemptyCompacts X) :
    dist (s.sup' hs A) (s.sup' hs B) ≤ s.sup' hs fun i ↦ dist (A i) (B i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    simp only [Finset.sup'_cons ht]
    exact (hausdorffDist_sup_le_max (A a) (t.sup' ht A) (B a) (t.sup' ht B)).trans
      (max_le_max le_rfl ih)

/-- Zadeh's extension commutes with $\alpha$-level cuts in `Set X`:
$[\widehat{f}(u)]_\alpha = f(u_\alpha)$ for all $\alpha \in [0, 1]$. -/
theorem zadehMap_levelCut_eq {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f)
    (u : FuzzySet.NormalFuzzySet X) (α : unitInterval) :
    (u.zadehMap f hf).levelCut α = f '' (u.levelCut α) :=
  FuzzySet.NormalFuzzySet.levelCut_zadehMap u α

/-- Zadeh's extension commutes with compact $\alpha$-level cuts in `NonemptyCompacts X`:
$[\widehat{f}(u)]_\alpha = \overline{f}(u_\alpha)$ for all $\alpha \in [0, 1]$. -/
theorem zadehMap_levelCompact_eq {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f)
    (u : FuzzySet.NormalFuzzySet X) (α : unitInterval) :
    (u.zadehMap f hf).levelCompact α = hyperExt f hf (u.levelCompact α) :=
  FuzzySet.NormalFuzzySet.levelCompact_zadehMap u α

/-- Iterates of Zadeh's extension satisfy $(\widehat{f})^{[n]} = \widehat{f^{[n]}}$. -/
theorem zadehMap_iterate_eq {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f)
    (n : ℕ) :
    (FuzzySet.NormalFuzzySet.zadehMap f hf)^[n] =
      FuzzySet.NormalFuzzySet.zadehMap (f^[n]) (hf.iterate n) :=
  funext (FuzzySet.NormalFuzzySet.zadehMap_iterate f hf n)

/-- On characteristic normal fuzzy sets, Zadeh's extension satisfies
$\widehat{f}(\chi_K) = \chi_{\overline{f}(K)}$. -/
theorem zadehMap_ofCompact_eq {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f)
    (K : NonemptyCompacts X) :
    (FuzzySet.NormalFuzzySet.ofCompact K).zadehMap f hf =
      FuzzySet.NormalFuzzySet.ofCompact (hyperExt f hf K) :=
  FuzzySet.NormalFuzzySet.zadehMap_ofCompact K

/-- The Skorokhod metric is bounded above by the supremum metric, and agrees with the supremum
metric against any characteristic normal fuzzy set $\chi_K$. -/
theorem skorokhodDist_le_supDist_and_ofCompact {X : Type*} [MetricSpace X]
    (u v : FuzzySet.NormalFuzzySet X) (K : NonemptyCompacts X) :
    FuzzySet.skorokhodDist u v ≤ FuzzySet.supDist u v ∧
      FuzzySet.skorokhodDist u (FuzzySet.NormalFuzzySet.ofCompact K) =
        FuzzySet.supDist u (FuzzySet.NormalFuzzySet.ofCompact K) :=
  ⟨FuzzySet.skorokhodDist_le_supDist u v, FuzzySet.skorokhodDist_ofCompact_right u K⟩

/-- Combined level-cut, iteration, characteristic-set, and metric comparison properties of Zadeh's
extension $\widehat{f}$ on `FuzzySet.NormalFuzzySet X`. -/
theorem proposition_Zadeh {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f)
    (u v : FuzzySet.NormalFuzzySet X) (α : unitInterval) (n : ℕ)
    (K : NonemptyCompacts X) :
    (u.zadehMap f hf).levelCut α = f '' (u.levelCut α) ∧
      (FuzzySet.NormalFuzzySet.zadehMap f hf)^[n] =
        FuzzySet.NormalFuzzySet.zadehMap (f^[n]) (hf.iterate n) ∧
      (FuzzySet.NormalFuzzySet.ofCompact K).zadehMap f hf =
        FuzzySet.NormalFuzzySet.ofCompact (hyperExt f hf K) ∧
      FuzzySet.skorokhodDist u v ≤ FuzzySet.supDist u v ∧
      FuzzySet.skorokhodDist u (FuzzySet.NormalFuzzySet.ofCompact K) =
        FuzzySet.supDist u (FuzzySet.NormalFuzzySet.ofCompact K) :=
  ⟨zadehMap_levelCut_eq hf u α,
    zadehMap_iterate_eq hf n,
    zadehMap_ofCompact_eq hf K,
    FuzzySet.skorokhodDist_le_supDist u v,
    FuzzySet.skorokhodDist_ofCompact_right u K⟩

/-- Finite $\varepsilon$-approximation partition for the compact level cuts of a normal fuzzy set
on a metric space: for any $u$ and $\varepsilon > 0$, there exist $N > 0$ and strictly increasing
levels $0 = \alpha_0 < \alpha_1 < \dots < \alpha_N = 1$ with
$d_H(u_\beta, u_{\alpha_{i+1}}) < \varepsilon$ on $(\alpha_i, \alpha_{i+1}]$ and
$d_H(u_0, u_{\alpha_1}) \le \varepsilon$. -/
theorem lemma_eps_pisos {X : Type*} [MetricSpace X] (u : FuzzySet.NormalFuzzySet X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hN : 0 < N) (α : Fin (N + 1) → unitInterval),
      α 0 = 0 ∧ α ⟨N, Nat.lt_succ_self N⟩ = 1 ∧ StrictMono α ∧
      (∀ i : Fin N, ∀ β ∈ Set.Ioc (α i.castSucc) (α i.succ),
        dist (u.levelCompact β) (u.levelCompact (α i.succ)) < ε) ∧
      dist (u.levelCompact 0) (u.levelCompact (α ⟨1, Nat.succ_lt_succ hN⟩)) ≤ ε :=
  u.exists_levelPartition_dist_lt hε

end HyperspaceAndZadehBridges

section FuzzyRecurrenceTheorem

private lemma nonemptyCompacts_map_finset_sup' {X ι : Type*} [TopologicalSpace X]
    {g : X → X} (hg : Continuous g) {s : Finset ι} (hs : s.Nonempty)
    (K : ι → NonemptyCompacts X) :
    NonemptyCompacts.map g hg (s.sup' hs K) =
      s.sup' hs fun l ↦ NonemptyCompacts.map g hg (K l) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, ← ih]
    ext x
    simp [NonemptyCompacts.coe_sup, Set.image_union]

private lemma levelCompact_sup'_tail {X : Type*} [TopologicalSpace X]
    (u : FuzzySet.NormalFuzzySet X) {N : ℕ} {γ : Fin N → unitInterval} (hγ : Monotone γ)
    (i : Fin N) :
    let s : Finset (Fin N) := Finset.univ.filter fun l ↦ i ≤ l
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
    s.sup' hs (fun l ↦ u.levelCompact (γ l)) = u.levelCompact (γ i) := by
  intro s hs
  refine le_antisymm
    (Finset.sup'_le hs _ fun l hl ↦
      u.levelCompact_antitone (hγ (Finset.mem_filter.mp hl).2))
    (Finset.le_sup' (fun l ↦ u.levelCompact (γ l))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))

private lemma exists_level_step_approx {X : Type*} [MetricSpace X]
    (u : FuzzySet.NormalFuzzySet X) {N : ℕ} (hN : 0 < N)
    {α : Fin (N + 1) → unitInterval} (hα0 : α 0 = 0)
    (hαN : α ⟨N, Nat.lt_succ_self N⟩ = 1) (hα_mono : StrictMono α)
    {δ : ℝ}
    (hα_Ioc : ∀ i : Fin N, ∀ β ∈ Set.Ioc (α i.castSucc) (α i.succ),
      dist (u.levelCompact β) (u.levelCompact (α i.succ)) < δ)
    (hα_zero : dist (u.levelCompact 0) (u.levelCompact (α ⟨1, Nat.succ_lt_succ hN⟩)) ≤ δ)
    (hγ_pos : ∀ i : Fin N, 0 < α i.succ) (hγ_top : ∃ i : Fin N, α i.succ = 1)
    (K : Fin N → NonemptyCompacts X) (β : unitInterval) :
    ∃ i : Fin N,
      (FuzzySet.NormalFuzzySet.maxWeighted hN (fun l ↦ α l.succ) hγ_pos hγ_top K).levelCompact β =
        (FuzzySet.NormalFuzzySet.maxWeighted hN (fun l ↦ α l.succ) hγ_pos hγ_top K).levelCompact
          (α i.succ) ∧
      dist (u.levelCompact β) (u.levelCompact (α i.succ)) ≤ δ := by
  by_cases hβ : β = 0
  · subst hβ
    let i₀ : Fin N := ⟨0, hN⟩
    have hi₀_succ : i₀.succ = ⟨1, Nat.succ_lt_succ hN⟩ := rfl
    refine ⟨i₀, ?_, hi₀_succ ▸ hα_zero⟩
    apply NonemptyCompacts.ext
    rw [FuzzySet.NormalFuzzySet.coe_levelCompact, FuzzySet.NormalFuzzySet.coe_levelCompact,
      FuzzySet.NormalFuzzySet.levelCut_maxWeighted, FuzzySet.NormalFuzzySet.levelCut_maxWeighted]
    have hset : {l : Fin N | (0 : unitInterval) ≤ α l.succ} =
        {l : Fin N | α i₀.succ ≤ α l.succ} := by
      ext l
      simp only [Set.mem_ofPred_eq, unitInterval.nonneg', true_iff]
      exact hα_mono.monotone (Fin.succ_le_succ_iff.mpr (Fin.le_def.mpr (Nat.zero_le l.val)))
    rw [hset]
  · have hβ_pos : 0 < β := unitInterval.pos_iff_ne_zero.mpr hβ
    let T : Finset (Fin (N + 1)) := Finset.univ.filter fun k ↦ β ≤ α k
    have hT_ne : T.Nonempty := ⟨⟨N, Nat.lt_succ_self N⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαN ▸ unitInterval.le_one'⟩⟩
    let k₀ : Fin (N + 1) := T.min' hT_ne
    have hk₀_mem : k₀ ∈ T := Finset.min'_mem T hT_ne
    have hβ_le_k₀ : β ≤ α k₀ := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_ne_zero : k₀ ≠ 0 := by
      intro hk0
      rw [hk0, hα0] at hβ_le_k₀
      exact not_lt_of_ge hβ_le_k₀ hβ_pos
    let i : Fin N := k₀.pred hk₀_ne_zero
    have hi_succ : i.succ = k₀ := Fin.succ_pred k₀ hk₀_ne_zero
    have hcast_lt : α i.castSucc < β := by
      by_contra h_not_lt
      have h_in_T : i.castSucc ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h_not_lt⟩
      have hmin_le : k₀ ≤ i.castSucc := Finset.min'_le T i.castSucc h_in_T
      rw [← hi_succ] at hmin_le
      exact not_lt_of_ge hmin_le i.castSucc_lt_succ
    have hβ_Ioc : β ∈ Set.Ioc (α i.castSucc) (α i.succ) := ⟨hcast_lt, hi_succ ▸ hβ_le_k₀⟩
    refine ⟨i, ?_, (hα_Ioc i β hβ_Ioc).le⟩
    apply NonemptyCompacts.ext
    rw [FuzzySet.NormalFuzzySet.coe_levelCompact, FuzzySet.NormalFuzzySet.coe_levelCompact,
      FuzzySet.NormalFuzzySet.levelCut_maxWeighted, FuzzySet.NormalFuzzySet.levelCut_maxWeighted]
    have hset : {l : Fin N | β ≤ α l.succ} = {l : Fin N | α i.succ ≤ α l.succ} := by
      ext l
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hβl ↦ ?_, fun hil ↦ hβ_Ioc.2.trans hil⟩
      by_contra h_lt
      have hli : l < i := by
        by_contra h_ge
        exact h_lt (hα_mono.monotone (Fin.succ_le_succ_iff.mpr (not_lt.mp h_ge)))
      have hle_cast : α l.succ ≤ α i.castSucc :=
        hα_mono.monotone (Fin.succ_le_castSucc_iff.mpr hli)
      exact not_lt_of_ge (hβl.trans hle_cast) hcast_lt
    rw [hset]

private lemma isTopologicallyLARecurrent_fuzzySup_of_hyperExt {X : Type*} [MetricSpace X]
    {f : X → X} (hf : Continuous f) (ℓ : ℕ) {𝒜 : Set (Set ℕ)}
    (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜)
    (hhyper : Dynamics.IsTopologicallyLARecurrent (hyperExt f hf) ℓ 𝒜) :
    Dynamics.IsTopologicallyLARecurrent (FuzzySet.FuzzySupSpace.zadehMap f hf) ℓ 𝒜 := by
  intro W hWo ⟨u₀, hu₀W⟩
  obtain ⟨ε, hε, hballW⟩ := Metric.isOpen_iff.mp hWo u₀ hu₀W
  refine h𝒜.mono (Dynamics.returnTimesL_mono hballW) ?_
  let u : FuzzySet.NormalFuzzySet X := u₀.toNormal
  obtain ⟨N, hN, α, hα0, hαN, hα_mono, hα_Ioc, hα_zero⟩ :=
    lemma_eps_pisos u (half_pos hε)
  let γ : Fin N → unitInterval := fun i ↦ α i.succ
  have hγ_pos : ∀ i : Fin N, 0 < γ i := fun i ↦ hα0 ▸ hα_mono (Fin.succ_pos i)
  have hγ_top : ∃ i : Fin N, γ i = 1 := by
    refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ?_⟩
    have h_eq : (⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ : Fin N).succ =
        ⟨N, Nat.lt_succ_self N⟩ := Fin.ext (Nat.sub_add_cancel hN)
    simpa only [γ, h_eq] using hαN
  have hγ_mono : Monotone γ := fun _ _ hij ↦ hα_mono.monotone (Fin.succ_le_succ_iff.mpr hij)
  have hK_32 := ((theorem_K_rec hf ℓ h𝒜).out 3 2).mp
  have hK_prod :
      Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap (hyperExt f hf) N) ℓ 𝒜 :=
    hK_32 hhyper N hN
  let U_prod : Set (Fin N → NonemptyCompacts X) :=
    Set.univ.pi fun i : Fin N ↦ Metric.ball (u.levelCompact (γ i)) (ε / 2)
  have hUo : IsOpen U_prod := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hUne : U_prod.Nonempty :=
    ⟨fun i ↦ u.levelCompact (γ i),
      Set.mem_univ_pi.mpr fun _ ↦ Metric.mem_ball_self (half_pos hε)⟩
  have hB𝒜 : Dynamics.returnTimesL (Dynamics.prodMap (hyperExt f hf) N) ℓ U_prod ∈ 𝒜 :=
    hK_prod U_prod hUo hUne
  refine h𝒜.mono (fun n hnB ↦ ?_) hB𝒜
  obtain ⟨K, hK⟩ := Dynamics.mem_returnTimesL_iff.mp hnB
  have hK_dist : ∀ j ≤ ℓ, ∀ i : Fin N,
      dist ((hyperExt f hf)^[j * n] (K i)) (u.levelCompact (γ i)) < ε / 2 := by
    intro j hj i
    have hj_mem : (Dynamics.prodMap (hyperExt f hf) N)^[j * n] K ∈ U_prod :=
      Set.mem_iInter₂.mp hK j hj
    rw [Dynamics.prodMap_iterate] at hj_mem
    exact Metric.mem_ball.mp (Set.mem_univ_pi.mp hj_mem i)
  let v_norm : FuzzySet.NormalFuzzySet X :=
    FuzzySet.NormalFuzzySet.maxWeighted hN γ hγ_pos hγ_top K
  let v : FuzzySet.FuzzySupSpace X := FuzzySet.FuzzySupSpace.ofNormal v_norm
  rw [Dynamics.mem_returnTimesL_iff]
  refine ⟨v, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
  rw [Set.mem_preimage, Metric.mem_ball]
  have h_node : ∀ i : Fin N,
      dist ((v_norm.zadehMap (f^[j * n]) (hf.iterate (j * n))).levelCompact (γ i))
        (u.levelCompact (γ i)) < ε / 2 := by
    intro i
    let s : Finset (Fin N) := Finset.univ.filter fun l ↦ i ≤ l
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩
    have hs_iff : ∀ l : Fin N, l ∈ s ↔ γ i ≤ γ l := by
      intro l
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, γ]
      exact ⟨fun hil ↦ hα_mono.monotone (Fin.succ_le_succ_iff.mpr hil),
        fun hle ↦ Fin.succ_le_succ_iff.mp (hα_mono.le_iff_le.mp hle)⟩
    have hv_sup : v_norm.levelCompact (γ i) = s.sup' hs K :=
      FuzzySet.NormalFuzzySet.levelCompact_maxWeighted_eq_sup'
        hN γ hγ_pos hγ_top K (γ i) hs hs_iff
    have hu_sup : s.sup' hs (fun l ↦ u.levelCompact (γ l)) = u.levelCompact (γ i) :=
      levelCompact_sup'_tail u hγ_mono i
    rw [FuzzySet.NormalFuzzySet.levelCompact_zadehMap, hv_sup,
      nonemptyCompacts_map_finset_sup', ← hu_sup]
    refine (hausdorffDist_finset_sup'_le hs _ _).trans_lt ?_
    refine (Finset.sup'_lt_iff hs).mpr fun l _ ↦ ?_
    rw [← hyperExt_iterate hf (j * n) (K l)]
    exact hK_dist j hj l
  have h_univ_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  let M : ℝ := Finset.univ.sup' h_univ_ne fun i ↦
    dist ((v_norm.zadehMap (f^[j * n]) (hf.iterate (j * n))).levelCompact (γ i))
      (u.levelCompact (γ i))
  have hM_lt : M < ε / 2 := (Finset.sup'_lt_iff h_univ_ne).mpr fun i _ ↦ h_node i
  have h_all_β : ∀ β : unitInterval,
      dist (((FuzzySet.FuzzySupSpace.zadehMap f hf)^[j * n] v).toNormal.levelCompact β)
        (u₀.toNormal.levelCompact β) ≤ M + ε / 2 := by
    intro β
    obtain ⟨i, hv_eq, hu_dist⟩ :=
      exists_level_step_approx u hN hα0 hαN hα_mono hα_Ioc hα_zero hγ_pos hγ_top K β
    rw [FuzzySet.FuzzySupSpace.zadehMap_iterate, FuzzySet.FuzzySupSpace.toNormal_zadehMap]
    change dist ((v_norm.zadehMap (f^[j * n]) (hf.iterate (j * n))).levelCompact β)
      (u.levelCompact β) ≤ M + ε / 2
    have hz_eq :
        (v_norm.zadehMap (f^[j * n]) (hf.iterate (j * n))).levelCompact β =
          (v_norm.zadehMap (f^[j * n]) (hf.iterate (j * n))).levelCompact (γ i) := by
      rw [FuzzySet.NormalFuzzySet.levelCompact_zadehMap,
        FuzzySet.NormalFuzzySet.levelCompact_zadehMap, hv_eq]
    rw [hz_eq]
    calc dist ((v_norm.zadehMap (f^[j * n]) (hf.iterate (j * n))).levelCompact (γ i))
          (u.levelCompact β)
        ≤ dist ((v_norm.zadehMap (f^[j * n]) (hf.iterate (j * n))).levelCompact (γ i))
            (u.levelCompact (γ i)) +
          dist (u.levelCompact (γ i)) (u.levelCompact β) := dist_triangle _ _ _
      _ ≤ M + ε / 2 := by
        refine add_le_add ?_ (by rwa [dist_comm])
        exact Finset.le_sup' (fun i ↦
          dist ((v_norm.zadehMap (f^[j * n]) (hf.iterate (j * n))).levelCompact (γ i))
            (u.levelCompact (γ i))) (Finset.mem_univ i)
  exact (FuzzySet.FuzzySupSpace.dist_le_of_forall h_all_β).trans_lt (by linarith)

private lemma isTopologicallyLARecurrent_fuzzySkorokhod_of_fuzzySup {X : Type*} [MetricSpace X]
    {f : X → X} (hf : Continuous f) (ℓ : ℕ) {𝒜 : Set (Set ℕ)}
    (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜)
    (hsup : Dynamics.IsTopologicallyLARecurrent (FuzzySet.FuzzySupSpace.zadehMap f hf) ℓ 𝒜) :
    Dynamics.IsTopologicallyLARecurrent (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) ℓ 𝒜 := by
  let π : FuzzySet.FuzzySupSpace X → FuzzySet.FuzzySkorokhodSpace X :=
    FuzzySet.FuzzySkorokhodSpace.equivFuzzySupSpace.symm
  have hconj : Function.Semiconj π
      (FuzzySet.FuzzySupSpace.zadehMap f hf)
      (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) := fun _ ↦ rfl
  intro W hWo hWne
  have hUo : IsOpen (π ⁻¹' W) :=
    hWo.preimage FuzzySet.FuzzySkorokhodSpace.continuous_supToSkorokhod
  have hUne : (π ⁻¹' W).Nonempty :=
    hWne.preimage FuzzySet.FuzzySkorokhodSpace.equivFuzzySupSpace.symm.surjective
  refine h𝒜.mono (fun n hn ↦ ?_) (hsup (π ⁻¹' W) hUo hUne)
  obtain ⟨u, hu⟩ := Dynamics.mem_returnTimesL_iff.mp hn
  refine Dynamics.mem_returnTimesL_iff.mpr ⟨π u, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
  have huj : (FuzzySet.FuzzySupSpace.zadehMap f hf)^[j * n] u ∈ π ⁻¹' W :=
    Set.mem_iInter₂.mp hu j hj
  rw [Set.mem_preimage, hconj.iterate_right (j * n) u] at huj
  exact huj

private lemma isTopologicallyLARecurrent_hyperExt_of_fuzzySkorokhod {X : Type*} [MetricSpace X]
    {f : X → X} (hf : Continuous f) (ℓ : ℕ) {𝒜 : Set (Set ℕ)}
    (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜)
    (hsko : Dynamics.IsTopologicallyLARecurrent (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) ℓ 𝒜) :
    Dynamics.IsTopologicallyLARecurrent (hyperExt f hf) ℓ 𝒜 := by
  intro W hWo ⟨K, hKW⟩
  obtain ⟨ε, hε, hballW⟩ := Metric.isOpen_iff.mp hWo K hKW
  refine h𝒜.mono (Dynamics.returnTimesL_mono hballW) ?_
  let u : FuzzySet.FuzzySkorokhodSpace X := FuzzySet.FuzzySkorokhodSpace.ofCompact K
  have hD𝒜 : Dynamics.returnTimesL (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) ℓ
      (Metric.ball u ε) ∈ 𝒜 :=
    hsko (Metric.ball u ε) Metric.isOpen_ball ⟨u, Metric.mem_ball_self hε⟩
  refine h𝒜.mono (fun n hnD ↦ ?_) hD𝒜
  obtain ⟨v, hv⟩ := Dynamics.mem_returnTimesL_iff.mp hnD
  let L : NonemptyCompacts X := v.toNormal.levelCompact 1
  refine Dynamics.mem_returnTimesL_iff.mpr ⟨L, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
  have hvj : dist ((FuzzySet.FuzzySkorokhodSpace.zadehMap f hf)^[j * n] v) u < ε :=
    Metric.mem_ball.mp (Set.mem_iInter₂.mp hv j hj)
  have h_sup : FuzzySet.supDist (FuzzySet.NormalFuzzySet.ofCompact K)
      (((FuzzySet.FuzzySkorokhodSpace.zadehMap f hf)^[j * n] v).toNormal) < ε := by
    rw [← FuzzySet.FuzzySkorokhodSpace.dist_ofCompact_left, dist_comm]
    exact hvj
  have h_core : dist ((hyperExt f hf)^[j * n] L) K ≤
      FuzzySet.supDist (FuzzySet.NormalFuzzySet.ofCompact K)
        (((FuzzySet.FuzzySkorokhodSpace.zadehMap f hf)^[j * n] v).toNormal) := by
    have hL_eq :
        ((FuzzySet.FuzzySkorokhodSpace.zadehMap f hf)^[j * n] v).toNormal.levelCompact 1 =
          (hyperExt f hf)^[j * n] L := by
      rw [FuzzySet.FuzzySkorokhodSpace.zadehMap_iterate,
        FuzzySet.FuzzySkorokhodSpace.toNormal_zadehMap,
        FuzzySet.NormalFuzzySet.levelCompact_zadehMap, hyperExt_iterate]
    have h1 := FuzzySet.dist_levelCompact_le_supDist
      (FuzzySet.NormalFuzzySet.ofCompact K)
      (((FuzzySet.FuzzySkorokhodSpace.zadehMap f hf)^[j * n] v).toNormal) 1
    rw [FuzzySet.NormalFuzzySet.levelCompact_ofCompact, hL_eq, dist_comm] at h1
    exact h1
  exact Metric.mem_ball.mpr (h_core.trans_lt h_sup)

/-- Four-way characterization of topological $(\ell, \mathcal{A})$-recurrence on a metric space
`X`: topological $(\ell, \mathcal{A})$-recurrence of all finite products $f_{(N)}$ ($N > 0$), of
the compact hyperspace hyperextension $\overline{f}$, of Zadeh's extension $\widehat{f}$ on
`FuzzySupSpace X`, and of Zadeh's extension $\widehat{f}$ on `FuzzySkorokhodSpace X` are mutually
equivalent. -/
theorem theorem_F_rec {X : Type*} [MetricSpace X] {f : X → X} (hf : Continuous f) (ℓ : ℕ)
    {𝒜 : Set (Set ℕ)} (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap f N) ℓ 𝒜,
        Dynamics.IsTopologicallyLARecurrent (hyperExt f hf) ℓ 𝒜,
        Dynamics.IsTopologicallyLARecurrent (FuzzySet.FuzzySupSpace.zadehMap f hf) ℓ 𝒜,
        Dynamics.IsTopologicallyLARecurrent
          (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) ℓ 𝒜 ] := by
  tfae_have 1 ↔ 2 := (theorem_K_rec hf ℓ h𝒜).out 1 3
  tfae_have 2 → 3 := isTopologicallyLARecurrent_fuzzySup_of_hyperExt hf ℓ h𝒜
  tfae_have 3 → 4 := isTopologicallyLARecurrent_fuzzySkorokhod_of_fuzzySup hf ℓ h𝒜
  tfae_have 4 → 2 := isTopologicallyLARecurrent_hyperExt_of_fuzzySkorokhod hf ℓ h𝒜
  tfae_finish

end FuzzyRecurrenceTheorem

section FuzzyRecurrenceCorollaries

/-- Topological recurrence of all finite products $f_{(N)}$ ($N > 0$), of the compact hyperspace
hyperextension $\overline{f}$, of Zadeh's extension $\widehat{f}$ on `FuzzySupSpace X`, and of
Zadeh's extension $\widehat{f}$ on `FuzzySkorokhodSpace X` are mutually equivalent. -/
theorem corollary_F_rec_topological {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsTopologicallyRecurrent (Dynamics.prodMap f N),
        Dynamics.IsTopologicallyRecurrent (hyperExt f hf),
        Dynamics.IsTopologicallyRecurrent (FuzzySet.FuzzySupSpace.zadehMap f hf),
        Dynamics.IsTopologicallyRecurrent (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) ] := by
  simp only [Dynamics.isTopologicallyRecurrent_iff_one_infinite (Dynamics.continuous_prodMap hf _),
    Dynamics.isTopologicallyRecurrent_iff_one_infinite hf.nonemptyCompacts_map,
    Dynamics.isTopologicallyRecurrent_iff_one_infinite
      (FuzzySet.FuzzySupSpace.continuous_zadehMap hf),
    Dynamics.isTopologicallyRecurrent_iff_one_infinite
      (FuzzySet.FuzzySkorokhodSpace.continuous_zadehMap hf)]
  exact theorem_F_rec hf 1 Dynamics.isFurstenbergFamily_furstenbergInfinite

/-- Multiple recurrence of all finite products $f_{(N)}$ ($N > 0$), of the compact hyperspace
hyperextension $\overline{f}$, of Zadeh's extension $\widehat{f}$ on `FuzzySupSpace X`, and of
Zadeh's extension $\widehat{f}$ on `FuzzySkorokhodSpace X` are mutually equivalent. -/
theorem corollary_F_rec_multiple {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsMultiplyRecurrentSystem (Dynamics.prodMap f N),
        Dynamics.IsMultiplyRecurrentSystem (hyperExt f hf),
        Dynamics.IsMultiplyRecurrentSystem (FuzzySet.FuzzySupSpace.zadehMap f hf),
        Dynamics.IsMultiplyRecurrentSystem (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) ] := by
  simp only [Dynamics.isMultiplyRecurrentSystem_iff_forall_infinite
      (Dynamics.continuous_prodMap hf _),
    Dynamics.isMultiplyRecurrentSystem_iff_forall_infinite hf.nonemptyCompacts_map,
    Dynamics.isMultiplyRecurrentSystem_iff_forall_infinite
      (FuzzySet.FuzzySupSpace.continuous_zadehMap hf),
    Dynamics.isMultiplyRecurrentSystem_iff_forall_infinite
      (FuzzySet.FuzzySkorokhodSpace.continuous_zadehMap hf)]
  tfae_have 1 → 2 := fun h ℓ hℓ ↦
    ((theorem_F_rec hf ℓ Dynamics.isFurstenbergFamily_furstenbergInfinite).out 1 2).mp
      (fun N hN ↦ h N hN ℓ hℓ)
  tfae_have 2 → 3 := fun h ℓ hℓ ↦
    ((theorem_F_rec hf ℓ Dynamics.isFurstenbergFamily_furstenbergInfinite).out 2 3).mp (h ℓ hℓ)
  tfae_have 3 → 4 := fun h ℓ hℓ ↦
    ((theorem_F_rec hf ℓ Dynamics.isFurstenbergFamily_furstenbergInfinite).out 3 4).mp (h ℓ hℓ)
  tfae_have 4 → 1 := fun h N hN ℓ hℓ ↦ by
    have h41 :=
      ((theorem_F_rec hf ℓ Dynamics.isFurstenbergFamily_furstenbergInfinite).out 4 1).mp
    exact h41 (h ℓ hℓ) N hN
  tfae_finish

/-- For any Furstenberg family $\mathcal{A}$, topological $\mathcal{A}$-recurrence of all finite
products $f_{(N)}$ ($N > 0$), of the compact hyperspace hyperextension $\overline{f}$, of Zadeh's
extension $\widehat{f}$ on `FuzzySupSpace X`, and of Zadeh's extension $\widehat{f}$ on
`FuzzySkorokhodSpace X` are mutually equivalent. -/
theorem corollary_F_rec_furstenberg {X : Type*} [MetricSpace X] {f : X → X}
    (hf : Continuous f) {𝒜 : Set (Set ℕ)} (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsTopologicallyARecurrent (Dynamics.prodMap f N) 𝒜,
        Dynamics.IsTopologicallyARecurrent (hyperExt f hf) 𝒜,
        Dynamics.IsTopologicallyARecurrent (FuzzySet.FuzzySupSpace.zadehMap f hf) 𝒜,
        Dynamics.IsTopologicallyARecurrent (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) 𝒜 ] := by
  simp only [Dynamics.isTopologicallyARecurrent_iff_one]
  exact theorem_F_rec hf 1 h𝒜

end FuzzyRecurrenceCorollaries

section NonVacuityWitnesses

private lemma symm_even_iterate (m : ℕ) (x : unitInterval) :
    unitInterval.symm^[2 * m] x = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply,
      Function.iterate_one, unitInterval.symm_symm, ih]

/-- Concrete nontrivial witness: the involution `unitInterval.symm` on `unitInterval` is a
non-identity continuous self-map whose Zadeh extensions on `FuzzySupSpace unitInterval` and
`FuzzySkorokhodSpace unitInterval` are multiply recurrent. -/
theorem exists_nontrivial_isMultiplyRecurrent_fuzzyZadeh :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X) (f : X → X) (hf : Continuous f),
      f ≠ id ∧
        Dynamics.IsMultiplyRecurrentSystem (FuzzySet.FuzzySupSpace.zadehMap f hf) ∧
        Dynamics.IsMultiplyRecurrentSystem (FuzzySet.FuzzySkorokhodSpace.zadehMap f hf) := by
  refine ⟨unitInterval, inferInstance, inferInstance, unitInterval.symm,
    unitInterval.continuous_symm, ?_, ?_⟩
  · intro h_id
    have h0 := congrFun h_id 0
    simp only [unitInterval.symm_zero, id_eq] at h0
    exact one_ne_zero (congrArg Subtype.val h0)
  · have hprod : ∀ N : ℕ, 0 < N →
        Dynamics.IsMultiplyRecurrentSystem (Dynamics.prodMap unitInterval.symm N) := by
      intro N _
      rw [Dynamics.isMultiplyRecurrentSystem_iff_forall_infinite
        (Dynamics.continuous_prodMap unitInterval.continuous_symm N)]
      intro ℓ _ U _ ⟨x₀, hx₀⟩
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) :=
        fun _ _ hab ↦ Nat.mul_left_cancel Nat.two_pos hab
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro _ ⟨k, rfl⟩
      refine Dynamics.mem_returnTimesL_iff.mpr ⟨x₀, Set.mem_iInter₂.mpr fun j _ ↦ ?_⟩
      have heq : (Dynamics.prodMap unitInterval.symm N)^[j * (2 * k)] x₀ = x₀ := by
        rw [Dynamics.prodMap_iterate]
        ext r
        have hmul : j * (2 * k) = 2 * (j * k) := by ring
        rw [hmul, symm_even_iterate]
      simpa only [Set.mem_preimage, heq] using hx₀
    have h13 := ((corollary_F_rec_multiple unitInterval.continuous_symm).out 1 3).mp
    have h14 := ((corollary_F_rec_multiple unitInterval.continuous_symm).out 1 4).mp
    exact ⟨h13 hprod, h14 hprod⟩

/-- Concrete negative witness: for the translation $x \mapsto x + 1$ on $\mathbb{R}$, Zadeh's
extension on `FuzzySkorokhodSpace ℝ` fails topological recurrence. -/
theorem not_isTopologicallyRecurrent_fuzzySkorokhod_add_one_real :
    ¬ Dynamics.IsTopologicallyRecurrent
        (FuzzySet.FuzzySkorokhodSpace.zadehMap (fun x : ℝ ↦ x + 1)
          (continuous_id.add continuous_const)) := by
  have hf : Continuous (fun x : ℝ ↦ x + 1) := continuous_id.add continuous_const
  intro hsko
  have h41 := ((corollary_F_rec_topological hf).out 4 1).mp
  have h1 := h41 hsko 1 Nat.one_pos
  have hf_rec : Dynamics.IsTopologicallyRecurrent (fun x : ℝ ↦ x + 1) := by
    rw [Dynamics.isTopologicallyRecurrent_iff_one_infinite hf]
    rw [Dynamics.isTopologicallyRecurrent_iff_one_infinite
      (Dynamics.continuous_prodMap hf 1)] at h1
    exact (Dynamics.isTopologicallyLARecurrent_iff_of_homeomorph
      (Homeomorph.funUnique (Fin 1) ℝ) fun _ ↦ rfl).mp h1
  obtain ⟨n, hn_pos, y, ⟨x, hx_ball, rfl⟩, hy_ball⟩ :=
    Dynamics.isTopologicallyRecurrent_iff.mp hf_rec (Metric.ball (0 : ℝ) (1 / 3))
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have h_it : ∀ k : ℕ, ((fun z : ℝ ↦ z + 1)^[k] x) = x + (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
  rw [h_it n, Metric.mem_ball, Real.dist_eq, sub_zero] at hy_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx_ball
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
  linarith [abs_lt.mp hx_ball, abs_lt.mp hy_ball]

end NonVacuityWitnesses

end Papers.arxiv_2406_15826
