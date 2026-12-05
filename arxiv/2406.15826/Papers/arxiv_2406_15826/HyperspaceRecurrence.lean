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

public import PaperLib.Dynamics.Topological.FurstenbergRecurrence.Families
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Section 3: Recurrence in the Hyperspace of Nonempty Compact Sets

This module formalizes Section 3 of Alvarez, López-Martínez, and Peris
(`arXiv:2406.15826`, `main.tex`), establishing the characterization
of topological $(\ell, \mathcal{A})$-recurrence for the Vietoris hyperextension $\overline{f}$ on
`TopologicalSpace.NonemptyCompacts X`, the product-hyperspace embedding and its non-surjectivity on
$\mathbb{R}^2$, and the specialization to topological recurrence, multiple recurrence, and
topological $\mathcal{A}$-recurrence.

## Main declarations

- `Papers.arxiv_2406_15826.hyperExt`, `Papers.arxiv_2406_15826.hyperExt_iterate`,
  `Papers.arxiv_2406_15826.preimage_hyperExt_vietorisBasic`,
  `Papers.arxiv_2406_15826.mem_returnTimesL_hyperExt_vietorisBasic_iff`,
  `Papers.arxiv_2406_15826.range_mem_iInter_preimage_hyperExt_vietorisBasic`: hyperextension
  $\overline{f}$ on `TopologicalSpace.NonemptyCompacts X`, Vietoris basic preimage identities,
  $\ell$-return time characterization, and finite-set lifting.
- `Papers.arxiv_2406_15826.theorem_K_rec`: three-way equivalence of topological
  $(\ell, \mathcal{A})$-recurrence for all finite products $f_{(N)}$, all finite products
  $\overline{f}_{(N)}$, and $\overline{f}$.
- `Papers.arxiv_2406_15826.prodNonemptyCompactsToCompactsProd`,
  `Papers.arxiv_2406_15826.continuous_prodNonemptyCompactsToCompactsProd`,
  `Papers.arxiv_2406_15826.injective_prodNonemptyCompactsToCompactsProd`,
  `Papers.arxiv_2406_15826.exists_not_mem_range_prodNonemptyCompactsToCompactsProd_real`,
  `Papers.arxiv_2406_15826.theorem_K_rec_ext`: continuous injection
  $\mathcal{K}(X)^N \hookrightarrow \mathcal{K}(X^N)$, non-surjectivity witness on
  $\mathbb{R}^2$, and five-way extended equivalence including $\overline{f_{(N)}}$.
- `Papers.arxiv_2406_15826.corollary_K_rec_topological`,
  `Papers.arxiv_2406_15826.corollary_K_rec_multiple`,
  `Papers.arxiv_2406_15826.corollary_K_rec_furstenberg`: characterizations of topological
  recurrence, multiple recurrence, and topological $\mathcal{A}$-recurrence for $\overline{f}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.15826`, Section 3
`\label{Sec_3:K(X)}`):
- `\label{The:K.rec}`: `Papers.arxiv_2406_15826.theorem_K_rec` (with bridges
  `Papers.arxiv_2406_15826.hyperExt`, `Papers.arxiv_2406_15826.hyperExt_iterate`,
  `Papers.arxiv_2406_15826.preimage_hyperExt_vietorisBasic`,
  `Papers.arxiv_2406_15826.mem_returnTimesL_hyperExt_vietorisBasic_iff`,
  `Papers.arxiv_2406_15826.range_mem_iInter_preimage_hyperExt_vietorisBasic`).
- `\label{Rem:K.rec}`: `Papers.arxiv_2406_15826.prodNonemptyCompactsToCompactsProd`,
  `Papers.arxiv_2406_15826.continuous_prodNonemptyCompactsToCompactsProd`,
  `Papers.arxiv_2406_15826.injective_prodNonemptyCompactsToCompactsProd`,
  `Papers.arxiv_2406_15826.exists_not_mem_range_prodNonemptyCompactsToCompactsProd_real`,
  `Papers.arxiv_2406_15826.theorem_K_rec_ext`.
- `\label{Cor:K.rec}`: `Papers.arxiv_2406_15826.corollary_K_rec_topological`,
  `Papers.arxiv_2406_15826.corollary_K_rec_multiple`,
  `Papers.arxiv_2406_15826.corollary_K_rec_furstenberg`.

## Formalization Notes

- In `\label{The:K.rec}` and `\label{Rem:K.rec}`, the source restricts to positive integers
  $\ell \in \mathbb{N}_{\ge 1}$; `theorem_K_rec` and `theorem_K_rec_ext` hold for all
  `ℓ : ℕ` without requiring `0 < ℓ`.
- Minor notation typos inside the proof of `\label{The:K.rec}` in `main.tex`:
  $M := \sum_{j=1}^n k_j$ writes $n$ for $N$, $\overline{f}^{-in}(U_k^j)$ writes $\overline{f}$ for
  $f$, and Case 2 writes $\prod_{0 \le j \le N}^{k_0 \neq j \neq j_0} U_j$ for the $(N - 1)$-tuple
  obtained by replacing $U_{j_0}$ with $U_0$ and dropping $U_{k_0}$.
-/

@[expose] public section

namespace Papers.arxiv_2406_15826

open Set Function
open TopologicalSpace

section HyperextensionBridges

/-- The hyperextension $\overline{f} : \mathcal{K}(X) \to \mathcal{K}(X)$ induced on nonempty
compact subsets by a continuous map $f : X \to X$. -/
abbrev hyperExt {X : Type*} [TopologicalSpace X] (f : X → X) (hf : Continuous f) :
    NonemptyCompacts X → NonemptyCompacts X :=
  NonemptyCompacts.map f hf

/-- Iterating the hyperextension $\overline{f}$ agrees with applying the hyperextension of the
$n$-th iterate $f^{[n]}$. -/
theorem hyperExt_iterate {X : Type*} [TopologicalSpace X] {f : X → X} (hf : Continuous f)
    (n : ℕ) (K : NonemptyCompacts X) :
    (hyperExt f hf)^[n] K = NonemptyCompacts.map (f^[n]) (hf.iterate n) K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext x
    simp only [NonemptyCompacts.coe_map, Set.mem_image, SetLike.mem_coe,
      Function.iterate_succ_apply', exists_exists_and_eq_and]

/-- Preimage of a basic Vietoris set under the hyperextension $\overline{f}$. -/
theorem preimage_hyperExt_vietorisBasic {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) {k : ℕ} (U : Fin k → Set X) :
    hyperExt f hf ⁻¹' NonemptyCompacts.vietorisBasic U =
      NonemptyCompacts.vietorisBasic (fun j ↦ f ⁻¹' U j) :=
  NonemptyCompacts.preimage_map_vietorisBasic f hf U

/-- Characterization of $\ell$-return times of `hyperExt f hf` into a basic Vietoris set. -/
theorem mem_returnTimesL_hyperExt_vietorisBasic_iff {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) (ℓ : ℕ) {k : ℕ} (U : Fin k → Set X) (n : ℕ) :
    n ∈ Dynamics.returnTimesL (hyperExt f hf) ℓ (NonemptyCompacts.vietorisBasic U) ↔
      ∃ K : NonemptyCompacts X, ∀ i ≤ ℓ,
        K ∈ NonemptyCompacts.vietorisBasic (fun j ↦ f^[i * n] ⁻¹' U j) := by
  simp only [Dynamics.mem_returnTimesL_iff, Set.Nonempty, Set.mem_iInter, Set.mem_preimage,
    hyperExt_iterate]
  refine exists_congr fun K ↦ forall₂_congr fun i _ ↦ ?_
  rw [← Set.mem_preimage, NonemptyCompacts.preimage_map_vietorisBasic]

/-- Finite-set lifting: if $x_j \in \bigcap_{i \le \ell} f^{-[in]}(U_j)$ for every $j$, then the
finite nonempty compact set $\mathrm{range}(x)$ lies in
$\bigcap_{i \le \ell} \overline{f}^{-[in]}(\mathcal{V}(U_0, \dots, U_{k-1}))$. -/
theorem range_mem_iInter_preimage_hyperExt_vietorisBasic {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) {ℓ k n : ℕ} (hk : 1 ≤ k) (U : Fin k → Set X)
    {x : Fin k → X} (hx : ∀ j, x j ∈ ⋂ i ≤ ℓ, f^[i * n] ⁻¹' U j) :
    (⟨⟨Set.range x, (Set.finite_range x).isCompact⟩,
      ⟨x ⟨0, hk⟩, Set.mem_range_self _⟩⟩ : NonemptyCompacts X) ∈
      ⋂ i ≤ ℓ, (hyperExt f hf)^[i * n] ⁻¹' NonemptyCompacts.vietorisBasic U := by
  simp only [Set.mem_iInter, Set.mem_preimage, hyperExt_iterate]
  intro i hi
  rw [← Set.mem_preimage, NonemptyCompacts.preimage_map_vietorisBasic,
    NonemptyCompacts.mem_vietorisBasic_iff]
  refine ⟨?_, fun j ↦ ⟨x j, Set.mem_range_self j, ?_⟩⟩
  · rintro _ ⟨j, rfl⟩
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iInter₂.mp (hx j) i hi⟩
  · exact Set.mem_iInter₂.mp (hx j) i hi

end HyperextensionBridges

section MainTheorem

private lemma isTopologicallyLARecurrent_hyperExt_of_forall_prodMap {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) (ℓ : ℕ) {𝒜 : Set (Set ℕ)}
    (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜)
    (hprod : ∀ N : ℕ, 0 < N → Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap f N) ℓ 𝒜) :
    ∀ N : ℕ, 0 < N →
      Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap (hyperExt f hf) N) ℓ 𝒜 := by
  classical
  intro N hN W hWo ⟨K₀, hK₀⟩
  obtain ⟨B, hBo, hBU⟩ := isOpen_pi_iff'.mp hWo K₀ hK₀
  have hbasis : ∀ j : Fin N, ∃ (k : ℕ) (_ : 1 ≤ k) (U : Fin k → Set X),
      (∀ r, IsOpen (U r)) ∧ K₀ j ∈ NonemptyCompacts.vietorisBasic U ∧
        NonemptyCompacts.vietorisBasic U ⊆ B j := by
    intro j
    obtain ⟨V, hVB, hK₀V, hVBj⟩ :=
      (NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis (X := X)).exists_subset_of_mem_open
        (hBo j).2 (hBo j).1
    rcases hVB with ⟨k, hk, U, hUo, rfl⟩
    exact ⟨k, hk, U, hUo, hK₀V, hVBj⟩
  choose k hk U hUo hK₀U hUB using hbasis
  let M : ℕ := Fintype.card (Σ j : Fin N, Fin (k j))
  have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨⟨⟨0, hN⟩, ⟨0, hk _⟩⟩⟩
  let e : (Σ j : Fin N, Fin (k j)) ≃ Fin M := Fintype.equivFin (Σ j : Fin N, Fin (k j))
  let V : Fin M → Set X := fun m ↦ U (e.symm m).1 (e.symm m).2
  have hVo : IsOpen (Set.univ.pi V) := isOpen_set_pi Set.finite_univ fun m _ ↦ hUo _ _
  have hVne : (Set.univ.pi V).Nonempty := by
    refine Set.univ_pi_nonempty_iff.mpr fun m ↦ ?_
    obtain ⟨x, _, hxU⟩ := (NonemptyCompacts.mem_vietorisBasic_iff.mp (hK₀U (e.symm m).1)).2
      (e.symm m).2
    exact ⟨x, hxU⟩
  have hB𝒜 : Dynamics.returnTimesL (Dynamics.prodMap f M) ℓ (Set.univ.pi V) ∈ 𝒜 :=
    hprod M hM (Set.univ.pi V) hVo hVne
  have hsub : Dynamics.returnTimesL (Dynamics.prodMap f M) ℓ (Set.univ.pi V) ⊆
      Dynamics.returnTimesL (Dynamics.prodMap (hyperExt f hf) N) ℓ
        (Set.univ.pi fun j ↦ NonemptyCompacts.vietorisBasic (U j)) := by
    rw [Dynamics.returnTimesL_prodMap_pi, Dynamics.returnTimesL_prodMap_pi]
    intro n hn
    rw [Set.mem_iInter] at hn ⊢
    intro j
    have hxex : ∀ r : Fin (k j), ∃ x : X, x ∈ ⋂ i ≤ ℓ, f^[i * n] ⁻¹' U j r := by
      intro r
      have hnr := hn (e ⟨j, r⟩)
      dsimp only [V] at hnr
      rw [Equiv.symm_apply_apply, Dynamics.mem_returnTimesL_iff] at hnr
      exact hnr
    choose x hx using hxex
    exact ⟨_, range_mem_iInter_preimage_hyperExt_vietorisBasic hf (hk j) (U j) hx⟩
  have hpi_sub : (Set.univ.pi fun j ↦ NonemptyCompacts.vietorisBasic (U j)) ⊆ W :=
    (Set.pi_mono fun j _ ↦ hUB j).trans hBU
  exact h𝒜.mono (hsub.trans (Dynamics.returnTimesL_mono hpi_sub)) hB𝒜

private lemma isTopologicallyLARecurrent_base_of_hyperExt {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) {ℓ : ℕ} {𝒜 : Set (Set ℕ)}
    (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜)
    (hhyper : Dynamics.IsTopologicallyLARecurrent (hyperExt f hf) ℓ 𝒜) :
    Dynamics.IsTopologicallyLARecurrent f ℓ 𝒜 := by
  intro U hUo ⟨x₀, hx₀⟩
  have hVo : IsOpen (NonemptyCompacts.vietorisBasic ![U]) :=
    NonemptyCompacts.isOpen_vietorisBasic (Fin.forall_fin_one.mpr hUo)
  have hVne : (NonemptyCompacts.vietorisBasic ![U]).Nonempty := ⟨{x₀}, by simp [hx₀]⟩
  have hsub : Dynamics.returnTimesL (hyperExt f hf) ℓ (NonemptyCompacts.vietorisBasic ![U]) ⊆
      Dynamics.returnTimesL f ℓ U := by
    intro n hn
    rw [mem_returnTimesL_hyperExt_vietorisBasic_iff hf] at hn
    obtain ⟨K, hK⟩ := hn
    obtain ⟨y, hyK⟩ := K.nonempty
    refine ⟨y, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    have hKi := (NonemptyCompacts.mem_vietorisBasic_iff.mp (hK i hi)).1 hyK
    simpa only [Set.mem_iUnion, Fin.exists_fin_one, Matrix.cons_val_zero] using hKi
  exact h𝒜.mono hsub (hhyper _ hVo hVne)

private lemma isTopologicallyLARecurrent_prodMap_succ_of_hyperExt {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) {ℓ : ℕ} {𝒜 : Set (Set ℕ)}
    (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜)
    (hhyper : Dynamics.IsTopologicallyLARecurrent (hyperExt f hf) ℓ 𝒜) :
    ∀ N : ℕ, Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap f (N + 1)) ℓ 𝒜 := by
  intro N
  induction N with
  | zero =>
    exact (Dynamics.isTopologicallyLARecurrent_iff_of_homeomorph
      (Homeomorph.funUnique (Fin 1) X) fun _ ↦ rfl).mpr
      (isTopologicallyLARecurrent_base_of_hyperExt hf h𝒜 hhyper)
  | succ N ih =>
    intro W hWo ⟨x₀, hx₀⟩
    obtain ⟨U, hUx₀, hUW⟩ := isOpen_pi_iff'.mp hWo x₀ hx₀
    have hUo : ∀ j, IsOpen (U j) := fun j ↦ (hUx₀ j).1
    let D : Set ℕ := ⋂ j : Fin (N + 2), Dynamics.returnTimesL f ℓ (U j)
    suffices hD : D ∈ 𝒜 by
      refine h𝒜.mono ?_ hD
      dsimp only [D]
      rw [← Dynamics.returnTimesL_prodMap_pi]
      exact Dynamics.returnTimesL_mono hUW
    let E : Set ℕ :=
      Dynamics.returnTimesL (hyperExt f hf) ℓ (NonemptyCompacts.vietorisBasic U)
    have hEo : IsOpen (NonemptyCompacts.vietorisBasic U) :=
      NonemptyCompacts.isOpen_vietorisBasic hUo
    have hEne : (NonemptyCompacts.vietorisBasic U).Nonempty := by
      refine ⟨⟨⟨Set.range x₀, (Set.finite_range x₀).isCompact⟩, ⟨x₀ 0, Set.mem_range_self 0⟩⟩,
        NonemptyCompacts.mem_vietorisBasic_iff.mpr
          ⟨?_, fun j ↦ ⟨x₀ j, Set.mem_range_self j, (hUx₀ j).2⟩⟩⟩
      rintro _ ⟨j, rfl⟩
      exact Set.mem_iUnion.mpr ⟨j, (hUx₀ j).2⟩
    have hE𝒜 : E ∈ 𝒜 := hhyper _ hEo hEne
    by_cases hcase : ∀ n ∈ E,
        ∃ K ∈ ⋂ i ≤ ℓ, (hyperExt f hf)^[i * n] ⁻¹' NonemptyCompacts.vietorisBasic U,
          ∀ j : Fin (N + 2), ((K : Set X) ∩ ⋂ i ≤ ℓ, f^[i * n] ⁻¹' U j).Nonempty
    · refine h𝒜.mono (fun n hnE ↦ ?_) hE𝒜
      obtain ⟨K, -, hKj⟩ := hcase n hnE
      exact Set.mem_iInter.mpr fun j ↦ (hKj j).mono Set.inter_subset_right
    · push Not at hcase
      obtain ⟨n₀, hn₀E, hno⟩ := hcase
      obtain ⟨K, hK⟩ := hn₀E
      obtain ⟨j₀, hj₀⟩ := hno K hK
      have hK0 : K ∈ NonemptyCompacts.vietorisBasic U := by
        simpa using Set.mem_iInter₂.mp hK 0 (Nat.zero_le ℓ)
      obtain ⟨z, hzK, hzUj₀⟩ := (NonemptyCompacts.mem_vietorisBasic_iff.mp hK0).2 j₀
      have hznot : z ∉ ⋂ i ≤ ℓ, f^[i * n₀] ⁻¹' U j₀ := fun hz_all ↦
        Set.notMem_empty z (hj₀ ▸ ⟨hzK, hz_all⟩)
      simp only [Set.mem_iInter, Set.mem_preimage, not_forall] at hznot
      obtain ⟨i₀, hi₀, hzi₀⟩ := hznot
      have hKi₀ : (hyperExt f hf)^[i₀ * n₀] K ∈ NonemptyCompacts.vietorisBasic U :=
        Set.mem_iInter₂.mp hK i₀ hi₀
      rw [hyperExt_iterate, ← Set.mem_preimage, NonemptyCompacts.preimage_map_vietorisBasic,
        NonemptyCompacts.mem_vietorisBasic_iff] at hKi₀
      obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hKi₀.1 hzK)
      have hk₀_ne : k₀ ≠ j₀ := fun h ↦ hzi₀ (h ▸ hk₀)
      let U₀ : Set X := U j₀ ∩ f^[i₀ * n₀] ⁻¹' U k₀
      have hU₀o : IsOpen U₀ := (hUo j₀).inter ((hUo k₀).preimage (hf.iterate (i₀ * n₀)))
      have hU₀ne : U₀.Nonempty := ⟨z, hzUj₀, hk₀⟩
      let U' : Fin (N + 1) → Set X := fun r ↦ if k₀.succAbove r = j₀ then U₀ else U (k₀.succAbove r)
      have hU'o : IsOpen (Set.univ.pi U') := isOpen_set_pi Set.finite_univ fun r _ ↦ by
        dsimp only [U']
        split_ifs
        · exact hU₀o
        · exact hUo _
      have hU'ne : (Set.univ.pi U').Nonempty := Set.univ_pi_nonempty_iff.mpr fun r ↦ by
        dsimp only [U']
        split_ifs
        · exact hU₀ne
        · exact ⟨x₀ _, (hUx₀ _).2⟩
      let F : Set ℕ := ⋂ r : Fin (N + 1), Dynamics.returnTimesL f ℓ (U' r)
      have hF𝒜 : F ∈ 𝒜 := by
        have hF_eq : F = Dynamics.returnTimesL (Dynamics.prodMap f (N + 1)) ℓ (Set.univ.pi U') :=
          (Dynamics.returnTimesL_prodMap_pi f (N + 1) ℓ U').symm
        rw [hF_eq]
        exact ih (Set.univ.pi U') hU'o hU'ne
      refine h𝒜.mono (fun n hnF ↦ Set.mem_iInter.mpr fun j ↦ ?_) hF𝒜
      rw [Set.mem_iInter] at hnF
      by_cases hj : j = k₀
      · subst hj
        obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hk₀_ne.symm
        have hU'r₀ : U' r₀ = U₀ := by simp [U', hr₀]
        obtain ⟨x, hx⟩ := hU'r₀ ▸ hnF r₀
        refine ⟨f^[i₀ * n₀] x, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
        have hxi := Set.mem_iInter₂.mp hx i hi
        rw [Set.mem_preimage, ← Function.iterate_add_apply, Nat.add_comm,
          Function.iterate_add_apply]
        exact hxi.2
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj
        have hU'sub : U' r ⊆ U j := by
          dsimp only [U']
          split_ifs with h
          · rw [← hr, h]; exact Set.inter_subset_left
          · rw [hr]
        exact Dynamics.returnTimesL_mono hU'sub (hnF r)

/-- A continuous map $f : X \to X$ has all finite products $f_{(N)}$ ($N > 0$) topologically
$(\ell, \mathcal{A})$-recurrent iff all finite products $\overline{f}_{(N)}$ of its
hyperextension $\overline{f}$ are topologically $(\ell, \mathcal{A})$-recurrent iff $\overline{f}$
itself is topologically $(\ell, \mathcal{A})$-recurrent. -/
theorem theorem_K_rec {X : Type*} [TopologicalSpace X] {f : X → X} (hf : Continuous f) (ℓ : ℕ)
    {𝒜 : Set (Set ℕ)} (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap f N) ℓ 𝒜,
        ∀ N : ℕ, 0 < N →
          Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap (hyperExt f hf) N) ℓ 𝒜,
        Dynamics.IsTopologicallyLARecurrent (hyperExt f hf) ℓ 𝒜 ] := by
  tfae_have 1 → 2 := isTopologicallyLARecurrent_hyperExt_of_forall_prodMap hf ℓ h𝒜
  tfae_have 2 → 3 := fun hii ↦
    (hii 1 Nat.one_pos).of_homeomorph (Homeomorph.funUnique (Fin 1) (NonemptyCompacts X))
      fun _ ↦ rfl
  tfae_have 3 → 1 := fun hhyper N hN ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact isTopologicallyLARecurrent_prodMap_succ_of_hyperExt hf h𝒜 hhyper m
  tfae_finish

end MainTheorem

section ProductHyperspaceEmbedding

/-- The canonical map $\mathcal{K}(X)^N \to \mathcal{K}(X^N)$ sending a tuple of nonempty compact
sets $(K_0, \dots, K_{N-1})$ to their Cartesian product $\prod_i K_i$. -/
def prodNonemptyCompactsToCompactsProd {X : Type*} [TopologicalSpace X] (N : ℕ) :
    (Fin N → NonemptyCompacts X) → NonemptyCompacts (Fin N → X) := fun K ↦
  ⟨⟨Set.pi Set.univ (fun i ↦ (K i : Set X)), isCompact_univ_pi fun i ↦ (K i).isCompact⟩,
    Set.univ_pi_nonempty_iff.mpr fun i ↦ (K i).nonempty⟩

/-- Definitional unfolding of `Papers.arxiv_2406_15826.prodNonemptyCompactsToCompactsProd`. -/
lemma prodNonemptyCompactsToCompactsProd_def {X : Type*} [TopologicalSpace X] (N : ℕ) :
    prodNonemptyCompactsToCompactsProd (X := X) N = fun K ↦
      ⟨⟨Set.pi Set.univ (fun i ↦ (K i : Set X)), isCompact_univ_pi fun i ↦ (K i).isCompact⟩,
        Set.univ_pi_nonempty_iff.mpr fun i ↦ (K i).nonempty⟩ := rfl

@[simp, norm_cast] lemma coe_prodNonemptyCompactsToCompactsProd {X : Type*} [TopologicalSpace X]
    (N : ℕ) (K : Fin N → NonemptyCompacts X) :
    (prodNonemptyCompactsToCompactsProd N K : Set (Fin N → X)) =
      Set.pi Set.univ (fun i ↦ (K i : Set X)) := rfl

@[simp, grind =] lemma mem_prodNonemptyCompactsToCompactsProd_iff {X : Type*} [TopologicalSpace X]
    {N : ℕ} {K : Fin N → NonemptyCompacts X} {x : Fin N → X} :
    x ∈ prodNonemptyCompactsToCompactsProd N K ↔ ∀ i, x i ∈ K i := by
  change x ∈ Set.pi Set.univ (fun i ↦ (K i : Set X)) ↔ _; simp

/-- The canonical map `prodNonemptyCompactsToCompactsProd N` is continuous. -/
theorem continuous_prodNonemptyCompactsToCompactsProd {X : Type*} [TopologicalSpace X] (N : ℕ) :
    Continuous (prodNonemptyCompactsToCompactsProd (X := X) N) := by
  induction N with
  | zero => exact continuous_of_discreteTopology
  | succ N ih =>
    let tailMap : (Fin (N + 1) → NonemptyCompacts X) → (Fin N → NonemptyCompacts X) :=
      fun K i ↦ K i.succ
    let headMap : (Fin (N + 1) → NonemptyCompacts X) → NonemptyCompacts X := fun K ↦ K 0
    have htail : Continuous (fun K ↦ prodNonemptyCompactsToCompactsProd N (tailMap K)) :=
      ih.comp (continuous_pi fun i ↦ continuous_apply i.succ)
    have hhead : Continuous headMap := continuous_apply 0
    have hpair : Continuous (fun K : Fin (N + 1) → NonemptyCompacts X ↦
        (prodNonemptyCompactsToCompactsProd N (tailMap K)) ×ˢ headMap K) :=
      NonemptyCompacts.continuous_prod.comp (htail.prodMk hhead)
    let consFn : (Fin N → X) × X → (Fin (N + 1) → X) := fun p ↦ Fin.cons p.2 p.1
    have hcons : Continuous consFn :=
      continuous_pi fun j ↦ by
        induction j using Fin.cases with
        | zero => exact continuous_snd
        | succ i => exact (continuous_apply i).comp continuous_fst
    have heq : prodNonemptyCompactsToCompactsProd (X := X) (N + 1) =
        fun K ↦ NonemptyCompacts.map consFn hcons
          ((prodNonemptyCompactsToCompactsProd N (tailMap K)) ×ˢ headMap K) := by
      ext K x
      rw [coe_prodNonemptyCompactsToCompactsProd, NonemptyCompacts.coe_map]
      simp only [Set.mem_univ_pi, Set.mem_image, NonemptyCompacts.coe_prod, Set.mem_prod,
        coe_prodNonemptyCompactsToCompactsProd, SetLike.mem_coe]
      refine ⟨fun hx ↦ ⟨(Fin.tail x, x 0), ⟨fun i ↦ hx i.succ, hx 0⟩, ?_⟩, ?_⟩
      · ext j; induction j using Fin.cases <;> rfl
      · rintro ⟨⟨y, x₀⟩, ⟨hy, hx₀⟩, rfl⟩ j
        induction j using Fin.cases with
        | zero => exact hx₀
        | succ i => exact hy i
    rw [heq]
    exact hcons.nonemptyCompacts_map.comp hpair

/-- The canonical map `prodNonemptyCompactsToCompactsProd N` is injective. -/
theorem injective_prodNonemptyCompactsToCompactsProd {X : Type*} [TopologicalSpace X] (N : ℕ) :
    Function.Injective (prodNonemptyCompactsToCompactsProd (X := X) N) := by
  classical
  have hsub : ∀ K L : Fin N → NonemptyCompacts X,
      prodNonemptyCompactsToCompactsProd N K = prodNonemptyCompactsToCompactsProd N L →
        ∀ i x, x ∈ K i → x ∈ L i := by
    intro K L hKL i x hx
    choose y hy using fun j ↦ (K j).nonempty
    have hupd : Function.update y i x ∈ prodNonemptyCompactsToCompactsProd N K := by
      rw [mem_prodNonemptyCompactsToCompactsProd_iff]
      intro j
      by_cases hij : j = i
      · subst hij; simpa using hx
      · simpa [hij] using hy j
    rw [hKL, mem_prodNonemptyCompactsToCompactsProd_iff] at hupd
    simpa using hupd i
  intro K L hKL
  ext i x
  exact ⟨hsub K L hKL i x, hsub L K hKL.symm i x⟩

/-- The unit circle $\{(x, y) \in \mathbb{R}^2 \mid x^2 + y^2 = 1\}$ is a nonempty compact subset
of $\mathbb{R}^2$ outside the range of `prodNonemptyCompactsToCompactsProd 2`. -/
theorem exists_not_mem_range_prodNonemptyCompactsToCompactsProd_real :
    ∃ S : NonemptyCompacts (Fin 2 → ℝ),
      S ∉ Set.range (prodNonemptyCompactsToCompactsProd (X := ℝ) 2) := by
  let circle : Set (Fin 2 → ℝ) := {p | (p 0) ^ 2 + (p 1) ^ 2 = 1}
  have hclosed : IsClosed circle :=
    isClosed_eq (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hsub : circle ⊆ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    intro p hp j _
    have hpeq : (p 0) ^ 2 + (p 1) ^ 2 = 1 := hp
    have habs : ∀ a : ℝ, a ^ 2 ≤ 1 → a ∈ Set.Icc (-1 : ℝ) 1 := fun a ha ↦
      ⟨by nlinarith, by nlinarith⟩
    fin_cases j
    · exact habs (p 0) (by linarith [sq_nonneg (p 1), hpeq])
    · exact habs (p 1) (by linarith [sq_nonneg (p 0), hpeq])
  have hcompact : IsCompact circle :=
    (isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  refine ⟨⟨⟨circle, hcompact⟩, ⟨![1, 0], by simp [circle]⟩⟩, ?_⟩
  rintro ⟨K, hK⟩
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ prodNonemptyCompactsToCompactsProd (X := ℝ) 2 K := by
    rw [hK]; change ((![1, 0] : Fin 2 → ℝ) 0) ^ 2 + ((![1, 0] : Fin 2 → ℝ) 1) ^ 2 = 1; norm_num
  have h01 : (![0, 1] : Fin 2 → ℝ) ∈ prodNonemptyCompactsToCompactsProd (X := ℝ) 2 K := by
    rw [hK]; change ((![0, 1] : Fin 2 → ℝ) 0) ^ 2 + ((![0, 1] : Fin 2 → ℝ) 1) ^ 2 = 1; norm_num
  have h11 : (![1, 1] : Fin 2 → ℝ) ∈ prodNonemptyCompactsToCompactsProd (X := ℝ) 2 K :=
    mem_prodNonemptyCompactsToCompactsProd_iff.mpr fun j ↦ by
      fin_cases j
      · exact (mem_prodNonemptyCompactsToCompactsProd_iff.mp h10) 0
      · exact (mem_prodNonemptyCompactsToCompactsProd_iff.mp h01) 1
  rw [hK] at h11
  change ((![1, 1] : Fin 2 → ℝ) 0) ^ 2 + ((![1, 1] : Fin 2 → ℝ) 1) ^ 2 = 1 at h11
  norm_num at h11

/-- Extended five-way characterization of topological $(\ell, \mathcal{A})$-recurrence adding the
hyperextensions $\overline{f_{(N)}} : \mathcal{K}(X^N) \to \mathcal{K}(X^N)$ for all $N > 0$
and for some $N > 0$. -/
theorem theorem_K_rec_ext {X : Type*} [TopologicalSpace X] {f : X → X} (hf : Continuous f) (ℓ : ℕ)
    {𝒜 : Set (Set ℕ)} (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap f N) ℓ 𝒜,
        ∀ N : ℕ, 0 < N →
          Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap (hyperExt f hf) N) ℓ 𝒜,
        Dynamics.IsTopologicallyLARecurrent (hyperExt f hf) ℓ 𝒜,
        ∀ N : ℕ, 0 < N →
          Dynamics.IsTopologicallyLARecurrent
            (hyperExt (Dynamics.prodMap f N) (Dynamics.continuous_prodMap hf N)) ℓ 𝒜,
        ∃ N : ℕ, 0 < N ∧
          Dynamics.IsTopologicallyLARecurrent
            (hyperExt (Dynamics.prodMap f N) (Dynamics.continuous_prodMap hf N)) ℓ 𝒜 ] := by
  have hmain := theorem_K_rec hf ℓ h𝒜
  tfae_have 1 → 2 := (hmain.out 1 2).mp
  tfae_have 2 → 3 := (hmain.out 2 3).mp
  tfae_have 3 → 1 := (hmain.out 3 1).mp
  tfae_have 1 → 4 := fun hprod N hN ↦ by
    have hprodN : ∀ M : ℕ, 0 < M →
        Dynamics.IsTopologicallyLARecurrent
          (Dynamics.prodMap (Dynamics.prodMap f N) M) ℓ 𝒜 := fun M hM ↦
      (Dynamics.isTopologicallyLARecurrent_prodMap_mul f N M ℓ 𝒜).mpr
        (hprod (N * M) (Nat.mul_pos hN hM))
    exact ((theorem_K_rec (Dynamics.continuous_prodMap hf N) ℓ h𝒜).out 1 3).mp hprodN
  tfae_have 4 → 5 := fun hforall ↦ ⟨1, Nat.one_pos, hforall 1 Nat.one_pos⟩
  tfae_have 5 → 1 := fun ⟨N, hN, hNrec⟩ J hJ ↦ by
    have hprodN := ((theorem_K_rec (Dynamics.continuous_prodMap hf N) ℓ h𝒜).out 3 1).mp hNrec
    have hNJ : Dynamics.IsTopologicallyLARecurrent (Dynamics.prodMap f (N * J)) ℓ 𝒜 :=
      (Dynamics.isTopologicallyLARecurrent_prodMap_mul f N J ℓ 𝒜).mp (hprodN J hJ)
    exact hNJ.prodMap_of_le h𝒜.1 hJ (Nat.le_mul_of_pos_left J hN)
  tfae_finish

end ProductHyperspaceEmbedding

section Corollaries

/-- Topological recurrence of all finite products $f_{(N)}$ ($N > 0$), all finite products
$\overline{f}_{(N)}$, and the hyperextension $\overline{f}$ are mutually equivalent. -/
theorem corollary_K_rec_topological {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsTopologicallyRecurrent (Dynamics.prodMap f N),
        ∀ N : ℕ, 0 < N →
          Dynamics.IsTopologicallyRecurrent (Dynamics.prodMap (hyperExt f hf) N),
        Dynamics.IsTopologicallyRecurrent (hyperExt f hf) ] := by
  simp only [Dynamics.isTopologicallyRecurrent_iff_one_infinite hf.nonemptyCompacts_map,
    Dynamics.isTopologicallyRecurrent_iff_one_infinite (Dynamics.continuous_prodMap hf _),
    Dynamics.isTopologicallyRecurrent_iff_one_infinite
      (Dynamics.continuous_prodMap hf.nonemptyCompacts_map _)]
  exact theorem_K_rec hf 1 Dynamics.isFurstenbergFamily_furstenbergInfinite

/-- Multiple recurrence of all finite products $f_{(N)}$ ($N > 0$), all finite products
$\overline{f}_{(N)}$, and the hyperextension $\overline{f}$ are mutually equivalent. -/
theorem corollary_K_rec_multiple {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsMultiplyRecurrentSystem (Dynamics.prodMap f N),
        ∀ N : ℕ, 0 < N →
          Dynamics.IsMultiplyRecurrentSystem (Dynamics.prodMap (hyperExt f hf) N),
        Dynamics.IsMultiplyRecurrentSystem (hyperExt f hf) ] := by
  simp only [Dynamics.isMultiplyRecurrentSystem_iff_forall_infinite hf.nonemptyCompacts_map,
    Dynamics.isMultiplyRecurrentSystem_iff_forall_infinite (Dynamics.continuous_prodMap hf _),
    Dynamics.isMultiplyRecurrentSystem_iff_forall_infinite
      (Dynamics.continuous_prodMap hf.nonemptyCompacts_map _)]
  tfae_have 1 → 2 := fun h N hN ℓ hℓ ↦ by
    have h12 := ((theorem_K_rec hf ℓ Dynamics.isFurstenbergFamily_furstenbergInfinite).out 1 2).mp
    exact h12 (fun M hM ↦ h M hM ℓ hℓ) N hN
  tfae_have 2 → 3 := fun h ℓ hℓ ↦ by
    have h23 := ((theorem_K_rec hf ℓ Dynamics.isFurstenbergFamily_furstenbergInfinite).out 2 3).mp
    exact h23 (fun M hM ↦ h M hM ℓ hℓ)
  tfae_have 3 → 1 := fun h N hN ℓ hℓ ↦ by
    have h31 := ((theorem_K_rec hf ℓ Dynamics.isFurstenbergFamily_furstenbergInfinite).out 3 1).mp
    exact h31 (h ℓ hℓ) N hN
  tfae_finish

/-- For any Furstenberg family $\mathcal{A}$, topological $\mathcal{A}$-recurrence of all finite
products $f_{(N)}$ ($N > 0$), all finite products $\overline{f}_{(N)}$, and the hyperextension
$\overline{f}$ are mutually equivalent. -/
theorem corollary_K_rec_furstenberg {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) {𝒜 : Set (Set ℕ)} (h𝒜 : Dynamics.IsFurstenbergFamily 𝒜) :
    List.TFAE
      [ ∀ N : ℕ, 0 < N → Dynamics.IsTopologicallyARecurrent (Dynamics.prodMap f N) 𝒜,
        ∀ N : ℕ, 0 < N →
          Dynamics.IsTopologicallyARecurrent (Dynamics.prodMap (hyperExt f hf) N) 𝒜,
        Dynamics.IsTopologicallyARecurrent (hyperExt f hf) 𝒜 ] := by
  simp only [Dynamics.isTopologicallyARecurrent_iff_one]
  exact theorem_K_rec hf 1 h𝒜

end Corollaries

end Papers.arxiv_2406_15826
