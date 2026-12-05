module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Vadym Myronyk,
   Roman Ivasiuk, "Compact subspaces of the space of separately continuous functions with the
   cross-uniform topology", arXiv:2406.05705 (v1), https://arxiv.org/abs/2406.05705v1, DOI:
   https://doi.org/10.1016/j.topol.2024.109047. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.WithTopology

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Countable-Supremum Amalgamation of Disjoint Open Systems

This module formalizes the disjoint open system amalgamation lemma from Section 5 of
Maslyuchenko–Myronyk–Ivasiuk (`arXiv:2406.05705v1`): if $\mathfrak{m} > \aleph_0$ and
$(\mathcal{G}_n)_{n \in \mathbb{N}}$ is a sequence of cellular families in a topological space $X$
satisfying $\sup_{n \in \mathbb{N}} \#\mathcal{G}_n = \mathfrak{m}$, then $X$ admits a single
cellular family $\mathcal{C}$ of cardinality $\mathfrak{m}$. All results hold under standard Lean
axioms.

When $\mathrm{cf}(\mathfrak{m}) > \aleph_0$, one of the families $\mathcal{G}_n$ already has
cardinality $\mathfrak{m}$. When $\mathrm{cf}(\mathfrak{m}) = \aleph_0$, a strictly increasing
sequence of uncountable regular cardinals $\mu_n \uparrow \mathfrak{m}$ is extracted from a
fundamental sequence for $\mathrm{ord}(\mathfrak{m})$, cellular subfamilies of cardinality $\mu_n$
are extended to have dense union, and at step $n$ regularity of $\mu_{n+1}$ selects a single cell
$W_n \in \mathcal{U}_n$ hit by $\mu_{n+1}$ members of the $(n+1)$-st family, allowing $W_n$ to be
subdivided while preserving all remaining cells across stages.

## Main declarations

- `Papers.arxiv_2406_05705.exists_isCellularFamily_card_eq_of_iSup_nat`: amalgamation of a
  countable sequence of cellular families whose cardinalities have uncountable supremum
  $\mathfrak{m} > \aleph_0$ into a single cellular family of cardinality $\mathfrak{m}$.
- `Papers.arxiv_2406_05705.exists_isCellularFamily_discrete_real_witness`: non-vacuity witness
  realizing an uncountable cellular family of cardinality $\#\mathbb{R} > \aleph_0$ on discrete
  $\mathbb{R}$ (`WithTopology ℝ ⊥`).

## Source correspondence

- Section 5, Lemma 5.1:
  `Papers.arxiv_2406_05705.exists_isCellularFamily_card_eq_of_iSup_nat`,
  `Papers.arxiv_2406_05705.exists_isCellularFamily_discrete_real_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_05705

open Cardinal Order Ordinal Set TopologicalSpace Topology

universe u

private lemma exists_dense_cellular_superset {X : Type u} [TopologicalSpace X]
    {H : Set (Set X)} (hH : IsCellularFamily H) (hH_inf : Cardinal.aleph0 ≤ #H) :
    ∃ H' : Set (Set X), IsCellularFamily H' ∧ #H' = #H ∧ Dense (⋃₀ H') := by
  by_cases hdense : Dense (⋃₀ H)
  · exact ⟨H, hH, rfl, hdense⟩
  · let E : Set X := (closure (⋃₀ H))ᶜ
    have hE_open : IsOpen E := isClosed_closure.isOpen_compl
    have hE_ne : E.Nonempty := by
      rw [dense_iff_closure_eq] at hdense
      exact nonempty_compl.mpr hdense
    have hE_disj : ∀ U ∈ H, Disjoint E U := fun U hU ↦
      disjoint_compl_left_iff_subset.mpr ((subset_sUnion_of_mem hU).trans subset_closure)
    have hE_notMem : E ∉ H := fun hEH ↦ by
      have hd := hE_disj E hEH
      rw [disjoint_self] at hd
      exact hE_ne.ne_empty hd
    refine ⟨insert E H, isCellularFamily_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro U (rfl | hU)
      · exact ⟨hE_open, hE_ne⟩
      · exact ⟨hH.isOpen hU, hH.nonempty hU⟩
    · rw [pairwise_insert]
      exact ⟨hH.pairwiseDisjoint, fun U hU _ ↦ ⟨hE_disj U hU, (hE_disj U hU).symm⟩⟩
    · rw [Cardinal.mk_insert hE_notMem, Cardinal.add_one_eq hH_inf]
    · rw [dense_iff_closure_eq, sUnion_insert]
      refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
      by_cases hx : x ∈ closure (⋃₀ H)
      · exact closure_mono subset_union_right hx
      · exact subset_closure (Or.inl hx)

private lemma exists_strictMono_regular_succ_iSup_eq {m : Cardinal.{u}}
    (hm : Cardinal.aleph0 < m) (hcof : m.ord.cof ≤ Cardinal.aleph0) :
    ∃ μ : ℕ → Cardinal.{u}, (∀ n, Cardinal.aleph0 < μ n) ∧ (∀ n, (μ n).IsRegular) ∧
      StrictMono μ ∧ (∀ n, μ n < m) ∧ (⨆ n : ℕ, μ n) = m := by
  have hm_sing : m.IsSingular := ⟨hm.le, (hcof.trans_lt hm).ne⟩
  have hm_lim : IsSuccLimit m := hm_sing.isSuccLimit
  have hlim_ord : IsSuccLimit m.ord := Cardinal.isSuccLimit_ord hm.le
  have hcof_ge : Cardinal.aleph0 ≤ m.ord.cof :=
    Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr hlim_ord)
  have hcof_eq : m.ord.cof = Cardinal.aleph0 := le_antisymm hcof hcof_ge
  have hord_cof : m.ord.cof.ord = Ordinal.omega0 := by rw [hcof_eq, Cardinal.ord_aleph0]
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq hord_cof
  let α : ℕ → Ordinal.{u} := fun n ↦ (f ⟨n, Ordinal.natCast_lt_omega0 n⟩).1
  have hα_lt : ∀ n : ℕ, (α n).card < m := fun n ↦
    Cardinal.lt_ord.mp (f ⟨n, Ordinal.natCast_lt_omega0 n⟩).2
  let μ : ℕ → Cardinal.{u} := Nat.rec
    (Order.succ (max Cardinal.aleph0 (α 0).card))
    fun n prev ↦ Order.succ (max prev (α (n + 1)).card)
  have hμ_prop : ∀ n : ℕ, Cardinal.aleph0 < μ n ∧ (μ n).IsRegular ∧ μ n < m := by
    intro n
    induction n with
    | zero =>
      have hmax_lt : max Cardinal.aleph0 (α 0).card < m := max_lt hm (hα_lt 0)
      refine ⟨(le_max_left _ _).trans_lt (Order.lt_succ _),
        Cardinal.isRegular_succ (le_max_left _ _), hm_lim.succ_lt hmax_lt⟩
    | succ n ih =>
      have hmax_lt : max (μ n) (α (n + 1)).card < m := max_lt ih.2.2 (hα_lt (n + 1))
      refine ⟨ih.1.trans ((le_max_left _ _).trans_lt (Order.lt_succ _)),
        Cardinal.isRegular_succ (ih.1.le.trans (le_max_left _ _)), hm_lim.succ_lt hmax_lt⟩
  have hμ_mono : StrictMono μ :=
    strictMono_nat_of_lt_succ fun n ↦ (le_max_left (μ n) _).trans_lt (Order.lt_succ _)
  have hα_lt_μ : ∀ n : ℕ, (α n).card < μ n := by
    intro n
    cases n with
    | zero => exact (le_max_right _ _).trans_lt (Order.lt_succ _)
    | succ n => exact (le_max_right _ _).trans_lt (Order.lt_succ _)
  refine ⟨μ, fun n ↦ (hμ_prop n).1, fun n ↦ (hμ_prop n).2.1, hμ_mono, fun n ↦ (hμ_prop n).2.2, ?_⟩
  refine le_antisymm (ciSup_le' fun n ↦ (hμ_prop n).2.2.le) ?_
  by_contra! hsup_lt
  set κ : Cardinal.{u} := ⨆ n : ℕ, μ n
  have hκ_ord : κ.ord < m.ord := Cardinal.ord_strictMono hsup_lt
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨κ.ord, hκ_ord⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp i.2
  have hi_eq : i = ⟨n, Ordinal.natCast_lt_omega0 n⟩ := Subtype.ext hn
  rw [hi_eq] at hi
  have hκ_le : κ ≤ (α n).card := by
    simpa only [Cardinal.card_ord] using Ordinal.card_le_card hi
  have hμ_bdd : BddAbove (Set.range μ) :=
    ⟨m, by rintro _ ⟨k, rfl⟩; exact (hμ_prop k).2.2.le⟩
  exact (hκ_le.trans_lt (hα_lt_μ n)).not_ge (le_ciSup hμ_bdd n)

private lemma disjointSystem_step {X : Type u} [TopologicalSpace X] {μ₀ μ₁ : Cardinal.{u}}
    (hμ_lt : μ₀ < μ₁) (hμ_unc : Cardinal.aleph0 < μ₁) (hμ_reg : μ₁.IsRegular)
    {U : Set (Set X)} (hU_cell : IsCellularFamily U) (hU_card : #U = μ₀)
    (hU_dense : Dense (⋃₀ U))
    {H' : Set (Set X)} (hH_cell : IsCellularFamily H') (hH_card : #H' = μ₁)
    (hH_dense : Dense (⋃₀ H')) :
    ∃ W ∈ U, ∃ U' : Set (Set X),
      IsCellularFamily U' ∧ #U' = μ₁ ∧ Dense (⋃₀ U') ∧ U \ {W} ⊆ U' := by
  let part : Set X → Set (Set X) := fun A ↦ {G ∈ H' | (G ∩ A).Nonempty}
  have hcov : H' = ⋃ A : ↥U, part A.1 := by
    ext G
    refine ⟨fun hGH ↦ ?_, fun hGU ↦ ?_⟩
    · obtain ⟨x, hxG, hxU⟩ :=
        hU_dense.inter_open_nonempty G (hH_cell.isOpen hGH) (hH_cell.nonempty hGH)
      obtain ⟨A, hAU, hxA⟩ := mem_sUnion.mp hxU
      exact mem_iUnion.mpr ⟨⟨A, hAU⟩, hGH, x, hxG, hxA⟩
    · obtain ⟨A, hGA⟩ := mem_iUnion.mp hGU
      exact hGA.1
  have hW_exists : ∃ W ∈ U, #(part W) = μ₁ := by
    by_contra! hne
    have hlt_all : ∀ A : ↥U, #(part A.1) < μ₁ := fun A ↦
      (mk_le_mk_of_subset (show part A.1 ⊆ H' from fun _ h ↦ h.1)).trans_eq hH_card |>.lt_of_ne
        (hne A.1 A.2)
    have hlt_U : #↥U < μ₁ := hU_card.symm ▸ hμ_lt
    have hlt_union : #(⋃ A : ↥U, part A.1) < μ₁ :=
      (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hμ_reg hlt_U).mpr hlt_all
    rw [← hcov, hH_card] at hlt_union
    exact lt_irrefl μ₁ hlt_union
  obtain ⟨W, hWU, hW_card⟩ := hW_exists
  let newPart : Set (Set X) := (fun G : Set X ↦ G ∩ W) '' part W
  let U' : Set (Set X) := (U \ {W}) ∪ newPart
  refine ⟨W, hWU, U', isCellularFamily_iff.mpr ⟨?_, ?_⟩, ?_, ?_, subset_union_left⟩
  · rintro V (⟨hVU, -⟩ | ⟨G, ⟨hGH, hGW⟩, rfl⟩)
    · exact ⟨hU_cell.isOpen hVU, hU_cell.nonempty hVU⟩
    · exact ⟨(hH_cell.isOpen hGH).inter (hU_cell.isOpen hWU), hGW⟩
  · intro V₁ hV₁ V₂ hV₂ hne
    rcases hV₁ with ⟨hV₁U, hV₁W⟩ | ⟨G₁, ⟨hG₁H, hG₁W⟩, rfl⟩
    · rcases hV₂ with ⟨hV₂U, -⟩ | ⟨G₂, ⟨-, -⟩, rfl⟩
      · exact hU_cell.pairwiseDisjoint hV₁U hV₂U hne
      · have hdisj : Disjoint V₁ W :=
          hU_cell.pairwiseDisjoint hV₁U hWU (by simpa [mem_singleton_iff] using hV₁W)
        exact hdisj.mono_right inter_subset_right
    · rcases hV₂ with ⟨hV₂U, hV₂W⟩ | ⟨G₂, ⟨hG₂H, -⟩, rfl⟩
      · have hdisj : Disjoint W V₂ :=
          hU_cell.pairwiseDisjoint hWU hV₂U (by simpa [mem_singleton_iff, eq_comm] using hV₂W)
        exact hdisj.mono_left inter_subset_right
      · have hGne : G₁ ≠ G₂ := fun h ↦ hne (congrArg (· ∩ W) h)
        exact (hH_cell.pairwiseDisjoint hG₁H hG₂H hGne).mono inter_subset_left inter_subset_left
  · refine le_antisymm ?_ ?_
    · have hnew_le : #newPart ≤ μ₁ := mk_image_le.trans hW_card.le
      have hold_le : #(U \ {W} : Set (Set X)) ≤ μ₀ :=
        (mk_le_mk_of_subset sdiff_subset).trans hU_card.le
      calc
        #U' ≤ #(U \ {W} : Set (Set X)) + #newPart := mk_union_le _ _
        _ ≤ μ₀ + μ₁ := add_le_add hold_le hnew_le
        _ = μ₁ := Cardinal.add_eq_right hμ_unc.le hμ_lt.le
    · have hinj : InjOn (fun G : Set X ↦ G ∩ W) (part W) := by
        intro G₁ ⟨hG₁H, x, hxG₁, hxW⟩ G₂ ⟨hG₂H, _⟩ heq
        by_contra hne
        have hdisj : Disjoint G₁ G₂ := hH_cell.pairwiseDisjoint hG₁H hG₂H hne
        have hx2 : x ∈ G₂ ∩ W := by
          dsimp only at heq
          exact heq ▸ ⟨hxG₁, hxW⟩
        exact disjoint_left.mp hdisj hxG₁ hx2.1
      calc
        μ₁ = #(part W) := hW_card.symm
        _ = #newPart := (Cardinal.mk_image_eq_of_injOn _ _ hinj).symm
        _ ≤ #U' := mk_le_mk_of_subset subset_union_right
  · rw [dense_iff_inter_open]
    intro O hOopen hOne
    obtain ⟨x, hxO, hxU⟩ := hU_dense.inter_open_nonempty O hOopen hOne
    obtain ⟨V, hVU, hxV⟩ := mem_sUnion.mp hxU
    by_cases hVW : V = W
    · subst hVW
      obtain ⟨y, ⟨hyO, hyV⟩, hyH⟩ := hH_dense.inter_open_nonempty (O ∩ V)
        (hOopen.inter (hU_cell.isOpen hWU)) ⟨x, hxO, hxV⟩
      obtain ⟨G, hGH, hyG⟩ := mem_sUnion.mp hyH
      refine ⟨y, hyO, mem_sUnion.mpr ⟨G ∩ V, Or.inr ⟨G, ⟨hGH, ⟨y, hyG, hyV⟩⟩, rfl⟩, hyG, hyV⟩⟩
    · refine ⟨x, hxO, mem_sUnion.mpr ⟨V, Or.inl ⟨hVU, hVW⟩, hxV⟩⟩

private noncomputable def disjointSystemNext {X : Type u} [TopologicalSpace X]
    {μ : ℕ → Cardinal.{u}} (hμ_mono : StrictMono μ) (hμ_unc : ∀ n, Cardinal.aleph0 < μ n)
    (hμ_reg : ∀ n, (μ n).IsRegular)
    (H' : ∀ n : ℕ, {S : Set (Set X) // IsCellularFamily S ∧ #S = μ n ∧ Dense (⋃₀ S)})
    (n : ℕ) (U : {S : Set (Set X) // IsCellularFamily S ∧ #S = μ n ∧ Dense (⋃₀ S)}) :
    {p : Set X × {S : Set (Set X) // IsCellularFamily S ∧ #S = μ (n + 1) ∧ Dense (⋃₀ S)} //
      p.1 ∈ U.1 ∧ U.1 \ {p.1} ⊆ p.2.1} := by
  classical
  have hex := disjointSystem_step (hμ_mono (Nat.lt_succ_self n)) (hμ_unc (n + 1))
    (hμ_reg (n + 1)) U.2.1 U.2.2.1 U.2.2.2 (H' (n + 1)).2.1 (H' (n + 1)).2.2.1
    (H' (n + 1)).2.2.2
  let W : Set X := hex.choose
  have hW : W ∈ U.1 := hex.choose_spec.1
  let U' : Set (Set X) := hex.choose_spec.2.choose
  have hU' := hex.choose_spec.2.choose_spec
  exact ⟨(W, ⟨U', hU'.1, hU'.2.1, hU'.2.2.1⟩), hW, hU'.2.2.2⟩

private noncomputable def disjointSystemSeq {X : Type u} [TopologicalSpace X]
    {μ : ℕ → Cardinal.{u}} (hμ_mono : StrictMono μ) (hμ_unc : ∀ n, Cardinal.aleph0 < μ n)
    (hμ_reg : ∀ n, (μ n).IsRegular)
    (H' : ∀ n : ℕ, {S : Set (Set X) // IsCellularFamily S ∧ #S = μ n ∧ Dense (⋃₀ S)}) :
    ∀ n : ℕ, {S : Set (Set X) // IsCellularFamily S ∧ #S = μ n ∧ Dense (⋃₀ S)}
  | 0 => H' 0
  | n + 1 => (disjointSystemNext hμ_mono hμ_unc hμ_reg H' n
      (disjointSystemSeq hμ_mono hμ_unc hμ_reg H' n)).1.2

private lemma disjointSystemSeq_sdiff_subset {X : Type u} [TopologicalSpace X]
    {μ : ℕ → Cardinal.{u}} (hμ_mono : StrictMono μ) (hμ_unc : ∀ n, Cardinal.aleph0 < μ n)
    (hμ_reg : ∀ n, (μ n).IsRegular)
    (H' : ∀ n : ℕ, {S : Set (Set X) // IsCellularFamily S ∧ #S = μ n ∧ Dense (⋃₀ S)})
    (W : ℕ → Set X)
    (hW : W = fun n ↦ (disjointSystemNext hμ_mono hμ_unc hμ_reg H' n
      (disjointSystemSeq hμ_mono hμ_unc hμ_reg H' n)).1.1)
    {i j : ℕ} (hij : i ≤ j) :
    (disjointSystemSeq hμ_mono hμ_unc hμ_reg H' i).1 \ Set.range W ⊆
      (disjointSystemSeq hμ_mono hμ_unc hμ_reg H' j).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact sdiff_subset
  | succ d ih =>
    intro A hA
    have hAd := ih hA
    have hAne : A ≠ W (i + d) := fun h ↦ by
      have hmem : A ∈ Set.range W := ⟨i + d, h.symm⟩
      exact hA.2 hmem
    have hstep := (disjointSystemNext hμ_mono hμ_unc hμ_reg H' (i + d)
      (disjointSystemSeq hμ_mono hμ_unc hμ_reg H' (i + d))).2.2
    rw [hW] at hAne
    exact hstep ⟨hAd, hAne⟩

/-- If $\mathfrak{m} > \aleph_0$ and $(\mathcal{G}_n)_{n \in \mathbb{N}}$ is a sequence of
cellular families in a topological space $X$ with
$\sup_{n \in \mathbb{N}} \#\mathcal{G}_n = \mathfrak{m}$, then $X$ admits a cellular family
$\mathcal{C}$ of cardinality $\mathfrak{m}$. -/
theorem exists_isCellularFamily_card_eq_of_iSup_nat {X : Type u} [TopologicalSpace X]
    {m : Cardinal.{u}} (hm : Cardinal.aleph0 < m) {G : ℕ → Set (Set X)}
    (hG : ∀ n : ℕ, IsCellularFamily (G n)) (hsup : (⨆ n : ℕ, #(G n)) = m) :
    ∃ C : Set (Set X), IsCellularFamily C ∧ #C = m := by
  by_cases hcof : Cardinal.aleph0 < m.ord.cof
  · have h_ex : ∃ n : ℕ, m ≤ #(G n) := by
      by_contra! hlt
      have hsup_lt : (⨆ n : ℕ, #(G n)) < m :=
        Cardinal.lift_iSup_lt_of_lt_cof_ord (β := ℕ) (f := fun n ↦ #(G n))
          (by simpa [Cardinal.lift_aleph0] using hcof) hlt
      exact hsup_lt.ne hsup
    obtain ⟨n, hn⟩ := h_ex
    have hle : #(G n) ≤ m := hsup ▸ le_ciSup Cardinal.bddAbove_of_small n
    exact ⟨G n, hG n, le_antisymm hle hn⟩
  · push Not at hcof
    obtain ⟨μ, hμ_unc, hμ_reg, hμ_mono, hμ_lt, hμ_sup⟩ :=
      exists_strictMono_regular_succ_iSup_eq hm hcof
    have h_pick : ∀ n : ℕ, ∃ H : Set (Set X), IsCellularFamily H ∧ #H = μ n := by
      intro n
      have hlt : μ n < ⨆ k : ℕ, #(G k) := hsup.symm ▸ hμ_lt n
      obtain ⟨k, hk⟩ := (lt_ciSup_iff' Cardinal.bddAbove_of_small).mp hlt
      obtain ⟨H, hHG, hHcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hk.le
      exact ⟨H, (hG k).mono hHG, hHcard⟩
    choose H hH_cell hH_card using h_pick
    have h_dense : ∀ n : ℕ,
        ∃ H' : Set (Set X), IsCellularFamily H' ∧ #H' = μ n ∧ Dense (⋃₀ H') := fun n ↦ by
      obtain ⟨H', h1, h2, h3⟩ :=
        exists_dense_cellular_superset (hH_cell n) ((hμ_unc n).le.trans_eq (hH_card n).symm)
      exact ⟨H', h1, h2.trans (hH_card n), h3⟩
    choose H' hH'_cell hH'_card hH'_dense using h_dense
    let H'_sub : ∀ n : ℕ, {S : Set (Set X) // IsCellularFamily S ∧ #S = μ n ∧ Dense (⋃₀ S)} :=
      fun n ↦ ⟨H' n, hH'_cell n, hH'_card n, hH'_dense n⟩
    let U := disjointSystemSeq hμ_mono hμ_unc hμ_reg H'_sub
    let W : ℕ → Set X := fun n ↦ (disjointSystemNext hμ_mono hμ_unc hμ_reg H'_sub n (U n)).1.1
    let V : ℕ → Set (Set X) := fun n ↦ (U n).1 \ Set.range W
    let C : Set (Set X) := ⋃ n : ℕ, V n
    have hC_cell : IsCellularFamily C := by
      refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
      · intro A hA
        obtain ⟨n, hAn⟩ := mem_iUnion.mp hA
        exact ⟨(U n).2.1.isOpen hAn.1, (U n).2.1.nonempty hAn.1⟩
      · intro A hA B hB hne
        obtain ⟨i, hAi⟩ := mem_iUnion.mp hA
        obtain ⟨j, hBj⟩ := mem_iUnion.mp hB
        rcases le_total i j with hij | hji
        · have hAj := disjointSystemSeq_sdiff_subset hμ_mono hμ_unc hμ_reg H'_sub W rfl hij hAi
          exact (U j).2.1.pairwiseDisjoint hAj hBj.1 hne
        · have hBi := disjointSystemSeq_sdiff_subset hμ_mono hμ_unc hμ_reg H'_sub W rfl hji hBj
          exact (U i).2.1.pairwiseDisjoint hAi.1 hBi hne
    have hC_le : #C ≤ m := by
      have hcov : C = ⋃ n : ULift.{u} ℕ, V n.down := by
        ext A
        simp [C, ULift.exists]
      rw [hcov]
      calc
        #(⋃ n : ULift.{u} ℕ, V n.down) ≤ Cardinal.sum (fun n : ULift.{u} ℕ ↦ #↥(V n.down)) :=
          Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ ↦ m) :=
          Cardinal.sum_le_sum _ _ fun n ↦
            (mk_le_mk_of_subset sdiff_subset).trans ((U n.down).2.2.1.trans_le (hμ_lt n.down).le)
        _ = #(ULift.{u} ℕ) * m := Cardinal.sum_const' _ _
        _ = Cardinal.aleph0 * m := by rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
        _ = m := Cardinal.mul_eq_right hm.le hm.le Cardinal.aleph0_ne_zero
    have hm_le : m ≤ #C := by
      rw [← hμ_sup]
      refine ciSup_le' fun n ↦ ?_
      have hW_card : #(Set.range W) ≤ Cardinal.aleph0.{u} := by
        simpa [Cardinal.lift_aleph0] using
          Cardinal.lift_mk_le_lift_mk_of_surjective (rangeFactorization_surjective (f := W))
      have hsub : (U n).1 ⊆ V n ∪ Set.range W := fun A hA ↦
        (em (A ∈ Set.range W)).elim Or.inr fun hAnW ↦ Or.inl ⟨hA, hAnW⟩
      have hle_sum : μ n ≤ #↥(V n) + #↥(Set.range W) :=
        (U n).2.2.1.symm.trans_le ((mk_le_mk_of_subset hsub).trans (mk_union_le _ _))
      have hμ_le_V : μ n ≤ #↥(V n) := by
        by_contra! hlt
        have hlt_sum := Cardinal.add_lt_of_lt (hμ_unc n).le hlt (hW_card.trans_lt (hμ_unc n))
        exact hlt_sum.not_ge hle_sum
      exact hμ_le_V.trans (mk_le_mk_of_subset (subset_iUnion V n))
    exact ⟨C, hC_cell, le_antisymm hC_le hm_le⟩

/-- Concrete non-vacuity witness for `exists_isCellularFamily_card_eq_of_iSup_nat` on discrete
$\mathbb{R}$ (`WithTopology ℝ ⊥`): the singleton family has uncountable cardinality
$\#(\mathrm{WithTopology}\,\mathbb{R}\,\bot) > \aleph_0$ and realizes a cellular family of that
cardinality. -/
theorem exists_isCellularFamily_discrete_real_witness :
    Cardinal.aleph0 < #(WithTopology ℝ ⊥) ∧
      ∃ C : Set (Set (WithTopology ℝ ⊥)),
        IsCellularFamily C ∧ #C = #(WithTopology ℝ ⊥) := by
  have : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  have hcard : #(WithTopology ℝ ⊥) = Cardinal.continuum := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_congr (WithTopology.equiv ℝ (⊥ : TopologicalSpace ℝ))
  have hm : Cardinal.aleph0 < #(WithTopology ℝ ⊥) :=
    hcard.symm ▸ Cardinal.aleph0_lt_continuum
  let G : ℕ → Set (Set (WithTopology ℝ ⊥)) :=
    fun _ ↦ Set.range fun x : WithTopology ℝ ⊥ ↦ ({x} : Set (WithTopology ℝ ⊥))
  have hG_cell : ∀ n : ℕ, IsCellularFamily (G n) := fun _ ↦ by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨isOpen_discrete _, singleton_nonempty x⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      exact disjoint_singleton.mpr fun heq ↦ hne (congrArg singleton heq)
  have hG_card : ∀ n : ℕ, #(G n) = #(WithTopology ℝ ⊥) := fun _ ↦
    Cardinal.mk_range_eq _ singleton_injective
  have hsup : (⨆ n : ℕ, #(G n)) = #(WithTopology ℝ ⊥) := by
    simp [hG_card]
  exact ⟨hm, exists_isCellularFamily_card_eq_of_iSup_nat hm hG_cell hsup⟩

end Papers.arxiv_2406_05705
