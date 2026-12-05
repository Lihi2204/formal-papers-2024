module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Galliano, Ross J. Kang, "Largest
   component in Boolean sublattices", arXiv:2411.07985, https://arxiv.org/abs/2411.07985.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07985.Defs
public import PaperLib.Combinatorics.EdgeColoring.RainbowCyclePillar
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rainbow-Cycle Reduction and Alon–Bucić–Sauermann–Zakharov–Zamir Bounds

Formalization of Subsection 2.3 (`\label{sub:xistar}`) of Galliano and Kang,
*Largest component in Boolean sublattices* (`arXiv:2411.07985`).

## Main declarations

- `Papers.arxiv_2411_07985.madStar_nonneg`, `div_le_madStar`, `madStar_le`,
  `madStar_one_eq_zero`, `madStar_two_le_one`, `xiStar_nonneg`, `xiStarLe_nonneg`,
  `two_mul_bipartiteEdges_div_le_xiStarLe`, `bipartiteEdges_le_xiStarLe`,
  `xiStarLe_mono_right`, `xiStarLe_le_half_self`, `xiStarLe_le_four`:
  nonnegativity, monotonicity, and basic upper-bound APIs for `madStar`, `xiStar`, `xiStarLe`.
- `Papers.arxiv_2411_07985.xiStar_le_madStar`: Lemma `\ref{rainbow to lattice}`
  ($\xi^\star_n(t) \le \mathrm{D}^\star(t, \mathcal{O}^\star)$).
- `Papers.arxiv_2411_07985.xiStarLe_le_of_forall_madStar_le`, `xiStarLe_le_sup_madStar`:
  bounded-order transfer from `madStar` to `xiStarLe`.
- `Papers.arxiv_2411_07985.exists_const_madStar_le`, `exists_const_madStar_le_logb`,
  `madStar_isBigO`, `madStar_isBigO_logb`, `exists_const_xiStarLe_le`,
  `exists_const_xiStarLe_le_logb`, `xiStarLe_isBigO`, `xiStarLe_isBigO_logb`,
  `xiStarLe_comp_isBigO`, `xiStarLe_comp_isBigO_logb`:
  Theorem `\ref{Alon}` and its uniform $O(\log t \log \log t)$ consequence for `xiStarLe`.

## Source correspondence

Corresponds to `condsperner.tex` (`arXiv:2411.07985`, 17 March 2025), Subsection 2.3
(`\label{sub:xistar}`): Lemma `\ref{rainbow to lattice}` (`condsperner.tex:619-631`) and
Theorem `\ref{Alon}` (`condsperner.tex:641-644`, `653`).

## Formalization notes

None for Subsection 2.3 itself; see `README.md#formalization-notes` for `xiStar` vs
`xiStarLe`.
-/

public section

namespace Papers.arxiv_2411_07985

open Finset

/-! ### 1. Basic Bounds and Monotonicity for `madStar`, `xiStar`, and `xiStarLe` -/

section BasicBounds

private lemma card_edgeSet_le_mul_fin {t : ℕ} (G : SimpleGraph (Fin t)) [Fintype G.edgeSet] :
    Fintype.card G.edgeSet ≤ t * t := by
  let f : G.edgeSet → Fin t × Fin t := fun e ↦ e.1.out
  have hf : Function.Injective f := fun e₁ e₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    exact Subtype.ext (by rw [← Sym2.mk_fst_out_snd_out e₁.1,
      ← Sym2.mk_fst_out_snd_out e₂.1, h1, h2])
  simpa using Fintype.card_le_of_injective f hf

private lemma bddAbove_madStar_set (t : ℕ) :
    BddAbove {r : ℝ | ∃ (G : SimpleGraph (Fin t)) (c : G.EdgeLabeling (Fin (t * t))),
      G.IsProperEdgeColoring c ∧ ¬ PaperLib.SimpleGraph.HasRainbowCycle G c ∧
        r = (2 * (G.edgeSet.ncard : ℝ)) / (t : ℝ)} := by
  refine ⟨2 * (t : ℝ), ?_⟩
  rintro r ⟨G, _, _, _, rfl⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · classical
    let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    have hnc : G.edgeSet.ncard ≤ t * t := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; exact card_edgeSet_le_mul_fin G
    have hnc' : (G.edgeSet.ncard : ℝ) ≤ (t : ℝ) * (t : ℝ) := by exact_mod_cast hnc
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0))]; nlinarith

/-- `madStar t` is always nonnegative. -/
theorem madStar_nonneg (t : ℕ) : 0 ≤ madStar t := by
  rw [madStar_def]
  let c : (⊥ : SimpleGraph (Fin t)).EdgeLabeling (Fin (t * t)) :=
    fun e ↦ False.elim (by simpa using e.2)
  exact le_csSup (bddAbove_madStar_set t)
    ⟨⊥, c, SimpleGraph.isProperEdgeColoring_bot c,
      PaperLib.SimpleGraph.not_hasRainbowCycle_bot c, by simp⟩

/-- Any proper rainbow-cycle-free `Fin (t * t)`-edge-colored graph on `Fin t` witnesses a lower
bound on `madStar t`. -/
theorem div_le_madStar {t : ℕ} (G : SimpleGraph (Fin t))
    (c : G.EdgeLabeling (Fin (t * t))) (hc : G.IsProperEdgeColoring c)
    (hno : ¬ PaperLib.SimpleGraph.HasRainbowCycle G c) :
    (2 * (G.edgeSet.ncard : ℝ)) / (t : ℝ) ≤ madStar t :=
  madStar_def t ▸ le_csSup (bddAbove_madStar_set t) ⟨G, c, hc, hno, rfl⟩

/-- Universal upper bound principle for `madStar t`. -/
theorem madStar_le {t : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (G : SimpleGraph (Fin t)) (c : G.EdgeLabeling (Fin (t * t))),
      G.IsProperEdgeColoring c → ¬ PaperLib.SimpleGraph.HasRainbowCycle G c →
      (2 * (G.edgeSet.ncard : ℝ)) / (t : ℝ) ≤ B) :
    madStar t ≤ B := by
  rw [madStar_def]; refine Real.sSup_le ?_ hB
  rintro r ⟨G, c, hc, hno, rfl⟩; exact h G c hc hno

/-- On a single vertex, every simple graph is edgeless, so `madStar 1 = 0`. -/
theorem madStar_one_eq_zero : madStar 1 = 0 := by
  refine le_antisymm (madStar_le le_rfl fun G _ _ _ ↦ ?_) (madStar_nonneg 1)
  have hbot : G = ⊥ := by
    ext u v; exact ⟨fun hadj ↦ (G.ne_of_adj hadj (Subsingleton.elim u v)).elim, False.elim⟩
  rw [hbot]; simp

/-- On two vertices, every simple graph has at most one edge, so `madStar 2 ≤ 1`. -/
theorem madStar_two_le_one : madStar 2 ≤ 1 := by
  refine madStar_le zero_le_one fun G _ _ _ ↦ ?_
  have hsub : G.edgeSet ⊆ ({s((0 : Fin 2), (1 : Fin 2))} : Set (Sym2 (Fin 2))) := by
    intro x hx
    induction x using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj hx
      fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]
  have hnc : (G.edgeSet.ncard : ℝ) ≤ 1 := by
    exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  linarith

private lemma bipartiteEdges_le_card_mul {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    bipartiteEdges 𝒜 ℬ ≤ 𝒜.card * ℬ.card :=
  bipartiteEdges_def 𝒜 ℬ ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_product 𝒜 ℬ)

private lemma bddAbove_xiStar_set (n m : ℕ) :
    BddAbove {r : ℝ | ∃ (k : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))),
      k < n ∧ 𝒜 ⊆ Finset.univ.powersetCard k ∧ ℬ ⊆ Finset.univ.powersetCard (k + 1) ∧
        𝒜.card + ℬ.card = m ∧ 0 < m ∧ r = (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / (m : ℝ)} := by
  refine ⟨2 * (m : ℝ), ?_⟩
  rintro r ⟨_, 𝒜, ℬ, _, _, _, hsum, hm_pos, rfl⟩
  have hbe : (bipartiteEdges 𝒜 ℬ : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    exact_mod_cast (bipartiteEdges_le_card_mul 𝒜 ℬ).trans (Nat.mul_le_mul (by omega) (by omega))
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]; nlinarith

/-- `xiStar n m` is always nonnegative. -/
theorem xiStar_nonneg (n m : ℕ) : 0 ≤ xiStar n m := by
  rw [xiStar_def]; refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, _, _, _, rfl⟩; positivity

private lemma two_mul_bipartiteEdges_div_le_half {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n))) :
    (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / ((𝒜.card + ℬ.card : ℕ) : ℝ) ≤
      ((𝒜.card + ℬ.card : ℕ) : ℝ) / 2 := by
  rcases eq_or_ne (𝒜.card + ℬ.card) 0 with h0 | hne
  · simp [h0]
  · have hm_pos : (0 : ℝ) < ((𝒜.card + ℬ.card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hbe : (bipartiteEdges 𝒜 ℬ : ℝ) ≤ (𝒜.card : ℝ) * (ℬ.card : ℝ) := by
      exact_mod_cast bipartiteEdges_le_card_mul 𝒜 ℬ
    have ham : 4 * (𝒜.card : ℝ) * (ℬ.card : ℝ) ≤ ((𝒜.card + ℬ.card : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [sq_nonneg ((𝒜.card : ℝ) - (ℬ.card : ℝ))]
    rw [div_le_div_iff₀ hm_pos zero_lt_two]; nlinarith

private lemma bddAbove_xiStarLe_set (n t : ℕ) :
    BddAbove {r : ℝ | ∃ (k : ℕ) (𝒜 ℬ : Finset (Finset (Fin n))),
      k < n ∧ 𝒜 ⊆ Finset.univ.powersetCard k ∧ ℬ ⊆ Finset.univ.powersetCard (k + 1) ∧
        1 ≤ 𝒜.card + ℬ.card ∧ 𝒜.card + ℬ.card ≤ t ∧
        r = (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / ((𝒜.card + ℬ.card : ℕ) : ℝ)} := by
  refine ⟨(t : ℝ) / 2, ?_⟩
  rintro r ⟨_, 𝒜, ℬ, _, _, _, _, hmt, rfl⟩
  have hle : ((𝒜.card + ℬ.card : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
  exact (two_mul_bipartiteEdges_div_le_half 𝒜 ℬ).trans (by linarith)

/-- `xiStarLe n t` is always nonnegative. -/
theorem xiStarLe_nonneg (n t : ℕ) : 0 ≤ xiStarLe n t := by
  rw [xiStarLe_def]; refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, _, _, _, rfl⟩; positivity

/-- Normalized two-layer average degree is bounded above by `xiStarLe n t`. -/
theorem two_mul_bipartiteEdges_div_le_xiStarLe {n t k : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hk : k < n) (h𝒜 : 𝒜 ⊆ Finset.univ.powersetCard k)
    (hℬ : ℬ ⊆ Finset.univ.powersetCard (k + 1)) (ht : 𝒜.card + ℬ.card ≤ t) :
    (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / ((𝒜.card + ℬ.card : ℕ) : ℝ) ≤ xiStarLe n t := by
  rcases eq_or_ne (𝒜.card + ℬ.card) 0 with h0 | hne
  · simp [h0, xiStarLe_nonneg]
  · rw [xiStarLe_def]
    exact le_csSup (bddAbove_xiStarLe_set n t)
      ⟨k, 𝒜, ℬ, hk, h𝒜, hℬ, Nat.one_le_iff_ne_zero.mpr hne, ht, rfl⟩

/-- Upper bound on the number of comparable pairs between two consecutive layers via `xiStarLe`. -/
theorem bipartiteEdges_le_xiStarLe {n t k : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (hk : k < n) (h𝒜 : 𝒜 ⊆ Finset.univ.powersetCard k)
    (hℬ : ℬ ⊆ Finset.univ.powersetCard (k + 1)) (ht : 𝒜.card + ℬ.card ≤ t) :
    (bipartiteEdges 𝒜 ℬ : ℝ) ≤ ((𝒜.card + ℬ.card : ℕ) : ℝ) * xiStarLe n t / 2 := by
  rcases eq_or_ne (𝒜.card + ℬ.card) 0 with h0 | hne
  · have hbe0 : bipartiteEdges 𝒜 ℬ = 0 :=
      Nat.eq_zero_of_le_zero ((bipartiteEdges_le_card_mul 𝒜 ℬ).trans_eq (by
        have : 𝒜.card = 0 := by omega
        simp [this]))
    simp [h0, hbe0]
  · have hm_pos : (0 : ℝ) < ((𝒜.card + ℬ.card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hdiv := two_mul_bipartiteEdges_div_le_xiStarLe hk h𝒜 hℬ ht
    rw [div_le_iff₀ hm_pos] at hdiv; linarith

/-- Monotonicity of `xiStarLe n t` in `t`. -/
theorem xiStarLe_mono_right (n : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    xiStarLe n t₁ ≤ xiStarLe n t₂ := by
  rw [xiStarLe_def]; refine Real.sSup_le ?_ (xiStarLe_nonneg n t₂)
  rintro r ⟨k, 𝒜, ℬ, hk, h𝒜, hℬ, h1, h2, rfl⟩
  rw [xiStarLe_def]
  exact le_csSup (bddAbove_xiStarLe_set n t₂) ⟨k, 𝒜, ℬ, hk, h𝒜, hℬ, h1, h2.trans ht, rfl⟩

/-- Elementary bipartite bound `xiStarLe n t ≤ t / 2`. -/
theorem xiStarLe_le_half_self (n t : ℕ) : xiStarLe n t ≤ (t : ℝ) / 2 := by
  rw [xiStarLe_def]; refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨_, 𝒜, ℬ, _, _, _, _, hmt, rfl⟩
  have hle : ((𝒜.card + ℬ.card : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmt
  exact (two_mul_bipartiteEdges_div_le_half 𝒜 ℬ).trans (by linarith)

/-- For `t < 5`, `xiStarLe n t ≤ 4`. -/
theorem xiStarLe_le_four {n t : ℕ} (ht : t < 5) : xiStarLe n t ≤ 4 := by
  have ht' : (t : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ ht
  exact (xiStarLe_le_half_self n t).trans (by linarith)

end BasicBounds

/-! ### 2. Rainbow-Cycle Reduction (`\label{rainbow to lattice}`) -/

section RainbowReduction

private lemma disjoint_powersetCard_succ {n k : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.univ.powersetCard k) (hℬ : ℬ ⊆ Finset.univ.powersetCard (k + 1)) :
    Disjoint 𝒜 ℬ := by
  rw [Finset.disjoint_left]; intro X hXA hXB
  have := (Finset.mem_powersetCard.mp (h𝒜 hXA)).2
  have := (Finset.mem_powersetCard.mp (hℬ hXB)).2; omega

private lemma mem_powersetCard_pair_of_subset {n k : ℕ} {𝒜 ℬ : Finset (Finset (Fin n))}
    (h𝒜 : 𝒜 ⊆ Finset.univ.powersetCard k) (hℬ : ℬ ⊆ Finset.univ.powersetCard (k + 1))
    {X Y : Finset (Fin n)} (hX : X ∈ 𝒜 ∪ ℬ) (hY : Y ∈ 𝒜 ∪ ℬ) (hne : X ≠ Y) (hXY : X ⊆ Y) :
    X ∈ 𝒜 ∧ Y ∈ ℬ ∧ (symmDiff X Y).card = 1 := by
  rcases Finset.mem_union.mp hX with hX𝒜 | hXℬ <;>
    rcases Finset.mem_union.mp hY with hY𝒜 | hYℬ
  · have := (Finset.mem_powersetCard.mp (h𝒜 hX𝒜)).2
    have := (Finset.mem_powersetCard.mp (h𝒜 hY𝒜)).2
    exact (hne (Finset.eq_of_subset_of_card_le hXY (by omega))).elim
  · have hkX := (Finset.mem_powersetCard.mp (h𝒜 hX𝒜)).2
    have hkY := (Finset.mem_powersetCard.mp (hℬ hYℬ)).2
    have hsym : symmDiff X Y = Y \ X := by
      ext a; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun ⟨haX, haY⟩ ↦ (haY (hXY haX)).elim) id, Or.inr⟩
    refine ⟨hX𝒜, hYℬ, ?_⟩
    rw [hsym, Finset.card_sdiff_of_subset hXY, hkX, hkY]; omega
  · have := (Finset.mem_powersetCard.mp (hℬ hXℬ)).2
    have := (Finset.mem_powersetCard.mp (h𝒜 hY𝒜)).2
    have := Finset.card_le_card hXY; omega
  · have := (Finset.mem_powersetCard.mp (hℬ hXℬ)).2
    have := (Finset.mem_powersetCard.mp (hℬ hYℬ)).2
    exact (hne (Finset.eq_of_subset_of_card_le hXY (by omega))).elim

private lemma symmDiff_trans_finset {α : Type*} [DecidableEq α] (A B C : Finset α) :
    symmDiff (symmDiff A B) (symmDiff B C) = symmDiff A C := by
  ext z; simp only [Finset.mem_symmDiff]; tauto

private lemma eq_of_symmDiff_eq_left {α : Type*} [DecidableEq α] {A B C : Finset α}
    (h : symmDiff A B = symmDiff A C) : B = C := by
  ext z; have hz := Finset.ext_iff.mp h z; simp only [Finset.mem_symmDiff] at hz; tauto

private lemma notMem_foldr_symmDiff {α : Type*} [DecidableEq α] {i : α} :
    ∀ {L : List (Finset α)}, (∀ S ∈ L, i ∉ S) → i ∉ L.foldr symmDiff ∅
  | [], _ => by simp
  | S :: L, h => by
    have hS : i ∉ S := h S List.mem_cons_self
    have hL : i ∉ L.foldr symmDiff ∅ :=
      notMem_foldr_symmDiff fun T hT ↦ h T (List.mem_cons_of_mem S hT)
    simp [Finset.mem_symmDiff, hS, hL]

/-- **Lemma `\ref{rainbow to lattice}`**: the two-layer extremal average degree `xiStar n t` is
bounded above by `madStar t`. Given two consecutive layers `𝒜`, `ℬ` of total size `t`, the
pullback comparability graph on `Fin t` colored by the unique element of the symmetric difference
is proper and rainbow-cycle-free. -/
theorem xiStar_le_madStar (n t : ℕ) : xiStar n t ≤ madStar t := by
  rw [xiStar_def]; refine Real.sSup_le ?_ (madStar_nonneg t)
  rintro r ⟨k, 𝒜, ℬ, _, h𝒜, hℬ, hcard_sum, _, rfl⟩
  classical
  have hdisj : Disjoint 𝒜 ℬ := disjoint_powersetCard_succ h𝒜 hℬ
  have he_card : Fintype.card ↥(𝒜 ∪ ℬ) = t := by
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hdisj, hcard_sum]
  let e : Fin t ≃ ↥(𝒜 ∪ ℬ) := (Fintype.equivFinOfCardEq he_card).symm
  let G : SimpleGraph (Fin t) := (compGraph (𝒜 ∪ ℬ)).comap e
  let EFin : Finset (Finset (Fin n) × Finset (Fin n)) := (𝒜 ×ˢ ℬ).filter fun p ↦ p.1 ⊆ p.2
  let φ : ↥EFin → G.edgeSet := fun ⟨⟨A, B⟩, hp⟩ ↦
    have hp' := Finset.mem_filter.mp hp
    have hAB := Finset.mem_product.mp hp'.1
    let u := e.symm ⟨A, Finset.mem_union_left ℬ hAB.1⟩
    let v := e.symm ⟨B, Finset.mem_union_right 𝒜 hAB.2⟩
    have hne : (e u : ↥(𝒜 ∪ ℬ)) ≠ e v := by
      simp only [u, v, Equiv.apply_symm_apply]
      intro heq
      have hA : A ∈ 𝒜 := hAB.1
      have hB : B ∈ ℬ := hAB.2
      have hAB_eq : A = B := congrArg Subtype.val heq
      exact Finset.disjoint_left.mp hdisj hA (hAB_eq ▸ hB)
    ⟨s(u, v), compGraph_adj_iff.mpr ⟨hne, Or.inl (by simp [u, v, hp'.2])⟩⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨A₁, B₁⟩, h₁⟩ ⟨⟨A₂, B₂⟩, h₂⟩ heq
    have h1' := Finset.mem_product.mp (Finset.mem_filter.mp h₁).1
    have h2' := Finset.mem_product.mp (Finset.mem_filter.mp h₂).1
    have hsym := congrArg Subtype.val heq
    change s(e.symm ⟨A₁, _⟩, e.symm ⟨B₁, _⟩) = s(e.symm ⟨A₂, _⟩, e.symm ⟨B₂, _⟩) at hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨hu, hv⟩ | ⟨hu, _⟩
    · exact Subtype.ext (Prod.ext (by simpa using congrArg (fun x ↦ (e x).1) hu)
        (by simpa using congrArg (fun x ↦ (e x).1) hv))
    · have hAB : A₁ = B₂ := by simpa using congrArg (fun x ↦ (e x).1) hu
      exact (Finset.disjoint_left.mp hdisj h1'.1 (hAB ▸ h2'.2)).elim
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    induction x using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hne, hsub | hsub⟩ := compGraph_adj_iff.mp hx
      · obtain ⟨hu𝒜, hvℬ, _⟩ := mem_powersetCard_pair_of_subset h𝒜 hℬ (e u).2 (e v).2
          (fun heq ↦ hne (Subtype.ext heq)) hsub
        exact ⟨⟨((e u).1, (e v).1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu𝒜, hvℬ⟩, hsub⟩⟩, Subtype.ext (by simp [φ])⟩
      · obtain ⟨hv𝒜, huℬ, _⟩ := mem_powersetCard_pair_of_subset h𝒜 hℬ (e v).2 (e u).2
          (fun heq ↦ hne (Subtype.ext heq.symm)) hsub
        exact ⟨⟨((e v).1, (e u).1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hv𝒜, huℬ⟩, hsub⟩⟩, Subtype.ext (by simp [φ, Sym2.eq_swap])⟩
  have hncard : G.edgeSet.ncard = bipartiteEdges 𝒜 ℬ := by
    rw [bipartiteEdges_def, ← Nat.card_coe_set_eq,
      ← Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have hsymm_card : ∀ {u v : Fin t}, G.Adj u v → (symmDiff (e u).1 (e v).1).card = 1 := by
    intro u v hadj
    obtain ⟨hne, hsub | hsub⟩ := compGraph_adj_iff.mp hadj
    · exact (mem_powersetCard_pair_of_subset h𝒜 hℬ (e u).2 (e v).2
        (fun heq ↦ hne (Subtype.ext heq)) hsub).2.2
    · rw [symmDiff_comm]
      exact (mem_powersetCard_pair_of_subset h𝒜 hℬ (e v).2 (e u).2
        (fun heq ↦ hne (Subtype.ext heq.symm)) hsub).2.2
  let dirColor : G.EdgeLabeling (Fin n) :=
    SimpleGraph.EdgeLabeling.mk (fun u v h ↦ (Finset.card_eq_one.mp (hsymm_card h)).choose)
      (fun u v h ↦ Finset.singleton_injective (((symmDiff_comm (e u).1 (e v).1).trans
        (Finset.card_eq_one.mp (hsymm_card h.symm)).choose_spec).symm.trans
        (Finset.card_eq_one.mp (hsymm_card h)).choose_spec))
  have hdir_sing : ∀ {u v : Fin t} (h : G.Adj u v),
      ({dirColor ⟨s(u, v), h⟩} : Finset (Fin n)) = symmDiff (e u).1 (e v).1 := by
    intro u v h
    change ({SimpleGraph.EdgeLabeling.get dirColor u v h} : Finset (Fin n)) = _
    rw [SimpleGraph.EdgeLabeling.get_mk]
    exact (Finset.card_eq_one.mp (hsymm_card h)).choose_spec.symm
  have hproper : G.IsProperEdgeColoring dirColor := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    have hs : symmDiff (e v).1 (e w₁).1 = symmDiff (e v).1 (e w₂).1 := by
      rw [← hdir_sing h₁, ← hdir_sing h₂, hcol]
    exact e.injective (Subtype.ext (eq_of_symmDiff_eq_left hs))
  have hwalk_symm : ∀ {u v : Fin t} (p : G.Walk u v),
      (p.edgeList.map fun x ↦ ({dirColor x} : Finset (Fin n))).foldr symmDiff ∅ =
        symmDiff (e u).1 (e v).1 := by
    intro u v p; induction p with
    | nil => simp [symmDiff_self]
    | @cons u w v h q ih =>
      simp only [SimpleGraph.Walk.edgeList_cons, List.map_cons, List.foldr_cons, ih, hdir_sing h]
      exact symmDiff_trans_finset (e u).1 (e w).1 (e v).1
  have hno_rc : ¬ PaperLib.SimpleGraph.HasRainbowCycle G dirColor := by
    rw [PaperLib.SimpleGraph.hasRainbowCycle_iff]
    rintro ⟨u, p, hpC, hpR⟩
    cases p with
    | nil => exact hpC.not_nil SimpleGraph.Walk.Nil.nil
    | @cons _ w _ h q =>
      let i : Fin n := dirColor ⟨s(u, w), h⟩
      have hnd := (SimpleGraph.Walk.isRainbow_cons h q dirColor).mp hpR
      have hnotmem_tail : i ∉
          (q.edgeList.map fun x ↦ ({dirColor x} : Finset (Fin n))).foldr symmDiff ∅ := by
        refine notMem_foldr_symmDiff fun S hS ↦ ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hS
        simp only [Finset.mem_singleton]
        exact fun heq ↦ hnd.1 (List.mem_map.mpr ⟨x, hx, heq.symm⟩)
      have hclosed : symmDiff ({i} : Finset (Fin n))
          ((q.edgeList.map fun x ↦ ({dirColor x} : Finset (Fin n))).foldr symmDiff ∅) = ∅ := by
        simpa [i, symmDiff_self] using hwalk_symm (SimpleGraph.Walk.cons h q)
      have hi_in : i ∈ symmDiff ({i} : Finset (Fin n))
          ((q.edgeList.map fun x ↦ ({dirColor x} : Finset (Fin n))).foldr symmDiff ∅) :=
        Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_singleton_self i, hnotmem_tail⟩)
      rw [hclosed] at hi_in; exact Finset.notMem_empty i hi_in
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype (Set.range dirColor) := (Set.finite_range dirColor).fintype
  let cRange : G.EdgeLabeling (Set.range dirColor) := fun x ↦ ⟨dirColor x, ⟨x, rfl⟩⟩
  have hproperRange : G.IsProperEdgeColoring cRange := fun _ _ hadj heq ↦
    hproper hadj (congrArg Subtype.val heq)
  have hrange_le : Fintype.card (Set.range dirColor) ≤ t * t :=
    (Fintype.card_range_le dirColor).trans (card_edgeSet_le_mul_fin G)
  let ψ : Set.range dirColor → Fin (t * t) :=
    Fin.castLE hrange_le ∘ Fintype.equivFin (Set.range dirColor)
  have hψ : Function.Injective ψ :=
    (Fin.castLE_injective hrange_le).comp (Fintype.equivFin (Set.range dirColor)).injective
  let c₂ : G.EdgeLabeling (Fin (t * t)) := cRange.compRight ψ
  have hno_rc₂ : ¬ PaperLib.SimpleGraph.HasRainbowCycle G c₂ := by
    rw [PaperLib.SimpleGraph.hasRainbowCycle_compRight_iff_of_injective hψ]
    exact fun hrc ↦ hno_rc (hrc.compRight_of_injective Subtype.val_injective)
  calc (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / (t : ℝ)
      = (2 * (G.edgeSet.ncard : ℝ)) / (t : ℝ) := by rw [hncard]
    _ ≤ madStar t := div_le_madStar G c₂ (hproperRange.compRight_of_injective hψ) hno_rc₂

/-- Transfer an upper bound on `madStar m` for all `1 ≤ m ≤ t` to `xiStarLe n t`. -/
theorem xiStarLe_le_of_forall_madStar_le {n t : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ m ∈ Finset.Icc 1 t, madStar m ≤ B) : xiStarLe n t ≤ B := by
  rw [xiStarLe_def]; refine Real.sSup_le ?_ hB
  rintro r ⟨k, 𝒜, ℬ, hk, h𝒜, hℬ, hm1, hmt, rfl⟩
  let m : ℕ := 𝒜.card + ℬ.card
  have hxi : (2 * (bipartiteEdges 𝒜 ℬ : ℝ)) / (m : ℝ) ≤ xiStar n m :=
    xiStar_def n m ▸ le_csSup (bddAbove_xiStar_set n m) ⟨k, 𝒜, ℬ, hk, h𝒜, hℬ, rfl, hm1, rfl⟩
  exact hxi.trans ((xiStar_le_madStar n m).trans (hbound m (Finset.mem_Icc.mpr ⟨hm1, hmt⟩)))

/-- Bounded-order reduction: `xiStarLe n t ≤ sSup (madStar '' Set.Icc 1 t)`. -/
theorem xiStarLe_le_sup_madStar (n t : ℕ) :
    xiStarLe n t ≤ sSup (madStar '' Set.Icc 1 t) := by
  have hfin : (madStar '' Set.Icc 1 t).Finite := (Set.finite_Icc 1 t).image madStar
  have hnn : 0 ≤ sSup (madStar '' Set.Icc 1 t) :=
    Real.sSup_nonneg fun _ ⟨m, _, hm⟩ ↦ hm ▸ madStar_nonneg m
  exact xiStarLe_le_of_forall_madStar_le hnn fun m hm ↦
    le_csSup hfin.bddAbove ⟨m, by simpa using hm, rfl⟩

end RainbowReduction

/-! ### 3. Alon–Bucić–Sauermann–Zakharov–Zamir Bounds (`\label{Alon}`) -/

section ABSZZBounds

private lemma exp_one_lt_three_local : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [show (1 / 6 : ℝ) = -(-(1 / 6 : ℝ)) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by positivity) (by norm_num; exact h1)
  have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := hpow
    _ ≤ (6 / 5 : ℝ) ^ 6 := by gcongr
    _ < 3 := by norm_num

private lemma one_lt_log_of_three_le {t : ℕ} (ht : 3 ≤ t) : 1 < Real.log (t : ℝ) :=
  (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (exp_one_lt_three_local.trans_le (by exact_mod_cast ht))

private lemma log_mul_log_log_pos {t : ℕ} (ht : 3 ≤ t) :
    0 < Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) :=
  mul_pos (zero_lt_one.trans (one_lt_log_of_three_le ht))
    (Real.log_pos (one_lt_log_of_three_le ht))

private lemma log_mul_log_log_mono {m t : ℕ} (hm : 3 ≤ m) (hmt : m ≤ t) :
    Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) ≤
      Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
  have hlog_pos : 0 < Real.log (m : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hm)
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (t : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hmt)
  exact mul_le_mul hlog_le (Real.log_le_log hlog_pos hlog_le)
    (Real.log_pos (one_lt_log_of_three_le hm)).le (hlog_pos.le.trans hlog_le)

private lemma one_lt_logb_two_of_three_le {t : ℕ} (ht : 3 ≤ t) : 1 < Real.logb 2 (t : ℝ) := by
  rw [Real.logb, one_lt_div (Real.log_pos one_lt_two)]
  exact Real.log_lt_log zero_lt_two (by linarith [show (3 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht])

private lemma logb_two_mul_logb_two_pos {t : ℕ} (ht : 3 ≤ t) :
    0 < Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ)) :=
  mul_pos (zero_lt_one.trans (one_lt_logb_two_of_three_le ht))
    (div_pos (Real.log_pos (one_lt_logb_two_of_three_le ht)) (Real.log_pos one_lt_two))

private lemma log_mul_log_log_le_logb_two {t : ℕ} (ht : 3 ≤ t) :
    Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) ≤
      Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ)) := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log (2 : ℝ) < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlogt_pos : 0 < Real.log (t : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le ht)
  have hlogb_pos : 0 < Real.logb 2 (t : ℝ) := zero_lt_one.trans (one_lt_logb_two_of_three_le ht)
  have hlogt_eq : Real.log (t : ℝ) = Real.log 2 * Real.logb 2 (t : ℝ) := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  have hll_le : Real.log (Real.log (t : ℝ)) ≤
      Real.log 2 * Real.logb 2 (Real.logb 2 (t : ℝ)) := by
    have hmul : Real.log (Real.log (t : ℝ)) =
        Real.log (Real.log 2) + Real.log (Real.logb 2 (t : ℝ)) := by
      rw [hlogt_eq, Real.log_mul hlog2_pos.ne' hlogb_pos.ne']
    have hneg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2_pos hlog2_lt_one
    have hdiv : Real.log (Real.logb 2 (t : ℝ)) =
        Real.log 2 * Real.logb 2 (Real.logb 2 (t : ℝ)) := by
      change _ = Real.log 2 * (Real.log (Real.logb 2 (t : ℝ)) / Real.log 2)
      rw [mul_div_cancel₀ _ hlog2_pos.ne']
    linarith
  have hsq_le : (Real.log 2) ^ 2 ≤ 1 := by nlinarith [hlog2_pos.le, hlog2_lt_one.le]
  calc Real.log (t : ℝ) * Real.log (Real.log (t : ℝ))
      ≤ (Real.log 2 * Real.logb 2 (t : ℝ)) *
          (Real.log 2 * Real.logb 2 (Real.logb 2 (t : ℝ))) := by
        rw [← hlogt_eq]; exact mul_le_mul_of_nonneg_left hll_le hlogt_pos.le
    _ = (Real.log 2) ^ 2 * (Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ))) := by ring
    _ ≤ 1 * (Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ))) :=
        mul_le_mul_of_nonneg_right hsq_le (logb_two_mul_logb_two_pos ht).le
    _ = Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ)) := one_mul _

private lemma isBigO_log_comp {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {t : ℕ → ℕ}
    (ht : ∀ᶠ n in Filter.atTop, 3 ≤ t n) {C : ℝ}
    (hbound : ∀ n, 3 ≤ t n →
      f n ≤ C * Real.log (t n : ℝ) * Real.log (Real.log (t n : ℝ))) :
    f =O[Filter.atTop] (fun n ↦ Real.log (t n : ℝ) * Real.log (Real.log (t n : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [ht] with n htn
  rw [Real.norm_of_nonneg (hf n), Real.norm_of_nonneg (log_mul_log_log_pos htn).le]
  simpa [mul_assoc] using hbound n htn

private lemma isBigO_logb_comp {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {t : ℕ → ℕ}
    (ht : ∀ᶠ n in Filter.atTop, 3 ≤ t n) {C : ℝ}
    (hbound : ∀ n, 3 ≤ t n →
      f n ≤ C * Real.logb 2 (t n : ℝ) * Real.logb 2 (Real.logb 2 (t n : ℝ))) :
    f =O[Filter.atTop]
      (fun n ↦ Real.logb 2 (t n : ℝ) * Real.logb 2 (Real.logb 2 (t n : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [ht] with n htn
  rw [Real.norm_of_nonneg (hf n), Real.norm_of_nonneg (logb_two_mul_logb_two_pos htn).le]
  simpa [mul_assoc] using hbound n htn

/-- **Theorem `\ref{Alon}` (explicit constant, natural log)**: there is a constant `C ≥ 1` such
that `madStar t ≤ C * Real.log t * Real.log (Real.log t)` for all `t ≥ 3`. -/
theorem exists_const_madStar_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃t : ℕ⦄, 3 ≤ t →
      madStar t ≤ C * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
  obtain ⟨c₀, hc₀, habszz⟩ := SimpleGraph.exists_abszz_hasRainbowCycle
  refine ⟨2 * c₀, by linarith, fun t ht ↦ ?_⟩
  have hB_nonneg : 0 ≤ 2 * c₀ * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
    rw [mul_assoc (2 * c₀)]; exact mul_nonneg (by linarith) (log_mul_log_log_pos ht).le
  refine madStar_le hB_nonneg fun G c hproper hno ↦ ?_
  have ht' : 3 ≤ Fintype.card (Fin t) := by simpa using ht
  have hlt : (G.edgeSet.ncard : ℝ) <
      c₀ * (t : ℝ) * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
    by_contra hge; push Not at hge
    exact hno (habszz ht' G c hproper (by simpa using hge))
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-- **Theorem `\ref{Alon}` (explicit constant, base-2 log)**: there is a constant `C ≥ 1` such
that `madStar t ≤ C * Real.logb 2 t * Real.logb 2 (Real.logb 2 t)` for all `t ≥ 3`. -/
theorem exists_const_madStar_le_logb :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃t : ℕ⦄, 3 ≤ t →
      madStar t ≤ C * Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ)) := by
  obtain ⟨C, hC1, hC⟩ := exists_const_madStar_le
  refine ⟨C, hC1, fun t ht ↦ (hC ht).trans ?_⟩
  rw [mul_assoc C (Real.log (t : ℝ)), mul_assoc C (Real.logb 2 (t : ℝ))]
  exact mul_le_mul_of_nonneg_left (log_mul_log_log_le_logb_two ht) (by linarith)

/-- **Theorem `\ref{Alon}` (`IsBigO`, natural log)**: `madStar t = O(log t * log (log t))`. -/
theorem madStar_isBigO :
    (fun t : ℕ ↦ madStar t) =O[Filter.atTop]
      (fun t : ℕ ↦ Real.log (t : ℝ) * Real.log (Real.log (t : ℝ))) :=
  let ⟨_, _, hC⟩ := exists_const_madStar_le
  isBigO_log_comp madStar_nonneg (Filter.eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩) fun _ h ↦ hC h

/-- **Theorem `\ref{Alon}` (`IsBigO`, base-2 log)**:
`madStar t = O(log₂ t * log₂ (log₂ t))`. -/
theorem madStar_isBigO_logb :
    (fun t : ℕ ↦ madStar t) =O[Filter.atTop]
      (fun t : ℕ ↦ Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ))) :=
  let ⟨_, _, hC⟩ := exists_const_madStar_le_logb
  isBigO_logb_comp madStar_nonneg (Filter.eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩) fun _ h ↦ hC h

/-- Uniform `O(log t * log (log t))` upper bound on `xiStarLe n t` for all `t ≥ 3`. -/
theorem exists_const_xiStarLe_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ}, 3 ≤ t →
      xiStarLe n t ≤ C * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_const_madStar_le
  let L₃ : ℝ := Real.log (3 : ℝ) * Real.log (Real.log (3 : ℝ))
  have hL₃_pos : 0 < L₃ := log_mul_log_log_pos le_rfl
  let C : ℝ := max C₀ (1 / L₃)
  have hC1 : 1 ≤ C := le_max_of_le_left hC₀1
  refine ⟨C, hC1, fun {n t} ht ↦ ?_⟩
  have hL₃_le : L₃ ≤ Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) :=
    log_mul_log_log_mono le_rfl ht
  have hB_nonneg : 0 ≤ C * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
    rw [mul_assoc C]; exact mul_nonneg (by linarith) (hL₃_pos.le.trans hL₃_le)
  refine xiStarLe_le_of_forall_madStar_le hB_nonneg fun m hm ↦ ?_
  obtain ⟨hm1, hmt⟩ := Finset.mem_Icc.mp hm
  by_cases hm3 : 3 ≤ m
  · have h1 : C₀ * Real.log (m : ℝ) * Real.log (Real.log (m : ℝ)) ≤
        C₀ * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
      rw [mul_assoc C₀, mul_assoc C₀]
      exact mul_le_mul_of_nonneg_left (log_mul_log_log_mono hm3 hmt) (by linarith)
    have h2 : C₀ * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) ≤
        C * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
      rw [mul_assoc C₀, mul_assoc C]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hL₃_pos.le.trans hL₃_le)
    exact (hC₀ hm3).trans (h1.trans h2)
  · have hmad_le_one : madStar m ≤ 1 := by
      rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
      · simp [madStar_one_eq_zero]
      · exact madStar_two_le_one
    have hone_le : 1 ≤ C * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
      calc (1 : ℝ) = (1 / L₃) * L₃ := by field_simp
        _ ≤ C * L₃ := mul_le_mul_of_nonneg_right (le_max_right _ _) hL₃_pos.le
        _ ≤ C * (Real.log (t : ℝ) * Real.log (Real.log (t : ℝ))) :=
          mul_le_mul_of_nonneg_left hL₃_le (by linarith)
        _ = C * Real.log (t : ℝ) * Real.log (Real.log (t : ℝ)) := by ring
    exact hmad_le_one.trans hone_le

/-- Uniform `O(log₂ t * log₂ (log₂ t))` upper bound on `xiStarLe n t` for all `t ≥ 3`. -/
theorem exists_const_xiStarLe_le_logb :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n t : ℕ}, 3 ≤ t →
      xiStarLe n t ≤ C * Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ)) := by
  obtain ⟨C, hC1, hC⟩ := exists_const_xiStarLe_le
  refine ⟨C, hC1, fun {n t} ht ↦ (hC ht).trans ?_⟩
  rw [mul_assoc C (Real.log (t : ℝ)), mul_assoc C (Real.logb 2 (t : ℝ))]
  exact mul_le_mul_of_nonneg_left (log_mul_log_log_le_logb_two ht) (by linarith)

/-- `xiStarLe n t = O(log t * log (log t))` as `t → ∞` for any fixed `n`. -/
theorem xiStarLe_isBigO (n : ℕ) :
    (fun t : ℕ ↦ xiStarLe n t) =O[Filter.atTop]
      (fun t : ℕ ↦ Real.log (t : ℝ) * Real.log (Real.log (t : ℝ))) :=
  let ⟨_, _, hC⟩ := exists_const_xiStarLe_le
  isBigO_log_comp (xiStarLe_nonneg n) (Filter.eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩)
    fun _ h ↦ hC h

/-- `xiStarLe n t = O(log₂ t * log₂ (log₂ t))` as `t → ∞` for any fixed `n`. -/
theorem xiStarLe_isBigO_logb (n : ℕ) :
    (fun t : ℕ ↦ xiStarLe n t) =O[Filter.atTop]
      (fun t : ℕ ↦ Real.logb 2 (t : ℝ) * Real.logb 2 (Real.logb 2 (t : ℝ))) :=
  let ⟨_, _, hC⟩ := exists_const_xiStarLe_le_logb
  isBigO_logb_comp (xiStarLe_nonneg n) (Filter.eventually_atTop.mpr ⟨3, fun _ h ↦ h⟩)
    fun _ h ↦ hC h

/-- For any `t : ℕ → ℕ` with `t n → ∞`, `xiStarLe n (t n) = O(log (t n) * log (log (t n)))`. -/
theorem xiStarLe_comp_isBigO {t : ℕ → ℕ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
    (fun n : ℕ ↦ xiStarLe n (t n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log (t n : ℝ) * Real.log (Real.log (t n : ℝ))) :=
  let ⟨_, _, hC⟩ := exists_const_xiStarLe_le
  isBigO_log_comp (fun n ↦ xiStarLe_nonneg n (t n)) (ht.eventually_ge_atTop 3) fun _ h ↦ hC h

/-- For any `t : ℕ → ℕ` with `t n → ∞`, `xiStarLe n (t n) = O(log₂ (t n) * log₂ (log₂ (t n)))`.
-/
theorem xiStarLe_comp_isBigO_logb {t : ℕ → ℕ}
    (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
    (fun n : ℕ ↦ xiStarLe n (t n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.logb 2 (t n : ℝ) * Real.logb 2 (Real.logb 2 (t n : ℝ))) :=
  let ⟨_, _, hC⟩ := exists_const_xiStarLe_le_logb
  isBigO_logb_comp (fun n ↦ xiStarLe_nonneg n (t n)) (ht.eventually_ge_atTop 3) fun _ h ↦ hC h

end ABSZZBounds

end Papers.arxiv_2411_07985
