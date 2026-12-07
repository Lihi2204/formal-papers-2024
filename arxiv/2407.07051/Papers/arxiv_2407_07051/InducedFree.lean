module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.GraphPoly
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Induced-Subgraph-Free Bounds and Hereditary Properties (Appendix B & Section 4.1)

This module formalizes Appendix B (`thm:Fcopies`, `card_inducedFree_le_pow`) and the resulting
support upper bound for non-trivial hereditary graph properties (`thm:promel-steger`,
`hereditary_supp_le_pow`) in Curticapean and Neuen (`arXiv:2407.07051v3`).
-/

public section

namespace Papers.arxiv_2407_07051

open Finset SimpleGraph Cslib.BitString
open scoped BigOperators

/-! ### Appendix B: Few Graphs Avoid a Fixed Induced Subgraph (`thm:Fcopies`) -/

section InducedSubgraphFree

/-- `H` contains `t` vertex-disjoint induced copies of `F`. -/
def HasDisjointInducedCopies {b k : ℕ} (F : SimpleGraph (Fin b)) (H : SimpleGraph (Fin k))
    (t : ℕ) : Prop :=
  ∃ φ : Fin t × Fin b ↪ Fin k,
    ∀ (i : Fin t) (x y : Fin b), H.Adj (φ (i, x)) (φ (i, y)) ↔ F.Adj x y

theorem hasDisjointInducedCopies_one_iff {b k : ℕ} {F : SimpleGraph (Fin b)}
    {H : SimpleGraph (Fin k)} :
    HasDisjointInducedCopies F H 1 ↔ HasInducedCopy F H := by
  rw [hasInducedCopy_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨⟨⟨fun x => φ (0, x), fun x y hxy => by
      have := φ.injective hxy
      exact congrArg Prod.snd this⟩, fun {x y} => hφ 0 x y⟩⟩
  · rintro ⟨e⟩
    refine ⟨⟨fun p => e p.2, fun p₁ p₂ h => ?_⟩, fun _ x y => e.map_rel_iff⟩
    exact Prod.ext (Subsingleton.elim p₁.1 p₂.1) (e.injective h)

theorem HasDisjointInducedCopies.mono_count {b k t₁ t₂ : ℕ} {F : SimpleGraph (Fin b)}
    {H : SimpleGraph (Fin k)} (hle : t₁ ≤ t₂) (h : HasDisjointInducedCopies F H t₂) :
    HasDisjointInducedCopies F H t₁ := by
  rcases h with ⟨φ, hφ⟩
  let emb : Fin t₁ × Fin b ↪ Fin t₂ × Fin b :=
    ⟨fun p => (Fin.castLE hle p.1, p.2), fun p₁ p₂ hEq => by
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext (Fin.castLE_injective hle h1) h2⟩
  exact ⟨emb.trans φ, fun i x y => hφ (Fin.castLE hle i) x y⟩

/-- Fraction of labeled `k`-vertex graphs containing `t` vertex-disjoint induced copies of `F`. -/
private noncomputable def copyFrac {b : ℕ} (k t : ℕ) (F : SimpleGraph (Fin b)) : ℝ := by
  classical
  exact ((Finset.univ.filter fun a : EdgeIdx k → Bool =>
    HasDisjointInducedCopies F (graphOfBits a) t).card : ℝ) / (2 : ℝ) ^ (k.choose 2)

private theorem copyFrac_nonneg {b : ℕ} (k t : ℕ) (F : SimpleGraph (Fin b)) :
    0 ≤ copyFrac k t F := by
  classical
  unfold copyFrac
  positivity

private theorem copyFrac_le_one {b : ℕ} (k t : ℕ) (F : SimpleGraph (Fin b)) :
    copyFrac k t F ≤ 1 := by
  classical
  unfold copyFrac
  rw [div_le_one (by positivity)]
  have hle : (Finset.univ.filter fun a : EdgeIdx k → Bool =>
      HasDisjointInducedCopies F (graphOfBits a) t).card ≤
      (Finset.univ : Finset (EdgeIdx k → Bool)).card := Finset.card_le_univ _
  have hcard : (Finset.univ : Finset (EdgeIdx k → Bool)).card = 2 ^ (k.choose 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, card_edgeIdx]
  rw [hcard] at hle
  exact_mod_cast hle

private theorem copyFrac_one_vert {k t : ℕ} (ht : t ≤ k) (F : SimpleGraph (Fin 1)) :
    copyFrac k t F = 1 := by
  classical
  unfold copyFrac
  have hall : ∀ a : EdgeIdx k → Bool, HasDisjointInducedCopies F (graphOfBits a) t := by
    intro a
    refine ⟨⟨fun p => Fin.castLE ht p.1, fun p₁ p₂ hEq => ?_⟩, fun i x y => ?_⟩
    · exact Prod.ext (Fin.castLE_injective ht hEq) (Subsingleton.elim p₁.2 p₂.2)
    · have hxy : x = y := Subsingleton.elim x y
      subst hxy
      simp
  have hfilt : (Finset.univ.filter fun a : EdgeIdx k → Bool =>
      HasDisjointInducedCopies F (graphOfBits a) t) = Finset.univ :=
    Finset.filter_true_of_mem fun a _ => hall a
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, card_edgeIdx]
  push_cast
  exact div_self (by positivity)

/-- **Appendix B, Claim 3 (deterministic matching vs. empty `t × t` biclique)**:
In any bipartite relation `E : Fin (2 * t) → Fin (2 * t) → Prop`, either there exists a `t`-edge
matching or there exist `t`-element subsets `A, B ⊆ Fin (2 * t)` with no edge between `A` and
`B`. -/
private theorem bipartite_matching_or_empty_biclique {t : ℕ}
    (E : Fin (2 * t) → Fin (2 * t) → Prop) :
    (∃ (πL πR : Fin t ↪ Fin (2 * t)), ∀ r : Fin t, E (πL r) (πR r)) ∨
      ∃ A B : Finset (Fin (2 * t)), A.card = t ∧ B.card = t ∧ ∀ i ∈ A, ∀ j ∈ B, ¬E i j := by
  classical
  let IsMatching (M : Finset (Fin (2 * t) × Fin (2 * t))) : Prop :=
    (∀ p ∈ M, E p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)
  let Matchings : Finset (Finset (Fin (2 * t) × Fin (2 * t))) :=
    Finset.univ.filter IsMatching
  have hMne : Matchings.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [IsMatching]⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image Matchings Finset.card hMne
  have hM : IsMatching M := (Finset.mem_filter.mp hM_mem).2
  by_cases hcard : t ≤ M.card
  · left
    obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq hcard
    let eM : Fin t ≃ M' := (Fintype.equivFinOfCardEq (by simpa using hM'card)).symm
    refine ⟨⟨fun r => (eM r).1.1, fun r₁ r₂ hEq => ?_⟩,
      ⟨fun r => (eM r).1.2, fun r₁ r₂ hEq => ?_⟩, fun r => hM.1 (eM r).1 (hM'sub (eM r).2)⟩
    · have hp : (eM r₁).1 = (eM r₂).1 :=
        hM.2.1 _ (hM'sub (eM r₁).2) _ (hM'sub (eM r₂).2) hEq
      exact eM.injective (Subtype.ext hp)
    · have hp : (eM r₁).1 = (eM r₂).1 :=
        hM.2.2 _ (hM'sub (eM r₁).2) _ (hM'sub (eM r₂).2) hEq
      exact eM.injective (Subtype.ext hp)
  · right
    let UL : Finset (Fin (2 * t)) := Finset.univ \ M.image Prod.fst
    let UR : Finset (Fin (2 * t)) := Finset.univ \ M.image Prod.snd
    have hUL_card : t ≤ UL.card := by
      have h1 : (M.image Prod.fst).card ≤ M.card := Finset.card_image_le
      have h2 : UL.card = 2 * t - (M.image Prod.fst).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hUR_card : t ≤ UR.card := by
      have h1 : (M.image Prod.snd).card ≤ M.card := Finset.card_image_le
      have h2 : UR.card = 2 * t - (M.image Prod.snd).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hUL_card
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hUR_card
    refine ⟨A, B, hAcard, hBcard, fun i hi j hj hij => ?_⟩
    have hi_not : i ∉ M.image Prod.fst := (Finset.mem_sdiff.mp (hAsub hi)).2
    have hj_not : j ∉ M.image Prod.snd := (Finset.mem_sdiff.mp (hBsub hj)).2
    have hij_not : (i, j) ∉ M := fun h => hi_not (Finset.mem_image.mpr ⟨(i, j), h, rfl⟩)
    let M2 := insert (i, j) M
    have hM2_match : IsMatching M2 := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpM
        · exact hij
        · exact hM.1 p hpM
      · intro p hp q hq hEq
        rcases Finset.mem_insert.mp hp with rfl | hpM <;>
          rcases Finset.mem_insert.mp hq with rfl | hqM
        · rfl
        · exact (hi_not (Finset.mem_image.mpr ⟨q, hqM, hEq.symm⟩)).elim
        · exact (hi_not (Finset.mem_image.mpr ⟨p, hpM, hEq⟩)).elim
        · exact hM.2.1 p hpM q hqM hEq
      · intro p hp q hq hEq
        rcases Finset.mem_insert.mp hp with rfl | hpM <;>
          rcases Finset.mem_insert.mp hq with rfl | hqM
        · rfl
        · exact (hj_not (Finset.mem_image.mpr ⟨q, hqM, hEq.symm⟩)).elim
        · exact (hj_not (Finset.mem_image.mpr ⟨p, hpM, hEq⟩)).elim
        · exact hM.2.2 p hpM q hqM hEq
    have hle := hM_max M2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM2_match⟩)
    rw [Finset.card_insert_of_notMem hij_not] at hle
    omega

/-- Counting cross-edge functions avoiding a fixed `t × t` block pattern: if `b` disjoint blocks of
size `d` sit inside a finite set `E`, the fraction of bitstrings `c : E → Bool` differing from a
target pattern on every block is `(1 - 2^(-d))^b`. -/
private theorem card_avoid_disjoint_blocks {E I J : Type*} [Fintype E] [DecidableEq E]
    [Fintype I] [Fintype J]
    (block : I × J ↪ E) (target : I × J → Bool) :
    ((Finset.univ.filter fun c : E → Bool =>
        ∀ i : I, ∃ j : J, c (block (i, j)) ≠ target (i, j)).card : ℝ) /
        (2 : ℝ) ^ (Fintype.card E) =
      (1 - (1 : ℝ) / (2 : ℝ) ^ (Fintype.card J)) ^ (Fintype.card I) := by
  classical
  let img : Finset E := Finset.univ.map block
  let rem : Finset E := Finset.univ \ img
  let splitEquiv : (E → Bool) ≃ ((I → J → Bool) × ({e : E // e ∈ rem} → Bool)) :=
    { toFun := fun c => (fun i j => c (block (i, j)), fun e => c e.1)
      invFun := fun ⟨f, g⟩ e =>
        if h : e ∈ img then
          let p := (Finset.mem_map.mp h).choose
          f p.1 p.2
        else g ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun c => by
        funext e
        by_cases h : e ∈ img
        · simp only [h, ↓reduceDIte]
          exact congrArg c (Finset.mem_map.mp h).choose_spec.2
        · simp [h]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · funext i j
          have hmem : block (i, j) ∈ img := Finset.mem_map.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
          simp only [hmem, ↓reduceDIte]
          have hEq : (Finset.mem_map.mp hmem).choose = (i, j) :=
            block.injective (Finset.mem_map.mp hmem).choose_spec.2
          rw [hEq]
        · funext ⟨e, he⟩
          have hnot : e ∉ img := (Finset.mem_sdiff.mp he).2
          simp [hnot] }
  have hcard_filt : (Finset.univ.filter fun c : E → Bool =>
        ∀ i : I, ∃ j : J, c (block (i, j)) ≠ target (i, j)).card =
      (Finset.univ.filter fun f : I → J → Bool =>
        ∀ i : I, ∃ j : J, f i j ≠ target (i, j)).card *
      (Finset.univ : Finset ({e : E // e ∈ rem} → Bool)).card := by
    rw [← Finset.card_product]
    refine Finset.card_nbij' splitEquiv splitEquiv.symm ?_ ?_ ?_ ?_
    · intro c hc
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩
      exact (Finset.mem_filter.mp hc).2
    · intro fg hfg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hf := (Finset.mem_filter.mp (Finset.mem_product.mp hfg).1).2
      intro i
      obtain ⟨j, hj⟩ := hf i
      refine ⟨j, ?_⟩
      have h1 := congrFun (congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply fg)) i) j
      dsimp only [splitEquiv, Equiv.coe_fn_mk] at h1
      rwa [h1]
    · intro c _; exact splitEquiv.symm_apply_apply c
    · intro fg _; exact splitEquiv.apply_symm_apply fg
  have hcard_I : (Finset.univ.filter fun f : I → J → Bool =>
        ∀ i : I, ∃ j : J, f i j ≠ target (i, j)).card =
      (2 ^ Fintype.card J - 1) ^ Fintype.card I := by
    let good (i : I) : Finset (J → Bool) :=
      Finset.univ.filter fun row => row ≠ fun j => target (i, j)
    have hpi : (Finset.univ.filter fun f : I → J → Bool =>
        ∀ i : I, ∃ j : J, f i j ≠ target (i, j)) = Fintype.piFinset good := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, good, ne_eq,
        funext_iff, not_forall]
    rw [hpi, Fintype.card_piFinset]
    have hgood_card (i : I) : (good i).card = 2 ^ Fintype.card J - 1 := by
      have h1 : good i = Finset.univ.erase (fun j => target (i, j)) := by
        ext row; simp [good]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool]
    simp [hgood_card]
  have hcard_rem : (Finset.univ : Finset ({e : E // e ∈ rem} → Bool)).card =
      2 ^ (Fintype.card E - Fintype.card I * Fintype.card J) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have himg_card : img.card = Fintype.card I * Fintype.card J := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_prod]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, himg_card]
  have hle_E : Fintype.card I * Fintype.card J ≤ Fintype.card E := by
    have := Finset.card_le_univ img
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod] at this
    exact this.trans_eq Finset.card_univ
  rw [hcard_filt, hcard_I, hcard_rem]
  have hpowE : (2 : ℝ) ^ Fintype.card E =
      ((2 : ℝ) ^ Fintype.card J) ^ Fintype.card I *
        (2 : ℝ) ^ (Fintype.card E - Fintype.card I * Fintype.card J) := by
    rw [← pow_mul, mul_comm (Fintype.card J), ← pow_add, Nat.add_sub_of_le hle_E]
  rw [hpowE]
  push_cast
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card E - Fintype.card I * Fintype.card J) := by
    positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Fintype.card J := by positivity
  rw [mul_div_mul_right _ _ hpos1.ne', ← div_pow]
  congr 1
  have h1le : (1 : ℕ) ≤ 2 ^ Fintype.card J := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_div, div_self hpos2.ne']

/-- **Appendix B, Claim 1 (`claim:Fcopies-induction`)**:
For every even `2 * b` (`b ≥ 1`), every `k'`, every `t ≥ 8 * 2^(b^2)`, and every `(2 * b)`-vertex
graph `F`, letting `β = 1 / (2 * 2^(b^2))`,
`copyFrac (2 * k') t F ≥ (min_{F'} copyFrac k' (2 * t) F')^2 * (1 - exp (-β * t^2))`. -/
private theorem copyFrac_double_step {b k' t : ℕ}
    (ht : 8 * 2 ^ (b * b) ≤ t) (F : SimpleGraph (Fin (2 * b))) (pHalf : ℝ)
    (hpHalf_nn : 0 ≤ pHalf)
    (hpHalf : ∀ F' : SimpleGraph (Fin b), pHalf ≤ copyFrac k' (2 * t) F') :
    pHalf ^ 2 * (1 - Real.exp (-((1 : ℝ) / (2 * (2 : ℝ) ^ (b * b))) * (t : ℝ) ^ 2)) ≤
      copyFrac (2 * k') t F := by
  classical
  -- Restrict `F` to its left half `F_L` and right half `F_R`.
  let embFL : Fin b ↪ Fin (2 * b) :=
    ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embFR : Fin b ↪ Fin (2 * b) :=
    ⟨fun i => ⟨b + i.1, by omega⟩, fun _ _ h => Fin.ext (by
      have hval := congrArg Fin.val h; dsimp only at hval; omega)⟩
  let FL : SimpleGraph (Fin b) := F.comap embFL
  let FR : SimpleGraph (Fin b) := F.comap embFR
  -- Partition `EdgeIdx (2 * k')` into `EdgeIdx k' ⊕ EdgeIdx k' ⊕ (Fin k' × Fin k')`.
  let embHL : Fin k' ↪ Fin (2 * k') :=
    ⟨fun i => ⟨i.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embHR : Fin k' ↪ Fin (2 * k') :=
    ⟨fun i => ⟨k' + i.1, by omega⟩, fun _ _ h => Fin.ext (by
      have hval := congrArg Fin.val h; dsimp only at hval; omega)⟩
  have hembHL_val (i : Fin k') : (embHL i).1 = i.1 := rfl
  have hembHR_val (i : Fin k') : (embHR i).1 = k' + i.1 := rfl
  have hembHL_ne_HR (u v : Fin k') : embHL u ≠ embHR v := fun h => by
    have hval := congrArg Fin.val h
    rw [hembHL_val, hembHR_val] at hval; omega
  let edgeSplitFn : (EdgeIdx k' ⊕ EdgeIdx k') ⊕ (Fin k' × Fin k') → EdgeIdx (2 * k')
    | Sum.inl (Sum.inl ⟨e, he⟩) =>
      ⟨Sym2.map embHL e, by
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
          simpa [Sym2.mk_isDiag_iff] using embHL.injective.ne huv⟩
    | Sum.inl (Sum.inr ⟨e, he⟩) =>
      ⟨Sym2.map embHR e, by
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
          simpa [Sym2.mk_isDiag_iff] using embHR.injective.ne huv⟩
    | Sum.inr (u, v) =>
      ⟨s(embHL u, embHR v), by
        rw [Sym2.mk_isDiag_iff]
        exact hembHL_ne_HR u v⟩
  have hedgeSplit_bij : Function.Bijective edgeSplitFn := by
    constructor
    · intro x y hxy
      have hval : (edgeSplitFn x).1 = (edgeSplitFn y).1 := congrArg Subtype.val hxy
      rcases x with (⟨e₁, he₁⟩ | ⟨e₁, he₁⟩) | ⟨u₁, v₁⟩ <;>
        rcases y with (⟨e₂, he₂⟩ | ⟨e₂, he₂⟩) | ⟨u₂, v₂⟩
      · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        simp only [edgeSplitFn, Sym2.map_mk] at hval
        apply congrArg (Sum.inl ∘ Sum.inl); apply Subtype.ext; dsimp only
        rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [embHL.injective h1, embHL.injective h2]
        · rw [embHL.injective h1, embHL.injective h2, Sym2.eq_swap]
      · exfalso
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        simp only [edgeSplitFn, Sym2.map_mk] at hval
        rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hembHL_ne_HR _ _ h1
        · exact hembHL_ne_HR _ _ h1
      · exfalso
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        simp only [edgeSplitFn, Sym2.map_mk] at hval
        rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hembHL_ne_HR _ _ h2
        · exact hembHL_ne_HR _ _ h1
      · exfalso
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        simp only [edgeSplitFn, Sym2.map_mk] at hval
        rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hembHL_ne_HR _ _ h1.symm
        · exact hembHL_ne_HR _ _ h1.symm
      · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        simp only [edgeSplitFn, Sym2.map_mk] at hval
        apply congrArg (Sum.inl ∘ Sum.inr); apply Subtype.ext; dsimp only
        rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [embHR.injective h1, embHR.injective h2]
        · rw [embHR.injective h1, embHR.injective h2, Sym2.eq_swap]
      · exfalso
        induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        simp only [edgeSplitFn, Sym2.map_mk] at hval
        rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hembHL_ne_HR _ _ h1.symm
        · exact hembHL_ne_HR _ _ h2.symm
      · exfalso
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        simp only [edgeSplitFn, Sym2.map_mk] at hval
        rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hembHL_ne_HR _ _ h2.symm
        · exact hembHL_ne_HR _ _ h2.symm
      · exfalso
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        simp only [edgeSplitFn, Sym2.map_mk] at hval
        rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hembHL_ne_HR _ _ h1
        · exact hembHL_ne_HR _ _ h1
      · simp only [edgeSplitFn] at hval
        rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, _⟩
        · rw [embHL.injective h1, embHR.injective h2]
        · exact absurd h1 (hembHL_ne_HR _ _)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
        by_cases hu : u.1 < k' <;> by_cases hv : v.1 < k'
        · refine ⟨Sum.inl (Sum.inl ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), ?_⟩), Subtype.ext ?_⟩
          · rw [Sym2.mk_isDiag_iff]
            intro h
            have hv' := congrArg Fin.val h; dsimp only at hv'
            exact huv (Fin.ext hv')
          · simp only [edgeSplitFn, Sym2.map_mk]
            congr 1
        · refine ⟨Sum.inr (⟨u.1, hu⟩, ⟨v.1 - k', by omega⟩), Subtype.ext ?_⟩
          simp only [edgeSplitFn]
          have hveq : embHR ⟨v.1 - k', by omega⟩ = v :=
            Fin.ext (by rw [hembHR_val]; dsimp only; omega)
          rw [hveq]; congr 1
        · refine ⟨Sum.inr (⟨v.1, hv⟩, ⟨u.1 - k', by omega⟩), Subtype.ext ?_⟩
          simp only [edgeSplitFn]
          have hueq : embHR ⟨u.1 - k', by omega⟩ = u :=
            Fin.ext (by rw [hembHR_val]; dsimp only; omega)
          have hveq : embHL ⟨v.1, hv⟩ = v := Fin.ext rfl
          rw [hueq, hveq, Sym2.eq_swap]
        · refine ⟨Sum.inl (Sum.inr ⟨s(⟨u.1 - k', by omega⟩, ⟨v.1 - k', by omega⟩), ?_⟩),
            Subtype.ext ?_⟩
          · rw [Sym2.mk_isDiag_iff]
            intro h
            have hv' := congrArg Fin.val h; dsimp only at hv'
            exact huv (Fin.ext (by omega))
          · simp only [edgeSplitFn, Sym2.map_mk]
            have hueq : embHR ⟨u.1 - k', by omega⟩ = u :=
              Fin.ext (by rw [hembHR_val]; dsimp only; omega)
            have hveq : embHR ⟨v.1 - k', by omega⟩ = v :=
              Fin.ext (by rw [hembHR_val]; dsimp only; omega)
            rw [hueq, hveq]
  let edgeSplit : (EdgeIdx k' ⊕ EdgeIdx k') ⊕ (Fin k' × Fin k') ≃ EdgeIdx (2 * k') :=
    Equiv.ofBijective edgeSplitFn hedgeSplit_bij
  let bitSplit : (EdgeIdx (2 * k') → Bool) ≃
      ((EdgeIdx k' → Bool) × (EdgeIdx k' → Bool)) × (Fin k' × Fin k' → Bool) :=
    { toFun := fun a =>
        ((fun e => a (edgeSplit (Sum.inl (Sum.inl e))),
          fun e => a (edgeSplit (Sum.inl (Sum.inr e)))),
         fun p => a (edgeSplit (Sum.inr p)))
      invFun := fun ⟨⟨aL, aR⟩, c⟩ e =>
        match edgeSplit.symm e with
        | Sum.inl (Sum.inl eL) => aL eL
        | Sum.inl (Sum.inr eR) => aR eR
        | Sum.inr p => c p
      left_inv := fun a => by
        funext e
        dsimp only
        cases h : edgeSplit.symm e with
        | inl s =>
          cases s with
          | inl eL =>
            have h1 : edgeSplit (Sum.inl (Sum.inl eL)) = e := by
              rw [← h, edgeSplit.apply_symm_apply]
            dsimp only; rw [h1]
          | inr eR =>
            have h1 : edgeSplit (Sum.inl (Sum.inr eR)) = e := by
              rw [← h, edgeSplit.apply_symm_apply]
            dsimp only; rw [h1]
        | inr p =>
          have h1 : edgeSplit (Sum.inr p) = e := by rw [← h, edgeSplit.apply_symm_apply]
          dsimp only; rw [h1]
      right_inv := fun ⟨⟨aL, aR⟩, c⟩ => by
        apply Prod.ext
        · apply Prod.ext <;> (funext e; simp)
        · funext p; simp }
  -- Cardinality relation: `(2 * k').choose 2 = 2 * k'.choose 2 + k' * k'`.
  have hchoose_eq : (2 * k').choose 2 = k'.choose 2 + k'.choose 2 + k' * k' := by
    have hc := Fintype.card_congr edgeSplit
    simp only [card_edgeIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
    omega
  -- Good left/right sets of bitstrings.
  let GL : Finset (EdgeIdx k' → Bool) :=
    Finset.univ.filter fun aL => HasDisjointInducedCopies FL (graphOfBits aL) (2 * t)
  let GR : Finset (EdgeIdx k' → Bool) :=
    Finset.univ.filter fun aR => HasDisjointInducedCopies FR (graphOfBits aR) (2 * t)
  -- For any `(aL, aR) ∈ GL × GR`, at least `(1 - exp(-β t^2)) * 2^(k'^2)` cross-edge patterns `c`
  -- produce `t` disjoint induced `F`-copies in `graphOfBits (bitSplit.symm ((aL, aR), c))`.
  let β : ℝ := (1 : ℝ) / (2 * (2 : ℝ) ^ (b * b))
  have hcross_bound (aL aR : EdgeIdx k' → Bool) (hL : aL ∈ GL) (hR : aR ∈ GR) :
      (1 - Real.exp (-β * (t : ℝ) ^ 2)) * (2 : ℝ) ^ (k' * k') ≤
        ((Finset.univ.filter fun c : Fin k' × Fin k' → Bool =>
          HasDisjointInducedCopies F (graphOfBits (bitSplit.symm ((aL, aR), c))) t).card : ℝ) := by
    obtain ⟨φL, hφL⟩ := (Finset.mem_filter.mp hL).2
    obtain ⟨φR, hφR⟩ := (Finset.mem_filter.mp hR).2
    let target (x : Fin b × Fin b) : Bool := decide (F.Adj (embFL x.1) (embFR x.2))
    let Xrel (c : Fin k' × Fin k' → Bool) (i j : Fin (2 * t)) : Prop :=
      ∀ x y : Fin b, c (φL (i, x), φR (j, y)) = target (x, y)
    -- Every `c` with a `t`-edge matching in `Xrel c` gives `t` disjoint induced `F`-copies.
    have hmatch_imp (c : Fin k' × Fin k' → Bool)
        (πL πR : Fin t ↪ Fin (2 * t)) (hπ : ∀ r : Fin t, Xrel c (πL r) (πR r)) :
        HasDisjointInducedCopies F (graphOfBits (bitSplit.symm ((aL, aR), c))) t := by
      let ψ : Fin t × Fin (2 * b) → Fin (2 * k') := fun p =>
        if h : p.2.1 < b then embHL (φL (πL p.1, ⟨p.2.1, h⟩))
        else embHR (φR (πR p.1, ⟨p.2.1 - b, by omega⟩))
      have hψ_inj : Function.Injective ψ := by
        rintro ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ hEq
        dsimp [ψ] at hEq
        split_ifs at hEq with h1 h2 h2
        · have h1' := φL.injective (embHL.injective hEq)
          exact Prod.ext (πL.injective (congrArg Prod.fst h1'))
            (Fin.ext (by simpa using congrArg Fin.val (congrArg Prod.snd h1')))
        · exact absurd hEq (hembHL_ne_HR _ _)
        · exact absurd hEq.symm (hembHL_ne_HR _ _)
        · have h2' := φR.injective (embHR.injective hEq)
          have hx_eq : x₁ = x₂ := Fin.ext (by
            have hval := congrArg Fin.val (congrArg Prod.snd h2'); dsimp only at hval; omega)
          exact Prod.ext (πR.injective (congrArg Prod.fst h2')) hx_eq
      have hadj_aL (u v : Fin k') :
          (graphOfBits (bitSplit.symm ((aL, aR), c))).Adj (embHL u) (embHL v) ↔
            (graphOfBits aL).Adj u v := by
        by_cases huv : u = v
        · subst huv; simp
        · have hne : embHL u ≠ embHL v := embHL.injective.ne huv
          have hed : ¬s(u, v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
          have hed' : ¬s(embHL u, embHL v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hne
          have hbit : bitSplit.symm ((aL, aR), c) ⟨s(embHL u, embHL v), hed'⟩ =
            aL ⟨s(u, v), hed⟩ := by
            have hsp : edgeSplit (Sum.inl (Sum.inl ⟨s(u, v), hed⟩)) = ⟨s(embHL u, embHL v), hed'⟩ :=
              Subtype.ext rfl
            rw [← hsp]
            simp [bitSplit]
          have hiff1 (b₀ : EdgeIdx (2 * k') → Bool) :
              (graphOfBits b₀).Adj (embHL u) (embHL v) ↔ b₀ ⟨s(embHL u, embHL v), hed'⟩ = true := by
            rw [graphOfBits_adj]
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coe_subtype, Subtype.exists]
            refine ⟨fun ⟨_, a, ha, hba, hae⟩ => ?_, fun h => ⟨hne, s(embHL u, embHL v), hed', h,
              rfl⟩⟩
            have hEq : (⟨a, ha⟩ : EdgeIdx (2 * k')) = ⟨s(embHL u, embHL v), hed'⟩ := Subtype.ext hae
            rwa [hEq] at hba
          have hiff2 : (graphOfBits aL).Adj u v ↔ aL ⟨s(u, v), hed⟩ = true := by
            rw [graphOfBits_adj]
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coe_subtype, Subtype.exists]
            refine ⟨fun ⟨_, a, ha, hba, hae⟩ => ?_, fun h => ⟨huv, s(u, v), hed, h, rfl⟩⟩
            have hEq : (⟨a, ha⟩ : EdgeIdx k') = ⟨s(u, v), hed⟩ := Subtype.ext hae
            rwa [hEq] at hba
          rw [hiff1, hiff2, hbit]
      have hadj_aR (u v : Fin k') :
          (graphOfBits (bitSplit.symm ((aL, aR), c))).Adj (embHR u) (embHR v) ↔
            (graphOfBits aR).Adj u v := by
        by_cases huv : u = v
        · subst huv; simp
        · have hne : embHR u ≠ embHR v := embHR.injective.ne huv
          have hed : ¬s(u, v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
          have hed' : ¬s(embHR u, embHR v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hne
          have hbit : bitSplit.symm ((aL, aR), c) ⟨s(embHR u, embHR v), hed'⟩ =
            aR ⟨s(u, v), hed⟩ := by
            have hsp : edgeSplit (Sum.inl (Sum.inr ⟨s(u, v), hed⟩)) = ⟨s(embHR u, embHR v), hed'⟩ :=
              Subtype.ext rfl
            rw [← hsp]
            simp [bitSplit]
          have hiff1 (b₀ : EdgeIdx (2 * k') → Bool) :
              (graphOfBits b₀).Adj (embHR u) (embHR v) ↔ b₀ ⟨s(embHR u, embHR v), hed'⟩ = true := by
            rw [graphOfBits_adj]
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coe_subtype, Subtype.exists]
            refine ⟨fun ⟨_, a, ha, hba, hae⟩ => ?_, fun h => ⟨hne, s(embHR u, embHR v), hed', h,
              rfl⟩⟩
            have hEq : (⟨a, ha⟩ : EdgeIdx (2 * k')) = ⟨s(embHR u, embHR v), hed'⟩ := Subtype.ext hae
            rwa [hEq] at hba
          have hiff2 : (graphOfBits aR).Adj u v ↔ aR ⟨s(u, v), hed⟩ = true := by
            rw [graphOfBits_adj]
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coe_subtype, Subtype.exists]
            refine ⟨fun ⟨_, a, ha, hba, hae⟩ => ?_, fun h => ⟨huv, s(u, v), hed, h, rfl⟩⟩
            have hEq : (⟨a, ha⟩ : EdgeIdx k') = ⟨s(u, v), hed⟩ := Subtype.ext hae
            rwa [hEq] at hba
          rw [hiff1, hiff2, hbit]
      have hadj_cross (u v : Fin k') :
          (graphOfBits (bitSplit.symm ((aL, aR), c))).Adj (embHL u) (embHR v) ↔
            c (u, v) = true := by
        have hne : embHL u ≠ embHR v := hembHL_ne_HR u v
        have hed' : ¬s(embHL u, embHR v).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hne
        have hbit : bitSplit.symm ((aL, aR), c) ⟨s(embHL u, embHR v), hed'⟩ = c (u, v) := by
          have hsp : edgeSplit (Sum.inr (u, v)) = ⟨s(embHL u, embHR v), hed'⟩ := Subtype.ext rfl
          rw [← hsp]; simp [bitSplit]
        rw [graphOfBits_adj]
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro ⟨_, a, ha, hba, hae⟩
          have : (⟨a, ha⟩ : EdgeIdx (2 * k')) = ⟨s(embHL u, embHR v), hed'⟩ := Subtype.ext hae
          rwa [this, hbit] at hba
        · intro hc
          exact ⟨hne, s(embHL u, embHR v), hed', by rwa [hbit], rfl⟩
      have hembFR_val (i : Fin b) : (embFR i).1 = b + i.1 := rfl
      refine ⟨⟨ψ, hψ_inj⟩, fun r x y => ?_⟩
      dsimp only [Function.Embedding.coeFn_mk, ψ]
      split_ifs with hx hy hy
      · rw [hadj_aL, hφL (πL r) ⟨x.1, hx⟩ ⟨y.1, hy⟩]
        rfl
      · rw [hadj_cross, hπ r ⟨x.1, hx⟩ ⟨y.1 - b, by omega⟩]
        simp only [target, decide_eq_true_eq]
        have hx' : embFL ⟨x.1, hx⟩ = x := Fin.ext rfl
        have hy' : embFR ⟨y.1 - b, by omega⟩ = y :=
          Fin.ext (by rw [hembFR_val]; dsimp only; omega)
        rw [hx', hy']
      · rw [SimpleGraph.adj_comm, hadj_cross, hπ r ⟨y.1, hy⟩ ⟨x.1 - b, by omega⟩]
        simp only [target, decide_eq_true_eq]
        have hy' : embFL ⟨y.1, hy⟩ = y := Fin.ext rfl
        have hx' : embFR ⟨x.1 - b, by omega⟩ = x :=
          Fin.ext (by rw [hembFR_val]; dsimp only; omega)
        rw [hx', hy', SimpleGraph.adj_comm]
      · rw [hadj_aR, hφR (πR r) ⟨x.1 - b, by omega⟩ ⟨y.1 - b, by omega⟩]
        change F.Adj (embFR ⟨x.1 - b, by omega⟩) (embFR ⟨y.1 - b, by omega⟩) ↔ F.Adj x y
        have hx' : embFR ⟨x.1 - b, by omega⟩ = x :=
          Fin.ext (by rw [hembFR_val]; dsimp only; omega)
        have hy' : embFR ⟨y.1 - b, by omega⟩ = y :=
          Fin.ext (by rw [hembFR_val]; dsimp only; omega)
        rw [hx', hy']
    -- Complement bound: bad `c` (no `t`-edge matching) is covered by `⋃_{A, B} Bad(A, B)`.
    let GoodC : Finset (Fin k' × Fin k' → Bool) :=
      Finset.univ.filter fun c =>
        HasDisjointInducedCopies F (graphOfBits (bitSplit.symm ((aL, aR), c))) t
    let BadC : Finset (Fin k' × Fin k' → Bool) := Finset.univ \ GoodC
    let Pairs := (Finset.univ : Finset (Fin (2 * t))).powersetCard t ×ˢ
      (Finset.univ : Finset (Fin (2 * t))).powersetCard t
    let BadAB (P : Finset (Fin (2 * t)) × Finset (Fin (2 * t))) :
        Finset (Fin k' × Fin k' → Bool) :=
      Finset.univ.filter fun c => ∀ i ∈ P.1, ∀ j ∈ P.2, ¬Xrel c i j
    have hBad_sub : BadC ⊆ Pairs.biUnion BadAB := by
      intro c hc
      have hnotGood : ¬HasDisjointInducedCopies F (graphOfBits (bitSplit.symm ((aL, aR), c))) t :=
        fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases bipartite_matching_or_empty_biclique (Xrel c) with ⟨πL, πR, hπ⟩ | ⟨A, B, hA, hB, hAB⟩
      · exact (hnotGood (hmatch_imp c πL πR hπ)).elim
      · exact Finset.mem_biUnion.mpr ⟨(A, B),
          Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB⟩⟩
    have hBadAB_frac (P : Finset (Fin (2 * t)) × Finset (Fin (2 * t))) (hP : P ∈ Pairs) :
        ((BadAB P).card : ℝ) / (2 : ℝ) ^ (k' * k') =
          (1 - (1 : ℝ) / (2 : ℝ) ^ (b * b)) ^ (t * t) := by
      have hA : P.1.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hP).1).2
      have hB : P.2.card = t := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hP).2).2
      let blk : (({i // i ∈ P.1} × {j // j ∈ P.2}) × (Fin b × Fin b)) ↪ (Fin k' × Fin k') :=
        { toFun := fun ⟨⟨i, j⟩, ⟨x, y⟩⟩ => (φL (i.1, x), φR (j.1, y))
          inj' := by
            rintro ⟨⟨i₁, j₁⟩, ⟨x₁, y₁⟩⟩ ⟨⟨i₂, j₂⟩, ⟨x₂, y₂⟩⟩ hEq
            have h1 := φL.injective (congrArg Prod.fst hEq)
            have h2 := φR.injective (congrArg Prod.snd hEq)
            have hi : i₁ = i₂ := Subtype.ext (congrArg Prod.fst h1)
            have hj : j₁ = j₂ := Subtype.ext (congrArg Prod.fst h2)
            have hx : x₁ = x₂ := congrArg Prod.snd h1
            have hy : y₁ = y₂ := congrArg Prod.snd h2
            exact Prod.ext (Prod.ext hi hj) (Prod.ext hx hy) }
      have hEq_set : BadAB P = Finset.univ.filter fun c : Fin k' × Fin k' → Bool =>
          ∀ p : {i // i ∈ P.1} × {j // j ∈ P.2},
            ∃ q : Fin b × Fin b, c (blk (p, q)) ≠ target q := by
        ext c
        simp only [BadAB, Finset.mem_filter, Finset.mem_univ, true_and, Xrel, blk]
        constructor
        · rintro h ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          have hnot := h i hi j hj
          push Not at hnot
          obtain ⟨x, y, hxy⟩ := hnot
          exact ⟨(x, y), hxy⟩
        · intro h i hi j hj hall
          obtain ⟨⟨x, y⟩, hxy⟩ := h (⟨i, hi⟩, ⟨j, hj⟩)
          exact hxy (hall x y)
      rw [hEq_set]
      have hcnt := card_avoid_disjoint_blocks blk (fun p => target p.2)
      have hE : Fintype.card (Fin k' × Fin k') = k' * k' := by simp
      have hI : Fintype.card ({i // i ∈ P.1} × {j // j ∈ P.2}) = t * t := by
        simp [hA, hB]
      have hJ : Fintype.card (Fin b × Fin b) = b * b := by simp
      rwa [hE, hI, hJ] at hcnt
    have hBadC_le : ((BadC.card : ℝ) / (2 : ℝ) ^ (k' * k')) ≤ Real.exp (-β * (t : ℝ) ^ 2) := by
      have hunion : (BadC.card : ℝ) ≤ ∑ P ∈ Pairs, ((BadAB P).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
      have hdiv : ((BadC.card : ℝ) / (2 : ℝ) ^ (k' * k')) ≤
          (Pairs.card : ℝ) * (1 - (1 : ℝ) / (2 : ℝ) ^ (b * b)) ^ (t * t) := by
        calc (BadC.card : ℝ) / (2 : ℝ) ^ (k' * k')
            ≤ (∑ P ∈ Pairs, ((BadAB P).card : ℝ)) / (2 : ℝ) ^ (k' * k') :=
              div_le_div_of_nonneg_right hunion (by positivity)
          _ = ∑ P ∈ Pairs, ((BadAB P).card : ℝ) / (2 : ℝ) ^ (k' * k') := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              simp_rw [← div_eq_mul_inv]
          _ = ∑ _P ∈ Pairs, (1 - (1 : ℝ) / (2 : ℝ) ^ (b * b)) ^ (t * t) :=
              Finset.sum_congr rfl fun P hP => hBadAB_frac P hP
          _ = (Pairs.card : ℝ) * (1 - (1 : ℝ) / (2 : ℝ) ^ (b * b)) ^ (t * t) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hPairs_le : (Pairs.card : ℝ) ≤ (2 : ℝ) ^ (4 * t) := by
        have hch : (2 * t).choose t ≤ 2 ^ (2 * t) := by
          have := Nat.sum_range_choose (2 * t)
          have hmem : t ∈ Finset.range (2 * t + 1) := Finset.mem_range.mpr (by omega)
          exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans_eq this
        have hPcard : Pairs.card = (2 * t).choose t * (2 * t).choose t := by
          simp [Pairs, Finset.card_product]
        have hnat : Pairs.card ≤ 2 ^ (4 * t) := by
          rw [hPcard]
          calc (2 * t).choose t * (2 * t).choose t
              ≤ 2 ^ (2 * t) * 2 ^ (2 * t) := Nat.mul_le_mul hch hch
            _ = 2 ^ (4 * t) := by rw [← pow_add]; congr 1; omega
        exact_mod_cast hnat
      -- Bound `2^(4t) * (1 - 2^(-b^2))^(t^2) ≤ exp (4 * t - 2^(-b^2) * t^2) ≤ exp (-β * t^2)`.
      let q : ℝ := (1 : ℝ) / (2 : ℝ) ^ (b * b)
      have hq_pos : 0 < q := by positivity
      have h1mq_nn : 0 ≤ 1 - q := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b * b) := one_le_pow₀ (by norm_num)
        have : q ≤ 1 := (div_le_one (by positivity)).mpr h1
        linarith
      have h1mq_exp : (1 - q) ^ (t * t) ≤ Real.exp (-(q * (t : ℝ) ^ 2)) := by
        calc (1 - q) ^ (t * t)
            ≤ (Real.exp (-q)) ^ (t * t) :=
              pow_le_pow_left₀ h1mq_nn (by linarith [Real.add_one_le_exp (-q)]) _
          _ = Real.exp ((t * t : ℕ) * (-q)) := (Real.exp_nat_mul (-q) (t * t)).symm
          _ = Real.exp (-(q * (t : ℝ) ^ 2)) := by congr 1; push_cast; ring
      have h2_exp : (2 : ℝ) ^ (4 * t) ≤ Real.exp (4 * (t : ℝ)) := by
        have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ (4 * t)
            ≤ (Real.exp 1) ^ (4 * t) := pow_le_pow_left₀ (by norm_num) h2le _
          _ = Real.exp ((4 * t : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 (4 * t)).symm
          _ = Real.exp (4 * (t : ℝ)) := by congr 1; push_cast; ring
      have hexp_le : 4 * (t : ℝ) - q * (t : ℝ) ^ 2 ≤ -β * (t : ℝ) ^ 2 := by
        have htR : (8 * (2 : ℝ) ^ (b * b)) ≤ (t : ℝ) := by exact_mod_cast ht
        have hqβ : q = 2 * β := by dsimp [q, β]; ring
        have h4le : 4 ≤ β * (t : ℝ) := by
          dsimp [β]
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          linarith
        have ht_nn : (0 : ℝ) ≤ (t : ℝ) := by positivity
        nlinarith
      calc (BadC.card : ℝ) / (2 : ℝ) ^ (k' * k')
          ≤ (Pairs.card : ℝ) * (1 - q) ^ (t * t) := hdiv
        _ ≤ (2 : ℝ) ^ (4 * t) * Real.exp (-(q * (t : ℝ) ^ 2)) :=
            mul_le_mul hPairs_le h1mq_exp (pow_nonneg h1mq_nn _) (by positivity)
        _ ≤ Real.exp (4 * (t : ℝ)) * Real.exp (-(q * (t : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right h2_exp (Real.exp_pos _).le
        _ = Real.exp (4 * (t : ℝ) - q * (t : ℝ) ^ 2) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-β * (t : ℝ) ^ 2) := Real.exp_le_exp.mpr hexp_le
    have hsum_card : GoodC.card + BadC.card = 2 ^ (k' * k') := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ GoodC)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
        Fintype.card_fin] at h1
      change BadC.card + GoodC.card = 2 ^ (k' * k') at h1
      omega
    have hsumR : (GoodC.card : ℝ) + (BadC.card : ℝ) = (2 : ℝ) ^ (k' * k') := by
      exact_mod_cast hsum_card
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k' * k') := by positivity
    rw [div_le_iff₀ hpos] at hBadC_le
    linarith
  -- Sum over `(aL, aR) ∈ GL × GR` and apply `bitSplit`.
  unfold copyFrac
  rw [hchoose_eq, pow_add, pow_add, ← sq]
  let GoodTotal : Finset (EdgeIdx (2 * k') → Bool) :=
    Finset.univ.filter fun a => HasDisjointInducedCopies F (graphOfBits a) t
  let Fiber (p : (EdgeIdx k' → Bool) × (EdgeIdx k' → Bool)) :
      Finset (Fin k' × Fin k' → Bool) :=
    Finset.univ.filter fun c =>
      HasDisjointInducedCopies F (graphOfBits (bitSplit.symm (p, c))) t
  have hcard_ge : ∑ p ∈ GL ×ˢ GR, (Fiber p).card ≤ GoodTotal.card := by
    let S := (GL ×ˢ GR).sigma Fiber
    have hcardS : S.card = ∑ p ∈ GL ×ˢ GR, (Fiber p).card := Finset.card_sigma _ _
    rw [← hcardS]
    refine Finset.card_le_card_of_injOn (fun x => bitSplit.symm (x.1, x.2)) ?_ ?_
    · intro x hx
      have h2 := (Finset.mem_sigma.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
    · intro x _ y _ hEq
      have hp := bitSplit.symm.injective hEq
      exact Sigma.ext (congrArg Prod.fst hp) (heq_of_eq (congrArg Prod.snd hp))
  have hsum_bound : ((GL.card : ℝ) * (GR.card : ℝ)) *
      ((1 - Real.exp (-β * (t : ℝ) ^ 2)) * (2 : ℝ) ^ (k' * k')) ≤ (GoodTotal.card : ℝ) := by
    calc ((GL.card : ℝ) * (GR.card : ℝ)) *
          ((1 - Real.exp (-β * (t : ℝ) ^ 2)) * (2 : ℝ) ^ (k' * k'))
        = ∑ _p ∈ GL ×ˢ GR, (1 - Real.exp (-β * (t : ℝ) ^ 2)) * (2 : ℝ) ^ (k' * k') := by
          rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ ∑ p ∈ GL ×ˢ GR, ((Fiber p).card : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact hcross_bound p.1 p.2 (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
      _ ≤ (GoodTotal.card : ℝ) := by exact_mod_cast hcard_ge
  have hGL : pHalf * (2 : ℝ) ^ (k'.choose 2) ≤ (GL.card : ℝ) := by
    have := hpHalf FL
    unfold copyFrac at this
    rwa [le_div_iff₀ (by positivity)] at this
  have hGR : pHalf * (2 : ℝ) ^ (k'.choose 2) ≤ (GR.card : ℝ) := by
    have := hpHalf FR
    unfold copyFrac at this
    rwa [le_div_iff₀ (by positivity)] at this
  have hprod : pHalf ^ 2 * ((2 : ℝ) ^ (k'.choose 2)) ^ 2 ≤ (GL.card : ℝ) * (GR.card : ℝ) := by
    have h := mul_le_mul hGL hGR (by positivity) (by positivity)
    linarith [show (pHalf * (2 : ℝ) ^ (k'.choose 2)) * (pHalf * (2 : ℝ) ^ (k'.choose 2)) =
      pHalf ^ 2 * ((2 : ℝ) ^ (k'.choose 2)) ^ 2 by ring]
  have hfactor_nn : 0 ≤ 1 - Real.exp (-β * (t : ℝ) ^ 2) := by
    have : -β * (t : ℝ) ^ 2 ≤ 0 := by
      have : 0 ≤ β * (t : ℝ) ^ 2 := by positivity
      linarith
    linarith [Real.exp_le_one_iff.mpr this]
  have hmul : (pHalf ^ 2 * ((2 : ℝ) ^ (k'.choose 2)) ^ 2) *
      ((1 - Real.exp (-β * (t : ℝ) ^ 2)) * (2 : ℝ) ^ (k' * k')) ≤ (GoodTotal.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hprod (by positivity)).trans hsum_bound
  have hgoal_eq : pHalf ^ 2 * (1 - Real.exp (-β * (t : ℝ) ^ 2)) ≤
      (GoodTotal.card : ℝ) / (((2 : ℝ) ^ (k'.choose 2)) ^ 2 * (2 : ℝ) ^ (k' * k')) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show pHalf ^ 2 * (1 - Real.exp (-β * (t : ℝ) ^ 2)) *
        (((2 : ℝ) ^ (k'.choose 2)) ^ 2 * (2 : ℝ) ^ (k' * k')) =
        (pHalf ^ 2 * ((2 : ℝ) ^ (k'.choose 2)) ^ 2) *
        ((1 - Real.exp (-β * (t : ℝ) ^ 2)) * (2 : ℝ) ^ (k' * k')) by ring]
  have hden : ((2 : ℝ) ^ (k'.choose 2)) ^ 2 * (2 : ℝ) ^ (k' * k') =
      (2 : ℝ) ^ (k'.choose 2) * (2 : ℝ) ^ (k'.choose 2) * (2 : ℝ) ^ (k' * k') := by ring
  have hβ_eq : β = 1 / (2 * (2 : ℝ) ^ (b ^ 2)) := by dsimp [β]; rw [sq]
  simpa only [GoodTotal, hden, hβ_eq] using hgoal_eq

/-- Induction on `s`: for `b = 2^s`, `k = 2^s * m`, and `t` with `2^s * t ≤ m` and
`8 * 2^(b^2) ≤ t`, every `b`-vertex graph `F` satisfies
`copyFrac k t F ≥ 1 - 2^s * exp (-β(b) * t^2)`. -/
private theorem copyFrac_pow_two_ind : ∀ s : ℕ, ∀ m t : ℕ,
    2 ^ s * t ≤ m → 8 * 2 ^ (2 ^ s * 2 ^ s) ≤ t →
    ∀ F : SimpleGraph (Fin (2 ^ s)),
      1 - (2 ^ s : ℝ) * Real.exp (-((1 : ℝ) / (2 * (2 : ℝ) ^ (2 ^ s * 2 ^ s))) * (t : ℝ) ^ 2) ≤
        copyFrac (2 ^ s * m) t F := by
  intro s
  induction s with
  | zero =>
    intro m t htm _ F
    simp only [pow_zero, one_mul] at htm ⊢
    rw [copyFrac_one_vert htm F]
    have : 0 ≤ Real.exp (-((1 : ℝ) / (2 * (2 : ℝ) ^ (1 * 1))) * (t : ℝ) ^ 2) := (Real.exp_pos _).le
    linarith
  | succ s ih =>
    intro m t htm ht F
    have hb_pos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    let b' : ℕ := 2 ^ s
    let βs : ℝ := (1 : ℝ) / (2 * (2 : ℝ) ^ (b' * b'))
    let βsucc : ℝ := (1 : ℝ) / (2 * (2 : ℝ) ^ ((2 * b') * (2 * b')))
    have hβ_le : βsucc ≤ βs := by
      dsimp [βs, βsucc]
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have htm' : 2 ^ s * (2 * t) ≤ m := by
      rw [pow_succ'] at htm; linarith
    have ht' : 8 * 2 ^ (2 ^ s * 2 ^ s) ≤ 2 * t := by
      have h1 : 2 ^ (2 ^ s * 2 ^ s) ≤ 2 ^ (2 ^ (s + 1) * 2 ^ (s + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num)
          (Nat.le_succ s)) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)))
      omega
    have ht_step : 8 * 2 ^ (b' * b') ≤ t := by
      have h1 : 2 ^ (b' * b') ≤ 2 ^ (2 ^ (s + 1) * 2 ^ (s + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num)
          (Nat.le_succ s)) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)))
      omega
    let E1 : ℝ := Real.exp (-βs * (t : ℝ) ^ 2)
    have hE1_pos : 0 < E1 := Real.exp_pos _
    have hE2_le : Real.exp (-βs * ((2 * t : ℕ) : ℝ) ^ 2) ≤ E1 := by
      apply Real.exp_le_exp.mpr
      have h4 : (t : ℝ) ^ 2 ≤ ((2 * t : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      have hβs_nn : 0 ≤ βs := by positivity
      nlinarith
    -- Define `pHalf = max 0 (1 - 2^s * E1)`.
    let pHalf : ℝ := max 0 (1 - (2 ^ s : ℝ) * E1)
    have hpHalf_bound (F' : SimpleGraph (Fin (2 ^ s))) :
        pHalf ≤ copyFrac (2 ^ s * m) (2 * t) F' := by
      apply max_le (copyFrac_nonneg _ _ _)
      have hih := ih m (2 * t) htm' ht' F'
      have hmul : (2 ^ s : ℝ) * Real.exp (-βs * ((2 * t : ℕ) : ℝ) ^ 2) ≤ (2 ^ s : ℝ) * E1 :=
        mul_le_mul_of_nonneg_left hE2_le (by positivity)
      linarith
    have hpow_eq : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
    have hstep := copyFrac_double_step (b := 2 ^ s) (k' := 2 ^ s * m) (t := t) ht_step
      (F.map (finCongr hpow_eq).toEmbedding) pHalf (le_max_left _ _) hpHalf_bound
    have hcopy_eq : copyFrac (2 * (2 ^ s * m)) t (F.map (finCongr hpow_eq).toEmbedding) =
        copyFrac (2 ^ (s + 1) * m) t F := by
      have hk_eq : 2 * (2 ^ s * m) = 2 ^ (s + 1) * m := by rw [pow_succ', mul_assoc]
      have heq_f : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (b₁ b₂ : ℕ) (hb : b₁ = b₂)
          (G₁ : SimpleGraph (Fin b₁)),
          copyFrac k₁ t G₁ = copyFrac k₂ t (G₁.map (finCongr hb).toEmbedding) := by
        rintro k₁ _ rfl b₁ _ rfl G₁
        have hmap : G₁.map (finCongr rfl).toEmbedding = G₁ := by ext u v; simp
        rw [hmap]
      exact (heq_f _ _ hk_eq.symm _ _ hpow_eq F).symm
    rw [hcopy_eq] at hstep
    -- Show `1 - 2^(s+1) * exp(-βsucc * t^2) ≤ pHalf^2 * (1 - E1)`.
    have hβsucc_eq : βsucc = (1 : ℝ) / (2 * (2 : ℝ) ^ (2 ^ (s + 1) * 2 ^ (s + 1))) := by
      dsimp [βsucc, b']; rw [pow_succ']
    have hE1_le : E1 ≤ Real.exp (-βsucc * (t : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [show (0 : ℝ) ≤ (t : ℝ) ^ 2 by positivity]
    by_cases hneg : 1 - (2 ^ s : ℝ) * E1 ≤ 0
    · have hge : 1 ≤ (2 ^ s : ℝ) * E1 := by linarith
      have hge2 : 1 ≤ (2 ^ (s + 1) : ℝ) * Real.exp (-βsucc * (t : ℝ) ^ 2) := by
        rw [pow_succ']
        have : (2 ^ s : ℝ) * E1 ≤ (2 ^ s : ℝ) * Real.exp (-βsucc * (t : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hE1_le (by positivity)
        linarith
      rw [← hβsucc_eq]
      exact le_trans (by linarith) (copyFrac_nonneg _ _ _)
    · push Not at hneg
      have hpHalf_eq : pHalf = 1 - (2 ^ s : ℝ) * E1 := max_eq_right hneg.le
      have h1m : 1 - ((2 * (2 ^ s : ℝ) + 1) * E1) ≤ pHalf ^ 2 * (1 - E1) := by
        rw [hpHalf_eq]
        have hsq : 1 - 2 * ((2 ^ s : ℝ) * E1) ≤ (1 - (2 ^ s : ℝ) * E1) ^ 2 := by
          nlinarith [sq_nonneg ((2 ^ s : ℝ) * E1)]
        have h1E : 0 ≤ 1 - E1 := by
          have h0 : 0 ≤ βs * (t : ℝ) ^ 2 := by positivity
          have hle0 : -βs * (t : ℝ) ^ 2 ≤ 0 := by linarith
          linarith [Real.exp_le_one_iff.mpr hle0]
        have hprod1 : (1 - 2 * ((2 ^ s : ℝ) * E1)) * (1 - E1) ≤
            (1 - (2 ^ s : ℝ) * E1) ^ 2 * (1 - E1) := mul_le_mul_of_nonneg_right hsq h1E
        have hnonneg : 0 ≤ 2 * ((2 ^ s : ℝ) * E1) * E1 := by positivity
        nlinarith
      -- Notice `2 * 2^s + 1 ≤ 2^(s+1) * ...` wait: `(2 * 2^s + 1) * E1 ≤ 2^(s+1) * exp(-βsucc *
      -- t^2)`!
      -- Check: `E1 = exp(-βs * t^2) ≤ (1/2) * exp(-βsucc * t^2)` because `βs - βsucc ≥ βs / 2` and
      -- `t ≥ 8 * 2^(b'^2)`!
      have hE1_half : 2 * E1 ≤ Real.exp (-βsucc * (t : ℝ) ^ 2) := by
        have hdiff : (1 : ℝ) ≤ (βs - βsucc) * (t : ℝ) ^ 2 := by
          have h4 : 4 * (2 : ℝ) ^ (b' * b') ≤ (2 : ℝ) ^ ((2 * b') * (2 * b')) := by
            have hpow_nat : b' * b' + 2 ≤ (2 * b') * (2 * b') := by
              have : 1 ≤ b' * b' := Nat.mul_pos hb_pos hb_pos
              nlinarith
            have : 2 ^ (b' * b' + 2) ≤ 2 ^ ((2 * b') * (2 * b')) :=
              Nat.pow_le_pow_right (by norm_num) hpow_nat
            have : 4 * 2 ^ (b' * b') ≤ 2 ^ ((2 * b') * (2 * b')) := by
              simpa [pow_add, mul_comm] using this
            exact_mod_cast this
          have hβdiff : βs / 2 ≤ βs - βsucc := by
            have hβ_quarter : βsucc ≤ βs / 4 := by
              dsimp [βs, βsucc]
              rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
              linarith
            linarith
          have htR : 8 * (2 : ℝ) ^ (b' * b') ≤ (t : ℝ) := by exact_mod_cast ht_step
          have h1 : 1 ≤ (βs / 2) * (t : ℝ) ^ 2 := by
            dsimp [βs]
            have ht2 : (2 : ℝ) ^ (b' * b') ≤ (t : ℝ) := by linarith
            have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b' * b') := one_le_pow₀ (by norm_num)
            rw [div_div, div_mul_eq_mul_div, one_le_div (by positivity)]
            nlinarith
          nlinarith
        have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc 2 * E1 ≤ Real.exp 1 * Real.exp (-βs * (t : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right h2le hE1_pos.le
          _ = Real.exp (1 - βs * (t : ℝ) ^ 2) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-βsucc * (t : ℝ) ^ 2) := Real.exp_le_exp.mpr (by linarith)
      have hfinal : (2 * (2 ^ s : ℝ) + 1) * E1 ≤
          (2 ^ (s + 1) : ℝ) * Real.exp (-βsucc * (t : ℝ) ^ 2) := by
        have h2s : (1 : ℝ) ≤ (2 ^ s : ℝ) := one_le_pow₀ (by norm_num)
        have hle1 : (2 * (2 ^ s : ℝ) + 1) * E1 ≤ (2 ^ (s + 1) : ℝ) * (2 * E1) := by
          rw [pow_succ']; nlinarith
        exact hle1.trans (mul_le_mul_of_nonneg_left hE1_half (by positivity))
      rw [← hβsucc_eq]
      exact le_trans (by linarith) (h1m.trans hstep)

/-- Restricting a `k`-vertex graph to its first `k' ≤ k` vertices never increases the fraction of
induced-`F`-free graphs. -/
private theorem copyFrac_mono_verts {b k' k : ℕ} (hle : k' ≤ k) (F : SimpleGraph (Fin b)) :
    copyFrac k' 1 F ≤ copyFrac k 1 F := by
  classical
  let emb : EdgeIdx k' ↪ EdgeIdx k :=
    { toFun := fun ⟨e, he⟩ =>
        ⟨Sym2.map (Fin.castLEEmb hle) e, by
          induction e using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
            simpa [Sym2.mk_isDiag_iff] using (Fin.castLE_injective hle).ne huv⟩
      inj' := fun ⟨e₁, _⟩ ⟨e₂, _⟩ h =>
        Subtype.ext (Sym2.map.injective (Fin.castLE_injective hle) (congrArg Subtype.val h)) }
  let img : Finset (EdgeIdx k) := Finset.univ.map emb
  let rem : Finset (EdgeIdx k) := Finset.univ \ img
  let split : (EdgeIdx k → Bool) ≃ ((EdgeIdx k' → Bool) × ({e : EdgeIdx k // e ∈ rem} → Bool)) :=
    { toFun := fun a => (fun e => a (emb e), fun e => a e.1)
      invFun := fun ⟨a', r⟩ e =>
        if h : e ∈ img then a' (Finset.mem_map.mp h).choose
        else r ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun a => by
        funext e
        by_cases h : e ∈ img
        · simp only [h, ↓reduceDIte]; exact congrArg a (Finset.mem_map.mp h).choose_spec.2
        · simp [h]
      right_inv := fun ⟨a', r⟩ => by
        apply Prod.ext
        · funext e
          have hm : emb e ∈ img := Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩
          simp only [hm, ↓reduceDIte]
          rw [emb.injective (Finset.mem_map.mp hm).choose_spec.2]
        · funext ⟨e, he⟩
          simp [(Finset.mem_sdiff.mp he).2] }
  let G' := Finset.univ.filter fun a' : EdgeIdx k' → Bool =>
    HasDisjointInducedCopies F (graphOfBits a') 1
  let G := Finset.univ.filter fun a : EdgeIdx k → Bool =>
    HasDisjointInducedCopies F (graphOfBits a) 1
  have hcard : G'.card * 2 ^ (k.choose 2 - k'.choose 2) ≤ G.card := by
    have hrem_card : (Finset.univ : Finset ({e : EdgeIdx k // e ∈ rem} → Bool)).card =
        2 ^ (k.choose 2 - k'.choose 2) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_edgeIdx,
        Finset.card_map, Finset.card_univ, card_edgeIdx]
    rw [← hrem_card, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun p => split.symm p) ?_
      (fun _ _ _ _ h => split.symm.injective h)
    intro ⟨a', r⟩ hp
    have ha' : HasDisjointInducedCopies F (graphOfBits a') 1 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases ha' with ⟨φ, hφ⟩
    refine ⟨φ.trans (Fin.castLEEmb hle), fun i x y => ?_⟩
    rw [← hφ i x y]
    change (graphOfBits (split.symm (a', r))).Adj (Fin.castLE hle (φ (i, x)))
        (Fin.castLE hle (φ (i, y))) ↔ (graphOfBits a').Adj (φ (i, x)) (φ (i, y))
    by_cases hxy : φ (i, x) = φ (i, y)
    · rw [hxy]
      exact ⟨fun h => (h.ne rfl).elim, fun h => (h.ne rfl).elim⟩
    · have hne : Fin.castLE hle (φ (i, x)) ≠ Fin.castLE hle (φ (i, y)) :=
        (Fin.castLE_injective hle).ne hxy
      have hed : ¬s(φ (i, x), φ (i, y)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hxy
      have hed' : ¬s(Fin.castLE hle (φ (i, x)), Fin.castLE hle (φ (i, y))).IsDiag := by
        simpa [Sym2.mk_isDiag_iff] using hne
      have hbit : split.symm (a', r) ⟨s(Fin.castLE hle (φ (i, x)), Fin.castLE hle (φ (i, y))),
        hed'⟩ =
          a' ⟨s(φ (i, x), φ (i, y)), hed⟩ := by
        have hsp : emb ⟨s(φ (i, x), φ (i, y)), hed⟩ =
            ⟨s(Fin.castLE hle (φ (i, x)), Fin.castLE hle (φ (i, y))), hed'⟩ := Subtype.ext rfl
        rw [← hsp]
        have hm : emb ⟨s(φ (i, x), φ (i, y)), hed⟩ ∈ img :=
          Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
        simp only [split, Equiv.coe_fn_symm_mk, hm, ↓reduceDIte]
        rw [emb.injective (Finset.mem_map.mp hm).choose_spec.2]
      have h1 : (graphOfBits (split.symm (a', r))).Adj
            (Fin.castLE hle (φ (i, x))) (Fin.castLE hle (φ (i, y))) ↔
          split.symm (a', r) ⟨s(Fin.castLE hle (φ (i, x)), Fin.castLE hle (φ (i, y))), hed'⟩ =
            true := by
        rw [graphOfBits_adj]
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype, Subtype.exists]
        refine ⟨fun ⟨_, a, ha, hba, hae⟩ => ?_, fun h => ⟨hne, _, hed', h, rfl⟩⟩
        have hEq : (⟨a, ha⟩ : EdgeIdx k) =
            ⟨s(Fin.castLE hle (φ (i, x)), Fin.castLE hle (φ (i, y))), hed'⟩ := Subtype.ext hae
        rwa [hEq] at hba
      have h2 : (graphOfBits a').Adj (φ (i, x)) (φ (i, y)) ↔
          a' ⟨s(φ (i, x), φ (i, y)), hed⟩ = true := by
        rw [graphOfBits_adj]
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype, Subtype.exists]
        refine ⟨fun ⟨_, a, ha, hba, hae⟩ => ?_, fun h => ⟨hxy, _, hed, h, rfl⟩⟩
        have hEq : (⟨a, ha⟩ : EdgeIdx k') = ⟨s(φ (i, x), φ (i, y)), hed⟩ := Subtype.ext hae
        rwa [hEq] at hba
      rw [h1, h2, hbit]
  unfold copyFrac
  have hch_le : k'.choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hle
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (2 : ℝ) ^ (k.choose 2) =
    (2 : ℝ) ^ (k'.choose 2) * (2 : ℝ) ^ (k.choose 2 - k'.choose 2) := by
    rw [← pow_add, Nat.add_sub_of_le hch_le]
  rw [hpow]
  have hcardR : (G'.card : ℝ) * (2 : ℝ) ^ (k.choose 2 - k'.choose 2) ≤ (G.card : ℝ) := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k'.choose 2) := by positivity
  nlinarith

/-- **Theorem B.1 (`thm:Fcopies`)**: For every fixed graph `F : SimpleGraph (Fin b)`, there exist
`ε > 0` (with `ε < 1`) and `k₀ : ℕ` such that for all `k ≥ k₀`, at most `(2 - ε)^(k.choose 2)`
labeled `k`-vertex graphs contain no induced copy of `F`. -/
theorem card_inducedFree_le_pow {b : ℕ} (F : SimpleGraph (Fin b)) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ ε < 1 ∧
      ∀ k ≥ k₀,
        (Nat.card {G : SimpleGraph (Fin k) // ¬HasInducedCopy F G} : ℝ) ≤
          (2 - ε) ^ (k.choose 2) := by
  classical
  -- Pad `F` to `F'` on `B = 2^s` vertices (`B ≥ max b 1`) by adding isolated vertices.
  let s : ℕ := Nat.clog 2 (max b 1)
  let B : ℕ := 2 ^ s
  have hB_ge : b ≤ B := le_trans (le_max_left b 1) (Nat.le_pow_clog (by norm_num) _)
  have hB_pos : 1 ≤ B := le_trans (le_max_right b 1) (Nat.le_pow_clog (by norm_num) _)
  let F' : SimpleGraph (Fin B) :=
    { Adj := fun u v => ∃ (hu : u.1 < b) (hv : v.1 < b), F.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
      symm := ⟨by rintro u v ⟨hu, hv, h⟩; exact ⟨hv, hu, h.symm⟩⟩
      loopless := ⟨by rintro u ⟨hu, _, h⟩; exact F.loopless.irrefl _ h⟩ }
  have hFF' : HasInducedCopy F F' := by
    rw [hasInducedCopy_iff]
    let f : Fin b ↪ Fin B := ⟨fun x => ⟨x.1, lt_of_lt_of_le x.2 hB_ge⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hf_val (x : Fin b) : (f x).1 = x.1 := rfl
    refine ⟨⟨f, fun {x y} => ?_⟩⟩
    dsimp only [F']
    exact ⟨fun ⟨_, _, h⟩ => by convert h using 1,
      fun h => ⟨by rw [hf_val]; exact x.2, by rw [hf_val]; exact y.2,
        by convert h using 1⟩⟩
  -- Constants `c > 0` and `k₀`.
  let β : ℝ := (1 : ℝ) / (2 * (2 : ℝ) ^ (B * B))
  let c : ℝ := β / (8 * (B : ℝ) ^ 4)
  have hc_pos : 0 < c := by positivity
  -- Pick `ε = min (1 / 2) (2 * (1 - exp (-c)))`.
  let ε : ℝ := min (1 / 2) (2 * (1 - Real.exp (-c)))
  have hε_pos : 0 < ε := by
    apply lt_min (by norm_num)
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let tMin : ℕ := 8 * 2 ^ (B * B)
  -- Ensure `k / B^2 ≥ tMin`, `k / 2 ≥ B`, and `(B : ℝ) ≤ exp (c * k^2)`.
  let k₀ : ℕ := max (4 * B * B * tMin + 4 * B) (⌈((B : ℝ) / c)⌉₊ + 4)
  refine ⟨ε, k₀, hε_pos, hε_lt1, fun k hk => ?_⟩
  -- Compare induced-`F`-free count with `1 - copyFrac k 1 F'`.
  have hfree_le :
      ((Finset.univ.filter fun G : SimpleGraph (Fin k) => ¬HasInducedCopy F G).card : ℝ) ≤
        (1 - copyFrac k 1 F') * (2 : ℝ) ^ (k.choose 2) := by
    have hbij : (Finset.univ.filter fun G : SimpleGraph (Fin k) => ¬HasInducedCopy F G).card ≤
        (Finset.univ.filter fun a : EdgeIdx k → Bool =>
          ¬HasDisjointInducedCopies F' (graphOfBits a) 1).card := by
      refine Finset.card_le_card_of_injOn (fun G => bitsOfGraph G) ?_ ?_
      · intro G hG
        have hnotF : ¬HasInducedCopy F G := (Finset.mem_filter.mp hG).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hF' => hnotF ?_⟩
        rw [hasDisjointInducedCopies_one_iff, graphOfBits_bitsOfGraph] at hF'
        rw [hasInducedCopy_iff] at hFF' hF' ⊢
        rcases hFF' with ⟨e1⟩
        rcases hF' with ⟨e2⟩
        exact ⟨e2.comp e1⟩
      · intro G₁ _ G₂ _ hEq
        have := congrArg graphOfBits hEq
        rwa [graphOfBits_bitsOfGraph, graphOfBits_bitsOfGraph] at this
    have hcomp : (Finset.univ.filter fun a : EdgeIdx k → Bool =>
          ¬HasDisjointInducedCopies F' (graphOfBits a) 1).card +
        (Finset.univ.filter fun a : EdgeIdx k → Bool =>
          HasDisjointInducedCopies F' (graphOfBits a) 1).card = 2 ^ (k.choose 2) := by
      have h1 := Finset.card_filter_add_card_filter_not (s :=
        (Finset.univ : Finset (EdgeIdx k → Bool)))
        (fun a => HasDisjointInducedCopies F' (graphOfBits a) 1)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, card_edgeIdx] at h1
      omega
    have hcompR : ((Finset.univ.filter fun a : EdgeIdx k → Bool =>
          ¬HasDisjointInducedCopies F' (graphOfBits a) 1).card : ℝ) =
        (1 - copyFrac k 1 F') * (2 : ℝ) ^ (k.choose 2) := by
      unfold copyFrac
      have hR : ((Finset.univ.filter fun a : EdgeIdx k → Bool =>
            ¬HasDisjointInducedCopies F' (graphOfBits a) 1).card : ℝ) +
          ((Finset.univ.filter fun a : EdgeIdx k → Bool =>
            HasDisjointInducedCopies F' (graphOfBits a) 1).card : ℝ) = (2 : ℝ) ^ (k.choose 2) := by
        exact_mod_cast hcomp
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (k.choose 2) := by positivity
      field_simp
      linarith
    exact (Nat.cast_le.mpr hbij).trans_eq hcompR
  -- Set `m = k / B` and `t = m / B`, so `B * m ≤ k`, `B * t ≤ m`, and `t ≥ k / (2 * B^2)`.
  let m : ℕ := k / B
  let t : ℕ := m / B
  have hBm_le : B * m ≤ k := Nat.mul_div_le k B
  have hBt_le : B * t ≤ m := Nat.mul_div_le m B
  have ht_ge_min : tMin ≤ t := by
    have hk1 : 4 * B * B * tMin + 4 * B ≤ k := le_trans (le_max_left _ _) hk
    have hm_ge : 4 * B * tMin + 4 ≤ m := by
      dsimp [m]
      exact Nat.le_div_iff_mul_le hB_pos |>.mpr (by nlinarith)
    dsimp [t]
    exact Nat.le_div_iff_mul_le hB_pos |>.mpr (by nlinarith)
  have ht_ge_lin : (k : ℝ) / (2 * (B : ℝ) ^ 2) ≤ (t : ℝ) := by
    have hk1 : 4 * B * B * tMin + 4 * B ≤ k := le_trans (le_max_left _ _) hk
    have h1 : k ≤ B * m + B := by
      have := Nat.div_add_mod k B
      have := Nat.mod_lt k hB_pos
      dsimp [m]; omega
    have h2 : m ≤ B * t + B := by
      have := Nat.div_add_mod m B
      have := Nat.mod_lt m hB_pos
      dsimp [t]; omega
    have h3 : k ≤ B * B * t + B * B + B := by nlinarith
    have h4 : B * B + B ≤ B * B * t := by
      have ht1 : 2 ≤ t := le_trans (by
        have : 1 ≤ 2 ^ (B * B) := Nat.one_le_pow _ _ (by norm_num)
        dsimp [tMin]; omega) ht_ge_min
      nlinarith
    have h5 : k ≤ 2 * (B * B) * t := by nlinarith
    have h5R : (k : ℝ) ≤ 2 * (B : ℝ) ^ 2 * (t : ℝ) := by
      have : (k : ℝ) ≤ ((2 * (B * B) * t : ℕ) : ℝ) := by exact_mod_cast h5
      push_cast at this; linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hstep1 : 1 - (B : ℝ) * Real.exp (-β * (t : ℝ) ^ 2) ≤ copyFrac (B * m) t F' := by
    dsimp only [B, β]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using copyFrac_pow_two_ind s m t hBt_le ht_ge_min F'
  have hstep2 : copyFrac (B * m) t F' ≤ copyFrac (B * m) 1 F' := by
    unfold copyFrac
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (fun a ha => by
      have h := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.mono_count ?_⟩
      have : 1 ≤ tMin := by
        have : 1 ≤ 2 ^ (B * B) := Nat.one_le_pow _ _ (by norm_num)
        dsimp [tMin]; omega
      omega)
  have hstep3 : copyFrac (B * m) 1 F' ≤ copyFrac k 1 F' := copyFrac_mono_verts hBm_le F'
  have h1m_le : 1 - copyFrac k 1 F' ≤ (B : ℝ) * Real.exp (-β * (t : ℝ) ^ 2) := by
    linarith [hstep1.trans (hstep2.trans hstep3)]
  -- Show `(B : ℝ) * exp (-β * t^2) ≤ exp (-c * k.choose 2)`.
  have hβt2 : 2 * c * (k : ℝ) ^ 2 ≤ β * (t : ℝ) ^ 2 := by
    have ht2 : ((k : ℝ) / (2 * (B : ℝ) ^ 2)) ^ 2 ≤ (t : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) ht_ge_lin 2
    have hβ_nn : 0 ≤ β := by positivity
    have hmul := mul_le_mul_of_nonneg_left ht2 hβ_nn
    have heq : β * ((k : ℝ) / (2 * (B : ℝ) ^ 2)) ^ 2 = 2 * c * (k : ℝ) ^ 2 := by
      dsimp [c]; field_simp; ring
    linarith
  have hB_exp : (B : ℝ) ≤ Real.exp (c * (k : ℝ) ^ 2) := by
    have hk2 : (B : ℝ) / c ≤ (k : ℝ) := by
      have : ⌈(B : ℝ) / c⌉₊ ≤ k := le_trans (by omega) (le_trans (le_max_right _ _) hk)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 4 ≤ k := le_trans (by omega) (le_trans (le_max_right _ _) hk)
      exact_mod_cast (by omega : 1 ≤ k)
    have hB_le : (B : ℝ) ≤ c * (k : ℝ) ^ 2 := by
      have h1 : (B : ℝ) ≤ c * (k : ℝ) := by linarith [(div_le_iff₀ hc_pos).mp hk2]
      nlinarith
    exact le_trans (by linarith) (Real.add_one_le_exp (c * (k : ℝ) ^ 2))
  have hch_le : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : k.choose 2 ≤ k * k := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
    exact_mod_cast (by simpa [sq] using h1 : k.choose 2 ≤ k ^ 2)
  have hfail_exp : (B : ℝ) * Real.exp (-β * (t : ℝ) ^ 2) ≤
      Real.exp (-c * (k.choose 2 : ℝ)) := by
    calc (B : ℝ) * Real.exp (-β * (t : ℝ) ^ 2)
        ≤ Real.exp (c * (k : ℝ) ^ 2) * Real.exp (-2 * c * (k : ℝ) ^ 2) :=
          mul_le_mul hB_exp (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-c * (k : ℝ) ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-c * (k.choose 2 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  have h2e : Real.exp (-c) * 2 ≤ 2 - ε := by
    have hεle : ε ≤ 2 * (1 - Real.exp (-c)) := min_le_right _ _
    linarith
  have hnatCard : Nat.card {G : SimpleGraph (Fin k) // ¬HasInducedCopy F G} =
      (Finset.univ.filter fun G : SimpleGraph (Fin k) => ¬HasInducedCopy F G).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc (Nat.card {G : SimpleGraph (Fin k) // ¬HasInducedCopy F G} : ℝ)
      = ((Finset.univ.filter fun G : SimpleGraph (Fin k) => ¬HasInducedCopy F G).card : ℝ) := by
          exact_mod_cast hnatCard
    _ ≤ (1 - copyFrac k 1 F') * (2 : ℝ) ^ (k.choose 2) := hfree_le
    _ ≤ Real.exp (-c * (k.choose 2 : ℝ)) * (2 : ℝ) ^ (k.choose 2) :=
        mul_le_mul_of_nonneg_right (h1m_le.trans hfail_exp) (by positivity)
    _ = (Real.exp (-c)) ^ (k.choose 2) * (2 : ℝ) ^ (k.choose 2) := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ = (Real.exp (-c) * 2) ^ (k.choose 2) := (mul_pow _ _ _).symm
    _ ≤ (2 - ε) ^ (k.choose 2) := pow_le_pow_left₀ (by positivity) h2e _

/-- **Section 4.1 (`thm:promel-steger`, via `thm:Fcopies`)**:
For every non-trivial hereditary graph property `Φ` (meaning there exists some graph `F` with
`Φ(F) = 0`), there exist `ε ∈ (0, 1)` and `k₀ ≥ 1` such that `|supp_k(Φ)| ≤ (2 - ε)^(k.choose 2)`
for all `k ≥ k₀`. -/
theorem hereditary_supp_le_pow {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Φ : GraphInvariant R} (hher : Φ.IsHereditary)
    {b : ℕ} {F : SimpleGraph (Fin b)} (hF : Φ.toFun b F = 0) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ ε < 1 ∧ 1 ≤ k₀ ∧
      ∀ k ≥ k₀, ((Φ.supp k).card : ℝ) ≤ (2 - ε) ^ (k.choose 2) := by
  classical
  obtain ⟨hprop, hclose⟩ := GraphInvariant.isHereditary_iff.mp hher
  obtain ⟨ε, k₀, hε0, hε1, hbound⟩ := card_inducedFree_le_pow F
  refine ⟨ε, max k₀ 1, hε0, hε1, le_max_right _ _, fun k hk => ?_⟩
  have hsub : Φ.supp k ⊆ Finset.univ.filter fun G : SimpleGraph (Fin k) => ¬HasInducedCopy F G := by
    intro G hG
    have hne : Φ.toFun k G ≠ 0 := GraphInvariant.mem_supp_iff.mp hG
    have h1 : Φ.toFun k G = 1 :=
      ((GraphInvariant.isGraphProperty_iff.mp hprop) k G).resolve_left hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hind => ?_⟩
    have hF1 : Φ.toFun b F = 1 := hclose G F hind h1
    exact NeZero.ne (1 : R) (hF1.symm.trans hF)
  have hnatCard : Nat.card {G : SimpleGraph (Fin k) // ¬HasInducedCopy F G} =
      (Finset.univ.filter fun G : SimpleGraph (Fin k) => ¬HasInducedCopy F G).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hle : ((Φ.supp k).card : ℝ) ≤
      (Nat.card {G : SimpleGraph (Fin k) // ¬HasInducedCopy F G} : ℝ) := by
    rw [hnatCard]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact hle.trans (hbound k (le_trans (le_max_left _ _) hk))

end InducedSubgraphFree


end Papers.arxiv_2407_07051
