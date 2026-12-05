module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Jakob Zimmermann, "Induced
   Tur\'an problem in bipartite graphs", arXiv:2401.11296, https://arxiv.org/abs/2401.11296v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2401_11296.ExtremalDefs

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Positivity

/-!
# Asymptotics and Constant-Factor Bounds for Induced-Pair Turán Numbers

This module formalizes Lemma 1 of *"Induced Turán problem in bipartite graphs"*
by Maria Axenovich and Jakob Zimmermann (`arXiv:2401.11296`, Section 2, lines 184--213), reducing
the asymptotic determination of $\mathrm{ex}(n, \{F, H\text{-ind}\})$ to $\mathrm{ex}(n, F)$ or
$\mathrm{ex}(n, H)$ whenever at least one of $F, H$ is non-bipartite and $H$ is not a complete
bipartite graph:

1. **Erdős--Stone--Simonovits asymptotic formula**
   (`extremalNumber_isEquivalent_of_three_le_finChromaticNumber`): for every finite
   graph $K$ with $\chi(K) \ge 3$,
   $\mathrm{ex}(n, K) \sim (1 - 1 / (\chi(K) - 1)) \binom{n}{2}$.
2. **High-chromatic regime $r = \min\{\chi(H), \chi(F)\} \ge 3$**:
   * `inducedExtremalNumber_isEquivalent_of_three_le_of_isCompleteMultipartite`:
     if $H$ is complete multipartite, then
     $\mathrm{ex}(n, \{F, H\text{-ind}\}) \sim (1 - 1 / (r - 1)) \binom{n}{2}$.
   * `inducedExtremalNumber_isEquivalent_of_three_le_of_not_isCompleteMultipartite`:
     if $H$ is not complete multipartite, then
     $\mathrm{ex}(n, \{F, H\text{-ind}\}) \sim (1 - 1 / (\chi(F) - 1)) \binom{n}{2}$.
   * `inducedExtremalNumber_isEquivalent_extremalNumber_or_of_three_le`: in either
     case, $\mathrm{ex}(n, \{F, H\text{-ind}\})$ is asymptotically equivalent to $\mathrm{ex}(n, H)$
     or $\mathrm{ex}(n, F)$.
3. **Bipartite $F$ and non-bipartite $H$**
   (`extremalNumber_div_two_le_inducedExtremalNumber_and_le`): when
   $\min\{\chi(H), \chi(F)\} = 2$ and $\chi(H) > 2$, every $n$ satisfies
   $\mathrm{ex}(n, F) / 2 \le \mathrm{ex}(n, \{F, H\text{-ind}\}) \le \mathrm{ex}(n, F)$.
4. **Non-bipartite $F$ and bipartite non-biclique $H$**
   (`inducedExtremalNumber_isEquivalent_extremalNumber_of_not_completeBipartite`): when
   $\min\{\chi(H), \chi(F)\} = 2$, $\chi(F) > 2$, and $H$ is not isomorphic to any complete
   bipartite graph $K_{a, b}$, $\mathrm{ex}(n, \{F, H\text{-ind}\}) \sim \mathrm{ex}(n, F)$.

## Main declarations

* `extremalNumber_isEquivalent_of_three_le_finChromaticNumber`
* `inducedExtremalNumber_isEquivalent_of_three_le_of_isCompleteMultipartite`
* `inducedExtremalNumber_isEquivalent_of_three_le_of_not_isCompleteMultipartite`
* `inducedExtremalNumber_isEquivalent_extremalNumber_or_of_three_le`
* `extremalNumber_div_two_le_inducedExtremalNumber_and_le`
* `inducedExtremalNumber_isEquivalent_extremalNumber_of_not_completeBipartite`

## Source correspondence

Corresponds to `arXiv:2401.11296`, Section 2:
*  (item 1, lines 186--188):
  `inducedExtremalNumber_isEquivalent_of_three_le_of_isCompleteMultipartite`,
  `inducedExtremalNumber_isEquivalent_of_three_le_of_not_isCompleteMultipartite`,
  `inducedExtremalNumber_isEquivalent_extremalNumber_or_of_three_le`.
*  (item 2, lines 189--190):
  `extremalNumber_div_two_le_inducedExtremalNumber_and_le`.
*  (item 3, lines 191--192):
  `inducedExtremalNumber_isEquivalent_extremalNumber_of_not_completeBipartite`.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter Finset SimpleGraph

namespace Papers.arxiv_2401_11296

section Helpers

/-- For `0 < r`, `turanGraph n r` is `r`-colorable via residue classes modulo `r`. -/
private lemma colorable_turanGraph {n r : ℕ} (hr : 0 < r) : (turanGraph n r).Colorable r :=
  ⟨Coloring.mk (fun v ↦ ⟨v.1 % r, Nat.mod_lt v.1 hr⟩) fun {_ _} hadj heq ↦
    hadj (congrArg Fin.val heq)⟩

/-- Every Turán graph `turanGraph n r` is complete multipartite. -/
private lemma isCompleteMultipartite_turanGraph (n r : ℕ) :
    (turanGraph n r).IsCompleteMultipartite where
  trans _ _ _ h1 h2 := by
    simp only [turanGraph_adj, Decidable.not_not] at h1 h2 ⊢
    exact h1.trans h2

/-- If `r < finChromaticNumber K` and `0 < r`, then `turanGraph n r` is `K`-free. -/
private lemma free_turanGraph_of_lt_finChromaticNumber {W : Type*} [Fintype W]
    {K : SimpleGraph W} {n r : ℕ} (hr0 : 0 < r) (hrK : r < finChromaticNumber K) :
    K.Free (turanGraph n r) := by
  intro hsub
  have hle : finChromaticNumber K ≤ r :=
    (finChromaticNumber_le_of_isContained hsub).trans
      (finChromaticNumber_le_iff.mpr (colorable_turanGraph hr0))
  omega

/-- Every finite simple graph `K` embeds as a subgraph in
`completeEquipartiteGraph (finChromaticNumber K) (Fintype.card W)`. -/
private lemma isContained_completeEquipartiteGraph_finChromaticNumber {W : Type*} [Fintype W]
    (K : SimpleGraph W) :
    K ⊑ completeEquipartiteGraph (finChromaticNumber K) (Fintype.card W) := by
  classical
  obtain ⟨C⟩ := colorable_finChromaticNumber K
  exact isContained_completeEquipartiteGraph_of_colorable C (Fintype.card W)
    fun _ ↦ Fintype.card_subtype_le _

/-- Every `r`-colorable complete multipartite finite graph `H` embeds as an induced subgraph in
`completeEquipartiteGraph r (Fintype.card W)`. -/
private lemma isIndContained_completeEquipartiteGraph_of_isCompleteMultipartite
    {W : Type*} [Fintype W] {H : SimpleGraph W} {r : ℕ}
    (hcm : H.IsCompleteMultipartite) (hc : H.Colorable r) :
    H ⊴ completeEquipartiteGraph r (Fintype.card W) := by
  obtain ⟨C⟩ := hc
  let S : Setoid W := hcm.setoid
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  refine ⟨{
    toFun := fun x ↦ (C (Quotient.out (@Quotient.mk W S x)), eW x)
    inj' := fun x y h ↦ eW.injective (congrArg Prod.snd h)
    map_rel_iff' := fun {x y} ↦ by
      rw [completeEquipartiteGraph_adj]
      change C (Quotient.out (@Quotient.mk W S x)) ≠ C (Quotient.out (@Quotient.mk W S y)) ↔
        H.Adj x y
      refine ⟨fun hne ↦ ?_, fun hadj heq ↦ ?_⟩
      · by_contra hnot
        have hmk : @Quotient.mk W S x = @Quotient.mk W S y := Quotient.sound hnot
        exact hne (congrArg (fun q ↦ C (Quotient.out q)) hmk)
      · have hnot_out : ¬ H.Adj (Quotient.out (@Quotient.mk W S x))
            (Quotient.out (@Quotient.mk W S y)) := fun h ↦ C.valid h heq
        have hmk : @Quotient.mk W S x = @Quotient.mk W S y := by
          rw [← Quotient.out_eq (@Quotient.mk W S x), ← Quotient.out_eq (@Quotient.mk W S y)]
          exact Quotient.sound hnot_out
        exact (@Quotient.eq W S x y).mp hmk hadj }⟩

/-- Algebraic Erdős–Stone–Simonovits sandwich: if `3 ≤ p` and `a n` lies between
`#(turanGraph n (p - 1)).edgeFinset` and `extremalNumber n (completeEquipartiteGraph p N)`, then
`(a n : ℝ) ~[atTop] (1 - 1 / (p - 1)) * n.choose 2`. -/
private lemma isEquivalent_turan_of_sandwich {p : ℕ} (N : ℕ) (hp : 3 ≤ p) {a : ℕ → ℕ}
    (hlb : ∀ n : ℕ, #(turanGraph n (p - 1)).edgeFinset ≤ a n)
    (hub : ∀ n : ℕ, a n ≤ extremalNumber n (completeEquipartiteGraph p N)) :
    (fun n : ℕ ↦ (a n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 - 1 / ((p : ℝ) - 1)) * (n.choose 2 : ℝ)) := by
  let r : ℕ := p - 1
  have hr2 : 2 ≤ r := by omega
  have hr_pos : 0 < r := by omega
  have hr_posR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hr_cast : ((p : ℝ) - 1) = (r : ℝ) := by
    have : p = r + 1 := by omega
    rw [this, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  simp_rw [hr_cast]
  let γ : ℝ := 1 - 1 / (r : ℝ)
  have hγ_half : (1 : ℝ) / 2 ≤ γ := by
    have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    have hdiv : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2R
    dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := by positivity
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  let η : ℝ := c * γ / 8
  have hη : 0 < η := by positivity
  obtain ⟨n₀, hn₀⟩ := erdos_stone (p := p) (by omega) N hη
  let M : ℕ := max (max n₀ 2) (max ⌈2 / c + 1⌉₊ ⌈(r : ℝ) / (c * γ)⌉₊)
  refine ⟨M, fun n hn ↦ ?_⟩
  have hn_n₀ : n₀ ≤ n := (le_trans (le_max_left n₀ 2) (le_max_left _ _)).trans hn
  have hn2 : 2 ≤ n := (le_trans (le_max_right n₀ 2) (le_max_left _ _)).trans hn
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_c : 2 / c + 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn)
  have hn_r : (r : ℝ) / (c * γ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn)
  have hch_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
  have hch_pos : 0 < (n.choose 2 : ℝ) := by rw [hch_eq]; nlinarith
  have hn_le_2ch : (n : ℝ) ≤ 2 * (n.choose 2 : ℝ) := by rw [hch_eq]; nlinarith
  have hn2_le_4ch : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by rw [hch_eq]; nlinarith
  have hturan_lb : γ * (n.choose 2 : ℝ) - (r : ℝ) / 8 ≤ (a n : ℝ) := by
    have h1 := sub_le_card_edgeFinset_turanGraph_real n r hr_pos
    have h2 : ((#(turanGraph n r).edgeFinset : ℕ) : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hlb n
    have h3 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by rw [hch_eq]; nlinarith
    have h4 : γ * (n.choose 2 : ℝ) ≤ γ * ((n : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h3 hγ_pos.le
    dsimp only [γ] at h4 ⊢
    linarith
  have hturan_ub_nat := mul_turanNumber_le (n := n) (r := r)
  have hturan_ub : ((#(turanGraph n r).edgeFinset : ℕ) : ℝ) ≤ γ * ((n : ℝ) ^ 2 / 2) := by
    have hcast : (2 : ℝ) * (r : ℝ) * ((#(turanGraph n r).edgeFinset : ℕ) : ℝ) ≤
        ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
      have hnat : ((2 * r * turanNumber n r : ℕ) : ℝ) ≤ (((r - 1) * n ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hturan_ub_nat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, Nat.cast_pow] at hnat
      exact hnat
    have hident : 2 * (r : ℝ) * (γ * ((n : ℝ) ^ 2 / 2)) = ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
      dsimp only [γ]; field_simp [hr_posR.ne']
    exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 * (r : ℝ))
  have hex_ub : (extremalNumber n (completeEquipartiteGraph p N) : ℝ) ≤
      ((#(turanGraph n r).edgeFinset : ℕ) : ℝ) + η * (n : ℝ) ^ 2 := by
    conv_lhs => rw [← Fintype.card_fin n]
    rw [extremalNumber_le_iff_of_nonneg _ (by positivity)]
    intro G _ hfree
    by_contra! hgt
    have hn_fin : n₀ ≤ Fintype.card (Fin n) := by simpa using hn_n₀
    have hE : ((turanGraph (Fintype.card (Fin n)) (p - 1)).edgeFinset.card : ℝ) +
        η * (Fintype.card (Fin n) : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ) := by
      change (turanNumber (Fintype.card (Fin n)) (p - 1) : ℝ) +
        η * (Fintype.card (Fin n) : ℝ) ^ 2 ≤ (#G.edgeFinset : ℝ)
      simpa only [Fintype.card_fin, r] using hgt.le
    exact hfree (hn₀ G hn_fin hE)
  have ha_ub : (a n : ℝ) ≤ γ * (n.choose 2 : ℝ) + c * (γ * (n.choose 2 : ℝ)) := by
    have ha_ex : (a n : ℝ) ≤ (extremalNumber n (completeEquipartiteGraph p N) : ℝ) := by
      exact_mod_cast hub n
    have hsplit : γ * ((n : ℝ) ^ 2 / 2) = γ * (n.choose 2 : ℝ) + γ * ((n : ℝ) / 2) := by
      rw [hch_eq]; ring
    have hterm1 : γ * ((n : ℝ) / 2) ≤ (c / 2) * (γ * (n.choose 2 : ℝ)) := by
      have hc1 : 1 ≤ (c / 2) * ((n : ℝ) - 1) := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith : 2 / c ≤ (n : ℝ) - 1)
          (show (0 : ℝ) ≤ c / 2 by positivity)
        have hcancel : (c / 2) * (2 / c) = 1 := by field_simp
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hc1 (show (0 : ℝ) ≤ γ * ((n : ℝ) / 2) by positivity)
      rw [hch_eq]
      linarith [show γ * ((n : ℝ) / 2) * ((c / 2) * ((n : ℝ) - 1)) =
        (c / 2) * (γ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) by ring]
    have hterm2 : η * (n : ℝ) ^ 2 ≤ (c / 2) * (γ * (n.choose 2 : ℝ)) := by
      dsimp only [η]
      calc (c * γ / 8) * (n : ℝ) ^ 2
          ≤ (c * γ / 8) * (4 * (n.choose 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hn2_le_4ch (by positivity)
        _ = (c / 2) * (γ * (n.choose 2 : ℝ)) := by ring
    linarith
  have ha_lb : γ * (n.choose 2 : ℝ) - c * (γ * (n.choose 2 : ℝ)) ≤ (a n : ℝ) := by
    have hr_le : (r : ℝ) ≤ (n : ℝ) * (c * γ) := (div_le_iff₀ (by positivity)).mp hn_r
    have hr_bound : (r : ℝ) / 8 ≤ c * (γ * (n.choose 2 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hn_le_2ch (show (0 : ℝ) ≤ c * γ by positivity)
      linarith
    linarith
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_pos (mul_pos hγ_pos hch_pos), abs_le]
  exact ⟨by linarith, by linarith⟩

end Helpers

/-! ### 1. Erdős–Stone–Simonovits Asymptotics for `finChromaticNumber ≥ 3` -/

/-- **Erdős–Stone–Simonovits asymptotic formula**: for every finite graph `K` with
`3 ≤ finChromaticNumber K`,
`extremalNumber n K ~[atTop] (1 - 1 / (finChromaticNumber K - 1)) * n.choose 2`. -/
theorem extremalNumber_isEquivalent_of_three_le_finChromaticNumber {W : Type*} [Fintype W]
    {K : SimpleGraph W} (hK : 3 ≤ finChromaticNumber K) :
    (fun n : ℕ ↦ (extremalNumber n K : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 - 1 / ((finChromaticNumber K : ℝ) - 1)) * (n.choose 2 : ℝ)) := by
  refine isEquivalent_turan_of_sandwich (Fintype.card W) hK (fun n ↦ ?_) (fun n ↦ ?_)
  · have hfree := free_turanGraph_of_lt_finChromaticNumber (K := K) (n := n)
      (r := finChromaticNumber K - 1) (by omega) (by omega)
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
  · exact (isContained_completeEquipartiteGraph_finChromaticNumber K).extremalNumber_le

/-! ### 2. Lemma 1(1): High-Chromatic Regime `3 ≤ min χ(H) χ(F)` -/

private lemma inducedExtremalNumber_isEquivalent_of_three_le_left
    {W₁ W₂ : Type*} [Fintype W₁] {F : SimpleGraph W₁} {H : SimpleGraph W₂}
    (hF3 : 3 ≤ finChromaticNumber F) (hH_ncm : ¬ H.IsCompleteMultipartite) :
    (fun n : ℕ ↦ (inducedExtremalNumber n F H : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 - 1 / ((finChromaticNumber F : ℝ) - 1)) * (n.choose 2 : ℝ)) := by
  refine isEquivalent_turan_of_sandwich (Fintype.card W₁) hF3 (fun n ↦ ?_) (fun n ↦ ?_)
  · have hF_free : F.Free (turanGraph n (finChromaticNumber F - 1)) :=
      free_turanGraph_of_lt_finChromaticNumber (by omega) (by omega)
    have hH_ind : ¬ (H ⊴ turanGraph n (finChromaticNumber F - 1)) := fun ⟨f⟩ ↦
      hH_ncm ((isCompleteMultipartite_turanGraph n (finChromaticNumber F - 1)).comap f)
    simpa only [Fintype.card_fin] using card_edgeFinset_le_inducedExtremalNumber hF_free hH_ind
  · exact inducedExtremalNumber_le_extremalNumber.trans
      (isContained_completeEquipartiteGraph_finChromaticNumber F).extremalNumber_le

section HighChromatic

variable {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] {F : SimpleGraph W₁} {H : SimpleGraph W₂}

/-- Ramsey-equipartite Dichotomy: if `H` is complete multipartite and `r`-colorable, `1 ≤ card W₁`,
`1 ≤ card W₂`, and `t = (card W₁ + card W₂ - 2).choose (card W₁ - 1)`, then every graph `G`
containing `completeEquipartiteGraph r t` satisfies `F ⊑ G` or `H ⊴ G`. -/
private lemma isContained_or_isIndContained_of_completeEquipartiteGraph {V : Type*}
    {G : SimpleGraph V} {r : ℕ} (hH_cm : H.IsCompleteMultipartite) (hH_col : H.Colorable r)
    (hW₁ : 1 ≤ Fintype.card W₁) (hW₂ : 1 ≤ Fintype.card W₂)
    (hsub : completeEquipartiteGraph r
      ((Fintype.card W₁ + Fintype.card W₂ - 2).choose (Fintype.card W₁ - 1)) ⊑ G) :
    F ⊑ G ∨ H ⊴ G := by
  classical
  let s₁ := Fintype.card W₁
  let s₂ := Fintype.card W₂
  let t := (s₁ + s₂ - 2).choose (s₁ - 1)
  obtain ⟨φ⟩ := hsub
  by_cases hclique : ∃ i : Fin r, ∃ A : Finset (Fin t),
      (G.comap fun j : Fin t ↦ φ (i, j)).IsNClique s₁ A
  · obtain ⟨i, A, hA⟩ := hclique
    let eA : W₁ ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hA.2])
    refine Or.inl ⟨⟨⟨fun w ↦ φ (i, (eA w).1), fun {w₁ w₂} hadj ↦ ?_⟩, fun w₁ w₂ heq ↦ ?_⟩⟩
    · have hne : (eA w₁).1 ≠ (eA w₂).1 :=
        Subtype.val_injective.ne (eA.injective.ne (F.ne_of_adj hadj))
      exact hA.1 (eA w₁).2 (eA w₂).2 hne
    · have hpair := φ.injective heq
      exact eA.injective (Subtype.ext (Prod.mk.inj hpair).2)
  · push Not at hclique
    have hindep : ∀ i : Fin r, ∃ B : Finset (Fin t),
        (G.comap fun j : Fin t ↦ φ (i, j)).IsNIndepSet s₂ B := fun i ↦ by
      rcases exists_isNClique_or_isNIndepSet (G.comap fun j : Fin t ↦ φ (i, j))
        hW₁ hW₂ (by simp [t, s₁, s₂]) with ⟨A, hA⟩ | hB
      · exact False.elim (hclique i A hA)
      · exact hB
    let B : Fin r → Finset (Fin t) := fun i ↦ (hindep i).choose
    have hB_spec : ∀ i : Fin r, (G.comap fun j : Fin t ↦ φ (i, j)).IsNIndepSet s₂ (B i) :=
      fun i ↦ (hindep i).choose_spec
    let eB : ∀ i : Fin r, Fin s₂ ≃ B i := fun i ↦
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, (hB_spec i).2])).symm
    have heq_ind : completeEquipartiteGraph r s₂ ⊴ G :=
      ⟨{ toFun := fun p ↦ φ (p.1, (eB p.1 p.2).1)
         inj' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
           have hpair := φ.injective heq
           have hi : i₁ = i₂ := (Prod.mk.inj hpair).1
           subst hi
           exact Prod.ext rfl ((eB i₁).injective (Subtype.ext (Prod.mk.inj hpair).2))
         map_rel_iff' := fun {p₁ p₂} ↦ by
           rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
           rw [completeEquipartiteGraph_adj]
           change G.Adj (φ (i₁, (eB i₁ j₁).1)) (φ (i₂, (eB i₂ j₂).1)) ↔ i₁ ≠ i₂
           by_cases hi : i₁ = i₂
           · subst hi
             simp only [ne_eq, not_true_eq_false, iff_false]
             by_cases hj : j₁ = j₂
             · subst hj; exact G.loopless.irrefl _
             · have hne : (eB i₁ j₁).1 ≠ (eB i₁ j₂).1 :=
                 Subtype.val_injective.ne ((eB i₁).injective.ne hj)
               exact (hB_spec i₁).1 (eB i₁ j₁).2 (eB i₁ j₂).2 hne
           · simp only [ne_eq, hi, not_false_eq_true, iff_true]
             exact φ.toHom.map_adj (by simpa [completeEquipartiteGraph_adj] using hi) }⟩
    exact Or.inr ((isIndContained_completeEquipartiteGraph_of_isCompleteMultipartite
      hH_cm hH_col).trans heq_ind)

/-- **Lemma 1(1a)**: when `r = min (finChromaticNumber H) (finChromaticNumber F) ≥ 3` and `H` is
complete multipartite,
`inducedExtremalNumber n F H ~[atTop] (1 - 1 / (r - 1)) * n.choose 2`. -/
theorem inducedExtremalNumber_isEquivalent_of_three_le_of_isCompleteMultipartite
    (hr : 3 ≤ min (finChromaticNumber H) (finChromaticNumber F))
    (hH_cm : H.IsCompleteMultipartite) :
    (fun n : ℕ ↦ (inducedExtremalNumber n F H : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        (1 - 1 / (((min (finChromaticNumber H) (finChromaticNumber F) : ℕ) : ℝ) - 1)) *
          (n.choose 2 : ℝ)) := by
  let r := min (finChromaticNumber H) (finChromaticNumber F)
  have hrH : r ≤ finChromaticNumber H := min_le_left _ _
  have hrF : r ≤ finChromaticNumber F := min_le_right _ _
  have hlb : ∀ n : ℕ, #(turanGraph n (r - 1)).edgeFinset ≤ inducedExtremalNumber n F H := fun n ↦ by
    have hF_free : F.Free (turanGraph n (r - 1)) :=
      free_turanGraph_of_lt_finChromaticNumber (by omega) (by omega)
    have hH_free : H.Free (turanGraph n (r - 1)) :=
      free_turanGraph_of_lt_finChromaticNumber (by omega) (by omega)
    have hH_ind : ¬ (H ⊴ turanGraph n (r - 1)) := fun h ↦ hH_free h.isContained
    simpa only [Fintype.card_fin] using card_edgeFinset_le_inducedExtremalNumber hF_free hH_ind
  rcases le_or_gt (finChromaticNumber F) (finChromaticNumber H) with hFH | hHF
  · have hr_eq : r = finChromaticNumber F := min_eq_right hFH
    change (fun n : ℕ ↦ (inducedExtremalNumber n F H : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 - 1 / ((r : ℝ) - 1)) * (n.choose 2 : ℝ))
    refine isEquivalent_turan_of_sandwich (Fintype.card W₁) hr hlb fun n ↦ ?_
    rw [min_eq_right hFH]
    exact inducedExtremalNumber_le_extremalNumber.trans
      (isContained_completeEquipartiteGraph_finChromaticNumber F).extremalNumber_le
  · have hr_eq : r = finChromaticNumber H := min_eq_left hHF.le
    have hW₁ : 1 ≤ Fintype.card W₁ := by
      have := finChromaticNumber_le_card F; omega
    have hW₂ : 1 ≤ Fintype.card W₂ := by
      have := finChromaticNumber_le_card H; omega
    have hF_ne : F ≠ ⊥ := two_le_finChromaticNumber_iff.mp (by omega)
    have hH_ne : H ≠ ⊥ := two_le_finChromaticNumber_iff.mp (by omega)
    let t := (Fintype.card W₁ + Fintype.card W₂ - 2).choose (Fintype.card W₁ - 1)
    change (fun n : ℕ ↦ (inducedExtremalNumber n F H : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 - 1 / ((r : ℝ) - 1)) * (n.choose 2 : ℝ))
    refine isEquivalent_turan_of_sandwich t hr hlb fun n ↦ ?_
    rw [inducedExtremalNumber_le_iff hF_ne hH_ne]
    intro G _ hF_free hH_ind
    have hfree_eq : (completeEquipartiteGraph r t).Free G := fun hsub ↦ by
      rcases isContained_or_isIndContained_of_completeEquipartiteGraph hH_cm
        (hr_eq ▸ colorable_finChromaticNumber H) hW₁ hW₂ hsub with hF_in | hH_in
      · exact hF_free hF_in
      · exact hH_ind hH_in
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree_eq

/-- **Lemma 1(1b)**: when `min (finChromaticNumber H) (finChromaticNumber F) ≥ 3` and `H` is not
complete multipartite,
`inducedExtremalNumber n F H ~[atTop] (1 - 1 / (finChromaticNumber F - 1)) * n.choose 2`. -/
theorem inducedExtremalNumber_isEquivalent_of_three_le_of_not_isCompleteMultipartite
    (hr : 3 ≤ min (finChromaticNumber H) (finChromaticNumber F))
    (hH_ncm : ¬ H.IsCompleteMultipartite) :
    (fun n : ℕ ↦ (inducedExtremalNumber n F H : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 - 1 / ((finChromaticNumber F : ℝ) - 1)) * (n.choose 2 : ℝ)) :=
  inducedExtremalNumber_isEquivalent_of_three_le_left (le_min_iff.mp hr).2 hH_ncm

/-- **Lemma 1(1c)**: when `min (finChromaticNumber H) (finChromaticNumber F) ≥ 3`,
`inducedExtremalNumber n F H` is asymptotically equivalent to `extremalNumber n H` or
`extremalNumber n F`. -/
theorem inducedExtremalNumber_isEquivalent_extremalNumber_or_of_three_le
    (hr : 3 ≤ min (finChromaticNumber H) (finChromaticNumber F)) :
    ((fun n : ℕ ↦ (inducedExtremalNumber n F H : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦ (extremalNumber n H : ℝ))) ∨
      ((fun n : ℕ ↦ (inducedExtremalNumber n F H : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦ (extremalNumber n F : ℝ))) := by
  obtain ⟨hH3, hF3⟩ := le_min_iff.mp hr
  by_cases hH_cm : H.IsCompleteMultipartite
  · have hmain := inducedExtremalNumber_isEquivalent_of_three_le_of_isCompleteMultipartite hr hH_cm
    rcases le_total (finChromaticNumber H) (finChromaticNumber F) with hHF | hFH
    · rw [min_eq_left hHF] at hmain
      exact Or.inl (hmain.trans
        (extremalNumber_isEquivalent_of_three_le_finChromaticNumber hH3).symm)
    · rw [min_eq_right hFH] at hmain
      exact Or.inr (hmain.trans
        (extremalNumber_isEquivalent_of_three_le_finChromaticNumber hF3).symm)
  · exact Or.inr ((inducedExtremalNumber_isEquivalent_of_three_le_of_not_isCompleteMultipartite
      hr hH_cm).trans (extremalNumber_isEquivalent_of_three_le_finChromaticNumber hF3).symm)

end HighChromatic

/-! ### 3. Lemma 1(2): Bipartite `F` and Non-Bipartite `H` -/

section BipartiteF

private lemma card_edgeFinset_between_insert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} {v : V} (hv : v ∉ T) :
    #(G.between ((insert v T : Finset V) : Set V) (((insert v T : Finset V) : Set V)ᶜ)).edgeFinset +
        (G.between (T : Set V) ((T : Set V)ᶜ)).degree v =
      #(G.between (T : Set V) ((T : Set V)ᶜ)).edgeFinset +
        (G.between ((insert v T : Finset V) : Set V)
          (((insert v T : Finset V) : Set V)ᶜ)).degree v ∧
      (G.between (T : Set V) ((T : Set V)ᶜ)).degree v +
        (G.between ((insert v T : Finset V) : Set V)
          (((insert v T : Finset V) : Set V)ᶜ)).degree v = G.degree v := by
  let B₀ := G.between (T : Set V) ((T : Set V)ᶜ)
  let B₁ := G.between ((insert v T : Finset V) : Set V) (((insert v T : Finset V) : Set V)ᶜ)
  have hN₀ : B₀.neighborFinset v = (G.neighborFinset v).filter (· ∈ T) := by
    ext u; simp [B₀, between_adj, hv]
  have hN₁ : B₁.neighborFinset v = (G.neighborFinset v).filter (· ∉ T) := by
    ext u
    by_cases huv : u = v
    · subst huv; simp [B₁]
    · simp [B₁, between_adj, huv]
  have hdeg_sum : B₀.degree v + B₁.degree v = G.degree v := by
    rw [← B₀.card_neighborFinset_eq_degree, ← B₁.card_neighborFinset_eq_degree,
      ← G.card_neighborFinset_eq_degree, hN₀, hN₁, Finset.card_filter_add_card_filter_not]
  refine ⟨?_, hdeg_sum⟩
  have hsplit : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
      #H.edgeFinset = #(H.edgeFinset.filter (v ∉ ·)) + H.degree v := fun H _ ↦ by
    rw [← H.card_incidenceFinset_eq_degree v, incidenceFinset_eq_filter]
    have hpart := Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (p := (v ∈ ·))
    linarith
  have hother : B₀.edgeFinset.filter (v ∉ ·) = B₁.edgeFinset.filter (v ∉ ·) := by
    ext e
    rcases e with ⟨x, y⟩
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, not_or]
    refine ⟨fun ⟨h, hvx, hvy⟩ ↦ ⟨?_, hvx, hvy⟩, fun ⟨h, hvx, hvy⟩ ↦ ⟨?_, hvx, hvy⟩⟩
    · have hxne : x ≠ v := Ne.symm hvx
      have hyne : y ≠ v := Ne.symm hvy
      simpa [B₀, B₁, between_adj, hxne, hyne] using h
    · have hxne : x ≠ v := Ne.symm hvx
      have hyne : y ≠ v := Ne.symm hvy
      simpa [B₀, B₁, between_adj, hxne, hyne] using h
  change #B₁.edgeFinset + B₀.degree v = #B₀.edgeFinset + B₁.degree v
  rw [hsplit B₁, hsplit B₀, hother]
  omega

/-- Every finite simple graph `G` has a bipartite spanning subgraph `G' ≤ G` retaining at least
half of its edges (`#G.edgeFinset ≤ 2 * #G'.edgeFinset`). -/
private lemma exists_bipartite_subgraph_half_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ G' : SimpleGraph V, ∃ _ : DecidableRel G'.Adj,
      G' ≤ G ∧ G'.IsBipartite ∧ #G.edgeFinset ≤ 2 * #G'.edgeFinset := by
  classical
  let cut : Finset V → SimpleGraph V := fun S ↦ G.between (S : Set V) ((S : Set V)ᶜ)
  obtain ⟨S, -, hSmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun T ↦ #(cut T).edgeFinset) Finset.univ_nonempty
  refine ⟨cut S, inferInstance, between_le, between_isBipartite disjoint_compl_right, ?_⟩
  have hdeg : ∀ v : V, G.degree v ≤ 2 * (cut S).degree v := fun v ↦ by
    by_cases hv : v ∈ S
    · have hv_er : v ∉ S.erase v := Finset.notMem_erase v S
      have hins : insert v (S.erase v) = S := Finset.insert_erase hv
      obtain ⟨heq, hsum⟩ := card_edgeFinset_between_insert G hv_er
      rw [hins] at heq hsum
      have hmax : #(cut (S.erase v)).edgeFinset ≤ #(cut S).edgeFinset :=
        hSmax (S.erase v) (Finset.mem_univ _)
      change #(cut S).edgeFinset + (cut (S.erase v)).degree v =
        #(cut (S.erase v)).edgeFinset + (cut S).degree v at heq
      change (cut (S.erase v)).degree v + (cut S).degree v = G.degree v at hsum
      omega
    · obtain ⟨heq, hsum⟩ := card_edgeFinset_between_insert G hv
      have hmax : #(cut (insert v S)).edgeFinset ≤ #(cut S).edgeFinset :=
        hSmax (insert v S) (Finset.mem_univ _)
      change #(cut (insert v S)).edgeFinset + (cut S).degree v =
        #(cut S).edgeFinset + (cut (insert v S)).degree v at heq
      change (cut S).degree v + (cut (insert v S)).degree v = G.degree v at hsum
      omega
  have hsumG := G.sum_degrees_eq_twice_card_edges
  have hsumS := (cut S).sum_degrees_eq_twice_card_edges
  have hle_sum : ∑ v : V, G.degree v ≤ ∑ v : V, 2 * (cut S).degree v :=
    Finset.sum_le_sum fun v _ ↦ hdeg v
  rw [← Finset.mul_sum, hsumG, hsumS] at hle_sum
  omega

/-- **Lemma 1(2)**: when `min (finChromaticNumber H) (finChromaticNumber F) = 2` and
`2 < finChromaticNumber H`, every `n : ℕ` satisfies
`(extremalNumber n F : ℝ) / 2 ≤ inducedExtremalNumber n F H` and
`inducedExtremalNumber n F H ≤ extremalNumber n F`. -/
theorem extremalNumber_div_two_le_inducedExtremalNumber_and_le
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] {F : SimpleGraph W₁} {H : SimpleGraph W₂}
    (hr : min (finChromaticNumber H) (finChromaticNumber F) = 2)
    (hH : 2 < finChromaticNumber H) (n : ℕ) :
    (extremalNumber n F : ℝ) / 2 ≤ (inducedExtremalNumber n F H : ℝ) ∧
      inducedExtremalNumber n F H ≤ extremalNumber n F := by
  refine ⟨?_, inducedExtremalNumber_le_extremalNumber⟩
  have hF2 : finChromaticNumber F = 2 := by omega
  have hF_ne : F ≠ ⊥ := two_le_finChromaticNumber_iff.mp (by omega)
  obtain ⟨G, _, hG_ext⟩ := exists_isExtremal_free (V := Fin n) hF_ne
  have hG_card : #G.edgeFinset = extremalNumber n F := by
    simpa only [Fintype.card_fin] using card_edgeFinset_of_isExtremal_free hG_ext
  obtain ⟨G', _, hle, hbip, hhalf⟩ := exists_bipartite_subgraph_half_edges G
  have hF_free' : F.Free G' := fun hsub ↦ hG_ext.1 (hsub.mono_right hle)
  have hH_ind' : ¬ (H ⊴ G') := fun h ↦ by
    have hle2 : finChromaticNumber H ≤ 2 :=
      (finChromaticNumber_le_of_isContained h.isContained).trans
        (finChromaticNumber_le_two_iff_isBipartite.mpr hbip)
    omega
  have hG'_le : #G'.edgeFinset ≤ inducedExtremalNumber n F H := by
    simpa only [Fintype.card_fin] using card_edgeFinset_le_inducedExtremalNumber hF_free' hH_ind'
  have hnat : extremalNumber n F ≤ 2 * inducedExtremalNumber n F H := by omega
  have hreal : (extremalNumber n F : ℝ) ≤ 2 * (inducedExtremalNumber n F H : ℝ) := by
    exact_mod_cast hnat
  linarith

end BipartiteF

/-! ### 4. Lemma 1(3): Non-Bipartite `F` and Bipartite Non-Biclique `H` -/

section NonBicliqueH

/-- Every complete multipartite finite graph with chromatic number `2` is isomorphic to a complete
bipartite graph `completeBipartiteGraph (Fin a) (Fin b)`. -/
private lemma exists_iso_completeBipartiteGraph_of_finChromaticNumber_eq_two
    {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH2 : finChromaticNumber H = 2) (hcm : H.IsCompleteMultipartite) :
    ∃ a b : ℕ, Nonempty (H ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  classical
  have hH_ne : H ≠ ⊥ := two_le_finChromaticNumber_iff.mp (by omega)
  have hex_edge : ∃ u₀ v₀ : W, H.Adj u₀ v₀ := by
    by_contra! hall
    exact hH_ne (eq_bot_iff_forall_not_adj.mpr hall)
  obtain ⟨u₀, v₀, hadj₀⟩ := hex_edge
  obtain ⟨C⟩ : H.Colorable 2 := finChromaticNumber_le_iff.mp (by omega)
  have hcover : ∀ x : W, ¬ H.Adj x u₀ ∨ ¬ H.Adj x v₀ := fun x ↦ by
    by_contra! hboth
    have hcu_cv : C u₀ ≠ C v₀ := C.valid hadj₀
    have hcx_cu : C x ≠ C u₀ := C.valid hboth.1
    have hcx_cv : C x ≠ C v₀ := C.valid hboth.2
    have h0 := (C u₀).2; have h1 := (C v₀).2; have h2 := (C x).2
    omega
  have hdisj_pred : ∀ x : W, ¬ (¬ H.Adj x u₀ ∧ ¬ H.Adj x v₀) := fun x ⟨hxu, hxv⟩ ↦
    hcm.trans u₀ x v₀ (fun h ↦ hxu h.symm) hxv hadj₀
  let A : Finset W := Finset.univ.filter fun x ↦ ¬ H.Adj x u₀
  let B : Finset W := Finset.univ.filter fun x ↦ ¬ H.Adj x v₀
  have hmemB_iff : ∀ x : W, x ∈ B ↔ x ∉ A := fun x ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hxv hxu ↦ hdisj_pred x ⟨hxu, hxv⟩,
      fun hxu ↦ (hcover x).resolve_left hxu⟩
  let eA : A ≃ Fin #A := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : B ≃ Fin #B := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let eV : W ≃ Fin #A ⊕ Fin #B :=
    { toFun := fun x ↦
        if hx : x ∈ A then Sum.inl (eA ⟨x, hx⟩) else Sum.inr (eB ⟨x, (hmemB_iff x).mpr hx⟩)
      invFun := Sum.elim (fun i ↦ (eA.symm i).1) (fun j ↦ (eB.symm j).1)
      left_inv := fun x ↦ by
        by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun s ↦ by
        rcases s with i | j
        · have hi : (eA.symm i).1 ∈ A := (eA.symm i).2
          simp [hi]
        · have hj : (eB.symm j).1 ∉ A := (hmemB_iff _).mp (eB.symm j).2
          simp [hj] }
  refine ⟨#A, #B, ⟨{
    toEquiv := eV
    map_rel_iff' := fun {x y} ↦ by
      dsimp only [eV, Equiv.coe_fn_mk]
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp only [hx, hy, ↓reduceDIte, completeBipartiteGraph_adj]
        have hxu : ¬ H.Adj x u₀ := (Finset.mem_filter.mp hx).2
        have hyu : ¬ H.Adj y u₀ := (Finset.mem_filter.mp hy).2
        exact ⟨by simp, fun hadj ↦ False.elim (hcm.trans x u₀ y hxu (fun h ↦ hyu h.symm) hadj)⟩
      · simp only [hx, hy, ↓reduceDIte, completeBipartiteGraph_adj]
        have hxu : ¬ H.Adj x u₀ := (Finset.mem_filter.mp hx).2
        have hyv : ¬ H.Adj y v₀ := (Finset.mem_filter.mp ((hmemB_iff y).mpr hy)).2
        refine ⟨fun _ ↦ ?_, fun _ ↦ by simp⟩
        by_contra hnot
        exact hadj₀ |> hcm.trans u₀ y v₀ (hcm.trans u₀ x y (fun h ↦ hxu h.symm) hnot) hyv
      · simp only [hx, hy, ↓reduceDIte, completeBipartiteGraph_adj]
        have hxv : ¬ H.Adj x v₀ := (Finset.mem_filter.mp ((hmemB_iff x).mpr hx)).2
        have hyu : ¬ H.Adj y u₀ := (Finset.mem_filter.mp hy).2
        refine ⟨fun _ ↦ ?_, fun _ ↦ by simp⟩
        by_contra hnot
        have hnot' : ¬ H.Adj y x := fun h ↦ hnot h.symm
        exact hadj₀ |> hcm.trans u₀ x v₀ (hcm.trans u₀ y x (fun h ↦ hyu h.symm) hnot') hxv
      · simp only [hx, hy, ↓reduceDIte, completeBipartiteGraph_adj]
        have hxv : ¬ H.Adj x v₀ := (Finset.mem_filter.mp ((hmemB_iff x).mpr hx)).2
        have hyv : ¬ H.Adj y v₀ := (Finset.mem_filter.mp ((hmemB_iff y).mpr hy)).2
        exact ⟨by simp, fun hadj ↦
          False.elim (hcm.trans x v₀ y hxv (fun h ↦ hyv h.symm) hadj)⟩ }⟩⟩

/-- **Lemma 1(3)**: when `min (finChromaticNumber H) (finChromaticNumber F) = 2`,
`2 < finChromaticNumber F`, and `H` is not isomorphic to any complete bipartite graph,
`inducedExtremalNumber n F H ~[atTop] extremalNumber n F`. -/
theorem inducedExtremalNumber_isEquivalent_extremalNumber_of_not_completeBipartite
    {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] {F : SimpleGraph W₁} {H : SimpleGraph W₂}
    (hr : min (finChromaticNumber H) (finChromaticNumber F) = 2)
    (hF : 2 < finChromaticNumber F)
    (hH_ncb : ¬ ∃ a b : ℕ, Nonempty (H ≃g completeBipartiteGraph (Fin a) (Fin b))) :
    (fun n : ℕ ↦ (inducedExtremalNumber n F H : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (extremalNumber n F : ℝ)) := by
  have hH2 : finChromaticNumber H = 2 := by omega
  have hF3 : 3 ≤ finChromaticNumber F := by omega
  have hH_ncm : ¬ H.IsCompleteMultipartite := fun hcm ↦
    hH_ncb (exists_iso_completeBipartiteGraph_of_finChromaticNumber_eq_two hH2 hcm)
  exact (inducedExtremalNumber_isEquivalent_of_three_le_left hF3 hH_ncm).trans
    (extremalNumber_isEquivalent_of_three_le_finChromaticNumber hF3).symm

end NonBicliqueH

end Papers.arxiv_2401_11296
