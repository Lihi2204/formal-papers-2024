module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16319.Basic
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.InformationTheory.Coding.BinaryHamming

import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcube Hitting Sets and Turán Density of Daisy Hypergraphs

This module formalizes Section 1.2 (Proposition 1.1) and Section 2.2 (Lemma 2.1 and the proof of
Proposition 1.1) of Noga Alon, *Erasure codes and Turán hypercube problems* (`arXiv:2403.16319`):

1. **Edge count and density of `linearIndepHypergraph r k`**: exact identity
   `#(linearIndepHypergraph r k).edges * r! = ∏ i ∈ range r, (2^(r + k) - 2^i)` and the strict
   lower bound `1 - 2^(-k) < #(linearIndepHypergraph r k).edges * r! / (2^(r + k) - 1)^r`.
2. **Plotkin obstruction to daisy embeddings**: reducing any embedding of `daisyHypergraph r s t`
   into `linearIndepHypergraph r k` modulo the stem span to a binary linear code of dimension at
   least `t - (k + s)` and minimum distance at least `s + 1`, and ruling it out via the binary
   Plotkin bound (`TauCeti.plotkin_binary_natCard_le`).
3. **Turán density of daisy hypergraphs (Lemma 2.1)**: using balanced blowups of
   `linearIndepHypergraph r k`, proving `1 - 2^(-k) < π(D_r(k + 2 log₂ k, 2k + 3 log₂ k))` for
   all `16 ≤ k` and `k + 2 * Nat.log 2 k ≤ r`
   (`one_sub_two_pow_neg_lt_singleTuranDensity_daisyHypergraph`).
4. **Hitting all `d`-subcubes (Proposition 1.1)**: constructing for all `128 ≤ k` and every `n` a
   subset `S ⊆ {0, 1}^n` of size `< 2^(-k) * 2^n` hitting every subcube of dimension
   `d = 2k + 3 log₂ k` (`exists_hitsAllSubcubes_card_lt_two_pow_neg_mul`), together with
   `subcubeHittingNumber_lt_two_pow_neg_mul` and `gamma_le_two_pow_neg`.

## Main declarations

* `Papers.«arxiv-2403.16319».card_edges_linearIndepHypergraph_mul_factorial`
* `Papers.«arxiv-2403.16319».one_sub_two_pow_neg_lt_density_linearIndepHypergraph`
* `Papers.«arxiv-2403.16319».not_embeds_daisyHypergraph_linearIndepHypergraph`
* `Papers.«arxiv-2403.16319».not_embeds_daisyHypergraph_linearIndepHypergraph_of_le`
* `Papers.«arxiv-2403.16319».not_embeds_daisyHypergraph_linearIndepHypergraph_succ`
* `Papers.«arxiv-2403.16319».one_sub_two_pow_neg_lt_singleTuranDensity_daisyHypergraph`
* `Papers.«arxiv-2403.16319».exists_hitsAllSubcubes_card_lt_two_pow_neg_mul`
* `Papers.«arxiv-2403.16319».subcubeHittingNumber_lt_two_pow_neg_mul`
* `Papers.«arxiv-2403.16319».gamma_le_two_pow_neg`

## Source correspondence

All labels below refer to `main.tex`:

* `\label{p11}` (Section 1.2 & Section 2.2): `exists_hitsAllSubcubes_card_lt_two_pow_neg_mul`,
  `subcubeHittingNumber_lt_two_pow_neg_mul`, `gamma_le_two_pow_neg`.
* `\label{l21}` (Section 2.2): `one_sub_two_pow_neg_lt_singleTuranDensity_daisyHypergraph`.
-/

public section

namespace Papers.arxiv_2403_16319

open Finset Filter

/-! ### 1. Edge count and density of `linearIndepHypergraph r k` -/

section LinearIndepCount

private lemma sigma_equiv_ext {α : Type*} {β : α → Type*}
    {a₁ a₂ : α} {b₁ : β a₁} {b₂ : β a₂}
    (h₁ : a₁ = a₂) (h₂ : HEq b₁ b₂) : (⟨a₁, b₁⟩ : Σ a, β a) = ⟨a₂, b₂⟩ := by
  subst h₁
  subst h₂
  rfl

private noncomputable def linearIndepTupleEquivEdges (r k : ℕ) :
    {u : Fin r → (Fin (r + k) → ZMod 2) // LinearIndependent (ZMod 2) u} ≃
      (Σ e : (linearIndepHypergraph r k).edges, Fin r ≃ e.1) :=
  { toFun := fun ⟨u, hu⟩ ↦
      let u' : Fin r → TauCeti.NonzeroBitVec (r + k) := fun i ↦ ⟨u i, hu.ne_zero i⟩
      have hu'_inj : Function.Injective u' := fun i j hij ↦
        hu.injective (congrArg Subtype.val hij)
      let e : Finset (TauCeti.NonzeroBitVec (r + k)) := Finset.univ.image u'
      have he_card : e.card = r := by
        rw [Finset.card_image_of_injective _ hu'_inj, Finset.card_univ, Fintype.card_fin]
      let φ : Fin r ≃ e :=
        { toFun := fun i ↦ ⟨u' i, Finset.mem_image_of_mem u' (Finset.mem_univ i)⟩
          invFun := fun v ↦ Classical.choose (Finset.mem_image.mp v.2)
          left_inv := fun i ↦ by
            have hspec := Classical.choose_spec
              (Finset.mem_image.mp (Finset.mem_image_of_mem u' (Finset.mem_univ i)))
            exact hu'_inj hspec.2
          right_inv := fun v ↦ Subtype.ext <|
            (Classical.choose_spec (Finset.mem_image.mp v.2)).2 }
      have he_li : LinearIndependent (ZMod 2) (fun v : e ↦ v.1.1) := by
        have hcomp : (fun v : e ↦ v.1.1) = u ∘ φ.symm := funext fun v ↦
          congrArg Subtype.val (Classical.choose_spec (Finset.mem_image.mp v.2)).2.symm
        rw [hcomp]
        exact hu.comp φ.symm φ.symm.injective
      have he_mem : e ∈ (linearIndepHypergraph r k).edges :=
        mem_edges_linearIndepHypergraph_iff.mpr ⟨he_card, he_li⟩
      ⟨⟨e, he_mem⟩, φ⟩
    invFun := fun ⟨⟨e, he⟩, φ⟩ ↦
      ⟨fun i ↦ (φ i).1.1, (mem_edges_linearIndepHypergraph_iff.mp he).2.comp φ φ.injective⟩
    left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun _ ↦ rfl
    right_inv := fun ⟨⟨e, he⟩, φ⟩ ↦ by
      dsimp only
      let u' : Fin r → TauCeti.NonzeroBitVec (r + k) := fun i ↦ (φ i).1
      have he_eq : Finset.univ.image u' = e := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, u']
        refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2, fun hv ↦ ?_⟩
        exact ⟨φ.symm ⟨v, hv⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)⟩
      refine sigma_equiv_ext (Subtype.ext he_eq) ?_
      have hheq : ∀ (e' : Finset (TauCeti.NonzeroBitVec (r + k)))
          (h : e' = e) (ψ : Fin r ≃ e') (_ : ∀ i, (ψ i).1 = (φ i).1), HEq ψ φ := by
        intro e' h ψ hψ
        subst h
        exact heq_of_eq (Equiv.ext fun i ↦ Subtype.ext (hψ i))
      exact hheq _ he_eq _ fun _ ↦ rfl }

/-- Exact counting identity relating `linearIndepHypergraph r k` edges to ordered linearly
independent `r`-tuples in `𝔽₂^(r + k)`. -/
theorem card_edges_linearIndepHypergraph_mul_factorial (r k : ℕ) :
    #(linearIndepHypergraph r k).edges * r.factorial =
      ∏ i ∈ Finset.range r, (2 ^ (r + k) - 2 ^ i) := by
  classical
  have hcard_nat := Nat.card_congr (linearIndepTupleEquivEdges r k)
  have hli := card_linearIndependent (K := ZMod 2) (V := Fin (r + k) → ZMod 2)
    (k := r) (by simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
  simp only [ZMod.card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hli
  rw [hli, Fin.prod_univ_eq_prod_range (fun i ↦ 2 ^ (r + k) - 2 ^ i) r] at hcard_nat
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma] at hcard_nat
  have hsum :
      (∑ e : (linearIndepHypergraph r k).edges, Fintype.card (Fin r ≃ e.1)) =
        #(linearIndepHypergraph r k).edges * r.factorial := by
    have hterm : ∀ e : (linearIndepHypergraph r k).edges,
        Fintype.card (Fin r ≃ e.1) = r.factorial := fun e ↦ by
      have he_card : e.1.card = r := (mem_edges_linearIndepHypergraph_iff.mp e.2).1
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin r)) (e.1.equivFinOfCardEq he_card)),
        Fintype.card_perm, Fintype.card_fin]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  exact hsum.symm.trans hcard_nat.symm

private lemma one_sub_sum_le_prod_one_sub {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range n, (1 - f i) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hf i).2
    have hfn_nonneg : 0 ≤ f n := (hf n).1
    have h1fn_nonneg : 0 ≤ 1 - f n := sub_nonneg.mpr (hf n).2
    have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range n, f i :=
      Finset.sum_nonneg fun i _ ↦ (hf i).1
    by_cases hS : 1 - ∑ i ∈ Finset.range n, f i ≤ 0
    · exact (show 1 - (∑ i ∈ Finset.range n, f i + f n) ≤ 0 by linarith).trans
        (mul_nonneg hprod_nonneg h1fn_nonneg)
    · have hS_pos : 0 < 1 - ∑ i ∈ Finset.range n, f i := lt_of_not_ge hS
      calc 1 - (∑ i ∈ Finset.range n, f i + f n)
          ≤ (1 - ∑ i ∈ Finset.range n, f i) * (1 - f n) := by
            have hmul : 0 ≤ (∑ i ∈ Finset.range n, f i) * f n := mul_nonneg hS_nonneg hfn_nonneg
            linarith
        _ ≤ (∏ i ∈ Finset.range n, (1 - f i)) * (1 - f n) :=
            mul_le_mul_of_nonneg_right ih h1fn_nonneg

private lemma sum_two_pow_range (r : ℕ) :
    ∑ i ∈ Finset.range r, (2 : ℝ) ^ i = (2 : ℝ) ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring

/-- Strict Weierstrass-type lower bound on the linear-independence product ratio:
for every `1 ≤ r` and `k`,
`1 - 2^(-k) < ∏ i ∈ range r, (2^(r + k) - 2^i) / (2^(r + k) - 1)`. -/
theorem one_sub_two_pow_neg_lt_prod_linearIndep {r k : ℕ} (hr : 1 ≤ r) :
    1 - (2 : ℝ)⁻¹ ^ k <
      ∏ i ∈ Finset.range r, ((2 : ℝ) ^ (r + k) - (2 : ℝ) ^ i) / ((2 : ℝ) ^ (r + k) - 1) := by
  let f : ℕ → ℝ := fun i ↦ (2 : ℝ) ^ i / (2 : ℝ) ^ (r + k)
  have hf_bdd : ∀ i ∈ Finset.range r, 0 ≤ f i ∧ f i ≤ 1 := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    exact ⟨by positivity, div_le_one_of_le₀
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)⟩
  have hterm : ∀ i ∈ Finset.range r,
      1 - f i ≤ ((2 : ℝ) ^ (r + k) - (2 : ℝ) ^ i) / ((2 : ℝ) ^ (r + k) - 1) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hpow_le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ (r + k) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (r + k) - 1 := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (r + k) := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    have h1f : 1 - f i = ((2 : ℝ) ^ (r + k) - (2 : ℝ) ^ i) / (2 : ℝ) ^ (r + k) := by
      simp [f, sub_div]
    rw [h1f]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hpow_le) hden_pos (by linarith)
  let g : ℕ → ℝ := fun i ↦ if i < r then f i else 0
  have hg_bdd : ∀ i, 0 ≤ g i ∧ g i ≤ 1 := fun i ↦ by
    dsimp only [g]
    split_ifs with hi
    · exact hf_bdd i (Finset.mem_range.mpr hi)
    · norm_num
  have hprod_ge :
      1 - ∑ i ∈ Finset.range r, f i ≤
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ (r + k) - (2 : ℝ) ^ i) / ((2 : ℝ) ^ (r + k) - 1) := by
    have hweier := one_sub_sum_le_prod_one_sub hg_bdd r
    have hsum_eq : ∑ i ∈ Finset.range r, g i = ∑ i ∈ Finset.range r, f i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [g, Finset.mem_range.mp hi]
    have hprod_eq : ∏ i ∈ Finset.range r, (1 - g i) = ∏ i ∈ Finset.range r, (1 - f i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [g, Finset.mem_range.mp hi]
    rw [hsum_eq, hprod_eq] at hweier
    exact hweier.trans (Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (hf_bdd i hi).2) hterm)
  have hsum_val : ∑ i ∈ Finset.range r, f i = ((2 : ℝ) ^ r - 1) / (2 : ℝ) ^ (r + k) := by
    simp_rw [f, ← Finset.sum_div, sum_two_pow_range]
  have hsum_lt : ((2 : ℝ) ^ r - 1) / (2 : ℝ) ^ (r + k) < (2 : ℝ)⁻¹ ^ k := by
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (r + k) := by positivity
    have hlt : ((2 : ℝ) ^ r - 1) / (2 : ℝ) ^ (r + k) < (2 : ℝ) ^ r / (2 : ℝ) ^ (r + k) :=
      div_lt_div_of_pos_right (by linarith) hden_pos
    have hpow_eq : (2 : ℝ) ^ r / (2 : ℝ) ^ (r + k) = (2 : ℝ)⁻¹ ^ k := by
      rw [pow_add, inv_pow]
      have hr0 : (2 : ℝ) ^ r ≠ 0 := by positivity
      have hk0 : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hr0, hk0]
    exact hlt.trans_eq hpow_eq
  linarith

/-- Strict lower bound `1 - 2^(-k) < #(linearIndepHypergraph r k).edges * r! / (2^(r + k) - 1)^r`
for every `1 ≤ r`. -/
theorem one_sub_two_pow_neg_lt_density_linearIndepHypergraph {r k : ℕ} (hr : 1 ≤ r) :
    1 - (2 : ℝ)⁻¹ ^ k <
      (#(linearIndepHypergraph r k).edges : ℝ) * (r.factorial : ℝ) /
        ((2 ^ (r + k) - 1 : ℕ) : ℝ) ^ r := by
  have hmul :
      (#(linearIndepHypergraph r k).edges : ℝ) * (r.factorial : ℝ) =
        ∏ i ∈ Finset.range r, ((2 : ℝ) ^ (r + k) - (2 : ℝ) ^ i) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (card_edges_linearIndepHypergraph_mul_factorial r k)
    push_cast at hnat
    refine hnat.trans (Finset.prod_congr rfl fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) (by omega))]
    push_cast; rfl
  have hden : ((2 ^ (r + k) - 1 : ℕ) : ℝ) ^ r =
      ∏ _i ∈ Finset.range r, ((2 : ℝ) ^ (r + k) - 1) := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      Finset.prod_const, Finset.card_range]
  rw [hmul, hden, ← Finset.prod_div_distrib]
  exact one_sub_two_pow_neg_lt_prod_linearIndep hr

end LinearIndepCount

/-! ### 2. Plotkin obstruction to daisy embeddings -/

section PlotkinObstruction

private lemma not_embeds_daisyHypergraph_of_plotkin_aux {r k s t : ℕ}
    (hsr : s ≤ r) (hst : s ≤ t) (hks : k + s < t) (ht : t < 2 * (s + 1))
    (hplotkin : 2 * ((s + 1) / (2 * (s + 1) - t)) < 2 ^ (t - (k + s)))
    (f : Fin t ⊕ Fin (r - s) → TauCeti.NonzeroBitVec (r + k))
    (hfinj : Function.Injective f)
    (hfhom : (daisyHypergraph r s t).IsHom (linearIndepHypergraph r k) f) : False := by
  classical
  obtain ⟨e₀, _, he₀_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin t))) (by simpa using hst)
  let stemFinset : Finset (Fin t ⊕ Fin (r - s)) :=
    (Finset.univ : Finset (Fin (r - s))).map ⟨Sum.inr, Sum.inr_injective⟩
  let e_base : Finset (Fin t ⊕ Fin (r - s)) :=
    e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ stemFinset
  have he_base_img : e_base.image f ∈ (linearIndepHypergraph r k).edges :=
    (TauCeti.UniformHypergraph.isHom_iff.mp hfhom) e_base
      (mem_edges_daisyHypergraph_iff.mpr ⟨hsr, e₀, he₀_card, rfl⟩)
  have hli_base := (mem_edges_linearIndepHypergraph_iff.mp he_base_img).2
  let gStem : Fin (r - s) → (Fin (r + k) → ZMod 2) := fun j ↦ (f (Sum.inr j)).1
  have hgStem : LinearIndependent (ZMod 2) gStem := by
    let ι_stem : Fin (r - s) → ↥(e_base.image f) := fun j ↦
      ⟨f (Sum.inr j), Finset.mem_image_of_mem f
        (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩))⟩
    exact hli_base.comp ι_stem fun _ _ h ↦ Sum.inr_injective (hfinj (congrArg Subtype.val h))
  let W : Submodule (ZMod 2) (Fin (r + k) → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range gStem)
  have hQ_sum := Submodule.finrank_quotient_add_finrank W
  rw [finrank_span_eq_card hgStem, Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hQ_sum
  have hQ_finrank :
      Module.finrank (ZMod 2) ((Fin (r + k) → ZMod 2) ⧸ W) =
        Module.finrank (ZMod 2) (Fin (k + s) → ZMod 2) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  let eQ : ((Fin (r + k) → ZMod 2) ⧸ W) ≃ₗ[ZMod 2] (Fin (k + s) → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ hQ_finrank
  let π : (Fin (r + k) → ZMod 2) →ₗ[ZMod 2] (Fin (k + s) → ZMod 2) :=
    eQ.toLinearMap.comp W.mkQ
  let A : Matrix (Fin (k + s)) (Fin t) (ZMod 2) :=
    Matrix.of fun row i ↦ π ((f (Sum.inl i)).1) row
  have hA_col : ∀ i : Fin t, A.col i = π ((f (Sum.inl i)).1) := fun _ ↦ rfl
  have hcols_s : ∀ σ : Finset (Fin t), σ.card = s →
      LinearIndependent (ZMod 2) (fun i : σ ↦ A.col i) := by
    intro σ hσ_card
    let e_σ : Finset (Fin t ⊕ Fin (r - s)) :=
      σ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ stemFinset
    have he_σ_img : e_σ.image f ∈ (linearIndepHypergraph r k).edges :=
      (TauCeti.UniformHypergraph.isHom_iff.mp hfhom) e_σ
        (mem_edges_daisyHypergraph_iff.mpr ⟨hsr, σ, hσ_card, rfl⟩)
    have hli_σ := (mem_edges_linearIndepHypergraph_iff.mp he_σ_img).2
    let ψ : ↥σ ⊕ Fin (r - s) → ↥(e_σ.image f) :=
      Sum.elim
        (fun i ↦ ⟨f (Sum.inl i.1), Finset.mem_image_of_mem f
          (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩))⟩)
        (fun j ↦ ⟨f (Sum.inr j), Finset.mem_image_of_mem f
          (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩))⟩)
    have hψ_inj : Function.Injective ψ := by
      intro x₁ x₂ hx
      rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (hfinj (congrArg Subtype.val hx))))
      · have h := hfinj (congrArg Subtype.val hx); cases h
      · have h := hfinj (congrArg Subtype.val hx); cases h
      · exact congrArg Sum.inr (Sum.inr_injective (hfinj (congrArg Subtype.val hx)))
    have hli_sum :
        LinearIndependent (ZMod 2)
          (Sum.elim (fun i : σ ↦ (f (Sum.inl i.1)).1) gStem) := by
      have hcomp :
          Sum.elim (fun i : σ ↦ (f (Sum.inl i.1)).1) gStem =
            (fun v : e_σ.image f ↦ v.1.1) ∘ ψ := by
        ext x; rcases x with i | j <;> rfl
      rw [hcomp]
      exact hli_σ.comp ψ hψ_inj
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hπ_sum : π (∑ a : σ, c a • (f (Sum.inl a.1)).1) = 0 := by
      rw [map_sum]; simp_rw [map_smul, ← hA_col]; exact hc
    have hmkQ : W.mkQ (∑ a : σ, c a • (f (Sum.inl a.1)).1) = 0 :=
      eQ.injective (by change π _ = eQ 0; rw [hπ_sum, map_zero])
    have hmemW : (∑ a : σ, c a • (f (Sum.inl a.1)).1) ∈ W :=
      (Submodule.Quotient.mk_eq_zero W).mp hmkQ
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmemW
    let w : ↥σ ⊕ Fin (r - s) → ZMod 2 := Sum.elim c (fun j ↦ -d j)
    have hzero :
        ∑ x : ↥σ ⊕ Fin (r - s),
          w x • Sum.elim (fun a : σ ↦ (f (Sum.inl a.1)).1) gStem x = 0 := by
      rw [Fintype.sum_sum_type]
      have hleft :
          ∑ a : σ, w (Sum.inl a) • (f (Sum.inl a.1)).1 =
            ∑ a : σ, c a • (f (Sum.inl a.1)).1 := rfl
      have hright :
          ∑ j : Fin (r - s), w (Sum.inr j) • gStem j =
            -(∑ j : Fin (r - s), d j • gStem j) := by
        simp_rw [w, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
      change (∑ a : σ, w (Sum.inl a) • (f (Sum.inl a.1)).1) +
        (∑ j : Fin (r - s), w (Sum.inr j) • gStem j) = 0
      rw [hleft, hright, hd, add_neg_cancel]
    exact Fintype.linearIndependent_iff.mp hli_sum w hzero (Sum.inl i)
  let C : TauCeti.LinearCode (ZMod 2) (Fin t) := A.checkedBy
  have hC_pcm : C.IsParityCheckMatrix A := Matrix.isParityCheckMatrix_checkedBy A
  have hA_rank : A.rank ≤ k + s := by
    rw [Matrix.rank]
    have hle := Submodule.finrank_le (LinearMap.range A.mulVecLin)
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  have hC_dim : t - (k + s) ≤ Module.finrank (ZMod 2) C := by
    rw [Matrix.finrank_checkedBy, Fintype.card_fin]; omega
  have hC_pos : 0 < Module.finrank (ZMod 2) C := by omega
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hC_pos; omega
  have hC_card : 2 ^ (t - (k + s)) ≤ Nat.card (C : Set (Fin t → ZMod 2)) := by
    rw [SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_eq_fintype_card, ZMod.card]
    exact Nat.pow_le_pow_right (by decide) hC_dim
  have hC_dist : s + 1 ≤ (C : Set (Fin t → ZMod 2)).hammingMinDist := by
    rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset
      hC_ne hC_pcm (by omega)]
    intro τ hτ
    obtain ⟨σ, hτσ, hσ_card⟩ :=
      Finset.exists_superset_card_eq (by omega : τ.card ≤ s) (by simpa using hst)
    exact (hcols_s σ hσ_card).comp (fun x : τ ↦ (⟨x.1, hτσ x.2⟩ : σ))
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : σ ↦ z.1) h)
  let d := (C : Set (Fin t → ZMod 2)).hammingMinDist
  have hplot := TauCeti.plotkin_binary_natCard_le (C := (C : Set (Fin t → ZMod 2)))
    (by simp) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at hplot
  change Nat.card (C : Set (Fin t → ZMod 2)) ≤ 2 * (d / (2 * d - t)) at hplot
  have hdiv_le : d / (2 * d - t) ≤ (s + 1) / (2 * (s + 1) - t) := by
    let m := d / (2 * d - t)
    have hm_mul : m * (2 * d - t) ≤ d := Nat.div_mul_le_self d (2 * d - t)
    have hcross : d * (2 * (s + 1) - t) ≤ (s + 1) * (2 * d - t) := by
      have hd_pos : s + 1 ≤ d := hC_dist
      zify [show t ≤ 2 * (s + 1) by omega, show t ≤ 2 * d by omega]
      nlinarith
    have hprod : m * (2 * (s + 1) - t) * (2 * d - t) ≤ (s + 1) * (2 * d - t) :=
      calc m * (2 * (s + 1) - t) * (2 * d - t)
          = (m * (2 * d - t)) * (2 * (s + 1) - t) := by ring
        _ ≤ d * (2 * (s + 1) - t) := Nat.mul_le_mul_right _ hm_mul
        _ ≤ (s + 1) * (2 * d - t) := hcross
    have hm_le : m * (2 * (s + 1) - t) ≤ s + 1 :=
      Nat.le_of_mul_le_mul_right hprod (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hm_le
  have hcontra := hC_card.trans (hplot.trans (Nat.mul_le_mul_left 2 hdiv_le))
  omega

/-- General Plotkin obstruction to embedding `daisyHypergraph r s t` into
`linearIndepHypergraph r k`. -/
theorem not_embeds_daisyHypergraph_linearIndepHypergraph
    {r k s t : ℕ} (hsr : s ≤ r) (hst : s ≤ t) (hks : k + s < t) (ht : t < 2 * (s + 1))
    (hplotkin : 2 * ((s + 1) / (2 * (s + 1) - t)) < 2 ^ (t - (k + s))) :
    ¬ (daisyHypergraph r s t).Embeds (linearIndepHypergraph r k) := by
  intro h
  rcases TauCeti.UniformHypergraph.embeds_iff.mp h with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  exact not_embeds_daisyHypergraph_of_plotkin_aux hsr hst hks ht hplotkin f hfinj hfhom

private lemma two_mul_lt_two_pow_of_four_le {ℓ : ℕ} (hℓ : 4 ≤ ℓ) : 2 * ℓ < 2 ^ ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ 4 ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ']
    omega

private lemma two_mul_lt_two_pow_sub_two {ℓ : ℕ} (hℓ : 7 ≤ ℓ) : 2 * ℓ < 2 ^ (ℓ - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ 5 ≤ 2 ^ (m + 7 - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show m + 1 + 7 - 2 = (m + 7 - 2) + 1 by omega, pow_succ']
    omega

/-- Plotkin obstruction at parameters `s = k + 2 * Nat.log 2 k`, `t = 2 * k + 3 * Nat.log 2 k`
for all `16 ≤ k` and `s ≤ r`. -/
theorem not_embeds_daisyHypergraph_linearIndepHypergraph_of_le
    {k r : ℕ} (hk : 16 ≤ k) (hr : k + 2 * Nat.log 2 k ≤ r) :
    ¬ (daisyHypergraph r (k + 2 * Nat.log 2 k) (2 * k + 3 * Nat.log 2 k)).Embeds
        (linearIndepHypergraph r k) := by
  set ℓ := Nat.log 2 k
  have hℓ : 4 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (by omega)
  have hk_lt : k < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hpow_split : 2 ^ (ℓ + 1) = 4 * 2 ^ (ℓ - 1) := by
    rw [show ℓ + 1 = (ℓ - 1) + 2 by omega, pow_add]; ring
  have hpow_l : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
  have hlt_num : k + 2 * ℓ + 1 < 2 ^ (ℓ - 1) * (ℓ + 2) := by
    have h2l : 2 * ℓ < 2 ^ ℓ := two_mul_lt_two_pow_of_four_le hℓ
    have hmul : 2 * 2 ^ (ℓ - 1) ≤ (ℓ - 2) * 2 ^ (ℓ - 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hq : (k + 2 * ℓ + 1) / (ℓ + 2) < 2 ^ (ℓ - 1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_num
  have hplot :
      2 * ((k + 2 * ℓ + 1) / (2 * (k + 2 * ℓ + 1) - (2 * k + 3 * ℓ))) <
        2 ^ (2 * k + 3 * ℓ - (k + (k + 2 * ℓ))) := by
    rw [show 2 * (k + 2 * ℓ + 1) - (2 * k + 3 * ℓ) = ℓ + 2 by omega,
      show 2 * k + 3 * ℓ - (k + (k + 2 * ℓ)) = ℓ by omega, hpow_l]
    omega
  exact not_embeds_daisyHypergraph_linearIndepHypergraph hr (by omega) (by omega) (by omega) hplot

/-- Plotkin obstruction for `linearIndepHypergraph r (k + 1)` at parameters
`s = k + 2 * Nat.log 2 k`, `t = 2 * k + 3 * Nat.log 2 k` for all `128 ≤ k` and `s ≤ r`. -/
theorem not_embeds_daisyHypergraph_linearIndepHypergraph_succ
    {k r : ℕ} (hk : 128 ≤ k) (hr : k + 2 * Nat.log 2 k ≤ r) :
    ¬ (daisyHypergraph r (k + 2 * Nat.log 2 k) (2 * k + 3 * Nat.log 2 k)).Embeds
        (linearIndepHypergraph r (k + 1)) := by
  set ℓ := Nat.log 2 k
  have hℓ : 7 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (by omega)
  have hk_lt : k < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hpow_split : 2 ^ (ℓ + 1) = 8 * 2 ^ (ℓ - 2) := by
    rw [show ℓ + 1 = (ℓ - 2) + 3 by omega, pow_add]; ring
  have hpow_l1 : 2 ^ (ℓ - 1) = 2 * 2 ^ (ℓ - 2) := by
    conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ']
  have hlt_num : k + 2 * ℓ + 1 < 2 ^ (ℓ - 2) * (ℓ + 2) := by
    have h2l : 2 * ℓ < 2 ^ (ℓ - 2) := two_mul_lt_two_pow_sub_two hℓ
    have hmul : 1 * 2 ^ (ℓ - 2) ≤ (ℓ - 6) * 2 ^ (ℓ - 2) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hq : (k + 2 * ℓ + 1) / (ℓ + 2) < 2 ^ (ℓ - 2) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt_num
  have hplot :
      2 * ((k + 2 * ℓ + 1) / (2 * (k + 2 * ℓ + 1) - (2 * k + 3 * ℓ))) <
        2 ^ (2 * k + 3 * ℓ - (k + 1 + (k + 2 * ℓ))) := by
    rw [show 2 * (k + 2 * ℓ + 1) - (2 * k + 3 * ℓ) = ℓ + 2 by omega,
      show 2 * k + 3 * ℓ - (k + 1 + (k + 2 * ℓ)) = ℓ - 1 by omega, hpow_l1]
    omega
  exact not_embeds_daisyHypergraph_linearIndepHypergraph hr (by omega) (by omega) (by omega) hplot

end PlotkinObstruction

/-! ### 3. Balanced hypergraph blowups and Lemma 2.1 -/

section Lemma21

private def balancedBlowup {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (m : ℕ) :
    TauCeti.UniformHypergraph r (V × Fin m) where
  edges := (Finset.univ : Finset (V × Fin m)).powersetCard r |>.filter
    fun e ↦ e.image Prod.fst ∈ H.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private lemma mem_edges_balancedBlowup_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : TauCeti.UniformHypergraph r V} {m : ℕ} {e : Finset (V × Fin m)} :
    e ∈ (balancedBlowup H m).edges ↔ e.card = r ∧ e.image Prod.fst ∈ H.edges := by
  simp [balancedBlowup, Finset.mem_powersetCard]

private lemma card_edges_balancedBlowup {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph r V) (m : ℕ) :
    #(balancedBlowup H m).edges = #H.edges * m ^ r := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e ↦ e.image Prod.fst)
    (s := (balancedBlowup H m).edges) (t := H.edges)
    (fun e he ↦ (mem_edges_balancedBlowup_iff.mp he).2)]
  have hfiber : ∀ e₀ ∈ H.edges,
      ((balancedBlowup H m).edges.filter (fun e ↦ e.image Prod.fst = e₀)).card = m ^ r := by
    intro e₀ he₀
    have he₀_card : e₀.card = r := H.edge_card e₀ he₀
    let g : (↥e₀ → Fin m) → Finset (V × Fin m) :=
      fun c ↦ e₀.attach.image (fun v ↦ (v.1, c v))
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ h
      funext v
      have hmem : (v.1, c₁ v) ∈ g c₂ := by
        rw [← h]; exact Finset.mem_image_of_mem _ (Finset.mem_attach e₀ v)
      rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
      have hvw : w = v := Subtype.ext (congrArg Prod.fst hw)
      subst hvw
      exact (congrArg Prod.snd hw).symm
    have hg_eq :
        (Finset.univ : Finset (↥e₀ → Fin m)).image g =
          (balancedBlowup H m).edges.filter (fun e ↦ e.image Prod.fst = e₀) := by
      ext e
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
        mem_edges_balancedBlowup_iff]
      constructor
      · rintro ⟨c, rfl⟩
        have hlift_inj : Function.Injective (fun v : ↥e₀ ↦ (v.1, c v)) :=
          fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
        have himg_fst : (g c).image Prod.fst = e₀ := by
          ext x
          rw [Finset.mem_image]
          constructor
          · rintro ⟨p, hp, rfl⟩
            rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
            exact v.2
          · intro hx
            exact ⟨(x, c ⟨x, hx⟩),
              Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach e₀ ⟨x, hx⟩, rfl⟩, rfl⟩
        have hg_card : (g c).card = r := by
          rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_attach, he₀_card]
        exact ⟨⟨hg_card, himg_fst ▸ he₀⟩, himg_fst⟩
      · rintro ⟨⟨he_card, _⟩, he_fst⟩
        have hinjOn : Set.InjOn Prod.fst (e : Set (V × Fin m)) :=
          Finset.card_image_iff.mp (by rw [he_fst, he₀_card, he_card])
        have hex_mem : ∀ v : ↥e₀, ∃ b : Fin m, (v.1, b) ∈ e := fun v ↦ by
          have hv : v.1 ∈ e.image Prod.fst := by rw [he_fst]; exact v.2
          rcases Finset.mem_image.mp hv with ⟨p, hp, hp1⟩
          exact ⟨p.2, by rwa [show (v.1, p.2) = p from Prod.ext hp1.symm rfl]⟩
        let c : ↥e₀ → Fin m := fun v ↦ Classical.choose (hex_mem v)
        refine ⟨c, ?_⟩
        ext ⟨x, b⟩
        simp only [g, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨y, hy, hyEq⟩
          have hy_eq : y = x := congrArg Prod.fst hyEq
          have hb_eq : c ⟨y, hy⟩ = b := congrArg Prod.snd hyEq
          subst hy_eq hb_eq
          exact Classical.choose_spec (hex_mem ⟨y, hy⟩)
        · intro hmem
          have hx : x ∈ e₀ := he_fst ▸ Finset.mem_image_of_mem Prod.fst hmem
          exact ⟨x, hx, hinjOn (Classical.choose_spec (hex_mem ⟨x, hx⟩)) hmem rfl⟩
    rw [← hg_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin, he₀_card]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private lemma exists_edge_containing_pair_daisy {r s t : ℕ}
    (hsr : s ≤ r) (hs2 : 2 ≤ s) (hst : s ≤ t)
    (u₁ u₂ : Fin t ⊕ Fin (r - s)) :
    ∃ e ∈ (daisyHypergraph r s t).edges, u₁ ∈ e ∧ u₂ ∈ e := by
  let S : Finset (Fin t) :=
    (match u₁ with | Sum.inl i => {i} | Sum.inr _ => ∅) ∪
      (match u₂ with | Sum.inl i => {i} | Sum.inr _ => ∅)
  have hScard : S.card ≤ s := by
    have h1 : (match u₁ with | Sum.inl i => ({i} : Finset (Fin t)) | Sum.inr _ => ∅).card ≤ 1 := by
      cases u₁ <;> simp
    have h2 : (match u₂ with | Sum.inl i => ({i} : Finset (Fin t)) | Sum.inr _ => ∅).card ≤ 1 := by
      cases u₂ <;> simp
    exact (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨e₀, hSe₀, he₀_card⟩ := Finset.exists_superset_card_eq hScard (by simpa using hst)
  let e : Finset (Fin t ⊕ Fin (r - s)) :=
    e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ : Finset (Fin (r - s))).map ⟨Sum.inr, Sum.inr_injective⟩
  refine ⟨e, mem_edges_daisyHypergraph_iff.mpr ⟨hsr, e₀, he₀_card, rfl⟩, ?_, ?_⟩
  · rcases u₁ with i₁ | j₁
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨i₁, hSe₀ (Finset.mem_union_left _ (Finset.mem_singleton_self i₁)), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j₁, Finset.mem_univ j₁, rfl⟩)
  · rcases u₂ with i₂ | j₂
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨i₂, hSe₀ (Finset.mem_union_right _ (Finset.mem_singleton_self i₂)), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j₂, Finset.mem_univ j₂, rfl⟩)

private lemma not_embeds_daisyHypergraph_balancedBlowup {r s t m : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {H : TauCeti.UniformHypergraph r V}
    (hsr : s ≤ r) (hs2 : 2 ≤ s) (hst : s ≤ t)
    (hfree : ¬ (daisyHypergraph r s t).Embeds H) :
    ¬ (daisyHypergraph r s t).Embeds (balancedBlowup H m) := by
  intro hemb
  rcases TauCeti.UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases TauCeti.UniformHypergraph.isEmbed_iff.mp hf with ⟨_, hfhom⟩
  let g : Fin t ⊕ Fin (r - s) → V := fun u ↦ (f u).1
  have hginj : Function.Injective g := by
    intro u₁ u₂ hgu
    by_contra hne
    obtain ⟨e, he_mem, hu₁, hu₂⟩ := exists_edge_containing_pair_daisy hsr hs2 hst u₁ u₂
    have he_img : e.image f ∈ (balancedBlowup H m).edges :=
      (TauCeti.UniformHypergraph.isHom_iff.mp hfhom) e he_mem
    rcases mem_edges_balancedBlowup_iff.mp he_img with ⟨_, hef_H⟩
    have hcard_eq : (e.image g).card = e.card := by
      have himg : e.image g = (e.image f).image Prod.fst := by rw [Finset.image_image]; rfl
      rw [himg, H.edge_card _ hef_H, (daisyHypergraph r s t).edge_card e he_mem]
    exact hne (Finset.card_image_iff.mp hcard_eq hu₁ hu₂ hgu)
  refine hfree (TauCeti.UniformHypergraph.embeds_iff.mpr
    ⟨g, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨hginj, TauCeti.UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  have himg : e.image g = (e.image f).image Prod.fst := by rw [Finset.image_image]; rfl
  rw [himg]
  exact (mem_edges_balancedBlowup_iff.mp
    ((TauCeti.UniformHypergraph.isHom_iff.mp hfhom) e he)).2

/-- For every `16 ≤ k` and `k + 2 * Nat.log 2 k ≤ r`, the Turán density of the daisy hypergraph
`D_r(k + 2 * Nat.log 2 k, 2 * k + 3 * Nat.log 2 k)` is strictly larger than `1 - 2^(-k)`. -/
theorem one_sub_two_pow_neg_lt_singleTuranDensity_daisyHypergraph
    {k r : ℕ} (hk : 16 ≤ k) (hr : k + 2 * Nat.log 2 k ≤ r) :
    1 - (2 : ℝ)⁻¹ ^ k <
      TauCeti.UniformHypergraph.singleTuranDensity
        (daisyHypergraph r (k + 2 * Nat.log 2 k) (2 * k + 3 * Nat.log 2 k)) := by
  set ℓ := Nat.log 2 k
  set s := k + 2 * ℓ
  set t := 2 * k + 3 * ℓ
  have hℓ : 4 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (by omega)
  have hs2 : 2 ≤ s := by omega
  have hr1 : 1 ≤ r := by omega
  have hst : s ≤ t := by omega
  let B := linearIndepHypergraph r k
  have hfreeB : ¬ (daisyHypergraph r s t).Embeds B :=
    not_embeds_daisyHypergraph_linearIndepHypergraph_of_le hk hr
  let N : ℕ := 2 ^ (r + k) - 1
  have hN_card : Fintype.card (TauCeti.NonzeroBitVec (r + k)) = N :=
    TauCeti.card_nonzeroBitVec (r + k)
  have hN_pos : 1 ≤ N := by
    have hpow : 2 ≤ 2 ^ (r + k) :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (r + k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdens_lt :
      1 - (2 : ℝ)⁻¹ ^ k < (r.factorial : ℝ) * (#B.edges : ℝ) / (N : ℝ) ^ r := by
    rw [mul_comm (r.factorial : ℝ) (#B.edges : ℝ)]
    exact one_sub_two_pow_neg_lt_density_linearIndepHypergraph hr1
  have hdens_le :
      (r.factorial : ℝ) * (#B.edges : ℝ) / (N : ℝ) ^ r ≤
        TauCeti.UniformHypergraph.singleTuranDensity (daisyHypergraph r s t) := by
    have htend :
        Tendsto (fun m : ℕ ↦ (r.factorial : ℝ) *
            (TauCeti.UniformHypergraph.singleTuranNumber (daisyHypergraph r s t) (N * m) : ℝ) /
              ((N * m : ℕ) : ℝ) ^ r)
          atTop (nhds (TauCeti.UniformHypergraph.singleTuranDensity (daisyHypergraph r s t))) := by
      have hmul_top : Tendsto (fun m : ℕ ↦ N * m) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_left m hN_pos)⟩
      exact (TauCeti.UniformHypergraph.tendsto_factorial_mul_singleTuranNumber_div_pow
        (daisyHypergraph r s t)).comp hmul_top
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hfreeM : ¬ (daisyHypergraph r s t).Embeds (balancedBlowup B m) :=
      not_embeds_daisyHypergraph_balancedBlowup hr hs2 hst hfreeB
    have hcard_le :
        #B.edges * m ^ r ≤
          TauCeti.UniformHypergraph.singleTuranNumber (daisyHypergraph r s t) (N * m) := by
      rw [← card_edges_balancedBlowup B m]
      have h := TauCeti.UniformHypergraph.card_edges_le_singleTuranNumber_of_fintype hfreeM
      rwa [Fintype.card_prod, hN_card, Fintype.card_fin] at h
    have hcard_real :
        (#B.edges : ℝ) * (m : ℝ) ^ r ≤
          (TauCeti.UniformHypergraph.singleTuranNumber (daisyHypergraph r s t) (N * m) : ℝ) := by
      exact_mod_cast hcard_le
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    calc (r.factorial : ℝ) * (#B.edges : ℝ) / (N : ℝ) ^ r
        = (r.factorial : ℝ) * ((#B.edges : ℝ) * (m : ℝ) ^ r) / ((N * m : ℕ) : ℝ) ^ r := by
          push_cast; rw [mul_pow]; field_simp [hm0, hN0]
      _ ≤ (r.factorial : ℝ) *
            (TauCeti.UniformHypergraph.singleTuranNumber (daisyHypergraph r s t) (N * m) : ℝ) /
              ((N * m : ℕ) : ℝ) ^ r :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_real (by positivity))
            (by positivity)
  exact hdens_lt.trans_le hdens_le

end Lemma21

/-! ### 4. Hitting all `d`-subcubes (Proposition 1.1) -/

section Proposition11

private lemma card_univ_filter_mem_verts {n : ℕ} (c : Subcube (Fin n)) :
    (Finset.univ.filter (· ∈ c.verts)).card = 2 ^ c.dim := by
  have hcfin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
  have hset : (Finset.univ.filter (· ∈ c.verts) : Set (Fin n → Bool)) = c.verts := by ext x; simp
  rw [← Set.ncard_coe_finset, hset, hcfin.ncard_verts]

private lemma sum_bernoulliWeight_disjoint {n : ℕ} (p : ℝ) (V : Finset (Fin n → Bool)) :
    (∑ S : Finset (Fin n → Bool),
      if Disjoint S V then TauCeti.UniformHypergraph.bernoulliWeight p S else 0) =
      (1 - p) ^ V.card := by
  let compEquiv : Finset (Fin n → Bool) ≃ Finset (Fin n → Bool) :=
    { toFun := fun S ↦ Finset.univ \ S
      invFun := fun T ↦ Finset.univ \ T
      left_inv := fun S ↦ Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
      right_inv := fun T ↦ Finset.sdiff_sdiff_eq_self (Finset.subset_univ T) }
  have hterm : ∀ S : Finset (Fin n → Bool),
      (if Disjoint S V then TauCeti.UniformHypergraph.bernoulliWeight p S else 0) =
        if V ⊆ compEquiv S then
          TauCeti.UniformHypergraph.bernoulliWeight (1 - p) (compEquiv S)
        else 0 := fun S ↦ by
    have hdisj : Disjoint S V ↔ V ⊆ compEquiv S := by
      rw [Finset.disjoint_left, Finset.subset_iff]
      refine forall_congr' fun x ↦ ?_
      simp only [compEquiv, Equiv.coe_fn_mk, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    have hwt :
        TauCeti.UniformHypergraph.bernoulliWeight p S =
          TauCeti.UniformHypergraph.bernoulliWeight (1 - p) (compEquiv S) := by
      rw [TauCeti.UniformHypergraph.bernoulliWeight_def,
        TauCeti.UniformHypergraph.bernoulliWeight_def]
      have hss : Finset.univ \ compEquiv S = S := Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
      change p ^ S.card * (1 - p) ^ (Finset.univ \ S).card =
        (1 - p) ^ (compEquiv S).card * (1 - (1 - p)) ^ (Finset.univ \ compEquiv S).card
      rw [hss, show 1 - (1 - p) = p by ring, mul_comm]; rfl
    simp only [hdisj, hwt]
  simp_rw [hterm]
  rw [Fintype.sum_equiv compEquiv _ (fun T ↦ if V ⊆ T then
      TauCeti.UniformHypergraph.bernoulliWeight (1 - p) T else 0) (fun _ ↦ rfl),
    ← Finset.sum_filter]
  exact TauCeti.UniformHypergraph.sum_bernoulliWeight_superset V (1 - p)

private lemma twenty_mul_add_two_le_two_pow {k : ℕ} (hk : 8 ≤ k) : 20 * k + 2 ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ 8 ≤ 2 ^ (m + 8) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show m + 1 + 8 = (m + 8) + 1 by omega, pow_succ']
    omega

private lemma exists_hitsAllSubcubes_medium {k n : ℕ} (hk : 128 ≤ k) (hn : n < 10 * k) :
    ∃ S : Finset (Fin n → Bool),
      (S.card : ℝ) < (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ n ∧
        HitsAllSubcubes S (2 * k + 3 * Nat.log 2 k) := by
  classical
  set ℓ := Nat.log 2 k
  set d := 2 * k + 3 * ℓ
  have hℓ : 7 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (by omega)
  let p : ℝ := (2 : ℝ)⁻¹ ^ (k + 2)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let C_d : Finset (Subcube (Fin n)) := Finset.univ.filter fun c : Subcube (Fin n) ↦ c.dim = d
  let denom : ℝ := (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ n
  have hdenom_pos : 0 < denom := by positivity
  let f : Finset (Fin n → Bool) → ℝ := fun S ↦
    (S.card : ℝ) / denom +
      ∑ c ∈ C_d, if Disjoint S (Finset.univ.filter (· ∈ c.verts)) then (1 : ℝ) else 0
  have hexp_card :
      (∑ S : Finset (Fin n → Bool),
        TauCeti.UniformHypergraph.bernoulliWeight p S * ((S.card : ℝ) / denom)) = 1 / 4 := by
    have hsum := TauCeti.UniformHypergraph.sum_bernoulliWeight_mul_card (V := Fin n → Bool) p
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
    have hmul :
        (∑ S : Finset (Fin n → Bool),
          TauCeti.UniformHypergraph.bernoulliWeight p S * ((S.card : ℝ) / denom)) =
          (∑ S : Finset (Fin n → Bool),
            TauCeti.UniformHypergraph.bernoulliWeight p S * (S.card : ℝ)) / denom := by
      simp_rw [Finset.sum_div, mul_div_assoc]
    rw [hmul, hsum]
    push_cast
    simp only [denom, p, pow_add]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h2k : (2 : ℝ)⁻¹ ^ k ≠ 0 := by positivity
    field_simp [h2, h2k]; norm_num
  have hexp_miss :
      (∑ S : Finset (Fin n → Bool),
        TauCeti.UniformHypergraph.bernoulliWeight p S *
          ∑ c ∈ C_d, if Disjoint S (Finset.univ.filter (· ∈ c.verts)) then (1 : ℝ) else 0) =
        (C_d.card : ℝ) * (1 - p) ^ (2 ^ d) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ c ∈ C_d,
        (∑ S : Finset (Fin n → Bool),
          TauCeti.UniformHypergraph.bernoulliWeight p S *
            if Disjoint S (Finset.univ.filter (· ∈ c.verts)) then (1 : ℝ) else 0) =
          (1 - p) ^ (2 ^ d) := fun c hc ↦ by
      have hc_dim : c.dim = d := (Finset.mem_filter.mp hc).2
      have hif : ∀ S : Finset (Fin n → Bool),
          TauCeti.UniformHypergraph.bernoulliWeight p S *
            (if Disjoint S (Finset.univ.filter (· ∈ c.verts)) then (1 : ℝ) else 0) =
            if Disjoint S (Finset.univ.filter (· ∈ c.verts)) then
              TauCeti.UniformHypergraph.bernoulliWeight p S else 0 := fun S ↦ by
        split_ifs <;> ring
      simp_rw [hif]
      rw [sum_bernoulliWeight_disjoint, card_univ_filter_mem_verts, hc_dim]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hCd_card : (C_d.card : ℝ) ≤ (2 : ℝ) ^ (20 * k) := by
    have hnat : C_d.card ≤ 2 ^ (20 * k) := by
      calc C_d.card ≤ Fintype.card (Subcube (Fin n)) := Finset.card_le_univ C_d
        _ = 3 ^ n := by rw [Subcube.card_subcube, Fintype.card_fin]
        _ ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
        _ = 2 ^ (2 * n) := by rw [show 4 = 2 ^ 2 by decide, ← pow_mul]
        _ ≤ 2 ^ (20 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hexp_bound : (1 - p) ^ (2 ^ d) ≤ (2 : ℝ)⁻¹ ^ (20 * k + 2) := by
    have h1p : 1 - p ≤ Real.exp (-p) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
    have hpow_exp : (1 - p) ^ (2 ^ d) ≤ (Real.exp (-p)) ^ (2 ^ d) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1p (2 ^ d)
    have hexp_mul : (Real.exp (-p)) ^ (2 ^ d) = Real.exp (-(((2 ^ d : ℕ) : ℝ) * p)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have harg_ge : ((20 * k + 2 : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) * p := by
      have hpow_le : 20 * k + 2 ≤ 2 ^ (k + 3 * ℓ - 2) :=
        (twenty_mul_add_two_le_two_pow (by omega)).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hreal_le : ((20 * k + 2 : ℕ) : ℝ) ≤ ((2 ^ (k + 3 * ℓ - 2) : ℕ) : ℝ) := by
        exact_mod_cast hpow_le
      have hsplit : d = (k + 2) + (k + 3 * ℓ - 2) := by omega
      have heq : ((2 ^ d : ℕ) : ℝ) * p = ((2 ^ (k + 3 * ℓ - 2) : ℕ) : ℝ) := by
        push_cast; rw [hsplit, pow_add]; simp only [p, inv_pow]
        have hne : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
        field_simp [hne]
      exact hreal_le.trans_eq heq.symm
    have hexp_le : Real.exp (-(((2 ^ d : ℕ) : ℝ) * p)) ≤ Real.exp (-((20 * k + 2 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (neg_le_neg harg_ge)
    have h2e : (2 : ℝ) ^ (20 * k + 2) ≤ Real.exp ((20 * k + 2 : ℕ) : ℝ) := by
      have h2lt : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ (20 * k + 2)
          ≤ (Real.exp 1) ^ (20 * k + 2) := pow_le_pow_left₀ (by norm_num) h2lt _
        _ = Real.exp (((20 * k + 2 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((20 * k + 2 : ℕ) : ℝ) := by rw [mul_one]
    have hinv_e : Real.exp (-((20 * k + 2 : ℕ) : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (20 * k + 2) := by
      rw [Real.exp_neg, inv_pow]; exact inv_anti₀ (by positivity) h2e
    exact hpow_exp.trans (hexp_mul ▸ hexp_le.trans hinv_e)
  have hmiss_le : (C_d.card : ℝ) * (1 - p) ^ (2 ^ d) ≤ 1 / 4 := by
    calc (C_d.card : ℝ) * (1 - p) ^ (2 ^ d)
        ≤ (2 : ℝ) ^ (20 * k) * (2 : ℝ)⁻¹ ^ (20 * k + 2) :=
          mul_le_mul hCd_card hexp_bound (by positivity) (by positivity)
      _ = 1 / 4 := by
          rw [inv_pow, pow_add]
          have hne : (2 : ℝ) ^ (20 * k) ≠ 0 := by positivity
          field_simp [hne]; norm_num
  have htotal :
      (∑ S : Finset (Fin n → Bool), TauCeti.UniformHypergraph.bernoulliWeight p S * f S) < 1 := by
    have hsplit :
        (∑ S : Finset (Fin n → Bool), TauCeti.UniformHypergraph.bernoulliWeight p S * f S) =
          (∑ S : Finset (Fin n → Bool),
            TauCeti.UniformHypergraph.bernoulliWeight p S * ((S.card : ℝ) / denom)) +
          (∑ S : Finset (Fin n → Bool),
            TauCeti.UniformHypergraph.bernoulliWeight p S *
              ∑ c ∈ C_d, if Disjoint S (Finset.univ.filter (· ∈ c.verts)) then (1 : ℝ) else 0) := by
      simp_rw [f, mul_add, Finset.sum_add_distrib]
    rw [hsplit, hexp_card, hexp_miss]; linarith
  have hex : ∃ S : Finset (Fin n → Bool), f S < 1 := by
    by_contra hnot; push Not at hnot
    have hge :
        1 ≤ ∑ S : Finset (Fin n → Bool), TauCeti.UniformHypergraph.bernoulliWeight p S * f S := by
      calc (1 : ℝ)
          = ∑ S : Finset (Fin n → Bool), TauCeti.UniformHypergraph.bernoulliWeight p S * 1 := by
            simp_rw [mul_one, TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one]
        _ ≤ ∑ S : Finset (Fin n → Bool), TauCeti.UniformHypergraph.bernoulliWeight p S * f S :=
            Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left (hnot S)
              (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hp0 hp1 S)
    linarith
  rcases hex with ⟨S, hSf⟩
  have hcard_lt : (S.card : ℝ) / denom < 1 := by
    have hsum_nonneg :
        0 ≤ ∑ c ∈ C_d, if Disjoint S (Finset.univ.filter (· ∈ c.verts)) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    change (S.card : ℝ) / denom + _ < 1 at hSf; linarith
  have hmiss_lt :
      (∑ c ∈ C_d, if Disjoint S (Finset.univ.filter (· ∈ c.verts)) then (1 : ℝ) else 0) < 1 := by
    have h1_nonneg : 0 ≤ (S.card : ℝ) / denom := by positivity
    change (S.card : ℝ) / denom + _ < 1 at hSf; linarith
  refine ⟨S, (div_lt_one hdenom_pos).mp hcard_lt, fun c hc ↦ ?_⟩
  have hc_mem : c ∈ C_d := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
  by_contra hno; push Not at hno
  have hdisj : Disjoint S (Finset.univ.filter (· ∈ c.verts)) := by
    rw [Finset.disjoint_left]; intro x hxS hxv
    exact hno x hxS (Finset.mem_filter.mp hxv).2
  have hsingle := Finset.single_le_sum (f := fun c' : Subcube (Fin n) ↦
      if Disjoint S (Finset.univ.filter (· ∈ c'.verts)) then (1 : ℝ) else 0)
    (fun _ _ ↦ by split_ifs <;> norm_num) hc_mem
  rw [ite_eq_left hdisj] at hsingle
  linarith

private lemma dite_nonzeroBitVec_val {m : ℕ} {P : Prop} [Decidable P]
    (a : P → TauCeti.NonzeroBitVec m) (b : ¬ P → TauCeti.NonzeroBitVec m) (h : P) :
    (dite P a b).1 = (a h).1 := by
  by_cases hp : P
  · rw [dite_eq_left hp]
  · exact absurd h hp

private lemma dite_nonzeroBitVec_val_neg {m : ℕ} {P : Prop} [Decidable P]
    (a : P → TauCeti.NonzeroBitVec m) (b : ¬ P → TauCeti.NonzeroBitVec m) (h : ¬ P) :
    (dite P a b).1 = (b h).1 := by
  by_cases hp : P
  · exact absurd hp h
  · rw [dite_eq_right hp]

private noncomputable def linearIndepRestrEquiv {n r k : ℕ} (e : Finset (Fin n)) (he : e.card = r) :
    {v : Fin n → TauCeti.NonzeroBitVec (r + k + 1) //
        LinearIndependent (ZMod 2) (fun i : e ↦ (v (i : Fin n)).1)} ≃
      {u : Fin r → (Fin (r + k + 1) → ZMod 2) // LinearIndependent (ZMod 2) u} ×
        ({i : Fin n // i ∉ e} → TauCeti.NonzeroBitVec (r + k + 1)) :=
  let φ : e ≃ Fin r := e.equivFinOfCardEq he
  let mkFun : {u : Fin r → (Fin (r + k + 1) → ZMod 2) // LinearIndependent (ZMod 2) u} ×
      ({i : Fin n // i ∉ e} → TauCeti.NonzeroBitVec (r + k + 1)) →
      Fin n → TauCeti.NonzeroBitVec (r + k + 1) :=
    fun ⟨⟨u, hu⟩, w⟩ i ↦ if hi : i ∈ e then ⟨u (φ ⟨i, hi⟩), hu.ne_zero _⟩ else w ⟨i, hi⟩
  { toFun := fun ⟨v, hv⟩ ↦
      (⟨fun j ↦ (v (φ.symm j).1).1, hv.comp φ.symm φ.symm.injective⟩, fun j ↦ v j.1)
    invFun := fun p ↦
      ⟨mkFun p, by
        rcases p with ⟨⟨u, hu⟩, w⟩
        convert hu.comp φ φ.injective using 1
        funext i
        exact dite_nonzeroBitVec_val
          (fun hi ↦ (⟨u (φ ⟨i.1, hi⟩), hu.ne_zero _⟩ : TauCeti.NonzeroBitVec (r + k + 1)))
          (fun hi ↦ w ⟨i.1, hi⟩) i.2⟩
    left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| funext fun i ↦ TauCeti.NonzeroBitVec.ext <| by
      dsimp only [mkFun]
      by_cases hi : i ∈ e
      · refine (dite_nonzeroBitVec_val _ _ hi).trans ?_
        exact congrArg (fun z : e ↦ (v z.1).1) (φ.symm_apply_apply ⟨i, hi⟩)
      · exact dite_nonzeroBitVec_val_neg _ _ hi
    right_inv := fun ⟨⟨u, hu⟩, w⟩ ↦ by
      ext j
      · simp [mkFun, φ.apply_symm_apply j]
      · simp [mkFun, j.2] }

private lemma exists_goodColoring_layer {n k r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ (v : Fin n → TauCeti.NonzeroBitVec (r + k + 1)) (B : Finset (Finset (Fin n))),
      (∀ e ∈ B, e.card = r) ∧
      (∀ e : Finset (Fin n), e.card = r → e ∉ B →
        LinearIndependent (ZMod 2) (fun i : e ↦ (v i.1).1)) ∧
      (B.card : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) * (n.choose r : ℝ) := by
  classical
  let V := TauCeti.NonzeroBitVec (r + k + 1)
  let N : ℕ := 2 ^ (r + k + 1) - 1
  have hN_card : Fintype.card V = N := TauCeti.card_nonzeroBitVec (r + k + 1)
  have hN_pos : 1 ≤ N := by
    have hpow : 2 ≤ 2 ^ (r + k + 1) :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (r + k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let good : (Fin n → V) → Finset (Finset (Fin n)) := fun v ↦
    ((Finset.univ : Finset (Fin n)).powersetCard r).filter
      (fun e : Finset (Fin n) ↦ LinearIndependent (ZMod 2) (fun i : e ↦ (v i.1).1))
  let bad : (Fin n → V) → Finset (Finset (Fin n)) := fun v ↦
    ((Finset.univ : Finset (Fin n)).powersetCard r).filter
      (fun e : Finset (Fin n) ↦ ¬ LinearIndependent (ZMod 2) (fun i : e ↦ (v i.1).1))
  have hgood_bad : ∀ v, (good v).card + (bad v).card = n.choose r := fun v ↦ by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n)).powersetCard r)
      (fun e : Finset (Fin n) ↦ LinearIndependent (ZMod 2) (fun i : e ↦ (v i.1).1))
    simpa [good, bad, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using h
  have hfiber : ∀ e ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      ((Finset.univ : Finset (Fin n → V)).filter
        (fun v ↦ LinearIndependent (ZMod 2) (fun i : e ↦ (v i.1).1))).card =
        (∏ i ∈ Finset.range r, (2 ^ (r + k + 1) - 2 ^ i)) * N ^ (n - r) := fun e he ↦ by
    have he_card : e.card = r := (Finset.mem_powersetCard.mp he).2
    have hnat := Nat.card_congr (linearIndepRestrEquiv (k := k) e he_card)
    rw [Nat.card_prod] at hnat
    have hli := card_linearIndependent (K := ZMod 2) (V := Fin (r + k + 1) → ZMod 2)
      (k := r) (by simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; omega)
    simp only [ZMod.card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hli
    rw [hli, Fin.prod_univ_eq_prod_range (fun i ↦ 2 ^ (r + k + 1) - 2 ^ i) r] at hnat
    have hcompl_card : Nat.card ({i : Fin n // i ∉ e} → V) = N ^ (n - r) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, hN_card]
      congr 1
      have hflt : Fintype.card {i : Fin n // i ∉ e} = (Finset.univ \ e).card := by
        rw [Fintype.card_subtype]; congr 1; ext i; simp
      rw [hflt, Finset.card_sdiff_of_subset (Finset.subset_univ e),
        Finset.card_univ, Fintype.card_fin, he_card]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
    rwa [hcompl_card] at hnat
  have hsum_good :
      ∑ v : Fin n → V, ((good v).card : ℝ) =
        (n.choose r : ℝ) *
          (∏ i ∈ Finset.range r, ((2 : ℝ) ^ (r + k + 1) - (2 : ℝ) ^ i)) * (N : ℝ) ^ (n - r) := by
    have hnat :
        ∑ v : Fin n → V, (good v).card =
          n.choose r * ((∏ i ∈ Finset.range r, (2 ^ (r + k + 1) - 2 ^ i)) * N ^ (n - r)) := by
      simp_rw [good, Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner :
          (∑ e ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            ∑ v : Fin n → V,
              if LinearIndependent (ZMod 2) (fun i : e ↦ (v i.1).1) then 1 else 0) =
            ∑ _e ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
              (∏ i ∈ Finset.range r, (2 ^ (r + k + 1) - 2 ^ i)) * N ^ (n - r) :=
        Finset.sum_congr rfl fun e he ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          exact hfiber e he
      rw [hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    rw [hcast, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) (by omega))]
    push_cast; rfl
  have hprod_lt :
      1 - (2 : ℝ)⁻¹ ^ (k + 1) <
        (∏ i ∈ Finset.range r, ((2 : ℝ) ^ (r + k + 1) - (2 : ℝ) ^ i)) / (N : ℝ) ^ r := by
    have h := one_sub_two_pow_neg_lt_prod_linearIndep (r := r) (k := k + 1) hr
    have hN_eq : (N : ℝ) ^ r = ∏ _i ∈ Finset.range r, ((2 : ℝ) ^ (r + (k + 1)) - 1) := by
      have h1 : 1 ≤ 2 ^ (r + (k + 1)) := Nat.one_le_two_pow
      have hsub : (N : ℝ) = (2 : ℝ) ^ (r + (k + 1)) - 1 := by
        simp only [N, show r + k + 1 = r + (k + 1) by omega]
        rw [Nat.cast_sub h1]
        push_cast; rfl
      rw [hsub, Finset.prod_const, Finset.card_range]
    rw [Finset.prod_div_distrib, ← hN_eq] at h
    simpa only [add_assoc] using h
  have hchoose_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hexp_gt :
      ((Fintype.card (Fin n → V) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) * (n.choose r : ℝ))) <
        ∑ v : Fin n → V, ((good v).card : ℝ) := by
    rw [hsum_good, Fintype.card_fun, Fintype.card_fin, hN_card]
    have hN_split : (N : ℝ) ^ n = (N : ℝ) ^ r * (N : ℝ) ^ (n - r) := by
      rw [← pow_add, Nat.add_sub_of_le hrn]
    push_cast
    rw [hN_split]
    have h2 :
        (n.choose r : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) * ((N : ℝ) ^ r * (N : ℝ) ^ (n - r)) <
          (n.choose r : ℝ) *
            ((∏ i ∈ Finset.range r, ((2 : ℝ) ^ (r + k + 1) - (2 : ℝ) ^ i)) / (N : ℝ) ^ r) *
              ((N : ℝ) ^ r * (N : ℝ) ^ (n - r)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprod_lt hchoose_pos) (by positivity)
    have hNr0 : (N : ℝ) ^ r ≠ 0 := by positivity
    calc ((N : ℝ) ^ r * (N : ℝ) ^ (n - r)) * ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) * (n.choose r : ℝ))
        = (n.choose r : ℝ) * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) * ((N : ℝ) ^ r * (N : ℝ) ^ (n - r)) := by
          ring
      _ < (n.choose r : ℝ) *
            ((∏ i ∈ Finset.range r, ((2 : ℝ) ^ (r + k + 1) - (2 : ℝ) ^ i)) / (N : ℝ) ^ r) *
              ((N : ℝ) ^ r * (N : ℝ) ^ (n - r)) := h2
      _ = (n.choose r : ℝ) * (∏ i ∈ Finset.range r, ((2 : ℝ) ^ (r + k + 1) - (2 : ℝ) ^ i)) *
            (N : ℝ) ^ (n - r) := by
          field_simp [hNr0]
  have hex :
      ∃ v : Fin n → V, (1 - (2 : ℝ)⁻¹ ^ (k + 1)) * (n.choose r : ℝ) < ((good v).card : ℝ) := by
    by_contra hnot; push Not at hnot
    have hle :
        ∑ v : Fin n → V, ((good v).card : ℝ) ≤
          (Fintype.card (Fin n → V) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) * (n.choose r : ℝ)) := by
      calc ∑ v : Fin n → V, ((good v).card : ℝ)
          ≤ ∑ _v : Fin n → V, ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) * (n.choose r : ℝ)) :=
            Finset.sum_le_sum fun v _ ↦ hnot v
        _ = (Fintype.card (Fin n → V) : ℝ) * ((1 - (2 : ℝ)⁻¹ ^ (k + 1)) * (n.choose r : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  rcases hex with ⟨v, hv⟩
  refine ⟨v, bad v, fun e he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2,
    fun e he hnot ↦ ?_, ?_⟩
  · by_contra hli
    exact hnot (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he⟩, hli⟩)
  · have hcast_gb : ((good v).card : ℝ) + ((bad v).card : ℝ) = (n.choose r : ℝ) := by
      exact_mod_cast hgood_bad v
    linarith

private lemma two_mul_add_one_lt_two_pow {ℓ : ℕ} (hℓ : 7 ≤ ℓ) : 2 * ℓ + 1 < 2 ^ ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ 7 ≤ 2 ^ (m + 7) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show m + 1 + 7 = (m + 7) + 1 by omega, pow_succ']
    omega

private lemma two_mul_log_add_one_lt {k : ℕ} (hk : 128 ≤ k) : 2 * Nat.log 2 k + 1 < k :=
  (two_mul_add_one_lt_two_pow (Nat.le_log_of_pow_le (by decide) (by omega))).trans_le
    (Nat.pow_log_le_self 2 (by omega))

private lemma sum_choose_range_lt {k n : ℕ} (hk : 128 ≤ k) (hn : 10 * k ≤ n) :
    ∑ r ∈ Finset.range (k + 2 * Nat.log 2 k), (n.choose r : ℝ) <
      (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ n := by
  set ℓ := Nat.log 2 k
  set s := k + 2 * ℓ
  have h2l : 2 * ℓ + 1 < k := two_mul_log_add_one_lt hk
  have hsum_le :
      (∑ r ∈ Finset.range s, (n.choose r : ℝ)) * (2 : ℝ)⁻¹ ^ s ≤ (3 / 2 : ℝ) ^ n := by
    calc (∑ r ∈ Finset.range s, (n.choose r : ℝ)) * (2 : ℝ)⁻¹ ^ s
        = ∑ r ∈ Finset.range s, (n.choose r : ℝ) * (2 : ℝ)⁻¹ ^ s := Finset.sum_mul _ _ _
      _ ≤ ∑ r ∈ Finset.range s, (n.choose r : ℝ) * (2 : ℝ)⁻¹ ^ r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (by norm_num) hr.le) (by positivity)
      _ ≤ ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * (2 : ℝ)⁻¹ ^ r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ ↦ by positivity
      _ = ((2 : ℝ)⁻¹ + 1) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [one_pow, mul_one, mul_comm]
      _ = (3 / 2 : ℝ) ^ n := by norm_num
  have hstep1 :
      ∑ r ∈ Finset.range s, (n.choose r : ℝ) ≤ (2 : ℝ) ^ s * (3 / 2 : ℝ) ^ n := by
    calc ∑ r ∈ Finset.range s, (n.choose r : ℝ)
        = ((∑ r ∈ Finset.range s, (n.choose r : ℝ)) * (2 : ℝ)⁻¹ ^ s) * (2 : ℝ) ^ s := by
          rw [mul_assoc, inv_pow]
          field_simp [(by positivity : (2 : ℝ) ^ s ≠ 0)]
      _ ≤ (3 / 2 : ℝ) ^ n * (2 : ℝ) ^ s := mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = (2 : ℝ) ^ s * (3 / 2 : ℝ) ^ n := mul_comm _ _
  have hpow_34 : (3 / 4 : ℝ) ^ n < (2 : ℝ)⁻¹ ^ (4 * k) := by
    have h1 : (3 / 4 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ (10 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h2 : (3 / 4 : ℝ) ^ (10 * k) < (2 : ℝ)⁻¹ ^ (4 * k) := by
      rw [pow_mul, pow_mul]
      exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
    exact h1.trans_lt h2
  have hpow_cmp : (2 : ℝ) ^ s * (3 / 4 : ℝ) ^ n < (2 : ℝ)⁻¹ ^ (k + 1) := by
    have h1 := mul_lt_mul_of_pos_left hpow_34 (by positivity : (0 : ℝ) < (2 : ℝ) ^ s)
    have h2 : (2 : ℝ) ^ s * (2 : ℝ)⁻¹ ^ (4 * k) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
      have h4k : 4 * k = s + (4 * k - s) := by omega
      conv_lhs => rw [h4k, pow_add (2 : ℝ)⁻¹ s (4 * k - s)]
      rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact h1.trans_le h2
  have hfinal : (2 : ℝ) ^ s * (3 / 2 : ℝ) ^ n < (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ n := by
    have hmul := mul_lt_mul_of_pos_right hpow_cmp (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    have hlhs : (2 : ℝ) ^ s * (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ n = (2 : ℝ) ^ s * (3 / 2 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rwa [hlhs] at hmul
  exact hstep1.trans_lt hfinal

private lemma exists_hitsAllSubcubes_large {k n : ℕ} (hk : 128 ≤ k) (hn : 10 * k ≤ n) :
    ∃ S : Finset (Fin n → Bool),
      (S.card : ℝ) < (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ n ∧
        HitsAllSubcubes S (2 * k + 3 * Nat.log 2 k) := by
  classical
  set ℓ := Nat.log 2 k
  set s := k + 2 * ℓ
  set d := 2 * k + 3 * ℓ
  have hℓ : 7 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (by omega)
  have hs2 : 2 ≤ s := by omega
  have h2l : 2 * ℓ + 1 < k := two_mul_log_add_one_lt hk
  have hsn : s ≤ n := by omega
  have hchoose :
      ∀ r ∈ Finset.Icc s n,
        ∃ (v : Fin n → TauCeti.NonzeroBitVec (r + k + 1)) (B : Finset (Finset (Fin n))),
          (∀ e ∈ B, e.card = r) ∧
          (∀ e : Finset (Fin n), e.card = r → e ∉ B →
            LinearIndependent (ZMod 2) (fun i : e ↦ (v i.1).1)) ∧
          (B.card : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) * (n.choose r : ℝ) := fun r hr ↦
    exists_goodColoring_layer (by have := (Finset.mem_Icc.mp hr).1; omega)
      (Finset.mem_Icc.mp hr).2
  let v : ∀ r, s ≤ r → r ≤ n → (Fin n → TauCeti.NonzeroBitVec (r + k + 1)) :=
    fun r hsr hrn ↦ Classical.choose (hchoose r (Finset.mem_Icc.mpr ⟨hsr, hrn⟩))
  let bad : ℕ → Finset (Finset (Fin n)) := fun r ↦
    if h : s ≤ r ∧ r ≤ n then
      Classical.choose (Classical.choose_spec (hchoose r (Finset.mem_Icc.mpr ⟨h.1, h.2⟩)))
    else ∅
  have hbad_mem_card : ∀ r ∈ Finset.Icc s n, ∀ e ∈ bad r, e.card = r := fun r hr e he ↦ by
    have hmem := Finset.mem_Icc.mp hr
    have hspec := Classical.choose_spec
      (Classical.choose_spec (hchoose r (Finset.mem_Icc.mpr ⟨hmem.1, hmem.2⟩)))
    simp only [bad, hmem.1, hmem.2, and_self, ↓reduceDIte] at he
    exact hspec.1 e he
  have hbad_good : ∀ r (hsr : s ≤ r) (hrn : r ≤ n) (e : Finset (Fin n)),
      e.card = r → e ∉ bad r →
        LinearIndependent (ZMod 2) (fun i : e ↦ (v r hsr hrn i.1).1) :=
    fun r hsr hrn e he hnot ↦ by
      have hspec := Classical.choose_spec
        (Classical.choose_spec (hchoose r (Finset.mem_Icc.mpr ⟨hsr, hrn⟩)))
      simp only [bad, hsr, hrn, and_self, ↓reduceDIte] at hnot
      exact hspec.2.1 e he hnot
  have hbad_card : ∀ r ∈ Finset.Icc s n,
      ((bad r).card : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) * (n.choose r : ℝ) := fun r hr ↦ by
    have hmem := Finset.mem_Icc.mp hr
    have hspec := Classical.choose_spec
      (Classical.choose_spec (hchoose r (Finset.mem_Icc.mpr ⟨hmem.1, hmem.2⟩)))
    simpa [bad, hmem.1, hmem.2] using hspec.2.2
  let T : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun X : Finset (Fin n) ↦ X.card < s ∨ (s ≤ X.card ∧ X ∈ bad X.card)
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun x ↦ Subcube.boolFunEquivFinset x ∈ T
  have hS_card : S.card = T.card := by
    refine Finset.card_bij (fun x _ ↦ Subcube.boolFunEquivFinset x)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subcube.boolFunEquivFinset.injective h)
      fun X hX ↦ ⟨Subcube.boolFunEquivFinset.symm X,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hX⟩,
        Subcube.boolFunEquivFinset.apply_symm_apply X⟩
  let T_small : Finset (Finset (Fin n)) := Finset.univ.filter fun X : Finset (Fin n) ↦ X.card < s
  let T_large : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun X : Finset (Fin n) ↦ s ≤ X.card ∧ X ∈ bad X.card
  have hT_card : T.card ≤ T_small.card + T_large.card := by
    calc T.card = (T_small ∪ T_large).card := by congr 1; ext X; simp [T, T_small, T_large]
      _ ≤ T_small.card + T_large.card := Finset.card_union_le _ _
  have hT_small_card :
      T_small.card = ∑ r ∈ Finset.range s, n.choose r := by
    have hpart :
        T_small =
          (Finset.range s).biUnion (fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r) := by
      ext X; simp [T_small, Finset.mem_powersetCard]
    have hdisj :
        Set.PairwiseDisjoint (Finset.range s : Set ℕ)
          (fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r) := by
      intro r₁ _ r₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro X hX₁ hX₂
      exact hne ((Finset.mem_powersetCard.mp hX₁).2.symm.trans (Finset.mem_powersetCard.mp hX₂).2)
    rw [hpart, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Finset.card_powersetCard]
  have hT_large_card :
      T_large.card = ∑ r ∈ Finset.Icc s n, (bad r).card := by
    have hpart : T_large = (Finset.Icc s n).biUnion bad := by
      ext X
      simp only [T_large, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc]
      constructor
      · rintro ⟨hsX, hXbad⟩
        exact ⟨X.card, ⟨hsX, by simpa using Finset.card_le_univ X⟩, hXbad⟩
      · rintro ⟨r, hr, hXbad⟩
        have hXr : X.card = r := hbad_mem_card r (Finset.mem_Icc.mpr hr) X hXbad
        rw [hXr]
        exact ⟨hr.1, hXbad⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc s n : Set ℕ) bad := by
      intro r₁ hr₁ r₂ hr₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro X hX₁ hX₂
      exact hne ((hbad_mem_card r₁ hr₁ X hX₁).symm.trans (hbad_mem_card r₂ hr₂ X hX₂))
    rw [hpart, Finset.card_biUnion hdisj]
  have hsmall_lt : (T_small.card : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ n := by
    rw [hT_small_card, Nat.cast_sum]
    exact sum_choose_range_lt hk hn
  have hlarge_lt : (T_large.card : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ n := by
    rw [hT_large_card, Nat.cast_sum]
    have hs_mem : s ∈ Finset.Icc s n := Finset.mem_Icc.mpr ⟨le_rfl, hsn⟩
    calc ∑ r ∈ Finset.Icc s n, ((bad r).card : ℝ)
        < ∑ r ∈ Finset.Icc s n, (2 : ℝ)⁻¹ ^ (k + 1) * (n.choose r : ℝ) :=
          Finset.sum_lt_sum (fun r hr ↦ (hbad_card r hr).le) ⟨s, hs_mem, hbad_card s hs_mem⟩
      _ = (2 : ℝ)⁻¹ ^ (k + 1) * ∑ r ∈ Finset.Icc s n, (n.choose r : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 1) * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
            (by positivity)
          · intro r hr; rw [Finset.mem_range]; have := (Finset.mem_Icc.mp hr).2; omega
          · intro _ _ _; positivity
      _ = (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ n := by
          congr 1; exact_mod_cast Nat.sum_range_choose n
  have hS_lt : (S.card : ℝ) < (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ n := by
    have hcast : (S.card : ℝ) ≤ (T_small.card : ℝ) + (T_large.card : ℝ) := by
      exact_mod_cast hS_card ▸ hT_card
    have hsum2 :
        (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ n + (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ) ^ n =
          (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ n := by
      rw [pow_succ']; ring
    linarith
  refine ⟨S, hS_lt, fun c hc ↦ ?_⟩
  by_contra hno; push Not at hno
  have hc_twos : c.twos.card = d := c.card_twos_eq_dim.trans hc
  have hdisj : Disjoint c.ones c.twos := c.disjoint_ones_twos
  have hcard_union : c.ones.card + d ≤ n := by
    rw [← hc_twos, ← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (c.ones ∪ c.twos)
  let r := c.ones.card + s
  have hsr : s ≤ r := by omega
  have hrn : r ≤ n := by omega
  have hrs_eq : r - s = c.ones.card := by omega
  let φ_twos : Fin d ≃ ↥c.twos := (c.twos.equivFinOfCardEq hc_twos).symm
  let φ_ones : Fin (r - s) ≃ ↥c.ones := (c.ones.equivFinOfCardEq hrs_eq.symm).symm
  let g : Fin d ⊕ Fin (r - s) → Fin n :=
    Sum.elim (fun j ↦ (φ_twos j).1) (fun m ↦ (φ_ones m).1)
  have hginj : Function.Injective g := by
    intro u₁ u₂ hu
    rcases u₁ with j₁ | m₁ <;> rcases u₂ with j₂ | m₂
    · exact congrArg Sum.inl (φ_twos.injective (Subtype.ext hu))
    · have hu' : (φ_twos j₁).1 = (φ_ones m₂).1 := hu
      exact (Finset.disjoint_left.mp hdisj (φ_ones m₂).2 (hu' ▸ (φ_twos j₁).2)).elim
    · have hu' : (φ_ones m₁).1 = (φ_twos j₂).1 := hu
      exact (Finset.disjoint_left.mp hdisj (φ_ones m₁).2 (hu' ▸ (φ_twos j₂).2)).elim
    · exact congrArg Sum.inr (φ_ones.injective (Subtype.ext hu))
  let vr := v r hsr hrn
  have hgood_X : ∀ e₀ : Finset (Fin d), e₀.card = s →
      LinearIndependent (ZMod 2)
        (fun i : ↥(c.ones ∪ e₀.map ⟨fun j ↦ (φ_twos j).1,
          fun _ _ h ↦ φ_twos.injective (Subtype.ext h)⟩) ↦ (vr i.1).1) := by
    intro e₀ he₀
    let E₀ : Finset (Fin n) :=
      e₀.map ⟨fun j ↦ (φ_twos j).1, fun _ _ h ↦ φ_twos.injective (Subtype.ext h)⟩
    let X : Finset (Fin n) := c.ones ∪ E₀
    have hE₀_sub : E₀ ⊆ c.twos := fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩; exact (φ_twos j).2
    have hX_disj : Disjoint c.ones E₀ := Finset.disjoint_of_subset_right hE₀_sub hdisj
    have hX_card : X.card = r := by
      rw [Finset.card_union_of_disjoint hX_disj, Finset.card_map, he₀]
    have hX_mem_c : Subcube.boolFunEquivFinset.symm X ∈ c.verts := by
      rw [← Subcube.mem_toFinsetFamily_iff_mem_verts, Subcube.mem_toFinsetFamily_iff]
      exact ⟨Finset.subset_union_left, Finset.union_subset Finset.subset_union_left
        (hE₀_sub.trans Finset.subset_union_right)⟩
    have hX_not_bad : X ∉ bad r := by
      intro hXb
      have hXT : X ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ X, Or.inr ⟨by omega, by rwa [hX_card]⟩⟩
      have hXS : Subcube.boolFunEquivFinset.symm X ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hXT⟩
      exact hno _ hXS hX_mem_c
    exact hbad_good r hsr hrn X hX_card hX_not_bad
  have himg_eq : ∀ e₀ : Finset (Fin d),
      (e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (r - s))).map ⟨Sum.inr, Sum.inr_injective⟩).image g =
        c.ones ∪ e₀.map ⟨fun j ↦ (φ_twos j).1,
          fun _ _ h ↦ φ_twos.injective (Subtype.ext h)⟩ := fun e₀ ↦ by
    ext y
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases hu with ⟨j, hj, rfl⟩ | ⟨m, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl (φ_ones m).2
    · rintro (hy1 | ⟨j, hj, rfl⟩)
      · exact ⟨Sum.inr (φ_ones.symm ⟨y, hy1⟩), Or.inr ⟨φ_ones.symm ⟨y, hy1⟩, rfl⟩,
          congrArg Subtype.val (φ_ones.apply_symm_apply ⟨y, hy1⟩)⟩
      · exact ⟨Sum.inl j, Or.inl ⟨j, hj, rfl⟩, rfl⟩
  let f : Fin d ⊕ Fin (r - s) → TauCeti.NonzeroBitVec (r + k + 1) := fun u ↦ vr (g u)
  have hfinj : Function.Injective f := by
    intro u₁ u₂ hfu
    by_contra hne
    obtain ⟨e, he_mem, hu₁, hu₂⟩ := exists_edge_containing_pair_daisy hsr hs2 (by omega) u₁ u₂
    rcases mem_edges_daisyHypergraph_iff.mp he_mem with ⟨_, e₀, he₀, rfl⟩
    have hli := hgood_X e₀ he₀
    have hgu₁' : g u₁ ∈
        c.ones ∪ e₀.map ⟨fun j ↦ (φ_twos j).1, fun _ _ h ↦ φ_twos.injective (Subtype.ext h)⟩ :=
      himg_eq e₀ ▸ Finset.mem_image_of_mem g hu₁
    have hgu₂' : g u₂ ∈
        c.ones ∪ e₀.map ⟨fun j ↦ (φ_twos j).1, fun _ _ h ↦ φ_twos.injective (Subtype.ext h)⟩ :=
      himg_eq e₀ ▸ Finset.mem_image_of_mem g hu₂
    have hgeq : g u₁ = g u₂ :=
      congrArg Subtype.val (hli.injective (congrArg Subtype.val hfu :
        (vr (⟨g u₁, hgu₁'⟩ : ↥(c.ones ∪ _)).1).1 = (vr (⟨g u₂, hgu₂'⟩ : ↥(c.ones ∪ _)).1).1))
    exact hne (hginj hgeq)
  have hfhom : (daisyHypergraph r s d).IsHom (linearIndepHypergraph r (k + 1)) f := by
    rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he
    rcases mem_edges_daisyHypergraph_iff.mp he with ⟨_, e₀, he₀, rfl⟩
    let X := c.ones ∪ e₀.map ⟨fun j ↦ (φ_twos j).1,
      fun _ _ h ↦ φ_twos.injective (Subtype.ext h)⟩
    have hli_X := hgood_X e₀ he₀
    have himg_X :
        (e₀.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ : Finset (Fin (r - s))).map ⟨Sum.inr, Sum.inr_injective⟩).image f =
          X.image vr := by dsimp only [X]; rw [← himg_eq e₀, Finset.image_image]; rfl
    have hvr_inj : Set.InjOn vr X := fun x hx y hy hxy ↦
      congrArg Subtype.val (hli_X.injective (congrArg Subtype.val hxy :
        (vr (⟨x, hx⟩ : X).1).1 = (vr (⟨y, hy⟩ : X).1).1))
    have hX_card : X.card = r := by
      have hsub : e₀.map ⟨fun j ↦ (φ_twos j).1,
          fun _ _ h ↦ φ_twos.injective (Subtype.ext h)⟩ ⊆ c.twos := fun y hy ↦ by
        rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩; exact (φ_twos j).2
      rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hsub hdisj),
        Finset.card_map, he₀]
    rw [himg_X, mem_edges_linearIndepHypergraph_iff]
    refine ⟨by rw [Finset.card_image_of_injOn hvr_inj, hX_card], ?_⟩
    let eqv : ↥(X.image vr) → ↥X := fun w ↦
      ⟨Classical.choose (Finset.mem_image.mp w.2),
        (Classical.choose_spec (Finset.mem_image.mp w.2)).1⟩
    have heqv_inj : Function.Injective eqv := fun w₁ w₂ h ↦ by
      have h1 := (Classical.choose_spec (Finset.mem_image.mp w₁.2)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp w₂.2)).2
      exact Subtype.ext (h1.symm.trans ((congrArg (fun z : ↥X ↦ vr z.1) h).trans h2))
    convert hli_X.comp eqv heqv_inj using 1
    funext w
    exact (congrArg Subtype.val (Classical.choose_spec (Finset.mem_image.mp w.2)).2).symm
  exact not_embeds_daisyHypergraph_linearIndepHypergraph_succ hk hsr
    (TauCeti.UniformHypergraph.embeds_iff.mpr
      ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨hfinj, hfhom⟩⟩)

/-- For every `128 ≤ k` and every `n`, there exists a subset `S ⊆ {0, 1}^n` of cardinality
strictly less than `2^(-k) * 2^n` intersecting every subcube of dimension
`2 * k + 3 * Nat.log 2 k`. -/
theorem exists_hitsAllSubcubes_card_lt_two_pow_neg_mul {k : ℕ} (hk : 128 ≤ k) (n : ℕ) :
    ∃ S : Finset (Fin n → Bool),
      (S.card : ℝ) < (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ n ∧
        HitsAllSubcubes S (2 * k + 3 * Nat.log 2 k) := by
  by_cases hn_small : n < 2 * k + 3 * Nat.log 2 k
  · refine ⟨∅, by simp, fun c hc ↦ ?_⟩
    have hle : c.twos.card ≤ n := by simpa using Finset.card_le_univ c.twos
    rw [c.card_twos_eq_dim, hc] at hle
    omega
  · by_cases hn_med : n < 10 * k
    · exact exists_hitsAllSubcubes_medium hk hn_med
    · exact exists_hitsAllSubcubes_large hk (by omega)

/-- For `128 ≤ k` and all `n`, the subcube hitting number satisfies
`subcubeHittingNumber n (2 * k + 3 * Nat.log 2 k) < 2^(-k) * 2^n`. -/
theorem subcubeHittingNumber_lt_two_pow_neg_mul {k : ℕ} (hk : 128 ≤ k) (n : ℕ) :
    (subcubeHittingNumber n (2 * k + 3 * Nat.log 2 k) : ℝ) < (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ n := by
  obtain ⟨S, hScard, hShits⟩ := exists_hitsAllSubcubes_card_lt_two_pow_neg_mul hk n
  have hle : (subcubeHittingNumber n (2 * k + 3 * Nat.log 2 k) : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast subcubeHittingNumber_le_card_of_hitsAllSubcubes hShits
  exact hle.trans_lt hScard

/-- For `128 ≤ k`, the asymptotic subcube hitting density satisfies
`gamma (2 * k + 3 * Nat.log 2 k) ≤ 2^(-k)`. -/
theorem gamma_le_two_pow_neg {k : ℕ} (hk : 128 ≤ k) :
    gamma (2 * k + 3 * Nat.log 2 k) ≤ (2 : ℝ)⁻¹ ^ k := by
  refine le_of_tendsto (tendsto_subcubeHittingNumber_div_two_pow (2 * k + 3 * Nat.log 2 k))
    (Eventually.of_forall fun n ↦ ?_)
  have hlt := subcubeHittingNumber_lt_two_pow_neg_mul hk n
  exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr hlt).le

end Proposition11

end Papers.arxiv_2403_16319
