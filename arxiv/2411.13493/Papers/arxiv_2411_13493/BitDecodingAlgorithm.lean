module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v2), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2411_13493.ListDecoding

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Formal Six-Step BSC Decoding Algorithm and Bit-Error Bound (Section 6.3)

Formalization of the 6-step randomized list-decoding algorithm and the entropy-to-bit-error
theorem (`main-2.tex:1295–1437`, Theorem 6.28) from `arXiv:2411.13493v2` by Emmanuel Abbe,
Colin Sandon, Vladyslav Shashkov, and Maryna Viazovska, *Polynomial Freiman-Ruzsa, Reed-Muller
codes and Shannon capacity*.

All statements are formulated directly on the canonical definitions of
`PaperLib.Combinatorics.Additive.EntropicRuzsa` (`Additive.uniformSubgroupPMF`,
`Additive.pmfCondEnt`), `Papers.arxiv_2411_13493.Defs` (`bscNoisePMF`, `codeChannelJointPMF`,
`codeCondEntropy`, `bitErrorProbAt`, `bitErrorProb`), and
`Papers.arxiv_2411_13493.ListDecoding` (`normCodeCondEnt`).

## Main declarations

- **Algorithm components**: `algoGamma`, `algoGamma_mem_Ioo`, `algoExpRate`, `algoExpRate_pos`,
  `corruptOnS`, `sampleSetPMF`, `sampleSetPMF_apply`, `pickMinOnS`, `pickMinOnS_mem`,
  `pickMinOnS_le`, `algoDecoder`.
- **Pairwise error and marginal analysis**: `pairwise_hamming_on_S_le`,
  `algo_pairwise_error_bound`, `corruptOnS_marginal_bsc`.
- **Main bit-error bounds**: `bitErrorProb_le_const_mul_rpow_one_third`,
  `theorem_listDecoding_bitErr_bound` (repaired Theorem 6.28).

## Formalization Notes

- Theorem 6.28 (`main-2.tex:1377`) states `d(C_i, δ) = o(1)` at the same channel parameter `δ`
  rather than at a strictly noisier parameter `δ' ∈ (δ, 1 / 2)` as required by Step 1 of the
  algorithm (`main-2.tex:1298`); formalized here with the sharp repaired hypothesis
  `δ' ∈ (δ, 1 / 2)` and `normCodeCondEnt (C i) δ' → 0`. This `δ' > δ` repair is documented in
  `README.md#formalization-notes` and backed by a counterexample on Reed–Muller codes in
  `ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2411_13493

section Helpers

private lemma zmod2_eq_zero_or_one : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
private lemma zmod2_add_self : ∀ b : ZMod 2, b + b = 0 := by decide
private lemma zmod2_add_eq_zero_iff : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
private lemma zmod2_ne_zero_iff : ∀ b : ZMod 2, b ≠ 0 ↔ b = 1 := by decide
private lemma zmod2_vec_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by simp [← add_assoc, zmod2_add_self]
private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ b : ZMod 2, f b = f 0 + f 1 := Fin.sum_univ_two f

private lemma prod_ite_const {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (a : ℝ) :
    (∏ i : ι, if p i then a else 1) = a ^ (Finset.univ.filter p).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p,
    show (∏ i ∈ Finset.univ.filter p, if p i then a else 1) = a ^ (Finset.univ.filter p).card from
      (Finset.prod_congr rfl fun _ hi ↦ by simp [(Finset.mem_filter.mp hi).2]).trans
        (Finset.prod_const a),
    Finset.prod_eq_one fun _ hi ↦ by simp [(Finset.mem_filter.mp hi).2], mul_one]

private lemma pmf_map_sum_toReal {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, (p.map f b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  have h1 : ∀ b : β, (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ by
      split_ifs <;> [exact p.apply_ne_top _; exact ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a) (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

private lemma pmf_bind_sum_toReal {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (g : β → ℝ) :
    ∑ b : β, (p.bind q b).toReal * g b = ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * g b := by
  have h1 : ∀ b : β, (p.bind q b).toReal = ∑ a : α, (p a).toReal * (q a b).toReal := fun b ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (p.apply_ne_top _) ((q _).apply_ne_top _)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc ..

private lemma sum_swap4_last {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (s : Finset δ) (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d ∈ s, f a b c d) =
      ∑ d ∈ s, ∑ a : α, ∑ b : β, ∑ c : γ, f a b c d := by
  calc _ = ∑ a : α, ∑ b : β, ∑ d ∈ s, ∑ c : γ, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a : α, ∑ d ∈ s, ∑ b : β, ∑ c : γ, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

private lemma bscCompose_eta {δ δ' : ℝ} (h12 : 1 - 2 * δ ≠ 0) :
    δ + (δ' - δ) / (1 - 2 * δ) - 2 * ((δ' - δ) / (1 - 2 * δ)) * δ = δ' := by
  rw [show δ + (δ' - δ) / (1 - 2 * δ) - 2 * ((δ' - δ) / (1 - 2 * δ)) * δ =
    δ + (δ' - δ) / (1 - 2 * δ) * (1 - 2 * δ) by ring, div_mul_cancel₀ _ h12]; ring

end Helpers

/-! ### 1. Six-Step Decoding Algorithm and Entropy-to-Bit-Error Bound -/

section DecodingAlgorithm

/-- Corruption probability `γ = 2 * (δ' - δ) / (1 - 2 * δ)` for coordinate resampling. -/
def algoGamma (δ δ' : ℝ) : ℝ := 2 * (δ' - δ) / (1 - 2 * δ)
lemma algoGamma_def (δ δ' : ℝ) : algoGamma δ δ' = 2 * (δ' - δ) / (1 - 2 * δ) := (rfl)
lemma algoGamma_mem_Ioo {δ δ' : ℝ} (hδδ' : δ < δ') (hδ' : δ' < 1 / 2) :
    0 < algoGamma δ δ' ∧ algoGamma δ δ' < 1 := by
  have h12 : 0 < 1 - 2 * δ := by linarith
  exact ⟨div_pos (by linarith) h12, (div_lt_one h12).mpr (by linarith)⟩

/-- Exponential pairwise error rate `C'(δ, δ') > 0` for the six-step decoding algorithm. -/
def algoExpRate (δ δ' : ℝ) : ℝ :=
  condBitProbMin (algoGamma δ δ' / 2) δ * (1 - Real.sqrt (4 * δ * (1 - δ)))
lemma algoExpRate_def (δ δ' : ℝ) :
    algoExpRate δ δ' =
      condBitProbMin (algoGamma δ δ' / 2) δ * (1 - Real.sqrt (4 * δ * (1 - δ))) := (rfl)
lemma algoExpRate_pos {δ δ' : ℝ} (hδ0 : 0 < δ) (hδδ' : δ < δ') (hδ' : δ' < 1 / 2) :
    0 < algoExpRate δ δ' := by
  obtain ⟨hg0, hg1⟩ := algoGamma_mem_Ioo hδδ' hδ'
  have hc_pos := condBitProbMin_pos (by linarith : 0 < algoGamma δ δ' / 2)
    (by linarith : algoGamma δ δ' / 2 < 1) hδ0 (by linarith)
  have hsq_lt1 : Real.sqrt (4 * δ * (1 - δ)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  exact mul_pos hc_pos (by linarith)

/-- Coordinate corruption map: replace coordinates in `s` by fresh bits `u`, keeping `y'`
elsewhere. -/
def corruptOnS {ι : Type*} (s : ι → Bool) (y' u : ι → ZMod 2) : ι → ZMod 2 :=
  fun i ↦ if s i then u i else y' i
lemma corruptOnS_def {ι : Type*} (s : ι → Bool) (y' u : ι → ZMod 2) :
    corruptOnS s y' u = fun i ↦ if s i then u i else y' i := (rfl)

/-- Subset indicator PMF `S` selecting each coordinate independently with probability `γ`. -/
def sampleSetPMF (ι : Type*) [Fintype ι] (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : PMF (ι → Bool) :=
  PMF.pi fun _ : ι ↦ PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then γ else 1 - γ)) (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1)]
      norm_num)
lemma sampleSetPMF_apply {ι : Type*} [Fintype ι] (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    (s : ι → Bool) :
    sampleSetPMF ι γ h0 h1 s = ∏ i : ι, ENNReal.ofReal (if s i then γ else 1 - γ) := (rfl)

private abbrev activeSet {ι : Type*} [Fintype ι] (s : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i ↦ s i = true
private abbrev beatsOnS {ι : Type*} [Fintype ι] (s : ι → Bool) (x z Λ : ι → ZMod 2) : Prop :=
  hammingWeightOn (activeSet s) (Λ + (x + z)) ≤ hammingWeightOn (activeSet s) z

/-- Minimum-distance selection on `S`: pick a codeword from `L` minimizing Hamming distance to `y'`
on `S`. -/
def pickMinOnS {ι : Type*} [Fintype ι] (L : Finset (ι → ZMod 2)) (s : ι → Bool)
    (y' : ι → ZMod 2) : ι → ZMod 2 := by
  classical
  let S := Finset.univ.filter fun i ↦ s i = true
  exact if h : L.Nonempty then
    (L.exists_min_image (fun Λ ↦ hammingWeightOn S (Λ + y')) h).choose
  else 0
lemma pickMinOnS_mem {ι : Type*} [Fintype ι] {L : Finset (ι → ZMod 2)} (hL : L.Nonempty)
    (s : ι → Bool) (y' : ι → ZMod 2) : pickMinOnS L s y' ∈ L := by
  classical
  unfold pickMinOnS; simp only [hL, ↓reduceDIte]
  exact (L.exists_min_image (fun Λ ↦ hammingWeightOn (Finset.univ.filter fun i ↦ s i = true)
    (Λ + y')) hL).choose_spec.1
lemma pickMinOnS_le {ι : Type*} [Fintype ι] {L : Finset (ι → ZMod 2)} (s : ι → Bool)
    (y' : ι → ZMod 2) {x : ι → ZMod 2} (hx : x ∈ L) :
    hammingWeightOn (Finset.univ.filter fun i ↦ s i = true) (pickMinOnS L s y' + y') ≤
      hammingWeightOn (Finset.univ.filter fun i ↦ s i = true) (x + y') := by
  classical
  have hL : L.Nonempty := ⟨x, hx⟩; unfold pickMinOnS; simp only [hL, ↓reduceDIte]
  exact (L.exists_min_image (fun Λ ↦ hammingWeightOn (Finset.univ.filter fun i ↦ s i = true)
    (Λ + y')) hL).choose_spec.2 x hx

/-- Six-step randomized list-to-bit decoder induced by a list map `L` and resampling rate `γ`. -/
def algoDecoder {ι : Type*} [Fintype ι] (L : (ι → ZMod 2) → Finset (ι → ZMod 2))
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : (ι → ZMod 2) → PMF (ι → ZMod 2) :=
  fun y' ↦ (sampleSetPMF ι γ hγ0 hγ1).bind fun s ↦
    (bscHalfPMF ι).map fun u ↦ pickMinOnS (L (corruptOnS s y' u)) s y'
lemma algoDecoder_def {ι : Type*} [Fintype ι] (L : (ι → ZMod 2) → Finset (ι → ZMod 2))
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (y' : ι → ZMod 2) :
    algoDecoder L γ hγ0 hγ1 y' = (sampleSetPMF ι γ hγ0 hγ1).bind fun s ↦
      (bscHalfPMF ι).map fun u ↦ pickMinOnS (L (corruptOnS s y' u)) s y' := (rfl)

private def algoJointWt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2))
    (δ γ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x z : ι → ZMod 2) (s : ι → Bool) (u : ι → ZMod 2) : ℝ :=
  (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal * (bscNoisePMF ι δ hδ0 hδ1 z).toReal *
    (sampleSetPMF ι γ hγ0 hγ1 s).toReal * (bscHalfPMF ι u).toReal
private lemma algoJointWt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2))
    (δ γ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x z : ι → ZMod 2) (s : ι → Bool) (u : ι → ZMod 2) :
    0 ≤ algoJointWt C δ γ hδ0 hδ1 hγ0 hγ1 x z s u := by unfold algoJointWt; positivity
private def algoExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2))
    (δ γ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : (ι → ZMod 2) → (ι → ZMod 2) → (ι → Bool) → (ι → ZMod 2) → ℝ) : ℝ :=
  ∑ x, ∑ z, ∑ s, ∑ u, algoJointWt C δ γ hδ0 hδ1 hγ0 hγ1 x z s u * f x z s u

private def splitVecEquiv {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    (ι → ZMod 2) ≃ ({i // i ∈ A} → ZMod 2) × ({i // i ∉ A} → ZMod 2) where
  toFun z := (fun i ↦ z i.1, fun i ↦ z i.1)
  invFun p i := if hi : i ∈ A then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv z := funext fun i ↦ by dsimp only; split_ifs <;> rfl
  right_inv p := Prod.ext (by ext ⟨i, hi⟩; simp [hi]) (by ext ⟨i, hi⟩; simp [hi])

private lemma bscNoisePMF_toReal_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (z : ι → ZMod 2) :
    (bscNoisePMF ι δ h0 h1 z).toReal =
      (bscNoisePMF {i // i ∈ A} δ h0 h1 (splitVecEquiv A z).1).toReal *
        (bscNoisePMF {i // i ∉ A} δ h0 h1 (splitVecEquiv A z).2).toReal := by
  rw [bscNoisePMF_apply, bscNoisePMF_apply, bscNoisePMF_apply,
    ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset ι)) (p := fun i ↦ i ∈ A),
    ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ENNReal.toReal_prod]
  have hp1 : (∏ i ∈ Finset.univ.filter (· ∈ A), (bernoulliZMod2 δ h0 h1 (z i)).toReal) =
      ∏ i : {j // j ∈ A}, (bernoulliZMod2 δ h0 h1 ((splitVecEquiv A z).1 i)).toReal :=
    (Finset.prod_bij (fun (i : {j // j ∈ A}) _ ↦ i.1)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm
  have hp2 : (∏ i ∈ Finset.univ.filter (· ∉ A), (bernoulliZMod2 δ h0 h1 (z i)).toReal) =
      ∏ i : {j // j ∉ A}, (bernoulliZMod2 δ h0 h1 ((splitVecEquiv A z).2 i)).toReal :=
    (Finset.prod_bij (fun (i : {j // j ∉ A}) _ ↦ i.1)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm
  rw [hp1, hp2]

/-- Elementary pairwise Hamming error bound on a fixed subset `S`:
`P_{Z ~ BSC(δ)}(w_S(Λ + x + Z) ≤ w_S(Z)) ≤ (4 δ (1 - δ)) ^ (|S ∩ T| / 2)`. -/
lemma pairwise_hamming_on_S_le {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (S : Finset ι) (x Λ : ι → ZMod 2) :
    (∑ z : ι → ZMod 2,
        if hammingWeightOn S ((Λ + x) + z) ≤ hammingWeightOn S z then
          (bscNoisePMF ι δ hδ0 (by linarith) z).toReal else 0) ≤
      (4 * δ * (1 - δ)) ^ (((S.filter fun i ↦ x i ≠ Λ i).card : ℝ) / 2) := by
  set A : Finset ι := S.filter fun i ↦ x i ≠ Λ i
  have hiff : ∀ z : ι → ZMod 2,
      hammingWeightOn S ((Λ + x) + z) ≤ hammingWeightOn S z ↔
        A.card ≤ 2 * hammingWeightOn A z := fun z ↦ by
    have hsplit : ∀ f : ι → ZMod 2,
        hammingWeightOn S f =
          hammingWeightOn A f + hammingWeightOn (S.filter fun i ↦ ¬ x i ≠ Λ i) f := fun f ↦ by
      simp only [hammingWeightOn_def, A]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_filter] at h1 h2; exact h2.1.2 h1.1.2)]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_union]; tauto
    have heq_off : hammingWeightOn (S.filter fun i ↦ ¬ x i ≠ Λ i) ((Λ + x) + z) =
        hammingWeightOn (S.filter fun i ↦ ¬ x i ≠ Λ i) z := by
      simp only [hammingWeightOn_def]; congr 1; ext i
      simp only [Finset.mem_filter, not_not, Pi.add_apply]
      exact ⟨fun ⟨⟨hs, he⟩, hn⟩ ↦ ⟨⟨hs, he⟩, by rwa [he, zmod2_add_self, zero_add] at hn⟩,
        fun ⟨⟨hs, he⟩, hn⟩ ↦ ⟨⟨hs, he⟩, by rwa [he, zmod2_add_self, zero_add]⟩⟩
    have hlx_one : ∀ i ∈ A, Λ i + x i = 1 := fun i hi ↦ by
      have hne : x i ≠ Λ i := (Finset.mem_filter.mp hi).2
      rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (Λ i) with hL | hL <;> simp_all
    have hflip : hammingWeightOn A ((Λ + x) + z) + hammingWeightOn A z = A.card := by
      simp only [hammingWeightOn_def]
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_filter, Pi.add_apply] at h1 h2
        rw [hlx_one i h1.1, (zmod2_ne_zero_iff _).mp h2.2, zmod2_add_self] at h1; exact h1.2 rfl)]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Pi.add_apply]
      refine ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi, fun hi ↦ ?_⟩
      rcases zmod2_eq_zero_or_one (z i) with hz | hz
      · exact Or.inl ⟨hi, by rw [hlx_one i hi, hz, add_zero]; decide⟩
      · exact Or.inr ⟨hi, by rw [hz]; decide⟩
    rw [hsplit ((Λ + x) + z), hsplit z, heq_off]; omega
  have hwt_A : ∀ z : ι → ZMod 2,
      hammingWeightOn A z = hammingNorm (splitVecEquiv A z).1 := fun z ↦ by
    rw [hammingWeightOn_def, hammingNorm]
    exact (Finset.card_bij (fun (i : {j // j ∈ A}) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)).symm
  have hcardA : Fintype.card {i // i ∈ A} = A.card := Fintype.card_coe A
  rw [show (∑ z : ι → ZMod 2, if hammingWeightOn S ((Λ + x) + z) ≤ hammingWeightOn S z then
        (bscNoisePMF ι δ hδ0 (by linarith) z).toReal else 0) =
      ∑ a : {i // i ∈ A} → ZMod 2, if A.card ≤ 2 * hammingNorm a then
        (bscNoisePMF {i // i ∈ A} δ hδ0 (by linarith) a).toReal else 0 by
    rw [← (splitVecEquiv A).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [show ∀ b : {i // i ∉ A} → ZMod 2,
        (if hammingWeightOn S ((Λ + x) + (splitVecEquiv A).symm (a, b)) ≤
            hammingWeightOn S ((splitVecEquiv A).symm (a, b)) then
          (bscNoisePMF ι δ hδ0 (by linarith) ((splitVecEquiv A).symm (a, b))).toReal else 0) =
        (if A.card ≤ 2 * hammingNorm a then
          (bscNoisePMF {i // i ∈ A} δ hδ0 (by linarith) a).toReal else 0) *
          (bscNoisePMF {i // i ∉ A} δ hδ0 (by linarith) b).toReal from fun b ↦ by
      simp only [hiff, hwt_A, bscNoisePMF_toReal_split A, (splitVecEquiv A).apply_symm_apply]
      split_ifs <;> ring, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]]
  have hpoint : ∀ a : {i // i ∈ A} → ZMod 2,
      (if A.card ≤ 2 * hammingNorm a then
        (bscNoisePMF {i // i ∈ A} δ hδ0 (by linarith) a).toReal else 0) ≤
      (δ * (1 - δ)) ^ ((A.card : ℝ) / 2) := fun a ↦ by
    split_ifs with hge
    · rw [bscNoisePMF_toReal_eq_pow_hammingNorm, hcardA]; set w := hammingNorm a
      have hw_le : w ≤ A.card := hcardA ▸ hammingNorm_le_card_fintype
      have hsq : (δ ^ w * (1 - δ) ^ (A.card - w)) ^ 2 ≤ (δ * (1 - δ)) ^ A.card := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm w 2, mul_comm (A.card - w) 2,
          show 2 * w = A.card + (2 * w - A.card) by omega, pow_add, mul_pow]
        have hpow_le : δ ^ (2 * w - A.card) ≤ (1 - δ) ^ (2 * w - A.card) :=
          pow_le_pow_left₀ hδ0 (by linarith) _
        have hnn1 : 0 ≤ (1 - δ) ^ (2 * (A.card - w)) := pow_nonneg (by linarith) _
        calc _ ≤ δ ^ A.card * (1 - δ) ^ (2 * w - A.card) * (1 - δ) ^ (2 * (A.card - w)) := by gcongr
          _ = δ ^ A.card * (1 - δ) ^ A.card := by
              rw [mul_assoc, ← pow_add, show (2 * w - A.card) + 2 * (A.card - w) = A.card by omega]
      have hrhs_sq : ((δ * (1 - δ)) ^ ((A.card : ℝ) / 2)) ^ 2 = (δ * (1 - δ)) ^ A.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith),
          show ((A.card : ℝ) / 2) * (2 : ℕ) = (A.card : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact le_of_sq_le_sq (hsq.trans_eq hrhs_sq.symm) (Real.rpow_nonneg (by nlinarith) _)
    · exact Real.rpow_nonneg (by nlinarith) _
  calc _ ≤ ∑ _a : {i // i ∈ A} → ZMod 2, (δ * (1 - δ)) ^ ((A.card : ℝ) / 2) :=
        Finset.sum_le_sum fun a _ ↦ hpoint a
    _ = (2 : ℝ) ^ A.card * (δ * (1 - δ)) ^ ((A.card : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, hcardA, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
    _ = (4 * δ * (1 - δ)) ^ ((A.card : ℝ) / 2) := by
        rw [show (2 : ℝ) ^ A.card = (4 : ℝ) ^ ((A.card : ℝ) / 2) by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) * ((A.card : ℝ) / 2) = (A.card : ℝ) by ring, Real.rpow_natCast],
          ← Real.mul_rpow (by norm_num) (by nlinarith), mul_assoc]

private lemma corruptOnS_eq_iff {ι : Type*} (s : ι → Bool) (x z u y'' : ι → ZMod 2) :
    corruptOnS s (x + z) u = y'' ↔
      (∀ i : ι, s i = false → z i = x i + y'' i) ∧ (∀ i : ι, s i = true → u i = y'' i) := by
  simp only [funext_iff, corruptOnS, Pi.add_apply]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ by simpa [hi] using h i⟩, fun ⟨hf, ht⟩ i ↦ ?_⟩
  · have h1 := h i; simp only [hi, Bool.false_eq_true, ↓reduceIte] at h1
    rw [← h1, ← add_assoc, zmod2_add_self, zero_add]
  · cases hs : s i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hf i hs, ← add_assoc, zmod2_add_self, zero_add]
    · simp only [↓reduceIte]; exact ht i hs

private lemma corruptOnS_u_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Bool) (x z y'' : ι → ZMod 2) :
    (∑ u : ι → ZMod 2, if corruptOnS s (x + z) u = y'' then (bscHalfPMF ι u).toReal else 0) =
      if ∀ i : ι, s i = false → z i = x i + y'' i then
        (1 / 2 : ℝ) ^ (activeSet s).card else 0 := by
  by_cases hzf : ∀ i : ι, s i = false → z i = x i + y'' i
  · simp only [eq_true hzf, ↓reduceIte]
    rw [show (∑ u : ι → ZMod 2, if corruptOnS s (x + z) u = y'' then
          (bscHalfPMF ι u).toReal else 0) =
        ∑ u : ι → ZMod 2, ∏ i : ι,
          if s i then (if u i = y'' i then (1 / 2 : ℝ) else 0) else (1 / 2 : ℝ) from
      Finset.sum_congr rfl fun u _ ↦ by
        simp only [corruptOnS_eq_iff, eq_true hzf, true_and]
        by_cases hut : ∀ i : ι, s i = true → u i = y'' i
        · simp only [eq_true hut, ↓reduceIte, bscHalfPMF_toReal]
          rw [← Finset.card_univ, ← Finset.prod_const]
          exact Finset.prod_congr rfl fun i _ ↦ by cases hsi : s i <;> simp [hut, hsi]
        · simp only [eq_false hut, ↓reduceIte]; push Not at hut; obtain ⟨i₀, hi₀, hne⟩ := hut
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hne])).symm,
      ← Fintype.prod_sum (fun i b ↦
        if s i then (if b = y'' i then (1 / 2 : ℝ) else 0) else (1 / 2 : ℝ))]
    simp_rw [show ∀ i : ι,
        (∑ b : ZMod 2, if s i then (if b = y'' i then (1 / 2 : ℝ) else 0) else (1 / 2 : ℝ)) =
          if s i then (1 / 2 : ℝ) else 1 from fun i ↦ by
      rw [sum_zmod2]; cases s i
      · norm_num
      · rcases zmod2_eq_zero_or_one (y'' i) with h | h <;> rw [h] <;>
          simp [(by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)]]
    exact prod_ite_const (fun i ↦ s i = true) (1 / 2 : ℝ)
  · simp only [eq_false hzf, ↓reduceIte]
    exact Finset.sum_eq_zero fun u _ ↦ by
      simp only [corruptOnS_eq_iff, eq_false hzf, false_and, ↓reduceIte]

private lemma fixed_s_corrupt_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (s : ι → Bool) (x y'' Λ : ι → ZMod 2) :
    (∑ z : ι → ZMod 2, ∑ u : ι → ZMod 2,
        if corruptOnS s (x + z) u = y'' ∧ beatsOnS s x z Λ then
          (bscNoisePMF ι δ hδ0 (by linarith) z).toReal * (bscHalfPMF ι u).toReal else 0) ≤
      (∏ i : ι, if s i then (1 / 2 : ℝ) else if (x + y'') i = 1 then δ else 1 - δ) *
        (4 * δ * (1 - δ)) ^
          (((Finset.univ.filter fun i ↦ s i = true ∧ x i ≠ Λ i).card : ℝ) / 2) := by
  have hδ_le1 : δ ≤ 1 := by linarith
  set S : Finset ι := activeSet s; set z' : ι → ZMod 2 := x + y''
  set pδ := bscNoisePMF ι δ hδ0 hδ_le1
  let b₀ : {i // i ∉ S} → ZMod 2 := fun i ↦ z' i.1
  let xS : {i // i ∈ S} → ZMod 2 := fun i ↦ x i.1
  let ΛS : {i // i ∈ S} → ZMod 2 := fun i ↦ Λ i.1
  have hlhs : (∑ z, ∑ u, if corruptOnS s (x + z) u = y'' ∧ beatsOnS s x z Λ then
          (pδ z).toReal * (bscHalfPMF ι u).toReal else 0) =
      ∑ z, if (∀ i : ι, s i = false → z i = x i + y'' i) ∧
            hammingWeightOn S ((Λ + x) + z) ≤ hammingWeightOn S z then
          (pδ z).toReal * (1 / 2 : ℝ) ^ S.card else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hassoc : beatsOnS s x z Λ ↔ hammingWeightOn S ((Λ + x) + z) ≤ hammingWeightOn S z := by
      simp [beatsOnS, S, add_assoc]
    by_cases hw : hammingWeightOn S ((Λ + x) + z) ≤ hammingWeightOn S z
    · rw [show (∑ u, if corruptOnS s (x + z) u = y'' ∧ beatsOnS s x z Λ then
            (pδ z).toReal * (bscHalfPMF ι u).toReal else 0) =
          (pδ z).toReal * ∑ u, if corruptOnS s (x + z) u = y'' then (bscHalfPMF ι u).toReal else 0
          by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦
            (by by_cases hc : corruptOnS s (x + z) u = y'' <;> simp [hc, hassoc, hw]),
        corruptOnS_u_sum]
      by_cases hzf : ∀ i : ι, s i = false → z i = x i + y'' i
      · simp only [eq_true hzf, hw, and_self, ↓reduceIte, S]
      · simp only [eq_false hzf, hw, false_and, ↓reduceIte, mul_zero]
    · simp [hassoc, hw]
  have hfac_prod : (∏ i : ι, if s i then (1 / 2 : ℝ) else if z' i = 1 then δ else 1 - δ) =
      (1 / 2 : ℝ) ^ S.card * (bscNoisePMF {i // i ∉ S} δ hδ0 hδ_le1 b₀).toReal := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ s i = true)]
    refine congrArg₂ (· * ·)
      ((Finset.prod_congr rfl fun _ hi ↦ by simp [(Finset.mem_filter.mp hi).2]).trans
        (Finset.prod_const _)) ?_
    rw [bscNoisePMF_apply, ENNReal.toReal_prod]
    exact Finset.prod_bij (fun i hi ↦ ⟨i, by simp [S, (Finset.mem_filter.mp hi).2]⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [S] using i.2⟩, rfl⟩)
      (fun i hi ↦ by
        have hsf : s i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, b₀, bernoulliZMod2_toReal])
  have hwt_S : ∀ (a : {i // i ∈ S} → ZMod 2) (c : ι → ZMod 2),
      hammingWeightOn S (c + (splitVecEquiv S).symm (a, b₀)) =
        hammingWeightOn Finset.univ ((fun i : {j // j ∈ S} ↦ c i.1) + a) := fun a c ↦ by
    rw [hammingWeightOn_def, hammingWeightOn_def]
    exact (Finset.card_bij (fun (i : {j // j ∈ S}) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_filter.mpr
        ⟨i.2, by simpa [splitVecEquiv, i.2] using (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [splitVecEquiv, (Finset.mem_filter.mp hi).1] using (Finset.mem_filter.mp hi).2⟩,
        rfl⟩)).symm
  have hL : (∑ z, if (∀ i : ι, s i = false → z i = x i + y'' i) ∧
            hammingWeightOn S ((Λ + x) + z) ≤ hammingWeightOn S z then
          (pδ z).toReal * (1 / 2 : ℝ) ^ S.card else 0) =
      (∏ i : ι, if s i then (1 / 2 : ℝ) else if z' i = 1 then δ else 1 - δ) *
        ∑ a : {i // i ∈ S} → ZMod 2,
          if hammingWeightOn Finset.univ ((ΛS + xS) + a) ≤ hammingWeightOn Finset.univ a then
            (bscNoisePMF {i // i ∈ S} δ hδ0 hδ_le1 a).toReal else 0 := by
    rw [← (splitVecEquiv S).symm.sum_comp, Fintype.sum_prod_type, hfac_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single b₀]
    · have hb₀_ok : ∀ i : ι, s i = false → (splitVecEquiv S).symm (a, b₀) i = x i + y'' i :=
        fun i hi ↦ by simp [splitVecEquiv, show i ∉ S by simp [S, hi], b₀, z']
      have h0 : hammingWeightOn S ((splitVecEquiv S).symm (a, b₀)) =
          hammingWeightOn Finset.univ a := by
        have h := hwt_S a 0; rw [zero_add] at h
        rwa [show (fun i : {j // j ∈ S} ↦ (0 : ι → ZMod 2) i.1) + a = a by ext i; simp] at h
      have h1 : hammingWeightOn S ((Λ + x) + (splitVecEquiv S).symm (a, b₀)) =
          hammingWeightOn Finset.univ ((ΛS + xS) + a) := by
        have h := hwt_S a (Λ + x)
        rwa [show (fun i : {j // j ∈ S} ↦ (Λ + x) i.1) = ΛS + xS by ext i; simp [ΛS, xS]] at h
      have hiff : (hammingWeightOn S ((Λ + x) + (splitVecEquiv S).symm (a, b₀)) ≤
            hammingWeightOn S ((splitVecEquiv S).symm (a, b₀))) ↔
          hammingWeightOn Finset.univ ((ΛS + xS) + a) ≤ hammingWeightOn Finset.univ a := by
        rw [h0, h1]
      rw [bscNoisePMF_toReal_split S, (splitVecEquiv S).apply_symm_apply]
      by_cases hw : hammingWeightOn Finset.univ ((ΛS + xS) + a) ≤ hammingWeightOn Finset.univ a
      · simp only [eq_true hb₀_ok, hiff, hw, and_self, ↓reduceIte]; ring
      · simp only [hiff, hw, and_false, ↓reduceIte, mul_zero]
    · intro b _ hb
      have hnot : ¬ ∀ i : ι, s i = false → (splitVecEquiv S).symm (a, b) i = x i + y'' i := by
        intro hall; apply hb; ext ⟨i, hi⟩
        have hsf : s i = false := Bool.eq_false_iff.mpr fun h ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simpa [splitVecEquiv, hi, b₀, z'] using hall i hsf
      simp only [eq_false hnot, false_and, ↓reduceIte]
    · intro h; exact (h (Finset.mem_univ b₀)).elim
  rw [hlhs, hL]
  refine mul_le_mul_of_nonneg_left
    ((pairwise_hamming_on_S_le hδ0 hδ1 Finset.univ xS ΛS).trans_eq ?_)
    (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
  congr 2
  exact congrArg Nat.cast <| Finset.card_bij (fun (i : {j // j ∈ S}) _ ↦ i.1)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp i.2).2, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩, rfl⟩)

private lemma coord_pairwise_step {δ δ' : ℝ} (hδ0 : 0 < δ) (hδδ' : δ < δ') (hδ' : δ' < 1 / 2)
    (b : ZMod 2) (hdiff : Prop) [Decidable hdiff] :
    algoGamma δ δ' * (1 / 2 : ℝ) * (if hdiff then Real.sqrt (4 * δ * (1 - δ)) else 1) +
        (1 - algoGamma δ δ') * (if b = 1 then δ else 1 - δ) ≤
      (bernoulliZMod2 δ' (by linarith) (by linarith) b).toReal *
        (if hdiff then Real.exp (-algoExpRate δ δ') else 1) := by
  set γ := algoGamma δ δ'; set α := Real.sqrt (4 * δ * (1 - δ))
  set pb := (bernoulliZMod2 δ' (by linarith) (by linarith) b).toReal
  have hα_lt1 : α < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith)
  have hcomp : δ + (γ / 2) - 2 * (γ / 2) * δ = δ' := by
    rw [show γ / 2 = (δ' - δ) / (1 - 2 * δ) by dsimp [γ, algoGamma]; ring]
    exact bscCompose_eta (δ := δ) (δ' := δ') (by linarith)
  have hber : pb = γ * (1 / 2 : ℝ) + (1 - γ) * (if b = 1 then δ else 1 - δ) := by
    rw [show pb = _ from bernoulliZMod2_toReal .., ← hcomp]
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp only [(by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte] <;> ring
  by_cases hd : hdiff
  · simp only [hd, ↓reduceIte]
    have hprob_pos : 0 < pb := by
      rw [show pb = _ from bernoulliZMod2_toReal ..]; split_ifs <;> linarith
    have hcond_le : pb * condBitProb (γ / 2) δ b ≤ γ * (1 / 2 : ℝ) := by
      rw [show pb = _ from bernoulliZMod2_toReal .., condBitProb_def]
      rcases zmod2_eq_zero_or_one b with rfl | rfl
      · simp only [(by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte,
          show γ / 2 * δ + (1 - γ / 2) * (1 - δ) = 1 - δ' by linarith]
        rw [mul_div_cancel₀ _ (by linarith : 1 - δ' ≠ 0)]; nlinarith
      · simp only [↓reduceIte, show γ / 2 * (1 - δ) + δ * (1 - γ / 2) = δ' by linarith]
        rw [mul_div_cancel₀ _ (by linarith : δ' ≠ 0)]; nlinarith
    have hmin_le := condBitProbMin_le (γ / 2) δ b
    have h2 : pb * algoExpRate δ δ' ≤ γ * (1 / 2 : ℝ) * (1 - α) := by
      dsimp only [algoExpRate]
      calc _ ≤ pb * (condBitProb (γ / 2) δ b * (1 - α)) := by gcongr
        _ = (pb * condBitProb (γ / 2) δ b) * (1 - α) := by ring
        _ ≤ γ * (1 / 2 : ℝ) * (1 - α) := by gcongr
    have hstep_lin : γ * (1 / 2 : ℝ) * α + (1 - γ) * (if b = 1 then δ else 1 - δ) ≤
        pb * (1 - algoExpRate δ δ') := by
      have : γ * (1 / 2 : ℝ) * α + (1 - γ) * (if b = 1 then δ else 1 - δ) =
          pb - γ * (1 / 2 : ℝ) * (1 - α) := by rw [hber]; ring
      linarith
    exact hstep_lin.trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-algoExpRate δ δ')]) hprob_pos.le)
  · simp only [hd, ↓reduceIte, mul_one, hber, le_rfl]

/-- Pairwise exponential error bound: for `0 < δ < δ' < 1 / 2` and fixed `x, y'', Λ`, the joint
probability that `Y'' = y''` and `w_S(Λ + Y') ≤ w_S(X + Y')` is at most
`P_{BSC(δ')}(x + y'') * exp (-algoExpRate δ δ' * hammingNorm (x + Λ))`. -/
theorem algo_pairwise_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {δ δ' : ℝ}
    (hδ0 : 0 < δ) (hδδ' : δ < δ') (hδ' : δ' < 1 / 2) (x y'' Λ : ι → ZMod 2) :
    (∑ s : ι → Bool, ∑ z : ι → ZMod 2, ∑ u : ι → ZMod 2,
        if corruptOnS s (x + z) u = y'' ∧
            hammingWeightOn (Finset.univ.filter fun i ↦ s i = true) (Λ + (x + z)) ≤
              hammingWeightOn (Finset.univ.filter fun i ↦ s i = true) z then
          (sampleSetPMF ι (algoGamma δ δ')
              (algoGamma_mem_Ioo hδδ' hδ').1.le
              (algoGamma_mem_Ioo hδδ' hδ').2.le s).toReal *
            (bscNoisePMF ι δ hδ0.le (by linarith) z).toReal * (bscHalfPMF ι u).toReal
        else 0) ≤
      (bscNoisePMF ι δ' (by linarith) (by linarith) (x + y'')).toReal *
        Real.exp (-algoExpRate δ δ' * (hammingNorm (x + Λ) : ℝ)) := by
  set γ := algoGamma δ δ'; obtain ⟨hγ0, hγ1⟩ := algoGamma_mem_Ioo hδδ' hδ'
  set z' : ι → ZMod 2 := x + y''; set α : ℝ := Real.sqrt (4 * δ * (1 - δ))
  have hpow_α : ∀ n : ℕ, (4 * δ * (1 - δ)) ^ ((n : ℝ) / 2) = α ^ n := fun n ↦ by
    rw [show α = (4 * δ * (1 - δ)) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
      ← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith)]; congr 1; ring
  have hT_card : (Finset.univ.filter fun i : ι ↦ x i ≠ Λ i).card = hammingNorm (x + Λ) := by
    rw [hammingNorm]; congr 1; ext i
    simp [Pi.add_apply, zmod2_add_eq_zero_iff]
  calc _ = ∑ s : ι → Bool, (sampleSetPMF ι γ hγ0.le hγ1.le s).toReal *
          (∑ z : ι → ZMod 2, ∑ u : ι → ZMod 2,
            if corruptOnS s (x + z) u = y'' ∧ beatsOnS s x z Λ then
              (bscNoisePMF ι δ hδ0.le (by linarith) z).toReal * (bscHalfPMF ι u).toReal else 0) :=
        Finset.sum_congr rfl fun s _ ↦ by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ ≤ ∑ s : ι → Bool, (sampleSetPMF ι γ hγ0.le hγ1.le s).toReal *
          ((∏ i : ι, if s i then (1 / 2 : ℝ) else if z' i = 1 then δ else 1 - δ) *
            α ^ (Finset.univ.filter fun i ↦ s i = true ∧ x i ≠ Λ i).card) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
          (by simpa only [hpow_α] using fixed_s_corrupt_bound hδ0.le (by linarith) s x y'' Λ)
          ENNReal.toReal_nonneg
    _ = ∑ s : ι → Bool, ∏ i : ι,
          (if s i = true then γ * (1 / 2 : ℝ) * (if x i ≠ Λ i then α else 1)
           else (1 - γ) * (if z' i = 1 then δ else 1 - δ)) := Finset.sum_congr rfl fun s _ ↦ by
        rw [sampleSetPMF_apply, ENNReal.toReal_prod,
          ← prod_ite_const (fun i : ι ↦ s i = true ∧ x i ≠ Λ i) α,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [ENNReal.toReal_ofReal (by split_ifs <;> linarith)]
        cases s i <;> by_cases hxL : x i ≠ Λ i <;> simp [hxL, mul_assoc]
    _ = ∏ i : ι, (γ * (1 / 2 : ℝ) * (if x i ≠ Λ i then α else 1) +
          (1 - γ) * (if z' i = 1 then δ else 1 - δ)) := by
        rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b = true then
          γ * (1 / 2 : ℝ) * (if x i ≠ Λ i then α else 1)
          else (1 - γ) * (if z' i = 1 then δ else 1 - δ))]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.sum_bool]; simp
    _ ≤ ∏ i : ι, (bernoulliZMod2 δ' (by linarith) (by linarith) (z' i)).toReal *
          (if x i ≠ Λ i then Real.exp (-algoExpRate δ δ') else 1) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ by split_ifs <;> nlinarith [Real.sqrt_nonneg (4 * δ * (1 - δ))])
          fun i _ ↦ coord_pairwise_step hδ0 hδδ' hδ' (z' i) (x i ≠ Λ i)
    _ = (bscNoisePMF ι δ' (by linarith) (by linarith) z').toReal *
          Real.exp (-algoExpRate δ δ' * (hammingNorm (x + Λ) : ℝ)) := by
        rw [Finset.prod_mul_distrib, bscNoisePMF_apply, ENNReal.toReal_prod]; congr 1
        rw [prod_ite_const (fun i : ι ↦ x i ≠ Λ i) (Real.exp (-algoExpRate δ δ')),
          ← Real.exp_nat_mul, hT_card]; congr 1; ring

/-- Marginal channel law after coordinate resampling: `(X, Y'')` has the exact `BSC(δ')`
channel distribution. -/
lemma corruptOnS_marginal_bsc {ι : Type*} [Fintype ι] [DecidableEq ι] {δ δ' : ℝ}
    (hδ0 : 0 ≤ δ) (hδδ' : δ < δ') (hδ' : δ' < 1 / 2) (x y'' : ι → ZMod 2) :
    (∑ z : ι → ZMod 2, ∑ s : ι → Bool, ∑ u : ι → ZMod 2,
        if corruptOnS s (x + z) u = y'' then
          (bscNoisePMF ι δ hδ0 (by linarith) z).toReal *
            (sampleSetPMF ι (algoGamma δ δ')
              (algoGamma_mem_Ioo hδδ' hδ').1.le
              (algoGamma_mem_Ioo hδδ' hδ').2.le s).toReal *
            (bscHalfPMF ι u).toReal
        else 0) = (bscNoisePMF ι δ' (by linarith) (by linarith) (x + y'')).toReal := by
  set γ := algoGamma δ δ'; obtain ⟨hγ0, hγ1⟩ := algoGamma_mem_Ioo hδδ' hδ'
  set pδ := bscNoisePMF ι δ hδ0 (by linarith)
  set bδ : ZMod 2 → ℝ := fun b ↦ (bernoulliZMod2 δ hδ0 (by linarith) b).toReal
  have hcomp : δ + (γ / 2) - 2 * (γ / 2) * δ = δ' := by
    rw [show γ / 2 = (δ' - δ) / (1 - 2 * δ) by dsimp [γ, algoGamma]; ring]
    exact bscCompose_eta (δ := δ) (δ' := δ') (by linarith)
  have hfix_s : ∀ s : ι → Bool, (∑ z, ∑ u, if corruptOnS s (x + z) u = y'' then
          (pδ z).toReal * (bscHalfPMF ι u).toReal else 0) =
      ∏ i : ι, if s i = true then (1 / 2 : ℝ) else bδ ((x + y'') i) := fun s ↦ by
    have hu : ∀ z : ι → ZMod 2, (∑ u, if corruptOnS s (x + z) u = y'' then
          (pδ z).toReal * (bscHalfPMF ι u).toReal else 0) =
        ∏ i : ι, (if s i = true then bδ (z i) * (1 / 2)
          else if z i = (x + y'') i then bδ (z i) else 0) := fun z ↦ by
      rw [show (∑ u, if corruptOnS s (x + z) u = y'' then
            (pδ z).toReal * (bscHalfPMF ι u).toReal else 0) =
          (pδ z).toReal * ∑ u, if corruptOnS s (x + z) u = y'' then (bscHalfPMF ι u).toReal else 0
          by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
        corruptOnS_u_sum]
      by_cases hzf : ∀ i : ι, s i = false → z i = x i + y'' i
      · simp only [eq_true hzf, ↓reduceIte, pδ, bδ, bscNoisePMF_apply, ENNReal.toReal_prod,
          ← prod_ite_const (fun i ↦ s i = true) (1 / 2 : ℝ), ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by cases hs : s i <;> simp [hzf, hs]
      · simp only [eq_false hzf, ↓reduceIte, mul_zero]; push Not at hzf
        obtain ⟨i₀, hi₀, hne⟩ := hzf
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, Pi.add_apply, hne])).symm
    simp_rw [hu]
    rw [← Fintype.prod_sum (fun i (b : ZMod 2) ↦ if s i = true then bδ b * (1 / 2)
      else if b = (x + y'') i then bδ b else 0)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [sum_zmod2]
    cases s i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases zmod2_eq_zero_or_one ((x + y'') i) with h | h <;> rw [h] <;>
        simp [(by decide : (0 : ZMod 2) ≠ 1), (by decide : (1 : ZMod 2) ≠ 0)]
    · simp only [↓reduceIte, bδ, bernoulliZMod2_toReal, (by decide : (0 : ZMod 2) ≠ 1)]; ring
  calc _ = ∑ s, (sampleSetPMF ι γ hγ0.le hγ1.le s).toReal *
          ∑ z, ∑ u, if corruptOnS s (x + z) u = y'' then
            (pδ z).toReal * (bscHalfPMF ι u).toReal else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ s : ι → Bool, ∏ i : ι, (if s i = true then γ * (1 / 2 : ℝ)
          else (1 - γ) * bδ ((x + y'') i)) :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [hfix_s s, sampleSetPMF_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [ENNReal.toReal_ofReal (by split_ifs <;> linarith)]; cases s i <;> simp
    _ = ∏ i : ι, (γ * (1 / 2 : ℝ) + (1 - γ) * bδ ((x + y'') i)) := by
        rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b = true then γ * (1 / 2 : ℝ)
          else (1 - γ) * bδ ((x + y'') i))]
        exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.sum_bool]; simp
    _ = (bscNoisePMF ι δ' (by linarith) (by linarith) (x + y'')).toReal := by
        rw [bscNoisePMF_apply, ENNReal.toReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [bδ, bernoulliZMod2_toReal, ← hcomp]
        rcases zmod2_eq_zero_or_one ((x + y'') i) with h | h <;> rw [h] <;>
          simp only [(by decide : (0 : ZMod 2) ≠ 1), ↓reduceIte] <;> ring

private lemma algoDecoder_expected_hammingNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (L : (ι → ZMod 2) → Finset (ι → ZMod 2))
    {δ γ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∑ p : (ι → ZMod 2) × (ι → ZMod 2), (codeChannelJointPMF C δ hδ0 hδ1 p).toReal *
      ∑ xhat : ι → ZMod 2, (algoDecoder L γ hγ0 hγ1 p.2 xhat).toReal *
        (hammingNorm (p.1 + xhat) : ℝ)) =
    algoExpect C δ γ hδ0 hδ1 hγ0 hγ1 fun x z s u ↦
      (hammingNorm (x + pickMinOnS (L (corruptOnS s (x + z) u)) s (x + z)) : ℝ) := by
  unfold algoExpect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let eqv : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
    ⟨(x + ·), (x + ·), zmod2_vec_add_cancel_left x, zmod2_vec_add_cancel_left x⟩
  rw [← eqv.sum_comp]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  dsimp only [eqv, Equiv.coe_fn_mk, algoJointWt, algoDecoder]
  rw [codeChannelJointPMF_apply, zmod2_vec_add_cancel_left, ENNReal.toReal_mul, pmf_bind_sum_toReal]
  simp_rw [pmf_map_sum_toReal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma algo_part1_miss_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (L : (ι → ZMod 2) → Finset (ι → ZMod 2))
    {δ δ' : ℝ} (hδ0 : 0 ≤ δ) (hδδ' : δ < δ') (hδ' : δ' < 1 / 2) :
    algoExpect C δ (algoGamma δ δ') hδ0 (by linarith)
      (algoGamma_mem_Ioo hδδ' hδ').1.le (algoGamma_mem_Ioo hδδ' hδ').2.le
      (fun x z s u ↦ if x ∉ L (corruptOnS s (x + z) u) then (Fintype.card ι : ℝ) else 0) =
    (Fintype.card ι : ℝ) * (1 - ∑ p : (ι → ZMod 2) × (ι → ZMod 2),
      if p.1 ∈ L p.2 then (codeChannelJointPMF C δ' (by linarith) (by linarith) p).toReal
      else 0) := by
  set n : ℕ := Fintype.card ι; set γ := algoGamma δ δ'
  obtain ⟨hγ0, hγ1⟩ := algoGamma_mem_Ioo hδδ' hδ'
  set P' := codeChannelJointPMF C δ' (by linarith) (by linarith)
  set w := algoJointWt C δ γ hδ0 (by linarith) hγ0.le hγ1.le
  have hby_x : ∀ x : ι → ZMod 2,
      (∑ z, ∑ s, ∑ u, w x z s u * (if x ∉ L (corruptOnS s (x + z) u) then (n : ℝ) else 0)) =
      (n : ℝ) * ∑ y'', if x ∉ L y'' then (P' (x, y'')).toReal else 0 := fun x ↦ by
    have hstep : ∀ z s u, (if x ∉ L (corruptOnS s (x + z) u) then (n : ℝ) else 0) =
        ∑ y'', if corruptOnS s (x + z) u = y'' ∧ x ∉ L y'' then (n : ℝ) else 0 := fun z s u ↦ by
      symm; rw [Finset.sum_eq_single (corruptOnS s (x + z) u) (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
    simp_rw [hstep, Finset.mul_sum]; rw [sum_swap4_last]
    refine Finset.sum_congr rfl fun y'' _ ↦ ?_
    by_cases hxL : x ∉ L y''
    · simp only [eq_true hxL, and_true, ↓reduceIte, P', codeChannelJointPMF_apply,
        ENNReal.toReal_mul, ← corruptOnS_marginal_bsc hδ0 hδδ' hδ' x y'']
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun u _ ↦ by
          dsimp only [w, algoJointWt]
          by_cases hc : corruptOnS s (x + z) u = y''
          · simp only [hc, ↓reduceIte]; ring
          · simp only [hc, ↓reduceIte, mul_zero]
    · simp only [eq_false hxL, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  unfold algoExpect
  rw [show (∑ x, ∑ z, ∑ s, ∑ u,
        algoJointWt C δ (algoGamma δ δ') hδ0 (by linarith)
          (algoGamma_mem_Ioo hδδ' hδ').1.le (algoGamma_mem_Ioo hδδ' hδ').2.le x z s u *
        (fun x z s u ↦ if x ∉ L (corruptOnS s (x + z) u) then (n : ℝ) else 0) x z s u) =
      ∑ x, (n : ℝ) * ∑ y'', if x ∉ L y'' then (P' (x, y'')).toReal else 0 from
    Finset.sum_congr rfl fun x _ ↦ hby_x x]
  rw [← Finset.mul_sum, ← Fintype.sum_prod_type (fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦
    if p.1 ∉ L p.2 then (P' p).toReal else 0)]
  congr 1
  have hpart : (∑ p, if p.1 ∈ L p.2 then (P' p).toReal else 0) +
      (∑ p, if p.1 ∉ L p.2 then (P' p).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← P'.sum_toReal_eq_one]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : p.1 ∈ L p.2 <;> simp [h]
  linarith

private lemma algo_part2_far_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (L : (ι → ZMod 2) → Finset (ι → ZMod 2))
    {δ δ' τ : ℝ} (hδ0 : 0 < δ) (hδδ' : δ < δ') (hδ' : δ' < 1 / 2) :
    algoExpect C δ (algoGamma δ δ') hδ0.le (by linarith)
      (algoGamma_mem_Ioo hδδ' hδ').1.le (algoGamma_mem_Ioo hδδ' hδ').2.le
      (fun x z s u ↦ ∑ Λ ∈ L (corruptOnS s (x + z) u),
        if τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ then (Fintype.card ι : ℝ) else 0) ≤
    (Fintype.card ι : ℝ) * ∑ p : (ι → ZMod 2) × (ι → ZMod 2),
      (codeChannelJointPMF C δ' (by linarith) (by linarith) p).toReal *
        (((L p.2).card : ℝ) * Real.exp (-algoExpRate δ δ' * τ)) := by
  set n : ℕ := Fintype.card ι; set γ := algoGamma δ δ'; set C₁ := algoExpRate δ δ'
  obtain ⟨hγ0, hγ1⟩ := algoGamma_mem_Ioo hδδ' hδ'
  have hC₁_pos : 0 < C₁ := algoExpRate_pos hδ0 hδδ' hδ'
  set P' := codeChannelJointPMF C δ' (by linarith) (by linarith)
  set w := algoJointWt C δ γ hδ0.le (by linarith) hγ0.le hγ1.le
  unfold algoExpect
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hinsert : ∀ z s u, (∑ Λ ∈ L (corruptOnS s (x + z) u),
        if τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ then (n : ℝ) else 0) =
      ∑ y'', ∑ Λ ∈ L y'', if corruptOnS s (x + z) u = y'' ∧
          τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ then (n : ℝ) else 0 := fun z s u ↦ by
    symm; rw [Finset.sum_eq_single (corruptOnS s (x + z) u)
      (fun _ _ hy'' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hy''])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  simp_rw [hinsert, Finset.mul_sum]
  rw [sum_swap4_last (f := fun z s u y'' ↦ ∑ Λ ∈ L y'', w x z s u *
    (if corruptOnS s (x + z) u = y'' ∧ τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ
     then (n : ℝ) else 0))]
  refine Finset.sum_le_sum fun y'' _ ↦ ?_
  have hswapΛ : (∑ z, ∑ s, ∑ u, ∑ Λ ∈ L y'', w x z s u *
        (if corruptOnS s (x + z) u = y'' ∧ τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ
         then (n : ℝ) else 0)) =
      ∑ Λ ∈ L y'', ∑ s, ∑ z, ∑ u, w x z s u *
        (if corruptOnS s (x + z) u = y'' ∧ τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ
         then (n : ℝ) else 0) := by
    rw [sum_swap4_last]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswapΛ]
  have hΛ : ∀ Λ ∈ L y'', (∑ s, ∑ z, ∑ u, w x z s u *
        (if corruptOnS s (x + z) u = y'' ∧ τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ
         then (n : ℝ) else 0)) ≤ (n : ℝ) * ((P' (x, y'')).toReal * Real.exp (-C₁ * τ)) := by
    intro Λ _; by_cases hτ : τ < (hammingNorm (x + Λ) : ℝ)
    · have hpull : (∑ s, ∑ z, ∑ u, w x z s u *
            (if corruptOnS s (x + z) u = y'' ∧ τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ
             then (n : ℝ) else 0)) =
          (n : ℝ) * (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal *
            (∑ s, ∑ z, ∑ u, if corruptOnS s (x + z) u = y'' ∧ beatsOnS s x z Λ then
              (sampleSetPMF ι γ hγ0.le hγ1.le s).toReal *
                (bscNoisePMF ι δ hδ0.le (by linarith) z).toReal * (bscHalfPMF ι u).toReal
              else 0) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun z _ ↦
          Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only [w, algoJointWt]
        by_cases hc : corruptOnS s (x + z) u = y'' ∧ beatsOnS s x z Λ
        · simp only [eq_true hc.1, eq_true hc.2, eq_true hτ, and_self, ↓reduceIte]; ring
        · simp only [eq_false hc, eq_false (fun h : _ ∧ _ ∧ _ ↦ hc ⟨h.1, h.2.2⟩), ↓reduceIte,
            mul_zero]
      rw [hpull, codeChannelJointPMF_apply, ENNReal.toReal_mul]
      have hexp : Real.exp (-C₁ * (hammingNorm (x + Λ) : ℝ)) ≤ Real.exp (-C₁ * τ) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpw := (algo_pairwise_error_bound hδ0 hδδ' hδ' x y'' Λ).trans
        (mul_le_mul_of_nonneg_left hexp ENNReal.toReal_nonneg)
      calc _ ≤ (n : ℝ) * (Additive.uniformSubgroupPMF C.toAddSubgroup x).toReal *
              ((bscNoisePMF ι δ' (by linarith) (by linarith) (x + y'')).toReal *
                Real.exp (-C₁ * τ)) :=
            mul_le_mul_of_nonneg_left hpw (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
        _ = _ := by ring
    · simp only [hτ, false_and, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]; positivity
  refine (Finset.sum_le_sum hΛ).trans_eq ?_; rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Non-asymptotic universal bit-error bound: for `0 ≤ δ < δ' < 1 / 2`, there exists `K > 0`
depending only on `(δ, δ')` such that every symmetric binary linear code `C` satisfies
`bitErrorProb C δ ≤ K * (normCodeCondEnt C δ') ^ (1 / 3)`. -/
theorem bitErrorProb_le_const_mul_rpow_one_third {δ δ' : ℝ}
    (hδ0 : 0 ≤ δ) (hδδ' : δ < δ') (hδ' : δ' < 1 / 2) :
    ∃ K > 0, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      (C : Submodule (ZMod 2) (ι → ZMod 2)),
      (∀ j : ι, bitErrorProbAt C δ hδ0 (by linarith) j = bitErrorProb C δ hδ0 (by linarith)) →
      bitErrorProb C δ hδ0 (by linarith) ≤
        K * (normCodeCondEnt C δ' (by linarith) (by linarith)) ^ ((1 : ℝ) / 3) := by
  have hδ_le1 : δ ≤ 1 := by linarith
  have hδ'_0 : 0 ≤ δ' := by linarith
  have hδ'_1 : δ' ≤ 1 := by linarith
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · refine ⟨1, zero_lt_one, fun {ι} _ _ hne C hsym ↦ ?_⟩
    obtain ⟨j⟩ := hne; rw [← hsym j, bitErrorProbAt_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (normCodeCondEnt_nonneg C δ' hδ'_0 hδ'_1) _)
  set C₁ := algoExpRate δ δ'; have hC₁_pos : 0 < C₁ := algoExpRate_pos hδ_pos hδδ' hδ'
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set d₀ : ℝ := (C₁ / (4 * Real.log 2)) ^ ((3 : ℝ) / 2)
  have hd₀_pos : 0 < d₀ := Real.rpow_pos_of_pos (by positivity) _
  set K : ℝ := max (max (d₀ ^ (-(1 : ℝ) / 3)) (6 / C₁)) (2 * Real.sqrt (2 * Real.log 2 / C₁) + 3)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {ι} _ _ hne C hsym ↦ ?_⟩
  set n : ℕ := Fintype.card ι; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  set d : ℝ := normCodeCondEnt C δ' hδ'_0 hδ'_1
  have hd_nn : 0 ≤ d := normCodeCondEnt_nonneg C δ' hδ'_0 hδ'_1
  have hd_le1 : d ≤ 1 := normCodeCondEnt_le_one C δ' hδ'_0 hδ'_1
  have hce_eq : codeCondEntropy C δ' hδ'_0 hδ'_1 = (n : ℝ) * d := by
    have hd_def : d = codeCondEntropy C δ' hδ'_0 hδ'_1 / (n : ℝ) :=
      normCodeCondEnt_def C δ' hδ'_0 hδ'_1
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; rw [hd_def]; field_simp
  have hbit_le : bitErrorProb C δ hδ_pos.le hδ_le1 ≤ (n : ℝ) * d := by
    obtain ⟨j⟩ := hne; rw [← hsym j, ← hce_eq]
    exact (bitErrorProbAt_mono_delta C hδ_pos.le hδδ'.le hδ' j).trans
      (bitErrorProbAt_le_codeCondEntropy C δ' hδ'_0 hδ'_1 j)
  rcases hd_nn.eq_or_lt with hd0 | hd_pos
  · rw [← hd0, mul_zero] at hbit_le
    exact hbit_le.trans (mul_nonneg hK_pos.le (Real.rpow_nonneg hd_nn _))
  by_cases hd_ge : d₀ ≤ d
  · calc bitErrorProb C δ hδ_pos.le hδ_le1 ≤ 1 := bitErrorProb_le_one C δ hδ_pos.le hδ_le1
      _ = d₀ ^ (-(1 : ℝ) / 3) * d₀ ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hd₀_pos]; norm_num
      _ ≤ K * d ^ ((1 : ℝ) / 3) := mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
          (Real.rpow_le_rpow hd₀_pos.le hd_ge (by norm_num))
          (Real.rpow_nonneg hd₀_pos.le _) hK_pos.le
  push Not at hd_ge
  by_cases hsmall : (n : ℝ) * d ^ ((1 : ℝ) / 3) ≤ (2 / C₁) * Real.log (1 / d)
  · have hlog_le : Real.log (1 / d) ≤ 3 * d ^ (-(1 : ℝ) / 3) := by
      rw [show (1 / d) = (d ^ (-(1 : ℝ) / 3)) ^ (3 : ℝ) by
            rw [← Real.rpow_mul hd_pos.le, one_div, ← Real.rpow_neg_one]; congr 1; norm_num,
          Real.log_rpow (Real.rpow_pos_of_pos hd_pos _)]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (-(1 : ℝ) / 3))]
    have hnd : (n : ℝ) * d = ((n : ℝ) * d ^ ((1 : ℝ) / 3)) * d ^ ((2 : ℝ) / 3) := by
      rw [mul_assoc, ← Real.rpow_add hd_pos]; norm_num
    have hrm : d ^ (-(1 : ℝ) / 3) * d ^ ((2 : ℝ) / 3) = d ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hd_pos]; congr 1; norm_num
    calc bitErrorProb C δ hδ_pos.le hδ_le1
        ≤ ((n : ℝ) * d ^ ((1 : ℝ) / 3)) * d ^ ((2 : ℝ) / 3) := hnd ▸ hbit_le
      _ ≤ ((2 / C₁) * (3 * d ^ (-(1 : ℝ) / 3))) * d ^ ((2 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right
            (hsmall.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity)))
            (Real.rpow_nonneg hd_pos.le _)
      _ = (6 / C₁) * d ^ ((1 : ℝ) / 3) := by
          rw [show ((2 / C₁) * (3 * d ^ (-(1 : ℝ) / 3))) * d ^ ((2 : ℝ) / 3) =
            (6 / C₁) * (d ^ (-(1 : ℝ) / 3) * d ^ ((2 : ℝ) / 3)) by ring, hrm]
      _ ≤ K * d ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hd_pos.le _)
  push Not at hsmall
  set c : ℝ := C₁ / (2 * Real.log 2 * d ^ ((2 : ℝ) / 3))
  have hc_gt1 : 1 < c := by
    have hd23 : d ^ ((2 : ℝ) / 3) < C₁ / (4 * Real.log 2) :=
      (Real.rpow_lt_rpow hd_pos.le hd_ge (by norm_num : (0 : ℝ) < 2 / 3)).trans_eq <| by
        dsimp [d₀]; rw [← Real.rpow_mul (by positivity)]; norm_num
    rw [lt_div_iff₀ (by positivity)] at hd23; dsimp [c]; rw [one_lt_div (by positivity)]; linarith
  obtain ⟨L, _, hL_card, hL_cov⟩ := lemma_listdec C hc_gt1 hδ'_0 hδ'
  set γ := algoGamma δ δ'; obtain ⟨hγ0, hγ1⟩ := algoGamma_mem_Ioo hδδ' hδ'
  set τ : ℝ := (n : ℝ) * d ^ ((1 : ℝ) / 3)
  set E := algoExpect C δ γ hδ_pos.le hδ_le1 hγ0.le hγ1.le
  have hmap_opt := sum_bitErrorProbAt_le_expected_hammingNorm C δ hδ_pos.le hδ_le1
    (algoDecoder L γ hγ0.le hγ1.le)
  rw [show ∑ j : ι, bitErrorProbAt C δ hδ_pos.le hδ_le1 j =
        (n : ℝ) * bitErrorProb C δ hδ_pos.le hδ_le1 by
        simpa [n] using (Finset.sum_congr rfl fun j _ ↦ hsym j).trans
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]),
      algoDecoder_expected_hammingNorm] at hmap_opt
  let f1 : (ι → ZMod 2) → (ι → ZMod 2) → (ι → Bool) → (ι → ZMod 2) → ℝ :=
    fun x z s u ↦ if x ∉ L (corruptOnS s (x + z) u) then (n : ℝ) else 0
  let f2 : (ι → ZMod 2) → (ι → ZMod 2) → (ι → Bool) → (ι → ZMod 2) → ℝ :=
    fun x z s u ↦ ∑ Λ ∈ L (corruptOnS s (x + z) u),
      if τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ then (n : ℝ) else 0
  have hpoint_3 : ∀ x z s u,
      (hammingNorm (x + pickMinOnS (L (corruptOnS s (x + z) u)) s (x + z)) : ℝ) ≤
        f1 x z s u + f2 x z s u + τ := fun x z s u ↦ by
    set y'' := corruptOnS s (x + z) u; set xhat := pickMinOnS (L y'') s (x + z)
    have hw_le : (hammingNorm (x + xhat) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr hammingNorm_le_card_fintype
    have hsum_nn : 0 ≤ f2 x z s u := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
    dsimp only [f1, f2]; rw [show corruptOnS s (x + z) u = y'' from rfl]
    by_cases hxL : x ∈ L y''
    · simp only [hxL, not_true_eq_false, ↓reduceIte, zero_add]
      rcases le_or_gt (hammingNorm (x + xhat) : ℝ) τ with hsm | hbig
      · linarith
      · have hmin : beatsOnS s x z xhat := by
          simpa [zmod2_vec_add_cancel_left] using pickMinOnS_le s (x + z) hxL
        have hsingle : (n : ℝ) ≤ ∑ Λ ∈ L y'',
            if τ < (hammingNorm (x + Λ) : ℝ) ∧ beatsOnS s x z Λ then (n : ℝ) else 0 :=
          (Finset.single_le_sum (fun _ _ ↦ by split_ifs <;> positivity)
            (pickMinOnS_mem ⟨x, hxL⟩ s (x + z))).trans_eq' (by
              simp only [xhat] at hbig hmin; simp only [hbig, hmin, and_self, ↓reduceIte])
        linarith [show 0 ≤ τ by positivity]
    · simp only [hxL, not_false_eq_true, ↓reduceIte]; linarith [show 0 ≤ τ by positivity]
  have hPart1 : E f1 ≤ (n : ℝ) * (2 * Real.sqrt (2 * Real.log 2 / C₁) * d ^ ((1 : ℝ) / 3)) := by
    rw [show E f1 = _ from algo_part1_miss_eq C L hδ_pos.le hδδ' hδ']
    refine mul_le_mul_of_nonneg_left
      ((by nlinarith [sq_nonneg (Real.sqrt c)⁻¹] : 1 - _ ≤ 2 * (Real.sqrt c)⁻¹).trans_eq ?_)
      hn_pos.le
    rw [show (Real.sqrt c)⁻¹ = Real.sqrt (2 * Real.log 2 / C₁) * d ^ ((1 : ℝ) / 3) by
      dsimp [c]; rw [← Real.sqrt_inv, inv_div,
        show 2 * Real.log 2 * d ^ ((2 : ℝ) / 3) / C₁ = (2 * Real.log 2 / C₁) * d ^ ((2 : ℝ) / 3) by
          ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (d ^ ((2 : ℝ) / 3)),
        ← Real.rpow_mul hd_pos.le]; congr 2; norm_num]; ring
  have hPart2 : E f2 ≤ (n : ℝ) * d ^ ((1 : ℝ) / 3) := by
    have hlist_exp : ∀ y'' : ι → ZMod 2,
        ((L y'').card : ℝ) * Real.exp (-C₁ * τ) ≤ d ^ ((1 : ℝ) / 3) := fun y'' ↦ by
      have hcard_exp : ((L y'').card : ℝ) ≤ Real.exp ((C₁ / 2) * τ) :=
        (hL_card y'').trans_eq <| by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hce_eq]; congr 1
          have hd_mul : d = d ^ ((2 : ℝ) / 3) * d ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hd_pos]; norm_num
          have h23 : d ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
          have hl2 : Real.log 2 ≠ 0 := hlog2_pos.ne'
          dsimp only [c, τ]; nth_rw 2 [hd_mul]; field_simp
      calc _ ≤ Real.exp ((C₁ / 2) * τ) * Real.exp (-C₁ * τ) :=
            mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
        _ = Real.exp (-(C₁ / 2) * τ) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-Real.log (1 / d)) := Real.exp_le_exp.mpr <| by
            have hsm' : 2 * Real.log (1 / d) / C₁ < τ := by rwa [div_mul_eq_mul_div] at hsmall
            linarith [(div_lt_iff₀ hC₁_pos).mp hsm']
        _ = d := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hd_pos]
        _ ≤ d ^ ((1 : ℝ) / 3) := by
            conv_lhs => rw [← Real.rpow_one d]
            exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le1 (by norm_num)
    refine (algo_part2_far_bound C L hδ_pos hδδ' hδ').trans ?_
    calc _ ≤ (n : ℝ) * ∑ p : (ι → ZMod 2) × (ι → ZMod 2),
              (codeChannelJointPMF C δ' hδ'_0 hδ'_1 p).toReal * d ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (hlist_exp p.2) ENNReal.toReal_nonneg) hn_pos.le
      _ = (n : ℝ) * d ^ ((1 : ℝ) / 3) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hsum_1 : ∑ x : ι → ZMod 2, ∑ z : ι → ZMod 2, ∑ s : ι → Bool, ∑ u : ι → ZMod 2,
      algoJointWt C δ γ hδ_pos.le hδ_le1 hγ0.le hγ1.le x z s u = 1 := by
    simp only [algoJointWt, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  have hsplit : E (fun x z s u ↦
        (hammingNorm (x + pickMinOnS (L (corruptOnS s (x + z) u)) s (x + z)) : ℝ)) ≤
      E f1 + E f2 + τ := by
    have h3 : E (fun _ _ _ _ ↦ τ) = τ := by
      dsimp only [E, algoExpect]; simp_rw [← Finset.sum_mul, hsum_1, one_mul]
    dsimp only [E, algoExpect] at h3 ⊢; conv_rhs => arg 2; rw [← h3]
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (hpoint_3 x z s u) (algoJointWt_nonneg ..)
  have htotal : (n : ℝ) * bitErrorProb C δ hδ_pos.le hδ_le1 ≤
      (n : ℝ) * ((2 * Real.sqrt (2 * Real.log 2 / C₁) + 2) * d ^ ((1 : ℝ) / 3)) := by
    have hcomb := hmap_opt.trans hsplit; dsimp only [τ] at hcomb; linarith
  exact (le_of_mul_le_mul_left htotal hn_pos).trans <|
    mul_le_mul_of_nonneg_right
      ((by linarith : 2 * Real.sqrt (2 * Real.log 2 / C₁) + 2 ≤
        2 * Real.sqrt (2 * Real.log 2 / C₁) + 3).trans (le_max_right _ _))
      (Real.rpow_nonneg hd_pos.le _)

/-- Asymptotic entropy-to-bit-error bound for symmetric binary linear codes: for `δ ∈ [0, 1 / 2)`,
`δ' ∈ (δ, 1 / 2)`, and any sequence of symmetric binary linear codes `C i` on nonempty finite
index sets `ι i` with `normCodeCondEnt (C i) δ' → 0`, there exists `K > 0` such that eventually
`bitErrorProb (C i) δ ≤ K * (normCodeCondEnt (C i) δ') ^ (1 / 3)`, and consequently
`bitErrorProb (C i) δ → 0`. -/
theorem theorem_listDecoding_bitErr_bound {δ δ' : ℝ}
    (hδ0 : 0 ≤ δ) (hδδ' : δ < δ') (hδ' : δ' < 1 / 2)
    {ι : ℕ → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
    (C : ∀ i, Submodule (ZMod 2) (ι i → ZMod 2))
    (hsym : ∀ i (j : ι i),
      bitErrorProbAt (C i) δ hδ0 (by linarith) j = bitErrorProb (C i) δ hδ0 (by linarith))
    (hlim : Tendsto (fun i : ℕ ↦ normCodeCondEnt (C i) δ' (by linarith) (by linarith))
      atTop (𝓝 0)) :
    (∃ K > 0, ∀ᶠ i : ℕ in atTop,
      bitErrorProb (C i) δ hδ0 (by linarith) ≤
        K * (normCodeCondEnt (C i) δ' (by linarith) (by linarith)) ^ ((1 : ℝ) / 3)) ∧
    Tendsto (fun i : ℕ ↦ bitErrorProb (C i) δ hδ0 (by linarith)) atTop (𝓝 0) := by
  obtain ⟨K, hK_pos, hK⟩ := bitErrorProb_le_const_mul_rpow_one_third hδ0 hδδ' hδ'
  have hbound : ∀ i : ℕ, bitErrorProb (C i) δ hδ0 (by linarith) ≤
      K * (normCodeCondEnt (C i) δ' (by linarith) (by linarith)) ^ ((1 : ℝ) / 3) :=
    fun i ↦ hK (C i) (hsym i)
  refine ⟨⟨K, hK_pos, Eventually.of_forall hbound⟩, ?_⟩
  have hrhs : Tendsto
      (fun i : ℕ ↦ K * (normCodeCondEnt (C i) δ' (by linarith) (by linarith)) ^ ((1 : ℝ) / 3))
      atTop (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ K * x ^ ((1 : ℝ) / 3) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
      (hc.tendsto 0).comp hlim
  exact squeeze_zero (fun i ↦ bitErrorProb_nonneg (C i) δ hδ0 (by linarith)) hbound hrhs

end DecodingAlgorithm

end Papers.arxiv_2411_13493

end
