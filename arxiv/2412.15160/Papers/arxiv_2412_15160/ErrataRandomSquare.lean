module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.RandomSchurBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Formalization Note 1: Random Schur-Square Tight-Length Counterexample (`arXiv:2412.15160v2`)

Counterexample to the unguarded tight-length bound in Proposition 2 (`prop:randomsquaredim`,
`One_file.tex:L367-372`) at `n k = (k + 1).choose 2 + 1` over any fixed finite field `F`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open CodingTheory Polynomial TauCeti
open scoped Matrix

/-! ### Item 1: Random systematic code Schur-square dimension (`prop:randomsquaredim`) -/

section ErratumRandomSquareDim

private theorem pairQuadForm_smul_single {F : Type*} [CommRing F] {k : ℕ}
    (a : StrictPair k → F) (i₀ : Fin k) (c : F) :
    pairQuadForm a (c • Pi.single i₀ (1 : F)) = 0 := by
  rw [pairQuadForm_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases h1 : p.1.1 = i₀
  · simp [Pi.single_eq_of_ne (ne_of_gt (h1 ▸ p.2))]
  · simp [Pi.single_eq_of_ne h1]

private theorem mulVec_pi_single {F : Type*} [CommRing F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) F) (j₀ i : Fin k) :
    (M *ᵥ Pi.single j₀ (1 : F)) i = M i j₀ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j₀ (fun _ _ hl ↦ by simp [Pi.single_eq_of_ne hl])
    (fun h ↦ absurd (Finset.mem_univ j₀) h)]
  simp

private theorem pairQuadForm_add_smul_single {F : Type*} [CommRing F] {k : ℕ}
    (a : StrictPair k → F) (u : Fin k → F) (i₀ : Fin k) (c : F) :
    pairQuadForm a (u + c • Pi.single i₀ (1 : F)) =
      pairQuadForm a u + c * (symmZeroDiagMatrix a *ᵥ u) i₀ := by
  have hpol := pairQuadForm_add_sub_sub a u (c • Pi.single i₀ (1 : F))
  rw [pairQuadForm_smul_single, sub_zero, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hpol
  have hrhs : u ⬝ᵥ (symmZeroDiagMatrix a *ᵥ Pi.single i₀ (1 : F)) =
      (symmZeroDiagMatrix a *ᵥ u) i₀ := by
    change ∑ j, u j * (symmZeroDiagMatrix a *ᵥ Pi.single i₀ (1 : F)) j =
      ∑ j, symmZeroDiagMatrix a i₀ j * u j
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_pi_single, (isSymm_symmZeroDiagMatrix a).apply i₀ j, mul_comm]
  rw [hrhs] at hpol
  linear_combination hpol

private theorem card_pairQuadForm_zero_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {a : StrictPair k → F} (ha : a ≠ 0) :
    (Fintype.card F - 1) * Fintype.card F ^ (k - 2) ≤
      (Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0).card := by
  obtain ⟨p, hap⟩ := Function.ne_iff.mp ha
  replace hap : a p ≠ 0 := hap
  set i₀ : Fin k := p.1.1
  set j₀ : Fin k := p.1.2
  have hlt : i₀ < j₀ := p.2
  have hne : i₀ ≠ j₀ := ne_of_lt hlt
  let S : Finset (Fin k) := {i₀, j₀}
  let ext0 : ({j : Fin k // j ∉ S} → F) → (Fin k → F) := fun g j ↦
    if hj : j ∉ S then g ⟨j, hj⟩ else 0
  let φ : ({j : Fin k // j ∉ S} → F) × F → (Fin k → F) := fun gt ↦
    let u : Fin k → F := ext0 gt.1
    let v : Fin k → F := u + ((gt.2 - (symmZeroDiagMatrix a *ᵥ u) i₀) / a p) • Pi.single j₀ (1 : F)
    v + (-pairQuadForm a v / gt.2) • Pi.single i₀ (1 : F)
  let T : Finset F := Finset.univ.erase 0
  let dom : Finset (({j : Fin k // j ∉ S} → F) × F) := Finset.univ ×ˢ T
  let tgt : Finset (Fin k → F) := Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm a u = 0
  have hmaps : Set.MapsTo φ (dom : Set _) (tgt : Set _) := by
    intro gt hgt
    have ht0 : gt.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_coe.mp hgt)).2).1
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    dsimp only [φ]
    set u : Fin k → F := ext0 gt.1
    set v : Fin k → F := u + ((gt.2 - (symmZeroDiagMatrix a *ᵥ u) i₀) / a p) • Pi.single j₀ (1 : F)
    have hLv : (symmZeroDiagMatrix a *ᵥ v) i₀ = gt.2 := by
      rw [show v = u + ((gt.2 - (symmZeroDiagMatrix a *ᵥ u) i₀) / a p) • Pi.single j₀ (1 : F) from
        rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mulVec_pi_single, symmZeroDiagMatrix_apply_lt a hlt, div_mul_cancel₀ _ hap]
      ring
    rw [pairQuadForm_add_smul_single, hLv, div_mul_cancel₀ _ ht0, add_neg_cancel]
  have hinj : Set.InjOn φ (dom : Set _) := by
    rintro ⟨g₁, t₁⟩ _ ⟨g₂, t₂⟩ _ heq
    have hg_eq : g₁ = g₂ := by
      ext ⟨j, hj⟩
      have hj' : j ≠ i₀ ∧ j ≠ j₀ := by
        simpa [S, Finset.mem_insert, Finset.mem_singleton, not_or] using hj
      simpa [φ, ext0, hj, Pi.single_eq_of_ne hj'.1, Pi.single_eq_of_ne hj'.2] using congrFun heq j
    subst hg_eq
    have hj₀ := congrFun heq j₀
    have hj₀S : j₀ ∈ S := by simp [S]
    simp only [φ, ext0, hj₀S, not_true_eq_false, ↓reduceDIte, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, mul_zero, add_zero, mul_one,
      zero_add] at hj₀
    have hmul := congrArg (· * a p) hj₀
    rw [div_mul_cancel₀ _ hap, div_mul_cancel₀ _ hap] at hmul
    exact Prod.ext rfl (by linear_combination hmul)
  have hcard_le := Finset.card_le_card_of_injOn φ hmaps hinj
  have hcard_sub : Fintype.card {j : Fin k // j ∉ S} = k - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair hne]
  dsimp only [dom, tgt] at hcard_le
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, hcard_sub,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, mul_comm] at hcard_le
  exact hcard_le

private theorem exists_nonzero_mem_ker_quadraticEvalMap_of_lt {F : Type*} [Field F]
    {k c : ℕ} (hc : c < k.choose 2) (R₀ : Matrix (Fin k) (Fin c) F) :
    ∃ a : StrictPair k → F, a ≠ 0 ∧ a ∈ LinearMap.ker (quadraticEvalMap R₀) := by
  have hne : LinearMap.ker (quadraticEvalMap R₀) ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      card_strictPair, Fintype.card_fin] at hle
    omega
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨a, ha_ne, ha_mem⟩

/-- **Item 1 (`prop:randomsquaredim`, `One_file.tex:L367-372`)**: over any finite field `F` of
cardinality `q`, the tight length schedule `n k := (k + 1).choose 2 + 1` satisfies the strict
inequality `(k + 1).choose 2 < n k` for every `k`, yet for all `k ≥ 2` the proportion of
`k × (n k - k)` systematic parity blocks `Rmat` with
`Module.finrank F (schurSquare (systematicCode Rmat)) < (k + 1).choose 2` is at least
`((q - 1) / q ^ 2) ^ 2 > 0`, so the failure probability does not tend to `0` as `k → ∞`. -/
theorem erratum_randomsquaredim_v2_tight_length (F : Type*) [Field F] [Fintype F] :
    let n : ℕ → ℕ := fun k ↦ (k + 1).choose 2 + 1
    (∀ k : ℕ, (k + 1).choose 2 < n k) ∧
      (∀ k : ℕ, 2 ≤ k →
        (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2) ^ 2 ≤
          ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin (n k - k)) F ↦
            Module.finrank F (schurSquare (systematicCode Rmat)) < (k + 1).choose 2).card : ℝ) /
          (Fintype.card F : ℝ) ^ (k * (n k - k))) ∧
      ¬ Filter.Tendsto
        (fun k : ℕ ↦
          ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin (n k - k)) F ↦
            Module.finrank F (schurSquare (systematicCode Rmat)) < (k + 1).choose 2).card : ℝ) /
          (Fintype.card F : ℝ) ^ (k * (n k - k)))
        Filter.atTop (nhds 0) := by
  classical
  intro n
  have hbound :
      ∀ k : ℕ, 2 ≤ k →
        (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2) ^ 2 ≤
          ((Finset.univ.filter fun Rmat : Matrix (Fin k) (Fin (n k - k)) F ↦
            Module.finrank F (schurSquare (systematicCode Rmat)) < (k + 1).choose 2).card : ℝ) /
          (Fintype.card F : ℝ) ^ (k * (n k - k)) := by
    intro k hk2
    set m : ℕ := k.choose 2
    have hch_succ : (k + 1).choose 2 = k + m := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
    have hnk_sub : n k - k = m + 1 := by dsimp only [n]; omega
    have hm1 : 1 ≤ m := by
      have h22 : (2 : ℕ).choose 2 = 1 := by decide
      exact h22 ▸ Nat.choose_le_choose 2 hk2
    have hm_lt : m - 1 < m := by omega
    let aOf : Matrix (Fin k) (Fin (m - 1)) F → (StrictPair k → F) := fun R₀ ↦
      Classical.choose (exists_nonzero_mem_ker_quadraticEvalMap_of_lt hm_lt R₀)
    have haOf_ne : ∀ R₀, aOf R₀ ≠ 0 := fun R₀ ↦
      (Classical.choose_spec (exists_nonzero_mem_ker_quadraticEvalMap_of_lt hm_lt R₀)).1
    have haOf_ker : ∀ R₀, aOf R₀ ∈ LinearMap.ker (quadraticEvalMap R₀) := fun R₀ ↦
      (Classical.choose_spec (exists_nonzero_mem_ker_quadraticEvalMap_of_lt hm_lt R₀)).2
    let Z : Matrix (Fin k) (Fin (m - 1)) F → Finset (Fin k → F) := fun R₀ ↦
      Finset.univ.filter fun u : Fin k → F ↦ pairQuadForm (aOf R₀) u = 0
    let D : Finset (Σ _ : Matrix (Fin k) (Fin (m - 1)) F, (Fin k → F) × (Fin k → F)) :=
      Finset.univ.sigma fun R₀ ↦ Z R₀ ×ˢ Z R₀
    let mkRmat : (Σ _ : Matrix (Fin k) (Fin (m - 1)) F, (Fin k → F) × (Fin k → F)) →
        Matrix (Fin k) (Fin (n k - k)) F := fun x i j ↦
      if h1 : j.1 < m - 1 then x.1 i ⟨j.1, h1⟩ else if j.1 = m - 1 then x.2.1 i else x.2.2 i
    let failSet : Finset (Matrix (Fin k) (Fin (n k - k)) F) :=
      Finset.univ.filter fun Rmat ↦
        Module.finrank F (schurSquare (systematicCode Rmat)) < (k + 1).choose 2
    have hmaps : Set.MapsTo mkRmat (D : Set _) (failSet : Set _) := by
      intro x hx
      rcases Finset.mem_product.mp (Finset.mem_sigma.mp (Finset.mem_coe.mp hx)).2 with ⟨hu₁, hu₂⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hker_mem : aOf x.1 ∈ LinearMap.ker (quadraticEvalMap (mkRmat x)) := by
        rw [mem_ker_quadraticEvalMap_iff]
        intro col
        by_cases h1 : col.1 < m - 1
        · have hcol : (fun i ↦ mkRmat x i col) = (fun i ↦ x.1 i ⟨col.1, h1⟩) := by
            ext i; simp [mkRmat, h1]
          rw [hcol]
          exact (mem_ker_quadraticEvalMap_iff x.1 (aOf x.1)).mp (haOf_ker x.1) ⟨col.1, h1⟩
        · by_cases h2 : col.1 = m - 1
          · have hcol : (fun i ↦ mkRmat x i col) = x.2.1 := by ext i; simp [mkRmat, h2]
            rw [hcol]; exact (Finset.mem_filter.mp hu₁).2
          · have hcol : (fun i ↦ mkRmat x i col) = x.2.2 := by ext i; simp [mkRmat, h1, h2]
            rw [hcol]; exact (Finset.mem_filter.mp hu₂).2
      have hker_ne : LinearMap.ker (quadraticEvalMap (mkRmat x)) ≠ ⊥ := fun hbot ↦
        haOf_ne x.1 ((Submodule.mem_bot F).mp (hbot ▸ hker_mem))
      have hker_pos : 0 < Module.finrank F (LinearMap.ker (quadraticEvalMap (mkRmat x))) :=
        Nat.pos_of_ne_zero fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0)
      rw [finrank_schurSquare_systematicCode_eq]
      omega
    have hinj : Set.InjOn mkRmat (D : Set _) := by
      rintro ⟨R₁, u₁, v₁⟩ _ ⟨R₂, u₂, v₂⟩ _ heq
      have hR : R₁ = R₂ := by
        ext i j
        simpa [mkRmat, j.2] using congrFun (congrFun heq i) ⟨j.1, by omega⟩
      have hu : u₁ = u₂ := by
        ext i
        simpa [mkRmat] using congrFun (congrFun heq i) ⟨m - 1, by omega⟩
      have hv : v₁ = v₂ := by
        ext i
        have hlt1 : ¬ (m < m - 1) := by omega
        have hne1 : m ≠ m - 1 := by omega
        simpa [mkRmat, hlt1, hne1] using congrFun (congrFun heq i) ⟨m, by omega⟩
      subst hR; subst hu; subst hv; rfl
    have hD_ge :
        Fintype.card F ^ (k * (m - 1)) *
          ((Fintype.card F - 1) * Fintype.card F ^ (k - 2)) ^ 2 ≤ D.card := by
      rw [Finset.card_sigma]
      have hsum :
          ∑ _R₀ : Matrix (Fin k) (Fin (m - 1)) F,
              ((Fintype.card F - 1) * Fintype.card F ^ (k - 2)) ^ 2 ≤
            ∑ R₀ : Matrix (Fin k) (Fin (m - 1)) F, (Z R₀ ×ˢ Z R₀).card := by
        refine Finset.sum_le_sum fun R₀ _ ↦ ?_
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul (card_pairQuadForm_zero_ge (haOf_ne R₀))
          (card_pairQuadForm_zero_ge (haOf_ne R₀))
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
      have hcard_R₀ : Fintype.card (Matrix (Fin k) (Fin (m - 1)) F) =
          Fintype.card F ^ (k * (m - 1)) := by
        change Fintype.card (Fin k → Fin (m - 1) → F) = _
        simp [← pow_mul, mul_comm k (m - 1)]
      rwa [hcard_R₀] at hsum
    have hcard_nat := hD_ge.trans (Finset.card_le_card_of_injOn mkRmat hmaps hinj)
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    have hcard_real :
        (Fintype.card F : ℝ) ^ (k * (m - 1)) *
          (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (k - 2)) ^ 2 ≤
        (failSet.card : ℝ) := by
      have hcast :
          ((Fintype.card F ^ (k * (m - 1)) *
            ((Fintype.card F - 1) * Fintype.card F ^ (k - 2)) ^ 2 : ℕ) : ℝ) ≤
          (failSet.card : ℝ) := by exact_mod_cast hcard_nat
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one] at hcast
      exact hcast
    have hexp : k * (m - 1) + (k - 2) * 2 + 4 = k * (n k - k) := by
      rw [hnk_sub]
      have h1 : k * (m - 1) + k = k * m := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hm1]
      have h2 : k * (m + 1) = k * m + k := by ring
      omega
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ (k * (n k - k)))]
    have hlhs :
        (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2) ^ 2 *
          (Fintype.card F : ℝ) ^ (k * (n k - k)) =
        (Fintype.card F : ℝ) ^ (k * (m - 1)) *
          (((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (k - 2)) ^ 2 := by
      rw [← hexp, pow_add, pow_add, div_pow, mul_pow, ← pow_mul, ← pow_mul]
      field_simp [hq_pos.ne']
      ring
    rwa [hlhs]
  refine ⟨fun _ ↦ Nat.lt_succ_self _, hbound, fun hlim ↦ ?_⟩
  have hq2 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hc_pos : (0 : ℝ) < (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2) ^ 2 := by
    positivity
  have hle0 := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨2, hbound⟩)
  linarith

end ErratumRandomSquareDim

end Papers.arxiv_2412_15160
