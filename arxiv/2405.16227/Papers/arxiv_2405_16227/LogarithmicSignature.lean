module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, Maksym
   Kolisnyk, Svitlana Khalimova, Oleksandr Sievierinov, "SIGNLINE: Digital signature scheme
   based on linear equations cryptosystem", arXiv:2405.16227, https://arxiv.org/abs/2405.16227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16227.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic Signatures, Cardinalities, and Affine Collapse (`arXiv:2405.16227` §3.2 Step 1)

This module formalizes §3.2 Step 1 (`paper.md:53–161`) of SIGNLINE (`arXiv:2405.16227`):
the mixed-radix encoding (`paper.md:148`), bijectivity preservation of all seven Step-1
transformations `ρ₁`–`ρ₇`, exact parameter-space cardinalities (`card_triangularNoise_bits`,
`card_splitHalfPerm`, `card_recordPerm_type4`, `card_galoisField_units`, `card_GL_zmod2`,
`card_GL_zmod2_bounds`, `card_blockShifts`, including the tight logarithmic bound
`2 ^ (m ^ 2 - 2) < |GL_m(𝔽₂)| < 2 ^ (m ^ 2 - 1)` for all `m ≥ 2`), and two concrete mathematical
refutations under standard Lean axioms:

1. **Unique determination of homomorphic transformations (`paper.md:119–144`)**: given a bijective
   `β₅` and `β = σ(γ · β₅) + t`, both the composite linear map `L(x) = σ(γ · x)` and the block
   shifts `t` are uniquely determined; the exact solution count in `(γ, σ, t)` (and in `(γ, σ)`
   without shifts) is `2 ^ m - 1`, refuting the claimed complexities `2 ^ (m ^ 2 - 2 m - 2)` and
   `2 ^ (1.5 m ^ 2 - 2)` for all `m ≥ 4`.
2. **Exact affine `𝔽₂`-linearity of Step-1 arrays (`paper.md:10, 73–98, 117, 156`)**: every type
   `(2, …, 2)` block array and every Step-1 merged type `(4, …, 4)` block array (even after all
   `(4!) ^ (m / 2)` intra-block record permutations `ρ₄`, since every permutation of an affine
   2-plane over `𝔽₂` preserves its zero block sum) evaluates as an invertible affine `𝔽₂`-linear
   map directly readable from the array entries alone.
-/

public section

namespace Papers.arxiv_2405_16227

private theorem two_zsmul_zmod2 {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] (x : F) :
    (2 : ℤ) • x = 0 := by
  rw [two_zsmul, add_self_zmod2]

/-! ### Mixed-Radix Bijection (`paper.md:148`) -/

private theorem bitOffset_castSucc {s : ℕ} (b : Fin (s + 1) → ℕ) (j : Fin s) :
    bitOffset b j.castSucc = bitOffset (fun i : Fin s ↦ b i.castSucc) j := by
  rw [bitOffset_eq, bitOffset_eq]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, by
    have hlt : i < j.castSucc := (Finset.mem_filter.mp hi).2
    exact lt_trans hlt j.isLt⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    have hlt : i < j.castSucc := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  · intro a _ b' _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    have hlt : i < j := (Finset.mem_filter.mp hi).2
    exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩

private theorem bitOffset_last {s : ℕ} (b : Fin (s + 1) → ℕ) :
    bitOffset b (Fin.last s) = ∑ i : Fin s, b i.castSucc := by
  rw [bitOffset_eq]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, by
    have hlt : i < Fin.last s := (Finset.mem_filter.mp hi).2
    exact hlt⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _ b' _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i _
    exact ⟨i.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩

/-- The mixed-radix encoding of `R` is strictly below `2 ^ (∑ j, b j)` (`paper.md:148`). -/
theorem mixedRadixEncode_lt : ∀ {s : ℕ} (b : Fin s → ℕ)
    (R : ArrayInput s (fun j ↦ 2 ^ b j)),
    mixedRadixEncode b R < 2 ^ (∑ j : Fin s, b j)
  | 0, _, _ => by simp [mixedRadixEncode_eq]
  | s + 1, b, R => by
    rw [mixedRadixEncode_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, pow_add]
    have hprev :
        ∑ i : Fin s, 2 ^ bitOffset b i.castSucc * (R i.castSucc).val <
          2 ^ (∑ i : Fin s, b i.castSucc) := by
      have ih := mixedRadixEncode_lt (fun i : Fin s ↦ b i.castSucc) (fun i ↦ R i.castSucc)
      rw [mixedRadixEncode_eq] at ih
      simpa [bitOffset_castSucc] using ih
    rw [bitOffset_last]
    have hlast : (R (Fin.last s)).val + 1 ≤ 2 ^ b (Fin.last s) := (R (Fin.last s)).isLt
    calc
      ∑ i : Fin s, 2 ^ bitOffset b i.castSucc * (R i.castSucc).val +
          2 ^ (∑ i : Fin s, b i.castSucc) * (R (Fin.last s)).val
        < 2 ^ (∑ i : Fin s, b i.castSucc) +
            2 ^ (∑ i : Fin s, b i.castSucc) * (R (Fin.last s)).val := by omega
      _ = 2 ^ (∑ i : Fin s, b i.castSucc) * ((R (Fin.last s)).val + 1) := by ring
      _ ≤ 2 ^ (∑ i : Fin s, b i.castSucc) * 2 ^ b (Fin.last s) :=
            Nat.mul_le_mul_left _ hlast

/-- The mixed-radix encoding (`paper.md:148`) is injective. -/
theorem mixedRadixEncode_injective : ∀ {s : ℕ} (b : Fin s → ℕ),
    Function.Injective (mixedRadixEncode b)
  | 0, _ => fun _ _ _ ↦ funext fun j ↦ Fin.elim0 j
  | s + 1, b => by
    intro R₁ R₂ h
    rw [mixedRadixEncode_eq, mixedRadixEncode_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, bitOffset_last] at h
    set S := ∑ i : Fin s, b i.castSucc
    have h₁ : ∑ i : Fin s, 2 ^ bitOffset b i.castSucc * (R₁ i.castSucc).val < 2 ^ S := by
      have ih := mixedRadixEncode_lt (fun i : Fin s ↦ b i.castSucc) (fun i ↦ R₁ i.castSucc)
      rw [mixedRadixEncode_eq] at ih
      simpa [bitOffset_castSucc] using ih
    have h₂ : ∑ i : Fin s, 2 ^ bitOffset b i.castSucc * (R₂ i.castSucc).val < 2 ^ S := by
      have ih := mixedRadixEncode_lt (fun i : Fin s ↦ b i.castSucc) (fun i ↦ R₂ i.castSucc)
      rw [mixedRadixEncode_eq] at ih
      simpa [bitOffset_castSucc] using ih
    have hlast_val : (R₁ (Fin.last s)).val = (R₂ (Fin.last s)).val := by
      have hdiv := congrArg (· / 2 ^ S) h
      have hpos : 0 < 2 ^ S := Nat.two_pow_pos S
      rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂, zero_add, zero_add] at hdiv
      exact hdiv
    have hprev_eq :
        mixedRadixEncode (fun i : Fin s ↦ b i.castSucc) (fun i ↦ R₁ i.castSucc) =
          mixedRadixEncode (fun i : Fin s ↦ b i.castSucc) (fun i ↦ R₂ i.castSucc) := by
      rw [mixedRadixEncode_eq, mixedRadixEncode_eq]
      simp only [← bitOffset_castSucc]
      rw [hlast_val] at h
      exact Nat.add_right_cancel h
    have hprev := mixedRadixEncode_injective (fun i : Fin s ↦ b i.castSucc) hprev_eq
    funext j
    refine Fin.lastCases ?_ ?_ j
    · exact Fin.ext hlast_val
    · intro i; exact congrFun hprev i

/-- The mixed-radix decomposition (`paper.md:148`) defines a bijection between `ArrayInput`
and `Fin (2 ^ m)` whenever the block bit-widths sum to `m`. -/
noncomputable def mixedRadixEquiv {s m : ℕ} (b : Fin s → ℕ) (hm : ∑ j : Fin s, b j = m) :
    ArrayInput s (fun j ↦ 2 ^ b j) ≃ Fin (2 ^ m) :=
  Equiv.ofBijective
    (fun R ↦ ⟨mixedRadixEncode b R, hm ▸ mixedRadixEncode_lt b R⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun R₁ R₂ h ↦ mixedRadixEncode_injective b (congrArg Fin.val h), ?_⟩
      simp [Fintype.card_pi, Finset.prod_pow_eq_pow_sum, hm])

/-- The numerical value of `mixedRadixEquiv` agrees with `mixedRadixEncode`. -/
theorem mixedRadixEquiv_val {s m : ℕ} (b : Fin s → ℕ) (hm : ∑ j : Fin s, b j = m)
    (R : ArrayInput s (fun j ↦ 2 ^ b j)) :
    (mixedRadixEquiv b hm R).val = mixedRadixEncode b R := by
  rfl

/-! ### Bijectivity of `β₁` and Step-1 Transformations `ρ₁`–`ρ₇` (`paper.md:53–98`) -/

/-- Canonical bijection `Fin 2 ≃ ZMod 2` identifying record bits `0, 1` with `𝔽₂`. -/
def fin2EquivZMod2 : Fin 2 ≃ ZMod 2 where
  toFun i := if i.val = 0 then 0 else 1
  invFun c := if c = 0 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv c := by fin_cases c <;> rfl

/-- Canonical bijection between type `(2, …, 2)` inputs and binary vectors `Fin m → ZMod 2`. -/
def inputToBits2 (m : ℕ) : ArrayInput m (fun _ ↦ 2) ≃ (Fin m → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ fin2EquivZMod2

/-- Coordinate formula for `inputToBits2`. -/
theorem inputToBits2_apply {m : ℕ} (R : ArrayInput m (fun _ ↦ 2)) (j : Fin m) :
    inputToBits2 m R j = if (R j).val = 0 then 0 else 1 := by rfl

/-- Evaluation of `simpleLogSig e` equals the basis expansion of `inputToBits2 m R`. -/
theorem eval_simpleLogSig {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F) (R : ArrayInput m (fun _ ↦ 2)) :
    (simpleLogSig e).eval R = ∑ j : Fin m, inputToBits2 m R j • e j := by
  rw [BlockArray.eval_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [simpleLogSig_entry, inputToBits2_apply]
  split_ifs <;> simp

/-- The simple factorization array `β₁` of type `(2, …, 2)` is a bijective logarithmic
signature (`paper.md:58,73`). -/
theorem simpleLogSig_isLogSignature {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F) : (simpleLogSig e).IsLogSignature := by
  rw [BlockArray.isLogSignature_iff]
  have hcomp : (simpleLogSig e).eval = e.equivFun.symm ∘ inputToBits2 m := by
    funext R
    rw [Function.comp_apply, eval_simpleLogSig, Module.Basis.equivFun_symm_apply]
  rw [hcomp]
  exact e.equivFun.symm.bijective.comp (inputToBits2 m).bijective

/-- Transformation `ρ₁` (strictly lower-triangular noise) preserves bijectivity of the
logarithmic signature (`paper.md:59,75`). -/
theorem applyNoise_isLogSignature {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F) (noise : TriangularNoise m) :
    (applyNoise e noise).IsLogSignature := by
  rw [BlockArray.isLogSignature_iff]
  let f : (Fin m → ZMod 2) →ₗ[ZMod 2] F :=
    { toFun := fun c ↦ ∑ j : Fin m,
        c j • (e j + ∑ k : Fin m, if h : k < j then noise j k h • e k else 0)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have heval : (applyNoise e noise).eval = f ∘ inputToBits2 m := by
    funext R
    rw [Function.comp_apply, BlockArray.eval_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [applyNoise_entry, inputToBits2_apply]
    change (if (R j).val = 0 then (0 : F) else _) = _
    split_ifs <;> simp
  rw [heval]
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    have hnonempty : (Finset.univ.filter (fun j : Fin m ↦ c j ≠ 0)).Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    set S := Finset.univ.filter (fun j : Fin m ↦ c j ≠ 0)
    set jmax := S.max' hnonempty
    have hjmax_mem : jmax ∈ S := Finset.max'_mem S hnonempty
    have hjmax_ne : c jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
    have hcoord := congrArg (fun x ↦ e.repr x jmax) hc
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoord
    have hcalc : e.repr (f c) jmax = c jmax := by
      change e.repr (∑ j : Fin m,
        c j • (e j + ∑ k : Fin m, if h : k < j then noise j k h • e k else 0)) jmax = c jmax
      rw [map_sum]
      change (Finsupp.lapply (R := ZMod 2) jmax) (∑ j : Fin m,
        e.repr (c j • (e j + ∑ k : Fin m, if h : k < j then noise j k h • e k else 0))) = c jmax
      rw [map_sum]
      rw [Finset.sum_eq_single jmax]
      · simp only [Finsupp.lapply_apply, map_smul, map_add,
          Module.Basis.repr_self, Finsupp.single_eq_same]
        have hzero : e.repr (∑ k : Fin m,
            if h : k < jmax then noise jmax k h • e k else 0) jmax = 0 := by
          rw [map_sum]
          change (Finsupp.lapply (R := ZMod 2) jmax) (∑ k : Fin m,
            e.repr (if h : k < jmax then noise jmax k h • e k else 0)) = 0
          rw [map_sum]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp only [Finsupp.lapply_apply]
          split_ifs with hlt
          · simp [Module.Basis.repr_self, ne_of_lt hlt]
          · simp
        rw [hzero, add_zero, smul_eq_mul, mul_one]
      · intro j _ hne_j
        simp only [Finsupp.lapply_apply]
        have hc_or_lt : c j = 0 ∨ j < jmax := by
          by_cases hcj : c j = 0
          · exact Or.inl hcj
          · right
            have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
            exact lt_of_le_of_ne (Finset.le_max' S j hmem) hne_j
        rcases hc_or_lt with hcj | hlt
        · simp [hcj]
        · simp only [map_smul, map_add, Finsupp.smul_apply, Finsupp.add_apply,
            Module.Basis.repr_self, Finsupp.single_apply, hne_j, ↓reduceIte, zero_add]
          have hzero : e.repr (∑ k : Fin m,
              if h : k < j then noise j k h • e k else 0) jmax = 0 := by
            rw [map_sum]
            change (Finsupp.lapply (R := ZMod 2) jmax) (∑ k : Fin m,
              e.repr (if h : k < j then noise j k h • e k else 0)) = 0
            rw [map_sum]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            simp only [Finsupp.lapply_apply]
            split_ifs with hkj
            · simp [Module.Basis.repr_self, ne_of_lt (lt_trans hkj hlt)]
            · simp
          rw [hzero, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ jmax) hnot
    exact hjmax_ne (hcalc.symm.trans hcoord)
  have hf_bij : Function.Bijective f := by
    have hcomp_inj : Function.Injective (e.equivFun ∘ f) :=
      e.equivFun.injective.comp hf_inj
    have hcomp_bij : Function.Bijective (e.equivFun ∘ f) :=
      Finite.injective_iff_bijective.mp hcomp_inj
    have hfun : f = e.equivFun.symm ∘ (e.equivFun ∘ f) := by
      funext c; simp
    rw [hfun]
    exact e.equivFun.symm.bijective.comp hcomp_bij
  exact hf_bij.comp (inputToBits2 m).bijective

/-- Transformation `ρ₂` (block permutation) preserves bijectivity (`paper.md:61,78–80`). -/
theorem permuteBlocks_isLogSignature {F : Type*} [AddCommMonoid F] {s r₀ : ℕ}
    (π : Equiv.Perm (Fin s)) {β : BlockArray F s (fun _ ↦ r₀)} (hβ : β.IsLogSignature) :
    (permuteBlocks π β).IsLogSignature := by
  rw [BlockArray.isLogSignature_iff] at hβ ⊢
  let ePerm : ArrayInput s (fun _ ↦ r₀) ≃ ArrayInput s (fun _ ↦ r₀) :=
    { toFun := fun R j ↦ R (π.symm j)
      invFun := fun R j ↦ R (π j)
      left_inv := fun R ↦ funext fun j ↦ congrArg R (π.symm_apply_apply j)
      right_inv := fun R ↦ funext fun j ↦ congrArg R (π.apply_symm_apply j) }
  have heval : (permuteBlocks π β).eval = β.eval ∘ ePerm := by
    funext R
    rw [Function.comp_apply, BlockArray.eval_eq_sum, BlockArray.eval_eq_sum]
    have h1 :
        ∑ j : Fin s, (permuteBlocks π β).entry j (R j) =
          ∑ j : Fin s, β.entry (π j) (ePerm R (π j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [permuteBlocks_entry]
      exact congrArg (β.entry (π j)) (congrArg R (π.symm_apply_apply j)).symm
    exact h1.trans (Equiv.sum_comp π (fun j ↦ β.entry j (ePerm R j)))
  rw [heval]
  exact hβ.comp ePerm.bijective

/-- Transformation `ρ₃` (pairwise block merging) preserves bijectivity (`paper.md:82`). -/
theorem mergePairs_isLogSignature {F : Type*} [AddCommMonoid F] {h : ℕ}
    {β : BlockArray F (2 * h) (fun _ ↦ 2)} (hβ : β.IsLogSignature) :
    (mergePairs β).IsLogSignature := by
  rw [BlockArray.isLogSignature_iff] at hβ ⊢
  let splitInput : ArrayInput h (fun _ ↦ 4) ≃ ArrayInput (2 * h) (fun _ ↦ 2) :=
    { toFun := fun R k ↦
        if hk : k.val < h then (fin4EquivPair (R ⟨k.val, hk⟩)).1
        else (fin4EquivPair (R ⟨k.val - h, by omega⟩)).2
      invFun := fun R j ↦
        fin4EquivPair.symm (R ⟨j.val, by omega⟩, R ⟨h + j.val, by omega⟩)
      left_inv := fun R ↦ by
        funext j
        have h1 : (⟨j.val, by omega⟩ : Fin (2 * h)).val < h := j.isLt
        have h2 : ¬ (⟨h + j.val, by omega⟩ : Fin (2 * h)).val < h := by dsimp; omega
        simp only [h1, h2, ↓reduceDIte]
        have hsub : (⟨h + j.val - h, by omega⟩ : Fin h) = j := by ext; dsimp; omega
        rw [hsub]
        exact fin4EquivPair.symm_apply_apply (R j)
      right_inv := fun R ↦ by
        funext k
        by_cases hk : k.val < h
        · simp only [hk, ↓reduceDIte, Equiv.apply_symm_apply]
        · simp only [hk, ↓reduceDIte, Equiv.apply_symm_apply]
          congr 1
          ext; dsimp; omega }
  have heval : (mergePairs β).eval = β.eval ∘ splitInput := by
    funext R
    rw [Function.comp_apply, BlockArray.eval_eq_sum, BlockArray.eval_eq_sum]
    have hsplit :
        ∑ k : Fin (2 * h), β.entry k (splitInput R k) =
          (∑ j : Fin h, β.entry ⟨j.val, by omega⟩ (splitInput R ⟨j.val, by omega⟩)) +
          (∑ j : Fin h, β.entry ⟨h + j.val, by omega⟩ (splitInput R ⟨h + j.val, by omega⟩)) := by
      let eAdd : Fin h ⊕ Fin h ≃ Fin (2 * h) :=
        { toFun := Sum.elim (fun j ↦ ⟨j.val, by omega⟩) (fun j ↦ ⟨h + j.val, by omega⟩)
          invFun := fun k ↦ if hk : k.val < h then Sum.inl ⟨k.val, hk⟩
            else Sum.inr ⟨k.val - h, by omega⟩
          left_inv := fun x ↦ by
            cases x with
            | inl j => simp [j.isLt]
            | inr j =>
              have hnot : ¬ (h + j.val < h) := by omega
              simp [hnot]
          right_inv := fun k ↦ by
            by_cases hk : k.val < h
            · simp [hk]
            · simp only [hk, ↓reduceDIte, Sum.elim_inr]
              ext; dsimp; omega }
      rw [← Equiv.sum_comp eAdd, Fintype.sum_sum_type]
      rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (⟨j.val, by omega⟩ : Fin (2 * h)).val < h := j.isLt
    have h2 : ¬ (⟨h + j.val, by omega⟩ : Fin (2 * h)).val < h := by dsimp; omega
    have hsub : (⟨h + j.val - h, by omega⟩ : Fin h) = j := by ext; dsimp; omega
    simp only [mergePairs_entry, splitInput, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
    rw [hsub]
  rw [heval]
  exact hβ.comp splitInput.bijective

/-- Transformation `ρ₄` (intra-block record permutations) preserves bijectivity
(`paper.md:63,84`). -/
theorem permuteRecords_isLogSignature {F : Type*} [AddCommMonoid F] {s : ℕ} {r : Fin s → ℕ}
    (π : (j : Fin s) → Equiv.Perm (Fin (r j)))
    {β : BlockArray F s r} (hβ : β.IsLogSignature) :
    (permuteRecords π β).IsLogSignature := by
  rw [BlockArray.isLogSignature_iff] at hβ ⊢
  let eRec : ArrayInput s r ≃ ArrayInput s r := Equiv.piCongrRight π
  have heval : (permuteRecords π β).eval = β.eval ∘ eRec := by
    funext R
    simp [BlockArray.eval_eq_sum, permuteRecords_entry, eRec]
  rw [heval]
  exact hβ.comp eRec.bijective

/-- Evaluation under `ρ₅` scales outputs by `γ`. -/
theorem eval_scaleField {F : Type*} [CommRing F] (γ : Fˣ) {s : ℕ} {r : Fin s → ℕ}
    (β : BlockArray F s r) (R : ArrayInput s r) :
    (scaleField γ β).eval R = (γ : F) * β.eval R := by
  simp [BlockArray.eval_eq_sum, scaleField_entry, Finset.mul_sum]

/-- Transformation `ρ₅` (nonzero field scalar multiplication) preserves bijectivity
(`paper.md:65,86`). -/
theorem scaleField_isLogSignature {F : Type*} [CommRing F] (γ : Fˣ) {s : ℕ} {r : Fin s → ℕ}
    {β : BlockArray F s r} (hβ : β.IsLogSignature) :
    (scaleField γ β).IsLogSignature := by
  rw [BlockArray.isLogSignature_iff] at hβ ⊢
  let eMul : F ≃ F :=
    { toFun := fun x ↦ (γ : F) * x
      invFun := fun x ↦ (↑γ⁻¹ : F) * x
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
  have heval : (scaleField γ β).eval = eMul ∘ β.eval := by
    funext R; exact eval_scaleField γ β R
  rw [heval]
  exact eMul.bijective.comp hβ

/-- Evaluation under `ρ₆` applies `σ` to the output. -/
theorem eval_applyLinearEquiv {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    (σ : F ≃ₗ[ZMod 2] F) {s : ℕ} {r : Fin s → ℕ}
    (β : BlockArray F s r) (R : ArrayInput s r) :
    (applyLinearEquiv σ β).eval R = σ (β.eval R) := by
  simp [BlockArray.eval_eq_sum, applyLinearEquiv_entry, map_sum]

/-- Transformation `ρ₆` (invertible binary linear map) preserves bijectivity
(`paper.md:67,88–89`). -/
theorem applyLinearEquiv_isLogSignature {F : Type*} [AddCommGroup F] [Module (ZMod 2) F]
    (σ : F ≃ₗ[ZMod 2] F) {s : ℕ} {r : Fin s → ℕ}
    {β : BlockArray F s r} (hβ : β.IsLogSignature) :
    (applyLinearEquiv σ β).IsLogSignature := by
  rw [BlockArray.isLogSignature_iff] at hβ ⊢
  have heval : (applyLinearEquiv σ β).eval = σ ∘ β.eval := by
    funext R; exact eval_applyLinearEquiv σ β R
  rw [heval]
  exact σ.bijective.comp hβ

/-- Evaluation under `ρ₇` adds the constant total block shift `∑ j, t j`. -/
theorem eval_shiftBlocks {F : Type*} [AddCommMonoid F] {s : ℕ} {r : Fin s → ℕ}
    (t : Fin s → F) (β : BlockArray F s r) (R : ArrayInput s r) :
    (shiftBlocks t β).eval R = β.eval R + ∑ j : Fin s, t j := by
  simp [BlockArray.eval_eq_sum, shiftBlocks_entry, Finset.sum_add_distrib]

/-- Transformation `ρ₇` (block-wise additive shift) preserves bijectivity (`paper.md:91–92`). -/
theorem shiftBlocks_isLogSignature {F : Type*} [AddCommGroup F] {s : ℕ} {r : Fin s → ℕ}
    (t : Fin s → F) {β : BlockArray F s r} (hβ : β.IsLogSignature) :
    (shiftBlocks t β).IsLogSignature := by
  rw [BlockArray.isLogSignature_iff] at hβ ⊢
  have heval : (shiftBlocks t β).eval = Equiv.addRight (∑ j : Fin s, t j) ∘ β.eval := by
    funext R; exact eval_shiftBlocks t β R
  rw [heval]
  exact (Equiv.addRight _).bijective.comp hβ

/-- The full Step-1 type `(2, …, 2)` pipeline always produces a bijective logarithmic signature
(`paper.md:55–68`). -/
theorem step1Type2_isLogSignature {F : Type*} [Field F] [Module (ZMod 2) F] {m : ℕ}
    (e : Module.Basis (Fin m) (ZMod 2) F)
    (noise : TriangularNoise m) (πB : Equiv.Perm (Fin m))
    (πR : Fin m → Equiv.Perm (Fin 2)) (γ : Fˣ) (σ : F ≃ₗ[ZMod 2] F)
    (t : Fin m → F) :
    (step1Type2 e noise πB πR γ σ t).IsLogSignature := by
  rw [step1Type2_eq]
  exact shiftBlocks_isLogSignature t <|
    applyLinearEquiv_isLogSignature σ <|
    scaleField_isLogSignature γ <|
    permuteRecords_isLogSignature πR <|
    permuteBlocks_isLogSignature πB <|
    applyNoise_isLogSignature e noise

/-- The full Step-1 merged type `(4, …, 4)` pipeline always produces a bijective logarithmic
signature (`paper.md:73–98`). -/
theorem step1Type4_isLogSignature {F : Type*} [Field F] [Module (ZMod 2) F] {h : ℕ}
    (e : Module.Basis (Fin (2 * h)) (ZMod 2) F)
    (noise : TriangularNoise (2 * h)) (π₁ π₂ : Equiv.Perm (Fin h))
    (πR : Fin h → Equiv.Perm (Fin 4)) (γ : Fˣ) (σ : F ≃ₗ[ZMod 2] F)
    (t : Fin h → F) :
    (step1Type4 e noise π₁ π₂ πR γ σ t).IsLogSignature := by
  rw [step1Type4_eq]
  exact shiftBlocks_isLogSignature t <|
    applyLinearEquiv_isLogSignature σ <|
    scaleField_isLogSignature γ <|
    permuteRecords_isLogSignature πR <|
    mergePairs_isLogSignature <|
    permuteBlocks_isLogSignature (splitHalfPerm π₁ π₂) <|
    applyNoise_isLogSignature e noise

/-! ### Exact Step-1 Parameter-Space Cardinalities (`paper.md:75–92`) -/

/-- Number of strictly lower-triangular noise positions is `m * (m - 1) / 2` (`N₁`,
`paper.md:75`). -/
theorem card_triangularNoise_bits (m : ℕ) :
    Fintype.card { p : Fin m × Fin m // p.2 < p.1 } = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hsplit :
        Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 } =
          Fintype.card { p : Fin n × Fin n // p.2 < p.1 } + n := by
      let e : { p : Fin (n + 1) × Fin (n + 1) // p.2 < p.1 } ≃
          { p : Fin n × Fin n // p.2 < p.1 } ⊕ Fin n :=
        { toFun := fun ⟨⟨j, k⟩, hlt⟩ ↦
            if hj : j.val < n then
              Sum.inl ⟨(⟨j.val, hj⟩, ⟨k.val, lt_trans hlt hj⟩), hlt⟩
            else
              Sum.inr ⟨k.val, by
                have hklt : k.val < j.val := hlt
                have hjlt : j.val < n + 1 := j.isLt
                omega⟩
          invFun := Sum.elim
            (fun ⟨⟨j, k⟩, hlt⟩ ↦ ⟨(j.castSucc, k.castSucc), hlt⟩)
            (fun k ↦ ⟨(Fin.last n, k.castSucc), k.isLt⟩)
          left_inv := fun ⟨⟨j, k⟩, hlt⟩ ↦ by
            by_cases hj : j.val < n
            · simp [hj]
            · simp only [hj, ↓reduceDIte, Sum.elim_inr]
              ext <;> dsimp
              have hjlt : j.val < n + 1 := j.isLt
              omega
          right_inv := fun x ↦ by
            cases x with
            | inl p =>
              rcases p with ⟨⟨j, k⟩, hlt⟩
              simp [j.isLt]
            | inr k => simp }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    rw [hsplit, ih]
    have hmul : 2 * (n * (n - 1) / 2 + n) = 2 * ((n + 1) * n / 2) := by
      have h1 : 2 ∣ n * (n - 1) := by
        cases n with
        | zero => simp
        | succ k =>
          simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have h2 : 2 ∣ (n + 1) * n := by
        simpa [Nat.mul_comm] using (Nat.even_mul_succ_self n).two_dvd
      rw [Nat.mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    omega

/-- Cardinality of the triangular noise space `TriangularNoise m` is `2 ^ (m * (m - 1) / 2)`
(`paper.md:75`). -/
theorem card_triangularNoise (m : ℕ) :
    Fintype.card (TriangularNoise m) = 2 ^ (m * (m - 1) / 2) := by
  let e : TriangularNoise m ≃ ({ p : Fin m × Fin m // p.2 < p.1 } → ZMod 2) :=
    { toFun := fun f ⟨⟨j, k⟩, hlt⟩ ↦ f j k hlt
      invFun := fun g j k hlt ↦ g ⟨⟨j, k⟩, hlt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, card_triangularNoise_bits]

/-- Distinct pairs `(π₁, π₂)` yield distinct split-half permutations. -/
theorem splitHalfPerm_injective {h : ℕ} :
    Function.Injective (fun p : Equiv.Perm (Fin h) × Equiv.Perm (Fin h) ↦
      splitHalfPerm p.1 p.2) := by
  intro ⟨π₁, π₂⟩ ⟨π₁', π₂'⟩ heq
  ext j
  · have hval := congrArg (fun σ ↦ (σ ⟨j.val, by omega⟩).val) heq
    have hlt : (⟨j.val, by omega⟩ : Fin (2 * h)).val < h := j.isLt
    simpa [splitHalfPerm_apply_lt, hlt] using hval
  · have hval := congrArg (fun σ ↦ (σ ⟨h + j.val, by omega⟩).val) heq
    have hge : ¬ (⟨h + j.val, by omega⟩ : Fin (2 * h)).val < h := by dsimp; omega
    have hsub : (⟨h + j.val - h, by omega⟩ : Fin h) = j := by ext; dsimp; omega
    rw [splitHalfPerm_apply_ge π₁ π₂ ⟨h + j.val, by omega⟩ hge,
      splitHalfPerm_apply_ge π₁' π₂' ⟨h + j.val, by omega⟩ hge, hsub] at hval
    exact Nat.add_left_cancel hval

/-- Cardinality of split-half block permutations is `(h!)²` (`N₂ = ((m/2)!)²`, `paper.md:80`). -/
theorem card_splitHalfPerm (h : ℕ) :
    Fintype.card (Equiv.Perm (Fin h) × Equiv.Perm (Fin h)) = (Nat.factorial h) ^ 2 := by
  simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]

/-- Cardinality of independent intra-block record permutations for type `(4, …, 4)` is `(4!) ^ h`
(`N₃ = (4!) ^ (m/2)`, `paper.md:84`). -/
theorem card_recordPerm_type4 (h : ℕ) :
    Fintype.card (Fin h → Equiv.Perm (Fin 4)) = (Nat.factorial 4) ^ h := by
  simp [Fintype.card_perm, Fintype.card_fin]

/-- Cardinality of nonzero field multipliers `γ ∈ 𝔽_{2^m}ˣ` is `2 ^ m - 1` (`paper.md:86`). -/
theorem card_galoisField_units {m : ℕ} (hm : m ≠ 0) :
    Nat.card (GaloisField 2 m)ˣ = 2 ^ m - 1 := by
  rw [Nat.card_units, GaloisField.card 2 m hm]

/-- Exact cardinality of `GL_m(𝔽₂)` matches `N₅ = ∏_{i=0}^{m-1} (2^m - 2^i)` (`paper.md:89`). -/
theorem card_GL_zmod2 (m : ℕ) :
    Nat.card (GL (Fin m) (ZMod 2)) = ∏ i : Fin m, (2 ^ m - 2 ^ i.val) := by
  simpa [ZMod.card] using (Matrix.card_GL_field (𝔽 := ZMod 2) m)

private theorem prod_one_sub_half_pow_lower (n : ℕ) :
    (1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (n + 1) ≤
      ∏ k ∈ Finset.range n, (1 - (1 / 2 : ℚ) ^ (k + 2)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hnonneg : (0 : ℚ) ≤ 1 - (1 / 2 : ℚ) ^ (k + 2) := by
      have hle : (1 / 2 : ℚ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hmul :
        ((1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (k + 1)) * (1 - (1 / 2 : ℚ) ^ (k + 2)) ≤
          (∏ j ∈ Finset.range k, (1 - (1 / 2 : ℚ) ^ (j + 2))) *
            (1 - (1 / 2 : ℚ) ^ (k + 2)) :=
      mul_le_mul_of_nonneg_right ih hnonneg
    have hstep :
        (1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (k + 2) ≤
          ((1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (k + 1)) * (1 - (1 / 2 : ℚ) ^ (k + 2)) := by
      have hpow : (1 / 2 : ℚ) ^ (k + 1) = 2 * (1 / 2 : ℚ) ^ (k + 2) := by ring
      have hsq : (1 / 2 : ℚ) ^ (k + 2) ≤ (1 / 2 : ℚ) ^ 2 := by
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hnonneg' : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (k + 2) := by positivity
      have hrem : (1 / 2 : ℚ) ^ (k + 2) * (1 - 4 * (1 / 2 : ℚ) ^ (k + 2)) ≥ 0 := by
        have : 1 - 4 * (1 / 2 : ℚ) ^ (k + 2) ≥ 0 := by linarith
        exact mul_nonneg hnonneg' this
      linarith [show ((1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (k + 1)) * (1 - (1 / 2 : ℚ) ^ (k + 2)) -
          ((1 / 2 : ℚ) + (1 / 2 : ℚ) ^ (k + 2)) =
          (1 / 2 : ℚ) * ((1 / 2 : ℚ) ^ (k + 2) * (1 - 4 * (1 / 2 : ℚ) ^ (k + 2))) by
            rw [hpow]; ring]
    exact le_trans hstep hmul

private theorem prod_one_sub_half_pow_le_one (r : ℕ) :
    ∏ k ∈ Finset.range r, (1 - (1 / 2 : ℚ) ^ (k + 1 + 2)) ≤ 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (n + 1 + 2) := by positivity
    have hle : (1 - (1 / 2 : ℚ) ^ (n + 1 + 2)) ≤ 1 := by linarith
    have hnn : (0 : ℚ) ≤ ∏ k ∈ Finset.range n, (1 - (1 / 2 : ℚ) ^ (k + 1 + 2)) := by
      refine Finset.prod_nonneg fun k _ ↦ ?_
      have : (1 / 2 : ℚ) ^ (k + 1 + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    nlinarith

/-- Tight binary-logarithm sandwich `2 ^ (m² - 2) < |GL_m(𝔽₂)| < 2 ^ (m² - 1)` for every `m ≥ 2`,
rigorously establishing `⌊log₂ N₅⌋ = m² - 2` (`paper.md:89`). -/
theorem card_GL_zmod2_bounds {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m ^ 2 - 2) < Nat.card (GL (Fin m) (ZMod 2)) ∧
      Nat.card (GL (Fin m) (ZMod 2)) < 2 ^ (m ^ 2 - 1) := by
  rw [card_GL_zmod2]
  have hm2 : 2 ≤ m ^ 2 := by nlinarith
  have hprod_rat :
      ((∏ i : Fin m, (2 ^ m - 2 ^ i.val) : ℕ) : ℚ) =
        (2 : ℚ) ^ (m ^ 2) * ∏ k ∈ Finset.range m, (1 - (1 / 2 : ℚ) ^ (k + 1)) := by
    rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i ↦ ((2 ^ m - 2 ^ i : ℕ) : ℚ))]
    have hrev :
        ∏ i ∈ Finset.range m, ((2 ^ m - 2 ^ i : ℕ) : ℚ) =
          ∏ k ∈ Finset.range m, ((2 ^ m - 2 ^ (m - 1 - k) : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun i _ ↦ m - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨m - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi; congr 3; omega
    rw [hrev]
    have hpow_m2 : (2 : ℚ) ^ (m ^ 2) = ∏ _k ∈ Finset.range m, (2 : ℚ) ^ m := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, sq]
    rw [hpow_m2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hle : 2 ^ (m - 1 - k) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hexp : m = (m - 1 - k) + (k + 1) := by omega
    have hpow_split : (2 : ℚ) ^ m = (2 : ℚ) ^ (m - 1 - k) * (2 : ℚ) ^ (k + 1) := by
      rw [← pow_add, ← hexp]
    rw [mul_sub, mul_one, one_div, inv_pow, hpow_split]
    have hne : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
    field_simp [hne]
  have hrange_split :
      ∏ k ∈ Finset.range m, (1 - (1 / 2 : ℚ) ^ (k + 1)) =
        (1 / 2 : ℚ) * ∏ k ∈ Finset.range (m - 1), (1 - (1 / 2 : ℚ) ^ (k + 2)) := by
    cases m with
    | zero => omega
    | succ n =>
      rw [Finset.prod_range_succ']
      norm_num
      rw [mul_comm]
  constructor
  · rw [← Nat.cast_lt (α := ℚ), hprod_rat, hrange_split, Nat.cast_pow, Nat.cast_ofNat]
    have hlow := prod_one_sub_half_pow_lower (m - 1)
    have hstrict : (1 / 4 : ℚ) <
        (1 / 2 : ℚ) * ∏ k ∈ Finset.range (m - 1), (1 - (1 / 2 : ℚ) ^ (k + 2)) := by
      have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ (m - 1 + 1) := by positivity
      linarith
    have h2 : (2 : ℚ) ^ (m ^ 2 - 2) = (2 : ℚ) ^ (m ^ 2) * (1 / 4 : ℚ) := by
      have hexp : m ^ 2 = (m ^ 2 - 2) + 2 := by omega
      conv_rhs => rw [hexp, pow_add]
      ring
    rw [h2]
    exact mul_lt_mul_of_pos_left hstrict (by positivity)
  · rw [← Nat.cast_lt (α := ℚ), hprod_rat, hrange_split, Nat.cast_pow, Nat.cast_ofNat]
    have hprod_lt :
        ∏ k ∈ Finset.range (m - 1), (1 - (1 / 2 : ℚ) ^ (k + 2)) < 1 := by
      obtain ⟨r, hr⟩ : ∃ r, m - 1 = r + 1 := ⟨m - 2, by omega⟩
      rw [hr, Finset.prod_range_succ']
      have hle1 := prod_one_sub_half_pow_le_one r
      have hfirst : (1 - (1 / 2 : ℚ) ^ (0 + 2)) = 3 / 4 := by norm_num
      rw [hfirst]
      linarith
    have h2 : (2 : ℚ) ^ (m ^ 2 - 1) = (2 : ℚ) ^ (m ^ 2) * (1 / 2 : ℚ) := by
      have hexp : m ^ 2 = (m ^ 2 - 1) + 1 := by omega
      conv_rhs => rw [hexp, pow_add]
      ring
    rw [h2]
    have hlt' : (1 / 2 : ℚ) * ∏ k ∈ Finset.range (m - 1), (1 - (1 / 2 : ℚ) ^ (k + 2)) < 1 / 2 := by
      linarith
    exact mul_lt_mul_of_pos_left hlt' (by positivity)

/-- Cardinality of block-shift tuples `Fin s → GaloisField 2 m` is `2 ^ (s * m)`
(`n₆ = s · m`, `paper.md:92`). -/
theorem card_blockShifts (s : ℕ) {m : ℕ} (hm : m ≠ 0) :
    Nat.card (Fin s → GaloisField 2 m) = 2 ^ (s * m) := by
  rw [Nat.card_fun, GaloisField.card 2 m hm, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-! ### Refutation 1: Unique Determination of Homomorphic Transformations (`paper.md:119–144`) -/

/-- Solution space of the homomorphic equations `β = σ(γ · β₅) + t` with shifts `t`
(`paper.md:121, 135–140`). -/
abbrev HomomorphicSol {F : Type*} [Field F] [Module (ZMod 2) F] {s : ℕ} {r : Fin s → ℕ}
    (β₅ β : BlockArray F s r) : Type _ :=
  { p : Fˣ × (F ≃ₗ[ZMod 2] F) × (Fin s → F) //
      shiftBlocks p.2.2 (applyLinearEquiv p.2.1 (scaleField p.1 β₅)) = β }

/-- Solution space of the homomorphic equations `β₈ = σ(γ · β₅)` with shifts removed
(`paper.md:132–134`). -/
abbrev HomomorphicSolNoShift {F : Type*} [Field F] [Module (ZMod 2) F] {s : ℕ} {r : Fin s → ℕ}
    (β₅ β₈ : BlockArray F s r) : Type _ :=
  { p : Fˣ × (F ≃ₗ[ZMod 2] F) // applyLinearEquiv p.2 (scaleField p.1 β₅) = β₈ }

/-- **Unique determination of homomorphic transformations (`paper.md:119–144`)**:
given any bijective logarithmic signature `β₅` (with nonempty blocks) and target `β`, any two
solutions `(γ₁, σ₁, t₁)` and `(γ₂, σ₂, t₂)` of `β = σ(γ · β₅) + t` determine the **exact same**
composite linear map `x ↦ σ(γ · x)` and the **exact same** block shifts `t₁ = t₂`. -/
theorem homomorphic_linear_and_shift_unique {F : Type*} [Field F] [Module (ZMod 2) F]
    {s : ℕ} {r : Fin s → ℕ} (hr : ∀ j, 0 < r j)
    {β₅ β : BlockArray F s r} (hβ₅ : β₅.IsLogSignature)
    {γ₁ γ₂ : Fˣ} {σ₁ σ₂ : F ≃ₗ[ZMod 2] F} {t₁ t₂ : Fin s → F}
    (h₁ : shiftBlocks t₁ (applyLinearEquiv σ₁ (scaleField γ₁ β₅)) = β)
    (h₂ : shiftBlocks t₂ (applyLinearEquiv σ₂ (scaleField γ₂ β₅)) = β) :
    (∀ x : F, σ₁ ((γ₁ : F) * x) = σ₂ ((γ₂ : F) * x)) ∧ t₁ = t₂ := by
  let R₀ : ArrayInput s r := fun j ↦ ⟨0, hr j⟩
  have hlin : ∀ x : F, σ₁ ((γ₁ : F) * x) = σ₂ ((γ₂ : F) * x) := by
    intro x
    obtain ⟨R, hR⟩ := ((BlockArray.isLogSignature_iff β₅).mp hβ₅).2 (x + β₅.eval R₀)
    have hev₁ : β.eval R = σ₁ ((γ₁ : F) * β₅.eval R) + ∑ j, t₁ j := by
      rw [← h₁, eval_shiftBlocks, eval_applyLinearEquiv, eval_scaleField]
    have hev₁₀ : β.eval R₀ = σ₁ ((γ₁ : F) * β₅.eval R₀) + ∑ j, t₁ j := by
      rw [← h₁, eval_shiftBlocks, eval_applyLinearEquiv, eval_scaleField]
    have hev₂ : β.eval R = σ₂ ((γ₂ : F) * β₅.eval R) + ∑ j, t₂ j := by
      rw [← h₂, eval_shiftBlocks, eval_applyLinearEquiv, eval_scaleField]
    have hev₂₀ : β.eval R₀ = σ₂ ((γ₂ : F) * β₅.eval R₀) + ∑ j, t₂ j := by
      rw [← h₂, eval_shiftBlocks, eval_applyLinearEquiv, eval_scaleField]
    have hdiff₁ : β.eval R + β.eval R₀ = σ₁ ((γ₁ : F) * (β₅.eval R + β₅.eval R₀)) := by
      rw [hev₁, hev₁₀, mul_add, map_add]
      abel_nf
      simp only [two_zsmul_zmod2, zero_add]
    have hdiff₂ : β.eval R + β.eval R₀ = σ₂ ((γ₂ : F) * (β₅.eval R + β₅.eval R₀)) := by
      rw [hev₂, hev₂₀, mul_add, map_add]
      abel_nf
      simp only [two_zsmul_zmod2, zero_add]
    have hx : β₅.eval R + β₅.eval R₀ = x := by
      rw [hR, add_add_cancel_right_zmod2]
    rw [hx] at hdiff₁ hdiff₂
    exact hdiff₁.symm.trans hdiff₂
  refine ⟨hlin, funext fun j ↦ ?_⟩
  have he₁ := congrArg (fun a ↦ a.entry j ⟨0, hr j⟩) h₁
  have he₂ := congrArg (fun a ↦ a.entry j ⟨0, hr j⟩) h₂
  simp only [shiftBlocks_entry, applyLinearEquiv_entry, scaleField_entry] at he₁ he₂
  rw [hlin] at he₁
  exact add_left_cancel (he₁.trans he₂.symm)

/-- Exact equivalence between `HomomorphicSol β₅ β` and `Fˣ` whenever a solution exists:
the sole remaining freedom is the redundant gauge choice of `γ ∈ Fˣ` (uniquely determining `σ`
and `t`). -/
noncomputable def homomorphicSolEquivUnits {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {s : ℕ} {r : Fin s → ℕ} (hr : ∀ j, 0 < r j)
    {β₅ β : BlockArray F s r} (hβ₅ : β₅.IsLogSignature)
    (sol₀ : HomomorphicSol β₅ β) : HomomorphicSol β₅ β ≃ Fˣ where
  toFun sol := sol.1.1
  invFun γ :=
    let mulRatio : F ≃ₗ[ZMod 2] F :=
      { toFun := fun x ↦ ((sol₀.1.1 * γ⁻¹ : Fˣ) : F) * x
        invFun := fun x ↦ ((γ * sol₀.1.1⁻¹ : Fˣ) : F) * x
        map_add' := fun x y ↦ mul_add _ x y
        map_smul' := fun c x ↦ by
          simp only [Algebra.smul_def, RingHom.id_apply]
          ring
        left_inv := fun x ↦ by
          simp only [Units.val_mul, ← mul_assoc]
          have h1 : (γ : F) * (↑sol₀.1.1⁻¹ : F) * (sol₀.1.1 : F) * (↑γ⁻¹ : F) = 1 := by
            calc
              (γ : F) * (↑sol₀.1.1⁻¹ : F) * (sol₀.1.1 : F) * (↑γ⁻¹ : F)
                = (γ : F) * ((↑sol₀.1.1⁻¹ : F) * (sol₀.1.1 : F)) * (↑γ⁻¹ : F) := by ring
              _ = (γ : F) * 1 * (↑γ⁻¹ : F) := by rw [Units.inv_mul]
              _ = (γ : F) * (↑γ⁻¹ : F) := by ring
              _ = 1 := Units.mul_inv γ
          rw [h1, one_mul]
        right_inv := fun x ↦ by
          simp only [Units.val_mul, ← mul_assoc]
          have h1 : (sol₀.1.1 : F) * (↑γ⁻¹ : F) * (γ : F) * (↑sol₀.1.1⁻¹ : F) = 1 := by
            calc
              (sol₀.1.1 : F) * (↑γ⁻¹ : F) * (γ : F) * (↑sol₀.1.1⁻¹ : F)
                = (sol₀.1.1 : F) * ((↑γ⁻¹ : F) * (γ : F)) * (↑sol₀.1.1⁻¹ : F) := by ring
              _ = (sol₀.1.1 : F) * 1 * (↑sol₀.1.1⁻¹ : F) := by rw [Units.inv_mul]
              _ = (sol₀.1.1 : F) * (↑sol₀.1.1⁻¹ : F) := by ring
              _ = 1 := Units.mul_inv sol₀.1.1
          rw [h1, one_mul] }
    ⟨(γ, mulRatio.trans sol₀.1.2.1, sol₀.1.2.2), by
      ext j i
      have h0 := congrArg (fun a ↦ a.entry j i) sol₀.2
      simp only [shiftBlocks_entry, applyLinearEquiv_entry, scaleField_entry] at h0 ⊢
      have hmul :
          (mulRatio.trans sol₀.1.2.1) ((γ : F) * β₅.entry j i) =
            sol₀.1.2.1 ((sol₀.1.1 : F) * β₅.entry j i) := by
        simp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Units.val_mul, mulRatio]
        congr 1
        calc
          (sol₀.1.1 : F) * (↑γ⁻¹ : F) * ((γ : F) * β₅.entry j i)
            = (sol₀.1.1 : F) * ((↑γ⁻¹ : F) * (γ : F)) * β₅.entry j i := by ring
          _ = (sol₀.1.1 : F) * 1 * β₅.entry j i := by rw [Units.inv_mul]
          _ = (sol₀.1.1 : F) * β₅.entry j i := by ring
      rw [hmul, h0]⟩
  left_inv sol := by
    have huniq := homomorphic_linear_and_shift_unique hr hβ₅ sol.2 sol₀.2
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ huniq.2.symm)
    ext x
    have hx := huniq.1 ((↑sol.1.1⁻¹ : F) * x)
    have hcancel : (sol.1.1 : F) * ((↑sol.1.1⁻¹ : F) * x) = x := by
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [hcancel] at hx
    rw [hx]
    simp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Units.val_mul]
    congr 1
    ring
  right_inv _ := rfl

/-- Exact cardinality of `HomomorphicSol β₅ β` over `𝔽_{2^m}` is `2 ^ m - 1` (`paper.md:140`). -/
theorem card_homomorphicSol_eq {m : ℕ} (hm : m ≠ 0) {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ j, 0 < r j) {β₅ β : BlockArray (GaloisField 2 m) s r} (hβ₅ : β₅.IsLogSignature)
    (sol₀ : HomomorphicSol β₅ β) :
    Nat.card (HomomorphicSol β₅ β) = 2 ^ m - 1 := by
  rw [Nat.card_congr (homomorphicSolEquivUnits hr hβ₅ sol₀), card_galoisField_units hm]

/-- Exact cardinality of `HomomorphicSolNoShift β₅ β₈` over `𝔽_{2^m}` is `2 ^ m - 1`
(`paper.md:133`). -/
theorem card_homomorphicSolNoShift_eq {m : ℕ} (hm : m ≠ 0) {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ j, 0 < r j) {β₅ β₈ : BlockArray (GaloisField 2 m) s r} (hβ₅ : β₅.IsLogSignature)
    (sol₀ : HomomorphicSolNoShift β₅ β₈) :
    Nat.card (HomomorphicSolNoShift β₅ β₈) = 2 ^ m - 1 := by
  let hsol₀ : HomomorphicSol β₅ β₈ :=
    ⟨(sol₀.1.1, sol₀.1.2, 0), by
      ext j i
      simpa [shiftBlocks_entry] using congrArg (fun a ↦ a.entry j i) sol₀.2⟩
  let e : HomomorphicSolNoShift β₅ β₈ ≃ HomomorphicSol β₅ β₈ :=
    { toFun := fun sol ↦ ⟨(sol.1.1, sol.1.2, 0), by
        ext j i
        simpa [shiftBlocks_entry] using congrArg (fun a ↦ a.entry j i) sol.2⟩
      invFun := fun sol ↦ ⟨(sol.1.1, sol.1.2.1), by
        have ht0 : sol.1.2.2 = 0 :=
          (homomorphic_linear_and_shift_unique hr hβ₅ sol.2 hsol₀.2).2
        ext j i
        have he := congrArg (fun a ↦ a.entry j i) sol.2
        simpa [shiftBlocks_entry, ht0] using he⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun sol ↦ by
        have ht0 : sol.1.2.2 = 0 :=
          (homomorphic_linear_and_shift_unique hr hβ₅ sol.2 hsol₀.2).2
        apply Subtype.ext
        exact Prod.ext rfl (Prod.ext rfl ht0.symm) }
  rw [Nat.card_congr e, card_homomorphicSol_eq hm hr hβ₅ hsol₀]

/-- **Refutation of §3.2 Step 1 homomorphic-equation complexity (`paper.md:133, 140`)**:
for every `m ≥ 4` (including all paper parameters `m ∈ {8, 16, 32, 64}`), the exact number of
solutions `(γ, σ, t)` is `2 ^ m - 1`, which is strictly smaller than the paper's claimed
`2 ^ (m² - 2 m - 2)` and `2 ^ (3 m² / 2 - 2)`. -/
theorem card_homomorphicSol_lt_claimed {m : ℕ} (hm : 4 ≤ m) {s : ℕ} {r : Fin s → ℕ}
    (hr : ∀ j, 0 < r j) {β₅ β : BlockArray (GaloisField 2 m) s r} (hβ₅ : β₅.IsLogSignature)
    (sol₀ : HomomorphicSol β₅ β) :
    Nat.card (HomomorphicSol β₅ β) < 2 ^ (m ^ 2 - 2 * m - 2) ∧
      Nat.card (HomomorphicSol β₅ β) < 2 ^ (3 * m ^ 2 / 2 - 2) := by
  have hm0 : m ≠ 0 := by omega
  rw [card_homomorphicSol_eq hm0 hr hβ₅ sol₀]
  have h1 : m ≤ m ^ 2 - 2 * m - 2 := by
    have hsq : 3 * m + 2 ≤ m ^ 2 := by nlinarith
    omega
  have h2 : m ≤ 3 * m ^ 2 / 2 - 2 := by
    have : 2 * m + 4 ≤ 3 * m ^ 2 := by nlinarith
    omega
  constructor
  · calc
      2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one
      _ ≤ 2 ^ (m ^ 2 - 2 * m - 2) := Nat.pow_le_pow_right (by omega) h1
  · calc
      2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.two_pow_pos m) Nat.zero_lt_one
      _ ≤ 2 ^ (3 * m ^ 2 / 2 - 2) := Nat.pow_le_pow_right (by omega) h2

/-! ### Refutation 2: Exact Affine `𝔽₂`-Linearity Collapse of Step 1 (`paper.md:10, 73–98, 156`) -/

section AffineType2

variable {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {m : ℕ}

/-- Constant offset `∑ j, β(0, j)` of a type `(2, …, 2)` block array. -/
def type2Offset (β : BlockArray F m (fun _ ↦ 2)) : F :=
  ∑ j : Fin m, β.entry j 0

/-- Linear part `v ↦ ∑ j, v j • (β(1, j) + β(0, j))` of a type `(2, …, 2)` block array. -/
def type2LinMap (β : BlockArray F m (fun _ ↦ 2)) : (Fin m → ZMod 2) →ₗ[ZMod 2] F where
  toFun v := ∑ j : Fin m, v j • (β.entry j 1 + β.entry j 0)
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    Finset.smul_sum, mul_smul]

/-- **Universal affine `𝔽₂`-linearity of type `(2, …, 2)` block arrays**:
every type `(2, …, 2)` array evaluates as an exact affine `𝔽₂`-linear map. -/
theorem eval_type2_eq_affine (β : BlockArray F m (fun _ ↦ 2)) (R : ArrayInput m (fun _ ↦ 2)) :
    β.eval R = type2Offset β + type2LinMap β (inputToBits2 m R) := by
  rw [BlockArray.eval_eq_sum, type2Offset]
  change ∑ j : Fin m, β.entry j (R j) =
    (∑ j : Fin m, β.entry j 0) +
      ∑ j : Fin m, inputToBits2 m R j • (β.entry j 1 + β.entry j 0)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inputToBits2_apply]
  generalize R j = rj
  fin_cases rj
  · simp
  · change β.entry j 1 = β.entry j 0 + (if 1 = 0 then (0 : ZMod 2) else 1) •
      (β.entry j 1 + β.entry j 0)
    simp only [Nat.one_ne_zero, ↓reduceIte, one_smul]
    rw [add_comm (β.entry j 1), add_add_cancel_left_zmod2]

/-- If a type `(2, …, 2)` array is a bijective logarithmic signature, its linear part
`type2LinMap β` is a bijective `𝔽₂`-linear equivalence. -/
theorem type2LinMap_bijective_of_isLogSignature {β : BlockArray F m (fun _ ↦ 2)}
    (hβ : β.IsLogSignature) : Function.Bijective (type2LinMap β) := by
  rw [BlockArray.isLogSignature_iff] at hβ
  have hcomp :
      type2LinMap β =
        (Equiv.addLeft (type2Offset β)).symm ∘ β.eval ∘ (inputToBits2 m).symm := by
    funext v
    simp only [Function.comp_apply, Equiv.addLeft_symm_apply]
    rw [eval_type2_eq_affine, Equiv.apply_symm_apply, neg_eq_self_zmod2, add_add_cancel_left_zmod2]
  rw [hcomp]
  exact (Equiv.addLeft _).symm.bijective.comp (hβ.comp (inputToBits2 m).symm.bijective)

/-- Explicit `𝔽₂`-linear equivalence associated with any bijective type `(2, …, 2)` array. -/
noncomputable def type2LinEquiv (β : BlockArray F m (fun _ ↦ 2)) (hβ : β.IsLogSignature) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] F :=
  LinearEquiv.ofBijective (type2LinMap β) (type2LinMap_bijective_of_isLogSignature hβ)

/-- Exact affine inversion formula for any bijective type `(2, …, 2)` array:
`β⁻¹(y) = inputToBits2⁻¹ ((type2LinEquiv β)⁻¹ (y + type2Offset β))`. -/
theorem factor_type2_eq_affine_inv (β : BlockArray F m (fun _ ↦ 2)) (hβ : β.IsLogSignature)
    (y : F) :
    β.factor hβ y = (inputToBits2 m).symm ((type2LinEquiv β hβ).symm (y + type2Offset β)) := by
  apply ((BlockArray.isLogSignature_iff β).mp hβ).1
  rw [BlockArray.eval_factor, eval_type2_eq_affine, Equiv.apply_symm_apply]
  change y = type2Offset β + type2LinEquiv β hβ ((type2LinEquiv β hβ).symm (y + type2Offset β))
  rw [LinearEquiv.apply_symm_apply, add_comm y (type2Offset β), add_add_cancel_left_zmod2]

end AffineType2

section AffineType4

variable {F : Type*} [AddCommGroup F] [Module (ZMod 2) F] {h : ℕ}

/-- A type `(4, …, 4)` block array has the *zero block-sum* (affine 2-plane) property when the
four entries of every block sum to `0` in `F`. -/
def BlockSumZero (β : BlockArray F h (fun _ ↦ 4)) : Prop :=
  ∀ j : Fin h, β.entry j 0 + β.entry j 1 + β.entry j 2 + β.entry j 3 = 0

/-- Canonical bijection between type `(4, …, 4)` inputs and `2 * h` binary coordinates
`Fin h × Fin 2 → ZMod 2` via `fin4EquivPair`. -/
def inputToBits4 (h : ℕ) : ArrayInput h (fun _ ↦ 4) ≃ (Fin h × Fin 2 → ZMod 2) where
  toFun R p :=
    if p.2.val = 0 then fin2EquivZMod2 (fin4EquivPair (R p.1)).1
    else fin2EquivZMod2 (fin4EquivPair (R p.1)).2
  invFun v j :=
    fin4EquivPair.symm (fin2EquivZMod2.symm (v (j, 0)), fin2EquivZMod2.symm (v (j, 1)))
  left_inv R := by
    funext j
    simp
  right_inv v := by
    funext ⟨j, k⟩
    fin_cases k <;> simp

/-- Constant offset `∑ j, β(0, j)` of a type `(4, …, 4)` block array. -/
def type4Offset (β : BlockArray F h (fun _ ↦ 4)) : F :=
  ∑ j : Fin h, β.entry j 0

/-- Linear part of a type `(4, …, 4)` block array with zero block sums. -/
def type4LinMap (β : BlockArray F h (fun _ ↦ 4)) : (Fin h × Fin 2 → ZMod 2) →ₗ[ZMod 2] F where
  toFun v := ∑ j : Fin h,
    (v (j, 0) • (β.entry j 1 + β.entry j 0) + v (j, 1) • (β.entry j 2 + β.entry j 0))
  map_add' v w := by
    simp only [Pi.add_apply, add_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by abel
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_add, mul_smul]

/-- **Exact affine `𝔽₂`-linearity of zero-block-sum type `(4, …, 4)` arrays**:
whenever every block satisfies `q₀ + q₁ + q₂ + q₃ = 0`, evaluation is an exact affine
`𝔽₂`-linear map in the standard 2-bit decomposition of `R`. -/
theorem eval_type4_eq_affine {β : BlockArray F h (fun _ ↦ 4)} (hzero : BlockSumZero β)
    (R : ArrayInput h (fun _ ↦ 4)) :
    β.eval R = type4Offset β + type4LinMap β (inputToBits4 h R) := by
  rw [BlockArray.eval_eq_sum, type4Offset]
  change ∑ j : Fin h, β.entry j (R j) =
    (∑ j : Fin h, β.entry j 0) +
      ∑ j : Fin h,
        ((inputToBits4 h R (j, 0)) • (β.entry j 1 + β.entry j 0) +
          (inputToBits4 h R (j, 1)) • (β.entry j 2 + β.entry j 0))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := hzero j
  have h3 : β.entry j 3 = β.entry j 0 + β.entry j 1 + β.entry j 2 := by
    have := (add_eq_iff_eq_add_zmod2 (β.entry j 0 + β.entry j 1 + β.entry j 2)
      (β.entry j 3) 0).mp hj
    simpa using this.symm
  have hbits :
      inputToBits4 h R (j, 0) = fin2EquivZMod2 (fin4EquivPair (R j)).1 ∧
        inputToBits4 h R (j, 1) = fin2EquivZMod2 (fin4EquivPair (R j)).2 := by
    constructor <;> simp [inputToBits4]
  rw [hbits.1, hbits.2]
  have hf0 : fin4EquivPair 0 = (0, 0) := by rw [fin4EquivPair_apply]; rfl
  have hf1 : fin4EquivPair 1 = (1, 0) := by rw [fin4EquivPair_apply]; rfl
  have hf2 : fin4EquivPair 2 = (0, 1) := by rw [fin4EquivPair_apply]; rfl
  have hf3 : fin4EquivPair 3 = (1, 1) := by rw [fin4EquivPair_apply]; rfl
  have hcase : ∀ rj : Fin 4,
      β.entry j rj = β.entry j 0 +
        (fin2EquivZMod2 (fin4EquivPair rj).1 • (β.entry j 1 + β.entry j 0) +
          fin2EquivZMod2 (fin4EquivPair rj).2 • (β.entry j 2 + β.entry j 0)) := by
    intro rj
    match rj with
    | ⟨0, _⟩ =>
      change β.entry j 0 = β.entry j 0 +
        (fin2EquivZMod2 (fin4EquivPair 0).1 • _ + fin2EquivZMod2 (fin4EquivPair 0).2 • _)
      rw [hf0]; simp [fin2EquivZMod2]
    | ⟨1, _⟩ =>
      change β.entry j 1 = β.entry j 0 +
        (fin2EquivZMod2 (fin4EquivPair 1).1 • _ + fin2EquivZMod2 (fin4EquivPair 1).2 • _)
      rw [hf1]
      simp only [fin2EquivZMod2, Equiv.coe_fn_mk, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        one_smul, Fin.val_zero, zero_smul, add_zero]
      rw [add_comm (β.entry j 1), add_add_cancel_left_zmod2]
    | ⟨2, _⟩ =>
      change β.entry j 2 = β.entry j 0 +
        (fin2EquivZMod2 (fin4EquivPair 2).1 • _ + fin2EquivZMod2 (fin4EquivPair 2).2 • _)
      rw [hf2]
      simp only [fin2EquivZMod2, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceIte, zero_smul,
        Fin.val_one, Nat.one_ne_zero, one_smul, zero_add]
      rw [add_comm (β.entry j 2), add_add_cancel_left_zmod2]
    | ⟨3, _⟩ =>
      change β.entry j 3 = β.entry j 0 +
        (fin2EquivZMod2 (fin4EquivPair 3).1 • _ + fin2EquivZMod2 (fin4EquivPair 3).2 • _)
      rw [hf3]
      simp only [fin2EquivZMod2, Equiv.coe_fn_mk, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
        one_smul]
      rw [h3]
      calc
        β.entry j 0 + β.entry j 1 + β.entry j 2
          = β.entry j 0 + β.entry j 1 + β.entry j 2 + (β.entry j 0 + β.entry j 0) := by
              rw [add_self_zmod2, add_zero]
        _ = β.entry j 0 + (β.entry j 1 + β.entry j 0 + (β.entry j 2 + β.entry j 0)) := by abel
  exact hcase (R j)

/-- Every merged array `mergePairs β` automatically has zero block sums. -/
theorem mergePairs_blockSumZero (β : BlockArray F (2 * h) (fun _ ↦ 2)) :
    BlockSumZero (mergePairs β) := by
  intro j
  have hf0 : fin4EquivPair 0 = (0, 0) := by rw [fin4EquivPair_apply]; rfl
  have hf1 : fin4EquivPair 1 = (1, 0) := by rw [fin4EquivPair_apply]; rfl
  have hf2 : fin4EquivPair 2 = (0, 1) := by rw [fin4EquivPair_apply]; rfl
  have hf3 : fin4EquivPair 3 = (1, 1) := by rw [fin4EquivPair_apply]; rfl
  simp only [mergePairs_entry, hf0, hf1, hf2, hf3]
  abel_nf
  simp only [two_zsmul_zmod2, zero_add]

omit [Module (ZMod 2) F] in
/-- Intra-block record permutations (`ρ₄`, all `(4!) ^ h` choices) preserve `BlockSumZero`. -/
theorem permuteRecords_blockSumZero (π : Fin h → Equiv.Perm (Fin 4))
    {β : BlockArray F h (fun _ ↦ 4)} (hzero : BlockSumZero β) :
    BlockSumZero (permuteRecords π β) := by
  intro j
  have hsum : ∀ a : BlockArray F h (fun _ ↦ 4),
      a.entry j 0 + a.entry j 1 + a.entry j 2 + a.entry j 3 = ∑ i : Fin 4, a.entry j i := by
    intro a; simp [Fin.sum_univ_four, add_assoc]
  rw [hsum, show (∑ i : Fin 4, (permuteRecords π β).entry j i) =
      ∑ i : Fin 4, β.entry j (π j i) from
        Finset.sum_congr rfl fun i _ ↦ permuteRecords_entry π β j i,
    Equiv.sum_comp (π j), ← hsum]
  exact hzero j

/-- Field multiplication (`ρ₅`) preserves `BlockSumZero`. -/
theorem scaleField_blockSumZero {K : Type*} [Field K] {h : ℕ}
    (γ : Kˣ) {β : BlockArray K h (fun _ ↦ 4)} (hzero : BlockSumZero β) :
    BlockSumZero (scaleField γ β) := by
  intro j
  simp only [scaleField_entry, ← mul_add, hzero j, mul_zero]

/-- Invertible `𝔽₂`-linear maps (`ρ₆`) preserve `BlockSumZero`. -/
theorem applyLinearEquiv_blockSumZero (σ : F ≃ₗ[ZMod 2] F)
    {β : BlockArray F h (fun _ ↦ 4)} (hzero : BlockSumZero β) :
    BlockSumZero (applyLinearEquiv σ β) := by
  intro j
  simp only [applyLinearEquiv_entry, ← map_add, hzero j, map_zero]

/-- Block-wise additive shifts (`ρ₇`) preserve `BlockSumZero` in characteristic 2. -/
theorem shiftBlocks_blockSumZero (t : Fin h → F)
    {β : BlockArray F h (fun _ ↦ 4)} (hzero : BlockSumZero β) :
    BlockSumZero (shiftBlocks t β) := by
  intro j
  simp only [shiftBlocks_entry]
  have h1 :
      (β.entry j 0 + t j) + (β.entry j 1 + t j) + (β.entry j 2 + t j) + (β.entry j 3 + t j) =
        (β.entry j 0 + β.entry j 1 + β.entry j 2 + β.entry j 3) +
          ((t j + t j) + (t j + t j)) := by abel
  rw [h1, hzero j, add_self_zmod2, add_zero]

/-- **Affine collapse of Step 1 (`paper.md:10, 73–98, 117, 156`)**:
every logarithmic signature produced by the full Step-1 pipeline `step1Type4` (`ρ₁`–`ρ₇`, for all
secret choices including all `(4!) ^ h` intra-block permutations `ρ₄`) has zero block sums. -/
theorem step1Type4_blockSumZero {K : Type*} [Field K] [Module (ZMod 2) K] {h : ℕ}
    (e : Module.Basis (Fin (2 * h)) (ZMod 2) K)
    (noise : TriangularNoise (2 * h)) (π₁ π₂ : Equiv.Perm (Fin h))
    (πR : Fin h → Equiv.Perm (Fin 4)) (γ : Kˣ) (σ : K ≃ₗ[ZMod 2] K)
    (t : Fin h → K) :
    BlockSumZero (step1Type4 e noise π₁ π₂ πR γ σ t) := by
  rw [step1Type4_eq]
  exact shiftBlocks_blockSumZero t <|
    applyLinearEquiv_blockSumZero σ <|
    scaleField_blockSumZero γ <|
    permuteRecords_blockSumZero πR <|
    mergePairs_blockSumZero _

/-- For any bijective type `(4, …, 4)` array with zero block sums, `type4LinMap β` is a
bijective `𝔽₂`-linear equivalence. -/
theorem type4LinMap_bijective_of_isLogSignature {β : BlockArray F h (fun _ ↦ 4)}
    (hzero : BlockSumZero β) (hβ : β.IsLogSignature) :
    Function.Bijective (type4LinMap β) := by
  rw [BlockArray.isLogSignature_iff] at hβ
  have hcomp :
      type4LinMap β =
        (Equiv.addLeft (type4Offset β)).symm ∘ β.eval ∘ (inputToBits4 h).symm := by
    funext v
    simp only [Function.comp_apply, Equiv.addLeft_symm_apply]
    rw [eval_type4_eq_affine hzero, Equiv.apply_symm_apply, neg_eq_self_zmod2,
      add_add_cancel_left_zmod2]
  rw [hcomp]
  exact (Equiv.addLeft _).symm.bijective.comp (hβ.comp (inputToBits4 h).symm.bijective)

/-- Explicit `𝔽₂`-linear equivalence associated with any bijective zero-block-sum type
`(4, …, 4)` array. -/
noncomputable def type4LinEquiv (β : BlockArray F h (fun _ ↦ 4))
    (hzero : BlockSumZero β) (hβ : β.IsLogSignature) :
    (Fin h × Fin 2 → ZMod 2) ≃ₗ[ZMod 2] F :=
  LinearEquiv.ofBijective (type4LinMap β) (type4LinMap_bijective_of_isLogSignature hzero hβ)

/-- Exact affine inversion formula for any bijective zero-block-sum type `(4, …, 4)` array
(in particular every `step1Type4` logarithmic signature). -/
theorem factor_type4_eq_affine_inv (β : BlockArray F h (fun _ ↦ 4))
    (hzero : BlockSumZero β) (hβ : β.IsLogSignature) (y : F) :
    β.factor hβ y =
      (inputToBits4 h).symm ((type4LinEquiv β hzero hβ).symm (y + type4Offset β)) := by
  apply ((BlockArray.isLogSignature_iff β).mp hβ).1
  rw [BlockArray.eval_factor, eval_type4_eq_affine hzero, Equiv.apply_symm_apply]
  change y =
    type4Offset β + type4LinEquiv β hzero hβ ((type4LinEquiv β hzero hβ).symm (y + type4Offset β))
  rw [LinearEquiv.apply_symm_apply, add_comm y (type4Offset β), add_add_cancel_left_zmod2]

end AffineType4

end Papers.arxiv_2405_16227
