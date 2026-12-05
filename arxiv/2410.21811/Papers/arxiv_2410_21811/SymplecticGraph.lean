module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2410_21811.LovaszTheta

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Symplectic Inner Product and Lovász Theta of the Complement Symplectic Graph

This module defines the binary symplectic inner product `[x, y]` on `𝔽₂^{2k}` (`main.tex:436-441`)
and the symplectic graph `Sp(2k, 2)` on `𝔽₂^{2k} \ {0}`, and proves Theorem 3.29 of Sason (2023)
(`ϑ(Sp(2k, 2)ᶜ) = 2^k - 1`, cited in `main.tex:679-680`).

## Main definitions

* `Papers.arxiv_2410_21811.PhaseSpace`: `𝔽₂^n × 𝔽₂^n`.
* `Papers.arxiv_2410_21811.sympInner`: symplectic inner product `[x, y] = ⟨x₁, y₂⟩ + ⟨x₂, y₁⟩`.
* `Papers.arxiv_2410_21811.symplecticGraph`: the symplectic graph `Sp(2k, 2)`.

## Main results

* `Papers.arxiv_2410_21811.lovaszThetaSDP_compl_symplecticGraph`: `ϑ(Sp(2k, 2)ᶜ) = 2^k - 1`.
-/

public section

noncomputable section

open scoped Finset Matrix
open SimpleGraph

namespace Papers.arxiv_2410_21811

/-- Binary symplectic phase space `𝔽₂^n × 𝔽₂^n`. -/
abbrev PhaseSpace (n : ℕ) : Type :=
  (Fin n → ZMod 2) × (Fin n → ZMod 2)

theorem phaseSpace_add_self {k : ℕ} (x : PhaseSpace k) : x + x = 0 :=
  Prod.ext (funext fun i ↦ CharTwo.add_self_eq_zero (x.1 i))
    (funext fun i ↦ CharTwo.add_self_eq_zero (x.2 i))

/-- Standard symplectic inner product `[x, y] = ⟨x₁, y₂⟩ + ⟨x₂, y₁⟩` on `𝔽₂^{2k}`
(`main.tex:436-441`). -/
@[expose] def sympInner {k : ℕ} (x y : PhaseSpace k) : ZMod 2 :=
  (∑ i : Fin k, x.1 i * y.2 i) + (∑ i : Fin k, x.2 i * y.1 i)

theorem sympInner_eq_sum {k : ℕ} (x y : PhaseSpace k) :
    sympInner x y = (∑ i : Fin k, x.1 i * y.2 i) + (∑ i : Fin k, x.2 i * y.1 i) :=
  rfl

theorem sympInner_zero_dim (x y : PhaseSpace 0) : sympInner x y = 0 := by
  simp [sympInner]

theorem sympInner_fin_one (x y : PhaseSpace 1) :
    sympInner x y = x.1 0 * y.2 0 + x.2 0 * y.1 0 := by
  simp [sympInner]

theorem sympInner_eq_zero_of_fst_eq_zero {k : ℕ} {x y : PhaseSpace k}
    (hx : x.1 = 0) (hy : y.1 = 0) : sympInner x y = 0 := by
  simp [sympInner, hx, hy]

theorem sympInner_cons {k : ℕ} (a b c d : ZMod 2) (x y : PhaseSpace k) :
    sympInner (Fin.cons a x.1, Fin.cons b x.2) (Fin.cons c y.1, Fin.cons d y.2) =
      (a * d + b * c) + sympInner x y := by
  simp only [sympInner, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem sympInner_init_of_last_eq_zero {k : ℕ} {x y : PhaseSpace (k + 1)}
    (hx : x.1 (Fin.last k) = 0) (hy : y.1 (Fin.last k) = 0) :
    sympInner x y = sympInner (Fin.init x.1, Fin.init x.2) (Fin.init y.1, Fin.init y.2) := by
  simp [sympInner, Fin.sum_univ_castSucc, hx, hy, Fin.init_def]

theorem sympInner_zero_single {k : ℕ} (x : PhaseSpace k) (i : Fin k) :
    sympInner x (0, Pi.single i 1) = x.1 i := by
  simp [sympInner, Pi.single_apply]

theorem sympInner_comm {k : ℕ} (x y : PhaseSpace k) : sympInner x y = sympInner y x := by
  simp only [sympInner, add_comm, mul_comm]

theorem sympInner_self {k : ℕ} (x : PhaseSpace k) : sympInner x x = 0 := by
  simp only [sympInner]
  have h : (∑ i : Fin k, x.2 i * x.1 i) = ∑ i : Fin k, x.1 i * x.2 i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h, CharTwo.add_self_eq_zero]

theorem sympInner_add_left {k : ℕ} (x y z : PhaseSpace k) :
    sympInner (x + y) z = sympInner x z + sympInner y z := by
  simp only [sympInner, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  ring

theorem sympInner_add_right {k : ℕ} (x y z : PhaseSpace k) :
    sympInner x (y + z) = sympInner x y + sympInner x z := by
  rw [sympInner_comm, sympInner_add_left, sympInner_comm y x, sympInner_comm z x]

theorem sympInner_zero_right {k : ℕ} (x : PhaseSpace k) : sympInner x 0 = 0 := by
  simp [sympInner]

theorem sympInner_zero_left {k : ℕ} (x : PhaseSpace k) : sympInner 0 x = 0 := by
  rw [sympInner_comm, sympInner_zero_right]

theorem sympInner_smul_left {k : ℕ} (c : ZMod 2) (x y : PhaseSpace k) :
    sympInner (c • x) y = c * sympInner x y := by
  simp only [sympInner, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, mul_add]

theorem sympInner_smul_right {k : ℕ} (c : ZMod 2) (x y : PhaseSpace k) :
    sympInner x (c • y) = c * sympInner x y := by
  rw [sympInner_comm, sympInner_smul_left, sympInner_comm]

/-- Non-degeneracy of the binary symplectic inner product: every nonzero vector has a dual
vector with symplectic inner product `1`. -/
theorem exists_sympInner_eq_one {k : ℕ} {x : PhaseSpace k} (hx : x ≠ 0) :
    ∃ w : PhaseSpace k, sympInner x w = 1 := by
  have hne : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (Prod.ext hall.1 hall.2)
  rcases hne with h1 | h2
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
    have hi1 : x.1 i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    refine ⟨(0, Pi.single i 1), ?_⟩
    simp [sympInner, Pi.single_apply, hi1]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h2
    have hi1 : x.2 i = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact this _ hi
    refine ⟨(Pi.single i 1, 0), ?_⟩
    simp [sympInner, Pi.single_apply, hi1]

theorem zmod2_neg_one_pow_add (a b : ZMod 2) :
    ((-1 : ℝ) ^ (a + b).val) = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
  · norm_num [ZMod.val_zero]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · norm_num [ZMod.val_zero, ZMod.val_one]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]; norm_num [ZMod.val_zero, ZMod.val_one]

/-- Character orthogonality for the symplectic Fourier kernel `(-1)^{[x, y]}`. -/
theorem sum_neg_one_pow_sympInner {k : ℕ} (x : PhaseSpace k) :
    (∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner x y).val) =
      if x = 0 then (4 : ℝ) ^ k else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, sympInner_zero_left, ZMod.val_zero, pow_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_cast
    rw [← mul_pow]; norm_num
  · simp only [hx, ↓reduceIte]
    obtain ⟨w, hw⟩ := exists_sympInner_eq_one hx
    set S : ℝ := ∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner x y).val
    have hshift : S = -S := by
      calc S = ∑ y, (-1 : ℝ) ^ (sympInner x (y + w)).val :=
            (Fintype.sum_equiv (Equiv.addRight w) _ _ fun _ ↦ rfl).symm
        _ = ∑ y, -((-1 : ℝ) ^ (sympInner x y).val) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [sympInner_add_right, hw, zmod2_neg_one_pow_add, ZMod.val_one, pow_one, mul_neg_one]
        _ = -S := Finset.sum_neg_distrib _
    linarith

/-- The **symplectic graph** `Sp(2k, 2)` on nonzero vectors of `𝔽₂^{2k}`: two distinct nonzero
vectors are adjacent iff `[x, y] = 0` (commuting). Its complement `Sp(2k, 2)ᶜ` is the
anti-commutation graph on nonzero `k`-qubit Weyl operators (`main.tex:671-680`). -/
def symplecticGraph (k : ℕ) : SimpleGraph {x : PhaseSpace k // x ≠ 0} where
  Adj x y := x ≠ y ∧ sympInner x.1 y.1 = 0
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [sympInner_comm, h]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem symplecticGraph_adj {k : ℕ} (x y : {x : PhaseSpace k // x ≠ 0}) :
    (symplecticGraph k).Adj x y ↔ x ≠ y ∧ sympInner x.1 y.1 = 0 :=
  Iff.rfl

private theorem sum_nonzero_subtype {k : ℕ} (f : PhaseSpace k → ℝ) :
    (∑ x : {x : PhaseSpace k // x ≠ 0}, f x.1) = (∑ x : PhaseSpace k, f x) - f 0 := by
  have h1 : (∑ x : PhaseSpace k, f x) = f 0 + ∑ x ∈ (Finset.univ : Finset (PhaseSpace k)).erase 0,
      f x := (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  have h2 : (∑ x : {x : PhaseSpace k // x ≠ 0}, f x.1) =
      ∑ x ∈ (Finset.univ : Finset (PhaseSpace k)).erase 0, f x := by
    refine Finset.sum_nbij (fun y : {x : PhaseSpace k // x ≠ 0} ↦ y.1)
      (fun y _ ↦ Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  linarith

private theorem fourier_symp_bound {k : ℕ} (w : {x : PhaseSpace k // x ≠ 0} → ℝ) :
    (∑ x : {x : PhaseSpace k // x ≠ 0}, ∑ y : {x : PhaseSpace k // x ≠ 0},
        w x * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) ≤
      (2 : ℝ) ^ k * ∑ x : {x : PhaseSpace k // x ≠ 0}, w x ^ 2 := by
  classical
  let wt : PhaseSpace k → ℝ := fun x ↦ if hx : x = 0 then 0 else w ⟨x, hx⟩
  have hwt_sq : (∑ z : PhaseSpace k, wt z ^ 2) =
      ∑ x : {x : PhaseSpace k // x ≠ 0}, w x ^ 2 := by
    have h := sum_nonzero_subtype (fun z ↦ wt z ^ 2)
    have h0 : wt 0 ^ 2 = 0 := by simp [wt]
    have hsub : (∑ x : {x : PhaseSpace k // x ≠ 0}, wt x.1 ^ 2) =
        ∑ x : {x : PhaseSpace k // x ≠ 0}, w x ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by simp [wt, x.2]
    linarith
  have hwt_cross : (∑ z : PhaseSpace k, wt z * ∑ y : PhaseSpace k,
      (-1 : ℝ) ^ (sympInner z y).val * wt y) =
      ∑ x : {x : PhaseSpace k // x ≠ 0}, ∑ y : {x : PhaseSpace k // x ≠ 0},
        w x * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val := by
    have h1 := sum_nonzero_subtype (fun z ↦ wt z * ∑ y : PhaseSpace k,
      (-1 : ℝ) ^ (sympInner z y).val * wt y)
    have h0 : wt 0 * ∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner 0 y).val * wt y = 0 := by
      simp [wt]
    rw [h0, sub_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [wt, x.2, ↓reduceDIte]
    have h2 := sum_nonzero_subtype (fun y ↦ (-1 : ℝ) ^ (sympInner x.1 y).val * wt y)
    have h20 : (-1 : ℝ) ^ (sympInner x.1 0).val * wt 0 = 0 := by simp [wt]
    rw [h20, sub_zero] at h2
    rw [← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [wt, y.2, ↓reduceDIte]; ring
  have hF2 : (∑ z : PhaseSpace k, (∑ y : PhaseSpace k,
      (-1 : ℝ) ^ (sympInner z y).val * wt y) ^ 2) =
      (4 : ℝ) ^ k * ∑ x : {x : PhaseSpace k // x ≠ 0}, w x ^ 2 := by
    have hexp : ∀ z : PhaseSpace k,
        (∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner z y).val * wt y) ^ 2 =
          ∑ y₁ : PhaseSpace k, ∑ y₂ : PhaseSpace k,
            wt y₁ * wt y₂ * (-1 : ℝ) ^ (sympInner (y₁ + y₂) z).val := fun z ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [sympInner_add_left, sympInner_comm y₁ z, sympInner_comm y₂ z, zmod2_neg_one_pow_add]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ y₁ : PhaseSpace k, ∑ z : PhaseSpace k, ∑ y₂ : PhaseSpace k,
          wt y₁ * wt y₂ * (-1 : ℝ) ^ (sympInner (y₁ + y₂) z).val
        = ∑ y₁ : PhaseSpace k, ∑ y₂ : PhaseSpace k,
            wt y₁ * wt y₂ * ∑ z : PhaseSpace k, (-1 : ℝ) ^ (sympInner (y₁ + y₂) z).val := by
          refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ y₁ : PhaseSpace k, (4 : ℝ) ^ k * wt y₁ ^ 2 := by
          refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
          simp_rw [sum_neg_one_pow_sympInner]
          rw [Finset.sum_eq_single y₁]
          · have hself : y₁ + y₁ = 0 := phaseSpace_add_self y₁
            simp [hself, sq]; ring
          · intro y₂ _ hne
            have hsum_ne : y₁ + y₂ ≠ 0 := by
              intro h0
              have := congrArg (· + y₁) h0
              rw [add_comm y₁ y₂, add_assoc, phaseSpace_add_self, add_zero, zero_add] at this
              exact hne this
            simp [hsum_ne]
          · intro h; exact absurd (Finset.mem_univ y₁) h
      _ = (4 : ℝ) ^ k * ∑ x : {x : PhaseSpace k // x ≠ 0}, w x ^ 2 := by
          rw [← Finset.mul_sum, hwt_sq]
  have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hnn : 0 ≤ ∑ z : PhaseSpace k,
      ((2 : ℝ) ^ k * wt z - ∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner z y).val * wt y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htotal : (∑ z : PhaseSpace k,
      ((2 : ℝ) ^ k * wt z - ∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner z y).val * wt y) ^ 2) =
      2 * (4 : ℝ) ^ k * (∑ x : {x : PhaseSpace k // x ≠ 0}, w x ^ 2) -
        2 * (2 : ℝ) ^ k * (∑ x : {x : PhaseSpace k // x ≠ 0}, ∑ y : {x : PhaseSpace k // x ≠ 0},
          w x * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) := by
    have hsub : ∀ z : PhaseSpace k,
        ((2 : ℝ) ^ k * wt z - ∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner z y).val * wt y) ^ 2 =
          (4 : ℝ) ^ k * wt z ^ 2 -
            2 * (2 : ℝ) ^ k * (wt z * ∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner z y).val * wt y) +
            (∑ y : PhaseSpace k, (-1 : ℝ) ^ (sympInner z y).val * wt y) ^ 2 := fun z ↦ by
      nlinarith [h4]
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hwt_sq,
      hwt_cross, hF2]
    ring
  rw [htotal] at hnn
  have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  rw [h4eq] at hnn
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  nlinarith

/-- **Theorem 3.29 of Sason (2023)** (used in `main.tex:679-680`):
`ϑ(Sp(2k, 2)ᶜ) = 2^k - 1`. -/
theorem lovaszThetaSDP_compl_symplecticGraph (k : ℕ) :
    lovaszThetaSDP (symplecticGraph k)ᶜ = (2 : ℝ) ^ k - 1 := by
  classical
  set V := {x : PhaseSpace k // x ≠ 0}
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : IsEmpty V := ⟨fun ⟨⟨a, b⟩, hne⟩ ↦
      hne (Prod.ext (Subsingleton.elim a 0) (Subsingleton.elim b 0))⟩
    rw [lovaszThetaSDP_eq_zero_of_isEmpty]; norm_num
  · have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ (by norm_num) hk.ne'
    have h4k_gt1 : (1 : ℝ) < (4 : ℝ) ^ k := one_lt_pow₀ (by norm_num) hk.ne'
    have hcard_V : (Fintype.card V : ℝ) = (4 : ℝ) ^ k - 1 := by
      have hc : Fintype.card V = 4 ^ k - 1 := by
        have hzero : Fintype.card {x : PhaseSpace k // x = 0} = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, hzero, Fintype.card_prod,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, ← mul_pow]
        norm_num
      have h1le : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
      rw [hc, Nat.cast_sub h1le]; norm_cast
    refine le_antisymm ?_ ?_
    · have hne_V : Nonempty V := by
        refine ⟨⟨(Pi.single ⟨0, hk⟩ 1, 0), fun h ↦ ?_⟩⟩
        have h0 := congrFun (congrArg Prod.fst h) ⟨0, hk⟩
        simp at h0
      obtain ⟨ρ, hρ, hval⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP (symplecticGraph k)ᶜ
      rw [← hval]
      let A : Matrix V V ℝ := Matrix.of fun x y ↦ if sympInner x.1 y.1 = 1 then 1 else 0
      let Z : Matrix V V ℝ := ((2 : ℝ) ^ k - 1) • (1 : Matrix V V ℝ) +
        (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) • A
      have hZJ_psd : (Z - allOnesMatrix V).PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
        · rw [Matrix.isHermitian_iff_isSymm]
          have hAs : A.IsSymm := by ext x y; simp [A, sympInner_comm]
          have hJs : (allOnesMatrix V).IsSymm := by
            ext x y; simp [Matrix.transpose_apply, allOnesMatrix_apply]
          simp [Z, Matrix.IsSymm, hAs.eq, hJs.eq]
        · intro u
          set s : ℝ := ∑ x : V, u x
          let w : V → ℝ := fun x ↦ u x - s / ((4 : ℝ) ^ k - 1)
          have hw_sum : ∑ x : V, w x = 0 := by
            simp only [w, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, hcard_V]
            have hne : (4 : ℝ) ^ k - 1 ≠ 0 := by linarith
            rw [mul_div_cancel₀ _ hne, sub_self]
          have hM_row : ∀ x : V, (∑ y : V, (-1 : ℝ) ^ (sympInner x.1 y.1).val) = -1 := fun x ↦ by
            have hsub := sum_nonzero_subtype (fun y ↦ (-1 : ℝ) ^ (sympInner x.1 y).val)
            have hall := sum_neg_one_pow_sympInner x.1
            simp only [x.2, ↓reduceIte] at hall
            rw [hall, sympInner_zero_right, ZMod.val_zero, pow_zero] at hsub
            linarith
          have hu_sq : (∑ x : V, u x ^ 2) = (∑ x : V, w x ^ 2) + s ^ 2 / ((4 : ℝ) ^ k - 1) := by
            have hne : (4 : ℝ) ^ k - 1 ≠ 0 := by linarith
            have hexp : ∀ x : V, u x ^ 2 = w x ^ 2 + 2 * (s / ((4 : ℝ) ^ k - 1)) * w x +
                (s / ((4 : ℝ) ^ k - 1)) ^ 2 := fun x ↦ by simp only [w]; ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_zero, add_zero,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_V]
            field_simp [hne]
          have hM_quad : (∑ x : V, ∑ y : V, u x * u y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) =
              (∑ x : V, ∑ y : V, w x * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) -
                s ^ 2 / ((4 : ℝ) ^ k - 1) := by
            set α : ℝ := s / ((4 : ℝ) ^ k - 1)
            have hexp : ∀ x y : V, u x * u y * (-1 : ℝ) ^ (sympInner x.1 y.1).val =
                w x * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val +
                α * w x * (-1 : ℝ) ^ (sympInner x.1 y.1).val +
                α * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val +
                α ^ 2 * (-1 : ℝ) ^ (sympInner x.1 y.1).val := fun x y ↦ by
              simp only [w, α]; ring
            simp_rw [hexp, Finset.sum_add_distrib]
            have hterm1 : (∑ x : V, ∑ y : V,
                α * w x * (-1 : ℝ) ^ (sympInner x.1 y.1).val) = 0 := by
              simp only [← Finset.mul_sum, hM_row, mul_neg_one, Finset.sum_neg_distrib,
                ← Finset.mul_sum, hw_sum, mul_zero, neg_zero]
            have hterm2 : (∑ x : V, ∑ y : V,
                α * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) = 0 := by
              rw [Finset.sum_comm]
              simp only [sympInner_comm _ _, ← Finset.mul_sum, hM_row, mul_neg_one,
                Finset.sum_neg_distrib, ← Finset.mul_sum, hw_sum, mul_zero, neg_zero]
            have hterm3 : (∑ x : V, ∑ y : V,
                α ^ 2 * (-1 : ℝ) ^ (sympInner x.1 y.1).val) =
                -(s ^ 2 / ((4 : ℝ) ^ k - 1)) := by
              simp only [← Finset.mul_sum, hM_row, mul_neg_one, Finset.sum_neg_distrib,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_V, α]
              have hne : (4 : ℝ) ^ k - 1 ≠ 0 := by linarith
              field_simp [hne]
            rw [hterm1, hterm2, hterm3]; ring
          have hA_eq : ∀ x y : V, A x y = (1 - (-1 : ℝ) ^ (sympInner x.1 y.1).val) / 2 := by
            intro x y
            simp only [A, Matrix.of_apply]
            have h2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
            rcases h2 (sympInner x.1 y.1) with h0 | h1
            · rw [h0]; norm_num [ZMod.val_zero]
            · rw [h1]; norm_num [ZMod.val_one]
          have hA_quad : (∑ x : V, ∑ y : V, u x * A x y * u y) =
              (s ^ 2 - ∑ x : V, ∑ y : V, u x * u y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) / 2 := by
            simp_rw [hA_eq]
            have h1 : (∑ x : V, ∑ y : V, u x * ((1 - (-1 : ℝ) ^ (sympInner x.1 y.1).val) / 2) *
                u y) = (∑ x : V, ∑ y : V, u x * u y -
                  ∑ x : V, ∑ y : V, u x * u y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) / 2 := by
              rw [← Finset.sum_sub_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Finset.sum_sub_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun y _ ↦ by ring
            rw [h1]
            have hs2 : (∑ x : V, ∑ y : V, u x * u y) = s ^ 2 := by
              simp only [s, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
            rw [hs2]
          have hZJ_quad : star u ⬝ᵥ ((Z - allOnesMatrix V) *ᵥ u) =
              ((2 : ℝ) ^ k - 1) * (∑ x : V, u x ^ 2) +
                (1 - ((2 : ℝ) ^ k)⁻¹) *
                  (s ^ 2 - ∑ x : V, ∑ y : V, u x * u y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) -
                s ^ 2 := by
            have h1 : star u ⬝ᵥ ((Z - allOnesMatrix V) *ᵥ u) =
                ((2 : ℝ) ^ k - 1) * (∑ x : V, u x ^ 2) +
                  (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) * (∑ x : V, ∑ y : V, u x * A x y * u y) -
                  (∑ x : V, ∑ y : V, u x * u y) := by
              rw [Matrix.sub_mulVec, dotProduct_sub]
              have hZ_quad : star u ⬝ᵥ (Z *ᵥ u) =
                  ((2 : ℝ) ^ k - 1) * (∑ x : V, u x ^ 2) +
                    (2 * (1 - ((2 : ℝ) ^ k)⁻¹)) * (∑ x : V, ∑ y : V, u x * A x y * u y) := by
                simp only [Z, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                  dotProduct_add, dotProduct_smul, smul_eq_mul, star_trivial]
                congr 1
                · simp only [dotProduct, sq]
                · congr 1
                  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
              have hJ_quad : star u ⬝ᵥ (allOnesMatrix V *ᵥ u) =
                  ∑ x : V, ∑ y : V, u x * u y := by
                simp only [star_trivial, dotProduct, Matrix.mulVec, allOnesMatrix_apply, one_mul,
                  Finset.mul_sum]
              rw [hZ_quad, hJ_quad]
            rw [h1, hA_quad]
            have hs2 : (∑ x : V, ∑ y : V, u x * u y) = s ^ 2 := by
              simp only [s, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
            rw [hs2]; ring
          rw [hZJ_quad, hu_sq, hM_quad]
          have hcoeff_s : ((2 : ℝ) ^ k - 1) / ((4 : ℝ) ^ k - 1) +
              (1 - ((2 : ℝ) ^ k)⁻¹) / ((4 : ℝ) ^ k - 1) - ((2 : ℝ) ^ k)⁻¹ = 0 := by
            have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            have h4k_ne : (4 : ℝ) ^ k - 1 ≠ 0 := by linarith
            field_simp [h2k_ne, h4k_ne]
            rw [h4eq]; ring
          have hfinal : ((2 : ℝ) ^ k - 1) * ((∑ x : V, w x ^ 2) + s ^ 2 / ((4 : ℝ) ^ k - 1)) +
              (1 - ((2 : ℝ) ^ k)⁻¹) *
                (s ^ 2 - ((∑ x : V, ∑ y : V, w x * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) -
                  s ^ 2 / ((4 : ℝ) ^ k - 1))) - s ^ 2 =
              (1 - ((2 : ℝ) ^ k)⁻¹) *
                ((2 : ℝ) ^ k * (∑ x : V, w x ^ 2) -
                  ∑ x : V, ∑ y : V, w x * w y * (-1 : ℝ) ^ (sympInner x.1 y.1).val) +
                s ^ 2 * (((2 : ℝ) ^ k - 1) / ((4 : ℝ) ^ k - 1) +
                  (1 - ((2 : ℝ) ^ k)⁻¹) / ((4 : ℝ) ^ k - 1) - ((2 : ℝ) ^ k)⁻¹) := by
            have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2k_ne]; ring
          rw [hfinal, hcoeff_s, mul_zero, add_zero]
          have h1m_nn : 0 ≤ 1 - ((2 : ℝ) ^ k)⁻¹ := by
            have : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2k_gt1.le
            linarith
          exact mul_nonneg h1m_nn (sub_nonneg.mpr (fourier_symp_bound w))
      have htr_nn : 0 ≤ (ρ * (Z - allOnesMatrix V)).trace :=
        trace_mul_nonneg_of_posSemidef hρ.posSemidef hZJ_psd
      have htr_Z : (ρ * Z).trace = (2 : ℝ) ^ k - 1 := by
        rw [Matrix.trace]
        simp only [Matrix.diag, Matrix.mul_apply, Z, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        have hsum : ∀ x : V, (∑ y : V, ρ x y *
            (((2 : ℝ) ^ k - 1) * (if y = x then 1 else 0) +
              2 * (1 - ((2 : ℝ) ^ k)⁻¹) * A y x)) = ρ x x * ((2 : ℝ) ^ k - 1) := fun x ↦ by
          rw [Finset.sum_eq_single x]
          · simp [A, sympInner_self]
          · intro y _ hyx
            by_cases hsp : sympInner y.1 x.1 = 1
            · have hadj : (symplecticGraph k)ᶜ.Adj x y := by
                simp only [SimpleGraph.compl_adj, symplecticGraph, not_and]
                refine ⟨hyx.symm, fun _ h0 ↦ ?_⟩
                rw [sympInner_comm, hsp] at h0
                exact one_ne_zero h0
              rw [hρ.zero_on_adj hadj, zero_mul]
            · simp [A, hyx, hsp]
          · intro h; exact absurd (Finset.mem_univ x) h
        have htot : (∑ x : V, ∑ y : V, ρ x y *
            (((2 : ℝ) ^ k - 1) * (if y = x then 1 else 0) +
              2 * (1 - ((2 : ℝ) ^ k)⁻¹) * A y x)) =
            (∑ x : V, ρ x x) * ((2 : ℝ) ^ k - 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ hsum x
        rw [htot]
        have htr : (∑ x : V, ρ x x) = 1 := hρ.trace_eq_one
        rw [htr, one_mul]
      rw [Matrix.mul_sub, Matrix.trace_sub, htr_Z] at htr_nn
      linarith
    · let I : Finset V := Finset.univ.filter fun x : V ↦ x.1.1 = 0
      have hI_card : (I.card : ℝ) = (2 : ℝ) ^ k - 1 := by
        have hbij : I.card = (2 : ℕ) ^ k - 1 := by
          have h1 : I.card + 1 = Fintype.card (Fin k → ZMod 2) := by
            let s : Finset (Fin k → ZMod 2) := Finset.univ.erase 0
            have hs : I.card = s.card := by
              refine Finset.card_nbij (fun x : V ↦ x.1.2) ?_ ?_ ?_
              · intro x hx
                simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                refine Finset.mem_coe.mpr (Finset.mem_erase.mpr
                  ⟨fun h2 ↦ x.2 (Prod.ext hx h2), Finset.mem_univ _⟩)
              · intro x hx y hy hxy
                simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
                exact Subtype.ext (Prod.ext (hx.trans hy.symm) hxy)
              · intro b hb
                have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp hb)).1
                refine ⟨⟨(0, b), fun h ↦ hb0 (congrArg Prod.snd h)⟩, ?_, rfl⟩
                simp [I]
            rw [hs, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
            have hpos : 0 < Fintype.card (Fin k → ZMod 2) := Fintype.card_pos
            omega
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h1
          omega
        have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        rw [hbij, Nat.cast_sub h1le]; norm_cast
      have hI_pos : (0 : ℝ) < I.card := by rw [hI_card]; linarith
      let v : V → ℝ := fun x ↦ if x ∈ I then (Real.sqrt (I.card : ℝ))⁻¹ else 0
      let ρ : Matrix V V ℝ := Matrix.vecMulVec v v
      have hfeas : IsLovaszFeasible (symplecticGraph k)ᶜ ρ := by
        refine ⟨by simpa [ρ] using Matrix.posSemidef_vecMulVec_self_star v, ?_, ?_⟩
        · simp only [Matrix.trace, Matrix.diag, ρ, Matrix.vecMulVec_apply, v]
          have hsq : ∀ x : V, (if x ∈ I then (Real.sqrt (I.card : ℝ))⁻¹ else 0) *
              (if x ∈ I then (Real.sqrt (I.card : ℝ))⁻¹ else 0) =
              if x ∈ I then (I.card : ℝ)⁻¹ else 0 := fun x ↦ by
            by_cases hx : x ∈ I
            · simp [hx, ← mul_inv, Real.mul_self_sqrt hI_pos.le]
            · simp [hx]
          simp_rw [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
            mul_inv_cancel₀ hI_pos.ne']
        · intro x y hxy
          simp only [ρ, Matrix.vecMulVec_apply, v]
          by_cases hx : x ∈ I
          · by_cases hy : y ∈ I
            · exfalso
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              simp only [SimpleGraph.compl_adj, symplecticGraph, not_and] at hxy
              exact hxy.2 hxy.1 (by simp [sympInner, hx, hy])
            · simp [hy]
          · simp [hx]
      have hval : (ρ * allOnesMatrix V).trace = (2 : ℝ) ^ k - 1 := by
        rw [trace_mul_allOnes]
        simp only [ρ, Matrix.vecMulVec_apply, v, ← Finset.mul_sum, ← Finset.sum_mul]
        have hsum : (∑ x : V, if x ∈ I then (Real.sqrt (I.card : ℝ))⁻¹ else 0) =
            (I.card : ℝ) * (Real.sqrt (I.card : ℝ))⁻¹ := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum, ← hI_card]
        have hsq_pos : 0 < Real.sqrt (I.card : ℝ) := Real.sqrt_pos.mpr hI_pos
        calc ((I.card : ℝ) * (Real.sqrt (I.card : ℝ))⁻¹) *
              ((I.card : ℝ) * (Real.sqrt (I.card : ℝ))⁻¹)
            = (I.card : ℝ) ^ 2 / (Real.sqrt (I.card : ℝ)) ^ 2 := by ring
          _ = (I.card : ℝ) ^ 2 / (I.card : ℝ) := by rw [Real.sq_sqrt hI_pos.le]
          _ = (I.card : ℝ) := by field_simp [hI_pos.ne']
      rw [← hval]
      exact trace_mul_allOnes_le_lovaszThetaSDP hfeas

end Papers.arxiv_2410_21811
