module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2412_06552.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity Discrepancy and Distributional XOR Lemma

Formalization of parity discrepancy, its Fourier `L_∞` characterization, the distributional
discrepancy XOR lemma, and the direct-sum theorem for randomized parity trees via discrepancy,
following `arXiv:2412.06552` (Section 3 and `lemma:pR_vs_disc` in Appendix A.4). The
distribution-free XOR lemma (`theorem:DP_for_DistFree_disc`, Appendix A.3) is proved in
`Papers.arxiv_2412_06552.DiscrepancyDual`.

## Main definitions

* `signBool`, `zmod2Sign`: `±1` encodings of `Bool` and `ZMod 2`.
* `bias`, `maxBias`, `maxCodimOneBias`: affine-subspace bias `bias(f, μ, S)` and maxima over all
  affine subspaces `𝒮_n` and codimension-1 hyperplanes `𝒪_n`.
* `discDist`, `disc`: distributional discrepancy `disc(f, μ)` and distribution-free discrepancy
  `disc(f)`.
* `fourierTransform`, `fourierInfNorm`, `associatedFunc`, `outerProd`, `outerProdPow`: Fourier
  analysis tools over `ι → ZMod 2`.

## Main results

* `distComplexity_ge_discDist_add_logb`: `D_ε(f, μ) ≥ disc(f, μ) + log₂(1 - 2ε)`
  (`lemma:pR_vs_disc`).
* `disc_characterisation`: `max_{𝒪_n} bias ≤ max_{𝒮_n} bias ≤ ‖\widehat{F_μ}‖_∞ ≤ 2 max_{𝒪_n} bias`
  (`lemma:disc_characterisation`).
* `fourierInfNorm_outerProd`: `‖\widehat{F ⊗ G}‖_∞ = ‖\widehat{F}‖_∞ · ‖\widehat{G}‖_∞`
  (`claim:fourier_direct_sum`).
* `direct_sum_disc`: `k (disc(f, μ) - 1) ≤ disc(f^{⊕ k}, μ^k) ≤ k · disc(f, μ)`
  (`lemma:direct_sum_disc`).
* `main_disc`: `R_{1/3}(f^k) ≥ (1 / 10) · k · disc(f)` (`theorem:main_disc`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

/-! ### `±1` Signs and Fourier Transform on `ι → ZMod 2` -/

section Fourier

variable {ι κ : Type*}

/-- Encode a Boolean bit `b` as `(-1)^b ∈ {1, -1}` (`false ↦ 1`, `true ↦ -1`). -/
@[expose] def signBool (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Encode `u : ZMod 2` as `(-1)^u ∈ {1, -1}` (`0 ↦ 1`, `1 ↦ -1`). -/
@[expose] def zmod2Sign (u : ZMod 2) : ℝ :=
  if u = 0 then 1 else -1

@[simp] theorem signBool_false : signBool false = 1 := rfl
@[simp] theorem signBool_true : signBool true = -1 := rfl

@[simp] theorem abs_signBool (b : Bool) : |signBool b| = 1 := by
  cases b <;> norm_num [signBool]

@[simp] theorem signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> norm_num [signBool]

theorem signBool_bne (b c : Bool) : signBool (b != c) = signBool b * signBool c := by
  cases b <;> cases c <;> norm_num [signBool]

@[simp] theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

@[simp] theorem zmod2Sign_one : zmod2Sign 1 = -1 := by
  simp [zmod2Sign]

@[simp] theorem abs_zmod2Sign (u : ZMod 2) : |zmod2Sign u| = 1 := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> norm_num [zmod2Sign]

theorem zmod2Sign_add (u v : ZMod 2) : zmod2Sign (u + v) = zmod2Sign u * zmod2Sign v := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one v with rfl | rfl <;>
    simp [zmod2Sign, h11]

@[simp] theorem zmod2Sign_mul_self (u : ZMod 2) : zmod2Sign u * zmod2Sign u = 1 := by
  rcases zmod2_eq_zero_or_one u with rfl | rfl <;> norm_num [zmod2Sign]

theorem zmod2Sign_sum {α : Type*} (s : Finset α) (g : α → ZMod 2) :
    zmod2Sign (∑ a ∈ s, g a) = ∏ a ∈ s, zmod2Sign (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod2Sign_add, ih]

theorem signBool_xorFun (k : ℕ) (f : (ι → ZMod 2) → Bool)
    (x : Fin k × ι → ZMod 2) :
    signBool (xorFun k f x) = ∏ i : Fin k, signBool (f fun j => x (i, j)) := by
  classical
  set S : Finset (Fin k) := Finset.univ.filter fun i : Fin k => f (fun j => x (i, j)) = true
  have hprod : ∏ i : Fin k, signBool (f fun j => x (i, j)) = (-1 : ℝ) ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin k => f (fun j => x (i, j)) = true)]
    have h1 : ∏ i ∈ S, signBool (f fun j => x (i, j)) = (-1 : ℝ) ^ S.card := by
      calc
        ∏ i ∈ S, signBool (f fun j => x (i, j))
          = ∏ _i ∈ S, (-1 : ℝ) := Finset.prod_congr rfl fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]; rfl
        _ = (-1 : ℝ) ^ S.card := Finset.prod_const _
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬f (fun j => x (i, j)) = true),
        signBool (f fun j => x (i, j)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hf : f (fun j => x (i, j)) = false := by
        cases h : f (fun j => x (i, j))
        · rfl
        · exact ((Finset.mem_filter.mp hi).2 h).elim
      rw [hf]; rfl
    rw [h1, h2, mul_one]
  rw [hprod]
  change signBool (decide (S.card % 2 = 1)) = (-1 : ℝ) ^ S.card
  rw [signBool]
  rcases Nat.even_or_odd S.card with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : S.card % 2 ≠ 1 := by omega
    rw [show decide (S.card % 2 = 1) = false from decide_eq_false hmod]
    simp only [Bool.false_eq_true, ↓reduceIte, hm, ← two_mul, pow_mul]
    norm_num
  · have hmod : S.card % 2 = 1 := by omega
    rw [show decide (S.card % 2 = 1) = true from decide_eq_true hmod]
    simp only [↓reduceIte, hm, pow_add, pow_mul]
    norm_num

/-- Fourier transform of `F : (ι → ZMod 2) → ℝ` in the character basis `(-1)^{⟨x, z⟩}`:
`F̂(z) = 2^{-|ι|} ∑_{x} F(x) (-1)^{⟨x, z⟩}`. -/
noncomputable def fourierTransform [Fintype ι] (F : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ x : ι → ZMod 2, F x * zmod2Sign (dotProduct x z)

theorem fourierTransform_eq [Fintype ι] [DecidableEq ι] (F : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2) :
    fourierTransform F z =
      (2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ x : ι → ZMod 2, F x * zmod2Sign (dotProduct x z) := by
  unfold fourierTransform
  exact congrArg ((2 : ℝ)⁻¹ ^ Fintype.card ι * ·)
    (Finset.sum_congr (by ext; simp) fun _ _ => rfl)

/-- The `L_∞`-norm `‖F̂‖_∞ = max_z |F̂(z)|` of the Fourier transform of `F`. -/
noncomputable def fourierInfNorm [Fintype ι] (F : (ι → ZMod 2) → ℝ) : ℝ :=
  sSup (Set.range fun z : ι → ZMod 2 => |fourierTransform F z|)

/-- Outer product `(F ⊗ G)(x, y) = F(x) · G(y)` on `ι ⊕ κ → ZMod 2`. -/
@[expose] def outerProd (F : (ι → ZMod 2) → ℝ) (G : (κ → ZMod 2) → ℝ) :
    (ι ⊕ κ → ZMod 2) → ℝ :=
  fun xy => F (xy ∘ Sum.inl) * G (xy ∘ Sum.inr)

/-- `k`-fold outer product `(F^{⊗ k})(x) = ∏_{i ∈ Fin k} F(x^i)` on `Fin k × ι → ZMod 2`. -/
@[expose] def outerProdPow (k : ℕ) (F : (ι → ZMod 2) → ℝ) : (Fin k × ι → ZMod 2) → ℝ :=
  fun x => ∏ i : Fin k, F (fun j => x (i, j))

/-- Character sum over a `ZMod 2`-submodule `D`: equals `|D|` if `z ∈ D^⊥`, and `0` otherwise. -/
theorem sum_zmod2Sign_submodule [Fintype ι] [DecidableEq ι] (D : Submodule (ZMod 2) (ι → ZMod 2))
    [DecidablePred (· ∈ D)] (z : ι → ZMod 2) [Decidable (∀ v ∈ D, dotProduct z v = 0)] :
    (∑ v : ι → ZMod 2, if v ∈ D then zmod2Sign (dotProduct z v) else 0) =
      if ∀ v ∈ D, dotProduct z v = 0 then (Nat.card D : ℝ) else 0 := by
  classical
  split_ifs with hz
  · have hsum :
        (∑ v : ι → ZMod 2, if v ∈ D then zmod2Sign (dotProduct z v) else 0) =
          ∑ v ∈ Finset.univ.filter (fun v : ι → ZMod 2 => v ∈ D), (1 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · rw [hz v hv, zmod2Sign_zero]
      · rfl
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · push Not at hz
    obtain ⟨v₀, hv₀, hne⟩ := hz
    have hv₀1 : dotProduct z v₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hne
    set S : ℝ := ∑ v : ι → ZMod 2, if v ∈ D then zmod2Sign (dotProduct z v) else 0
    have hneg : S = -S := by
      have hbij :
          S = ∑ v : ι → ZMod 2, if v + v₀ ∈ D then zmod2Sign (dotProduct z (v + v₀)) else 0 :=
        (Fintype.sum_equiv (Equiv.addRight v₀) _ _ fun _ => rfl).symm
      conv_lhs => rw [hbij]
      rw [show -S = ∑ v : ι → ZMod 2, -(if v ∈ D then zmod2Sign (dotProduct z v) else 0) from
        Eq.symm (Finset.sum_neg_distrib _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmem : v + v₀ ∈ D ↔ v ∈ D :=
        ⟨fun h => by simpa [add_assoc] using D.sub_mem h hv₀, fun h => D.add_mem h hv₀⟩
      by_cases hv : v ∈ D
      · simp only [hv, hmem.mpr hv, ↓reduceIte, dotProduct_add, zmod2Sign_add, hv₀1, zmod2Sign_one,
          mul_neg_one]
      · have hv' : v + v₀ ∉ D := fun h => hv (hmem.mp h)
        simp only [hv, hv', ↓reduceIte, neg_zero]
    linarith

/-- Orthogonality of characters on `ι → ZMod 2`. -/
theorem sum_zmod2Sign_eq [Fintype ι] [DecidableEq ι] (w : ι → ZMod 2) :
    (∑ z : ι → ZMod 2, zmod2Sign (dotProduct w z)) =
      if w = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  classical
  have h := sum_zmod2Sign_submodule (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) w
  have hlhs :
      (∑ z : ι → ZMod 2, if z ∈ (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) then
          zmod2Sign (dotProduct w z) else 0) =
        ∑ z : ι → ZMod 2, zmod2Sign (dotProduct w z) := by
    simp
  rw [hlhs] at h
  rw [h]
  have hiff : (∀ v ∈ (⊤ : Submodule (ZMod 2) (ι → ZMod 2)), dotProduct w v = 0) ↔ w = 0 := by
    constructor
    · intro hall
      ext i
      have hi := hall (Pi.single i 1) trivial
      simpa [dotProduct_single] using hi
    · intro hw v _
      simp [hw]
  have hcard : Nat.card (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) = 2 ^ Fintype.card ι := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_bijective
      (f := fun v : (⊤ : Submodule (ZMod 2) (ι → ZMod 2)) => v.1)
      ⟨fun a b hab => Subtype.ext hab, fun v => ⟨⟨v, trivial⟩, rfl⟩⟩]
    simp [ZMod.card]
  simp only [hiff, hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Inverse Fourier transform on `ι → ZMod 2`. -/
theorem fourier_inversion [Fintype ι] [DecidableEq ι] (F : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    (∑ z : ι → ZMod 2, fourierTransform F z * zmod2Sign (dotProduct z x)) = F x := by
  classical
  simp only [fourierTransform_eq]
  calc
    ∑ z : ι → ZMod 2,
        ((2 : ℝ)⁻¹ ^ Fintype.card ι * ∑ y : ι → ZMod 2, F y * zmod2Sign (dotProduct y z)) *
          zmod2Sign (dotProduct z x)
      = (2 : ℝ)⁻¹ ^ Fintype.card ι *
          ∑ z : ι → ZMod 2, ∑ y : ι → ZMod 2,
            F y * (zmod2Sign (dotProduct y z) * zmod2Sign (dotProduct z x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun y _ => by ring
    _ = (2 : ℝ)⁻¹ ^ Fintype.card ι *
          ∑ y : ι → ZMod 2, F y * ∑ z : ι → ZMod 2, zmod2Sign (dotProduct (y + x) z) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [dotProduct_comm z x, add_dotProduct, zmod2Sign_add]
    _ = (2 : ℝ)⁻¹ ^ Fintype.card ι *
          ∑ y : ι → ZMod 2, F y * (if y + x = 0 then (2 : ℝ) ^ Fintype.card ι else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun y _ => by rw [sum_zmod2Sign_eq]
    _ = (2 : ℝ)⁻¹ ^ Fintype.card ι * (F x * (2 : ℝ) ^ Fintype.card ι) := by
          congr 1
          rw [Finset.sum_eq_single x]
          · have hx0 : x + x = 0 := by
              have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              ext i
              rcases zmod2_eq_zero_or_one (x i) with h | h <;> simp [h, h11]
            simp [hx0]
          · intro y _ hyx
            have hne : y + x ≠ 0 := by
              intro h0
              apply hyx
              ext i
              have hi : y i + x i = 0 := congr_fun h0 i
              have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              rcases zmod2_eq_zero_or_one (y i) with hyi | hyi <;>
                rcases zmod2_eq_zero_or_one (x i) with hxi | hxi <;>
                simp_all
            simp [hne]
          · intro hx
            exact (hx (Finset.mem_univ x)).elim
    _ = F x := by
          rw [← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ Fintype.card ι), mul_assoc, ← mul_pow]
          norm_num

theorem abs_fourierTransform_le_fourierInfNorm [Fintype ι] (F : (ι → ZMod 2) → ℝ)
    (z : ι → ZMod 2) : |fourierTransform F z| ≤ fourierInfNorm F := by
  classical
  exact le_csSup (Set.finite_range _).bddAbove ⟨z, rfl⟩

theorem exists_abs_fourierTransform_eq_fourierInfNorm [Fintype ι] (F : (ι → ZMod 2) → ℝ) :
    ∃ z : ι → ZMod 2, |fourierTransform F z| = fourierInfNorm F := by
  classical
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ
    (fun z : ι → ZMod 2 => |fourierTransform F z|) Finset.univ_nonempty
  refine ⟨z, le_antisymm (abs_fourierTransform_le_fourierInfNorm F z) ?_⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨w, rfl⟩
  exact hz w (Finset.mem_univ w)

theorem fourierInfNorm_nonneg [Fintype ι] (F : (ι → ZMod 2) → ℝ) :
    0 ≤ fourierInfNorm F :=
  (abs_nonneg _).trans (abs_fourierTransform_le_fourierInfNorm F 0)

theorem fourierInfNorm_le_iff [Fintype ι] {F : (ι → ZMod 2) → ℝ} {b : ℝ} :
    fourierInfNorm F ≤ b ↔ ∀ z : ι → ZMod 2, |fourierTransform F z| ≤ b := by
  constructor
  · intro hb z
    exact (abs_fourierTransform_le_fourierInfNorm F z).trans hb
  · intro h
    obtain ⟨z, hz⟩ := exists_abs_fourierTransform_eq_fourierInfNorm F
    exact hz ▸ h z

/-- Fourier transform of an outer product factors multiplicatively. -/
theorem fourierTransform_outerProd [Fintype ι] [Fintype κ]
    (F : (ι → ZMod 2) → ℝ) (G : (κ → ZMod 2) → ℝ) (z : ι ⊕ κ → ZMod 2) :
    fourierTransform (outerProd F G) z =
      fourierTransform F (z ∘ Sum.inl) * fourierTransform G (z ∘ Sum.inr) := by
  classical
  simp only [fourierTransform, outerProd, Fintype.card_sum, pow_add]
  have heq :
      (∑ xy : ι ⊕ κ → ZMod 2,
          (F (xy ∘ Sum.inl) * G (xy ∘ Sum.inr)) * zmod2Sign (dotProduct xy z)) =
        (∑ x : ι → ZMod 2, F x * zmod2Sign (dotProduct x (z ∘ Sum.inl))) *
          (∑ y : κ → ZMod 2, G y * zmod2Sign (dotProduct y (z ∘ Sum.inr))) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι κ (ZMod 2)) _ _ fun xy => ?_
    have hdot : dotProduct xy z =
        dotProduct (xy ∘ Sum.inl) (z ∘ Sum.inl) + dotProduct (xy ∘ Sum.inr) (z ∘ Sum.inr) := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot, zmod2Sign_add]
    change F (xy ∘ Sum.inl) * G (xy ∘ Sum.inr) *
        (zmod2Sign (dotProduct (xy ∘ Sum.inl) (z ∘ Sum.inl)) *
          zmod2Sign (dotProduct (xy ∘ Sum.inr) (z ∘ Sum.inr))) =
      F (xy ∘ Sum.inl) * zmod2Sign (dotProduct (xy ∘ Sum.inl) (z ∘ Sum.inl)) *
        (G (xy ∘ Sum.inr) * zmod2Sign (dotProduct (xy ∘ Sum.inr) (z ∘ Sum.inr)))
    ring
  have heq' :
      (2 : ℝ)⁻¹ ^ Fintype.card ι * (2 : ℝ)⁻¹ ^ Fintype.card κ *
          ((∑ x : ι → ZMod 2, F x * zmod2Sign (dotProduct x (z ∘ Sum.inl))) *
            (∑ y : κ → ZMod 2, G y * zmod2Sign (dotProduct y (z ∘ Sum.inr)))) =
        ((2 : ℝ)⁻¹ ^ Fintype.card ι *
            ∑ x : ι → ZMod 2, F x * zmod2Sign (dotProduct x (z ∘ Sum.inl))) *
          ((2 : ℝ)⁻¹ ^ Fintype.card κ *
            ∑ y : κ → ZMod 2, G y * zmod2Sign (dotProduct y (z ∘ Sum.inr))) := by ring
  convert heq' using 1
  congr 1
  convert heq

/-- **Claim (`claim:fourier_direct_sum`)**: For any `F : (ι → ZMod 2) → ℝ` and
`G : (κ → ZMod 2) → ℝ`, `‖(F ⊗ G)^‖_∞ = ‖F̂‖_∞ · ‖Ĝ‖_∞`. -/
theorem fourierInfNorm_outerProd [Fintype ι] [Fintype κ]
    (F : (ι → ZMod 2) → ℝ) (G : (κ → ZMod 2) → ℝ) :
    fourierInfNorm (outerProd F G) = fourierInfNorm F * fourierInfNorm G := by
  apply le_antisymm
  · rw [fourierInfNorm_le_iff]
    intro z
    rw [fourierTransform_outerProd, abs_mul]
    exact mul_le_mul (abs_fourierTransform_le_fourierInfNorm F _)
      (abs_fourierTransform_le_fourierInfNorm G _) (abs_nonneg _) (fourierInfNorm_nonneg F)
  · obtain ⟨z₁, hz₁⟩ := exists_abs_fourierTransform_eq_fourierInfNorm F
    obtain ⟨z₂, hz₂⟩ := exists_abs_fourierTransform_eq_fourierInfNorm G
    rw [← hz₁, ← hz₂, ← abs_mul]
    have h := abs_fourierTransform_le_fourierInfNorm (outerProd F G) (Sum.elim z₁ z₂)
    rw [fourierTransform_outerProd] at h
    simpa [Function.comp_def] using h

/-- Fourier transform of a `k`-fold outer product factors as a product over `Fin k`. -/
theorem fourierTransform_outerProdPow [Fintype ι] (k : ℕ) (F : (ι → ZMod 2) → ℝ)
    (z : Fin k × ι → ZMod 2) :
    fourierTransform (outerProdPow k F) z =
      ∏ i : Fin k, fourierTransform F (fun j => z (i, j)) := by
  classical
  simp only [fourierTransform, outerProdPow, Fintype.card_prod, Fintype.card_fin]
  have hpow : (2 : ℝ)⁻¹ ^ (k * Fintype.card ι) = ∏ _i : Fin k, (2 : ℝ)⁻¹ ^ Fintype.card ι := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hpow, Finset.prod_mul_distrib]
  congr 1
  have hsum :
      (∑ x : Fin k × ι → ZMod 2,
          (∏ i : Fin k, F fun j => x (i, j)) * zmod2Sign (dotProduct x z)) =
        ∑ xs : Fin k → (ι → ZMod 2),
          ∏ i : Fin k, (F (xs i) * zmod2Sign (dotProduct (xs i) (fun j => z (i, j)))) := by
    refine Fintype.sum_equiv (Equiv.curry (Fin k) ι (ZMod 2)) _ _ fun x => ?_
    have hdot : dotProduct x z =
        ∑ i : Fin k, dotProduct (fun j => x (i, j)) (fun j => z (i, j)) := by
      simp [dotProduct, Fintype.sum_prod_type]
    rw [hdot, zmod2Sign_sum, ← Finset.prod_mul_distrib]
    rfl
  have hprod :
      (∑ xs : Fin k → (ι → ZMod 2),
          ∏ i : Fin k, (F (xs i) * zmod2Sign (dotProduct (xs i) fun j => z (i, j)))) =
        ∏ i : Fin k, ∑ v : ι → ZMod 2, F v * zmod2Sign (dotProduct v fun j => z (i, j)) :=
    (Fintype.prod_sum fun (i : Fin k) (v : ι → ZMod 2) =>
      F v * zmod2Sign (dotProduct v fun j => z (i, j))).symm
  convert hsum.trans hprod

/-- `k`-fold version of `claim:fourier_direct_sum`: `‖(F^{⊗ k})^‖_∞ = (‖F̂‖_∞)^k`. -/
theorem fourierInfNorm_outerProdPow [Fintype ι] (k : ℕ) (F : (ι → ZMod 2) → ℝ) :
    fourierInfNorm (outerProdPow k F) = (fourierInfNorm F) ^ k := by
  apply le_antisymm
  · rw [fourierInfNorm_le_iff]
    intro z
    rw [fourierTransform_outerProdPow, Finset.abs_prod]
    calc
      ∏ i : Fin k, |fourierTransform F fun j => z (i, j)|
        ≤ ∏ _i : Fin k, fourierInfNorm F :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            (fun i _ => abs_fourierTransform_le_fourierInfNorm F _)
      _ = (fourierInfNorm F) ^ k := by simp
  · obtain ⟨z₀, hz₀⟩ := exists_abs_fourierTransform_eq_fourierInfNorm F
    rw [← hz₀]
    have h := abs_fourierTransform_le_fourierInfNorm (outerProdPow k F) (fun p => z₀ p.2)
    rw [fourierTransform_outerProdPow, Finset.abs_prod] at h
    simpa using h

end Fourier

/-! ### Bias, Discrepancy, and Fourier Characterization -/

private theorem finite_affineSubspace {ι : Type*} [Finite ι] :
    Finite (AffineSubspace (ZMod 2) (ι → ZMod 2)) :=
  Finite.of_injective (fun S : AffineSubspace (ZMod 2) (ι → ZMod 2) => (S : Set (ι → ZMod 2)))
    SetLike.coe_injective

section Discrepancy

variable {ι : Type*} [Fintype ι]

/-- Codimension-1 affine hyperplanes `𝒪_n`: `{x | a ⬝ᵥ x = b}` with `a ≠ 0`. -/
@[expose] def IsCodimOne (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) : Prop :=
  ∃ (a : ι → ZMod 2) (b : ZMod 2), a ≠ 0 ∧ S = ParityTree.parityHyperplane a b

/-- Bias of `f` under `μ` on an affine subspace `S`:
`bias(f, μ, S) = |∑_{x ∈ S} (-1)^{f(x)} μ(x)|`. -/
noncomputable def bias (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2))
    (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ := Classical.propDecidable
  |∑ x : ι → ZMod 2, if x ∈ S then signBool (f x) * (μ x).toReal else 0|

theorem bias_eq [DecidableEq ι] (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2))
    (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) [DecidablePred (· ∈ S)] :
    bias f μ S = |∑ x : ι → ZMod 2, if x ∈ S then signBool (f x) * (μ x).toReal else 0| := by
  unfold bias
  exact congrArg abs (Finset.sum_congr (by ext; simp) fun x _ => by split_ifs <;> rfl)

/-- Maximum bias over all affine subspaces `S ∈ 𝒮_n`. -/
noncomputable def maxBias (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) : ℝ :=
  sSup (Set.range (bias f μ))

/-- Maximum bias over codimension-1 affine hyperplanes `S ∈ 𝒪_n`. -/
noncomputable def maxCodimOneBias (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) : ℝ :=
  sSup {r : ℝ | ∃ S, IsCodimOne S ∧ bias f μ S = r}

/-- Distributional parity discrepancy `disc(f, μ) = -log₂(max_{S ∈ 𝒮_n} bias(f, μ, S))`. -/
noncomputable def discDist (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) : ℝ :=
  -Real.logb 2 (maxBias f μ)

/-- Distribution-free parity discrepancy `disc(f) = sup_μ disc(f, μ)`. -/
noncomputable def disc (f : (ι → ZMod 2) → Bool) : ℝ :=
  sSup (Set.range (discDist f))

/-- Associated real-valued function `F_μ(x) = (-1)^{f(x)} · μ(x) · 2^{|ι|}`. -/
noncomputable def associatedFunc (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    (ι → ZMod 2) → ℝ :=
  fun x => signBool (f x) * (μ x).toReal * (2 : ℝ) ^ Fintype.card ι

theorem fourierTransform_associatedFunc [DecidableEq ι] (f : (ι → ZMod 2) → Bool)
    (μ : PMF (ι → ZMod 2)) (z : ι → ZMod 2) :
    fourierTransform (associatedFunc f μ) z =
      ∑ x : ι → ZMod 2, signBool (f x) * (μ x).toReal * zmod2Sign (dotProduct x z) := by
  classical
  simp only [fourierTransform_eq, associatedFunc]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hcancel : (2 : ℝ)⁻¹ ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι = 1 := by
    rw [← mul_pow]; norm_num
  calc
    (2 : ℝ)⁻¹ ^ Fintype.card ι *
        (signBool (f x) * (μ x).toReal * (2 : ℝ) ^ Fintype.card ι * zmod2Sign (dotProduct x z))
      = ((2 : ℝ)⁻¹ ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι) *
          (signBool (f x) * (μ x).toReal * zmod2Sign (dotProduct x z)) := by ring
    _ = signBool (f x) * (μ x).toReal * zmod2Sign (dotProduct x z) := by rw [hcancel, one_mul]

theorem bias_nonneg (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2))
    (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) : 0 ≤ bias f μ S :=
  abs_nonneg _

theorem bias_le_one (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2))
    (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) : bias f μ S ≤ 1 := by
  classical
  rw [bias_eq]
  calc
    |∑ x : ι → ZMod 2, if x ∈ S then signBool (f x) * (μ x).toReal else 0|
      ≤ ∑ x : ι → ZMod 2, |if x ∈ S then signBool (f x) * (μ x).toReal else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ι → ZMod 2, (μ x).toReal := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs
        · rw [abs_mul, abs_signBool, one_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        · simp [ENNReal.toReal_nonneg]
    _ = 1 := PMF.sum_toReal μ

theorem bias_le_maxBias (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2))
    (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) : bias f μ S ≤ maxBias f μ := by
  have : Finite (AffineSubspace (ZMod 2) (ι → ZMod 2)) := finite_affineSubspace
  exact le_csSup (Set.finite_range _).bddAbove ⟨S, rfl⟩

theorem exists_bias_eq_maxBias (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2), bias f μ S = maxBias f μ := by
  have : Finite (AffineSubspace (ZMod 2) (ι → ZMod 2)) := finite_affineSubspace
  let _ : Fintype (AffineSubspace (ZMod 2) (ι → ZMod 2)) := Fintype.ofFinite _
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image Finset.univ (bias f μ) ⟨⊤, Finset.mem_univ ⊤⟩
  refine ⟨S, le_antisymm (bias_le_maxBias f μ S) ?_⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨T, rfl⟩
  exact hS T (Finset.mem_univ T)

theorem maxBias_le_one (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    maxBias f μ ≤ 1 := by
  obtain ⟨S, hS⟩ := exists_bias_eq_maxBias f μ
  exact hS ▸ bias_le_one f μ S

theorem maxBias_ge_inv_two_pow (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    (2 : ℝ)⁻¹ ^ Fintype.card ι ≤ maxBias f μ := by
  classical
  have hsum : ∑ x : ι → ZMod 2, (μ x).toReal = 1 := PMF.sum_toReal μ
  have hex : ∃ x : ι → ZMod 2, (2 : ℝ)⁻¹ ^ Fintype.card ι ≤ (μ x).toReal := by
    by_contra! hlt
    have hlt' : ∑ x : ι → ZMod 2, (μ x).toReal <
        ∑ _x : ι → ZMod 2, (2 : ℝ)⁻¹ ^ Fintype.card ι :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => hlt x
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt'
    have hcard : (Fintype.card (ι → ZMod 2) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
      simp [ZMod.card]
    rw [hcard, ← mul_pow] at hlt'
    norm_num at hlt'
  obtain ⟨x₀, hx₀⟩ := hex
  let S₀ : AffineSubspace (ZMod 2) (ι → ZMod 2) := AffineSubspace.mk' x₀ ⊥
  have hmem : ∀ x, x ∈ S₀ ↔ x = x₀ := fun x => by
    simp [S₀, AffineSubspace.mem_mk', sub_eq_zero]
  have hbias : bias f μ S₀ = (μ x₀).toReal := by
    simp only [bias]
    have hsum' :
        (∑ x : ι → ZMod 2, if x ∈ S₀ then signBool (f x) * (μ x).toReal else 0) =
          signBool (f x₀) * (μ x₀).toReal := by
      rw [Finset.sum_eq_single x₀]
      · simp [hmem]
      · intro x _ hne
        simp [hmem, hne]
      · intro hx
        exact (hx (Finset.mem_univ x₀)).elim
    rw [hsum', abs_mul, abs_signBool, one_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hx₀.trans (hbias ▸ bias_le_maxBias f μ S₀)

theorem maxBias_pos (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    0 < maxBias f μ :=
  lt_of_lt_of_le (by positivity) (maxBias_ge_inv_two_pow f μ)

theorem discDist_nonneg (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    0 ≤ discDist f μ := by
  simp only [discDist, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (maxBias_pos f μ).le (maxBias_le_one f μ)

theorem discDist_le_card (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    discDist f μ ≤ (Fintype.card ι : ℝ) := by
  simp only [discDist]
  have hlog : Real.logb 2 ((2 : ℝ)⁻¹ ^ Fintype.card ι) ≤ Real.logb 2 (maxBias f μ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (maxBias_ge_inv_two_pow f μ)
  have hval : Real.logb 2 ((2 : ℝ)⁻¹ ^ Fintype.card ι) = -(Fintype.card ι : ℝ) := by
    rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    ring
  linarith

theorem discDist_le_disc (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    discDist f μ ≤ disc f := by
  apply le_csSup
  · refine ⟨(Fintype.card ι : ℝ), ?_⟩
    rintro _ ⟨ν, rfl⟩
    exact discDist_le_card f ν
  · exact ⟨μ, rfl⟩

theorem disc_nonneg (f : (ι → ZMod 2) → Bool) : 0 ≤ disc f :=
  (discDist_nonneg f (uniformDist ι)).trans (discDist_le_disc f (uniformDist ι))

theorem disc_le_card (f : (ι → ZMod 2) → Bool) : disc f ≤ (Fintype.card ι : ℝ) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨ν, rfl⟩
  exact discDist_le_card f ν

theorem discDist_eq (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    discDist f μ = -Real.logb 2 (maxBias f μ) := by rfl

theorem disc_le_iff (f : (ι → ZMod 2) → Bool) {b : ℝ} :
    disc f ≤ b ↔ ∀ μ : PMF (ι → ZMod 2), discDist f μ ≤ b := by
  constructor
  · intro hb μ; exact (discDist_le_disc f μ).trans hb
  · intro h
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨μ, rfl⟩
    exact h μ

theorem bias_le_maxCodimOneBias (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2))
    {S : AffineSubspace (ZMod 2) (ι → ZMod 2)} (hS : IsCodimOne S) :
    bias f μ S ≤ maxCodimOneBias f μ := by
  have : Finite (AffineSubspace (ZMod 2) (ι → ZMod 2)) := finite_affineSubspace
  have hfin : {r : ℝ | ∃ S, IsCodimOne S ∧ bias f μ S = r}.Finite :=
    (Set.finite_range (bias f μ)).subset fun r ⟨S, _, h⟩ => ⟨S, h⟩
  exact le_csSup hfin.bddAbove ⟨S, hS, rfl⟩

theorem maxCodimOneBias_le_maxBias [Nonempty ι] (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    maxCodimOneBias f μ ≤ maxBias f μ := by
  classical
  have i₀ : ι := Classical.arbitrary ι
  have hne : {r : ℝ | ∃ S, IsCodimOne S ∧ bias f μ S = r}.Nonempty := by
    refine ⟨bias f μ (ParityTree.parityHyperplane (Pi.single i₀ 1) 0),
      ParityTree.parityHyperplane (Pi.single i₀ 1) 0,
      ⟨Pi.single i₀ 1, 0, ?_, rfl⟩, rfl⟩
    intro h0
    have := congr_fun h0 i₀
    simp at this
  apply csSup_le hne
  rintro r ⟨S, _, rfl⟩
  exact bias_le_maxBias f μ S

theorem maxCodimOneBias_le_iff [Nonempty ι] {f : (ι → ZMod 2) → Bool} {μ : PMF (ι → ZMod 2)}
    {b : ℝ} :
    maxCodimOneBias f μ ≤ b ↔ ∀ S, IsCodimOne S → bias f μ S ≤ b := by
  classical
  have i₀ : ι := Classical.arbitrary ι
  have hne : {r : ℝ | ∃ S, IsCodimOne S ∧ bias f μ S = r}.Nonempty := by
    refine ⟨bias f μ (ParityTree.parityHyperplane (Pi.single i₀ 1) 0),
      ParityTree.parityHyperplane (Pi.single i₀ 1) 0,
      ⟨Pi.single i₀ 1, 0, fun h0 => by have := congr_fun h0 i₀; simp at this, rfl⟩, rfl⟩
  constructor
  · intro h S hS; exact (bias_le_maxCodimOneBias f μ hS).trans h
  · intro h
    apply csSup_le hne
    rintro _ ⟨S, hS, rfl⟩
    exact h S hS

/-- **Lemma (`lemma:pR_vs_disc`)**: Distributional parity tree complexity is lower bounded by
discrepancy: `D_ε(f, μ) ≥ disc(f, μ) + log₂(1 - 2ε)` for `ε ∈ [0, 1/2)`. -/
theorem distComplexity_ge_discDist_add_logb {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    discDist f μ + Real.logb 2 (1 - 2 * ε) ≤ (distComplexity ε f μ : ℝ) := by
  classical
  obtain ⟨T, hTerr, hTd⟩ := exists_errProb_le_depth_eq_distComplexity hε0 f μ
  -- Correlation identity: 1 - 2 * errProb ≤ ∑_{(S, b) ∈ leafSubspaces} bias(f, μ, S)
  have hcorr : 1 - 2 * T.errProb μ f ≤
      (T.leafSubspaces.map fun p => bias f μ p.1).sum := by
    have hpt :
        1 - 2 * T.errProb μ f =
          ∑ x : ι → ZMod 2, (μ x).toReal * (signBool (f x) * signBool (T.eval x)) := by
      calc
        1 - 2 * T.errProb μ f
          = (∑ x : ι → ZMod 2, (μ x).toReal) -
              ∑ x : ι → ZMod 2, 2 * ((μ x).toReal * if T.eval x ≠ f x then (1 : ℝ) else 0) := by
              rw [PMF.sum_toReal μ, ParityTree.errProb_eq_sum, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h : T.eval x = f x <;> simp [h]
        _ = ∑ x : ι → ZMod 2, (μ x).toReal * (signBool (f x) * signBool (T.eval x)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              cases hf : f x <;> cases hT : T.eval x <;> simp [signBool] <;> ring
    rw [hpt]
    have hsplit :
        ∑ x : ι → ZMod 2, (μ x).toReal * (signBool (f x) * signBool (T.eval x)) =
          (T.leafSubspaces.map fun p =>
            signBool p.2 *
              ∑ x : ι → ZMod 2, if x ∈ p.1 then signBool (f x) * (μ x).toReal else 0).sum := by
      have hx : ∀ x : ι → ZMod 2,
          (μ x).toReal * (signBool (f x) * signBool (T.eval x)) =
            (T.leafSubspaces.map fun p =>
              if x ∈ p.1 then signBool p.2 * (signBool (f x) * (μ x).toReal) else 0).sum := by
        intro x
        have h := T.sum_leafSubspaces_indicator x
          (fun b => signBool b * (signBool (f x) * (μ x).toReal))
        convert h.symm using 1
        ring
      simp_rw [hx]
      clear hpt hx hTerr hTd
      induction T.leafSubspaces with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        rw [ih, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
    rw [hsplit]
    clear hpt hsplit hTerr hTd
    induction T.leafSubspaces with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      have hle : signBool p.2 *
          (∑ x : ι → ZMod 2, if x ∈ p.1 then signBool (f x) * (μ x).toReal else 0) ≤
          bias f μ p.1 := by
        calc
          signBool p.2 *
              (∑ x : ι → ZMod 2, if x ∈ p.1 then signBool (f x) * (μ x).toReal else 0)
            ≤ |signBool p.2 *
                (∑ x : ι → ZMod 2, if x ∈ p.1 then signBool (f x) * (μ x).toReal else 0)| :=
              le_abs_self _
          _ = bias f μ p.1 := by rw [abs_mul, abs_signBool, one_mul]; rfl
      linarith
  have hsum_le : (T.leafSubspaces.map fun p => bias f μ p.1).sum ≤
      (2 : ℝ) ^ T.depth * maxBias f μ := by
    have hlen :
        (T.leafSubspaces.map fun p => bias f μ p.1).sum ≤
          (T.leafSubspaces.length : ℝ) * maxBias f μ := by
      have haux : ∀ L : List (AffineSubspace (ZMod 2) (ι → ZMod 2) × Bool),
          (L.map fun p => bias f μ p.1).sum ≤ (L.length : ℝ) * maxBias f μ := by
        intro L
        induction L with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [bias_le_maxBias f μ p.1]
      exact haux T.leafSubspaces
    have hcnt : (T.leafSubspaces.length : ℝ) ≤ (2 : ℝ) ^ T.depth := by
      rw [T.length_leafSubspaces]
      exact_mod_cast T.leafCount_le_two_pow_depth
    exact hlen.trans (mul_le_mul_of_nonneg_right hcnt (maxBias_pos f μ).le)
  have hbound : 1 - 2 * ε ≤ (2 : ℝ) ^ T.depth * maxBias f μ := by
    linarith
  have h12pos : 0 < 1 - 2 * ε := by linarith
  have hlog : Real.logb 2 (1 - 2 * ε) ≤ Real.logb 2 ((2 : ℝ) ^ T.depth * maxBias f μ) :=
    Real.logb_le_logb_of_le (by norm_num) h12pos hbound
  rw [Real.logb_mul (by positivity) (maxBias_pos f μ).ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, hTd] at hlog
  simp only [discDist]
  linarith

/-- Orthogonal complement `D^⊥ = {z | ∀ v ∈ D, z ⬝ᵥ v = 0}` under the standard `ZMod 2` pairing. -/
private def dotOrth (D : Submodule (ZMod 2) (ι → ZMod 2)) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {z | ∀ v ∈ D, dotProduct z v = 0}
  add_mem' ha hb v hv := by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' c _ ha v hv := by rw [smul_dotProduct, ha v hv, smul_zero]

private theorem card_mul_card_dotOrth (D : Submodule (ZMod 2) (ι → ZMod 2)) :
    Nat.card D * Nat.card (dotOrth D) = 2 ^ Fintype.card ι := by
  classical
  let φ : (ι → ZMod 2) →ₗ[ZMod 2] (D →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun z =>
        { toFun := fun v => dotProduct z v.1
          map_add' := fun u v => dotProduct_add z u.1 v.1
          map_smul' := fun c u => by simp [dotProduct_smul] }
      map_add' := fun z₁ z₂ => by
        ext v; exact add_dotProduct z₁ z₂ v.1
      map_smul' := fun c z => by
        ext v; simp [smul_dotProduct] }
  have hker : LinearMap.ker φ = dotOrth D := by
    ext z
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, Subtype.forall, dotOrth,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    rfl
  have hsurj : Function.Surjective φ := by
    intro ψ
    obtain ⟨Ψ, hΨ⟩ := ψ.exists_extend (p := D)
    refine ⟨fun i => Ψ (Pi.single i 1), ?_⟩
    ext ⟨v, hv⟩
    have hv_sum : v = ∑ i : ι, v i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    change dotProduct (fun i => Ψ (Pi.single i 1)) v = ψ ⟨v, hv⟩
    calc
      dotProduct (fun i => Ψ (Pi.single i 1)) v
        = ∑ i : ι, v i * Ψ (Pi.single i 1) := by
            simp only [dotProduct]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = Ψ (∑ i : ι, v i • Pi.single i (1 : ZMod 2)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => by simp
      _ = Ψ v := by rw [← hv_sum]
      _ = ψ ⟨v, hv⟩ := by
            have := congr_arg (fun f => f ⟨v, hv⟩) hΨ
            simpa using this
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrn
  have hD : Nat.card D = 2 ^ Module.finrank (ZMod 2) D := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod 2) (V := D)
  have hDp : Nat.card (dotOrth D) = 2 ^ Module.finrank (ZMod 2) (dotOrth D) := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using
      Module.card_eq_pow_finrank (K := ZMod 2) (V := dotOrth D)
  rw [hD, hDp, ← pow_add, hrn]

/-- Upper half of `lemma:disc_characterisation` (valid for all `ι`, including `n = 0`):
`max_{S ∈ 𝒮_n} bias(f, μ, S) ≤ ‖\widehat{F_μ}‖_∞`. -/
theorem maxBias_le_fourierInfNorm (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    maxBias f μ ≤ fourierInfNorm (associatedFunc f μ) := by
  classical
  obtain ⟨S, hS⟩ := exists_bias_eq_maxBias f μ
  rw [← hS]
  by_cases hne : (S : Set (ι → ZMod 2)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    set D : Submodule (ZMod 2) (ι → ZMod 2) := S.direction
    have hmem : ∀ x, x ∈ S ↔ x - x₀ ∈ D := fun x => by
      constructor
      · intro hx
        exact AffineSubspace.vsub_mem_direction hx hx₀
      · intro hx
        have h := AffineSubspace.vadd_mem_of_mem_direction hx hx₀
        simpa using h
    have hsum_char : ∀ z : ι → ZMod 2,
        (∑ x : ι → ZMod 2, if x ∈ S then zmod2Sign (dotProduct z x) else 0) =
          if z ∈ dotOrth D then zmod2Sign (dotProduct z x₀) * (Nat.card D : ℝ) else 0 := by
      intro z
      have hshift :
          (∑ x : ι → ZMod 2, if x ∈ S then zmod2Sign (dotProduct z x) else 0) =
            zmod2Sign (dotProduct z x₀) *
              ∑ v : ι → ZMod 2, if v ∈ D then zmod2Sign (dotProduct z v) else 0 := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight x₀) _ _ fun x => ?_
        change (if x ∈ S then zmod2Sign (dotProduct z x) else 0) =
          zmod2Sign (dotProduct z x₀) *
            if x - x₀ ∈ D then zmod2Sign (dotProduct z (x - x₀)) else 0
        rw [hmem]
        split_ifs
        · have hx : x = x₀ + (x - x₀) := by abel
          conv_lhs => rw [hx, dotProduct_add, zmod2Sign_add]
        · ring
      rw [hshift, sum_zmod2Sign_submodule]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 h1).elim
      · exact (h1 h2).elim
      · simp
    have hphi :
        (∑ x : ι → ZMod 2, if x ∈ S then signBool (f x) * (μ x).toReal else 0) =
          (2 : ℝ)⁻¹ ^ Fintype.card ι *
            ∑ z : ι → ZMod 2,
              if z ∈ dotOrth D then
                fourierTransform (associatedFunc f μ) z *
                  (zmod2Sign (dotProduct z x₀) * (Nat.card D : ℝ))
              else 0 := by
      have hinv :
          (∑ x : ι → ZMod 2, if x ∈ S then signBool (f x) * (μ x).toReal else 0) =
            (2 : ℝ)⁻¹ ^ Fintype.card ι *
              ∑ x : ι → ZMod 2,
                if x ∈ S then associatedFunc f μ x else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · simp only [associatedFunc]
          have hcancel : (2 : ℝ)⁻¹ ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι = 1 := by
            rw [← mul_pow]; norm_num
          calc
            signBool (f x) * (μ x).toReal
              = ((2 : ℝ)⁻¹ ^ Fintype.card ι * (2 : ℝ) ^ Fintype.card ι) *
                  (signBool (f x) * (μ x).toReal) := by rw [hcancel, one_mul]
            _ = (2 : ℝ)⁻¹ ^ Fintype.card ι *
                  (signBool (f x) * (μ x).toReal * (2 : ℝ) ^ Fintype.card ι) := by ring
        · ring
      rw [hinv]
      congr 1
      calc
        ∑ x : ι → ZMod 2, (if x ∈ S then associatedFunc f μ x else 0)
          = ∑ x : ι → ZMod 2, ∑ z : ι → ZMod 2,
              if x ∈ S then fourierTransform (associatedFunc f μ) z * zmod2Sign (dotProduct z x)
              else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs
              · exact (fourier_inversion (associatedFunc f μ) x).symm
              · simp
        _ = ∑ z : ι → ZMod 2, fourierTransform (associatedFunc f μ) z *
              ∑ x : ι → ZMod 2, if x ∈ S then zmod2Sign (dotProduct z x) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> ring
        _ = ∑ z : ι → ZMod 2,
              if z ∈ dotOrth D then
                fourierTransform (associatedFunc f μ) z *
                  (zmod2Sign (dotProduct z x₀) * (Nat.card D : ℝ))
              else 0 := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [hsum_char z]
              split_ifs <;> ring
    simp only [bias]
    rw [hphi, abs_mul, abs_of_nonneg (by positivity)]
    calc
      (2 : ℝ)⁻¹ ^ Fintype.card ι *
          |∑ z : ι → ZMod 2,
            if z ∈ dotOrth D then
              fourierTransform (associatedFunc f μ) z *
                (zmod2Sign (dotProduct z x₀) * (Nat.card D : ℝ))
            else 0|
        ≤ (2 : ℝ)⁻¹ ^ Fintype.card ι *
            ∑ z : ι → ZMod 2,
              |if z ∈ dotOrth D then
                fourierTransform (associatedFunc f μ) z *
                  (zmod2Sign (dotProduct z x₀) * (Nat.card D : ℝ))
              else 0| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ Fintype.card ι *
            ∑ z ∈ Finset.univ.filter (fun z : ι → ZMod 2 => z ∈ dotOrth D),
              (fourierInfNorm (associatedFunc f μ) * (Nat.card D : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun z _ => ?_
          split_ifs
          · have hcast : |(Nat.card D : ℝ)| = (Nat.card D : ℝ) :=
              abs_of_nonneg (Nat.cast_nonneg _)
            rw [abs_mul, abs_mul, abs_zmod2Sign, one_mul, hcast]
            exact mul_le_mul_of_nonneg_right
              (abs_fourierTransform_le_fourierInfNorm _ z) (Nat.cast_nonneg _)
          · simp
      _ = (2 : ℝ)⁻¹ ^ Fintype.card ι *
            ((Nat.card (dotOrth D) : ℝ) * (Nat.card D : ℝ)) *
              fourierInfNorm (associatedFunc f μ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun z : ι → ZMod 2 => z ∈ dotOrth D)).card =
              Nat.card (dotOrth D) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hcard]
          ring
      _ = fourierInfNorm (associatedFunc f μ) := by
          have hprod : (Nat.card (dotOrth D) : ℝ) * (Nat.card D : ℝ) =
              (2 : ℝ) ^ Fintype.card ι := by
            rw [mul_comm]
            exact_mod_cast card_mul_card_dotOrth D
          rw [hprod, ← mul_pow]
          norm_num
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : bias f μ S = 0 := by
      simp only [bias]
      have hmem : ∀ x : ι → ZMod 2, x ∉ S := fun x hx => by
        have : x ∈ (∅ : Set (ι → ZMod 2)) := hne ▸ hx
        exact this
      simp [hmem]
    rw [h0]
    exact fourierInfNorm_nonneg _

/-- Lower half of `lemma:disc_characterisation` over codimension-1 hyperplanes (`n ≥ 1`):
`‖\widehat{F_μ}‖_∞ ≤ 2 · max_{S ∈ 𝒪_n} bias(f, μ, S)`. -/
theorem fourierInfNorm_le_two_mul_maxCodimOneBias [Nonempty ι]
    (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    fourierInfNorm (associatedFunc f μ) ≤ 2 * maxCodimOneBias f μ := by
  classical
  obtain ⟨y, hy⟩ := exists_abs_fourierTransform_eq_fourierInfNorm (associatedFunc f μ)
  rw [← hy, fourierTransform_associatedFunc]
  by_cases hy0 : y = 0
  · -- Split `ι → ZMod 2` along any nonzero coordinate vector `a = e_{i₀}`
    have i₀ : ι := Classical.arbitrary ι
    let a : ι → ZMod 2 := Pi.single i₀ 1
    have ha : a ≠ 0 := fun h0 => by
      have := congr_fun h0 i₀
      simp [a] at this
    have hsplit :
        (∑ x : ι → ZMod 2, signBool (f x) * (μ x).toReal * zmod2Sign (dotProduct x y)) =
          (∑ x : ι → ZMod 2,
              if x ∈ ParityTree.parityHyperplane a 0 then
                signBool (f x) * (μ x).toReal else 0) +
          (∑ x : ι → ZMod 2,
              if x ∈ ParityTree.parityHyperplane a 1 then
                signBool (f x) * (μ x).toReal else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hy0, dotProduct_zero, zmod2Sign_zero, mul_one]
      rcases zmod2_eq_zero_or_one (dotProduct a x) with h | h <;>
        simp [ParityTree.mem_parityHyperplane, h]
    rw [hsplit]
    have h0 := bias_le_maxCodimOneBias f μ (S := ParityTree.parityHyperplane a 0) ⟨a, 0, ha, rfl⟩
    have h1 := bias_le_maxCodimOneBias f μ (S := ParityTree.parityHyperplane a 1) ⟨a, 1, ha, rfl⟩
    calc
      |(∑ x : ι → ZMod 2,
            if x ∈ ParityTree.parityHyperplane a 0 then signBool (f x) * (μ x).toReal else 0) +
          (∑ x : ι → ZMod 2,
            if x ∈ ParityTree.parityHyperplane a 1 then signBool (f x) * (μ x).toReal else 0)|
        ≤ bias f μ (ParityTree.parityHyperplane a 0) +
            bias f μ (ParityTree.parityHyperplane a 1) := abs_add_le _ _
      _ ≤ 2 * maxCodimOneBias f μ := by linarith
  · have hsplit :
        (∑ x : ι → ZMod 2, signBool (f x) * (μ x).toReal * zmod2Sign (dotProduct x y)) =
          (∑ x : ι → ZMod 2,
              if x ∈ ParityTree.parityHyperplane y 0 then
                signBool (f x) * (μ x).toReal else 0) -
          (∑ x : ι → ZMod 2,
              if x ∈ ParityTree.parityHyperplane y 1 then
                signBool (f x) * (μ x).toReal else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dotProduct_comm x y]
      rcases zmod2_eq_zero_or_one (dotProduct y x) with h | h <;>
        simp [ParityTree.mem_parityHyperplane, h]
    rw [hsplit]
    have h0 := bias_le_maxCodimOneBias f μ (S := ParityTree.parityHyperplane y 0) ⟨y, 0, hy0, rfl⟩
    have h1 := bias_le_maxCodimOneBias f μ (S := ParityTree.parityHyperplane y 1) ⟨y, 1, hy0, rfl⟩
    calc
      |(∑ x : ι → ZMod 2,
            if x ∈ ParityTree.parityHyperplane y 0 then signBool (f x) * (μ x).toReal else 0) -
          (∑ x : ι → ZMod 2,
            if x ∈ ParityTree.parityHyperplane y 1 then signBool (f x) * (μ x).toReal else 0)|
        ≤ bias f μ (ParityTree.parityHyperplane y 0) +
            bias f μ (ParityTree.parityHyperplane y 1) := abs_sub _ _
      _ ≤ 2 * maxCodimOneBias f μ := by linarith

/-- Variant of the lower half of `lemma:disc_characterisation` over all affine subspaces `𝒮_n`
(valid for all `ι`, including `n = 0`): `‖\widehat{F_μ}‖_∞ ≤ 2 · max_{S ∈ 𝒮_n} bias(f, μ, S)`. -/
theorem fourierInfNorm_le_two_mul_maxBias (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    fourierInfNorm (associatedFunc f μ) ≤ 2 * maxBias f μ := by
  by_cases hne : Nonempty ι
  · exact (fourierInfNorm_le_two_mul_maxCodimOneBias f μ).trans
      (mul_le_mul_of_nonneg_left (maxCodimOneBias_le_maxBias f μ) (by norm_num))
  · classical
    obtain ⟨y, hy⟩ := exists_abs_fourierTransform_eq_fourierInfNorm (associatedFunc f μ)
    rw [← hy, fourierTransform_associatedFunc]
    have hy0 : y = 0 := by ext i; exact (hne ⟨i⟩).elim
    have heq :
        |∑ x : ι → ZMod 2, signBool (f x) * (μ x).toReal * zmod2Sign (dotProduct x y)| =
          bias f μ ⊤ := by
      simp [bias, hy0]
    rw [heq]
    linarith [bias_le_maxBias f μ ⊤, bias_nonneg f μ ⊤]

/-- **Lemma (`lemma:disc_characterisation`)**: For every `f : (ι → ZMod 2) → Bool` (`[Nonempty ι]`)
and distribution `μ`:
`max_{S ∈ 𝒪_n} bias(f, μ, S) ≤ max_{S ∈ 𝒮_n} bias(f, μ, S) ≤ ‖\widehat{F_μ}‖_∞ ≤
  2 · max_{S ∈ 𝒪_n} bias(f, μ, S)`. -/
theorem disc_characterisation [Nonempty ι] (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    maxCodimOneBias f μ ≤ maxBias f μ ∧
      maxBias f μ ≤ fourierInfNorm (associatedFunc f μ) ∧
      fourierInfNorm (associatedFunc f μ) ≤ 2 * maxCodimOneBias f μ :=
  ⟨maxCodimOneBias_le_maxBias f μ,
    maxBias_le_fourierInfNorm f μ,
    fourierInfNorm_le_two_mul_maxCodimOneBias f μ⟩

/-- The associated function of `(f^{⊕ k}, μ^k)` is the `k`-fold outer product of `F_μ`. -/
theorem associatedFunc_xorFun_prodPowDist (k : ℕ) (f : (ι → ZMod 2) → Bool)
    (μ : PMF (ι → ZMod 2)) :
    associatedFunc (xorFun k f) (prodPowDist k μ) = outerProdPow k (associatedFunc f μ) := by
  ext x
  simp only [associatedFunc, outerProdPow, signBool_xorFun, prodPowDist_apply_toReal,
    Fintype.card_prod, Fintype.card_fin]
  have hpow : (2 : ℝ) ^ (k * Fintype.card ι) = ∏ _i : Fin k, (2 : ℝ) ^ Fintype.card ι := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- **Lemma (`lemma:direct_sum_disc`)**: Distributional XOR lemma for parity discrepancy:
for every `f : (ι → ZMod 2) → Bool`, distribution `μ`, and `k : ℕ`,
`k · (disc(f, μ) - 1) ≤ disc(f^{⊕ k}, μ^k) ≤ k · disc(f, μ)`. -/
theorem direct_sum_disc (k : ℕ) (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    (k : ℝ) * (discDist f μ - 1) ≤ discDist (xorFun k f) (prodPowDist k μ) ∧
      discDist (xorFun k f) (prodPowDist k μ) ≤ (k : ℝ) * discDist f μ := by
  classical
  constructor
  · -- Lower bound: maxBias(f^{⊕ k}, μ^k) ≤ ‖F̂^{⊗ k}‖_∞ = ‖F̂‖_∞^k ≤ (2 maxBias(f, μ))^k
    have hmb : maxBias (xorFun k f) (prodPowDist k μ) ≤ (2 * maxBias f μ) ^ k := by
      calc
        maxBias (xorFun k f) (prodPowDist k μ)
          ≤ fourierInfNorm (associatedFunc (xorFun k f) (prodPowDist k μ)) :=
            maxBias_le_fourierInfNorm _ _
        _ = (fourierInfNorm (associatedFunc f μ)) ^ k := by
            rw [associatedFunc_xorFun_prodPowDist, fourierInfNorm_outerProdPow]
        _ ≤ (2 * maxBias f μ) ^ k :=
            pow_le_pow_left₀ (fourierInfNorm_nonneg _)
              (fourierInfNorm_le_two_mul_maxBias f μ) k
    have hlog : Real.logb 2 (maxBias (xorFun k f) (prodPowDist k μ)) ≤
        Real.logb 2 ((2 * maxBias f μ) ^ k) :=
      Real.logb_le_logb_of_le (by norm_num) (maxBias_pos _ _) hmb
    rw [Real.logb_pow, Real.logb_mul (by norm_num) (maxBias_pos f μ).ne',
      Real.logb_self_eq_one (by norm_num)] at hlog
    simp only [discDist]
    linarith
  · -- Upper bound: construct the product affine subspace `S^k` from a maximizer `S` for `(f, μ)`
    obtain ⟨S, hS⟩ := exists_bias_eq_maxBias f μ
    let Sk : AffineSubspace (ZMod 2) (Fin k × ι → ZMod 2) :=
      { carrier := {x | ∀ i : Fin k, (fun j => x (i, j)) ∈ S}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h₁ h₂ h₃ i =>
          S.smul_vsub_vadd_mem c (h₁ i) (h₂ i) (h₃ i) }
    have hbias_Sk : bias (xorFun k f) (prodPowDist k μ) Sk = (bias f μ S) ^ k := by
      simp only [bias]
      have hsum :
          (∑ x : Fin k × ι → ZMod 2,
              if x ∈ Sk then signBool (xorFun k f x) * (prodPowDist k μ x).toReal else 0) =
            (∑ x : ι → ZMod 2,
              if x ∈ S then signBool (f x) * (μ x).toReal else 0) ^ k := by
        have heq :
            (∑ x : Fin k × ι → ZMod 2,
                if x ∈ Sk then signBool (xorFun k f x) * (prodPowDist k μ x).toReal else 0) =
              ∑ xs : Fin k → (ι → ZMod 2),
                ∏ i : Fin k, (if xs i ∈ S then signBool (f (xs i)) * (μ (xs i)).toReal else 0) := by
          refine Fintype.sum_equiv (Equiv.curry (Fin k) ι (ZMod 2)) _ _ fun x => ?_
          by_cases hx : x ∈ Sk
          · have hall : ∀ i : Fin k, (fun j => x (i, j)) ∈ S := hx
            simp only [hx, ↓reduceIte, signBool_xorFun, prodPowDist_apply_toReal,
              ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi : Function.curry x i ∈ S := hall i
            change signBool (f fun j => x (i, j)) * (μ fun j => x (i, j)).toReal =
              if Function.curry x i ∈ S then
                signBool (f (Function.curry x i)) * (μ (Function.curry x i)).toReal
              else 0
            simp only [hi, ↓reduceIte]
            rfl
          · simp only [hx, ↓reduceIte]
            have hex : ∃ i : Fin k, (fun j => x (i, j)) ∉ S := by
              by_contra! hall
              exact hx hall
            obtain ⟨i₀, hi₀⟩ := hex
            symm
            refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
            have hi₀' : Function.curry x i₀ ∉ S := hi₀
            change (if Function.curry x i₀ ∈ S then
              signBool (f (Function.curry x i₀)) * (μ (Function.curry x i₀)).toReal else 0) = 0
            simp [hi₀']
        rw [heq, ← Fintype.prod_sum
          (fun (_ : Fin k) (y : ι → ZMod 2) =>
            if y ∈ S then signBool (f y) * (μ y).toReal else 0)]
        simp
      rw [← abs_pow]
      congr 1
      convert hsum
    have hle : (maxBias f μ) ^ k ≤ maxBias (xorFun k f) (prodPowDist k μ) := by
      rw [← hS, ← hbias_Sk]
      exact bias_le_maxBias _ _ Sk
    have hlog : Real.logb 2 ((maxBias f μ) ^ k) ≤
        Real.logb 2 (maxBias (xorFun k f) (prodPowDist k μ)) :=
      Real.logb_le_logb_of_le (by norm_num) (pow_pos (maxBias_pos f μ) k) hle
    rw [Real.logb_pow] at hlog
    simp only [discDist]
    linarith

/-- Helper: if `f` is constant, then `disc f = 0`. -/
theorem disc_eq_zero_of_const {f : (ι → ZMod 2) → Bool} (hconst : ∃ c, ∀ x, f x = c) :
    disc f = 0 := by
  classical
  obtain ⟨c, hc⟩ := hconst
  have hdist : ∀ μ : PMF (ι → ZMod 2), discDist f μ = 0 := by
    intro μ
    have htop : bias f μ ⊤ = 1 := by
      simp only [bias, AffineSubspace.mem_top, ↓reduceIte, hc, ← Finset.mul_sum, PMF.sum_toReal,
        mul_one, abs_signBool]
    have hmb : maxBias f μ = 1 :=
      le_antisymm (maxBias_le_one f μ) (htop ▸ bias_le_maxBias f μ ⊤)
    simp [discDist, hmb]
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨μ, rfl⟩
    rw [hdist μ]
  · exact disc_nonneg f

/-- Helper: for any non-constant `f : (ι → ZMod 2) → Bool` and any `k : ℕ`,
`R_{1/3}(f^k) ≥ k`. -/
theorem randComplexity_directSumFun_ge_of_nonconst {f : (ι → ZMod 2) → Bool}
    (hnc : ∃ x₀ x₁, f x₀ = false ∧ f x₁ = true) (k : ℕ) :
    k ≤ randComplexity (1 / 3) (directSumFun k f) := by
  classical
  obtain ⟨x₀, x₁, hf₀, hf₁⟩ := hnc
  have hxne : x₀ ≠ x₁ := fun h => by rw [h, hf₁] at hf₀; exact Bool.noConfusion hf₀
  -- Balanced 2-point distribution `μ = (1/2) δ_{x₀} + (1/2) δ_{x₁}`
  let μ : PMF (ι → ZMod 2) :=
    (bernoulliZMod2 (1 / 2) (by norm_num)).map fun b => if b = 0 then x₀ else x₁
  have hμ_apply : ∀ y : Bool,
      (∑ x : ι → ZMod 2, if f x = y then (μ x).toReal else 0) = 1 / 2 := by
    intro y
    have hsupp : ∀ x : ι → ZMod 2, (μ x).toReal =
        (if x = x₀ then (1 / 2 : ℝ) else 0) + (if x = x₁ then (1 / 2 : ℝ) else 0) := by
      intro x
      change ((bernoulliZMod2 (1 / 2) (by norm_num)).map
        (fun b => if b = 0 then x₀ else x₁) x).toReal = _
      rw [PMF.map_apply, tsum_fintype,
        show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
      simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide, bernoulliZMod2_zero,
        bernoulliZMod2_one]
      have hhalf : ((1 - (1 / 2 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        congr 1; ext; norm_num
      rw [hhalf]
      by_cases h0 : x = x₀
      · subst h0
        simp [hxne]
      · by_cases h1 : x = x₁
        · subst h1
          simp [Ne.symm hxne]
        · simp [h0, h1]
    simp_rw [hsupp]
    have hsplit :
        (∑ x : ι → ZMod 2,
            if f x = y then
              (if x = x₀ then (1 / 2 : ℝ) else 0) + (if x = x₁ then (1 / 2 : ℝ) else 0)
            else 0) =
          (if f x₀ = y then (1 / 2 : ℝ) else 0) + (if f x₁ = y then (1 / 2 : ℝ) else 0) := by
      have hterm : ∀ x : ι → ZMod 2,
          (if f x = y then
            (if x = x₀ then (1 / 2 : ℝ) else 0) + (if x = x₁ then (1 / 2 : ℝ) else 0)
          else 0) =
            (if x = x₀ then (if f x₀ = y then (1 / 2 : ℝ) else 0) else 0) +
              (if x = x₁ then (if f x₁ = y then (1 / 2 : ℝ) else 0) else 0) := by
        intro x
        by_cases h0 : x = x₀
        · subst h0; simp [hxne]
        · by_cases h1 : x = x₁
          · subst h1; simp [Ne.symm hxne]
          · simp [h0, h1]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, hf₀, hf₁]
    cases y <;> norm_num
  -- Under `μ^k`, every target output `y : Fin k → Bool` has probability `2^{-k}`
  have hprob_y : ∀ y : Fin k → Bool,
      (∑ x : Fin k × ι → ZMod 2,
          if directSumFun k f x = y then (prodPowDist k μ x).toReal else 0) = (1 / 2 : ℝ) ^ k := by
    intro y
    have hcurry :
        (∑ x : Fin k × ι → ZMod 2,
            if directSumFun k f x = y then (prodPowDist k μ x).toReal else 0) =
          ∑ xs : Fin k → (ι → ZMod 2),
            ∏ i : Fin k, (if f (xs i) = y i then (μ (xs i)).toReal else 0) := by
      refine Fintype.sum_equiv (Equiv.curry (Fin k) ι (ZMod 2)) _ _ fun x => ?_
      by_cases h : directSumFun k f x = y
      · simp only [h, ↓reduceIte, prodPowDist_apply_toReal]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi : f (Function.curry x i) = y i := congr_fun h i
        change (μ fun j => x (i, j)).toReal =
          if f (Function.curry x i) = y i then (μ (Function.curry x i)).toReal else 0
        simp only [hi, ↓reduceIte]
        rfl
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin k, f (fun j => x (i, j)) ≠ y i := by
          by_contra! hall
          exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hi₀' : f (Function.curry x i₀) ≠ y i₀ := hi₀
        change (if f (Function.curry x i₀) = y i₀ then (μ (Function.curry x i₀)).toReal else 0) = 0
        simp [hi₀']
    rw [hcurry, ← Fintype.prod_sum
      (fun (i : Fin k) (v : ι → ZMod 2) => if f v = y i then (μ v).toReal else 0)]
    simp [hμ_apply]
  -- Apply Yao's minimax principle to `(directSumFun k f, prodPowDist k μ)`
  have hyao := yao_minimax (ε := 1 / 3) (by norm_num) (directSumFun k f) (prodPowDist k μ)
  obtain ⟨T, hTerr, hTd⟩ :=
    exists_errProb_le_depth_eq_distComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (directSumFun k f) (prodPowDist k μ)
  -- `2/3 ≤ Pr[T(x) = f^k(x)] ≤ Pr[f^k(x) ∈ T.leafLabels.toFinset] ≤ 2^{T.depth} * 2^{-k}`
  let G : Finset (Fin k → Bool) := T.leafLabels.toFinset
  have hsucc : (2 / 3 : ℝ) ≤
      ∑ x : Fin k × ι → ZMod 2,
        if directSumFun k f x ∈ G then (prodPowDist k μ x).toReal else 0 := by
    have h1 : 1 - T.errProb (prodPowDist k μ) (directSumFun k f) =
        ∑ x : Fin k × ι → ZMod 2,
          if T.eval x = directSumFun k f x then (prodPowDist k μ x).toReal else 0 := by
      calc
        1 - T.errProb (prodPowDist k μ) (directSumFun k f)
          = (∑ x : Fin k × ι → ZMod 2, (prodPowDist k μ x).toReal) -
              ∑ x : Fin k × ι → ZMod 2,
                (prodPowDist k μ x).toReal *
                  if T.eval x ≠ directSumFun k f x then (1 : ℝ) else 0 := by
              rw [PMF.sum_toReal _, ParityTree.errProb_eq_sum]
              congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h : T.eval x = directSumFun k f x <;> simp [h]
        _ = ∑ x : Fin k × ι → ZMod 2,
              if T.eval x = directSumFun k f x then (prodPowDist k μ x).toReal else 0 := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases h : T.eval x = directSumFun k f x <;> simp [h]
    have hle :
        (∑ x : Fin k × ι → ZMod 2,
            if T.eval x = directSumFun k f x then (prodPowDist k μ x).toReal else 0) ≤
          ∑ x : Fin k × ι → ZMod 2,
            if directSumFun k f x ∈ G then (prodPowDist k μ x).toReal else 0 := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with heq hmem hmem
      · exact le_rfl
      · exfalso
        apply hmem
        rw [← heq, List.mem_toFinset]
        exact T.eval_mem_leafLabels x
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    linarith
  have hG :
      (∑ x : Fin k × ι → ZMod 2,
          if directSumFun k f x ∈ G then (prodPowDist k μ x).toReal else 0) =
        (G.card : ℝ) * (1 / 2 : ℝ) ^ k := by
    have hswap :
        (∑ x : Fin k × ι → ZMod 2,
            if directSumFun k f x ∈ G then (prodPowDist k μ x).toReal else 0) =
          ∑ y ∈ G, ∑ x : Fin k × ι → ZMod 2,
            if directSumFun k f x = y then (prodPowDist k μ x).toReal else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : directSumFun k f x ∈ G
      · simp only [h, ↓reduceIte]
        rw [Finset.sum_eq_single (directSumFun k f x)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hy; exact (hy h).elim
      · simp only [h, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : directSumFun k f x ≠ y := fun heq => h (heq ▸ hy)
        simp [hne]
    rw [hswap]
    simp [hprob_y]
  have hGcard : G.card ≤ 2 ^ T.depth := by
    calc
      G.card ≤ T.leafLabels.length := List.toFinset_card_le _
      _ = T.leafCount := T.length_leafLabels
      _ ≤ 2 ^ T.depth := T.leafCount_le_two_pow_depth
  have h23 : (2 / 3 : ℝ) ≤ ((2 : ℝ) ^ T.depth) * (1 / 2 : ℝ) ^ k := by
    calc
      (2 / 3 : ℝ) ≤ (G.card : ℝ) * (1 / 2 : ℝ) ^ k := hG ▸ hsucc
      _ ≤ ((2 : ℝ) ^ T.depth) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hGcard) (by positivity)
  have hkT : k ≤ T.depth := by
    by_contra! hlt
    have hle : T.depth + 1 ≤ k := hlt
    have hpow : (2 : ℝ) ^ (T.depth + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hle
    have hhalf : ((2 : ℝ) ^ T.depth) * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hpos]
      rw [pow_succ] at hpow
      linarith
    linarith
  omega

/-- **Theorem (`theorem:main_disc`)**: For every Boolean function `f : (ι → ZMod 2) → Bool` and
`k ≥ 1`, `R_{1/3}(f^k) ≥ (1 / 10) · k · disc(f)`. -/
theorem main_disc (f : (ι → ZMod 2) → Bool) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 10 : ℝ) * (k : ℝ) * disc f ≤ (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
  by_cases hconst : ∃ c : Bool, ∀ x, f x = c
  · rw [disc_eq_zero_of_const hconst]
    simp
  · push Not at hconst
    obtain ⟨x₀, hx₀⟩ := hconst true
    obtain ⟨x₁, hx₁⟩ := hconst false
    have hnc : ∃ x₀ x₁, f x₀ = false ∧ f x₁ = true :=
      ⟨x₀, x₁, Bool.eq_false_iff.mpr hx₀, by cases h : f x₁ <;> simp_all⟩
    by_cases hsmall : disc f ≤ 10
    · have hkR : (k : ℝ) ≤ (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
        exact_mod_cast randComplexity_directSumFun_ge_of_nonconst hnc k
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    · push Not at hsmall
      -- For every distribution `μ`, `R_{1/3}(f^k) ≥ k (disc(f, μ) - 1) - log₂ 3`
      have hbound_mu : ∀ μ : PMF (ι → ZMod 2),
          (k : ℝ) * (discDist f μ - 1) - Real.logb 2 3 ≤
            (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
        intro μ
        -- Convert any tree for `f^k` to a tree for `f^{⊕ k}` by taking the XOR of its output
        have hxor_le :
            distComplexity (1 / 3) (xorFun k f) (prodPowDist k μ) ≤
              distComplexity (1 / 3) (directSumFun k f) (prodPowDist k μ) := by
          obtain ⟨T, hTerr, hTd⟩ :=
            exists_errProb_le_depth_eq_distComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3)
              (directSumFun k f) (prodPowDist k μ)
          let parityOf : (Fin k → Bool) → Bool := fun y =>
            (Finset.univ.filter fun i : Fin k => y i = true).card % 2 = 1
          have hcomp : parityOf ∘ directSumFun k f = xorFun k f := by
            ext x; rfl
          have herr' : (T.map parityOf).errProb (prodPowDist k μ) (xorFun k f) ≤ 1 / 3 := by
            rw [← hcomp]
            exact (T.errProb_map_le parityOf (prodPowDist k μ) (directSumFun k f)).trans hTerr
          calc
            distComplexity (1 / 3) (xorFun k f) (prodPowDist k μ)
              ≤ (T.map parityOf).depth := distComplexity_le_depth herr'
            _ = T.depth := T.depth_map parityOf
            _ = distComplexity (1 / 3) (directSumFun k f) (prodPowDist k μ) := hTd
        have hyao :=
          yao_minimax (ε := 1 / 3) (by norm_num) (directSumFun k f) (prodPowDist k μ)
        have hdisc :=
          distComplexity_ge_discDist_add_logb (ε := 1 / 3) (by norm_num) (by norm_num)
            (xorFun k f) (prodPowDist k μ)
        have hds := (direct_sum_disc k f μ).1
        have hlog3 : Real.logb 2 (1 - 2 * (1 / 3 : ℝ)) = -Real.logb 2 3 := by
          rw [show (1 - 2 * (1 / 3 : ℝ)) = (3 : ℝ)⁻¹ by norm_num, Real.logb_inv]
        rw [hlog3] at hdisc
        have hcast :
            (distComplexity (1 / 3) (xorFun k f) (prodPowDist k μ) : ℝ) ≤
              (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
          exact_mod_cast hxor_le.trans hyao
        linarith
      -- Take supremum over `μ`
      have hsup : (k : ℝ) * (disc f - 1) - Real.logb 2 3 ≤
          (randComplexity (1 / 3) (directSumFun k f) : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hle_disc : disc f ≤
            ((randComplexity (1 / 3) (directSumFun k f) : ℝ) + Real.logb 2 3) / (k : ℝ) + 1 := by
          apply csSup_le (Set.range_nonempty _)
          rintro _ ⟨μ, rfl⟩
          have h := hbound_mu μ
          rw [← sub_le_iff_le_add, le_div_iff₀ hkpos]
          linarith
        have hmul := (le_div_iff₀ hkpos).mp (sub_le_iff_le_add.mpr hle_disc)
        linarith
      have hlog3_le : Real.logb 2 3 ≤ 2 := by
        calc
          Real.logb 2 3 ≤ Real.logb 2 (2 ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
            norm_num
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith

end Discrepancy

end Papers.arxiv_2412_06552
