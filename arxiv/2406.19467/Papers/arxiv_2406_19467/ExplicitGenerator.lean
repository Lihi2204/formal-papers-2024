module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
public import Papers.arxiv_2406_19467.ExpanderAndRS
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Expander-Walk + Reed–Solomon Sampler and Design Generator

Formalizes Section 3 (`AL_june26.tex`, `arXiv:2406.19467`): the 3-block shifted-degree
Reed–Solomon code `rsCode3`, computable concatenated generator `explicitGen`,
Proposition 16 (`prop_G_is_sampler`), Proposition 17 (`prop_G_is_design`), and
Lemma 15 (`lem_explicit_sampler_design`).
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.RotationMap
open scoped BigOperators

/-! ### Section 3: 3-Block Shifted-Degree RS Code & Explicit Generator (Lemma 15, Props 16–17) -/

/-- The fixed base degree `2 * 257^12` of `Cslib.RotationMap.arithmeticExpander`. -/
@[expose] def expBaseDeg : ℕ := 2 * 257 ^ 12

/-- The uniform spectral gap lower bound `9 / (400 * 257^16)` of `arithmeticExpander`. -/
@[expose] noncomputable def expBaseGap : ℝ := 9 / (400 * (257 : ℝ) ^ 16)

/-- Concrete universal exponent `K_exp` such that `expBaseDeg ^ r ≤ (σ⁻¹) ^ K_exp` for the
expander power `r = ⌈ln(2 σ⁻¹) / expBaseGap⌉` and every `σ ∈ (0, 1/2]`. -/
@[expose] def expPowConst : ℕ := 10 ^ 43

/-- Universal walk-seed exponent `c₀ = K_exp + 1`. -/
@[expose] def expC0 : ℕ := expPowConst + 1

/-- Universal alignment-block exponent `c₃ = c₀ + 3`. -/
@[expose] def expC3 : ℕ := expC0 + 3

/-- Universal independent-RS-block exponent `c₂ = c₀ + c₃ + 7`. -/
@[expose] def expC2 : ℕ := expC0 + expC3 + 7

/-- The base expander degree is strictly positive. -/
theorem expBaseDeg_pos : 0 < expBaseDeg := by unfold expBaseDeg; positivity

/-- Explicit lower bound `10 ^ 43 ≤ expPowConst`. -/
theorem expPowConst_ge_pow10 : 10 ^ 43 ≤ expPowConst := le_rfl

/-- Algebraic relation `expC0 = expPowConst + 1`. -/
theorem expC0_eq_add_one : expC0 = expPowConst + 1 := rfl

/-- Algebraic relation `expC3 = expC0 + 3`. -/
theorem expC3_eq_add_three : expC3 = expC0 + 3 := rfl

/-- Algebraic relation `expC2 = expC0 + expC3 + 7`. -/
theorem expC2_eq_add : expC2 = expC0 + expC3 + 7 := rfl

/-- Lower bound `10 ^ 43 ≤ expC0`. -/
theorem expC0_ge_pow10 : 10 ^ 43 ≤ expC0 := by unfold expC0 expPowConst; omega

/-- Lower bound `10 ≤ expC2`. -/
theorem expC2_ge_ten : 10 ≤ expC2 := by unfold expC2 expC3 expC0 expPowConst; omega

/-- Lower bound `10 ≤ expC3`. -/
theorem expC3_ge_ten : 10 ≤ expC3 := by unfold expC3 expC0 expPowConst; omega

/-- Computable numbering of the label type of `arithmeticExpander`. -/
def expLabelEquiv : AffinePlaneFamilyLabel (ZMod 257) 257 ≃ Fin expBaseDeg :=
  let z : ZMod 257 ≃ Fin 257 := (ZMod.finEquiv 257).toEquiv
  let pair2 : (ZMod 257 × ZMod 257) ≃ Fin (257 * 257) :=
    (z.prodCongr z).trans finProdFinEquiv
  let quad : ((ZMod 257 × ZMod 257) × (ZMod 257 × ZMod 257)) ≃ Fin ((257 * 257) * (257 * 257)) :=
    (pair2.prodCongr pair2).trans finProdFinEquiv
  let half : (Fin (257 ^ 8) × ((ZMod 257 × ZMod 257) × (ZMod 257 × ZMod 257))) ≃
      Fin (257 ^ 12) :=
    ((Equiv.refl _).prodCongr quad).trans <| finProdFinEquiv.trans (finCongr (by norm_num))
  (half.sumCongr half).trans <| finSumFinEquiv.trans (finCongr (by unfold expBaseDeg; norm_num))

/-- Computable 3-block shifted-degree Reed–Solomon code over `ZMod v`:
encodes `r ∈ Fin R` (assumed `R ≤ v^{c₃}`) in degrees `1..c₃`, `a ∈ Fin M` (assumed `M ≤ v^{c₀}`)
in degrees `c₃+1..c₃+c₀`, and `b ∈ Fin (v^{c₂})` in degrees `c₃+c₀+1..c₃+c₀+c₂`, evaluated at
`1, ..., w₂ ∈ ZMod v`. -/
def rsCode3 (v w₂ c₃ c₀ c₂ R M : ℕ) [NeZero v]
    (hR : R ≤ v ^ c₃) (hM : M ≤ v ^ c₀)
    (r : Fin R) (a : Fin M) (b : Fin (v ^ c₂)) (k : Fin w₂) : Fin v :=
  let rc : Fin c₃ → Fin v := finPiEquiv v c₃ (Fin.castLE hR r)
  let ac : Fin c₀ → Fin v := finPiEquiv v c₀ (Fin.castLE hM a)
  let bc : Fin c₂ → Fin v := finPiEquiv v c₂ b
  let x : ZMod v := ((k.val + 1 : ℕ) : ZMod v)
  let val : ZMod v :=
    (∑ s : Fin c₃, (rc s : ZMod v) * x ^ (s.val + 1)) +
    (∑ s : Fin c₀, (ac s : ZMod v) * x ^ (c₃ + s.val + 1)) +
    (∑ s : Fin c₂, (bc s : ZMod v) * x ^ (c₃ + c₀ + s.val + 1))
  ⟨val.val, val.val_lt⟩

/-- For every fixed `(r, a)`, the third block `b ↦ rsCode3 ... r a b` is `c₂`-wise uniform
whenever `v` is prime and `1 ≤ c₂ ≤ w₂ < v`. -/
theorem rsCode3_isKWiseUniform {v w₂ c₃ c₀ c₂ R M : ℕ} [Fact (Nat.Prime v)]
    (hR : R ≤ v ^ c₃) (hM : M ≤ v ^ c₀) (hc2 : 1 ≤ c₂) (hw2 : c₂ ≤ w₂) (hwv : w₂ < v)
    (r : Fin R) (a : Fin M) :
    IsKWiseUniform (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r a) c₂ := by
  have hv_pos : 0 < v := (Fact.out : Nat.Prime v).pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hpts_inj : Function.Injective (fun k : Fin w₂ => ((k.val + 1 : ℕ) : ZMod v)) := by
    intro k1 k2 h
    ext
    have h1 : k1.val + 1 < v := by omega
    have h2 : k2.val + 1 < v := by omega
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    omega
  have hpts_ne0 : ∀ k : Fin w₂, ((k.val + 1 : ℕ) : ZMod v) ≠ 0 := by
    intro k h0
    have hlt : k.val + 1 < v := by omega
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  intro S hS y
  obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS (by simpa using hw2)
  let base : Fin w₂ → ZMod v := fun k =>
    let rc := finPiEquiv v c₃ (Fin.castLE hR r)
    let ac := finPiEquiv v c₀ (Fin.castLE hM a)
    let x : ZMod v := ((k.val + 1 : ℕ) : ZMod v)
    (∑ s : Fin c₃, (rc s : ZMod v) * x ^ (s.val + 1)) +
    (∑ s : Fin c₀, (ac s : ZMod v) * x ^ (c₃ + s.val + 1))
  let evalT : (Fin c₂ → ZMod v) → (T → ZMod v) := fun bc k =>
    let x : ZMod v := ((k.1.val + 1 : ℕ) : ZMod v)
    base k.1 + ∑ s : Fin c₂, bc s * x ^ (c₃ + c₀ + s.val + 1)
  have hinj : Function.Injective evalT := by
    intro b1 b2 hEq
    by_contra hne
    have hdiff : ∃ s : Fin c₂, b1 s - b2 s ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext fun s => sub_eq_zero.mp (hall s))
    let d := c₂ - 1
    have hd1 : d + 1 = c₂ := by omega
    let c : Fin (d + 1) → ZMod v := fun s => b1 (Fin.cast hd1 s) - b2 (Fin.cast hd1 s)
    have hc : ∃ s, c s ≠ 0 := by
      obtain ⟨s, hs⟩ := hdiff
      exact ⟨Fin.cast hd1.symm s, by simpa [c] using hs⟩
    let ptsT : Fin c₂ → ZMod v := fun j =>
      (((T.equivFinOfCardEq hTcard).symm j).1.val + 1 : ℕ)
    have hptsT_inj : Function.Injective ptsT := fun j1 j2 h => by
      have hk := hpts_inj h
      exact (T.equivFinOfCardEq hTcard).symm.injective (Subtype.ext hk)
    have hall0 : ∀ j : Fin c₂, (coeffPoly c).eval (ptsT j) = 0 := by
      intro j
      set k : T := (T.equivFinOfCardEq hTcard).symm j
      set x : ZMod v := ((k.1.val + 1 : ℕ) : ZMod v)
      have hx0 : x ≠ 0 := hpts_ne0 k.1
      have hjk := congrFun hEq k
      simp only [evalT] at hjk
      have hsub : (∑ s : Fin c₂, (b1 s - b2 s) * x ^ (c₃ + c₀ + s.val + 1)) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        linear_combination hjk
      have hfact :
          (∑ s : Fin c₂, (b1 s - b2 s) * x ^ (c₃ + c₀ + s.val + 1)) =
            x ^ (c₃ + c₀ + 1) * (coeffPoly c).eval x := by
        rw [coeffPoly_eval, Finset.mul_sum]
        refine Finset.sum_equiv (finCongr hd1.symm) (fun _ => by simp) fun s _ => ?_
        have hss : Fin.cast hd1 (Fin.cast hd1.symm s) = s := Fin.ext rfl
        simp only [c, finCongr_apply, hss, Fin.val_cast]
        rw [show c₃ + c₀ + s.val + 1 = (c₃ + c₀ + 1) + s.val by omega, pow_add]
        ring
      rw [hfact] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero _ hx0)
    have hcnt := card_filter_coeffPoly_eq_zero_le c hc ptsT hptsT_inj
    have hfull : (Finset.univ.filter fun j : Fin c₂ =>
        (coeffPoly c).eval (ptsT j) = 0) = Finset.univ := by
      ext j; simp [hall0 j]
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hcnt
    omega
  have hbij : Function.Bijective evalT := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [hTcard]⟩
  let eEval : (Fin c₂ → ZMod v) ≃ (T → ZMod v) := Equiv.ofBijective evalT hbij
  let finZModEquiv : Fin v ≃ ZMod v :=
    { toFun := fun x => (x.val : ZMod v)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let eIdx : Fin (v ^ c₂) ≃ (Fin c₂ → ZMod v) :=
    (finPiEquiv v c₂).trans (Equiv.piCongrRight fun _ => finZModEquiv)
  have hrs_eq : ∀ (b : Fin (v ^ c₂)) (k : T),
      (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r a b k.1 : ZMod v) = eEval (eIdx b) k := by
    intro b k
    simp only [rsCode3, ZMod.natCast_zmod_val, eEval, Equiv.ofBijective_apply, evalT, base, eIdx,
      Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply, finZModEquiv, Equiv.coe_fn_mk]
  let goodT : Finset (T → ZMod v) :=
    Finset.univ.filter fun z => ∀ k : T, k.1 ∈ S → z k = (y k.1 : ZMod v)
  have hcard_filt :
      #(Finset.univ.filter fun b : Fin (v ^ c₂) =>
        ∀ k ∈ S, rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r a b k = y k) = #goodT := by
    refine Finset.card_bij (fun b _ => eEval (eIdx b)) ?_ ?_ ?_
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      simp only [goodT, mem_filter, mem_univ, true_and]
      intro k hkS
      rw [← hrs_eq b k, hb k.1 hkS]
    · intro b1 _ b2 _ hEq
      exact eIdx.injective (eEval.injective hEq)
    · intro z hz
      refine ⟨eIdx.symm (eEval.symm z), ?_, by simp⟩
      simp only [goodT, mem_filter, mem_univ, true_and] at hz
      simp only [mem_filter, mem_univ, true_and]
      intro k hkS
      have hzk := hrs_eq (eIdx.symm (eEval.symm z)) ⟨k, hST hkS⟩
      simp only [Equiv.apply_symm_apply] at hzk
      rw [hz ⟨k, hST hkS⟩ hkS] at hzk
      ext
      have h1 := (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r a (eIdx.symm (eEval.symm z)) k).isLt
      have h2 := (y k).isLt
      have hv := congrArg ZMod.val hzk
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hcard_goodT : #goodT = v ^ (c₂ - #S) := by
    let A : T → Finset (ZMod v) := fun k => if k.1 ∈ S then {(y k.1 : ZMod v)} else Finset.univ
    have heq : goodT = Fintype.piFinset A := by
      ext z
      simp only [goodT, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A]
      refine forall_congr' fun k => by by_cases hk : k.1 ∈ S <;> simp [hk]
    rw [heq, Fintype.card_piFinset]
    have hcard_prod : (∏ k : T, #(A k)) =
        ∏ k ∈ (Finset.univ : Finset T).filter (fun k : T => k.1 ∉ S), v := by
      rw [← Finset.prod_subset (Finset.filter_subset (fun k : T => k.1 ∉ S) Finset.univ)]
      · refine Finset.prod_congr rfl fun k hk => ?_
        simp [A, (Finset.mem_filter.mp hk).2, ZMod.card]
      · intro k _ hk
        have hmem : k.1 ∈ S := by
          simp only [mem_filter, mem_univ, true_and, not_not] at hk; exact hk
        simp [A, hmem]
    rw [hcard_prod, Finset.prod_const]
    congr 1
    have hbijS : #((Finset.univ : Finset T).filter fun k : T => k.1 ∈ S) = #S :=
      Finset.card_bij (fun k _ => k.1) (fun _ hk => (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun k hk => ⟨⟨k, hST hk⟩, by simp [hk], rfl⟩)
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T))
      (p := fun k : T => k.1 ∈ S)
    rw [hbijS, Finset.card_univ, Fintype.card_coe, hTcard] at hadd
    omega
  rw [hcard_filt, hcard_goodT]
  push_cast
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  rw [one_div, inv_pow, div_eq_iff (pow_ne_zero _ hv_ne)]
  calc (v : ℝ) ^ (c₂ - #S) = (v : ℝ) ^ #S * (v : ℝ) ^ (c₂ - #S) * ((v : ℝ) ^ #S)⁻¹ := by
        field_simp [pow_ne_zero _ hv_ne]
    _ = ((v : ℝ) ^ #S)⁻¹ * (v : ℝ) ^ c₂ := by
        rw [← pow_add, Nat.add_sub_of_le hS]; ring

/-- Globally across all seeds `(r, a, b)` and cyclic shifts `j`, distinct tuples `(r, a, b, j)`
agree in at most `c₃ + c₀ + c₂` coordinates of `rsCode3`. -/
theorem rsCode3_collision_le {v w₂ c₃ c₀ c₂ R M : ℕ} [Fact (Nat.Prime v)]
    (hR : R ≤ v ^ c₃) (hM : M ≤ v ^ c₀) (hwv : w₂ < v)
    {r1 r2 : Fin R} {a1 a2 : Fin M} {b1 b2 : Fin (v ^ c₂)} {j1 j2 : Fin v}
    (hne : (r1, a1, b1, j1) ≠ (r2, a2, b2, j2)) :
    (∑ k : Fin w₂,
        if shiftedRow (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r1 a1 b1 k) j1 =
            shiftedRow (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r2 a2 b2 k) j2
          then 1 else 0) ≤ c₃ + c₀ + c₂ := by
  have hv_pos : 0 < v := (Fact.out : Nat.Prime v).pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  set d := c₃ + c₀ + c₂
  let rc1 := finPiEquiv v c₃ (Fin.castLE hR r1)
  let rc2 := finPiEquiv v c₃ (Fin.castLE hR r2)
  let ac1 := finPiEquiv v c₀ (Fin.castLE hM a1)
  let ac2 := finPiEquiv v c₀ (Fin.castLE hM a2)
  let bc1 := finPiEquiv v c₂ b1
  let bc2 := finPiEquiv v c₂ b2
  let c : Fin (d + 1) → ZMod v := fun s =>
    if h0 : s.val = 0 then (j1 : ZMod v) - (j2 : ZMod v)
    else if h1 : s.val ≤ c₃ then
      (rc1 ⟨s.val - 1, by omega⟩ : ZMod v) - (rc2 ⟨s.val - 1, by omega⟩ : ZMod v)
    else if h2 : s.val ≤ c₃ + c₀ then
      (ac1 ⟨s.val - c₃ - 1, by omega⟩ : ZMod v) - (ac2 ⟨s.val - c₃ - 1, by omega⟩ : ZMod v)
    else
      (bc1 ⟨s.val - c₃ - c₀ - 1, by omega⟩ : ZMod v) -
        (bc2 ⟨s.val - c₃ - c₀ - 1, by omega⟩ : ZMod v)
  have hc : ∃ s, c s ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    have hj : j1 = j2 := by
      have h0 : ((j1.val : ℕ) : ZMod v) = ((j2.val : ℕ) : ZMod v) :=
        sub_eq_zero.mp (by simpa [c] using hall ⟨0, by omega⟩)
      ext; have := congrArg ZMod.val h0
      rwa [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at this
    have hr : r1 = r2 := by
      have hrc : rc1 = rc2 := by
        funext t
        have ht : ((rc1 t).val : ZMod v) = ((rc2 t).val : ZMod v) :=
          sub_eq_zero.mp (by
            have h := hall ⟨t.val + 1, by omega⟩
            simp only [c, show t.val + 1 ≠ 0 by omega, ↓reduceDIte,
              show t.val + 1 ≤ c₃ by omega] at h
            simpa using h)
        ext; have := congrArg ZMod.val ht
        rwa [ZMod.val_natCast_of_lt (rc1 t).isLt, ZMod.val_natCast_of_lt (rc2 t).isLt] at this
      have hcast := (finPiEquiv v c₃).injective hrc
      exact Fin.ext (congrArg (Fin.val : Fin (v ^ c₃) → ℕ) hcast)
    have ha : a1 = a2 := by
      have hac : ac1 = ac2 := by
        funext t
        have ht : ((ac1 t).val : ZMod v) = ((ac2 t).val : ZMod v) :=
          sub_eq_zero.mp (by
            have h := hall ⟨c₃ + t.val + 1, by omega⟩
            simp only [c, show c₃ + t.val + 1 ≠ 0 by omega, ↓reduceDIte,
              show ¬c₃ + t.val + 1 ≤ c₃ by omega, show c₃ + t.val + 1 ≤ c₃ + c₀ by omega] at h
            simpa [show c₃ + t.val + 1 - c₃ - 1 = t.val by omega] using h)
        ext; have := congrArg ZMod.val ht
        rwa [ZMod.val_natCast_of_lt (ac1 t).isLt, ZMod.val_natCast_of_lt (ac2 t).isLt] at this
      have hcast := (finPiEquiv v c₀).injective hac
      exact Fin.ext (congrArg (Fin.val : Fin (v ^ c₀) → ℕ) hcast)
    have hb : b1 = b2 := by
      have hbc : bc1 = bc2 := by
        funext t
        have ht : ((bc1 t).val : ZMod v) = ((bc2 t).val : ZMod v) :=
          sub_eq_zero.mp (by
            have h := hall ⟨c₃ + c₀ + t.val + 1, by omega⟩
            simp only [c, show c₃ + c₀ + t.val + 1 ≠ 0 by omega, ↓reduceDIte,
              show ¬c₃ + c₀ + t.val + 1 ≤ c₃ by omega,
              show ¬c₃ + c₀ + t.val + 1 ≤ c₃ + c₀ by omega] at h
            simpa [show c₃ + c₀ + t.val + 1 - c₃ - c₀ - 1 = t.val by omega] using h)
        ext; have := congrArg ZMod.val ht
        rwa [ZMod.val_natCast_of_lt (bc1 t).isLt, ZMod.val_natCast_of_lt (bc2 t).isLt] at this
      exact (finPiEquiv v c₂).injective hbc
    subst hr ha hb hj; rfl
  have hpts_inj : Function.Injective (fun k : Fin w₂ => ((k.val + 1 : ℕ) : ZMod v)) := by
    intro k1 k2 h
    ext
    have h1 : k1.val + 1 < v := by omega
    have h2 : k2.val + 1 < v := by omega
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    omega
  have heval : ∀ k : Fin w₂,
      (coeffPoly c).eval (((k.val + 1 : ℕ) : ZMod v)) =
        ((j1 : ZMod v) - (j2 : ZMod v)) +
        (∑ s : Fin c₃, ((rc1 s : ZMod v) - (rc2 s : ZMod v)) *
          ((k.val + 1 : ℕ) : ZMod v) ^ (s.val + 1)) +
        (∑ s : Fin c₀, ((ac1 s : ZMod v) - (ac2 s : ZMod v)) *
          ((k.val + 1 : ℕ) : ZMod v) ^ (c₃ + s.val + 1)) +
        (∑ s : Fin c₂, ((bc1 s : ZMod v) - (bc2 s : ZMod v)) *
          ((k.val + 1 : ℕ) : ZMod v) ^ (c₃ + c₀ + s.val + 1)) := by
    intro k
    set x : ZMod v := ((k.val + 1 : ℕ) : ZMod v)
    rw [coeffPoly_eval, Fin.sum_univ_succ]
    have hc0 : c 0 = (j1 : ZMod v) - (j2 : ZMod v) := by simp [c]
    simp only [hc0, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hsplit1 :
        (∑ s : Fin d, c s.succ * x ^ (s.val + 1)) =
          (∑ s : Fin (c₃ + c₀), c ⟨s.val + 1, by omega⟩ * x ^ (s.val + 1)) +
          (∑ s : Fin c₂, c ⟨c₃ + c₀ + s.val + 1, by omega⟩ * x ^ (c₃ + c₀ + s.val + 1)) := by
      have h := Fin.sum_univ_add (a := c₃ + c₀) (b := c₂)
        (f := fun s : Fin ((c₃ + c₀) + c₂) => c s.succ * x ^ (s.val + 1))
      refine h.trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun s _ => by
          have : (Fin.castAdd c₂ s).succ = ⟨s.val + 1, by omega⟩ := Fin.ext rfl
          simp only [this, Fin.val_castAdd])
        (Finset.sum_congr rfl fun s _ => by
          have : (Fin.natAdd (c₃ + c₀) s).succ = ⟨c₃ + c₀ + s.val + 1, by omega⟩ :=
            Fin.ext (by simp [add_assoc])
          simp only [this, Fin.val_natAdd, add_assoc]))
    have hsplit2 :
        (∑ s : Fin (c₃ + c₀), c ⟨s.val + 1, by omega⟩ * x ^ (s.val + 1)) =
          (∑ s : Fin c₃, c ⟨s.val + 1, by omega⟩ * x ^ (s.val + 1)) +
          (∑ s : Fin c₀, c ⟨c₃ + s.val + 1, by omega⟩ * x ^ (c₃ + s.val + 1)) := by
      have h := Fin.sum_univ_add (a := c₃) (b := c₀)
        (f := fun s : Fin (c₃ + c₀) => c ⟨s.val + 1, by omega⟩ * x ^ (s.val + 1))
      refine h.trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun s _ => by simp only [Fin.val_castAdd])
        (Finset.sum_congr rfl fun s _ => by simp only [Fin.val_natAdd]))
    rw [hsplit1, hsplit2]
    have hA : (∑ s : Fin c₃, c ⟨s.val + 1, by omega⟩ * x ^ (s.val + 1)) =
        ∑ s : Fin c₃, ((rc1 s : ZMod v) - (rc2 s : ZMod v)) * x ^ (s.val + 1) :=
      Finset.sum_congr rfl fun s _ => by
        simp [c, show s.val + 1 ≤ c₃ by omega]
    have hB : (∑ s : Fin c₀, c ⟨c₃ + s.val + 1, by omega⟩ * x ^ (c₃ + s.val + 1)) =
        ∑ s : Fin c₀, ((ac1 s : ZMod v) - (ac2 s : ZMod v)) * x ^ (c₃ + s.val + 1) :=
      Finset.sum_congr rfl fun s _ => by
        simp [c, show ¬c₃ + s.val + 1 ≤ c₃ by omega,
          show c₃ + s.val + 1 ≤ c₃ + c₀ by omega, show c₃ + s.val + 1 - c₃ - 1 = s.val by omega]
    have hC : (∑ s : Fin c₂, c ⟨c₃ + c₀ + s.val + 1, by omega⟩ * x ^ (c₃ + c₀ + s.val + 1)) =
        ∑ s : Fin c₂, ((bc1 s : ZMod v) - (bc2 s : ZMod v)) * x ^ (c₃ + c₀ + s.val + 1) :=
      Finset.sum_congr rfl fun s _ => by
        simp [c, show ¬c₃ + c₀ + s.val + 1 ≤ c₃ by omega,
          show ¬c₃ + c₀ + s.val + 1 ≤ c₃ + c₀ by omega,
          show c₃ + c₀ + s.val + 1 - c₃ - c₀ - 1 = s.val by omega]
    rw [hA, hB, hC]; ring
  have hmatch_root : ∀ k : Fin w₂,
      shiftedRow (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r1 a1 b1 k) j1 =
          shiftedRow (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r2 a2 b2 k) j2 →
        (coeffPoly c).eval (((k.val + 1 : ℕ) : ZMod v)) = 0 := by
    intro k hk
    have hcast :
        (((shiftedRow (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r1 a1 b1 k) j1).val : ℕ) : ZMod v) =
        (((shiftedRow (rsCode3 v w₂ c₃ c₀ c₂ R M hR hM r2 a2 b2 k) j2).val : ℕ) : ZMod v) := by
      rw [hk]
    have hrow : ∀ (r j : Fin v),
        (((shiftedRow r j).val : ℕ) : ZMod v) = (r : ZMod v) + (j : ZMod v) := fun r j => by
      simp only [shiftedRow_val, ZMod.natCast_mod, Nat.cast_add]
    rw [hrow, hrow] at hcast
    simp only [rsCode3, ZMod.natCast_zmod_val] at hcast
    rw [heval k]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    linear_combination hcast
  rw [Finset.sum_boole, Nat.cast_id]
  exact (Finset.card_le_card (Finset.monotone_filter_right _ fun k _ => hmatch_root k)).trans
    (card_filter_coeffPoly_eq_zero_le c hc _ hpts_inj)

/-- Walk-seed space size `M = v * (expBaseDeg ^ r) ^ (w₁ - 1)`. -/
@[expose] def explicitWalkSpace (v w₁ r : ℕ) : ℕ :=
  v * (expBaseDeg ^ r) ^ (w₁ - 1)

/-- Product formula for `explicitWalkSpace v w₁ r`. -/
theorem explicitWalkSpace_eq_mul (v w₁ r : ℕ) :
    explicitWalkSpace v w₁ r = v * (expBaseDeg ^ r) ^ (w₁ - 1) := rfl

/-- The walk seed space is always at least `v`. -/
theorem le_explicitWalkSpace (v w₁ r : ℕ) : v ≤ explicitWalkSpace v w₁ r :=
  Nat.le_mul_of_pos_right v (Nat.pow_pos (Nat.pow_pos expBaseDeg_pos))

/-- Computable equivalence between `Fin (explicitWalkSpace v w₁ r)` and walks of length `w₁ - 1`
on `(arithmeticExpander v).pow r`. -/
def explicitWalkEquiv (v w₁ r : ℕ) :
    Fin (explicitWalkSpace v w₁ r) ≃
      Fin v × (Fin (w₁ - 1) → Fin r → AffinePlaneFamilyLabel (ZMod 257) 257) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.refl (Fin v)).prodCongr <|
      (finPiEquiv (expBaseDeg ^ r) (w₁ - 1)).trans <|
        Equiv.piCongrRight fun _ =>
          (finPiEquiv expBaseDeg r).trans (Equiv.piCongrRight fun _ => expLabelEquiv.symm)

/-- Total seed count `u = R * M * v ^ expC2` of the explicit generator. -/
@[expose] def explicitSeedSize (v w₁ r R : ℕ) : ℕ :=
  R * explicitWalkSpace v w₁ r * v ^ expC2

/-- Product formula for `explicitSeedSize v w₁ r R`. -/
theorem explicitSeedSize_eq_mul (v w₁ r R : ℕ) :
    explicitSeedSize v w₁ r R = R * explicitWalkSpace v w₁ r * v ^ expC2 := rfl

/-- Computable equivalence splitting `Fin (explicitSeedSize v w₁ r R)` into
`(Fin R × Fin (explicitWalkSpace v w₁ r)) × Fin (v ^ expC2)`. -/
def explicitSeedEquiv (v w₁ r R : ℕ) :
    Fin (explicitSeedSize v w₁ r R) ≃
      (Fin R × Fin (explicitWalkSpace v w₁ r)) × Fin (v ^ expC2) :=
  finProdFinEquiv.symm.trans (finProdFinEquiv.symm.prodCongr (Equiv.refl _))

/-- Computable explicit generator `G : [u] → [v]^w` concatenating a walk of length `w₁ - 1` on
`(arithmeticExpander v).pow r` (first `w₁ = w - w₂` coordinates) with the 3-block shifted-degree
Reed–Solomon code `rsCode3` (last `w₂` coordinates). -/
@[expose] def explicitGen (v w w₂ r R : ℕ) [NeZero v]
    (hR : R ≤ v ^ expC3) (hM : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0)
    (i : Fin (explicitSeedSize v (w - w₂) r R)) (k : Fin w) : Fin v :=
  let ((rIdx, aIdx), bIdx) := explicitSeedEquiv v (w - w₂) r R i
  if hk : k.val < w - w₂ then
    ((arithmeticExpander v).pow r).walkAt (explicitWalkEquiv v (w - w₂) r aIdx) k.val
  else
    rsCode3 v w₂ expC3 expC0 expC2 R (explicitWalkSpace v (w - w₂) r) hR hM
      rIdx aIdx bIdx ⟨k.val - (w - w₂), by omega⟩

/-- Universal bound `(2 / expBaseGap + 2) * log expBaseDeg ≤ expPowConst`. -/
private theorem expPowConst_bound :
    (2 / expBaseGap + 2) * Real.log (expBaseDeg : ℝ) ≤ (expPowConst : ℝ) := by
  have hlog : Real.log (expBaseDeg : ℝ) ≤ 100 := by
    have hlt : (expBaseDeg : ℝ) ≤ Real.exp 100 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (expBaseDeg : ℝ) ≤ (2 : ℝ) ^ 100 := by unfold expBaseDeg; norm_num
        _ ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) he2 100
        _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log (expBaseDeg : ℝ) ≤ Real.log (Real.exp 100) :=
          Real.log_le_log (by unfold expBaseDeg; norm_num) hlt
      _ = 100 := Real.log_exp 100
  have hgap : 2 / expBaseGap + 2 ≤ 10 ^ 41 := by unfold expBaseGap; norm_num
  have hlog_nn : 0 ≤ Real.log (expBaseDeg : ℝ) :=
    Real.log_nonneg (by unfold expBaseDeg; norm_num)
  have hgap_nn : 0 ≤ 2 / expBaseGap + 2 := by unfold expBaseGap; positivity
  calc (2 / expBaseGap + 2) * Real.log (expBaseDeg : ℝ)
      ≤ 10 ^ 41 * 100 := mul_le_mul hgap hlog hlog_nn (by positivity)
    _ = (expPowConst : ℝ) := by unfold expPowConst; norm_num

/-- Choosing `r = ⌈ln(2 σ⁻¹) / expBaseGap⌉` ensures `(arithmeticExpander v).pow r` has
`σ⁻¹ * λ ≤ 1 / 2` and degree `expBaseDeg ^ r ≤ (σ⁻¹) ^ expPowConst`. -/
theorem explicitExpander_power_bounds {v : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) :
    let r : ℕ := Nat.ceil (Real.log (2 * σ⁻¹) / expBaseGap)
    σ⁻¹ * ((arithmeticExpander v).pow r).spectralExpansion ≤ 1 / 2 ∧
      ((expBaseDeg : ℝ) ^ r) ≤ (σ⁻¹) ^ expPowConst := by
  intro r
  have hgap_pos : 0 < expBaseGap := by unfold expBaseGap; positivity
  have hinv_ge2 : 2 ≤ σ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_inv_ge : Real.log 2 ≤ Real.log (σ⁻¹) := Real.log_le_log (by norm_num) hinv_ge2
  have hlog_inv_pos : 0 < Real.log (σ⁻¹) := hlog2_pos.trans_le hlog_inv_ge
  have hr_ge : Real.log (2 * σ⁻¹) / expBaseGap ≤ (r : ℝ) := Nat.le_ceil _
  constructor
  · have hlam0 : (arithmeticExpander v).spectralExpansion ≤ 1 - expBaseGap :=
      spectralExpansion_arithmeticExpander_le v
    have hlam_pow : ((arithmeticExpander v).pow r).spectralExpansion ≤
        Real.exp (-(expBaseGap * (r : ℝ))) := by
      have h1 : 1 - expBaseGap ≤ Real.exp (-expBaseGap) := by
        linarith [Real.add_one_le_exp (-expBaseGap)]
      calc ((arithmeticExpander v).pow r).spectralExpansion
          ≤ (arithmeticExpander v).spectralExpansion ^ r := spectralExpansion_pow_le _ r
        _ ≤ (1 - expBaseGap) ^ r :=
            pow_le_pow_left₀ (arithmeticExpander v).spectralExpansion_nonneg hlam0 r
        _ ≤ (Real.exp (-expBaseGap)) ^ r :=
            pow_le_pow_left₀ (by unfold expBaseGap; norm_num) h1 r
        _ = Real.exp (-(expBaseGap * (r : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have harg : Real.log (2 * σ⁻¹) ≤ expBaseGap * (r : ℝ) := by
      rw [div_le_iff₀ hgap_pos] at hr_ge; linarith
    have hexp_le : Real.exp (-(expBaseGap * (r : ℝ))) ≤ (2 * σ⁻¹)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 2 * σ⁻¹), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc σ⁻¹ * ((arithmeticExpander v).pow r).spectralExpansion
        ≤ σ⁻¹ * (2 * σ⁻¹)⁻¹ := mul_le_mul_of_nonneg_left (hlam_pow.trans hexp_le) (by positivity)
      _ = 1 / 2 := by field_simp [hσ0.ne']
  · have harg_nn : 0 ≤ Real.log (2 * σ⁻¹) / expBaseGap :=
      div_nonneg (Real.log_nonneg (by nlinarith)) hgap_pos.le
    have hr_le : (r : ℝ) ≤ Real.log (2 * σ⁻¹) / expBaseGap + 1 :=
      (Nat.ceil_lt_add_one harg_nn).le
    have hlog2σ : Real.log (2 * σ⁻¹) ≤ 2 * Real.log (σ⁻¹) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith
    have hr_le2 : (r : ℝ) ≤ (2 / expBaseGap + 2) * Real.log (σ⁻¹) := by
      have h1 : Real.log (2 * σ⁻¹) / expBaseGap ≤ (2 / expBaseGap) * Real.log (σ⁻¹) := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hlog2σ hgap_pos.le
      have h2 : (1 : ℝ) ≤ 2 * Real.log (σ⁻¹) := by linarith
      linarith
    have hlog_pow : Real.log ((expBaseDeg : ℝ) ^ r) ≤ Real.log ((σ⁻¹) ^ expPowConst) := by
      rw [Real.log_pow, Real.log_pow]
      have hlogd_nn : 0 ≤ Real.log (expBaseDeg : ℝ) :=
        Real.log_nonneg (by unfold expBaseDeg; norm_num)
      calc (r : ℝ) * Real.log (expBaseDeg : ℝ)
          ≤ ((2 / expBaseGap + 2) * Real.log (σ⁻¹)) * Real.log (expBaseDeg : ℝ) :=
            mul_le_mul_of_nonneg_right hr_le2 hlogd_nn
        _ = ((2 / expBaseGap + 2) * Real.log (expBaseDeg : ℝ)) * Real.log (σ⁻¹) := by ring
        _ ≤ (expPowConst : ℝ) * Real.log (σ⁻¹) :=
            mul_le_mul_of_nonneg_right expPowConst_bound hlog_inv_pos.le
    exact (Real.log_le_log_iff (by unfold expBaseDeg; positivity) (by positivity)).mp hlog_pow

/-- Helper splitting a sum over `Fin w` at `a + b = w`. -/
private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {a b w : ℕ} (h : a + b = w)
    (f : Fin w → M) :
    ∑ k : Fin w, f k =
      (∑ k : Fin a, f ⟨k.val, by omega⟩) + ∑ k : Fin b, f ⟨a + k.val, by omega⟩ := by
  rw [Fintype.sum_equiv (finCongr h.symm) _ (fun k : Fin (a + b) => f (Fin.cast h k))
    (fun k => by simp [finCongr_apply]), Fin.sum_univ_add]
  rfl

/-- **Proposition 16 (`prop:G-is-sampler`, `AL_june26.tex:652-673`)**: the explicit generator
`explicitGen` is a `(σ⁻¹, σ⁻¹)`-sampler with constant `2` for ALL `σ ∈ (0, 1/2]`. -/
theorem prop_G_is_sampler {v w w₂ r R : ℕ} [Fact (Nat.Prime v)] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hw1 : 1 ≤ w - w₂) (hw2_lo : expC3 + expC0 + expC2 + 1 ≤ w₂) (hw2_v : w₂ < v)
    (hR1 : 1 ≤ R) (hR : R ≤ v ^ expC3)
    (hM : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0)
    (hlam : σ⁻¹ * ((arithmeticExpander v).pow r).spectralExpansion ≤ 1 / 2)
    (hd_ub : (σ⁻¹) ^ (w₂ - (expC3 + expC0 + expC2)) ≤
      σ⁻¹ * (Real.log ((v ^ (expC3 + expC0 + expC2) : ℕ) : ℝ)) ^ 4) :
    IsSampler (explicitGen v w w₂ r R hR hM) σ⁻¹ σ⁻¹ 2 := by
  have hv_prime : Nat.Prime v := Fact.out
  have hv2 : 2 ≤ v := hv_prime.two_le
  have : NeZero v := ⟨hv_prime.pos.ne'⟩
  set w₁ := w - w₂
  set M := explicitWalkSpace v w₁ r
  set u := explicitSeedSize v w₁ r R
  have hM_pos : 0 < M := by
    unfold M explicitWalkSpace expBaseDeg; positivity
  have hu_pos : 0 < u := by
    unfold u explicitSeedSize; positivity
  have : NeZero u := ⟨hu_pos.ne'⟩
  have : NeZero (v ^ expC2) := ⟨by positivity⟩
  have hinv_ge2 : 2 ≤ σ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
  have hinv_ge1 : 1 ≤ σ⁻¹ := by linarith
  intro f hμ
  -- Split `f` into walk coordinates `f₁ : Fin w₁ → Fin v → Bool` and RS coordinates `f₂`
  let f₁ : Fin w₁ → Fin v → Bool := fun k r' => f ⟨k.val, by omega⟩ r'
  let f₂ : Fin w₂ → Fin v → Bool := fun k r' => f ⟨w₁ + k.val, by omega⟩ r'
  have hcoord_split : ∀ i : Fin u,
      coordSum f (explicitGen v w w₂ r R hR hM i) =
        coordSum f₁ (walkGen ((arithmeticExpander v).pow r) (explicitWalkEquiv v w₁ r)
            (explicitSeedEquiv v w₁ r R i).1.2) +
          coordSum f₂ (rsCode3 v w₂ expC3 expC0 expC2 R M hR hM
            (explicitSeedEquiv v w₁ r R i).1.1 (explicitSeedEquiv v w₁ r R i).1.2
            (explicitSeedEquiv v w₁ r R i).2) := by
    intro i
    rw [coordSum_eq_sum, coordSum_eq_sum, coordSum_eq_sum]
    have hww : w₁ + w₂ = w := by omega
    rw [sum_fin_split hww]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [explicitGen, walkGen_apply, f₁, w₁, k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hnot : ¬(w₁ + k.val < w₁) := by omega
      simp [explicitGen, f₂, w₁, M, hnot]
  have hmean_split : coordMean f = coordMean f₁ + coordMean f₂ := by
    rw [coordMean_eq_sum_expect, coordMean_eq_sum_expect, coordMean_eq_sum_expect]
    have hww : w₁ + w₂ = w := by omega
    rw [sum_fin_split hww]
  -- Bound the RS conditional expectation for every fixed `(rIdx, aIdx)`
  have hrs_bound : ∀ (rIdx : Fin R) (aIdx : Fin M),
      𝔼 bIdx : Fin (v ^ expC2), (σ⁻¹) ^ coordSum f₂
          (rsCode3 v w₂ expC3 expC0 expC2 R M hR hM rIdx aIdx bIdx) ≤
        Real.exp (2 * σ⁻¹ * coordMean f₂) := by
    intro rIdx aIdx
    have hc2_ge1 : 1 ≤ expC2 := by unfold expC2; omega
    have hc2_le : expC2 ≤ w₂ := by omega
    have hunif := rsCode3_isKWiseUniform hR hM hc2_ge1 hc2_le hw2_v rIdx aIdx
    have hcwise := prop_cwise_sampler hunif f₂ hinv_ge1
    refine hcwise.trans ?_
    set μ₂ := coordMean f₂
    have hμ₂0 : 0 ≤ μ₂ := coordMean_nonneg f₂
    have hμ₂_le : μ₂ ≤ coordMean f := by linarith [coordMean_nonneg f₁]
    have hu_ge_vc2 : v ^ expC2 ≤ u := by
      unfold u explicitSeedSize
      have : 1 ≤ R * M := Nat.mul_pos hR1 hM_pos
      calc v ^ expC2 = 1 * v ^ expC2 := (one_mul _).symm
        _ ≤ (R * M) * v ^ expC2 := Nat.mul_le_mul_right _ this
    have hu_le_Umax : u ≤ v ^ (expC3 + expC0 + expC2) := by
      unfold u explicitSeedSize
      calc R * M * v ^ expC2 ≤ v ^ expC3 * v ^ expC0 * v ^ expC2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hR hM)
        _ = v ^ (expC3 + expC0 + expC2) := by rw [← pow_add, ← pow_add]
    have hlogv_pos : 0 < Real.log (v : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < v))
    have hlogu_ge : (expC2 : ℝ) * Real.log (v : ℝ) ≤ Real.log (u : ℝ) := by
      have : Real.log ((v ^ expC2 : ℕ) : ℝ) ≤ Real.log (u : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hu_ge_vc2)
      simpa [Real.log_pow] using this
    have hlogu_gt1 : 1 ≤ Real.log (u : ℝ) := by
      have h2 : (1 / 2 : ℝ) < Real.log (v : ℝ) :=
        (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
          (Real.log_le_log (by norm_num) (by exact_mod_cast hv2))
      have hc2_ge2 : (2 : ℝ) ≤ (expC2 : ℝ) := by unfold expC2 expC3 expC0 expPowConst; norm_num
      nlinarith
    have hlogU_le : Real.log ((v ^ (expC3 + expC0 + expC2) : ℕ) : ℝ) ≤ 2 * Real.log (u : ℝ) := by
      have hratio : ((expC3 + expC0 + expC2 : ℕ) : ℝ) ≤ 2 * (expC2 : ℝ) := by
        unfold expC2; push_cast; linarith
      calc Real.log ((v ^ (expC3 + expC0 + expC2) : ℕ) : ℝ)
          = ((expC3 + expC0 + expC2 : ℕ) : ℝ) * Real.log (v : ℝ) := by simp [Real.log_pow]
        _ ≤ (2 * (expC2 : ℝ)) * Real.log (v : ℝ) := mul_le_mul_of_nonneg_right hratio hlogv_pos.le
        _ = 2 * ((expC2 : ℝ) * Real.log (v : ℝ)) := by ring
        _ ≤ 2 * Real.log (u : ℝ) := by linarith
    have hμ₂_ub : μ₂ ≤ σ ^ 2 / Real.log (u : ℝ) := by
      have h1 : 1 / (σ⁻¹ * σ⁻¹ * Real.log (u : ℝ)) = σ ^ 2 / Real.log (u : ℝ) := by
        field_simp [hσ0.ne', (show (0 : ℝ) < Real.log (u : ℝ) by linarith).ne']
      linarith [hμ₂_le.trans hμ]
    have htail : (σ⁻¹) ^ w₂ * μ₂ ^ expC2 ≤ μ₂ := by
      set D := expC3 + expC0 + expC2
      have hw2_split : w₂ = D + (w₂ - D) := by omega
      have hpow_w2 : (σ⁻¹) ^ w₂ ≤ 16 * (σ⁻¹) ^ (D + 1) * (Real.log (u : ℝ)) ^ 4 := by
        have hlogU_nn : 0 ≤ Real.log ((v ^ D : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.one_le_pow D v hv_prime.pos)
        calc (σ⁻¹) ^ w₂ = (σ⁻¹) ^ D * (σ⁻¹) ^ (w₂ - D) := by
              conv_lhs => rw [hw2_split, pow_add]
          _ ≤ (σ⁻¹) ^ D * (σ⁻¹ * (Real.log ((v ^ D : ℕ) : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_left hd_ub (by positivity)
          _ ≤ (σ⁻¹) ^ D * (σ⁻¹ * (2 * Real.log (u : ℝ)) ^ 4) := by
              gcongr
          _ = 16 * (σ⁻¹) ^ (D + 1) * (Real.log (u : ℝ)) ^ 4 := by
              rw [pow_succ (σ⁻¹) D]
              generalize (σ⁻¹) ^ D = S
              ring
      have hcoef : (σ⁻¹) ^ w₂ * μ₂ ^ (expC2 - 1) ≤ 1 := by
        have hμ_pow : μ₂ ^ (expC2 - 1) ≤ (σ ^ 2 / Real.log (u : ℝ)) ^ (expC2 - 1) :=
          pow_le_pow_left₀ hμ₂0 hμ₂_ub _
        have hcomb :
            16 * (σ⁻¹) ^ (D + 1) * (Real.log (u : ℝ)) ^ 4 *
                (σ ^ 2 / Real.log (u : ℝ)) ^ (expC2 - 1) =
              (16 * σ ^ 4) * ((Real.log (u : ℝ)) ^ (expC2 - 5))⁻¹ := by
          have hexp_σ : 2 * (expC2 - 1) = (D + 1) + 4 := by
            unfold D expC2; omega
          have hexp_L : expC2 - 1 = 4 + (expC2 - 5) := by
            unfold expC2 expC3 expC0 expPowConst; omega
          rw [div_pow, ← pow_mul, hexp_σ, hexp_L,
            pow_add σ (D + 1) 4, pow_add (Real.log (u : ℝ)) 4 (expC2 - 5)]
          have hσ_cancel : (σ⁻¹) ^ (D + 1) * σ ^ (D + 1) = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hσ0.ne', one_pow]
          have hL4 : (Real.log (u : ℝ)) ^ 4 ≠ 0 := pow_ne_zero 4 (by linarith)
          have hLrem : (Real.log (u : ℝ)) ^ (expC2 - 5) ≠ 0 := pow_ne_zero _ (by linarith)
          generalize (σ⁻¹) ^ (D + 1) = A at hσ_cancel ⊢
          generalize σ ^ (D + 1) = B at hσ_cancel ⊢
          generalize (Real.log (u : ℝ)) ^ 4 = L4 at hL4 ⊢
          generalize (Real.log (u : ℝ)) ^ (expC2 - 5) = Lrem at hLrem ⊢
          calc 16 * A * L4 * (B * σ ^ 4 / (L4 * Lrem))
              = (16 * (A * B) * σ ^ 4) * (L4 / L4) * Lrem⁻¹ := by
                field_simp [hL4, hLrem]
            _ = (16 * σ ^ 4) * Lrem⁻¹ := by rw [hσ_cancel, div_self hL4, mul_one, mul_one]
        have h16 : 16 * σ ^ 4 ≤ 1 := by
          have : σ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hσ0.le hσ1 4
          norm_num at this; linarith
        have hL_inv : ((Real.log (u : ℝ)) ^ (expC2 - 5))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ hlogu_gt1)
        calc (σ⁻¹) ^ w₂ * μ₂ ^ (expC2 - 1)
            ≤ (16 * (σ⁻¹) ^ (D + 1) * (Real.log (u : ℝ)) ^ 4) *
                (σ ^ 2 / Real.log (u : ℝ)) ^ (expC2 - 1) :=
              mul_le_mul hpow_w2 hμ_pow (by positivity) (by positivity)
          _ = (16 * σ ^ 4) * ((Real.log (u : ℝ)) ^ (expC2 - 5))⁻¹ := hcomb
          _ ≤ 1 * 1 := mul_le_mul h16 hL_inv (by positivity) zero_le_one
          _ = 1 := one_mul 1
      have hsplit_pow : μ₂ ^ expC2 = μ₂ ^ (expC2 - 1) * μ₂ := by
        conv_lhs => rw [← Nat.sub_add_cancel hc2_ge1, pow_succ]
      rw [hsplit_pow, ← mul_assoc]
      calc (σ⁻¹) ^ w₂ * μ₂ ^ (expC2 - 1) * μ₂ ≤ 1 * μ₂ :=
            mul_le_mul_of_nonneg_right hcoef hμ₂0
        _ = μ₂ := one_mul _
    calc Real.exp (σ⁻¹ * μ₂) + (σ⁻¹) ^ w₂ * μ₂ ^ expC2
        ≤ Real.exp (σ⁻¹ * μ₂) + μ₂ := by gcongr
      _ ≤ Real.exp (σ⁻¹ * μ₂) * (1 + μ₂) := by
          have h1 : 1 ≤ Real.exp (σ⁻¹ * μ₂) := Real.one_le_exp (by positivity)
          nlinarith
      _ ≤ Real.exp (σ⁻¹ * μ₂) * Real.exp μ₂ :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp μ₂]) (Real.exp_pos _).le
      _ = Real.exp ((σ⁻¹ + 1) * μ₂) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * σ⁻¹ * μ₂) := Real.exp_le_exp.mpr (by nlinarith)
  -- Factor expectation over `explicitSeedEquiv` and apply Theorem 12 (`thm_sampler_walk`)
  have hfactor :
      𝔼 i : Fin u, (σ⁻¹) ^ coordSum f (explicitGen v w w₂ r R hR hM i) =
        𝔼 ra : Fin R × Fin M,
          (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
              (explicitWalkEquiv v w₁ r) ra.2) *
            𝔼 bIdx : Fin (v ^ expC2), (σ⁻¹) ^ coordSum f₂
              (rsCode3 v w₂ expC3 expC0 expC2 R M hR hM ra.1 ra.2 bIdx) := by
    rw [Fintype.expect_equiv (explicitSeedEquiv v w₁ r R) _
      (fun p => (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
          (explicitWalkEquiv v w₁ r) p.1.2) *
        (σ⁻¹) ^ coordSum f₂ (rsCode3 v w₂ expC3 expC0 expC2 R M hR hM p.1.1 p.1.2 p.2))
      (fun i => by rw [hcoord_split i, pow_add])]
    rw [Fintype.expect_prod_type]
    refine expect_congr rfl fun ra _ => ?_
    dsimp only
    exact (Finset.mul_expect Finset.univ _ _).symm
  rw [hfactor]
  have : Nonempty (Fin R) := ⟨⟨0, hR1⟩⟩
  have hstep1 :
      (𝔼 ra : Fin R × Fin M,
          (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
              (explicitWalkEquiv v w₁ r) ra.2) *
            𝔼 bIdx : Fin (v ^ expC2), (σ⁻¹) ^ coordSum f₂
              (rsCode3 v w₂ expC3 expC0 expC2 R M hR hM ra.1 ra.2 bIdx)) ≤
        (𝔼 aIdx : Fin M, (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
            (explicitWalkEquiv v w₁ r) aIdx)) *
          Real.exp (2 * σ⁻¹ * coordMean f₂) := by
    calc _ ≤ 𝔼 ra : Fin R × Fin M,
            (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
                (explicitWalkEquiv v w₁ r) ra.2) *
              Real.exp (2 * σ⁻¹ * coordMean f₂) :=
          Finset.expect_le_expect fun ra _ =>
            mul_le_mul_of_nonneg_left (hrs_bound ra.1 ra.2) (by positivity)
      _ = (𝔼 ra : Fin R × Fin M, (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
            (explicitWalkEquiv v w₁ r) ra.2)) * Real.exp (2 * σ⁻¹ * coordMean f₂) :=
          (Finset.expect_mul Finset.univ _ _).symm
      _ = (𝔼 aIdx : Fin M, (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
            (explicitWalkEquiv v w₁ r) aIdx)) * Real.exp (2 * σ⁻¹ * coordMean f₂) := by
          rw [Fintype.expect_comp_snd (f := fun aIdx : Fin M =>
            (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
              (explicitWalkEquiv v w₁ r) aIdx))]
  have : Nonempty (AffinePlaneFamilyLabel (ZMod 257) 257) :=
    ⟨expLabelEquiv.symm ⟨0, by unfold expBaseDeg; positivity⟩⟩
  have hwalk := walkGen_mgf_le hw1 ((arithmeticExpander v).pow r) (explicitWalkEquiv v w₁ r)
    hinv_ge1 hlam f₁
  calc _ ≤ (𝔼 aIdx : Fin M, (σ⁻¹) ^ coordSum f₁ (walkGen ((arithmeticExpander v).pow r)
            (explicitWalkEquiv v w₁ r) aIdx)) * Real.exp (2 * σ⁻¹ * coordMean f₂) := hstep1
    _ ≤ Real.exp (2 * σ⁻¹ * coordMean f₁) * Real.exp (2 * σ⁻¹ * coordMean f₂) :=
        mul_le_mul_of_nonneg_right hwalk (Real.exp_pos _).le
    _ = Real.exp (2 * σ⁻¹ * coordMean f) := by
        rw [← Real.exp_add, hmean_split]; congr 1; ring
    _ ≤ Real.exp (2 * σ⁻¹ * σ⁻¹ * coordMean f) := by
        apply Real.exp_le_exp.mpr
        have hμ0 := coordMean_nonneg f
        have h2σ : 2 * σ⁻¹ ≤ 2 * σ⁻¹ * σ⁻¹ := by nlinarith
        exact mul_le_mul_of_nonneg_right h2σ hμ0

/-- **Proposition 17 (`prop:G-is-design`, `AL_june26.tex:674-681`)**: `explicitGen` is a
`(w₂ - (expC3 + expC0 + expC2))`-design whenever `v` is prime and `w₂ < v` (and `w₂ ≤ w`). -/
theorem prop_G_is_design {v w w₂ r R : ℕ} [Fact (Nat.Prime v)]
    (hw2 : w₂ ≤ w) (hw2_v : w₂ < v)
    (hR : R ≤ v ^ expC3) (hM : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0) :
    IsDesign (explicitGen v w w₂ r R hR hM)
      ((w₂ : ℝ) - ((expC3 + expC0 + expC2 : ℕ) : ℝ)) := by
  have hv_pos : 0 < v := (Fact.out : Nat.Prime v).pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  set w₁ := w - w₂
  intro i1 i2 j1 j2 hne
  rw [card_inter_shiftedSet_shiftedSet]
  have hww : w₁ + w₂ = w := by omega
  have hsplit :
      (∑ k : Fin w,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 k) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 k) j2
            then 1 else 0) =
        (∑ k : Fin w₁,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 ⟨k.val, by omega⟩) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 ⟨k.val, by omega⟩) j2
            then 1 else 0) +
        (∑ k : Fin w₂,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 ⟨w₁ + k.val, by omega⟩) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 ⟨w₁ + k.val, by omega⟩) j2
            then 1 else 0) := by
    rw [sum_fin_split hww]
  rw [hsplit]
  have h1_le :
      (∑ k : Fin w₁,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 ⟨k.val, by omega⟩) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 ⟨k.val, by omega⟩) j2
            then 1 else 0) ≤ w₁ := by
    calc _ ≤ ∑ _k : Fin w₁, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = w₁ := by simp
  set p1 := explicitSeedEquiv v w₁ r R i1
  set p2 := explicitSeedEquiv v w₁ r R i2
  have hp_ne : (p1.1.1, p1.1.2, p1.2, j1) ≠ (p2.1.1, p2.1.2, p2.2, j2) := by
    intro hEq
    apply hne
    rcases Prod.mk.inj hEq with ⟨h1, hEq2⟩
    rcases Prod.mk.inj hEq2 with ⟨h2, hEq3⟩
    rcases Prod.mk.inj hEq3 with ⟨h3, hj⟩
    have hp : p1 = p2 := Prod.ext (Prod.ext h1 h2) h3
    exact Prod.ext ((explicitSeedEquiv v w₁ r R).injective hp) hj
  have h2_eq :
      (∑ k : Fin w₂,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 ⟨w₁ + k.val, by omega⟩) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 ⟨w₁ + k.val, by omega⟩) j2
            then 1 else 0) =
        ∑ k : Fin w₂,
          if shiftedRow (rsCode3 v w₂ expC3 expC0 expC2 R (explicitWalkSpace v w₁ r) hR hM
              p1.1.1 p1.1.2 p1.2 k) j1 =
            shiftedRow (rsCode3 v w₂ expC3 expC0 expC2 R (explicitWalkSpace v w₁ r) hR hM
              p2.1.1 p2.1.2 p2.2 k) j2
            then 1 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬(w₁ + k.val < w₁) := by omega
    simp [explicitGen, w₁, p1, p2, hnot]
  have h2_le := rsCode3_collision_le hR hM hw2_v hp_ne
  rw [← h2_eq] at h2_le
  have hnat :
      (∑ k : Fin w₁,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 ⟨k.val, by omega⟩) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 ⟨k.val, by omega⟩) j2
            then 1 else 0) +
        (∑ k : Fin w₂,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 ⟨w₁ + k.val, by omega⟩) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 ⟨w₁ + k.val, by omega⟩) j2
            then 1 else 0) ≤ w₁ + (expC3 + expC0 + expC2) := Nat.add_le_add h1_le h2_le
  have hreal :
      (((∑ k : Fin w₁,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 ⟨k.val, by omega⟩) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 ⟨k.val, by omega⟩) j2
            then 1 else 0) +
        (∑ k : Fin w₂,
          if shiftedRow (explicitGen v w w₂ r R hR hM i1 ⟨w₁ + k.val, by omega⟩) j1 =
              shiftedRow (explicitGen v w w₂ r R hR hM i2 ⟨w₁ + k.val, by omega⟩) j2
            then 1 else 0) : ℕ) : ℝ) ≤ (w₁ : ℝ) + ((expC3 + expC0 + expC2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hw1_cast : (w₁ : ℝ) = (w : ℝ) - (w₂ : ℝ) := by
    have : (w₁ : ℝ) + (w₂ : ℝ) = (w : ℝ) := by exact_mod_cast hww
    linarith
  linarith

/-- **Lemma 15 (`thm:explicit-sampler-design`, `AL_june26.tex:438-444`, `L615-621`)**: for prime `v`
`σ ∈ (0, 1/2]`, `σ⁻¹ ^ w ≤ v`, and `w₂ < w < v` (where `w₂ = c₃ + c₀ + c₂ + d_des` with
`d_des = max 1 ⌈4 ln ln (v^(c₃+c₀+c₂)) / ln(σ⁻¹)⌉`), and any alignment factor `1 ≤ R ≤ v ^ c₃`,
the computable generator `explicitGen` has `u = R * M * v ^ c₂ ≤ v ^ (c₃ + c₀ + c₂)` (polynomial
in `v`), is a `(σ⁻¹, σ⁻¹)`-sampler with constant `2`, and is a
`(4 ln ln u / ln(σ⁻¹))`-design. -/
theorem lem_explicit_sampler_design {v w R : ℕ} [Fact (Nat.Prime v)] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hσw : (σ⁻¹) ^ w ≤ (v : ℝ))
    (hwv : w < v)
    (hR1 : 1 ≤ R) (hR : R ≤ v ^ expC3)
    (hw_big : expC3 + expC0 + expC2 +
      max 1 (Nat.ceil (4 * Real.log (Real.log ((v ^ (expC3 + expC0 + expC2) : ℕ) : ℝ)) /
        Real.log (σ⁻¹))) < w) :
    let r := Nat.ceil (Real.log (2 * σ⁻¹) / expBaseGap)
    let dDes := max 1 (Nat.ceil (4 * Real.log (Real.log ((v ^ (expC3 + expC0 + expC2) : ℕ) : ℝ)) /
      Real.log (σ⁻¹)))
    let w₂ := expC3 + expC0 + expC2 + dDes
    let u := explicitSeedSize v (w - w₂) r R
    ∃ (hM : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0),
      let G := explicitGen v w w₂ r R hR hM
      u ≤ v ^ (expC3 + expC0 + expC2) ∧
      IsSampler G σ⁻¹ σ⁻¹ 2 ∧
      IsDesign G (4 * Real.log (Real.log (u : ℝ)) / Real.log (σ⁻¹)) := by
  intro r dDes w₂ u
  have hv_prime : Nat.Prime v := Fact.out
  have hv2 : 2 ≤ v := hv_prime.two_le
  have : NeZero v := ⟨hv_prime.pos.ne'⟩
  obtain ⟨hlam, hdeg⟩ := explicitExpander_power_bounds (v := v) hσ0 hσ1
  have hM : explicitWalkSpace v (w - w₂) r ≤ v ^ expC0 := by
    have hreal : (explicitWalkSpace v (w - w₂) r : ℝ) ≤ ((v ^ expC0 : ℕ) : ℝ) := by
      unfold explicitWalkSpace expC0
      push_cast
      have hw1_le : w - w₂ - 1 ≤ w := by omega
      have hinv1 : 1 ≤ σ⁻¹ := by
        have : (2 : ℝ) ≤ σ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
        linarith
      calc (v : ℝ) * ((expBaseDeg : ℝ) ^ r) ^ (w - w₂ - 1)
          ≤ (v : ℝ) * ((σ⁻¹) ^ expPowConst) ^ (w - w₂ - 1) := by gcongr
        _ = (v : ℝ) * ((σ⁻¹) ^ (w - w₂ - 1)) ^ expPowConst := by
            rw [← pow_mul, mul_comm expPowConst, pow_mul]
        _ ≤ (v : ℝ) * ((σ⁻¹) ^ w) ^ expPowConst := by gcongr
        _ ≤ (v : ℝ) * (v : ℝ) ^ expPowConst := by gcongr
        _ = (v : ℝ) ^ (expPowConst + 1) := by rw [pow_succ']
    exact_mod_cast hreal
  refine ⟨hM, ?_, ?_, ?_⟩
  · -- `u ≤ v ^ (expC3 + expC0 + expC2)`
    unfold u explicitSeedSize
    calc R * explicitWalkSpace v (w - w₂) r * v ^ expC2
        ≤ v ^ expC3 * v ^ expC0 * v ^ expC2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hR hM)
      _ = v ^ (expC3 + expC0 + expC2) := by rw [← pow_add, ← pow_add]
  · -- `IsSampler G σ⁻¹ σ⁻¹ 2`
    have hinv_ge2 : 2 ≤ σ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
    have hlog_inv_pos : 0 < Real.log (σ⁻¹) :=
      Real.log_pos (by linarith)
    set Umax : ℕ := v ^ (expC3 + expC0 + expC2)
    have hlogU_ge1 : 1 ≤ Real.log (Umax : ℝ) := by
      have h2 : (1 / 2 : ℝ) < Real.log (v : ℝ) :=
        (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
          (Real.log_le_log (by norm_num) (by exact_mod_cast hv2))
      have hD : (2 : ℝ) ≤ ((expC3 + expC0 + expC2 : ℕ) : ℝ) := by
        unfold expC2 expC3 expC0 expPowConst; norm_num
      have : Real.log (Umax : ℝ) = ((expC3 + expC0 + expC2 : ℕ) : ℝ) * Real.log (v : ℝ) := by
        simp [Umax, Real.log_pow]
      nlinarith
    have hloglogU_nn : 0 ≤ Real.log (Real.log (Umax : ℝ)) := Real.log_nonneg hlogU_ge1
    have hd_ub : (σ⁻¹) ^ (w₂ - (expC3 + expC0 + expC2)) ≤
        σ⁻¹ * (Real.log (Umax : ℝ)) ^ 4 := by
      have hsub : w₂ - (expC3 + expC0 + expC2) = dDes := by simp only [w₂]; omega
      rw [hsub]
      set q : ℝ := 4 * Real.log (Real.log (Umax : ℝ)) / Real.log (σ⁻¹)
      have hq_nn : 0 ≤ q := div_nonneg (by positivity) hlog_inv_pos.le
      have hd_le : (dDes : ℝ) ≤ q + 1 := by
        dsimp only [dDes]
        rcases le_or_gt 1 (Nat.ceil q) with h1 | h1
        · rw [max_eq_right h1]; exact (Nat.ceil_lt_add_one hq_nn).le
        · rw [max_eq_left h1.le]; push_cast; linarith
      have hlog_lhs : Real.log ((σ⁻¹) ^ dDes) ≤ Real.log (σ⁻¹ * (Real.log (Umax : ℝ)) ^ 4) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have hmul : q * Real.log (σ⁻¹) = 4 * Real.log (Real.log (Umax : ℝ)) :=
          div_mul_cancel₀ _ hlog_inv_pos.ne'
        calc (dDes : ℝ) * Real.log (σ⁻¹) ≤ (q + 1) * Real.log (σ⁻¹) :=
              mul_le_mul_of_nonneg_right hd_le hlog_inv_pos.le
          _ = q * Real.log (σ⁻¹) + Real.log (σ⁻¹) := by ring
          _ = Real.log (σ⁻¹) + 4 * Real.log (Real.log (Umax : ℝ)) := by rw [hmul]; ring
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_lhs
    have hw2_lt_w : w₂ < w := by dsimp only [w₂, dDes, Umax] at hw_big ⊢; omega
    exact prop_G_is_sampler hσ0 hσ1 (by omega) (by dsimp only [w₂, dDes]; omega)
      (by omega) hR1 hR hM hlam hd_ub
  · -- `IsDesign G (4 * log (log u) / log (σ⁻¹))`
    have hw2_lt_w : w₂ < w := by dsimp only [w₂, dDes] at hw_big ⊢; omega
    have hdes0 := prop_G_is_design (v := v) (w := w) (w₂ := w₂) (r := r) (R := R)
      (by omega) (by omega) hR hM
    refine hdes0.mono ?_
    have hinv_ge2 : 2 ≤ σ⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hσ0]; simpa using hσ1
    have hlog_inv_pos : 0 < Real.log (σ⁻¹) := Real.log_pos (by linarith)
    have hu_pos : 0 < u := by
      unfold u explicitSeedSize explicitWalkSpace expBaseDeg; positivity
    have hu_ge2 : 2 ≤ u := by
      unfold u explicitSeedSize explicitWalkSpace expBaseDeg
      have h1 : 1 ≤ R * (v * ((2 * 257 ^ 12) ^ r) ^ (w - w₂ - 1)) :=
        Nat.mul_pos hR1 (Nat.mul_pos hv_prime.pos
          (Nat.pow_pos (Nat.pow_pos (by norm_num : 0 < 2 * 257 ^ 12))))
      have hvc2 : 2 ≤ v ^ expC2 := by
        calc 2 ≤ v := hv2
          _ = v ^ 1 := (pow_one v).symm
          _ ≤ v ^ expC2 := Nat.pow_le_pow_right hv_prime.pos (by unfold expC2; omega)
      calc 2 ≤ 1 * v ^ expC2 := by linarith
        _ ≤ R * (v * ((2 * 257 ^ 12) ^ r) ^ (w - w₂ - 1)) * v ^ expC2 := Nat.mul_le_mul_right _ h1
    have hu_le_Umax : u ≤ v ^ (expC3 + expC0 + expC2) := by
      unfold u explicitSeedSize
      calc R * explicitWalkSpace v (w - w₂) r * v ^ expC2
          ≤ v ^ expC3 * v ^ expC0 * v ^ expC2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hR hM)
        _ = v ^ (expC3 + expC0 + expC2) := by rw [← pow_add, ← pow_add]
    have hlog_u_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
    have hloglog_le : Real.log (Real.log (u : ℝ)) ≤
        Real.log (Real.log ((v ^ (expC3 + expC0 + expC2) : ℕ) : ℝ)) :=
      Real.log_le_log hlog_u_pos (Real.log_le_log (by positivity) (by exact_mod_cast hu_le_Umax))
    have hd_ge : 4 * Real.log (Real.log ((v ^ (expC3 + expC0 + expC2) : ℕ) : ℝ)) / Real.log (σ⁻¹) ≤
        (dDes : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hsub : (w₂ : ℝ) - ((expC3 + expC0 + expC2 : ℕ) : ℝ) = (dDes : ℝ) := by
      dsimp only [w₂]; push_cast; ring
    rw [hsub]
    have hquot : 4 * Real.log (Real.log (u : ℝ)) / Real.log (σ⁻¹) ≤
        4 * Real.log (Real.log ((v ^ (expC3 + expC0 + expC2) : ℕ) : ℝ)) / Real.log (σ⁻¹) := by
      gcongr
    exact hquot.trans hd_ge


end Papers.arxiv_2406_19467
