module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Aurzada, Leif Döring, Helmut H.
   Pitters, "Occupation times and areas derived from random sampling", arXiv:2406.09886,
   https://arxiv.org/abs/2406.09886, DOI: https://doi.org/10.1214/25-aihp1561. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Papers.arxiv_2406_09886.LevyOccupation
public import TauCeti.Probability.Distributions.Beta.Basic

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Monomial Volterra Convolutions and the Stirling Partition Identity

This module formalizes Lemma `lem:monomials_convolution` and the rising-factorial / unsigned
Stirling partition identity used to deduce the Getoor–Sharpe equivalence (`cor:GS`) in
Section 2.2.1 of Aurzada, Döring, and Pitters (*Occupation times and areas derived from random
sampling*, `arXiv:2406.09886`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.09886».monomials_halfLineConv_rpow`,
  `Papers.«arxiv-2406.09886».monomials_volConvList`, and
  `Papers.«arxiv-2406.09886».monomials_finpartitionVolConv`: Volterra convolutions of real power
  monomials `s ↦ s ^ (a_k - 1)` (`lem:monomials_convolution`) and their specialization to block
  cardinalities `B.card - 1` of a finite partition `ρ` of `Fin m`.
- `Papers.«arxiv-2406.09886».sum_finpartition_pow_card_mul_factorial` and
  `Papers.«arxiv-2406.09886».sum_finpartition_pow_card_mul_factorial_eq_stirlingFirst`: identity
  equating `∑_{ρ ∈ 𝒫_m} c^{|ρ|} ∏_{B ∈ ρ} (|B| - 1)!` with the rising factorial
  `∏_{k=0}^{m-1} (c + k)` and its unsigned Stirling polynomial `∑_{b=0}^m s(m, b) c^b`.

## Source correspondence

- `occupation_time.tex`: Section 2.2.1 (`lem:monomials_convolution`
  and Stirling/rising-factorial computation, lines 783–839).
-/

@[expose] public section

namespace Papers.arxiv_2406_09886

open MeasureTheory ProbabilityTheory Topology Set Filter Polynomial
open scoped ENNReal NNReal

/-! ### 1. Volterra convolutions of monomials (`lem:monomials_convolution`) -/

section MonomialConvolutions

/-- Two-factor real-exponent Volterra convolution: for `a > 0`, `b > 0`, and `t > 0`,
`halfLineConv (s ↦ s ^ (a - 1)) (s ↦ s ^ (b - 1)) t = beta a b * t ^ (a + b - 1)`. -/
theorem monomials_halfLineConv_rpow {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    halfLineConv (fun s : ℝ ↦ s ^ (a - 1)) (fun s : ℝ ↦ s ^ (b - 1)) t =
      ProbabilityTheory.beta a b * t ^ (a + b - 1) := by
  rw [halfLineConv_eq_intervalIntegral _ _ ht.le]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun s : ℝ ↦ s ^ (a - 1) * (t - s) ^ (b - 1)) (a := (0 : ℝ)) (b := 1) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hmul : ∫ s in (0 : ℝ)..t, s ^ (a - 1) * (t - s) ^ (b - 1) =
      t * ∫ x in (0 : ℝ)..1, (t * x) ^ (a - 1) * (t - t * x) ^ (b - 1) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [hmul, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have heq : EqOn (fun u : ℝ ↦ (t * u) ^ (a - 1) * (t - t * u) ^ (b - 1))
      (fun u : ℝ ↦ t ^ (a + b - 2) * (u ^ (a - 1) * (1 - u) ^ (b - 1))) (Ioo 0 1) := by
    intro u ⟨hu0, hu1⟩
    dsimp only
    rw [show t - t * u = t * (1 - u) by ring, Real.mul_rpow ht.le hu0.le,
      Real.mul_rpow ht.le (sub_nonneg.mpr hu1.le)]
    calc (t ^ (a - 1) * u ^ (a - 1)) * (t ^ (b - 1) * (1 - u) ^ (b - 1))
        = (t ^ (a - 1) * t ^ (b - 1)) * (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by ring
      _ = t ^ (a + b - 2) * (u ^ (a - 1) * (1 - u) ^ (b - 1)) := by
          rw [← Real.rpow_add ht]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  calc t * (t ^ (a + b - 2) * ProbabilityTheory.beta a b)
      = ProbabilityTheory.beta a b * (t * t ^ (a + b - 2)) := by ring
    _ = ProbabilityTheory.beta a b * t ^ (a + b - 1) := by
        conv_rhs => rw [show a + b - 1 = 1 + (a + b - 2) by ring, Real.rpow_add ht, Real.rpow_one]

private lemma monomials_volConvList_succ (n : ℕ) {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {t : ℝ} (ht : 0 < t) :
    volConvList (List.ofFn fun k : Fin (n + 1) ↦ fun s : ℝ ↦ s ^ (a k - 1)) t =
      (Real.Gamma (∑ k : Fin (n + 1), a k))⁻¹ * (∏ k : Fin (n + 1), Real.Gamma (a k)) *
        t ^ ((∑ k : Fin (n + 1), a k) - 1) := by
  induction n generalizing t with
  | zero =>
    simp [inv_mul_cancel₀ (Real.Gamma_pos_of_pos (ha 0)).ne']
  | succ n ih =>
    let S : ℝ := ∑ j : Fin (n + 1), a j.succ
    have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ ha j.succ) Finset.univ_nonempty
    let C : ℝ := (Real.Gamma S)⁻¹ * ∏ j : Fin (n + 1), Real.Gamma (a j.succ)
    obtain ⟨g, gs, hgs⟩ : ∃ g gs,
        List.ofFn (fun j : Fin (n + 1) ↦ fun s : ℝ ↦ s ^ (a j.succ - 1)) = g :: gs :=
      ⟨_, _, List.ofFn_succ⟩
    rw [List.ofFn_succ, hgs, volConvList_cons_cons, ← hgs, halfLineConv_comm,
      halfLineConv_eq_intervalIntegral _ _ ht.le, intervalIntegral.integral_of_le ht.le]
    have hcongr : EqOn (fun s : ℝ ↦
          volConvList (List.ofFn fun j : Fin (n + 1) ↦ fun u : ℝ ↦ u ^ (a j.succ - 1)) s *
            (t - s) ^ (a 0 - 1))
        (fun s : ℝ ↦ C * (s ^ (S - 1) * (t - s) ^ (a 0 - 1))) (Ioc 0 t) := fun s ⟨hs0, _⟩ ↦ by
      dsimp only; rw [ih (fun j ↦ ha j.succ) hs0]; dsimp only [C, S]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul,
      ← intervalIntegral.integral_of_le ht.le,
      ← halfLineConv_eq_intervalIntegral (fun s : ℝ ↦ s ^ (S - 1)) (fun s : ℝ ↦ s ^ (a 0 - 1))
        ht.le,
      halfLineConv_comm, monomials_halfLineConv_rpow (ha 0) hS_pos ht, ProbabilityTheory.beta,
      Fin.sum_univ_succ, Fin.prod_univ_succ]
    dsimp only [C, S]
    rw [div_eq_mul_inv]
    have hS_inv : (Real.Gamma (∑ j : Fin (n + 1), a j.succ))⁻¹ *
        Real.Gamma (∑ j : Fin (n + 1), a j.succ) = 1 :=
      inv_mul_cancel₀ (Real.Gamma_pos_of_pos hS_pos).ne'
    linear_combination (Real.Gamma (a 0 + ∑ j : Fin (n + 1), a j.succ))⁻¹ *
      Real.Gamma (a 0) * (∏ j : Fin (n + 1), Real.Gamma (a j.succ)) *
      t ^ (a 0 + ∑ j : Fin (n + 1), a j.succ - 1) * hS_inv

/-- **`m`-fold Volterra convolution of monomials** (`lem:monomials_convolution`): for `m ≥ 1`,
positive exponents `a : Fin m → ℝ`, and `t > 0`,
`volConvList (List.ofFn fun k ↦ s ↦ s ^ (a k - 1)) t =
  (Γ(∑ a_k))⁻¹ * (∏ Γ(a_k)) * t ^ ((∑ a_k) - 1)`. -/
theorem monomials_volConvList {m : ℕ} (hm : 1 ≤ m) {a : Fin m → ℝ} (ha : ∀ k, 0 < a k)
    {t : ℝ} (ht : 0 < t) :
    volConvList (List.ofFn fun k : Fin m ↦ fun s : ℝ ↦ s ^ (a k - 1)) t =
      (Real.Gamma (∑ k : Fin m, a k))⁻¹ * (∏ k : Fin m, Real.Gamma (a k)) *
        t ^ ((∑ k : Fin m, a k) - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact monomials_volConvList_succ n ha ht

private lemma volConvList_scale {L : List (ℝ → ℝ)} (hL : L ≠ []) (c t : ℝ) :
    volConvList (L.map fun f u ↦ f u * c) t = c ^ L.length * volConvList L t := by
  induction L generalizing t with
  | nil => exact absurd rfl hL
  | cons f L ih =>
    cases L with
    | nil => simp [volConvList_singleton]; ring
    | cons g gs =>
      simp only [List.map_cons, volConvList_cons_cons, List.length_cons]
      have h1 : (fun u ↦ f u * c) = fun u ↦ c * f u := funext fun u ↦ mul_comm _ _
      have h2 : volConvList ((fun u ↦ g u * c) :: gs.map fun h u ↦ h u * c) =
          fun s ↦ c ^ (g :: gs).length * volConvList (g :: gs) s := funext fun s ↦ by
        simpa using ih (List.cons_ne_nil g gs) s
      rw [h1, h2, halfLineConv_const_mul, halfLineConv_mul_const, List.length_cons]
      ring

/-- **Partition monomial convolution**: for `m ≥ 1`, any partition `ρ` of `Fin m`, `c : ℝ`, and
`s ≥ 0`,
`finpartitionVolConv ρ (fun B u ↦ u ^ (B.card - 1) * c) s =
  c ^ ρ.parts.card * ((∏ B ∈ ρ.parts, (B.card - 1)!) / (m - 1)!) * s ^ (m - 1)`. -/
theorem monomials_finpartitionVolConv {m : ℕ} (hm : 1 ≤ m)
    (ρ : Finpartition (Finset.univ : Finset (Fin m))) (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    finpartitionVolConv ρ (fun B u ↦ u ^ (B.card - 1) * c) s =
      c ^ ρ.parts.card *
        ((∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ)) / ((m - 1).factorial : ℝ)) *
          s ^ (m - 1) := by
  have hparts_ne : ρ.parts.Nonempty :=
    ρ.parts_nonempty (Finset.Nonempty.ne_empty ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  let L : List (Finset (Fin m)) := ρ.parts.toList
  have hL_len : L.length = ρ.parts.card := Finset.length_toList ρ.parts
  have hL_pos : 1 ≤ L.length := hL_len ▸ Finset.card_pos.mpr hparts_ne
  rw [finpartitionVolConv_perm ρ (F := fun B u ↦ u ^ (B.card - 1) * c) (List.Perm.refl L)
      (fun _ _ ↦ ((measurable_id.pow_const _).mul measurable_const).aestronglyMeasurable)
      (fun B _ T _ ↦ ⟨(T + 1) ^ (B.card - 1) * |c|, by positivity, fun u ⟨hu0, huT⟩ ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu0.le _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0.le (by linarith) _) (abs_nonneg c)⟩)
      hs,
    show (L.map fun B u ↦ u ^ (B.card - 1) * c) =
      (L.map (fun B : Finset (Fin m) ↦ fun u : ℝ ↦ u ^ (B.card - 1))).map (fun f u ↦ f u * c)
      from by rw [List.map_map]; rfl,
    volConvList_scale (by simp [List.length_pos_iff.mp hL_pos]) c s, List.length_map, hL_len]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · by_cases hcard1 : ρ.parts.card = 1
    · obtain ⟨B₀, hB₀⟩ := Finset.card_eq_one.mp hcard1
      have hsup := ρ.sup_parts; rw [hB₀, Finset.sup_singleton, id_eq] at hsup
      have hL_sing : L = [B₀] := by dsimp only [L]; rw [hB₀, Finset.toList_singleton]
      rw [hL_sing, List.map_singleton, volConvList_singleton, hB₀, Finset.prod_singleton,
        hsup, Finset.card_univ, Fintype.card_fin,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))), mul_one]
    · have hm2 : 2 ≤ m := by
        have hle := ρ.card_parts_le_card; rw [Finset.card_univ, Fintype.card_fin] at hle
        have := Finset.card_pos.mpr hparts_ne; omega
      have hzero : volConvList (L.map fun B : Finset (Fin m) ↦ fun u : ℝ ↦ u ^ (B.card - 1)) 0 =
          0 := by
        rcases hL : L with _ | ⟨B₁, _ | ⟨B₂, Bs⟩⟩
        · rw [hL, List.length_nil] at hL_pos; omega
        · rw [hL, List.length_singleton] at hL_len; exact absurd hL_len.symm hcard1
        · simp [volConvList_cons_cons]
      rw [hzero, mul_zero, zero_pow (by omega : m - 1 ≠ 0), mul_zero]
  · let a : Fin L.length → ℝ := fun k ↦ ((L[k.val]).card : ℝ)
    have ha_pos : ∀ k : Fin L.length, 0 < a k := fun k ↦ Nat.cast_pos.mpr (Finset.card_pos.mpr
      (ρ.nonempty_of_mem_parts (Finset.mem_toList.mp (List.getElem_mem k.isLt))))
    have hlist_eq : (L.map fun B : Finset (Fin m) ↦ fun u : ℝ ↦ u ^ (B.card - 1)) =
        List.ofFn (fun k : Fin L.length ↦ fun u : ℝ ↦ u ^ (a k - 1)) := by
      refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
      have hiL : i < L.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_ofFn]; ext u
      have hcard_pos : 1 ≤ L[i].card := Finset.card_pos.mpr
        (ρ.nonempty_of_mem_parts (Finset.mem_toList.mp (List.getElem_mem hiL)))
      dsimp only [a]
      rw [show (L[i].card : ℝ) - 1 = ((L[i].card - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hcard_pos, Nat.cast_one], Real.rpow_natCast]
    rw [hlist_eq, monomials_volConvList hL_pos ha_pos hs_pos]
    have hsum_a : ∑ k : Fin L.length, a k = (m : ℝ) := by
      rw [Fin.sum_univ_fun_getElem L (fun B ↦ (B.card : ℝ))]
      dsimp only [L]
      rw [Finset.sum_map_toList, ← Nat.cast_sum, ρ.sum_card_parts, Finset.card_univ,
        Fintype.card_fin]
    have hprod_a : ∏ k : Fin L.length, Real.Gamma (a k) =
        ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) := by
      rw [Fin.prod_univ_fun_getElem L (fun B ↦ Real.Gamma (B.card : ℝ))]
      dsimp only [L]; rw [Finset.prod_map_toList]
      refine Finset.prod_congr rfl fun B hB ↦ ?_
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr (ρ.nonempty_of_mem_parts hB)
      rw [show (B.card : ℝ) = ((B.card - 1 : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub hB_pos, Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]
    rw [hsum_a, hprod_a,
      show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hm, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]; ring

end MonomialConvolutions

/-! ### 2. Rising-factorial / Stirling partition identity -/

section PartitionStirlingSum

private def castSuccFilter {n : ℕ} (C : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter (·.castSucc ∈ C)

private lemma last_notMem_map_castSucc {n : ℕ} (B : Finset (Fin n)) :
    Fin.last n ∉ B.map Fin.castSuccEmb := by
  rintro hm; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm; exact Fin.castSucc_ne_last i hi

private lemma disjoint_map_castSucc {n : ℕ} {X Y : Finset (Fin n)} (h : Disjoint X Y) :
    Disjoint (X.map Fin.castSuccEmb) (Y.map Fin.castSuccEmb) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx1; obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hx2
  exact Finset.disjoint_left.mp h hi (Fin.castSuccEmb.injective hij ▸ hj)

private def fpInsertLast {n : ℕ} (ρ : Finpartition (Finset.univ : Finset (Fin n)))
    (B₀ : Finset (Fin n)) (hB₀ : B₀ ∈ ρ.parts) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) where
  parts := insert (insert (Fin.last n) (B₀.map Fin.castSuccEmb))
    ((ρ.parts.erase B₀).map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
      Finset.mem_erase] at hA hB
    rcases hA with rfl | ⟨A', ⟨hAne, hA'⟩, rfl⟩ <;> rcases hB with rfl | ⟨B', ⟨hBne, hB'⟩, rfl⟩
    · exact absurd rfl hAB
    · exact Finset.disjoint_insert_left.mpr
        ⟨last_notMem_map_castSucc B', disjoint_map_castSucc (ρ.disjoint hB₀ hB' hBne.symm)⟩
    · exact Finset.disjoint_insert_right.mpr
        ⟨last_notMem_map_castSucc A', disjoint_map_castSucc (ρ.disjoint hA' hB₀ hAne)⟩
    · exact disjoint_map_castSucc (ρ.disjoint hA' hB' fun h ↦ hAB (congrArg _ h))
  sup_parts := by
    ext x; simp only [Finset.sup_insert, id_eq, Finset.mem_union, Finset.mem_insert,
      Finset.mem_univ, iff_true]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · obtain ⟨B, hB, hiB⟩ := ρ.exists_mem (Finset.mem_univ i)
      by_cases hBB₀ : B = B₀
      · subst hBB₀; exact Or.inl (Or.inr (Finset.mem_map_of_mem _ hiB))
      · exact Or.inr (Finset.mem_sup.mpr ⟨B.map Fin.castSuccEmb,
          by simp [Finset.mem_erase, hBB₀, hB], Finset.mem_map_of_mem _ hiB⟩)
    · exact Or.inl (Or.inl rfl)
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_map, Finset.mem_erase,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.map_eq_empty]
    rintro (h | ⟨B, ⟨_, hB⟩, h0⟩)
    · exact Finset.insert_ne_empty _ _ h.symm
    · exact ρ.ne_empty hB h0

private def fpSingleLast {n : ℕ} (ρ : Finpartition (Finset.univ : Finset (Fin n))) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) where
  parts := insert {Fin.last n} (ρ.parts.map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at hA hB
    rcases hA with rfl | ⟨A', hA', rfl⟩ <;> rcases hB with rfl | ⟨B', hB', rfl⟩
    · exact absurd rfl hAB
    · exact Finset.disjoint_singleton_left.mpr (last_notMem_map_castSucc B')
    · exact Finset.disjoint_singleton_right.mpr (last_notMem_map_castSucc A')
    · exact disjoint_map_castSucc (ρ.disjoint hA' hB' fun h ↦ hAB (congrArg _ h))
  sup_parts := by
    ext x; simp only [Finset.sup_insert, id_eq, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_univ, iff_true]
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · obtain ⟨B, hB, hiB⟩ := ρ.exists_mem (Finset.mem_univ i)
      exact Or.inr (Finset.mem_sup.mpr ⟨B.map Fin.castSuccEmb, by simp [hB],
        Finset.mem_map_of_mem _ hiB⟩)
    · exact Or.inl rfl
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_map,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.map_eq_empty]
    rintro (h | ⟨B, hB, h0⟩)
    · exact Finset.singleton_ne_empty _ h.symm
    · exact ρ.ne_empty hB h0

private def fpRestrict {n : ℕ} (σ : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin n)) where
  parts := (σ.parts.image castSuccFilter).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    simp only [Finset.coe_erase, Finset.coe_image, Set.mem_sdiff, Set.mem_image, Finset.mem_coe,
      Set.mem_singleton_iff] at hA hB
    obtain ⟨⟨CA, hCA, rfl⟩, _⟩ := hA; obtain ⟨⟨CB, hCB, rfl⟩, _⟩ := hB
    change Disjoint (castSuccFilter CA) (castSuccFilter CB)
    rw [Finset.disjoint_left]; intro i hiA hiB
    simp only [castSuccFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    exact Finset.disjoint_left.mp (σ.disjoint hCA hCB fun h ↦ hAB (congrArg _ h)) hiA hiB
  sup_parts := by
    ext i; simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      iff_true]
    obtain ⟨C, hC, hiC⟩ := σ.exists_mem (Finset.mem_univ i.castSucc)
    have hiF : i ∈ castSuccFilter C := by simp [castSuccFilter, hiC]
    exact ⟨castSuccFilter C, ⟨Finset.nonempty_iff_ne_empty.mp ⟨i, hiF⟩, C, hC, rfl⟩, hiF⟩
  bot_notMem := Finset.notMem_erase ∅ _

/-- **Rising-factorial partition identity**: for `m ≥ 1` and `c : ℝ`, summing
`c ^ |ρ| * ∏_{B ∈ ρ} (|B| - 1)!` over all partitions `ρ` of `Fin m` yields the rising factorial
`∏_{k=0}^{m-1} (c + k)`. -/
theorem sum_finpartition_pow_card_mul_factorial {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        c ^ ρ.parts.card * ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) =
      ∏ k ∈ Finset.range m, (c + (k : ℝ)) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n with
  | zero =>
    have hu : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) =
        {Finpartition.indiscrete Finset.univ_nonempty.ne_empty} := by
      ext ρ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext B
      simp only [Finpartition.indiscrete_parts, Finset.mem_singleton]
      have hsub : ∀ {A : Finset (Fin 1)}, A ∈ ρ.parts → A = Finset.univ := fun {A} hA ↦
        Finset.Subset.antisymm (ρ.le hA) fun x _ ↦ by
          obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (ρ.ne_empty hA)
          simpa [Subsingleton.elim x y] using hy
      exact ⟨hsub, fun h ↦ by
        subst h; obtain ⟨B₀, hB₀⟩ := ρ.parts_nonempty Finset.univ_nonempty.ne_empty
        exact hsub hB₀ ▸ hB₀⟩
    rw [hu, Finset.sum_singleton]; simp [Finset.range_one]
  | succ n ih =>
    let w : ∀ {k : ℕ}, Finpartition (Finset.univ : Finset (Fin k)) → ℝ :=
      fun ρ ↦ c ^ ρ.parts.card * ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ)
    change ∑ σ : Finpartition (Finset.univ : Finset (Fin (n + 2))), w σ =
      ∏ k ∈ Finset.range (n + 2), (c + (k : ℝ))
    have hmap_not : ∀ D : Finset (Fin (n + 2)), Fin.last (n + 1) ∉ D →
        (castSuccFilter D).map Fin.castSuccEmb = D := fun D hD ↦ by
      ext x; simp only [Finset.mem_map, Fin.castSuccEmb_apply, castSuccFilter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hx⟩ ↦ hx ▸ hi, fun hx ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
      · exact ⟨i, hx, rfl⟩
      · exact absurd hx hD
    have hmap_in : ∀ D : Finset (Fin (n + 2)), Fin.last (n + 1) ∈ D →
        insert (Fin.last (n + 1)) ((castSuccFilter D).map Fin.castSuccEmb) = D := fun D hD ↦ by
      ext x; simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, castSuccFilter,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim (· ▸ hD) fun ⟨i, hi, hx⟩ ↦ hx ▸ hi, fun hx ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
      · exact Or.inr ⟨i, hx, rfl⟩
      · exact Or.inl rfl
    have hcf_map : ∀ B : Finset (Fin (n + 1)), castSuccFilter (B.map Fin.castSuccEmb) = B :=
      fun B ↦ by ext i; simp [castSuccFilter]
    have hcf_ins : ∀ B : Finset (Fin (n + 1)),
        castSuccFilter (insert (Fin.last (n + 1)) (B.map Fin.castSuccEmb)) = B := fun B ↦ by
      ext i; simp [castSuccFilter, Fin.castSucc_ne_last]
    have hfp_sing : ∀ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))),
        fpRestrict (fpSingleLast ρ) = ρ := fun ρ ↦ by
      ext B; change B ∈ ((fpSingleLast ρ).parts.image castSuccFilter).erase ∅ ↔ B ∈ ρ.parts
      simp only [fpSingleLast, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
        Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      refine ⟨?_, fun hB ↦ ⟨ρ.ne_empty hB, _, Or.inr ⟨B, hB, rfl⟩, hcf_map B⟩⟩
      rintro ⟨hB, C, rfl | ⟨A, hA, rfl⟩, hpre⟩
      · exfalso; apply hB; rw [← hpre]; ext i; simp [castSuccFilter, Fin.castSucc_ne_last]
      · rwa [← hpre, hcf_map]
    have hfp_ins : ∀ (ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))))
        {B₀ : Finset (Fin (n + 1))} (hB₀ : B₀ ∈ ρ.parts), fpRestrict (fpInsertLast ρ B₀ hB₀) = ρ :=
      fun ρ B₀ hB₀ ↦ by
        ext B
        change B ∈ ((fpInsertLast ρ B₀ hB₀).parts.image castSuccFilter).erase ∅ ↔ B ∈ ρ.parts
        simp only [fpInsertLast, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
          Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
        refine ⟨?_, fun hB ↦ ?_⟩
        · rintro ⟨_, C, rfl | ⟨A, ⟨_, hA⟩, rfl⟩, hpre⟩
          · rw [← hpre, hcf_ins]; exact hB₀
          · rwa [← hpre, hcf_map]
        · by_cases hBB₀ : B = B₀
          · subst hBB₀; exact ⟨ρ.ne_empty hB, _, Or.inl rfl, hcf_ins B⟩
          · exact ⟨ρ.ne_empty hB, _, Or.inr ⟨B, ⟨hBB₀, hB⟩, rfl⟩, hcf_map B⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ : Finpartition (Finset.univ : Finset (Fin (n + 2))) ↦ {Fin.last (n + 1)} ∈ σ.parts)]
    have hS1 : (∑ σ ∈ Finset.univ.filter
        (fun σ : Finpartition (Finset.univ : Finset (Fin (n + 2))) ↦
          {Fin.last (n + 1)} ∈ σ.parts), w σ) =
        c * ∑ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))), w ρ := by
      have himg1 : Finset.univ.filter
          (fun σ : Finpartition (Finset.univ : Finset (Fin (n + 2))) ↦
            {Fin.last (n + 1)} ∈ σ.parts) = Finset.univ.image (fpSingleLast (n := n + 1)) := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hsing ↦ ⟨fpRestrict σ, ?_⟩,
          fun ⟨ρ, h⟩ ↦ h ▸ show {Fin.last (n + 1)} ∈ (fpSingleLast ρ).parts from
            Finset.mem_insert_self _ _⟩
        have hp : σ.part (Fin.last (n + 1)) = ({Fin.last (n + 1)} : Finset (Fin (n + 2))) :=
          σ.part_eq_of_mem hsing (Finset.mem_singleton_self _)
        ext D
        change D ∈ insert {Fin.last (n + 1)} (((σ.parts.image castSuccFilter).erase ∅).map
            (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding) ↔ D ∈ σ.parts
        simp only [Finset.mem_insert, Finset.mem_map, RelEmbedding.coe_toEmbedding,
          Finset.mapEmbedding_apply, Finset.mem_erase, Finset.mem_image]
        refine ⟨?_, fun hD ↦ ?_⟩
        · rintro (rfl | ⟨B, ⟨hB, C, hC, rfl⟩, rfl⟩)
          · exact hsing
          · have hCne : C ≠ {Fin.last (n + 1)} := by
              rintro rfl; apply hB; ext i; simp [castSuccFilter, Fin.castSucc_ne_last]
            rwa [hmap_not C fun hm ↦ hCne (hp ▸ σ.part_eq_of_mem hC hm).symm]
        · by_cases hDeq : D = {Fin.last (n + 1)}
          · exact Or.inl hDeq
          · have hm := hmap_not D fun hm ↦ hDeq (hp ▸ σ.part_eq_of_mem hD hm).symm
            refine Or.inr ⟨castSuccFilter D, ⟨fun he ↦ ?_, D, hD, rfl⟩, hm⟩
            rw [he, Finset.map_empty] at hm; exact σ.ne_empty hD hm.symm
      rw [himg1, Finset.sum_image (fun ρ₁ _ ρ₂ _ h ↦ by
          have := congrArg fpRestrict h; rwa [hfp_sing, hfp_sing] at this), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      have hnot : {Fin.last (n + 1)} ∉
          ρ.parts.map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding := by
        simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
        rintro ⟨A, _, hmap⟩
        exact last_notMem_map_castSucc A (hmap.symm ▸ Finset.mem_singleton_self _)
      dsimp only [w, fpSingleLast]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, pow_succ, Finset.prod_insert hnot,
        Finset.card_singleton, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
        Finset.prod_map]
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map]; ring
    have hS2 : (∑ σ ∈ Finset.univ.filter
        (fun σ : Finpartition (Finset.univ : Finset (Fin (n + 2))) ↦
          ¬ ({Fin.last (n + 1)} ∈ σ.parts)), w σ) =
        ((n + 1 : ℕ) : ℝ) * ∑ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))), w ρ := by
      have himg : Finset.univ.filter
          (fun σ : Finpartition (Finset.univ : Finset (Fin (n + 2))) ↦
            ¬ ({Fin.last (n + 1)} ∈ σ.parts)) =
          Finset.univ.image
            (fun p : Σ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))),
              {B // B ∈ ρ.parts} ↦ fpInsertLast p.1 p.2.1 p.2.2) := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        refine ⟨fun hnsing ↦ ?_, fun ⟨⟨ρ, ⟨B₀, hB₀⟩⟩, h⟩ ↦ ?_⟩
        · set C₀ := σ.part (Fin.last (n + 1))
          have hC_mem : C₀ ∈ σ.parts := σ.part_mem.mpr (Finset.mem_univ _)
          have hlast_mem : Fin.last (n + 1) ∈ C₀ := σ.mem_part (Finset.mem_univ _)
          have hB₀_ne : castSuccFilter C₀ ≠ ∅ := fun he ↦ by
            have hm := hmap_in C₀ hlast_mem; rw [he, Finset.map_empty, insert_empty_eq] at hm
            exact hnsing (hm ▸ hC_mem)
          refine ⟨⟨fpRestrict σ, ⟨castSuccFilter C₀,
            Finset.mem_erase.mpr ⟨hB₀_ne, Finset.mem_image.mpr ⟨C₀, hC_mem, rfl⟩⟩⟩⟩, ?_⟩
          ext D
          change D ∈ insert (insert (Fin.last (n + 1)) ((castSuccFilter C₀).map Fin.castSuccEmb))
              ((((σ.parts.image castSuccFilter).erase ∅).erase (castSuccFilter C₀)).map
                (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding) ↔ D ∈ σ.parts
          simp only [Finset.mem_insert, Finset.mem_map, RelEmbedding.coe_toEmbedding,
            Finset.mapEmbedding_apply, Finset.mem_erase, Finset.mem_image]
          refine ⟨?_, fun hD ↦ ?_⟩
          · rintro (rfl | ⟨B, ⟨hBne, _, C, hC, rfl⟩, rfl⟩)
            · rwa [hmap_in C₀ hlast_mem]
            · rwa [hmap_not C fun hm ↦ hBne (congrArg _ (σ.part_eq_of_mem hC hm).symm)]
          · by_cases hDC₀ : D = C₀
            · subst hDC₀; exact Or.inl (hmap_in C₀ hlast_mem).symm
            · have hm := hmap_not D fun hm ↦ hDC₀ (σ.part_eq_of_mem hD hm).symm
              have hBne : castSuccFilter D ≠ ∅ := fun he ↦ by
                rw [he, Finset.map_empty] at hm; exact σ.ne_empty hD hm.symm
              have hBne0 : castSuccFilter D ≠ castSuccFilter C₀ := fun he ↦ by
                obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
                have hi' : i ∈ castSuccFilter C₀ := he ▸ hi
                simp only [castSuccFilter, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
                exact Finset.disjoint_left.mp (σ.disjoint hD hC_mem hDC₀) hi hi'
              exact Or.inr ⟨castSuccFilter D, ⟨hBne0, hBne, D, hD, rfl⟩, hm⟩
        · rw [← h]; simp only [fpInsertLast, Finset.mem_insert, Finset.mem_map,
            RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_erase, not_or]
          refine ⟨fun heq ↦ ?_, fun ⟨A, _, hmap⟩ ↦
            last_notMem_map_castSucc A (hmap.symm ▸ Finset.mem_singleton_self _)⟩
          obtain ⟨i, hi⟩ := ρ.nonempty_of_mem_parts hB₀
          exact Fin.castSucc_ne_last i (Finset.mem_singleton.mp
            (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hi)))
      have hinj : Function.Injective
          (fun p : Σ ρ : Finpartition (Finset.univ : Finset (Fin (n + 1))),
            {B // B ∈ ρ.parts} ↦ fpInsertLast p.1 p.2.1 p.2.2) := by
        rintro ⟨ρ₁, B₁, hB₁⟩ ⟨ρ₂, B₂, hB₂⟩ h
        have hρ : ρ₁ = ρ₂ := by
          have := congrArg fpRestrict h; rwa [hfp_ins ρ₁ hB₁, hfp_ins ρ₂ hB₂] at this
        subst hρ
        have hp : ∀ (B : Finset (Fin (n + 1))) (hB : B ∈ ρ₁.parts),
            (fpInsertLast ρ₁ B hB).part (Fin.last _) =
              insert (Fin.last _) (B.map Fin.castSuccEmb) :=
          fun B hB ↦ (fpInsertLast ρ₁ B hB).part_eq_of_mem
            (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
        have heq := (hp B₁ hB₁).symm.trans ((congrArg (·.part (Fin.last _)) h).trans (hp B₂ hB₂))
        have hB : B₁ = B₂ := by
          ext i; have := congrArg (i.castSucc ∈ ·) heq; simpa [Fin.castSucc_ne_last] using this
        subst hB; rfl
      rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      have hterm : ∀ b : {B // B ∈ ρ.parts}, w (fpInsertLast ρ b.1 b.2) = (b.1.card : ℝ) * w ρ := by
        rintro ⟨B₀, hB₀⟩
        have hnot : insert (Fin.last (n + 1)) (B₀.map Fin.castSuccEmb) ∉
            (ρ.parts.erase B₀).map (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding := by
          simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
            Finset.mem_erase]
          rintro ⟨A, _, hmap⟩
          exact last_notMem_map_castSucc A (hmap.symm ▸ Finset.mem_insert_self _ _)
        have hcard_ins :
            (insert (Fin.last (n + 1)) (B₀.map Fin.castSuccEmb)).card = B₀.card + 1 := by
          rw [Finset.card_insert_of_notMem (last_notMem_map_castSucc B₀), Finset.card_map]
        have hB₀_pos : 1 ≤ B₀.card := Finset.card_pos.mpr (ρ.nonempty_of_mem_parts hB₀)
        have hfac : (((B₀.card + 1 - 1).factorial : ℕ) : ℝ) =
            (B₀.card : ℝ) * ((B₀.card - 1).factorial : ℝ) := by
          rw [Nat.add_sub_cancel, show B₀.card = (B₀.card - 1) + 1 by omega,
            Nat.factorial_succ, Nat.cast_mul]; congr 1
        dsimp only [w, fpInsertLast]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.card_erase_of_mem hB₀,
          Nat.sub_add_cancel (Finset.card_pos.mpr ⟨B₀, hB₀⟩), Finset.prod_insert hnot,
          Finset.prod_map, hcard_ins, hfac]
        simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map]
        rw [← Finset.mul_prod_erase ρ.parts (fun B ↦ ((B.card - 1).factorial : ℝ)) hB₀]; ring
      simp_rw [hterm, ← Finset.sum_mul]
      rw [show (∑ b : {B // B ∈ ρ.parts}, (b.1.card : ℝ)) = ((n + 1 : ℕ) : ℝ) by
        rw [Finset.univ_eq_attach, Finset.sum_attach ρ.parts fun B ↦ (B.card : ℝ),
          ← Nat.cast_sum, ρ.sum_card_parts, Finset.card_univ, Fintype.card_fin]]
    rw [hS1, hS2, ← add_mul, ih (Nat.le_add_left 1 n),
      Finset.prod_range_succ (fun k ↦ c + (k : ℝ)) (n + 1)]
    push_cast; ring

/-- **Unsigned Stirling polynomial form of the partition sum**:
`∑_{ρ ∈ 𝒫_m} c^{|ρ|} ∏_{B ∈ ρ} (|B| - 1)! = ∑_{b=0}^m s(m, b) c^b`. -/
theorem sum_finpartition_pow_card_mul_factorial_eq_stirlingFirst {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    ∑ ρ : Finpartition (Finset.univ : Finset (Fin m)),
        c ^ ρ.parts.card * ∏ B ∈ ρ.parts, ((B.card - 1).factorial : ℝ) =
      ∑ b ∈ Finset.range (m + 1), (Nat.stirlingFirst m b : ℝ) * c ^ b := by
  rw [sum_finpartition_pow_card_mul_factorial hm c]
  have hp : ∀ k : ℕ, ∏ j ∈ Finset.range k, (c + (j : ℝ)) = (ascPochhammer ℝ k).eval c := fun k ↦ by
    induction k with
    | zero => simp
    | succ j ihj =>
      rw [Finset.prod_range_succ, ascPochhammer_succ_right, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast, ihj]
  rw [hp m, ascPochhammer_eq_sum_C_stirlingFirst ℝ m, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ ↦ by simp

end PartitionStirlingSum

end Papers.arxiv_2406_09886
