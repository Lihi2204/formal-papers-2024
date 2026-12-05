module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "An XOR Lemma for
   Deterministic Communication Complexity", arXiv:2407.01802, https://arxiv.org/abs/2407.01802.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01802.Defs

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Entropy Subadditivity for `n`-Fold XOR Rectangles (Theorem 4)

This module proves Section 3 (Theorem 4, `thm:subadditivity`, `main.tex`, lines 61–93) of Siddharth
Iyer and Anup Rao, *"An XOR Lemma for Deterministic Communication Complexity"* (`arXiv:2407.01802`),
under standard Lean axioms: if `f^{⊕ n}` admits a monochromatic rectangle of size at least `2^k`
(`n ≥ 1`), then `f` admits a monochromatic rectangle of size at least `2^{k / n - 2}`. As an
immediate consequence of cover averaging (`main.tex`, lines 106–107), `f` contains a monochromatic
rectangle of size at least `|X| · |Y| / (4 · C(f^{⊕ n})^{1 / n})`.
-/

public section

namespace Papers.arxiv_2407_01802

open Cslib Cslib.Communication Cslib.Probability.PMF PaperLib PaperLib.Communication Finset

section Subadditivity

private def prefixUpTo {n : ℕ} {α : Type*} (m : ℕ) (x : Fin n → α) :
    {j : Fin n // j.1 < m} → α :=
  fun j ↦ x j.1

private def suffixFrom {n : ℕ} {α : Type*} (m : ℕ) (y : Fin n → α) :
    {j : Fin n // m ≤ j.1} → α :=
  fun j ↦ y j.1

private lemma sum_conditionalEntropy_prefix {n : ℕ} {α : Type*} [Finite α]
    (p : PMF (Fin n → α)) :
    (∑ i : Fin n, conditionalEntropy (p.map fun x ↦ (prefixUpTo i.1 x, x i))) = entropy p := by
  have hstep : ∀ i : Fin n,
      conditionalEntropy (p.map fun x ↦ (prefixUpTo i.1 x, x i)) =
        entropy (p.map (prefixUpTo (i.1 + 1))) - entropy (p.map (prefixUpTo i.1)) := by
    intro i
    let pack : ({j : Fin n // j.1 < i.1} → α) × α → ({j : Fin n // j.1 < i.1 + 1} → α) :=
      fun pair ⟨j, hj⟩ ↦ if hlt : j.1 < i.1 then pair.1 ⟨j, hlt⟩ else pair.2
    have hpack_inj : Function.Injective pack := by
      rintro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ heq
      refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) ?_
      · have h := congrFun heq ⟨j, Nat.lt_succ_of_lt hj⟩
        have hj' : j < i := hj
        simpa [pack, hj, hj'] using h
      · have h := congrFun heq ⟨i, Nat.lt_succ_self i.1⟩
        simpa [pack] using h
    have hcomp : (prefixUpTo (i.1 + 1) : (Fin n → α) → _) =
        pack ∘ fun x ↦ (prefixUpTo i.1 x, x i) := by
      funext x ⟨j, hj⟩
      simp only [Function.comp_apply, pack, prefixUpTo]
      split_ifs with hlt
      · rfl
      · have hjeq : j = i := Fin.ext (by omega)
        rw [hjeq]
    have hent : entropy (p.map (prefixUpTo (i.1 + 1))) =
        entropy (p.map fun x ↦ (prefixUpTo i.1 x, x i)) := by
      rw [hcomp, ← PMF.map_comp, entropy_map_of_injective _ hpack_inj]
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def, hent]
  have h0 : entropy (p.map (prefixUpTo 0)) = 0 := by
    refine entropy_eq_zero_of_subsingleton_support _ fun u _ v _ ↦ funext fun ⟨j, hj⟩ ↦ ?_
    omega
  have hn : entropy (p.map (prefixUpTo n)) = entropy p := by
    refine entropy_map_of_injective p fun x₁ x₂ h ↦ funext fun i ↦ ?_
    exact congrFun h ⟨i, i.2⟩
  calc (∑ i : Fin n, conditionalEntropy (p.map fun x ↦ (prefixUpTo i.1 x, x i)))
      = ∑ i : Fin n, (entropy (p.map (prefixUpTo (i.1 + 1))) - entropy (p.map (prefixUpTo i.1))) :=
        Finset.sum_congr rfl fun i _ ↦ hstep i
    _ = ∑ m ∈ Finset.range n,
          (entropy (p.map (prefixUpTo (m + 1))) - entropy (p.map (prefixUpTo m))) := by
        rw [← Fin.sum_univ_eq_sum_range]
    _ = entropy (p.map (prefixUpTo n)) - entropy (p.map (prefixUpTo 0)) :=
        Finset.sum_range_sub (fun m ↦ entropy (p.map (prefixUpTo m))) n
    _ = entropy p := by rw [hn, h0, sub_zero]

private lemma sum_conditionalEntropy_suffix {n : ℕ} {α : Type*} [Finite α]
    (q : PMF (Fin n → α)) :
    (∑ i : Fin n, conditionalEntropy (q.map fun y ↦ (suffixFrom (i.1 + 1) y, y i))) =
      entropy q := by
  have hstep : ∀ i : Fin n,
      conditionalEntropy (q.map fun y ↦ (suffixFrom (i.1 + 1) y, y i)) =
        entropy (q.map (suffixFrom i.1)) - entropy (q.map (suffixFrom (i.1 + 1))) := by
    intro i
    let pack : ({j : Fin n // i.1 + 1 ≤ j.1} → α) × α → ({j : Fin n // i.1 ≤ j.1} → α) :=
      fun pair ⟨j, hj⟩ ↦ if hgt : i.1 + 1 ≤ j.1 then pair.1 ⟨j, hgt⟩ else pair.2
    have hpack_inj : Function.Injective pack := by
      rintro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ heq
      refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) ?_
      · have h := congrFun heq ⟨j, Nat.le_of_succ_le hj⟩
        have hj' : i < j := hj
        simpa [pack, hj, hj'] using h
      · have h := congrFun heq ⟨i, le_rfl⟩
        simpa [pack] using h
    have hcomp : (suffixFrom i.1 : (Fin n → α) → _) =
        pack ∘ fun y ↦ (suffixFrom (i.1 + 1) y, y i) := by
      funext y ⟨j, hj⟩
      simp only [Function.comp_apply, pack, suffixFrom]
      split_ifs with hgt
      · rfl
      · have hjeq : j = i := Fin.ext (by omega)
        rw [hjeq]
    have hent : entropy (q.map (suffixFrom i.1)) =
        entropy (q.map fun y ↦ (suffixFrom (i.1 + 1) y, y i)) := by
      rw [hcomp, ← PMF.map_comp, entropy_map_of_injective _ hpack_inj]
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def, hent]
  have hn : entropy (q.map (suffixFrom n)) = 0 := by
    refine entropy_eq_zero_of_subsingleton_support _ fun u _ v _ ↦ funext fun ⟨j, hj⟩ ↦ ?_
    have := j.2
    omega
  have h0 : entropy (q.map (suffixFrom 0)) = entropy q := by
    refine entropy_map_of_injective q fun y₁ y₂ h ↦ funext fun i ↦ ?_
    exact congrFun h ⟨i, Nat.zero_le _⟩
  have htel : ∀ m : ℕ,
      (∑ k ∈ Finset.range m,
        (entropy (q.map (suffixFrom k)) - entropy (q.map (suffixFrom (k + 1))))) =
        entropy (q.map (suffixFrom 0)) - entropy (q.map (suffixFrom m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  calc (∑ i : Fin n, conditionalEntropy (q.map fun y ↦ (suffixFrom (i.1 + 1) y, y i)))
      = ∑ i : Fin n,
          (entropy (q.map (suffixFrom i.1)) - entropy (q.map (suffixFrom (i.1 + 1)))) :=
        Finset.sum_congr rfl fun i _ ↦ hstep i
    _ = ∑ m ∈ Finset.range n,
          (entropy (q.map (suffixFrom m)) - entropy (q.map (suffixFrom (m + 1)))) := by
        rw [← Fin.sum_univ_eq_sum_range]
    _ = entropy (q.map (suffixFrom 0)) - entropy (q.map (suffixFrom n)) := htel n
    _ = entropy q := by rw [h0, hn, sub_zero]

private lemma exists_supported_ge_of_weighted_sum {γ : Type*} [Fintype γ] (μ : PMF γ)
    (g : γ → ℝ) :
    ∃ c : γ, c ∈ μ.support ∧ (∑ x, (μ x).toReal * g x) ≤ g c := by
  by_contra h
  push Not at h
  set avg := ∑ x, (μ x).toReal * g x
  obtain ⟨c₀, hc₀⟩ := μ.support_nonempty
  have hlt : ∑ x, (μ x).toReal * g x < ∑ x, (μ x).toReal * avg := by
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨c₀, Finset.mem_univ c₀, ?_⟩
    · by_cases hx : x ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (h x hx).le ENNReal.toReal_nonneg
      · have hz : μ x = 0 := by simpa [PMF.mem_support_iff] using hx
        simp [hz]
    · have hpos : 0 < (μ c₀).toReal := ENNReal.toReal_pos hc₀ (PMF.apply_ne_top μ c₀)
      exact mul_lt_mul_of_pos_left (h c₀ hc₀) hpos
  have hsum1 : ∑ x, (μ x).toReal * avg = avg := by
    rw [← Finset.sum_mul, sum_toReal, one_mul]
  linarith

private lemma uniformOfFintype_congr {α : Type*} (i₁ i₂ : Fintype α) (h₁ h₂ : Nonempty α) :
    @uniformOfFintype α i₁ h₁ = @uniformOfFintype α i₂ h₂ := by
  cases Subsingleton.elim i₁ i₂
  cases Subsingleton.elim h₁ h₂
  rfl

private lemma exists_uniform_fiber_entropy_ge {Ω γ V : Type*} [Fintype Ω] [Nonempty Ω]
    [Finite γ] [DecidableEq γ] [Finite V] (obs : Ω → γ) (val : Ω → V) :
    ∃ (c : γ) (_ : Nonempty {ω : Ω // obs ω = c}),
      conditionalEntropy ((uniformOfFintype Ω).map fun ω ↦ (obs ω, val ω)) ≤
        entropy ((uniformOfFintype {ω : Ω // obs ω = c}).map fun u ↦ val u.1) := by
  let := Fintype.ofFinite γ
  set ν := uniformOfFintype Ω
  have hdecomp := entropy_map_prodMk_eq_add_sum ν obs val
  have hcond : conditionalEntropy (ν.map fun ω ↦ (obs ω, val ω)) =
      ∑ c, ((ν.map obs) c).toReal *
        entropy ((conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) c).map val) := by
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at hdecomp ⊢
    linarith
  obtain ⟨c, hc_supp, hc_ge⟩ := exists_supported_ge_of_weighted_sum (ν.map obs)
    (fun c ↦ entropy ((conditionalSnd (ν.map fun ω ↦ (obs ω, ω)) c).map val))
  obtain ⟨ω₀, -, rfl⟩ := (PMF.mem_support_map_iff _ _ c).mp hc_supp
  have hne : Nonempty {ω : Ω // obs ω = obs ω₀} := ⟨⟨ω₀, rfl⟩⟩
  refine ⟨obs ω₀, hne, ?_⟩
  rw [hcond]
  refine hc_ge.trans_eq ?_
  rw [conditionalSnd_uniform_map obs (obs ω₀), PMF.map_comp]
  convert rfl; rfl

private lemma exists_bool_fiber_logb_card_ge {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [Finite V] (bit : Ω → Bool) (val : Ω → V) :
    ∃ (b : Bool) (S : Finset V),
      (∀ v, v ∈ S ↔ ∃ ω : Ω, bit ω = b ∧ val ω = v) ∧
      S.Nonempty ∧
      entropy ((uniformOfFintype Ω).map val) - 1 ≤ Real.logb 2 (#S : ℝ) := by
  classical
  set ν := uniformOfFintype Ω
  have hbit : entropy (ν.map bit) ≤ 1 := by
    have hle := entropy_le_log_card (ν.map bit)
    have hcard : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by simp
    linarith
  have hjoint : entropy (ν.map val) ≤ entropy (ν.map fun ω ↦ (bit ω, val ω)) := by
    simpa [PMF.map_comp, Function.comp_def] using
      entropy_map_le (ν.map fun ω ↦ (bit ω, val ω)) Prod.snd
  have hcond_ge : entropy (ν.map val) - 1 ≤
      conditionalEntropy (ν.map fun ω ↦ (bit ω, val ω)) := by
    simp only [conditionalEntropy, PMF.map_comp, Function.comp_def] at hjoint ⊢
    linarith
  obtain ⟨b, hne, hfib⟩ := exists_uniform_fiber_entropy_ge bit val
  have : Nonempty {ω : Ω // bit ω = b} := hne
  rw [uniformOfFintype_congr _ inferInstance hne ‹_›] at hfib
  let S : Finset V := Finset.univ.image fun u : {ω : Ω // bit ω = b} ↦ val u.1
  have hS_mem : ∀ v, v ∈ S ↔ ∃ ω : Ω, bit ω = b ∧ val ω = v := by
    intro v
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨ω, hb, hv⟩ ↦ ⟨ω, hb, hv⟩, fun ⟨ω, hb, hv⟩ ↦ ⟨ω, hb, hv⟩⟩
  have hS_ne : S.Nonempty := ⟨val (Classical.arbitrary {ω : Ω // bit ω = b}).1,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsupp : ((uniformOfFintype {ω : Ω // bit ω = b}).map fun u ↦ val u.1).support ⊆ S := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ v).mp hv
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  exact ⟨b, S, hS_mem, hS_ne,
    (hcond_ge.trans hfib).trans (entropy_le_logb_card_of_support_subset _ hsupp)⟩

private lemma parity_split_coord {n : ℕ} (g : Fin n → Bool) (i : Fin n) :
    Cslib.parity n g =
      ((∑ j : {j : Fin n // j.1 < i.1}, g j.1) + g i +
        (∑ j : {j : Fin n // i.1 < j.1}, g j.1)) := by
  rw [Cslib.parity, Cslib.parityOn_eq_sum]
  let sLt : Finset (Fin n) := Finset.univ.filter (fun j ↦ j.1 < i.1)
  let sGt : Finset (Fin n) := Finset.univ.filter (fun j ↦ i.1 < j.1)
  have hdisj1 : Disjoint sLt {i} := by
    rw [Finset.disjoint_singleton_right]
    simp [sLt]
  have hdisj2 : Disjoint (sLt ∪ {i}) sGt := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hj1 hj2
    rcases hj1 with hj1 | rfl <;> omega
  have hunion : sLt ∪ {i} ∪ sGt = Finset.univ := by
    ext j
    simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, iff_true]
    rcases lt_trichotomy j.1 i.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Fin.ext h))
    · exact Or.inr h
  rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hsumLt : ∑ j ∈ sLt, g j = ∑ j : {j : Fin n // j.1 < i.1}, g j.1 := by
    refine (Finset.sum_coe_sort sLt g).symm.trans ?_
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun j ↦ by simp [sLt]) _ _ fun _ ↦ rfl
  have hsumGt : ∑ j ∈ sGt, g j = ∑ j : {j : Fin n // i.1 < j.1}, g j.1 := by
    refine (Finset.sum_coe_sort sGt g).symm.trans ?_
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun j ↦ by simp [sGt]) _ _ fun _ ↦ rfl
  rw [hsumLt, hsumGt]

private theorem thm4_subadditivity_fintype {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) {n : ℕ} (hn : 1 ≤ n) {k : ℝ}
    (A : Finset (Fin n → X)) (B : Finset (Fin n → Y))
    (hmono : IsMonochromaticRectangle (xorPower f n) (A : Set (Fin n → X)) (B : Set (Fin n → Y)))
    (hsize : (2 : ℝ) ^ k ≤ (#A * #B : ℕ)) :
    ∃ (S : Finset X) (T : Finset Y),
      IsMonochromaticRectangle f (S : Set X) (T : Set Y) ∧
        (2 : ℝ) ^ (k / (n : ℝ) - 2) ≤ (#S * #T : ℕ) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  have hprod_pos : (0 : ℝ) < (#A * #B : ℕ) :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) k).trans_le hsize
  have hcard_pos : 0 < #A * #B := by exact_mod_cast hprod_pos
  have hA_pos : 0 < #A := Nat.pos_of_mul_pos_right hcard_pos
  have hB_pos : 0 < #B := Nat.pos_of_mul_pos_left hcard_pos
  have : Nonempty A := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hA_pos)
  have : Nonempty B := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hB_pos)
  set pX : PMF (Fin n → X) := (uniformOfFintype A).map Subtype.val
  set pY : PMF (Fin n → Y) := (uniformOfFintype B).map Subtype.val
  have hpX_ent : entropy pX = Real.logb 2 (#A : ℝ) := by
    rw [entropy_map_of_injective _ Subtype.val_injective, entropy_uniform, Fintype.card_coe]
  have hpY_ent : entropy pY = Real.logb 2 (#B : ℝ) := by
    rw [entropy_map_of_injective _ Subtype.val_injective, entropy_uniform, Fintype.card_coe]
  have hk_le_ent : k ≤ entropy pX + entropy pY := by
    rw [hpX_ent, hpY_ent, ← Real.logb_mul (by positivity) (by positivity)]
    have hlog := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hprod_pos).mpr hsize
    simpa [Nat.cast_mul] using hlog
  have hsum_eq :
      (∑ i : Fin n,
        (conditionalEntropy (pX.map fun x ↦ (prefixUpTo i.1 x, x i)) +
          conditionalEntropy (pY.map fun y ↦ (suffixFrom (i.1 + 1) y, y i)))) =
        entropy pX + entropy pY := by
    rw [Finset.sum_add_distrib, sum_conditionalEntropy_prefix, sum_conditionalEntropy_suffix]
  have hex_i : ∃ i : Fin n,
      k / (n : ℝ) ≤
        conditionalEntropy (pX.map fun x ↦ (prefixUpTo i.1 x, x i)) +
          conditionalEntropy (pY.map fun y ↦ (suffixFrom (i.1 + 1) y, y i)) := by
    by_contra h
    push Not at h
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hlt :
        (∑ i : Fin n,
          (conditionalEntropy (pX.map fun x ↦ (prefixUpTo i.1 x, x i)) +
            conditionalEntropy (pY.map fun y ↦ (suffixFrom (i.1 + 1) y, y i)))) <
          ∑ _i : Fin n, k / (n : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ h i
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hsum_k : (∑ _i : Fin n, k / (n : ℝ)) = k := by
      simp [div_eq_mul_inv, mul_left_comm, hn_ne]
    linarith
  obtain ⟨i, hi⟩ := hex_i
  have hpX_cond : pX.map (fun x ↦ (prefixUpTo i.1 x, x i)) =
      (uniformOfFintype A).map (fun x ↦ (prefixUpTo i.1 x.1, x.1 i)) := by
    rw [PMF.map_comp]; rfl
  have hpY_cond : pY.map (fun y ↦ (suffixFrom (i.1 + 1) y, y i)) =
      (uniformOfFintype B).map (fun y ↦ (suffixFrom (i.1 + 1) y.1, y.1 i)) := by
    rw [PMF.map_comp]; rfl
  rw [hpX_cond, hpY_cond] at hi
  obtain ⟨aPre, hneA₁, hA₁_ent⟩ :=
    exists_uniform_fiber_entropy_ge (fun x : A ↦ prefixUpTo i.1 x.1) (fun x : A ↦ x.1 i)
  obtain ⟨bSuf, hneB₁, hB₁_ent⟩ :=
    exists_uniform_fiber_entropy_ge (fun y : B ↦ suffixFrom (i.1 + 1) y.1) (fun y : B ↦ y.1 i)
  let A₁ := {x : A // prefixUpTo i.1 x.1 = aPre}
  let B₁ := {y : B // suffixFrom (i.1 + 1) y.1 = bSuf}
  have : Nonempty A₁ := hneA₁
  have : Nonempty B₁ := hneB₁
  let vBit (x : A₁) : Bool := ∑ j : {j : Fin n // i.1 < j.1}, f (x.1.1 j.1) (bSuf j)
  let uBit (y : B₁) : Bool := ∑ j : {j : Fin n // j.1 < i.1}, f (aPre j) (y.1.1 j.1)
  obtain ⟨v, S, hS_mem, hS_ne, hS_log⟩ :=
    exists_bool_fiber_logb_card_ge vBit (fun x : A₁ ↦ x.1.1 i)
  obtain ⟨u, T, hT_mem, hT_ne, hT_log⟩ :=
    exists_bool_fiber_logb_card_ge uBit (fun y : B₁ ↦ y.1.1 i)
  refine ⟨S, T, ?_, ?_⟩
  · intro x₀ hx₀ y₀ hy₀ x₀' hx₀' y₀' hy₀'
    obtain ⟨xa, hxa_v, rfl⟩ := (hS_mem x₀).mp (Finset.mem_coe.mp hx₀)
    obtain ⟨yb, hyb_u, rfl⟩ := (hT_mem y₀).mp (Finset.mem_coe.mp hy₀)
    obtain ⟨xa', hxa'_v, rfl⟩ := (hS_mem x₀').mp (Finset.mem_coe.mp hx₀')
    obtain ⟨yb', hyb'_u, rfl⟩ := (hT_mem y₀').mp (Finset.mem_coe.mp hy₀')
    have hval : ∀ (x : A₁) (y : B₁), vBit x = v → uBit y = u →
        f (x.1.1 i) (y.1.1 i) = u + v + xorPower f n x.1.1 y.1.1 := by
      intro x y hxv hyu
      have hsplit := parity_split_coord (directProduct f n x.1.1 y.1.1) i
      have hpre_eq :
          (∑ j : {j : Fin n // j.1 < i.1}, f (x.1.1 j.1) (y.1.1 j.1)) = u := by
        have hxpre : ∀ j : {j : Fin n // j.1 < i.1}, x.1.1 j.1 = aPre j :=
          congrFun x.2
        simpa [uBit, hxpre] using hyu
      have hsuf_eq :
          (∑ j : {j : Fin n // i.1 < j.1}, f (x.1.1 j.1) (y.1.1 j.1)) = v := by
        have hysuf : ∀ j : {j : Fin n // i.1 < j.1}, y.1.1 j.1 = bSuf j :=
          congrFun y.2
        simpa [vBit, hysuf] using hxv
      have hxor : xorPower f n x.1.1 y.1.1 = u + f (x.1.1 i) (y.1.1 i) + v := by
        rw [xorPower_eq_parity_directProduct]
        simpa [directProduct_apply, hpre_eq, hsuf_eq] using hsplit
      revert hxor
      cases u <;> cases v <;> cases f (x.1.1 i) (y.1.1 i) <;>
        cases xorPower f n x.1.1 y.1.1 <;> decide
    rw [hval xa yb hxa_v hyb_u, hval xa' yb' hxa'_v hyb'_u,
      hmono xa.1.1 xa.1.2 yb.1.1 yb.1.2 xa'.1.1 xa'.1.2 yb'.1.1 yb'.1.2]
  · have hS_pos : (0 : ℝ) < #S := by exact_mod_cast hS_ne.card_pos
    have hT_pos : (0 : ℝ) < #T := by exact_mod_cast hT_ne.card_pos
    rw [uniformOfFintype_congr _ inferInstance hneA₁ ‹_›] at hA₁_ent
    rw [uniformOfFintype_congr _ inferInstance hneB₁ ‹_›] at hB₁_ent
    have hsum_le : k / (n : ℝ) ≤ (Real.logb 2 (#S : ℝ) + 1) + (Real.logb 2 (#T : ℝ) + 1) := by
      refine hi.trans (add_le_add ?_ ?_)
      · refine hA₁_ent.trans ?_
        linarith
      · refine hB₁_ent.trans ?_
        linarith
    have hlog_ST : k / (n : ℝ) - 2 ≤ Real.logb 2 ((#S * #T : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Real.logb_mul hS_pos.ne' hT_pos.ne']
      linarith
    exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hlog_ST

/-- **Theorem 4** (`main.tex`, lines 61–63, `thm:subadditivity`): for any `f : X → Y → Bool`, any
`n ≥ 1`, and any `k : ℝ`, if `f^{⊕ n}` has a monochromatic rectangle `A ×ˢ B` of size at least
`2^k`, then `f` has a monochromatic rectangle `S ×ˢ T` of size at least `2^{k / n - 2}`. -/
theorem thm4_subadditivity {X Y : Type*} (f : X → Y → Bool) {n : ℕ} (hn : 1 ≤ n) {k : ℝ}
    (A : Finset (Fin n → X)) (B : Finset (Fin n → Y))
    (hmono : IsMonochromaticRectangle (xorPower f n) (A : Set (Fin n → X)) (B : Set (Fin n → Y)))
    (hsize : (2 : ℝ) ^ k ≤ (#A * #B : ℕ)) :
    ∃ (S : Finset X) (T : Finset Y),
      IsMonochromaticRectangle f (S : Set X) (T : Set Y) ∧
        (2 : ℝ) ^ (k / (n : ℝ) - 2) ≤ (#S * #T : ℕ) := by
  classical
  let SX : Finset X := A.biUnion fun x ↦ Finset.univ.image x
  let SY : Finset Y := B.biUnion fun y ↦ Finset.univ.image y
  have hx_mem : ∀ x ∈ A, ∀ i : Fin n, x i ∈ SX := fun x hx i ↦
    Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hy_mem : ∀ y ∈ B, ∀ i : Fin n, y i ∈ SY := fun y hy i ↦
    Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem y (Finset.mem_univ i)⟩
  let liftX : {x : Fin n → X // x ∈ A} ↪ (Fin n → SX) :=
    ⟨fun x i ↦ ⟨x.1 i, hx_mem x.1 x.2 i⟩, fun x₁ x₂ h ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))⟩
  let liftY : {y : Fin n → Y // y ∈ B} ↪ (Fin n → SY) :=
    ⟨fun y i ↦ ⟨y.1 i, hy_mem y.1 y.2 i⟩, fun y₁ y₂ h ↦
      Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))⟩
  let A' : Finset (Fin n → SX) := A.attach.map liftX
  let B' : Finset (Fin n → SY) := B.attach.map liftY
  have hcardA : #A' = #A := by simp [A']
  have hcardB : #B' = #B := by simp [B']
  let f' : SX → SY → Bool := fun x y ↦ f x.1 y.1
  have hmono' : IsMonochromaticRectangle (xorPower f' n) (A' : Set (Fin n → SX))
      (B' : Set (Fin n → SY)) := by
    intro x hx y hy x' hx' y' hy'
    obtain ⟨xa, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨yb, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    obtain ⟨xa', -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx')
    obtain ⟨yb', -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy')
    exact hmono xa.1 xa.2 yb.1 yb.2 xa'.1 xa'.2 yb'.1 yb'.2
  have hsize' : (2 : ℝ) ^ k ≤ (#A' * #B' : ℕ) := by simpa [hcardA, hcardB] using hsize
  obtain ⟨S', T', hmonoS', hsizeS'⟩ := thm4_subadditivity_fintype f' hn A' B' hmono' hsize'
  let S : Finset X := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  let T : Finset Y := T'.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨S, T, ?_, by simpa [S, T] using hsizeS'⟩
  intro x hx y hy x' hx' y' hy'
  obtain ⟨xs, hxs, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
  obtain ⟨yt, hyt, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
  obtain ⟨xs', hxs', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx')
  obtain ⟨yt', hyt', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy')
  exact hmonoS' xs hxs yt hyt xs' hxs' yt' hyt'

/-- **Averaging + Subadditivity Corollary** (`main.tex`, lines 106–107): on finite nonempty input
types `X` and `Y`, for every `n ≥ 1`, `f` contains a monochromatic rectangle `S ×ˢ T` of size at
least `|X| · |Y| / (4 · C(f^{⊕ n})^{1 / n})`. -/
theorem exists_monochromaticRectangle_of_xorPower_cover {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (S : Finset X) (T : Finset Y),
      IsMonochromaticRectangle f (S : Set X) (T : Set Y) ∧
        (Fintype.card X * Fintype.card Y : ℝ) /
            (4 * (rectCoverNumber (xorPower f n) : ℝ) ^ (1 / (n : ℝ))) ≤
          (#S * #T : ℕ) := by
  have : Nonempty (Fin n → X) := inferInstance
  have : Nonempty (Fin n → Y) := inferInstance
  obtain ⟨A, B, hmono, hcov⟩ := exists_monochromaticRectangle_card_ge (xorPower f n)
  set C := rectCoverNumber (xorPower f n)
  have hC_pos_nat : 1 ≤ C := monochromaticCoverNumber_toNat_pos (xorPower f n)
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast hC_pos_nat
  set M : ℝ := Fintype.card X * Fintype.card Y
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  have hcard_pow : (Fintype.card (Fin n → X) * Fintype.card (Fin n → Y) : ℝ) = M ^ n := by
    simp only [Fintype.card_fun, Fintype.card_fin, M]
    push_cast
    rw [mul_pow]
  have hAB_ge : M ^ n / C ≤ (#A * #B : ℕ) := by
    rw [div_le_iff₀ hC_pos]
    have hcast : (Fintype.card (Fin n → X) * Fintype.card (Fin n → Y) : ℝ) ≤
        (C : ℝ) * (#A * #B : ℕ) := by exact_mod_cast hcov
    linarith
  set k : ℝ := Real.logb 2 (M ^ n / C)
  have hpow_k : (2 : ℝ) ^ k = M ^ n / C :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  obtain ⟨S, T, hmonoST, hsizeST⟩ :=
    thm4_subadditivity f hn A B hmono (hpow_k.le.trans hAB_ge)
  refine ⟨S, T, hmonoST, ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hk_div : k / (n : ℝ) = Real.logb 2 M - Real.logb 2 (C : ℝ) / (n : ℝ) := by
    dsimp [k]
    rw [Real.logb_div (by positivity) hC_pos.ne', Real.logb_pow]
    field_simp [hn_ne]
  have hrpow_eq :
      (2 : ℝ) ^ (k / (n : ℝ) - 2) = M / (4 * (C : ℝ) ^ (1 / (n : ℝ))) := by
    rw [hk_div, sub_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hM_pos,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have hCn : (2 : ℝ) ^ (Real.logb 2 (C : ℝ) / (n : ℝ)) = (C : ℝ) ^ (1 / (n : ℝ)) := by
      conv_rhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hC_pos]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hCn, h22, mul_comm ((C : ℝ) ^ (1 / (n : ℝ))) 4]
  exact hrpow_eq ▸ hsizeST

end Subadditivity

end Papers.arxiv_2407_01802
