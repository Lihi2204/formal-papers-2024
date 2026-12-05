module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Leader, Ta Sheng Tan, "Odd covers of
   complete graphs and hypergraphs", arXiv:2408.05053, https://arxiv.org/abs/2408.05053, DOI:
   https://doi.org/10.1016/j.ejc.2025.104299. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompletePartiteCover
public import PaperLib.Combinatorics.Hypergraph.GrahamPollak
public import Mathlib.Data.ZMod.Basic

/-!
# Affine Hyperplane Odd Cover of `K_{3^k}^{(3)}` and `K_{3^k - 1}`

This module formalizes Section 2 Theorem 3 and Corollary 4 of Imre Leader and Ta Sheng Tan,
*Odd covers of complete graphs and hypergraphs* (`arXiv:2408.05053`):

- `IsCanonicalDirection`, `CanonicalDirection`, `two_smul_two_smul`: canonical representatives of
  projective points in `PG(k - 1, 𝔽_3)` normalized to have first nonzero coordinate equal to `1`,
  with cardinality `Fintype.card (CanonicalDirection k) = (3 ^ k - 1) / 2`.
- `f3Dot`, `affineHyperplaneParts`, `pairwise_disjoint_affineHyperplaneParts`,
  `mem_completePartite_affineHyperplaneParts_iff`: tripartition of `𝔽_3^k` into parallel affine
  hyperplanes `{y | x · y = c}` (`c ∈ {0, 1, 2}`) and characterization of covered `3`-sets.
- `isCompletePartiteOddCover_affineHyperplaneParts`: fiber-counting proof (`3^(k - 1)` when two
  differences are collinear, `3^(k - 2)` when linearly independent) showing the `(3^k - 1) / 2`
  affine hyperplane tripartitions form a complete `3`-partite odd cover of `K_{3^k}^{(3)}`.
- `oddCoverNumber_three_pow_le`, `oddCoverNumber_three_pow`: Theorem 3 (`b_3(3^k) = (3^k - 1) / 2`
  for all `k ≥ 1`).
- `bicliqueOddCoverNumber_three_pow_sub_one`: Corollary 4 (`b(3^k - 1) = (3^k - 1) / 2` for all
  `k ≥ 1`).
-/

@[expose] public section

namespace Papers.arxiv_2408_05053

open Finset

section CanonicalDirections

private lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  rcases z with ⟨_ | _ | _ | n, hlt⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 3 n))

/-- A vector in `𝔽_3^k` is a *canonical direction* if its first nonzero coordinate equals `1`. -/
def IsCanonicalDirection {k : ℕ} (x : Fin k → ZMod 3) : Prop :=
  ∃ i : Fin k, x i = 1 ∧ ∀ j : Fin k, j < i → x j = 0

/-- Canonical representatives of projective points in `𝔽_3^k`: one representative from each
antipodal pair `{x, 2x}` of nonzero vectors. -/
abbrev CanonicalDirection (k : ℕ) := {x : Fin k → ZMod 3 // IsCanonicalDirection x}

noncomputable instance instFintypeCanonicalDirection (k : ℕ) :
    Fintype (CanonicalDirection k) := by
  have : DecidablePred (@IsCanonicalDirection k) := Classical.decPred _
  exact Subtype.fintype _

/-- Every canonical direction is nonzero. -/
theorem isCanonicalDirection_ne_zero {k : ℕ} {x : Fin k → ZMod 3}
    (hx : IsCanonicalDirection x) : x ≠ 0 := by
  obtain ⟨i, hi, _⟩ := hx
  intro h0; rw [h0, Pi.zero_apply] at hi; exact zero_ne_one hi

/-- Scaling a canonical direction by `2` in `𝔽_3` never yields a canonical direction. -/
theorem not_isCanonicalDirection_two_smul {k : ℕ} {x : Fin k → ZMod 3}
    (hx : IsCanonicalDirection x) : ¬ IsCanonicalDirection ((2 : ZMod 3) • x) := by
  rintro ⟨i₂, hi₂, hmin₂⟩
  obtain ⟨i₁, hi₁, hmin₁⟩ := hx
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have h0 := hmin₂ i₁ hlt
    simp only [Pi.smul_apply, smul_eq_mul, hi₁, mul_one] at h0
    exact absurd h0 (by decide)
  · simp only [Pi.smul_apply, smul_eq_mul, hi₁, mul_one] at hi₂
    exact absurd hi₂ (by decide)
  · have h0 := hmin₁ i₂ hgt
    simp [Pi.smul_apply, smul_eq_mul, h0] at hi₂

/-- Every nonzero vector `x ∈ 𝔽_3^k` is either a canonical direction or `2 • x` is. -/
theorem isCanonicalDirection_or_two_smul {k : ℕ} {x : Fin k → ZMod 3} (hx : x ≠ 0) :
    IsCanonicalDirection x ∨ IsCanonicalDirection ((2 : ZMod 3) • x) := by
  have hex : ∃ i : Fin k, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ x i ≠ 0)
  have hS : S.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i := S.min' hS
  have hi_mem : x i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hmin : ∀ j : Fin k, j < i → x j = 0 := fun j hj ↦ by
    by_contra hxj
    exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))
  rcases zmod3_cases (x i) with h0 | h1 | h2
  · exact absurd h0 hi_mem
  · exact Or.inl ⟨i, h1, hmin⟩
  · refine Or.inr ⟨i, ?_, fun j hj ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, h2]; decide
    · simp [Pi.smul_apply, smul_eq_mul, hmin j hj]

/-- Scaling twice by `2` in `𝔽_3` is the identity. -/
lemma two_smul_two_smul {k : ℕ} (x : Fin k → ZMod 3) :
    (2 : ZMod 3) • ((2 : ZMod 3) • x) = x := by
  rw [smul_smul]; change (1 : ZMod 3) • x = x; rw [one_smul]

/-- Bijection between two copies of `CanonicalDirection k` and `{x : Fin k → ZMod 3 // x ≠ 0}`,
pairing `d` and `2 • d`. -/
noncomputable def canonicalDirectionSumEquiv (k : ℕ) :
    CanonicalDirection k ⊕ CanonicalDirection k ≃ {x : Fin k → ZMod 3 // x ≠ 0} := by
  have : DecidablePred (@IsCanonicalDirection k) := Classical.decPred _
  exact
    { toFun := Sum.elim
        (fun d ↦ ⟨d.1, isCanonicalDirection_ne_zero d.2⟩)
        (fun d ↦ ⟨(2 : ZMod 3) • d.1, fun h0 ↦ isCanonicalDirection_ne_zero d.2
          ((two_smul_two_smul d.1).symm.trans (by rw [h0, smul_zero]))⟩)
      invFun := fun x ↦
        if h : IsCanonicalDirection x.1 then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨(2 : ZMod 3) • x.1, (isCanonicalDirection_or_two_smul x.2).resolve_left h⟩
      left_inv := fun s ↦ by
        rcases s with d | d
        · simp [d.2]
        · simp [not_isCanonicalDirection_two_smul d.2, two_smul_two_smul]
      right_inv := fun x ↦ by
        dsimp only
        by_cases h : IsCanonicalDirection x.1
        · rw [dite_eq_left h]; rfl
        · rw [dite_eq_right h]; ext1; exact two_smul_two_smul x.1 }

/-- Identity `2 * |CanonicalDirection k| + 1 = 3 ^ k`. -/
theorem two_mul_card_canonicalDirection_add_one (k : ℕ) :
    2 * Fintype.card (CanonicalDirection k) + 1 = 3 ^ k := by
  have hsum := Fintype.card_congr (canonicalDirectionSumEquiv k)
  have hcard_ne : Fintype.card {x : Fin k → ZMod 3 // x ≠ 0} = 3 ^ k - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun x : Fin k → ZMod 3 ↦ x ≠ 0) = Finset.univ.erase 0 := by
      ext x; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  rw [Fintype.card_sum, ← Nat.two_mul, hcard_ne] at hsum
  have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  omega

/-- The number of canonical directions in `𝔽_3^k` is `(3 ^ k - 1) / 2`. -/
theorem card_canonicalDirection (k : ℕ) :
    Fintype.card (CanonicalDirection k) = (3 ^ k - 1) / 2 := by
  have h := two_mul_card_canonicalDirection_add_one k; omega

end CanonicalDirections

section AffineHyperplanes

/-- Standard dot product on `𝔽_3^k`. -/
def f3Dot {k : ℕ} (x y : Fin k → ZMod 3) : ZMod 3 :=
  ∑ j : Fin k, x j * y j

lemma f3Dot_sub_right {k : ℕ} (x y z : Fin k → ZMod 3) :
    f3Dot x (y - z) = f3Dot x y - f3Dot x z := by
  simp only [f3Dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma f3Dot_smul_left {k : ℕ} (c : ZMod 3) (x y : Fin k → ZMod 3) :
    f3Dot (c • x) y = c * f3Dot x y := by
  simp only [f3Dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma f3Dot_smul_right {k : ℕ} (c : ZMod 3) (x y : Fin k → ZMod 3) :
    f3Dot x (c • y) = c * f3Dot x y := by
  simp only [f3Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Tripartition of `𝔽_3^k` into the three parallel affine hyperplanes `{y | d · y = c}`
for `c ∈ {0, 1, 2}`. -/
def affineHyperplaneParts {k : ℕ} (d : CanonicalDirection k) :
    Fin 3 → Finset (Fin k → ZMod 3) :=
  fun c ↦ Finset.univ.filter (fun y ↦ f3Dot d.1 y = (c.1 : ZMod 3))

@[simp]
lemma mem_affineHyperplaneParts_iff {k : ℕ} (d : CanonicalDirection k) (c : Fin 3)
    (y : Fin k → ZMod 3) :
    y ∈ affineHyperplaneParts d c ↔ f3Dot d.1 y = (c.1 : ZMod 3) := by
  simp [affineHyperplaneParts]

/-- The three affine hyperplanes `{y | d · y = c}` (`c = 0, 1, 2`) are pairwise disjoint. -/
theorem pairwise_disjoint_affineHyperplaneParts {k : ℕ} (d : CanonicalDirection k) :
    Pairwise (Function.onFun Disjoint (affineHyperplaneParts d)) := by
  intro c₁ c₂ hc
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_affineHyperplaneParts_iff] at hy₁ hy₂
  have heq : (c₁.1 : ZMod 3) = (c₂.1 : ZMod 3) := hy₁.symm.trans hy₂
  fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd rfl hc | exact absurd heq (by decide)

private lemma zmod3_distinct_iff_surj (α β γ : ZMod 3) :
    (α ≠ β ∧ α ≠ γ ∧ β ≠ γ) ↔
      ∀ c : Fin 3, (c.1 : ZMod 3) = α ∨ (c.1 : ZMod 3) = β ∨ (c.1 : ZMod 3) = γ := by
  constructor
  · rintro ⟨hab, hac, hbc⟩ c
    have huniv : ({α, β, γ} : Finset (ZMod 3)) = Finset.univ :=
      Finset.eq_univ_of_card _
        (by rw [Finset.card_eq_three.mpr ⟨α, β, γ, hab, hac, hbc, rfl⟩, ZMod.card])
    have hmem : ((c.1 : ZMod 3)) ∈ ({α, β, γ} : Finset (ZMod 3)) := huniv ▸ Finset.mem_univ _
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  · intro h
    have hsub : (Finset.univ : Finset (ZMod 3)) ⊆ {α, β, γ} := by
      intro z _
      rcases zmod3_cases z with rfl | rfl | rfl
      · simpa using h 0
      · simpa using h 1
      · simpa using h 2
    have hcard3 : 3 ≤ ({α, β, γ} : Finset (ZMod 3)).card := by simpa using Finset.card_le_card hsub
    have hle2 (x y : ZMod 3) : ({x, y} : Finset (ZMod 3)).card ≤ 2 :=
      (Finset.card_insert_le x {y}).trans (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; have := hle2 α γ; rw [Finset.insert_idem] at hcard3; omega
    · rintro rfl
      have heq : ({α, β, α} : Finset (ZMod 3)) = {α, β} := by ext x; simp [or_comm]
      have := hle2 α β; rw [heq] at hcard3; omega
    · rintro rfl
      have heq : ({α, β, β} : Finset (ZMod 3)) = {α, β} := by ext x; simp
      have := hle2 α β; rw [heq] at hcard3; omega

/-- A `3`-element subset `{u, v, w} ⊆ 𝔽_3^k` is a hyperedge of the complete `3`-partite hypergraph
induced by `affineHyperplaneParts d` if and only if `d · (v - u) ≠ 0`, `d · (w - u) ≠ 0`, and
`d · (v - u) ≠ d · (w - u)`. -/
theorem mem_completePartite_affineHyperplaneParts_iff {k : ℕ} (d : CanonicalDirection k)
    {u v w : Fin k → ZMod 3} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Finset (Fin k → ZMod 3)) ∈
        (TauCeti.UniformHypergraph.completePartiteOfParts (affineHyperplaneParts d)).edges ↔
      f3Dot d.1 (v - u) ≠ 0 ∧ f3Dot d.1 (w - u) ≠ 0 ∧
        f3Dot d.1 (v - u) ≠ f3Dot d.1 (w - u) := by
  rw [TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges]
  have hcard : ({u, v, w} : Finset (Fin k → ZMod 3)).card = 3 :=
    Finset.card_eq_three.mpr ⟨u, v, w, huv, huw, hvw, rfl⟩
  have hdisj := pairwise_disjoint_affineHyperplaneParts d
  simp only [hcard, hdisj, true_and, f3Dot_sub_right, sub_ne_zero, sub_left_inj.ne]
  have hall_iff :
      (∀ c : Fin 3, (({u, v, w} : Finset (Fin k → ZMod 3)) ∩ affineHyperplaneParts d c).Nonempty) ↔
        ∀ c : Fin 3, (c.1 : ZMod 3) = f3Dot d.1 u ∨ (c.1 : ZMod 3) = f3Dot d.1 v ∨
          (c.1 : ZMod 3) = f3Dot d.1 w := by
    refine forall_congr' fun c ↦ ?_
    simp only [Finset.Nonempty, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      mem_affineHyperplaneParts_iff]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, hy⟩
      · exact Or.inl hy.symm
      · exact Or.inr (Or.inl hy.symm)
      · exact Or.inr (Or.inr hy.symm)
    · rintro (hc | hc | hc)
      · exact ⟨u, Or.inl rfl, hc.symm⟩
      · exact ⟨v, Or.inr (Or.inl rfl), hc.symm⟩
      · exact ⟨w, Or.inr (Or.inr rfl), hc.symm⟩
  rw [hall_iff, ← zmod3_distinct_iff_surj]
  tauto

end AffineHyperplanes

section FiberCounting

/-- Canonical directions `d` with `d · a ≠ 0` correspond bijectively to vectors
`x ∈ 𝔽_3^k` with `x · a = 1` via `x ∈ {d, 2 • d}`. -/
noncomputable def canonicalDotOneEquiv {k : ℕ} (a : Fin k → ZMod 3) :
    {d : CanonicalDirection k // f3Dot d.1 a ≠ 0} ≃
      {x : Fin k → ZMod 3 // f3Dot x a = 1} := by
  have : DecidablePred (@IsCanonicalDirection k) := Classical.decPred _
  exact
    { toFun := fun d ↦
        if h1 : f3Dot d.1.1 a = 1 then ⟨d.1.1, h1⟩
        else ⟨(2 : ZMod 3) • d.1.1, by
          rw [f3Dot_smul_left]
          rcases zmod3_cases (f3Dot d.1.1 a) with h0 | h2 | h3
          · exact absurd h0 d.2
          · exact absurd h2 h1
          · rw [h3]; rfl⟩
      invFun := fun x ↦
        have hx0 : x.1 ≠ 0 := fun h0 ↦ by
          have h1 := x.2; rw [h0] at h1; simp [f3Dot] at h1
        if hcan : IsCanonicalDirection x.1 then ⟨⟨x.1, hcan⟩, by rw [x.2]; exact one_ne_zero⟩
        else ⟨⟨(2 : ZMod 3) • x.1, (isCanonicalDirection_or_two_smul hx0).resolve_left hcan⟩, by
          rw [f3Dot_smul_left, x.2]; decide⟩
      left_inv := fun d ↦ by
        dsimp only
        by_cases h1 : f3Dot d.1.1 a = 1
        · rw [dite_eq_left h1, dite_eq_left d.1.2]
        · rw [dite_eq_right h1, dite_eq_right (not_isCanonicalDirection_two_smul d.1.2)]
          ext1; ext1; exact two_smul_two_smul d.1.1
      right_inv := fun x ↦ by
        dsimp only
        by_cases hcan : IsCanonicalDirection x.1
        · rw [dite_eq_left hcan, dite_eq_left x.2]
        · rw [dite_eq_right hcan]
          have hne1 : f3Dot ((2 : ZMod 3) • x.1) a ≠ 1 := by rw [f3Dot_smul_left, x.2]; decide
          rw [dite_eq_right hne1]; ext1; exact two_smul_two_smul x.1 }

private lemma canonicalDotOneEquiv_spec {k : ℕ} (a : Fin k → ZMod 3)
    (d : {d : CanonicalDirection k // f3Dot d.1 a ≠ 0}) :
    ((canonicalDotOneEquiv a d).1 = d.1.1 ∧ f3Dot d.1.1 a = 1) ∨
      ((canonicalDotOneEquiv a d).1 = (2 : ZMod 3) • d.1.1 ∧ f3Dot d.1.1 a = 2) := by
  simp only [canonicalDotOneEquiv, Equiv.coe_fn_mk]
  by_cases h1 : f3Dot d.1.1 a = 1
  · rw [dite_eq_left h1]; exact Or.inl ⟨rfl, h1⟩
  · rw [dite_eq_right h1]; refine Or.inr ⟨rfl, ?_⟩
    rcases zmod3_cases (f3Dot d.1.1 a) with h0 | h2 | h3
    · exact absurd h0 d.2
    · exact absurd h2 h1
    · exact h3

private lemma sum_subtype_eq_sum_erase {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (i₀ : α) (f : α → M) :
    ∑ j : {j : α // j ≠ i₀}, f j.1 = ∑ j ∈ Finset.univ.erase i₀, f j := by
  rw [← Finset.sum_coe_sort (Finset.univ.erase i₀)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp [ne_comm])
    (fun j ↦ f j.1) (fun j ↦ f j.1) (fun _ ↦ rfl)

/-- For `a ≠ 0`, there are `3 ^ (k - 1)` vectors `x ∈ 𝔽_3^k` with `x · a = 1`. -/
theorem card_f3Dot_eq_one {k : ℕ} {a : Fin k → ZMod 3} (ha : a ≠ 0) :
    Fintype.card {x : Fin k → ZMod 3 // f3Dot x a = 1} = 3 ^ (k - 1) := by
  have hex : ∃ i : Fin k, a i ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
  obtain ⟨i₀, ha₀⟩ := hex
  let Rest := {j : Fin k // j ≠ i₀}
  let e : {x : Fin k → ZMod 3 // f3Dot x a = 1} ≃ (Rest → ZMod 3) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun y ↦
        let r : ZMod 3 := ∑ j : Rest, y j * a j.1
        ⟨fun i ↦ if h : i = i₀ then (1 - r) * (a i₀)⁻¹ else y ⟨i, h⟩, by
          dsimp only [f3Dot]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          simp only [↓reduceDIte]
          have hsum : ∑ i ∈ Finset.univ.erase i₀,
              (if h : i = i₀ then (1 - r) * (a i₀)⁻¹ else y ⟨i, h⟩) * a i = r := by
            rw [← sum_subtype_eq_sum_erase i₀]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hji
            · exact absurd hji j.2
            · rfl
          rw [hsum, mul_assoc, inv_mul_cancel₀ ha₀, mul_one, sub_add_cancel]⟩
      left_inv := fun x ↦ by
        ext i; dsimp only; split_ifs with hi
        · subst hi; have hx := x.2; dsimp only [f3Dot] at hx
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← sum_subtype_eq_sum_erase i] at hx
          have hsolve : x.1 i * a i = 1 - ∑ j : Rest, x.1 j.1 * a j.1 := eq_sub_of_add_eq hx
          rw [← hsolve, mul_assoc, mul_inv_cancel₀ ha₀, mul_one]
        · rfl
      right_inv := fun y ↦ by
        ext j; dsimp only; split_ifs with hji
        · exact absurd hji j.2
        · rfl }
  rw [Fintype.card_congr e]; simp only [Fintype.card_fun, ZMod.card]; congr 1
  have hcard_rest : Fintype.card Rest = #(Finset.univ.erase i₀) := by
    rw [Fintype.card_subtype]; congr 1; ext j; simp [ne_comm]
  rw [hcard_rest, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]

private lemma exists_det_ne_zero_of_not_collinear {k : ℕ} {a b : Fin k → ZMod 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab2 : b ≠ (2 : ZMod 3) • a) :
    ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ a i₁ * b i₂ - a i₂ * b i₁ ≠ 0 := by
  by_contra h; push Not at h
  have hex : ∃ i₀ : Fin k, a i₀ ≠ 0 := by by_contra h0; push Not at h0; exact ha (funext h0)
  obtain ⟨i₀, ha₀⟩ := hex
  let c : ZMod 3 := b i₀ * (a i₀)⁻¹
  have hcol : b = c • a := by
    ext j
    have hdet0 : a i₀ * b j = a j * b i₀ := by
      rcases eq_or_ne i₀ j with rfl | hi0j
      · rfl
      · exact sub_eq_zero.mp (h i₀ j hi0j)
    calc b j = (a i₀ * b j) * (a i₀)⁻¹ := by
          rw [mul_comm (a i₀) (b j), mul_assoc, mul_inv_cancel₀ ha₀, mul_one]
      _ = (a j * b i₀) * (a i₀)⁻¹ := by rw [hdet0]
      _ = (c • a) j := by simp [c, Pi.smul_apply, smul_eq_mul]; ring
  rcases zmod3_cases c with hc0 | hc1 | hc2
  · rw [hc0, zero_smul] at hcol; exact hb hcol
  · rw [hc1, one_smul] at hcol; exact hab hcol.symm
  · rw [hc2] at hcol; exact hab2 hcol

private lemma sum_subtype_eq_sum_erase_two {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (i₁ i₂ : α) (f : α → M) :
    ∑ j : {j : α // j ≠ i₁ ∧ j ≠ i₂}, f j.1 = ∑ j ∈ (Finset.univ.erase i₁).erase i₂, f j := by
  rw [← Finset.sum_coe_sort ((Finset.univ.erase i₁).erase i₂)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp [and_comm])
    (fun j ↦ f j.1) (fun j ↦ f j.1) (fun _ ↦ rfl)

/-- For two linearly independent vectors `a, b ∈ 𝔽_3^k`, there are `3 ^ (k - 2)` vectors
`x ∈ 𝔽_3^k` satisfying `x · a = 1` and `x · b = 2`. -/
theorem card_f3Dot_eq_one_two {k : ℕ} {a b : Fin k → ZMod 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab2 : b ≠ (2 : ZMod 3) • a) :
    Fintype.card {x : Fin k → ZMod 3 // f3Dot x a = 1 ∧ f3Dot x b = 2} = 3 ^ (k - 2) := by
  obtain ⟨i₁, i₂, hi12, hdet⟩ := exists_det_ne_zero_of_not_collinear ha hb hab hab2
  let det : ZMod 3 := a i₁ * b i₂ - a i₂ * b i₁
  let Rest := {j : Fin k // j ≠ i₁ ∧ j ≠ i₂}
  have hsum_split : ∀ (x v : Fin k → ZMod 3),
      f3Dot x v = x i₁ * v i₁ + x i₂ * v i₂ + ∑ j : Rest, x j.1 * v j.1 := by
    intro x v; dsimp only [f3Dot]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase (Finset.univ.erase i₁) _
        (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩),
      ← add_assoc, ← sum_subtype_eq_sum_erase_two i₁ i₂]
  let e : {x : Fin k → ZMod 3 // f3Dot x a = 1 ∧ f3Dot x b = 2} ≃ (Rest → ZMod 3) :=
    { toFun := fun x j ↦ x.1 j.1
      invFun := fun y ↦
        let r₁ : ZMod 3 := ∑ j : Rest, y j * a j.1
        let r₂ : ZMod 3 := ∑ j : Rest, y j * b j.1
        let x₁ : ZMod 3 := ((1 - r₁) * b i₂ - (2 - r₂) * a i₂) * det⁻¹
        let x₂ : ZMod 3 := (a i₁ * (2 - r₂) - b i₁ * (1 - r₁)) * det⁻¹
        ⟨fun i ↦ if h1 : i = i₁ then x₁ else if h2 : i = i₂ then x₂ else y ⟨i, ⟨h1, h2⟩⟩, by
          have hrest (v : Fin k → ZMod 3) :
              ∑ j : Rest,
                (if h1 : j.1 = i₁ then x₁ else if h2 : j.1 = i₂ then x₂ else y ⟨j.1, ⟨h1, h2⟩⟩) *
                  v j.1 = ∑ j : Rest, y j * v j.1 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj1 hj2
            · exact absurd hj1 j.2.1
            · exact absurd hj2 j.2.2
            · rfl
          refine ⟨?_, ?_⟩
          · rw [hsum_split]; simp only [↓reduceDIte, hi12.symm, hrest a]
            have hlin1 : x₁ * a i₁ + x₂ * a i₂ = ((1 - r₁) * det) * det⁻¹ := by
              dsimp only [x₁, x₂, det]; ring
            rw [hlin1, mul_assoc, mul_inv_cancel₀ hdet, mul_one, sub_add_cancel]
          · rw [hsum_split]; simp only [↓reduceDIte, hi12.symm, hrest b]
            have hlin2 : x₁ * b i₁ + x₂ * b i₂ = ((2 - r₂) * det) * det⁻¹ := by
              dsimp only [x₁, x₂, det]; ring
            rw [hlin2, mul_assoc, mul_inv_cancel₀ hdet, mul_one, sub_add_cancel]⟩
      left_inv := fun x ↦ by
        obtain ⟨hxa, hxb⟩ := x.2; rw [hsum_split] at hxa hxb
        have h1 : x.1 i₁ * a i₁ + x.1 i₂ * a i₂ = 1 - ∑ j : Rest, x.1 j.1 * a j.1 :=
          eq_sub_of_add_eq hxa
        have h2 : x.1 i₁ * b i₁ + x.1 i₂ * b i₂ = 2 - ∑ j : Rest, x.1 j.1 * b j.1 :=
          eq_sub_of_add_eq hxb
        ext i; dsimp only; split_ifs with hi1 hi2
        · subst hi1
          have hcram : ((x.1 i * a i + x.1 i₂ * a i₂) * b i₂ -
              (x.1 i * b i + x.1 i₂ * b i₂) * a i₂) * det⁻¹ = (x.1 i * det) * det⁻¹ := by
            dsimp only [det]; ring
          rw [← h1, ← h2, hcram, mul_assoc, mul_inv_cancel₀ hdet, mul_one]
        · subst hi2
          have hcram : (a i₁ * (x.1 i₁ * b i₁ + x.1 i * b i) -
              b i₁ * (x.1 i₁ * a i₁ + x.1 i * a i)) * det⁻¹ = (x.1 i * det) * det⁻¹ := by
            dsimp only [det]; ring
          rw [← h1, ← h2, hcram, mul_assoc, mul_inv_cancel₀ hdet, mul_one]
        · rfl
      right_inv := fun y ↦ by
        ext j; dsimp only; split_ifs with hj1 hj2
        · exact absurd hj1 j.2.1
        · exact absurd hj2 j.2.2
        · rfl }
  rw [Fintype.card_congr e]; simp only [Fintype.card_fun, ZMod.card]; congr 1
  have hcard_rest : Fintype.card Rest = #((Finset.univ.erase i₁).erase i₂) := by
    rw [Fintype.card_subtype]; congr 1; ext j; simp [and_comm]
  rw [hcard_rest, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
  omega

private lemma three_pow_mod_two (m : ℕ) : (3 ^ m) % 2 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pow_succ, Nat.mul_mod, ih]

private noncomputable def affineCaseTwoEquiv {k : ℕ} (a b : Fin k → ZMod 3) :
    {d : CanonicalDirection k // f3Dot d.1 a ≠ 0 ∧ f3Dot d.1 b ≠ 0 ∧
        f3Dot d.1 a ≠ f3Dot d.1 b} ≃ {x : Fin k → ZMod 3 // f3Dot x a = 1 ∧ f3Dot x b = 2} :=
  let e₀ := canonicalDotOneEquiv a
  have hiff : ∀ d : {d : CanonicalDirection k // f3Dot d.1 a ≠ 0},
      (f3Dot d.1.1 b ≠ 0 ∧ f3Dot d.1.1 a ≠ f3Dot d.1.1 b) ↔ f3Dot (e₀ d).1 b = 2 := by
    intro d
    rcases canonicalDotOneEquiv_spec a d with ⟨hx, ha1⟩ | ⟨hx, ha2⟩
    · rw [hx, ha1]
      rcases zmod3_cases (f3Dot d.1.1 b) with hb0 | hb1 | hb2
      · rw [hb0]; decide
      · rw [hb1]; decide
      · rw [hb2]; decide
    · rw [hx, f3Dot_smul_left, ha2]
      rcases zmod3_cases (f3Dot d.1.1 b) with hb0 | hb1 | hb2
      · rw [hb0]; decide
      · rw [hb1]; decide
      · rw [hb2]; decide
  { toFun := fun d ↦ ⟨(e₀ ⟨d.1, d.2.1⟩).1, (e₀ ⟨d.1, d.2.1⟩).2, (hiff ⟨d.1, d.2.1⟩).mp d.2.2⟩
    invFun := fun x ↦
      ⟨(e₀.symm ⟨x.1, x.2.1⟩).1, (e₀.symm ⟨x.1, x.2.1⟩).2,
        (hiff (e₀.symm ⟨x.1, x.2.1⟩)).mpr (by
          have happ : (e₀ (e₀.symm ⟨x.1, x.2.1⟩)).1 = x.1 :=
            congrArg Subtype.val (e₀.apply_symm_apply ⟨x.1, x.2.1⟩)
          rw [happ]; exact x.2.2)⟩
    left_inv := fun d ↦
      Subtype.ext (congrArg (Subtype.val : {d : CanonicalDirection k // f3Dot d.1 a ≠ 0} → _)
        (e₀.symm_apply_apply ⟨d.1, d.2.1⟩))
    right_inv := fun x ↦
      Subtype.ext (congrArg (Subtype.val : {x : Fin k → ZMod 3 // f3Dot x a = 1} → _)
        (e₀.apply_symm_apply ⟨x.1, x.2.1⟩)) }

/-- **Odd cover property of the affine hyperplane tripartitions (Theorem 3, construction)**:
for every `k : ℕ`, the family `{affineHyperplaneParts d | d : CanonicalDirection k}` of
`(3 ^ k - 1) / 2` complete `3`-partite `3`-graphs is an odd cover of `K_{3^k}^{(3)}`. -/
theorem isCompletePartiteOddCover_affineHyperplaneParts (k : ℕ) :
    TauCeti.UniformHypergraph.IsCompletePartiteOddCover Finset.univ
      (fun d : CanonicalDirection k ↦ affineHyperplaneParts d)
      (TauCeti.UniformHypergraph.complete 3 (Fin k → ZMod 3)) := by
  refine ⟨fun d _ ↦ pairwise_disjoint_affineHyperplaneParts d, fun e ↦ ?_⟩
  by_cases hcard : e.card = 3
  · have hmem_complete : e ∈ (TauCeti.UniformHypergraph.complete 3 (Fin k → ZMod 3)).edges :=
      TauCeti.UniformHypergraph.mem_edges_complete.mpr hcard
    simp only [hmem_complete, ↓reduceIte]
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    let a : Fin k → ZMod 3 := v - u
    let b : Fin k → ZMod 3 := w - u
    have ha : a ≠ 0 := sub_ne_zero.mpr huv.symm
    have hb : b ≠ 0 := sub_ne_zero.mpr huw.symm
    have hab : a ≠ b := fun h ↦ hvw (sub_left_inj.mp h)
    have hfilt_eq :
        Finset.univ.filter (fun d : CanonicalDirection k ↦
          ({u, v, w} : Finset (Fin k → ZMod 3)) ∈
            (TauCeti.UniformHypergraph.completePartiteOfParts (affineHyperplaneParts d)).edges) =
        Finset.univ.filter (fun d : CanonicalDirection k ↦
          f3Dot d.1 a ≠ 0 ∧ f3Dot d.1 b ≠ 0 ∧ f3Dot d.1 a ≠ f3Dot d.1 b) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        mem_completePartite_affineHyperplaneParts_iff d huv huw hvw]
      rfl
    rw [hfilt_eq]
    by_cases hcol : b = (2 : ZMod 3) • a
    · have hbij :
          {d : CanonicalDirection k // f3Dot d.1 a ≠ 0 ∧ f3Dot d.1 b ≠ 0 ∧
            f3Dot d.1 a ≠ f3Dot d.1 b} ≃ {x : Fin k → ZMod 3 // f3Dot x a = 1} :=
        (Equiv.subtypeEquivRight fun d ↦ by
          rw [hcol, f3Dot_smul_right]
          rcases zmod3_cases (f3Dot d.1 a) with h0 | h1 | h2
          · simp [h0]
          · rw [h1]; decide
          · rw [h2]; decide).trans (canonicalDotOneEquiv a)
      rw [← Fintype.card_subtype, Fintype.card_congr hbij, card_f3Dot_eq_one ha, three_pow_mod_two]
    · rw [← Fintype.card_subtype, Fintype.card_congr (affineCaseTwoEquiv a b),
        card_f3Dot_eq_one_two ha hb hab hcol, three_pow_mod_two]
  · have hnot : e ∉ (TauCeti.UniformHypergraph.complete 3 (Fin k → ZMod 3)).edges := by
      rw [TauCeti.UniformHypergraph.mem_edges_complete]; exact hcard
    have hemp :
        #{d : CanonicalDirection k |
          e ∈ (TauCeti.UniformHypergraph.completePartiteOfParts
            (affineHyperplaneParts d)).edges} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d _ hmem
      exact hcard (TauCeti.UniformHypergraph.mem_completePartiteOfParts_edges.mp hmem).1
    simp [hnot, hemp]

end FiberCounting

section MainResults

/-- Upper bound in Theorem 3:
`b_3(3^k) ≤ (3^k - 1) / 2` for every `k : ℕ`. -/
theorem oddCoverNumber_three_pow_le (k : ℕ) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 (3 ^ k) ≤ (3 ^ k - 1) / 2 := by
  let equivDir := Fintype.equivFinOfCardEq (card_canonicalDirection k)
  let A : Fin ((3 ^ k - 1) / 2) → Fin 3 → Finset (Fin k → ZMod 3) :=
    fun idx ↦ affineHyperplaneParts (equivDir.symm idx)
  have hcov :
      TauCeti.UniformHypergraph.IsCompletePartiteOddCover Finset.univ A
        (TauCeti.UniformHypergraph.complete 3 (Fin k → ZMod 3)) := by
    have hbase := isCompletePartiteOddCover_affineHyperplaneParts k
    refine ⟨fun idx _ ↦ hbase.1 _ (Finset.mem_univ _), fun e ↦ ?_⟩
    have hcongr :
        #{idx : Fin ((3 ^ k - 1) / 2) |
            e ∈ (TauCeti.UniformHypergraph.completePartiteOfParts (A idx)).edges} =
          #{d : CanonicalDirection k |
            e ∈ (TauCeti.UniformHypergraph.completePartiteOfParts
              (affineHyperplaneParts d)).edges} := by
      refine Finset.card_bij (fun idx _ ↦ equivDir.symm idx) ?_ ?_ ?_
      · intro idx hidx; simpa [A] using hidx
      · intro idx₁ idx₂ _ _ h; exact equivDir.symm.injective h
      · intro d hd; refine ⟨equivDir d, ?_, equivDir.symm_apply_apply d⟩; simpa [A] using hd
    rw [hcongr]; exact hbase.2 e
  have hcardV : Fintype.card (Fin k → ZMod 3) = 3 ^ k := by simp
  exact TauCeti.UniformHypergraph.oddCoverNumber_le_of_isCompletePartiteOddCover
    (V := Fin k → ZMod 3) hcardV hcov

/-- **Theorem 3**: for every `k ≥ 1`, the odd cover number of
the complete `3`-uniform hypergraph on `3^k` vertices satisfies
`b_3(3^k) = (3^k - 1) / 2`. -/
theorem oddCoverNumber_three_pow {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.UniformHypergraph.oddCoverNumber 3 (3 ^ k) = (3 ^ k - 1) / 2 := by
  apply le_antisymm (oddCoverNumber_three_pow_le k)
  have h3 : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  have hhalf := TauCeti.UniformHypergraph.threeUniform_oddCoverNumber_ge_half h3
  have hodd := three_pow_mod_two k
  omega

/-- **Corollary 4**: for every `k ≥ 1`, the biclique odd cover number of the complete graph on
`3^k - 1` vertices satisfies `b(3^k - 1) = (3^k - 1) / 2`. -/
theorem bicliqueOddCoverNumber_three_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    SimpleGraph.bicliqueOddCoverNumber (3 ^ k - 1) = (3 ^ k - 1) / 2 := by
  apply le_antisymm _ (SimpleGraph.babaiFrankl_bicliqueOddCoverNumber (3 ^ k - 1))
  rw [SimpleGraph.bicliqueOddCoverNumber_eq_oddCoverNumber (3 ^ k - 1)]
  have hlink :
      TauCeti.UniformHypergraph.oddCoverNumber 2 (3 ^ k - 1) ≤
        TauCeti.UniformHypergraph.oddCoverNumber 3 ((3 ^ k - 1) + 1) :=
    TauCeti.UniformHypergraph.oddCoverNumber_le_oddCoverNumber_succ 1 (3 ^ k - 1)
  have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  rw [Nat.sub_add_cancel hpow, oddCoverNumber_three_pow hk] at hlink
  exact hlink

end MainResults

end Papers.arxiv_2408_05053
