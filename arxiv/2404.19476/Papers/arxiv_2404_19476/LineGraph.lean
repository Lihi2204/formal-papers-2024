module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "Global Phase Helps in
   Quantum Search: Yet Another Look at the Welded Tree Problem", arXiv:2404.19476,
   https://arxiv.org/abs/2404.19476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19476.ElectricWalk

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Line Graphs and Alternating Weight Ratios

This module provides the weighted line graph `\bar G'` and the alternating weight ratios
`C_k = ∏_{i=1}^k (W_{i-1} / W_i)^{(-1)^i}` used in Section 5 (`sec:hierarchical`,
`main.tex:856-1062`) of Aleksandrs Belovs, *Global Phase Helps in Quantum Search: Yet Another Look
at the Welded Tree Problem* (`arXiv:2404.19476`).

## Main definitions

- `Papers.arxiv_2404_19476.EvenLayer`, `Papers.arxiv_2404_19476.OddLayer`: even and odd
  vertex layer indices of a length-`n` hierarchical or line graph.
- `Papers.arxiv_2404_19476.ratioC`: the alternating weight ratio `C_k` (`main.tex:857-860`).
- `Papers.arxiv_2404_19476.lineGraph`: the extended weighted line graph `\bar G'` on
  `s_0, …, s_n` with edge weights `W_1, …, W_n` and dangling weights `W_0, W_{n+1}`
  (`main.tex:951-960`).

## Main results

- `Papers.arxiv_2404_19476.existsUnique_wLast_ratioC_eq_one`: unique choice of `W_{n+1} > 0`
  achieving `C_{n+1} = 1` for odd `n` (`main.tex:861`).
- `Papers.arxiv_2404_19476.lineGraph_negWalkStep_isTransduction`: the global-phase-negated
  quantum walk `-U` on `\bar G'` transduces `|s⟩` into `(-1)^{(n+1)/2} |t⟩` with transduction
  complexity at most `(1/2) ∑_{k=1}^n (C_k + 1 / C_k)` (`main.tex:1001-1061`).
-/

public section

namespace Papers.arxiv_2404_19476

open scoped InnerProductSpace

/-- Even vertex layer indices `{0, 2, …, n-1}` of a length-`n` hierarchical or line graph. -/
public abbrev EvenLayer (n : ℕ) := { i : Fin (n + 1) // Even i.val }

/-- Odd vertex layer indices `{1, 3, …, n}` of a length-`n` hierarchical or line graph. -/
public abbrev OddLayer (n : ℕ) := { i : Fin (n + 1) // Odd i.val }

/-- The alternating weight ratio `C_k = ∏_{i=1}^k (W_{i-1} / W_i)^{(-1)^i}` (`main.tex:857-860`).
Here `W : ℕ → ℝ` supplies `W_0, W_1, …, W_{n+1}`. -/
noncomputable def ratioC (W : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, if Even (i + 1) then W i / W (i + 1) else W (i + 1) / W i

theorem ratioC_zero (W : ℕ → ℝ) : ratioC W 0 = 1 := by
  simp [ratioC]

theorem ratioC_succ (W : ℕ → ℝ) (k : ℕ) :
    ratioC W (k + 1) =
      ratioC W k * (if Even (k + 1) then W k / W (k + 1) else W (k + 1) / W k) := by
  unfold ratioC
  rw [Finset.prod_range_succ]

/-- Exact equality between `ratioC W k` and the paper's `zpow` product formula
`∏_{i=1}^k (W_{i-1} / W_i)^{(-1)^i}` (`main.tex:858`). -/
theorem ratioC_eq_prod_zpow (W : ℕ → ℝ) (k : ℕ) :
    ratioC W k = ∏ i ∈ Finset.Icc 1 k, (W (i - 1) / W i) ^ ((-1 : ℤ) ^ i) := by
  unfold ratioC
  refine Finset.prod_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun b hb ↦ by
      rw [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun i _ ↦ ?_)
  simp only [Nat.add_sub_cancel]
  by_cases he : Even (i + 1)
  · simp [he, Even.neg_one_pow he]
  · have ho : Odd (i + 1) := Nat.not_even_iff_odd.mp he
    simp [he, Odd.neg_one_pow ho]

theorem ratioC_succ_odd (W : ℕ → ℝ) (j : ℕ) :
    ratioC W (2 * j + 1) = ratioC W (2 * j) * (W (2 * j + 1) / W (2 * j)) := by
  unfold ratioC
  rw [Finset.prod_range_succ]
  have hodd : ¬ Even (2 * j + 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨j, rfl⟩
  simp [hodd]

theorem ratioC_succ_even (W : ℕ → ℝ) (j : ℕ) :
    ratioC W (2 * j + 2) = ratioC W (2 * j + 1) * (W (2 * j + 1) / W (2 * j + 2)) := by
  unfold ratioC
  rw [Finset.prod_range_succ]
  have hev : Even (2 * j + 2) := ⟨j + 1, by omega⟩
  simp [hev]

theorem ratioC_pos {W : ℕ → ℝ} {k : ℕ} (hW : ∀ i ≤ k, 0 < W i) : 0 < ratioC W k := by
  unfold ratioC
  refine Finset.prod_pos fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  split_ifs
  · exact div_pos (hW i (by omega)) (hW (i + 1) (by omega))
  · exact div_pos (hW (i + 1) (by omega)) (hW i (by omega))

/-- Uniqueness of `W_{n+1} > 0` achieving `C_{n+1} = 1` for odd `n` (`main.tex:861`). -/
theorem existsUnique_wLast_ratioC_eq_one {n : ℕ} (hn : Odd n) (W : ℕ → ℝ)
    (hW : ∀ i ≤ n, 0 < W i) :
    ∃! wLast : ℝ, 0 < wLast ∧
      ratioC (fun i ↦ if i = n + 1 then wLast else W i) (n + 1) = 1 := by
  rcases hn with ⟨m, rfl⟩
  let W' : ℝ → ℕ → ℝ := fun w i ↦ if i = 2 * m + 2 then w else W i
  have hprefix : ∀ w : ℝ, ratioC (W' w) (2 * m + 1) = ratioC W (2 * m + 1) := by
    intro w
    unfold ratioC
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have h1 : i ≠ 2 * m + 2 := by omega
    have h2 : i ≠ 2 * m + 1 := by omega
    have hw1 : W' w i = W i := by simp [W', h1]
    have hw2 : W' w (i + 1) = W (i + 1) := by simp [W', h2]
    rw [hw1, hw2]
  have hstep : ∀ w : ℝ,
      ratioC (W' w) (2 * m + 2) = ratioC W (2 * m + 1) * (W (2 * m + 1) / w) := by
    intro w
    rw [ratioC_succ_even (W' w) m, hprefix w]
    have h1 : W' w (2 * m + 1) = W (2 * m + 1) := by simp [W']
    have h2 : W' w (2 * m + 2) = w := by simp [W']
    rw [h1, h2]
  have hCn : 0 < ratioC W (2 * m + 1) := ratioC_pos (fun i hi ↦ hW i hi)
  have hWn : 0 < W (2 * m + 1) := hW (2 * m + 1) (le_refl _)
  refine ⟨ratioC W (2 * m + 1) * W (2 * m + 1), ⟨mul_pos hCn hWn, ?_⟩, ?_⟩
  · change ratioC (W' (ratioC W (2 * m + 1) * W (2 * m + 1))) (2 * m + 2) = 1
    rw [hstep]
    field_simp [hCn.ne', hWn.ne']
  · rintro w ⟨hwpos, hw1⟩
    change ratioC (W' w) (2 * m + 2) = 1 at hw1
    rw [hstep] at hw1
    have hmul : ratioC W (2 * m + 1) * W (2 * m + 1) = w := by
      have h := congrArg (· * w) hw1
      field_simp [hwpos.ne'] at h
      linarith
    exact hmul.symm

/-- The extended weighted line graph `\bar G'` on `n + 1` vertices `s_0, …, s_n` (`n` odd) with
edge weights `W 1, …, W n` and dangling weights `W 0`, `W (n + 1)` (`main.tex:951-960`). -/
def lineGraph (n : ℕ) (hn : Odd n) (W : ℕ → ℝ) (hW : ∀ i ≤ n + 1, 0 ≤ W i) :
    WeightedBipartiteGraph (EvenLayer n) (OddLayer n) (Fin n) where
  src k :=
    if hk : Even k.val then
      ⟨k.castSucc, hk⟩
    else
      ⟨k.succ, by
        have ho : Odd k.val := Nat.not_even_iff_odd.mp hk
        rcases ho with ⟨j, hj⟩
        exact ⟨j + 1, by simp [hj]; omega⟩⟩
  dst k :=
    if hk : Even k.val then
      ⟨k.succ, by
        rcases hk with ⟨j, hj⟩
        exact ⟨j, by simp [hj]; omega⟩⟩
    else
      ⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩
  weight k := W (k.val + 1)
  weight_nonneg k := hW (k.val + 1) (by omega)
  source := ⟨0, Even.zero⟩
  target := ⟨Fin.last n, hn⟩
  weightSource := W 0
  weightSource_nonneg := hW 0 (Nat.zero_le _)
  weightTarget := W (n + 1)
  weightTarget_nonneg := hW (n + 1) (le_refl _)

@[simp]
theorem lineGraph_source {n : ℕ} (hn : Odd n) (W : ℕ → ℝ) (hW : ∀ i ≤ n + 1, 0 ≤ W i) :
    (lineGraph n hn W hW).source = ⟨0, Even.zero⟩ := by
  rfl

@[simp]
theorem lineGraph_target {n : ℕ} (hn : Odd n) (W : ℕ → ℝ) (hW : ∀ i ≤ n + 1, 0 ≤ W i) :
    (lineGraph n hn W hW).target = ⟨Fin.last n, hn⟩ := by
  rfl

@[simp]
theorem lineGraph_weight {n : ℕ} (hn : Odd n) (W : ℕ → ℝ) (hW : ∀ i ≤ n + 1, 0 ≤ W i) (k : Fin n) :
    (lineGraph n hn W hW).weight k = W (k.val + 1) := by
  rfl

@[simp]
theorem lineGraph_weightSource {n : ℕ} (hn : Odd n) (W : ℕ → ℝ) (hW : ∀ i ≤ n + 1, 0 ≤ W i) :
    (lineGraph n hn W hW).weightSource = W 0 := by
  rfl

@[simp]
theorem lineGraph_weightTarget {n : ℕ} (hn : Odd n) (W : ℕ → ℝ) (hW : ∀ i ≤ n + 1, 0 ≤ W i) :
    (lineGraph n hn W hW).weightTarget = W (n + 1) := by
  rfl

theorem lineGraph_src_val {n : ℕ} (hn : Odd n) (W : ℕ → ℝ) (hW : ∀ i ≤ n + 1, 0 ≤ W i)
    (k : Fin n) :
    ((lineGraph n hn W hW).src k).1 = if Even k.val then k.castSucc else k.succ := by
  unfold lineGraph
  dsimp only
  split_ifs <;> rfl

theorem lineGraph_dst_val {n : ℕ} (hn : Odd n) (W : ℕ → ℝ) (hW : ∀ i ≤ n + 1, 0 ≤ W i)
    (k : Fin n) :
    ((lineGraph n hn W hW).dst k).1 = if Even k.val then k.succ else k.castSucc := by
  unfold lineGraph
  dsimp only
  split_ifs <;> rfl

theorem lineGraph_src_eq_iff {n : ℕ} (hn : Odd n) (W : ℕ → ℝ)
    (hW : ∀ i ≤ n + 1, 0 ≤ W i) (k : Fin n) (u : EvenLayer n) :
    (lineGraph n hn W hW).src k = u ↔ k.val = u.1.val ∨ k.val + 1 = u.1.val := by
  unfold lineGraph
  dsimp only
  split_ifs with hk
  · constructor
    · intro h
      left
      exact congrArg (fun x : EvenLayer n ↦ x.1.val) h
    · rintro (h | h)
      · exact Subtype.ext (Fin.ext h)
      · rcases hk with ⟨a, ha⟩
        rcases u.2 with ⟨b, hb⟩
        omega
  · constructor
    · intro h
      right
      exact congrArg (fun x : EvenLayer n ↦ x.1.val) h
    · rintro (h | h)
      · exact absurd (h ▸ u.2) hk
      · exact Subtype.ext (Fin.ext h)

theorem lineGraph_dst_eq_iff {n : ℕ} (hn : Odd n) (W : ℕ → ℝ)
    (hW : ∀ i ≤ n + 1, 0 ≤ W i) (k : Fin n) (v : OddLayer n) :
    (lineGraph n hn W hW).dst k = v ↔ k.val = v.1.val ∨ k.val + 1 = v.1.val := by
  unfold lineGraph
  dsimp only
  split_ifs with hk
  · constructor
    · intro h
      right
      exact congrArg (fun x : OddLayer n ↦ x.1.val) h
    · rintro (h | h)
      · rcases hk with ⟨a, ha⟩
        rcases v.2 with ⟨b, hb⟩
        omega
      · exact Subtype.ext (Fin.ext h)
  · constructor
    · intro h
      left
      exact congrArg (fun x : OddLayer n ↦ x.1.val) h
    · rintro (h | h)
      · exact Subtype.ext (Fin.ext h)
      · have ho : Odd k.val := Nat.not_even_iff_odd.mp hk
        rcases ho with ⟨a, ha⟩
        rcases v.2 with ⟨b, hb⟩
        omega

/-- Core transduction proof on the flattened weighted line graph `\bar G'`
(`main.tex:1001-1061`). -/
theorem lineGraph_negWalkStep_isTransduction {n : ℕ} (hn : Odd n) (W : ℕ → ℝ)
    (hW : ∀ i ≤ n + 1, 0 < W i) (hC : ratioC W (n + 1) = 1) :
    let Gbar := lineGraph n hn W (fun i hi ↦ (hW i hi).le)
    let σ : ℂ := (-1 : ℂ) ^ ((n + 1) / 2)
    ∃ v : EuclideanSpace ℂ (Fin n),
      IsTransduction Gbar.negWalkStep ketS (σ • ketT) v ∧
      ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * ∑ k : Fin n, (ratioC W (k.val + 1) + (ratioC W (k.val + 1))⁻¹) := by
  intro Gbar σ
  have hCpos : ∀ k ≤ n + 1, 0 < ratioC W k := fun k hk ↦
    ratioC_pos (fun i hi ↦ hW i (hi.trans hk))
  let v₂ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦
    ((-1 : ℂ) ^ ((k.val + 1) / 2)) * ((Real.sqrt (ratioC W (k.val + 1)) : ℝ) : ℂ)
  let v₃ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦
    ((-1 : ℂ) ^ ((k.val + 2) / 2)) * ((Real.sqrt (ratioC W (k.val + 1))⁻¹ : ℝ) : ℂ)
  -- Step 1: |s⟩ + |v₂⟩ ∈ spanA(Gbar)
  have h2A : WithLp.toLp 2 (ketS, v₂) ∈ Gbar.spanA := by
    let fA : EvenLayer n → WalkSpace (Fin n) := fun u ↦
      (((-1 : ℂ) ^ (u.1.val / 2)) *
        ((Real.sqrt (ratioC W u.1.val) / Real.sqrt (W u.1.val) : ℝ) : ℂ)) • Gbar.starA u
    have hsum : WithLp.toLp 2 (ketS, v₂) = ∑ u : EvenLayer n, fA u := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change ketS = WithLp.fst (∑ u : EvenLayer n, fA u)
        rw [WeightedBipartiteGraph.walkSpace_fst_sum]
        have hterm : ∀ u : EvenLayer n,
            WithLp.fst (fA u) = if u = ⟨0, Even.zero⟩ then ketS else 0 := by
          intro u
          change (((-1 : ℂ) ^ (u.1.val / 2)) *
            ((Real.sqrt (ratioC W u.1.val) / Real.sqrt (W u.1.val) : ℝ) : ℂ)) •
              WithLp.fst (Gbar.starA u) = _
          rw [Gbar.starA_fst u]
          by_cases hu0 : u = ⟨0, Even.zero⟩
          · subst hu0
            have hs : (⟨0, Even.zero⟩ : EvenLayer n) = Gbar.source := rfl
            have hw0 : Gbar.weightSource = W 0 := rfl
            have hval0 : Gbar.source.1.val = 0 := rfl
            rw [hs, hw0, hval0]
            simp only [↓reduceIte, Nat.zero_div, pow_zero, one_mul, ratioC_zero,
              Real.sqrt_one, smul_smul]
            have hW0 : 0 < Real.sqrt (W 0) := Real.sqrt_pos.mpr (hW 0 (Nat.zero_le _))
            have h1 : ((1 / Real.sqrt (W 0) : ℝ) : ℂ) * ((Real.sqrt (W 0) : ℝ) : ℂ) = 1 := by
              exact_mod_cast (one_div_mul_cancel hW0.ne')
            change (((1 / Real.sqrt (W 0) : ℝ) : ℂ) * ((Real.sqrt (W 0) : ℝ) : ℂ)) • ketS = ketS
            rw [h1, one_smul]
          · simp [hu0, Gbar, lineGraph]
        simp_rw [hterm]
        simp
      · apply WithLp.ofLp_injective 2
        ext k
        change (WithLp.ofLp v₂) k = (WithLp.ofLp (WithLp.snd (∑ u : EvenLayer n, fA u))) k
        rw [WeightedBipartiteGraph.walkSpace_snd_sum, WithLp.ofLp_sum, Finset.sum_apply]
        by_cases hk : Even k.val
        · rcases hk with ⟨j, hj⟩
          let u₀ : EvenLayer n := ⟨k.castSucc, ⟨j, hj⟩⟩
          have hterm : ∀ u : EvenLayer n,
              (WithLp.ofLp (WithLp.snd (fA u))) k =
              if u = u₀ then (WithLp.ofLp v₂) k else 0 := by
            intro u
            change (((-1 : ℂ) ^ (u.1.val / 2)) *
              ((Real.sqrt (ratioC W u.1.val) / Real.sqrt (W u.1.val) : ℝ) : ℂ)) *
                (WithLp.ofLp (WithLp.snd (Gbar.starA u))) k = _
            rw [Gbar.starA_snd_apply]
            have hsrc : Gbar.src k = u₀ := by
              unfold Gbar lineGraph
              simp [u₀, hj]
            rw [hsrc]
            by_cases hu : u = u₀
            · subst hu
              simp only [↓reduceIte]
              have hdiv : u₀.1.val / 2 = (k.val + 1) / 2 := by
                change k.val / 2 = (k.val + 1) / 2
                omega
              have hsqrt : Real.sqrt (ratioC W (k.val + 1)) =
                  Real.sqrt (ratioC W k.val) / Real.sqrt (W k.val) *
                    Real.sqrt (W (k.val + 1)) := by
                have hk2j : k.val = 2 * j := by omega
                rw [hk2j, ratioC_succ_odd W j, Real.sqrt_mul (hCpos (2 * j) (by omega)).le,
                  Real.sqrt_div (hW (2 * j + 1) (by omega)).le]
                ring
              change (((-1 : ℂ) ^ (u₀.1.val / 2)) *
                ((Real.sqrt (ratioC W k.val) / Real.sqrt (W k.val) : ℝ) : ℂ)) *
                ((Real.sqrt (W (k.val + 1)) : ℝ) : ℂ) =
                ((-1 : ℂ) ^ ((k.val + 1) / 2)) * ((Real.sqrt (ratioC W (k.val + 1)) : ℝ) : ℂ)
              rw [hdiv, hsqrt]
              push_cast
              ring
            · have hne : u₀ ≠ u := Ne.symm hu
              simp [hu, hne]
          simp_rw [hterm]
          simp
        · have ho : Odd k.val := Nat.not_even_iff_odd.mp hk
          rcases ho with ⟨j, hj⟩
          let u₀ : EvenLayer n := ⟨k.succ, ⟨j + 1, by simp [hj]; omega⟩⟩
          have hterm : ∀ u : EvenLayer n,
              (WithLp.ofLp (WithLp.snd (fA u))) k =
              if u = u₀ then (WithLp.ofLp v₂) k else 0 := by
            intro u
            change (((-1 : ℂ) ^ (u.1.val / 2)) *
              ((Real.sqrt (ratioC W u.1.val) / Real.sqrt (W u.1.val) : ℝ) : ℂ)) *
                (WithLp.ofLp (WithLp.snd (Gbar.starA u))) k = _
            rw [Gbar.starA_snd_apply]
            have hsrc : Gbar.src k = u₀ := by
              unfold Gbar lineGraph
              simp [u₀, hk]
            rw [hsrc]
            by_cases hu : u = u₀
            · subst hu
              simp only [↓reduceIte]
              have hdiv : u₀.1.val / 2 = (k.val + 1) / 2 := rfl
              have hWpos : 0 < Real.sqrt (W (k.val + 1)) :=
                Real.sqrt_pos.mpr (hW (k.val + 1) (by omega))
              have hcancel : Real.sqrt (ratioC W (k.val + 1)) / Real.sqrt (W (k.val + 1)) *
                  Real.sqrt (W (k.val + 1)) = Real.sqrt (ratioC W (k.val + 1)) :=
                div_mul_cancel₀ _ hWpos.ne'
              change (((-1 : ℂ) ^ (u₀.1.val / 2)) *
                ((Real.sqrt (ratioC W (k.val + 1)) / Real.sqrt (W (k.val + 1)) : ℝ) : ℂ)) *
                ((Real.sqrt (W (k.val + 1)) : ℝ) : ℂ) =
                ((-1 : ℂ) ^ ((k.val + 1) / 2)) * ((Real.sqrt (ratioC W (k.val + 1)) : ℝ) : ℂ)
              rw [hdiv, mul_assoc]
              congr 1
              exact_mod_cast hcancel
            · have hne : u₀ ≠ u := Ne.symm hu
              simp [hu, hne]
          simp_rw [hterm]
          simp
    rw [hsum]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.smul_mem _ _ (Gbar.starA_mem_spanA u)
  -- Step 2: |v₂⟩ + σ |t⟩ ∈ spanB(Gbar)ᗮ
  have h2B : WithLp.toLp 2 (σ • ketT, v₂) ∈ Gbar.spanBᗮ := by
    rw [Gbar.mem_spanB_orthogonal_iff]
    intro v
    rw [Gbar.inner_starB]
    rcases v.2 with ⟨j, hj⟩
    have hj_lt : 2 * j + 1 ≤ n := by have := v.1.isLt; omega
    have hterm_edge : ∀ k : Fin n,
        (if Gbar.dst k = v then
          ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₂) k else 0) =
        (if k.val = 2 * j then
          ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
            ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) else 0) +
        (if k.val = 2 * j + 1 then
          ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
            ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ) else 0) := by
      intro k
      have hdst : Gbar.dst k = v ↔ k.val = 2 * j + 1 ∨ k.val + 1 = 2 * j + 1 := by
        simpa [hj] using lineGraph_dst_eq_iff hn W (fun i hi ↦ (hW i hi).le) k v
      by_cases hk1 : k.val = 2 * j
      · have hk2 : k.val ≠ 2 * j + 1 := by omega
        have hdst_t : Gbar.dst k = v := hdst.mpr (Or.inr (by omega))
        have hite1 : (if Gbar.dst k = v then
            ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₂) k else 0) =
            ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₂) k := by simp [hdst_t]
        have hite2 : (if k.val = 2 * j then
            ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
              ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) else 0) =
            ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
              ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) := by simp [hk1]
        have hite3 : (if k.val = 2 * j + 1 then
            ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
              ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ) else 0) = 0 := by simp [hk2]
        rw [hite1, hite2, hite3, add_zero]
        have hd : (k.val + 1) / 2 = j := by omega
        change ((Real.sqrt (W (k.val + 1)) : ℝ) : ℂ) *
          (((-1 : ℂ) ^ ((k.val + 1) / 2)) * ((Real.sqrt (ratioC W (k.val + 1)) : ℝ) : ℂ)) = _
        rw [hd, hk1]
        ring
      · by_cases hk2 : k.val = 2 * j + 1
        · have hdst_t : Gbar.dst k = v := hdst.mpr (Or.inl hk2)
          have hite1 : (if Gbar.dst k = v then
              ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₂) k else 0) =
              ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₂) k := by simp [hdst_t]
          have hite2 : (if k.val = 2 * j then
              ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
                ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) else 0) = 0 := by simp [hk1]
          have hite3 : (if k.val = 2 * j + 1 then
              ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
                ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ) else 0) =
              ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
                ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ) := by simp [hk2]
          rw [hite1, hite2, hite3, zero_add]
          have hd : (k.val + 1) / 2 = j + 1 := by omega
          change ((Real.sqrt (W (k.val + 1)) : ℝ) : ℂ) *
            (((-1 : ℂ) ^ ((k.val + 1) / 2)) * ((Real.sqrt (ratioC W (k.val + 1)) : ℝ) : ℂ)) = _
          rw [hd, hk2]
          ring
        · have hdst_f : Gbar.dst k ≠ v := by
            intro h; have := hdst.mp h; omega
          simp [hdst_f, hk1, hk2]
    have hsum_split :
        ∑ k : Fin n, (if Gbar.dst k = v then
          ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) *
            (WithLp.ofLp (WithLp.snd (WithLp.toLp 2 (σ • ketT, v₂)))) k else 0) =
        ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
          ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) +
        (if 2 * j + 1 < n then
          ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
            ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ) else 0) := by
      change ∑ k : Fin n, (if Gbar.dst k = v then
          ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₂) k else 0) = _
      simp_rw [hterm_edge]
      rw [Finset.sum_add_distrib]
      congr 1
      · have h1 : ∀ k : Fin n,
            (if k.val = 2 * j then
              ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
                ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) else 0) =
            if k = ⟨2 * j, by omega⟩ then
              ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
                ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) else 0 := by
          intro k; by_cases h : k = ⟨2 * j, by omega⟩
          · subst h; simp
          · have hv : k.val ≠ 2 * j := fun hv ↦ h (Fin.ext hv)
            simp [h, hv]
        simp_rw [h1]
        simp
      · by_cases hlt : 2 * j + 1 < n
        · have h2 : ∀ k : Fin n,
              (if k.val = 2 * j + 1 then
                ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
                  ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ) else 0) =
              if k = ⟨2 * j + 1, hlt⟩ then
                ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
                  ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ) else 0 := by
            intro k; by_cases h : k = ⟨2 * j + 1, hlt⟩
            · subst h; simp
            · have hv : k.val ≠ 2 * j + 1 := fun hv ↦ h (Fin.ext hv)
              simp [h, hv]
          simp_rw [h2]
          simp [hlt]
        · have hzero : ∀ k : Fin n, k.val ≠ 2 * j + 1 := fun k ↦ by omega
          simp [hlt, hzero]
    rw [hsum_split]
    have hsqrt_rel : Real.sqrt (W (2 * j + 2)) * Real.sqrt (ratioC W (2 * j + 2)) =
        Real.sqrt (W (2 * j + 1)) * Real.sqrt (ratioC W (2 * j + 1)) := by
      have hpos2 : 0 < Real.sqrt (W (2 * j + 2)) :=
        Real.sqrt_pos.mpr (hW (2 * j + 2) (by omega))
      rw [ratioC_succ_even W j, Real.sqrt_mul (hCpos (2 * j + 1) (by omega)).le,
        Real.sqrt_div (hW (2 * j + 1) (by omega)).le]
      field_simp [hpos2.ne']
    by_cases hlt : 2 * j + 1 < n
    · have hvne : v ≠ Gbar.target := by
        intro h
        have := congrArg (fun x : OddLayer n ↦ x.1.val) h
        change v.1.val = n at this
        omega
      simp only [hvne, ↓reduceIte, zero_add, hlt]
      have hrelC : ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) *
          ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ) =
          ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) *
          ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) := by
        exact_mod_cast hsqrt_rel
      calc
        ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * (-1 : ℂ) ^ j *
            ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) +
          ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) * (-1 : ℂ) ^ (j + 1) *
            ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ)
            = (-1 : ℂ) ^ j *
                (((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) *
                  ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) -
                ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) *
                  ((Real.sqrt (ratioC W (2 * j + 2)) : ℝ) : ℂ)) := by
              rw [pow_succ]; ring
        _ = 0 := by rw [hrelC, sub_self, mul_zero]
    · have hveq : 2 * j + 1 = n := by omega
      have hvt : v = Gbar.target := Subtype.ext (Fin.ext (by rw [hj, hveq]; rfl))
      have hpow : (n + 1) / 2 = j + 1 := by omega
      have hCeq : ratioC W (2 * j + 2) = 1 := by
        have : 2 * j + 2 = n + 1 := by omega
        rwa [this]
      have hsqrt_t : Real.sqrt (W (2 * j + 2)) =
          Real.sqrt (W (2 * j + 1)) * Real.sqrt (ratioC W (2 * j + 1)) := by
        simpa [hCeq] using hsqrt_rel
      have hfst : (WithLp.ofLp (WithLp.fst (WithLp.toLp 2 (σ • ketT, v₂)))) .target = σ := by
        change (WithLp.ofLp (σ • ketT)) .target = σ
        simp [ketT_apply]
      simp only [hvt, ↓reduceIte, hlt, add_zero, hfst]
      have hWlast : Gbar.weightTarget = W (2 * j + 2) := by
        change W (n + 1) = W (2 * j + 2)
        congr 1; omega
      rw [hWlast, show σ = (-1 : ℂ) ^ (j + 1) by simp [σ, hpow]]
      have hrelC : ((Real.sqrt (W (2 * j + 2)) : ℝ) : ℂ) =
          ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) *
          ((Real.sqrt (ratioC W (2 * j + 1)) : ℝ) : ℂ) := by
        exact_mod_cast hsqrt_t
      rw [hrelC, pow_succ]
      ring
  -- Step 3: |s⟩ + |v₃⟩ ∈ spanA(Gbar)ᗮ
  have h3A : WithLp.toLp 2 (ketS, v₃) ∈ Gbar.spanAᗮ := by
    rw [Gbar.mem_spanA_orthogonal_iff]
    intro u
    rw [Gbar.inner_starA]
    rcases u.2 with ⟨j, hj⟩
    have hj_eq : u.1.val = 2 * j := by omega
    have hj_lt : 2 * j < n := by
      have hle : 2 * j ≤ n := by have := u.1.isLt; omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · rcases hn with ⟨b, hb⟩; omega
    have hterm_edge : ∀ k : Fin n,
        (if Gbar.src k = u then
          ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₃) k else 0) =
        (if 0 < j ∧ k.val + 1 = 2 * j then
          ((Real.sqrt (W (2 * j)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
            ((Real.sqrt (ratioC W (2 * j))⁻¹ : ℝ) : ℂ) else 0) +
        (if k.val = 2 * j then
          ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
            ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ) else 0) := by
      intro k
      have hsrc : Gbar.src k = u ↔ k.val = 2 * j ∨ k.val + 1 = 2 * j := by
        simpa [hj_eq] using lineGraph_src_eq_iff hn W (fun i hi ↦ (hW i hi).le) k u
      by_cases hk1 : k.val = 2 * j
      · have hk2 : ¬ (0 < j ∧ k.val + 1 = 2 * j) := by omega
        have hsrc_t : Gbar.src k = u := hsrc.mpr (Or.inl hk1)
        have hite1 : (if Gbar.src k = u then
            ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₃) k else 0) =
            ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₃) k := by simp [hsrc_t]
        have hite2 : (if 0 < j ∧ k.val + 1 = 2 * j then
            ((Real.sqrt (W (2 * j)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
              ((Real.sqrt (ratioC W (2 * j))⁻¹ : ℝ) : ℂ) else 0) = 0 := by simp [hk2]
        have hite3 : (if k.val = 2 * j then
            ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
              ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ) else 0) =
            ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
              ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ) := by simp [hk1]
        rw [hite1, hite2, hite3, zero_add]
        have hd : (k.val + 2) / 2 = j + 1 := by omega
        change ((Real.sqrt (W (k.val + 1)) : ℝ) : ℂ) *
          (((-1 : ℂ) ^ ((k.val + 2) / 2)) * ((Real.sqrt (ratioC W (k.val + 1))⁻¹ : ℝ) : ℂ)) = _
        rw [hd, hk1]
        ring
      · by_cases hk2 : k.val + 1 = 2 * j
        · have hjpos : 0 < j := by omega
          have hsrc_t : Gbar.src k = u := hsrc.mpr (Or.inr hk2)
          simp only [hsrc_t, ↓reduceIte, hk1, hk2, hjpos, and_self, add_zero]
          have hd : (k.val + 2) / 2 = j := by omega
          change ((Real.sqrt (W (k.val + 1)) : ℝ) : ℂ) *
            (((-1 : ℂ) ^ ((k.val + 2) / 2)) * ((Real.sqrt (ratioC W (k.val + 1))⁻¹ : ℝ) : ℂ)) = _
          rw [hd, hk2]
          ring
        · have hsrc_f : Gbar.src k ≠ u := by
            intro h; have := hsrc.mp h; omega
          have hk2' : ¬ (0 < j ∧ k.val + 1 = 2 * j) := by omega
          simp [hsrc_f, hk1, hk2']
    have hsum_split :
        ∑ k : Fin n, (if Gbar.src k = u then
          ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) *
            (WithLp.ofLp (WithLp.snd (WithLp.toLp 2 (ketS, v₃)))) k else 0) =
        (if 0 < j then
          ((Real.sqrt (W (2 * j)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
            ((Real.sqrt (ratioC W (2 * j))⁻¹ : ℝ) : ℂ) else 0) +
        ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
          ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ) := by
      change ∑ k : Fin n, (if Gbar.src k = u then
          ((Real.sqrt (Gbar.weight k) : ℝ) : ℂ) * (WithLp.ofLp v₃) k else 0) = _
      simp_rw [hterm_edge]
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hjpos : 0 < j
        · have h1 : ∀ k : Fin n,
              (if 0 < j ∧ k.val + 1 = 2 * j then
                ((Real.sqrt (W (2 * j)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
                  ((Real.sqrt (ratioC W (2 * j))⁻¹ : ℝ) : ℂ) else 0) =
              if k = ⟨2 * j - 1, by omega⟩ then
                ((Real.sqrt (W (2 * j)) : ℝ) : ℂ) * ((-1 : ℂ) ^ j) *
                  ((Real.sqrt (ratioC W (2 * j))⁻¹ : ℝ) : ℂ) else 0 := by
            intro k; by_cases h : k = ⟨2 * j - 1, by omega⟩
            · subst h
              have hval : (⟨2 * j - 1, by omega⟩ : Fin n).val + 1 = 2 * j := by dsimp; omega
              simp [hjpos, hval]
            · have hv : ¬ (0 < j ∧ k.val + 1 = 2 * j) := by
                rintro ⟨_, heq⟩; exact h (Fin.ext (by dsimp; omega))
              simp [h, hv]
          simp_rw [h1]
          simp [hjpos]
        · simp [hjpos]
      · have h2 : ∀ k : Fin n,
            (if k.val = 2 * j then
              ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
                ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ) else 0) =
            if k = ⟨2 * j, hj_lt⟩ then
              ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j + 1)) *
                ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ) else 0 := by
          intro k; by_cases h : k = ⟨2 * j, hj_lt⟩
          · subst h; simp
          · have hv : k.val ≠ 2 * j := fun hv ↦ h (Fin.ext hv)
            simp [h, hv]
        simp_rw [h2]
        simp
    rw [hsum_split]
    have hsqrt_rel : Real.sqrt (W (2 * j + 1)) * Real.sqrt (ratioC W (2 * j + 1))⁻¹ =
        Real.sqrt (W (2 * j)) * Real.sqrt (ratioC W (2 * j))⁻¹ := by
      have hpos1 : 0 < Real.sqrt (W (2 * j + 1)) :=
        Real.sqrt_pos.mpr (hW (2 * j + 1) (by omega))
      rw [ratioC_succ_odd W j, mul_inv, inv_div,
        Real.sqrt_mul (inv_nonneg.mpr (hCpos (2 * j) (by omega)).le),
        Real.sqrt_div (hW (2 * j) (by omega)).le]
      field_simp [hpos1.ne']
    by_cases hjpos : 0 < j
    · have hune : u ≠ Gbar.source := by
        intro h
        have := congrArg (fun x : EvenLayer n ↦ x.1.val) h
        change u.1.val = 0 at this
        omega
      simp only [hune, ↓reduceIte, zero_add, hjpos]
      have hrelC : ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) *
          ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ) =
          ((Real.sqrt (W (2 * j)) : ℝ) : ℂ) *
          ((Real.sqrt (ratioC W (2 * j))⁻¹ : ℝ) : ℂ) := by
        exact_mod_cast hsqrt_rel
      calc
        ((Real.sqrt (W (2 * j)) : ℝ) : ℂ) * (-1 : ℂ) ^ j *
            ((Real.sqrt (ratioC W (2 * j))⁻¹ : ℝ) : ℂ) +
          ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) * (-1 : ℂ) ^ (j + 1) *
            ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ)
            = (-1 : ℂ) ^ j *
                (((Real.sqrt (W (2 * j)) : ℝ) : ℂ) *
                  ((Real.sqrt (ratioC W (2 * j))⁻¹ : ℝ) : ℂ) -
                ((Real.sqrt (W (2 * j + 1)) : ℝ) : ℂ) *
                  ((Real.sqrt (ratioC W (2 * j + 1))⁻¹ : ℝ) : ℂ)) := by
              rw [pow_succ]; ring
        _ = 0 := by rw [hrelC, sub_self, mul_zero]
    · have hj0 : j = 0 := by omega
      subst hj0
      have hu0 : u = Gbar.source := Subtype.ext (Fin.ext (by change u.1.val = 0; omega))
      have hfst : (WithLp.ofLp (WithLp.fst (WithLp.toLp 2 (ketS, v₃)))) .source = 1 := by
        change (WithLp.ofLp ketS) .source = 1
        simp [ketS_apply]
      simp only [hu0, ↓reduceIte, lt_self_iff_false, zero_add, hfst, mul_one, mul_zero, pow_one]
      have hrel0 : Real.sqrt (W 1) * Real.sqrt (ratioC W 1)⁻¹ = Real.sqrt (W 0) := by
        simpa [ratioC_zero] using hsqrt_rel
      have hrelC : ((Real.sqrt (W 1) : ℝ) : ℂ) * ((Real.sqrt (ratioC W 1)⁻¹ : ℝ) : ℂ) =
          ((Real.sqrt (W 0) : ℝ) : ℂ) := by
        exact_mod_cast hrel0
      change ((Real.sqrt (W 0) : ℝ) : ℂ) +
        ((Real.sqrt (W 1) : ℝ) : ℂ) * (-1 : ℂ) * ((Real.sqrt (ratioC W 1)⁻¹ : ℝ) : ℂ) = 0
      calc
        ((Real.sqrt (W 0) : ℝ) : ℂ) +
          ((Real.sqrt (W 1) : ℝ) : ℂ) * (-1 : ℂ) * ((Real.sqrt (ratioC W 1)⁻¹ : ℝ) : ℂ)
            = ((Real.sqrt (W 0) : ℝ) : ℂ) -
              ((Real.sqrt (W 1) : ℝ) : ℂ) * ((Real.sqrt (ratioC W 1)⁻¹ : ℝ) : ℂ) := by ring
        _ = 0 := by rw [hrelC, sub_self]
  -- Step 4: |v₃⟩ + σ |t⟩ ∈ spanB(Gbar)
  have h3B : WithLp.toLp 2 (σ • ketT, v₃) ∈ Gbar.spanB := by
    let fB : OddLayer n → WalkSpace (Fin n) := fun v ↦
      (((-1 : ℂ) ^ ((v.1.val + 1) / 2)) *
        ((Real.sqrt (ratioC W v.1.val)⁻¹ / Real.sqrt (W v.1.val) : ℝ) : ℂ)) • Gbar.starB v
    have hsum : WithLp.toLp 2 (σ • ketT, v₃) = ∑ v : OddLayer n, fB v := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · change σ • ketT = WithLp.fst (∑ v : OddLayer n, fB v)
        rw [WeightedBipartiteGraph.walkSpace_fst_sum]
        have hterm : ∀ v : OddLayer n,
            WithLp.fst (fB v) = if v = ⟨Fin.last n, hn⟩ then σ • ketT else 0 := by
          intro v
          change (((-1 : ℂ) ^ ((v.1.val + 1) / 2)) *
            ((Real.sqrt (ratioC W v.1.val)⁻¹ / Real.sqrt (W v.1.val) : ℝ) : ℂ)) •
              WithLp.fst (Gbar.starB v) = _
          rw [Gbar.starB_fst v]
          by_cases hvt : v = ⟨Fin.last n, hn⟩
          · subst hvt
            have ht : (⟨Fin.last n, hn⟩ : OddLayer n) = Gbar.target := rfl
            have hwL : Gbar.weightTarget = W (n + 1) := rfl
            have hvaln : Gbar.target.1.val = n := rfl
            rw [ht, hwL, hvaln]
            simp only [↓reduceIte, smul_smul]
            rcases hn with ⟨m, hm⟩
            have hCn1 : ratioC W (2 * m + 2) = 1 := by
              have : 2 * m + 2 = n + 1 := by omega
              rwa [this]
            have hrel : Real.sqrt (ratioC W n)⁻¹ / Real.sqrt (W n) *
                Real.sqrt (W (n + 1)) = 1 := by
              have hWpos1 : 0 < Real.sqrt (W n) := Real.sqrt_pos.mpr (hW n (by omega))
              have hWpos2 : 0 < Real.sqrt (W (n + 1)) :=
                Real.sqrt_pos.mpr (hW (n + 1) (le_refl _))
              have hCn : ratioC W n = W (n + 1) / W n := by
                have hstep := ratioC_succ_even W m
                rw [hCn1, show 2 * m + 1 = n by omega, show 2 * m + 2 = n + 1 by omega] at hstep
                have hWnp : 0 < W n := hW n (by omega)
                have hWn1p : 0 < W (n + 1) := hW (n + 1) (le_refl _)
                field_simp [hWnp.ne', hWn1p.ne'] at hstep ⊢
                linarith
              rw [hCn, inv_div, Real.sqrt_div (hW n (by omega)).le]
              field_simp [hWpos1.ne', hWpos2.ne']
            have hrelC : ((Real.sqrt (ratioC W n)⁻¹ / Real.sqrt (W n) : ℝ) : ℂ) *
                ((Real.sqrt (W (n + 1)) : ℝ) : ℂ) = 1 := by
              exact_mod_cast hrel
            change (((-1 : ℂ) ^ ((n + 1) / 2)) *
              ((Real.sqrt (ratioC W n)⁻¹ / Real.sqrt (W n) : ℝ) : ℂ) *
              ((Real.sqrt (W (n + 1)) : ℝ) : ℂ)) • ketT = σ • ketT
            rw [mul_assoc, hrelC, mul_one]
          · simp [hvt, Gbar, lineGraph]
        simp_rw [hterm]
        simp
      · apply WithLp.ofLp_injective 2
        ext k
        change (WithLp.ofLp v₃) k = (WithLp.ofLp (WithLp.snd (∑ v : OddLayer n, fB v))) k
        rw [WeightedBipartiteGraph.walkSpace_snd_sum, WithLp.ofLp_sum, Finset.sum_apply]
        by_cases hk : Even k.val
        · rcases hk with ⟨j, hj⟩
          let v₀ : OddLayer n := ⟨k.succ, ⟨j, by simp [hj]; omega⟩⟩
          have hterm : ∀ v : OddLayer n,
              (WithLp.ofLp (WithLp.snd (fB v))) k =
              if v = v₀ then (WithLp.ofLp v₃) k else 0 := by
            intro v
            change (((-1 : ℂ) ^ ((v.1.val + 1) / 2)) *
              ((Real.sqrt (ratioC W v.1.val)⁻¹ / Real.sqrt (W v.1.val) : ℝ) : ℂ)) *
                (WithLp.ofLp (WithLp.snd (Gbar.starB v))) k = _
            rw [Gbar.starB_snd_apply]
            have hdst : Gbar.dst k = v₀ := by
              unfold Gbar lineGraph
              simp [v₀, hj]
            rw [hdst]
            by_cases hv : v = v₀
            · subst hv
              simp only [↓reduceIte]
              have hWpos : 0 < Real.sqrt (W (k.val + 1)) :=
                Real.sqrt_pos.mpr (hW (k.val + 1) (by omega))
              have hcancel : Real.sqrt (ratioC W (k.val + 1))⁻¹ / Real.sqrt (W (k.val + 1)) *
                  Real.sqrt (W (k.val + 1)) = Real.sqrt (ratioC W (k.val + 1))⁻¹ :=
                div_mul_cancel₀ _ hWpos.ne'
              change (((-1 : ℂ) ^ ((k.val + 1 + 1) / 2)) *
                ((Real.sqrt (ratioC W (k.val + 1))⁻¹ / Real.sqrt (W (k.val + 1)) : ℝ) : ℂ)) *
                ((Real.sqrt (W (k.val + 1)) : ℝ) : ℂ) =
                ((-1 : ℂ) ^ ((k.val + 2) / 2)) * ((Real.sqrt (ratioC W (k.val + 1))⁻¹ : ℝ) : ℂ)
              rw [mul_assoc]
              congr 1
              exact_mod_cast hcancel
            · have hne : v₀ ≠ v := Ne.symm hv
              simp [hv, hne]
          simp_rw [hterm]
          simp
        · have ho : Odd k.val := Nat.not_even_iff_odd.mp hk
          rcases ho with ⟨j, hj⟩
          let v₀ : OddLayer n := ⟨k.castSucc, ⟨j, hj⟩⟩
          have hterm : ∀ v : OddLayer n,
              (WithLp.ofLp (WithLp.snd (fB v))) k =
              if v = v₀ then (WithLp.ofLp v₃) k else 0 := by
            intro v
            change (((-1 : ℂ) ^ ((v.1.val + 1) / 2)) *
              ((Real.sqrt (ratioC W v.1.val)⁻¹ / Real.sqrt (W v.1.val) : ℝ) : ℂ)) *
                (WithLp.ofLp (WithLp.snd (Gbar.starB v))) k = _
            rw [Gbar.starB_snd_apply]
            have hdst : Gbar.dst k = v₀ := by
              unfold Gbar lineGraph
              simp [v₀, hk]
            rw [hdst]
            by_cases hv : v = v₀
            · subst hv
              simp only [↓reduceIte]
              have hd : (k.val + 1) / 2 = (k.val + 2) / 2 := by omega
              have hsqrt : Real.sqrt (ratioC W (k.val + 1))⁻¹ =
                  Real.sqrt (ratioC W k.val)⁻¹ / Real.sqrt (W k.val) *
                    Real.sqrt (W (k.val + 1)) := by
                have hk2j : k.val = 2 * j + 1 := by omega
                rw [hk2j, show 2 * j + 1 + 1 = 2 * j + 2 by omega, ratioC_succ_even W j,
                  mul_inv, inv_div,
                  Real.sqrt_mul (inv_nonneg.mpr (hCpos (2 * j + 1) (by omega)).le),
                  Real.sqrt_div (hW (2 * j + 2) (by omega)).le]
                ring
              change (((-1 : ℂ) ^ ((k.val + 1) / 2)) *
                ((Real.sqrt (ratioC W k.val)⁻¹ / Real.sqrt (W k.val) : ℝ) : ℂ)) *
                ((Real.sqrt (W (k.val + 1)) : ℝ) : ℂ) =
                ((-1 : ℂ) ^ ((k.val + 2) / 2)) * ((Real.sqrt (ratioC W (k.val + 1))⁻¹ : ℝ) : ℂ)
              rw [hd, hsqrt]
              push_cast
              ring
            · have hne : v₀ ≠ v := Ne.symm hv
              simp [hv, hne]
          simp_rw [hterm]
          simp
    rw [hsum]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (Gbar.starB_mem_spanB v)
  -- Step 5: Combine v₂ and v₃ via isTransduction_negWalkStep_of_pair and bound norm
  refine ⟨(2⁻¹ : ℂ) • (v₂ + v₃), Gbar.isTransduction_negWalkStep_of_pair h2A h2B h3A h3B, ?_⟩
  have hv₂_sq : ‖v₂‖ ^ 2 = ∑ k : Fin n, ratioC W (k.val + 1) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖((-1 : ℂ) ^ ((k.val + 1) / 2)) * ((Real.sqrt (ratioC W (k.val + 1)) : ℝ) : ℂ)‖ ^ 2 =
      ratioC W (k.val + 1)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hCpos (k.val + 1) (by omega)).le]
  have hv₃_sq : ‖v₃‖ ^ 2 = ∑ k : Fin n, (ratioC W (k.val + 1))⁻¹ := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ‖((-1 : ℂ) ^ ((k.val + 2) / 2)) * ((Real.sqrt (ratioC W (k.val + 1))⁻¹ : ℝ) : ℂ)‖ ^ 2 =
      (ratioC W (k.val + 1))⁻¹
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (inv_nonneg.mpr (hCpos (k.val + 1) (by omega)).le)]
  have hpara : ‖v₂ + v₃‖ ^ 2 ≤ 2 * (‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) := by
    have h := parallelogram_law_with_norm (𝕜 := ℂ) v₂ v₃
    have hsq : ‖v₂ + v₃‖ ^ 2 + ‖v₂ - v₃‖ ^ 2 = 2 * (‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) := by nlinarith [h]
    nlinarith [sq_nonneg ‖v₂ - v₃‖]
  have hhalf : ‖(2⁻¹ : ℂ) • (v₂ + v₃)‖ ^ 2 = ‖v₂ + v₃‖ ^ 2 / 4 := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]
    ring
  rw [hhalf, Finset.sum_add_distrib, ← hv₂_sq, ← hv₃_sq]
  linarith

end Papers.arxiv_2404_19476

end
